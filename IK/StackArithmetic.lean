import IK.StackRepeat
/-!
Unary lengths with compiled arithmetic. Addition, multiplication and
fixed powers preserve the height of the time bound. Exponentiation
by a computed unary exponent increases that height by one.
-/
namespace IK.Resource.Stack.Code
open Profiles Machine

def ones (n : Nat) : Word := List.replicate n true
@[simp] theorem length_ones (n) : (ones n).length = n := List.length_replicate

theorem ones_add (a b) : ones a ++ ones b = ones (a+b) := by
  induction a with
  | zero => simp [ones]
  | succ a ih =>
    rw [Nat.succ_add]
    unfold ones at *
    rw [List.replicate_succ,List.cons_append,ih,List.replicate_succ]

theorem ones_mul (a b) : copies (ones a) b = ones (a*b) := by
  induction b with
  | zero => simp [copies,ones]
  | succ b ih => rw [copies,ih,ones_add,Nat.mul_succ]

theorem doubled (k) :
    iter (fun w => w ++ w) (ones 1) k = ones (2^k) := by
  have g (a n) : iter (fun w => w ++ w) (ones a) n = ones (a*2^n) := by
    induction n generalizing a with
    | zero => simp [iter]
    | succ n ih =>
      rw [iter,ones_add,ih,Nat.pow_succ,Nat.mul_comm (2^n) 2,← Nat.mul_assoc,Nat.mul_two]
  simpa only [Nat.one_mul] using g 1 k

def Unary (d : Nat) (f : Nat → Nat) := Realizes d (fun w => ones (f w.length))

namespace Unary
variable {d i : Nat} {f g : Nat → Nat}

theorem length (d) : Unary d id :=
  (Realizes.identity.map (d:=d) (fun _ => true)).congr (fun _ => List.map_const')
theorem const (d k) : Unary d (fun _ => k) := Realizes.const _
theorem add (h : Unary d f) (p : Unary d g) : Unary d (fun n => f n+g n) :=
  (Realizes.append h p).congr (fun _ => ones_add ..)
theorem mul (h : Unary d f) (p : Unary d g) : Unary d (fun n => f n*g n) :=
  (Realizes.repeat h p).congr (fun _ => by rw [length_ones,ones_mul])
theorem power (h : Unary d f) (k) : Unary d (fun n => (f n)^k) := by
  induction k with
  | zero => simp only [Nat.pow_zero]; exact const d 1
  | succ k ih => simp only [Nat.pow_succ]; exact ih.mul h
theorem lift (h : Unary d f) (e : d ≤ i) : Unary i f := Realizes.lift h e

theorem exp (h : Unary d f) : Unary (d+1) (fun n => 2^(f n)) := by
  obtain ⟨T,⟨p,z,e⟩,a⟩ := h
  have b : Realizes (d+1) (fun w => ones (f w.length)) :=
    (show Unary d f from ⟨T,⟨p,z,e⟩,a⟩).lift (Nat.le_succ d)
  have g : Bound (d+1) (fun n => 2^(T n)) :=
    ⟨p,z,fun n => Nat.pow_le_pow_right (by decide : 0 < 2) (e n)⟩
  have l := Realizes.iterate (Realizes.const (ones 1)) b (Realizes.duplicate 0) g (by
    intro w n j u v
    rw [doubled,length_ones]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_trans v (a.output u)))
  exact l.congr (by intro w; rw [length_ones,doubled])

theorem tower_height (h : Unary d f) (k) :
    Unary (d+k) (fun n => tower (f n) k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.exp

theorem width (k) : Unary 0 (TM.power k) :=
  ((length 0).add (const 0 2)).power k

theorem padded {Q σ : Type} (D : Device Q σ) (v k) : Unary 0 (D.parameter v k) :=
  (width k).add (const 0 _)

theorem tower_word (k) : Unary k (fun n => tower n k) := by
  simpa only [Nat.zero_add] using (length 0).tower_height k

theorem stack (h : Unary d f) : StackCost d (fun w => ones (f w.length)) := Realizes.stack h
theorem tape (h : Unary d f) : TapeCost d (fun w => ones (f w.length)) := to_tape h.stack
end Unary
end IK.Resource.Stack.Code
