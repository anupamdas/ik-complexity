import IK.ResourceGenerate
/-! Polynomial time in the size of the diagram universe and its
unfolded trees. The implicit tower coefficient is uniform in depth. -/
namespace IK.Resource
open Profiles Diagram Probe
variable {α : Type} [DecidableEq α] {S : List (F α)} {p q : Code α} {i d B : Nat}

def roundTime (B : Nat) := B*(passTime B+3)+2
def totalTime (B : Nat) := B*(1+1)+1+(B*(32*B) + (B+1)*roundTime B)

theorem sieve_time (c : Cap S.length d B) (e : cards S.length d ≤ B) (k) :
    (sieve S d k).ticks ≤ B*(32*B)+k*roundTime B := by
  induction k with
  | zero =>
    rw [sieve,Nat.zero_mul,Nat.add_zero]
    exact Nat.le_trans (tables_time S d) (Nat.mul_le_mul c.depth (Nat.mul_le_mul_left _ e))
  | succ k ih =>
    obtain ⟨len,sm⟩ := sieve_invar S d k
    have u := Nat.le_trans len e
    have q := filter_time (f:=test S d (some (sieve S d k).out)) (fun x m => pass_time c (sm x m) u sm)
    have m := Nat.mul_le_mul_right (passTime B+3) u
    rw [sieve,Nat.succ_mul k]
    simp only [roundTime] at *
    omega

theorem solve_time (c : Cap S.length d B) (e : cards S.length d ≤ B) (a : F α) :
    (solve S d a).ticks ≤ totalTime B := by
  let k := cards S.length d + 1
  have cap := Nat.le_trans (sieve_invar S d k).1 e
  have m (p : Code α) (_ : p ∈ (sieve S d k).out) : (bit p a).ticks ≤ 1 := Nat.le_refl _
  have g := Nat.le_trans (every_time m) (timed cap _)
  exact Nat.add_le_add g (Nat.le_trans (sieve_time c e k)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ e)) _))

theorem time_poly : Polynomial totalTime := by
  unfold totalTime roundTime passTime goalWork atWork rootWork
  repeat' first | exact Polynomial.base | exact Polynomial.const _ |
    apply Polynomial.add | apply Polynomial.mul

theorem tower_cap (n d) : Cap n d (tower (n+3) d) :=
  ⟨(basic n d).2.2,(basic n d).1⟩
theorem large_cap (n d) : Cap n d (tower (n+3) (d+1)) :=
  (tower_cap n (d+1)).lower (Nat.le_succ _)
theorem card_cap (n d) : cards n d ≤ tower (n+3) (d+1) :=
  Nat.le_trans (cards_slot n d) (tower_cap n (d+1)).count

/-- Validity on a renumbered subformula table. The budget counts
label-bit reads and operations on persistent cells and references. -/
theorem time_bound : ∃ c : Nat, ∀ {α : Type} [DecidableEq α] (S : List (F α))
    (d : Nat) (a : F α), a.subs ⊆ S → Stock S → a.md ≤ d →
    ((solve S d a).ans = true ↔ Valid .k a) ∧
    (solve S d a).ticks ≤ tower ((S.length+4)*c) (d+1) := by
  obtain ⟨k,g⟩ := time_poly
  refine ⟨k+1,?_⟩
  intro α inst S d a h cl m
  have cap := large_cap S.length d
  exact ⟨solve_spec a h cl m, Nat.le_trans (solve_time cap (card_cap _ _) a)
    (Nat.le_trans (g _ cap.two) (absorb (S.length+3) k d))⟩

def decideTime (a : F α) := solve (Shared.stock a) a.md a

theorem stock_input (a : F α) : a.subs ⊆ Shared.stock a ∧ Stock (Shared.stock a) := by
  refine ⟨fun _ h => (Shared.mem ..).mpr h,?_⟩
  intro b g c v
  exact (Shared.mem ..).mpr (subs_nested ((Shared.mem ..).mp g) v)

theorem shared_time : ∃ c : Nat, ∀ {α : Type} [DecidableEq α] (a : F α),
    ((decideTime a).ans = true ↔ Valid .k a) ∧
      (decideTime a).ticks ≤ tower (((Shared.stock a).length+4)*c) (a.md+1) := by
  obtain ⟨c,g⟩ := time_bound
  exact ⟨c,fun a => g _ _ a (stock_input a).1 (stock_input a).2 (Nat.le_refl _)⟩
end IK.Resource
