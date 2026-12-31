import IK.ResourceClockRun
/-!
Every elementary height majorant can be enlarged to the output of one
of the explicit clock transducers. The reduction can therefore print
the height in unary. No advice or uncomputed bound is required.
-/
namespace IK.Resource.Clock
open Stack Machine Profiles
def unary (k : Nat) (w : Word) : Word := List.replicate (tower w.length k) true

theorem run (k) (u : 0 < k) : (machine k).Outputs (unary k) (fun w => price k w.length)
    (fun w => w.length + price k w.length) := by
  intro w
  obtain ⟨t,y,g,_,r,h⟩ := iterations (Fin.last k) k rfl w
  have a : (machine k).initial w = mem w 0 0 := by funext b; cases b <;> rfl
  have x : short (mem w 0 0) w.length := by intro b; cases b <;> simp [mem]
  have z : short (mem y 0 0) (w.length+price k w.length) :=
    fun r => Nat.le_trans (g.growth w.length x r) (Nat.add_le_add_left h _)
  have f := g.path _ (fun b => Nat.add_le_add (x b) h)
    0 true (mem y 0 0) (.done z rfl)
  rw [a]
  exact ⟨t,true,mem y 0 0,f,h,r u⟩

theorem stack (k) (u : 0 < k) : StackCost k (unary k) := by
  have t : Bound k (fun n => tower n k) := ⟨_,Polynomial.base,fun _ => Nat.le_refl _⟩
  have p : Bound k (price k) :=
    (Bound.const k k).mul (((Bound.const k 12).mul t).add (Bound.const k 3))
  exact ⟨_,Reg,inferInstance,machine k,price k,_,p,(Bound.base k).add p,run k u⟩

theorem tape (k) (u : 0 < k) : TapeCost k (unary k) := to_tape (stack k u)

theorem shift (n i j) : tower (tower n i) j = tower n (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [tower,ih,Nat.add_succ,tower]

theorem steps (n k) : n+k ≤ tower n k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (Nat.succ_le_succ ih) Nat.lt_two_pow_self

theorem majorant {p} (a : Polynomial p) (j : Nat) :
    ∃ k, 0 < k ∧ ∀ n, tower (p n) j ≤ tower n k := by
  obtain ⟨l,g⟩ := TM.power_majorant a
  refine ⟨l+6+j,by omega,fun n => ?_⟩
  have u : (n+3)*(l+1) ≤ 2^(n+3+l+1) := by
    rw [Nat.add_assoc (n+3),Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_lt Nat.lt_two_pow_self)
  have t : n+3+l+1 ≤ tower n (l+4) := by have := steps n (l+4); omega
  have e : (n+3)*(l+1) ≤ tower n (l+5) :=
    Nat.le_trans u (Nat.pow_le_pow_right (by decide : 0 < 2) t)
  have y : p n ≤ tower n (l+6) := by
    have r := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=n+2))) l
    rw [← Nat.pow_mul] at r
    have b : (n+2)*l ≤ (n+3)*(l+1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have z := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans b e)
    exact Nat.le_trans (g _) (Nat.le_trans r z)
  rw [← shift]; exact tower_mono y j
end IK.Resource.Clock
