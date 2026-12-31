import IK.ZeroGame
namespace IK.Zero
open Tile F Select IPC Resource Machine Profiles Stack
variable {Q σ : Type} [DecidableEq Q] [DecidableEq σ] (M : TM Q σ)

def bits (k n : Nat) := (TM.power k n).log2+1
def narrow (k n : Nat) := M.widen (bits k n)

theorem low (k n : Nat) : TM.power k n ≤ 2^(bits k n) := Nat.le_of_lt Nat.lt_log2_self

omit [DecidableEq Q] [DecidableEq σ] in
theorem narrow_pos (k n : Nat) : 0 < narrow M k n := by unfold narrow TM.widen; omega

omit [DecidableEq Q] [DecidableEq σ] in
theorem measure (k) : Polynomial (narrow M k) ∧ Polynomial (fun n => 2^(narrow M k n)) := by
  have a : Polynomial (TM.power k) := (Polynomial.base.add (Polynomial.const 2)).power _
  constructor
  · apply M.widen_poly
    obtain ⟨i,u⟩ := a.add (Polynomial.const 1)
    exact ⟨i,fun n h => Nat.le_trans (Nat.succ_le_succ (Nat.log2_le_self _)) (u n h)⟩
  · obtain ⟨i,u⟩ := (a.mul (Polynomial.const 2)).mul (Polynomial.const (2^(2*M.alphabet.length+3)))
    refine ⟨i,fun n h => Nat.le_trans ?_ (u n h)⟩
    unfold narrow TM.widen bits
    change 2^((TM.power k n).log2+1+(2*M.alphabet.length+3)) ≤ TM.power k n*2*2^(2*M.alphabet.length+3)
    rw [Nat.pow_add,Nat.pow_succ]
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    exact Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by omega : 0 < n+2)))

variable (D : Device Q σ) (v : Bool)
def direct (k : Nat) (w : Word) := square (D.board v w) (narrow (D.chosen v) k w.length)
theorem small (k) : ∃ f, Polynomial f ∧ ∀ w, (direct D v k w).len ≤ f w.length := by
  let R := D.chosen v
  obtain ⟨p,q⟩ := measure R k
  have b := q.mul q
  have c := print_bound R.grid_poly p
  refine ⟨_,((b.mul b).mul (((Polynomial.const 3).mul c).add (Polynomial.const 1))).add
    (Polynomial.const 5),fun w => ?_⟩
  have e := (size (D.board v w) (narrow R k w.length)).2
  rw [Nat.pow_add,Nat.pow_add] at e
  exact Nat.le_trans e (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Machine.monotone
      (D.table v w).2.1 _)) _)) _)

theorem decision {L : Binary} {p} (a : D.Space L p) (h : Polynomial p) :
    ∃ k, ∀ w, (direct D v k w).md = 0 ∧ ((Valid .k (direct D v k w) ↔ v = true) ↔ L w) := by
  obtain ⟨k,g⟩ := TM.power_majorant h
  refine ⟨k,fun w => ⟨(size ..).1,?_⟩⟩
  obtain ⟨t,b,e,r⟩ := a w
  let R := D.chosen v
  let m := narrow R k w.length
  have j := narrow_pos R k w.length
  apply bool_target
  apply (grid _ j).trans
  have f : ∀ i, (R.pad.run (R.startAt (w.map D.code)) i).head ≤ tower (bits k w.length) 1 :=
    fun i => Nat.le_trans (e.position (!v) i) (Nat.le_trans (g _) (low ..))
  have z : (D.board v w).wins m ↔ R.yes (w.map D.code) :=
    (R.exact_steps _ m j).trans ⟨fun ⟨u,y⟩ => R.sound _ u y,
      pointwise R _ f (R.sufficient (bits k w.length) 0)⟩
  refine z.trans ((e.yes (!v)).trans ?_)
  rw [← r]
  cases b <;> cases v <;> simp

theorem base_case {L : Binary} (a : ExponentialSpace 0 L) :
    Schema.Sized 0 L (Input.Fragment v 0) := by
  obtain ⟨p,h,Q,σ,q,z,D,g⟩ := a
  letI : DecidableEq Q := q
  letI : DecidableEq σ := z
  obtain ⟨k,u⟩ := decision D v (p:=p) g h
  obtain ⟨f,e,b⟩ := small D v k
  refine ⟨fun w => Writer.print (direct D v k w),_,Bound.poly (Writer.budget_poly e (Polynomial.const 1)) 0,fun w => ?_⟩
  obtain ⟨t,r⟩ := u w
  have x := Writer.fee_bound (b w) (Nat.le_refl 1)
  exact ⟨(Writer.printed .k v 0 _ (Nat.le_of_eq t)).trans r,Nat.le_trans x.1 x.2⟩
end IK.Zero
