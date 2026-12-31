import IK.RoundStock
import IK.ResourceRoute
/-! An elementary ceiling on successful depth-two queries yields a
tower-height bound on the indexed search for arbitrary IK4 inputs. -/
namespace IK.Round
open F Established IPC Resource Resource.Rounds Profiles
variable {α : Type} [DecidableEq α]

def Ceiling (e : Nat → Nat) (α : Type) [DecidableEq α] :=
  ∀ a : F α, a.md ≤ 2 → Valid .k4 a →
    ∃ r, r ≤ e a.len ∧ Ent (stage true a.subs r) (sharp a)

def reduce4 (a : F α) := flattenQuery a
omit [DecidableEq α] in
theorem preserve (a : F α) : Valid .k4 (reduce4 a) ↔ Valid .k4 a := by
  rw [eventual (fun _ x => x),eventual (fun _ x => x)]
  exact exists_congr fun _ => (exact_stock a _).symm

omit [DecidableEq α] in
theorem increase {b : Bool} {S : List (F α)} {a : F α} {r k}
    (h : Succeeds b S a r) (e : r ≤ k) : Succeeds b S a k := by
  induction e with
  | refl => exact h
  | step _ ih => exact monotone ih

def solve4 (e : Nat → Nat) (a : F α) :=
  unrestricted true a.subs a (e (reduce4 a).len)

theorem solution {e : Nat → Nat} (h : Ceiling e (F α)) (a : F α) :
    (solve4 e a).ans = true ↔ Valid .k4 a := by
  obtain ⟨_,u⟩ := run_time
  rw [solve4,(u true a.subs a _).1]
  refine ⟨fun g => sound g,fun g => ?_⟩
  obtain ⟨r,z,t⟩ := h (reduce4 a) (linear_flattenQuery a).1 ((preserve a).mpr g)
  exact increase ((exact_stock a r).mpr ((atomized _ _ _ _ _).mp t)) z

theorem cutoff_height {e : Nat → Nat} {i} (h : Ceiling e (F α)) (u : Bound i e) :
    ∃ H, Bound i H ∧ ∀ a : F α,
      ((solve4 e a).ans = true ↔ Valid .k4 a) ∧ (solve4 e a).ticks ≤ tower 1 (H a.len) := by
  obtain ⟨c,t⟩ := run_time
  obtain ⟨p,q,z⟩ := u
  obtain ⟨k,g⟩ := Machine.TM.power_majorant q
  let r := fun n => tower ((10*n+5+2)^k) i
  have B : Bound i r := ⟨_,((((Polynomial.const 10).mul Polynomial.base).add
    (Polynomial.const 5)).add (Polynomial.const 2)).power k,fun _ => Nat.le_refl _⟩
  have l := Bound.base i
  have f := (((((l.add (Bound.const i 1)).mul l).add l).add B).add (Bound.const i 3))
  have b := f.apply_poly output_poly
  refine ⟨_,((b.add (Bound.const i 4)).mul (Bound.const i c)).add (b.add (Bound.const i 1)),fun a =>
    ⟨solution h a,Nat.le_trans (t true a.subs a _).2 (level_mono 1 ?_)⟩⟩
  have v : e (reduce4 a).len ≤ r a.len := by
    refine Nat.le_trans (z _) (tower_mono (Nat.le_trans (g _) (Nat.pow_le_pow_left ?_ _)) i)
    exact Nat.add_le_add_right (linear_flattenQuery a).2 _
  have s := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (len_subs a) a.len) v) 3
  have m := Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul
    (Nat.add_le_add_left (Nat.mul_le_mul_left 21 s) 5) s) 4) s
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right m 4)) (Nat.add_le_add_right m 1)
end IK.Round
