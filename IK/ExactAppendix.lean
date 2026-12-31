import IK.ExactBinary
import IK.ExactCount
/-! Further conclusions of Appendix C, including the transitive
version of the budget witness and the uniqueness in Lemma C.2. -/
namespace IK.Budget
open F Round
variable {α : Type} {S : List (F α)} {N : Model (F α)} {B : Plan N}

/-- The budget is unchanged by taking the larger transitive relation. -/
def closedPlan (B : Plan N) : Plan (reach N) :=
  ⟨B.pay,B.zero,B.down,B.constant⟩

theorem reach_pure {α : Type} (N : Model α) (a : F α) (h : a.md = 0) (x : N.W) :
    (reach N).sat a x ↔ N.sat a x := by
  have t := ipc_transfer (reach N) N (fun v i => v = i) id
    (by rintro v _ v' rfl e; exact ⟨_,rfl,e⟩)
    (by rintro v _ v' rfl e; exact ⟨_,rfl,e⟩)
    (by rintro v _ rfl p; exact Iff.rfl) a h (x:=x) rfl
  rwa [IPC.rename_id] at t

theorem keep_closed {x y : N.W} (e : keep B x y) : keep (closedPlan B) x y :=
  ⟨⟨0,.next e.1 (.nil _)⟩,e.2⟩

theorem Obligations.trans_boxes (d : Obligations B S) {x y : N.W} {k a}
    (p : Walk N x y (k+1)) (m : box a ∈ S) (b : N.V (box a) x) :
    N.sat (sharp a) y ∧ N.V (box a) y := by
  induction k generalizing x with
  | zero => exact d.boxes p.one m b
  | succ k ih =>
    cases p with
    | next e q => exact ih q (d.boxes e m b).2

theorem Obligations.trans_diamonds (d : Obligations B S) {x y : N.W} {k a}
    (p : Walk N x y (k+1)) (m : dia a ∈ S) (v : N.sat (sharp a) y ∨ N.V (dia a) y) :
    N.V (dia a) x := by
  induction k generalizing x with
  | zero => exact d.diamonds p.one m v
  | succ k ih =>
    cases p with
    | next e q => exact d.diamonds e m (.inr (ih q))

theorem Obligations.close (d : Obligations B S) : Obligations (closedPlan B) S where
  boxes := by
    rintro x y a ⟨k,p⟩ m b
    rw [reach_pure N _ (md_sharp _)]
    exact d.trans_boxes p m b
  diamonds := by
    rintro x y a ⟨k,p⟩ m v
    rw [reach_pure N _ (md_sharp _)] at v
    exact d.trans_diamonds p m v
  missing := by
    intro x a b m u
    obtain ⟨y,z,l,e,w⟩ := d.missing b m u
    exact ⟨_,_,l,keep_closed e,fun t => w ((reach_pure N _ (md_sharp _) z).mp t)⟩
  present := by
    intro x a b m u
    obtain ⟨y,e,w⟩ := d.present b m u
    exact ⟨_,keep_closed e,(reach_pure N _ (md_sharp _) y).mpr w⟩

/-- All edge clauses, at arbitrary comparable pairs of endpoints. -/
theorem Obligations.pointwise (d : Obligations B S) (x : N.W) (e : IPC.Edge N x) :
    (IPC.product N x).sat (IPC.pairs true S) e := by
  apply (meet_sat ..).mpr
  intro u m
  obtain ⟨a,t,rfl⟩ := List.mem_map.mp m
  cases a with
  | box a =>
    intro v _ p
    have q := d.boxes v.r t p
    exact ⟨(IPC.operand v a).mpr q.1,q.2⟩
  | dia a =>
    intro v _ p
    exact d.diamonds v.r t (Or.imp_left (IPC.operand v a).mp p)
  | _ => exact (IPC.product ..).always
end IK.Budget

namespace IK.Exact
open F Round
variable {n r : Nat} {N : Model (F A)} {x : N.W}

/-- Lemma C.2. The address samples all come from one activation.
Every live sample of the same address records exactly one letter. -/
theorem Node.common (p : Node n N x r) (hn : 0 < n) (hr : n ≤ r)
    (m : var N x .machine) (s : ¬var N x .escape) :
    (∃ j, j+1 < 2^(2^n) ∧ ∀ i, i < 2^n → ∀ y, N.le x y → Complete n N y i →
      (¬var N y .endIn ∨ ¬var N y .endOut) → ∀ b,
      var N y (.val b) ↔ b = Binary.pairAt j (j+1) i) ∧
    ∃ z, N.le x z ∧ var N z .active ∧ ¬var N z .escape ∧
      ∀ i, ∃ y, N.le z y ∧ Complete n N y i ∧ ¬var N y .endOut := by
  obtain ⟨j,hj,b⟩ := p.count_root hn hr m s
  obtain ⟨z,l,a,t⟩ := p.activation m s
  refine ⟨⟨j,hj,?_⟩,z,l,a,t,(p.later l).outgoing hn (N.mono l m) t a⟩
  intro i hi y e c q v
  have w := b i hi y e c q
  refine ⟨?_,by rintro rfl; exact w⟩
  intro g
  apply Classical.byContradiction; intro bad
  have u := (p.runs.2.2.2.1 y e ⟨N.mono e m,c.full⟩).2.1
  have f := P.every.mp (P.every.mp u v (contains _)) (Binary.pairAt j (j+1) i) (contains _)
  rw [if_neg bad] at f
  have both := f y (N.refl _) ⟨g,w⟩
  exact q.elim (fun h => h both.1) (fun h => h both.2)

namespace Witness
/-- Lemma C.4, for the explicit checker construction by capped paths
with holes. Closing the frame transitively retains the pointwise
conditions, and the budget witnesses survive deletion of long edges. -/
theorem checklong (hn : 0 < n) :
    (IK.reach (model n)).Tr ∧
    (∀ x, (IK.reach (model n)).sat (sharp (G n)) x) ∧
    (∀ x (e : IPC.Edge (IK.reach (model n)) x),
      (IPC.product (IK.reach (model n)) x).sat (IPC.pairs true (psi n).subs) e) ∧
    Budget.Obligations (Budget.closedPlan (plan n)) (psi n).subs :=
  ⟨reach_tr _,fun x => (Budget.reach_pure (model n) _ (md_sharp (G n)) x).mpr (runs hn x),
    (obligations hn).close.pointwise,(obligations hn).close⟩

theorem last_failure (hn : 0 < n) :
    (IK.reach (model n)).sat (Established.stage true (psi n).subs (2^(2^n)+n-2)) (root n) ∧
    ¬(IK.reach (model n)).sat (sharp (psi n)) (root n) := by
  have t := Nat.two_pow_pos (2^n)
  have p : (Budget.closedPlan (plan n)).pay (root n) (2^(2^n)+n-2) := by
    change 2^(2^n)+n-2 ≤ rounds n - 1 - 0; unfold rounds last; omega
  exact ⟨Budget.stages _ (obligations hn).close p,
    fun h => fails hn ((Budget.reach_pure _ _ (md_sharp _) _).mp h)⟩
end Witness

theorem case_one (r) : IPC.Ent (Established.stage true (psi 1).subs r) (sharp (psi 1)) ↔ 4 ≤ r :=
  exact_rounds (by decide : 0 < 1) r
theorem case_two (r) : IPC.Ent (Established.stage true (psi 2).subs r) (sharp (psi 2)) ↔ 17 ≤ r :=
  exact_rounds (by decide : 0 < 2) r
end IK.Exact
