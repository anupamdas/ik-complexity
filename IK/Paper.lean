import IK.SameBudget
import IK.ProofCloseCount
import IK.ProofAddressesFinite
import IK.PrintProgram

/-! Principal statements grouped by subject. The parameters are depth,
polarity, the underlying logic or the formula. Neither a machine
implementation nor an interpolation principle is assumed here. -/
namespace IK.Paper
open Resource Resource.Stack Resource.Stack.Code Classification Complexity
theorem main (v : Bool) :
    (∀ d, SpaceComplete d (Input.Fragment v d)) ∧ TowerComplete (Input.Language v) :=
  ⟨fun d => depth d v,ik v⟩

theorem transitive (J : Logic) (h : J ≠ .k) (v : Bool) :
    SpaceComplete 1 (Writer.Target J v 1) ∧ TowerHard (full J v) ∧
    (∀ d, 2 ≤ d → TowerHard (Writer.Target J v d) ∧
      ManyOne 0 (full J v) (Writer.Target J v d) ∧ ManyOne 0 (Writer.Target J v d) (full J v)) ∧
    ∀ k f, Bound k f → ¬ ∀ a : F Nat, a.md ≤ 2 → ¬ Valid J a →
      ∃ M : Model Nat, Fits J M ∧ Profiles.Covered M (f (Input.bits a).length) ∧ ∃ x, ¬M.sat a x :=
  ⟨Complexity.shallow J v (Nat.le_refl _),Complexity.transitive J v,
    fun _ e => ⟨Complexity.bounded h e v,Transduce.equivalence h v e⟩,
    fun _ _ g => Main.no_binary_bound J h g⟩

theorem budgets (b v : Bool) :
    (∀ d, SpaceComplete d (raw b v (fun r => r=d)) ∧ SpaceComplete d (lang b v (fun r => r=d))) ∧
      TowerComplete (raw b v (fun _ => True)) ∧ TowerComplete (lang b v (fun _ => True)) :=
  ⟨fun d => ⟨raw_fixed b v d,fixed_rounds b v d⟩,raw_unary b v,unary_rounds b v⟩

end IK.Paper
