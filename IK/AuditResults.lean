import IK.AuditPolynomialHeight
import IK.AuditSharp
import IK.AuditStocks

/-!
Two conventions for TOWER on the same languages. The two completeness
statements use different time bounds and different reductions. Transfer
the polynomial-height results to the project’s machine predicates via
their equivalence with the deterministic reference machine.
-/

namespace IK.Resource
open Profiles

/-- Polynomial height, expressed by a fixed power that covers small inputs. -/
def PolyTowerTime (A : Binary) : Prop :=
  ∃ k : Nat, DTime A (fun n => tower 1 ((n + 2)^k))

def PolyTowerHard (B : Binary) : Prop :=
  ∀ A, PolyTowerTime A → ManyOne 0 A B

def PolyTowerComplete (B : Binary) : Prop :=
  PolyTowerTime B ∧ PolyTowerHard B

theorem polyTowerTime_iff (A : Binary) :
    PolyTowerTime A ↔ AuditPolynomial.PolyHeight A := by
  simp only [PolyTowerTime, AuditPolynomial.PolyHeight, AuditMachine.time]

/-- Equivalently, set the outer index of the elementary-height definition
to zero, leaving the same harmless extra successor as in TowerTime. -/
theorem polyTowerTime_height (A : Binary) :
    PolyTowerTime A ↔ ∃ p, Polynomial p ∧ DTime A (fun n => tower 1 (p n + 1)) :=
  (polyTowerTime_iff A).trans (AuditPolynomial.normalized A).symm

theorem polyTowerHard_iff (B : Binary) :
    PolyTowerHard B ↔ AuditPolynomial.Hard B := by
  simp only [PolyTowerHard, AuditPolynomial.Hard, polyTowerTime_iff, AuditMachine.reduces]

theorem polyTowerComplete_iff (B : Binary) :
    PolyTowerComplete B ↔ AuditPolynomial.CompletePH B := by
  simp only [PolyTowerComplete, AuditPolynomial.CompletePH, polyTowerTime_iff, polyTowerHard_iff]

end IK.Resource

namespace IK.Paper
open Resource Classification Complexity

/-- Both validity and nonvalidity, with the same encoding at all depths. -/
theorem main_both (v : Bool) :
    (∀ d, SpaceComplete d (Input.Fragment v d)) ∧
    TowerComplete (Input.Language v) ∧ PolyTowerComplete (Input.Language v) := by
  refine ⟨(main v).1, (main v).2, (polyTowerComplete_iff _).mpr ?_⟩
  have t := AuditPolynomial.ik v
  rw [← AuditClaims.full] at t
  exact t

/-- The two full transitive problems and their fragments of depth at most
d ≥ 2 are hard in both senses. At depths zero and one the fixed levels
are complete, just as for IK. -/
theorem transitive_both (J : Logic) (h : J ≠ .k) (v : Bool) :
    (∀ d, d ≤ 1 → SpaceComplete d (Writer.Target J v d)) ∧
    TowerHard (full J v) ∧ PolyTowerHard (full J v) ∧
    ∀ d, 2 ≤ d → TowerHard (Writer.Target J v d) ∧
      PolyTowerHard (Writer.Target J v d) ∧
      ManyOne 0 (full J v) (Writer.Target J v d) ∧
      ManyOne 0 (Writer.Target J v d) (full J v) := by
  have p (d : Nat) (e : 2 ≤ d) :
      PolyTowerHard (full J v) ∧ PolyTowerHard (Writer.Target J v d) := by
    rw [polyTowerHard_iff, polyTowerHard_iff, AuditClaims.full, AuditClaims.restricted]
    exact AuditPolynomial.transitive J h v e
  obtain ⟨_,u,f,_⟩ := transitive J h v
  refine ⟨fun _ e => Complexity.shallow J v e, u, (p 2 (Nat.le_refl _)).1, fun d e => ?_⟩
  exact ⟨(f d e).1, (p d e).2, (f d e).2⟩

/-- The fixed-level board omits the unary height field. -/
theorem boards_both :
    (∀ d, 1 ≤ d → SpaceComplete d (GridCode.constant d)) ∧
    TowerComplete GridCode.uniform ∧ PolyTowerComplete GridCode.uniform :=
  ⟨fun _ h => GridCode.constant_complete h, GridCode.uniform_complete,
    (polyTowerComplete_iff _).mpr AuditPolynomial.boards⟩

/-- At each fixed budget and with an arbitrary unary budget. For each
iteration and each query format, two polynomial transducers suffice for
all budget restrictions and both polarities simultaneously. -/
theorem budgets_both (b : Bool) :
    AuditClaims.UniformPair (raw b) family ∧ AuditClaims.UniformPair (lang b) family ∧
    ∀ v, (∀ d, SpaceComplete d (raw b v (· = d)) ∧ SpaceComplete d (lang b v (· = d))) ∧
      TowerComplete (raw b v (fun _ => True)) ∧ TowerComplete (lang b v (fun _ => True)) ∧
      PolyTowerComplete (raw b v (fun _ => True)) ∧ PolyTowerComplete (lang b v (fun _ => True)) := by
  refine ⟨AuditClaims.fully_uniform b, AuditClaims.limited_uniform b, fun v => ?_⟩
  obtain ⟨f,g,h⟩ := budgets b v
  obtain ⟨u,t⟩ := AuditPolynomial.rounds b v
  exact ⟨f,g,h,(polyTowerComplete_iff _).mpr t,(polyTowerComplete_iff _).mpr u⟩

end IK.Paper
