import IK.Certify
import IK.MatrixComplete
import IK.TowerPadding
/-! Unconditional membership in deterministic TOWER time, over the
binary alphabet of the paper. Malformed strings are rejected by both
machines. This proof uses finite models, independently of diagram costs. -/
namespace IK.Matrix
open Classical Resource Resource.Scan Resource.Stack Resource.Stack.Code

theorem nonvalidity : TowerTime (Input.Language false) := by
  apply pad_tower solve
  intro w
  simp only [left_pair,right_pair,length_ones,ne_eq,flag_nil,not_not]
  exact counter_iff w _ (Nat.le_refl _)

theorem validity : TowerTime (Input.Language true) := by
  have a : Poly (fun w => well (left w)) := Realizes.identity.fst.compose poly_well
  apply pad_tower (solve.ifNil (a.lift (by decide)) (.const []))
  intro w
  simp only [left_pair,right_pair,length_ones,flag_nil]
  rw [← valid_iff _ _ (Nat.le_refl _)]
  rw [limit]; split <;> simp_all

theorem binary_time (v : Bool) : TowerTime (Input.Language v) := by
  cases v
  · exact nonvalidity
  · exact validity
end IK.Matrix
