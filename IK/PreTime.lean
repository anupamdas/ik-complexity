import IK.Complexity
namespace IK.Emit
open F Resource Resource.Stack Resource.Stack.Code Dict Profiles

theorem pad {i} {f : Word → Word} (h : Realizes i f) :
    TowerBuild (fun w => pair (f w) (ones (Matrix.limit (f w).length))) := by
  have t := variable_tower ((h.cons true).cons true |>.cons true) (h.cons true)
  have r : Realizes i (fun w => frame (f w).length (f w)) := by
    apply ((h.map (fun _ => true)).append (h.cons false)).congr
    intro w; rw [List.map_const']; rfl
  exact ((TowerBuild.promote r).append t).congr (by
    intro w; simp only [pair,frame,List.length_cons,Matrix.limit,List.append_assoc,List.cons_append])

theorem pre_time (v : Bool) {L : Resource.Binary} (h : Elementary L (Input.Language v)) :
    TowerTime L := by
  obtain ⟨i,f,a,p⟩ := h
  have u := pad a
  cases v
  · apply (u.compose Matrix.solve).decides
    intro w
    simp only [left_pair,right_pair,length_ones,ne_eq,flag_nil,Classical.not_not]
    exact (Matrix.counter_iff _ _ (Nat.le_refl _)).trans (p w)
  · have g : Poly (fun w => Scan.well (left w)) := Realizes.identity.fst.compose Scan.poly_well
    apply (u.compose (Matrix.solve.ifNil (g.lift (by decide)) (.const []))).decides
    intro w
    simp only [left_pair,right_pair,length_ones,flag_nil]
    rw [← p w,← Matrix.valid_iff _ _ (Nat.le_refl _)]
    split <;> simp_all
end IK.Emit
