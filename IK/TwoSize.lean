import IK.TwoModel
/-! Raw formula lengths, counting repeated subformulas on each occurrence. -/
namespace IK.Carry
open Tile F Select
theorem limit (m) : Capped (game m) (48*m+30) := by
  rintro ⟨g,p,q⟩ h
  rcases (bans ..).mp h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact Nat.le_trans (Cond.amount_const ..) (by omega)
  · exact Cond.amount_inc m
theorem cost (m) : (formula (game m) m).md = 1 ∧
    (formula (game m) m).len ≤ 36000*m + 30000 := by
  have n : (game m).bans.length = 16 := by rfl
  have t : (game m).tiles.length = 2 := rfl
  obtain ⟨a,b⟩ := depth_size m (limit m)
  rw [n,t] at b
  simp only [templateCost,answerCost,cellCost] at b
  exact ⟨a,by omega⟩
end IK.Carry
namespace IK.Double
open Tile F Select IPC Carry
variable {m : Nat}

theorem size_run (m) : (run m).md = 1 ∧ (run m).len ≤ 36000*m + 30000 := by
  obtain ⟨a,b⟩ := cost m
  simp only [formula,query,md,len] at a b
  rw [run,md_rename,re_len]
  omega

theorem size_copies (m) : (copies m).len = 20*m+103 ∧ (copies m).md ≤ 1 := by
  have s (l : List A) : (each l sync).len = 10*l.length+3 ∧ (each l sync).md ≤ 1 := by
    induction l with
    | nil => exact ⟨rfl,by decide⟩
    | cons a t ih =>
      change 1 + 9 + (each t sync).len = _ ∧ max 1 (each t sync).md ≤ 1
      rw [List.length_cons,Nat.mul_succ]; omega
  obtain ⟨a,b⟩ := s (shared m)
  have e : (shared m).length = 10+m+m := by simp [shared]; omega
  rw [e] at a
  exact ⟨by unfold copies; omega,b⟩

theorem size_slot (m) : Cost (slot m) (4*m+5) := by
  have t := Cost.allOf (f:=fun k => disj (L (.bit k false)) (L (.bit k true)))
    (List.range m) (i:=3) (fun _ _ => ⟨rfl,Nat.le_refl _⟩)
  exact ((Cost.lit _).both t).up (by rw [List.length_range]; omega)

theorem size_test (f : Letter Bool → Bool) (b : Bool) : Cost (test f b) 9 := by
  have t := Cost.anyOf (f:=V) (alphabet4.filter fun p => f p == b) (i:=1)
    (fun _ _ => Cost.lit _)
  apply t.up
  have e := List.length_filter_le (fun p => f p == b) alphabet4
  have a : alphabet4.length = 4 := rfl
  omega

theorem size_same (m) (f : Letter Bool → Bool) : Cost (same m f) (4*m+29) :=
  ((size_slot m).arr (((size_test f false).both (Cost.lit _)).either
    ((size_test f true).both (Cost.lit _)))).up (by omega)
theorem size_constant (m) (b) : Cost (constant m b) (4*m+15) :=
  ((size_slot m).arr (size_test _ _)).up (by omega)

theorem size_nowrap (m) : Cost (nowrap m) (2*m+15) := by
  have t : Cost (@code Bool m (size m-1)) (m*(1+1)+3) := by
    simpa only [List.length_range] using
      Cost.allOf (List.range m) (fun k _ => Cost.lit (Flag.bit (γ:=Bool) k ((size m-1).testBit k)))
  have b : Cost ((@code Bool m (size m-1)).rename (fun p => A.low (.data p))) (m*(1+1)+3) := by
    rw [Cost,md_rename,re_len]; exact t
  exact (((Cost.lit _).both b).arr (size_test out false)).up (by omega)

theorem size_rules (m) : Cost (rules m) (200*m+3000) := by
  have a : Cost exactV 150 := by unfold Cost; decide
  obtain ⟨b,e⟩ := size_same m next
  obtain ⟨c,f⟩ := size_same m Prod.fst
  obtain ⟨d,g⟩ := size_constant m false
  obtain ⟨u,i⟩ := size_constant m true
  obtain ⟨v,j⟩ := size_nowrap m
  obtain ⟨x,y⟩ := a
  simp only [Cost,rules,guarded,outer,two,excl,board,play,free,Play.beginAt,Play.step,
    Play.goal,Play.filled,Play.respond,Play.forbid,each,List.map_cons,List.map_nil,meet,joinF,md,len,top,H,L,
    Bool.false_eq_true,if_false,if_true,b,c,d,u,v,x]
  omega

theorem length (m) : (claim m).md = 2 ∧ (claim m).len ≤ 37000*m+34000 := by
  obtain ⟨a,b⟩ := size_run m
  obtain ⟨c,d⟩ := size_copies m
  obtain ⟨e,f⟩ := size_rules m
  simp only [claim,requireAll,md,len,H,L,a,c,e]
  omega
end IK.Double
