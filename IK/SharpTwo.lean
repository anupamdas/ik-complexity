import IK.TwoSize
/-! The depth-two case of the sharp countermodel lower bound.
No interpolation, machine simulation or preparation hypotheses. -/
namespace IK.Double
open Tile F Select IPC Carry

theorem sharp_two (m) (h : 0 < m) :
    ∃ a : F A, a.md = 2 ∧ a.len ≤ 37000*m+34000 ∧ ¬ Valid .k a ∧
      ∀ (M : Model A) x, ¬M.sat a x →
        ∃ l : List M.W, l.length = 2^(2^(2^m)) ∧ l.Pairwise (Play.Inc M) :=
  ⟨claim m,(length m).1,(length m).2,nonvalid h,fun _ _ bad => by
    obtain ⟨l,a,b,_⟩ := harvest h bad
    exact ⟨l,a,b⟩⟩

theorem sharp_transfer (m) (h : 0 < m) :
    ∃ a : F (Alphabet A), a.md = 2 ∧ a.len ≤ 111000*m+102000 ∧
      (∀ L, ¬Valid L a) ∧ ∀ (M : Model (Alphabet A)) x, ¬M.sat a x →
        ∃ l : List M.W, l.length = 2^(2^(2^m)) ∧ l.Pairwise (Play.Inc M) := by
  refine ⟨guard 0 (claim m),?_,?_,?_,?_⟩
  · rw [guard_md,(length m).1]
  · have := (length m).2
    exact Nat.le_trans (guard_len 0 (claim m)) (by omega)
  · intro l
    rw [← level_guards]; exact nonvalid h
  · intro M x f
    have t := mt (filtered_truth M (claim m) 0 x).mp f
    obtain ⟨l,a,b,c⟩ := harvest h t
    refine ⟨l.map Prod.snd,by rwa [List.length_map],List.pairwise_map.mpr ?_⟩
    apply List.Pairwise.imp_of_mem _ b
    intro p q u v g
    have eq := (c p u).1.symm.trans (c q v).1
    exact ⟨fun t => g.1 ⟨eq,t⟩,fun t => g.2 ⟨eq.symm,t⟩⟩
end IK.Double
