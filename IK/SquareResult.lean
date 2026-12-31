import IK.Paper
import IK.GridCode
/-! Correctness, a finite witness and antichains for one and the same
ordinary binary output of the board compiler, at every positive depth. -/
namespace IK.Paper
open F Rank Resource Profiles IPC Tile

theorem square {γ : Type} [DecidableEq γ] (B : Square γ) {m} (h : 0 < m) (d) :
    let a := Board.emit B m d
    let N := tower m (d+1)
    a.md = d+1 ∧ (B.wins (tower m d) ↔ ¬Valid .k a) ∧
    (B.wins (tower m d) ↔ Frontier.Has a (tower ((Shared.stock a).length+3) (d+2))) ∧
    ∀ M : Model Nat, ∀ x, ¬M.sat a x → ∃ l : List M.W, l.length = 2^(N*N) ∧
      l.Pairwise (Play.Inc M) ∧ ∀ y ∈ l, M.le x y := by
  obtain ⟨p,q⟩ := Board.specification B (d:=d) h
  refine ⟨p,q.symm,⟨fun g => ?_,?_⟩,?_⟩
  · have t := Shared.models _ (q.mpr g)
    rw [p] at t; exact t
  · rintro ⟨M,_,x,u⟩
    exact q.mp fun g => u (g M trivial x)
  · intro M x u
    cases d with
    | zero =>
      let a := B.reduce m
      let g := fun z => Writer.find z (Writer.names a)
      exact (B.lower h (view M g) x (mt (rename_sat M g a x).mpr u)).2
    | succ d =>
      let a := Board.sentence B m d
      let g := fun z => Writer.find z (Writer.names a)
      exact (Board.extraction B h (view M g) x (mt (rename_sat M g a x).mpr u)).2
end IK.Paper
