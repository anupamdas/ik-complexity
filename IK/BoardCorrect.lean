import IK.BoardStage
namespace IK.Rank.Board
open Tile F Select IPC Carry
variable {γ : Type} [DecidableEq γ] (B : Square γ) {m d : Nat}
def sentence (m d : Nat) := impl (paired m d (jobs B d) start) (da start)

theorem correct (h : 0 < m) (d : Nat) :
    ¬Valid .k (sentence B m d) ↔ B.wins (width m (d+1)) := by
  constructor
  · intro f
    apply Classical.byContradiction
    intro z
    apply f
    intro M _ x y _ g
    apply Classical.byContradiction
    intro w
    obtain ⟨a,_,s,u⟩ := simultaneous h (legal B d) g w
    exact z ((B.win_iff (positive m d)).mpr (winning (duties u) s).1)
  · intro t
    have q := (ready B m d).duties ((B.win_iff (positive m d)).mp t)
    have g := regular B m d
    obtain ⟨M,e,v⟩ := Pair.realize_pair h (legal B d) g (inverse q)
    intro w
    exact (g.fresh _).mp ((e.val start _).mp (w M trivial _ _ (M.refl _) v)) rfl
end IK.Rank.Board
