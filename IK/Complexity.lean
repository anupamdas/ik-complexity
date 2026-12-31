import IK.NullHard
import IK.TransduceJobs
import IK.QueryPrinter
/-! Theorems 1.1 and 1.3. All languages here are languages of binary
strings. The reductions charge the actual one-tape transducer. -/
namespace IK.Emit
open F Resource Resource.Stack Resource.Stack.Code Dict Rank Tile Transduce
theorem printer : Prints := by
  intro X γ _ e c G m d g h a
  have t := a.sub (N.const 1)
  have f := sentence h t (g.jobs t)
  have p := B.branch (a.eq (N.const 0)) (printFirst g h) f
  apply p.congr
  intro x; dsimp only
  cases d x with
  | zero =>
    rw [if_pos rfl,Writer.print,Board.emit,Dict.twice]
  | succ i =>
    rw [if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,Board.emit,Writer.print,Writer.print,Dict.twice]

variable {L : Resource.Binary}
theorem fixed_fast (v : Bool) {d} (a : ExponentialSpace d L) :
    Fast L (Input.Fragment v d) := by
  cases d
  · exact Zero.fast v a
  · exact positive v printer a

theorem tower_fast (v : Bool) (a : TowerTime L) :
    Elementary L (Input.Language v) := arbitrary v printer a
end IK.Emit

namespace IK.Complexity
open Resource Resource.Stack Resource.Stack.Code Emit Transduce
theorem ik (v : Bool) : TowerComplete (Input.Language v) :=
  ⟨Matrix.binary_time v,fun _ a => (tower_fast v a).cost⟩

theorem depth (d : Nat) (v : Bool) : SpaceComplete d (Input.Fragment v d) :=
  ⟨Arena.Program.fragment_space v d,fun _ a => (fixed_fast v a).cost⟩

theorem transitive (J : Logic) (v : Bool) : TowerHard (Classification.full J v) := by
  intro L h
  exact ((tower_fast v h).thenDo ⟨_,guarded_poly,guard_correct J v⟩).cost

theorem bounded {J : Logic} (j : J ≠ .k) {d : Nat} (h : 2 ≤ d) (v : Bool) :
    TowerHard (Writer.Target J v d) := by
  intro L q
  exact ((tower_fast v q).thenDo ⟨_,collapse_poly,collapse_spec j v h⟩).cost

theorem shallow (J : Logic) (v : Bool) {d : Nat} (h : d ≤ 1) :
    SpaceComplete d (Writer.Target J v d) := by
  cases d with
  | zero => exact Zero.complete v J
  | succ i =>
    obtain rfl : i = 0 := by omega
    exact ⟨one J v,fun _ g =>
      ((fixed_fast v g).thenDo ⟨_,guarded_poly,guard_fragment J v 1⟩).cost⟩

theorem ik4 (v) : TowerHard (Classification.full .k4 v) ∧ TowerHard (Writer.Target .k4 v 2) :=
  ⟨transitive .k4 v,bounded (by decide) (Nat.le_refl _) v⟩

theorem is4 (v) : TowerHard (Classification.full .s4 v) ∧ TowerHard (Writer.Target .s4 v 2) :=
  ⟨transitive .s4 v,bounded (by decide) (Nat.le_refl _) v⟩
end IK.Complexity
