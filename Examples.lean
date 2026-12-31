import IK
open IK F
-- Small executable tests. The complete model enumerator is intentionally
-- used on an atom only. The remaining evaluations use bounded search.
#guard Search.check (atom 3) == false
#guard decide (Search.test (impl (atom 0) (atom 0)) 1) == true
#guard decide (Search.test (impl (box (atom 0)) (atom 0)) 1) == false
#guard decide (Search.test (impl (dia (atom 0)) (box (atom 0))) 1) == true
#guard (flat (guard 0 (box (dia (box (atom 0)))))).md == 2

example (a : F Nat) : Decidable (Valid .k a) := Search.validity a

example (a : F Nat) : Valid .k a ↔ Valid .k4 (flat (guard 0 a)) :=
  (depth_two_reduction (L:=.k4) (by decide) a).1

example (a : F Nat) : Valid .k a ↔ Valid .s4 (flat (guard 0 a)) :=
  (depth_two_reduction (L:=.s4) (by decide) a).1

example : ¬ Round.Succeeds false (Round.iter 7).subs (Round.iter 7) 6 :=
  fun h => (by decide : ¬7 ≤ 6) ((Round.exact_budget 7 6).mp h)
example : Round.Succeeds false (Round.iter 7).subs (Round.iter 7) 7 :=
  (Round.exact_budget 7 7).mpr (Nat.le_refl _)

-- Small modal tests with the independent diagram eliminator.
#guard Diagram.check (box (bot : F Nat)) == false
#guard Diagram.check (dia (atom 3)) == false
#guard Diagram.check (impl (atom 0) (atom 0)) == true

example (a : F Nat) : Diagram.check a = Search.check a := by
  apply Bool.eq_iff_iff.mpr
  rw [Diagram.correct, Search.correct]

-- The class-local solver also agrees on every input.
#guard Diagram.stream (bot : F Nat) == false
#guard Diagram.stream (atom 3) == false
example (a : F Nat) : Diagram.stream a = Diagram.check a := by
  apply Bool.eq_iff_iff.mpr
  rw [Diagram.stream_correct, Diagram.correct]

-- Concrete syntax checks for the one-level reduction.
open IK.Tile
def tinySquare : Square Unit := ⟨[()],[],[],[],[]⟩
#guard (tinySquare.reduce 2).md == 1
#guard (formula free 3).len ≤ 4936*3+5464

example : ¬ Valid .k (formula free 3) :=
  (correct free (by decide : 0 < 3)).mpr (trivial_win _)

example (K : Model (Select.Var (Flag Unit))) (x : K.W)
    (f : ¬ K.sat (formula free 3) x) :
    ∃ ys : List K.W, ys.length = 256 ∧ ys.Pairwise (Play.Inc K) := by
  obtain ⟨_,ys,c,p,_⟩ := countermodel (by decide : 0 < 3) K x f
  exact ⟨ys,c,p⟩

-- The carry propagates through the low three bits of seven.
#guard (List.range 4).map (fun i => Carry.next (Carry.digit 7 i)) == [false,false,false,true]
#guard Carry.c 7 4 == false
#guard Carry.c 15 4 == true

-- The two-level example for m = 2 has sixteen positions.
#guard (Double.claim 2).md == 2
#guard (Double.claim 2).len ≤ 108000
example : ¬ Valid .k (Double.claim 2) := Double.nonvalid (by decide)
example (K : Model Double.A) (x : K.W) (f : ¬ K.sat (Double.claim 2) x) :
    ∃ ys : List K.W, ys.length = 65536 ∧ ys.Pairwise (Play.Inc K) := by
  obtain ⟨ys,c,p,_⟩ := Double.harvest (by decide : 0 < 2) f
  exact ⟨ys,c,p⟩

-- The common subformula is recorded once.
def repeatedSubterm : F Nat := conj (box (atom 0)) (box (atom 0))
#guard repeatedSubterm.len == 5
#guard (Shared.stock repeatedSubterm).length == 3
#guard (Shared.reduce repeatedSubterm).md == 2
#guard (Shared.reduce repeatedSubterm).len ≤ 24*3+10

-- Higher rank. Neither check enumerates the corresponding board.
#guard (Rank.query 2 5).md == 6
#guard (Rank.Board.sentence tinySquare 1 2).md == 4

-- Budgets use a unary prefix and a zero terminator.
open Resource.Input
#guard (Classification.parseQ [true,true,true]).isNone
#guard (Classification.parseQ (Classification.pair 4 repeatedSubterm)).isSome
#guard Resource.Scan.within 0 (bits repeatedSubterm) == []
#guard Resource.Scan.within 1 (bits repeatedSubterm) == [true]
#guard Resource.Scan.well (bits repeatedSubterm ++ [true]) == []

-- The compiled dictionary agrees with the abstract first-occurrence
-- numbering, including repeated and long names.
def twoNames : F (List Bool) :=
  impl (atom [false,true]) (disj (atom (List.replicate 8 true)) (atom [false,true]))
open Resource.Stack.Code.Dict in
#guard scan symbol (pack (tokens twoNames)) == Resource.Writer.print twoNames

-- The second exact counter succeeds for the first time at round 17.
example : ¬ IPC.Ent (Established.stage true (Exact.binary 2).subs 16)
    (Round.sharp (Exact.binary 2)) :=
  fun h => (by decide : ¬ 2^(2^2)+2-1 ≤ 16) ((Exact.binary_rounds (n:=2) (by decide) 16).mp h)
example : IPC.Ent (Established.stage true (Exact.binary 2).subs 17)
    (Round.sharp (Exact.binary 2)) :=
  (Exact.binary_rounds (n:=2) (by decide) 17).mpr (by decide)

example : Resource.SpaceComplete 3 (Resource.Input.Fragment true 3) := Complexity.depth 3 true
example : Resource.TowerHard (Resource.Writer.Target .k4 true 2) := (Complexity.ik4 true).2

-- Actual instruction execution. Full deletion at depth zero, then a
-- positive-depth request tested against an offered labelled tree.
namespace IK.Examples
def table (a : F Nat) := IndexedZero.input (Shared.stock a) a
#guard Indexed.timedAnswer (table (impl (atom 0) (atom 0))) 100000 == some true
#guard Indexed.timedAnswer (table (impl (atom 0) (atom 1))) 100000 == some false
def checkBox (mark : Bool) : Bool :=
  let u := table (box (atom 0))
  let x := (IndexedZero.fetch u u.root).left
  let q := Indexed.Tree.nd [] [.nd (if mark then [x] else []) []]
  let w := Indexed.Want.hit 1 [.nd [] []] u.root
  match Indexed.run (Indexed.step u) (.call (Indexed.nextWant u [q] w) []) 150 with
  | .ret b [] => b
  | _ => mark
#guard checkBox false
#guard !(checkBox true)
example : Resource.PolyTowerComplete (Resource.Input.Language true) :=
  (Paper.main_both true).2.2
end IK.Examples
