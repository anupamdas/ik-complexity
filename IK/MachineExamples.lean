import IK.MachineProgram
/-! Regression tests for move order, sentinels, and both reductions. -/
namespace IK.Machine.Tests
open Tile
def copyBit (b : Bool) : Square Bool :=
  let v : List (Letter Bool) := [(false,false),(true,true)]
  let p := Profiles.cross Prod.mk v v
  ⟨[false,true],p,p,if b then v else [(false,false)],v⟩

#guard (DFS.solve (copyBit true) 1).ans
#guard !(DFS.solve (copyBit false) 1).ans

def small (all : Bool) : TM Bool Unit where
  states := bits
  letters := [()]
  allStates := bit_mem
  allLetters _ := by simp
  start := false
  blank := ()
  universal _ := all
  accepting q := q
  delta _ _ a := ⟨a,(),.stay⟩

theorem existential : ((small false).compile []).wins 1 := by
  apply ((small false).simulation [] 1 (by decide)).mpr
  change (small false).Accept 2 1 _ 
  rw [TM.Accept,if_neg (by decide)]
  exact ⟨true,trivial,rfl⟩

theorem universal : ¬((small true).compile []).wins 1 := by
  intro h
  have t := ((small true).simulation [] 1 (by decide)).mp h
  change (small true).Accept 2 1 _ at t
  rw [TM.Accept,if_pos (by decide)] at t
  exact Bool.false_ne_true (t false).2

def accept : TM Bool Unit := {small false with start := true}

theorem finiteExample : (accept.spaceGrid []).wins 1 := by
  apply (accept.exact_steps [] _ (by decide)).mpr
  exact accept.absorbing (c:=accept.startAt []) rfl _

theorem modalExample :
    ¬ Valid .k ((accept.spaceGrid []).reduce 1) :=
  ((accept.spaceGrid []).reduction (by decide : 0 < 1)).mpr finiteExample

end IK.Machine.Tests
