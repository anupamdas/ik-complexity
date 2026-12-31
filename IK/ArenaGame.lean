import IK.ResourceStacks
/-! An alternating bundle game. A move supplies one word. Each
challenge is either discharged internally or answered in the next
word, checked independently of the rest of the history. -/
namespace IK.Arena
open Resource.Stack

def Win (B Q : Nat) (ok done : Word → Nat → Prop) (reply : Word → Nat → Word → Prop) :
    Nat → Word → Prop
  | 0,_ => False
  | k+1,s => ∀ i, i < Q → ok s i ∧ (done s i ∨
      ∃ t : Word, t.length = B ∧ reply s i t ∧ Win B Q ok done reply k t)

def Play (B Q R : Nat) (first : Word → Prop) (ok done : Word → Nat → Prop)
    (reply : Word → Nat → Word → Prop) :=
  ∃ s : Word, s.length = B ∧ first s ∧ Win B Q ok done reply R s

end IK.Arena
