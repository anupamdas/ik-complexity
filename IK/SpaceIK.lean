import IK.SpaceGame
import IK.ArenaComplete
import IK.BundleProgram
/-!
Sharp deterministic fixed-depth space bounds for the binary input
languages. This proof includes unary padding, the alternating game
interpreter, both tests of syntax and the conversion to one tape.
-/
namespace IK.Arena.Program
open Resource Resource.Scan Resource.Stack Resource.Stack.Code

def rules (d : Nat) : DFS.Rules where
  B := fun z => width (right z).length d
  Q := fun z => questions (right z).length d
  ok := fun z => Arena.ok (left z) (right z).length d
  done := fun z => Arena.done (left z) (right z).length d
  reply := fun z => Arena.reply (left z) (right z).length d

theorem ready (d) : DFS.Ready (rules d) := by
  have n := PN.length (Realizes.identity (d:=0)).snd
  refine ⟨dimension n d,count n d,?_,?_,?_⟩
  · intro w s i p q _
    exact (valid p.fst (PN.length p.snd) q d 0).space
  · intro w s i p q r
    exact (responses_cost p.fst (PN.length p.snd) q r q d d 0).space
  · intro w s i t p q r u
    exact (responses_cost p.fst (PN.length p.snd) q r u d d 0).space

theorem game_space (d : Nat) :
    SD (fun x => game (left x) (right x).length d) := by
  have a : Poly id := Realizes.identity
  exact SD.play (first:=fun z => initial (left z) (right z).length d)
    (ready d) (PN.length a.snd) (first a.fst.fst (PN.length a.fst.snd) a.snd d).space

theorem padded_input (d : Nat) :
    Realizes d (fun w => pair w (ones (Profiles.tower (w.length+3) d))) := by
  have p := ((Unary.length 0).add (Unary.const 0 3)).tower_height d
  rw [Nat.zero_add] at p
  exact Realizes.identity.pairOf p

theorem fragment_space (v : Bool) (d : Nat) :
    ExponentialSpace d (Input.Fragment v d) := by
  cases v
  · apply (game_space d).padded (padded_input d)
    intro w
    simp only [left_pair,right_pair,length_ones]
    exact game_iff w _ d (Nat.le_refl _)
  · have t := (PD.eq (Realizes.identity.fst.compose (poly_within d)) (Realizes.const [])).not
    apply (t.space.and (game_space d).not).padded (padded_input d)
    intro w
    simp only [id,left_pair,right_pair,length_ones]
    exact valid_iff w _ d (Nat.le_refl _)
end IK.Arena.Program
