import IK.IndexedProgram
import IK.IndexedSound
namespace IK.Indexed
open Profiles IndexedZero
variable {α : Type} [DecidableEq α] (S : List (F α))
def enc : Code α → Tree
 | .node l cs => .nd (l.map (idx S)) (cs.map (enc ·))
abbrev packF (l : Forest α) := l.map (enc S)
@[simp] theorem enc_ids (p : Code α) : (enc S p).ids = (lab p).map (idx S) := by
  cases p; rw [enc]; rfl
@[simp] theorem enc_cs (p : Code α) : (enc S p).cs = packF S (kids p) := by
  cases p; rw [enc]; rfl
@[simp] theorem tip_enc (s : Forest α) : tip (packF S s) = enc S (hd s) := by
  cases s with
  | nil => simp [packF,tip,hd,enc]
  | cons => rfl

/-- Well-formed tree and upward path, used to charge list lengths. -/
def Sized (r b : Nat) (p : Code α) := ∃ l, Fits S r b l ∧ p ∈ l
def Trail (b : Nat) : Nat → Forest α → Prop
 | _,[] => True
 | r,p::s => Sized S r b p ∧ Trail b (r+1) s
end IK.Indexed
