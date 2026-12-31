import IK.Definitions

/-! A query uses only the modal names in its stock. A closed stock
also contains the modal subformulas of each of its modal members. -/
namespace IK.Stock
open F
variable {α : Type} {S : List (F α)} {a : F α}

def Scoped (S : List (F α)) : F α → Prop
 | atom _ | bot => True
 | box a => box a ∈ S
 | dia a => dia a ∈ S
 | conj a b | disj a b | impl a b => Scoped S a ∧ Scoped S b

structure Closed (S : List (F α)) : Prop where
  boxes : ∀ {a}, box a ∈ S → Scoped S a
  diamonds : ∀ {a}, dia a ∈ S → Scoped S a

theorem scoped_of_subs (h : a.subs ⊆ S) : Scoped S a := by
  induction a with
  | atom | bot => trivial
  | box | dia => exact h (mem_subs _)
  | conj _ _ i j | disj _ _ i j | impl _ _ i j =>
    exact ⟨i (fun _ m => h (by simp [subs,m])),j (fun _ m => h (by simp [subs,m]))⟩

theorem closed_subs (a : F α) : Closed a.subs := by
  constructor <;> intro b t <;> apply scoped_of_subs <;> intro _ m <;>
    exact subs_nested t (by simp [subs,m])

end IK.Stock
