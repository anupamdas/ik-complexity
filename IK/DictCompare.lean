import IK.StackParameters
import IK.PrintDigits
namespace IK.Resource.Stack.Code.Dict

def consume (s : Word) (b : Bool) : Word :=
  if s.tail.head? = some b then true :: s.tail.tail else []

theorem consume_poly (b : Bool) : Poly (fun s => consume s b) := by
  apply Realizes.cases (a:=fun x s => if x = some b then true::s.tail.tail else [])
    Realizes.identity.tail
  intro x
  by_cases e : x = some b
  · simp only [e,if_true]; exact Realizes.identity.tail.tail.cons true
  · simp only [e,if_false]; exact .const []

theorem consume_length (s b) : (consume s b).length ≤ s.length+1 := by
  simp only [consume]; split <;> simp <;> omega

theorem consumed (w t : Word) :
    t.foldl consume (true::w) = [true] ↔ w = t := by
  have stop (u : Word) : u.foldl consume [] = [] := by
    induction u with
    | nil => rfl
    | cons b v ih => exact ih
  induction t generalizing w with
  | nil => simp
  | cons b t ih =>
    cases w with
    | nil => rw [List.foldl_cons,show consume [true] b = [] by simp [consume],stop]; simp
    | cons c w =>
      by_cases e : c = b
      · subst c
        rw [List.foldl_cons,show consume (true::b::w) b = true::w by simp [consume]]
        simpa using ih w
      · rw [List.foldl_cons,show consume (true::c::w) b = [] by simp [consume,e],stop]; simp [e]

variable {f g x y : Word → Word} {d : Nat}

theorem ifEq (a : Realizes d f) (b : Realizes d g) (p : Realizes d x) (q : Realizes d y) :
    Realizes d (fun w => if f w = g w then x w else y w) := by
  let k := fun w => (g w).foldl consume (true::f w)
  have t : Realizes d k := Realizes.affine (a.cons true) b consume_poly 1 consume_length
  have ok (w) : k w = [] ∨ ∃ u, k w = true::u := by
    have aux (l z : Word) (h : z = [] ∨ ∃ u, z = true::u) :
        l.foldl consume z = [] ∨ ∃ u, l.foldl consume z = true::u := by
      induction l generalizing z with
      | nil => exact h
      | cons c l ih =>
        rw [List.foldl_cons]; apply ih; unfold consume; split
        · exact .inr ⟨_,rfl⟩
        · exact .inl rfl
    exact aux _ _ (.inr ⟨_,rfl⟩)
  apply (t.ifNil q (t.tail.ifNil p q)).congr
  intro w
  simp only [← consumed (f w) (g w)]
  change _ = if k w = [true] then x w else y w
  rcases ok w with e|⟨_|⟨c,u⟩,e⟩ <;> simp [e]
end IK.Resource.Stack.Code.Dict
