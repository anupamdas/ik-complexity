import IK.StackFold
/-!
Closure under polynomially bounded iteration. Both the initial
accumulator and the control list can depend on the input. The prefix
bound covers shrinking computations whose largest intermediate value
is longer than either the initial value or the eventual output.
-/
namespace IK.Resource.Stack.Code
open Profiles Machine
variable {d : Nat} {f g : Word → Word} {A : Nat → Nat}
  {op : Word → Bool → Word} {step : Word → Word}

namespace Realizes
theorem fold (a : Realizes d f) (b : Realizes d g)
    (c : ∀ bit, Poly (fun w => op w bit)) (u : Bound d A) (q : Bounded f g op A) :
    Realizes d (fun w => (g w).foldl op (f w)) := by
  obtain ⟨T,e,x⟩ := a; obtain ⟨U,h,y⟩ := b
  obtain ⟨F,z,p⟩ := c false; obtain ⟨G,t,r⟩ := c true
  let V := fun n => F n+G n
  have v : ∀ bit, InPlace (fun w => op w bit) (inPlaceTime V) := by
    rintro (_|_)
    · exact (p.up (U:=V) (fun n => Nat.le_add_right _ _)).inPlace
    · exact (r.up (U:=V) (fun n => Nat.le_add_left _ _)).inPlace
  obtain ⟨w,j,l⟩ := inPlace_bound (z.add t)
  have k : Bound d (fun n => inPlaceTime V (A n)) := (u.apply_poly j).mono (fun n => l _)
  refine ⟨_,?_,x.fold y v q⟩
  have R := Bound.const d 1
  exact (((((Bound.const d 3).add e).add h).add ((h.mul (k.add R)).add R))).add (((Bound.const d 4).mul u).add (Bound.const d 3))

theorem affine (a : Realizes d f) (b : Realizes d g)
    (c : ∀ bit, Poly (fun w => op w bit)) (k : Nat)
    (h : ∀ w bit, (op w bit).length ≤ w.length+k) :
    Realizes d (fun w => (g w).foldl op (f w)) := by
  obtain ⟨T,e,x⟩ := a
  obtain ⟨U,z,y⟩ := b
  have len (w : Word) (l : Word) : (l.foldl op w).length ≤ w.length + l.length*k := by
    induction l generalizing w with
    | nil => simp
    | cons b l ih =>
      have := ih (op w b); have := h w b
      rw [List.foldl_cons,List.length_cons,Nat.succ_mul]; omega
  apply fold ⟨T,e,x⟩ ⟨U,z,y⟩ c (e.add (z.mul (Bound.const d k)))
  intro w n g' l r u
  have q := y.output g'
  rw [u,List.length_append] at q
  exact Nat.le_trans (len _ _) (Nat.add_le_add (x.output g') (Nat.mul_le_mul_right _ (by omega)))

theorem flatMap (a : Realizes d f) (h : Bool → Word) :
    Realizes d (fun w => (f w).flatMap h) := by
  have c (b) : Poly (fun w => w ++ h b) := identity.append (const _)
  apply (affine (op:=fun l b => l ++ h b) (const []) a c
    ((h true).length + (h false).length) (by intro w b; cases b <;> simp only [List.length_append] <;> omega)).congr
  intro w
  suffices ∀ l s : Word, l.foldl (fun w b => w ++ h b) s = s ++ l.flatMap h by
    simpa using this (f w) []
  intro l s
  induction l generalizing s with
  | nil => simp
  | cons b l ih => simp [ih,List.append_assoc]

theorem map (a : Realizes d f) (h : Bool → Bool) : Realizes d (fun w => (f w).map h) := by
  apply (a.flatMap (fun x => [h x])).congr
  intro w; generalize f w = l
  induction l <;> simp [*]

end Realizes

def iter (step : Word → Word) (x : Word) : Nat → Word
 | 0 => x
 | i+1 => iter step (step x) i

theorem via_fold (x w : Word) :
    w.foldl (fun s _ => step s) x = iter step x w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => rw [List.foldl_cons,ih,List.length_cons,iter]

theorem Realizes.iterate (a : Realizes d f) (b : Realizes d g)
    (c : Poly step) (u : Bound d A)
    (e : ∀ w n j, w.length ≤ n → j ≤ (g w).length → (iter step (f w) j).length ≤ A n) :
    Realizes d (fun w => iter step (f w) (g w).length) := by
  have v : Bounded f g (fun s _ => step s) A := by
    intro w n h l r t
    rw [via_fold]
    exact e w _ _ h (by rw [t,List.length_append]; omega)
  exact (a.fold b (fun _ => c) u v).congr (fun w => via_fold ..)
end IK.Resource.Stack.Code
