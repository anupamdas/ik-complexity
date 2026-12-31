import IK.StackCases
/-!
Case analysis, first fields and suffixes. The decoders are total word
functions and their contracts below refer to self-delimiting inputs.
-/
namespace IK.Resource.Stack.Code
variable {d : Nat} {f g h : Word → Word}
namespace Realizes
theorem tail (a : Realizes d f) : Realizes d (fun w => (f w).tail) := by
  apply a.compose
  refine ⟨_,?_,Builds.tail⟩
  repeat' first | exact Bound.base _ | exact Bound.const _ _ | apply Bound.add | apply Bound.mul

theorem dispatch {a : Bool → Word → Word} (p : Realizes d f) (q : ∀ b, Realizes d (a b)) :
    Realizes d (fun w => tag (fun b => a b w) (f w)) := by
  obtain ⟨T,e,x⟩ := p
  obtain ⟨X,z,r⟩ := q false
  obtain ⟨Y,t,l⟩ := q true
  have u : ∀ b, Builds (a b) (fun n => X n+Y n) := by
    rintro (_|_)
    · exact r.up (fun _ => Nat.le_add_right _ _)
    · exact l.up (fun _ => Nat.le_add_left _ _)
  have w := (Bound.const d 2).mul e
  exact ⟨_,((Bound.const d 1).add e).add ((w.add (z.add t)).add (Bound.const _ 4)),x.dispatch u⟩

theorem ifNil (a : Realizes d f) (p : Realizes d g) (q : Realizes d h) :
    Realizes d (fun w => if f w = [] then g w else h w) := by
  have b := (a.map (fun _ => true)).append (const [false])
  have t := b.dispatch (a:=fun b => if b then h else g) (by rintro (_|_); exact p; exact q)
  apply t.congr
  intro w; cases f w <;> rfl

theorem cases {a : Option Bool → Word → Word} (p : Realizes d f) (q : ∀ b, Realizes d (a b)) :
    Realizes d (fun w => a (f w).head? w) := by
  have t := p.ifNil (q none) (p.dispatch (a:=fun b => a (some b)) (fun b => q (some b)))
  apply t.congr
  intro w; cases f w <;> rfl

theorem cons (b) (p : Realizes d f) : Realizes d (fun w => b::f w) :=
  (const [b]).append p
end Realizes

def cut (w : Word) (b : Bool) : Word := if b then true::w else []
def suffixStep (w : Word) (b : Bool) : Word :=
  if b then if w = [] then [] else w++[true] else w++[false]

def field (w : Word) := w.reverse.foldl cut []
def rest (w : Word) := (w.foldl suffixStep []).tail

theorem field_poly : Poly field := by
  have p (b) : Poly (fun w => cut w b) := by
    cases b
    · exact .const []
    · exact .cons true .identity
  exact Realizes.affine (.const []) .reverse p 1
    (by intro w b; cases b <;> simp [cut])

theorem rest_poly : Poly rest := by
  have p (b) : Poly (fun w => suffixStep w b) := by
    cases b
    · exact Realizes.identity.append (.const [false])
    · exact Realizes.identity.ifNil (.const []) (Realizes.identity.append (.const [true]))
  exact (Realizes.affine (op:=suffixStep) (d:=0) (.const []) .identity p 1
    (by intro w b; cases b <;> simp [suffixStep]; split <;> simp)).tail

@[simp] theorem field_frame (n w) : field (frame n w) = ones n := by
  induction n with
  | zero =>
    change List.foldl _ _ (false::w).reverse = _
    rw [List.reverse_cons,List.foldl_append]; rfl
  | succ n ih =>
    rw [show frame (n+1) w = true::frame n w by simp [frame,ones,List.replicate_succ]]
    unfold field at *
    rw [List.reverse_cons,List.foldl_append,ih]
    simp [cut,ones,List.replicate_succ]

theorem suffix_start (w x : Word) :
    w.foldl suffixStep (false::x) = false::(x++w) := by
  induction w generalizing x with
  | nil => simp
  | cons b w ih =>
    have e : suffixStep (false::x) b = false::(x++[b]) := by cases b <;> rfl
    rw [List.foldl_cons,e,ih,List.append_assoc,List.singleton_append]

@[simp] theorem rest_frame (n w) : rest (frame n w) = w := by
  induction n with
  | zero =>
    change (w.foldl suffixStep [false]).tail = _
    rw [suffix_start w []]; rfl
  | succ n ih =>
    rw [show frame (n+1) w = true::frame n w by simp [frame,ones,List.replicate_succ]]
    exact ih

theorem components :
    Poly field ∧ Poly (fun s => field (rest s)) ∧ Poly (fun s => rest (rest s)) ∧
      ∀ m d w, let s := packet m d w
        field s = ones m ∧ field (rest s) = ones d ∧ rest (rest s) = w :=
  ⟨field_poly,rest_poly.compose field_poly,rest_poly.compose rest_poly,by simp [packet]⟩
end IK.Resource.Stack.Code
