import IK.ScanSize
/-! Construction of bit-stack code for the syntax validator. -/
namespace IK.Resource.Scan
open Stack Stack.Code

theorem poly_tag (m) {f} (h : Poly f) : Poly (fun s => tag m (f s)) :=
  frames (Unary.const 0 (code m)) h

theorem poly_down : Poly (fun s => if s.head? = some true then tag .start s.tail else []) := by
  let f : Option Bool → Word → Word :=
    fun z s => if z = some true then tag .start s.tail else []
  exact Realizes.identity.cases (a:=f)
    (by rintro (_|(_|_)); exact .const []; exact .const []; exact poly_tag _ Realizes.identity.tail)

theorem poly_write (a b c) : Poly (write a b c) := by
  have t : Poly (fun s => tag .start (field s ++ false::s)) :=
    poly_tag _ (field_poly.append (Realizes.identity.cons false))
  cases a <;> cases b <;> cases c
  · exact Realizes.identity.ifNil (.const []) (poly_tag _ rest_poly)
  · exact Realizes.identity.ifNil (.const []) (poly_tag _ rest_poly)
  · exact Realizes.identity.ifNil (.const []) t
  · exact Realizes.identity.ifNil (.const []) t
  · exact Realizes.identity.ifNil (.const []) t
  · exact Realizes.identity.ifNil (.const []) poly_down
  · exact Realizes.identity.ifNil (.const []) poly_down
  · exact Realizes.identity.ifNil (.const []) (.const [])

theorem poly_advance (c m) : Poly (advance c m) := by
  cases m with
  | start | one | payload => exact poly_tag _ Realizes.identity
  | two a b => exact poly_write _ _ _
  | digit g =>
    cases c <;> cases g <;> first | exact poly_tag _ Realizes.identity | exact .const []

theorem poly_switch (l) (h : ∀ f ∈ l, Poly f) : Poly (switch l) := by
  induction l with
  | nil => exact .const []
  | cons f l ih =>
    obtain ⟨e,g⟩ := List.forall_mem_cons.mp h
    let a : Option Bool → Word → Word
      | none,_ => []
      | some false,s => f s.tail
      | some true,s => switch l s.tail
    have q (z) : Poly (a z) := by
      rcases z with _|(_|_)
      · exact .const []
      · exact Realizes.identity.tail.compose e
      · exact Realizes.identity.tail.compose (ih g)
    apply (Realizes.identity.cases q).congr
    intro w; rcases w with _|⟨_|_,_⟩ <;> rfl

theorem poly_step (c) : Poly (fun s => update s c) := by
  apply poly_switch
  intro f h
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp h
  exact poly_advance c m

theorem poly_accept : Poly accept := by
  let a : Option Bool → Word → Word
    | some false,s => if s.tail = [] then [true] else []
    | _,_ => []
  have p (z) : Poly (a z) := by
    rcases z with _|(_|_)
    · exact .const []
    · exact Realizes.identity.tail.ifNil (.const _) (.const _)
    · exact .const []
  apply (Realizes.identity.cases p).congr
  intro w; rcases w with _|⟨_|_,_|⟨_,_⟩⟩ <;> rfl

def check (d : Nat) (w : Word) := accept (List.foldl update (encode (start [d])) w)

theorem checked (d w) : check d w = if run w (start [d]) = done then [true] else [] := by
  rw [check,simulation,final]

theorem compiled {f g : Word → Word} (h : Poly f) (p : Poly g) :
    Poly (fun w => check (f w).length (g w)) := by
  obtain ⟨T,e,x⟩ := h
  obtain ⟨U,v,y⟩ := p
  have q : Poly (fun w => encode (start [(f w).length])) := by
    have a : Poly f := ⟨_,e,x⟩
    have r := (a.map (fun _ => true)).append (Realizes.const [false])
    exact poly_tag .start (r.congr (by intro w; rw [List.map_const']; rfl))
  have b := (Bound.const 0 10).add (((Bound.const 0 1).add v).mul (e.add (Bound.const 0 1)))
  apply Realizes.compose _ poly_accept
  apply Realizes.fold q (show Poly g from ⟨_,v,y⟩) poly_step b
  intro w n l a c t
  have u := y.output l
  rw [t,List.length_append] at u
  exact prefix_size (x.output l) (by omega)
end IK.Resource.Scan
