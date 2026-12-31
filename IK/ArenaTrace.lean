import IK.ArenaStock
/-! An extensional realization relation. Sibling multiplicity and
the ordering of a label do not enter any game test. -/
namespace IK.Arena
open F Resource Resource.Input Resource.Stack Resource.Scan Diagram Profiles
variable {w s t : Word} {n i j l d k r x y : Nat} {a b : Formula}
  {p q c : Code Nat} {u v : List (Code Nat)} {A B : Fam Nat}

def Names (w : Word) (n : Nat) (s : Word) (x : Nat) (p : Code Nat) :=
  lab p ⊆ stock w ∧ ∀ {i a}, Matrix.At w i a → (mark n s x i ↔ a ∈ lab p)

def Real (w : Word) (n : Nat) (s : Word) : Nat → Nat → Code Nat → Prop
 | 0,x,p => Names w n s x p
 | r+1,x,p => Names w n s x p ∧
   (∀ j, j < n → active n s (node n x j) →
     ∃ c ∈ kids p, Real w n s r (node n x j) c) ∧
   (∀ c ∈ kids p, ∃ j, j < n ∧ active n s (node n x j) ∧ Real w n s r (node n x j) c)

theorem Real.names (h : Real w n s r x p) : Names w n s x p := by
  cases r
  · exact h
  · exact h.1

theorem Real.at (h : Real w n s r x p) (e : Matrix.At w i a) :
    mark n s x i ↔ a ∈ lab p := h.names.2 e

theorem Real.coherent (h : Real w n s r x p) : coherent w n s x := by
  intro i _ g j _ f e v
  obtain ⟨a,t⟩ := (offset_spec w i).mp g
  obtain ⟨b,u⟩ := (offset_spec w j).mp f
  have z : Matrix.At w i a := t
  have q : Matrix.At w j b := u
  obtain rfl := Input.unique.mp (z.part.symm.trans (e.trans q.part))
  exact (h.at q).mpr ((h.at z).mp v)

theorem names_iff (h : Names w n s x p) (g : Names w n t y q) :
    labels w n s t x y ↔ lab p ⊆ lab q := by
  constructor
  · intro l a m
    obtain ⟨i,u⟩ := mem_stock.mp (h.1 m)
    exact (g.2 u).mp (l _ u.lt u.begins ((h.2 u).mpr m))
  · intro l i _ e v
    obtain ⟨a,u⟩ := (offset_spec w i).mp e
    exact (g.2 (show Matrix.At w i a from u)).mpr (l ((h.2 u).mp v))

theorem dominates_iff (h : Real w n s r x p) (g : Real w n t r y q) :
    dominates w n s t r x y ↔ Dom r p q := by
  induction r generalizing x y p q with
  | zero => exact names_iff h g
  | succ r ih =>
    rw [dominates,Dom]
    refine and_congr (names_iff h.names g.names) ⟨?_,?_⟩
    · intro e c m
      obtain ⟨j,l,b,f⟩ := h.2.2 _ m
      obtain ⟨k,v,d,a⟩ := e j l b
      obtain ⟨u,i,t⟩ := g.2.1 k v d
      exact ⟨_,i,(ih f t).mp a⟩
    · intro e j l b
      obtain ⟨c,m,f⟩ := h.2.1 j l b
      obtain ⟨a,i,t'⟩ := e c m
      obtain ⟨k,v,d,t⟩ := g.2.2 a i
      exact ⟨k,v,d,(ih f t).mpr t'⟩

/-- The two directions are independent. In soundness all decodings of
each live root may be used. In completeness we take the given block. -/
structure Bundle (w : Word) (n d : Nat) (s : Word) (A : Fam Nat) : Prop where
  read : ∀ x, reach n s 0 x → ∃ p, A p ∧ Real w n s d x p
  write : ∀ p, A p → ∃ x, reach n s 0 x ∧ Real w n s d x p

inductive Trace (w : Word) (n d : Nat) (s : Word) (A : Fam Nat) :
    Nat → Nat → Nat → List (Code Nat) → Prop
 | top {x p} : reach n s 0 x → A p → Real w n s d x p → Trace w n d s A 0 d x [p]
 | down {l r x y u c} : Trace w n d s A l (r+1) x u →
    arc n s x y → c ∈ kids (hd u) → Real w n s r y c →
    Trace w n d s A (l+1) r y (c::u)

theorem Trace.pos (h : Trace w n d s A l r x u) : reach n s l x := by
  induction h with
  | top e => exact e
  | down _ e _ _ p => exact ⟨_,p.lt,p,e⟩

theorem Trace.index (h : Trace w n d s A l r x u) : l+r = d := by
  induction h with
  | top => omega
  | down => omega

theorem Trace.real (h : Trace w n d s A l r x u) : Real w n s r x (hd u) := by
  cases h with
  | top _ _ e | down _ _ _ e => exact e

theorem Trace.occ (h : Trace w n d s A l r x u) : Occ d A r u := by
  induction h with
  | top _ t => exact .root t
  | down _ _ m _ ih => exact .down ih m

theorem Bundle.decode (g : Bundle w n d s A) (p : reach n s l x) (t : l+r = d) :
    ∃ u, Trace w n d s A l r x u := by
  induction l generalizing r x with
  | zero =>
    rw [Nat.zero_add] at t
    subst r
    obtain ⟨a,m,e⟩ := g.read x p
    exact ⟨_,.top p m e⟩
  | succ l ih =>
    obtain ⟨z,_,e,v⟩ := p
    obtain ⟨u,h⟩ := ih (r:=r+1) e (by omega)
    obtain ⟨j,q,rfl,a⟩ := v
    obtain ⟨c,m,f⟩ := h.real.2.1 j q a
    exact ⟨_,.down h ⟨j,q,rfl,a⟩ m f⟩

theorem Bundle.encode (g : Bundle w n d s A) (o : Occ d A r u) :
    ∃ l x, Trace w n d s A l r x u := by
  induction o with
  | root m =>
    obtain ⟨x,e,f⟩ := g.write _ m
    exact ⟨_,_,.top e m f⟩
  | down _ m ih =>
    obtain ⟨l,x,h⟩ := ih
    obtain ⟨j,q,a,f⟩ := h.real.2.2 _ m
    exact ⟨_,_,.down h ⟨j,q,rfl,a⟩ m f⟩

theorem travel_iff (h : Trace w n d s A l r x u) (g : Trace w n d t B l r y v) :
    travel w n s t l r x y ↔ Up r u v := by
  induction h generalizing y v with
  | top _ _ b =>
    cases g with
    | top _ _ e => exact (dominates_iff b e).trans (and_iff_left trivial).symm
  | @down l r z x u c h a m b ih =>
    cases g with
    | @down _ _ q y v p g e _ f =>
      rw [travel,Up]
      refine and_congr (dominates_iff b f) ⟨?_,?_⟩
      · rintro ⟨z',_,a',q',_,e',t'⟩
        obtain rfl := a.parent a'
        obtain rfl := e.parent e'
        exact (ih g).mp t'
      · exact fun t' => ⟨_,h.pos.lt,a,_,g.pos.lt,e,(ih g).mpr t'⟩

end IK.Arena
