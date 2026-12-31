import IK.Core
/-! Order-theoretic core of Lemma 7.2. P is the retained prefix order,
A indexes full words, X the strict source cone, T the old spent tree.
The carrier of the join is P ⊕ (A × X). -/
namespace IK.Join
variable {P X T A U V Y : Type}
structure Order (X : Type) where
  le : X → X → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z

structure Bounded (s : Order X) (t : Order T) (f : X → T) : Prop where
  mono : ∀ {x y}, s.le x y → t.le (f x) (f y)
  lift : ∀ x y, t.le (f x) y → ∃ z, s.le x z ∧ f z = y
  onto : ∀ y, ∃ x, f x = y

structure Lifts (s : Order X) (t : Order T) (R : X → T → Prop) : Prop where
  forth : ∀ {x y u}, R x y → s.le x u → ∃ v, R u v ∧ t.le y v
  back : ∀ {x y v}, R x y → t.le y v → ∃ u, R u v ∧ s.le x u

theorem converse {s : Order X} {t : Order T} {f : X → T} (h : Bounded s t f) :
    Lifts t s (fun y x => f x = y) := by
  constructor
  · rintro _ x u rfl l
    obtain ⟨z,k,e⟩ := h.lift x u l
    exact ⟨z,e,k⟩
  · rintro _ x v rfl l
    exact ⟨_,rfl,h.mono l⟩

theorem pull {s : Order X} {t : Order T} {u : Order U} {f : X → T} {R : T → U → Prop}
    (h : Bounded s t f) (g : Lifts t u R) : Lifts s u (fun x z => R (f x) z) := by
  constructor
  · exact fun r l => g.forth r (h.mono l)
  · intro x y v r l
    obtain ⟨w,e,j⟩ := g.back r l
    obtain ⟨a,k,q⟩ := h.lift x w j
    exact ⟨a,by change R (f a) v; rwa [q],k⟩

def rooted (s : Order X) : Order (Option X) where
  le a b := match a,b with
   | none,_ => True
   | some _,none => False
   | some x,some y => s.le x y
  refl a := by cases a; trivial; exact s.refl _
  trans := by
    intro x y z h k
    cases x <;> cases y <;> cases z <;> simp only at * <;>
      first | contradiction | trivial | exact s.trans h k

def graft (p : Order P) (s : Order X) (last : A → P) : Order (P ⊕ (A × X)) where
  le a b := match a,b with
   | .inl x,.inl y => p.le x y
   | .inl x,.inr y => p.le x (last y.1)
   | .inr _,.inl _ => False
   | .inr x,.inr y => x.1 = y.1 ∧ s.le x.2 y.2
  refl a := by cases a; exact p.refl _; exact ⟨rfl,s.refl _⟩
  trans := by
    intro x y z h k
    cases x <;> cases y <;> cases z <;> simp only at *
    all_goals first | contradiction | exact p.trans h k | skip
    · rw [← k.1]; exact h
    · exact ⟨h.1.trans k.1,s.trans h.2 k.2⟩

def projX : P ⊕ (A × X) → Option X
 | .inl _ => none
 | .inr a => some a.2

def projT (r : X → T) : P ⊕ (A × X) → P ⊕ (A × T)
 | .inl a => .inl a
 | .inr a => .inr (a.1,r a.2)

variable (p : Order P) (s : Order X) (t : Order T) (last : A → P)
theorem source (o : P) (complete : ∀ a : P, ∃ f, p.le a (last f)) :
    Bounded (graft p s last) (rooted s) projX := by
  constructor
  · rintro (a|a) (b|b) h
    · trivial
    · trivial
    · exact False.elim h
    · exact h.2
  · rintro (a|a) (_|b) h
    · exact ⟨.inl a,p.refl a,rfl⟩
    · obtain ⟨f,k⟩ := complete a
      exact ⟨.inr (f,b),k,rfl⟩
    · exact False.elim h
    · exact ⟨.inr (a.1,b),⟨rfl,h⟩,rfl⟩
  · rintro (_|b)
    · exact ⟨.inl o,rfl⟩
    · obtain ⟨f,_⟩ := complete o
      exact ⟨.inr (f,b),rfl⟩

theorem spent {r : X → T} (h : Bounded s t r) :
    Bounded (graft p s last) (graft p t last) (projT r) := by
  constructor
  · rintro (a|a) (b|b) l
    · exact l
    · exact l
    · exact False.elim l
    · exact ⟨l.1,h.mono l.2⟩
  · rintro (a|a) (b|⟨f,b⟩) l
    · exact ⟨.inl b,l,rfl⟩
    · obtain ⟨x,e⟩ := h.onto b
      exact ⟨.inr (f,x),l,by simp [projT,e]⟩
    · exact False.elim l
    · obtain ⟨x,k,e⟩ := h.lift a.2 b l.2
      exact ⟨.inr (f,x),⟨l.1,k⟩,by simp [projT,e]⟩
  · rintro (a|⟨f,b⟩)
    · exact ⟨.inl a,rfl⟩
    · obtain ⟨x,e⟩ := h.onto b
      exact ⟨.inr (f,x),by simp [projT,e]⟩

theorem join_lifts {r : X → T} (h : Bounded s t r) (o : P)
    (complete : ∀ a : P, ∃ f, p.le a (last f)) {u : Order U}
    {R : P ⊕ (A × T) → U → Prop} (g : Lifts (graft p t last) u R) :
    Lifts (rooted s) (graft p s last) (fun y x => projX x = y) ∧
    Lifts (graft p s last) u (fun x z => R (projT r x) z) :=
  ⟨converse (source p s last o complete),pull (spent p s t last h) g⟩
end IK.Join
