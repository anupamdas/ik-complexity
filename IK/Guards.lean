import IK.Core
/-! Level guards, §9. Auxiliary layers are indexed by natural numbers. -/
namespace IK
variable {α : Type}
abbrev Alphabet (α : Type) := Sum α Nat

def guard (i : Nat) : F α → F (Alphabet α)
 | .atom p => .atom (.inl p)
 | .bot => .bot
 | .conj a b => .conj (guard i a) (guard i b)
 | .disj a b => .disj (guard i a) (guard i b)
 | .impl a b => .impl (guard i a) (guard i b)
 | .box a => .box (.impl (.atom (.inr (i+1))) (guard (i+1) a))
 | .dia a => .dia (.conj (.atom (.inr (i+1))) (guard (i+1) a))

@[simp] theorem guard_md (i : Nat) (a : F α) : (guard i a).md = a.md := by
  induction a generalizing i <;> simp [guard,F.md, *]

theorem guard_len (i : Nat) (a : F α) : (guard i a).len ≤ 3*a.len := by
  induction a generalizing i with
  | atom _ | bot => simp [guard,F.len]
  | conj a b ia ib | disj a b ia ib | impl a b ia ib =>
    have := ia i
    have := ib i
    simp only [guard,F.len]
    omega
  | box a ia | dia a ia =>
    have := ia (i+1)
    simp only [guard,F.len]
    omega

/-- Untagged copies are harmless. Only incoming modal edges are filtered. -/
def filtered (N : Model (Alphabet α)) : Model α where
  W := Nat × N.W
  le x y := x.1 = y.1 ∧ N.le x.2 y.2
  R x y := y.1 = x.1+1 ∧ N.R x.2 y.2 ∧ N.V (.inr y.1) y.2
  V p x := N.V (.inl p) x.2
  refl x := ⟨rfl,N.refl _⟩
  trans s t := ⟨s.1.trans t.1,N.trans s.2 t.2⟩
  mono l := N.mono l.2
  forth := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ ⟨rfl,r,t⟩ ⟨rfl,l⟩
    obtain ⟨v,s,w⟩ := N.forth r l
    exact ⟨(i+1,v),⟨rfl,s,N.mono w t⟩,rfl,w⟩
  back := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ ⟨rfl,r,t⟩ ⟨rfl,l⟩
    obtain ⟨v,s,w⟩ := N.back r l
    exact ⟨(i,v),⟨rfl,s,N.mono l t⟩,rfl,w⟩

theorem filtered_truth (N : Model (Alphabet α)) (a : F α) (i : Nat) (x : N.W) :
    (filtered N).sat a (i,x) ↔ N.sat (guard i a) x := by
  induction a generalizing i x with
  | atom _ | bot => exact Iff.rfl
  | conj a b ia ib => exact and_congr (ia i x) (ib i x)
  | disj a b ia ib => exact or_congr (ia i x) (ib i x)
  | impl a b ia ib =>
    constructor
    · exact fun h y l p => (ib i y).mp (h (i,y) ⟨rfl,l⟩ ((ia i y).mpr p))
    · rintro h ⟨j,y⟩ ⟨rfl,l⟩ p
      exact (ib i y).mpr (h y l ((ia i y).mp p))
  | box a ia =>
    constructor
    · intro h y l z r v m t
      obtain ⟨u,s,k⟩ := N.back r m
      exact (ia (i+1) v).mp (h (i,u) ⟨rfl,N.trans l k⟩ (i+1,v) ⟨rfl,s,t⟩)
    · rintro h ⟨j,y⟩ ⟨rfl,l⟩ ⟨k,z⟩ ⟨rfl,r,t⟩
      exact (ia (i+1) z).mpr (h y l z r z (N.refl _) t)
  | dia a ia =>
    constructor
    · rintro ⟨⟨j,y⟩,⟨rfl,r,t⟩,p⟩
      exact ⟨y,r,t,(ia (i+1) y).mp p⟩
    · rintro ⟨y,r,t,p⟩
      exact ⟨(i+1,y),⟨rfl,r,t⟩,(ia (i+1) y).mpr p⟩

inductive Walk (M : Model α) : M.W → M.W → Nat → Prop
 | nil (x) : Walk M x x 0
 | next {x y z n} : M.R x y → Walk M y z n → Walk M x z (n+1)
namespace Walk
variable {M : Model α} {x y z : M.W} {n m : Nat}
theorem add (h : Walk M x y n) (k : Walk M y z m) : Walk M x z (n+m) := by
  induction h with
  | nil => simpa
  | next e _ ih =>
    rw [Nat.succ_add]
    exact .next e (ih k)
theorem one (h : Walk M x y 1) : M.R x y := by
  cases h with
  | next e k => cases k; exact e
theorem forth (h : Walk M x y n) {u} (l : M.le x u) :
    ∃ v, Walk M u v n ∧ M.le y v := by
  induction h generalizing u with
  | nil => exact ⟨_,.nil _,l⟩
  | next e _ ih =>
    obtain ⟨w,r,t⟩ := M.forth e l
    obtain ⟨v,k,s⟩ := ih t
    exact ⟨v,.next r k,s⟩
theorem back (h : Walk M x y n) {v} (l : M.le y v) :
    ∃ u, Walk M u v n ∧ M.le x u := by
  induction h generalizing v with
  | nil => exact ⟨_,.nil _,l⟩
  | next e _ ih =>
    obtain ⟨w,k,s⟩ := ih l
    obtain ⟨u,r,t⟩ := M.back e s
    exact ⟨u,.next r k,t⟩
end Walk

def stairs (M : Model α) : Model (Alphabet α) where
  W := Nat × M.W
  le x y := x.1 = y.1 ∧ M.le x.2 y.2
  R x y := ∃ k, y.1 = x.1+k ∧ Walk M x.2 y.2 k
  V p x := Sum.elim (fun q => M.V q x.2) (fun i => x.1 = i) p
  refl x := ⟨rfl,M.refl _⟩
  trans s t := ⟨s.1.trans t.1,M.trans s.2 t.2⟩
  mono := by
    intro p x y h v
    cases p with
    | inl q => exact M.mono h.2 v
    | inr i => exact h.1.symm.trans v
  forth := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ ⟨n,rfl,h⟩ ⟨rfl,l⟩
    obtain ⟨v,s,w⟩ := h.forth l
    exact ⟨(i+n,v),⟨n,rfl,s⟩,rfl,w⟩
  back := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ ⟨n,rfl,h⟩ ⟨rfl,l⟩
    obtain ⟨v,s,w⟩ := h.back l
    exact ⟨(i,v),⟨n,rfl,s⟩,rfl,w⟩

theorem stairs_s4 (M : Model α) : Fits .s4 (stairs M) := by
  constructor
  · rintro x y z ⟨n,p,h⟩ ⟨m,q,k⟩
    exact ⟨n+m,by rw [q,p,Nat.add_assoc],h.add k⟩
  · exact fun x => ⟨0,rfl,.nil _⟩

theorem stairs_truth (M : Model α) (a : F α) (i : Nat) (x : M.W) :
    (stairs M).sat (guard i a) (i,x) ↔ M.sat a x := by
  induction a generalizing i x with
  | atom _ | bot => exact Iff.rfl
  | conj a b ia ib => exact and_congr (ia i x) (ib i x)
  | disj a b ia ib => exact or_congr (ia i x) (ib i x)
  | impl a b ia ib =>
    constructor
    · exact fun h y l p => (ib i y).mp (h (i,y) ⟨rfl,l⟩ ((ia i y).mpr p))
    · rintro h ⟨j,y⟩ ⟨rfl,l⟩ p
      exact (ib i y).mpr (h y l ((ia i y).mp p))
  | box a ia =>
    constructor
    · intro h y l z r
      exact (ia (i+1) z).mp (h (i,y) ⟨rfl,l⟩ (i+1,z) ⟨1,rfl,.next r (.nil _)⟩
        (i+1,z) ⟨rfl,M.refl _⟩ rfl)
    · rintro h ⟨j,y⟩ ⟨rfl,l⟩ ⟨k,z⟩ ⟨n,rfl,r⟩ ⟨m,v⟩ ⟨rfl,q⟩ t
      change i+n = i+1 at t
      have : n = 1 := Nat.add_left_cancel t
      subst n
      exact (ia (i+1) v).mpr (M.persist a q (h y l z r.one))
  | dia a ia =>
    constructor
    · rintro ⟨⟨j,y⟩,⟨n,rfl,r⟩,t,p⟩
      change i+n = i+1 at t
      have : n = 1 := Nat.add_left_cancel t
      subst n
      exact ⟨y,r.one,(ia (i+1) y).mp p⟩
    · rintro ⟨y,r,p⟩
      exact ⟨(i+1,y),⟨1,rfl,.next r (.nil _)⟩,rfl,(ia (i+1) y).mpr p⟩

/-- Lemma 9.1 for all three choices of target. -/
theorem level_guards (L : Logic) (a : F α) : Valid .k a ↔ Valid L (guard 0 a) := by
  constructor
  · intro h N _ x
    exact (filtered_truth N a 0 x).mp (h (filtered N) trivial (0,x))
  · intro h M _ x
    have hs : Fits L (stairs M) := by
      cases L with
      | k => trivial
      | k4 => exact (stairs_s4 M).1
      | s4 => exact stairs_s4 M
    exact (stairs_truth M a 0 x).mp (h (stairs M) hs (0,x))

end IK
