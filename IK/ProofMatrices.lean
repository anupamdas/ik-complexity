import IK.ProofHeight
/-! Reduction of the lifting condition to preservation of edges.
Group numbers are modal depths. -/
namespace IK.Lifting
open F IPC Types Round Stock
variable {α : Type} {K L : Frame} {x y : K.W} {S H : List (F α)}
  {A B C : Tuple K α} {P : Pitts (F α)} {s t l D j : Nat} {a : F α}
  {c : Pure (F α)}

def Ordinary (A B : Tuple K α) (x : K.W) :=
  ∀ y, K.le x y → ∀ i, A.v (atom i) y ↔ B.v (atom i) y

def Agrees (S : List (F α)) (A B : Tuple K α) (x : K.W) (j : Nat) :=
  ∀ y, K.le x y → ∀ a ∈ S, Modal a → a.md ≤ j → (A.v a y ↔ B.v a y)

theorem agree_matrix (u : Ordinary A B x) (h : Agrees S A B x j) (sa : Scoped S a)
    (w : a.md ≤ j) : A.atF (sharp a) x ↔ B.atF (sharp a) x := by
  induction a generalizing x with
  | atom i => exact u x (K.refl _) i
  | bot => exact Iff.rfl
  | box | dia => exact h x (K.refl _) _ sa trivial w
  | conj a b i k | disj a b i k | impl a b i k =>
    simp only [md] at w
    have r (y) (l : K.le x y) := i (x:=y) (fun _ z => u _ (K.trans l z))
      (fun _ z => h _ (K.trans l z)) sa.1 (by omega)
    have v (y) (l : K.le x y) := k (x:=y) (fun _ z => u _ (K.trans l z))
      (fun _ z => h _ (K.trans l z)) sa.2 (by omega)
    first
    | exact and_congr (r x (K.refl _)) (v x (K.refl _))
    | exact or_congr (r x (K.refl _)) (v x (K.refl _))
    | exact ⟨fun p y l t => (v y l).mp (p y l ((r y l).mpr t)),
        fun p y l t => (v y l).mpr (p y l ((r y l).mp t))⟩

theorem equal_matrix (u : Ordinary A B x) (h : Mixed S A B x) (g : Mixed S B A x)
    (sa : Scoped S a) : A.atF (sharp a) x ↔ B.atF (sharp a) x := by
  apply agree_matrix u _ sa (Nat.le_refl _)
  intro y l i m b _
  cases i with
  | box => exact ⟨(h.more l).bx m,(g.more l).bx m⟩
  | dia => exact ⟨(g.more l).dm m,(h.more l).dm m⟩
  | _ => contradiction

theorem Fixed.refresh (v : Fixed P S md 0 j c A B x) (p : Cover L K)
    {w} (r : K.le x (p.π w)) (u : Tuple L α) :
    Agrees S (replaceOrd (A.pull p) u) (replaceOrd (B.pull p) u) w j := by
  intro y l i m b h
  have t := v.groups _ (K.trans r (p.up l)) _ m b h
  cases i <;> first | exact t | contradiction

theorem refresh_ord (A B u : Tuple K α) (x : K.W) :
    Ordinary (replaceOrd A u) (replaceOrd B u) x := fun _ _ _ => Iff.rfl

def Depends (c : Pure (F α)) :=
  ∀ {K : Frame} (A u : Tuple K α) x, (replaceOrd A u).atF c.val x → A.atF c.val x

def Transfers (S : List (F α)) (c : Pure (F α)) :=
  ∀ {K : Frame} {A B C : Tuple K α} {x}, Ordinary B C x → Mixed S B C x →
    (∀ y, K.le x y → B.atF c.val y → Mixed S C B y) → Edge S A B x → Edge S A C x

theorem changeOrd (h : Mixed S A B x) (u : Tuple K α) :
    Mixed S (replaceOrd A u) (replaceOrd B u) x :=
  mixed (fun _ l _ m => (h.more l).bx m) (fun _ l _ m => (h.more l).dm m)

theorem transfers_under (v : Fixed P S md 0 j c B C x) (dc : Depends c)
    (t : Transfers S c) (p : Cover L K) {w} (r : K.le x (p.π w)) (u : Tuple L α)
    (e : Edge S (A.pull p) (replaceOrd (B.pull p) u) w) :
    Edge S (A.pull p) (replaceOrd (C.pull p) u) w := by
  apply t (refresh_ord _ _ _ _) (changeOrd (v.order.pull p r) u) _ e
  intro y l g
  have b := v.same _ (K.trans r (p.up l)) ((B.lift p _ c.property y).mp (dc _ _ _ g))
  exact changeOrd (b.pull p (K.refl _)) u

theorem matrix_lift (cl : Stock.Closed S) (dc : Depends c) (t : Transfers S c) :
    Lifts P S md 0 D (anyGuard α) c := by
  constructor
  · intro K A B C x j a _ _ _ _ _ h m w v L p y l u e
    have b := v L p y l u (transfers_under h dc t p l u e)
    exact (agree_matrix (refresh_ord _ _ _ _) (h.refresh p l u) (cl.boxes m)
      (Nat.le_of_succ_le_succ w)).mpr b
  · intro K A B C x j a _ _ _ _ _ h m w v
    obtain ⟨L,p,y,u,rfl,e,b⟩ := v
    exact ⟨L,p,y,u,rfl,transfers_under h dc t p (K.refl _) u e,
      (agree_matrix (refresh_ord _ _ _ _) (h.refresh p (K.refl _) u) (cl.diamonds m)
        (Nat.le_of_succ_le_succ w)).mp b⟩

def Inc (S : List (F α)) (a : F α) :=
  ∀ {K : Frame} {A B : Tuple K α} {x}, Ordinary A B x → Mixed S A B x →
    A.atF (sharp a) x → B.atF (sharp a) x

def Dec (S : List (F α)) (a : F α) :=
  ∀ {K : Frame} {A B : Tuple K α} {x}, Ordinary A B x → Mixed S A B x →
    B.atF (sharp a) x → A.atF (sharp a) x

def DoubleNeg (a : F α) := Ent (impl (impl (sharp a) bot) bot) (sharp a)

theorem monotone_transfers (bx : ∀ a, box a ∈ S → Inc S a) (dm : ∀ a, dia a ∈ S → Dec S a) :
    Transfers S (noneGuard α) := by
  intro K A B C x u h _ e
  apply edge
  · intro y l a m v
    have t := (e.more l).bx m v
    exact ⟨bx _ m (fun _ z => u _ (K.trans l z)) (h.more l) t.1,(h.more l).bx m t.2⟩
  · intro y l a m v
    exact (e.more l).dm m (v.imp (dm _ m (fun _ z => u _ (K.trans l z)) (h.more l)) ((h.more l).dm m))

theorem dense_choice (S : List (F α)) (A : Tuple K α) (x : K.W) :
    ∃ y, K.le x y ∧ A.atF (choiceF S).val y := by
  induction S generalizing x with
  | nil => exact ⟨x,K.refl _,choice_at.mpr (by simp)⟩
  | cons a t ih =>
    obtain ⟨y,l,g⟩ := ih x
    have r : ∃ z, K.le y z ∧ (A.v a z ∨ ∀ v, K.le z v → ¬ A.v a v) := by
      by_cases e : ∃ z, K.le y z ∧ A.v a z
      · obtain ⟨z,u,v⟩ := e; exact ⟨z,u,.inl v⟩
      · exact ⟨y,K.refl _,.inr (fun z u v => e ⟨z,u,v⟩)⟩
    obtain ⟨z,u,v⟩ := r
    refine ⟨z,K.trans l u,choice_at.mpr ?_⟩
    intro b m k
    rcases List.mem_cons.mp m with rfl|q
    · exact v
    · exact choice_at.mp (A.model.persist _ u g) b q k

theorem choice_depends : Depends (choiceF S) := by
  intro K A u x t
  apply choice_at.mpr
  intro a m b
  have g := choice_at.mp t _ m b
  cases a <;> first | exact g | contradiction

theorem stable_transfers (cl : Stock.Closed S) (bx : ∀ a, box a ∈ S → Inc S a ∨ DoubleNeg a)
    (dm : ∀ a, dia a ∈ S → Dec S a ∨ DoubleNeg a) :
    Transfers S (choiceF S) := by
  intro K A B C x u h t e
  have same (y) (l : K.le x y) (w : B.atF (choiceF S).val y) {a} (g : Scoped S a) :=
    equal_matrix (A:=B) (B:=C) (x:=y) (fun _ z => u _ (K.trans l z)) (h.more l) (t _ l w) g
  apply edge
  · intro y l a m v
    have b := (e.more l).bx m v
    refine ⟨?_,(h.more l).bx m b.2⟩
    rcases bx _ m with f|f
    · exact f (fun _ z => u _ (K.trans l z)) (h.more l) b.1
    · apply f C.model y
      intro z r n
      obtain ⟨w,j,g⟩ := dense_choice S B z
      exact n w j ((same w (K.trans l (K.trans r j)) g (cl.boxes m)).mp
        (B.model.persist _ (K.trans r j) b.1))
  · intro y l a m v
    apply (e.more l).dm m
    rcases v with v|v
    · left
      rcases dm _ m with f|f
      · exact f (fun _ z => u _ (K.trans l z)) (h.more l) v
      · apply f B.model y
        intro z r n
        obtain ⟨w,j,g⟩ := dense_choice S B z
        exact n w j ((same w (K.trans l (K.trans r j)) g (cl.diamonds m)).mpr
          (C.model.persist _ (K.trans r j) v))
    · exact .inr ((h.more l).dm m v)

end IK.Lifting
