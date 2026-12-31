import IK.Copy
import IK.SelectOne
/-!
Reader attachment for §§6–7. The right component can already contain
lower-rank calls. A bounded map from the cone identifies the points to
which we draw the new edges. No old tag is present on that image.
-/
namespace IK.Reader
open F
variable {α β : Type}

inductive Name (α β : Type) where
 | old (p : α)
 | data (p : α)
 | mark (p : β)
 | tag
 | tau

abbrev K : F (Name α β) := atom .tag
abbrev T : F (Name α β) := atom .tau

/-- All modalities of an old formula are guarded by existing tags. -/
inductive Guarded : F α → Prop
 | letter (p : α) : Guarded (atom p)
 | ff : Guarded bot
 | both {a b} : Guarded a → Guarded b → Guarded (conj a b)
 | either {a b} : Guarded a → Guarded b → Guarded (disj a b)
 | arrow {a b} : Guarded a → Guarded b → Guarded (impl a b)
 | all (p : α) {a} : Guarded a → Guarded (box (impl (atom p) a))
 | some (p : α) {a} : Guarded a → Guarded (dia (conj (atom p) a))

structure Bridge (M : Model α) (w : M.W) (N : Model (Name α β)) where
  put : ∀ x, M.le w x → N.W
  up : ∀ {x y} (e : M.le w x) (t : M.le x y), N.le (put x e) (put y (M.trans e t))
  back : ∀ {x z} (e : M.le w x), N.le (put x e) z →
    ∃ y, ∃ t : M.le x y, put y (M.trans e t) = z
  tagged : ∀ x e, N.V .tag (put x e)
  fresh : ∀ p x e, ¬N.V (.old p) (put x e)
  copied : ∀ p x e, N.V (.data p) (put x e) ↔ M.V p x

namespace Bridge
variable {M : Model α} {w : M.W} {N : Model (Name α β)} (b : Bridge M w N)

def le (M : Model α) (N : Model (Name α β)) : M.W ⊕ N.W → M.W ⊕ N.W → Prop
 | .inl x,.inl y => M.le x y
 | .inr x,.inr y => N.le x y
 | _,_ => False
def rel : M.W ⊕ N.W → M.W ⊕ N.W → Prop
 | .inl x,.inl y => M.R x y
 | .inl x,.inr y => ∃ e, b.put x e = y
 | .inr x,.inr y => N.R x y
 | _,_ => False
def vals (M : Model α) (N : Model (Name α β)) : Name α β → M.W ⊕ N.W → Prop
 | .old p,.inl x => M.V p x
 | _,.inl _ => False
 | p,.inr y => N.V p y

def attach : Model (Name α β) where
  W := M.W ⊕ N.W
  le := le M N
  R := rel b
  V := vals M N
  refl := by rintro (x|x); exact M.refl x; exact N.refl x
  trans := by
    rintro (x|x) (y|y) (z|z) l t <;> simp only [le] at * <;>
      first | contradiction | exact M.trans l t | exact N.trans l t
  mono := by
    rintro p (x|x) (y|y) l t <;> simp only [le] at l <;> try contradiction
    · cases p <;> first | exact M.mono l t | exact False.elim t
    · cases p <;> exact N.mono l t
  forth := by
    rintro (x|x) (y|y) (z|z) r t <;> simp only [le,rel] at r t <;> try contradiction
    · obtain ⟨v,h,j⟩ := M.forth r t
      exact ⟨.inl v,h,j⟩
    · obtain ⟨e,rfl⟩ := r
      exact ⟨.inr _,⟨M.trans e t,rfl⟩,b.up e t⟩
    · obtain ⟨v,h,j⟩ := N.forth r t
      exact ⟨.inr v,h,j⟩
  back := by
    rintro (x|x) (y|y) (z|z) r t <;> simp only [le,rel] at r t <;> try contradiction
    · obtain ⟨v,h,j⟩ := M.back r t
      exact ⟨.inl v,h,j⟩
    · obtain ⟨e,rfl⟩ := r
      obtain ⟨u,h,j⟩ := b.back e t
      exact ⟨.inl u,⟨_,j⟩,h⟩
    · obtain ⟨v,h,j⟩ := N.back r t
      exact ⟨.inr v,h,j⟩

theorem right (a : F (Name α β)) (y : N.W) :
    b.attach.sat a (.inr y) ↔ N.sat a y := by
  induction a generalizing y with
  | atom p => cases p <;> exact Iff.rfl
  | bot => exact Iff.rfl
  | conj _ _ i j => exact and_congr (i _) (j _)
  | disj _ _ i j => exact or_congr (i _) (j _)
  | impl _ _ i j =>
    constructor
    · exact fun f z t v => (j z).mp (f (.inr z) t ((i z).mpr v))
    · rintro f (z|z) l v
      · exact False.elim l
      · exact (j z).mpr (f z l ((i z).mp v))
  | box _ i =>
    constructor
    · exact fun f z t u r => (i u).mp (f (.inr z) t (.inr u) r)
    · rintro f (z|z) t (u|u) r <;> first | exact False.elim t | exact False.elim r |
        exact (i u).mpr (f z t u r)
  | dia _ i =>
    constructor
    · rintro ⟨(z|z),r,v⟩
      · exact False.elim r
      · exact ⟨z,r,(i z).mp v⟩
    · rintro ⟨z,r,v⟩
      exact ⟨.inr z,r,(i z).mpr v⟩

theorem preserve {a : F α} (g : Guarded a) (x : M.W) :
    b.attach.sat (a.rename Name.old) (.inl x) ↔ M.sat a x := by
  induction g generalizing x with
  | letter | ff => exact Iff.rfl
  | both _ _ i j => exact and_congr (i _) (j _)
  | either _ _ i j => exact or_congr (i _) (j _)
  | arrow _ _ i j =>
    constructor
    · exact fun h y t v => (j y).mp (h (.inl y) t ((i y).mpr v))
    · rintro h (y|y) t v
      · exact (j y).mpr (h y t ((i y).mp v))
      · exact False.elim t
  | all p _ i =>
    constructor
    · exact fun h y t z r u e v => (i u).mp (h (.inl y) t (.inl z) r (.inl u) e v)
    · rintro h (y|y) t (z|z) r (u|u) e v <;> try exact False.elim t
      · exact (i u).mpr (h y t z r u e v)
      · exact False.elim e
      · exact False.elim e
      · obtain ⟨a,rfl⟩ := r
        obtain ⟨j,l,rfl⟩ := b.back a e
        exact (b.fresh p j _ v).elim
  | some p _ i =>
    constructor
    · rintro ⟨(y|y),r,v,z⟩
      · exact ⟨y,r,v,(i y).mp z⟩
      · obtain ⟨e,rfl⟩ := r
        exact (b.fresh p x e v).elim
    · rintro ⟨y,r,v,z⟩; exact ⟨.inl y,r,v,(i y).mpr z⟩

theorem toTarget (p : α) :
    b.attach.sat (impl (atom (.old p)) (box (impl K (atom (.data p))))) (.inl w) := by
  rintro (x|x) l h (y|y) t (z|z) r (u|u) e v <;>
    first | exact False.elim l | exact False.elim t | exact False.elim e | exact False.elim v | skip
  obtain ⟨a,rfl⟩ := r
  obtain ⟨q,g,rfl⟩ := b.back a e
  exact (b.copied p _ _).mpr (M.mono (M.trans t g) h)

theorem toSource (p : α) :
    b.attach.sat (impl (dia (conj K (atom (.data p)))) (atom (.old p))) (.inl w) := by
  rintro (x|x) l ⟨(y|y),r,v,h⟩ <;> first | exact False.elim l | exact False.elim v | skip
  obtain ⟨e,rfl⟩ := r
  exact (b.copied p _ _).mp h

theorem transfer {a : F α} (z : a.md = 0) {x : M.W} (e : M.le w x) :
    N.sat (a.rename Name.data) (b.put x e) ↔ M.sat a x := by
  have g : Guarded a := by
    clear e
    induction a with
    | atom => exact .letter _
    | bot => exact .ff
    | conj _ _ i j | disj _ _ i j | impl _ _ i j =>
      simp only [md] at z
      constructor; exact i (by omega); exact j (by omega)
    | box | dia => contradiction
  exact (b.right _ _).symm.trans ((copy_letters b.attach (.inl w) K _ _ b.toTarget b.toSource
    a z (x:=.inl x) (y:=.inr (b.put x e)) e ⟨e,rfl⟩ (b.tagged x e)).symm.trans (b.preserve g x))

end Bridge
end IK.Reader
