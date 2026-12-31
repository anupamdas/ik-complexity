import IK.Polarity
/-!
Semantic separation and amalgamation for the signs in the IPL round test.
Worlds are truth sets of actual model points. Signed compactness gives
the two extension properties; the construction does not use a calculus.
-/
namespace IK.Polarity
open F Round IPC
variable {α β : Type} {S : List (F α)}

/-- We record the whole truth set so that finite tests need no depth
hypotheses. The truth lemmas for the combined model use the depth-zero
fragment only. -/
def truths (M : Model β) (x : M.W) : Theory β := fun a => M.sat a x

def Realized (t : Theory β) : Prop := ∃ M : Model β, ∃ x, truths M x = t

def adjoin (t : Theory β) (a : F β) : Theory β := fun b => b = a ∨ t b
def singletonT (a : F β) : Theory β := adjoin (fun _ => False) a
def unionT (t u : Theory β) : Theory β := fun a => t a ∨ u a
def Entails (t : Theory β) (a : F β) : Prop :=
  ∀ M : Model β, ∀ x, Ext t (truths M x) → M.sat a x

section
variable {t u v : Theory β} {a b : F β}

theorem singleton_ent (h : Entails (singletonT a) b) : Ent a b := by
  intro M x e
  apply h M x
  rintro _ (rfl|f)
  · exact e
  · contradiction

theorem counterpoint (h : ¬ Entails t a) :
    ∃ r, Realized r ∧ Ext t r ∧ ¬r a := by
  apply Classical.byContradiction
  intro n
  apply h
  intro M x j
  exact Classical.byContradiction fun g => n ⟨_,⟨M,x,rfl⟩,j,g⟩

namespace Realized
variable (p : Realized t)
include p

theorem falsehood : ¬ t bot := by obtain ⟨M,x,rfl⟩ := p; exact id
theorem tt : t top := by obtain ⟨M,x,rfl⟩ := p; exact M.always
theorem pair (g : t a) (h : t b) : t (conj a b) := by
  obtain ⟨M,x,rfl⟩ := p; exact ⟨g,h⟩
theorem fst (g : t (conj a b)) : t a := by obtain ⟨M,x,rfl⟩ := p; exact g.1
theorem snd (g : t (conj a b)) : t b := by obtain ⟨M,x,rfl⟩ := p; exact g.2
theorem split (g : t (disj a b)) : t a ∨ t b := by obtain ⟨M,x,rfl⟩ := p; exact g
theorem left (g : t a) : t (disj a b) := by obtain ⟨M,x,rfl⟩ := p; exact Or.inl g
theorem right (h : t b) : t (disj a b) := by obtain ⟨M,x,rfl⟩ := p; exact Or.inr h
theorem mp (g : t (impl a b)) (h : t a) : t b := by
  obtain ⟨M,x,rfl⟩ := p; exact g x (M.refl x) h
theorem curry (g : Entails (adjoin t a) b) : t (impl a b) := by
  obtain ⟨M,x,rfl⟩ := p
  intro y l e
  apply g M y
  rintro c (rfl|h)
  · exact e
  · exact M.persist c l h
end Realized

/-- Finite subfamilies can be combined into one formula to force and
one to refute. The fixed positive requirements in t are carried unchanged. -/
theorem compact_two
    (z : u top) (both : ∀ {a b}, u a → u b → u (conj a b))
    (f : v bot) (either : ∀ {a b}, v a → v b → v (disj a b))
    (h : ∀ a b, u a → v b → ∃ r, Realized r ∧ Ext t r ∧ r a ∧ ¬ r b) :
    ∃ r, Realized r ∧ Ext t r ∧ Ext u r ∧ ∀ b, v b → ¬ r b := by
  let I := Subtype t ⊕ Subtype u ⊕ Subtype v
  let A : I → F β := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  let B : I → Prop := Sum.elim (fun _ => True) (Sum.elim (fun _ => True) (fun _ => False))
  have small (l : List I) : ∃ a b, u a ∧ v b ∧
      ∀ r, Realized r → Ext t r → r a → ¬r b → ∀ i ∈ l, (r (A i) ↔ B i) := by
    induction l with
    | nil => exact ⟨_,_,z,f,by simp⟩
    | cons i l ih =>
      obtain ⟨a,b,m,n,g⟩ := ih
      rcases i with c|c|c
      · refine ⟨_,_,m,n,fun r p j d e => List.forall_mem_cons.mpr
          ⟨iff_of_true (j _ c.property) trivial,g r p j d e⟩⟩
      · refine ⟨_,_,both c.property m,n,fun r p j d e => List.forall_mem_cons.mpr
          ⟨iff_of_true (p.fst d) trivial,g r p j (p.snd d) e⟩⟩
      · refine ⟨_,_,m,either c.property n,fun r p j d e => List.forall_mem_cons.mpr
          ⟨iff_of_false (fun w => e (p.left w)) id,g r p j d (fun w => e (p.right w))⟩⟩
  have sat (l : List I) : ∃ M : Model β, ∃ x, ∀ i ∈ l, (M.sat (A i) x ↔ B i) := by
    obtain ⟨a,b,m,n,g⟩ := small l
    obtain ⟨r,p,j,d,e⟩ := h a b m n
    have q := g r p j d e
    obtain ⟨M,x,rfl⟩ := p
    exact ⟨M,x,q⟩
  obtain ⟨M,x,g⟩ := compactSigns A B sat
  exact ⟨_,⟨M,x,rfl⟩,fun a m => (g (.inl ⟨a,m⟩)).mpr trivial,
    fun a m => (g (.inr (.inl ⟨a,m⟩))).mpr trivial,
    fun b n => (g (.inr (.inr ⟨b,n⟩))).mp⟩

def Compatible (t v : Theory β) := ∀ b, v b → ¬Entails t b

theorem separate (h : Compatible t v) (f : v bot)
    (either : ∀ {a b}, v a → v b → v (disj a b)) :
    ∃ r, Realized r ∧ Ext t r ∧ ∀ b, v b → ¬r b := by
  let allTrue : Theory β := fun a => ∀ M : Model β, ∀ x, M.sat a x
  have m : allTrue top := fun M _ => M.always
  have j {a b} (d : allTrue a) (e : allTrue b) : allTrue (conj a b) :=
    fun M x => ⟨d M x,e M x⟩
  have g : ∀ a b, allTrue a → v b → ∃ r, Realized r ∧ Ext t r ∧ r a ∧ ¬ r b := by
    intro a b d e
    obtain ⟨r,p,i,n⟩ := counterpoint (h b e)
    obtain ⟨M,x,rfl⟩ := p
    exact ⟨_,⟨M,x,rfl⟩,i,d M x,n⟩
  obtain ⟨r,p,i,_,n⟩ := compact_two m j f either g
  exact ⟨r,p,i,n⟩

theorem compress (z : u top) (both : ∀ {a b}, u a → u b → u (conj a b))
    (h : Entails (unionT t u) b) : ∃ a, u a ∧ Entails (adjoin t a) b := by
  apply Classical.byContradiction
  intro no
  let v : Theory β := fun c => Ent c b
  have f : v bot := fun _ _ e => e.elim
  have j {c d} (m : v c) (n : v d) : v (disj c d) :=
    fun M x e => Or.elim e (m M x) (n M x)
  have g : ∀ a c, u a → v c → ∃ r, Realized r ∧ Ext t r ∧ r a ∧ ¬ r c := by
    intro a c m n
    obtain ⟨r,p,i,d⟩ := counterpoint (t:=adjoin t a) (a:=b) (fun k => no ⟨a,m,k⟩)
    obtain ⟨M,x,rfl⟩ := p
    exact ⟨_,⟨M,x,rfl⟩,fun w k => i w (.inr k),i _ (.inl rfl),fun e => d (n M x e)⟩
  obtain ⟨r,p,i,k,n⟩ := compact_two z both f j g
  obtain ⟨M,x,rfl⟩ := p
  exact n b (fun _ _ => id) (h M x (fun a e => Or.elim e (i a) (k a)))
end

abbrev L (α : Type) := Theory (F α)
abbrev R (α : Type) := Theory (Both α)
variable {x x' : L α} {y y' : R α} {a b : F (F α)} {s : Bool}

theorem depth (t : Signed S s a) : a.md = 0 := by
  induction t with
  | tt | ff | bx | dm => rfl
  | both _ _ i j | either _ _ i j | arrow _ _ i j => simp [md,i,j]

def PosR (S : List (F α)) (x : L α) : R α :=
  fun b => ∃ a, Signed S true a ∧ x a ∧ b = leftF a
def NegL (S : List (F α)) (y : R α) : L α :=
  fun b => Signed S false b ∧ y (leftF b)
def NoPosL (S : List (F α)) (y : R α) : L α :=
  fun b => Signed S true b ∧ ¬y (leftF b)
def NoNegR (S : List (F α)) (x : L α) : R α :=
  fun b => ∃ a, Signed S false a ∧ ¬x a ∧ b = leftF a

structure Rel (S : List (F α)) (x : L α) (y : R α) : Prop where
  pos : ∀ {a}, Signed S true a → x a → y (leftF a)
  neg : ∀ {a}, Signed S false a → y (leftF a) → x a

theorem supplyL (q : Realized y) (G : L α) (s : Compatible G (NoPosL S y)) :
    ∃ x, Realized x ∧ Ext G x ∧ ∀ {a}, Signed S true a → x a → y (leftF a) := by
  have j {a b} (g : NoPosL S y a) (h : NoPosL S y b) : NoPosL S y (disj a b) :=
    ⟨.either g.1 h.1,fun t => (q.split (a:=leftF a) (b:=leftF b) t).elim g.2 h.2⟩
  obtain ⟨x,p,t,v⟩ := separate s ⟨.ff _,q.falsehood⟩ j
  exact ⟨x,p,t,fun m b => Classical.byContradiction fun n => v _ ⟨m,n⟩ b⟩

theorem supplyR (p : Realized x) (G : R α) (s : Compatible G (NoNegR S x)) :
    ∃ y, Realized y ∧ Ext G y ∧ ∀ {a}, Signed S false a → y (leftF a) → x a := by
  have j {a b} (g : NoNegR S x a) (h : NoNegR S x b) : NoNegR S x (disj a b) := by
    obtain ⟨_,i,n,rfl⟩ := g
    obtain ⟨_,k,l,rfl⟩ := h
    exact ⟨_,.either i k,fun z => (p.split z).elim n l,rfl⟩
  obtain ⟨y,q,t,v⟩ := separate s ⟨_,.ff _,p.falsehood,rfl⟩ j
  exact ⟨y,q,t,fun m b => Classical.byContradiction fun n => v _ ⟨_,m,n,rfl⟩ b⟩

theorem extendL (p : Realized x) (q : Realized y)
    (u : ∀ {a}, Signed S true a → x a → y (leftF a)) :
    ∃ v, Realized v ∧ Ext x v ∧ Rel S v y := by
  have t : Compatible (unionT x (NegL S y)) (NoPosL S y) := by
    rintro a ⟨e,n⟩ d
    have j {a b} (f : NegL S y a) (g : NegL S y b) : NegL S y (conj a b) :=
      ⟨.both f.1 g.1,q.pair f.2 g.2⟩
    obtain ⟨b,⟨k,w⟩,r⟩ := compress ⟨.tt _,q.tt⟩ j d
    exact n (q.mp (a:=leftF b) (u (.arrow k e) (p.curry r)) w)
  obtain ⟨v,f,k,g⟩ := supplyL q _ t
  exact ⟨v,f,fun _ a => k _ (.inl a),g,fun m h => k _ (.inr ⟨m,h⟩)⟩

theorem extendR (p : Realized x) (q : Realized y)
    (u : ∀ {a}, Signed S false a → y (leftF a) → x a) :
    ∃ v, Realized v ∧ Ext y v ∧ Rel S x v := by
  have t : Compatible (unionT y (PosR S x)) (NoNegR S x) := by
    rintro _ ⟨a,e,n,rfl⟩ d
    have j {a b} (f : PosR S x a) (g : PosR S x b) : PosR S x (conj a b) := by
      obtain ⟨_,i,s,rfl⟩ := f
      obtain ⟨_,k,l,rfl⟩ := g
      exact ⟨_,.both i k,p.pair s l,rfl⟩
    obtain ⟨_,⟨b,k,w,rfl⟩,r⟩ := compress ⟨_,.tt _,p.tt,rfl⟩ j d
    exact n (p.mp (u (.arrow k e) (q.curry r)) w)
  obtain ⟨v,f,k,g⟩ := supplyR p _ t
  exact ⟨v,f,fun _ a => k _ (.inl a),fun m h => k _ (.inr ⟨_,m,h,rfl⟩),g⟩

structure Point (S : List (F α)) where
  x : L α
  y : R α
  p : Realized x
  q : Realized y
  path : Rel S x y

def combined (S : List (F α)) : Model (Both α) where
  W := Point S
  V i t := Sum.elim (fun a => t.x (atom a)) (fun b => t.y (atom (.inr b))) i
  le t v := Ext t.x v.x ∧ Ext t.y v.y
  R _ _ := False
  refl _ := ⟨ext_self _,ext_self _⟩
  trans u v := ⟨ext_trans u.1 v.1,ext_trans u.2 v.2⟩
  mono := by
    intro i t v l h
    cases i
    · exact l.1 _ h
    · exact l.2 _ h
  forth h := h.elim
  back h := h.elim

theorem liftR (z : Point S) (q : Realized y) (e : Ext z.y y) :
    ∃ v : Point S, (combined S).le z v ∧ v.y = y := by
  obtain ⟨x,p,l,t⟩ := extendL z.p q (fun m h => e _ (z.path.pos m h))
  exact ⟨⟨x,y,p,q,t⟩,⟨l,e⟩,rfl⟩
theorem liftL (z : Point S) (p : Realized x) (e : Ext z.x x) :
    ∃ v : Point S, (combined S).le z v ∧ v.x = x := by
  obtain ⟨y,q,l,t⟩ := extendR p z.q (fun m h => e _ (z.path.neg m h))
  exact ⟨⟨x,y,p,q,t⟩,⟨e,l⟩,rfl⟩

theorem truthL (z : Point S) (t : a.md = 0) : (X (combined S)).sat a z ↔ z.x a := by
  induction a generalizing z with
  | atom => exact Iff.rfl
  | bot => exact iff_of_false id z.p.falsehood
  | box | dia => simp [md] at t
  | conj a b i j | disj a b i j =>
    simp only [md] at t
    rw [Model.sat,i z (by omega),j z (by omega)]
    first
    | exact ⟨fun h => z.p.pair h.1 h.2,fun h => ⟨z.p.fst h,z.p.snd h⟩⟩
    | exact ⟨fun h => h.elim z.p.left z.p.right,fun h => z.p.split h⟩
  | impl a b i j =>
    simp only [md] at t
    constructor
    · intro u
      apply z.p.curry
      apply Classical.byContradiction
      intro f
      obtain ⟨T,p,g,h⟩ := counterpoint f
      obtain ⟨v,r,l⟩ := liftL z p (fun _ m => g _ (.inr m))
      rw [← l] at g h
      exact h ((j v (by omega)).mp (u v r ((i v (by omega)).mpr (g _ (.inl rfl)))))
    · intro u v l h
      exact (j v (by omega)).mpr (v.p.mp (l.1 _ u) ((i v (by omega)).mp h))

theorem truthR (z : Point S) (t : a.md = 0) : (combined S).sat (rightF a) z ↔ z.y (rightF a) := by
  induction a generalizing z with
  | atom => exact Iff.rfl
  | bot => exact iff_of_false id z.q.falsehood
  | box | dia => simp [md] at t
  | conj a b i j =>
    simp only [md] at t
    exact (and_congr (i z (by omega)) (j z (by omega))).trans
      ⟨fun h => z.q.pair h.1 h.2,fun h =>
        ⟨z.q.fst (a:=rightF a) (b:=rightF b) h,z.q.snd (a:=rightF a) (b:=rightF b) h⟩⟩
  | disj a b i j =>
    simp only [md] at t
    exact (or_congr (i z (by omega)) (j z (by omega))).trans
      ⟨fun h => h.elim z.q.left z.q.right,fun h => z.q.split (a:=rightF a) (b:=rightF b) h⟩
  | impl a b i j =>
    simp only [md] at t
    constructor
    · intro u
      apply z.q.curry (a:=rightF a) (b:=rightF b)
      apply Classical.byContradiction
      intro f
      obtain ⟨T,p,g,h⟩ := counterpoint f
      obtain ⟨v,r,l⟩ := liftR z p (fun _ m => g _ (.inr m))
      rw [← l] at g h
      exact h ((j v (by omega)).mp (u v r ((i v (by omega)).mpr (g _ (.inl rfl)))))
    · intro u v l h
      exact (j v (by omega)).mpr (v.q.mp (l.2 _ u) ((i v (by omega)).mp h))

end IK.Polarity
