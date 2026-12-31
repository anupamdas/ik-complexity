import IK.ProofRestoreTests
/-! Construction of successively more accurate replacements. The
semantic invariant includes agreement on all groups already treated. -/
namespace IK.Lifting
open F IPC Types Round
variable {α : Type} {K : Frame} {x y : K.W} {S : List (F α)}
  {A B C : Tuple K α} {P : Pitts (F α)} {s t k l D j : Nat} {a : F α} {f : Change α}
  {c g : Pure (F α)} {d : F α → Nat}

def Inherited (S : List (F α)) (g : Pure (F α)) :=
  ∀ {K : Frame} {A B : Tuple K α} {x}, Mixed S A B x → A.atF g.val x → B.atF g.val x

def Under (P : Pitts (F α)) (S : List (F α)) (k s : Nat) (g c : Pure (F α)) :=
  ∀ {K : Frame} {A : Tuple K α} {x}, Stage P S k A x →
    A.atF g.val x → A.atF c.val x → Stage P S s A x

structure Fixed (P : Pitts (F α)) (S : List (F α)) (d : F α → Nat)
    (s j : Nat) (c : Pure (F α)) (A B : Tuple K α) (x : K.W) : Prop where
  order : Mixed S A B x
  same : ∀ y, K.le x y → A.atF c.val y → Mixed S B A y
  good : Stage P S s B x
  groups : ∀ y, K.le x y → ∀ a ∈ S, Modal a → d a ≤ j → (A.v a y ↔ B.v a y)

def Repair (P : Pitts (F α)) (S : List (F α)) (d : F α → Nat) (k s j : Nat)
    (g c : Pure (F α)) (f : Change α) :=
  ∀ {K : Frame} {A : Tuple K α} {x}, Stage P S (k+j) A x → A.atF g.val x →
    Fixed P S d s j c A (A.inst f) x

structure Lifts (P : Pitts (F α)) (S : List (F α)) (d : F α → Nat)
    (l D : Nat) (g c : Pure (F α)) : Prop where
  box : ∀ {K : Frame} {A B C : Tuple K α} {x j a}, j < D → A.atF g.val x →
    Stage P S l A x → Stage P S l B x → Mixed S A B x → Fixed P S d l j c B C x →
    box a ∈ S → d (box a) ≤ j+1 → AllOrd S A C x a → AllOrd S A B x a
  dia : ∀ {K : Frame} {A B C : Tuple K α} {x j a}, j < D → A.atF g.val x →
    Stage P S l A x → Stage P S l B x → Mixed S A B x → Fixed P S d l j c B C x →
    dia a ∈ S → d (dia a) ≤ j+1 → SomeOrd S A B x a → SomeOrd S A C x a

theorem Fixed.old (h : Fixed P S d s j c A B x) (q : l ≤ s) : Fixed P S d l j c A B x :=
  ⟨h.order,h.same,h.good.old q,h.groups⟩

def first (c : Pure (F α)) : Change α
  | box a => ⟨impl c.val (atom (box a)),by simp [md,c.property]⟩
  | dia a => ⟨conj c.val (atom (dia a)),by simp [md,c.property]⟩
  | i => ⟨atom i,rfl⟩

theorem first_order (A : Tuple K α) (c : Pure (F α)) (x : K.W) :
    Mixed S A (A.inst (first c)) x :=
  mixed (fun _ _ _ _ t _ l _ => A.mono l t) (fun _ _ _ _ t => t.2)

theorem first_same (h : A.atF c.val x) : Mixed S (A.inst (first c)) A x :=
  mixed (fun y l _ _ t => t y (K.refl _) (A.model.persist _ l h))
    (fun _ l _ _ t => ⟨A.model.persist _ l h,t⟩)

theorem first_repair (z : ∀ a ∈ S, Modal a → 0 < d a) (u : Under P S k s g c) :
    Repair P S d k s 0 g c (first c) := by
  intro K A x e h
  have o : Mixed S A (A.inst (first c)) x := first_order A c x
  refine ⟨o,fun _ _ t => first_same t,stage ?_ ?_,fun _ _ a m q l => ((Nat.not_le_of_lt (z a m q)) l).elim⟩
  · intro r hr y l a m v w b t
    have j := K.trans l b
    exact (u (e.more j) (A.model.persist _ j h) t).bx hr m
      ((first_same t).up ((A.inst (first c)).model.persist _ b v))
  · intro r hr y l a m v
    exact (first_same (c:=c) v.1).down ((u (e.more l) (A.model.persist _ l h) v.1).dm hr m v.2)

def next (P : Pitts (F α)) (S : List (F α)) (t : Nat) (c : Pure (F α)) (f : Change α) : Change α
  | box a => ⟨conj (first c (box a)).val (I P S t f a),
      by rw [md,(first c (box a)).property,i_md]; rfl⟩
  | dia a => ⟨disj (first c (dia a)).val (N P S t f a),
      by rw [md,(first c (dia a)).property,n_md]; rfl⟩
  | i => ⟨atom i,rfl⟩

theorem next_order (A : Tuple K α) (x : K.W) :
    Mixed S A (A.inst (next P S t c f)) x := by
  apply mixed
  · intro y l a m v
    refine ⟨(first_order A c y).bx m v,?_⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨L,p,w,B,u,j,_,_,e,b⟩ := needI (P:=P) (S:=S) (s:=t) (f:=f) (a:=a) (A:=A) no
    exact b (e.bx m (A.mono j v))
  · intro y l a m v
    rcases v with v|v
    · exact (first_order A c y).dm m v
    · obtain ⟨L,p,w,B,u,rfl,_,_,e,b⟩ := haveN (P:=P) (S:=S) (s:=t) (f:=f) (a:=a) (A:=A) v
      exact e.dm m b

theorem next_first (A : Tuple K α) (x : K.W) :
    Mixed S (A.inst (next P S t c f)) (A.inst (first c)) x :=
  mixed (fun _ _ _ _ v => v.1) (fun _ _ _ _ v => .inl v)

theorem next_same (h : A.atF c.val x) : Mixed S (A.inst (next P S t c f)) A x :=
  (next_first A x).trans (first_same h)

theorem next_edge (h : Mixed S A B x) (e : Stage P S t B x) {u : Tuple K α}
    (b : Edge S A (newTarget B f u) x) :
    Edge S (A.inst (next P S t c f)) (newTarget B f u) x :=
  edge (fun _ l _ _ v => i_use v.2 (h.more l) (e.more l) (b.more l))
    (fun _ l _ _ v => .inr (n_give (h.more l) (e.more l) (b.more l) v))

theorem next_stage (ig : Inherited S g) (q : Repair P S d k s j g c f) (u : Under P S k s g c)
    (e : Stage P S (k+j+1) A x) (h : A.atF g.val x) :
    Stage P S s (A.inst (next P S (k+j) c f)) x := by
  let T := next P S (k+j) c f
  apply stage
  · intro r hr y l a m v
    refine ⟨?_,?_⟩
    · intro w b t
      have j' := K.trans l b
      exact (u ((e.more j').old (by omega)) (A.model.persist _ j' h) t).bx hr m
        ((next_same (P:=P) (t:=k+j) (f:=f) t).up ((A.inst T).model.persist _ b v))
    · apply Classical.byContradiction
      intro no
      obtain ⟨L,p,w,B,u',b,n,t,d',bad⟩ := needI (P:=P) (S:=S) (s:=k+j) (f:=f) (a:=a) (A:=A) no
      have z := next_edge (c:=c) n t d'
      have s' := replaceStage (q t (ig n ((A.lift p _ g.property _).mpr
          (A.model.persist _ (K.trans l b) h)))).good u'
      have v' := ((A.inst T).lift p _ udepth w).mpr ((A.inst T).model.persist _ b v)
      rw [Val.inst_pull] at v'
      exact bad ⟨z.use (s'.old (by omega)) v',s'.bx hr m (z.order.up v')⟩
  · intro r hr y l a m v
    rcases v with v|v
    · exact (next_same (c:=c) v.1).down
        ((u ((e.more l).old (by omega)) (A.model.persist _ l h) v.1).dm hr m v.2)
    · obtain ⟨L,p,w,B,u',rfl,n,t,d',b⟩ := haveN (P:=P) (S:=S) (s:=k+j) (f:=f) (a:=a) (A:=A) v
      have z := next_edge (c:=c) n t d'
      have s' := replaceStage (q t (ig n ((A.lift p _ g.property _).mpr (A.model.persist _ l h)))).good u'
      apply ((A.inst T).lift p _ vdepth w).mp
      rw [Val.inst_pull]
      exact b.elim (z.give (s'.old (by omega))) (fun v => z.order.down (s'.dm hr m v))

end IK.Lifting
