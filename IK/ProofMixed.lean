import IK.ProofParameters
/-! The mixed order, edge relation and their interaction with the
stages. Quantification here ranges over arbitrary IPC frames. -/
namespace IK.Lifting
open F IPC Types Round
variable {α : Type} {K L : Frame} {x y : K.W} {S : List (F α)}
  {A B C : Tuple K α} {P : Pitts (F α)} {s t : Nat} {a : F α}

def Mixed (S : List (F α)) (A B : Tuple K α) (x : K.W) : Prop :=
  ∀ y, K.le x y → ∀ a ∈ S, Modal a →
    (pos a = true → A.v a y → B.v a y) ∧ (pos a ≠ true → B.v a y → A.v a y)

theorem Mixed.more (h : Mixed S A B x) (l : K.le x y) : Mixed S A B y :=
  fun _ e => h _ (K.trans l e)

theorem Mixed.pull (h : Mixed S A B x) (p : Cover L K) {u} (l : K.le x (p.π u)) :
    Mixed S (A.pull p) (B.pull p) u :=
  fun _ e => h _ (K.trans l (p.up e))

theorem Mixed.bx (h : Mixed S A B x) (m : box a ∈ S) : A.v (box a) x → B.v (box a) x :=
  (h x (K.refl _) _ m trivial).1 rfl

theorem Mixed.dm (h : Mixed S A B x) (m : dia a ∈ S) : B.v (dia a) x → A.v (dia a) x :=
  (h x (K.refl _) _ m trivial).2 Bool.false_ne_true

theorem mixed (u : ∀ y, K.le x y → ∀ a, box a ∈ S → A.v (box a) y → B.v (box a) y)
    (v : ∀ y, K.le x y → ∀ a, dia a ∈ S → B.v (dia a) y → A.v (dia a) y) :
    Mixed S A B x := by
  intro y l c m h
  cases c with
  | box a => exact ⟨fun _ => u y l _ m,fun t => (t rfl).elim⟩
  | dia a => exact ⟨fun t => (Bool.false_ne_true t).elim,fun _ => v y l _ m⟩
  | _ => contradiction

theorem Mixed.trans (h : Mixed S A B x) (g : Mixed S B C x) : Mixed S A C x :=
  mixed (fun _ l _ m v => (g.more l).bx m ((h.more l).bx m v))
    (fun _ l _ m v => (h.more l).dm m ((g.more l).dm m v))

def Edge (S : List (F α)) (A B : Tuple K α) (x : K.W) :=
  (A.pair B).atF (pairs true S) x

theorem Edge.more (h : Edge S A B x) (l : K.le x y) : Edge S A B y :=
  (A.pair B).model.persist _ l h

theorem Edge.bx (h : Edge S A B x) (m : box a ∈ S) (v : A.v (box a) x) :
    B.atF (sharp a) x ∧ B.v (box a) x := by
  have g : (A.pair B).atF (pairRule true (box a)) x :=
    (meet_sat ..).mp h _ (List.mem_map_of_mem m)
  have w := g x (K.refl _) v
  exact ⟨(rename_sat (A.pair B).model Sum.inr _ _).mp w.1,w.2⟩

theorem Edge.dm (h : Edge S A B x) (m : dia a ∈ S) (v : B.atF (sharp a) x ∨ B.v (dia a) x) :
    A.v (dia a) x := by
  have g : (A.pair B).atF (pairRule true (dia a)) x :=
    (meet_sat ..).mp h _ (List.mem_map_of_mem m)
  exact g x (K.refl _) (v.imp (rename_sat (A.pair B).model Sum.inr _ _).mpr id)

theorem edge (u : ∀ y, K.le x y → ∀ a, box a ∈ S → A.v (box a) y →
    B.atF (sharp a) y ∧ B.v (box a) y)
    (v : ∀ y, K.le x y → ∀ a, dia a ∈ S → B.atF (sharp a) y ∨ B.v (dia a) y →
    A.v (dia a) y) : Edge S A B x := by
  apply (meet_sat ..).mpr
  intro f t
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp t
  cases a with
  | box a =>
    intro y l b
    have e := u y l a m b
    exact ⟨(rename_sat (A.pair B).model Sum.inr _ _).mpr e.1,e.2⟩
  | dia a =>
    intro y l b
    exact v y l a m (Or.imp (rename_sat (A.pair B).model Sum.inr _ _).mp id b)
  | _ => exact (A.pair B).model.always

theorem Edge.order (h : Edge S A B x) : Mixed S A B x :=
  mixed (fun _ l _ m v => ((h.more l).bx m v).2) (fun _ l _ m v => (h.more l).dm m (.inr v))

theorem Edge.before (e : Edge S B C x) (h : Mixed S A B x) : Edge S A C x :=
  edge (fun _ l _ m v => (e.more l).bx m ((h.more l).bx m v))
    (fun _ l _ m v => (h.more l).dm m ((e.more l).dm m v))

abbrev Stage (P : Pitts (F α)) (S : List (F α)) (s : Nat) (A : Tuple K α) (x : K.W) :=
  A.atF (E P true S s) x

theorem stage (u : ∀ t, t < s → ∀ y, K.le x y → ∀ a, box a ∈ S →
      A.atF (U P S t a) y → A.v (box a) y)
    (v : ∀ t, t < s → ∀ y, K.le x y → ∀ a, dia a ∈ S →
      A.v (dia a) y → A.atF (V P S t a) y) : Stage P S s A x := by
  induction s with
  | zero => exact A.model.always
  | succ s ih =>
    refine ⟨ih (fun t l => u t (by omega)) (fun t l => v t (by omega)),(meet_sat ..).mpr ?_⟩
    intro f h
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp h
    cases c with
    | box => exact fun y l => u s (by omega) y l _ m
    | dia => exact fun y l => v s (by omega) y l _ m
    | _ => exact A.model.always

theorem Stage.more (h : Stage P S s A x) (l : K.le x y) : Stage P S s A y :=
  A.model.persist _ l h
theorem Stage.pull (h : Stage P S s A x) (p : Cover L K) {u} (l : K.le x (p.π u)) :
    Stage P S s (A.pull p) u := (A.lift p _ (E_md ..) _).mpr (h.more l)
theorem Stage.old (h : Stage P S s A x) (l : t ≤ s) : Stage P S t A x := earlier l h
theorem Stage.bx (h : Stage P S s A x) (l : t < s) (m : box a ∈ S) :
    A.atF (U P S t a) x → A.v (box a) x :=
  E_get P true S (earlier (r:=t+1) l h) m x (K.refl _)
theorem Stage.dm (h : Stage P S s A x) (l : t < s) (m : dia a ∈ S) :
    A.v (dia a) x → A.atF (V P S t a) x :=
  E_get P true S (earlier (r:=t+1) l h) m x (K.refl _)

theorem Edge.use (e : Edge S A B x) (h : Stage P S s B x)
    (u : A.atF (U P S s a) x) : B.atF (sharp a) x :=
  U_elim P (gate_md true S (E_md P true S s)) a (A.pair B).model x u
    ⟨e,(rename_sat (A.pair B).model Sum.inr _ _).mpr h⟩

theorem Edge.give (e : Edge S A B x) (h : Stage P S s B x)
    (u : B.atF (sharp a) x) : A.atF (V P S s a) x :=
  V_intro P (gate_md true S (E_md P true S s)) a (A.pair B).model x
    ⟨e,(rename_sat (A.pair B).model Sum.inr _ _).mpr h⟩ u

theorem udepth : (U P S s a).md = 0 := P.umd _ (boxTest_md (gate_md _ _ (E_md ..)) _)
theorem vdepth : (V P S s a).md = 0 := P.emd _ (diaTest_md (gate_md _ _ (E_md ..)) _)

theorem needU (h : ¬A.atF (U P S s a) x) :
    ∃ (L : Frame) (p : Cover L K) (y : L.W) (B : Tuple L α),
      K.le x (p.π y) ∧ Edge S (A.pull p) B y ∧ Stage P S s B y ∧ ¬ B.atF (sharp a) y := by
  obtain ⟨L,p,y,B,l,j⟩ := Val.counter P (boxTest_md (gate_md _ _ (E_md ..)) _) h
  obtain ⟨z,k,w,b⟩ := fail_imp j
  exact ⟨_,p,z,B,K.trans l (p.up k),w.1,(rename_sat ((A.pull p).pair B).model Sum.inr _ _).mp w.2,
    mt (rename_sat ((A.pull p).pair B).model Sum.inr _ _).mpr b⟩

theorem haveV (h : A.atF (V P S s a) x) :
    ∃ (L : Frame) (p : Cover L K) (y : L.W) (B : Tuple L α),
      p.π y = x ∧ Edge S (A.pull p) B y ∧ Stage P S s B y ∧ B.atF (sharp a) y := by
  obtain ⟨L,p,y,B,l,j⟩ := Val.existsAt P (diaTest_md (gate_md _ _ (E_md ..)) _) h
  exact ⟨_,p,y,B,l,j.1.1,(rename_sat ((A.pull p).pair B).model Sum.inr _ _).mp j.1.2,
    (rename_sat ((A.pull p).pair B).model Sum.inr _ _).mp j.2⟩

theorem Mixed.up (h : Mixed S A B x) (u : A.atF (U P S s a) x) : B.atF (U P S s a) x := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨L,p,y,C,l,e,t,g⟩ := needU bad
  exact g ((e.before (h.pull p l)).use t ((A.lift p _ udepth _).mpr (A.model.persist _ l u)))

theorem Mixed.down (h : Mixed S A B x) (v : B.atF (V P S s a) x) : A.atF (V P S s a) x := by
  obtain ⟨L,p,y,C,l,e,t,g⟩ := haveV v
  rw [← l]
  exact (A.lift p _ vdepth _).mp ((e.before (h.pull p (l.symm ▸ K.refl x))).give t g)

end IK.Lifting
