import IK.ProofRepair
/-! Proof of Lemma A.3, including the final step where every name
is treated at once. -/
namespace IK.Lifting
open F IPC Types Round
variable {α : Type} {K : Frame} {x y : K.W} {S : List (F α)}
  {A B C : Tuple K α} {P : Pitts (F α)} {s t k l D j : Nat} {a : F α} {f : Change α}
  {c g : Pure (F α)} {d : F α → Nat}

theorem enlargement (ig : Inherited S g) (lift : Lifts P S d l D g c)
    (lk : l ≤ k) (jh : j < D) (q : Repair P S d k (k+D) j g c f)
    (e : Stage P S (k+j+1) A x) (h : A.atF g.val x) :
    ∀ a ∈ S, Modal a → d a ≤ j+1 → (A.v a x ↔ (A.inst (next P S (k+j) c f)).v a x) := by
  intro b m mb db
  cases b with
  | box a =>
    refine ⟨(next_order A x).bx m,fun v => e.bx (Nat.lt_succ_self _) m ?_⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨L,p,y,B,r,w,t,n⟩ := needU no
    have z := (A.lift p _ g.property _).mpr (A.model.persist _ r h)
    have r' := q t (ig w.order z)
    have b := lift.box jh z ((e.pull p r).old (by omega)) (t.old (by omega)) w.order
      (r'.old (by omega)) m db (allOrd_of_i
        ((A.lift p _ (i_md (f:=f)) y).mpr (A.model.persist _ r v.2)) w.order t)
    exact n (b.use w)
  | dia a =>
    refine ⟨fun v => Or.inr ?_,(next_order A x).dm m⟩
    obtain ⟨L,p,y,B,rfl,w,t,n⟩ := haveV (e.dm (Nat.lt_succ_self _) m v)
    have z := (A.lift p _ g.property _).mpr h
    have r' := q t (ig w.order z)
    have b := lift.dia jh z ((e.pull p (K.refl _)).old (by omega)) (t.old (by omega)) w.order
      (r'.old (by omega)) m db (someOrd w n)
    exact (A.lift p _ n_md y).mp (n_of_someOrd b w.order t)
  | _ => contradiction

theorem restored (ig : Inherited S g) (lift : Lifts P S d l D g c)
    (z : ∀ a ∈ S, Modal a → 0 < d a) (lk : l ≤ k) (u : Under P S k (k+D) g c)
    (j : Nat) (jh : j ≤ D) : ∃ f, Repair P S d k (k+D) j g c f := by
  induction j with
  | zero => exact ⟨first c,first_repair z u⟩
  | succ j ih =>
    obtain ⟨f,q⟩ := ih (by omega)
    refine ⟨next P S (k+j) c f,?_⟩
    intro K A x e h
    exact ⟨next_order A x,fun _ _ t => next_same t,next_stage ig q u e h,
      fun _ r => enlargement ig lift lk jh q (e.more r) (A.model.persist _ r h)⟩

theorem restore (ig : Inherited S g) (lift : Lifts P S d l D g c) (hd : 0 < D)
    (groups : ∀ a ∈ S, Modal a → 0 < d a ∧ d a ≤ D)
    (lk : l ≤ k) (u : Under P S k (k+D) g c)
    (e : Stage P S (k+D) A x) (h : A.atF g.val x) : Stage P S (k+D+1) A x := by
  cases D with
  | zero => contradiction
  | succ j =>
    obtain ⟨f,q⟩ := restored ig lift (fun a m b => (groups a m b).1) lk u j (by omega)
    refine ⟨e,(meet_sat ..).mpr ?_⟩
    intro w mw
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp mw
    cases a with
    | box a =>
      intro y r v
      refine (e.more r).bx (t:=k+j) (by omega) m ?_
      apply Classical.byContradiction
      intro no
      obtain ⟨L,p,w,B,t,ed,b,n⟩ := needU no
      have z := (A.lift p _ g.property _).mpr (A.model.persist _ (K.trans r t) h)
      have r' := q b (ig ed.order z)
      have f' := lift.box (by omega) z ((e.pull p (K.trans r t)).old (by omega)) (b.old (by omega))
        ed.order (r'.old (by omega)) m (groups _ m trivial).2
        (allOrd_of_stage r'.good ((A.lift p _ udepth w).mpr (A.model.persist _ t v)))
      exact n (f'.use ed)
    | dia a =>
      intro y r v
      obtain ⟨L,p,w,B,rfl,ed,b,n⟩ := haveV ((e.more r).dm (t:=k+j) (by omega) m v)
      have z := (A.lift p _ g.property _).mpr (A.model.persist _ r h)
      have r' := q b (ig ed.order z)
      have f' := lift.dia (by omega) z ((e.pull p r).old (by omega)) (b.old (by omega))
        ed.order (r'.old (by omega)) m (groups _ m trivial).2 (someOrd ed n)
      exact (A.lift p _ vdepth w).mp (f'.give r'.good)
    | _ => exact A.model.always

def anyGuard (α : Type) : Pure (F α) := ⟨top,rfl⟩
def noneGuard (α : Type) : Pure (F α) := ⟨bot,rfl⟩

theorem inherited_top : Inherited S (anyGuard α) :=
  fun {_ _ B _} _ _ => B.model.always

theorem Lifts.weaken (h : Lifts P S d l D (anyGuard α) c) (g : Pure (F α)) :
    Lifts P S d l D g c :=
  ⟨fun {_ A _ _ _ _ _} j _ => h.box j A.model.always,
    fun {_ A _ _ _ _ _} j _ => h.dia j A.model.always⟩

theorem global (h : ∀ {K : Frame} {A : Tuple K α} {x}, Stage P S s A x →
    Stage P S (s+1) A x) : Stable P S s := by
  intro M x e
  exact (ordinary M _ (E_md ..) x).mp (h ((ordinary M _ (E_md ..) x).mpr e))

theorem direct (lift : Lifts P S d l D (anyGuard α) c) (hd : 0 < D)
    (groups : ∀ a ∈ S, Modal a → 0 < d a ∧ d a ≤ D)
    (lk : l ≤ k) (h : Under P S k (k+D) (anyGuard α) c) :
    Stable P S (k+D) :=
  global fun {_ A _} e => restore inherited_top lift hd groups lk h e A.model.always

theorem no_condition (lift : Lifts P S d l D (anyGuard α) (noneGuard α)) (hd : 0 < D)
    (groups : ∀ a ∈ S, Modal a → 0 < d a ∧ d a ≤ D) :
    Stable P S (l+D) :=
  direct lift hd groups (Nat.le_refl _) (by intro K A x e h n; exact False.elim n)

end IK.Lifting
