import IK.ProofEliminateOrd
/-! Construction of the two test families I and N. The two target
tuples are packed into a single alphabet using distinct constructors. -/
namespace IK.Lifting
open F IPC Types Round
variable {α : Type} {K : Frame} {x : K.W} {S : List (F α)}
  {A B D u : Tuple K α} {P : Pitts (F α)} {s : Nat} {a : F α} {f : Change α}

def pack (A B : Tuple K α) : Tuple K α where
  v a := match a with
    | conj i _ => A.v i
    | disj i _ => B.v i
    | _ => fun _ => False
  mono := by
    intro a x y l
    cases a <;> first | exact A.mono l | exact B.mono l | exact id

abbrev fst (D : Tuple K α) := D.map (fun i => conj i bot)
abbrev snd (D : Tuple K α) := D.map (fun i => disj i bot)
abbrev src (α : Type) : Map (F α) (Both α) := varMap Sum.inl
abbrev old (α : Type) : Map (F α) (Both α) := varMap (fun i => Sum.inr (conj i bot))
abbrev fresh (α : Type) : Map (F α) (Both α) := varMap (fun i => Sum.inr (disj i bot))
def newMap (f : Change α) := pick (before f (old α)) (fresh α)
abbrev newTarget (B : Tuple K α) (f : Change α) (u : Tuple K α) :=
  replaceOrd (B.inst f) u

theorem new_at (A D : Tuple K α) (f : Change α) :
    (A.pair D).inst (newMap f) = newTarget (fst D) f (snd D) := by
  rw [newMap,pick_at,before_at]; rfl

def W (P : Pitts (F α)) (S : List (F α)) (s : Nat) (f : Change α) :=
  conj (put (pairMap (src α) (old α)) (ordF S))
    (conj (put (old α) (E P true S s)) (put (pairMap (src α) (newMap f)) (pairs true S)))

theorem w_md : (W P S s f).md = 0 := by simp [W,md,put_md]
theorem w_at :
    (A.pair D).atF (W P S s f) x ↔ Mixed S A (fst D) x ∧ Stage P S s (fst D) x ∧
      Edge S A (newTarget (fst D) f (snd D)) x := by
  simp only [W,Val.atF,Model.sat]
  change ((A.pair D).atF _ _ ∧ (A.pair D).atF _ _ ∧ (A.pair D).atF _ _) ↔ _
  rw [put_at _ _ _ (ord_md ..),put_at _ _ _ (E_md ..),put_at _ _ _ (pairs_md ..),
    pair_at,pair_at,new_at,ord_at]
  rfl

def front (b : Bool) (a : F α) : F (F α) :=
  if b then conj (sharp a) (atom (box a)) else disj (sharp a) (atom (dia a))

theorem front_md {b} : (front b a).md = 0 := by cases b <;> simp [front,md]
def iTest (P : Pitts (F α)) (S : List (F α)) (s : Nat) (f : Change α) (a : F α) :=
  impl (W P S s f) (put (newMap f) (front true a))
def nTest (P : Pitts (F α)) (S : List (F α)) (s : Nat) (f : Change α) (a : F α) :=
  conj (W P S s f) (put (newMap f) (front false a))

theorem iTest_md : (iTest P S s f a).md = 0 := by simp [iTest,md,w_md,put_md]
theorem nTest_md : (nTest P S s f a).md = 0 := by simp [nTest,md,w_md,put_md]

abbrev I (P : Pitts (F α)) (S : List (F α)) (s : Nat) (f : Change α) (a : F α) :=
  P.univ (iTest P S s f a)
abbrev N (P : Pitts (F α)) (S : List (F α)) (s : Nat) (f : Change α) (a : F α) :=
  P.exis (nTest P S s f a)

theorem i_md : (I P S s f a).md = 0 := P.umd _ iTest_md
theorem n_md : (N P S s f a).md = 0 := P.emd _ nTest_md

theorem i_use (t : A.atF (I P S s f a) x) (h : Mixed S A B x)
    (g : Stage P S s B x) (e : Edge S A (newTarget B f u) x) :
    (newTarget B f u).atF (sharp a) x ∧ (B.inst f).v (box a) x := by
  have w : (A.pair (pack B u)).atF (W P S s f) x := w_at.mpr ⟨h,g,e⟩
  have z := Val.useAll P iTest_md t (pack B u) x (K.refl _) w
  have j := (put_at _ _ _ front_md _).mp z
  rw [new_at] at j
  exact j

theorem n_give (h : Mixed S A B x) (g : Stage P S s B x)
    (e : Edge S A (newTarget B f u) x)
    (v : (newTarget B f u).atF (sharp a) x ∨ (B.inst f).v (dia a) x) :
    A.atF (N P S s f a) x := by
  refine Val.give P nTest_md (pack B u) ⟨w_at.mpr ⟨h,g,e⟩,(put_at _ _ _ front_md _).mpr ?_⟩
  rw [new_at]
  exact v

theorem needI (h : ¬A.atF (I P S s f a) x) :
    ∃ (L : Frame) (p : Cover L K) (y : L.W) (B u : Tuple L α),
      K.le x (p.π y) ∧ Mixed S (A.pull p) B y ∧ Stage P S s B y ∧
      Edge S (A.pull p) (newTarget B f u) y ∧
      ¬((newTarget B f u).atF (sharp a) y ∧ (B.inst f).v (box a) y) := by
  obtain ⟨L,p,y,D,l,j⟩ := Val.counter P iTest_md h
  obtain ⟨w,k,v,g⟩ := fail_imp j
  obtain ⟨m,t,e⟩ := w_at.mp v
  have z := mt (put_at _ _ _ front_md _).mpr g
  rw [new_at] at z
  exact ⟨_,p,w,_,_,K.trans l (p.up k),m,t,e,z⟩

theorem haveN (h : A.atF (N P S s f a) x) :
    ∃ (L : Frame) (p : Cover L K) (y : L.W) (B u : Tuple L α),
      p.π y = x ∧ Mixed S (A.pull p) B y ∧ Stage P S s B y ∧
      Edge S (A.pull p) (newTarget B f u) y ∧
      ((newTarget B f u).atF (sharp a) y ∨ (B.inst f).v (dia a) y) := by
  obtain ⟨L,p,y,D,l,j⟩ := Val.existsAt P nTest_md h
  obtain ⟨m,t,e⟩ := w_at.mp j.1
  have z := (put_at _ _ _ front_md _).mp j.2
  rw [new_at] at z
  exact ⟨_,p,y,_,_,l,m,t,e,z⟩

theorem allOrd_of_i (t : A.atF (I P S s f a) x) (h : Mixed S A B x)
    (g : Stage P S s B x) : AllOrd S A (B.inst f) x a := by
  intro L p y l u e
  rw [Val.inst_pull] at e ⊢
  exact (i_use ((A.lift p _ i_md y).mpr (A.model.persist _ l t)) (h.pull p l) (g.pull p l) e).1

theorem n_of_someOrd (t : SomeOrd S A (B.inst f) x a) (h : Mixed S A B x)
    (g : Stage P S s B x) : A.atF (N P S s f a) x := by
  obtain ⟨L,p,y,u,rfl,e,v⟩ := t
  rw [Val.inst_pull] at e v
  exact (A.lift p _ n_md y).mp
    (n_give (h.pull p (K.refl _)) (g.pull p (K.refl _)) e (.inl v))

end IK.Lifting
