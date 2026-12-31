import IK.ProofTuple
/-! The two tests in A.3 are ordinary IPC formulas. The statements
with covers are exact, even with arbitrary valuations of the names. -/
namespace IK.Lifting
open F IPC Types Round
variable {α : Type} {K : Frame} {x : K.W} {S : List (F α)}
  {A B : Tuple K α} {P : Pitts (F α)} {s : Nat} {a : F α}

def ordMap (α : Type) : Map (Both α) (Both α ⊕ Both α) :=
  pairMap (varMap (Sum.inl ∘ Sum.inl))
    (pick (varMap (Sum.inl ∘ Sum.inr)) (varMap (Sum.inr ∘ Sum.inl)))

theorem ord_eval (A B : Tuple K α) (D : Val K (Both α)) :
    ((A.pair B).pair D).inst (ordMap α) = A.pair (replaceOrd B (D.map Sum.inl)) := by
  rw [ordMap,pair_at,pick_at]; rfl

theorem pair_pull {L : Frame} (A B : Tuple K α) (p : Cover L K) :
    (A.pair B).pull p = (A.pull p).pair (B.pull p) :=
  Val.ext (by rintro (i|i) w <;> exact Iff.rfl)

variable (Q : Pitts (Both α))

def testL (S : List (F α)) (a : F α) :=
  Q.univ (put (ordMap α) (boxTest (pairs true S) a))
def testM (S : List (F α)) (a : F α) :=
  Q.exis (put (ordMap α) (diaTest (pairs true S) a))

theorem testL_iff :
    (A.pair B).atF (testL Q S a) x ↔ AllOrd S A B x a := by
  let f := put (ordMap α) (boxTest (pairs true S) a)
  have z : f.md = 0 := put_md .. 
  constructor
  · intro h L p y l u e
    have t := ((A.pair B).lift p _ (Q.umd _ z) y).mpr ((A.pair B).model.persist _ l h)
    have v := Val.useAll Q z t (u.pair u)
    have j := (put_at _ _ _ (boxTest_md (pairs_md ..) _) _).mp v
    rw [pair_pull,ord_eval] at j
    exact (rename_sat ((A.pull p).pair (replaceOrd (B.pull p) u)).model Sum.inr _ _).mp
      (j y (L.refl _) e)
  · intro h
    apply Classical.byContradiction
    intro no
    obtain ⟨L,p,y,D,l,g⟩ := Val.counter Q z no
    have j := mt (put_at _ _ _ (boxTest_md (pairs_md ..) _) _).mpr g
    rw [pair_pull,ord_eval] at j
    obtain ⟨w,r,e,v⟩ := fail_imp j
    exact v ((rename_sat _ Sum.inr _ _).mpr (h L p w (K.trans l (p.up r)) _ e))

theorem testM_iff :
    (A.pair B).atF (testM Q S a) x ↔ SomeOrd S A B x a := by
  let f := put (ordMap α) (diaTest (pairs true S) a)
  have z : f.md = 0 := put_md ..
  constructor
  · intro h
    obtain ⟨L,p,y,D,l,g⟩ := Val.existsAt Q z h
    have j := (put_at _ _ _ (diaTest_md (pairs_md ..) _) _).mp g
    rw [pair_pull,ord_eval] at j
    exact ⟨L,p,y,D.map Sum.inl,l,j.1,(rename_sat _ Sum.inr _ _).mp j.2⟩
  · rintro ⟨L,p,y,u,rfl,e,g⟩
    apply ((A.pair B).lift p _ (Q.emd _ z) _).mp
    apply Val.give Q z (u.pair u)
    apply (put_at _ _ _ (diaTest_md (pairs_md ..) _) _).mpr
    rw [pair_pull,ord_eval]
    exact ⟨e,(rename_sat _ Sum.inr _ _).mpr g⟩

theorem allOrd_of_stage (h : Stage P S s B x) (t : A.atF (U P S s a) x) :
    AllOrd S A B x a :=
  fun _ p y l u e => e.use (replaceStage (h.pull p l) u)
    ((A.lift p _ udepth y).mpr (A.model.persist _ l t))

theorem SomeOrd.give (m : SomeOrd S A B x a) (h : Stage P S s B x) :
    A.atF (V P S s a) x := by
  obtain ⟨L,p,y,u,rfl,e,g⟩ := m
  exact (A.lift p _ vdepth y).mp (e.give (replaceStage (h.pull p (K.refl _)) u) g)

theorem splitU : A.atF (U P S s a) x ↔
    ∀ (L : Frame) (p : Cover L K) (y : L.W), K.le x (p.π y) → ∀ B : Tuple L α,
      Stage P S s B y → ((A.pull p).pair B).atF (testL Q S a) y := by
  refine ⟨fun h _ p y l _ e => (testL_iff Q).mpr
    (allOrd_of_stage e ((A.lift p _ udepth y).mpr (A.model.persist _ l h))),?_⟩
  intro t
  apply Classical.byContradiction
  intro g
  obtain ⟨L,p,y,B,l,e,h,n⟩ := needU g
  exact n (((testL_iff Q).mp (t L p y l B h)).use e)

theorem splitV : A.atF (V P S s a) x ↔
    ∃ (L : Frame) (p : Cover L K) (y : L.W) (B : Tuple L α),
      p.π y = x ∧ Stage P S s B y ∧ ((A.pull p).pair B).atF (testM Q S a) y := by
  constructor
  · intro h
    obtain ⟨L,p,y,B,l,e,t,g⟩ := haveV h
    exact ⟨L,p,y,B,l,t,(testM_iff Q).mpr (someOrd e g)⟩
  · rintro ⟨L,p,y,B,rfl,t,g⟩
    exact (A.lift p _ vdepth y).mp (((testM_iff Q).mp g).give t)

end IK.Lifting
