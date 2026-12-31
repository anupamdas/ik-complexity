import IK.Theory
import IK.Eventual
/-! An explicit interface for the two adjunctions in Pitts's theorem.
No inhabitant of this interface is postulated. -/
namespace IK.IPC
open F Round
variable {α β : Type}

def Ent (a b : F α) := ∀ M : Model α, ∀ x, M.sat a x → M.sat b x
abbrev X (M : Model (α ⊕ α)) := view M Sum.inl
abbrev Y (M : Model (α ⊕ α)) := view M Sum.inr

structure Pitts (α : Type) where
  univ : F (α ⊕ α) → F α
  exis : F (α ⊕ α) → F α
  umd : ∀ a, a.md = 0 → (univ a).md = 0
  emd : ∀ a, a.md = 0 → (exis a).md = 0
  adjU : ∀ a d, md a = 0 → md d = 0 →
    (Ent d (univ a) ↔ ∀ M : Model (α ⊕ α), ∀ x, (X M).sat d x → M.sat a x)
  adjE : ∀ a d, md a = 0 → md d = 0 →
    (Ent (exis a) d ↔ ∀ M : Model (α ⊕ α), ∀ x, M.sat a x → (X M).sat d x)

abbrev Both (α : Type) := F α ⊕ F α
abbrev leftF (a : F α) : F (α ⊕ α) := a.rename Sum.inl
abbrev rightF (a : F α) : F (α ⊕ α) := a.rename Sum.inr
def pairRule (b : Bool) : F α → F (Both α)
 | .box a => impl (leftF (atom (box a)))
     (if b then conj (rightF (sharp a)) (rightF (atom (box a))) else rightF (sharp a))
 | .dia a => impl
     (if b then disj (rightF (sharp a)) (rightF (atom (dia a))) else rightF (sharp a))
     (leftF (atom (dia a)))
 | _ => top
def pairs (b : Bool) (S : List (F α)) := meet (S.map (pairRule b))
def gate (b : Bool) (S : List (F α)) (e : F (F α)) := conj (pairs b S) (rightF e)
def boxTest (k : F (Both α)) (a : F α) := impl k (rightF (sharp a))
def diaTest (k : F (Both α)) (a : F α) := conj k (rightF (sharp a))

variable (P : Pitts (F α)) (b : Bool) (S : List (F α))
def updateRule (k : F (Both α)) : F α → F (F α)
 | .box a => impl (P.univ (boxTest k a)) (atom (box a))
 | .dia a => impl (atom (dia a)) (P.exis (diaTest k a))
 | _ => top
def E : Nat → F (F α)
 | 0 => top
 | r+1 => conj (E r) (meet (S.map (updateRule P (gate b S (E r)))))

theorem pairs_md : (pairs b S).md = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply meet_depth
  intro u m
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
  cases a <;> cases b <;> simp [pairRule,leftF,rightF,md,top]

theorem gate_md {e : F (F α)} (h : e.md = 0) : (gate b S e).md = 0 := by
  simp [gate,md,pairs_md,rightF,h]
theorem boxTest_md {k : F (Both α)} (hk : k.md = 0) (a : F α) :
    (boxTest k a).md = 0 := by simp [boxTest,md,hk,rightF]
theorem diaTest_md {k : F (Both α)} (hk : k.md = 0) (a : F α) :
    (diaTest k a).md = 0 := by simp [diaTest,md,hk,rightF]

theorem E_md (r : Nat) : (E P b S r).md = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [E,md,ih,Nat.zero_max]
    apply Nat.eq_zero_of_le_zero
    apply meet_depth
    intro u m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    cases a with
    | box a => simp [updateRule,md,P.umd _ (boxTest_md (gate_md b S ih) a)]
    | dia a => simp [updateRule,md,P.emd _ (diaTest_md (gate_md b S ih) a)]
    | _ => exact Nat.le_refl _

theorem E_get {r a} {M : Model (F α)} {x : M.W} (h : M.sat (E P b S (r+1)) x) (m : a ∈ S) :
    M.sat (updateRule P (gate b S (E P b S r)) a) x :=
  (meet_sat M _ x).mp h.2 _ (List.mem_map.mpr ⟨a,m,rfl⟩)

theorem U_elim {k : F (Both α)} (hk : k.md = 0) (a : F α) (M : Model (Both α)) (x : M.W)
    (u : (X M).sat (P.univ (boxTest k a)) x) (g : M.sat k x) : (Y M).sat (sharp a) x := by
  have z := boxTest_md hk a
  exact (rename_sat M Sum.inr _ _).mp
    (((P.adjU _ _ z (P.umd _ z)).mp (fun _ _ h => h) M x u) x (M.refl x) g)

theorem V_intro {k : F (Both α)} (hk : k.md = 0) (a : F α) (M : Model (Both α)) (x : M.W)
    (g : M.sat k x) (h : (Y M).sat (sharp a) x) : (X M).sat (P.exis (diaTest k a)) x := by
  have z := diaTest_md hk a
  exact (P.adjE _ _ z (P.emd _ z)).mp (fun _ _ h => h) M x
    ⟨g,(rename_sat M Sum.inr _ x).mpr h⟩

/-- An offending box successor may extend the source theory. -/
theorem U_witness {k : F (Both α)} (hk : k.md = 0) (a : F α)
    (t : Theory (F α)) (rt : Real t) (u : ¬ t (P.univ (boxTest k a))) :
    ∃ M : Model (Both α), ∃ x, Ext t (tp (X M) x) ∧ M.sat k x ∧ ¬(Y M).sat (sharp a) x := by
  let I := {d // t d}
  let idx := Sum Bool I
  let f : idx → F (Both α) := Sum.elim (fun v => if v then k else rightF (sharp a))
      (fun p => leftF p.val)
  let g : idx → Prop := Sum.elim (fun v => v = true) (fun _ => True)
  have sat (l : List idx) : ∃ M : Model (Both α), ∃ x,
      ∀ i ∈ l, (M.sat (f i) x ↔ g i) := by
    let pick : idx → Pure (F α) := Sum.elim (fun _ => ⟨top,rfl⟩)
        (fun p => ⟨p.val,rt.pure p.property⟩)
    -- Only positive constraints occur in this projection.
    let get : idx → F (F α) := fun i => (pick i).val
    let D := meet (l.map get)
    have mdD : D.md = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply meet_depth
      intro q hq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
      exact Nat.le_of_eq (pick i).property
    have dt : t D := by
      obtain ⟨N,y,rfl⟩ := rt
      refine ⟨mdD,(meet_sat ..).mpr ?_⟩
      intro q hq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
      cases i with
      | inl => exact N.always
      | inr p => exact p.property.2
    have z := boxTest_md hk a
    have neg : ¬Ent D (P.univ (boxTest k a)) := by
      intro h
      obtain ⟨N,y,rfl⟩ := rt
      exact u ⟨P.umd _ z,h N y dt.2⟩
    have no := mt (P.adjU _ _ z mdD).mpr neg
    obtain ⟨M,no⟩ := Classical.not_forall.mp no
    obtain ⟨x,no⟩ := Classical.not_forall.mp no
    have e : (X M).sat D x := Classical.byContradiction fun n => no (fun h => False.elim (n h))
    obtain ⟨y,xy,yes,fail⟩ := fail_imp (a:=k) (b:=rightF (sharp a)) (M:=M) (x:=x)
      (fun t => no (fun _ => t))
    refine ⟨M,y,?_⟩
    rintro (v|p) h
    · cases v
      · exact iff_of_false fail (by change ¬false = true; decide)
      · exact iff_of_true yes rfl
    · have r := (meet_sat (X M) _ _).mp e _ (List.mem_map_of_mem (f:=get) h)
      exact iff_of_true ((rename_sat M Sum.inl p.val y).mpr ((X M).persist _ xy r)) trivial
  obtain ⟨M,x,h⟩ := compactSigns f g sat
  refine ⟨M,x,?_,(h (.inl true)).mpr rfl,?_⟩
  · intro d hd
    exact ⟨rt.pure hd,(rename_sat M Sum.inl d _).mp ((h (.inr ⟨d,hd⟩)).mpr trivial)⟩
  · intro e
    have q : false = true := (h (.inl false)).mp ((rename_sat M Sum.inr _ _).mpr e)
    contradiction

/-- A diamond witness must have the exact source theory. -/
theorem V_witness {k : F (Both α)} (hk : k.md = 0) (a : F α)
    (t : Theory (F α)) (rt : Real t) (u : t (P.exis (diaTest k a))) :
    ∃ M : Model (Both α), ∃ x, tp (X M) x = t ∧ M.sat k x ∧ (Y M).sat (sharp a) x := by
  have p := pin rt (Sum.inl : F α → Both α) (fun _ : Unit => diaTest k a) (fun _ => True)
  have q : ∃ M : Model (Both α), ∃ x, tp (X M) x = t ∧
      ∀ _ : Unit, (M.sat (diaTest k a) x ↔ True) := by
    apply p
    intro d c md mc ht nt
    apply Classical.byContradiction
    intro bad
    have pure : (impl d c).md = 0 := by simp [F.md,md,mc]
    have lim : Ent (P.exis (diaTest k a)) (impl d c) := by
      apply (P.adjE _ _ (diaTest_md hk a) pure).mpr
      intro M x y w l e
      exact Classical.byContradiction fun n =>
        bad ⟨M,w,e,n,fun _ => iff_of_true (M.persist _ l y) trivial⟩
    obtain ⟨M,x,rfl⟩ := rt
    exact nt ⟨mc,lim M x u.2 x (M.refl x) ht.2⟩
  obtain ⟨M,x,r,e⟩ := q
  have h := (e ()).mpr trivial
  exact ⟨M,x,r,h.1,(rename_sat M _ _ _).mp h.2⟩
end IK.IPC
