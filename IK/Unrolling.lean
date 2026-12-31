import IK.Canonical
import IK.Sharp
/-! Unrolling theorem, conditional only on the indicated IPC adjunctions. -/
namespace IK.IPC
open F Round
variable {α : Type}

theorem rename_id (a : F α) : a.rename id = a := by
  induction a <;> simp [F.rename, *]

structure Edge (M : Model α) (w : M.W) where
  x : M.W
  y : M.W
  l : M.le w x
  r : M.R x y

def product (M : Model α) (w : M.W) : Model (α ⊕ α) where
  W := Edge M w
  le u v := M.le u.x v.x ∧ M.le u.y v.y
  R _ _ := False
  V p u := Sum.elim (fun a => M.V a u.x) (fun a => M.V a u.y) p
  refl _ := ⟨M.refl _,M.refl _⟩
  trans s t := ⟨M.trans s.1 t.1,M.trans s.2 t.2⟩
  mono := by
    intro a u v h
    cases a with
    | inl => exact M.mono h.1
    | inr => exact M.mono h.2
  forth e := False.elim e
  back e := False.elim e

variable {M : Model α} {w : M.W}
theorem atX (u : Edge M w) {a : F α} (z : md a = 0) :
    (X (product M w)).sat a u ↔ M.sat a u.x := by
  have t := ipc_transfer (X (product M w)) M (fun v i => v.x = i) id
    (by rintro v _ v' rfl h; exact ⟨_,rfl,h.1⟩)
    (by
      rintro v _ x rfl l
      obtain ⟨y,e,f⟩ := M.forth v.r l
      exact ⟨⟨x,y,M.trans v.l l,e⟩,rfl,l,f⟩)
    (by rintro v _ rfl p; exact Iff.rfl) a z (x:=u) rfl
  rwa [rename_id] at t

theorem atY (u : Edge M w) {a : F α} (z : md a = 0) :
    (Y (product M w)).sat a u ↔ M.sat a u.y := by
  have t := ipc_transfer (Y (product M w)) M (fun v i => v.y = i) id
    (by rintro v _ v' rfl h; exact ⟨_,rfl,h.2⟩)
    (by
      rintro v _ y rfl l
      obtain ⟨x,e,f⟩ := M.back v.r l
      exact ⟨⟨x,y,M.trans v.l f,e⟩,rfl,f,l⟩)
    (by rintro v _ rfl p; exact Iff.rfl) a z (x:=u) rfl
  rwa [rename_id] at t

variable {N : Model (F α)} {s : N.W} {b : Bool} {S : List (F α)}
theorem operand (e : Edge N s) (a : F α) :
    (product N s).sat (rightF (sharp a)) e ↔ N.sat (sharp a) e.y :=
  (rename_sat ..).trans (atY e (md_sharp _))

theorem pair_holds (d : N.sat (delta b S) s) (e : Edge N s) :
    (product N s).sat (pairs b S) e := by
  apply (meet_sat ..).mpr
  intro u m
  obtain ⟨a,t,rfl⟩ := List.mem_map.mp m
  have g := delta_get d t
  cases a with
  | box a =>
    intro v _ p
    have q := (operand v a).mpr (g.1.1 v.x v.l p v.x (N.refl _) v.y v.r)
    cases b with
    | true => exact ⟨q,g.2 v.x v.l p v.x (N.refl _) v.y v.r⟩
    | false => exact q
  | dia a =>
    intro v _ p
    have q : (product N s).sat (rightF (sharp a)) v → N.V (dia a) v.x :=
      fun h => g.1.2 v.x v.l ⟨v.y,v.r,(operand v a).mp h⟩
    cases b with
    | true => exact Or.elim p q (fun h => g.2 v.x v.l ⟨v.y,v.r,h⟩)
    | false => exact q p
  | _ => exact (product ..).always

theorem theta_E (P : Pitts (F α)) (r : Nat) (h : N.sat (theta (delta b S) r) s) :
    N.sat (E P b S r) s := by
  induction r generalizing s with
  | zero => exact N.always
  | succ r ih =>
    let K := gate b S (E P b S r)
    have k : K.md = 0 := gate_md b S (E_md P b S r)
    have g (e : Edge N s) : (product N s).sat K e :=
      ⟨pair_holds (b:=b) (S:=S) (N:=N) h.1 e,
      (rename_sat (product N s) Sum.inr _ _).mpr
        ((atY e (E_md P b S r)).mpr (ih (h.2 e.x e.l e.y e.r)))⟩
    refine ⟨ih (trim _ _ _ _ h),(meet_sat ..).mpr ?_⟩
    intro u m
    obtain ⟨a,t,rfl⟩ := List.mem_map.mp m
    have p := delta_get (b:=b) (N:=N) (S:=S) (x:=s) h.1 t
    cases a with
    | box a =>
      intro x l c
      apply p.1.2 x l
      intro y f z s'
      let e : Edge N s := ⟨y,z,N.trans l f,s'⟩
      have ux := (atX e (P.umd _ (boxTest_md k a))).mpr (N.persist _ f c)
      exact (atY e (md_sharp a)).mp (U_elim P k a (product N s) e ux (g e))
    | dia a =>
      intro x l c
      obtain ⟨y,f,v⟩ := p.1.1 x l c
      let e : Edge N s := ⟨x,y,l,f⟩
      exact (atX e (P.emd _ (diaTest_md k a))).mp
        (V_intro P k a (product N s) e (g e) ((atY e (md_sharp a)).mpr v))
    | _ => exact N.always

/-- Theorem 10.1 for arbitrary named queries of modal depth zero. -/
theorem unroll (P : Pitts (F α)) (b : Bool) (S : List (F α)) (f : F (F α))
    (p : f.md = 0) (r : Nat) :
    Ent (E P b S r) f ↔ Valid .k (impl (theta (delta b S) r) f) :=
  ⟨fun h N _ _ s _ g => h N s (theta_E P r g),test_entails P b S f p r⟩

theorem atomized (P : Pitts (F α)) (b : Bool) (S : List (F α)) (a : F α) (r : Nat) :
    Ent (E P b S r) (sharp a) ↔ Succeeds b S a r :=
  unroll P b S _ (md_sharp a) r

theorem eventual_k4 (P : Pitts (F α)) (a : F α) :
    Valid .k4 a ↔ ∃ r, Ent (E P true a.subs r) (sharp a) :=
  (eventual (S:=a.subs) (fun _ z => z)).trans (exists_congr fun r => (atomized P _ _ _ r).symm)

theorem cutoff_k (P : Pitts (F α)) {a : F α} {r : Nat} (d : a.md ≤ r) :
    Ent (E P false a.subs r) (sharp a) ↔ Valid .k a :=
  (atomized P _ _ _ _).trans (cutoff (fun _ z => z) d)

theorem flatten_every_round (P : Pitts (F α)) (Q : Pitts (F (F α)))
    (S : List (F α)) (a : F α) (r : Nat) :
    Ent (E P true S r) (sharp a) ↔ Ent (E Q true (update S) r) (sharp (flatten S a)) :=
  (atomized P _ _ _ _).trans ((flatten_all S a r).trans (atomized Q _ _ _ _).symm)

theorem sharp_budget (P : Pitts (F Nat)) (d r : Nat) :
    Ent (E P false (Round.iter d).subs r) (sharp (Round.iter d)) ↔ d ≤ r :=
  (atomized P _ _ _ _).trans (Round.exact_budget d r)
end IK.IPC
