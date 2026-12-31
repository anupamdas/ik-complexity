import IK.Interpolation
/-! Canonical layers and the countermodel direction of the unrolling theorem. -/
namespace IK.IPC
open F Round
variable {α : Type} {P : Pitts (F α)} {b : Bool} {S : List (F α)}

structure World (P : Pitts (F α)) (b : Bool) (S : List (F α)) where
  level : Nat
  t : Theory (F α)
  real : Real t
  stage : t (E P b S level)

def Le (x y : World P b S) := x.level = y.level ∧ Ext x.t y.t
def R (x y : World P b S) := x.level = y.level + 1 ∧
  ∃ J : Model (Both α), ∃ u, tp (X J) u = x.t ∧ tp (Y J) u = y.t ∧ J.sat (pairs b S) u

theorem liftF {x y u : World P b S} (e : R x y) (l : Le x u) :
    ∃ v, R u v ∧ Le y v := by
  obtain ⟨eq,J,z,ex,ey,p⟩ := e
  have t : Ext (tp (X J) z) u.t := by rw [ex]; exact l.2
  obtain ⟨N,w,nx,k⟩ := project J Sum.inl z u.real t
  have g : Ext y.t (tp (Y N) w) := by rw [← ey]; exact project_ext k Sum.inr
  let v : World P b S := ⟨y.level,_,⟨Y N,w,rfl⟩,g _ y.stage⟩
  exact ⟨v,⟨l.1.symm.trans eq,N,w,nx,rfl,(k _ ⟨pairs_md b S,p⟩).2⟩,rfl,g⟩

theorem liftB {x y v : World P b S} (e : R x y) (l : Le y v) :
    ∃ u, R u v ∧ Le x u := by
  obtain ⟨eq,J,z,ex,ey,p⟩ := e
  have t : Ext (tp (Y J) z) v.t := by rw [ey]; exact l.2
  obtain ⟨N,w,ny,k⟩ := project J Sum.inr z v.real t
  have g : Ext x.t (tp (X N) w) := by rw [← ex]; exact project_ext k Sum.inl
  let u : World P b S := ⟨x.level,_,⟨X N,w,rfl⟩,g _ x.stage⟩
  exact ⟨u,⟨eq.trans (congrArg Nat.succ l.1),N,w,rfl,ny,(k _ ⟨pairs_md b S,p⟩).2⟩,rfl,g⟩

def canonical (P : Pitts (F α)) (b : Bool) (S : List (F α)) : Model (F α) where
  W := World P b S
  le := Le
  R := R
  V p x := x.t (atom p)
  refl x := ⟨rfl,ext_self x.t⟩
  trans h k := ⟨h.1.trans k.1,ext_trans h.2 k.2⟩
  mono l := l.2 _
  forth := liftF
  back := liftB

theorem canon_truth (a : F (F α)) (m : a.md = 0) (x : World P b S) :
    (canonical P b S).sat a x ↔ x.t a := by
  induction a generalizing x with
  | atom => exact Iff.rfl
  | bot =>
    obtain ⟨M,w,e⟩ := x.real
    rw [← e]
    exact iff_of_false id (fun h => h.2)
  | box | dia => simp [md] at m
  | conj a c ia ic | disj a c ia ic =>
    simp only [md] at m
    obtain ⟨M,w,e⟩ := x.real
    rw [Model.sat,ia (by omega),ic (by omega),← e]
    simp [tp,md,Model.sat,show a.md = 0 by omega,show c.md = 0 by omega]
  | impl a c ia ic =>
    have i : a.md = 0 := by simp only [md] at m; omega
    have j : c.md = 0 := by simp only [md] at m; omega
    constructor
    · intro h
      obtain ⟨M,w,e⟩ := x.real
      rw [← e]
      refine ⟨m,?_⟩
      intro y l p
      have g : Ext x.t (tp M y) := by rw [← e]; exact goes l
      let z : World P b S := ⟨x.level,_,⟨M,y,rfl⟩,g _ x.stage⟩
      exact ((ic j z).mp (h z ⟨rfl,g⟩ ((ia i z).mpr ⟨i,p⟩))).2
    · intro h y l p
      have q := l.2 _ h
      have v := (ia i y).mp p
      apply (ic j y).mpr
      obtain ⟨M,w,e⟩ := y.real
      rw [← e] at q v ⊢
      exact ⟨j,q.2 w (M.refl w) v.2⟩

theorem stage_sat {x : World P b S} {k} (d : x.level = k)
    {M : Model (F α)} {w : M.W} (e : tp M w = x.t) : M.sat (E P b S k) w := by
  have g := x.stage
  rw [← e,d] at g
  exact g.2

theorem edge_info {x y : World P b S} (e : R x y) {a} (m : a ∈ S) :
    ∃ J : Model (Both α), ∃ w, tp (X J) w = x.t ∧ tp (Y J) w = y.t ∧
      J.sat (pairRule b a) w := by
  obtain ⟨_,J,w,h,k,p⟩ := e
  exact ⟨J,w,h,k,(meet_sat ..).mp p _ (List.mem_map.mpr ⟨a,m,rfl⟩)⟩

theorem edge_box {x y : World P b S} (e : R x y) {a} (m : box a ∈ S)
    (u : x.t (atom (box a))) : y.t (sharp a) ∧ (b = true → y.t (atom (box a))) := by
  obtain ⟨J,w,h,k,p⟩ := edge_info e m
  rw [← h] at u
  rw [← k]
  cases b with
  | true =>
    have z := p w (J.refl w) u.2
    exact ⟨⟨md_sharp _,(rename_sat J _ _ _).mp z.1⟩,fun _ => ⟨rfl,z.2⟩⟩
  | false =>
    exact ⟨⟨md_sharp _,(rename_sat J _ _ _).mp (p w (J.refl w) u.2)⟩,by simp⟩

theorem edge_dia {x y : World P b S} (e : R x y) {a} (m : dia a ∈ S)
    (u : y.t (sharp a) ∨ (b = true ∧ y.t (atom (dia a)))) : x.t (atom (dia a)) := by
  obtain ⟨J,w,h,k,p⟩ := edge_info e m
  rw [← k] at u
  rw [← h]
  refine ⟨rfl,?_⟩
  cases b with
  | true =>
    apply p w (J.refl w)
    exact u.imp (fun g => (rename_sat J _ _ _).mpr g.2) (fun g => g.2.2)
  | false =>
    have q := u.resolve_right (by simp)
    exact p w (J.refl w) ((rename_sat J _ _ _).mpr q.2)

theorem canon_box (x : World P b S) {k} (d : x.level = k+1) {a} (m : box a ∈ S)
    (h : (canonical P b S).sat (box (sharp a)) x) : x.t (atom (box a)) := by
  let K := gate b S (E P b S k)
  have hk : K.md = 0 := gate_md b S (E_md P b S k)
  have seen : x.t (P.univ (boxTest K a)) := by
    apply Classical.byContradiction
    intro no
    obtain ⟨J,w,g,p,n⟩ := U_witness P hk a x.t x.real no
    let u : World P b S := ⟨x.level,_,⟨X J,w,rfl⟩,g _ x.stage⟩
    let v : World P b S := ⟨k,_,⟨Y J,w,rfl⟩,E_md P b S k,(rename_sat J _ _ _).mp p.2⟩
    have r : R u v := ⟨d,J,w,rfl,rfl,p.1⟩
    exact n (((canon_truth _ (md_sharp a) v).mp (h u ⟨rfl,g⟩ v r)).2)
  obtain ⟨N,y,e⟩ := x.real
  have s := E_get P b S (stage_sat d e) m
  rw [← e] at seen ⊢
  exact ⟨rfl,s y (N.refl _) seen.2⟩

theorem canon_dia (x : World P b S) {k} (d : x.level = k+1) {a} (m : dia a ∈ S)
    (h : x.t (atom (dia a))) : (canonical P b S).sat (dia (sharp a)) x := by
  let K := gate b S (E P b S k)
  have hk : K.md = 0 := gate_md b S (E_md P b S k)
  have seen : x.t (P.exis (diaTest K a)) := by
    obtain ⟨N,y,e⟩ := x.real
    have s := E_get P b S (stage_sat d e) m
    rw [← e] at h ⊢
    exact ⟨P.emd _ (diaTest_md hk a),s y (N.refl _) h.2⟩
  obtain ⟨J,w,g,p,n⟩ := V_witness P hk a x.t x.real seen
  let v : World P b S := ⟨k,_,⟨Y J,w,rfl⟩,E_md P b S k,(rename_sat J _ _ _).mp p.2⟩
  exact ⟨v,⟨d,J,w,g,rfl,p.1⟩,(canon_truth _ (md_sharp _) v).mpr ⟨md_sharp a,n⟩⟩

theorem canon_delta (x : World P b S) {k} (d : x.level = k+1) :
    (canonical P b S).sat (delta b S) x := by
  apply (meet_sat ..).mpr
  intro u m
  obtain ⟨a,g,rfl⟩ := List.mem_map.mp m
  cases a with
  | box a =>
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro z _ h v l y r
      exact (canon_truth _ (md_sharp _) y).mpr (edge_box r g (l.2 _ h)).1
    · exact fun z l => canon_box z (l.1.symm.trans d) g
    · cases b with
      | false => exact (canonical ..).always
      | true => exact fun _ _ h _ l _ r => (edge_box r g (l.2 _ h)).2 rfl
  | dia a =>
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact fun z l => canon_dia z (l.1.symm.trans d) g
    · rintro z l ⟨y,r,h⟩
      exact edge_dia r g (.inl ((canon_truth _ (md_sharp _) y).mp h))
    · cases b with
      | false => exact (canonical ..).always
      | true =>
        rintro z l ⟨y,r,h⟩
        exact edge_dia r g (.inr ⟨rfl,h⟩)
  | _ => exact (canonical ..).always

theorem canon_theta (x : World P b S) (k) (d : x.level = k) :
    (canonical P b S).sat (theta (delta b S) k) x := by
  induction k generalizing x with
  | zero => exact (canonical ..).always
  | succ k ih =>
    refine ⟨canon_delta x d,?_⟩
    intro z l y e
    exact ih y (Nat.succ.inj (e.1.symm.trans (l.1.symm.trans d)))

theorem test_entails (P : Pitts (F α)) (b : Bool) (S : List (F α)) (a : F (F α))
    (p : a.md = 0) (r) (h : Valid .k (impl (theta (delta b S) r) a)) :
    Ent (E P b S r) a := by
  intro M w g
  let x : World P b S := ⟨r,tp M w,⟨M,w,rfl⟩,E_md P b S r,g⟩
  exact ((canon_truth a p x).mp (h (canonical P b S) trivial x x ⟨rfl,ext_self x.t⟩ (canon_theta x r rfl))).2
end IK.IPC
