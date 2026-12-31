import IK.Twin
namespace IK.Rank
open Tile F Select IPC Carry

abbrev D := A ⊕ (Bool × Bool)
abbrev Task := Tag × Tag × F D
abbrev Tasks := List Task
def Safe (l : Tasks) := ∀ j ∈ l, j.2.2.md = 0
def twice (M : Model A) := view (view M up) up
def actual (m d i j : Nat) : D → F A
 | .inl p => atom p
 | .inr (false,b) => coord m d d (bump (count m (d+1)) i b)
 | .inr (true,b) => coord m d (d+1) (bump (count m (d+1)) j b)
def abbreviated (d : Nat) : D → F A
 | .inl p => atom (up (up p))
 | .inr (false,b) => short d d b
 | .inr (true,b) => (short d (d+1) b).rename up
def fulfills (m d i j : Nat) (l : Tasks) (M : Model A) (x : M.W) :=
  ∀ a ∈ l, need (count m (d+1)) i a.1 → need (count m (d+1)) j a.2.1 →
    M.sat (sub (actual m d i j) a.2.2) x
def Both (m d) (l : Tasks) (M : Model A) (x : M.W) :=
  ∀ i, i < count m (d+1) → ∀ j, j < count m (d+1) → fulfills m d i j l M x

variable {M : Model A} {m d i j : Nat} {x y : M.W} {l : Tasks}
theorem resolve_both (g : Rep M x m d i) (h : Rep (view M up) x m d j) (a : F D)
    (z : a.md = 0) : M.sat (sub (abbreviated d) a) x ↔
      (twice M).sat (sub (actual m d i j) a) x := by
  let s : Span M (twice M) :=
    ⟨fun u v => M.le x u ∧ u = v, by
      rintro u _ v ⟨e,rfl⟩ l; exact ⟨v,⟨M.trans e l,rfl⟩,l⟩, by
      rintro u _ v ⟨e,rfl⟩ l; exact ⟨v,⟨M.trans e l,rfl⟩,l⟩⟩
  apply s.subst _ _ _ z _ (show s.rel x x from ⟨M.refl _,rfl⟩)
  rintro u _ ⟨e,rfl⟩ (p|⟨_|_,b⟩) _
  · exact Iff.rfl
  · exact ((g.more e).coordinates d b).trans ((coord_view ..).trans (coord_view ..))
  · exact (rename_sat M up _ _).trans (((h.more e).coordinates (d+1) b).trans (coord_view ..))

def issued (m d : Nat) (l : Tasks) :=
  conj (gated top (uniqueV d))
    (conj ((gated top (uniqueV d)).rename up)
      (each l fun a =>
        impl (conj (mark .done) (conj ((mark .done).rename up)
          (conj (qual m d a.1) ((qual m d a.2.1).rename up))))
          (disj ((mark .spent).rename up) (sub (abbreviated d) a.2.2))))

def confirmed (m d : Nat) (l : Tasks) (M : Model A) (x : M.W) :=
  (∀ y, M.le x y → End M y → M.sat (uniqueV d) y) ∧
  (∀ y, M.le x y → End (view M up) y → (view M up).sat (uniqueV d) y) ∧
  ∀ y, M.le x y → M.V (.mark .done) y → End (view M up) y →
    ∀ a ∈ l, M.sat (qual m d a.1) y → (view M up).sat (qual m d a.2.1) y →
      M.sat (sub (abbreviated d) a.2.2) y

theorem issued_iff : M.sat (issued m d l) x ↔ confirmed m d l M x := by
  have aux {M : Model A} {x : M.W} :
      M.sat (gated top (uniqueV d)) x ↔ ∀ y, M.le x y → End M y → M.sat (uniqueV d) y := by
    constructor
    · exact fun h y e u => (h _ e ⟨u.1,M.always⟩).resolve_left u.2
    · intro h y e f
      by_cases g : M.V (.mark .spent) y
      · exact .inl g
      · exact .inr (h y e ⟨f.1,g⟩)
  rw [issued,Model.sat,aux,Model.sat,rename_sat,aux,each_sat,confirmed]
  apply and_congr Iff.rfl; apply and_congr Iff.rfl
  constructor
  · intro h y e f r a t b c
    exact (h a t y e ⟨f,r.1,b,(rename_sat M up _ _).mpr c⟩).resolve_left r.2
  · intro h a t y e r
    by_cases g : (view M up).V (.mark .spent) y
    · exact .inl g
    · exact .inr (h y e r.1 ⟨r.2.1,g⟩ a t r.2.2.1 ((rename_sat M up _ _).mp r.2.2.2))

theorem obtain_both (h : 0 < m) (q : Safe l)
    (z : All m d (twin d) M x) (t : Total m d M x) (f : ¬ M.V start x)
    (link : M.sat (impl (atom (up start)) (mark .spent)) x)
    (b : M.sat (issued m d l) x) (i j) :
    ∃ y, M.le x y ∧ ¬M.V (up (.mark .spent)) y ∧ fulfills m d i j l (twice M) y := by
  have a : All m d (inner d) M x :=
    fun i u j r => z i u j (List.mem_append.mpr (.inl r))
  have p := (old_iff a).mp z
  have r := issued_iff.mp b
  obtain ⟨v,e,c,k⟩ := complete (width_pos h d) (duties h a) f i
  have wd : Rep M v m d i := ⟨t.more e,k,r.1 v e ⟨c.2.2,c.2.1⟩⟩
  have sf : ¬(view M up).V start v := by
    exact fun g => c.2.1 (link v e g)
  obtain ⟨y,w,u,o⟩ := complete (width_pos h d) (duties h (p.more e)) sf j
  have ey := M.trans e w
  have end2 : End (view M up) y := ⟨u.2.2,u.2.1⟩
  have wt : Rep (view M up) y m d j :=
    ⟨(total_view t).more ey,o,r.2.1 y ey end2⟩
  refine ⟨y,ey,u.2.1,?_⟩
  intro b g s l
  exact (resolve_both (wd.more w) wt _ (q b g)).mp
    (r.2.2 y ey (M.mono (p:=.mark .done) w c.2.2) end2 b g
      ((wd.more w).eligible _ s) (wt.eligible _ l))
end IK.Rank
