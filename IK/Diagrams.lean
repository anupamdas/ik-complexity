import IK.Finite
import IK.Selectors
/-! Unpruned diagram elimination, §3. Each request is attached to one
occurrence. A map with a prescribed image is checked at each pair of
corresponding nodes on the two paths. -/
namespace IK.Diagram
open Profiles F
variable {α : Type}

def Dom : Nat → Code α → Code α → Prop
 | 0,p,q => lab p ⊆ lab q
 | i+1,p,q => lab p ⊆ lab q ∧ ∀ c ∈ kids p, ∃ b ∈ kids q, Dom i c b

theorem dom_self (i) (p : Code α) : Dom i p p := by
  induction i generalizing p with
  | zero => exact fun _ h => h
  | succ i ih => exact ⟨fun _ h => h,fun c h => ⟨c,h,ih c⟩⟩

theorem dom_trans {i} {p q r : Code α} (g : Dom i p q) (h : Dom i q r) : Dom i p r := by
  induction i generalizing p q r with
  | zero => exact fun a e => h (g e)
  | succ i ih =>
    refine ⟨fun a e => h.1 (g.1 e),?_⟩
    intro a m
    obtain ⟨b,t,u⟩ := g.2 a m
    obtain ⟨c,k,v⟩ := h.2 b t
    exact ⟨c,k,ih u v⟩

def Up : Nat → List (Code α) → List (Code α) → Prop
 | _,[],[] => True
 | i,p::s,q::t => Dom i p q ∧ Up (i+1) s t
 | _,_,_ => False

theorem up_self (i) (s : List (Code α)) : Up i s s := by
  induction s generalizing i with
  | nil => trivial
  | cons p l ih => exact ⟨dom_self _ _,ih _⟩
theorem up_trans {i} {l s t : List (Code α)} (g : Up i l s) (h : Up i s t) : Up i l t := by
  induction l generalizing i s t <;> cases s <;> cases t <;> simp only [Up] at *
  all_goals first | contradiction | trivial | exact ⟨dom_trans g.1 h.1,by solve_by_elim [And.right]⟩
theorem up_head {i} {s t : List (Code α)} (g : Up i s t) : Dom i (hd s) (hd t) := by
  cases s <;> cases t <;> simp only [Up] at g <;> first | exact dom_self _ _ | exact g.1 | contradiction

abbrev Fam (α : Type) := Code α → Prop
inductive Occ (d : Nat) (A : Fam α) : Nat → List (Code α) → Prop
 | root {p} : A p → Occ d A d [p]
 | down {i s c} : Occ d A (i+1) s → c ∈ kids (hd s) → Occ d A i (c::s)

variable {d i : Nat} {A B : Fam α} {s t : List (Code α)}
theorem parent {c : Code α} (o : Occ d A i (c::s)) (u : s ≠ []) : Occ d A (i+1) s := by
  cases o with
  | root => contradiction
  | down p => exact p

theorem nonempty_occ (o : Occ d A i s) : s ≠ [] := by cases o <;> simp
theorem up_nonempty (o : Occ d A i s) (e : Up i s t) : t ≠ [] := by
  cases o <;> cases t <;> simp [Up] at *

structure Point (d : Nat) (A : Fam α) where
  i : Nat
  s : List (Code α)
  valid : Occ d A i s

def world (d : Nat) (A : Fam α) : Model α where
  W := Point d A
  le x y := x.i = y.i ∧ Up x.i x.s y.s
  R x y := x.i = y.i+1 ∧ ∃ c ∈ kids (hd x.s), y.s = c::x.s
  V p x := atom p ∈ lab (hd x.s)
  refl x := ⟨rfl,up_self _ _⟩
  trans := by
    rintro ⟨i,s,p⟩ ⟨j,t,q⟩ ⟨k,u,r⟩ ⟨rfl,a⟩ ⟨rfl,b⟩
    exact ⟨rfl,up_trans a b⟩
  mono := by
    rintro p ⟨i,s,x⟩ ⟨j,t,y⟩ ⟨rfl,h⟩ v
    have e := up_head h
    cases i with
    | zero => exact e v
    | succ i => exact e.1 v
  forth := by
    rintro ⟨i,s,p⟩ ⟨j,t,q⟩ ⟨k,u,r⟩ e f
    change (i = j+1 ∧ ∃ c ∈ kids (hd s), t = c::s) at e
    change i = k ∧ Up i s u at f
    rcases e with ⟨rfl,c,m,rfl⟩
    rcases f with ⟨rfl,h⟩
    obtain ⟨a,n,z⟩ := (up_head h).2 c m
    exact ⟨⟨j,a::u,.down r n⟩,⟨rfl,a,n,rfl⟩,rfl,z,h⟩
  back := by
    rintro ⟨i,s,p⟩ ⟨j,t,q⟩ ⟨k,u,r⟩ e f
    change (i = j+1 ∧ ∃ c ∈ kids (hd s), t = c::s) at e
    change j = k ∧ Up j t u at f
    rcases e with ⟨rfl,c,m,rfl⟩
    rcases f with ⟨rfl,h⟩
    cases u with
    | nil => exact False.elim (nonempty_occ r rfl)
    | cons a u =>
      have ne := up_nonempty p h.2
      have b := parent r ne
      have k : a ∈ kids (hd u) := by
        cases r with
        | root => contradiction
        | down _ e => exact e
      exact ⟨⟨_,u,b⟩,⟨rfl,a,k,rfl⟩,rfl,h.2⟩

def Local (p : Code α) : F α → Prop
 | .atom _ => True
 | .bot => bot ∉ lab p
 | .conj a b => (conj a b ∈ lab p ↔ a ∈ lab p ∧ b ∈ lab p)
 | .disj a b => (disj a b ∈ lab p ↔ a ∈ lab p ∨ b ∈ lab p)
 | .impl a b => impl a b ∈ lab p → a ∈ lab p → b ∈ lab p
 | .box a => box a ∈ lab p → ∀ c ∈ kids p, a ∈ lab c
 | .dia a => dia a ∈ lab p ↔ ∃ c ∈ kids p, a ∈ lab c

def Request (d : Nat) (A : Fam α) (i : Nat) (s : List (Code α)) : F α → Prop
 | .impl a b => impl a b ∉ lab (hd s) → ∃ t, Occ d A i t ∧ Up i s t ∧
     a ∈ lab (hd t) ∧ b ∉ lab (hd t)
 | .box a => box a ∉ lab (hd s) → ∃ t, Occ d A i t ∧ Up i s t ∧
     ∃ c ∈ kids (hd t), a ∉ lab c
 | _ => True

def Closed (S : List (F α)) (d : Nat) (A : Fam α) :=
  ∀ {i s}, Occ d A i s → ∀ a ∈ S, a.md ≤ i →
    Local (hd s) a ∧ Request d A i s a

variable {S : List (F α)}
theorem labels {i} {s t : List (Code α)} (h : Up i s t) :
    lab (hd s) ⊆ lab (hd t) := by
  cases i with
  | zero => exact up_head h
  | succ => exact (up_head h).1

theorem truth (h : Closed S d A) (a : F α) (ha : a.subs ⊆ S)
    (o : Occ d A i s) (k : a.md ≤ i) :
    (world d A).sat a ⟨i,s,o⟩ ↔ a ∈ lab (hd s) := by
  induction a generalizing i s with
  | atom _ => exact Iff.rfl
  | bot => exact iff_of_false id (h o _ (ha (mem_subs _)) k).1
  | conj a b u v | disj a b u v | impl a b u v =>
    have m := ha (mem_subs _)
    obtain ⟨loc,req⟩ := h o _ m k
    simp only [md,Nat.max_le] at k
    have j {n l} (t : Occ d A n l) (q : a.md ≤ n) :=
      u (by intro c z; apply ha; simp [subs,z]) t q
    have w {n l} (t : Occ d A n l) (q : b.md ≤ n) :=
      v (by intro c z; apply ha; simp [subs,z]) t q
    first
    | exact (and_congr (j o k.1) (w o k.2)).trans (Iff.symm loc)
    | exact (or_congr (j o k.1) (w o k.2)).trans (Iff.symm loc)
    | constructor
      · intro f
        apply Classical.byContradiction
        intro n
        obtain ⟨t,p,e,l,r⟩ := req n
        exact r ((w p k.2).mp (f ⟨i,t,p⟩ ⟨rfl,e⟩ ((j p k.1).mpr l)))
      · rintro p ⟨n,t,q⟩ ⟨rfl,e⟩ z
        apply (w q k.2).mpr
        exact (h q _ m (Nat.max_le.mpr k)).1 (labels e p) ((j q k.1).mp z)
  | box a u | dia a u =>
    have m := ha (mem_subs _)
    obtain ⟨loc,req⟩ := h o _ m k
    cases i with
    | zero => simp [md] at k
    | succ i =>
      have j {l} (t : Occ d A i l) := u (by intro c z; apply ha; simp [subs,z])
        t (Nat.le_of_succ_le_succ k)
      first
      | constructor
        · intro f
          apply Classical.byContradiction
          intro n
          obtain ⟨t,p,e,c,l,r⟩ := req n
          exact r ((j (.down p l)).mp (f ⟨_,t,p⟩ ⟨rfl,e⟩ ⟨_,_,.down p l⟩ ⟨rfl,c,l,rfl⟩))
        · rintro p ⟨_,t,q⟩ ⟨rfl,e⟩ ⟨n,v,r⟩ ⟨b,c,g,rfl⟩
          have b' : i = n := Nat.succ.inj b
          subst n
          exact (j r).mpr ((h q _ m k).1 (labels e p) c g)
      | constructor
        · rintro ⟨⟨n,v,r⟩,⟨b,c,g,rfl⟩,p⟩
          have b' : i = n := Nat.succ.inj b
          subst n
          exact loc.mpr ⟨c,g,(j r).mp p⟩
        · intro f
          obtain ⟨c,g,p⟩ := loc.mp f
          exact ⟨⟨_,_,.down o g⟩,⟨rfl,c,g,rfl⟩,(j (.down o g)).mpr p⟩

def realised (S : List (F α)) (M : Model α) (d : Nat) : Fam α :=
  fun p => ∃ x, profile S M d x = p

variable {M : Model α}
theorem occurs (o : Occ d (realised S M d) i s) : ∃ x, Path S M d i x s := by
  induction o with
  | root h =>
    obtain ⟨x,rfl⟩ := h
    exact ⟨x,.root x⟩
  | down _ e ih =>
    obtain ⟨x,p⟩ := ih
    rw [p.head] at e
    obtain ⟨y,k,rfl⟩ := (child_iff _ _ _ _ _).mp e
    exact ⟨y,.step p k⟩

theorem realised_occ {x} (p : Path S M d i x s) : Occ d (realised S M d) i s := by
  induction p with
  | root x => exact .root ⟨x,rfl⟩
  | step q e ih => exact .down ih (by rw [q.head]; exact (child_iff _ _ _ _ _).mpr ⟨_,e,rfl⟩)

theorem dom_move (S : List (F α)) (i) {x y : M.W} (l : M.le x y) :
    Dom i (profile S M i x) (profile S M i y) := by
  induction i generalizing x y with
  | zero => exact (Sim.move (S:=S) 0 l).labels
  | succ i ih =>
    refine ⟨(Sim.move (S:=S) (i+1) l).labels,?_⟩
    intro c m
    obtain ⟨v,r,rfl⟩ := (child_iff _ _ _ _ _).mp m
    obtain ⟨w,u,q⟩ := M.forth r l
    exact ⟨_,(child_iff _ _ _ _ _).mpr ⟨_,u,rfl⟩,ih q⟩

theorem lift_path {x y} (p : Path S M d i x s) (l : M.le x y) :
    ∃ t, Path S M d i y t ∧ Up i s t := by
  induction p generalizing y with
  | root => exact ⟨_,.root _,dom_move _ _ l,True.intro⟩
  | step _ e ih =>
    obtain ⟨u,r,k⟩ := M.back e l
    obtain ⟨t,q,g⟩ := ih k
    exact ⟨_,.step q r,dom_move _ _ l,g⟩

def Stock (S : List (F α)) := ∀ a ∈ S, a.subs ⊆ S
theorem realised_closed (M : Model α) (d : Nat) (cl : Stock S) :
    Closed S d (realised S M d) := by
  intro i s o a m k
  obtain ⟨x,p⟩ := occurs o
  have labAt := label_iff S M m i x
  rw [p.head]
  have sub := cl a m
  constructor
  · cases a with
    | atom => trivial
    | bot => exact fun g => labAt.mp g
    | conj a b | disj a b | impl a b =>
      have u := label_iff S M (a:=a) (sub (by simp [subs,mem_subs])) i x
      have v := label_iff S M (a:=b) (sub (by simp [subs,mem_subs])) i x
      first
      | exact labAt.trans (and_congr u.symm v.symm)
      | exact labAt.trans (or_congr u.symm v.symm)
      | exact fun g h => v.mpr (labAt.mp g x (M.refl _) (u.mp h))
    | box a | dia a =>
      cases i with
      | zero => simp [md] at k
      | succ i =>
        have u := label_iff S M (a:=a) (sub (by simp [subs,mem_subs])) i
        first
        | intro f c e
          obtain ⟨y,r,rfl⟩ := (child_iff _ _ _ _ _).mp e
          exact (u y).mpr (labAt.mp f x (M.refl _) y r)
        | constructor
          · intro f
            obtain ⟨y,r,t⟩ := labAt.mp f
            exact ⟨_,(child_iff _ _ _ _ _).mpr ⟨y,r,rfl⟩,(u y).mpr t⟩
          · rintro ⟨c,e,h⟩
            obtain ⟨y,r,rfl⟩ := (child_iff _ _ _ _ _).mp e
            exact labAt.mpr ⟨y,r,(u y).mp h⟩
  · cases a with
    | impl a b =>
      intro n
      rw [p.head] at n
      obtain ⟨y,l,u,v⟩ := fail_imp (mt labAt.mpr n)
      obtain ⟨t,q,e⟩ := lift_path p l
      refine ⟨t,realised_occ q,e,?_⟩
      rw [q.head]
      exact ⟨(label_iff _ _ (sub (by simp [subs,mem_subs])) i y).mpr u,
        mt (label_iff _ _ (sub (by simp [subs,mem_subs])) i y).mp v⟩
    | box a =>
      intro n
      rw [p.head] at n
      obtain ⟨y,z,l,u,v⟩ := fail_box (mt labAt.mpr n)
      obtain ⟨t,q,e⟩ := lift_path p l
      refine ⟨t,realised_occ q,e,?_⟩
      rw [q.head]
      cases i with
      | zero => simp [md] at k
      | succ i => exact ⟨_,(child_iff _ _ _ _ _).mpr ⟨z,u,rfl⟩,
          mt (label_iff _ _ (sub (by simp [subs,mem_subs])) i z).mp v⟩
    | _ => trivial

theorem occ_mono (e : ∀ c, A c → B c) (p : Occ d A i s) : Occ d B i s := by
  induction p with
  | root h => exact .root (e _ h)
  | down _ q ih => exact .down ih q
theorem req_mono (e : ∀ c, A c → B c) {a} (p : Request d A i s a) : Request d B i s a := by
  cases a with
  | impl | box =>
    intro h
    obtain ⟨t,m,g,k⟩ := p h
    exact ⟨_,occ_mono e m,g,k⟩
  | _ => trivial

/-- A deletion pass retains a diagram precisely when its local tests
and its requests pass relative to the old list. -/
def passes (S : List (F α)) (d : Nat) (A : Fam α) (c : Code α) :=
  ∀ i s, Occ d (fun p => p = c) i s → ∀ a ∈ S, a.md ≤ i →
    Local (hd s) a ∧ Request d A i s a

def contains (l : List (Code α)) : Fam α := fun c => c ∈ l
open Classical in
noncomputable def sweep (S : List (F α)) (d : Nat) (l : List (Code α)) :=
  l.filter fun c => decide (passes S d (contains l) c)

noncomputable def elim (S : List (F α)) (d : Nat) : Nat → List (Code α)
 | 0 => codes S d
 | n+1 => sweep S d (elim S d n)
theorem pass_iff (S : List (F α)) (d : Nat) (l : List (Code α)) (c) :
    c ∈ sweep S d l ↔ c ∈ l ∧ passes S d (contains l) c := by
  simp [sweep]

theorem single (o : Occ d A i s) :
    ∃ c, A c ∧ Occ d (fun p => p = c) i s := by
  induction o with
  | root h => exact ⟨_,h,.root rfl⟩
  | down _ k ih =>
    obtain ⟨c,m,p⟩ := ih
    exact ⟨c,m,.down p k⟩

theorem stable_closed (l : List (Code α)) (h : sweep S d l = l) :
    Closed S d (contains l) := by
  intro i s o a m k
  obtain ⟨c,u,p⟩ := single o
  have v : c ∈ sweep S d l := by rw [h]; exact u
  exact ((pass_iff S d l c).mp v).2 i s p a m k

theorem survives (h : Closed S d A) (inside : ∀ c, A c → c ∈ codes S d) (k) :
    ∀ c, A c → c ∈ elim S d k := by
  induction k with
  | zero => exact inside
  | succ k ih =>
    intro c m
    apply (pass_iff ..).mpr
    refine ⟨ih c m,?_⟩
    intro i s p a u t
    have q := h (occ_mono (B:=A) (by rintro _ rfl; exact m) p) a u t
    exact ⟨q.1,req_mono ih q.2⟩

theorem stabilises (S : List (F α)) (d n) :
    sweep S d (elim S d n) = elim S d n ∨ (elim S d n).length + n < (codes S d).length + 1 := by
  classical
  induction n with
  | zero => exact .inr (Nat.lt_succ_self _)
  | succ n ih =>
    rcases ih with g|g
    · left; rw [elim,g,g]
    · have h := List.filter_sublist (p:=fun c => decide (passes S d (contains (elim S d n)) c))
          (l:=elim S d n)
      have e : (elim S d (n+1)).Sublist (elim S d n) := h
      by_cases t : elim S d (n+1) = elim S d n
      · left; rw [t]; exact t
      · have lt := e.length_le
        have ne : (elim S d (n+1)).length ≠ (elim S d n).length :=
          fun b => t (e.eq_of_length b)
        exact .inr (by omega)

/-- Lemma 3.2, with a specific iteration cutoff. -/
theorem elimination (a : F α) (ha : a.subs ⊆ S) (cl : Stock S) (k : a.md ≤ d) :
    (¬ Valid .k a) ↔ ∃ c ∈ elim S d (cards S.length d + 1), a ∉ lab c := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro N _ x
    have incl : ∀ c, realised S N d c → c ∈ codes S d := by
      rintro _ ⟨y,rfl⟩
      exact profile_mem S N d y
    have m := survives (realised_closed N d cl) incl (cards S.length d + 1) _ ⟨x,rfl⟩
    exact (label_iff S N (ha (mem_subs _)) d x).mp
      (Classical.byContradiction (fun n => no ⟨_,m,n⟩))
  · rintro ⟨c,m,n⟩ h
    have z := stabilises S d (cards S.length d + 1)
    rw [count_codes] at z
    have g : Closed S d (contains (elim S d (cards S.length d + 1))) := stable_closed _ (z.resolve_right (by omega))
    exact n ((truth g a ha (.root m) k).mp (h (world d _) trivial _))
end IK.Diagram
