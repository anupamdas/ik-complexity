import IK.ProofResults

/-! Proposition A.1 and Corollary A.2 with hypotheses on rooted
finite posets that satisfy the given stage everywhere. -/
namespace IK.Types
open F Polarity Profiles IPC
variable {α : Type} {S H : List (F α)} {p c : F α} {P : Pitts (F α)} {k : Nat}
  {M : Model (F α)} {x : M.W} {b : Bool}

structure Whole (P : Pitts (F α)) (S : List (F α)) (k : Nat)
    (M : Model (F α)) (x : M.W) : Prop where
  finite : ∃ n, Covered M n
  rooted : ∀ y, M.le x y
  antisymm : ∀ y z, M.le y z → M.le z y → y = z
  ordinary : ∀ y z, ¬M.R y z
  stage : ∀ y, M.sat (E P true S k) y

namespace Cone
variable (M : Model (F α)) (x : M.W)
abbrev World := {f : M.W → Prop // ∃ y, M.le x y ∧ M.le y = f}

def plain : Model (F α) where
  W := World M x
  le f g := ∀ y, g.val y → f.val y
  refl _ _ := id
  trans s t y z := s y (t y z)
  R _ _ := False
  forth h := h.elim
  back h := h.elim
  V a f := ∀ y, f.val y → M.V a y
  mono h t y z := t y (h y z)

variable {M x} {y z : M.W}
def pt (h : M.le x y) : (plain M x).W := ⟨_,y,h,rfl⟩
theorem rep (q : (plain M x).W) : ∃ y, ∃ h : M.le x y, q = pt h := by
  obtain ⟨y,h,e⟩ := q.property
  exact ⟨y,h,Subtype.ext e.symm⟩
theorem order (h : M.le x y) (t : M.le x z) :
    (plain M x).le (pt h) (pt t) ↔ M.le y z :=
  ⟨fun g => g z (M.refl _),fun g _ v => M.trans g v⟩
theorem at_var (h : M.le x y) (a : F α) : M.V a y ↔ (plain M x).V a (pt h) :=
  ⟨fun t _ g => M.mono g t,fun t => t _ (M.refl _)⟩

theorem at_form (h : M.le x y) (a : F (F α)) (d : a.md = 0) :
    M.sat a y ↔ (plain M x).sat a (pt h) := by
  let R := fun z (q : (plain M x).W) => ∃ t : M.le x z, q = pt t
  have step : ∀ {y q z}, R y q → M.le y z → ∃ w, R z w ∧ (plain M x).le q w := by
    rintro y q z ⟨t,rfl⟩ l
    exact ⟨pt (M.trans t l),⟨_,rfl⟩,(order ..).mpr l⟩
  have lift : ∀ {y q w}, R y q → (plain M x).le q w → ∃ z, R z w ∧ M.le y z := by
    rintro y q w ⟨t,rfl⟩ l
    obtain ⟨z,u,rfl⟩ := rep w
    exact ⟨z,⟨u,rfl⟩,(order ..).mp l⟩
  have j := ipc_transfer M (plain M x) R id step lift
    (by rintro _ _ ⟨t,rfl⟩ b; exact at_var t b) a d (x:=y) (y:=pt h) ⟨h,rfl⟩
  rwa [rename_id] at j

def base (M : Model (F α)) (x : M.W) := pt (M.refl x)
theorem finite (f : ∃ n, Covered M n) (x : M.W) : ∃ n, Covered (plain M x) n := by
  classical
  obtain ⟨n,l,t,g⟩ := f
  let p := fun y => if h : M.le x y then pt h else base M x
  refine ⟨n,l.map p,by simpa using t,?_⟩
  intro q; obtain ⟨y,h,rfl⟩ := rep q
  exact List.mem_map.mpr ⟨y,g _,dif_pos h⟩

theorem all (t : At P S k M x) : Whole P S k (plain M x) (base M x) := by
  refine ⟨finite t.1 _,fun q y _ => ?_,fun f g u v => ?_,fun _ _ => id,?_⟩
  · obtain ⟨z,h,rfl⟩ := rep q
    exact M.trans h (by assumption)
  · exact Subtype.ext (funext fun y => propext ⟨v y,u y⟩)
  · intro q; obtain ⟨y,h,rfl⟩ := rep q
    exact (at_form h _ (E_md ..)).mp (M.persist _ h t.2)

theorem theory (S : List (F α)) (M : Model (F α)) (x : M.W) :
    typeOf S M x = typeOf S (plain M x) (base M x) := by
  funext a
  apply propext
  constructor
  · rintro ⟨⟨b,t⟩,q⟩
    exact ⟨⟨b,t⟩,(at_form (M.refl x) a (depth t)).mp q⟩
  · rintro ⟨⟨b,t⟩,q⟩
    exact ⟨⟨b,t⟩,(at_form (M.refl x) a (depth t)).mpr q⟩

theorem terminal (test : ∀ (M : Model (F α)) x, Whole P S k M x → M.V c x →
    ∃ t, Extreme S b M x t) : Terminal P S k c b := by
  intro M x h u
  obtain ⟨q,_,top,cmp⟩ := test (plain M x) _ (all h) ((at_var (M.refl x) _).mp u)
  obtain ⟨y,t,rfl⟩ := rep q
  refine ⟨y,t,?_,?_⟩
  · intro z g
    exact (order (M.trans t g) t).mp (top _ ((order t (M.trans t g)).mpr g))
  · intro z g a m l
    have d := cmp (pt g) ((order (M.refl x) g).mpr g) a m l
    rw [← at_var t,← at_var g] at d
    exact d
end Cone

theorem whole_bound (heads : Heads S H) {C : F α → List (Theory α)}
    (cover : ∀ c ∈ H, ∀ (M : Model (F α)) x, Whole P S k M x → M.V c x → typeOf S M x ∈ C c) :
    ∃ r, k ≤ r ∧ r ≤ k + (H.map (contribution H.length C)).sum ∧ Stable P S r := by
  apply signed_bound (lyndon _) heads
  intro c m M x g u
  rw [Cone.theory S M x]
  exact cover _ m _ _ (Cone.all g) ((Cone.at_var (M.refl x) _).mp u)

theorem whole_terminal (heads : Heads S H)
    (test : ∀ c ∈ H, ∃ b, ∀ (M : Model (F α)) x,
      Whole P S k M x → M.V c x → ∃ t, Extreme S b M x t) :
    ∃ r, k ≤ r ∧ r ≤ k + (H.map (terminalCharge H.length)).sum ∧ Stable P S r := by
  apply terminal_bound (lyndon _) heads
  intro c m
  obtain ⟨b,h⟩ := test _ m
  exact ⟨b,Cone.terminal h⟩

theorem small_charge (P : Pitts (F α)) (heads : Heads S H) (h : H.length ≤ 2) :
    ∃ r, r ≤ (H.map charge).sum ∧ (H.map charge).sum ≤ 20 ∧ Stable P S r := by
  classical
  have other : ∃ f : F α → F α, ∀ a ∈ H, Rest S a (f a) := by
    match H with
    | [] => exact ⟨id,by simp⟩
    | [c] =>
      refine ⟨id,?_⟩
      intro a t b m l
      exact .inl ((List.mem_singleton.mp (heads _ m l)).trans (List.mem_singleton.mp t).symm)
    | [c,p] =>
      refine ⟨fun a => if a = c then p else c,?_⟩
      intro a t b m l
      have u := heads _ m l
      simp at t u
      dsimp only
      split
      · next e => rwa [e]
      · next e => rw [t.resolve_left e]; exact u.symm
    | _::_::_::_ => simp at h
  obtain ⟨f,t⟩ := other
  obtain ⟨r,u,v⟩ := small_tally P (lyndon _) heads f t
  have z (l : List (F α)) : (l.map charge).sum ≤ 10*l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have w : charge a ≤ 10 := by cases a <;> simp [charge]
      rw [List.map_cons,List.sum_cons,List.length_cons]; omega
  exact ⟨r,u,by have := z H; omega,v⟩
end IK.Types
