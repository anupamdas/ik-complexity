import IK.Ultra
import IK.Flatten
/-! All finite modal unfoldings suffice for IK4. The compactness and
transitive closure arguments here are independent of IPC interpolation. -/
namespace IK
open F
variable {α : Type}

def reach (M : Model α) : Model α :=
  { M with
    R := fun x y => ∃ k, Walk M x y (k+1)
    forth := by
      rintro x y u ⟨k,p⟩ l
      obtain ⟨v,q,r⟩ := p.forth l
      exact ⟨v,⟨k,q⟩,r⟩
    back := by
      rintro x y v ⟨k,p⟩ l
      obtain ⟨u,q,r⟩ := p.back l
      exact ⟨u,⟨k,q⟩,r⟩ }

theorem reach_tr (M : Model α) : (reach M).Tr := by
  rintro x y z ⟨i,p⟩ ⟨j,q⟩
  exact ⟨i+1+j,p.add q⟩

namespace Round
variable {S : List (F α)} {N : Model (F α)} {x y : N.W}
def Always (N : Model (F α)) (S : List (F α)) (x : N.W) :=
  ∀ r, N.sat (theta (delta true S) r) x

theorem Always.future (h : Always N S x) (l : N.le x y) : Always N S y :=
  fun i => N.persist _ l (h i)
theorem Always.child (h : Always N S x) (r : N.R x y) : Always N S y :=
  fun i => (h (i+1)).2 x (N.refl _) y r
theorem Always.walk (h : Always N S x) {k} (p : Walk N x y k) : Always N S y := by
  induction p with
  | nil => exact h
  | next e _ ih => exact ih (h.child e)

theorem Always.atRule (h : Always N S x) {a} (m : a ∈ S) :
    N.sat (rule true a) x := delta_get (h 1).1 m

theorem along_box {a : F α} (m : box a ∈ S) (h : Always N S x)
    (b : N.V (box a) x) {k} (p : Walk N x y (k+1)) : N.sat (sharp a) y := by
  induction k generalizing x with
  | zero => exact (h.atRule m).1.1 x (N.refl _) b x (N.refl _) y p.one
  | succ k ih =>
    cases p with
    | next e q =>
      exact ih (h.child e) ((h.atRule m).2 x (N.refl _) b x (N.refl _) _ e) q

theorem along_dia {a : F α} (m : dia a ∈ S) (h : Always N S x)
    (b : N.sat (sharp a) y) {k} (p : Walk N x y (k+1)) : N.V (dia a) x := by
  induction k generalizing x with
  | zero => exact (h.atRule m).1.2 x (N.refl _) ⟨y,p.one,b⟩
  | succ k ih =>
    cases p with
    | next e q => exact (h.atRule m).2 x (N.refl _) ⟨_,e,ih (h.child e) q⟩

theorem total_truth (a : F α) (ha : a.subs ⊆ S) (h : Always N S x) :
    N.sat (sharp a) x ↔ (strip (reach N)).sat a x := by
  induction a generalizing x with
  | atom _ | bot => exact Iff.rfl
  | conj a b i j | disj a b i j | impl a b i j =>
    have u := i (by intro c m; apply ha; simp [subs,m]) (x:=x) h
    have v := j (by intro c m; apply ha; simp [subs,m]) (x:=x) h
    first
    | exact and_congr u v
    | exact or_congr u v
    | exact forall_congr' fun y => forall_congr' fun l =>
        imp_congr (i (by intro c m; apply ha; simp [subs,m]) (h.future l))
          (j (by intro c m; apply ha; simp [subs,m]) (h.future l))
  | box a i =>
    have m := ha (mem_subs _)
    have u : a.subs ⊆ S := by intro c q; apply ha; simp [subs,q]
    constructor
    · rintro b y l z ⟨k,p⟩
      have g := h.future l
      exact (i u (g.walk p)).mp (along_box m g (N.mono l b) p)
    · intro t
      apply (h.atRule m).1.2 x (N.refl _)
      intro y l z e
      exact (i u ((h.future l).child e)).mpr (t y l z ⟨0,.next e (.nil _)⟩)
  | dia a i =>
    have m := ha (mem_subs _)
    have u : a.subs ⊆ S := by intro c q; apply ha; simp [subs,q]
    constructor
    · intro b
      obtain ⟨y,s,p⟩ := (h.atRule m).1.1 x (N.refl _) b
      exact ⟨y,⟨0,.next s (.nil _)⟩,(i u (h.child s)).mp p⟩
    · rintro ⟨y,⟨k,p⟩,e⟩
      exact along_dia m h ((i u (h.walk p)).mpr e) p

theorem compact (q a : F α)
    (h : ∀ n : Nat, ∃ M : Model α, ∃ x, M.sat (theta q n) x ∧ ¬M.sat a x) :
    ∃ M : Model α, ∃ x, (∀ n, M.sat (theta q n) x) ∧ ¬ M.sat a x := by
  obtain ⟨U,tail⟩ := Ultra.tails
  obtain ⟨M,f⟩ := Classical.skolem.mp h
  obtain ⟨w,g⟩ := Classical.skolem.mp f
  refine ⟨U.product M,w,?_,?_⟩
  · intro n
    apply (U.los M _ w).mpr
    apply U.up (tail n)
    intro i le
    suffices ∀ j, n ≤ j → (M i).sat (theta q j) (w i) → (M i).sat (theta q n) (w i)
      from this i le (g i).1
    intro j lt
    induction lt with
    | refl => exact id
    | step l ih => exact fun p => ih (trim _ _ _ _ p)
  · intro p
    exact U.no (U.all (fun i => (g i).2)) ((U.los M _ w).mp p)

/-- Eventual completeness of the modal tests with propagation. -/
theorem eventual {a : F α} (ha : a.subs ⊆ S) :
    Valid .k4 a ↔ ∃ r, Succeeds true S a r := by
  constructor
  · intro v
    apply Classical.byContradiction
    intro no
    have bad (r) : ∃ M : Model (F α), ∃ x, M.sat (theta (delta true S) r) x ∧
        ¬M.sat (sharp a) x := by
      apply Classical.byContradiction
      intro nh
      apply no
      refine ⟨r,?_⟩
      intro M _ _ x _ g
      exact Classical.byContradiction fun p => nh ⟨M,x,g,p⟩
    obtain ⟨M,x,h,k⟩ := compact _ _ bad
    exact k ((total_truth a ha (N:=M) (x:=x) h).mpr
      (v (strip (reach M)) (reach_tr M) x))
  · rintro ⟨r,e⟩
    exact sound e

def checkRound [DecidableEq α] (S : List (F α)) (a : F α) (r : Nat) :=
  Search.check (test true S a r)
theorem complete_search [DecidableEq α] (a : F α) :
    Valid .k4 a ↔ ∃ r, checkRound a.subs a r = true := by
  simp only [checkRound,Search.correct]
  exact eventual (fun _ z => z)
end Round
end IK
