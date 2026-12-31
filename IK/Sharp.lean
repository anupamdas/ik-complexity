import IK.Rounds
/-! Exactness of the IK modal budget on iterated boxes of top. -/
namespace IK.Round
open F

def iter : Nat → F Nat
  | 0 => top
  | d+1 => box (iter d)

theorem iter_depth (d : Nat) : (iter d).md = d := by
  induction d <;> simp [iter,md,top, *]
theorem iter_true (d : Nat) : Valid .k (iter d) := by
  induction d with
  | zero => exact fun M _ _ => M.always
  | succ d ih => exact fun M _ _ _ _ v _ => ih M trivial v

def chain : Model (F Nat) where
  W := Nat
  le := Eq
  R x y := x = y+1
  V p x := p.md ≤ x
  refl _ := rfl
  trans := Eq.trans
  forth := by rintro x y u e rfl; exact ⟨y,e,rfl⟩
  back := by rintro x y v e rfl; exact ⟨x,e,rfl⟩
  mono := by rintro p x y rfl; exact id

theorem iter_name (d x : Nat) : chain.sat (sharp (iter d)) x ↔ d ≤ x := by
  cases d with
  | zero => exact iff_of_true chain.always (Nat.zero_le _)
  | succ d =>
    change (iter (d+1)).md ≤ x ↔ _
    rw [iter_depth]

theorem iter_rule (d x : Nat) {a} (h : a ∈ (iter d).subs) :
    chain.sat (rule false a) (x+1) := by
  induction d with
  | zero =>
    simp [iter,top,subs] at h
    rcases h with rfl|rfl <;> exact chain.always
  | succ d ih =>
    rw [iter,subs] at h
    rcases List.mem_cons.mp h with rfl|h
    · refine ⟨⟨?_,?_⟩,chain.always⟩
      · rintro _ rfl t _ rfl y s
        have b := (iter_name (d+1) (x+1)).mp t
        change x+1 = Nat.succ y at s
        exact (iter_name d y).mpr (by omega)
      · rintro _ rfl t
        have b := (iter_name d x).mp (t (x+1) rfl x rfl)
        exact (iter_name (d+1) (x+1)).mpr (by omega)
    · exact ih h

theorem iter_theta (d r x : Nat) (e : r ≤ x) :
    chain.sat (theta (delta false (iter d).subs) r) x := by
  induction r generalizing x with
  | zero => exact chain.always
  | succ r ih =>
    cases x with
    | zero => omega
    | succ x =>
      refine ⟨(meet_sat ..).mpr ?_,?_⟩
      · intro a h
        obtain ⟨b,t,rfl⟩ := List.mem_map.mp h
        exact iter_rule d x t
      · rintro _ rfl y h
        change x+1 = Nat.succ y at h
        exact ih y (by omega)

theorem exact_budget (d r : Nat) :
    Succeeds false (iter d).subs (iter d) r ↔ d ≤ r := by
  constructor
  · intro h
    exact (iter_name d r).mp (h chain trivial r r rfl (iter_theta d r r (Nat.le_refl _)))
  · intro e
    exact enough false (fun _ z => z) (by rwa [iter_depth]) (iter_true d)
end IK.Round
