import IK.MachineChoose
/-! Place the two endpoints and the chosen midpoint on one row.
The next challenge might request either subinterval. -/
namespace IK.Machine.Midpoint
open Tile
variable {σ : Type} [DecidableEq σ] {L : Local σ} {m k n : Nat} {f g x y : Tape σ}
  {u v : Bool}

def triple (f x g : Tape σ) : Tape (Triple σ) := fun i => ⟨f i,x i,g i⟩
def line (L : Local σ) (m k : Nat) (u : Bool) (f x g : Tape σ) : Line σ := fun i =>
  (u,⟨window (size m) (triple f x g) i,⟨u,false,decide (k=0),decide (k=size m-1)⟩,L.cap i⟩)

omit [DecidableEq σ] in
theorem at_window (m i) (f x g : Tape σ) :
    project (window (size m) (triple f x g) i) = window (size m) f i := by
  by_cases a : i = 0 <;> by_cases b : i+1 < size m <;>
    simp [project,window,triple,a,b]

theorem whole (s : k = 0 → agree (size m) f L.inputAt ∧ L.won (size m) g)
    (e : k = size m - 1 → Reach L (size m) 0 f g) :
    Whole (grid L) m k (line L m k u f x g) := by
  have tile (i) (b : i < size m) : (line L m k u f x g i).2 ∈ (grid L).tiles := by
    refine List.mem_filter.mpr ⟨(base L).raw_mem _ ?_,decide_eq_true ?_⟩
    · simp [base,line,Local.cap]; omega
    · simp only [Good,line,Local.left_null,decide_eq_true_eq,L.read,at_window]
      refine ⟨fun h => by simp [h,Local.cap],fun h => ⟨(s h).1 i b,(s h).2 i b⟩,
        fun h => e h i b⟩
  have := pos m
  refine ⟨tile,?_,?_,?_⟩
  · intro i h
    refine List.mem_filter.mpr ⟨pair L (tile i (by omega)) (tile _ h),decide_eq_true ?_⟩
    simp only [Local.Adj,line,window,h,if_true,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    simp [base,Local.cap]
    omega
  · intro h
    refine List.mem_filter.mpr ⟨letter L (tile 0 (pos m)),decide_eq_true ?_⟩
    simp [Local.Begins,line,Local.left_null,h]
  · intro h
    refine List.mem_filter.mpr ⟨letter L (tile (size m-1) (by omega)),decide_eq_true ?_⟩
    simp only [Local.Ends,line,Local.right_null,decide_eq_true_eq]
    exact ⟨by omega,h⟩

theorem next_row (t : Whole (grid L) m k (line L m k u f x g))
    (b : Whole (grid L) m (k+1)
      (line L m (k+1) v (if v then x else f) y (if v then g else x))) :
    Follows (grid L) m (line L m k u f x g)
      (line L m (k+1) v (if v then x else f) y (if v then g else x)) := by
  intro i a
  refine List.mem_filter.mpr ⟨pair L (t.tile _ a) (b.tile _ a),decide_eq_true ?_⟩
  cases v <;> simp [Half,line,Local.left_null,Local.right_null,window,triple]

theorem guess (d : k + n + 1 = size m)
    (s : k = 0 → agree (size m) f L.inputAt ∧ L.won (size m) g)
    (z : Reach L (size m) n f g) (u : Bool) :
    ∃ x, Whole (grid L) m k (line L m k u f x g) ∧
      Runs (grid L) m (k+1) n (line L m k u f x g) := by
  induction n generalizing f g k u with
  | zero => exact ⟨f,whole s (fun _ => z),trivial⟩
  | succ n ih =>
    obtain ⟨x,a,b⟩ := z
    have t : Whole (grid L) m k (line L m k u f x g) := whole s (by omega)
    refine ⟨x,t,fun v => ?_⟩
    have e : Reach L (size m) n (if v then x else f) (if v then g else x) := by
      cases v; exact a; exact b
    obtain ⟨y,h,q⟩ := ih (k:=k+1) (by omega) (by omega) e v
    exact ⟨_,rfl,h,fun _ => next_row t h,q⟩

theorem write (s : L.won (size m) g) (z : Reach L (size m) (size m - 1) L.inputAt g) :
    (grid L).wins m := by
  let p := line L m 0 false L.inputAt g g
  apply (equivalence p (insensitive L)).mpr
  have q := pos m
  have start : Runs (grid L) m 0 (size m-1+1) p := by
    intro u
    obtain ⟨x,h,w⟩ := guess (k:=0) (by omega) (fun _ => ⟨fun _ _ => rfl,s⟩) z u
    exact ⟨_,rfl,h,by omega,w⟩
  rwa [Nat.sub_add_cancel q] at start

theorem correct (L : Local σ) (h : 1 < size m) :
    (grid L).wins m ↔
      ∃ g, L.won (size m) g ∧ Reach L (size m) (size m-1) L.inputAt g :=
  ⟨read h,fun ⟨_,s,z⟩ => write s z⟩
end IK.Machine.Midpoint
