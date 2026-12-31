import IK.MachineRead
/-! An online action at the start of a row determines every response
in the row. The alphabet and table lists are independent of N. -/
namespace IK.Machine.Local
open Tile Tile.Square Profiles
variable {σ : Type} (L : Local σ) {m k n : Nat} {f : Tape σ} {u a : Bool}

def row (m k : Nat) (f : Tape σ) (u a : Bool) : Row (Cell σ) := fun i =>
  (u,⟨window (size m) f i,⟨u,a,decide (k=0),decide (k=size m-1)⟩,L.cap i⟩)

theorem left_null (N) (g : Tape σ) (i) :
    (window N g i).left = none ↔ i = 0 := by
  simp [window]

theorem right_null (N) (g : Tape σ) (i) :
    (window N g i).right = none ↔ ¬i+1 < N := by
  simp [window]

variable [DecidableEq σ] {L}
theorem write (e : k = 0 → ∀ i, i < size m → f i = L.inputAt i)
    (w : k = size m - 1 → L.won (size m) f) :
    Whole L.square m k (L.row m k f u a) := by
  have tile (i) (b : i < size m) : (L.row m k f u a i).2 ∈ L.square.tiles := by
    apply L.supplied
    · simp only [ValidCell,row,left_null,decide_eq_true_eq,read]
      exact ⟨fun h => by simp [h,cap],fun h => e h i b,fun h => w h i b⟩
    · exact Nat.min_le_right _ _
  have := pos m
  refine ⟨tile,?_,?_,?_⟩
  · intro i h
    apply L.in_hor (tile i (by omega)) (tile _ h)
    simp [Adj,row,window,h,← cap_step]
  · intro h
    apply L.in_first (tile 0 (pos m))
    simp [Begins,row,left_null,h]
  · intro h
    apply L.in_last (tile (size m - 1) (by omega))
    simp only [Ends,row,right_null,decide_eq_true_eq]
    exact ⟨by omega,h⟩

def Prior (L : Local σ) (m k : Nat) (p : Row (Cell σ)) (f : Tape σ) :=
  (k = 0 → ∀ i, i < size m → f i = L.inputAt i) ∧
  (0 < k → ∀ u a, Whole L.square m k (L.row m k f u a) →
    Follows L.square m p (L.row m k f u a))

theorem prepare (t : Whole L.square m k (L.row m k f u a))
    (l : L.permits (size m) f u a) :
    L.Prior m (k+1) (L.row m k f u a) (L.next (size m) f a) := by
  refine ⟨by omega,?_⟩
  intro _ u' a' s i b
  apply L.in_ver (t.tile _ b) (s.tile _ b)
  simp only [Below,row,left_null,right_null]
  exact ⟨trivial,trivial,l i b,rfl⟩

theorem construct {p : Row (Cell σ)} (d : k+n+1 = size m)
    (b : L.Prior m k p f) (t : L.Eval (size m) n f) : Runs L.square m k (n+1) p := by
  induction n generalizing p k f with
  | zero =>
    intro u
    have q : Whole L.square m k (L.row m k f u false) := write b.1 (fun _ => t)
    exact ⟨_,rfl,q,fun h => b.2 h _ _ q,trivial⟩
  | succ n ih =>
    intro u
    obtain ⟨a,l,w⟩ := t u
    have q : Whole L.square m k (L.row m k f u a) := write b.1 (by omega)
    exact ⟨_,rfl,q,fun h => b.2 h _ _ q,ih (by omega) (prepare q l) w⟩

theorem to_square (t : L.wins (size m)) : L.square.wins m := by
  let p := L.row m 0 L.inputAt false false
  have b : L.Prior m 0 p L.inputAt := ⟨fun _ _ _ => rfl,by omega⟩
  have := pos m
  apply (equivalence p L.insensitive).mpr
  have h := construct (n:=size m-1) (by omega) b t
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ size m)] at h

theorem correct (L : Local σ) (q : 1 < size m) :
    L.square.wins m ↔ L.wins (size m) := ⟨L.from_square q,to_square⟩

theorem reduction (L : Local σ) (h : 0 < m) :
    (¬Valid .k (L.square.reduce m)) ↔ L.wins (size m) := by
  have q : 1 < size m := Nat.lt_of_le_of_lt h Nat.lt_two_pow_self
  exact (L.square.reduction h).trans (L.correct q)

/-- An explicit bound on the number of tiles as a polynomial of the
alphabet size and input length. -/
def bound (s n : Nat) := (s+1)*(s*(s+1))*(16*(n+1))

theorem tile_bound (L : Local σ) :
    L.square.tiles.length ≤ bound L.symbols.length L.input.length := by
  apply Nat.le_trans (List.length_filter_le _ _)
  simp [raw,cross_length,windows,extras,show masks.length = 16 from rfl,bound]

theorem tables_bound (L : Local σ) :
    let b := bound L.symbols.length L.input.length
    L.square.tiles.length + L.square.initial.length + L.square.final.length +
       L.square.horizontal.length + L.square.vertical.length ≤
      b+2*b+2*b+(2*b)*(2*b)+(2*b)*(2*b) := by
  let b := bound L.symbols.length L.input.length
  have e : L.letters.length ≤ 2*b := by
    rw [letters,cross_length]; exact Nat.mul_le_mul_left 2 L.tile_bound
  have t : L.pairs.length ≤ 2*b*(2*b) := by
    rw [pairs,cross_length]; exact Nat.mul_le_mul e e
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply Nat.add_le_add
      · exact Nat.add_le_add L.tile_bound (Nat.le_trans (List.length_filter_le _ _) e)
      · exact Nat.le_trans (List.length_filter_le _ _) e
    · exact Nat.le_trans (List.length_filter_le _ _) t
  · exact Nat.le_trans (List.length_filter_le _ _) t

end IK.Machine.Local
