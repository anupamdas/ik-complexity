import IK.DepthOne
/-! Column and row tests. Coordinates are numbers in [0,2^m);
their row-major index is pack m column row. -/
namespace IK.Tile
variable {m i j : Nat}
def slice (m o x : Nat) := (x / 2^o) % size m
theorem slice_lt (m o x) : slice m o x < size m := Nat.mod_lt _ (pos m)
theorem slice_low (m i) : slice m 0 i = lo m i := by simp [slice,lo]
theorem slice_high (h : i < size (m+m)) : slice m m i = hi m i :=
  Nat.mod_eq_of_lt (halves h).2

namespace Cond
def window (m o : Nat) : Cond → Cond
 | yes => yes
 | no => no
 | bit s k v => if k < m then bit s (k+o) v else if v then no else yes
 | both a b => both (window m o a) (window m o b)
 | either a b => either (window m o a) (window m o b)

theorem window_iff (m o i j) (c) :
    holds i j (window m o c) ↔ holds (slice m o i) (slice m o j) c := by
  induction c with
  | yes | no => exact Iff.rfl
  | both _ _ a b => exact and_congr a b
  | either _ _ a b => exact or_congr a b
  | bit s k v =>
    cases s <;> cases v <;> by_cases q : k < m <;>
      simp [window,holds,addr,slice,size,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,q]

theorem window_cost (m o) (c : Cond) : (window m o c).units = c.units := by
  induction c with
  | bit s k v => cases v <;> by_cases q : k < m <;> simp [window,q,units]
  | _ => simp [window,units, *]

def same (m : Nat) := all equal m
theorem same_iff (a : i < size m) (b : j < size m) : holds i j (same m) ↔ i = j := by
  rw [same,holds_all]
  exact ⟨fun h => Binary.bit_eq a b (fun k l => (equal_iff k).mp (h k l)),
    by rintro rfl; exact fun _ _ => (equal_iff _).mpr rfl⟩

theorem same_cost (m) : (same m).units ≤ 16*m+3 :=
  Nat.le_trans (amount_all (f:=equal) (k:=15) (fun _ => Nat.le_refl _) m) (by omega)

def horizontal (m : Nat) := both (window m 0 (inc m)) (window m m (same m))
def vertical (m : Nat) := both (window m 0 (same m)) (window m m (inc m))

theorem horizontal_iff (h : 0 < m) (a : i < size (m+m)) (b : j < size (m+m)) :
    holds i j (horizontal m) ↔ lo m j = lo m i + 1 ∧ hi m i = hi m j := by
  rw [horizontal,holds,window_iff,window_iff,inc_iff h (slice_lt ..) (slice_lt ..),
    same_iff (slice_lt ..) (slice_lt ..),slice_low,slice_low,slice_high a,slice_high b]

theorem vertical_iff (h : 0 < m) (a : i < size (m+m)) (b : j < size (m+m)) :
    holds i j (vertical m) ↔ lo m i = lo m j ∧ hi m j = hi m i + 1 := by
  rw [vertical,holds,window_iff,window_iff,same_iff (slice_lt ..) (slice_lt ..),
    inc_iff h (slice_lt ..) (slice_lt ..),slice_low,slice_low,slice_high a,slice_high b]

theorem table_cost (m) :
    (horizontal m).units ≤ 64*m+34 ∧ (vertical m).units ≤ 64*m+34 := by
  simp only [horizontal,vertical,units,window_cost]
  have := same_cost m
  have := amount_inc m
  omega
end Cond

theorem first_iff (m i : Nat) : i = 0 ↔ lo m i = 0 ∧ hi m i = 0 := by
  constructor
  · rintro rfl; simp [lo,hi]
  · rintro ⟨a,b⟩
    have := unpack m i
    simpa [a,b,pack] using this.symm

theorem last_index (m : Nat) :
    pack m (size m-1) (size m-1) = size (m+m)-1 := by
  have p := pos m
  have t : size (m+m) = size m * size m := Nat.pow_add .. 
  rw [pack,t,Nat.mul_sub,Nat.mul_one]
  have q := Nat.mul_le_mul_left (size m) p
  rw [Nat.mul_one] at q
  omega

theorem last_iff (m i : Nat) :
    i = size (m+m)-1 ↔ lo m i = size m-1 ∧ hi m i = size m-1 := by
  rw [← last_index]
  have q := pos m
  have z : size m-1 < size m := by omega
  constructor
  · rintro rfl; exact ⟨lo_pack z _,hi_pack z _⟩
  · rintro ⟨a,b⟩; have h := (unpack m i).symm; rwa [a,b] at h
end IK.Tile
