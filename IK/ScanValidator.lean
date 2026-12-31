import IK.ScanDecide
/-!
Validation and modal-depth measurement by bit programs. Repeated
bounded-depth tests produce the least accepted depth, in unary.
Malformed input returns a negative validation result.
-/
namespace IK.Resource.Scan
open F Input Stack Stack.Code

def well (w : Word) := check w.length w
def within (d : Nat) (w : Word) := check d w

theorem poly_well : Poly well := compiled Realizes.identity Realizes.identity
theorem poly_within (d) : Poly (within d) := by
  simpa only [length_ones,id] using compiled (Realizes.const (ones d)) Realizes.identity

theorem check_def (w d) :
    check d w = match canonical w with
      | none => []
      | some a => if a.md ≤ d then [true] else [] := by
  have t := correct d w
  unfold accepts at t
  rw [checked]
  cases h : canonical w <;> simp [h] at t ⊢ <;> simp [t]

theorem well_def (w) : well w = if (canonical w).isSome then [true] else [] := by
  rw [well,check_def]
  cases e : canonical w with
  | none => rfl
  | some a =>
    have p := table_depth a
    rw [(canonical_iff ..).mp e] at p
    simp [p]

theorem check_spec (w d) :
    check d w ≠ [] ↔ ∃ a : F Nat, canonical w = some a ∧ a.md ≤ d := by
  rw [check_def]
  cases canonical w <;> simp

theorem valid_syntax :
    ∃ B, Bound 0 B ∧ DTime (fun w => (canonical w).isSome = true) B :=
  poly_well.decides (by intro w; rw [well_def]; cases canonical w <;> simp)

theorem valid_fragment (d) :
    ∃ B, Bound 0 B ∧ DTime (fun w => ∃ a : F Nat, canonical w = some a ∧ a.md ≤ d) B :=
  (poly_within d).decides (fun w => check_spec w d)

def inc (w t : Word) := if check t.length w = [] then true::t else t

theorem inc_poly : BinaryPoly inc :=
  (compiled Realizes.identity.snd Realizes.identity.fst).ifNil
    (Realizes.identity.snd.cons true) Realizes.identity.snd

theorem iter_bound (w t : Word) (n) :
    (iter (inc w) t n).length ≤ t.length+n := by
  induction n generalizing t with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [iter]
    have := ih (inc w t)
    have h : (inc w t).length ≤ t.length + 1 := by unfold inc; split <;> simp
    omega

def measure (w : Word) := iter (inc w) [] w.length

theorem measure_poly : Poly measure :=
  Realizes.paramIterate (.const []) .identity inc_poly (Bound.base 0) (by
    intro w n j e u
    have := iter_bound w [] j
    simp only [List.length_nil,Nat.zero_add,id] at *
    omega)

theorem measured {w} {a : F Nat} (h : canonical w = some a) (n i : Nat) (e : i ≤ a.md) :
    iter (inc w) (ones i) n = ones (min (i+n) a.md) := by
  induction n generalizing i with
  | zero => rw [iter,Nat.add_zero,Nat.min_eq_left e]
  | succ n ih =>
    rw [iter]
    by_cases q : i = a.md
    · have b : inc w (ones i) = ones i := by simp [inc,check_def,h,q]
      rw [b,ih _ e,Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
    · have b : inc w (ones i) = ones (i+1) := by
        simp [inc,check_def,h,ones,List.replicate_succ,show ¬a.md ≤ i by omega]
      rw [b,ih _ (by omega),show i+1+n = i+(n+1) by omega]

theorem measure_ok {w} {a : F Nat} (h : canonical w = some a) : measure w = ones a.md := by
  have e := table_depth a; rw [(canonical_iff ..).mp h] at e
  have v := measured h w.length 0 (Nat.zero_le _)
  rw [Nat.zero_add,Nat.min_eq_right e] at v
  exact v
end IK.Resource.Scan
