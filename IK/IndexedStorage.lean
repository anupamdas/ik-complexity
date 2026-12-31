import IK.IndexedStorageGrow

/-!
Peak space of the actual deterministic depth-first trace. The bound
counts fully expanded data, with no free retention of shared objects.
Every constructor in the instruction table has at most seven fields.
Charging eight words per constructor therefore pays for its tag and
all of its fields. Each natural x incurs another 8x words, even though
one machine word would suffice for the bounded counters. The read-only
indexed input is charged separately.
-/
namespace IK.Indexed
open Store
open IndexedZero (Input Row input row)

variable {α : Type} [DecidableEq α] {a : F α} {h : Nat} {b : Bool}

noncomputable def stateSize (s : State Cmd) := 8 * sizeOf s

def storeBound (n h : Nat) := 8 * ((h+1) * (limit (n+h) + 4))

theorem stack_size (l : List (Frame Cmd)) :
    sizeOf l = 1 + (l.map (Frame.volume sizeOf)).sum := by
  induction l with
  | nil => simp
  | cons f l ih =>
    rw [List.cons.sizeOf_spec,ih,List.map_cons,List.sum_cons]
    have cost : f.volume sizeOf = 1 + sizeOf f := by
      cases f with
      | left g x => cases g <;> simp [Frame.volume] <;> omega
      | right g a => cases g <;> cases a <;> simp [Frame.volume]
      | flip => rfl
    omega

theorem state_size (s : State Cmd) :
    stateSize s = 8 * s.volume sizeOf := by
  unfold stateSize
  cases s with
  | call c l => rw [State.call.sizeOf_spec,stack_size,State.volume]; omega
  | ret a l =>
    rw [State.ret.sizeOf_spec,stack_size,State.volume]
    cases a <;> simp <;> omega

theorem storage {a : F α} (e : Eval (step (input (Shared.stock a) a)) .start h b) :
    let u := input (Shared.stock a) a
    ∃ t, t+3 ≤ 4*2^h ∧ run (step u) (.call .start []) t = .ret b [] ∧
      (∀ j < t, ¬ (run (step u) (.call .start []) j).Halt) ∧
      ∀ j ≤ t, stateSize (run (step u) (.call .start []) j) ≤
        storeBound ((Shared.stock a).length+3) h := by
  let n := (Shared.stock a).length+3
  let u := input (Shared.stock a) a
  let R (i : Nat) := Room (n+i)
  have next (i c) (r : R i c) (y) (g : Child (step u c) y) : R (i+1) y :=
    (preserve ((Store.read a).grow (Nat.le_add_right n i)) r).child y g
  have cap (i) (v : i ≤ h) (c) (r : R i c) : sizeOf c ≤ limit (n+h) :=
    Nat.le_trans (Room.small r) (limit_mono (Nat.add_le_add_left v n))
  obtain ⟨t,cost,out,live,safe⟩ := e.volume R next trivial sizeOf cap
  refine ⟨t,cost,out,live,fun j v => ?_⟩
  rw [state_size]
  exact Nat.mul_le_mul_left 8 (safe j v)

theorem storeBound_mono {m n h k : Nat} (a : m ≤ n) (b : h ≤ k) :
    storeBound m h ≤ storeBound n k :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.succ_le_succ b)
    (Nat.add_le_add_right (limit_mono (Nat.add_le_add a b)) _))

theorem storeBound_poly {n h : Nat → Nat} (p : Resource.Polynomial n) (q : Resource.Polynomial h) :
    Resource.Polynomial (fun i => storeBound (n i) (h i)) := by
  unfold storeBound limit pathBound width
  repeat' first | exact p | exact q | exact Resource.Polynomial.const _ |
    apply Resource.Polynomial.add | apply Resource.Polynomial.mul

/-- Separate storage for the input array, ID list and root address. -/
def tableBound (n : Nat) := 8 * (3 + n*(3*n+8) + width n + n)

theorem table_size (a : F α) :
    8 * sizeOf (input (Shared.stock a) a) ≤ tableBound ((Shared.stock a).length+3) := by
  let S := Shared.stock a
  let n := S.length + 3
  have r : Table (input S a) n := Store.read a
  have v : ∀ q ∈ S.map (row S), sizeOf q ≤ 3*n+7 := by
    intro q m
    obtain ⟨x,g,rfl⟩ := List.mem_map.mp m
    have d := Nat.le_trans (md_le (a:=a) (b:=x) ((Shared.mem ..).mp g))
      (Nat.le_of_lt (depth_lt a))
    have tag : (row S x).tag ≤ 6 := by cases x <;> simp [row]
    have z := row_fits S x
    have e : sizeOf (row S x) =
        1+(row S x).tag+(row S x).left+(row S x).right+x.md := by
      rw [← IndexedZero.row_depth S x]; cases row S x; rfl
    rw [e]
    change x.md ≤ S.length at d
    unfold n
    omega
  have k := listSize v
  rw [List.length_map] at k
  have y := Nat.le_trans k (Nat.succ_le_succ (Nat.mul_le_mul_right _ (show S.length ≤ n by
    unfold n; omega)))
  change sizeOf (S.map (row S)) ≤ n*(3*n+8)+1 at y
  have l := r.source.small
  have w := r.root
  unfold tableBound
  apply Nat.mul_le_mul_left
  change 1 + (1 + sizeOf (S.map (row S))) + sizeOf (input S a).ids + (input S a).root ≤
    3 + n*(3*n+8) + width n + n
  omega

theorem tableBound_poly : Resource.Polynomial tableBound := by
  unfold tableBound width
  repeat' first | exact Resource.Polynomial.base | exact Resource.Polynomial.const _ |
    apply Resource.Polynomial.add | apply Resource.Polynomial.mul

theorem tableBound_mono {m n : Nat} (e : m ≤ n) : tableBound m ≤ tableBound n := by
  unfold tableBound width
  repeat' first | exact e | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

/-- The same trace, including the read-only rows and root pointer. -/
theorem storage_with_input (e : Eval (step (input (Shared.stock a) a)) .start h b) :
    let u := input (Shared.stock a) a
    let n := (Shared.stock a).length+3
    ∃ t, t+3 ≤ 4*2^h ∧ run (step u) (.call .start []) t = .ret b [] ∧
      (∀ j < t, ¬ (run (step u) (.call .start []) j).Halt) ∧
      ∀ j ≤ t, stateSize (run (step u) (.call .start []) j) + 8 * sizeOf u ≤
        storeBound n h + tableBound n := by
  obtain ⟨t,cost,out,live,safe⟩ := storage e
  exact ⟨t,cost,out,live,fun j v => Nat.add_le_add (safe j v) (table_size a)⟩

end IK.Indexed
