import IK.ResourceBlock
/-! Close the deterministic class search bound. The top-level enumeration,
class list, recursive generator continuations and pairwise map tests
are all charged. The same coefficient serves every positive depth. -/
namespace IK.Resource
open Profiles Diagram Probe
variable {α : Type} [DecidableEq α] {S : List (F α)} {p q : Code α} {i d B n k : Nat}

def totalSpace (B : Nat) := (B*frameFee B+4)+genFee B+1

theorem explore_space (a : F α) :
    (explore S d a).peak ≤ totalSpace (tower (S.length+3) d) := by
  let B := tower (S.length+3) d
  have c := tower_cap S.length d
  have h := (basic S.length d).2.1
  unfold explore totalSpace
  apply Nat.succ_le_succ
  apply grow_space c
  intro p v
  have t := block_space c v (heightCap S.length d + 1)
  have e := Nat.mul_le_mul_right (frameFee B) h
  simp only [both,neg,atom,bit]
  unfold B at e
  omega

theorem space_poly : Polynomial totalSpace := by
  unfold totalSpace frameFee poolFee genFee unitFee memFee goalWork atWork rootWork
  repeat' first | exact Polynomial.base | exact Polynomial.const _ |
    apply Polynomial.add | apply Polynomial.mul

def spaceLimit (n k : Nat) : Nat → Nat
 | 0 => (n+3)^k
 | d+1 => tower ((n+4)*(k+1)) (d+1)

theorem space_bound : ∃ k : Nat, ∀ {α : Type} [DecidableEq α] (S : List (F α))
    (d : Nat) (a : F α), a.subs ⊆ S → Stock S → a.md ≤ d →
    ((explore S d a).ans = true ↔ Valid .k a) ∧
    (explore S d a).peak ≤ spaceLimit S.length k d := by
  obtain ⟨k,g⟩ := space_poly
  refine ⟨k,?_⟩
  intro α inst S d a h cl m
  have c := (tower_cap S.length d).two
  refine ⟨explore_spec a h cl m,Nat.le_trans (explore_space a) (Nat.le_trans (g _ c) ?_)⟩
  cases d
  · exact Nat.le_refl _
  · exact absorb (S.length+3) k _

def decideSpace (a : F α) := explore (Shared.stock a) a.md a

theorem shared_space : ∃ k : Nat, ∀ {α : Type} [DecidableEq α] (a : F α),
    ((decideSpace a).ans = true ↔ Valid .k a) ∧
    (decideSpace a).peak ≤ spaceLimit (Shared.stock a).length k a.md := by
  obtain ⟨k,g⟩ := space_bound
  exact ⟨k,fun a => g _ _ a (stock_input a).1 (stock_input a).2 (Nat.le_refl _)⟩

theorem same_answer (a : F α) :
    (decideSpace a).ans = (decideTime a).ans ∧
    (decideTime a).ans = Diagram.check a ∧ (decideSpace a).ans = Diagram.stream a := by
  have x := explore_spec a (stock_input a).1 (stock_input a).2 (Nat.le_refl _)
  have y := solve_spec a (stock_input a).1 (stock_input a).2 (Nat.le_refl _)
  unfold decideSpace decideTime
  exact ⟨Bool.eq_iff_iff.mpr (x.trans y.symm),Bool.eq_iff_iff.mpr (y.trans (correct a).symm),
    Bool.eq_iff_iff.mpr (x.trans (stream_correct a).symm)⟩

/-- At fixed modal depth, this gives a polynomial peak at zero
and d nested exponentials with linear argument at d > 0. -/
theorem fixed_space : ∃ k : Nat, ∀ d : Nat, ∀ {α : Type} [DecidableEq α] (a : F α),
    a.md ≤ d → ((explore (Shared.stock a) d a).ans = true ↔ Valid .k a) ∧
      (explore (Shared.stock a) d a).peak ≤ spaceLimit a.len k d := by
  obtain ⟨k,g⟩ := space_bound
  refine ⟨k,?_⟩
  intro d α inst a h
  have e := g _ d a (stock_input a).1 (stock_input a).2 h
  refine ⟨e.1,Nat.le_trans e.2 ?_⟩
  have t := Shared.minimal a a.subs (fun _ m => m)
  have r : a.subs.length = a.len := by
    clear e h t
    induction a <;> simp [F.subs,F.len, *] <;> omega
  cases d with
  | zero => exact Nat.pow_le_pow_left (show (Shared.stock a).length+3 ≤ a.len+3 by omega) _
  | succ d =>
    have u := Nat.mul_le_mul_right (k+1) (show (Shared.stock a).length+4 ≤ a.len+4 by omega)
    exact tower_gap (((Shared.stock a).length+4)*(k+1)) ((a.len+4)*(k+1)) 0 (d+1) u

theorem tower_input (n d : Nat) : tower n d ≤ tower 1 (n+d) := by
  have low (i : Nat) : i ≤ tower 1 i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.le_trans (Nat.succ_le_succ ih) Nat.lt_two_pow_self
  induction d with
  | zero => exact low _
  | succ d ih =>
    rw [tower,Nat.add_succ,tower]
    exact Nat.pow_le_pow_right (by decide) ih

omit [DecidableEq α] in
theorem depth_len (a : F α) : a.md ≤ a.len := by
  induction a <;> simp [F.md,F.len] <;> omega

/-- Uniform tower bound on table-index operations. The tower starts
at one and has height linear in the ordinary symbol length. -/
theorem uniform_time : ∃ c : Nat, ∀ {α : Type} [DecidableEq α] (a : F α),
    ((decideTime a).ans = true ↔ Valid .k a) ∧
    (decideTime a).ticks ≤ tower 1 ((a.len+4)*c+(a.len+1)) := by
  obtain ⟨c,g⟩ := time_bound
  refine ⟨c,?_⟩
  intro α inst a
  have t := Shared.minimal a a.subs (fun _ m => m)
  have r : a.subs.length = a.len := by
    clear t; induction a <;> simp [F.subs,F.len, *] <;> omega
  have u := Nat.mul_le_mul_right c (show (Shared.stock a).length+4 ≤ a.len+4 by omega)
  have e := g _ a.md a (stock_input a).1 (stock_input a).2 (Nat.le_refl _)
  have m : ∀ i j, i ≤ j → tower 1 i ≤ tower 1 j := by
    intro i j h
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)
  exact ⟨e.1,Nat.le_trans e.2 (Nat.le_trans (tower_input ..)
    (m _ _ (by have := depth_len a; omega)))⟩
end IK.Resource
