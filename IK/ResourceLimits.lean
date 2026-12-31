import IK.ResourceLanguage
/-! Final estimates on the binary languages. Polynomial overheads
may be applied before the absorption step. -/
namespace IK.Resource.Input
open Profiles Diagram Probe

theorem poly_pair {f g : Nat → Nat} (a : Polynomial f) (b : Polynomial g) :
    ∃ k, ∀ B x y : Nat, 2 ≤ x → x ≤ B → 2 ≤ y → y ≤ B →
      f x + g y ≤ B^k := by
  obtain ⟨i,u⟩ := a; obtain ⟨j,v⟩ := b
  refine ⟨max i j + 1,fun B x y c d e h => ?_⟩
  have p := Nat.le_trans (u _ c) (Nat.le_trans (Nat.pow_le_pow_left d i)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_left i j)))
  have q := Nat.le_trans (v _ e) (Nat.le_trans (Nat.pow_le_pow_left h j)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_right i j)))
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.add_le_add p q)
    (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))

theorem front_up {s : List Bool} {B : Nat} (e : s.length+3 ≤ B) :
    frontFee s.length ≤ frontFee B := by
  have h : s.length ≤ B := by omega
  unfold frontFee price stockFee rowFee
  repeat' first | exact h | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem pre_up {s : List Bool} {B : Nat} (e : s.length+3 ≤ B) :
    1+pre s ≤ 1+frontFee B :=
  Nat.add_le_add_left (Nat.le_trans (pre_bound 0 (Nat.zero_le _)) (front_up e)) 1

theorem raw_time : ∃ k, ∀ v s,
    (time v s).ticks ≤ (tower (s.length+3) (s.length+1))^k := by
  obtain ⟨k,g⟩ := poly_pair (work_poly.add (Polynomial.const 1)) front_poly
  refine ⟨k,fun v s => ?_⟩
  let B := tower (s.length+3) (s.length+1)
  have e : s.length+3 ≤ B := floor .. 
  have t : 2 ≤ B := by omega
  cases h : canonical s with
  | none =>
    rw [time,h]
    exact Nat.le_trans (pre_up e) (Nat.le_trans
      (Nat.add_le_add_right (Nat.le_add_left _ (work B)) _) (g B B B t (Nat.le_refl _) t (Nat.le_refl _)))
  | some a =>
    have u := (canonical_iff ..).mp h
    let x := tower ((Shared.stock a).length+3) (a.md+1)
    have j : x ≤ B := by
      unfold x B
      rw [← u]
      exact Nat.le_trans (tower_mono (Nat.add_le_add_right (small_input a) 3) _)
        (level_mono _ (Nat.succ_le_succ (table_depth a)))
    have q := g B x B (large_cap _ _).two j t (Nat.le_refl _)
    have m := front_up e
    change _ ≤ B^k
    rw [← u] at m ⊢
    exact Nat.le_trans (time_direct v a) (Nat.le_trans
      (Nat.add_le_add (Nat.le_succ _) m) q)

theorem raw_space : ∃ k, ∀ v d s,
    (space v d s).peak ≤ (tower (s.length+3) d)^k := by
  obtain ⟨k,g⟩ := poly_pair (memory_poly.add (Polynomial.const 1)) front_poly
  refine ⟨k,fun v d s => ?_⟩
  let B := tower (s.length+3) d
  have e : s.length+3 ≤ B := floor ..
  have t : 2 ≤ B := by omega
  have fail : 1+pre s ≤ B^k := Nat.le_trans (pre_up e) (Nat.le_trans
      (Nat.add_le_add_right (Nat.le_add_left _ (memory B)) _) (g B B B t (Nat.le_refl _) t (Nat.le_refl _)))
  cases h : canonical s with
  | none => rw [space,h]; exact fail
  | some a =>
    by_cases b : a.md ≤ d
    · have u := (canonical_iff ..).mp h
      let x := tower ((Shared.stock a).length+3) d
      have j : x ≤ B := by
        unfold x B
        rw [← u]
        exact tower_mono (Nat.add_le_add_right (small_input a) 3) _
      have q := g B x B (tower_cap _ _).two j t (Nat.le_refl _)
      have m := front_up e
      change _ ≤ B^k
      rw [← u] at m ⊢
      exact Nat.le_trans (space_direct v a b) (Nat.le_trans
        (Nat.add_le_add (Nat.le_succ _) m) q)
    · rw [space,h]; simp only [if_neg b]; exact fail

theorem uniform (r : Nat) : ∃ c : Nat, ∀ v s,
    ((time v s).ans = true ↔ Language v s) ∧
    (time v s).ticks ^ r ≤ tower 1 ((s.length+4)*c+(s.length+1)) := by
  obtain ⟨k,g⟩ := raw_time
  refine ⟨k*r+1,fun v s => ⟨time_language _ _,?_⟩⟩
  apply Nat.le_trans (Nat.pow_le_pow_left (g v s) r)
  rw [← Nat.pow_mul]
  exact Nat.le_trans (absorb (s.length+3) (k*r) s.length) (tower_input ..)

theorem fixed (r : Nat) : ∃ c : Nat, ∀ v d s,
    ((space v d s).ans = true ↔ Fragment v d s) ∧
    (space v d s).peak ^ r ≤ spaceLimit s.length c d := by
  obtain ⟨k,g⟩ := raw_space
  refine ⟨k*r,fun v d s => ⟨space_language _ _ _,?_⟩⟩
  apply Nat.le_trans (Nat.pow_le_pow_left (g v d s) r)
  rw [← Nat.pow_mul]
  cases d
  · exact Nat.le_refl _
  · exact absorb (s.length+3) (k*r) _

/-- Both languages on the explicit syntax. These are counts in the
indexed-cell model. No identification of Lean evaluation with an
execution on a Turing machine is assumed. -/
theorem binary_search :
    (∃ c : Nat, ∀ v s, ((time v s).ans = true ↔ Language v s) ∧
      (time v s).ticks ≤ tower 1 ((s.length+4)*c+(s.length+1))) ∧
    (∃ k : Nat, ∀ v d s, ((space v d s).ans = true ↔ Fragment v d s) ∧
      (space v d s).peak ≤ spaceLimit s.length k d) := by
  simpa only [Nat.pow_one] using And.intro (uniform 1) (fixed 1)
end IK.Resource.Input
