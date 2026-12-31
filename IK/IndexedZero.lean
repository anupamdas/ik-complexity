import IK.IndexedZeroCorrect

/-! The depth-zero case of the sharp time theorem. The transition
system takes a shared table, produces the correct validity bit, and
reaches it within a uniform singly exponential number of transitions. -/
namespace IK.IndexedZero
open Profiles Diagram Resource

variable {α : Type} [DecidableEq α] {S : List (F α)}

theorem subsets_map {β γ : Type} (f : β → γ) (l : List β) :
    subsets (l.map f) = (subsets l).map (List.map f) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons,subsets,List.map_append,ih,List.map_map]
    rfl

theorem pack_all (S : List (F α)) :
    subsets (S.map (idx S)) = (codes S 0).map (pack S) := by
  rw [subsets_map,codes,List.map_map]
  rfl

omit [DecidableEq α] in
theorem inside (S : List (F α)) (k : Nat) :
    ∀ q ∈ elim S 0 k, lab q ⊆ S := by
  induction k with
  | zero =>
    intro q h
    obtain ⟨l,m,rfl⟩ := List.mem_map.mp h
    exact sub_stock m
  | succ k ih => exact fun q h => ih _ ((pass_iff ..).mp h).1

theorem after_rounds (g : F α) (h : Stock S) (k) :
    remaining (input S g) k (subsets (S.map (idx S))) = (elim S 0 k).map (pack S) := by
  induction k with
  | zero => exact pack_all S
  | succ k ih =>
    classical
    rw [remaining,ih,List.filter_map,elim,sweep]
    congr 1
    apply List.filter_congr
    intro p m
    rw [Bool.eq_iff_iff,Function.comp_apply,decide_eq_true_eq]
    exact legal_iff _ (inside _ _ _ m) (inside _ _) h

theorem answer_iff (a : F α) (h : a.subs ⊆ S) (cl : Stock S) (m : a.md = 0) :
    answer (input S a) = true ↔ Valid .k a := by
  unfold answer
  have t : (input S a).ids = S.map (idx S) := rfl
  rw [t,List.length_map,after_rounds _ cl,allHaveB,List.all_map,List.all_eq_true]
  have e := elimination a h cl (Nat.le_of_eq m)
  have f := h (F.mem_subs a)
  constructor
  · intro g
    apply Classical.byContradiction
    intro n
    obtain ⟨p,r,z⟩ := e.mp n
    exact z ((has_iff (inside _ _ _ r) f).mp (g p r))
  · intro g p r
    apply (has_iff (inside _ _ _ r) f).mpr
    exact Classical.byContradiction fun z => e.mpr ⟨p,r,z⟩ g

/-! There is one control table and one exponent, both fixed before
choosing the input, the name type or its representation. -/
theorem sharp : ∃ c : Nat, ∀ {α : Type} [DecidableEq α] (a : F α), a.md = 0 →
    ∃ b : Bool, (b = true ↔ Valid .k a) ∧
      Runs (input (Shared.stock a) a) (tower (((Shared.stock a).length+4)*c) 1) b := by
  obtain ⟨k,g⟩ := poly
  refine ⟨k+1,?_⟩
  intro α inst a h
  let S := Shared.stock a
  let u := input S a
  let B := tower (S.length+3) 1
  obtain ⟨r,s⟩ := stock_input a
  refine ⟨answer u,answer_iff a r s h,?_⟩
  have t : u.ids.length = S.length := (size a S).2
  have l : u.ids.length ≤ B := by
    rw [t]
    have w : S.length + 2 ≤ B := (large_cap S.length 0).width
    omega
  have c : 2^u.ids.length ≤ B := by rw [t]; exact card_cap S.length 0
  exact (executes u l c).mono (Nat.le_trans (g B (large_cap _ _).two) (absorb (S.length+3) k 0))

end IK.IndexedZero
