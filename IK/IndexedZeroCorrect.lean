import IK.IndexedZeroSchedule

/-! Interpretation of indexed root labels by leaves of diagrams.
The Boolean part is checked against the semantic deletion operation
directly. The operational theorem uses no annotations on that operation. -/
namespace IK.IndexedZero
open Profiles Diagram

variable {α : Type} [DecidableEq α] {S : List (F α)} {p q : Code α} {ps : List (Code α)}
  {a x y : F α}

def pack (S : List (F α)) (p : Code α) := (lab p).map (idx S)

theorem has_iff (hp : lab p ⊆ S) (hx : x ∈ S) :
    Has (idx S x) (pack S p) = true ↔ x ∈ lab p := by
  rw [Has,decide_eq_true_eq,pack,List.mem_map]
  constructor
  · rintro ⟨y,m,e⟩
    exact (idx_inj (hp m) hx).mp e ▸ m
  · exact fun m => ⟨x,m,rfl⟩

theorem incl_iff (hp : lab p ⊆ S) (hq : lab q ⊆ S) :
    SubsetB (pack S p) (pack S q) = true ↔ lab p ⊆ lab q := by
  rw [SubsetB,pack,List.all_map,List.all_eq_true]
  constructor
  · exact fun h x m => (has_iff hq (hp m)).mp (h x m)
  · exact fun h x m => (has_iff hq (hp m)).mpr (h m)

theorem offers_iff (hp : lab p ⊆ S) (h : ∀ q ∈ ps, lab q ⊆ S)
    (hx : x ∈ S) (hy : y ∈ S) :
    Offers (pack S p) (idx S x) (idx S y) (ps.map (pack S)) = true ↔
      ∃ q ∈ ps, lab p ⊆ lab q ∧ x ∈ lab q ∧ y ∉ lab q := by
  rw [Offers,List.any_map,List.any_eq_true]
  apply exists_congr
  intro q
  exact and_congr_right fun e => by
    simp only [Function.comp_apply,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      incl_iff hp (h q e),has_iff (h q e) hx,has_iff (h q e) hy]

omit [DecidableEq α] in
theorem zero_occ {A : Fam α} {i s} (w : Occ 0 A i s) :
    i = 0 ∧ ∃ q, A q ∧ s = [q] := by
  induction w with
  | root h => exact ⟨rfl,_,h,rfl⟩
  | down _ _ ih => exact (Nat.succ_ne_zero _ ih.1).elim

omit [DecidableEq α] in
theorem req (p : Code α) (ps : List (Code α)) (x y : F α) :
    Request 0 (contains ps) 0 [p] (.impl x y) ↔
      (F.impl x y ∉ lab p →  ∃ q ∈ ps, lab p ⊆ lab q ∧ x ∈ lab q ∧ y ∉ lab q) := by
  constructor
  · intro h n
    obtain ⟨t,m,g,i,j⟩ := h n
    obtain ⟨_,q,e,rfl⟩ := zero_occ m
    exact ⟨q,e,g.1,i,j⟩
  · intro h n
    obtain ⟨q,e,g,i,j⟩ := h n
    exact ⟨[q],.root e,⟨g,trivial⟩,i,j⟩

theorem judge_iff (goal : F α) (hp : lab p ⊆ S) (h : ∀ q ∈ ps, lab q ⊆ S)
    (cl : Stock S) (ha : a ∈ S) :
    judge (pack S p) (idx S a) (ps.map (pack S)) (fetch (input S goal) (idx S a)) = true ↔
      (a.md ≤ 0 → Local p a ∧ Request 0 (contains ps) 0 [p] a) := by
  rw [fetch_idx goal ha,judge,row_depth]
  by_cases m : a.md = 0
  · simp only [if_pos m,show a.md ≤ 0 from Nat.le_of_eq m,true_implies]
    have same (u v : Bool) : (u == v) = true ↔ (u = true ↔ v = true) := by
      rw [beq_iff_eq,Bool.eq_iff_iff]
    have imp (u v : Bool) : (!u || v) = true ↔ (u = true → v = true) := by
      cases u <;> simp
    have or (u v : Bool) : (u || v) = true ↔ (u ≠ true → v = true) := by
      cases u <;> simp
    have kids := cl a ha
    cases a with
    | atom => simp [row,Local,Request]
    | bot => simp only [row,Local,Request,Bool.not_eq_true',← Bool.not_eq_true,has_iff hp ha,and_true]
    | box _ | dia _ => simp [F.md] at m
    | conj x y | disj x y | impl x y =>
      have hx : x ∈ S := kids (by simp [F.subs,F.mem_subs])
      have hy : y ∈ S := kids (by simp [F.subs,F.mem_subs])
      first
      | rw [req]; simp only [row,Local,Bool.and_eq_true,imp,or,Ne,has_iff hp ha,
          has_iff hp hx,has_iff hp hy,offers_iff hp h hx hy]
      | simp only [row,Local,Request,same,Bool.and_eq_true,Bool.or_eq_true,
          has_iff hp ha,has_iff hp hx,has_iff hp hy,and_true]
  · have ne : ¬ a.md ≤ 0 := by omega
    simp [m,ne]

theorem legal_iff (goal : F α) (hp : lab p ⊆ S) (h : ∀ q ∈ ps, lab q ⊆ S)
    (cl : Stock S) :
    legalB (input S goal) (ps.map (pack S)) (pack S p) = true ↔
      passes S 0 (contains ps) p := by
  unfold legalB
  have t : (input S goal).ids = S.map (idx S) := rfl
  rw [t,List.all_map,List.all_eq_true]
  constructor
  · intro g i s w
    obtain ⟨rfl,q,rfl,rfl⟩ := zero_occ w
    exact fun a m => (judge_iff goal hp h cl m).mp (g a m)
  · exact fun g a m => (judge_iff goal hp h cl m).mpr (g 0 [p] (.root rfl) a m)

end IK.IndexedZero
