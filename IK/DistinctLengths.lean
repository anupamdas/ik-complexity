import IK.DistinctModal
/-!
Linear bounds for the compressed query and its updated stock. One
bound measures the ordinary syntax tree. The other measures an explicit
list of atomized matrices, as in Proposition 10.4.
-/
namespace IK.Round.Distinct
open F Types
variable {α : Type}

theorem uniq_sublist [DecidableEq α] (l : List α) : (Shared.uniq l).Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons a l ih =>
    rw [Shared.uniq]; split
    · exact ih.cons _
    · exact ih.cons₂ _

theorem smaller {l r : List (F α)} (u : l.Sublist r) : (H l).len ≤ (H r).len := by
  have t (p : F α) (s) : (H (p::s)).len = 1+(equation p).len+(H s).len := rfl
  induction u with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [t]; omega
  | cons₂ _ _ ih => rw [t,t]; omega

theorem star_sharp (a : F α) : (star a).len ≤ 2*(sharp a).len := by
  induction a <;> simp only [star,sharp,len] <;> omega

/-- Each entry counts its head and the atomized operand. -/
def matrix : F α → Nat
 | .box a | .dia a => 1 + (sharp a).len
 | _ => 0
def weight : List (F α) → Nat
 | [] => 0
 | p::l => matrix p + weight l

theorem explicit (l : List (F α)) (h : ∀ p ∈ l, Modal p) (a : F α) :
    (flatten l a).len ≤ 5 + 6*weight l + 2*(sharp a).len ∧
    cost (update l) ≤ 5 + 9*weight l := by
  have g : (H l).len ≤ 3+6*weight l ∧ cost (l.map star) ≤ 3*weight l := by
    induction l with
    | nil => simp [H,meet,top,cost,weight,len]
    | cons p l ih =>
      have u := ih (fun q v => h q (List.mem_cons_of_mem _ v))
      have v := h p List.mem_cons_self
      rw [show (H (p::l)).len = 1+(equation p).len+(H l).len from rfl]
      cases p with
      | box p | dia p =>
        have := star_sharp p
        simp only [equation,iffF,star,len,weight,matrix,List.map_cons,cost]; omega
      | _ => contradiction
  have := star_sharp a
  simp only [flatten,len,update,cost]; omega

variable [DecidableEq α]

theorem piecewise (a : F α) :
    2*(star a).len+(H (heads a)).len ≤ 10*a.len+3 :=
  Nat.le_trans (Nat.add_le_add_left
    (smaller (List.filter_sublist.trans (uniq_sublist a.subs))) _) (linear_pieces a)

theorem short (a : F α) :
    (compress a).md ≤ 2 ∧ (compress a).len ≤ 10*a.len+5 ∧
    cost (update (heads a)) ≤ 13*a.len+5 := by
  have g := piecewise a
  have h : cost ((heads a).map star) ≤ 3*a.len := by
    have e : (heads a).length ≤ a.len := by
      rw [← Exact.stock_length]
      exact (List.filter_sublist.trans (uniq_sublist a.subs)).length_le
    have t : ∀ l : List (F α), (∀ p ∈ l, Modal p) → cost (l.map star) = 3*l.length := by
      intro l u
      induction l with
      | nil => rfl
      | cons p l ih =>
        have := u p List.mem_cons_self
        rw [List.map_cons,cost,ih (fun q v => u q (List.mem_cons_of_mem _ v)),List.length_cons]
        cases p <;> first | contradiction | simp only [star,len]; omega
    rw [t _ (modal_heads a)]
    exact Nat.mul_le_mul_left _ e
  exact ⟨flatten_md ..,by simp only [compress,flatten,len]; omega,
    by simp only [update,cost,len]; omega⟩

theorem cardinal (a : F α) : (update (heads a)).length = (heads a).length + 1 := by
  simp [update]

end IK.Round.Distinct
