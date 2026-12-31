import IK.Flatten
/-! Symbol counts for the modal tests and the budget-preserving reduction. -/
namespace IK.Round
open F
variable {α β : Type}

def cost : List (F α) → Nat
 | [] => 0
 | a::l => 1 + a.len + cost l

theorem len_sharp (a : F α) : (sharp a).len ≤ a.len := by
  induction a <;> simp only [sharp,len] <;> omega
theorem len_star (a : F α) : (star a).len ≤ 2*a.len := by
  induction a <;> simp only [star,len] <;> omega

theorem len_rule (b : Bool) (a : F α) : (rule b a).len ≤ 20 + 2*a.len := by
  cases a with
  | box a | dia a =>
    have := len_sharp a
    cases b <;> simp only [rule,iffF,top,len,if_true,Bool.false_eq_true,if_false] <;> omega
  | _ => simp [rule,top,len] <;> omega

theorem len_delta (b : Bool) (S : List (F α)) : (delta b S).len ≤ 3 + 21*cost S := by
  unfold delta
  induction S with
  | nil => exact Nat.le_refl _
  | cons a S ih =>
    have := len_rule b a
    simp only [List.map_cons,meet,len,cost]
    omega

theorem len_theta (a : F α) (r : Nat) :
    (theta a r).len = 3 + (a.len+2)*r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [theta,len,ih,Nat.mul_succ]; omega

theorem len_test (b : Bool) (S : List (F α)) (a : F α) (r : Nat) :
    (test b S a r).len ≤ 4 + (5+21*cost S)*r + a.len := by
  simp only [test,len,len_theta]
  have z := len_delta b S
  have := Nat.mul_le_mul_right r (show (delta b S).len+2 ≤ 5+21*cost S by omega)
  have := len_sharp a
  omega

theorem len_equation (a : F α) : (equation a).len ≤ 5 + 4*a.len := by
  cases a with
  | box a | dia a =>
    have := len_star a
    simp only [equation,iffF,len]
    omega
  | _ => simp [equation,top,len] <;> omega

theorem len_H (S : List (F α)) : (H S).len ≤ 3+6*cost S := by
  unfold H
  induction S with
  | nil => exact Nat.le_refl _
  | cons a S ih =>
    have := len_equation a
    simp only [List.map_cons,meet,len,cost]
    omega

theorem len_flatten (S : List (F α)) (a : F α) :
    (flatten S a).len ≤ 5 + 6*cost S + 2*a.len := by
  have := len_H S
  have := len_star a
  simp only [flatten,len]
  omega

theorem len_update (S : List (F α)) :
    cost (update S) ≤ 5+8*cost S := by
  have aux : cost (S.map star) ≤ 2*cost S := by
    induction S with
    | nil => exact Nat.le_refl _
    | cons a l ih =>
      have := len_star a
      simp only [cost,List.map_cons]
      omega
  have := len_H S
  simp only [update,cost,len]
  omega

theorem len_subs (a : F α) : cost a.subs ≤ (a.len+1)*a.len := by
  have aux (l r : List (F α)) : cost (l++r) = cost l + cost r := by
    induction l <;> simp [cost, *,Nat.add_assoc]
  induction a with
  | atom _ | bot => simp [cost,subs,len]
  | box a ih | dia a ih =>
    simp only [subs,cost,len]
    have := Nat.mul_le_mul_left (a.len+1) (show a.len ≤ a.len+1 by omega)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at *
    omega
  | conj a b i j | disj a b i j | impl a b i j =>
    simp only [subs,cost,len,aux,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at *
    omega
end IK.Round
