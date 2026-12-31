import IK.StackDecode
/-! An actual polynomial-time program for binary atom indices. The
intermediate accumulator stores the low bit first. The proof uses
the same continuation-bit convention as the formula parser. -/
namespace IK.Resource.Stack.Code.Index
def word (n : Nat) : Word :=
  if n = 0 then [] else decide (n%2 = 1) :: word (n/2)
termination_by n
decreasing_by omega

def step : Word → Word
 | [] => [true]
 | false::u => true::u
 | true::u => false::step u

theorem cost : Poly step := by
  apply ((field_poly.map (fun _ => false)).append (rest_poly.cons true)).congr
  intro w
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · have h := field_frame 0 w
      have g := rest_frame 0 w
      change field (false::w) = [] at h
      change rest (false::w) = w at g
      rw [h,g]; rfl
    · have h : field (true::w) = true::field w := by
        unfold field
        rw [List.reverse_cons,List.foldl_append]; rfl
      have g : rest (true::w) = rest w := rfl
      rw [h,g,List.map_cons,List.cons_append,ih]; rfl

theorem increment (n) : step (word n) = word (n+1) := by
  rw [word.eq_1 n,word.eq_1 (n+1)]
  split
  · subst n; simp [step,word.eq_1 0]
  · have u : n+1 ≠ 0 := by omega
    rw [if_neg u]
    by_cases h : n%2 = 1
    · rw [decide_eq_true h,step,increment (n/2),decide_eq_false (by omega : (n+1)%2 ≠ 1),
        show (n+1)/2 = n/2+1 by omega]
    · rw [decide_eq_false h,step,decide_eq_true (by omega : (n+1)%2 = 1),
        show (n+1)/2 = n/2 by omega]
termination_by n
decreasing_by omega

theorem repeat_step (n k) : iter step (word k) n = word (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [iter,increment,ih,show k+1+n = k+(n+1) by omega]

theorem width (n) : (word n).length ≤ n := by
  rw [word.eq_1 n]
  split
  · exact Nat.zero_le _
  · have := width (n/2); rw [List.length_cons]; omega
termination_by n
decreasing_by omega

theorem produce : Poly (fun w => word w.length) := by
  have t := Realizes.iterate (Realizes.const (word 0)) Realizes.identity cost
    (Bound.base 0) (by
      intro w n j a b
      rw [repeat_step,Nat.zero_add]
      exact Nat.le_trans (width _) (Nat.le_trans b a))
  exact t.congr (by intro w; rw [repeat_step,Nat.zero_add]; rfl)

theorem encoded (n) : (word n).flatMap (fun b => [false,b]) ++ [true] = Input.digits n := by
  rw [word.eq_1 n,Input.digits.eq_1 n]
  split
  · rfl
  · simp only [List.flatMap_cons,List.cons_append,List.nil_append,encoded (n/2)]
termination_by n
decreasing_by omega

theorem digits : Poly (fun w => Input.digits w.length) :=
  ((produce.flatMap (fun b => [false,b])).append (.const [true])).congr fun w => encoded w.length

theorem atom {d : Nat} {f : Word → Word} (h : Realizes d f) :
    Realizes d (fun w => Input.bits (.atom (f w).length)) :=
  ((h.compose digits).cons false).cons false |>.cons false
end IK.Resource.Stack.Code.Index
