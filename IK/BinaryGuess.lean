import IK.Quantify
/-! An exhaustive search through all binary strings of a given length.
There is no oracle for guessing witnesses. The loop bound is computed
as a unary exponential and the candidate is reconstructed at each step. -/
namespace IK.Resource.Stack.Code
open Classical
def candidate (i n : Nat) := (Index.word i ++ List.replicate n false).take n

@[simp] theorem candidate_size (i n) : (candidate i n).length = n := by
  simp only [candidate,List.length_take,List.length_append,List.length_replicate]; omega

theorem candidate_cons (i n) (b : Bool) :
    candidate (2*i + if b then 1 else 0) (n+1) = b :: candidate i n := by
  by_cases e : 2*i + (if b then 1 else 0) = 0
  · have a : i = 0 := by omega
    have q : b = false := by cases b <;> simp_all
    rw [e,a,q,candidate,candidate,Index.word.eq_1 0]; simp [List.replicate_succ]
  let j := 2*i + if b then 1 else 0
  have p : j / 2 = i := by unfold j; split <;> omega
  have r : decide (j%2 = 1) = b := by unfold j; cases b <;> simp <;> omega
  change candidate j _ = _
  rw [candidate,Index.word.eq_1 j,if_neg e,p,r,List.cons_append,List.take_succ_cons,candidate]
  rw [List.take_append_eq_append_take,List.take_append_eq_append_take,List.take_replicate,List.take_replicate,
      Nat.min_eq_left (show n - (Index.word i).length ≤ n+1 by omega),
      Nat.min_eq_left (show n - (Index.word i).length ≤ n by omega)]

theorem exhaust (w : Word) : ∃ i, i < 2^w.length ∧ candidate i w.length = w := by
  induction w with
  | nil => exact ⟨0,by decide,by simp [candidate]⟩
  | cons b w ih =>
    obtain ⟨i,u,r⟩ := ih
    refine ⟨2*i + if b then 1 else 0,?_,?_⟩
    · rw [List.length_cons,Nat.pow_succ]; split <;> omega
    · rw [List.length_cons,candidate_cons,r]

theorem candidate_cost {f g : Word → Nat} (a : PN f) (b : PN g) :
    Poly (fun w => candidate (f w) (g w)) := by
  apply PN.take _ b
  apply Realizes.append
  · exact (Realizes.compose a Index.produce).congr (by intro w; rw [length_ones])
  · exact (Realizes.map b (fun _ => false)).congr (by intro w; rw [List.map_const',length_ones])

theorem PN.exp {f} (h : PN f) : Realizes 1 (fun w => ones (2^f w)) :=
  (Realizes.comp h (Unary.length 0).exp).congr (by intro w; simp)

theorem guess {f} {P : Word → Word → Prop} (a : PN f)
    (b : PD (fun s => P (left s) (right s))) :
    Realizes 1 (fun w => flag (∃ s : Word, s.length = f w ∧ P w s)) := by
  let Q := fun w i => P w (candidate i (f w))
  have g : PN (fun s => f (left s)) := Realizes.identity.fst.compose a
  have t := candidate_cost (PN.length Realizes.identity.snd) g
  have e : PD (fun w => Q (left w) (right w).length) :=
    ((Realizes.identity.fst.pairOf t).compose b).congr (by intro w; simp [Q])
  apply (quantify (P:=Q) a.exp e).congr
  intro w
  rw [length_ones]; apply flag_congr
  constructor
  · rintro ⟨i,_,u⟩; exact ⟨_,candidate_size i (f w),u⟩
  · rintro ⟨s,r,u⟩
    obtain ⟨i,h,k⟩ := exhaust s
    rw [r] at h k
    exact ⟨i,h,by unfold Q; rw [k]; exact u⟩
end IK.Resource.Stack.Code
