import IK.DictFind
/-! Map each self-delimiting word in a stream to a variable-length
output. Each invocation can inspect the complete input. -/
namespace IK.Resource.Stack.Code.Dict
variable (f : Word → Word → Word)

def tick (w z : Word) : Word :=
  if left z = [] then z else pair (right (left z)) (right z ++ f w (left (left z)))

theorem tick_poly (a : BinaryPoly f) : BinaryPoly (tick f) :=
  Realizes.identity.snd.fst.ifNil Realizes.identity.snd
    (Realizes.identity.snd.fst.snd.pairOf (Realizes.identity.snd.snd.append
      (a.apply Realizes.identity.fst Realizes.identity.snd.fst.fst)))

theorem walk {w : Word} {n K} (h : ∀ s : Word, s.length ≤ n → (f w s).length ≤ K)
    (j : Nat) (x y : Word) (e : x.length ≤ n) :
    (iter (tick f w) (pair x y) j).length ≤ 2*x.length + y.length + 1+j*K := by
  induction j generalizing x y with
  | zero => simp [iter]
  | succ j ih =>
    rw [iter,tick,left_pair,right_pair,Nat.succ_mul j K]
    split
    · have := ih x y e; omega
    · have u := snd_size x
      have t := ih (right x) (y ++ f w (left x)) (Nat.le_trans u e)
      have := h _ (Nat.le_trans (fst_size x) e)
      rw [List.length_append] at t; omega

def scan (w : Word) := right (iter (tick f w) (pair w []) w.length)

theorem scan_poly (a : BinaryPoly f) : Poly (scan f) := by
  obtain ⟨B,h,u⟩ := a
  have b := Bound.base 0
  have c := Bound.const 0 1
  have d := Bound.const 0 2
  have g : Bound 0 (fun n => B (2*n+n+1)) := by
    have := (((d.mul b).add b).add c).compose h
    exact this
  have r := Realizes.paramIterate (Realizes.identity.pairOf (Realizes.const []))
    Realizes.identity (tick_poly f ⟨B,h,u⟩) (((d.mul b).add c).add (b.mul g)) (by
      intro w n j e q
      have i (s : Word) (z : s.length ≤ n) : (f w s).length ≤ B (2*n+n+1) := by
        have := u.output (w:=pair w s) (n:=2*n+n+1) (by rw [pair_length]; omega)
        simpa using this
      have t := walk f i j w [] e
      have r := Nat.mul_le_mul_right (B (2*n+n+1)) (show j ≤ n from Nat.le_trans q e)
      simp only [id,List.length_nil] at *; omega)
  exact r.snd

theorem frozen (w z) (n : Nat) :
    iter (tick f w) (pair [] z) n = pair [] z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter,tick,left_pair,if_pos rfl,ih]

theorem invariant (w : Word) (l : List Word) (z : Word) (n : Nat)
    (h : (pack l).length ≤ n) :
    iter (tick f w) (pair (pack l) z) n = pair [] (z ++ l.flatMap (f w)) := by
  induction l generalizing z n with
  | nil => rw [pack,frozen,List.flatMap_nil,List.append_nil]
  | cons x l ih =>
    have e : pack (x::l) ≠ [] := by
      intro v; have := congrArg List.length v; simp [pack] at this
    simp only [pack,pair_length] at h
    cases n with
    | zero => omega
    | succ n =>
      rw [iter,tick,left_pair,if_neg e,right_pair,pack,right_pair,left_pair,ih _ _ (by omega),
        List.flatMap_cons,List.append_assoc]

@[simp] theorem scanned (l : List Word) :
    scan f (pack l) = l.flatMap (f (pack l)) := by
  rw [scan,invariant _ _ _ _ _ (Nat.le_refl _),right_pair,List.nil_append]
end IK.Resource.Stack.Code.Dict
