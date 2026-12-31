import IK.StackPair
/-!
The computation of a bounded fold may access the original word on
every iteration. Pairing is internal to the compilation.
-/
namespace IK.Resource.Stack.Code
open Profiles Machine
variable {d : Nat} {f g : Word → Word} {A : Nat → Nat}

def keep (step : Word → Word → Bool → Word) (s : Word) (b : Bool) :=
  pair (left s) (step (left s) (right s) b)

theorem keep_eq (step) (w y z : Word) :
    z.foldl (keep step) (pair w y) = pair w (z.foldl (step w) y) := by
  induction z generalizing y with
  | nil => rfl
  | cons b z ih =>
    rw [List.foldl_cons,List.foldl_cons,keep,left_pair,right_pair,ih]

theorem Realizes.paramFold {step : Word → Word → Bool → Word}
    (a : Realizes d f) (b : Realizes d g)
    (p : ∀ bit, BinaryPoly (fun w y => step w y bit))
    (u : Bound d A)
    (q : ∀ w n, w.length ≤ n → PrefixBound (step w) (f w) (g w) (A n)) :
    Realizes d (fun w => (g w).foldl (step w) (f w)) := by
  have t (bit) : Poly (fun s => keep step s bit) :=
    Realizes.identity.fst.pairOf (p bit)
  have z : Bound d (fun n => 2*n + A n + 1) :=
    (((Bound.const d 2).mul (Bound.base d)).add u).add (Bound.const d 1)
  have k : Bounded (fun w => pair w (f w)) g (keep step) (fun n => 2*n + A n + 1) := by
    intro w n e l r h
    rw [keep_eq,pair_length]
    have := q w n e l r h
    dsimp only; omega
  exact ((Realizes.identity.pairOf a).fold b t z k).snd.congr (by intro w; simp [keep_eq])

theorem Realizes.paramIterate {step : Word → Word → Word}
    (a : Realizes d f) (b : Realizes d g) (p : BinaryPoly step) (u : Bound d A)
    (q : ∀ w n j, w.length ≤ n → j ≤ (g w).length → (iter (step w) (f w) j).length ≤ A n) :
    Realizes d (fun w => iter (step w) (f w) (g w).length) := by
  have t := a.paramFold (step:=fun w y _ => step w y) b (fun _ => p) u (by
    intro w n h l r e
    rw [via_fold]
    exact q w n l.length h (by rw [e,List.length_append]; omega))
  exact t.congr (fun w => via_fold ..)

theorem Realizes.bitFilter (a : Realizes d f) (test : Bool → Bool) :
    Realizes d (fun w => (f w).filter test) := by
  apply (a.flatMap (fun x => if test x then [x] else [])).congr
  intro w
  generalize f w = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filter_cons,List.flatMap_cons,ih]
    split <;> rfl
end IK.Resource.Stack.Code
