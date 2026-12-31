import IK.ResourceClockTime
/-!
The binary output functions in these theorems are specified syntactically.
The only selectable parameters of the reduction are natural numbers
depending on the source machine's resource estimate. In particular the
choice of a reduction function cannot depend on the input word's
acceptance. The tower height is printed by a verified tape transducer.
-/
namespace IK.Resource.Schema
open Profiles Machine Stack
variable {Q σ : Type} [DecidableEq Q] [DecidableEq σ]
  (C : Schema) (D : Device Q σ) (v : Bool) {L : Binary}

def height (j n) := tower n j

theorem fixed_output {d p} (s : D.Space L (fun n => tower (p n) (d+1))) (u : Polynomial p) :
    ∃ k B, Bound 0 B ∧ ∀ w,
      let a := C.expr D v k (fun _ => d) w
      let g := (D.chosen v).generate k (w.map D.code)
      (g.table = D.board v w ∧ g.parameter.length = D.parameter v k w.length) ∧
      (a.md = d+1 ∧ (Input.Fragment v (d+1) (C.direct D v k (fun _ => d) w) ↔ L w)) ∧
      (C.direct D v k (fun _ => d) w).length ≤ Writer.fee a (w.length+2) ∧
      g.steps + g.parameter.length + d + Writer.fee a (w.length+2) ≤ B w.length := by
  obtain ⟨k,g⟩ := D.fixed v s u
  obtain ⟨B,h,r⟩ := C.printing D v k _ (Bound.const 0 d) ((Bound.base 0).add (Bound.const 0 2))
  refine ⟨k,B,h,fun w => ?_⟩
  obtain ⟨y,z,_⟩ := D.produce v k w
  refine ⟨⟨y,z⟩,⟨(C.witness D v k _ g w).1,C.fragment D v k d g w⟩,?_,?_⟩
  · exact (Writer.fee_bound (Nat.le_refl _) (Nat.le_refl _)).1
  · have := r w; simp only at this ⊢; omega

theorem timed_grid {j p} (s : D.Time L (fun n => tower 1 (tower (p n) j+1))) (u : Polynomial p) :
    ∃ k, 0 < k ∧ D.generates v L 0 (height k) := by
  obtain ⟨k,h,g⟩ := Clock.majorant u j
  refine ⟨k,h,fun w => ?_⟩
  obtain ⟨n,t,b,e,l,r⟩ := s w
  exact D.square v e 0 _ r (Nat.le_trans (Nat.min_le_right _ _)
    (Nat.le_trans l (level_mono 1 (Nat.succ_le_succ (g _)))))

theorem uniform_output {j p} (s : D.Time L (fun n => tower 1 (tower (p n) j+1))) (u : Polynomial p) :
    ∃ k B, Bound k B ∧ TapeCost k (Clock.unary k) ∧ ∀ w,
      let a := C.expr D v 0 (height k) w
      let g := (D.chosen v).generate 0 (w.map D.code)
      let y := C.direct D v 0 (height k) w
      let z := C.flatMap D v 0 (height k) w
      (g.table = D.board v w ∧ g.parameter.length = D.parameter v 0 w.length) ∧
      (a.md = (Clock.unary k w).length+1 ∧ (Input.Language v y ↔ L w)) ∧
      (∀ J, J ≠ .k → (Writer.Target J v 2 z ↔ L w)) ∧
      g.steps + g.parameter.length + (Clock.unary k w).length + y.length + z.length ≤ B w.length := by
  obtain ⟨k,h,g⟩ := timed_grid D v s u
  have t : Bound k (height k) := ⟨_,Polynomial.base,fun _ => Nat.le_refl _⟩
  obtain ⟨B,b,r⟩ := C.printing D v 0 _ t t
  refine ⟨k,B,b,Clock.tape k h,fun w => ?_⟩
  obtain ⟨y,z,_⟩ := D.produce v 0 w
  refine ⟨⟨y,z⟩,⟨?_,C.lower D v 0 _ g w⟩,fun J x => C.transitive D v 0 _ g x w,?_⟩
  · simpa only [Clock.unary,List.length_replicate,height] using (C.witness D v 0 _ g w).1
  · have := r w; simp only [Clock.unary,List.length_replicate,height] at this ⊢; omega

/-- It suffices to realise the transformations at the actual printed
clock heights. This is a more restricted compilation premise than
realising arbitrary externally supplied height functions. -/
def Clocked (flat : Bool) (C : Schema) (v : Bool) :=
  ∀ {Q σ : Type} [DecidableEq Q] [DecidableEq σ] (M : Device Q σ) k, 0 < k →
    ∃ i, StackCost i ((if flat then C.flatMap else C.direct) M v 0 (height k))

theorem uniform_with_clock (c : Clocked false C v) : TowerHard (Input.Language v) := by
  rintro L ⟨r,p,h,Q,σ,q,z,D,g⟩
  letI : DecidableEq Q := q
  letI : DecidableEq σ := z
  obtain ⟨k,e,w⟩ := timed_grid D v g h
  obtain ⟨i,u⟩ := c D k e
  exact ⟨i,many_one u (C.lower D v 0 _ w)⟩

theorem transitive_with_clock (c : Clocked true C v) {J} (j : J ≠ .k) :
    TowerHard (Writer.Target J v 2) := by
  rintro L ⟨r,p,h,Q,σ,q,z,D,g⟩
  letI : DecidableEq Q := q
  letI : DecidableEq σ := z
  obtain ⟨k,e,w⟩ := timed_grid D v g h
  obtain ⟨i,u⟩ := c D k e
  exact ⟨i,many_one u (C.transitive D v 0 _ w j)⟩
end IK.Resource.Schema
