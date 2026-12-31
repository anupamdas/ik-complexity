import IK.ResourceSchema
/-!
Class consequences of the semantic square compiler. Bounds on binary
output size hold without assumptions on transducer code. The class
statements that charge actual tape time explicitly require such code.
-/
namespace IK.Resource.Schema
open Profiles Machine Stack
variable (C : Schema) (v : Bool)
def Sized (i : Nat) (L K : Binary) :=
  ∃ (f : Word → Word) (B : Nat → Nat), Bound i B ∧ ∀ w, (K (f w) ↔ L w) ∧ (f w).length ≤ B w.length
include C

theorem fixed_size {L : Binary} {d} (a : ExponentialSpace (d+1) L) :
    Sized 0 L (Input.Fragment v (d+1)) := by
  obtain ⟨p,h,Q,σ,q,z,D,g⟩ := a
  letI : DecidableEq Q := q
  letI : DecidableEq σ := z
  obtain ⟨k,w⟩ := D.fixed v g h
  obtain ⟨B,e,t⟩ := C.printing D v k _ (Bound.const 0 d) (Bound.const 0 1)
  refine ⟨C.direct D v k (fun _ => d),B,e,fun x => ⟨C.fragment D v k d w x,?_⟩⟩
  have := t x; simp only at this; omega

theorem uniform_size {L : Binary} (a : TowerTime L) :
    ∃ i, Sized i L (Input.Language v) ∧
      ∀ J, J ≠ .k → Sized i L (Writer.Target J v 2) := by
  obtain ⟨d,p,h,Q,σ,q,z,D,g⟩ := a
  letI : DecidableEq Q := q
  letI : DecidableEq σ := z
  obtain ⟨k,w⟩ := D.uniform v g h
  have b : Bound d (fun n => tower (TM.power k n) d) :=
    ⟨_,(Polynomial.base.add (Polynomial.const 2)).power k,fun _ => Nat.le_refl _⟩
  obtain ⟨B,e,t⟩ := C.printing D v 0 _ b (Bound.const d 1)
  refine ⟨d,⟨_,B,e,fun x => ⟨C.lower D v 0 _ w x,?_⟩⟩,
    fun J j => ⟨_,B,e,fun x => ⟨C.transitive D v 0 _ w j x,?_⟩⟩⟩
  all_goals have := t x; simp only at this; omega

/-- Uniform code obligations are restricted to the canonical unary
height functions actually used by the reduction. -/
def FixedCode (d : Nat) :=
  ∀ {Q σ : Type} [DecidableEq Q] [DecidableEq σ] (D : Device Q σ) k,
    StackCost 0 (C.direct D v k (fun _ => d))
def UniformCode :=
  ∀ {Q σ : Type} [DecidableEq Q] [DecidableEq σ] (D : Device Q σ) k r,
    ∃ i, StackCost i (C.direct D v 0 (fun n => tower (TM.power k n) r))
def TransitiveCode :=
  ∀ {Q σ : Type} [DecidableEq Q] [DecidableEq σ] (D : Device Q σ) k r,
    ∃ i, StackCost i (C.flatMap D v 0 (fun n => tower (TM.power k n) r))

theorem fixed_hard {d} (c : C.FixedCode v d) : SpaceHard (d+1) (Input.Fragment v (d+1)) := by
  rintro L ⟨p,h,Q,σ,q,z,D,g⟩
  letI : DecidableEq Q := q
  letI : DecidableEq σ := z
  obtain ⟨k,w⟩ := D.fixed v g h
  exact many_one (c D k) (C.fragment D v k d w)

theorem uniform_hard (c : C.UniformCode v) : TowerHard (Input.Language v) := by
  rintro L ⟨r,p,h,Q,σ,q,z,D,g⟩
  letI : DecidableEq Q := q
  letI : DecidableEq σ := z
  obtain ⟨k,w⟩ := D.uniform v g h
  obtain ⟨i,u⟩ := c D k r
  exact ⟨i,many_one u (C.lower D v 0 _ w)⟩

theorem transitive_hard (c : C.TransitiveCode v) {J} (j : J ≠ .k) :
    TowerHard (Writer.Target J v 2) := by
  rintro L ⟨r,p,h,Q,σ,q,z,D,g⟩
  letI : DecidableEq Q := q
  letI : DecidableEq σ := z
  obtain ⟨k,w⟩ := D.uniform v g h
  obtain ⟨i,u⟩ := c D k r
  exact ⟨i,many_one u (C.transitive D v 0 _ w j)⟩

theorem fixed_complete {d} (alg : SpaceCode (Input.space v (d+1))) (red : C.FixedCode v d) :
    SpaceComplete (d+1) (Input.Fragment v (d+1)) :=
  ⟨ik_space v _ alg,C.fixed_hard v red⟩
theorem uniform_complete (alg : TimeCode (Input.time v)) (red : C.UniformCode v) :
    TowerComplete (Input.Language v) :=
  ⟨ik_time v alg,C.uniform_hard v red⟩
end IK.Resource.Schema
