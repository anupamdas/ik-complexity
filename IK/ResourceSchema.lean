import IK.ResourceBounds
/-!
Assembly of a square-to-formula compiler with an actual deterministic
binary decider. The size of an emitted expression is kept separate
from the time a transducer needs to compute it.
-/
namespace IK.Resource
open Profiles Machine Stack Tile
structure Schema where
  emit : ∀ {γ : Type} [DecidableEq γ], Square γ → Nat → Nat → F Nat
  exact : ∀ {γ : Type} [DecidableEq γ] (B : Square γ) {m d}, B.tiles ≠ [] → 0 < m →
    (emit B m d).md = d+1 ∧ (¬Valid .k (emit B m d) ↔ B.wins (tower m d))
  size : ∃ k : Nat, ∀ {γ : Type} [DecidableEq γ] (B : Square γ) (m d),
    (emit B m d).len ≤ (m+d+B.tiles.length+2)^k

theorem bool_target {a b : Prop} {v : Bool} (h : ¬ a ↔ (b ↔ v = false)) :
    (a ↔ v = true) ↔ b := by
  cases v
  · simpa using h
  · simp only [Bool.true_eq_false,iff_false] at h
    simp only [eq_self,iff_true]
    exact ⟨fun p => Classical.byContradiction (fun g => h.mpr g p),
      fun p => Classical.byContradiction (fun g => h.mp g p)⟩

namespace Schema
variable {Q σ : Type} [DecidableEq Q] [DecidableEq σ]
  (C : Schema) (D : Device Q σ) (v : Bool) (k : Nat) (d : Nat → Nat) {L : Binary}

def expr (w : Word) : F Nat :=
  C.emit (D.board v w) (D.parameter v k w.length) (d w.length)
def direct (w : Word) := Writer.print (C.expr D v k d w)
def flatMap (w : Word) := Writer.print (flat (guard 0 (C.expr D v k d w)))

theorem witness (h : D.generates v L k d) (w : Word) :
    (C.expr D v k d w).md = d w.length + 1 ∧
    ((Valid .k (C.expr D v k d w) ↔ v = true) ↔ L w) := by
  obtain ⟨a,b⟩ := C.exact (D.board v w) (m:=D.parameter v k w.length) (d:=d w.length)
    (D.table v w).1 (D.parameter_pos _ _ _)
  exact ⟨a,bool_target (b.trans (h w))⟩

theorem lower (h : D.generates v L k d) (w : Word) :
    Input.Language v (C.direct D v k d w) ↔ L w :=
  (Writer.all_printed ..).trans (C.witness D v k d h w).2

theorem transitive (h : D.generates v L k d) {J} (j : J ≠ .k) (w : Word) :
    Writer.Target J v 2 (C.flatMap D v k d w) ↔ L w := by
  obtain ⟨p,m,_⟩ := depth_two_reduction j (C.expr D v k d w)
  exact (Writer.printed _ _ _ _ m).trans
    ((iff_congr p.symm Iff.rfl).trans (C.witness D v k d h w).2)

theorem fragment (r) (h : D.generates v L k (fun _ => r)) (w : Word) :
    Input.Fragment v (r+1) (C.direct D v k (fun _ => r) w) ↔ L w := by
  obtain ⟨m,e⟩ := C.witness D v k _ h w
  exact (Writer.printed .k v _ _ (Nat.le_of_eq m)).trans e

/-- A fixed-height majorant accounts for unary height and width,
all grid entries, and all emitted formula symbols. -/
theorem estimate {i} (h : Bound i d) :
    ∃ B, Bound i B ∧ ∀ w,
      let a := C.expr D v k d w
      let g := (D.chosen v).generate k (w.map D.code)
      (g.steps + g.parameter.length + d w.length + (D.chosen v).tableSize w.length +
        a.len + (flat (guard 0 a)).len) ≤ B w.length := by
  obtain ⟨r,z⟩ := C.size
  let M := D.chosen v
  have b := Bound.poly (D.parameter_poly v k) i
  have g := Bound.poly M.grid_poly i
  have t := Bound.poly M.table_poly i
  have p := Bound.poly (M.program_poly k) i
  have f := (((b.add h).add g).add (Bound.const i 2)).power r
  have u := ((Bound.const i 72).mul f).add (Bound.const i 10)
  refine ⟨_,(((((p.add b).add h).add t).add f).add u),fun w => ?_⟩
  obtain ⟨_,q,e⟩ := D.produce v k w
  have a := z (D.board v w) (D.parameter v k w.length) (d w.length)
  have x := Nat.le_trans a (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.add_le_add_left (D.table v w).2.1 _) 2) r)
  have y := Nat.le_trans (depth_two_reduction (L:=.k4) (by decide)
    (C.expr D v k d w)).2.2 (Nat.add_le_add_right (Nat.mul_le_mul_left 72 x) 10)
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add e (Nat.le_of_eq q)) _) _) x) y

/-- In particular, binary output and symbol lookup stay at the same
height even with a nonconstant comparison charge. -/
theorem printing {i} (h : Bound i d) {c : Nat → Nat} (u : Bound i c) :
    ∃ B, Bound i B ∧ ∀ w,
      let a := C.expr D v k d w
      let b := flat (guard 0 a)
      let n := w.length
      let s := (D.chosen v).generate k (w.map D.code)
      (C.direct D v k d w).length + (C.flatMap D v k d w).length ≤
        Writer.fee a (c n) + Writer.fee b (c n) ∧
      s.steps + s.parameter.length + d n + Writer.fee a (c n) + Writer.fee b (c n) ≤ B n := by
  obtain ⟨A,z,g⟩ := C.estimate D v k d h
  have b : Bound i (fun n => Writer.budget (A n) (c n)) := by
    unfold Writer.budget Writer.allowance
    repeat' first | exact z | exact u | exact Bound.const _ _ | apply Bound.add | apply Bound.mul
  refine ⟨_,(z.add b).add b,fun w => ?_⟩
  have q := g w
  simp only at q ⊢
  obtain ⟨e,f⟩ := Writer.fee_bound (a:=C.expr D v k d w) (n:=A w.length)
    (by omega) (Nat.le_refl (c w.length))
  obtain ⟨r,t⟩ := Writer.fee_bound (a:=flat (guard 0 (C.expr D v k d w))) (n:=A w.length)
    (by omega) (Nat.le_refl (c w.length))
  exact ⟨Nat.add_le_add e r,Nat.add_le_add (Nat.add_le_add (by omega) f) t⟩
end Schema
end IK.Resource
