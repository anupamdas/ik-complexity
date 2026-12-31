import IK.ZeroSpace
import IK.RoundLimit
import IK.RankLower
/-! Collect the calculated maps with all three frame classes and the
two implicit IPC tests. These are size and correctness statements.
Finite machine realisations are separate propositions below. -/
namespace IK.Classification
open Resource Resource.Schema Profiles IPC Established Round
variable {L : Resource.Binary}
abbrev shallow (a : F Nat) := flattenQuery (guard 0 a)

structure Image (a : F Nat) (r : Nat) (v : Bool) (x : Prop) : Prop where
  depth : a.md = r
  direct : (Valid .k a ↔ v = true) ↔ x
  guarded : ∀ J, ((Valid J (guard 0 a) ↔ v = true) ↔ x)
  guarded_depth : (guard 0 a).md = r
  guarded_size : (guard 0 a).len ≤ 3*a.len
  global : ∀ J, J ≠ .k → ((Valid J (flat (guard 0 a)) ↔ v = true) ↔ x)
  global_depth : (flat (guard 0 a)).md ≤ 2
  global_size : (flat (guard 0 a)).len ≤ 72*a.len+10
  plain : Query false v a r ↔ x
  transitive : Query true v (guard 0 a) r ↔ x
  compressed : Query true v (shallow a) r ↔ x
  compressed_depth : (shallow a).md ≤ 2
  compressed_size : (shallow a).len ≤ 30*a.len+5

theorem image {a : F Nat} {r : Nat} {v : Bool} {x : Prop} (d : a.md = r)
    (e : (Valid .k a ↔ v = true) ↔ x) : Image a r v x := by
  have t := depth_two_reduction (L:=.k4) (by decide) a
  have g := shallow_every_round (Nat.le_of_eq d)
  have f := (atomized (Uniform.pitts _) false a.subs a r).trans
    (Round.cutoff (fun _ x => x) (Nat.le_of_eq d))
  have b := (atomized (Uniform.pitts _) true (guard 0 a).subs (guard 0 a) r).trans
    (Round.guarded_round (Nat.le_of_eq d))
  have c := (atomized (Uniform.pitts _) true (shallow a).subs (shallow a) r).trans g.2.2
  exact ⟨d,e,fun J => (iff_congr (level_guards J a).symm Iff.rfl).trans e,(guard_md _ _).trans d,
    guard_len ..,fun _ j => (iff_congr (depth_two_reduction j a).1.symm Iff.rfl).trans e,
    t.2.1,t.2.2,(iff_congr f Iff.rfl).trans e,(iff_congr b Iff.rfl).trans e,
    (iff_congr c Iff.rfl).trans e,g.1,g.2.1⟩

open Rank.Board
theorem fixed_images {d} (v : Bool) (a : ExponentialSpace d L) :
    ∃ (f : Resource.Stack.Word → F Nat) (B : Nat → Nat), Bound 0 B ∧ ∀ w,
      (f w).len ≤ B w.length ∧ Image (f w) d v (L w) := by
  obtain ⟨p,h,Q,σ,q,z,D,g⟩ := a
  letI : DecidableEq Q := q
  letI : DecidableEq σ := z
  cases d with
  | zero =>
    obtain ⟨k,u⟩ := Zero.decision D v (p:=p) g h
    obtain ⟨f,e,b⟩ := Zero.small D v k
    refine ⟨fun w => Writer.number (Zero.direct D v k w),_,Bound.poly e 0,fun w => ?_⟩
    obtain ⟨t,r⟩ := u w
    exact ⟨by simpa only [Writer.number,Select.re_len] using b w,
      image ((Writer.depth _).trans t) ((iff_congr (Writer.valid .k _) Iff.rfl).trans r)⟩
  | succ d =>
    obtain ⟨k,u⟩ := D.fixed v g h
    obtain ⟨B,h',l⟩ := compiler.estimate D v k _ (Bound.const 0 d)
    refine ⟨compiler.expr D v k (fun _ => d),B,h',fun w => ?_⟩
    obtain ⟨x,y⟩ := compiler.witness D v k _ u w
    have := l w; simp only at this
    exact ⟨by omega,image x y⟩

theorem tower_images (v : Bool) (a : TowerTime L) :
    ∃ (k : Nat) (f : Resource.Stack.Word → F Nat) (B : Nat → Nat), Bound k B ∧ TapeCost k (Clock.unary k) ∧
      ∀ w, (f w).len ≤ B w.length ∧ Image (f w) ((Clock.unary k w).length+1) v (L w) := by
  obtain ⟨j,p,h,Q,σ,q,z,D,g⟩ := a
  letI : DecidableEq Q := q
  letI : DecidableEq σ := z
  obtain ⟨k,m,u⟩ := timed_grid D v g h
  have t : Bound k (height k) := ⟨_,Polynomial.base,fun _ => Nat.le_refl _⟩
  obtain ⟨B,e,l⟩ := compiler.estimate D v 0 _ t
  refine ⟨k,compiler.expr D v 0 (height k),B,e,Clock.tape k m,fun w => ?_⟩
  obtain ⟨x,y⟩ := compiler.witness D v 0 _ u w
  have := l w; simp only at this
  exact ⟨by omega,image (by simpa only [Clock.unary,List.length_replicate,height] using x) y⟩

theorem fixed_binary {d} (v : Bool) (a : ExponentialSpace d L) :
    Sized 0 L (Input.Fragment v d) ∧ ∀ J, Sized 0 L (Writer.Target J v d) := by
  obtain ⟨f,B,h,t⟩ := fixed_images v a
  have z := (Bound.const 0 3).mul h
  have u := h.apply_poly (Writer.budget_poly Polynomial.base (Polynomial.const 1))
  have r := z.apply_poly (Writer.budget_poly Polynomial.base (Polynomial.const 1))
  refine ⟨⟨fun w => Writer.print (f w),_,u,fun w => ?_⟩,fun J =>
    ⟨fun w => Writer.print (guard 0 (f w)),_,r,fun w => ?_⟩⟩
  · have x := Writer.fee_bound (t w).1 (Nat.le_refl 1)
    exact ⟨(Writer.printed .k v _ _ (Nat.le_of_eq (t w).2.depth)).trans (t w).2.direct,
      Nat.le_trans x.1 x.2⟩
  · have x := Writer.fee_bound (Nat.le_trans (t w).2.guarded_size
      (Nat.mul_le_mul_left 3 (t w).1)) (Nat.le_refl 1)
    exact ⟨(Writer.printed J v _ _ (Nat.le_of_eq (t w).2.guarded_depth)).trans
      ((t w).2.guarded J),Nat.le_trans x.1 x.2⟩
end IK.Classification
