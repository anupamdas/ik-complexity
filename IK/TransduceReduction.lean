import IK.TransduceFlat
/-! Polynomial single-tape many-one reductions on the full binary
languages. Both signs reject malformed words, as does each reduction
by returning an empty string on a parse failure. -/
namespace IK.Resource.Transduce
open F Input Stack Stack.Code Classification
variable {J : Logic} {d : Nat}

theorem guard_correct (J v w) : full J v (guarded w) ↔ full .k v w := by
  cases t : canonical w with
  | none =>
    rw [guarded,t]; refine iff_of_false (missing _ _) ?_
    rintro ⟨a,g,_⟩; rw [(canonical_iff ..).mpr g] at t; contradiction
  | some a =>
    obtain rfl := (canonical_iff ..).mp t
    simp only [guarded,t,full,Writer.print,Input.unique,exists_eq_left,Writer.valid]
    rw [←level_guards J]

theorem guard_fragment (J v d w) :
    Writer.Target J v d (guarded w) ↔ Fragment v d w := by
  cases t : canonical w with
  | none =>
    rw [guarded,t]; refine iff_of_false (missing_target _ _ _) ?_
    rintro ⟨a,g,_⟩; rw [(canonical_iff ..).mpr g] at t; contradiction
  | some a =>
    obtain rfl := (canonical_iff ..).mp t
    simp only [guarded,t,Writer.Target,Fragment,Writer.print,Input.unique,
      exists_eq_left,Writer.depth,guard_md,Writer.valid]
    rw [←level_guards J]

theorem flat_correct (j : J ≠ .k) (v) (e : 2 ≤ d) (w) :
    Writer.Target J v d (flatten w) ↔ full J v w := by
  cases t : canonical w with
  | none =>
    rw [flatten,t]; refine iff_of_false (missing_target _ _ _) ?_
    rintro ⟨a,g,_⟩; rw [(canonical_iff ..).mpr g] at t; contradiction
  | some a =>
    obtain rfl := (canonical_iff ..).mp t
    simp only [flatten,t,full,Input.unique,exists_eq_left]
    rw [Writer.printed _ _ _ _ (Nat.le_trans (flat_depth a) e),←global_definitions j]

theorem preserve (J v) : ManyOne 0 (Language v) (full J v) :=
  many_one guarded_poly.stack (guard_correct J v)

theorem preserve_depth (J v d) : ManyOne 0 (Fragment v d) (Writer.Target J v d) :=
  many_one guarded_poly.stack (guard_fragment J v d)

theorem full_to_fragment (j : J ≠ .k) (v) (e : 2 ≤ d) :
    ManyOne 0 (full J v) (Writer.Target J v d) :=
  many_one flatten_poly.stack (flat_correct j v e)

theorem equivalence (j : J ≠ .k) (v) (e : 2 ≤ d) :
    ManyOne 0 (full J v) (Writer.Target J v d) ∧
    ManyOne 0 (Writer.Target J v d) (full J v) :=
  ⟨full_to_fragment j v e,Scan.fragment_to_full J v d⟩

def collapse (w : Word) := flatten (guarded w)
theorem collapse_poly : Poly collapse := guarded_poly.compose flatten_poly

theorem collapse_spec (j : J ≠ .k) (v) (e : 2 ≤ d) (w) :
    Writer.Target J v d (collapse w) ↔ Language v w :=
  (flat_correct j v e _).trans (guard_correct J v w)

theorem ik_to_two (j : J ≠ .k) (v) :
    ManyOne 0 (Language v) (Writer.Target J v 2) :=
  many_one collapse_poly.stack (collapse_spec j v (Nat.le_refl _))

theorem ik_to_ik4 (v) : ManyOne 0 (full .k v) (full .k4 v) := preserve .k4 v
theorem ik4_to_two (v) : ManyOne 0 (full .k4 v) (Writer.Target .k4 v 2) :=
  full_to_fragment (by decide) v (Nat.le_refl _)
end IK.Resource.Transduce
