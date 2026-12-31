import IK.ScanValidator
import IK.BinaryTransfer
import IK.RoundParser
/-!
The syntactic part of the binary fragment reductions on every input,
including invalid strings. Fixed and variable nontransitive round
queries now have actual polynomial-time many-one reductions from IK.
-/
namespace IK.Resource.Scan
open F Input Stack Stack.Code Classification

theorem poly_restrict (d) : Poly (Classification.restrict d) := by
  apply ((poly_within d).ifNil (.const []) Realizes.identity).congr
  intro w
  rw [within,check_def,Classification.restrict]
  cases canonical w with
  | none => rfl
  | some a => by_cases q : a.md ≤ d <;> simp [q]

theorem fragment_to_full (J v d) : ManyOne 0 (Writer.Target J v d) (Classification.full J v) :=
  many_one (poly_restrict d).stack (Classification.restriction J v d)

theorem enlarge {d e : Nat} (h : d ≤ e) (J v) :
    ManyOne 0 (Writer.Target J v d) (Writer.Target J v e) := by
  apply many_one (poly_restrict d).stack
  intro w
  cases t : canonical w with
  | none =>
    rw [Classification.restrict,t]
    exact iff_of_false (missing_target _ _ _) (by
      rintro ⟨a,g,_,_⟩; rw [(canonical_iff ..).mpr g] at t; contradiction)
  | some a =>
    obtain rfl := (canonical_iff ..).mp t
    by_cases q : a.md ≤ d
    · simp [Classification.restrict,t,q,Writer.Target,Input.unique,Nat.le_trans q h]
    · simp [Classification.restrict,t,q,missing_target]
      rintro ⟨b,z,u,_⟩; obtain rfl := Input.unique.mp z; contradiction

theorem parse_fields (s : Word) :
    parseQ s = (canonical (rest s)).map (Prod.mk (field s).length) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b
    · rw [parseQ,show false::s = frame 0 s from rfl,field_frame,rest_frame]; rfl
    · have h : field (true::s) = true::field s := by
        unfold field; rw [List.reverse_cons,List.foldl_append]; rfl
      rw [parseQ,ih,h,show rest (true::s) = rest s from rfl]
      cases canonical (rest s) <;> rfl

theorem query_syntax :
    ∃ B, Bound 0 B ∧ DTime (fun w => (parseQ w).isSome = true) B := by
  apply (rest_poly.compose poly_well).decides
  intro w; rw [well_def,parse_fields]
  cases canonical (rest w) <;> simp

theorem query_depth :
    ∃ B, Bound 0 B ∧ DTime
      (fun w => ∃ r a, parseQ w = some (r,a) ∧ a.md ≤ r) B := by
  apply (compiled field_poly rest_poly).decides
  intro w; rw [check_spec,parse_fields]
  cases canonical (rest w) <;> simp [and_assoc]

theorem with_budget (d) : Poly (returnQ false (some d)) := by
  have t := frames (Unary.const 0 d) Realizes.identity
  apply ((poly_within d).ifNil (.const []) t).congr
  intro w
  rw [returnQ.eq_def,within,check_def]
  cases h : canonical w with
  | none => rfl
  | some a =>
    have e := (canonical_iff ..).mp h
    by_cases q : a.md ≤ d <;>
      simp [q,deliver,choose,Classification.pair,frame,ones,e]

theorem automatic_budget : Poly (returnQ false none) := by
  have t := measure_poly.append (Realizes.identity.cons false)
  apply (poly_well.ifNil (.const []) t).congr
  intro w
  rw [returnQ.eq_def,well_def]
  cases h : canonical w with
  | none => rfl
  | some a =>
    have e := (canonical_iff ..).mp h
    simp [measure_ok h,deliver,choose,Classification.pair,ones,e]

theorem fixed_queries (v d) :
    ManyOne 0 (Input.Fragment v d) (lang false v (fun r => r = d)) :=
  many_one (with_budget d).stack (inverse_fixed false v d)

theorem uniform_queries (v) :
    ManyOne 0 (Input.Language v) (lang false v (fun _ => True)) :=
  many_one automatic_budget.stack (inverse_uniform false v)
end IK.Resource.Scan
