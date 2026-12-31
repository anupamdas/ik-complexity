import IK.NullSharp
import IK.OneTape
/-!
A single transducer reads the unary budget and the binary formula,
builds the packet for the unrolling in a shared dictionary, and
produces the canonical formula string. Both propagation conventions
are supported. The budget filter can be any polynomial-time unary test.
-/
namespace IK.Resource.Transduce
open F Input Stack Stack.Code Stack.Code.Dict Round Classification

def testPass (b : Bool) (s : Word) :=
  let w := rest s
  let d := andTag ++ deltaPass b w ++ boxTag
  arrTag ++ ((copies d (field s).length ++ tt) ++ sharpPass w)
theorem testPass_poly (b) : Poly (testPass b) := by
  have t := ((Realizes.const andTag).append (rest_poly.compose (deltaPass_poly b))).append
    (Realizes.const boxTag)
  exact (Realizes.const arrTag).append (((t.repeat field_poly).append (Realizes.const tt)).append
    (rest_poly.compose sharpPass_poly))

theorem theta_stream (a : F Formula) (r) :
    copies (andTag ++ stream a bits ++ boxTag) r ++ tt = stream (theta a r) bits := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [RoundTape.repeat_head,List.append_assoc,ih,theta]
    simp only [stream_conj,stream_box,List.append_assoc]

theorem testPass_ok (b) {s : Word} {a : Formula} (h : canonical (rest s) = some a) :
    testPass b s = stream (Round.test b a.subs a (field s).length) bits := by
  rw [testPass,← (canonical_iff ..).mp h]
  simp only [sharpPass_ok,deltaPass_ok,theta_stream,Round.test,stream_impl]

def legal (b : Bool) (s : Word) :=
  if b then Scan.within 2 (rest s) else Scan.well (rest s)
theorem legal_poly (b) : Poly (legal b) := by
  cases b
  · exact rest_poly.compose Scan.poly_well
  · exact rest_poly.compose (Scan.poly_within 2)

theorem legal_spec (b) (s : Word) : legal b s ≠ [] ↔
    ∃ a : Formula, canonical (rest s) = some a ∧ (b = true → a.md ≤ 2) := by
  cases b
  · simp [legal,Scan.well_def]; cases canonical (rest s) <;> simp
  · exact (Scan.check_spec _ _).trans (by simp)

theorem unroll_poly (b : Bool) {R : Nat → Bool}
    (p : PD (fun s => R (field s).length = true)) : Poly (unroll b R) := by
  have z := (testPass_poly b).compose Dict.run
  have l := (PD.eq (legal_poly b) (Realizes.const [])).not
  apply ((p.and l).branch z (.const [])).congr
  intro s
  rw [unroll,Scan.parse_fields]
  cases t : canonical (rest s) with
  | none => simp [legal_spec,t]
  | some a =>
    simp only [legal_spec,t,Option.some.injEq,exists_eq_left,Option.map_some,testPass_ok b t]
    rw [render _ (fun _ _ _ _ e => Input.unique.mp e)]
    have e : (¬ legal b s = []) ↔ (b = true → a.md ≤ 2) := by
      exact (legal_spec b s).trans (by simp [t])
    simp only [e]
    by_cases v : R (field s).length = true <;> simp [v]

theorem fixed_unroll (b : Bool) (d) : Poly (unroll b (only d)) :=
  unroll_poly b (((PN.length field_poly).eq (PN.const d)).congr (by intro; simp [only]))
theorem total_unroll (b : Bool) : Poly (unroll b (fun _ => true)) :=
  unroll_poly b (PD.const _)

theorem fixed_upper (b v : Bool) (d) :
    ExponentialSpace d (lang b v (fun r => r = d)) :=
  pre_space v (fixed_unroll b d) (fragment b v d)
theorem fixed_test (b v : Bool) (d) :
    ManyOne 0 (lang b v (fun r => r = d)) (Fragment v d) :=
  many_one (fixed_unroll b d).stack (fragment b v d)
theorem total_test (b v : Bool) :
    ManyOne 0 (lang b v (fun _ => True)) (Language v) :=
  many_one (total_unroll b).stack (fun w => by simpa using language b v (fun _ => true) w)
end IK.Resource.Transduce
