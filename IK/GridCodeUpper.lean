import IK.GridCodeValidate
import IK.PreTime
/-!
The verified square-to-formula compiler also gives the matching upper
bounds on the raw game languages. Invalid inputs are sent to the empty
word, which is not the code of any formula.
-/
namespace IK.GridCode
open Resource Resource.Stack.Code Dict Emit
open Resource.Stack (Word)
open Rank.Board (emit specification)
open Classical

def expression (s : Word) := emit (table s) (base s) (rank s-1)
def answer (s : Word) := Writer.print (expression s)
theorem answer_cost : Poly answer :=
  (printer decoded base_cost (rank_cost.sub (N.const 1))).run Realizes.identity

theorem correct {s} (h : Well s) :
    (expression s).md = rank s ∧
    ((Valid .k (expression s) ↔ false = true) ↔ (table s).wins (Profiles.tower (base s) (rank s-1))) := by
  have t := h.2.1
  have n := h.2.2.1
  obtain ⟨p,q⟩ := specification (table s) (d:=rank s-1) (show 0 < base s by omega)
  exact ⟨p.trans (by omega),by simpa [expression] using q⟩

noncomputable def translate (s : Word) := if Well s then answer s else []
noncomputable def translateAt (d) (s : Word) :=
  if rank s = d ∧ Well s then answer s else []

theorem translate_cost : Poly translate := well_cost.branch answer_cost (Realizes.const [])
theorem translateAt_cost (d) : Poly (translateAt d) :=
  ((fixed_cost d).branch answer_cost (Realizes.const [])).congr (by intro w; simp [translateAt])

theorem translate_ok (s) : Input.Language false (translate s) ↔ uniform s := by
  rw [translate,uniform]
  split
  · next e =>
    rw [answer,Writer.all_printed,(correct e).2]
    simp [e]
  · next e => exact iff_of_false (Classification.empty _) (fun h => e h.1)

theorem translateAt_ok (d s) : Input.Fragment false d (translateAt d s) ↔ fixed d s := by
  rw [translateAt,fixed,uniform]
  split
  · next e =>
    have u := (correct e.2).1.trans e.1
    change Writer.Target .k false d (answer s) ↔ _
    rw [answer,Writer.printed .k false d _ (Nat.le_of_eq u),(correct e.2).2]
    simp [e.1,e.2]
  · next e =>
    exact iff_of_false (Classification.missing_target .k false d)
      (fun h => e ⟨h.1,h.2.1⟩)

theorem fast_uniform : Fast uniform (Input.Language false) :=
  ⟨translate,translate_cost,translate_ok⟩
theorem fast_fixed (d) : Fast (fixed d) (Input.Fragment false d) :=
  ⟨translateAt d,translateAt_cost d,translateAt_ok d⟩

theorem uniform_upper : TowerTime uniform :=
  pre_time false ⟨0,fast_uniform⟩
theorem fixed_upper (d) : ExponentialSpace d (fixed d) :=
  Transduce.pre_space false (translateAt_cost d) (translateAt_ok d)
end IK.GridCode
