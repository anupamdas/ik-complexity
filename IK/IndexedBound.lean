import IK.IndexedSearch
import IK.IndexedPrep
import IK.IndexedRuntime

/-! No execution bound is provided as input. The induction parameter
in Eval is recovered from the transition derivation for the initial
command of this single fixed program. -/
namespace IK.Indexed
open Profiles IndexedZero Resource
variable {α : Type} [DecidableEq α]

def height (n d B : Nat) := 1 + B * layerCost n (B*B) d + prepCost B d

theorem decide_height (a : F α) :
    let S := Shared.stock a
    let B := tower (S.length+3) a.md
    Checks (step (input S a)) .start (height S.length a.md B) (Valid .k a) := by
  intro S B
  obtain ⟨sub,cl⟩ := stock_input a
  have root : a ∈ S := sub (F.mem_subs _)
  have e : tower ((input S a).ms.size+3) (depth (input S a)) = B := by
    rw [depth_read root,(IndexedZero.size a S).1]
  have z := start_run e (search_run cl root (B*B) B (.omit root))
  rw [depth_read root] at z
  exact z.iff ((not_congr (answer a).symm).trans ⟨Classical.byContradiction,fun g t => t g⟩)

theorem height_poly : Polynomial (fun B => height B B B) := by
  unfold height layerCost verifyCost seekCost testCost genCost walkCost prepCost
  repeat' first | exact Polynomial.base | exact Polynomial.const _ |
    apply Polynomial.add | apply Polynomial.mul

theorem height_le {n d B : Nat} (u : n ≤ B) (v : d ≤ B) :
    height n d B ≤ height B B B := by
  unfold height layerCost verifyCost seekCost testCost genCost walkCost prepCost
  repeat' first | exact u | exact v | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

def H (B : Nat) := height B B B

theorem computed (a : F α) :
    let S := Shared.stock a
    let B := tower (S.length+3) a.md
    Checks (step (input S a)) .start (H B) (Valid .k a) := by
  have c := tower_cap (Shared.stock a).length a.md
  have t := c.width
  have s := c.depth
  exact Checks.mono (height_le (by omega) (by omega)) (decide_height a)

end IK.Indexed
