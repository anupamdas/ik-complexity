import IK.MachineCompile
/-! An effective presentation of the fixed-height and uniform outputs.
The width parameter is printed in unary. For the uniform version the
height is supplied by the tower clock. -/
namespace IK.Machine.TM
open Profiles Resource Tile Midpoint
variable {Q σ : Type} (M : TM Q σ)

structure Instance (γ : Type) where
  parameter : List Unit
  table : Square γ
  steps : Nat

def Instance.winning {γ : Type} (a : Instance γ) (d : Nat) :=
  a.table.wins (tower a.parameter.length d)

def power (k n : Nat) := (n+2)^k

def unary (n : Nat) : List Unit := List.replicate n ()

def buildFee (n : Nat) :=
  budgetSteps M.alphabet.length (n-1+1) + 10*(n+M.alphabet.length+1)

def programFee (k n : Nat) :=
  M.buildFee n + (k+2)*(M.widen (power k n)+10)

theorem build_poly : Polynomial M.buildFee := by
  have b : Polynomial (fun n => n-1+1) := by
    refine ⟨1,fun n h => ?_⟩
    simp only [Nat.pow_one]; omega
  exact (poly (Polynomial.const M.alphabet.length) b).add ((Polynomial.const 10).mul
    ((Polynomial.base.add (Polynomial.const _)).add (Polynomial.const 1)))

theorem program_poly (k : Nat) : Polynomial (M.programFee k) :=
  M.build_poly.add ((Polynomial.const _).mul ((M.widen_poly
    ((Polynomial.base.add (Polynomial.const 2)).power k)).add (Polynomial.const 10)))

variable [DecidableEq Q] [DecidableEq σ]

def generate (k : Nat) (w : List σ) : Instance (Panel (Mark Q σ)) :=
  let t := build (M.pad.localize w)
  let m := M.widen (power k w.length)
  ⟨unary m,t.table,t.steps + 10*(w.length + M.alphabet.length+1) + (k+2)*(m+10)⟩

theorem generate_bound (k) (w : List σ) :
    (M.generate k w).steps ≤ M.programFee k w.length := by
  have t := build_time (M.pad.localize w)
  have e : (M.pad.localize w).input.length = w.length-1+1 := by simp [localize,encode]
  rw [e] at t
  exact Nat.add_le_add_right (Nat.add_le_add_right t _) _

theorem generate_spec (k d) (w : List σ) : (M.generate k w).winning d ↔
    (M.spaceGrid w).wins (tower (M.widen (power k w.length)) d) := by
  simp only [Instance.winning,generate,built,unary,List.length_replicate,spaceGrid]

theorem fixed_reduction {p : Nat → Nat} (d : Nat)
    (b : M.space (fun n => tower (p n) (d+1))) (h : Polynomial p) :
    ∃ k : Nat, Polynomial (M.programFee k) ∧ ∀ w : List σ,
      (M.generate k w).steps ≤ M.programFee k w.length ∧
      (M.generate k w).table.tiles ≠ [] ∧ ((M.generate k w).winning d ↔ M.yes w) := by
  obtain ⟨k,g⟩ := M.indexed_space d b h
  exact ⟨k,M.program_poly _,fun w => ⟨M.generate_bound _ _,nonempty _,
    (M.generate_spec k d w).trans (M.deterministic_fixed (p:=power k) d g w)⟩⟩

theorem uniform_reduction {d : Nat → Nat} (h : M.stoppedBy (fun n => tower 1 (d n+1))) :
    Polynomial (M.programFee 0) ∧ ∀ w : List σ,
      (M.generate 0 w).steps ≤ M.programFee 0 w.length ∧
      (M.generate 0 w).table.tiles ≠ [] ∧
      ((M.generate 0 w).winning (d w.length) ↔ M.yes w) :=
  ⟨M.program_poly _,fun w => ⟨M.generate_bound _ _,nonempty _,
    (M.generate_spec 0 (d w.length) w).trans ((M.uniform_square h).2 w).2.2⟩⟩
end IK.Machine.TM
