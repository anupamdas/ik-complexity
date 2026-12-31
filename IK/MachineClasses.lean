import IK.MachineBudget
import IK.Storage
import IK.MachineSize
/-! Tower levels for the actual cell game. The input parameter
I counts table entries. The side is exp_(d+1)(m). -/
namespace IK.Machine.DFS
open Tile Resource Profiles
variable {γ : Type} [DecidableEq γ]

theorem monotone {I D a b} (i : I ≤ a) (d : D ≤ b) :
    stack I D ≤ stack a b ∧ exponent I D ≤ exponent a b := by
  have x := Nat.mul_le_mul_left 2 i
  have c := Nat.add_le_add_right (Nat.add_le_add_right x 40) 1
  have u := Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul d c) 1) 1
  have f : leaf I D ≤ leaf a b := Nat.add_le_add_right (Nat.mul_le_mul d u) 1
  have e := Nat.add_le_add_right d 2
  exact ⟨Nat.add_le_add (Nat.add_le_add f (Nat.mul_le_mul d (Nat.add_le_add_right i 10))) e,
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right x 20) d)
      (Nat.add_le_add_right f 10)) e⟩

theorem classes : ∃ k l : Nat, ∀ {γ : Type} [DecidableEq γ] (B : Square γ) (m d : Nat),
    let R := solve B (tower m d)
    let n := m + input B + 3
    (R.ans = true ↔ B.wins (tower m d)) ∧
    R.peak ≤ tower (n*(k+1)) (d+1) ∧ R.ticks ≤ tower (n*(l+1)) (d+2) := by
  obtain ⟨k,pk⟩ := space_bound
  obtain ⟨l,pl⟩ := time_bound
  refine ⟨k,l,?_⟩
  intro γ inst B m d
  let r := m+input B+2
  let a := tower r (d+1)
  have p : size (tower m d) + (input B + 2) ≤ a :=
    Diagram.tower_gap m r (input B + 2) (d+1) (by unfold r; omega)
  have q : 2 ≤ a := by omega
  have g : size (tower m d) ≤ a := by omega
  obtain ⟨s,t⟩ := monotone (show input B ≤ a by omega) (Nat.mul_le_mul g g)
  obtain ⟨u,v⟩ := limits B (tower m d)
  have pre := Nat.le_trans v (Nat.le_trans s (pk a q))
  have post := Nat.le_trans t (pl a q)
  exact ⟨correct B _,Nat.le_trans pre (Diagram.absorb r k d),
    Nat.le_trans u (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_trans post (Diagram.absorb r l d)))⟩
end IK.Machine.DFS
