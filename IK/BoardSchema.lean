import IK.BoardLen
import IK.ResourceClasses
namespace IK.Rank.Board
open Tile F Select IPC Carry Resource Machine
variable {γ : Type} [DecidableEq γ] (B : Square γ)

def emit (m : Nat) : Nat → F Nat
 | 0 => Writer.number (B.reduce m)
 | d+1 => Writer.number (sentence B m d)

theorem specification {m d : Nat} (h : 0 < m) :
    (emit B m d).md = d+1 ∧ (¬Valid .k (emit B m d) ↔ B.wins (Profiles.tower m d)) := by
  cases d with
  | zero =>
    rw [emit,Writer.depth,Writer.valid]
    exact ⟨(B.size_bound m).1,B.reduction h⟩
  | succ d =>
    rw [emit,Writer.depth,Writer.valid]
    exact ⟨(measure B m d).1,correct B h d⟩

def allowance (n : Nat) := formulaSize n n + charge n n (cap n)

theorem polynomial : Polynomial allowance := by
  apply Polynomial.add (print_bound Polynomial.base Polynomial.base)
  change Polynomial (fun n => charge n n (cap n))
  unfold charge budget bound cap
  repeat' first | exact Polynomial.base | exact Polynomial.const _ | apply Polynomial.add | apply Polynomial.mul

theorem upper (m d n : Nat) (a : m ≤ n) (b : d ≤ n) (c : B.tiles.length ≤ n) :
    (emit B m d).len ≤ allowance n := by
  cases d with
  | zero =>
    rw [emit,Writer.number,re_len]
    apply Nat.le_trans (B.size_bound m).2
    refine Nat.le_trans ?_ (Nat.le_add_right (formulaSize n n) _)
    unfold formulaSize templateCost answerCost cellCost
    with_reducible repeat' first | exact Nat.le_refl _ | exact a | exact c | apply Nat.add_le_add | apply Nat.mul_le_mul
  | succ d =>
    rw [emit,Writer.number,re_len]
    have h : d ≤ n := by omega
    have e : mass (jobs B d) ≤ cap n := by
      apply Nat.le_trans (mass_cost B d)
      unfold cap
      with_reducible repeat' first | exact Nat.le_refl _ | exact c | apply Nat.add_le_add | apply Nat.mul_le_mul
    apply Nat.le_trans (measure B m d).2
    refine Nat.le_trans ?_ (Nat.le_add_left (charge n n (cap n)) _)
    unfold charge budget bound
    with_reducible repeat' first | exact Nat.le_refl _ | exact e | exact h | exact a | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem uniform : ∃ k : Nat, ∀ {γ : Type} [DecidableEq γ] (B : Square γ) (m d),
    (emit B m d).len ≤ (m+d+B.tiles.length+2)^k := by
  obtain ⟨k,g⟩ := polynomial
  refine ⟨k,?_⟩
  intro γ _ B m d
  exact Nat.le_trans (upper B m d _ (by omega) (by omega) (by omega)) (g _ (by omega))

def compiler : Schema where
  emit := emit
  exact := by intro γ _ B m d _ h; exact specification B h
  size := uniform

theorem fixed {L : Binary} {d} (v : Bool) (a : ExponentialSpace (d+1) L) :
    Schema.Sized 0 L (Input.Fragment v (d+1)) := compiler.fixed_size v a

theorem arbitrary {L : Binary} (v : Bool) (a : TowerTime L) :
    ∃ i, Schema.Sized i L (Input.Language v) ∧
      ∀ J, J ≠ .k → Schema.Sized i L (Writer.Target J v 2) := compiler.uniform_size v a
end IK.Rank.Board
