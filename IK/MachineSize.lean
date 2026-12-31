import IK.MachineSpace
import IK.ResourceCost
/-! Polynomial sizes of the output tables and the depth-one formulas.
One symbol per name. The estimates count entries, not bit operations. -/
namespace IK.Machine
open Tile Profiles Resource
variable {Q σ : Type} [DecidableEq Q] [DecidableEq σ]

namespace Midpoint
variable (L : Local σ)

theorem nonempty : (grid L).tiles ≠ [] := by
  let c : Panel σ := ⟨⟨none,⟨L.blank,L.blank,L.blank⟩,none⟩,⟨false,false,false,false⟩,0⟩
  have t : c ∈ (grid L).tiles := by
    refine List.mem_filter.mpr ⟨(base L).raw_mem _ (Nat.zero_le _),decide_eq_true ?_⟩
    simp [Good,c]
  intro e; rw [e] at t; contradiction

def budget (s n : Nat) := Local.bound (s*(s*s)) n

theorem tile_bound : (grid L).tiles.length ≤ budget L.symbols.length L.input.length := by
  apply Nat.le_trans (List.length_filter_le _ _)
  simp [Local.raw,Local.windows,Local.extras,show masks.length = 16 from rfl,base,
    cross_length,budget,Local.bound]

theorem table_count (k : Nat) (h : (grid L).tiles.length ≤ k) :
    (grid L).tiles.length + (grid L).initial.length + (grid L).final.length +
       (grid L).horizontal.length + (grid L).vertical.length ≤
      k+2*k+2*k+(2*k)*(2*k)+(2*k)*(2*k) := by
  have e : (letters L).length ≤ 2*k := by
    rw [letters,cross_length]; exact Nat.mul_le_mul_left 2 h
  have t : (pairs L).length ≤ 2*k*(2*k) := by
    rw [pairs,cross_length]; exact Nat.mul_le_mul e e
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply Nat.add_le_add
      · exact Nat.add_le_add h (Nat.le_trans (List.length_filter_le _ _) e)
      · exact Nat.le_trans (List.length_filter_le _ _) e
    · exact Nat.le_trans (List.length_filter_le _ _) t
  · exact Nat.le_trans (List.length_filter_le _ _) t

end Midpoint

def formulaSize (t m : Nat) :=
  11 * templateCost (m+m) t (4*((2*t)*(2*t))) (64*m+34) + 52*(m+m)+30

theorem monotone {t u : Nat} (e : t ≤ u) (m) : formulaSize t m ≤ formulaSize u m := by
  unfold formulaSize templateCost answerCost
  have a := Nat.mul_le_mul_left 2 e
  have b := Nat.mul_le_mul_left 4 (Nat.mul_le_mul a a)
  refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 11 ?_) _) _
  refine Nat.add_le_add_right (Nat.add_le_add ?_ (Nat.mul_le_mul_right _ b)) _
  exact Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left 30 (Nat.add_le_add_right (Nat.mul_le_mul_right _ e) _)) _)
    (Nat.mul_le_mul e (Nat.add_le_add_right (Nat.mul_le_mul_right _ e) _))

theorem print_bound {t m : Nat → Nat} (h : Polynomial t) (b : Polynomial m) :
    Polynomial (fun n => formulaSize (t n) (m n)) := by
  unfold formulaSize templateCost answerCost cellCost
  have w := b.add b
  have c := ((Polynomial.const 12).mul w).add (Polynomial.const 7)
  have a := (h.mul (c.add (Polynomial.const 1))).add (Polynomial.const 1)
  have z := (Polynomial.const 2).mul h
  have q := (Polynomial.const 4).mul (z.mul z)
  have f := ((Polynomial.const 64).mul b).add (Polynomial.const 34)
  have u := ((Polynomial.const 2).mul c).add (Polynomial.const 6)
  have i := ((Polynomial.const 60).mul w).add ((Polynomial.const 30).mul a)
  have j := h.mul ((h.mul u).add (Polynomial.const 4))
  have p := q.mul (((f.add ((Polynomial.const 2).mul c)).add (Polynomial.const 6)).add (Polynomial.const 1))
  have e := ((i.add j).add p).add (Polynomial.const 200)
  exact (((Polynomial.const 11).mul e).add ((Polynomial.const 52).mul w)).add (Polynomial.const 30)

namespace TM
variable (M : TM Q σ)
def gridSize (n : Nat) := Midpoint.budget M.alphabet.length (n+1)
def tableSize (n : Nat) :=
  let k := M.gridSize n
  k+2*k+2*k+(2*k)*(2*k)+(2*k)*(2*k)
def printed (p : Nat → Nat) (n : Nat) := formulaSize (M.gridSize n) (M.widen (p n))

omit [DecidableEq Q] [DecidableEq σ] in
theorem grid_poly : Polynomial M.gridSize := by
  unfold gridSize Midpoint.budget Local.bound
  repeat' first | exact Polynomial.base | exact Polynomial.const _ |
    apply Polynomial.add | apply Polynomial.mul

omit [DecidableEq Q] [DecidableEq σ] in
theorem table_poly : Polynomial M.tableSize := by
  have e := M.grid_poly
  have h := (Polynomial.const 2).mul e
  exact (((e.add h).add h).add (h.mul h)).add (h.mul h)

omit [DecidableEq Q] [DecidableEq σ] in
theorem widen_poly {p : Nat → Nat} (h : Polynomial p) :
    Polynomial (fun n => M.widen (p n)) := Polynomial.add h (Polynomial.const _)

omit [DecidableEq Q] [DecidableEq σ] in
theorem printed_poly {p : Nat → Nat} (h : Polynomial p) : Polynomial (M.printed p) := by
  exact print_bound M.grid_poly (M.widen_poly h)

theorem size_grid (w : List σ) : (M.spaceGrid w).tiles.length ≤ M.gridSize w.length := by
  have a := Midpoint.tile_bound (M.pad.localize w)
  have e : (M.pad.localize w).input.length ≤ w.length+1 := by
    simp [localize,encode]
  apply Nat.le_trans a
  unfold gridSize Midpoint.budget Local.bound
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ e))

theorem size_tables (w : List σ) :
    let B := M.spaceGrid w
    B.tiles ≠ [] ∧ B.tiles.length + B.initial.length + B.final.length +
       B.horizontal.length + B.vertical.length ≤ M.tableSize w.length :=
  ⟨Midpoint.nonempty _,Midpoint.table_count _ _ (M.size_grid w)⟩

theorem space_to_game {p : Nat → Nat} (d : Nat)
    (b : M.space (fun n => tower (p n) (d+1))) (h : Polynomial p) :
    Polynomial M.tableSize ∧ Polynomial (fun n => M.widen (p n)) ∧ ∀ w : List σ,
      let B := M.spaceGrid w
      B.tiles ≠ [] ∧ B.tiles.length + B.initial.length + B.final.length +
        B.horizontal.length + B.vertical.length ≤ M.tableSize w.length ∧
        (B.wins (tower (M.widen (p w.length)) d) ↔ M.yes w) :=
  ⟨M.table_poly,M.widen_poly h,fun w => ⟨(M.size_tables w).1,(M.size_tables w).2,
    M.deterministic_fixed d b w⟩⟩

def out (p : Nat → Nat) (w : List σ) := (M.spaceGrid w).reduce (M.widen (p w.length))

theorem space_to_depth_one {p : Nat → Nat} (b : M.space (fun n => 2^(p n))) (h : Polynomial p) :
    Polynomial (M.printed p) ∧ ∀ w : List σ,
      let a := M.out p w
      a.md = 1 ∧ a.len ≤ M.printed p w.length ∧
      (¬Valid .k a ↔ M.yes w) ∧ (¬Valid .k4 a ↔ M.yes w) ∧
      (guard 0 a).md = 1 ∧ (guard 0 a).len ≤ 3*M.printed p w.length ∧
      (∀ L, ¬Valid L (guard 0 a) ↔ M.yes w) := by
  refine ⟨M.printed_poly h,fun w => ?_⟩
  obtain ⟨e,g⟩ := (M.spaceGrid w).size_bound (M.widen (p w.length))
  have a := M.deterministic_exp b w
  have l := Nat.le_trans g (monotone (M.size_grid w) _)
  refine ⟨e,l,a,?_,(guard_md 0 _).trans e,Nat.le_trans (guard_len 0 _) (Nat.mul_le_mul_left 3 l),?_⟩
  · exact (not_congr (shallow_k4 _ (Nat.le_of_eq e))).trans a
  · exact fun L => (not_congr (level_guards L _).symm).trans a
end TM
end IK.Machine
