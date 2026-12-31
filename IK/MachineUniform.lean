import IK.MachineClasses
/-! Remove any effectiveness requirement on the particular polynomial
majorant by replacing it with a fixed power. Give the uniform reduction
directly for deterministic tower time with stationary halting states. -/
namespace IK.Machine.TM
open Profiles Resource Tile
variable {Q σ : Type} (M : TM Q σ)

theorem power_majorant {p} (h : Polynomial p) :
    ∃ k, ∀ n : Nat, p n ≤ (n+2)^k := by
  obtain ⟨k,g⟩ := h
  let r := k+p 0+p 1
  refine ⟨r,fun n => ?_⟩
  have t : r < (n+2)^r := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by omega) _)
  by_cases a : n < 2
  · have v : n = 0 ∨ n = 1 := by omega
    unfold r at *
    rcases v with rfl|rfl <;> omega
  · exact Nat.le_trans (g n (by omega)) (Nat.le_trans (Nat.pow_le_pow_left
      (show n ≤ n+2 by omega) k) (Nat.pow_le_pow_right (by omega) (by unfold r; omega)))

theorem indexed_space {p : Nat → Nat} (d : Nat)
    (b : M.space (fun n => tower (p n) (d+1))) (h : Polynomial p) :
    ∃ k : Nat, M.space (fun n => tower ((n+2)^k) (d+1)) := by
  obtain ⟨k,g⟩ := power_majorant h
  exact ⟨k,fun w t => Nat.le_trans (b w t) (Diagram.tower_gap (p w.length)
    ((w.length+2)^k) 0 (d+1) (g w.length))⟩

def stoppedBy (T : Nat → Nat) :=
  ∀ w : List σ, let c := M.pad.run (M.startAt w) (T w.length)
                M.pad.after c false = c

theorem travel (w : List σ) (t : Nat) :
    (M.pad.run (M.startAt w) t).head ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [run,after]
    simp only
    cases (M.pad.act (M.pad.run (M.startAt w) t) false).way <;> simp [shift] <;> omega

theorem time_to_space {T} (h : M.stoppedBy T) : M.space T := by
  intro w t
  by_cases l : t ≤ T w.length
  · exact Nat.le_trans (M.travel w t) l
  let c := M.pad.run (M.startAt w) (T w.length)
  have f (i) : M.pad.run c i = c := by
    induction i with
    | zero => rfl
    | succ i ih => rw [run,ih]; exact h w
  have r := f (t-T w.length)
  unfold c at r
  rw [← run_add,Nat.add_sub_of_le (by omega : T w.length ≤ t)] at r
  rw [r]; exact M.travel w _

variable [DecidableEq Q] [DecidableEq σ]

theorem fixed_square {p : Nat → Nat} (d : Nat)
    (b : M.space (fun n => tower (p n) (d+1))) (h : Polynomial p) :
    ∃ k : Nat, Polynomial M.tableSize ∧
      Polynomial (fun n => M.widen ((n+2)^k)) ∧ ∀ w : List σ,
      let B := M.spaceGrid w
      B.tiles ≠ [] ∧ B.tiles.length + B.initial.length + B.final.length +
        B.horizontal.length + B.vertical.length ≤ M.tableSize w.length ∧
      (B.wins (tower (M.widen ((w.length+2)^k)) d) ↔ M.yes w) := by
  obtain ⟨k,g⟩ := M.indexed_space d b h
  exact ⟨k,M.space_to_game (p:=fun n => (n+2)^k) d g
    ((Polynomial.base.add (Polynomial.const 2)).power _)⟩

theorem fixed_modal {p : Nat → Nat} (b : M.space (fun n => 2^(p n))) (h : Polynomial p) :
    ∃ k : Nat, let q := fun n : Nat => (n+2)^k
    Polynomial (M.printed q) ∧ ∀ w : List σ,
      let a := M.out q w
      a.md = 1 ∧ a.len ≤ M.printed q w.length ∧
      (¬Valid .k a ↔ M.yes w) ∧ (¬Valid .k4 a ↔ M.yes w) ∧
      (guard 0 a).md = 1 ∧ (guard 0 a).len ≤ 3*M.printed q w.length ∧
      (∀ L, ¬Valid L (guard 0 a) ↔ M.yes w) := by
  obtain ⟨k,g⟩ := M.indexed_space (p:=p) 0 b h
  exact ⟨k,M.space_to_depth_one (p:=fun n => (n+2)^k) g
    ((Polynomial.base.add (Polynomial.const 2)).power _)⟩

theorem uniform_square {d : Nat → Nat} (h : M.stoppedBy (fun n => tower 1 (d n+1))) :
    Polynomial M.tableSize ∧ ∀ w : List σ, let B := M.spaceGrid w
      B.tiles ≠ [] ∧ B.tiles.length + B.initial.length + B.final.length +
        B.horizontal.length + B.vertical.length ≤ M.tableSize w.length ∧
      (B.wins (tower (M.widen 1) (d w.length)) ↔ M.yes w) :=
  ⟨M.table_poly,fun w => ⟨(M.size_tables w).1,(M.size_tables w).2,
    M.deterministic_tower (p:=fun _ => 1) (d:=d) (M.time_to_space h) w⟩⟩
end IK.Machine.TM
