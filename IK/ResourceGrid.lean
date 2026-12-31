import IK.ResourceCompiler
/-!
Use the space-to-square construction on the actual binary inputs.
There are no promises on computations starting with an arbitrary
word of the larger tape alphabet. The result bit can be complemented
without imposing any condition on the original transition table.
-/
namespace IK.Resource
open Machine Stack Profiles Tile
variable {Q σ : Type} {L : Word → Prop}

theorem pointwise (M : TM Q σ) (w : List σ) {N S}
    (b : ∀ i, (M.pad.run (M.startAt w) i).head ≤ S)
    (u : M.enough S N) (v : M.yes w) :
    M.pad.safe N (M.startAt w) (2^(N-1)) ∧
      M.accepting (M.pad.run (M.startAt w) (2^(N-1))).state = true := by
  obtain ⟨t,g,p⟩ := v
  obtain ⟨j,l,q,e⟩ := TM.first (P:=fun j => M.pad.accepting (M.pad.run (M.startAt w) j).state = true)
    (t:=t) p
  have d : M.pad.safe (S+1) (M.startAt w) j := by
    intro i a
    have r := b (i+1)
    have f := g i (by omega)
    rw [TM.run,TM.after] at r
    simp only at r
    unfold TM.legal
    unfold TM.enabled at f
    cases z : (M.pad.act (M.pad.run (M.startAt w) i) false).way <;>
      simp [z,room,shift] at * <;> omega
  have h : (M.startAt w).head < S + 1 := Nat.succ_pos _
  have small := M.pad.hit_bound h d q e
  have lim : M.pad.alphabet.length * (S+1) ≤ N-1 := Nat.le_sub_one_of_lt u.2
  have mono := Nat.pow_le_pow_right (by decide : 0 < 2) lim
  exact M.lengthen (M.pad.enlarge u.1 d) q (by omega)

namespace Device
variable (D : Device Q σ) (v : Bool)
abbrev chosen := D.select (!v)
def parameter (k n : Nat) := (D.chosen v).widen (TM.power k n)
variable [DecidableEq Q] [DecidableEq σ]
def board (w : Word) := (D.chosen v).spaceGrid (w.map D.code)
def generates (L : Word → Prop) (k : Nat) (d : Nat → Nat) :=
  ∀ w, (D.board v w).wins (tower (D.parameter v k w.length) (d w.length)) ↔
    (L w ↔ v = false)

theorem table (w : Word) :
    let M := D.chosen v
    let B := D.board v w
    B.tiles ≠ [] ∧ B.tiles.length ≤ M.gridSize w.length ∧
    B.tiles.length+B.initial.length+B.final.length+B.horizontal.length+B.vertical.length ≤
      M.tableSize w.length := by
  obtain ⟨u,t⟩ := (D.chosen v).size_tables (w.map D.code)
  have e := (D.chosen v).size_grid (w.map D.code)
  rw [List.length_map] at t e
  exact ⟨u,e,t⟩

omit [DecidableEq Q] [DecidableEq σ] in
theorem parameter_pos (k n) : 0 < D.parameter v k n := by unfold parameter TM.widen; omega
omit [DecidableEq Q] [DecidableEq σ] in
theorem parameter_poly (k) : Polynomial (D.parameter v k) :=
  (D.chosen v).widen_poly ((Polynomial.base.add (Polynomial.const 2)).power k)

theorem produce (k : Nat) (w : Word) :
    let M := D.chosen v
    let i := M.generate k (w.map D.code)
    i.table = D.board v w ∧ i.parameter.length = D.parameter v k w.length ∧
      i.steps ≤ M.programFee k w.length := by
  have e := (D.chosen v).generate_bound k (w.map D.code)
  rw [List.length_map] at e
  exact ⟨rfl,by simp [TM.generate,TM.unary,parameter],e⟩

theorem square {s t b w} (a : D.Trace w s t b) (k d) (r : b = true ↔ L w)
    (h : min s t ≤ tower (TM.power k w.length) (d+1)) :
    (D.board v w).wins (tower (D.parameter v k w.length) d) ↔ (L w ↔ v = false) := by
  let M := D.chosen v
  let m := tower (D.parameter v k w.length) d
  have p : 0 < m := Nat.lt_of_lt_of_le (D.parameter_pos v k _) (level_mono _ (Nat.zero_le _))
  have g : ∀ i, (M.pad.run (M.startAt (w.map D.code)) i).head ≤ tower (TM.power k w.length) (d+1) :=
    fun i => Nat.le_trans (Nat.le_min.mpr ⟨a.position (!v) i,a.time_position (!v) i⟩) h
  have z : (D.board v w).wins m ↔ M.yes (w.map D.code) :=
    (M.exact_steps _ m p).trans ⟨fun ⟨u,y⟩ => M.sound _ u y,
      pointwise M _ g (M.sufficient (TM.power k w.length) d)⟩
  refine z.trans ((a.yes (!v)).trans ?_)
  rw [← r]
  cases b <;> cases v <;> simp

theorem fixed {p} {d} (a : D.Space L (fun n => tower (p n) (d+1))) (h : Polynomial p) :
    ∃ k, D.generates v L k (fun _ => d) := by
  obtain ⟨k,g⟩ := TM.power_majorant h
  refine ⟨k,fun w => ?_⟩
  obtain ⟨t,b,e,r⟩ := a w
  exact D.square v e k d r (Nat.le_trans (Nat.min_le_left _ _) (tower_mono (g _) _))

theorem uniform {p} {d} (a : D.Time L (fun n => tower 1 (tower (p n) d + 1))) (h : Polynomial p) :
    ∃ k, D.generates v L 0 (fun n => tower (TM.power k n) d) := by
  obtain ⟨k,g⟩ := TM.power_majorant h
  refine ⟨k,fun w => ?_⟩
  obtain ⟨s,t,b,e,l,r⟩ := a w
  exact D.square v e 0 _ r (Nat.le_trans (Nat.min_le_right _ _)
    (Nat.le_trans l (level_mono 1 (Nat.succ_le_succ (tower_mono (g _) d)))))
end Device
end IK.Resource
