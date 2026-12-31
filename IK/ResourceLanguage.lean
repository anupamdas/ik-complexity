import IK.ResourceSetup
/-! Correctness on an explicit binary language and closure of the
bounds under any fixed polynomial overhead in the charged resource.
The Boolean flag selects validity or nonvalidity. A malformed input
belongs to neither language. -/
namespace IK.Resource.Input
open Profiles Diagram Probe

def Language (valid : Bool) (s : List Bool) :=
  ∃ a : Formula, bits a = s ∧ (Valid .k a ↔ valid = true)
def Fragment (valid : Bool) (d : Nat) (s : List Bool) :=
  ∃ a : Formula, bits a = s ∧ a.md ≤ d ∧ (Valid .k a ↔ valid = true)

def answer (v : Bool) (a : Probe) : Probe :=
  ⟨a.ans == v, a.ticks+1, a.peak+1⟩

theorem answer_spec (v : Bool) (a : Probe) :
    (answer v a).ans = true ↔ (a.ans = true ↔ v = true) := by
  simp only [answer,beq_iff_eq]; exact Bool.eq_iff_iff

/-- Count the initial diagram table to obtain the iteration bound.
The conservative charge allows rebuilding it inside the sieve. -/
def time (valid : Bool) (s : List Bool) : Probe :=
  match canonical s with
  | none => hold (pre s) (atom false)
  | Option.some a =>
    let r := table a
    let u := tables r.out a.md
    let q := sieve r.out a.md (u.out.length+1)
    let v := every q.out fun p => bit p a
    hold (pre s+r.ticks) (hold (u.ticks+u.out.length)
      (answer valid (hold q.ticks v)))

def space (valid : Bool) (d : Nat) (s : List Bool) : Probe :=
  match canonical s with
  | none => hold (pre s) (atom false)
  | Option.some a => if a.md ≤ d then
      let r := table a
      hold (pre s+r.ticks)
        (hold (setupSpace r.out.length d) (answer valid (explore r.out d a)))
    else hold (pre s) (atom false)

theorem time_yes (v : Bool) (a : Formula) :
    time v (bits a) = hold (pre (bits a)+(table a).ticks)
      (hold ((tables (Shared.stock a) a.md).ticks+cards (Shared.stock a).length a.md)
        (answer v (decideTime a))) := by
  simp only [time,(canonical_iff _ a).mpr rfl,table_out,tables_out,count_codes,decideTime,solve]

theorem space_yes (v : Bool) (a : Formula) {d} (e : a.md ≤ d) :
    space v d (bits a) = hold (pre (bits a)+(table a).ticks)
      (hold (setupSpace (Shared.stock a).length d) (answer v (explore (Shared.stock a) d a))) := by
  simp only [space,(canonical_iff _ a).mpr rfl,e,if_true,table_out]

theorem time_language (v : Bool) (s : List Bool) : (time v s).ans = true ↔ Language v s := by
  constructor
  · intro h
    cases t : canonical s with
    | none => simp [time,t] at h
    | some a =>
      obtain rfl := (canonical_iff ..).mp t
      rw [time_yes,ans_hold,ans_hold,answer_spec] at h
      exact ⟨a,rfl,(solve_spec a (stock_input a).1 (stock_input a).2 (Nat.le_refl _)).symm.trans h⟩
  · rintro ⟨a,rfl,h⟩
    rw [time_yes,ans_hold,ans_hold,answer_spec]
    exact (solve_spec a (stock_input a).1 (stock_input a).2 (Nat.le_refl _)).trans h

theorem space_language (v : Bool) (d : Nat) (s : List Bool) :
    (space v d s).ans = true ↔ Fragment v d s := by
  constructor
  · intro h
    cases t : canonical s with
    | none => simp [space,t] at h
    | some a =>
      obtain rfl := (canonical_iff ..).mp t
      have e : a.md ≤ d := by
        apply Classical.byContradiction; intro q
        simp [space,t,q] at h
      rw [space_yes v a e,ans_hold,ans_hold,answer_spec] at h
      exact ⟨a,rfl,e,(explore_spec a (stock_input a).1 (stock_input a).2 e).symm.trans h⟩
  · rintro ⟨a,rfl,e,h⟩
    rw [space_yes v a e,ans_hold,ans_hold,answer_spec]
    exact (explore_spec a (stock_input a).1 (stock_input a).2 e).trans h

def memory (B : Nat) := totalSpace B + 1 + setupFee B
def work (B : Nat) := totalTime B + 1 + (B*(32*B)+B)

theorem time_direct (v : Bool) (a : Formula) :
    (time v (bits a)).ticks ≤ work (tower ((Shared.stock a).length+3) (a.md+1)) +
      frontFee (bits a).length := by
  rw [time_yes]
  have c := large_cap (Shared.stock a).length a.md
  have t := card_cap (Shared.stock a).length a.md
  have p := pre_bound _ (table_time a)
  have f := solve_time c t a
  have q := Nat.le_trans (tables_time (Shared.stock a) a.md)
    (Nat.mul_le_mul c.depth (Nat.mul_le_mul_left 32 t))
  simp only [hold,answer,decideTime,work]
  exact Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ f) (Nat.add_le_add q t)) p

theorem space_direct (v : Bool) (a : Formula) {d} (e : a.md ≤ d) :
    (space v d (bits a)).peak ≤ memory (tower ((Shared.stock a).length+3) d) +
      frontFee (bits a).length := by
  rw [space_yes v a e]
  exact Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ (explore_space _))
    (setup_bound _ _)) (pre_bound _ (table_time a))

theorem front_poly : Polynomial frontFee := by
  unfold frontFee price stockFee rowFee
  repeat' first | exact Polynomial.base | exact Polynomial.const _ |
    apply Polynomial.add | apply Polynomial.mul
theorem work_poly : Polynomial work :=
  (time_poly.add (Polynomial.const 1)).add
    ((Polynomial.base.mul ((Polynomial.const 32).mul Polynomial.base)).add Polynomial.base)
theorem setup_poly : Polynomial setupFee := by
  unfold setupFee
  repeat' first | exact Polynomial.base | exact Polynomial.const _ |
    apply Polynomial.add | apply Polynomial.mul
theorem memory_poly : Polynomial memory :=
  (space_poly.add (Polynomial.const 1)).add setup_poly
end IK.Resource.Input
