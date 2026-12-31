import IK.ResourceDeciders
/-!
Both implicit canonical round problems are reached on explicit
subformula stocks. The transitive query uses a level guard.
-/
namespace IK.Resource.Schema
open Profiles Machine Stack IPC
variable {Q σ : Type} [DecidableEq Q] [DecidableEq σ]
  (C : Schema) (D : Device Q σ) (v : Bool) {L : Binary} {d : Nat → Nat} {k : Nat}

def Query {α : Type} [DecidableEq α] (b v : Bool) (a : F α) (r) :=
  Ent (Established.stage b a.subs r) (Round.sharp a) ↔ v = true

theorem routes (g : D.generates v L k d) (w : Word) :
    let a := C.expr D v k d w
    let r := d w.length + 1
    (Input.Language v (C.direct D v k d w) ↔ L w) ∧
    (Input.Fragment v r (C.direct D v k d w) ↔ L w) ∧
    (∀ J, J ≠ .k → (Writer.Target J v 2 (C.flatMap D v k d w) ↔ L w)) ∧
    (Query false v a r ↔ L w) ∧
    (Query true v (guard 0 a) r ↔ L w) := by
  obtain ⟨m,e⟩ := C.witness D v k d g w
  have t := Rounds.reflect _ _ (Nat.le_of_eq m)
  have f := (ipc_stages false _ _ _).1.symm.trans t.1
  have h := (ipc_stages true _ _ _).1.symm.trans t.2
  exact ⟨C.lower _ _ _ _ g w,(Writer.printed .k v _ _ (Nat.le_of_eq m)).trans e,
    fun _ j => C.transitive D v k _ g j w,(iff_congr f Iff.rfl).trans e,
    (iff_congr h Iff.rfl).trans e⟩

def stageSize (a : F Nat) (r) :=
  Rounds.input a.subs a r + Rounds.input (guard 0 a).subs (guard 0 a) r

def cost (n : Nat) := (n+1)*n+n+(n+1)+3+((3*n+1)*(3*n)+3*n+(n+1)+3)
theorem cost_poly : Polynomial cost := by
  unfold cost
  repeat' first | exact Polynomial.base | exact Polynomial.const _ |
    apply Polynomial.add | apply Polynomial.mul

theorem bounded {a : F Nat} {r n} (e : a.len ≤ n) (u : r ≤ n) :
    stageSize a (r+1) ≤ cost n := by
  have h := Nat.le_trans (guard_len 0 a) (Nat.mul_le_mul_left 3 e)
  have x := Nat.le_trans (Round.len_subs a) (Nat.mul_le_mul (Nat.succ_le_succ e) e)
  have y := Nat.le_trans (Round.len_subs (guard 0 a)) (Nat.mul_le_mul (Nat.succ_le_succ h) h)
  change Round.cost a.subs ≤ (n+1)*n at x
  change Round.cost (guard 0 a).subs ≤ (3*n+1)*(3*n) at y
  unfold stageSize Rounds.input cost; omega

theorem round_size {i} (b : Bound i d) (k) :
    ∃ B, Bound i B ∧ ∀ w, stageSize (C.expr D v k d w) (d w.length+1) ≤ B w.length := by
  obtain ⟨A,u,t⟩ := C.estimate D v k d b
  refine ⟨_,u.apply_poly cost_poly,fun w => ?_⟩
  have := t w; simp only at this
  exact bounded (by omega) (by omega)

theorem fixed_rounds {d p} (s : D.Space L (fun n => tower (p n) (d+1))) (u : Polynomial p) :
    ∃ k B, Bound 0 B ∧ ∀ w, let a := C.expr D v k (fun _ => d) w
      stageSize a (d+1) ≤ B w.length ∧ (Query false v a (d+1) ↔ L w) ∧
        (Query true v (guard 0 a) (d+1) ↔ L w) := by
  obtain ⟨k,g⟩ := D.fixed v s u
  obtain ⟨B,h,t⟩ := C.round_size D v (Bound.const 0 d) k
  exact ⟨k,B,h,fun w => ⟨t w,(C.routes D v g w).2.2.2⟩⟩

theorem uniform_rounds {j p} (s : D.Time L (fun n => tower 1 (tower (p n) j+1))) (u : Polynomial p) :
    ∃ k B, Bound k B ∧ TapeCost k (Clock.unary k) ∧ ∀ w,
      let a := C.expr D v 0 (height k) w
      let r := (Clock.unary k w).length+1
      stageSize a r ≤ B w.length ∧ (Query false v a r ↔ L w) ∧
        (Query true v (guard 0 a) r ↔ L w) := by
  obtain ⟨k,h,g⟩ := timed_grid D v s u
  have t : Bound k (height k) := ⟨_,Polynomial.base,fun _ => Nat.le_refl _⟩
  obtain ⟨B,e,z⟩ := C.round_size D v t 0
  refine ⟨k,B,e,Clock.tape k h,fun w => ?_⟩
  simp only [Clock.unary,List.length_replicate]
  exact ⟨z w,(C.routes D v g w).2.2.2⟩
end IK.Resource.Schema
