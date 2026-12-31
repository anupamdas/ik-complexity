import IK.ResourceShallow
import IK.Unrolling
import IK.Costs
/-! Instrumented upper bounds for the implicit canonical round query.
The actual input includes the stock and a unary round counter. The
test is generated directly, without expanding an interpolant. -/
namespace IK.Resource.Rounds
open Profiles Diagram IPC
variable {α : Type}

def input (S : List (F α)) (a : F α) (r : Nat) := Round.cost S + a.len + r + 3
def output (n : Nat) := 4 + (5+21*n)*n + n

theorem output_poly : Polynomial output :=
  ((Polynomial.const 4).add (((Polynomial.const 5).add
    ((Polynomial.const 21).mul Polynomial.base)).mul Polynomial.base)).add Polynomial.base

theorem length (b : Bool) (S : List (F α)) (a : F α) (r : Nat) :
    (Round.test b S a r).len ≤ output (input S a r) := by
  apply Nat.le_trans (Round.len_test ..)
  unfold output input
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _) (by omega)

variable [DecidableEq α]

def bounded (b : Bool) (S : List (F α)) (a : F α) (r : Nat) :=
  let q := Round.test b S a r
  explore (Shared.stock q) r q

def unrestricted (b : Bool) (S : List (F α)) (a : F α) (r : Nat) :=
  decideTime (Round.test b S a r)

theorem run_space : ∃ k, ∀ {α : Type} [DecidableEq α] (b : Bool) (S : List (F α))
    (a : F α) (r : Nat),
    ((bounded b S a r).ans = true ↔ Round.Succeeds b S a r) ∧
    (bounded b S a r).peak ≤ spaceLimit (output (input S a r)) k r := by
  obtain ⟨k,g⟩ := fixed_space
  refine ⟨k,?_⟩
  intro α inst b S a r
  have t := g r _ (Round.test_depth b S a r)
  have e := length b S a r
  refine ⟨t.1,Nat.le_trans t.2 ?_⟩
  cases r
  · exact Nat.pow_le_pow_left (Nat.add_le_add_right e 3) _
  · exact tower_mono (Nat.mul_le_mul_right (k+1) (Nat.add_le_add_right e 4)) _

theorem run_time : ∃ c, ∀ {α : Type} [DecidableEq α] (b : Bool) (S : List (F α))
    (a : F α) (r : Nat),
    let m := output (input S a r)
    ((unrestricted b S a r).ans = true ↔ Round.Succeeds b S a r) ∧
    (unrestricted b S a r).ticks ≤ tower 1 ((m+4)*c+(m+1)) := by
  obtain ⟨c,g⟩ := uniform_time
  refine ⟨c,?_⟩
  intro α inst b S a r
  have t := g (Round.test b S a r)
  have e := length b S a r
  exact ⟨t.1,Nat.le_trans t.2 (level_mono 1 (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right e 4)) (Nat.add_le_add_right e 1)))⟩

theorem implicit_test (P : Pitts (F α)) (b : Bool) (S : List (F α)) (a : F α) (r : Nat) :
    ((bounded b S a r).ans = true ↔ Ent (E P b S r) (Round.sharp a)) ∧
    ((unrestricted b S a r).ans = true ↔ Ent (E P b S r) (Round.sharp a)) := by
  obtain ⟨_,u⟩ := run_space
  obtain ⟨_,t⟩ := run_time
  exact ⟨(u b S a r).1.trans (atomized P b S a r).symm,
    (t b S a r).1.trans (atomized P b S a r).symm⟩

theorem reflect (a : F α) (r : Nat) (d : a.md ≤ r) :
    ((bounded false a.subs a r).ans = true ↔ Valid .k a) ∧
    ((bounded true (guard 0 a).subs (guard 0 a) r).ans = true ↔ Valid .k a) := by
  obtain ⟨_,u⟩ := run_space
  exact ⟨(u _ _ _ _).1.trans (Round.cutoff (fun _ x => x) d),
    (u _ _ _ _).1.trans (Round.guarded_round d)⟩
end IK.Resource.Rounds
