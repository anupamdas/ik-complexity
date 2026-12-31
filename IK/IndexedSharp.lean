import IK.IndexedBound
import IK.IndexedStorage
import IK.IndexedZero
import IK.AuditSharp
/-! The two indexed deciders, with bounds on actual transitions
and on every configuration of the space computation. -/
namespace IK.Indexed
open Profiles Resource Diagram
open IndexedZero (Input input)

def atStep (u : Input) (t : Nat) := run (step u) (.call .start []) t
noncomputable def liveSize (u : Input) (t : Nat) := stateSize (atStep u t) + 8 * sizeOf u

/-- The time decider pays one transition to inspect the root and dispatch
to one of two finite instruction tables. The parameter is the elapsed
time, never a clock stored or read by the machine. -/
def timedAnswer (u : Input) : Nat → Option Bool
  | 0 => none
  | t+1 =>
    if depth u = 0 then
      match IndexedZero.run u t (.seed u.ids []) with
      | .halt b => some b
      | _ => none
    else
      match atStep u t with
      | .ret b [] => some b
      | _ => none

def InTime (u : Input) (T : Nat) (v : Bool) :=
  ∃ t, t ≤ T ∧ timedAnswer u t = some v

/-- One computation meeting both ceilings, including the final state. -/
def Trace (u : Input) (T M : Nat) (v : Bool) :=
  ∃ t, t+3 ≤ T ∧ atStep u t = .ret v [] ∧
    (∀ i < t, ¬ (atStep u i).Halt) ∧ ∀ i ≤ t, liveSize u i ≤ M

def overhead (B : Nat) := (H B + 2) + (storeBound B (H B) + tableBound B)

theorem overhead_poly : Polynomial overhead := by
  have p : Polynomial H := height_poly
  exact (p.add (.const 2)).add ((storeBound_poly .base p).add tableBound_poly)

theorem charge {B n d k : Nat} (h : overhead B ≤ B^k) (e : n+3 ≤ B)
    (j : tower (n+3) d = B) :
    storeBound (n+3) (H B) + tableBound (n+3) ≤ spaceLimit n k d := by
  apply Nat.le_trans (Nat.add_le_add (storeBound_mono e (Nat.le_refl _)) (tableBound_mono e))
  apply Nat.le_trans (Nat.le_add_left _ (H B+2))
  apply Nat.le_trans h
  subst B
  cases d
  · exact Nat.le_refl _
  · exact absorb (n+3) k _

/-- At d=0 the trace still proves polynomial space. Its time bound there
has a polynomial exponent. The time decider uses the deletion machine
at that depth. -/
theorem dfs : ∃ k : Nat, ∀ {α : Type} [DecidableEq α] (a : F α),
    let n := (Shared.stock a).length
    let B := tower (n+3) a.md
    ∃ v, (v = true ↔ Valid .k a) ∧
      Trace (input (Shared.stock a) a) (2^(B^k)) (spaceLimit n k a.md) v := by
  obtain ⟨k,p⟩ := overhead_poly
  refine ⟨k,?_⟩
  intro α inst a n B
  have low : n+3 ≤ B := floor .. 
  have z := p B (by omega)
  obtain ⟨v,q,ok⟩ := computed a
  obtain ⟨t,tim,out,early,mem⟩ := storage_with_input q
  refine ⟨v,ok,t,Nat.le_trans tim ?_,out,early,fun i w => ?_⟩
  · change 4*2^(H B) ≤ 2^(B^k)
    rw [Nat.mul_comm,show 4 = 2^2 from rfl,← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.le_trans (Nat.le_add_right _ _) z
  · exact Nat.le_trans (mem i w) (charge z low rfl)


theorem short_zero {u : Input} {v : Bool} {n c j : Nat}
    (m : depth u = 0) (e : IndexedZero.Runs u (tower ((n+4)*j) 1) v)
    (b : j+1 ≤ c) : InTime u (tower ((n+4)*c) 1) v := by
  obtain ⟨t,z,w⟩ := e
  refine ⟨t+1,?_,by rw [timedAnswer,if_pos m,w]⟩
  have le : (n+4)*j+1 ≤ (n+4)*c := by
    have := Nat.mul_le_mul_left (n+4) b
    rw [Nat.mul_succ] at this; omega
  apply Nat.le_trans _ (Nat.pow_le_pow_right (n:=2) (by decide) le)
  change t ≤ 2^((n+4)*j) at z
  rw [Nat.pow_succ]
  have := Nat.one_le_two_pow (n:=(n+4)*j)
  omega

theorem short_positive {u : Input} {v : Bool} {n c k r M : Nat}
    (m : depth u ≠ 0) (e : Trace u (2^((tower (n+3) (r+1))^k)) M v)
    (b : k+1 ≤ c) : InTime u (tower ((n+4)*c) (r+1+1)) v := by
  obtain ⟨t,z,w,_⟩ := e
  refine ⟨t+1,?_,by rw [timedAnswer,if_neg m,w]⟩
  apply Nat.le_trans (show t+1 ≤ 2^((tower (n+3) (r+1))^k) by omega)
  rw [tower]
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.le_trans (absorb (n+3) k r) (tower_mono (Nat.mul_le_mul_left _ b) _)

/-- Both deciders operate on exactly the same finite array. -/
theorem sharp : ∃ c k : Nat, ∀ {α : Type} [DecidableEq α] (a : F α),
    let n := (Shared.stock a).length
    let u := input (Shared.stock a) a
    ∃ v, (v = true ↔ Valid .k a) ∧
      InTime u (tower ((n+4)*c) (a.md+1)) v ∧
      Trace u (2^((tower (n+3) a.md)^k)) (spaceLimit n k a.md) v := by
  obtain ⟨k,slow⟩ := dfs
  obtain ⟨j,quick⟩ := IndexedZero.sharp
  refine ⟨max k j + 1,k,?_⟩
  intro α inst a n u
  obtain ⟨v,e,g⟩ := slow a
  refine ⟨v,e,?_,g⟩
  have z : depth u = a.md := depth_read ((stock_input a).1 (F.mem_subs _))
  cases h : a.md with
  | zero =>
    obtain ⟨w,f,t⟩ := quick a h
    obtain rfl : v = w := Bool.eq_iff_iff.mpr (e.trans f.symm)
    exact short_zero (z.trans h) t (by omega)
  | succ r =>
    rw [h] at g
    exact short_positive (by rw [z,h]; omega) g (by omega)

end IK.Indexed

namespace IK.Paper
open Profiles Resource
/-- Theorem 1.2 including the location of the antichain. -/
theorem quantitative :
    (∃ c k : Nat, ∀ {α : Type} [DecidableEq α] (a : F α),
      let n := (Shared.stock a).length
      let u := IndexedZero.input (Shared.stock a) a
      (∃ v, (v = true ↔ Valid .k a) ∧
        Indexed.InTime u (tower ((n+4)*c) (a.md+1)) v ∧
        Indexed.Trace u (2^((tower (n+3) a.md)^k)) (spaceLimit n k a.md) v) ∧
      (¬Valid .k a → Frontier.Has a (tower (n+3) (a.md+1)))) ∧
    (∀ d, 0 < d → ∃ j, ∀ m, 0 < m → ∃ a : F Nat,
      a.md = d ∧ a.len ≤ j*m ∧ (Input.bits a).length ≤ (2*j+2*m.log2+6)*(j*m) ∧
      ¬ Valid .k a ∧ Frontier.Has a (tower ((Shared.stock a).length+3) (d+1)) ∧
      AuditWidth.ConeWide a (tower m (d+1))) := by
  obtain ⟨c,k,t⟩ := Indexed.sharp
  exact ⟨⟨c,k,fun a => ⟨t a,Shared.models a⟩⟩,AuditWidth.sharp_binary_cone⟩

end IK.Paper
