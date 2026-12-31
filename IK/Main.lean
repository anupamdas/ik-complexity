import IK.RoundParser
import IK.ExactAppendix
/-! Quantitative table estimates and general transfer lemmas. See IK.Paper for unconditional binary classifications. Specialized and general
claims have separate declarations. No compiler is postulated. -/
namespace IK.Main
open Rank Profiles Resource Resource.Schema
theorem quantitative : ∃ c k : Nat, ∀ {α : Type} [DecidableEq α] (a : F α),
    let n := (Shared.stock a).length
    ((decideTime a).ans = true ↔ Valid .k a) ∧
    ((decideSpace a).ans = true ↔ Valid .k a) ∧
    (decideTime a).ticks ≤ tower ((n+4)*c) (a.md+1) ∧
    (decideSpace a).peak ≤ spaceLimit n k a.md ∧
    (¬Valid .k a → Frontier.Has a (tower (n+3) (a.md+1))) := by
  obtain ⟨c,g⟩ := shared_time
  obtain ⟨k,s⟩ := shared_space
  exact ⟨c,k,fun a => ⟨(g a).1,(s a).1,(g a).2,(s a).2,Shared.models a⟩⟩

theorem sharp_binary (d : Nat) (h : 0 < d) :
    ∃ c : Nat, ∀ m, 0 < m → ∃ a : F Nat,
      a.md = d ∧ a.len ≤ c*m ∧ (Input.bits a).length ≤ (2*c+2*m.log2+6)*(c*m) ∧
      ¬Valid .k a ∧ Frontier.Has a (tower ((Shared.stock a).length+3) (d+1)) ∧
      Frontier.Wide a (tower m (d+1)) := by
  obtain ⟨c,p⟩ := every_depth d h
  refine ⟨c,fun m v => ?_⟩
  obtain ⟨a,t,e,f,_,r⟩ := p m v
  have n := (Writer.depth a).trans t
  have b := mt (Writer.valid .k a).mp f
  refine ⟨Writer.number a,n,by simpa only [Writer.number,Select.re_len] using e,
    Board.bits a e,b,?_,?_⟩
  · have u := Shared.models _ b; rw [n] at u; exact u
  · intro M x y
    let j := fun z => Writer.find z (Writer.names a)
    exact r (IPC.view M j) x (mt (IPC.rename_sat M j a x).mpr y)

theorem fixed_from_codes (d : Nat) (v : Bool)
    (algorithm : SpaceCode (Input.space v (d+1)))
    (transducer : Board.compiler.FixedCode v d) :
    SpaceComplete (d+1) (Input.Fragment v (d+1)) :=
  Board.compiler.fixed_complete v algorithm transducer

theorem tower_from_codes (v : Bool) (algorithm : TimeCode (Input.time v))
    (direct : Clocked false Board.compiler v) (transitive : Clocked true Board.compiler v) :
    TowerComplete (Input.Language v) ∧
      ∀ J, J ≠ .k → TowerHard (Writer.Target J v 2) :=
  ⟨⟨ik_time v algorithm,Board.compiler.uniform_with_clock v direct⟩,
    fun _ e => Board.compiler.transitive_with_clock v transitive e⟩
end IK.Main
