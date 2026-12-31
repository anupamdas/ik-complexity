import IK.IndexedRun
namespace IK.Indexed
variable {X : Type} {step : X → Op X} {x y z : X} {a b : Bool} {g : Gate}
  {h k : Nat} {P Q : Prop}
theorem Eval.mono (e : Eval step x h a) (u : h ≤ k) : Eval step x k a := by
  induction e generalizing k with
  | stop m => cases k with
    | zero => omega
    | succ k => exact .stop m
  | go m _ ih => cases k with
    | zero => omega
    | succ k => exact .go m (ih (by omega))
  | flip m _ ih => cases k with
    | zero => omega
    | succ k => exact .flip m (ih (by omega))
  | fork m _ _ ih jh => cases k with
    | zero => omega
    | succ k => exact .fork m (ih (by omega)) (jh (by omega))

def Checks (step : X → Op X) (x : X) (h : Nat) (P : Prop) :=
  ∃ b, Eval step x h b ∧ (b = true ↔ P)

namespace Checks
theorem mono (u : h ≤ k) (p : Checks step x h P) : Checks step x k P :=
  let ⟨_,r,t⟩ := p; ⟨_,r.mono u,t⟩
theorem iff (v : P ↔ Q) (p : Checks step x h P) : Checks step x h Q :=
  let ⟨_,r,t⟩ := p; ⟨_,r,t.trans v⟩
theorem stop (m : step x = .stop a) (v : a = true ↔ P) : Checks step x (h+1) P :=
  ⟨_,.stop m,v⟩
theorem go (m : step x = .go y) (p : Checks step y h P) : Checks step x (h+1) P :=
  let ⟨_,r,t⟩ := p; ⟨_,.go m r,t⟩
theorem flip (m : step x = .flip y) (p : Checks step y h P) : Checks step x (h+1) (¬P) := by
  obtain ⟨a,r,t⟩ := p
  exact ⟨_,.flip m r,by simp [← t]⟩
theorem both (m : step x = .fork .both y z) (p : Checks step y h P) (q : Checks step z h Q) :
    Checks step x (h+1) (P ∧ Q) := by
  obtain ⟨a,r,t⟩ := p; obtain ⟨b,s,u⟩ := q
  exact ⟨_,.fork m r s,by simp [Gate.eval,t,u]⟩
theorem either (m : step x = .fork .either y z) (p : Checks step y h P) (q : Checks step z h Q) :
    Checks step x (h+1) (P ∨ Q) := by
  obtain ⟨a,r,t⟩ := p; obtain ⟨b,s,u⟩ := q
  exact ⟨_,.fork m r s,by simp [Gate.eval,t,u]⟩
theorem same (m : step x = .fork .same y z) (p : Checks step y h P) (q : Checks step z h Q) :
    Checks step x (h+1) (P ↔ Q) := by
  obtain ⟨a,r,t⟩ := p; obtain ⟨b,s,u⟩ := q
  exact ⟨_,.fork m r s,by rw [Gate.eval,beq_iff_eq, Bool.eq_iff_iff,t,u]⟩
end Checks
end IK.Indexed
