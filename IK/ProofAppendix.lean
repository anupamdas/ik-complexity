import IK.ProofThree
/-! Corollary A.5 with the actual depth and number of distinct heads. -/
namespace IK.Lifting
open F IPC Types Round
variable {α : Type} {S H : List (F α)} {D : Nat} {a b c p : F α}

def Maximum (S : List (F α)) (D : Nat) :=
  (∀ a ∈ S, Modal a → a.md ≤ D) ∧ (∃ a ∈ S, Modal a ∧ a.md = D)

theorem Maximum.positive (m : Maximum S D) : 0 < D := by
  obtain ⟨a,u,v,rfl⟩ := m.2
  exact (groups_md m.1 a u v).1

theorem represented (cl : Stock.Closed S) (sa : Stock.Scoped S a) (n : Nat) (h : n < a.md) :
    ∃ b ∈ S, Modal b ∧ b.md = n+1 := by
  induction a with
  | atom | bot => contradiction
  | box a i | dia a i =>
    simp only [md] at h
    by_cases w : n < a.md
    · first | exact i (cl.boxes sa) w | exact i (cl.diamonds sa) w
    · exact ⟨_,sa,trivial,by simp [md]; omega⟩
  | conj a b i j | disj a b i j | impl a b i j =>
    simp only [md] at h
    by_cases w : n < a.md
    · exact i sa.1 w
    · exact j sa.2 (by omega)

theorem Maximum.le_count (m : Maximum S D) (cl : Stock.Closed S) (hh : Heads S H) :
    D ≤ H.length := by
  obtain ⟨a,u,v,rfl⟩ := m.2
  have h : (List.range a.md).map Nat.succ ⊆ H.map md := by
    intro i e
    obtain ⟨n,k,rfl⟩ := List.mem_map.mp e
    have g : Stock.Scoped S a := by cases a <;> first | exact u | contradiction
    obtain ⟨b,w,t,l⟩ := represented cl g n (List.mem_range.mp k)
    exact List.mem_map.mpr ⟨b,hh b w t,l⟩
  have t : ((List.range a.md).map Nat.succ).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {_ _} k z => Nat.ne_of_lt k (Nat.succ.inj z)) List.pairwise_lt_range
  simpa using Diagram.nodup_le t h

theorem three (P : Pitts (F α)) (cl : Stock.Closed S) (bx : Boxes S) (h : Three S b c p)
    (m : Maximum S D) : Stable P S (20+D) ∧ 20+D ≤ 23 := by
  have hh : Heads S [b,c,p] := by
    intro i e t
    simpa using h i e t
  have j := m.le_count cl hh
  exact ⟨three_boxes P cl bx h m.positive m.1,Nat.add_le_add_left j 20⟩

theorem quadratic (P : Pitts (F α)) (cl : Stock.Closed S) (m : Maximum S D)
    (hh : Heads S H) (hs : ∀ a ∈ H, a ∈ S ∧ Modal a)
    (bx : ∀ a, box a ∈ S → Inc S a ∨ DoubleNeg a)
    (dm : ∀ a, dia a ∈ S → Dec S a ∨ DoubleNeg a) :
    Stable P S (H.length*D) ∧ H.length*D ≤ H.length^2 :=
  ⟨stable_bound P cl m.positive m.1 hh hs bx dm,by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ (m.le_count cl hh)⟩

theorem monotone (P : Pitts (F α)) (cl : Stock.Closed S) (m : Maximum S D)
    (bx : ∀ a, box a ∈ S → Inc S a) (dm : ∀ a, dia a ∈ S → Dec S a) : Stable P S D :=
  monotone_bound P cl m.positive m.1 bx dm

theorem concrete_three [DecidableEq α] (cl : Stock.Closed S) (bx : Boxes S) (h : Three S b c p)
    (m : Maximum S D) : Stable (Uniform.pitts _) S (20+D) ∧ 20+D ≤ 23 :=
  three _ cl bx h m
end IK.Lifting
