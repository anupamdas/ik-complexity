import IK.Main

/-! Local antichains above every refuting point in Theorem 1.2.
The location information in Rank.harvest survives binary atom numbering.
-/

namespace AuditWidth
open IK IK.Rank IK.Profiles IK.Resource

/-- All members of the antichain must lie above the point of refutation. -/
def ConeWide {α : Type} (a : F α) (n : Nat) : Prop :=
  ∀ M : Model α, ∀ x, ¬M.sat a x →
    ∃ ys : List M.W, ys.length = n ∧ ys.Pairwise (Play.Inc M) ∧
      ∀ y ∈ ys, M.le x y

theorem ConeWide.wide {α : Type} {a : F α} {n : Nat} (h : ConeWide a n) :
    Frontier.Wide a n := by
  intro M x f
  obtain ⟨ys,e,w,_⟩ := h M x f
  exact ⟨ys,e,w⟩

/-- Strengthens Main.sharp_binary while retaining its size and encoding estimates. -/
theorem sharp_binary_cone (d : Nat) (h : 0 < d) :
    ∃ c : Nat, ∀ m, 0 < m → ∃ a : F Nat,
      a.md = d ∧ a.len ≤ c*m ∧ (Input.bits a).length ≤ (2*c+2*m.log2+6)*(c*m) ∧
      ¬Valid .k a ∧ Frontier.Has a (tower ((Shared.stock a).length+3) (d+1)) ∧
      ConeWide a (tower m (d+1)) := by
  cases d with
  | zero => contradiction
  | succ k =>
    refine ⟨Rank.coeff k, fun m hm => ?_⟩
    let a := Rank.query m k
    have dep : (Writer.number a).md = k+1 :=
      (Writer.depth a).trans (Rank.syntax_bound m k).1
    have len : a.len ≤ Rank.coeff k*m := by
      have u : a.len ≤ Rank.bound m k+2 := (Rank.syntax_bound m k).2
      have v := Rank.linear hm k
      omega
    have bad : ¬ Valid .k (Writer.number a) :=
      mt (Writer.valid .k a).mp (Rank.nonvalid hm k)
    refine ⟨Writer.number a,dep,by simpa only [Writer.number,Select.re_len] using len,
      Board.bits a len,bad,?_,?_⟩
    · have cover := Shared.models _ bad
      rw [dep] at cover
      exact cover
    · intro M x f
      let j := fun z => Writer.find z (Writer.names a)
      have g : ¬ (IPC.view M j).sat a x := mt (IPC.rename_sat M j a x).mpr f
      exact Rank.harvest (B := IPC.view M j) hm k g

/-- The gap between global and local width is real. Two modal successors
satisfying p and its negation can lie outside the refuting point's cone. -/
def splitFormula : F Nat :=
  .impl (.conj (.dia (.atom 0)) (.dia (.impl (.atom 0) .bot))) .bot

private def discrete : Model Nat where
  W := Bool
  le := Eq
  R := fun _ _ => True
  V := fun _ x => x = true
  refl := fun _ => rfl
  trans := fun a b => a.trans b
  forth := fun {_ y _} _ _ => ⟨y,trivial,rfl⟩
  back := fun {x _ _} _ _ => ⟨x,trivial,rfl⟩
  mono := by intros _ _ _ e v; exact e.symm.trans v

theorem wide_without_cone : Frontier.Wide splitFormula 2 ∧ ¬ ConeWide splitFormula 2 := by
  constructor
  · intro M x h
    obtain ⟨_,_,⟨⟨y,_,p⟩,⟨z,_,q⟩⟩,_⟩ := fail_imp h
    have inc : Play.Inc M y z :=
      ⟨fun e => q z (M.refl z) (M.mono e p), fun e => q y e p⟩
    exact ⟨[y,z],rfl,by simp [inc]⟩
  · intro h
    have bad : ¬ discrete.sat splitFormula false := by
      intro g
      apply g false rfl
      refine ⟨⟨true,trivial,rfl⟩,⟨false,trivial,?_⟩⟩
      intro y e v
      exact Bool.false_ne_true (Eq.trans e v)
    obtain ⟨ys,len,w,loc⟩ := h discrete false bad
    rcases ys with _ | ⟨y,_ | ⟨z,t⟩⟩
    · simp at len
    · simp at len
    have eq : y = z := Eq.trans (Eq.symm (loc y (by simp))) (loc z (by simp))
    exact ((List.pairwise_cons.mp w).1 z (by simp)).1 eq

end AuditWidth
