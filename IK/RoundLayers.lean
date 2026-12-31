import IK.ProofResults
/-! The bounded countermodel in Theorem 10.1. Truncation here
removes whole upper layers. Every remaining future and modal
successor stays in the restriction. -/
namespace IK.IPC
open F Round
variable {α : Type} {P : Pitts (F α)} {b : Bool} {S : List (F α)} {r : Nat}

def layers (P : Pitts (F α)) (b : Bool) (S : List (F α)) (r : Nat) : Model (F α) where
  W := {x : World P b S // x.level ≤ r}
  le x y := Le x.val y.val
  R x y := R x.val y.val
  V p x := x.val.t (atom p)
  refl x := ⟨rfl,ext_self x.val.t⟩
  trans h k := ⟨h.1.trans k.1,ext_trans h.2 k.2⟩
  mono l := l.2 _
  forth := by
    intro x y u e l
    obtain ⟨v,j,g⟩ := liftF e l
    exact ⟨⟨v,g.1 ▸ y.property⟩,j,g⟩
  back := by
    intro x y v e l
    obtain ⟨u,j,g⟩ := liftB e l
    exact ⟨⟨u,g.1 ▸ x.property⟩,j,g⟩

theorem layer_truth (a : F (F α)) (x : {x : World P b S // x.level ≤ r}) :
    (layers P b S r).sat a x ↔ (canonical P b S).sat a x.val := by
  induction a generalizing x with
  | atom | bot => exact Iff.rfl
  | conj _ _ i j => exact and_congr (i _) (j _)
  | disj _ _ i j => exact or_congr (i _) (j _)
  | impl _ _ i j =>
    constructor
    · intro h y l g
      let z : {x : World P b S // x.level ≤ r} := ⟨y,l.1 ▸ x.property⟩
      exact (j z).mp (h z l ((i z).mpr g))
    · intro h y l g
      exact (j y).mpr (h y.val l ((i y).mp g))
  | box _ i =>
    constructor
    · intro h y l z e
      have u : y.level ≤ r := l.1 ▸ x.property
      have v : z.level ≤ r := Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_of_eq e.1.symm) u)
      exact (i ⟨z,v⟩).mp (h ⟨y,u⟩ l ⟨z,v⟩ e)
    · intro h y l z e
      exact (i z).mpr (h y.val l z.val e)
  | dia _ i =>
    constructor
    · rintro ⟨y,e,g⟩
      exact ⟨y.val,e,(i y).mp g⟩
    · rintro ⟨y,e,g⟩
      have v : y.level ≤ r := Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_of_eq e.1.symm) x.property)
      exact ⟨⟨y,v⟩,e,(i ⟨y,v⟩).mpr g⟩

theorem failure_layers [DecidableEq α] (b : Bool) (S : List (F α)) (a : F (F α))
    (p : a.md = 0) (r) (h : ¬Ent (Established.stage b S r) a) :
    ∃ (M : Model (F α)) (l : M.W → Nat) (w : M.W), l w = r ∧ ¬M.sat a w ∧
      M.sat (theta (delta b S) r) w ∧ (∀ x, l x ≤ r) ∧
      (∀ x y, M.le x y → l x = l y) ∧ (∀ x y, M.R x y → l x = l y + 1) ∧
      ∀ x, 0 < l x → M.sat (delta b S) x := by
  let Q := Uniform.pitts (F α)
  apply Classical.byContradiction
  intro z
  apply h
  intro M w t
  apply Classical.byContradiction
  intro f
  let x : World Q b S := ⟨r,tp M w,⟨M,w,rfl⟩,E_md Q b S r,t⟩
  refine z ⟨layers Q b S r, fun y => y.val.level, ⟨x,Nat.le_refl _⟩,rfl,
    fun j => f ((canon_truth _ p x).mp ((layer_truth _ _).mp j)).2,
    (layer_truth _ _).mpr (canon_theta x r rfl), fun y => y.property,
    fun _ _ g => g.1,fun _ _ g => g.1,?_⟩
  intro y u
  obtain ⟨k,d⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt u)
  exact (layer_truth _ _).mpr (canon_delta y.val d)
end IK.IPC
