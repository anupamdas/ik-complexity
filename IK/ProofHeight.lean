import IK.ProofVectors
/-! An induction on the number of uncredited heads gives the bound
of Theorem A.4 for any ordered grouping. -/
namespace IK.Lifting
open F IPC Types Round Classical
variable {α : Type} {K L : Frame} {x y : K.W} {S H : List (F α)}
  {A : Tuple K α} {P : Pitts (F α)} {s t l D : Nat} {d : F α → Nat}

theorem cmp_debt {B : Tuple L α} {z : L.W} (hh : Heads S H)
    (hs : ∀ a ∈ H, a ∈ S ∧ Modal a) (e : Stage P S s A x)
    (v : B.atF (lower S (credit A x)).val z) (u : B.atF (choiceF S).val z) :
    (debt H B z).length < (debt H A x).length ∨ Stage P S s B z := by
  apply Or.imp_right _ (Classical.em ((debt H B z).length < (debt H A x).length))
  intro g
  have j := lower_at.mp v
  have f := debt_mono (H:=H) (fun a m => j a (hs a m).1 (hs a m).2)
  have w := f.eq_of_length_le (Nat.le_of_not_gt g)
  apply same_stage e u
  intro a m b
  refine ⟨j a m b,fun t => byContradiction fun n => ?_⟩
  have r : a ∈ debt H A x := List.mem_filter.mpr ⟨hh a m b,decide_eq_true n⟩
  rw [← w] at r
  exact of_decide_eq_true (List.mem_filter.mp r).2 t

theorem credit_bound (lift : Lifts P S d l D (anyGuard α) (choiceF S)) (hd : 0 < D)
    (groups : ∀ a ∈ S, Modal a → 0 < d a ∧ d a ≤ D)
    (hh : Heads S H) (hs : ∀ a ∈ H, a ∈ S ∧ Modal a) (n : Nat)
    (w : (debt H A x).length ≤ n) (r : l+n*D ≤ s)
    (e : Stage P S s A x) : Stage P S (s+1) A x := by
  induction n generalizing K s with
  | zero => exact max_stage hh (by omega) _
  | succ n ih =>
    rw [Nat.succ_mul] at r
    obtain ⟨k,rfl⟩ : ∃ k, s = k+D := ⟨s-D,by omega⟩
    refine restore (inherited_lower (credit A x)) (lift.weaken _) hd groups (by omega) ?_
      e (lower_at.mpr (fun _ _ _ => id))
    intro L B z b v u
    rcases cmp_debt hh hs e v u with g | a
    · have h : ∀ j, Stage P S (k+j) B z := by
        intro j
        induction j with
        | zero => exact b
        | succ j m => exact ih (s:=k+j) (by omega) (by omega) m
      exact h D
    · exact a

theorem plateau (lift : Lifts P S d l D (anyGuard α) (choiceF S)) (hd : 0 < D)
    (groups : ∀ a ∈ S, Modal a → 0 < d a ∧ d a ≤ D)
    (hh : Heads S H) (hs : ∀ a ∈ H, a ∈ S ∧ Modal a) :
    Stable P S (l+H.length*D) :=
  global fun {_ _ _} e => credit_bound lift hd groups hh hs H.length (List.length_filter_le _ _)
    (Nat.le_refl _) e

end IK.Lifting
