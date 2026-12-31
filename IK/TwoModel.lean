import IK.AllWords
namespace IK.Double
open Tile F Select IPC Carry
variable {m : Nat}

theorem realizes (h : 0 < m) : (combined m).sat (requireAll m) (basepoint m) := by
  refine ⟨transfer m,?_,?_,?_⟩
  · rintro (x|x) e g
    · change x ≠ origin m
      rintro rfl
      have u : (combined m).sat (L .start) (opened m) :=
        g (basepoint m) ((combined m).refl _) (opened m) ⟨rfl,rfl⟩
      exact u.elim (fun f => f rfl) (fun f => f rfl)
    · exact False.elim e
  · intro x l b y e z r
    have q := (combined m).persist (H .start) e b
    have t := (combined m).trans l e
    rcases y with (y|y) <;> rcases z with (z|z) <;>
      first | exact False.elim t | exact False.elim r | skip
    obtain ⟨rfl,_⟩ := r
    exact q
  · intro x l y r
    have e := crossed l r
    exact ⟨(combined m).persist _ e (started h),(combined m).persist _ e (all_rules h)⟩

theorem refutation (h : 0 < m) : ¬ (combined m).sat (claim m) (basepoint m) :=
  fun p => p _ ((combined m).refl _) (realizes h) rfl

theorem nonvalid (h : 0 < m) : ¬ Valid .k (claim m) :=
  fun p => refutation h (p _ trivial _)
end IK.Double
