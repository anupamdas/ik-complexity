import IK.ExactChecker
import IK.ExactUpper
/-! Exact round count for the concrete IPC iteration of Appendix C. -/
namespace IK.Exact
open F Select Round
variable {n r : Nat}
namespace Witness
open World
theorem obligations (hn : 0 < n) :
    Budget.Obligations (plan n) (psi n).subs where
  boxes := by
    intro x y a e s u
    have d : a = G n ∨ ∃ f, a = bit f := psi_scope n (box a) s
    rcases d with rfl|⟨f,rfl⟩
    · exact ⟨runs hn y,.inl rfl⟩
    · rcases u with h|⟨g,b,z|w⟩
      · change bit f = G n at h; simp [G,program,P.emit,bit] at h
      · have : f = g := by simpa [bit] using b
        subst g
        have v := flag_pass e z
        exact ⟨v,.inr ⟨f,rfl,.inl v⟩⟩
      · exact (no_end e w).elim
  diamonds := by
    intro x y a e s u
    obtain ⟨d,rfl⟩ := (show ∃ d, a = arg n d from psi_scope n (dia a) s)
    exact diamonds hn e u
  missing := by
    intro x a p s u
    have d : a = G n ∨ ∃ f, a = bit f := psi_scope n (box a) s
    rcases d with rfl|⟨f,rfl⟩
    · exact (u (.inl rfl)).elim
    · obtain ⟨y,e,h⟩ := absent hn p (f:=f) (fun v => u (.inr ⟨f,rfl,.inl v⟩))
        (fun v => u (.inr ⟨f,rfl,.inr v⟩))
      exact ⟨x,y,.refl _,keep e p,h⟩
  present := by
    intro x a p s u
    obtain ⟨d,rfl⟩ := (show ∃ d, a = arg n d from psi_scope n (dia a) s)
    exact present p u

def root (n : Nat) : World n := mac 0 ⟨0,0,0⟩
theorem fails (hn : 0 < n) : ¬ (model n).sat (sharp (psi n)) (root n) := by
  intro t
  have v := t _ (Le.refl _) ⟨trivial,runs hn _,Or.inl rfl⟩
  change (0 : Fin 3) = 2 ∨ 0 < (0 : Nat) at v
  omega
end Witness

theorem lower (hn : 0 < n) (h : r < rounds n) :
    ¬ Succeeds true (psi n).subs (psi n) r := by
  have p : (Witness.plan n).pay (Witness.root n) r := by
    change r ≤ rounds n - 1 - 0; omega
  exact Budget.delay (Witness.obligations hn) p (Witness.fails hn)

theorem exact_rounds (hn : 0 < n) (r) :
    IPC.Ent (Established.stage true (psi n).subs r) (sharp (psi n)) ↔
      2^(2^n)+n-1 ≤ r := by
  have l := Nat.two_pow_pos (2^n)
  rw [show 2^(2^n)+n-1 = rounds n by unfold rounds last; omega]
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun e => lower hn e
      ((Established.unrolling _ _ _ (md_sharp _) _).mp h))
  · exact upper_stage hn

theorem valid (hn : 0 < n) : Valid .k4 (psi n) :=
  (Established.eventual _).mpr ⟨rounds n,upper_stage hn (Nat.le_refl _)⟩
end IK.Exact
