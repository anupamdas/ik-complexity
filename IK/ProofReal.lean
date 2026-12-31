import IK.ProofAmalgam
import IK.Decision
/-! Every label of a genuine joint model passes the finite test.
The decreasing measure is the number of unforced occurrences. -/
namespace IK.Uniform
open F IPC Profiles Probe Search
variable {α : Type}

def Closed (s : Lab α) := ∀ a ∈ s, a.subs ⊆ s
theorem sub_closed (a : Form α) : Closed a.subs := fun _ h => subs_nested h

noncomputable def label (s : Lab α) (N : Model (α ⊕ α)) (x : N.W) :=
  record s (fun a => N.sat a x)
variable {s : Lab α} {N : Model (α ⊕ α)} {x y : N.W} {n : Nat}
theorem at_label {a : Form α} (e : a ∈ s) :
    a ∈ label s N x ↔ N.sat a x :=
  in_record s (fun b => N.sat b x) a e

theorem included (s : Lab α) (l : N.le x y) :
    (label s N x).Sublist (label s N y) := by
  classical
  induction s with
  | nil => exact .slnil
  | cons a t ih =>
    simp only [label,record,List.filter_cons,decide_eq_true_eq] at *
    split
    · next h => rw [if_pos (N.persist _ l h)]; exact .cons₂ _ ih
    · split
      · exact .cons _ ih
      · exact ih

variable [DecidableEq α]
theorem actual_local (h : Closed s)
    (ih : ∀ y, N.le x y → label s N x ≠ label s N y → Good s (X N) y n (label s N y)) :
    Probe.sat (here s (label s N x) (test s n)) (X N) x := by
  apply (Probe.all ..).mpr
  intro a t
  cases a with
  | atom p =>
    cases p with
    | inl p => exact (atom_test _).mpr (at_label t).symm
    | inr => exact hit
  | bot => exact condition.mpr (fun k => (at_label t).mp k)
  | box | dia => exact hit
  | conj a b | disj a b | impl a b =>
    have u : a ∈ s := h _ t (by simp [subs,mem_subs])
    have v : b ∈ s := h _ t (by simp [subs,mem_subs])
    first
    | rw [localTest,condition,at_label t,at_label u,at_label v]; exact Iff.rfl
    | by_cases p : impl a b ∈ label s N x
      · exact (pos_test p).mpr (fun g => (at_label v).mpr
          ((at_label t).mp p x (N.refl _) ((at_label u).mp g)))
      · apply (neg_test p).mpr
        have z : ¬ N.sat (impl a b) x := mt (at_label t).mpr p
        obtain ⟨y,e,w,k⟩ := fail_imp z
        have ya : a ∈ label s N y := (at_label u).mpr w
        have yb : b ∉ label s N y := mt (at_label v).mp k
        by_cases f : label s N x = label s N y
        · rw [f]; exact .inl ⟨ya,yb⟩
        · exact .inr ⟨y,e,_,record_mem _ _,⟨(included s e).subset,ya,yb⟩,ih y e f⟩

theorem real (h : Closed s) (b : s.length < n + (label s N x).length) :
    Good s (X N) x n (label s N x) := by
  induction n generalizing x with
  | zero =>
    have e : (label s N x).length ≤ s.length := List.length_filter_le _ _
    omega
  | succ n ih =>
    have step {u v : N.W} (l : N.le x u) (e : N.le u v)
        (r : label s N u ≠ label s N v) : Good s (X N) v n (label s N v) := by
      have l1 := (included s l).length_le
      have l2 : (label s N u).length < (label s N v).length :=
        Nat.lt_of_not_ge (fun g => r ((included s e).eq_of_length_le g))
      exact ih (by omega)
    apply good_succ.mpr
    refine ⟨actual_local h (fun _ => step (N.refl x)),?_⟩
    intro y e
    by_cases f : label s N x = label s N y
    · rw [f]
      exact .inl (actual_local h (fun _ => step e))
    · exact .inr ⟨_,record_mem _ _,(included s e).subset,step (N.refl x) e f⟩

theorem checked (h : Closed s) (N : Model (α ⊕ α)) (x : N.W) :
    Good s (X N) x (s.length+1) (label s N x) :=
  real h (by omega)
end IK.Uniform
