import IK.Routes
/-! A recursive certificate of a pointwise retraction (Lemma 3.3).
Children are indexed by their subtrees. For a retained child we recurse
on its chosen original. At a deleted child an arbitrary dominating map
suffices. The two maps on children are inverse on the retained side. -/
namespace IK.Diagram
open Profiles Classical
variable {α : Type} {p q a b : Code α} {i : Nat} {s : List (Code α)}

def Retract : Nat → Code α → Code α → Prop
 | 0,p,q => lab p = lab q
 | i+1,p,q => lab p = lab q ∧
   ∃ (embed project : Code α → Code α),
     (∀ c ∈ kids q, embed c ∈ kids p ∧ project (embed c) = c ∧ Retract i (embed c) c) ∧
     (∀ d ∈ kids p, project d ∈ kids q ∧ Dom i d (project d))

theorem same_sibling (h : s.Pairwise (fun a b => ¬Same i a b)) (m : a ∈ s)
    (n : b ∈ s) (e : Same i a b) : a = b := by
  induction s with
  | nil => contradiction
  | cons c t ih =>
    obtain ⟨f,g⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp m with rfl|u <;> rcases List.mem_cons.mp n with rfl|v
    · rfl
    · exact False.elim (f _ v e)
    · exact False.elim (f _ u e.symm)
    · exact ih g u v

theorem retract {flag} (f : Fold i p q) (shape : Shape i flag q) : Retract i p q := by
  induction i generalizing p q flag with
  | zero => exact f.label
  | succ i ih =>
    have child (c) (m : c ∈ kids q) : Shape i true c := by
      cases shape with
      | plain _ _ _ all => exact mark (all c m)
      | marked _ h _ all _ =>
        rcases List.mem_cons.mp m with rfl|e
        · exact h
        · exact mark (all c e)
    have pick : ∀ c, ∃ d, c ∈ kids q → d ∈ kids p ∧ Fold i d c := by
      intro c
      by_cases m : c ∈ kids q
      · obtain ⟨d,h⟩ := f.2.2 c m
        exact ⟨d,fun _ => h⟩
      · exact ⟨c,fun h => False.elim (m h)⟩
    obtain ⟨embed,em⟩ := Classical.skolem.mp pick
    have unique (c d) (m : c ∈ kids q) (n : d ∈ kids q) (h : embed c = embed d) :
        c = d := by
      have g := (em c m).2
      have k := (em d n).2
      rw [h] at g
      exact same_sibling (sibling_classes shape) m n
        ⟨dom_trans g.rev k.up,dom_trans k.rev g.up⟩
    have project : ∀ d, ∃ c, (d ∈ kids p → c ∈ kids q ∧ Dom i d c) ∧
        ∀ x ∈ kids q, embed x = d → c = x := by
      intro d
      by_cases t : ∃ c ∈ kids q, embed c = d
      · obtain ⟨c,m,rfl⟩ := t
        exact ⟨c,fun _ => ⟨m,(em c m).2.up⟩,fun x n e => unique c x m n e.symm⟩
      · have g (c) : ∀ x ∈ kids q, embed x = d → c = x :=
          fun x n e => False.elim (t ⟨x,n,e⟩)
        by_cases k : d ∈ kids p
        · obtain ⟨c,u⟩ := f.up.2 d k
          exact ⟨c,fun _ => u,g c⟩
        · exact ⟨d,fun h => False.elim (k h),g d⟩
    obtain ⟨proj,pr⟩ := Classical.skolem.mp project
    exact ⟨f.label,embed,proj,fun c m =>
      ⟨(em c m).1,(pr _).2 c m rfl,ih (em c m).2 (child c m)⟩,fun d => (pr d).1⟩
end IK.Diagram
