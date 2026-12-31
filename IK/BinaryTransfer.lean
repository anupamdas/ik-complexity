import IK.BinaryWidth
namespace IK.Classification
open Resource Resource.Stack Resource.Schema
def full (L : Logic) (v : Bool) (s : Word) :=
  ∃ a : F Nat, Input.bits a = s ∧ (Valid L a ↔ v = true)

theorem missing (L v) : ¬full L v [] := by
  rintro ⟨a,h,_⟩; cases a <;> contradiction
theorem missing_target (L v d) : ¬Writer.Target L v d [] := by
  rintro ⟨a,h,_,_⟩; cases a <;> contradiction

def restrict (d : Nat) (s : Word) := match Input.canonical s with
  | none => []
  | some a => if a.md ≤ d then s else []

theorem restriction (L v d s) :
    full L v (restrict d s) ↔ Writer.Target L v d s := by
  cases t : Input.canonical s with
  | none =>
    rw [restrict,t]; refine iff_of_false (missing _ _) ?_
    rintro ⟨a,h,_,_⟩
    rw [(Input.canonical_iff ..).mpr h] at t; contradiction
  | some a =>
    obtain rfl := (Input.canonical_iff ..).mp t
    by_cases h : a.md ≤ d
    · simp only [restrict,t,if_pos h,if_true,full,Writer.Target,Input.unique,exists_eq_left,h,true_and]
    · simp only [restrict,t,if_neg h]
      refine iff_of_false (missing _ _) ?_
      rintro ⟨z,g,b,_⟩; obtain rfl := Input.unique.mp g; contradiction

def abbreviate (s : Word) := match Input.canonical s with
  | none => []
  | some a => Writer.print (Shared.reduce a)

theorem abbreviate_spec {L} (l : L ≠ .k) (v) {d} (h : 2 ≤ d) (s) :
    Writer.Target L v d (abbreviate s) ↔ full L v s := by
  cases t : Input.canonical s with
  | none =>
    simp only [abbreviate,t]
    refine iff_of_false (missing_target _ _ _) ?_
    rintro ⟨a,g,_⟩
    rw [(Input.canonical_iff ..).mpr g] at t; contradiction
  | some a =>
    obtain rfl := (Input.canonical_iff ..).mp t
    simp only [abbreviate,t,full,Input.unique,exists_eq_left]
    rw [Writer.printed _ _ _ _ (Nat.le_trans (Shared.depth a) h),← (Shared.global l a).1]

theorem interreducible {L} (l : L ≠ .k) (v) {d} (h : 2 ≤ d) :
    Sized 0 (full L v) (Writer.Target L v d) ∧ Sized 0 (Writer.Target L v d) (full L v) := by
  have b := Writer.budget_poly (((Polynomial.const 24).mul Polynomial.base).add
    (Polynomial.const 10)) (Polynomial.const 1)
  refine ⟨⟨abbreviate,_,Bound.poly b 0,fun w => ⟨abbreviate_spec l v h w,?_⟩⟩,
    ⟨restrict d,_,Bound.base 0,fun w => ⟨restriction _ _ _ _,?_⟩⟩⟩
  · cases t : Input.canonical w with
    | none => simp [abbreviate,t]
    | some a =>
      obtain rfl := (Input.canonical_iff ..).mp t
      have g := Nat.le_trans (Shared.length a) (Nat.add_le_add_right
        (Nat.mul_le_mul_left 24 (Input.small_input a)) _)
      have e := Writer.fee_bound g (Nat.le_refl 1)
      simp only [abbreviate,t]; exact Nat.le_trans e.1 e.2
  · unfold restrict; split
    · exact Nat.zero_le _
    · split; exact Nat.le_refl _; exact Nat.zero_le _

theorem transitive_targets {L : Resource.Binary} (v : Bool) (a : TowerTime L) :
    ∃ i, ∀ J, J ≠ .k → Sized i L (full J v) ∧ ∀ d, 2 ≤ d → Sized i L (Writer.Target J v d) := by
  obtain ⟨i,_,h⟩ := Rank.Board.arbitrary v a
  refine ⟨i,fun J j => ?_⟩
  obtain ⟨f,B,z,g⟩ := h J j
  refine ⟨⟨restrict 2 ∘ f,B,z,fun w => ⟨(restriction ..).trans (g w).1,?_⟩⟩,
    fun d _ => ⟨restrict 2 ∘ f,B,z,fun w => ⟨?_,?_⟩⟩⟩
  · apply Nat.le_trans _ (g w).2
    simp only [Function.comp_apply,restrict]; split; exact Nat.zero_le _; split; exact Nat.le_refl _; exact Nat.zero_le _
  · rw [Function.comp_apply,← (g w).1,← restriction J v 2]
    generalize f w = s
    cases t : Input.canonical s with
    | none => simp [restrict,t,missing_target,missing]
    | some a =>
      obtain rfl := (Input.canonical_iff ..).mp t
      by_cases e : a.md ≤ 2
      · simp [restrict,t,e,full,Writer.Target,Input.unique,show a.md ≤ d by omega]
      · simp [restrict,t,e,missing_target,missing]
  · apply Nat.le_trans _ (g w).2
    simp only [Function.comp_apply,restrict]; split; exact Nat.zero_le _; split; exact Nat.le_refl _; exact Nat.zero_le _
end IK.Classification
