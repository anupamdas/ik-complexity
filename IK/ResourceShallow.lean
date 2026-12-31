import IK.ResourceLimits
import IK.Shallow
/-! The depth-one upper bound for both transitive logics. This uses
the binary syntax including the index field of every copied letter. -/
namespace IK.Resource.Input
open Profiles Diagram

theorem loops_zero (a : Formula) (h : a.md = 0) : addLoops a = a := by
  induction a with
  | atom | bot => rfl
  | conj x y l r | disj x y l r | impl x y l r =>
    simp [F.md] at h
    simp [addLoops,l (by omega),r (by omega)]
  | box | dia => simp [F.md] at h

theorem loops_bits (a : Formula) (h : a.md ≤ 1) :
    (bits (addLoops a)).length ≤ 2*(bits a).length := by
  induction a with
  | bot | atom => simp [addLoops]; omega
  | conj x y l r | disj x y l r | impl x y l r =>
    simp only [F.md,Nat.max_le] at h
    have := l h.1; have := r h.2
    simp only [bits,addLoops,List.length_cons,List.length_append]; omega
  | box x _ | dia x _ =>
    have t : x.md = 0 := by simp only [F.md] at h; omega
    simp only [bits,addLoops,List.length_cons,List.length_append,loops_zero x t]; omega

def translate (L : Logic) (a : Formula) : Formula :=
  match L with
  | .k | .k4 => a
  | .s4 => addLoops a

theorem translated (L : Logic) (a : Formula) (h : a.md ≤ 1) :
    (Valid .k (translate L a) ↔ Valid L a) ∧ (translate L a).md ≤ 1 ∧
    (bits (translate L a)).length ≤ 2*(bits a).length := by
  cases L with
  | k => exact ⟨Iff.rfl,h,by change (bits a).length ≤ _; omega⟩
  | k4 => exact ⟨(shallow_k4 a h).symm,h,by change (bits a).length ≤ _; omega⟩
  | s4 => exact ⟨(shallow_s4 a h).symm,by rw [translate,loops_depth]; exact h,loops_bits a h⟩

def Shallow (L : Logic) (v : Bool) (s : List Bool) :=
  ∃ a : Formula, bits a = s ∧ a.md ≤ 1 ∧ (Valid L a ↔ v = true)

def one (L : Logic) (v : Bool) (s : List Bool) : Probe :=
  Probe.hold (pre s) (match canonical s with
    | none => Probe.atom false
    | some a => if a.md ≤ 1 then space v 1 (bits (translate L a)) else Probe.atom false)

theorem one_spec (L : Logic) (v : Bool) (s : List Bool) :
    (one L v s).ans = true ↔ Shallow L v s := by
  rw [one,Probe.ans_hold]
  constructor
  · intro g
    cases t : canonical s with
    | none => simp [t] at g
    | some a =>
      rw [t] at g
      have h : a.md ≤ 1 := by
        apply Classical.byContradiction; intro q
        simp [q] at g
      simp only [h,if_true,space_language] at g
      obtain ⟨b,e,_,k⟩ := g
      obtain rfl := unique.mp e
      exact ⟨a,(canonical_iff ..).mp t,h,(translated L a h).1.symm.trans k⟩
  · rintro ⟨a,rfl,h,e⟩
    simp only [(canonical_iff _ a).mpr rfl,h,if_true,space_language]
    have t := translated L a h
    exact ⟨_,rfl,t.2.1,t.1.trans e⟩

theorem one_bound : ∃ c : Nat, ∀ L v s,
    ((one L v s).ans = true ↔ Shallow L v s) ∧
    (one L v s).peak ≤ 2^((2*s.length+4)*c) := by
  obtain ⟨k,g⟩ := raw_space
  obtain ⟨r,p⟩ := poly_pair (Polynomial.base.power k) front_poly
  refine ⟨r+1,fun L v s => ⟨one_spec ..,?_⟩⟩
  let B := tower (2*s.length+3) 1
  have t : s.length+3 ≤ B := Nat.le_trans (by omega) (floor ..)
  have f := Nat.le_trans (pre_bound (s:=s) 0 (Nat.zero_le _)) (front_up t)
  have h : 2 ≤ B := by omega
  have u := p B B B h (Nat.le_refl _) h (Nat.le_refl _)
  have bound : 1 ≤ B^k := Nat.pow_pos (by omega : 0 < B)
  apply Nat.le_trans _ (absorb (2*s.length+3) r 0)
  apply Nat.le_trans _ u
  unfold one
  apply Nat.add_le_add _ f
  cases e : canonical s with
  | none => exact bound
  | some a =>
    simp only
    split
    · next q =>
      have b := (translated L a q).2.2
      rw [(canonical_iff ..).mp e] at b
      exact Nat.le_trans (g _ _ _) (Nat.pow_le_pow_left (tower_mono (Nat.add_le_add_right b 3) 1) k)
    · exact bound
end IK.Resource.Input
