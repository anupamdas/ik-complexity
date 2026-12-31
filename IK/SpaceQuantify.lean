import IK.SpaceLoop
import IK.DictFind
/-!
Second-order bounded quantifiers with arbitrary nesting. Incrementing
a little-endian binary counter directly avoids a unary representation
of the number of assignments. The caller's argument is retained.
-/
namespace IK.Resource.Stack.Code
open Classical
noncomputable section

theorem Index.fits (i n : Nat) : (Index.word i).length ≤ n ↔ i < 2^n := by
  induction n generalizing i with
  | zero =>
    rw [Index.word.eq_1 i]; split
    · subst i; decide
    · simp; omega
  | succ n ih =>
    rw [Index.word.eq_1 i,Nat.pow_succ]
    split
    · subst i
      have := Nat.two_pow_pos n
      simp only [List.length_nil]; omega
    · rw [List.length_cons,Nat.succ_le_succ_iff,ih]; omega

theorem Index.top {i n : Nat} (h : i ≤ 2^n) : (Index.word i).length ≤ n+1 := by
  rw [Index.fits,Nat.pow_succ]
  have := Nat.two_pow_pos n
  omega

theorem PN.size {f : Word → Nat} (h : PN f) :
    ∃ B, Bound 0 B ∧ ∀ w n, w.length ≤ n → f w ≤ B n := by
  obtain ⟨B,h,p⟩ := h
  exact ⟨B,h,fun w n t => by simpa only [length_ones] using p.output t⟩

namespace ProbeWord
variable {f : Word → Nat} {P : Word → Word → Prop}

def fill (x : Word) (n) := (x ++ List.replicate n false).take n

theorem fill_cost {g : Word → Word} (h : Poly g) (p : PN f) :
    Poly (fun w => fill (g w) (f w)) := by
  apply PN.take _ p
  apply h.append
  exact (Realizes.map p (fun _ => false)).congr (by intro w; rw [List.map_const',length_ones])

def step (f : Word → Nat) (P : Word → Word → Prop) (s : Word) :=
  if (right s).length ≤ f (left s) then
    if P (left s) (fill (right s) (f (left s))) then [false,true] else
    true :: pair (left s) (Index.step (right s))
  else [false]

theorem cost (a : PN f) (b : SD (fun s => P (left s) (right s))) : SP (step f P) := by
  have t : Poly id := Realizes.identity
  have q : PN (fun s => f (left s)) := t.fst.compose a
  have u := b.pre (t.fst.pairOf (fill_cost t.snd q)).space
  simp only [id,left_pair,right_pair] at u
  apply (((PN.length t.snd).le q).space.branch (u.branch (.const [false,true])
    ((t.fst.pairOf (t.snd.compose Index.cost)).cons true).space) (.const [false])).congr
  intro w; simp [step]

def tail (f : Word → Nat) (P : Word → Word → Prop) (w : Word) (j : Nat) :=
  ∃ i, j ≤ i ∧ i < 2^(f w) ∧ P w (candidate i (f w))

theorem trial (w : Word) {B} (u : 2*w.length + f w + 2 ≤ B) (j)
    (e : j ≤ 2^(f w)) :
    Path (step f P) B (true::pair w (Index.word j)) (false::flag (tail f P w j)) := by
  have v : (pair w (Index.word j)).length ≤ B := by
    rw [pair_length]; have := Index.top e; omega
  refine .more v ?_
  simp only [step,left_pair,right_pair,Index.fits]
  by_cases a : j < 2^(f w)
  · rw [if_pos a]
    by_cases b : P w (candidate j (f w))
    · have h : tail f P w j := ⟨j,Nat.le_refl _,a,b⟩
      rw [if_pos (show P w (fill (Index.word j) (f w)) from b),flag,if_pos h]
      exact .refl _
    · have h : tail f P w j ↔ tail f P w (j+1) := by
        constructor
        · rintro ⟨i,l,r,d⟩
          have : j ≠ i := by rintro rfl; contradiction
          exact ⟨i,by omega,r,d⟩
        · rintro ⟨i,l,r,d⟩; exact ⟨i,by omega,r,d⟩
      rw [if_neg (show ¬ P w (fill (Index.word j) (f w)) from b),Index.increment,flag_congr h]
      exact trial w u (j+1) a
  · have h : ¬ tail f P w j := by rintro ⟨i,l,r,_⟩; omega
    rw [if_neg a,flag,if_neg h]; exact .refl _
termination_by 2^(f w) - j
decreasing_by omega

theorem full (w) : tail f P w 0 ↔ ∃ s : Word, s.length = f w ∧ P w s := by
  constructor
  · rintro ⟨j,_,_,v⟩; exact ⟨_,candidate_size _ _,v⟩
  · rintro ⟨s,r,u⟩
    obtain ⟨i,h,k⟩ := exhaust s
    rw [r] at h k
    exact ⟨i,Nat.zero_le _,h,by rw [k]; exact u⟩
end ProbeWord

open ProbeWord
theorem SD.exWord {f : Word → Nat} {P : Word → Word → Prop}
    (a : PN f) (b : SD (fun s => P (left s) (right s))) :
    SD (fun w => ∃ s : Word, s.length = f w ∧ P w s) := by
  obtain ⟨T,e,p⟩ := a.size
  have h := ((((Bound.const 0 2).mul (Bound.base 0)).add e).add (Bound.const 0 2))
  refine InSpace.loop ((Realizes.identity.pairOf (Realizes.const (Index.word 0))).cons true).space
    (cost a b) h ?_
  intro w n l
  have := p w n l
  simp only [← full (P:=P) (f:=f)]
  exact ⟨trial w (by omega) 0 (Nat.zero_le _),Nat.le_trans (flag_length _) (by omega)⟩

theorem SD.allWord {f : Word → Nat} {P : Word → Word → Prop}
    (a : PN f) (b : SD (fun s => P (left s) (right s))) :
    SD (fun w => ∀ s : Word, s.length = f w → P w s) :=
  (SD.exWord (P:=fun w s => ¬P w s) a b.not).not.congr (by intro w; simp)
end
end IK.Resource.Stack.Code
