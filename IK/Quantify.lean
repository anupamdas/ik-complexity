import IK.Predicates
namespace IK.Resource.Stack.Code
open Classical
noncomputable section
def advance (P : Word → Nat → Prop) (s z : Word) : Word :=
  pair (true::left z) (flag (right z ≠ [] ∨ P s (left z).length))

theorem advance_cost {P : Word → Nat → Prop}
    (b : PD (fun s => P (left s) (right s).length)) :
    BinaryPoly (advance P) := by
  have a : Poly id := Realizes.identity
  have q : PD (fun s => P (left s) (left (right s)).length) :=
    (Realizes.compose (a.fst.pairOf a.snd.fst) b).congr (by intro w; simp)
  have f := (PD.eq a.snd.snd (Realizes.const [])).not.or q
  exact (a.snd.fst.cons true).pairOf f

theorem iter_last (f : Word → Word) (w : Word) (n) :
    iter f w (n+1) = f (iter f w n) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => exact ih (f w)

theorem running (P : Word → Nat → Prop) (s : Word) (n) :
    iter (advance P s) (pair [] []) n = pair (ones n) (flag (∃ i, i < n ∧ P s i)) := by
  induction n with
  | zero => simp [iter,ones,flag]
  | succ n ih =>
    rw [iter_last,ih,advance,left_pair,right_pair,length_ones]
    have a : true::ones n = ones (n+1) := (List.replicate_succ ..).symm
    rw [a]; apply congrArg; apply flag_congr
    simp only [ne_eq,flag_nil,not_not]
    constructor
    · rintro (⟨i,u,v⟩|v)
      · exact ⟨i,by omega,v⟩
      · exact ⟨n,by omega,v⟩
    · rintro ⟨i,u,v⟩
      by_cases q : i = n
      · exact .inr (q ▸ v)
      · exact .inl ⟨i,by omega,v⟩

theorem quantify {d} {f : Word → Word} {P : Word → Nat → Prop}
    (a : Realizes d f) (b : PD (fun s => P (left s) (right s).length)) :
    Realizes d (fun w => flag (∃ i, i < (f w).length ∧ P w i)) := by
  obtain ⟨T,h,t⟩ := a
  have r := Realizes.paramIterate (Realizes.const (pair [] [])) (show Realizes d f from ⟨T,h,t⟩)
    (advance_cost b) (((Bound.const d 2).mul h).add (Bound.const d 2)) (by
      intro w n j l u
      rw [running,pair_length,length_ones]
      have := t.output l
      have := flag_length (∃ i, i < j ∧ P w i)
      omega)
  exact r.snd.congr (by intro w; rw [running,right_pair])

theorem PD.ex {f : Word → Nat} {P : Word → Nat → Prop}
    (a : PN f) (b : PD (fun s => P (left s) (right s).length)) :
    PD (fun w => ∃ i, i < f w ∧ P w i) :=
  Realizes.congr (quantify a b) (by intro w; rw [length_ones])

theorem PD.all {f : Word → Nat} {P : Word → Nat → Prop}
    (a : PN f) (b : PD (fun s => P (left s) (right s).length)) :
    PD (fun w => ∀ i, i < f w → P w i) :=
  (PD.ex (P:=fun w i => ¬P w i) a b.not).not.congr (by intro w; simp)
end
end IK.Resource.Stack.Code
