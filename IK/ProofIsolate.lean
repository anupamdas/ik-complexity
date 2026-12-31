import IK.ProofSpine
/-! Isolation of the six points on each row. The three pairs and
the triple on the finite cap provide the initial four controls. -/
namespace IK.Few.Circuit
open F IPC Types Round Lifting Code Node
variable {m s : Bool} {x y z : Node} {k j w : Nat} {i : Six}

theorem cap_correct (m : Bool) (a : Code s) (x : Cap) :
    holds (seed m) (a.emit (baseVar m)) (cap x) ↔ capEval m a x = true := by
  induction a generalizing x with
  | @var s i => cases m <;> cases s <;> first | exact Iff.rfl | exact iff_of_false id Bool.false_ne_true
  | ff => exact iff_of_false id Bool.false_ne_true
  | both _ _ i j =>
    rw [capEval,Bool.and_eq_true]
    exact and_congr (i _) (j _)
  | either _ _ i j =>
    rw [capEval,Bool.or_eq_true]
    exact or_congr (i _) (j _)
  | arr a b i j =>
    rw [capEval,List.all_eq_true]
    constructor
    · intro h y _
      rw [Bool.or_eq_true,Bool.or_eq_true]
      by_cases t : aboveCap m x y = true
      · by_cases u : capEval m a y = true
        · exact .inr ((j _).mp (h (cap y) t ((i _).mpr u)))
        · exact .inl (.inr (by simp [Bool.eq_false_iff.mpr u]))
      · exact .inl (.inl (by simp [Bool.eq_false_iff.mpr t]))
    · intro h y l u
      obtain ⟨z,rfl,g⟩ := pin_future (m:=m) (y:=y) (i:=x) l
      have q := h z ((by decide : ∀ i : Fin 12, i ∈ List.finRange 12) z)
      simp [g,(i z).mp u] at q
      exact (j z).mpr q

abbrev Good (m : Bool) (k : Nat) (s : Bool) (i : Nat) (x : Node) :=
  holds (seed m) (expand m k s i) x

theorem Good.more {a : Nat} (h : Good m k s a x) (l : le m x y) : Good m k s a y :=
  (seed m).model.persist _ l h

structure Selected (m : Bool) (k : Nat) : Prop where
  selects : ∀ s (i j : Four), Good m k s i.val (ctrl k j) ↔ j = i
  absent : ∀ s (j : Four), ¬ Good m k s 6 (ctrl k j)
  above : ∀ s (j : Four) y, le m (ctrl k j) y → y ≠ ctrl k j → Good m k s 6 y

structure Isolated (m : Bool) (k : Nat) : Prop where
  selects : ∀ s (i j : Six), Good m (k+1) s i.val (row k j) ↔ j = i
  absent : ∀ s (j : Six), ¬ Good m (k+1) s 6 (row k j)
  above : ∀ s (j : Six) y, le m (row k j) y → y ≠ row k j → Good m (k+1) s 6 y

theorem base_selected (m : Bool) : Selected m 0 := by
  constructor
  · intro s i j
    rw [Good,expand,ctrl,cap_correct,cap_select,decide_eq_true_eq]
  · intro s j
    rw [Good,expand,ctrl,cap_correct,cap_above,decide_eq_true_eq]
    simp [pin]
  · intro s j y l n
    obtain ⟨z,rfl,g⟩ := pin_future (i:=pin j) (m:=m) l
    rw [Good,expand,cap_correct,cap_above,decide_eq_true_eq]
    by_cases h : z.val < 8
    · exact h
    · let i : Four := ⟨z.val-8,by omega⟩
      have w : z = pin i := Fin.ext (by simp [pin,i]; omega)
      rw [w] at g n
      exact (n (congrArg (fun b => cap (pin b)) (pin_up m j i g).symm)).elim

theorem Isolated.selected (t : Isolated m k) : Selected m (k+1) := by
  constructor
  · intro s i j
    exact (t.selects s (lift4 i) (lift4 j)).trans
      ⟨fun h => Fin.ext (congrArg (fun z : Six => z.val) h),fun h => congrArg lift4 h⟩
  · exact fun s j => t.absent s (lift4 j)
  · exact fun s j => t.above s (lift4 j)

theorem pairs_distinct : ∀ i : Six, (pair i).1 ≠ (pair i).2 := by decide

theorem separated : ∀ i j : Six,
    (((omitPair i).1 ≠ (pair j).1 ∧ (omitPair i).1 ≠ (pair j).2) ∧
     ((omitPair i).2 ≠ (pair j).1 ∧ (omitPair i).2 ≠ (pair j).2)) ↔ j = i := by decide

theorem Selected.missing (t : Selected m k) (s : Bool) (j : Six) (i : Four) :
    ¬ Good m k s i.val (row k j) := by
  intro h
  have a := (t.selects s i _).mp (h.more (childL m k j))
  have b := (t.selects s i _).mp (h.more (childR m k j))
  exact pairs_distinct j (a.trans b.symm)

theorem cut_at (t : Selected m k) (s : Bool) (j : Six) (i : Four) :
    holds (seed m) ((cut s i.val).emit (expand m k)) (row k j) ↔
      i ≠ (pair j).1 ∧ i ≠ (pair j).2 := by
  constructor
  · intro h
    exact ⟨fun v => t.absent s _ (h _ (childL m k j) ((t.selects _ i _).mpr v.symm)),
      fun v => t.absent s _ (h _ (childR m k j) ((t.selects _ i _).mpr v.symm))⟩
  · rintro ⟨a,b⟩ y l h
    have r (i' : Four) (u : le m (ctrl k i') y) (n : i ≠ i') : Good m k s 6 y := by
      apply t.above s i' y u
      rintro rfl
      exact n ((t.selects (!s) i _).mp h).symm
    rcases row_le.mp l with rfl|u|u
    · exact (t.missing (!s) j i h).elim
    · exact r _ u a
    · exact r _ u b

theorem above_iff (m s : Bool) (k : Nat) (x : Node) :
    Good m (k+1) s 6 x ↔ Good m k s 6 x ∨ ∃ i : Six, Good m k s i.val x := by
  change (Good m k s 6 x ∨ Good m k s 0 x ∨ Good m k s 1 x ∨ Good m k s 2 x ∨
    Good m k s 3 x ∨ Good m k s 4 x ∨ Good m k s 5 x) ↔ _
  apply or_congr Iff.rfl
  constructor
  · rintro (v|v|v|v|v|v)
    · exact ⟨0,v⟩
    · exact ⟨1,v⟩
    · exact ⟨2,v⟩
    · exact ⟨3,v⟩
    · exact ⟨4,v⟩
    · exact ⟨5,v⟩
  · rintro ⟨i,v⟩
    have q : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
    rcases q with e|e|e|e|e|e <;> rw [e] at v <;> simp [v]

theorem isolate (t : Selected m k) (extra : ∀ s i, ¬ Good m k s 4 (row k i) ∧
    ¬ Good m k s 5 (row k i)) : Isolated m k := by
  constructor
  · intro s i j
    simp only [Good,expand,step,dif_pos i.isLt]
    exact (and_congr (cut_at t s j (omitPair i).1) (cut_at t s j (omitPair i).2)).trans
      (separated i j)
  · intro s j h
    rcases (above_iff ..).mp h with q|⟨i,v⟩
    · exact t.absent s _ (q.more (childL _ _ _))
    · by_cases r : i.val < 4
      · exact t.missing s j ⟨_,r⟩ v
      · have d : i.val = 4 ∨ i.val = 5 := by omega
        rcases d with d|d <;> rw [d] at v
        · exact (extra s j).1 v
        · exact (extra s j).2 v
  · intro s j y l a
    have r (i : Four) (q : le m (ctrl k i) y) : Good m (k+1) s 6 y :=
      (above_iff ..).mpr (.inr ⟨lift4 i,((t.selects s i i).mpr rfl).more q⟩)
    rcases row_le.mp l with b|b|b
    · exact (a b).elim
    · exact r _ b
    · exact r _ b

theorem isolated (m : Bool) (k : Nat) : Isolated m k := by
  induction k with
  | zero =>
    apply isolate (base_selected m)
    intro s j
    have t := (base_selected m).missing s j 3
    exact ⟨t,t⟩
  | succ k ih =>
    apply isolate ih.selected
    intro s j
    have r (i : Six) (h : 4 ≤ i.val) : ¬ Good m (k+1) s i.val (row (k+1) j) := by
      intro v
      have e := (ih.selects s i (lift4 (pair j).1)).mp (v.more (childL m _ _))
      have z := congrArg Fin.val e
      simp only [lift4] at z
      omega
    exact ⟨r 4 (by decide),r 5 (by decide)⟩

end IK.Few.Circuit
