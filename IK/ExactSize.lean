import IK.ExactRounds
/-! Symbol and subformula bounds for the exact-delay family. -/
namespace IK.Exact
open F P
open Select (each)
variable {n : Nat}
theorem Gdepth (n) : (G n).md = 1 := by
  have t := P.depth (program n) n
  change (G n).md ≤ 1 at t
  have s : 1 ≤ (G n).md := by
    change 1 ≤ max (flags n |>.emit n).md _
    apply Nat.le_trans _ (Nat.le_max_left _ _)
    change 1 ≤ max ((expose .full).emit n).md _
    apply Nat.le_trans _ (Nat.le_max_left _ _)
    exact Nat.le_refl _
  omega

theorem depth (n) : (psi n).md = 2 := by simp [psi,md,Gdepth]; rfl

theorem all_bound {α : Type} {k} {f : α → P} {l : List α}
    (h : ∀ i, ((f i).emit n).len ≤ k) :
    ((all l f).emit n).len ≤ 3+l.length*(1+k) := by
  induction l with
  | nil => simp [all,emit,len]
  | cons i l ih =>
    have := h i
    simp only [all,emit,len,List.length_cons,Nat.succ_mul]; omega
theorem any_bound {α : Type} {k} {f : α → P} {l : List α}
    (h : ∀ i, ((f i).emit n).len ≤ k) :
    ((any l f).emit n).len ≤ 1+l.length*(1+k) := by
  induction l with
  | nil => simp [any,emit,len]
  | cons i l ih =>
    have := h i
    simp only [any,emit,len,List.length_cons,Nat.succ_mul]; omega
theorem each_bound {k} {f : Nat → F A} {l : List Nat} (h : ∀ i, (f i).len ≤ k) :
    (each l f).len ≤ 3+l.length*(1+k) := by
  induction l with
  | nil => simp [each,meet,top,len]
  | cons i l ih =>
    have := h i
    change 1 + (f i).len + (each l f).len ≤ _
    rw [List.length_cons,Nat.succ_mul]; omega

theorem bs_bound {k} {f : Bool → P} (h : ∀ i, ((f i).emit n).len ≤ k) :
    ((all bs f).emit n).len ≤ 5+2*k := by
  apply Nat.le_trans (all_bound h); change 3+2*(1+k) ≤ _; omega
theorem letters_bound {k} {f : Pair → P} (h : ∀ i, ((f i).emit n).len ≤ k) :
    ((all letters f).emit n).len ≤ 7+4*k := by
  apply Nat.le_trans (all_bound h); change 3+4*(1+k) ≤ _; omega

theorem test_len (n) (k : Bool) :
    (if k then nextTest n else eqTest n).len ≤ 30+40*n := by
  have u := each_bound (f:=diag) (l:=List.range n) (k:=7) (fun _ => Nat.le_refl _)
  have v := each_bound (f:=move) (l:=List.range (n-1)) (k:=31) (fun _ => Nat.le_refl _)
  rw [List.length_range] at u v
  cases k
  · change (each _ diag).len ≤ _; omega
  · change 1+7+(1+(each _ move).len+11) ≤ _; omega

theorem flags_len (n) : ((flags n).emit n).len ≤ 10+40*n := by
  unfold flags; rw [emit,len]
  suffices ∀ p : P, p = expose .full → (p.emit n).len = 4 by
    rw [this _ rfl]
    apply Nat.le_trans (Nat.add_le_add_left (all_bound (k:=35) _) _)
    · rw [List.length_range]; omega
    · intro i; exact Nat.le_refl _
  rintro _ rfl; rfl

theorem L_len (n j) : ((L j).emit n).len = 1 := by cases j <;> rfl
theorem cost_len (n j) : ((cost n j).emit n).len = 1 := by
  unfold cost; split
  · rfl
  · split <;> rfl

theorem samples_len (n) : ((samples n).emit n).len ≤ 10+30*n := by
  simp only [samples,emit,len,M,full,L_len]
  rw [←Nat.add_assoc]
  apply Nat.le_trans (Nat.add_le_add_left (all_bound (k:=23) _) _)
  · rw [List.length_range]; omega
  · intro j; apply Nat.le_trans (bs_bound (k:=9) _)
    · omega
    · intro v; simp [emit,len,L_len,cost_len,Mbit]

theorem picks_len (n) : ((picks n).emit n).len ≤ 60+40*n := by
  apply Nat.le_trans (bs_bound (k:=25+17*n) _)
  · omega
  intro h; rw [emit,len]
  apply Nat.le_trans (Nat.add_le_add_left (all_bound (k:=15) _) _)
  · rw [List.length_range]
    change 1+19+(3+(n-1)*(1+15)) ≤ _; omega
  · intro j; exact Nat.le_refl _

theorem solid_len (n v) : ((solid n v).emit n).len ≤ 3+2*n := by
  apply Nat.le_trans (all_bound (k:=1) (fun _ => Nat.le_refl _))
  rw [List.length_range,Nat.mul_comm]; exact Nat.le_refl _
theorem pairs_len (n f) : ((pairs f).emit n).len ≤ 41 := by
  apply Nat.le_trans (any_bound (k:=9) _)
  · exact Nat.le_refl _
  intro b; apply Nat.le_trans (any_bound (k:=1) _)
  · exact Nat.le_refl _
  intro c; split <;> exact Nat.le_refl _
theorem checker_len (n) : ((checker n).emit n).len ≤ 300+10*n := by
  apply Nat.le_trans (bs_bound (k:=140+4*n) _)
  · omega
  intro h
  have l := solid_len n true; have m := solid_len n false
  have u := pairs_len n startB; have v := pairs_len n endB
  have t := pairs_len n (fun _ => true)
  simp only [emit,len,D]; omega

theorem readout_len (n) : (readout.emit n).len ≤ 4000+3000*n := by
  apply Nat.le_trans (bs_bound (k:=1900+1300*n) _)
  · omega
  intro h; rw [emit,len]
  apply Nat.le_trans (Nat.add_le_add_left (letters_bound (k:=460+320*n) _) _)
  · change 1+5+(7+4*(460+320*n)) ≤ _; omega
  intro b
  apply Nat.le_trans (letters_bound (k:=110+80*n) _)
  · omega
  intro c
  split
  · apply Nat.le_trans (bs_bound (k:=50+40*n) _)
    · omega
    intro k; have := test_len n k
    simp only [emit,len,arg,I,O,V]; omega
  · change 3 ≤ _; omega

theorem length (n) : (psi n).len ≤ 12000+6400*n := by
  have u := flags_len n; have v := samples_len n; have w := picks_len n
  have t := checker_len n; have e := readout_len n
  have m : (transition.emit n).len ≤ 100 := by
    change (transition.emit 0).len ≤ 100; decide
  have r : (relay.emit n).len ≤ 500 := by
    change (relay.emit 0).len ≤ 500; decide
  simp only [psi,G,program,emit,len]; omega
end IK.Exact
