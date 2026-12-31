import IK.ResourceClockTime

/-!
Comparison with S. Schmitz, *Complexity Hierarchies Beyond Elementary*,
arXiv:1312.5686v3, §§2.2.1, 2.2.2 and 3.1.1, equations (2), (3), (5) and (10).

At finite successor indices the iteration count at input x is x + 1.
The comparison uses IK's own deterministic machines and transducers.
It is independent of the modal reductions and of the membership proofs.
-/

namespace AuditHeight
open IK IK.Profiles IK.Resource
open IK.Resource.Stack (Word)

def iterate (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => f (iterate f x n)

def F0 (x : Nat) := x+1
def F1 (x : Nat) := 2*x+1
def F2 (x : Nat) := (x+1)*2^(x+1)-1
def F3 (x : Nat) := iterate F2 x (x+1)

theorem F1_spec (x : Nat) : F1 x = iterate F0 x (x+1) := by
  have h (n : Nat) : iterate F0 x n = x+n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate,ih]; rfl
  rw [h,F1]
  omega

theorem F2_spec (x : Nat) : F2 x = iterate F1 x (x+1) := by
  have h (n : Nat) : iterate F1 x n + 1 = (x+1)*2^n := by
    induction n with
    | zero => simp [iterate]
    | succ n ih =>
      rw [iterate,Nat.pow_succ,← Nat.mul_assoc,← ih,F1]
      omega
  rw [F2,← h]
  omega

theorem F2_lower (x : Nat) : 2^x ≤ F2 x := by
  have h := Nat.mul_le_mul_right (2^(x+1)) (show 1 ≤ x+1 by omega)
  rw [Nat.one_mul,Nat.pow_succ] at h
  rw [F2,Nat.pow_succ]
  omega

theorem F2_upper {x y : Nat} (h : x ≤ y) (a : 3 ≤ y) : F2 x ≤ tower y 2 := by
  have big (n : Nat) : 2*(n+3)+1 ≤ 2^(n+3) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n+1+3 = n+3+1 by omega,Nat.pow_succ]
      omega
  have b : 2*y+1 ≤ 2^y := by
    have e := big (y-3)
    rw [Nat.sub_add_cancel a] at e
    exact e
  have p : x+1 ≤ 2^x := Nat.lt_two_pow_self
  unfold F2
  refine Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.mul_le_mul_right _ p) ?_)
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show x+(x+1) ≤ 2^y by omega)

theorem iterate_lower (x k : Nat) : tower x k ≤ iterate F2 x k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ih) (F2_lower _)

theorem iterate_upper {x y : Nat} (h : x ≤ y) (a : 3 ≤ y) (k : Nat) :
    iterate F2 x k ≤ tower y (2*k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,← Clock.shift]
    exact F2_upper ih (Nat.le_trans a (level_mono y (Nat.zero_le _)))

theorem F3_lower (x : Nat) : tower 1 x ≤ F3 x := by
  cases x with
  | zero => decide
  | succ x =>
    have u := tower_mono (Nat.succ_pos x) (x+1)
    exact Nat.le_trans u (Nat.le_trans (level_mono _ (Nat.le_succ _)) (iterate_lower _ _))

theorem F3_upper (x : Nat) : F3 x ≤ tower 1 (3*x+2) := by
  by_cases a : 2 ≤ x
  · have e : x ≤ tower 1 x := tower_input x 0
    have t : 3 ≤ tower 1 x :=
      Nat.le_trans (show 3 ≤ tower 1 2 by decide) (level_mono 1 a)
    have h := iterate_upper e t (x+1)
    rw [Clock.shift,show x+2*(x+1) = 3*x+2 by omega] at h
    exact h
  · have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl
    · decide
    · exact Nat.le_trans (show F3 1 ≤ tower 1 4 by decide) (level_mono 1 (by decide))

private theorem time_mono {L : Binary} {T U : Nat → Nat}
    (h : DTime L T) (e : ∀ n, T n ≤ U n) : DTime L U := by
  obtain ⟨Q,σ,q,z,D,c⟩ := h
  refine ⟨Q,σ,q,z,D,fun w => ?_⟩
  obtain ⟨s,t,b,g,u,r⟩ := c w
  exact ⟨s,t,b,g,Nat.le_trans u (e _),r⟩

private theorem output_mono {f : Word → Word} {T U : Nat → Nat}
    (h : OutputsIn f T) (e : ∀ n, T n ≤ U n) : OutputsIn f U := by
  obtain ⟨Q,σ,D,track,b,c⟩ := h
  refine ⟨Q,σ,D,track,b,fun w => ?_⟩
  obtain ⟨s,t,v,g,u,r⟩ := c w
  exact ⟨s,t,v,g,Nat.le_trans u (e _),r⟩

/-- Eliminate an arbitrary bounded majorant in favour of a fixed-height tower. -/
theorem cofinal {k : Nat} {p : Nat → Nat} (h : Bound k p) :
    ∃ j : Nat, ∀ n, p n ≤ tower n j := by
  obtain ⟨q,a,e⟩ := h
  obtain ⟨j,_,b⟩ := Clock.majorant a k
  exact ⟨j,fun n => Nat.le_trans (e n) (b n)⟩

/-- The diagonal tower convention agrees with F3 under bounded preprocessing. -/
theorem towerTime_iff (L : Binary) :
    TowerTime L ↔ ∃ (k : Nat) (p : Nat → Nat), Bound k p ∧ DTime L (fun n => F3 (p n)) := by
  constructor
  · rintro ⟨k,p,h,g⟩
    have a : Bound k (fun n => tower (p n) k) := ⟨p,h,fun _ => Nat.le_refl _⟩
    exact ⟨k,_,a.add (Bound.const k 1),time_mono g (fun _ => F3_lower _)⟩
  · rintro ⟨k,p,h,g⟩
    obtain ⟨q,a,b⟩ := ((Bound.const k 3).mul h).add (Bound.const k 2)
    exact ⟨k,q,a,time_mono g (fun n => Nat.le_trans (F3_upper (p n))
      (level_mono _ (Nat.le_succ_of_le (b n))))⟩

/-- Even the preprocessing function n ↦ tower n k suffices. -/
theorem towerTime_effective (L : Binary) :
    TowerTime L ↔ ∃ k, DTime L (fun n => F3 (tower n k)) := by
  constructor
  · rintro ⟨k,p,h,g⟩
    have a : Bound k (fun n => tower (p n) k) := ⟨p,h,fun _ => Nat.le_refl _⟩
    obtain ⟨j,b⟩ := cofinal (a.add (Bound.const k 1))
    exact ⟨j,time_mono g (fun n => Nat.le_trans (level_mono 1 (b n)) (F3_lower _))⟩
  · rintro ⟨k,h⟩
    exact (towerTime_iff L).mpr ⟨k,fun n => tower n k,
      ⟨_,Polynomial.base,fun _ => Nat.le_refl _⟩,h⟩

theorem iterate_bound (k : Nat) : Bound (2*k) (fun n => iterate F2 n k) :=
  ⟨_,Polynomial.base.add (Polynomial.const 3),fun n =>
    iterate_upper (show n ≤ n+3 by omega) (by omega) k⟩

/-- An elementary map has one transducer within a fixed iterate of F2. -/
theorem tapeCost_iff (f : Word → Word) :
    (∃ i, TapeCost i f) ↔ ∃ k, OutputsIn f (fun n => iterate F2 n k) := by
  constructor
  · rintro ⟨i,T,h,u⟩
    obtain ⟨k,e⟩ := cofinal h
    exact ⟨k,output_mono u (fun n => Nat.le_trans (e n) (iterate_lower n k))⟩
  · rintro ⟨k,h⟩
    exact ⟨2*k,_,iterate_bound k,h⟩

theorem elementaryReduction_iff (L K : Binary) :
    ElementaryReduction L K ↔ ∃ k f, OutputsIn f (fun n => iterate F2 n k) ∧
      ∀ w, K (f w) ↔ L w := by
  constructor
  · rintro ⟨i,f,h,r⟩
    obtain ⟨k,g⟩ := (tapeCost_iff f).mp ⟨i,h⟩
    exact ⟨k,f,g,r⟩
  · rintro ⟨k,f,h,r⟩
    exact ⟨2*k,f,⟨_,iterate_bound k,h⟩,r⟩

end AuditHeight
