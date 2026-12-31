import IK.ExactStock
/-! Correctness of the positive binary address tests. -/
namespace IK.Exact
open F Select Round Binary
variable {n : Nat} {N : Model A} {x : N.W} {u v i : Nat}

def Bits (N : Model A) (x : N.W) (f : Nat → Bool → Flag) (k u : Nat) :=
  ∀ i, i < k → N.V (.bit (f i (u.testBit i))) x

def Known (N : Model A) (x : N.W) (f : Nat → Bool → Flag) (k u : Nat) :=
  ∀ i, i < k → ∀ b, N.V (.bit (f i b)) x → u.testBit i = b

theorem T_true (g : Bits N x Flag.g n u) (m : Bits N x Flag.m n v) (hi : i < n) :
    N.sat (T i (pairAt u v i)) x := ⟨g i hi, m i hi⟩
theorem diag_true {a : Pair} (e : N.sat (T i a) x) (q : a.1 = a.2) : N.sat (diag i) x := by
  rcases a with ⟨a,b⟩; change a = b at q; subst b
  cases a; exact Or.inl e; exact Or.inr e
theorem change_true {a : Pair} (e : N.sat (T i a) x) (q : lead a) : N.sat (change i) x := by
  rcases q with rfl|rfl; exact Or.inl e; exact Or.inr e
theorem stop_true {a : Pair} (e : N.sat (T i a) x) (q : ends a) : N.sat (stop i) x := by
  rcases a with ⟨a,b⟩; cases a <;> cases b
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact (q rfl).elim
  · exact Or.inr (Or.inr e)

theorem eq_true (g : Bits N x Flag.g n u) (m : Bits N x Flag.m n u) :
    N.sat (eqTest n) x := by
  apply each_sat.mpr; intro i e
  exact diag_true (T_true g m (List.mem_range.mp e)) rfl

theorem succ_true (hn : 0 < n) (hv : u+1 < 2^n) (g : Bits N x Flag.g n u)
    (m : Bits N x Flag.m n (u+1)) : N.sat (nextTest n) x := by
  obtain ⟨p,q,r⟩ := (increment hn (show u < 2^n by omega) hv).mpr rfl
  refine ⟨change_true (T_true g m hn) p, each_sat.mpr ?_,
    stop_true (T_true g m (by omega)) r⟩
  intro i e
  have t := List.mem_range.mp e
  have a := T_true g m (i:=i) (by omega)
  have b := T_true g m (i:=i+1) (by omega)
  have z := q i (by omega)
  unfold ok at z
  split at z
  · rename_i h; rw [h] at a
    exact Or.inl ⟨a,change_true b z⟩
  · rename_i h
    exact Or.inr ⟨stop_true a h,diag_true b z⟩

theorem T_inv (g : Known N x Flag.g n u) (m : Known N x Flag.m n v) (hi : i < n)
    {a} (h : N.sat (T i a) x) : pairAt u v i = a :=
  Prod.ext (g _ hi _ h.1) (m _ hi _ h.2)

theorem eq_inv (g : Known N x Flag.g n u) (m : Known N x Flag.m n v)
    (hu : u < 2^n) (hv : v < 2^n) (h : N.sat (eqTest n) x) : v = u := by
  apply Eq.symm; apply bit_eq hu hv
  intro i hi
  have e := each_sat.mp h i (List.mem_range.mpr hi)
  change (pairAt u v i).1 = (pairAt u v i).2
  rcases e with e|e <;> rw [T_inv g m hi e] <;> rfl

theorem stop_inv (g : Known N x Flag.g n u) (m : Known N x Flag.m n v) (hi : i < n)
    (e : N.sat (stop i) x) : ends (pairAt u v i) := by
  rcases e with e|e|e <;> rw [T_inv g m hi e] <;> simp [ends]

theorem change_inv (g : Known N x Flag.g n u) (m : Known N x Flag.m n v) (hi : i < n)
    (e : N.sat (change i) x) : lead (pairAt u v i) := by
  rcases e with e|e <;> rw [T_inv g m hi e] <;> simp [lead]

theorem succ_inv (hn : 0 < n) (g : Known N x Flag.g n u) (m : Known N x Flag.m n v)
    (hu : u < 2^n) (hv : v < 2^n) (h : N.sat (nextTest n) x) : v = u+1 := by
  refine (increment hn hu hv).mp ⟨change_inv g m hn h.1, ?_,stop_inv g m (by omega) h.2.2⟩
  intro i hi
  have e := each_sat.mp h.2.1 i (List.mem_range.mpr (by omega))
  unfold ok
  rcases e with ⟨a,b⟩|⟨a,b⟩
  · rw [if_pos (T_inv g m (by omega) a)]
    exact change_inv g m hi b
  · rw [if_neg (stop_inv g m (by omega) a)]
    rcases b with b|b <;> rw [T_inv g m hi b] <;> rfl

theorem total {k : Bool} (h : N.sat (if k then nextTest n else eqTest n) x) (hi : i < n) :
    ∃ b, N.V (.bit (.g i b)) x := by
  cases k
  · rcases each_sat.mp (show N.sat (eqTest n) x from h) i (List.mem_range.mpr hi) with e|e
    · exact ⟨false,e.1⟩
    · exact ⟨true,e.1⟩
  · change N.sat (nextTest n) x at h
    have z : N.sat (T i (true,false)) x ∨ N.sat (stop i) x := by
      by_cases a : i < n-1
      · rcases each_sat.mp h.2.1 i (List.mem_range.mpr a) with e|e
        · exact Or.inl e.1
        · exact Or.inr e.1
      · rw [show i = n-1 by omega]; exact Or.inr h.2.2
    rcases z with e|e|e|e
    · exact ⟨true,e.1⟩
    · exact ⟨false,e.1⟩
    · exact ⟨false,e.1⟩
    · exact ⟨true,e.1⟩

theorem sharp_arg (N : Model (F A)) (x : N.W) (n) (d) :
    N.sat (sharp (arg n d)) x ↔ (strip N).sat (arg n d) x :=
  accurate (b:=true) _ (List.Subset.refl _) N 0 x N.always (Nat.le_of_eq (arg_pure _ _))

theorem start_iff (b : Pair) : startB b = true ↔ lead b := by simp [startB,lead]
theorem end_iff (b : Pair) : endB b = true ↔ ends b := by simp [endB,ends]
end IK.Exact
