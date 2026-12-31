import IK.Profiles
/-! Exact little-endian successor tests used by the selectors and the
long round example. Bits are stored least significant first. -/
namespace IK.Binary
abbrev Letter := Bool × Bool

def pairAt (x y i : Nat) : Letter := (x.testBit i,y.testBit i)
def lead (a : Letter) := a = (true,false) ∨ a = (false,true)
def ok (a b : Letter) := if a = (true,false) then lead b else b.1 = b.2
def ends (a : Letter) := a ≠ (true,false)
def adjacent (n x y : Nat) :=
  ∀ i, i+1 < n → ok (pairAt x y i) (pairAt x y (i+1))
def accepted (n x y : Nat) :=
  lead (pairAt x y 0) ∧ adjacent n x y ∧ ends (pairAt x y (n-1))

@[simp] theorem shift (x y i : Nat) :
    pairAt x y (i+1) = pairAt (x/2) (y/2) i := by
  simp [pairAt,Nat.testBit_succ]

theorem low (x y : Nat) : pairAt x y 0 =
    (decide (x%2 = 1),decide (y%2 = 1)) := by simp [pairAt,Nat.testBit_zero]

theorem bit_eq {n a b : Nat} (x : a < 2^n) (y : b < 2^n)
    (h : ∀ i, i < n → a.testBit i = b.testBit i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases q : i < n
  · exact h i q
  · have t := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_gt q)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x t),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y t)]

theorem adjsucc (n x y : Nat) :
    adjacent (n+1) x y ↔
      (0 < n → ok (pairAt x y 0) (pairAt (x/2) (y/2) 0)) ∧ adjacent n (x/2) (y/2) := by
  constructor
  · intro h
    exact ⟨fun m => by simpa using h 0 (by omega),
      fun i m => by simpa only [shift] using h (i+1) (by omega)⟩
  · rintro ⟨p,h⟩ (_|i) m
    · simpa only [shift] using p (by omega)
    · simpa only [shift] using h i (by omega)

theorem noCarry {n x y} (p : pairAt x y 0 ≠ (true,false)) (h : adjacent (n+1) x y) :
    ∀ i, i < n → (x/2).testBit i = (y/2).testBit i := by
  induction n generalizing x y with
  | zero => intro i k; omega
  | succ n ih =>
    obtain ⟨q,g⟩ := (adjsucc _ _ _).mp h
    have e := q (Nat.zero_lt_succ _)
    rw [ok,if_neg p] at e
    rintro (_|i) m
    · exact e
    · have r : pairAt (x/2) (y/2) 0 ≠ (true,false) := by
        intro t
        rw [t] at e
        contradiction
      rw [Nat.testBit_succ,Nat.testBit_succ]
      exact ih r g i (by omega)

theorem diagonal (n x : Nat) : adjacent n x x := by
  intro i _
  unfold ok pairAt
  split
  · next h => simp at h
  · rfl

theorem increment {x y n : Nat} (hn : 0 < n) (hx : x < 2^n) (hy : y < 2^n) :
    accepted n x y ↔ y = x+1 := by
  induction n generalizing x y with
  | zero => contradiction
  | succ n ih =>
    rw [Nat.pow_succ] at hx hy
    have ax : x/2 < 2^n := by omega
    have ay : y/2 < 2^n := by omega
    have one : pairAt x y 0 = (true,false) ↔ x%2 = 1 ∧ y%2 = 0 := by
      rw [low]; simp; omega
    have zero : pairAt x y 0 = (false,true) ↔ x%2 = 0 ∧ y%2 = 1 := by
      rw [low]; simp; omega
    constructor
    · rintro ⟨p,h,f⟩
      rcases p with p|p
      · have pn : 0 < n := by
          cases n with
          | zero => exact False.elim (f p)
          | succ => omega
        have q := (adjsucc n x y).mp h
        have g := q.1 pn
        rw [ok,if_pos p] at g
        have t : ends (pairAt (x/2) (y/2) (n-1)) := by
          rw [← shift,Nat.sub_add_cancel pn]
          exact f
        have e := (ih pn ax ay).mp ⟨g,q.2,t⟩
        have := one.mp p
        omega
      · have t : pairAt x y 0 ≠ (true,false) := by simp [p]
        have e := bit_eq ax ay (noCarry t h)
        have := zero.mp p
        omega
    · intro yx
      by_cases ox : x%2 = 1
      · have p := one.mpr (by omega)
        have pn : 0 < n := by
          cases n with
          | zero => simp at hx hy; omega
          | succ => omega
        obtain ⟨g,q,f⟩ := (ih pn ax ay).mpr (by omega)
        refine ⟨.inl p,(adjsucc n _ _).mpr ⟨fun _ => ?_,q⟩,?_⟩
        · rwa [ok,if_pos p]
        · rw [← shift,Nat.sub_add_cancel pn] at f
          exact f
      · have p := zero.mpr (by omega)
        have e : y/2 = x/2 := by omega
        refine ⟨.inr p,(adjsucc n _ _).mpr ?_,?_⟩
        · rw [e]
          refine ⟨fun _ => ?_,diagonal _ _⟩
          rw [ok,if_neg (by simp [p])]
          rfl
        · cases n with
          | zero => change pairAt x y 0 ≠ _; simp [p]
          | succ n =>
            change pairAt x y (n+1) ≠ _
            rw [shift,e]
            simp [pairAt]

/-- Every checked step consumes one natural number. -/
theorem count {n : Nat} (hn : 0 < n) (f : Nat → Nat) (k : Nat)
    (small : ∀ i, i ≤ k → f i < 2^n)
    (step : ∀ i, i < k → accepted n (f i) (f (i+1))) :
    f k = f 0 + k ∧ k < 2^n := by
  have v (j) (l : j ≤ k) : f j = f 0 + j := by
    induction j with
    | zero => rfl
    | succ i ih =>
      have t := (increment hn (small i (by omega)) (small _ l)).mp (step i l)
      rw [t,ih (by omega),Nat.add_assoc]
  have := small k (Nat.le_refl _)
  have := v k (Nat.le_refl _)
  omega

theorem long_count {n k : Nat} (f : Nat → Nat)
    (small : ∀ i, i ≤ k → f i < 2^(2^n))
    (step : ∀ i, i < k → accepted (2^n) (f i) (f (i+1))) :
    k+n ≤ 2^(2^n)+n-1 := by
  have := (count (Nat.two_pow_pos n) f k small step).2
  omega
end IK.Binary
