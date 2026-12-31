import IK.IndexedRequest

/-!
Preparation in the indexed program. Each doubling and each row of
the square proceeds by unit increments. The final tower value bounds
all earlier exponents and the accumulators used in doubling.
-/
namespace IK.Indexed
open Profiles IndexedZero

def prepCost (B d : Nat) := B*(B+1)+1+d*(B*(B+2)+2)+2

theorem prepCost_poly {f g : Nat → Nat} (u : Resource.Polynomial f) (v : Resource.Polynomial g) :
    Resource.Polynomial (fun n => prepCost (f n) (g n)) :=
  (((u.mul (u.add (.const 1))).add (.const 1)).add
    (v.mul ((u.mul (u.add (.const 2))).add (.const 2)))).add (.const 2)

variable {u : Input} {B h d n i j v : Nat} {P : Prop}

private theorem row_run
    (t : Checks (step u) (.square n i 0 (v+j)) h P) :
    Checks (step u) (.square n i j v) (h+j) P := by
  induction j generalizing v with
  | zero => exact t
  | succ j ih =>
    rw [← Nat.add_assoc h j 1]
    exact Checks.go (by cases i <;> rfl) (ih (v:=v+1) (by rwa [show v+1+j = v+(j+1) by omega]))

private theorem square_run
    (t : Checks (step u) (.enter ⟨v + i*n,n,.omit u.root⟩) h P) :
    Checks (step u) (.square n i 0 v) (h+i*(n+1)+1) P := by
  induction i generalizing v with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at t ⊢
    exact Checks.go rfl t
  | succ i ih =>
    have g := ih (v:=v+n) (by rwa [show v+n+i*n = v+(i+1)*n by rw [Nat.succ_mul]; omega])
    rw [show h+(i+1)*(n+1)+1 = h+i*(n+1)+1+n+1 by rw [Nat.succ_mul]; omega]
    exact Checks.go rfl (row_run (v:=v) (j:=n) g)

private theorem double_run
    (t : Checks (step u) (.pow d n (v+j)) h P) :
    Checks (step u) (.double d n v j) (h+j+1) P := by
  induction j generalizing v with
  | zero => exact Checks.go rfl t
  | succ j ih =>
    rw [← Nat.add_assoc h j 1]
    exact Checks.go rfl (ih (v:=v+1) (by rwa [show v+1+j = v+(j+1) by omega]))

private theorem pow_run (bound : v * 2^n ≤ B)
    (t : Checks (step u) (.tower d (v * 2^n)) h P) :
    Checks (step u) (.pow d n v) (h+n*(B+2)+1) P := by
  induction n generalizing v with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one,Nat.zero_mul,Nat.add_zero] at t ⊢
    exact Checks.go rfl t
  | succ n ih =>
    have le : v ≤ B := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) bound
    have e : v * 2^(n+1) = (v+v) * 2^n := by
      rw [Nat.pow_succ,Nat.add_mul,← Nat.mul_assoc,Nat.mul_two]
    rw [e] at t bound
    have g := double_run (v:=v) (j:=v) (ih bound t)
    refine Checks.mono ?_ (Checks.go (step:=step u) (x:=.pow d (n+1) v) rfl g)
    rw [Nat.succ_mul]; omega

private theorem tower_shift (n d : Nat) : tower (2^n) d = tower n (d+1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change 2^tower (2^n) d = 2^tower n (d+1)
    rw [ih]

private theorem begin_le (n d : Nat) : n ≤ tower n d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)

private theorem tower_run (e : tower n d = B)
    (t : Checks (step u) (.square B B 0 0) h P) :
    Checks (step u) (.tower d n) (h+d*(B*(B+2)+2)+1) P := by
  induction d generalizing n with
  | zero =>
    simp only [tower] at e
    subst n
    rw [Nat.zero_mul,Nat.add_zero]
    exact Checks.go rfl t
  | succ d ih =>
    have le : 2^n ≤ B := by rw [← e, ← tower_shift]; exact begin_le _ _
    have s := Nat.mul_le_mul_right (B+2) (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) le)
    have g := ih (n:=2^n) ((tower_shift n d).trans e)
    have p := pow_run (v:=1) (n:=n) (d:=d)
      (by rwa [Nat.one_mul] : 1 * 2^n ≤ B) (by rwa [Nat.one_mul] : Checks (step u)
        (.tower d (1 * 2^n)) (h+d*(B*(B+2)+2)+1) P)
    refine Checks.mono ?_ (Checks.go (step:=step u) (x:=.tower (d+1) n) rfl p)
    rw [Nat.succ_mul]; omega

/-- Starting the program forms B and B squared by unary instructions,
then negates the result of the search for a refutation. -/
theorem start_run (e : tower (u.ms.size+3) (depth u) = B)
    (t : Checks (step u) (.enter ⟨B*B,B,.omit u.root⟩) h P) :
    Checks (step u) .start (h+prepCost B (depth u)) (¬P) := by
  have sq := square_run (v:=0) (n:=B) (i:=B) (u:=u) (h:=h) (P:=P)
    (by rwa [Nat.zero_add])
  have g := tower_run e sq
  refine Checks.mono ?_ (Checks.flip (step:=step u) (x:=.start) rfl g)
  unfold prepCost
  omega

end IK.Indexed

