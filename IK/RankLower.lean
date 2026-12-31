import IK.RankSharp
namespace IK.Rank
open Profiles F Select
def coeff (d : Nat) := 72*((d+1)*(1000000+40*d)+2)+11

theorem linear {m} (h : 0 < m) (d) : 72*(bound m d+2)+11 ≤ coeff d*m := by
  have k : 600000*m+400000+40*d ≤ (1000000+40*d)*m := by
    have := Nat.mul_le_mul_left (40*d) h
    rw [Nat.add_mul]
    omega
  have := Nat.mul_le_mul_left (d+1) k
  unfold bound coeff
  conv => rhs; rw [Nat.add_mul, Nat.mul_assoc 72, Nat.add_mul, Nat.mul_assoc (d+1)]
  omega

theorem every_depth (d : Nat) (p : 0 < d) :
    ∃ c : Nat, ∀ m, 0 < m → ∃ a : F (Var A), a.md = d ∧ a.len ≤ c*m ∧
      ¬Valid .k a ∧ Frontier.Has a (tower (a.len+3) (d+1)) ∧ Frontier.Wide a (tower m (d+1)) := by
  cases d with
  | zero => contradiction
  | succ k =>
    refine ⟨coeff k,fun m h => ?_⟩
    obtain ⟨a,e,t,z,q⟩ := sharp h k
    exact ⟨a,e,by have := linear h k; omega,z,q⟩

theorem square_lt {m : Nat} (h : 5 ≤ m) : m*m < 2^m := by
  induction h with
  | refl => decide
  | @step n t ih =>
    have : 5*n ≤ n*n := Nat.mul_le_mul_right _ t
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    omega

theorem dominates {m k c p : Nat} (u : 5 ≤ m) (v : coeff k ≤ m) (g : c ≤ m) (r : p+1 ≤ m) :
    c*((narrow m k).len+1)^p < 2^(2^m) := by
  have f := square_lt u
  have e := linear (m:=m) (by omega) k
  have l := (narrow_length m k).2
  have q : (narrow m k).len+1 ≤ 2^m := by
    have := Nat.mul_le_mul_right m v
    omega
  have z : c ≤ 2^m := Nat.le_trans g (Nat.le_of_lt Nat.lt_two_pow_self)
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul z (Nat.pow_le_pow_left q p))
  rw [Nat.mul_comm,← Nat.pow_succ,← Nat.pow_mul]
  exact Nat.pow_lt_pow_of_lt (by decide) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m r) f)

theorem higher {a m : Nat} (u : a < 2^(2^m)) (k : Nat) :
    tower a k < tower m (k+2) := by
  induction k with
  | zero => exact u
  | succ k ih => exact Nat.pow_lt_pow_of_lt (by decide : 1 < 2) ih

/-- For every height and polynomial majorant we exhibit a single formula
with a finite reflexive transitive countermodel. All transitive
countermodels exceed the proposed bound, already in antichain size. -/
theorem nonelementary (k c p : Nat) :
    ∃ a : F Target, a.md ≤ 2 ∧
      (∃ N : Model Target, (∀ L, Fits L N) ∧ (∃ n, Covered N n) ∧ ∃ x, ¬N.sat a x) ∧
      ∀ N : Model Target, N.Tr → ∀ x, ¬N.sat a x →
        ∃ ys : List N.W, tower (c*(a.len+1)^p) k < ys.length ∧ ys.Pairwise (Play.Inc N) := by
  let m := 5+coeff k+c+p
  have h : 0 < m := by unfold m; omega
  have g := higher (dominates (k:=k) (c:=c) (p:=p) (m:=m)
    (by unfold m; omega) (by unfold m; omega) (by unfold m; omega) (by unfold m; omega)) k
  refine ⟨narrow m k,(narrow_length m k).1,finite_example h k,?_⟩
  intro N t x b
  obtain ⟨ys,e,w⟩ := trans_width h k _ t b
  exact ⟨ys,e.symm ▸ g,w⟩

theorem no_bound (L : Logic) (t : L ≠ .k) (k c p : Nat) :
    ¬ ∀ a : F Target, a.md ≤ 2 → ¬ Valid L a →
      ∃ N : Model Target, Fits L N ∧ Covered N (tower (c*(a.len+1)^p) k) ∧
        ∃ x, ¬ N.sat a x := by
  intro bound
  obtain ⟨a,e,⟨N,g,_,x,b⟩,j⟩ := nonelementary k c p
  obtain ⟨M,f,⟨l,u,y⟩,z,v⟩ := bound a e (fun h => b (h N (g L) x))
  obtain ⟨ys,h,r⟩ := j M (fits_trans t f) z v
  have q : ys.Nodup := by
    apply List.Pairwise.imp _ r
    intro x y g e
    subst y; exact g.1 (M.refl x)
  exact Nat.not_lt_of_le (Nat.le_trans (Diagram.nodup_le q (fun w _ => y w)) u) h
end IK.Rank
