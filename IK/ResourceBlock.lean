import IK.ResourceEquality
/-! Class-local solver. Enumerate a provisional set of survivors in one
class. The recursive callback is invoked only on a strict extension.
A list witnessing closure can certify cyclic dependencies in one class. -/
namespace IK.Resource
open Profiles Diagram Probe
variable {α : Type} [DecidableEq α] {S : List (F α)} {p q : Code α} {i d B n k : Nat}
  {l : List (Code α)}

def above (d : Nat) (p q : Code α) := both (dom d p q) (neg (dom d q p))
def same (d : Nat) (p q : Code α) := both (dom d p q) (dom d q p)

theorem above_spec : (above d p q).ans = true ↔ Above d p q := by
  simp [above,Above,← Bool.not_eq_true]
theorem same_spec : (same d p q).ans = true ↔ Same d p q := by simp [same,Same]

def pool (S : List (F α)) (d : Nat) (p : Code α) (l : List (Code α))
    (recTest : Code α → Probe) : Feed α :=
  fun f => grow S d true fun q =>
    guardP (alt (member d q l) (guardP (above d p q) (fun _ => recTest q))) (fun _ => f q)

def block (S : List (F α)) (d : Nat) : Nat → Code α → Probe
  | 0,_ => atom false
  | k+1,p =>
    vec (grow S d true) (slots S.length d) fun l =>
      both (member d p l) (every l fun q =>
        both (same d p q) (test S d (pool S d p l (block S d k)) q))

theorem pool_spec {r : Code α → Probe} (g : ∀ q ∈ l, Good S d q)
    (ih : ∀ q, Good S d q → ((r q).ans = true ↔ Block S d k q)) :
    Yields (pool S d p l r) (witnesses d p l (Block S d k)) := by
  intro f
  rw [pool,grow_spec]
  simp only [guard_ans,ans_alt,Bool.or_eq_true,above_spec]
  constructor
  · rintro ⟨q,u,b,t⟩
    rw [member_spec u.good g,ih q u.good] at b
    exact ⟨q,b,t⟩
  · rintro ⟨q,b,t⟩
    have u : Good S d q := by
      rcases b with n|⟨_,v⟩
      · exact g q n
      · exact block_good v
    exact ⟨q,u,by rw [member_spec u g,ih q u]; exact b,t⟩

theorem block_spec (a : Good S d p) : (block S d k p).ans = true ↔ Block S d k p := by
  induction k generalizing p with
  | zero => simp [block,Block]
  | succ k ih =>
    rw [block,vec_yield (grow_spec S d true),Block]
    simp only [ans_both,Bool.and_eq_true,ans_every,same_spec]
    constructor
    · rintro ⟨l,⟨lim,g⟩,m,h⟩
      have u : ∀ q ∈ l, Good S d q := g
      exact ⟨l,(member_spec a u).mp m,lim,fun q n => ⟨u q n,(h q n).1,
        (test_spec (pool_spec (r:=block S d k) (k:=k) u (fun _ v => ih v))).mp (h q n).2⟩⟩
    · rintro ⟨l,m,lim,h⟩
      have u : ∀ q ∈ l, Good S d q := fun q n => (h q n).1
      refine ⟨l,⟨lim,u⟩,(member_spec a u).mpr m,fun q n => ⟨(h q n).2.1,?_⟩⟩
      exact (test_spec (pool_spec (r:=block S d k) (k:=k) u (fun _ v => ih v))).mpr (h q n).2.2

def explore (S : List (F α)) (d : Nat) (a : F α) :=
  neg (grow S d true fun p =>
    both (neg (bit p a)) (block S d (heightCap S.length d + 1) p))

theorem explore_spec (a : F α) (h : a.subs ⊆ S) (cl : Stock S) (m : a.md ≤ d) :
    (explore S d a).ans = true ↔ Valid .k a := by
  rw [explore,ans_neg,Bool.not_eq_true',← Bool.not_eq_true,grow_spec]
  simp only [ans_both,Bool.and_eq_true,ans_neg,Bool.not_eq_true',← Bool.not_eq_true,bit,
    ans_atom,decide_eq_true_eq]
  have z := blocks a h cl m
  constructor
  · intro g
    apply Classical.byContradiction
    intro v
    obtain ⟨c,e,f⟩ := z.mp v
    exact g ⟨c,block_good e,f,(block_spec (block_good e)).mpr e⟩
  · rintro v ⟨c,g,f,e⟩
    exact z.mpr ⟨c,(block_spec g.good).mp e,f⟩ v

theorem comparisons (a : Good S d p) (b : Good S d q) (c : Cap S.length d B) :
    (above d p q).peak ≤ rootWork B + 2 ∧ (same d p q).peak ≤ rootWork B + 2 := by
  have g := shape_small a.2 a.1
  have h := shape_small b.2 b.1
  have x := dom_cap g h c
  have y := dom_cap h g c
  simp only [above,same,both,neg,load] at x y ⊢
  omega

def poolFee (B : Nat) := goalWork B+rootWork B+memFee B+genFee B+10

theorem pool_space {r : Code α → Probe} (g : ∀ q ∈ l, Good S d q) (u : l.length ≤ B)
    (a : Good S d p) (c : Cap S.length d B)
    (ih : ∀ q, Good S d q → (r q).peak ≤ n)
    (f : Code α → Probe) (e : ∀ q, Small S.length d q → (f q).load ≤ goalWork B) :
    (pool S d p l r f).peak ≤ n + poolFee B := by
  unfold pool
  apply Nat.le_trans (grow_space c (n+goalWork B+rootWork B+memFee B+10) _ ?_)
    (by unfold poolFee; omega)
  intro q v
  have h := guard_bound (f:=fun _ => r q) (comparisons a v c).1 (fun _ => ih q v)
  have m := member_space v g c u
  apply Nat.le_trans (guard_bound
    (a:=alt (member d q l) (guardP (above d p q) (fun _ => r q)))
    (t:=n+rootWork B+memFee B+6) ?_ (fun _ => space (e q (shape_small v.2 v.1)))) (by omega)
  simp only [alt]
  omega

def frameFee (B : Nat) :=
  B*(genFee B+4)+1+memFee B+rootWork B+poolFee B+13*B+30

theorem block_space (c : Cap S.length d B) (a : Good S d p) (k) :
    (block S d k p).peak ≤ 1+k*frameFee B := by
  induction k generalizing p with
  | zero => simp [block,atom]
  | succ k ih =>
    rw [block,Nat.succ_mul k]
    apply Nat.le_trans ((vec_bound (grow_space c) (slots S.length d))
      (1+k*frameFee B + memFee B+rootWork B+poolFee B+13*B+30) _ ?_)
      (by have := Nat.mul_le_mul_right (genFee B+4) c.count; unfold frameFee; omega)
    intro l b
    have g := b.2
    have u := Nat.le_trans b.1 c.count
    have m := member_space a g c u
    have e (q) (v : q ∈ l) :
        (both (same d p q) (test S d (pool S d p l (block S d k)) q)).peak ≤
        1+k*frameFee B + rootWork B+poolFee B+12*B+24 := by
      have w := (comparisons a (g q v) c).2
      have y := shape_small (g q v).2 (g q v).1
      have j := pass_space c y (pool_space (r:=block S d k) g u a c (fun _ z => ih z))
      simp only [both]
      omega
    have r := every_space e
    simp only [both] at r ⊢
    omega
end IK.Resource
