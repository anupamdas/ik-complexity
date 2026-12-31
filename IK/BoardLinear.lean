import IK.Classification
namespace IK.Rank.Board
open Tile F Select IPC Resource Machine Profiles
variable {γ : Type} [DecidableEq γ] (B : Square γ)

def Linear (f : Nat → Nat) := ∃ c, ∀ n : Nat, 0 < n → f n ≤ c*n
namespace Linear
variable {f g : Nat → Nat}
theorem base : Linear (fun n => n) := ⟨1,by simp⟩
theorem const (a : Nat) : Linear (fun _ => a) :=
  ⟨a,fun n h => by simpa using Nat.mul_le_mul_left a (show 1 ≤ n from h)⟩
theorem add (a : Linear f) (b : Linear g) : Linear (fun n => f n + g n) := by
  obtain ⟨u,h⟩ := a; obtain ⟨v,k⟩ := b
  exact ⟨u+v,fun n p => by rw [Nat.add_mul]; exact Nat.add_le_add (h n p) (k n p)⟩
theorem left (u : Nat) (a : Linear f) : Linear (fun n => u*f n) := by
  obtain ⟨v,h⟩ := a
  exact ⟨u*v,fun n p => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (h n p)⟩
theorem right (u : Nat) (a : Linear f) : Linear (fun n => f n*u) := by
  simpa only [Nat.mul_comm u] using left u a
end Linear

def estimate (t : Nat) (m : Nat) : Nat → Nat
 | 0 => formulaSize t m
 | d+1 => charge m d (cap t)

theorem estimate_linear (t d) : Linear (fun m => estimate t m d) := by
  cases d
  · simp only [estimate,formulaSize,templateCost,answerCost,cellCost]
    with_reducible repeat' first | exact Linear.base | exact Linear.const _ | apply Linear.add | apply Linear.left | apply Linear.right
  · simp only [estimate,charge,budget,bound]
    with_reducible repeat' first | exact Linear.base | exact Linear.const _ | apply Linear.add | apply Linear.left | apply Linear.right

theorem fixed_tiles (t d : Nat) : ∃ c, ∀ {γ : Type} [DecidableEq γ] (B : Square γ),
    B.tiles.length = t → ∀ m, 0 < m → (emit B m d).len ≤ c*m := by
  obtain ⟨c,u⟩ := estimate_linear t d
  refine ⟨c,?_⟩
  intro γ _ B e m h
  subst t
  refine Nat.le_trans ?_ (u m h)
  cases d with
  | zero => rw [emit,Writer.number,re_len]; exact (B.size_bound m).2
  | succ d =>
    rw [emit,Writer.number,re_len]
    simp only [estimate]
    apply Nat.le_trans (measure B m d).2
    have := mass_cost B d
    unfold charge
    with_reducible repeat' first | exact Nat.le_refl _ | assumption | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem name_bits {α : Type} [DecidableEq α] (a : F α) (l : List α) {k} (e : l.length < 2^k) :
    (Input.bits (a.rename (fun x => Writer.find x l))).length ≤ (2*k+4)*a.len := by
  induction a with
  | atom x =>
    have := Input.digit_bound k (Nat.lt_of_le_of_lt (Writer.find_le x l) e)
    simp only [rename,Input.bits,len,List.length_cons,Nat.mul_one]; omega
  | _ =>
    simp only [rename,Input.bits,len,List.length_cons,List.length_append,List.length_nil,
      Nat.mul_add,Nat.mul_one]; omega

theorem bits {α : Type} [DecidableEq α] (a : F α) {c m} (e : a.len ≤ c*m) :
    (Input.bits (Writer.number a)).length ≤ (2*c+2*m.log2+6)*(c*m) := by
  have t : (Writer.names a).length < 2^(c+(m.log2+1)) := by
    rw [Nat.pow_add]
    refine Nat.lt_of_le_of_lt (Nat.le_trans (Writer.count a) e) ?_
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right m (Nat.le_of_lt Nat.lt_two_pow_self))
      (Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.two_pow_pos _))
  have g := name_bits a _ t
  exact Nat.le_trans g (Nat.mul_le_mul (by omega) e)

theorem fixed_bits (t d : Nat) : ∃ c, ∀ {γ : Type} [DecidableEq γ] (B : Square γ),
    B.tiles.length = t → ∀ m, 0 < m →
      (Input.bits (emit B m d)).length ≤ (2*c+2*m.log2+6)*(c*m) := by
  obtain ⟨c,g⟩ := fixed_tiles t d
  refine ⟨c,?_⟩
  intro γ _ B e m h
  have u := g B e m h
  cases d <;> rw [emit] at u ⊢ <;> rw [Writer.number,re_len] at u <;> exact bits _ u

theorem extraction {m d : Nat} (h : 0 < m) (M : Model (Var A)) (x : M.W)
    (f : ¬ M.sat (sentence B m d) x) :
    B.wins (width m (d+1)) ∧ ∃ l : List M.W, l.length = 2^(size (N m d)*size (N m d)) ∧
      l.Pairwise (Play.Inc M) ∧ ∀ y ∈ l, M.le x y := by
  obtain ⟨y,e,g,w⟩ := fail_imp f
  obtain ⟨a,l,s,u⟩ := simultaneous h (legal B d) g w
  obtain ⟨k,ys,t,r,b⟩ := winning (duties u) s
  rw [show size (N m d+N m d) = size (N m d)*size (N m d) from Nat.pow_add ..] at t
  exact ⟨(B.win_iff (positive m d)).mpr k,ys,t,r,fun z p => M.trans (M.trans e l) (b z p)⟩
end IK.Rank.Board
