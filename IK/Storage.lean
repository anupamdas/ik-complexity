import IK.Blocks
/-! Exact resource arithmetic for class-local certificates.
A label has one bit per stock entry. Each node costs two delimiters.
Only the lists on the recursion stack are charged in stack_size. -/
namespace IK.Diagram
open Profiles
variable {α β : Type} {S : List (F α)} {p : Code α} {i d k n : Nat}

def nodes : Nat → Code α → Nat
 | 0,_ => 1
 | i+1,p => ((kids p).map (nodes i)).sum + 1

theorem sum_cap {f : β → Nat} {s : List β} (h : ∀ a ∈ s, f a ≤ k) :
    (s.map f).sum ≤ s.length * k := by
  induction s with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun x m => h _ (List.mem_cons_of_mem _ m))) (h a List.mem_cons_self)

theorem slots_step (n i : Nat) :
    slots n (i+1) = cards n i * slots n i + 1 := by
  cases i <;> simp [slots,runs,Nat.mul_comm]

theorem node_bound (g : Good S i p) : nodes i p ≤ slots S.length i := by
  induction i generalizing p with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [nodes,slots_step]
    have cap := sibling_bound g.2 g.1
    have gr (c) (m : c ∈ kids p) : Shape i true c := by
      cases g.2 with
      | plain _ _ _ all => exact mark (all c m)
      | marked _ h _ all _ =>
        rcases List.mem_cons.mp m with rfl|e
        · exact h
        · exact mark (all c e)
    exact Nat.succ_le_succ (Nat.le_trans
      (sum_cap (fun a m => ih ⟨g.1.2 a m,gr a m⟩)) (Nat.mul_le_mul_right _ cap))

def frameBits (n d : Nat) (l : List (Code α)) :=
  (l.map fun c => nodes d c * (n+2)).sum

def charged (S : List (F α)) (d : Nat) (l : List (Code α)) :=
  l.length ≤ slots S.length d ∧ ∀ p ∈ l, Good S d p

theorem frame_size {l : List (Code α)} (h : charged S d l) :
    frameBits S.length d l ≤ slots S.length d * (slots S.length d * (S.length+2)) :=
  Nat.le_trans (sum_cap (fun p m => Nat.mul_le_mul_right _ (node_bound (h.2 p m))))
    (Nat.mul_le_mul_right _ h.1)

theorem basic (n d : Nat) :
    slots n d ≤ tower (n+3) d ∧ heightCap n d + 1 ≤ tower (n+3) d ∧ n+2 ≤ tower (n+3) d := by
  cases d with
  | zero => simp [slots,heightCap,tower]
  | succ i =>
    have := runs_bound n i
    have := cards_le_runs n i
    rw [slots,heightCap]
    omega

theorem stack_size {l : List (List (Code α))} (h : ∀ a ∈ l, charged S d a)
    (lim : l.length ≤ heightCap S.length d + 1) :
    (l.map (frameBits S.length d)).sum ≤ (tower (S.length+3) d)^4 := by
  obtain ⟨a,b,c⟩ := basic S.length d
  refine Nat.le_trans (sum_cap (fun x m => frame_size (h x m))) ?_
  have e := Nat.mul_le_mul (Nat.le_trans lim b) (Nat.mul_le_mul a (Nat.mul_le_mul a c))
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] using e

theorem tower_gap (n m k i : Nat) (g : n + k ≤ m) :
    tower n i + k ≤ tower m i := by
  induction i with
  | zero => exact g
  | succ i ih =>
    rw [tower,tower]
    refine Nat.le_trans ?_ (Nat.pow_le_pow_right (n:=2) (by decide) ih)
    rw [Nat.pow_add]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=k)))
    rw [Nat.mul_succ]
    have := Nat.mul_le_mul_right k (Nat.one_le_two_pow (n:=tower n i))
    omega

theorem tower_scale (n k i : Nat) :
    tower n i * k ≤ tower ((n+1)*(k+1)) i := by
  cases i with
  | zero =>
    simp only [tower,Nat.succ_mul,Nat.mul_succ]
    omega
  | succ i =>
    rw [tower,tower]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_two_pow_self (n:=k)))) ?_
    rw [← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    exact tower_gap _ _ _ _ (by rw [Nat.succ_mul,Nat.mul_succ]; omega)

theorem absorb (n k i : Nat) :
    (tower n (i+1))^k ≤ tower ((n+1)*(k+1)) (i+1) := by
  rw [tower,tower,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (tower_scale n k i)

theorem positive_depth_stack {l : List (List (Code α))} (h : ∀ a ∈ l, charged S (d+1) a)
    (lim : l.length ≤ heightCap S.length (d+1) + 1) :
    (l.map (frameBits S.length (d+1))).sum ≤ tower ((S.length+4)*5) (d+1) :=
  Nat.le_trans (stack_size h lim) (absorb _ _ _)
end IK.Diagram
