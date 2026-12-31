import IK.ResourceStock
/-! Width, class-height and table parameters computed before the
streaming search. Positive-depth rows store only the previous diagram
count. In particular no counter of length T_d is allocated. -/
namespace IK.Resource
open Profiles Diagram Probe
variable {n d i B : Nat}

structure Row where
  capacity : Nat
  bucket : Nat
  calls : Nat
deriving Repr, DecidableEq

def row (n : Nat) : Nat → Row
 | 0 => ⟨0,1,n+1⟩
 | i+1 =>
   let p := row n i
   let c := 2^(n+p.capacity)
   ⟨c,c*p.bucket+1,n+c+1⟩

theorem row_spec (n d) :
    (row n d).capacity = (match d with | 0 => 0 | i+1 => cards n i) ∧
    (row n d).bucket = slots n d ∧ (row n d).calls = heightCap n d + 1 := by
  induction d with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ i ih =>
    have e : 2^(n+(row n i).capacity) = cards n i := by
      rw [ih.1]; cases i <;> rfl
    simp only [row,e,ih.2.1,slots_step,heightCap,and_self]

def width (r : Row) := r.capacity+1+(r.bucket+1)+(r.calls+1)
def control (n : Nat) : Nat → List Row
 | 0 => [row n 0]
 | i+1 => row n (i+1)::control n i

theorem row_bound (n d i : Nat) (u : i ≤ d) :
    width (row n i) ≤ 3*tower (n+3) d + 3 := by
  have cap := (tower_cap n d).lower u
  have cap' : heightCap n i + 1 ≤ tower (n+3) d := by
    cases i with
    | zero => exact Nat.le_trans (Nat.le_succ _) cap.width
    | succ i =>
      have e : tower (n+3) (i+1) ≤ tower (n+3) d := by
        clear cap
        induction u with
        | refl => exact Nat.le_refl _
        | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)
      exact Nat.le_trans (basic _ _).2.1 e
  have t := cap.count
  unfold width
  rw [(row_spec ..).1,(row_spec ..).2.1,(row_spec ..).2.2]
  cases i with
  | zero => simp only; omega
  | succ i => have := cards_slot n i; simp only; omega

def setupSpace (n d) := ((control n d).map width).sum + 12*tower (n+3) d + 16
def setupFee (B : Nat) := B*(3*B+3)+12*B+16

theorem setup_bound (n d) : setupSpace n d ≤ setupFee (tower (n+3) d) := by
  have e (k) (u : k ≤ d) :
      ((control n k).map width).sum ≤ (k+1)*(3*tower (n+3) d+3) := by
    induction k with
    | zero => simpa [control] using row_bound n d 0 u
    | succ k ih =>
      rw [control,List.map_cons,List.sum_cons,Nat.succ_mul (k+1),Nat.add_comm]
      exact Nat.add_le_add (ih (by omega)) (row_bound _ _ _ u)
  have f := Nat.mul_le_mul_right (3*tower (n+3) d+3) (tower_cap n d).depth
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_trans (e _ (Nat.le_refl _)) f) _) _

theorem tower_mono {n m : Nat} (e : n ≤ m) (d) : tower n d ≤ tower m d :=
  tower_gap n m 0 d e
theorem level_mono (n : Nat) (e : i ≤ d) : tower n i ≤ tower n d := by
  induction e with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)
theorem floor (n d) : n+3 ≤ tower (n+3) d :=
  level_mono (n+3) (Nat.zero_le _)

namespace Input

def wide (s : List Bool) := s.length + 3
def frontFee (n : Nat) := (n+1)*price n + stockFee n + (n+1)*(n+1)*(3*n+9) + 10
def pre (s : List Bool) := (read s).steps + (s.length+1)*(s.length+1)*(3*s.length+9) + 10

theorem pre_bound {s : List Bool} (k) (e : k ≤ stockFee s.length) :
    pre s + k ≤ frontFee s.length := by
  have t := parse_any s.length s.length s (Nat.le_refl _)
  unfold pre frontFee read
  omega

theorem small_input (a : Formula) : (Shared.stock a).length ≤ (bits a).length := by
  have r := Shared.minimal a a.subs (fun _ m => m)
  rw [sub_count] at r
  exact Nat.le_trans r (size a)

theorem table_depth (a : Formula) : a.md ≤ (bits a).length :=
  Nat.le_trans (depth_len a) (size a)

theorem depth_stock (a : Formula) : a.md < (Shared.stock a).length := by
  have lower (x y : Formula) (h : x ∈ y.subs) (z : x.len < y.len) :
      (Shared.stock x).length < (Shared.stock y).length := by
    have e : y ∉ Shared.stock x := by
      intro k
      have t := (Shared.mem ..).mp k
      have l : ∀ a b : Formula, b ∈ a.subs → b.len ≤ a.len := by
        intro a b g
        clear t k
        induction a with
        | atom | bot => obtain rfl := List.mem_singleton.mp g; exact Nat.le_refl _
        | box _ ih | dia _ ih =>
          rcases List.mem_cons.mp g with rfl|v
          · exact Nat.le_refl _
          · have := ih v; simp only [F.len]; omega
        | conj _ _ i j | disj _ _ i j | impl _ _ i j =>
          rcases List.mem_append.mp g with g|v
          · rcases List.mem_cons.mp g with rfl|w
            · exact Nat.le_refl _
            · have := i w; simp only [F.len]; omega
          · have := j v; simp only [F.len]; omega
      exact Nat.not_lt_of_ge (l x y t) z
    have u : (y::Shared.stock x).Nodup := List.nodup_cons.mpr ⟨e,Shared.once _⟩
    have g : y::Shared.stock x ⊆ Shared.stock y := by
      intro b t
      apply (Shared.mem ..).mpr
      rcases List.mem_cons.mp t with rfl|v
      · exact F.mem_subs _
      · exact subs_nested h ((Shared.mem ..).mp v)
    exact Diagram.nodup_le u g
  induction a with
  | atom x =>
    have h := (stock_input (F.atom x)).1 (F.mem_subs _)
    exact List.length_pos_of_mem h
  | bot =>
    have h := (stock_input (F.bot : Formula)).1 (F.mem_subs _)
    exact List.length_pos_of_mem h
  | conj x y l r | disj x y l r | impl x y l r =>
    simp only [F.md,Nat.max_lt]
    constructor
    · exact Nat.lt_trans l (lower _ _ (by simp [F.subs,F.mem_subs]) (by simp [F.len]; omega))
    · exact Nat.lt_trans r (lower _ _ (by simp [F.subs,F.mem_subs]) (by simp [F.len]; omega))
  | box x v | dia x v =>
    simp only [F.md]
    exact Nat.lt_of_le_of_lt v (lower _ _ (by simp [F.subs,F.mem_subs]) (by simp [F.len]))
end Input
end IK.Resource
