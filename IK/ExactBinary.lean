import IK.ExactSize
import IK.ResourceWriter
/-! Passage to binary formulas. Renaming commutes with the finite
modal test, including the stock computed from the renamed formula. -/
namespace IK.Exact
open F Round Resource.Writer Resource.Input
variable {α β : Type}

theorem rename_sharp (a : F α) (f : α → β) :
    (sharp a).rename (F.rename f) = sharp (a.rename f) := by
  induction a <;> simp [sharp,rename, *]
theorem rename_rule (a : F α) (b : Bool) (f : α → β) :
    (rule b a).rename (F.rename f) = rule b (a.rename f) := by
  cases a <;> cases b <;> simp [rule,iffF,top,rename,rename_sharp]
theorem rename_delta (l : List (F α)) (b : Bool) (f : α → β) :
    (delta b l).rename (F.rename f) = delta b (l.map (F.rename f)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (conj (rule b a) (delta b l)).rename _ =
      conj (rule b (a.rename f)) (delta b (l.map (F.rename f)))
    rw [rename,rename_rule,ih]
theorem rename_theta (u : F α) (r) (g : α → β) :
    (theta u r).rename g = theta (u.rename g) r := by
  induction r <;> simp [theta,rename,top, *]
theorem rename_subs (a : F α) (f : α → β) :
    a.subs.map (F.rename f) = (a.rename f).subs := by
  induction a <;> simp [subs,rename, *]

theorem rename_success {a : F α} {b : Bool} {r} (f : α → β)
    (e : Succeeds b a.subs a r) :
    Succeeds b (a.rename f).subs (a.rename f) r := by
  intro N _ w
  have t := (IPC.rename_sat N (F.rename f) (test b a.subs a r) w).mpr
    (e (IPC.view N _) trivial w)
  rw [test,rename,rename_sharp,rename_theta,rename_delta,rename_subs] at t
  exact t

def decode [DecidableEq α] (d : α) (l : List α) (i : Nat) := (l[i]?).getD d
theorem recover [DecidableEq α] (d : α) (a : F α) (l : List α) (e : names a ⊆ l) :
    (a.rename (fun x => Resource.Writer.find x l)).rename (decode d l) = a := by
  induction a with
  | atom x =>
    have u := find_at (e (show x ∈ names (.atom x) from List.mem_cons_self))
    simp [rename,decode,u]
  | bot => rfl
  | box a h | dia a h => simp [rename,h e]
  | conj a b i j | disj a b i j | impl a b i j =>
    have p : names a ⊆ l := fun _ h => e (List.mem_append.mpr (.inl h))
    have q : names b ⊆ l := fun _ h => e (List.mem_append.mpr (.inr h))
    simp [rename,i p,j q]

theorem number_iff [DecidableEq α] (d : α) (a : F α) (b : Bool) (r) :
    Succeeds b (number a).subs (number a) r ↔ Succeeds b a.subs a r := by
  refine ⟨?_,rename_success _⟩
  intro e
  have u := rename_success (decode d (names a)) e
  have v : (number a).rename (decode d (names a)) = a :=
    recover d a _ (fun _ z => z)
  rwa [v] at u

theorem bits_estimate [DecidableEq α] (l : List α) (a : F α) (i : Nat) (m : l.length < 2^i) :
    (bits (a.rename (fun x => Resource.Writer.find x l))).length ≤ (4+2*i)*a.len := by
  induction a with
  | atom x =>
    have u := digit_bound i (Nat.lt_of_le_of_lt (find_le x l) m)
    simp only [rename,len,bits,List.length_cons,Nat.mul_one]; omega
  | _ =>
    simp only [rename,len,bits,List.length_cons,List.length_append,List.length_nil,
      Nat.mul_add,Nat.mul_one]
    omega

theorem stock_length (a : F α) : a.subs.length = a.len := by
  induction a <;> simp [subs,len, *] <;> omega
theorem distinct_length [DecidableEq α] {l s : List α} (e : l ⊆ s) (d : l.Nodup) :
    l.length ≤ s.length := by
  induction l generalizing s with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp d
    have m := e (List.mem_cons_self (a:=a))
    have t : l ⊆ s.erase a := by
      intro b h
      rw [List.mem_erase_of_ne (by intro eq; exact u (eq ▸ h) : b ≠ a)]
      exact e (List.mem_cons_of_mem _ h)
    have z := ih t v
    rw [List.length_erase_of_mem m] at z
    have := List.length_pos_of_mem m
    simp only [List.length_cons]; omega

def binary (n : Nat) := number (psi n)
theorem symbol_bound (n : Nat) : (binary n).len ≤ 12000+6400*n := by
  have t (a : F A) (f : A → Nat) : (a.rename f).len = a.len := by
    induction a <;> simp [rename,len, *]
  rw [binary,Resource.Writer.number,t]; exact length n

theorem bit_bound (n : Nat) : (bits (binary n)).length ≤
    (4+2*(n.log2+16))*(12000+6400*n) := by
  have l : n < 2^(n.log2+1) := Nat.lt_log2_self
  have v : (names (psi n)).length < 2^(n.log2+16) := by
    have a := count (psi n); have b := length n
    rw [show n.log2+16 = n.log2+1+15 by omega,Nat.pow_add]; omega
  exact Nat.le_trans (bits_estimate _ _ _ v) (Nat.mul_le_mul_left _ (length n))

theorem binary_rounds {n : Nat} (hn : 0 < n) (r) :
    IPC.Ent (Established.stage true (binary n).subs r) (sharp (binary n)) ↔
      2^(2^n)+n-1 ≤ r := by
  rw [←exact_rounds hn r,Established.unrolling _ _ _ (md_sharp _),
    Established.unrolling _ _ _ (md_sharp _)]
  exact number_iff A.machine _ true r

/-- Appendix C.1, with explicit symbol, stock and binary input bounds. -/
theorem family {n : Nat} (hn : 0 < n) :
    ∃ a : F Nat, a.md = 2 ∧ a.len ≤ 12000+6400*n ∧
      (∀ s : List (F Nat), s ⊆ a.subs → s.Nodup → s.length ≤ 12000+6400*n) ∧
      (bits a).length ≤ (4+2*(n.log2+16))*(12000+6400*n) ∧ Valid .k4 a ∧
      ∀ r, IPC.Ent (Established.stage true a.subs r) (sharp a) ↔ 2^(2^n)+n-1 ≤ r := by
  refine ⟨binary n,(Resource.Writer.depth _).trans (Exact.depth _),symbol_bound n,
    ?_,bit_bound n,(Resource.Writer.valid _ _).mpr (Exact.valid hn),binary_rounds hn⟩
  intro s e d
  exact Nat.le_trans (distinct_length e d)
    (Nat.le_trans (Nat.le_of_eq (stock_length _)) (symbol_bound n))
end IK.Exact
