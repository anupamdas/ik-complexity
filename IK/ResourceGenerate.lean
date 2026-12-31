import IK.ResourcePass
/-! Construction of the initial diagram table. Subtrees are shared by
reference. Consing a head onto a subset uses one extra link. The list
of child subsets is built once, outside the label loop. -/
namespace IK.Resource
open Profiles Diagram Probe
variable {α β γ : Type} {S : List (F α)} {p q : Code α} {i d B : Nat}

structure Batch (α : Type) where
  out : List α
  ticks : Nat

def sublists : List α → Batch (List α)
 | [] => ⟨[[]],1⟩
 | a::l =>
   let t := sublists l
   ⟨t.out ++ t.out.map (a :: ·),t.ticks + 6*t.out.length + 2⟩

@[simp] theorem sublists_out (l : List α) : (sublists l).out = subsets l := by
  induction l <;> simp [sublists,subsets, *]

theorem sublists_time (l : List α) : (sublists l).ticks ≤ 8*2^l.length := by
  induction l with
  | nil => simp [sublists]
  | cons a t ih =>
    rw [sublists,List.length_cons,Nat.pow_succ]
    simp only [sublists_out,subset_length]
    have := Nat.one_le_two_pow (n:=t.length)
    omega

def tables (S : List (F α)) : Nat → Batch (Code α)
 | 0 => let r := sublists S
        ⟨r.out.map (fun x => .node x []), r.ticks + 4*r.out.length + 1⟩
 | i+1 =>
   let prior := tables S i
   let r := sublists S
   let s := sublists prior.out
   ⟨cross Code.node r.out s.out,
     prior.ticks+r.ticks+s.ticks+8*(r.out.length*s.out.length)+4*r.out.length+4⟩

@[simp] theorem tables_out (S : List (F α)) (i) : (tables S i).out = codes S i := by
  induction i <;> simp [tables,codes, *]

theorem tables_time (S : List (F α)) (i) :
    (tables S i).ticks ≤ (i+1)*(32*cards S.length i) := by
  induction i with
  | zero =>
    simp only [tables,sublists_out,subset_length,cards,Nat.one_mul]
    have := sublists_time S
    have := Nat.one_le_two_pow (n:=S.length)
    omega
  | succ i ih =>
    have p := sublists_time S
    have q := sublists_time (tables S i).out
    rw [tables_out,count_codes] at q
    have e := Nat.mul_le_mul_left (i+1) (Nat.mul_le_mul_left 32
      (cards_mono S.length (Nat.le_succ i)))
    change (i+1)*(32*cards S.length i) ≤ (i+1)*(32*cards S.length (i+1)) at e
    have u : 2^S.length ≤ cards S.length (i+1) :=
      cards_mono _ (Nat.zero_le _)
    have v : 2^(cards S.length i) ≤ cards S.length (i+1) := by
      rw [cards]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have w : 2^S.length * 2^(cards S.length i) = cards S.length (i+1) := by
      rw [← Nat.pow_add]; rfl
    have z := cards_pos S.length (i+1)
    rw [tables,Nat.succ_mul (i+1)]
    simp only [sublists_out,subset_length,tables_out,count_codes,w]
    omega

def filterCost (f : α → Probe) : List α → Batch α
 | [] => ⟨[],1⟩
 | a::l =>
    let w := f a
    let r := filterCost f l
    ⟨if w.ans then a::r.out else r.out, r.ticks+w.ticks+3⟩

theorem filter_eq (f : α → Probe) (l : List α) :
    (filterCost f l).out = l.filter (fun x => (f x).ans) := by
  induction l <;> simp [filterCost,List.filter_cons, *]

theorem filter_time {f : α → Probe} {l : List α} {k : Nat}
    (h : ∀ a ∈ l, (f a).ticks ≤ k) :
    (filterCost f l).ticks ≤ l.length*(k+3)+1 := by
  induction l with
  | nil => simp [filterCost]
  | cons a l ih =>
    have t := ih (fun x m => h _ (List.mem_cons_of_mem _ m))
    have v := h a List.mem_cons_self
    simp only [filterCost,List.length_cons,Nat.succ_mul]; omega

variable [DecidableEq α]

def sieve (S : List (F α)) (d : Nat) : Nat → Batch (Code α)
 | 0 => tables S d
 | k+1 =>
    let r := sieve S d k
    let u := filterCost (test S d (some r.out)) r.out
    ⟨u.out,r.ticks + u.ticks+1⟩

@[simp] theorem sieve_out (S : List (F α)) (d k) : (sieve S d k).out = elim S d k := by
  induction k with
  | zero => exact tables_out ..
  | succ k ih =>
    simp only [sieve,filter_eq,ih,elim,sweep]
    apply List.filter_congr; intro x _
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
    exact test_spec (fun _ => ans_some ..)

theorem sieve_invar (S : List (F α)) (d k) :
    (sieve S d k).out.length ≤ cards S.length d ∧
     ∀ q ∈ (sieve S d k).out, Small S.length d q := by
  induction k with
  | zero => rw [sieve,tables_out,count_codes]; exact ⟨Nat.le_refl _,fun _ => code_small⟩
  | succ k ih =>
    rw [sieve]
    simp only [filter_eq]
    exact ⟨Nat.le_trans (List.length_filter_le _ _) ih.1,fun _ e => ih.2 _ (List.mem_filter.mp e).1⟩

def solve (S : List (F α)) (d : Nat) (a : F α) : Probe :=
  let r := sieve S d (cards S.length d + 1)
  let t := every r.out (fun p => bit p a)
  hold r.ticks t

theorem solve_spec (a : F α) (h : a.subs ⊆ S) (cl : Stock S) (m : a.md ≤ d) :
    (solve S d a).ans = true ↔ Valid .k a := by
  simp only [solve,ans_hold,ans_every,sieve_out,bit,ans_atom,decide_eq_true_eq]
  have z := elimination a h cl m
  constructor
  · intro g
    apply Classical.byContradiction
    intro v
    obtain ⟨c,e,f⟩ := z.mp v
    exact f (g c e)
  · intro v c e
    exact Classical.byContradiction fun t => z.mpr ⟨c,e,t⟩ v
end IK.Resource
