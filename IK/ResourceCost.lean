import IK.Stream
import IK.SharedDefs
/-! Instrumented diagram search. A scan is deterministic and visits the
whole list. A Boolean guard may skip a branch. Time adds, peak auxiliary
storage takes a maximum with a charge for the retained continuation.
The input is a numbered subformula table. Reading a constructor, child
index, depth, label bit or list link counts as one word operation.
All references into that table are shared. -/
namespace IK.Resource
open Profiles Diagram
variable {α β : Type} {k t p : Nat}

structure Probe where
  ans : Bool
  ticks : Nat
  peak : Nat
deriving Repr

namespace Probe
def atom (b : Bool) : Probe := ⟨b,1,1⟩
def neg (a : Probe) : Probe := ⟨!a.ans, a.ticks+1, a.peak+1⟩
def both (a b : Probe) : Probe :=
  ⟨a.ans && b.ans, a.ticks+b.ticks+1, max a.peak b.peak + 1⟩
def alt (a b : Probe) : Probe :=
  ⟨a.ans || b.ans, a.ticks+b.ticks+1, max a.peak b.peak + 1⟩
def thenDo (b : Bool) (a : Unit → Probe) : Probe :=
  if b then let c := a (); ⟨c.ans,c.ticks+1,c.peak+1⟩ else atom false
def hold (n : Nat) (a : Probe) : Probe := ⟨a.ans, a.ticks+n, a.peak+n⟩
def every : List α → (α → Probe) → Probe
  | [],_ => atom true
  | x::l,f => both (f x) (every l f)
def some : List α → (α → Probe) → Probe
  | [],_ => atom false
  | x::l,f => alt (f x) (some l f)

@[simp] theorem ans_atom (b : Bool) : (atom b).ans = b := rfl
@[simp] theorem ans_neg (a : Probe) : (neg a).ans = !a.ans := rfl
@[simp] theorem ans_both (a b : Probe) : (both a b).ans = (a.ans && b.ans) := rfl
@[simp] theorem ans_alt (a b : Probe) : (alt a b).ans = (a.ans || b.ans) := rfl
@[simp] theorem ans_then (b : Bool) (a : Unit → Probe) :
    (thenDo b a).ans = (b && (a ()).ans) := by cases b <;> rfl
@[simp] theorem ans_hold (n : Nat) (a : Probe) : (hold n a).ans = a.ans := rfl
@[simp] theorem ans_every (l : List α) (f : α → Probe) :
    (every l f).ans = true ↔ ∀ x ∈ l, (f x).ans = true := by
  induction l <;> simp [every, *]
@[simp] theorem ans_some (l : List α) (f : α → Probe) :
    (some l f).ans = true ↔ ∃ x ∈ l, (f x).ans = true := by
  induction l <;> simp [some, *]

def T (l : List α) (t : Nat) := l.length * (t+1) + 1

theorem every_time {l : List α} {f : α → Probe} (h : ∀ a ∈ l, (f a).ticks ≤ t) :
    (every l f).ticks ≤ T l t := by
  induction l with
  | nil => simp [every,some,atom,T]
  | cons a l ih =>
    have u := ih (fun x m => h _ (List.mem_cons_of_mem _ m))
    have v := h a List.mem_cons_self
    simp only [T,every,both,List.length_cons,Nat.succ_mul] at u ⊢
    omega
theorem some_time {l : List α} {f : α → Probe} (h : ∀ a ∈ l, (f a).ticks ≤ t) :
    (some l f).ticks ≤ T l t := by
  induction l with
  | nil => simp [every,some,atom,T]
  | cons a l ih =>
    have u := ih (fun x m => h _ (List.mem_cons_of_mem _ m))
    have v := h a List.mem_cons_self
    simp only [T,some,alt,List.length_cons,Nat.succ_mul] at u ⊢
    omega
theorem every_space {l : List α} {f : α → Probe} (h : ∀ a ∈ l, (f a).peak ≤ p) :
    (every l f).peak ≤ p+l.length+1 := by
  induction l with
  | nil => simp [every,atom]
  | cons a l ih =>
    have u := ih (fun x m => h _ (List.mem_cons_of_mem _ m))
    have v := h a List.mem_cons_self
    simp only [every,both,List.length_cons]; omega
theorem some_space {l : List α} {f : α → Probe} (h : ∀ a ∈ l, (f a).peak ≤ p) :
    (some l f).peak ≤ p+l.length+1 := by
  induction l with
  | nil => simp [some,atom]
  | cons a l ih =>
    have u := ih (fun x m => h _ (List.mem_cons_of_mem _ m))
    have v := h a List.mem_cons_self
    simp only [some,alt,List.length_cons]; omega

/-- Either resource can be bounded by a common work majorant on
a fragment which does not make recursive class calls. -/
def load (a : Probe) := max a.ticks a.peak
theorem some_load {l : List α} {f : α → Probe} (h : ∀ a ∈ l, (f a).load ≤ t) :
    (some l f).load ≤ T l t := by
  induction l with
  | nil => simp [load,every,some,atom,T]
  | cons a l ih =>
    have u := ih (fun x m => h _ (List.mem_cons_of_mem _ m))
    have v := h a List.mem_cons_self
    simp only [load,T,some,alt,List.length_cons,Nat.succ_mul] at u v ⊢
    omega
theorem every_load {l : List α} {f : α → Probe} (h : ∀ a ∈ l, (f a).load ≤ t) :
    (every l f).load ≤ T l t := by
  induction l with
  | nil => simp [load,every,some,atom,T]
  | cons a l ih =>
    have u := ih (fun x m => h _ (List.mem_cons_of_mem _ m))
    have v := h a List.mem_cons_self
    simp only [load,T,every,both,List.length_cons,Nat.succ_mul] at u v ⊢
    omega
theorem time {x : Probe} (h : x.load ≤ t) : x.ticks ≤ t := (Nat.max_le.mp h).1
theorem space {x : Probe} (h : x.load ≤ t) : x.peak ≤ t := (Nat.max_le.mp h).2
theorem timed {l : List α} {n} (h : l.length ≤ n) (k) :
    T l k ≤ n*(k+1)+1 := Nat.succ_le_succ (Nat.mul_le_mul_right _ h)

end Probe

/-- Closure rules used to absorb fixed polynomials into the tower.
The exponent only depends on the program, not the table or depth. -/
def Polynomial (f : Nat → Nat) := ∃ k, ∀ n : Nat, 2 ≤ n → f n ≤ n^k
namespace Polynomial
variable {f g : Nat → Nat}
theorem base : Polynomial (fun n => n) := ⟨1,by simp⟩
theorem const (a : Nat) : Polynomial (fun _ => a) :=
  ⟨a,fun _ h => Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=a)))
    (Nat.pow_le_pow_left h a)⟩
theorem mul (a : Polynomial f) (b : Polynomial g) : Polynomial (fun n => f n * g n) := by
  obtain ⟨i,s⟩ := a; obtain ⟨j,t⟩ := b
  exact ⟨i+j,fun n h => by rw [Nat.pow_add]; exact Nat.mul_le_mul (s n h) (t n h)⟩
theorem add (a : Polynomial f) (b : Polynomial g) : Polynomial (fun n => f n + g n) := by
  obtain ⟨i,s⟩ := a; obtain ⟨j,t⟩ := b
  refine ⟨max i j + 1,fun n h => ?_⟩
  have x := Nat.le_trans (s n h) (Nat.pow_le_pow_right (by omega) (Nat.le_max_left i j))
  have y := Nat.le_trans (t n h) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right i j))
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.add_le_add x y)
    (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ h)
theorem power (a : Polynomial f) (k : Nat) : Polynomial (fun n => f n ^ k) := by
  obtain ⟨i,s⟩ := a
  exact ⟨i*k,fun n h => by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (s n h) _⟩
end Polynomial

end IK.Resource
