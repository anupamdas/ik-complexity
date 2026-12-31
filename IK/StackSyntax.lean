import IK.ResourceRoute
/-!
A finite imperative language on named bit stacks. Every instruction
consumes one transition. A loop pops the tested bit before running
its selected branch, and exits when its stack is empty. A branch may
push onto any stack, so termination must be established separately.
-/
namespace IK.Resource.Stack.Code
abbrev Mem := Store Nat

inductive Op where
  | skip
  | push (r : Nat) (b : Bool)
  | seq (a b : Op)
  | loop (r : Nat) (zero one : Op)
deriving DecidableEq, Repr

def branch (a b : Op) (x : Bool) := if x then b else a

def set (s : Mem) (i : Nat) (w : Word) : Mem := fun r => if r = i then w else s r

variable {i j : Nat} {s y z : Mem} {a b : Op} {t u v : Nat} {w : Word}
@[simp] theorem here (s : Mem) (i w) : set s i w i = w := by simp [set]
@[simp] theorem away (h : j ≠ i) : set s i w j = s j := if_neg h
@[simp] theorem same (s : Mem) (i) : set s i (s i) = s := by
  funext r; by_cases e : r = i <;> simp [e]
@[simp] theorem overwrite (s : Mem) (i w v) : set (set s i w) i v = set s i v := by
  funext r; by_cases e : r = i <;> simp [e]
theorem commute (e : i ≠ j) (s : Mem) (w v) :
    set (set s i w) j v = set (set s j v) i w := by
  funext r; by_cases a : r = i
  · simp [a,e]
  · simp [a,set]

inductive Run : Op → Mem → Nat → Mem → Prop
 | skip (s) : Run .skip s 1 s
 | push (s r b) : Run (.push r b) s 1 (set s r (b::s r))
 | seq {a b s x y t u} (p : Run a s t x) (q : Run b x u y) :
    Run (.seq a b) s (1+t+u) y
 | empty {s r a b} (h : s r = []) : Run (.loop r a b) s 1 s
 | more {s r a b c w x y t u} (h : s r = c::w)
     (p : Run (branch a b c) (set s r w) t x) (q : Run (.loop r a b) x u y) :
    Run (.loop r a b) s (1+t+u) y

theorem Run.growth (h : Run a s t y) (i) : (y i).length ≤ (s i).length+t := by
  induction h with
  | skip | empty => omega
  | push s r b =>
    by_cases e : i = r
    · simp [e]
    · simp [e]
  | seq _ _ p q => omega
  | @more s r a b c w x y t u h _ _ p q =>
    by_cases e : i = r
    · simp only [e,here,h,List.length_cons] at *; omega
    · rw [away e] at p; omega

/-- Bounded evaluation, used for composing upper bounds. -/
def Cost (a : Op) (s : Mem) (t : Nat) (y : Mem) := ∃ k, Run a s k y ∧ k ≤ t

namespace Cost
theorem grow (h : Cost a s t y) (i) : (y i).length ≤ (s i).length+t := by
  obtain ⟨_,r,e⟩ := h
  exact Nat.le_trans (r.growth _) (Nat.add_le_add_left e _)
theorem up (h : Cost a s t y) (e : t ≤ u) : Cost a s u y := by
  obtain ⟨k,g,p⟩ := h
  exact ⟨k,g,Nat.le_trans p e⟩
theorem seq (p : Cost a s t y) (q : Cost b y u z) : Cost (.seq a b) s (1+t+u) z := by
  obtain ⟨k,g,x⟩ := p; obtain ⟨l,h,w⟩ := q
  exact ⟨_,.seq g h,by omega⟩
theorem more {c} (h : s i = c::w) (p : Cost (branch a b c) (set s i w) t y)
    (q : Cost (.loop i a b) y u z) : Cost (.loop i a b) s (1+t+u) z := by
  obtain ⟨k,g,x⟩ := p; obtain ⟨l,f,v⟩ := q
  exact ⟨_,.more h g f,by omega⟩
theorem empty (h : s i = []) : Cost (.loop i a b) s 1 s := ⟨_,.empty h,Nat.le_refl _⟩
theorem push (s r b) : Cost (.push r b) s 1 (set s r (b::s r)) := ⟨_,.push ..,Nat.le_refl _⟩
theorem skip (s) : Cost .skip s 1 s := ⟨_,.skip _,Nat.le_refl _⟩
end Cost
end IK.Resource.Stack.Code
