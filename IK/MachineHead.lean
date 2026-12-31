import IK.MachineWrite
/-! Ordinary binary branching alternating machines with a single head.
The tape starts at position zero, moves off the finite board lose, and
acceptance is tested after the specified number of actions. -/
namespace IK.Machine
open Tile Profiles
variable {Q σ : Type}

inductive Dir where
 | left | stay | right
deriving Repr, DecidableEq

structure Action (Q σ : Type) where
  state : Q
  write : σ
  way : Dir
deriving Repr, DecidableEq

structure TM (Q σ : Type) where
  states : List Q
  letters : List σ
  allStates : ∀ q, q ∈ states
  allLetters : ∀ s, s ∈ letters
  start : Q
  blank : σ
  universal : Q → Bool
  accepting : Q → Bool
  delta : Q → σ → Bool → Action Q σ

structure Config (Q σ : Type) where
  state : Q
  head : Nat
  tape : Tape σ

abbrev Mark (Q σ : Type) := σ × Option Q
def code (c : Config Q σ) (i : Nat) : Mark Q σ :=
  (c.tape i,if i = c.head then some c.state else none)

def shift (i : Nat) : Dir → Nat
 | .left => i-1
 | .stay => i
 | .right => i+1

def room (N i : Nat) : Dir → Prop
 | .left => i ≠ 0
 | .stay => True
 | .right => i+1 < N

namespace TM
variable (M : TM Q σ)
def startAt (w : List σ) : Config Q σ :=
  ⟨M.start,0,fun i => w[i]?.getD M.blank⟩

def act (c : Config Q σ) (a : Bool) := M.delta c.state (c.tape c.head) a

def after (c : Config Q σ) (a : Bool) : Config Q σ :=
  ⟨(M.act c a).state,shift c.head (M.act c a).way,
    fun i => if i = c.head then (M.act c a).write else c.tape i⟩

def legal (N : Nat) (c : Config Q σ) (a : Bool) := room N c.head (M.act c a).way
theorem fits {N : Nat} {c : Config Q σ} {a : Bool}
    (h : c.head < N) (t : M.legal N c a) : (M.after c a).head < N := by
  simp only [after]
  unfold legal at t
  cases e : (M.act c a).way <;> simp [e,shift,room] at * <;> omega

def Accept (N : Nat) : Nat → Config Q σ → Prop
 | 0,c => M.accepting c.state = true
 | n+1,c =>
   if M.universal c.state then
     ∀ a, M.legal N c a ∧ Accept N n (M.after c a)
   else ∃ a, M.legal N c a ∧ Accept N n (M.after c a)

def alphabet : List (Mark Q σ) := cross Prod.mk M.letters (none :: M.states.map some)
theorem all (s : Mark Q σ) : s ∈ M.alphabet := by
  rcases s with ⟨b,q⟩
  apply cross_mem Prod.mk (M.allLetters b)
  cases q <;> simp [M.allStates]

def encode (w : List σ) : List (Mark Q σ) :=
  ((w[0]?.getD M.blank,some M.start) :: w.tail.map (fun x => (x,none)))

def permitted (z : Window (Mark Q σ)) (u a : Bool) : Bool :=
  match z.center.2 with
  | none => true
  | some q =>
    (!(M.universal q) || u == a) &&
      match (M.delta q z.center.1 a).way with
      | .left => z.left.isSome
      | .stay => true
      | .right => z.right.isSome

def message (a : Bool) (d : Dir) : Option (Mark Q σ) → Option Q
 | some (s,some q) =>
   if (M.delta q s a).way = d then some (M.delta q s a).state else none
 | _ => none

def write (a : Bool) : Mark Q σ → σ
 | (s,some q) => (M.delta q s a).write
 | (s,none) => s

def update (z : Window (Mark Q σ)) (a : Bool) : Mark Q σ :=
  (M.write a z.center, ((M.message a .stay (some z.center)).or
      (M.message a .right z.left)).or (M.message a .left z.right))

def accepts : Mark Q σ → Bool
 | (_,none) => true
 | (_,some q) => M.accepting q

def localize (w : List σ) : Local (Mark Q σ) :=
  ⟨M.alphabet,M.all,(M.blank,none),M.encode w,M.permitted,M.update,M.accepts⟩

theorem init (w : List σ) (i : Nat) :
    (M.localize w).inputAt i = code (M.startAt w) i := by
  cases i with
  | zero => rfl
  | succ i =>
    cases w <;> simp [Local.inputAt,localize,encode,code,startAt,List.getElem?_map]
    all_goals split <;> rfl

theorem request (N : Nat) (c : Config Q σ) (a u) (h : c.head < N) :
    (∀ i, i < N → M.permitted (window N (code c) i) u a = true) ↔
      (M.universal c.state = true → u = a) ∧ M.legal N c a := by
  have main : M.permitted (window N (code c) c.head) u a = true ↔
      (M.universal c.state = true → u = a) ∧ M.legal N c a := by
    unfold legal act
    cases e : (M.delta c.state (c.tape c.head) a).way <;>
      cases b : M.universal c.state <;>
      simp [permitted,window,code,b,e,room] <;> split <;> simp_all
  constructor
  · intro t; exact main.mp (t _ h)
  · intro t i _
    by_cases q : i = c.head
    · subst i; exact main.mpr t
    · simp [permitted,window,code,q]

theorem terminal (N : Nat) (c : Config Q σ) (h : c.head < N) :
    (∀ i, i < N → M.accepts (code c i) = true) ↔ M.accepting c.state = true := by
  constructor
  · intro t; simpa [accepts,code] using t _ h
  · intro t i _; by_cases q : i = c.head <;> simp [accepts,code,q,t]
end TM
end IK.Machine
