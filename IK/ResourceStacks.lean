import IK.MachineProgram
import IK.ResourceRounds
import IK.ProofResults
/-!
A finite-control bit machine with finitely many stacks. The input is placed on
one stack, first bit uppermost. Each nonhalting transition inspects all top
symbols, changes the finite control, and pushes one bit or pops one stack
(an empty pop does nothing). A halting control has an explicit Boolean result.
The space parameter counts the maximum stack height including the input.
-/
namespace IK.Resource.Stack
open Machine Profiles
abbrev Word := List Bool
abbrev Store (R : Type) := R → Word
abbrev Column (R : Type) := R → Option Bool
abbrev Cmd (R : Type) := R × Option Bool
variable {Q R : Type}

structure Program (Q R : Type) where
  states : List Q
  allQ : ∀ q, q ∈ states
  regs : List R
  allR : ∀ r, r ∈ regs
  init : Q
  input : R
  stop : Q → Option Bool
  next : Q → Column R → Q × Cmd R

def read (s : Store R) (i : Nat) : Column R := fun r => (s r)[i]?
def short (s : Store R) (n : Nat) := ∀ r, (s r).length ≤ n

variable [DecidableEq R]
def edit (s : Store R) (c : Cmd R) : Store R := fun r =>
  if r = c.1 then match c.2 with | some b => b::s r | none => (s r).tail else s r

namespace Program
variable (P : Program Q R)
def initial (w : Word) : Store R := fun r => if r = P.input then w else []

/-- A terminating computation with exact stack instruction count and
a uniform bound on the height of every stack at every instruction. -/
inductive Runs (N : Nat) : Q → Store R → Nat → Bool → Store R → Prop
 | done {q s b} (fits : short s N) (h : P.stop q = some b) : Runs N q s 0 b s
 | step {q s q' c t b a} (fits : short s N) (h : P.stop q = none)
     (move : P.next q (read s 0) = (q',c))
     (rest : Runs N q' (edit s c) t b a) : Runs N q s (t+1) b a

def Eval (w : Word) (N t : Nat) (b : Bool) :=
  ∃ a, P.Runs N P.init (P.initial w) t b a

def Answers (L : Word → Prop) (T S : Word → Nat) :=
  ∀ w, ∃ t b, P.Eval w (S w) t b ∧ t ≤ T w ∧ (b = true ↔ L w)

def Outputs (f : Word → Word) (T S : Word → Nat) :=
  ∀ w, ∃ t b a, P.Runs (S w) P.init (P.initial w) t b a ∧ t ≤ T w ∧ a P.input = f w

theorem input_bound {w N t b} (e : P.Eval w N t b) : w.length ≤ N := by
  obtain ⟨a,h⟩ := e
  have f : short (P.initial w) N := by cases h <;> assumption
  simpa [initial] using f P.input

theorem move_bound {s : Store R} {n} (g : short s n) (c) : short (edit s c) (n+1) := by
  intro r; have h := g r
  simp only [edit]; split
  · cases c.2 <;> simp only [List.length_tail,List.length_cons] <;> omega
  · omega

theorem resize {q s t b a N} (h : P.Runs N q s t b a) {n} (e : short s n)
    (k) (u : n+t ≤ k) : P.Runs k q s t b a := by
  induction h generalizing n with
  | done _ h => exact .done (fun r => Nat.le_trans (e r) (by omega)) h
  | step _ h m _ ih =>
    exact .step (fun r => Nat.le_trans (e r) (by omega))
      h m (ih (move_bound e _) (by omega))

theorem time_space {w N t b} (e : P.Eval w N t b) : P.Eval w (w.length+t) t b := by
  obtain ⟨a,h⟩ := e
  exact ⟨a,P.resize h (n:=w.length) (by intro r; unfold initial; split <;> simp) _ (Nat.le_refl _)⟩

end Program

/-- A single tape cell carries one bit or end marker per stack, with
a separate temporary flag used to recognise the origin on a left sweep. -/
abbrev Letter (R : Type) := Bool × Column R
inductive State (Q R : Type) where
 | active (q : Q)
 | sweep (q : Q) (r : R) (carry : Option Bool)
 | back (q : Q) (r : R) (carry : Option (Option Bool))
deriving DecidableEq

def bits3 : List (Option Bool) := [none,some false,some true]
theorem full3 (o) : o ∈ bits3 := by rcases o with _|(_|_) <;> simp [bits3]

def put (x : Column R) (r : R) (b : Option Bool) : Column R :=
  fun i => if i = r then b else x i

def columns : List R → List (Column R)
 | [] => [fun _ => none]
 | r::l => cross (fun x b => put x r b) (columns l) bits3

theorem covers (l : List R) (x : Column R) :
    ∃ y ∈ columns l, ∀ i ∈ l, y i = x i := by
  induction l with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons r l ih =>
    obtain ⟨y,h,e⟩ := ih
    refine ⟨_,cross_mem (fun z b => put z r b) h (full3 (x r)),?_⟩
    intro i p; simp only [put]; split
    · next a => rw [a]
    · next a => exact e i ((List.mem_cons.mp p).resolve_left a)

namespace Program
variable (P : Program Q R)
def symbols := cross Prod.mk [false,true] (columns P.regs)

theorem allSymbols (z : Letter R) : z ∈ P.symbols := by
  obtain ⟨x,h,e⟩ := covers P.regs z.2
  have u : x = z.2 := funext (fun i => e i (P.allR i))
  rw [u] at h
  exact cross_mem Prod.mk (by cases z.1 <;> simp) h

def decideColumn : DecidableEq (Column R) := fun x y =>
  decidable_of_iff (P.regs.all fun i => x i == y i) (by
    simp only [List.all_eq_true,beq_iff_eq]
    exact ⟨fun h => funext (fun i => h i (P.allR i)),by rintro rfl; simp⟩)

def decideLetter : DecidableEq (Letter R) := by
  letI : DecidableEq (Column R) := P.decideColumn
  unfold Letter; exact inferInstance

def controls :=
  P.states.map (State.active (R:=R)) ++
    cross (fun q z => State.sweep q z.1 z.2) P.states (cross Prod.mk P.regs bits3) ++
    cross (fun q z => State.back q z.1 z.2) P.states
      (cross Prod.mk P.regs (none::bits3.map some))

omit [DecidableEq R] in
theorem allControls (z : State Q R) : z ∈ P.controls := by
  cases z with
  | active q =>
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map_of_mem (P.allQ q)))))
  | sweep q r b =>
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (cross_mem
      (fun p y => State.sweep p y.1 y.2) (P.allQ q) (cross_mem Prod.mk (P.allR r) (full3 b))))))
  | back q r b =>
    have h : b ∈ none::bits3.map some := by
      cases b
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (full3 _))
    exact List.mem_append.mpr (.inr (cross_mem
      (fun p y => State.back p y.1 y.2) (P.allQ q) (cross_mem Prod.mk (P.allR r) h)))

end Program
end IK.Resource.Stack
