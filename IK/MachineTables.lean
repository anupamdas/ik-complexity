import IK.MachineLift
/-! An explicit table compiler for alternating radius-one tape updates.
The common control stores a request and action. Repeating the request
down the whole row allows the head cell to check the branching mode. -/
namespace IK.Machine
open Tile Tile.Square Profiles

structure Window (σ : Type) where
  left : Option σ
  center : σ
  right : Option σ
deriving DecidableEq, Repr

structure Control where
  request : Bool
  action : Bool
  first : Bool
  last : Bool
deriving DecidableEq, Repr

structure Cell (σ : Type) where
  tape : Window σ
  ctl : Control
  index : Nat
deriving DecidableEq, Repr

structure Local (σ : Type) where
  symbols : List σ
  covers : ∀ s, s ∈ symbols
  blank : σ
  input : List σ
  allowed : Window σ → Bool → Bool → Bool
  update : Window σ → Bool → σ
  accepts : σ → Bool

variable {σ : Type}
def bits := [false,true]
theorem bit_mem (u : Bool) : u ∈ bits := by cases u <;> decide

def masks := cross (fun p q => Control.mk p.1 p.2 q.1 q.2)
  (cross Prod.mk bits bits) (cross Prod.mk bits bits)
theorem mask_mem (c : Control) : c ∈ masks := by
  rcases c with ⟨a,b,c,d⟩
  exact cross_mem _ (cross_mem Prod.mk (bit_mem a) (bit_mem b))
    (cross_mem Prod.mk (bit_mem c) (bit_mem d))

namespace Local
variable (L : Local σ)

def inputAt (i : Nat) := L.input[i]?.getD L.blank
def cap (i : Nat) := min i L.input.length

theorem cap_step (i) : L.cap (i+1) = L.cap (L.cap i + 1) := by unfold cap; omega
theorem read (i) : L.inputAt (L.cap i) = L.inputAt i := by
  by_cases a : i ≤ L.input.length
  · rw [cap,Nat.min_eq_left a]
  · rw [cap,Nat.min_eq_right (by omega)]
    unfold inputAt; rw [List.getElem?_eq_none (Nat.le_refl _),List.getElem?_eq_none (show L.input.length ≤ i by omega)]

def extras := none :: L.symbols.map some
theorem extra_mem (a : Option σ) : a ∈ L.extras := by
  cases a <;> simp [extras,L.covers]

def windows := cross (fun l p => Window.mk l p.1 p.2) L.extras (cross Prod.mk L.symbols L.extras)
theorem window_mem (w : Window σ) : w ∈ L.windows := by
  rcases w with ⟨l,c,r⟩
  exact cross_mem _ (L.extra_mem l) (cross_mem Prod.mk (L.covers c) (L.extra_mem r))

def raw := cross (fun w p => Cell.mk w p.1 p.2) L.windows
  (cross Prod.mk masks (List.range (L.input.length + 1)))

theorem raw_mem (a : Cell σ) (h : a.index ≤ L.input.length) : a ∈ L.raw := by
  rcases a with ⟨w,c,i⟩
  exact cross_mem _ (L.window_mem w) (cross_mem Prod.mk (mask_mem c) (List.mem_range.mpr (Nat.lt_succ_of_le h)))

def ValidCell (a : Cell σ) : Prop :=
  (a.tape.left = none → a.index = 0) ∧
  (a.ctl.first = true → a.tape.center = L.inputAt a.index) ∧
  (a.ctl.last = true → L.accepts a.tape.center = true)

def Adj (a b : Letter (Cell σ)) : Prop :=
  a.2.tape.right = some b.2.tape.center ∧
  b.2.tape.left = some a.2.tape.center ∧
  a.2.ctl = b.2.ctl ∧ b.2.index = L.cap (a.2.index+1) ∧
  (a.2.tape.left = none → a.2.ctl.request = a.1)

def Below (a b : Letter (Cell σ)) : Prop :=
  (a.2.tape.left = none ↔ b.2.tape.left = none) ∧
  (a.2.tape.right = none ↔ b.2.tape.right = none) ∧
  L.allowed a.2.tape a.2.ctl.request a.2.ctl.action = true ∧
  b.2.tape.center = L.update a.2.tape a.2.ctl.action

def Begins (a : Letter (Cell σ)) :=
  a.2.tape.left = none ∧ a.2.ctl.first = true
def Ends (a : Letter (Cell σ)) :=
  a.2.tape.right = none ∧ a.2.ctl.last = true

variable [DecidableEq σ]
instance (a) : Decidable (L.ValidCell a) := by unfold ValidCell; infer_instance
instance (a b) : Decidable (L.Adj a b) := by unfold Adj; infer_instance
instance (a b) : Decidable (L.Below a b) := by unfold Below; infer_instance
instance (a : Letter (Cell σ)) : Decidable (Begins a) := by unfold Begins; infer_instance
instance (a : Letter (Cell σ)) : Decidable (Ends a) := by unfold Ends; infer_instance

def cells := L.raw.filter fun c => decide (L.ValidCell c)
def letters := cross Prod.mk bits L.cells
def pairs := cross Prod.mk L.letters L.letters
def square : Square (Cell σ) :=
  ⟨L.cells,L.pairs.filter (fun z => decide (L.Adj z.1 z.2)),
    L.pairs.filter (fun z => decide (L.Below z.1 z.2)),
    L.letters.filter (fun z => decide (Begins z)),L.letters.filter (fun z => decide (Ends z))⟩

theorem legal {a} (h : a ∈ L.square.tiles) : L.ValidCell a :=
  of_decide_eq_true (List.mem_filter.mp h).2

theorem supplied {a} (h : L.ValidCell a) (k : a.index ≤ L.input.length) :
    a ∈ L.square.tiles :=
  List.mem_filter.mpr ⟨L.raw_mem a k,decide_eq_true h⟩

theorem letter {a : Letter (Cell σ)} (h : a.2 ∈ L.square.tiles) : a ∈ L.letters :=
  cross_mem Prod.mk (bit_mem a.1) h

theorem pair {a b : Letter (Cell σ)} (h : a.2 ∈ L.square.tiles) (k : b.2 ∈ L.square.tiles) :
    (a,b) ∈ L.pairs := cross_mem Prod.mk (L.letter h) (L.letter k)

theorem adj {a b} (h : (a,b) ∈ L.square.horizontal) : L.Adj a b :=
  of_decide_eq_true (List.mem_filter.mp h).2
theorem below {a b} (h : (a,b) ∈ L.square.vertical) : L.Below a b :=
  of_decide_eq_true (List.mem_filter.mp h).2
theorem begins {a} (h : a ∈ L.square.initial) : Begins a :=
  of_decide_eq_true (List.mem_filter.mp h).2
theorem ends {a} (h : a ∈ L.square.final) : Ends a :=
  of_decide_eq_true (List.mem_filter.mp h).2

theorem in_hor {a b} (h : a.2 ∈ L.square.tiles) (k : b.2 ∈ L.square.tiles)
    (t : L.Adj a b) : (a,b) ∈ L.square.horizontal :=
  List.mem_filter.mpr ⟨L.pair h k,decide_eq_true t⟩
theorem in_ver {a b} (h : a.2 ∈ L.square.tiles) (k : b.2 ∈ L.square.tiles)
    (t : L.Below a b) : (a,b) ∈ L.square.vertical :=
  List.mem_filter.mpr ⟨L.pair h k,decide_eq_true t⟩
theorem in_first {a} (h : a.2 ∈ L.square.tiles) (t : Begins a) : a ∈ L.square.initial :=
  List.mem_filter.mpr ⟨L.letter h,decide_eq_true t⟩
theorem in_last {a} (h : a.2 ∈ L.square.tiles) (t : Ends a) : a ∈ L.square.final :=
  List.mem_filter.mpr ⟨L.letter h,decide_eq_true t⟩

theorem uncross {α β : Type} {a : α × β} {l : List α} {r : List β} (h : a ∈ cross Prod.mk l r) :
    a.1 ∈ l ∧ a.2 ∈ r := by
  obtain ⟨x,g,t⟩ := List.mem_flatMap.mp h
  obtain ⟨y,k,rfl⟩ := List.mem_map.mp t
  exact ⟨g,k⟩

theorem pair_mem {a b} (h : (a,b) ∈ L.pairs) : a.2 ∈ L.cells ∧ b.2 ∈ L.cells := by
  exact ⟨(uncross (uncross h).1).2,(uncross (uncross h).2).2⟩

theorem insensitive : Insensitive L.square := by
  constructor
  · intro a b c d t u v e
    obtain ⟨i,j⟩ := L.pair_mem (List.mem_filter.mp t).1
    apply L.in_hor (u ▸ i) (v ▸ j)
    obtain ⟨x,y,z,w,g⟩ := L.adj t
    unfold Adj
    rw [← u,← v]
    refine ⟨x,y,z,w,fun f => ?_⟩
    rcases e with q|⟨p,h⟩
    · exact (g f).trans q
    · have d := (L.adj h).2.1
      rw [f] at d; contradiction
  · intro a b c d t u v
    obtain ⟨i,j⟩ := L.pair_mem (List.mem_filter.mp t).1
    apply L.in_ver (u ▸ i) (v ▸ j)
    unfold Below
    rw [← u,← v]
    exact L.below t
  · intro a b t u
    have e : a ∈ L.letters := (List.mem_filter.mp t).1
    have k : a.2 ∈ L.cells := (uncross e).2
    apply L.in_last (u ▸ k)
    unfold Ends; rw [← u]; exact L.ends t
end Local
end IK.Machine
