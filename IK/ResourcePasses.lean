import IK.ResourceSweep
/-! Correctness of one machine transition, including both tape boundaries.
All intermediate heads remain in a board of length N. -/
namespace IK.Resource.Stack
open Machine
variable {Q R : Type} [DecidableEq R]
namespace Program
variable (P : Program Q R) (v : Bool) {N : Nat} {q p : Q} {s : Store R} {c : Cmd R}

def observe (q : State Q R) := match q with | .active z => P.stop z | _ => none

structure Goes (N : Nat) (a : Cell Q R) (t : Nat) (b : Cell Q R) : Prop where
  eq : (P.machine v).run a t = b
  safe : (P.machine v).safe N a t
  pending : ∀ i < t, P.observe ((P.machine v).run a i).state = none

variable {P v}
theorem Goes.refl (x : Cell Q R) : P.Goes v N x 0 x :=
  ⟨rfl,by intro i h; omega,by intro i h; omega⟩

theorem Goes.add {x y z i j} (h : P.Goes v N x i y) (g : P.Goes v N y j z) :
    P.Goes v N x (i+j) z := by
  refine ⟨by rw [TM.run_add,h.eq,g.eq],by rw [TM.cut,h.eq]; exact ⟨h.safe,g.safe⟩,?_⟩
  intro k a
  by_cases l : k < i
  · exact h.pending _ l
  · have u := g.pending (k-i) (by omega)
    rw [← h.eq,← TM.run_add,Nat.add_sub_of_le (by omega : i ≤ k)] at u
    exact u

variable (P v)
def move (a : Cell Q R) (u : Action (State Q R) (Letter R)) : Cell Q R :=
  ⟨u.state,shift a.head u.way,fun j => if j = a.head then u.write else a.tape j⟩

theorem once {x y : Cell Q R} {u : Action (State Q R) (Letter R)}
    (e : P.observe x.state = none)
    (g : P.delta x.state (x.tape x.head) = u)
    (l : room N x.head u.way) (h : move x u = y) : P.Goes v N x 1 y := by
  have t : (P.machine v).act x false = u := g
  refine ⟨?_,?_,?_⟩
  · rw [TM.run,TM.run,TM.after,t]; exact h
  · intro j b; rw [show j = 0 by omega,TM.run,TM.legal,t]; exact l
  · intro j b; rw [show j = 0 by omega]; exact e

theorem begin_pass (a : P.stop q = none) (h : P.next q (read s 0) = (p,c)) :
    P.Goes v N (ready q s) 1 (out p s c 0) := by
  apply P.once v (u:=⟨.sweep p c.1 c.2,(true,read s 0),.stay⟩)
  · simp [ready,observe,a]
  · simp only [ready,delta,a,h]
  · trivial
  · simp only [move,ready,out,shift,carry,Config.mk.injEq,true_and]
    funext j; by_cases e : j = 0 <;> simp [e]

theorem outward {i} (u : i < (s c.1).length) (h : (s c.1).length < N) :
    P.Goes v N (out p s c i) 1 (out p s c (i+1)) := by
  have x : read s i c.1 = some (s c.1)[i] := List.getElem?_eq_getElem u
  have t : (carry s c i).map (fun _ => (s c.1)[i]) = carry s c (i+1) := by
    rw [carry, x,← mark s c (Nat.le_of_lt u)]
    cases carry s c i <;> rfl
  apply P.once v (u:=⟨.sweep p c.1 (carry s c (i+1)),(decide (i = 0),mid s c i),.right⟩)
  · rfl
  · simp only [out,if_neg (Nat.lt_irrefl _),delta,x,t,right_value s c (Nat.le_of_lt u)]
  · exact Nat.lt_of_le_of_lt u h
  · simp only [move,out,shift,Config.mk.injEq,true_and]
    funext j; by_cases e : j = i
    · simp [e]
    · simp [e,show (j < i+1) ↔ (j < i) by omega]

theorem reverse_at {i} (u : i = (s c.1).length) :
    P.Goes v N (out p s c i) 1 (ret p s c i) := by
  have x : read s i c.1 = none := List.getElem?_eq_none (Nat.le_of_eq u.symm)
  have y : read s (i+1) c.1 = none := List.getElem?_eq_none (by omega)
  apply P.once v (u:=⟨.back p c.1 (fetch s c i),(decide (i = 0),mid s c i),.stay⟩)
  · rfl
  · simp only [out,if_neg (Nat.lt_irrefl _),delta,x,mark s c (Nat.le_of_eq u),
      right_value s c (Nat.le_of_eq u),fetch,y]
  · trivial
  · simp only [move,ret,out,shift,Config.mk.injEq,true_and]
    funext j
    by_cases e : j = i
    · simp [e]
    · by_cases l : i < j
      · simp only [e,if_false,l,if_true,if_neg (show ¬j < i by omega),beyond s c (by omega : (s c.1).length < j)]
      · simp [e,l,show j < i by omega]

theorem inward (i) :
    P.Goes v N (ret p s c (i+1)) 1 (ret p s c i) := by
  apply P.once v (u:=⟨.back p c.1 (fetch s c i),(false,read (edit s c) (i+1)),.left⟩)
  · rfl
  · simp only [ret,if_neg (Nat.lt_irrefl _),delta,decide_eq_true_eq,Nat.succ_ne_zero,
      if_false,left_value,fetch_prev]
  · exact Nat.succ_ne_zero _
  · simp only [move,ret,shift,Nat.add_sub_cancel,Config.mk.injEq,true_and]
    funext j; by_cases e : j = i+1
    · simp [e]
    · simp [e,show (i+1 < j) ↔ (i < j) by omega]

theorem end_pass : P.Goes v N (ret p s c 0) 1 (ready p (edit s c)) := by
  apply P.once v (u:=⟨.active p,(false,read (edit s c) 0),.stay⟩)
  · rfl
  · simp only [ret,if_neg (Nat.lt_irrefl _),delta,decide_eq_true_eq,if_true,left_value]
  · trivial
  · simp only [move,ret,ready,shift,Config.mk.injEq,true_and]
    funext j; by_cases e : j = 0
    · simp [e]
    · simp [e,show 0 < j by omega]
end Program
end IK.Resource.Stack
