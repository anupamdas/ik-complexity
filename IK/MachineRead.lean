import IK.MachineTables
/-! Correctness of all horizontal and vertical constraints,
including both boundary sentinels. -/
namespace IK.Machine
open Tile Tile.Square
variable {σ : Type} {m k n : Nat}
abbrev Tape (σ : Type) := Nat → σ

def window (N : Nat) (f : Tape σ) (i : Nat) : Window σ :=
  ⟨if i = 0 then none else some (f (i-1)), f i,
   if i+1 < N then some (f (i+1)) else none⟩

namespace Local
variable (L : Local σ)
def next (N : Nat) (f : Tape σ) (a : Bool) : Tape σ := fun i =>
  L.update (window N f i) a

def permits (N : Nat) (f : Tape σ) (u a : Bool) :=
  ∀ i, i < N → L.allowed (window N f i) u a = true

def won (N : Nat) (f : Tape σ) := ∀ i, i < N → L.accepts (f i) = true

def Eval (N : Nat) : Nat → Tape σ → Prop
 | 0,f => L.won N f
 | n+1,f => ∀ u, ∃ a, L.permits N f u a ∧ Eval N n (L.next N f a)

def wins (N : Nat) := L.Eval N (N-1) L.inputAt

variable [DecidableEq σ] {L} {r p : Row (Cell σ)}

theorem common (t : Whole L.square m k r) (i) (b : i < size m) :
    (r i).2.ctl = (r 0).2.ctl := by
  induction i with
  | zero => rfl
  | succ i ih => exact (L.adj (t.adj i b)).2.2.1.symm.trans (ih (by omega))

theorem cursor (t : Whole L.square m k r) (l : (r 0).2.tape.left = none)
    (i) (b : i < size m) : (r i).2.index = L.cap i := by
  induction i with
  | zero =>
    rw [(L.legal (t.tile _ b)).1 l]
    simp [cap]
  | succ i ih =>
    rw [(L.adj (t.adj i b)).2.2.2.1,ih (by omega),← cap_step]

theorem right_edge (d : k + n + 1 = size m) (t : Whole L.square m k r)
    (z : Runs L.square m (k+1) n r) : (r (size m-1)).2.tape.right = none := by
  induction n generalizing k r with
  | zero => exact (L.ends (t.final (by omega))).1
  | succ n ih =>
    obtain ⟨s,_,a,v,w⟩ := z false
    have := pos m
    exact (L.below (v (by omega) (size m-1) (by omega))).2.1.mpr
      (ih (by omega) a w)

variable (L)
def Expected (m k : Nat) (p : Row (Cell σ)) (f : Tape σ) :=
  (k = 0 → ∀ i, i < size m → f i = L.inputAt i) ∧
  (0 < k → (p 0).2.tape.left = none ∧
      ∀ i, i < size m → f i = L.update (p i).2.tape (p i).2.ctl.action)
variable {L} {f : Tape σ}

theorem left_edge (t : Whole L.square m k r) (a : L.Expected m k p f)
    (v : 0 < k → Follows L.square m p r) : (r 0).2.tape.left = none := by
  by_cases b : k = 0
  · exact (L.begins (t.init b)).1
  · have u : 0 < k := by omega
    exact (L.below (v u 0 (pos m))).1.mp (a.2 u).1

theorem center (t : Whole L.square m k r) (a : L.Expected m k p f)
    (v : 0 < k → Follows L.square m p r) (i) (b : i < size m) :
    (r i).2.tape.center = f i := by
  by_cases d : k = 0
  · have q : (r i).2.ctl.first = true := by
      rw [common t i b]; exact (L.begins (t.init d)).2
    rw [(L.legal (t.tile i b)).2.1 q,cursor t (left_edge t a v) i b,read]
    exact (a.1 d i b).symm
  · have u : 0 < k := by omega
    exact (L.below (v u i b)).2.2.2.trans ((a.2 u).2 i b).symm

theorem windows_match (d : k + n + 1 = size m) (t : Whole L.square m k r)
    (a : L.Expected m k p f) (v : 0 < k → Follows L.square m p r)
    (z : Runs L.square m (k+1) n r) (i) (b : i < size m) :
    (r i).2.tape = window (size m) f i := by
  have left : (r i).2.tape.left = if i = 0 then none else some (f (i-1)) := by
    split
    · next e => rw [e]; exact left_edge t a v
    · have h : i-1+1 = i := by omega
      have g := (L.adj (t.adj (i-1) (by omega))).2.1
      rwa [h,center t a v (i-1) (by omega)] at g
  have right : (r i).2.tape.right = if i+1 < size m then some (f (i+1)) else none := by
    split
    · next e => rw [(L.adj (t.adj _ e)).1,center t a v _ e]
    · rw [show i = size m - 1 by omega]; exact right_edge d t z
  unfold window
  rw [← left,← right,← center t a v i b]

theorem accepts_last (e : k = size m - 1) (t : Whole L.square m k r)
    (a : L.Expected m k p f) (v : 0 < k → Follows L.square m p r) :
    L.won (size m) f := by
  intro i b
  have := pos m
  have g : (r i).2.ctl.last = true := by
    rw [common t i b,← common t (size m-1) (by omega)]
    exact (L.ends (t.final e)).2
  rw [← center t a v i b]
  exact (L.legal (t.tile i b)).2.2 g

theorem extract (q : 1 < size m) (d : k+n+1 = size m) (a : L.Expected m k p f)
    (t : Runs L.square m k (n+1) p) : L.Eval (size m) n f := by
  induction n generalizing p k f with
  | zero =>
    obtain ⟨r,_,b,v,_⟩ := t false
    exact accepts_last (by omega) b a v
  | succ n ih =>
    intro u
    obtain ⟨r,h,b,v,z⟩ := t u
    obtain ⟨s,_,_,l,_⟩ := z false
    have readout := windows_match d b a v z
    have req := ((L.adj (b.adj 0 q)).2.2.2.2 (left_edge b a v)).trans h
    refine ⟨(r 0).2.ctl.action,?_,ih (by omega) ?_ z⟩
    · intro i e
      have g := (L.below (l (by omega) i e)).2.2.1
      rwa [readout i e,common b i e,req] at g
    · refine ⟨by omega,fun _ => ⟨left_edge b a v,fun i e => ?_⟩⟩
      rw [readout i e,common b i e]; rfl

theorem from_square (L : Local σ) (q : 1 < size m) (t : L.square.wins m) :
    L.wins (size m) := by
  let p : Row (Cell σ) := fun _ => (false,⟨⟨none,L.blank,none⟩,⟨false,false,false,false⟩,0⟩)
  have v := runs p t
  have e : L.Expected m 0 p L.inputAt := ⟨fun _ _ _ => rfl,by omega⟩
  apply extract q (n:=size m-1) (by omega) e
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ size m)]
end Local
end IK.Machine
