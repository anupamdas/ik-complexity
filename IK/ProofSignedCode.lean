import IK.ProofStar
/-! Gates of a signed IPC circuit. Signs are enforced in the type,
so sharing a gate in two clauses does not enlarge the sign analysis. -/
namespace IK.Few.Circuit
open F IPC Types Round Lifting

inductive Code : Bool → Type where
  | var {s} (i : Nat) : Code s
  | ff {s} : Code s
  | both {s} (a b : Code s) : Code s
  | either {s} (a b : Code s) : Code s
  | arr {s} (a : Code (!s)) (b : Code s) : Code s

abbrev Vars := Bool → Nat → Form
variable {s : Bool} {K : Frame} {X Y : Point K} {x y : K.W} {v u : Vars}

namespace Code

def emit (v : Vars) : {s : Bool} → Code s → Form
  | s,.var i => v s i
  | _,.ff => bot
  | _,.both a b => conj (emit v a) (emit v b)
  | _,.either a b => disj (emit v a) (emit v b)
  | _,.arr a b => impl (emit v a) (emit v b)

def size : {s : Bool} → Code s → Nat
  | _,.var _ => 2
  | _,.ff => 1
  | _,.both a b | _,.either a b | _,.arr a b => 1+size a+size b

theorem bound (g : ∀ s i, (v s i).len ≤ 2) (a : Code s) : (a.emit v).len ≤ a.size := by
  induction a with
  | var => exact g _ _
  | ff => exact Nat.le_refl _
  | _ => simp only [emit,len,size]; omega

theorem guarded (g : ∀ s i, Guarded (v s i)) (a : Code s) : Guarded (a.emit v) := by
  induction a with
  | var => exact g _ _
  | ff => trivial
  | _ => constructor <;> assumption

theorem heads (a : Code s) {d : Form} (m : Modal d) (e : d ∈ (a.emit v).subs) :
    ∃ b i, d ∈ (v b i).subs := by
  induction a with
  | var => exact ⟨_,_,e⟩
  | ff => simp [emit,subs] at e; subst d; contradiction
  | both _ _ i j | either _ _ i j | arr _ _ i j =>
    simp [emit,subs] at e
    rcases e with rfl|e|e
    · contradiction
    · exact i e
    · exact j e

theorem eval_same (g : ∀ y, K.le x y → ∀ s i, holds X (v s i) y ↔ holds Y (u s i) y)
    (a : Code s) : holds X (a.emit v) x ↔ holds Y (a.emit u) x := by
  induction a generalizing x with
  | var => exact g x (K.refl _) _ _
  | ff => exact Iff.rfl
  | both _ _ i j => exact and_congr (i g) (j g)
  | either _ _ i j => exact or_congr (i g) (j g)
  | arr _ _ i j =>
    exact ⟨fun h y l w => (j (fun _ k => g _ (K.trans l k))).mp
      (h _ l ((i (fun _ k => g _ (K.trans l k))).mpr w)),
      fun h y l w => (j (fun _ k => g _ (K.trans l k))).mpr
      (h _ l ((i (fun _ k => g _ (K.trans l k))).mp w))⟩

def Moves (v : Vars) (X Y : Point K) (x : K.W) :=
  ∀ y, K.le x y → ∀ s i, (s = true → holds X (v s i) y → holds Y (v s i) y) ∧
    (s = false → holds Y (v s i) y → holds X (v s i) y)

theorem transfer (g : Moves v X Y x) (a : Code s) :
    (s = true → holds X (a.emit v) x → holds Y (a.emit v) x) ∧
    (s = false → holds Y (a.emit v) x → holds X (a.emit v) x) := by
  induction a generalizing x with
  | var => exact g _ (K.refl _) _ _
  | ff => exact ⟨fun _ => id,fun _ => id⟩
  | both _ _ i j => exact ⟨fun e h => ⟨(i g).1 e h.1,(j g).1 e h.2⟩,
      fun e h => ⟨(i g).2 e h.1,(j g).2 e h.2⟩⟩
  | either _ _ i j => exact ⟨fun e => Or.imp ((i g).1 e) ((j g).1 e),
      fun e => Or.imp ((i g).2 e) ((j g).2 e)⟩
  | arr _ _ i j =>
    have h (y) (l : K.le x y) : Moves v X Y y := fun _ k => g _ (K.trans l k)
    exact ⟨fun e t y l w => (j (h y l)).1 e (t _ l ((i (h y l)).2 (by simp [e]) w)),
      fun e t y l w => (j (h y l)).2 e (t _ l ((i (h y l)).1 (by simp [e]) w))⟩

def neg (a : Code (!s)) : Code s := arr a ff
end Code

open Code
abbrev Mode := Bool
def baseVar (mix : Mode) : Vars := fun s i =>
  if mix then (if s then box (raw 0) else dia (raw 1))
  else if s then box (raw (i%3)) else bot

def gate (k : Nat) : Vars := fun s i => atom (.gate k (min i 6) s)

def r0 (mix s : Bool) : Code s :=
  if mix then either (neg (var 0)) (neg (neg (var 0))) else ff

def g0 (mix s : Bool) (i : Nat) : Code s :=
  if mix then
    match i with
    | 0 => arr (neg (neg (var 0))) (var 0)
    | 1 => arr (arr (neg (neg (var 0))) (var 0)) (either (var 0) (neg (var 0)))
    | _ => arr (arr (var 0) (var 0)) (r0 mix s)
  else
    if s then var i else both (neg (var (i+1))) (neg (var (i+2)))

def r1 (mix s : Bool) : Code s :=
  either (r0 mix s) (either (g0 mix s 0) (either (g0 mix s 1) (g0 mix s 2)))

def test0 (mix s : Bool) (i : Nat) : Code s :=
  arr (g0 mix (!s) i) (r0 mix s)

def ask (mix s : Bool) (i : Nat) (need : Bool) : Code s :=
  if need then arr (test0 mix (!s) i) (r1 mix s) else test0 mix s i

def base (mix s : Bool) (i : Nat) : Code s :=
  if 6 ≤ i then r1 mix s else
  both (ask mix s 0 (i != 0)) (both (ask mix s 1 (i != 1)) (ask mix s 2 (i != 2)))

abbrev Four := Fin 4
abbrev Six := Fin 6
def pair (i : Six) : Four × Four :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)][i.val]'(by simp)

def omitPair (i : Six) := pair ⟨5-i.val,by omega⟩

def cut (s : Bool) (i : Nat) : Code s := arr (var i) (var 6)
def above (s : Bool) : Code s :=
  either (var 6) (either (var 0) (either (var 1) (either (var 2)
    (either (var 3) (either (var 4) (var 5))))))
def step (s : Bool) (i : Nat) : Code s :=
  if h : i < 6 then
    both (cut s (omitPair ⟨i,h⟩).1.val) (cut s (omitPair ⟨i,h⟩).2.val)
  else above s

def output (b : Bool) := cut false (4+b.toNat)

def expand (mix : Bool) : Nat → Vars
  | 0 => fun s i => (base mix s i).emit (baseVar mix)
  | k+1 => fun s i => (step s i).emit (expand mix k)

def rhs (mix : Bool) : Nat → Vars
  | 0 => expand mix 0
  | k+1 => fun s i => (step s i).emit (gate k)

def eqs (mix : Bool) (k : Nat) :=
  each (List.range 7) fun i => conj (iffF (gate k false i) (rhs mix k false i))
    (iffF (gate k true i) (rhs mix k true i))

def entries (mix : Bool) := each (List.range 3) fun i =>
  conj (iffF (baseVar mix true i) (baseVar mix true i))
    (iffF (baseVar mix false i) (baseVar mix false i))

def exits (i : Nat) := conj (iffF (out i false) ((output false).emit (gate (i+1))))
  (iffF (out i true) ((output true).emit (gate (i+1))))

def G (mix : Bool) (n : Nat) := conj (entries mix)
  (conj (each (List.range (n+1)) (eqs mix)) (each (List.range n) exits))

end IK.Few.Circuit
