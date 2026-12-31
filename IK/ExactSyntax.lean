import IK.Budget
import IK.Prescribe
/-! An implementation of the doubly exponential delay in Appendix C.
Address indices are zero-based. The machine and checker share only the
sample and chosen bit flags. -/
namespace IK.Exact
open Tile F Select Round
abbrev Pair := Bool × Bool

def letters : List Pair := [(false,false),(false,true),(true,false),(true,true)]
theorem contains (b : Pair) : b ∈ letters := by
  rcases b with ⟨x,y⟩; cases x <;> cases y <;> decide

def bs := [false,true]
theorem has (b : Bool) : b ∈ bs := by cases b <;> decide

def last (n : Nat) := 2^(2^n)-1
def rounds (n : Nat) := last n+n

inductive Flag where
 | m (i : Nat) (v : Bool)
 | g (i : Nat) (v : Bool)
 | full
deriving DecidableEq, Repr

inductive A where
 | machine | active | escape | phase (h : Bool)
 | lev (i : Nat) | cost (i : Nat)
 | endIn | endOut
 | val (b : Pair)
 | bit (p : Flag)
 | mark (h : Bool) (k : Nat)
 | showPair (b c : Pair)
deriving DecidableEq, Repr

def letter (n : Nat) (j : Nat) := Binary.pairAt (min j (last n)) (min (j+1) (last n))
def bit (p : Flag) : F A := atom (.bit p)
def T (i : Nat) (b : Pair) := conj (bit (.g i b.1)) (bit (.m i b.2))
def diag (i) := disj (T i (false,false)) (T i (true,true))
def change (i) := disj (T i (true,false)) (T i (false,true))
def stop (i) := disj (T i (false,false)) (disj (T i (false,true)) (T i (true,true)))
def move (i) := disj (conj (T i (true,false)) (change (i+1))) (conj (stop i) (diag (i+1)))
def eqTest (n) := each (List.range n) diag
def nextTest (n) :=
  conj (change 0) (conj (each (List.range (n-1)) move) (stop (n-1)))

inductive Demand where
 | alive | escape | phase (h : Bool) | incoming | letter (b : Pair)
 | choose (h : Bool) (k : Nat) (v : Bool)
 | read (h : Bool) (b c : Pair) (next : Bool)
deriving DecidableEq, Repr

def arg (n : Nat) : Demand → F A
 | .alive => conj (atom .machine) (impl (impl (atom .active) (atom .escape)) (atom .escape))
 | .escape => conj (atom .machine) (atom .escape)
 | .phase h => conj (atom .machine) (atom (.phase h))
 | .incoming => conj (atom .machine) (atom .endIn)
 | .letter b => conj (atom .machine) (atom (.val b))
 | .choose h k v => conj (atom (.mark h k)) (bit (.g k v))
 | .read h b c k => conj (atom (.mark h (n-1)))
       (conj (atom (.showPair b c)) (if k then nextTest n else eqTest n))

/-- The nonmodal syntax inside the global constraints. -/
inductive P where
 | atVar (x : A) | ff
 | always (x : Flag)
 | seek (a : Demand)
 | both (a b : P)
 | either (a b : P)
 | arr (a b : P)
deriving DecidableEq, Repr

namespace P
def emit (n : Nat) : P → F A
 | atVar a => atom a
 | ff => bot
 | always p => box (bit p)
 | seek a => dia (arg n a)
 | both a b => conj (emit n a) (emit n b)
 | either a b => disj (emit n a) (emit n b)
 | arr a b => impl (emit n a) (emit n b)

variable {α : Type}
def all : List α → (α → P) → P
 | [],_ => arr ff ff
 | a::l,f => both (f a) (all l f)
def any : List α → (α → P) → P
 | [],_ => ff
 | a::l,f => either (f a) (any l f)

def sat (n : Nat) (M : Model (F A)) (x : M.W) (p : P) := M.sat (sharp (p.emit n)) x
variable {n : Nat} {M : Model (F A)} {x : M.W}
theorem every {l : List α} {f : α → P} :
    sat n M x (all l f) ↔ ∀ i ∈ l, sat n M x (f i) := by
  induction l with
  | nil => exact iff_of_true M.always (by simp)
  | cons i l ih =>
    change sat n M x (f i) ∧ sat n M x (all l f) ↔ _
    rw [ih,List.forall_mem_cons]
theorem some {l : List α} {f : α → P} :
    sat n M x (any l f) ↔ ∃ i ∈ l, sat n M x (f i) := by
  induction l with
  | nil => exact iff_of_false id (by simp)
  | cons i l ih =>
    change sat n M x (f i) ∨ sat n M x (any l f) ↔ _
    simp only [ih,List.mem_cons,or_and_right,exists_or,exists_eq_left]
end P

open P
def M := atVar .machine
def Act := atVar .active
def esc := atVar .escape
def O := atVar .endOut
def I := atVar .endIn
def full := atVar (.bit .full)
def H (h) := atVar (.phase h)
def V (b) := atVar (.val b)
def L : Nat → P | 0 => Act | j+1 => atVar (.lev (j+1))
def cost (n j : Nat) := if j = 0 then esc else if j = n then O else atVar (.cost j)
def Gbit (i v) := atVar (.bit (.g i v))
def Mbit (i v) := atVar (.bit (.m i v))
def D (h k) := atVar (.mark h k)
def W := arr (arr Act esc) esc
def expose (p : Flag) := arr (atVar (.bit p)) (always p)

def flags (n : Nat) := both (expose .full) (all (List.range n) fun i =>
  both (all bs (fun v => both (expose (.m i v)) (expose (.g i v))))
    (both (arr (both (Mbit i false) (Mbit i true)) ff)
          (arr (both (Gbit i false) (Gbit i true)) ff)))

def transition := arr M (both (both (either (H false) (H true)) (arr (both (H false) (H true)) esc))
  (both W (arr Act (both (seek .alive)
    (both (arr (seek .escape) esc) (all bs fun h => arr (both (H h) (seek (.phase h))) esc))))))

def samples (n : Nat) := arr M (both (arr (L n) full)
  (all (List.range n) fun j => all bs fun v =>
     arr (L j) (arr (arr (both (L (j+1)) (Mbit j v)) (cost n (j+1))) (cost n j))))

def distinct := all letters fun b => all letters fun c =>
  if b = c then arr ff ff else arr (both (V b) (V c)) (both I O)
def relay := arr (both M full) (both (any letters V) (both distinct
  (arr Act (both (arr (seek .incoming) O)
    (all letters fun b => all letters fun c =>
      if b.2 = c.1 then arr ff ff else arr (both (V b) (seek (.letter c))) O)))))

def picks (n : Nat) := all bs fun h =>
  both (arr (both M (H h)) (either esc (all bs fun v => seek (.choose h 0 v))))
    (all (List.range (n-1)) fun j =>
      arr (D h j) (all bs fun v => seek (.choose h (j+1) v)))

def okPair (b c : Pair) := if b = (true,false) then
    c == (true,false) || c == (false,true) else c.1 == c.2
theorem ok_iff (b c : Pair) : okPair b c = true ↔ Binary.ok b c := by
  unfold okPair Binary.ok Binary.lead; split <;> simp
def startB (b : Pair) := b == (true,false) || b == (false,true)
def endB (b : Pair) := !(b == (true,false))
def pairs (p : Pair → Bool) := any letters fun b => any letters fun c =>
  if okPair b c && p b then atVar (.showPair b c) else ff
def solid (n v) := all (List.range n) fun i => Gbit i v
def checker (n) := all bs fun h => arr (D h (n-1))
  (both (pairs (fun _ => true)) (both (arr (solid n false) (pairs startB))
    (arr (solid n true) (pairs endB))))

def readout := all bs fun h => arr (both M (both (H h) full))
  (all letters fun b => all letters fun c => if okPair b c then all bs fun k =>
    arr (seek (.read h b c k)) (both (either I (V (if k then c else b)))
      (either O (V (if k then c else b)))) else arr ff ff)

def program (n : Nat) :=
  both (flags n) (both transition (both (samples n)
    (both relay (both (picks n) (both (checker n) readout)))))
def G (n) := (program n).emit n
def psi (n) := impl (conj (atom A.machine) (conj (G n) (box (G n)))) (atom A.escape)
end IK.Exact
