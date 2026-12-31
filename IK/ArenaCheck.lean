import IK.ArenaGame
import IK.MatrixCheck
/-! Compilable local tests for the fixed-depth arena.
At depth d use
  Play (width n d) (questions n d) n (initial w n d)
    (ok w n d) (done w n d) (reply w n d).
The pad n is at least tower (w.length+3) d. The stock consists of
every complete formula prefix at a bit offset in w. Membership is
tested using Scan.well, and the residual depth with Scan.within.
The only recursion here is on fixed depth parameters. -/
namespace IK.Arena
open Resource Resource.Stack Resource.Scan Matrix

/-- All indices below cap are available to the first l+1 levels. -/
def cap (n : Nat) : Nat → Nat
 | 0 => n
 | l+1 => cap n l * n + n

def width (n d : Nat) := cap n d * (n+1)
def questions (n d : Nat) := ((d+1)*cap n d)*n
def query (n d l x i : Nat) := (l*cap n d+x)*n+i
def node (n x j : Nat) := (x+1)*n+j
def active (n : Nat) (s : Word) (x : Nat) := bit s (x*(n+1)+n)
def mark (n : Nat) (s : Word) (x i : Nat) := bit s (x*(n+1)+i)
def arc (n : Nat) (s : Word) (x y : Nat) :=
  ∃ j, j < n ∧ y = node n x j ∧ active n s y

def reach (n : Nat) (s : Word) : Nat → Nat → Prop
 | 0,x => x < n ∧ active n s x
 | l+1,x => ∃ p, p < cap n l ∧ reach n s l p ∧ arc n s p x

def labels (w : Word) (n : Nat) (s t : Word) (x y : Nat) :=
  ∀ i, i < w.length → start w i → mark n s x i → mark n t y i

def dominates (w : Word) (n : Nat) (s t : Word) : Nat → Nat → Nat → Prop
  | 0,x,y => labels w n s t x y
  | r+1,x,y => labels w n s t x y ∧
      ∀ j, j < n → active n s (node n x j) →
        ∃ k, k < n ∧ active n t (node n y k) ∧ dominates w n s t r (node n x j) (node n y k)

def travel (w : Word) (n : Nat) (s t : Word) : Nat → Nat → Nat → Nat → Prop
  | 0,r,x,y => dominates w n s t r x y
  | l+1,r,x,y => dominates w n s t r x y ∧
      ∃ p, p < cap n l ∧ arc n s p x ∧
      ∃ q, q < cap n l ∧ arc n t q y ∧ travel w n s t l (r+1) p q

def coherent (w : Word) (n : Nat) (s : Word) (x : Nat) :=
  ∀ i, i < w.length → start w i → ∀ j, j < w.length → start w j →
    partAt w i = partAt w j → mark n s x i → mark n s x j

def relevant (w : Word) (r i : Nat) := within r (partAt w i) ≠ []

def localAt (w : Word) (n : Nat) (s : Word) (x i : Nat) :=
  (tagAt w i = [false,false,true] → ¬ mark n s x i) ∧
  (tagAt w i = [false,true,false] →
    (mark n s x i ↔ mark n s x (child i) ∧ mark n s x (sibling w i))) ∧
  (tagAt w i = [false,true,true] →
    (mark n s x i ↔ mark n s x (child i) ∨ mark n s x (sibling w i))) ∧
  (tagAt w i = [true,false,false] →
    mark n s x i → mark n s x (child i) → mark n s x (sibling w i)) ∧
  (tagAt w i = [true,false,true] →
    mark n s x i → ∀ j, j < n → active n s (node n x j) → mark n s (node n x j) (child i)) ∧
  (tagAt w i = [true,true,false] →
    (mark n s x i ↔ ∃ j, j < n ∧ active n s (node n x j) ∧ mark n s (node n x j) (child i)))

def checkLevel (w : Word) (n : Nat) (s : Word) (l r : Nat) :=
  ∀ x, x < cap n l → reach n s l x → coherent w n s x ∧
    ∀ i, i < w.length → start w i → relevant w r i → localAt w n s x i

def checks (w : Word) (n : Nat) (s : Word) : Nat → Nat → Prop
  | 0,l => checkLevel w n s l 0
  | r+1,l => checkLevel w n s l (r+1) ∧ checks w n s r (l+1)

def hit (w : Word) (n : Nat) (t : Word) (y i : Nat) :=
  (tagAt w i = [true,false,false] → mark n t y (child i) ∧ ¬mark n t y (sibling w i)) ∧
  (tagAt w i = [true,false,true] →
    ∃ j, j < n ∧ active n t (node n y j) ∧ ¬mark n t (node n y j) (child i))

def demand (w : Word) (n : Nat) (s : Word) (x i : Nat) :=
  ¬mark n s x i ∧ (tagAt w i = [true,false,false] ∨ tagAt w i = [true,false,true])

def answers (w : Word) (n d : Nat) (s : Word) (c : Nat) (t : Word) (l r : Nat) :=
  ∀ x, x < cap n l → reach n s l x → ∀ i, i < w.length → start w i → relevant w r i →
    query n d l x i = c → demand w n s x i →
      ∃ y, y < cap n l ∧ reach n t l y ∧ travel w n s t l r x y ∧ hit w n t y i

def responses (w : Word) (n d : Nat) (s : Word) (c : Nat) (t : Word) : Nat → Nat → Prop
  | 0,l => answers w n d s c t l 0
  | r+1,l => answers w n d s c t l (r+1) ∧ responses w n d s c t r (l+1)

def initial (w : Word) (n d : Nat) (s : Word) :=
  well w ≠ [] ∧ within d w ≠ [] ∧ ∃ x, x < n ∧ active n s x ∧ ¬mark n s x 0

def ok (w : Word) (n d : Nat) (s : Word) (_ : Nat) := checks w n s d 0
def reply (w : Word) (n d : Nat) (s : Word) (c : Nat) (t : Word) := responses w n d s c t d 0
def done (w : Word) (n d : Nat) (s : Word) (c : Nat) := reply w n d s c s

def game (w : Word) (n d : Nat) :=
  Play (width n d) (questions n d) n (initial w n d) (ok w n d) (done w n d) (reply w n d)

end IK.Arena
