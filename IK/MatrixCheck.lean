import IK.ScanOffsets
/-! A bounded verification predicate over three row-major Boolean
matrices. Positions in a prefix code serve as row identifiers, so no
decoded natural number is required as an atom index. -/
namespace IK.Matrix
open Resource Resource.Stack

def bit (s : Word) (i : Nat) : Prop := s[i]? = some true
def width (n : Nat) := 3*n*n
def le (n : Nat) (s : Word) (x y : Nat) := bit s (x*n+y)
def edge (n : Nat) (s : Word) (x y : Nat) := bit s (n*n+x*n+y)
def val (n : Nat) (s : Word) (i x : Nat) := bit s (2*n*n+i*n+x)

def start (w : Word) (i : Nat) := Scan.well (Scan.partAt w i) ≠ []

def ordered (n : Nat) (s : Word) :=
  (∀ x, x < n → le n s x x) ∧
  (∀ x, x < n → ∀ y, y < n → ∀ z, z < n → le n s x y → le n s y z → le n s x z)

def zig (n : Nat) (s : Word) :=
  ∀ x, x < n → ∀ y, y < n → ∀ u, u < n → edge n s x y → le n s x u →
    ∃ v, v < n ∧ edge n s u v ∧ le n s y v

def zag (n : Nat) (s : Word) :=
  ∀ x, x < n → ∀ y, y < n → ∀ v, v < n → edge n s x y → le n s y v →
    ∃ u, u < n ∧ edge n s u v ∧ le n s x u

def persistent (w : Word) (n : Nat) (s : Word) :=
  ∀ i, i < w.length → start w i → ∀ x, x < n → ∀ y, y < n →
    le n s x y → val n s i x → val n s i y

def consistent (w : Word) (n : Nat) (s : Word) :=
  ∀ i, i < w.length → start w i → ∀ j, j < w.length → start w j →
    Scan.partAt w i = Scan.partAt w j → ∀ x, x < n → val n s i x → val n s j x

open Scan

def row (w : Word) (n : Nat) (s : Word) (i x : Nat) :=
  (tagAt w i = [false,false,true] → ¬ val n s i x) ∧
  (tagAt w i = [false,true,false] →
    (val n s i x ↔ val n s (child i) x ∧ val n s (sibling w i) x)) ∧
  (tagAt w i = [false,true,true] →
    (val n s i x ↔ val n s (child i) x ∨ val n s (sibling w i) x)) ∧
  (tagAt w i = [true,false,false] →
    (val n s i x ↔ ∀ y, y < n → le n s x y → val n s (child i) y → val n s (sibling w i) y)) ∧
  (tagAt w i = [true,false,true] →
    (val n s i x ↔ ∀ y, y < n → le n s x y → ∀ z, z < n → edge n s y z → val n s (child i) z)) ∧
  (tagAt w i = [true,true,false] →
    (val n s i x ↔ ∃ z, z < n ∧ edge n s x z ∧ val n s (child i) z))

def equations (w : Word) (n : Nat) (s : Word) :=
  ∀ i, i < w.length → start w i → ∀ x, x < n → row w n s i x

def good (w : Word) (n : Nat) (s : Word) :=
  Scan.well w ≠ [] ∧ ordered n s ∧ zig n s ∧ zag n s ∧
  persistent w n s ∧ consistent w n s ∧ equations w n s ∧
  ∃ x, x < n ∧ ¬ val n s 0 x

end IK.Matrix
