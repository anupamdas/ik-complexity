import IK.ExactSyntax
/-! Sizes of the finite coordinate lists in the supplementary checker.
This enumeration is separate from the capped-path witness used in
the general proof. Indices start at zero. -/
namespace IK.Exact.Enumeration
open Profiles

def words : Nat → List (List Bool)
 | 0 => [[]]
 | k+1 => cross List.cons bs (words k)
def nonempty (n : Nat) := (List.range n).flatMap (fun j => words (j+1))

abbrev Choices := List (Nat × Bool)
def full (n : Nat) : List Choices := (nonempty n).map (fun v => v.zipIdx) |>.map
  (fun w => w.map (fun p => (p.2,p.1)))
def partials (n r : Nat) : List Choices :=
  ((subsets (List.range n)).filter (fun s => 0 < s.length && s.length ≤ r)).flatMap
    (fun s => (words s.length).map s.zip)

inductive Copy
 | machine
 | own (p : Choices)
 | extra (p : Choices)
 | dummy
abbrev Point := Nat × Copy × Nat × List Bool

def rows (n start : Nat) := cross Prod.mk (List.range' start (3-start)) ([] :: nonempty n)
def own (n i) := if n ≤ rounds n - 1 - i then full n else partials n (rounds n - 1 - i)
def level (n i : Nat) : List Point :=
  let make : Copy → Nat × List Bool → Point := fun kind w => (i,kind,w)
  cross make [Copy.machine] (rows n 0) ++
  cross make ((own n i).map Copy.own) (rows n 0) ++
  cross make ((full n).map Copy.extra) (rows n 1) ++
  cross make [Copy.dummy] (rows n 2)
def points (n : Nat) := (List.range (rounds n)).flatMap (level n)

def count (n i) :=
  let u := 1 + (nonempty n).length
  3*u + (own n i).length*(3*u) + (full n).length*(2*u) + u
theorem level_count (n i) : (level n i).length = count n i := by
  simp [level,count,rows,cross_length,Nat.add_comm]; omega
theorem total (n) : (points n).length = ((List.range (rounds n)).map (count n)).sum := by
  unfold points
  generalize List.range (rounds n) = l
  induction l <;> simp [level_count, *]

theorem point_counts : (points 1).length = 150 ∧ (points 2).length = 3878 := by
  rw [total,total]
  decide
end IK.Exact.Enumeration
