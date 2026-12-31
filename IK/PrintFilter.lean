import IK.BoardSchema
/-! Instrumentation for the board compiler, part 1.

A word holds an index, pointer, tag or tile identifier. A comparison of
two tile identifiers costs one operation. Products have bounded arity.
We use conservative word charges for allocating list cells, accessing
fields, arithmetic, testing tags and jumping. The counters describe the
algorithm on these data structures. They do not measure Lean evaluation.
The four scans share the materialised lists of letters and pairs.
-/
namespace IK.Print
open Tile F Resource Profiles
variable {α β γ : Type}

structure Run (α : Type) where
  out : α
  steps : Nat

def entries (B : Square γ) := B.tiles.length + B.initial.length + B.final.length +
    B.horizontal.length + B.vertical.length

/-- Linear search includes the last unsuccessful probe when absent. -/
def lookup [DecidableEq α] (x : α) : List α → Run (Bool × Nat)
 | [] => ⟨(false,0),2⟩
 | y::l => if x = y then ⟨(true,0),12⟩ else
    let r := lookup x l
    ⟨(r.out.1,r.out.2+1),r.steps+12⟩

theorem lookup_ok [DecidableEq α] (x : α) (l : List α) :
    (lookup x l).out = (decide (x ∈ l),l.idxOf x) ∧ (lookup x l).steps ≤ 12*l.length+2 := by
  induction l with
  | nil => simp [lookup]
  | cons y l ih =>
    rw [lookup]
    split
    · next e => subst y; simp [List.idxOf_cons]; omega
    · next e =>
        have t : (y == x) = false := by simp [Ne.symm e]
        simp [t,List.idxOf_cons,e,Ne.symm e,ih.1]; omega

/-- Materialise the Cartesian product, charging one pass over the
left list and a complete pass over the right for each left entry. -/
def product (l : List α) (r : List β) : Run (List (α × β)) :=
  ⟨cross Prod.mk l r,12*(1+l.length+l.length*r.length)⟩

def reject [DecidableEq β] (key : α → β) (allowed : List β) : List α → Run (List α)
 | [] => ⟨[],1⟩
 | x::l =>
    let t := lookup (key x) allowed
    let y := reject key allowed l
    ⟨if t.out.1 then y.out else x::y.out, y.steps+t.steps+8⟩

theorem rejected [DecidableEq β] (key : α → β) (allowed : List β) (l : List α) :
    (reject key allowed l).out = l.filter (fun x => decide (key x ∉ allowed)) ∧
    (reject key allowed l).steps ≤ 1+l.length*(12*allowed.length+10) := by
  induction l with
  | nil => simp [reject]
  | cons x l ih =>
    obtain ⟨h,e⟩ := lookup_ok (key x) allowed
    simp only [reject,ih.1,h,List.filter_cons,List.length_cons]
    exact ⟨by by_cases t : key x ∈ allowed <;> simp [t],by rw [Nat.succ_mul]; omega⟩

abbrev PairList (γ : Type) := List (Letter γ × Letter γ)
structure Missing (γ : Type) where
  hor : PairList γ
  ver : PairList γ
  ini : PairList γ
  fin : PairList γ

variable [DecidableEq γ] (B : Square γ)
def missing : Run (Missing γ) :=
  let a := product [false,true] B.tiles
  let p := product a.out a.out
  let h := reject id B.horizontal p.out
  let v := reject id B.vertical p.out
  let i := reject Prod.fst B.initial p.out
  let f := reject Prod.fst B.final p.out
  ⟨⟨h.out,v.out,i.out,f.out⟩,a.steps+p.steps+h.steps+v.steps+i.steps+f.steps+
    10*(entries B+1)⟩
def forbidden : Missing γ :=
  ⟨Rank.Board.illegal B (fun p => p ∈ B.horizontal),
   Rank.Board.illegal B (fun p => p ∈ B.vertical),
   Rank.Board.illegal B (fun p => p.1 ∈ B.initial),
   Rank.Board.illegal B (fun p => p.1 ∈ B.final)⟩
theorem missing_ok : (missing B).out = forbidden B := by
  change Missing.mk (reject id B.horizontal B.pairs).out (reject id B.vertical B.pairs).out
    (reject Prod.fst B.initial B.pairs).out (reject Prod.fst B.final B.pairs).out = _
  rw [(rejected ..).1,(rejected ..).1,(rejected ..).1,(rejected ..).1]
  simp [forbidden,Rank.Board.illegal]

def filterCost (n : Nat) :=
  let a := 2*n
  let p := a*a
  let s := 1+p*(12*n+10)
  12*(1+2+a)+12*(1+a+p)+s+s+s+s+10*(n+1)

theorem filter_bound {n} (e : entries B ≤ n) : (missing B).steps ≤ filterCost n := by
  have t := e; unfold entries at t
  have z : B.tiles.length ≤ n := by omega
  have l : B.letters.length ≤ 2*n := by
    rw [Square.letters,cross_length]; exact Nat.mul_le_mul_left 2 z
  have p : B.pairs.length ≤ (2*n)*(2*n) := by
    rw [Square.pairs,cross_length]; exact Nat.mul_le_mul l l
  have bound {β} [DecidableEq β] (key : Letter γ × Letter γ → β) (k : List β)
      (u : k.length ≤ n) : (reject key k B.pairs).steps ≤ 1+(2*n)*(2*n)*(12*n+10) :=
    Nat.le_trans (rejected ..).2 (Nat.add_le_add_left (Nat.mul_le_mul p
      (Nat.add_le_add_right (Nat.mul_le_mul_left 12 u) _)) _)
  have f : (product [false,true] B.tiles).steps ≤ 12*(1+2+2*n) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 z) _)
  have g : (product B.letters B.letters).steps ≤ 12*(1+2*n+2*n*(2*n)) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_left l _) (Nat.mul_le_mul l l))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add f g) (bound id B.horizontal (by omega)))
    (bound id B.vertical (by omega))) (bound Prod.fst B.initial (by omega)))
    (bound Prod.fst B.final (by omega))) (Nat.mul_le_mul_left _ (Nat.succ_le_succ e))

theorem filter_poly : Polynomial filterCost := by
  unfold filterCost; dsimp only
  repeat' first | exact Polynomial.base | exact Polynomial.const _ | apply Polynomial.add | apply Polynomial.mul
end IK.Print
