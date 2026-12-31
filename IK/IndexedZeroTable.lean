import IK.ResourceTime

/-!
Input convention for the indexed searches. Names in the search
are natural-number addresses, with one row per distinct subformula
on a shared stock. The input constructor describes the representation,
not an operation of either search program.
-/
namespace IK.IndexedZero

structure Row where
  tag : Nat
  left : Nat
  right : Nat
  depth : Nat
deriving Repr

structure Input where
  ms : Array Row
  ids : List Nat
  root : Nat
deriving Repr

def fetch (u : Input) (x : Nat) := u.ms[x]?.getD ⟨0,0,0,0⟩

variable {α : Type} [DecidableEq α] {S : List (F α)} {a b : F α}

def idx (S : List (F α)) (a : F α) := S.idxOf a

def row (S : List (F α)) (a : F α) : Row :=
  match a with
  | .atom _ => ⟨0,0,0,0⟩
  | .bot => ⟨1,0,0,0⟩
  | .conj x y => ⟨2,idx S x,idx S y,a.md⟩
  | .disj x y => ⟨3,idx S x,idx S y,a.md⟩
  | .impl x y => ⟨4,idx S x,idx S y,a.md⟩
  | .box x => ⟨5,idx S x,0,a.md⟩
  | .dia x => ⟨6,idx S x,0,a.md⟩

def input (S : List (F α)) (a : F α) : Input :=
  ⟨(S.map (row S)).toArray, S.map (idx S), idx S a⟩

theorem at_idx (h : a ∈ S) : S[idx S a]? = some a := by
  unfold idx
  induction S with
  | nil => contradiction
  | cons b S ih =>
    by_cases v : b = a
    · subst b; rw [List.idxOf_cons_self]; rfl
    · have u := ih ((List.mem_cons.mp h).resolve_left (Ne.symm v))
      rw [List.idxOf_cons]
      have ne : (b == a) = false := by simp [v]
      rw [ne]; exact u

theorem idx_lt (h : a ∈ S) : idx S a < S.length :=
  (List.getElem?_eq_some_iff.mp (at_idx h)).choose

theorem idx_inj (h : a ∈ S) (k : b ∈ S) : idx S a = idx S b ↔ a = b := by
  constructor
  · intro e
    have d := at_idx h
    rw [e,at_idx k] at d
    exact (Option.some.inj d).symm
  · exact congrArg (idx S)

theorem fetch_idx (g : F α) (h : a ∈ S) : fetch (input S g) (idx S a) = row S a := by
  simp only [fetch,input,List.getElem?_toArray,List.getElem?_map,at_idx h]; rfl

theorem size (g : F α) (S : List (F α)) :
    (input S g).ms.size = S.length ∧ (input S g).ids.length = S.length := by
  simp [input]

theorem row_depth (S : List (F α)) (a : F α) : (row S a).depth = a.md := by
  cases a <;> rfl

end IK.IndexedZero
