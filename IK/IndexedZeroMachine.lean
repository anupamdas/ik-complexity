import IK.IndexedZeroTable

/-!
The depth-zero implementation of the time bound. Formula names are
addresses in the input array. Labels are linked lists of addresses,
so membership is a loop. A pool is a linked list of labels.
No operation on a pool or a label copies the tail of a list.

The transition function is independent of the formula type. Its
arguments are the indexed input and a finite-control configuration.
Only `run` iterates the transition. In particular there is no
subroutine call to the diagram predicates in the transition.
-/
namespace IK.IndexedZero

abbrev Label := List Nat
abbrev Pool := List Label

inductive Op where
  | both | either | same | implies | unlessB
deriving Repr

def Op.act : Op → Bool → Bool → Bool
  | .both, a, b => a && b
  | .either, a, b => a || b
  | .same, a, b => a == b
  | .implies, a, b => !a || b
  | .unlessB, a, b => a && !b

/-- Boolean tasks. Formula access is by number. -/
inductive Task where
  | raw (b : Bool)
  | gate (op : Op) (a b : Task)
  | has (x : Nat) (p : Label)
  | sub (p q : Label)
  | offers (p : Label) (x y : Nat) (qs : Pool)
  | one (p : Label) (x : Nat) (qs : Pool)
  | legal (p : Label) (xs : Label) (qs : Pool)
  | allHave (x : Nat) (ps : Pool)
deriving Repr

/-- A fixed fragment of the control for the current table row. -/
def cell (p : Label) (x : Nat) (qs : Pool) (r : Row) : Task :=
  if r.depth = 0 then
    let a := r.left
    let b := r.right
    match r.tag with
    | 1 => .gate .unlessB (.raw true) (.has x p)
    | 2 => .gate .same (.has x p) (.gate .both (.has a p) (.has b p))
    | 3 => .gate .same (.has x p) (.gate .either (.has a p) (.has b p))
    | 4 =>
      .gate .both (.gate .implies (.has x p) (.gate .implies (.has a p) (.has b p)))
        (.gate .either (.has x p) (.offers p a b qs))
    | _ => .raw true
  else .raw true

inductive Frame where
  | left (op : Op) (rhs : Task)
  | right (op : Op) (lhs : Bool)
deriving Repr

inductive After where
  | finish
  | store (count old : Pool) (p : Label) (rest acc : Pool)
deriving Repr

inductive Reverse where
  | extend (tail : Label)
  | start (x : Nat) (tail : Label)
  | again (count : Pool)
deriving Repr

inductive State where
  | seed (xs back : Label)
  | extend (xs : Label) (ps : Pool)
  | reverse (ps acc : Pool) (r : Reverse)
  | link (x : Nat) (tail : Label) (allRev ps acc : Pool)
  | round (count old : Pool)
  | filter (count old ps acc : Pool)
  | eval (job : Task) (stack : List Frame) (k : After)
  | ret (b : Bool) (stack : List Frame) (k : After)
  | halt (b : Bool)
deriving Repr

def arrived (ps : Pool) : Reverse → State
  | .extend xs => .extend xs ps
  | .start x xs => .link x xs ps ps []
  | .again count => .round count ps

def finish (b : Bool) : After → State
  | .finish => .halt b
  | .store count old p rest acc =>
    .filter count old rest (if b then p :: acc else acc)

/-- A single transition. Every right hand side inspects or allocates
only a bounded number of cells. No unbounded lists are compared. -/
def step (u : Input) : State → State
  | .seed [] back => .extend back [[]]
  | .seed (x::xs) back => .seed xs (x::back)
  | .extend [] ps => .round ([]::ps) ps
  | .extend (x::xs) ps => .reverse ps [] (.start x xs)
  | .reverse [] acc r => arrived acc r
  | .reverse (p::ps) acc r => .reverse ps (p::acc) r
  | .link _ xs r [] acc => .reverse r acc (.extend xs)
  | .link x xs r (p::ps) acc => .link x xs r ps ((x::p)::acc)
  | .round [] ps => .eval (.allHave u.root ps) [] .finish
  | .round (_::count) ps => .filter count ps ps []
  | .filter count _ [] acc => .reverse acc [] (.again count)
  | .filter count old (p::ps) acc =>
      .eval (.legal p u.ids old) [] (.store count old p ps acc)
  | .ret b [] k => finish b k
  | .ret b (.left op rhs::s) k => .eval rhs (.right op b::s) k
  | .ret b (.right op lhs::s) k => .ret (op.act lhs b) s k
  | .eval t s k =>
    match t with
    | .raw b => .ret b s k
    | .gate op a b => .eval a (.left op b::s) k
    | .has _ [] => .ret false s k
    | .has x (y::p) => if x = y then .ret true s k else .eval (.has x p) s k
    | .sub [] _ => .ret true s k
    | .sub (x::p) q => .eval (.gate .both (.has x q) (.sub p q)) s k
    | .offers _ _ _ [] => .ret false s k
    | .offers p a b (q::qs) =>
      .eval (.gate .either (.gate .both (.sub p q) (.gate .unlessB (.has a q) (.has b q)))
        (.offers p a b qs)) s k
    | .one p x qs => .eval (cell p x qs (fetch u x)) s k
    | .legal _ [] _ => .ret true s k
    | .legal p (x::xs) qs => .eval (.gate .both (.one p x qs) (.legal p xs qs)) s k
    | .allHave _ [] => .ret true s k
    | .allHave x (p::ps) => .eval (.gate .both (.has x p) (.allHave x ps)) s k
  | .halt b => .halt b

def run (u : Input) : Nat → State → State
  | 0, s => s
  | n+1, s => run u n (step u s)

/-- Reach a state in at most t transitions. The halt states are absorbing. -/
def Path (u : Input) (s z : State) (t : Nat) :=
  ∃ k, k ≤ t ∧ run u k s = z

def Runs (u : Input) (t : Nat) (b : Bool) :=
  Path u (.seed u.ids []) (.halt b) t

variable {u : Input} {s z y : State} {t m : Nat}

theorem run_add (u : Input) (n m : Nat) (s : State) :
    run u (n+m) s = run u m (run u n s) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add,run,ih]; rfl

theorem Path.trans (h : Path u s y t) (f : Path u y z m) : Path u s z (t+m) := by
  obtain ⟨i,p,e⟩ := h
  obtain ⟨j,q,g⟩ := f
  exact ⟨i+j,Nat.add_le_add p q,by rw [run_add,e,g]⟩

theorem Path.mono (h : Path u s z t) (e : t ≤ m) : Path u s z m := by
  obtain ⟨i,p,g⟩ := h
  exact ⟨i,Nat.le_trans p e,g⟩

theorem Path.once (e : step u s = z) : Path u s z 1 := ⟨1,Nat.le_refl _,e⟩

theorem Path.start (e : step u s = y) (f : Path u y z t) : Path u s z (t+1) :=
  by rw [Nat.add_comm]; exact (Path.once e).trans f

theorem Runs.atLimit {b : Bool} (h : Runs u t b) : run u t (.seed u.ids []) = .halt b := by
  obtain ⟨i,p,e⟩ := h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [run_add,e]
  suffices ∀ d, run u d (.halt b) = .halt b from this j
  intro d
  induction d with
  | zero => rfl
  | succ d ih => rw [run,step]; exact ih

end IK.IndexedZero
