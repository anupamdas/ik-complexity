import IK.ExactTests
import IK.SelectModel
/-! An explicit frame witnessing the lower bound. Machine modes 0,1,2
are respectively the incoming, outgoing and spent copies. Checkers
use a cap below n on the finite chain. A shortcut across a paid
level leaves a permanent hole in the chosen address. -/
namespace IK.Exact.Witness
open F Select Round
variable {n i : Nat}

def phase : Nat → Bool | 0 => false | i+1 => !(phase i)
def credit (n i : Nat) := rounds n - 1 - i

structure Place where
  mode : Fin 3
  len : Nat
  word : Nat

def Rise (p q : Place) :=
  p.mode ≤ q.mode ∧ (p.len = 0 ∨ p.mode = q.mode) ∧
  p.len ≤ q.len ∧ ∀ j, j < p.len → p.word.testBit j = q.word.testBit j
variable {p q t : Place}
theorem Rise.refl (p) : Rise p p := ⟨by omega,.inr rfl,by omega,fun _ _ => rfl⟩
theorem Rise.trans (a : Rise p q) (b : Rise q t) : Rise p t := by
  rcases a with ⟨al,ae,aj,aw⟩
  rcases b with ⟨bl,be,bj,bw⟩
  exact ⟨by omega,by omega,by omega,fun j h => (aw j h).trans (bw j (by omega))⟩
theorem Rise.keep (a : Rise p q) (h : 0 < p.len) : p.mode = q.mode := a.2.1.resolve_left (by omega)

def wild (i : Nat) (p : Place) (h : Bool) :=
  p.mode = 2 ∨ (p.mode = 1 ∧ h ≠ phase i)
theorem wild_later {h} (l : Rise p q) (a : wild i p h) : wild i q h := by
  have b := l.1; unfold wild at *; rcases a with a|⟨a,u⟩
  · left; omega
  · by_cases d : q.mode = 2
    · exact .inl d
    · exact .inr ⟨by omega,u⟩

/-- A checker at index j carries j+1 choices. Hole n means unbroken. -/
structure C (n i : Nat) where
  h : Bool
  j : Nat
  w : Nat
  cap : Nat
  hole : Nat
  real : Bool
  below : j < cap
  bound : cap ≤ n
  skipOK : hole = n ∨ (hole < j ∧ cap = n)
  sound : real = true → hole = n ∧ cap = n ∧ i < last n

variable {a b c : C n i}

theorem C.lt (a : C n i) : a.j < n := Nat.lt_of_lt_of_le a.below a.bound
theorem C.kept (a : C n i) : a.j ≠ a.hole := by
  have z := a.skipOK; have y := a.lt; omega

def Same (a b : C n i) := a.cap = b.cap ∧ a.hole = b.hole ∧ a.real = b.real
def Step (a b : C n i) :=
  a.j+1 < a.cap ∧ a.j < b.j ∧ a.h = b.h ∧
  (∀ k, k ≤ a.j → a.w.testBit k = b.w.testBit k) ∧
  ((Same a b ∧ (a.cap = n ∨ b.j = a.j+1)) ∨
    (a.cap < n ∧ a.j+1 < b.j ∧ b.cap = n ∧ b.hole = a.j+1 ∧ b.real = false))

def Entry (n i : Nat) (p : Place) (c : C n i) :=
  (wild i p c.h ∧ c.cap = n ∧ c.hole = n ∧ c.real = false) ∨
  (c.h = phase i ∧ 0 < credit n i ∧
   ((n ≤ credit n i ∧ c.real = true) ∨
    (credit n i < n ∧ c.real = false ∧
      ((c.j = 0 ∧ c.cap = credit n i ∧ c.hole = n) ∨
       (0 < c.j ∧ c.cap = n ∧ c.hole = 0)))))

theorem Entry.later (l : Rise p q) (u : Entry n i p c) : Entry n i q c := by
  rcases u with ⟨e,h⟩|u
  · exact .inl ⟨wild_later l e,h⟩
  · exact .inr u

theorem Step.full (s : Step a b) (h : b.hole = n) (j : b.j = n-1) :
    a.cap = n ∧ a.hole = n ∧ Same a b := by
  have l := b.lt; have u := b.below; have v := b.bound
  rcases s.2.2.2.2 with ⟨m,_⟩|m
  · exact ⟨by have := m.1; omega, m.2.1.trans h,m⟩
  · omega

theorem Entry.full (e : Entry n i p a) (s : Step a b) (h : b.hole = n) (j : b.j = n-1) :
    Entry n i p b := by
  obtain ⟨f,g,⟨m,t,v⟩⟩ := s.full h j
  have ph := s.2.2.1
  rcases e with ⟨w,_,_,r⟩|⟨w,x,y|⟨y,z,z'⟩⟩
  · exact .inl ⟨ph ▸ w,m.symm.trans f,h,v.symm.trans r⟩
  · exact .inr ⟨ph.symm.trans w,x,.inl ⟨y.1,v.symm.trans y.2⟩⟩
  · have l := a.lt; omega

theorem Step.compose (s : Step a b) (t : Step b c) (h : c.hole = n) (j : c.j = n-1) :
    Step a c := by
  obtain ⟨f,g,⟨m,u,v⟩⟩ := t.full h j
  refine ⟨s.1,Nat.lt_trans s.2.1 t.2.1,s.2.2.1.trans t.2.2.1,
    fun k hk => (s.2.2.2.1 k hk).trans (t.2.2.2.1 k (by have := s.2.1; omega)),?_⟩
  rcases s.2.2.2.2 with ⟨⟨l,r,q⟩,_⟩|a'
  · exact .inl ⟨⟨l.trans m,r.trans u,q.trans v⟩,.inl (l.trans f)⟩
  · have := b.lt; omega

/-- Modes along machine edges. -/
def To (p q : Place) :=
  p.len = q.len ∧ p.word = q.word ∧ (p.mode = 2 ∨ (p.mode = 1 ∧ q.mode = 0))

theorem To.forth (e : To p q) (l : Rise p t) : ∃ v, To t v ∧ Rise q v := by
  refine ⟨⟨q.mode,t.len,t.word⟩,⟨rfl,rfl,?_⟩,⟨by exact Fin.le_refl _,.inr rfl,?_,?_⟩⟩
  · have := l.1; have := e.2.2; simp only; omega
  · exact e.1 ▸ l.2.2.1
  · intro j h
    change q.word.testBit j = t.word.testBit j
    rw [←e.2.1]; exact l.2.2.2 j (by have := e.1; omega)

theorem To.back (e : To p q) (l : Rise q t) : ∃ u, To u t ∧ Rise p u := by
  let m : Fin 3 := if p.mode = q.mode ∨ q.mode = t.mode then p.mode else 2
  refine ⟨⟨m,t.len,t.word⟩,⟨rfl,rfl,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · change m = 2 ∨ m = 1 ∧ t.mode = 0
    have := e.2.2; unfold m; split <;> omega
  · change p.mode ≤ m; unfold m; split <;> omega
  · change p.len = 0 ∨ p.mode = m
    have := e.1; have := l.2.1; unfold m; split <;> omega
  · exact e.1.symm ▸ l.2.2.1
  · intro j h
    change p.word.testBit j = t.word.testBit j
    rw [e.2.1]; exact l.2.2.2 j (by have := e.1; omega)

inductive World (n : Nat) where
  | mac (i : Nat) (p : Place)
  | chk {i : Nat} (a : C n i) (p : Place)

open World
inductive Le : World n → World n → Prop where
  | mac (i) {p q} (l : Rise p q) : Le (.mac i p) (.mac i q)
  | chk {i} (a : C n i) {p q} (l : Rise p q) : Le (.chk a p) (.chk a q)

inductive Edge : World n → World n → Prop where
  | next {i p q} (h : 0 < credit n i) (e : To p q) : Edge (.mac i p) (.mac (i+1) q)
  | loop {i p} (h : p.mode = 2) : Edge (.mac i p) (.mac i p)
  | start {i p} {a : C n i} (e : Entry n i p a) : Edge (.mac i p) (.chk a p)
  | step {i p} {a b : C n i} (s : Step a b) : Edge (.chk a p) (.chk b p)

variable {x y z : World n}
theorem Le.refl (x : World n) : Le x x := by
  cases x
  · exact .mac _ (.refl _)
  · exact .chk _ (.refl _)
theorem Le.trans (l : Le x y) (m : Le y z) : Le x z := by
  cases l with
  | mac i a => cases m with | mac _ b => exact .mac i (a.trans b)
  | chk c a => cases m with | chk _ b => exact .chk c (a.trans b)
theorem Edge.forth (e : Edge x y) (l : Le x z) : ∃ v, Edge z v ∧ Le y v := by
  cases e with
  | next h u =>
    cases l with | mac _ l =>
      obtain ⟨v,a,b⟩ := u.forth l
      exact ⟨_,.next h a,.mac _ b⟩
  | loop h =>
    cases l with | mac _ l =>
      have := l.1; exact ⟨_,.loop (by omega),.mac _ l⟩
  | start e => cases l with | mac _ l => exact ⟨_,.start (e.later l),.chk _ l⟩
  | step e => cases l with | chk _ l => exact ⟨_,.step e,.chk _ l⟩
theorem Edge.back (e : Edge x y) (l : Le y z) : ∃ u, Edge u z ∧ Le x u := by
  cases e with
  | next h u =>
    cases l with | mac _ l =>
      obtain ⟨v,a,b⟩ := u.back l
      exact ⟨_,.next h a,.mac _ b⟩
  | loop h =>
    cases l with | mac _ l =>
      have := l.1; exact ⟨_,.loop (by omega),.mac _ l⟩
  | start e => cases l with | chk _ l => exact ⟨_,.start (e.later l),.mac _ l⟩
  | step e => cases l with | chk _ l => exact ⟨_,.step e,.chk _ l⟩
end IK.Exact.Witness
