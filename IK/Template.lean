import IK.Conditions
/-! The depth-one game template. A constraint forbids designated
pairs of committed letters at the positions selected by its guard.
The printed formula contains no enumeration of the positions. -/
namespace IK.Tile
open F Select
variable {α γ ι : Type} {m i j : Nat}

inductive Flag (γ : Type) where
 | start | active | spent | done | sample
 | bit (k : Nat) (b : Bool)
 | val (u : Bool) (a : γ)
deriving DecidableEq, Repr

abbrev Letter (γ : Type) := Bool × γ
abbrev Ban (γ : Type) := Cond × Letter γ × Letter γ
structure Game (γ : Type) where
  tiles : List γ
  bans : List (Ban γ)
deriving Repr

def play (T : List γ) (D : Flag γ → F α) (test : ι → F α) : Play α ι γ where
  start := D .start
  active := D .active
  spent := D .spent
  done := D .done
  tiles := T
  commit i u a := impl (conj (D .sample) (test i)) (D (.val u a))

def code (m i : Nat) : F (Flag γ) :=
  each (List.range m) (fun k => atom (.bit k (i.testBit k)))

def board (G : Game γ) (m) := play G.tiles atom (code m)

abbrev LetterVar (γ : Type) (m : Nat) := Sym (Flag γ) (m+m)
def data (a : Flag γ) : F (LetterVar γ m) := atom (.data a)

def ask (m : Nat) (s : Bool) (k : Nat) (v : Bool) : F (LetterVar γ m) :=
  conj (literal m s k v) (data (.bit k v))
def compare (m : Nat) (s : Bool) : F (LetterVar γ m) :=
  each (List.range m) fun k => disj (ask m s k false) (ask m s k true)
def pattern (G : Game γ) (m) := play G.tiles data (compare m)

def excl (P : Play α ι γ) (i : ι) :=
  each P.tiles fun a => each P.tiles fun b => P.forbid i false true a b

def pairBan (P : Play α ι γ) (i j : ι) (a b : Letter γ) :=
  impl (conj P.done (conj (P.commit i a.1 a.2) (P.commit j b.1 b.2))) P.spent

def two (P : Play α ι γ) (i : ι) (l : List ι) :=
  conj (P.step i false l) (P.step i true l)

def template (G : Game γ) (m : Nat) : F (LetterVar γ m) :=
  let P := pattern G m
  conj (impl (Cond.emitC m (Cond.constBits false false m)) (P.beginAt false))
    (conj (excl P false)
      (conj (impl (Cond.emitC m (Cond.inc m)) (two P false [true]))
        (conj (impl (Cond.emitC m (Cond.constBits false true m)) (two P false []))
          (each G.bans fun t =>
            impl (Cond.emitC m t.1) (pairBan P false true t.2.1 t.2.2)))))

def formula (G : Game γ) (m : Nat) := query Flag.start (template G m)

variable {M : Model (Flag γ)} {x : M.W} {G : Game γ}

def Duties (G : Game γ) (m : Nat) (M : Model (Flag γ)) (x : M.W) :=
  let P := board G m
  M.sat (P.beginAt 0) x ∧
  (∀ i, i < size m → M.sat (excl P i) x) ∧
  (∀ i, i+1 < size m → M.sat (two P i [i+1]) x) ∧
  M.sat (two P (size m-1) []) x ∧
  (∀ i, i < size m → ∀ j, j < size m → ∀ t ∈ G.bans, Cond.holds i j t.1 →
    M.sat (pairBan P i j t.2.1 t.2.2) x)

abbrev readAt (M : Model (Flag γ)) (m i j) := atWord M (pack m i j) (m+m)

def Link (M : Model (Flag γ)) (m i j : Nat) (a : F (LetterVar γ m)) (b : F (Flag γ)) :=
  ∀ x : M.W, (readAt M m i j).sat a x ↔ M.sat b x

namespace Link
variable {a c : F (LetterVar γ m)} {b d : F (Flag γ)}
theorem both (u : Link M m i j a b) (v : Link M m i j c d) :
    Link M m i j (conj a c) (conj b d) := fun x => and_congr (u x) (v x)
theorem either (u : Link M m i j a b) (v : Link M m i j c d) :
    Link M m i j (disj a c) (disj b d) := fun x => or_congr (u x) (v x)
theorem arr (u : Link M m i j a b) (v : Link M m i j c d) :
    Link M m i j (impl a c) (impl b d) :=
  fun _ => forall_congr' fun y => imp_congr Iff.rfl (imp_congr (u y) (v y))
theorem letter (q : Flag γ) : Link M m i j (data q) (atom q) := fun _ => Iff.rfl
theorem every {l : List ι} {f : ι → F (LetterVar γ m)} {g : ι → F (Flag γ)}
    (h : ∀ a, Link M m i j (f a) (g a)) : Link M m i j (each l f) (each l g) := by
  intro x; rw [each_sat,each_sat]
  exact forall_congr' fun t => imp_congr Iff.rfl (h t x)
theorem anyOf {l : List ι} {f : ι → F (LetterVar γ m)} {g : ι → F (Flag γ)}
    (h : ∀ a, Link M m i j (f a) (g a)) : Link M m i j (someF l f) (someF l g) := by
  intro x; rw [some_sat,some_sat]
  exact exists_congr fun t => and_congr Iff.rfl (h t x)
end Link

section
variable (M : Model (Flag γ)) (G : Game γ) (a : i < size m) (b : j < size m)
include a b
theorem compare_link (s) : Link M m i j (compare m s) (code m (addr s i j)) := by
  apply Link.every
  intro k x
  simp only [ask,readAt,Model.sat]
  rw [bit_read M x a b,bit_read M x a b]
  cases (addr s i j).testBit k <;> simp only [Bool.false_eq_true,Bool.true_eq_false,
    false_and,true_and,or_false,false_or] <;> exact Iff.rfl

theorem commit (s u t) : Link M m i j ((pattern G m).commit s u t)
    ((board G m).commit (addr s i j) u t) :=
  ((Link.letter .sample).both (compare_link M a b s)).arr (Link.letter _)

theorem respond (s u) : Link M m i j ((pattern G m).respond s u)
    ((board G m).respond (addr s i j) u) :=
  Link.anyOf (l:=G.tiles) (commit M G a b s u)

theorem filled (s) : Link M m i j ((pattern G m).filled s)
    ((board G m).filled (addr s i j)) :=
  (respond M G a b s false).either (respond M G a b s true)
theorem beginAt : Link M m i j ((pattern G m).beginAt false) ((board G m).beginAt i) :=
  ((Link.letter .active).arr ((Link.letter .spent).either (filled M G a b false))).arr (Link.letter .start)
theorem unq : Link M m i j (excl (pattern G m) false) (excl (board G m) i) :=
  Link.every fun t => Link.every fun v =>
    ((Link.letter .active).both ((commit M G a b false false t).both
      (commit M G a b false true v))).arr (Link.letter .spent)
theorem table (t v) : Link M m i j (pairBan (pattern G m) false true t v)
    (pairBan (board G m) i j t v) :=
  ((Link.letter .done).both ((commit M G a b false t.1 t.2).both
    (commit M G a b true v.1 v.2))).arr (Link.letter .spent)
theorem moves (l : List Bool) : Link M m i j (two (pattern G m) false l)
    (two (board G m) i (l.map (fun s => addr s i j))) := by
  have g (u) : Link M m i j ((pattern G m).goal false u l)
      ((board G m).goal i u (l.map (fun s => addr s i j))) := by
    cases l with
    | nil => exact ((respond M G a b false u).both (Link.letter .done)).arr (Link.letter .spent)
    | cons s l =>
      exact (respond M G a b false u).arr ((Link.letter .spent).either (filled M G a b s))
  have h (u) := (Link.letter .active).arr ((g u).arr
    ((Link.letter .spent).either (filled M G a b false)))
  exact (h false).both (h true)

theorem guarded {c : Cond} {u v} (h : Link M m i j u v) (x : M.W) :
    (readAt M m i j).sat (impl (Cond.emitC m c) u) x ↔ (Cond.holds i j c → M.sat v x) := by
  constructor
  · intro t e
    exact (h x).mp (t x (M.refl _) ((Cond.read M x a b c).mpr e))
  · intro t y l e
    exact (h y).mpr (M.persist _ l (t ((Cond.read M y a b c).mp e)))
end
end IK.Tile
