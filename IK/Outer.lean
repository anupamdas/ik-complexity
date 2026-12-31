import IK.Read
/-! Outer game obligations. The printed formulas consist of one
copy each of start, exclusivity, step and last-step constraints. -/
namespace IK.Double
open Tile F Select IPC Carry
variable {K : Model A} {m w : Nat} {x y : K.W}

def outer (m : Nat) := play free.tiles H
  (fun b : Bool => if b then same m next else same m Prod.fst)
def guarded (a b : F A) := impl (conj (L .done) a) (disj (L .spent) b)
def rules (m : Nat) :=
  let P := outer m
  conj (guarded top (conj exactV (excl P false)))
    (conj (guarded (constant m false) (P.beginAt false))
      (conj (guarded (nowrap m) (two P false [true]))
        (guarded (constant m true) (two P false []))))

def AtEnd (K : Model A) (x : K.W) (m : Nat) :=
  let P := outer m
  (K.sat exactV x ∧ K.sat (excl P false) x) ∧
  (K.sat (constant m false) x → K.sat (P.beginAt false) x) ∧
  (K.sat (nowrap m) x → K.sat (two P false [true]) x) ∧
  (K.sat (constant m true) x → K.sat (two P false []) x)

theorem rules_iff : K.sat (rules m) x ↔
    ∀ y, K.le x y → K.sat (L .done) y → ¬K.sat (L .spent) y → AtEnd K y m := by
  constructor
  · intro h y l d f
    exact ⟨(h.1 y l ⟨d,K.always⟩).resolve_left f,fun p => (h.2.1 y l ⟨d,p⟩).resolve_left f,
      fun p => (h.2.2.1 y l ⟨d,p⟩).resolve_left f,fun p => (h.2.2.2 y l ⟨d,p⟩).resolve_left f⟩
  · intro h
    have r {a b} (t : ∀ y, AtEnd K y m → K.sat a y → K.sat b y) : K.sat (guarded a b) x := by
      intro y l p
      by_cases g : K.sat (L .spent) y
      · exact .inl g
      · exact .inr (t y (h y l p.1 g) p.2)
    exact ⟨r (fun _ t _ => t.1),r (fun _ t => t.2.1),r (fun _ t => t.2.2.1),
      r (fun _ t => t.2.2.2)⟩

def Acts (M : Model (Flag Unit)) (x : M.W) (m w : Nat) :=
  let Q := board free (size m)
  (w = 0 → M.sat (Q.beginAt w) x) ∧ M.sat (excl Q w) x ∧
  (w+1 < size (size m) → M.sat (two Q w [w+1]) x) ∧
  (w = size (size m)-1 → M.sat (two Q w []) x)

def R (K : Model A) (m : Nat) (x : K.W) (a : F A) (b : F (Flag Unit)) :=
  ∀ y, K.le x y → (K.sat a y ↔ (upper K m).sat b y)
namespace R
variable {a c : F A} {b d : F (Flag Unit)} {ι : Type}
theorem both (u : R K m x a b) (v : R K m x c d) :
    R K m x (conj a c) (conj b d) := fun y l => and_congr (u y l) (v y l)
theorem either (u : R K m x a b) (v : R K m x c d) :
    R K m x (disj a c) (disj b d) := fun y l => or_congr (u y l) (v y l)
theorem arr (u : R K m x a b) (v : R K m x c d) :
    R K m x (impl a c) (impl b d) :=
  fun _ l => forall_congr' fun z => imp_congr_ctx Iff.rfl
    (fun e => imp_congr (u z (K.trans l e)) (v z (K.trans l e)))
theorem every {l : List ι} {f : ι → F A} {g : ι → F (Flag Unit)}
    (h : ∀ a, R K m x (f a) (g a)) : R K m x (each l f) (each l g) := by
  intro y u; rw [each_sat,each_sat]
  exact forall_congr' fun t => imp_congr Iff.rfl (h t y u)
theorem anyOf {l : List ι} {f : ι → F A} {g : ι → F (Flag Unit)}
    (h : ∀ a, R K m x (f a) (g a)) : R K m x (someF l f) (someF l g) := by
  intro y u; rw [some_sat,some_sat]
  exact exists_congr fun t => and_congr Iff.rfl (h t y u)
theorem letter (q) : R K m x (external m q) (atom q) := fun _ _ => Iff.rfl
end R

def loc (w : Nat) (b : Bool) := if b then w+1 else w
namespace Word
variable (h : Word K x m w)
include h
theorem letter (b u t) : R K m x ((outer m).commit b u t)
    ((board free (size m)).commit (loc w b) u t) := by
  have cmp : R K m x (if b then same m next else same m Prod.fst) (code (size m) (loc w b)) := by
    intro y l
    cases b
    · exact (h.more l).matching Prod.fst (fun _ _ => rfl)
    · exact (h.more l).matching next (fun i _ => successor w i)
  exact ((R.letter .sample).both cmp).arr (R.letter (.val u t))
theorem res (b u) : R K m x ((outer m).respond b u)
    ((board free (size m)).respond (loc w b) u) :=
  R.anyOf (l:=free.tiles) (h.letter b u)
theorem fill (b) : R K m x ((outer m).filled b) ((board free (size m)).filled (loc w b)) :=
  (h.res b false).either (h.res b true)
theorem first : R K m x ((outer m).beginAt false) ((board free (size m)).beginAt w) :=
  ((R.letter .active).arr ((R.letter .spent).either (h.fill false))).arr (R.letter .start)
theorem unique_move : R K m x (excl (outer m) false) (excl (board free (size m)) w) :=
  R.every fun t => R.every fun v =>
    ((R.letter .active).both ((h.letter false false t).both
      (h.letter false true v))).arr (R.letter .spent)
theorem step (l : List Bool) : R K m x (two (outer m) false l)
    (two (board free (size m)) w (l.map (loc w))) := by
  have g (u) : R K m x ((outer m).goal false u l)
      ((board free (size m)).goal w u (l.map (loc w))) := by
    cases l with
    | nil => exact ((h.res false u).both (R.letter .done)).arr (R.letter .spent)
    | cons s l =>
      exact (h.res false u).arr ((R.letter .spent).either (h.fill s))
  have p (u) := (R.letter .active).arr ((g u).arr
    ((R.letter .spent).either (h.fill false)))
  exact (p false).both (p true)

theorem actions (t : AtEnd K x m) : Acts (upper K m) x m w := by
  have e := K.refl x
  refine ⟨fun z => (h.first x e).mp (t.2.1 (h.fixed _ ?_)),
    (h.unique_move x e).mp t.1.2,fun u =>
    (h.step [true] x e).mp (t.2.2.1 (h.no_overflow u)),fun z =>
    (h.step [] x e).mp (t.2.2.2 (h.fixed _ ?_))⟩
  · intro i _; simp [z]
  · intro i a; rw [z,size,Nat.testBit_two_pow_sub_one]; simp [a]

theorem realize_rules (u : Acts (upper K m) x m w)
    (first : K.sat (constant m false) x → w = 0)
    (last : K.sat (constant m true) x → w = size (size m)-1)
    (inc : K.sat (nowrap m) x → w+1 < size (size m)) : AtEnd K x m := by
  have e := K.refl x
  exact ⟨⟨h.unique,(h.unique_move x e).mpr u.2.1⟩,fun p => (h.first x e).mpr (u.1 (first p)),
    fun p => (h.step [true] x e).mpr (u.2.2.1 (inc p)),
    fun p => (h.step [] x e).mpr (u.2.2.2 (last p))⟩
end Word
end IK.Double
