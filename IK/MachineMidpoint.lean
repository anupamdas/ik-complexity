import IK.MachineTime
/-! A direct space-to-square construction. A row guesses a *whole*
midpoint before the first request of the next row selects one of the
two halves. This avoids compiling the reachability recursion into
a separate alternating tape program. -/
namespace IK.Machine.Midpoint
open Tile Tile.Square Profiles
variable {σ : Type} {N n : Nat} {f g x y : Tape σ}

structure Triple (σ : Type) where
  src : σ
  mid : σ
  dst : σ
deriving Repr, DecidableEq

def project (w : Window (Triple σ)) : Window σ :=
  ⟨w.left.map Triple.src,w.center.src,w.right.map Triple.src⟩

def agree (N : Nat) (f g : Tape σ) := ∀ i, i < N → f i = g i

theorem win_agree (a : agree N f g) (i) (b : i < N) : window N f i = window N g i := by
  simp only [window,a i b,a (i-1) (by omega)]
  by_cases t : i+1 < N
  · simp [t,a (i+1) t]
  · simp [t]

variable (L : Local σ)
def Reach (N : Nat) : Nat → Tape σ → Tape σ → Prop
 | 0,f,g => ∀ i, i < N → L.allowed (window N f i) false false = true ∧
                           g i = L.update (window N f i) false
 | n+1,f,g => ∃ a : Tape σ, Reach N n f a ∧ Reach N n a g

theorem substReach (t : Reach L N n f g) (a : agree N f x) (b : agree N g y) :
    Reach L N n x y := by
  induction n generalizing f g x y with
  | zero =>
    intro i u
    rw [← win_agree a i u,← b i u]
    exact t i u
  | succ n ih =>
    obtain ⟨r,h,k⟩ := t
    exact ⟨r,ih h a (fun _ _ => rfl),ih k (fun _ _ => rfl) b⟩

def base : Local (Triple σ) where
  symbols := cross (fun x z => Triple.mk x z.1 z.2) L.symbols (cross Prod.mk L.symbols L.symbols)
  covers := by
    rintro ⟨x,y,z⟩
    exact cross_mem _ (L.covers x) (cross_mem Prod.mk (L.covers y) (L.covers z))
  input := L.input.map (fun x => ⟨x,x,x⟩)
  blank := ⟨L.blank,L.blank,L.blank⟩
  accepts _ := true
  allowed _ _ _ := true
  update w _ := w.center

abbrev Panel (σ : Type) := Cell (Triple σ)
abbrev Line (σ : Type) := Row (Panel σ)

def Good (a : Panel σ) : Prop :=
  (a.tape.left = none → a.index = 0) ∧
  (a.ctl.first = true → a.tape.center.src = L.inputAt a.index ∧
                        L.accepts a.tape.center.dst = true) ∧
  (a.ctl.last = true → L.allowed (project a.tape) false false = true ∧
                        a.tape.center.dst = L.update (project a.tape) false)

def Half (a b : Panel σ) :=
  (a.tape.left = none ↔ b.tape.left = none) ∧
  (a.tape.right = none ↔ b.tape.right = none) ∧
  (if b.ctl.request then
    b.tape.center.src = a.tape.center.mid ∧ b.tape.center.dst = a.tape.center.dst
   else
    b.tape.center.src = a.tape.center.src ∧ b.tape.center.dst = a.tape.center.mid)

variable [DecidableEq σ]

instance (a) : Decidable (Good L a) := by unfold Good; infer_instance
instance (a b : Panel σ) : Decidable (Half a b) := by unfold Half; split <;> infer_instance

def cells := (base L).raw.filter (fun t => decide (Good L t))
def letters := cross Prod.mk bits (cells L)
def pairs := cross Prod.mk (letters L) (letters L)
def grid : Square (Panel σ) :=
  ⟨cells L,(pairs L).filter (fun z => decide ((base L).Adj z.1 z.2)),
    (pairs L).filter (fun z => decide (Half z.1.2 z.2.2)),
    (letters L).filter (fun z => decide (Local.Begins z)),
    (letters L).filter (fun z => decide (Local.Ends z))⟩

theorem good {a} (h : a ∈ (grid L).tiles) : Good L a :=
  of_decide_eq_true (List.mem_filter.mp h).2
theorem hor {a b} (h : (a,b) ∈ (grid L).horizontal) : (base L).Adj a b :=
  of_decide_eq_true (List.mem_filter.mp h).2
theorem ver {a b} (h : (a,b) ∈ (grid L).vertical) : Half a.2 b.2 :=
  of_decide_eq_true (List.mem_filter.mp h).2
theorem init {a} (h : a ∈ (grid L).initial) : Local.Begins a :=
  of_decide_eq_true (List.mem_filter.mp h).2
theorem final {a} (h : a ∈ (grid L).final) : Local.Ends a :=
  of_decide_eq_true (List.mem_filter.mp h).2

theorem letter {a : Letter (Panel σ)} (h : a.2 ∈ (grid L).tiles) : a ∈ letters L :=
  cross_mem Prod.mk (bit_mem a.1) h
theorem pair {a b : Letter (Panel σ)} (h : a.2 ∈ (grid L).tiles) (k : b.2 ∈ (grid L).tiles) :
    (a,b) ∈ pairs L := cross_mem Prod.mk (letter L h) (letter L k)
theorem pair_mem {a b} (h : (a,b) ∈ pairs L) :
    a.2 ∈ (grid L).tiles ∧ b.2 ∈ (grid L).tiles :=
  ⟨(Local.uncross (Local.uncross h).1).2,(Local.uncross (Local.uncross h).2).2⟩

theorem insensitive : Insensitive (grid L) := by
  constructor
  · intro a b c d t u v e
    obtain ⟨i,j⟩ := pair_mem L (List.mem_filter.mp t).1
    refine List.mem_filter.mpr ⟨pair L (u ▸ i) (v ▸ j),decide_eq_true ?_⟩
    obtain ⟨x,y,z,w,g⟩ := hor L t
    change (base L).Adj c d
    unfold Local.Adj
    rw [← u,← v]
    refine ⟨x,y,z,w,fun f => ?_⟩
    rcases e with q|⟨p,h⟩
    · exact (g f).trans q
    · have h' := (hor L h).2.1
      rw [f] at h'; contradiction
  · intro a b c d t u v
    obtain ⟨i,j⟩ := pair_mem L (List.mem_filter.mp t).1
    refine List.mem_filter.mpr ⟨pair L (u ▸ i) (v ▸ j),decide_eq_true ?_⟩
    change Half c.2 d.2
    rw [← u,← v]; exact ver L t
  · intro a b t u
    have e : a ∈ letters L := (List.mem_filter.mp t).1
    have k : a.2 ∈ (grid L).tiles := (Local.uncross e).2
    refine List.mem_filter.mpr ⟨letter L (u ▸ k),decide_eq_true ?_⟩
    unfold Local.Ends; rw [← u]; exact final L t
end IK.Machine.Midpoint
