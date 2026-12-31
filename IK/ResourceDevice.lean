import IK.ResourceStacks
/-!
One-sided single-tape deterministic deciders with a binary input
alphabet, a finite work alphabet and two halting outcomes. The first
halt is charged. Space S means that positions 0 through S may be visited.
-/
namespace IK.Resource
open Machine Stack Profiles
variable {Q σ : Type}

structure Device (Q σ : Type) where
  raw : TM Q σ
  code : Bool → σ
  injective : ∀ {a b}, code a = code b → a = b
  nonblank : ∀ b, code b ≠ raw.blank
  stop : Q → Option Bool

namespace Device
variable (D : Device Q σ)
def start (w : Word) := D.raw.startAt (w.map D.code)
def run (w : Word) (t : Nat) := D.raw.run (D.start w) t

structure Trace (w : Word) (s t : Nat) (b : Bool) : Prop where
  safe : D.raw.safe (s+1) (D.start w) t
  pending : ∀ i < t, D.stop (D.run w i).state = none
  answer : D.stop (D.run w t).state = some b

def Decides (L : Word → Prop) (T S : Word → Nat) :=
  ∀ w, ∃ t b, D.Trace w (S w) t b ∧ t ≤ T w ∧ (b = true ↔ L w)

def Space (L : Word → Prop) (S : Nat → Nat) :=
  ∀ w, ∃ t b, D.Trace w (S w.length) t b ∧ (b = true ↔ L w)

def Time (L : Word → Prop) (T : Nat → Nat) :=
  ∀ w, ∃ s t b, D.Trace w s t b ∧ t ≤ T w.length ∧ (b = true ↔ L w)

def select (v : Bool) : TM Q σ := {D.raw with
  accepting := fun q => D.stop q == some v
  delta := fun q x a => if (D.stop q).isSome then ⟨q,x,.stay⟩ else D.raw.delta q x a}

theorem select_start (w v) : (D.select v).startAt (w.map D.code) = D.start w := rfl
theorem select_state (v c) :
    (D.select v).pad.act c false =
      if (D.stop c.state).isSome then ⟨c.state,c.tape c.head,.stay⟩ else D.raw.act c false := by
  cases h : D.stop c.state <;> simp [TM.pad,TM.act,select,h]

variable {D} {w : Word} {s t : Nat} {b : Bool}

theorem Trace.resize (a : D.Trace w s t b) {u} (e : s ≤ u) : D.Trace w u t b :=
  ⟨D.raw.enlarge (Nat.succ_le_succ e) a.safe,a.pending,a.answer⟩

theorem Trace.run_eq (a : D.Trace w s t b) (v i) :
    (D.select v).pad.run (D.start w) i = D.run w (min i t) := by
  induction i with
  | zero => rw [Nat.zero_min]; rfl
  | succ i ih =>
    rw [TM.run,ih,TM.after,select_state]
    by_cases h : i < t
    · rw [Nat.min_eq_left (Nat.le_of_lt h),Nat.min_eq_left h,a.pending _ h]; rfl
    · rw [Nat.min_eq_right (by omega : t ≤ i),Nat.min_eq_right (by omega : t ≤ i+1),a.answer]
      simp only [Option.isSome_some,if_true,shift]
      generalize D.run w t = x
      cases x
      simp only [Config.mk.injEq,true_and]
      funext j
      split
      · next e => rw [e]
      · rfl

theorem Trace.position (a : D.Trace w s t b) (v i) :
    ((D.select v).pad.run ((D.select v).startAt (w.map D.code)) i).head ≤ s := by
  rw [select_start,a.run_eq]
  exact Nat.le_of_lt_succ (D.raw.stays (c:=D.start w) (t:=min i t) (N:=s+1)
    (Nat.succ_pos _) (fun j u => a.safe _ (by omega)))

theorem Trace.time_position (a : D.Trace w s t b) (v i) :
    ((D.select v).pad.run ((D.select v).startAt (w.map D.code)) i).head ≤ t := by
  have g := (D.select v).travel (w.map D.code) (min i t)
  rw [select_start,a.run_eq,Nat.min_eq_left (Nat.min_le_right i t)] at g
  rw [select_start,a.run_eq]
  exact Nat.le_trans g (Nat.min_le_right _ _)

theorem Trace.yes (a : D.Trace w s t b) (v) : (D.select v).yes (w.map D.code) ↔ b = v := by
  unfold TM.yes
  rw [select_start]
  constructor
  · rintro ⟨i,_,u⟩
    rw [a.run_eq] at u
    change (D.stop (D.run w (min i t)).state == some v) = true at u
    by_cases l : i < t
    · rw [Nat.min_eq_left (Nat.le_of_lt l),a.pending _ l] at u
      contradiction
    · rw [Nat.min_eq_right (by omega : t ≤ i),a.answer,beq_iff_eq,Option.some.injEq] at u
      exact u
  · rintro rfl
    refine ⟨t,?_,?_⟩
    · intro i e
      rw [a.run_eq,Nat.min_eq_left (Nat.le_of_lt e),TM.enabled,select_state,a.pending i e]
      intro h j
      have l := a.safe _ e
      change room (s+1) (D.run w i).head (D.raw.act (D.run w i) false).way at l
      change (D.raw.act (D.run w i) false).way = .left at h
      rw [h] at l; exact l j
    · rw [a.run_eq,Nat.min_self]
      change (D.stop (D.run w t).state == some b) = true
      rw [a.answer,beq_iff_eq]
end Device

/-- Binary languages with a finite machine witness. -/
def DSpace (L : Word → Prop) (S : Nat → Nat) :=
  ∃ (Q σ : Type) (_ : DecidableEq Q) (_ : DecidableEq σ) (D : Device Q σ), D.Space L S

def DTime (L : Word → Prop) (T : Nat → Nat) :=
  ∃ (Q σ : Type) (_ : DecidableEq Q) (_ : DecidableEq σ) (D : Device Q σ), D.Time L T

def ExponentialSpace (d : Nat) (L : Word → Prop) :=
  ∃ p, Polynomial p ∧ DSpace L (fun n => tower (p n) d)

/-- An elementary height majorant. A fixed number of exponentials is
applied to a polynomial. No effectiveness of an arbitrary upper bound
function is required. -/
def TowerTime (L : Word → Prop) :=
  ∃ k p, Polynomial p ∧ DTime L (fun n => tower 1 (tower (p n) k + 1))

end IK.Resource
