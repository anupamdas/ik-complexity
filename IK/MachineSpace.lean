import IK.MachineCount
/-! Reduction from deterministic space to the specified alternating
square game. The space hypothesis measures the largest visited index
on a one-sided tape. All actions after acceptance are stationary.
The action bit is fixed to false, so this is deterministic semantics. -/
namespace IK.Machine.TM
open Profiles Tile
variable {Q σ : Type} (M : TM Q σ) {N s t : Nat} {c : Config Q σ}

def yes (w : List σ) : Prop :=
  ∃ t, (∀ j, j < t → M.pad.enabled (M.pad.run (M.startAt w) j) false) ∧
        M.accepting (M.pad.run (M.startAt w) t).state = true

def space (S : Nat → Nat) :=
  ∀ (w : List σ) (t : Nat), (M.pad.run (M.startAt w) t).head ≤ S w.length

theorem limit {S} (b : M.space S) (w : List σ)
    (u : ∀ j, j < t → M.pad.enabled (M.pad.run (M.startAt w) j) false) :
    M.pad.safe (S w.length + 1) (M.startAt w) t := by
  intro j l
  have g := b w (j+1)
  have f := u j l
  unfold legal
  rw [run] at g
  simp only [after] at g
  unfold enabled at f
  cases e : (M.pad.act (M.pad.run (M.startAt w) j) false).way <;>
    simp [e,room,shift] at * <;> omega

theorem enlarge {S N : Nat} (h : S ≤ N) (t : M.safe S c s) : M.safe N c s := by
  intro j l
  have e := t j l
  unfold legal at *
  cases d : (M.act (M.run c j) false).way <;> simp [d,room] at * <;> omega

theorem absorbing (h : M.accepting c.state = true) (t : Nat) :
    M.pad.safe N c t ∧ M.accepting (M.pad.run c t).state = true := by
  induction t with
  | zero => exact ⟨by intro _ u; omega,h⟩
  | succ t ih =>
    obtain ⟨a,b⟩ := ih
    have d : M.pad.act (M.pad.run c t) false =
        ⟨(M.pad.run c t).state,(M.pad.run c t).tape (M.pad.run c t).head,.stay⟩ := by
      unfold act; simp only [pad] at b ⊢
      simp only [b,if_true]
    constructor
    · intro i e
      by_cases q : i = t
      · subst i; rw [legal,d]; trivial
      · exact a i (by omega)
    · rw [run,after]; simp only [d]; exact b

theorem lengthen (b : M.pad.safe N c s) (h : M.accepting (M.pad.run c s).state = true)
    (l : s ≤ t) : M.pad.safe N c t ∧ M.accepting (M.pad.run c t).state = true := by
  have e := M.absorbing (N:=N) h (t-s)
  have g : M.pad.safe N c (s+(t-s)) ∧ M.accepting (M.pad.run c (s+(t-s))).state = true := by
    rw [cut,run_add]; exact ⟨⟨b,e.1⟩,e.2⟩
  rwa [Nat.add_sub_of_le l] at g

def enough (M : TM Q σ) (S N : Nat) :=
  S+1 ≤ N ∧ M.alphabet.length * (S+1) < N

theorem simulate {S : Nat → Nat} (b : M.space S) (w : List σ)
    (u : M.enough (S w.length) N) (v : M.yes w) :
    M.pad.safe N (M.startAt w) (2^(N-1)) ∧
      M.accepting (M.pad.run (M.startAt w) (2^(N-1))).state = true := by
  obtain ⟨t,g,p⟩ := v
  obtain ⟨j,l,q,e⟩ := first (P:=fun j => M.pad.accepting (M.pad.run (M.startAt w) j).state = true)
    (t:=t) p
  have d := M.limit (t:=j) b w (fun i a => g i (by omega))
  have h : (M.startAt w).head < S w.length + 1 := Nat.succ_pos _
  have small := M.pad.hit_bound h d q e
  have lim : M.pad.alphabet.length * (S w.length+1) ≤ N-1 := Nat.le_sub_one_of_lt u.2
  have mono := Nat.pow_le_pow_right (by decide : 0 < 2) lim
  exact M.lengthen (M.pad.enlarge u.1 d) q (by omega)

theorem sound (w : List σ) (h : M.pad.safe N (M.startAt w) t)
    (v : M.accepting (M.pad.run (M.startAt w) t).state = true) : M.yes w := by
  refine ⟨t,fun j l g => ?_,v⟩
  have q := h j l
  rw [legal,g] at q; exact q

def widen (p : Nat) := p + (2*M.alphabet.length+3)

theorem extra (d x a : Nat) : tower x d + a ≤ tower (x+a) d := by
  induction a with
  | zero => exact Nat.le_refl _
  | succ a ih =>
    have t := tower_strict (Nat.lt_succ_self (x+a)) d
    exact Nat.lt_of_le_of_lt ih t

theorem power_gap (p d a : Nat) : 2^a * tower p (d+1) ≤ tower (p+a) (d+1) := by
  rw [tower,tower,Nat.mul_comm,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (extra _ _ _)

theorem sufficient (p d : Nat) :
    M.enough (tower p (d+1)) (tower (M.widen p) (d+1)) := by
  have h : 0 < tower p (d+1) := Nat.two_pow_pos _
  have e := power_gap p d (2*M.alphabet.length+3)
  have b := Nat.mul_le_mul_right (tower p (d+1))
    (Nat.le_of_lt (Nat.lt_two_pow_self (n:=2*M.alphabet.length+3)))
  have g := Nat.mul_le_mul_left M.alphabet.length h
  unfold enough widen
  rw [Nat.add_mul,Nat.mul_assoc] at b
  rw [Nat.mul_add,Nat.mul_one]
  omega

variable [DecidableEq Q] [DecidableEq σ]

theorem deterministic_square {S : Nat → Nat} (b : M.space S) (w : List σ)
    (m) (q : 0 < m) (e : M.enough (S w.length) (size m)) :
    (M.spaceGrid w).wins m ↔ M.yes w :=
  (M.exact_steps w m q).trans ⟨fun ⟨a,v⟩ => M.sound w a v,M.simulate b w e⟩

theorem deterministic_tower {p d : Nat → Nat}
    (b : M.space (fun n => tower (p n) (d n+1))) (w : List σ) :
    (M.spaceGrid w).wins (tower (M.widen (p w.length)) (d w.length)) ↔ M.yes w :=
  M.deterministic_square b w _ (base_pos _ _) (M.sufficient _ _)

theorem deterministic_fixed {p : Nat → Nat} (d : Nat)
    (b : M.space (fun n => tower (p n) (d+1))) (w : List σ) :
    (M.spaceGrid w).wins (tower (M.widen (p w.length)) d) ↔ M.yes w :=
  M.deterministic_tower (d:=fun _ => d) b w

theorem deterministic_exp {p : Nat → Nat} (b : M.space (fun n => 2^(p n))) (w : List σ) :
    (¬Valid .k ((M.spaceGrid w).reduce (M.widen (p w.length)))) ↔ M.yes w := by
  have h : 0 < M.widen (p w.length) := by unfold widen; omega
  exact ((M.spaceGrid w).reduction h).trans (M.deterministic_fixed (p:=p) 0 b w)
end IK.Machine.TM
