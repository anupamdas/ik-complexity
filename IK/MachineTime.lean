import IK.MachineStep
/-! Remove the right boundary of the simulated tape. Early acceptance
is allowed and no normal form assumption on halting states is required. -/
namespace IK.Machine.TM
open Tile Profiles
variable {Q σ : Type} (M : TM Q σ)

def pad : TM Q σ := {M with
  delta := fun q s a => if M.accepting q then ⟨q,s,.stay⟩ else M.delta q s a}

def enabled (c : Config Q σ) (a : Bool) :=
  (M.act c a).way = .left → c.head ≠ 0

def Within : Nat → Config Q σ → Prop
 | 0,c => M.accepting c.state = true
 | n+1,c => M.accepting c.state = true ∨
    if M.universal c.state then
      ∀ a, M.enabled c a ∧ Within n (M.after c a)
    else ∃ a, M.enabled c a ∧ Within n (M.after c a)

def Recognizes (P : List σ → Prop) (T : Nat → Nat) :=
  (∀ w, P w → M.Within (T w.length) (M.startAt w)) ∧
  (∀ w n, M.Within n (M.startAt w) → P w)

theorem later {c : Config Q σ} {n t} (e : n ≤ t) (h : M.Within n c) :
    M.Within t c := by
  induction n generalizing c t with
  | zero =>
    cases t with
    | zero => exact h
    | succ t => exact Or.inl h
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [Within] at h ⊢
      rcases h with g|g
      · exact .inl g
      apply Or.inr
      split at g <;> rename_i b
      · rw [if_pos b]
        exact fun a => ⟨(g a).1,ih (by omega) (g a).2⟩
      · rw [if_neg b]
        obtain ⟨a,u,v⟩ := g
        exact ⟨a,u,ih (by omega) v⟩

theorem accepts_pad {c : Config Q σ} (h : M.accepting c.state = true) (t N : Nat) :
    M.pad.Accept N t c := by
  induction t generalizing c with
  | zero => exact h
  | succ t ih =>
    have u (a) : M.pad.legal N c a ∧ M.pad.Accept N t (M.pad.after c a) := by
      refine ⟨?_,ih ?_⟩
      · simp [pad,legal,act,h,room]
      · simp [pad,after,act,h]
    rw [Accept]
    split
    · exact u
    · exact ⟨false,u _⟩

theorem step_pad (c : Config Q σ) (a : Bool) (h : M.accepting c.state ≠ true) :
    M.pad.after c a = M.after c a := by
  simp [after,act,pad,h]

theorem legal_pad (c : Config Q σ) (a : Bool) {N}
    (h : M.accepting c.state ≠ true) (b : c.head+1 < N) :
    M.pad.legal N c a ↔ M.enabled c a := by
  have e : M.pad.act c a = M.act c a := by simp [act,pad,h]
  rw [enabled,legal,e]
  cases (M.act c a).way <;> simp [room,b]

theorem simulate_pad (c : Config Q σ) (t N : Nat) (h : c.head + t < N) :
    M.pad.Accept N t c ↔ M.Within t c := by
  induction t generalizing c with
  | zero => exact Iff.rfl
  | succ t ih =>
    by_cases v : M.accepting c.state = true
    · exact iff_of_true (M.accepts_pad v _ _) (Or.inl v)
    have q (a : Bool) :
        (M.pad.legal N c a ∧ M.pad.Accept N t (M.pad.after c a)) ↔
          (M.enabled c a ∧ M.Within t (M.after c a)) := by
      have u : (M.after c a).head ≤ c.head + 1 := by
        simp only [after]; cases (M.act c a).way <;> simp [shift] <;> omega
      rw [M.step_pad c a v,M.legal_pad c a v (by omega),ih _ (by omega)]
    rw [Accept,Within,or_iff_right v]
    change (if M.universal c.state then _ else _) ↔ _
    split
    · exact forall_congr' q
    · exact exists_congr q

theorem bounded {P T} (s : M.Recognizes P T) (w : List σ) {N} (h : T w.length < N) :
    M.pad.Accept N (N-1) (M.pad.startAt w) ↔ P w := by
  change M.pad.Accept N (N-1) (M.startAt w) ↔ P w
  rw [M.simulate_pad _ _ _ (by simp only [startAt]; omega)]
  exact ⟨s.2 w _,fun t => M.later (by omega) (s.1 w t)⟩

variable [DecidableEq Q] [DecidableEq σ]

theorem square_language {P T} (s : M.Recognizes P T) (w : List σ)
    (m) (a : 0 < m) (b : T w.length < size m) :
    (M.pad.compile w).wins m ↔ P w :=
  (M.pad.simulation w m a).trans (M.bounded s w b)

theorem modal_language {P T} (s : M.Recognizes P T) (w : List σ)
    (m) (a : 0 < m) (b : T w.length < size m) :
    (¬Valid .k ((M.pad.compile w).reduce m)) ↔ P w :=
  (M.pad.reduction w m a).trans (M.bounded s w b)

theorem tower_strict {m n} (e : m < n) (d) : tower m d < tower n d := by
  induction d with
  | zero => exact e
  | succ d ih =>
    have q := Nat.pow_le_pow_right (by decide : 0 < 2) ih
    rw [Nat.pow_succ] at q
    rw [tower,tower]
    have := Nat.two_pow_pos (tower m d)
    omega

theorem base_pos (m d : Nat) : 0 < tower (m+1) d := by
  induction d with
  | zero => exact Nat.succ_pos _
  | succ d ih => exact Nat.two_pow_pos _

theorem square_tower {P} {p : Nat → Nat} (d : Nat)
    (s : M.Recognizes P (fun n => tower (p n) (d+1))) (w : List σ) :
    (M.pad.compile w).wins (tower (p w.length + 1) d) ↔ P w :=
  M.square_language s w _ (base_pos _ _) (tower_strict (Nat.lt_succ_self _) (d+1))

theorem square_uniform {P} {p d : Nat → Nat}
    (s : M.Recognizes P (fun n => tower (p n) (d n+1))) (w : List σ) :
    (M.pad.compile w).wins (tower (p w.length + 1) (d w.length)) ↔ P w :=
  M.square_language s w _ (base_pos _ _) (tower_strict (Nat.lt_succ_self _) (d w.length+1))

theorem modal_exp {P} {p : Nat → Nat}
    (s : M.Recognizes P (fun n => 2^(p n : Nat))) (w : List σ) :
    (¬Valid .k ((M.pad.compile w).reduce (p w.length + 1))) ↔ P w :=
  M.modal_language s w _ (Nat.succ_pos _) (tower_strict (Nat.lt_succ_self _) 1)
end IK.Machine.TM
