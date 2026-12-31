import IK.MachineHead
/-! Preservation of a single head and exact semantic simulation. -/
namespace IK.Machine.TM
open Tile
variable {Q σ : Type} (M : TM Q σ) {N : Nat} {c : Config Q σ} {a : Bool}

theorem encodedMessage (c : Config Q σ) (a : Bool) (d : Dir) (i : Nat) :
    M.message a d (some (code c i)) =
      if i = c.head ∧ (M.act c a).way = d then some (M.act c a).state else none := by
  by_cases q : i = c.head
  · subst i; simp [message,code,act]
  · simp [message,code,q]

theorem fromLeft (c : Config Q σ) (a : Bool) (i : Nat) (N : Nat) :
    M.message a .right (window N (code c) i).left =
      if i = c.head+1 ∧ (M.act c a).way = .right then some (M.act c a).state else none := by
  unfold window
  simp only
  split
  · next h => simp [h,message]
  · next h =>
    simp only [encodedMessage,show (i-1 = c.head) = (i = c.head+1) by apply propext; omega]

theorem fromRight (h : c.head < N) (a : Bool) (i : Nat) :
    M.message a .left (window N (code c) i).right =
      if i+1 = c.head ∧ (M.act c a).way = .left then some (M.act c a).state else none := by
  unfold window
  simp only
  split
  · exact M.encodedMessage _ _ _ _
  · simp [show i+1 ≠ c.head by omega,message]

theorem contents (c : Config Q σ) (a : Bool) (i : Nat) :
    M.write a (code c i) = (M.after c a).tape i := by
  by_cases g : i = c.head
  · subst i; simp [write,code,after,act]
  · simp [write,code,after,g]

theorem preserved (h : c.head < N) (l : M.legal N c a) (i : Nat) :
    M.update (window N (code c) i) a = code (M.after c a) i := by
  apply Prod.ext
  · exact M.contents _ _ _
  · change ((M.message a .stay (some (code c i))).or
        (M.message a .right (window N (code c) i).left)).or
          (M.message a .left (window N (code c) i).right) = _
    rw [encodedMessage,fromLeft,fromRight M h]
    unfold legal at l
    cases t : (M.act c a).way <;> simp [code,after,t,shift,room] at *
    all_goals simp only [show (i+1 = c.head) = (i = c.head-1) by apply propext; omega]

theorem eval (w : List σ) (n) (c : Config Q σ) (h : c.head < N) :
    (M.localize w).Eval N n (code c) ↔ M.Accept N n c := by
  induction n generalizing c with
  | zero => exact M.terminal N c h
  | succ n ih =>
    rw [Local.Eval,Accept]
    have choice (u a : Bool) :
        (M.localize w).permits N (code c) u a ∧
        (M.localize w).Eval N n ((M.localize w).next N (code c) a) ↔
          (M.universal c.state = true → u = a) ∧ M.legal N c a ∧ M.Accept N n (M.after c a) := by
      have g : (M.localize w).permits N (code c) u a ↔
          (M.universal c.state = true → u = a) ∧ M.legal N c a := M.request N c a u h
      rw [g,and_assoc]
      apply and_congr Iff.rfl
      have d (l : M.legal N c a) :
          (M.localize w).next N (code c) a = code (M.after c a) :=
        funext (fun i => M.preserved h l i)
      exact ⟨fun ⟨l,t⟩ => ⟨l,(ih _ (M.fits h l)).mp (by rwa [← d l])⟩,
        fun ⟨l,t⟩ => ⟨l,by rw [d l]; exact (ih _ (M.fits h l)).mpr t⟩⟩
    rw [forall_congr' (fun u => exists_congr (choice u))]
    split
    · next q =>
      constructor
      · intro t u
        obtain ⟨a,j,k⟩ := t u
        rwa [j q]
      · exact fun t u => ⟨u,fun _ => rfl,t u⟩
    · next q =>
      constructor
      · intro t
        obtain ⟨a,_,k⟩ := t false
        exact ⟨a,k⟩
      · rintro ⟨a,k⟩ u
        exact ⟨a,fun e => (q e).elim,k⟩

theorem localized (w : List σ) (h : 0 < N) :
    (M.localize w).wins N ↔ M.Accept N (N-1) (M.startAt w) := by
  rw [Local.wins,funext (M.init w)]
  exact M.eval _ _ _ h

variable [DecidableEq Q] [DecidableEq σ]
def compile (w : List σ) := (M.localize w).square

theorem simulation (w : List σ) (m) (h : 0 < m) :
    (M.compile w).wins m ↔ M.Accept (size m) (size m - 1) (M.startAt w) :=
  ((M.localize w).correct (Nat.lt_of_le_of_lt h Nat.lt_two_pow_self)).trans (M.localized w (pos m))

theorem reduction (w : List σ) (m) (h : 0 < m) :
    (¬Valid .k ((M.compile w).reduce m)) ↔ M.Accept (size m) (size m - 1) (M.startAt w) :=
  ((M.compile w).reduction h).trans (M.simulation w m h)
end IK.Machine.TM
