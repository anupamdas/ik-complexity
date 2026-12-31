import IK.MachineGuess
/-! An exact path of 2^n deterministic steps and n binary subdivisions.
Only the false branch of the machine is used in this interpretation. -/
namespace IK.Machine.TM
open Tile Midpoint
variable {Q σ : Type} (M : TM Q σ) {N s t : Nat} {c : Config Q σ}

def run (c : Config Q σ) : Nat → Config Q σ
 | 0 => c
 | n+1 => M.after (run c n) false

def safe (N : Nat) (c : Config Q σ) (t : Nat) :=
  ∀ j, j < t → M.legal N (M.run c j) false

theorem run_add (c : Config Q σ) (s t : Nat) :
    M.run c (s+t) = M.run (M.run c s) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.add_succ,run,ih,run]

theorem cut (c : Config Q σ) (N s t : Nat) :
    M.safe N c (s+t) ↔ M.safe N c s ∧ M.safe N (M.run c s) t := by
  constructor
  · intro l
    exact ⟨fun i a => l i (by omega),fun i a => by rw [← run_add]; exact l _ (by omega)⟩
  · rintro ⟨e,g⟩ i a
    by_cases q : i < s
    · exact e i q
    · have h := g (i-s) (by omega)
      rwa [← run_add,Nat.add_sub_of_le (by omega : s ≤ i)] at h

theorem stays (h : c.head < N) (l : M.safe N c t) : (M.run c t).head < N := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [run]
    exact M.fits (ih (fun _ i => l _ (by omega))) (l t (by omega))

theorem path (w : List σ) (n) (g : Tape (Mark Q σ)) (c : Config Q σ) (h : c.head < N) :
    Reach (M.localize w) N n (code c) g ↔
      M.safe N c (2^n) ∧ agree N g (code (M.run c (2^n))) := by
  induction n generalizing c g with
  | zero =>
    have p : M.safe N c 1 ↔ M.legal N c false := by
      refine ⟨fun f => f 0 (by decide),fun d j a => ?_⟩
      rw [show j = 0 by omega]; exact d
    rw [Nat.pow_zero,p]
    have r := M.request N c false false h
    constructor
    · intro t
      have l := (r.mp (fun i a => (t i a).1)).2
      exact ⟨l,fun i a => ((t i a).2).trans (M.preserved h l i)⟩
    · rintro ⟨l,e⟩ i a
      exact ⟨r.mpr ⟨fun _ => rfl,l⟩ i a,(e _ a).trans (M.preserved h l i).symm⟩
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two,cut,run_add,Reach]
    constructor
    · rintro ⟨x,a,b⟩
      obtain ⟨l,e⟩ := (ih _ _ h).mp a
      have z := substReach _ b e (y:=g) (fun _ _ => rfl)
      obtain ⟨k,v⟩ := (ih _ _ (M.stays h l)).mp z
      exact ⟨⟨l,k⟩,v⟩
    · rintro ⟨⟨l,k⟩,v⟩
      exact ⟨code (M.run c (2^n)),(ih _ _ h).mpr ⟨l,fun _ _ => rfl⟩,
        (ih _ _ (M.stays h l)).mpr ⟨k,v⟩⟩

variable [DecidableEq Q] [DecidableEq σ]

def spaceGrid (w : List σ) := grid (M.pad.localize w)

theorem exact_steps (w : List σ) (m) (h : 0 < m) :
    (M.spaceGrid w).wins m ↔
      M.pad.safe (size m) (M.startAt w) (2^(size m-1)) ∧
        M.accepting (M.pad.run (M.startAt w) (2^(size m-1))).state = true := by
  have q : 1 < size m := Nat.lt_of_le_of_lt h Nat.lt_two_pow_self
  rw [spaceGrid,Midpoint.correct _ q,funext (M.pad.init w)]
  have l : (M.startAt w).head < size m := pos m
  have path (g) := M.pad.path w (size m - 1) g _ l
  constructor
  · rintro ⟨g,a,v⟩
    obtain ⟨b,e⟩ := (path g).mp v
    refine ⟨b,(M.pad.terminal _ _ (M.pad.stays l b)).mp ?_⟩
    intro i p; rw [← e i p]; exact a i p
  · rintro ⟨b,e⟩
    exact ⟨_,(M.pad.terminal _ _ (M.pad.stays l b)).mpr e,
      (path _).mpr ⟨b,fun _ _ => rfl⟩⟩
end IK.Machine.TM
