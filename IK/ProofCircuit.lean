import IK.ProofSignedCode
/-! Unfolding the shared equations and accounting for every distinct
modal subformula of the output. -/
namespace IK.Few.Circuit
open F IPC Types Round Lifting Code
variable {K : Frame} {X Y : Point K} {x y : K.W} {n i k : Nat}
  {m s b : Bool} {a d : Form}

theorem reduce_base (m s : Bool) (i : Nat) :
    baseVar m s i = baseVar m s (i%3) := by simp [baseVar]

theorem reduce_expand (m : Bool) (k : Nat) (s : Bool) (i : Nat) :
    expand m k s (min i 6) = expand m k s i := by
  by_cases h : i ≤ 6
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega : 6 ≤ i)]
    cases k with
    | zero => simp [expand,base,show 6 ≤ i by omega]
    | succ k => simp [expand,step,show ¬i < 6 by omega]

theorem guarded_rhs (m : Bool) (k : Nat) (s : Bool) (i : Nat) :
    Guarded (rhs m k s i) := by
  cases k with
  | zero => exact Code.guarded (v:=baseVar m) (by intro a j; cases m <;> cases a <;> trivial) (base m s i)
  | succ k => exact Code.guarded (v:=gate k) (fun _ _ => trivial) (step s i)

theorem iff_guard {a b : Form} (u : Guarded a) (v : Guarded b) : Guarded (iffF a b) :=
  ⟨⟨u,v⟩,⟨v,u⟩⟩

theorem guarded (m : Bool) (n : Nat) : Guarded (G m n) := by
  have b (s i) : Guarded (baseVar m s i) := by cases m <;> cases s <;> trivial
  have g (i s) : Guarded ((output s).emit (gate (i+1))) :=
    Code.guarded (v:=gate (i+1)) (fun _ _ => trivial) (output s)
  exact ⟨Star.each_guarded _ _ (fun i => ⟨iff_guard (b _ _) (b _ _),iff_guard (b _ _) (b _ _)⟩),
    Star.each_guarded _ _ (fun k => Star.each_guarded _ _
      (fun i => ⟨iff_guard trivial (guarded_rhs ..),iff_guard trivial (guarded_rhs ..)⟩)),
    Star.each_guarded _ _ (fun i => ⟨iff_guard trivial (g _ _),iff_guard trivial (g _ _)⟩)⟩

theorem input_mem (m : Bool) (n : Nat) (s : Bool) (i : Nat) :
    baseVar m s i ∈ (G m n).subs := by
  have r : baseVar m s i ∈ (entries m).subs := by
    rw [reduce_base m s i]
    unfold entries each
    have j := List.mem_map_of_mem (f:=fun a => conj
      (iffF (baseVar m true a) (baseVar m true a))
      (iffF (baseVar m false a) (baseVar m false a)))
      (List.mem_range.mpr (Nat.mod_lt i (by decide : 0 < 3)))
    have u {l : List Form} {a : Form} (g : a ∈ l) : a.subs ⊆ (meet l).subs := by
      induction l with
      | nil => contradiction
      | cons b l ih =>
        rcases List.mem_cons.mp g with rfl|e
        · intro _ h; simp [meet,subs,h]
        · intro _ h; simp [meet,subs,ih e h]
    apply u j
    cases s <;> simp [iffF,subs,mem_subs]
  simp [G,subs,r]

theorem initial (e : Edge (G m n).subs X Y x) : Moves (baseVar m) X Y x := by
  intro y l s i
  constructor
  · rintro rfl
    have r := input_mem m n true i
    cases m
    · exact (e.more l).order.bx (a:=raw (i%3)) r
    · exact (e.more l).order.bx (a:=raw 0) r
  · rintro rfl
    have r := input_mem m n false i
    cases m
    · exact id
    · exact (e.more l).order.dm (a:=raw 1) r

theorem iff_at {d a : Form} (g : holds X (iffF d a) x) :
    holds X d x ↔ holds X a x := ⟨g.1 x (K.refl _),g.2 x (K.refl _)⟩

theorem gates_at (h : holds X (G m n) x) (q : k ≤ n) (s : Bool) (i : Nat) :
    holds X (gate k s i) x ↔ holds X (expand m k s i) x := by
  have r {k x} (s : Bool) (i : Nat) (q : k ≤ n) (h : holds X (G m n) x) :
      holds X (gate k s i) x ↔ holds X (rhs m k s (min i 6)) x := by
    have t := each_at.mp (each_at.mp h.2.1 k (List.mem_range.mpr (by omega))) (min i 6)
      (List.mem_range.mpr (by omega))
    cases s
    · simpa only [gate,Nat.min_assoc,Nat.min_self] using iff_at t.1
    · simpa only [gate,Nat.min_assoc,Nat.min_self] using iff_at t.2
  induction k generalizing x s i with
  | zero => rw [r s i q h,rhs,reduce_expand]
  | succ k ih =>
    rw [r s i q h,← reduce_expand m (k+1) s i,rhs,expand]
    exact Code.eval_same (v:=gate k) (u:=expand m k) (fun _ l a j => ih (X.model.persist _ l h) (by omega) a j) _

theorem exits_at (h : holds X (G m n) x) (q : i < n) (b : Bool) :
    X.v (out i b) x ↔ holds X ((output b).emit (expand m (i+1))) x := by
  have r : holds X (iffF (out i b) ((output b).emit (gate (i+1)))) x := by
    have t := each_at.mp h.2.2 i (List.mem_range.mpr q)
    cases b; exact t.1; exact t.2
  exact (iff_at r).trans (Code.eval_same (fun _ l s j =>
    gates_at (X.model.persist _ l h) q s j) _)

theorem expanded_moves (h : Moves (baseVar m) X Y x) (k : Nat) : Moves (expand m k) X Y x := by
  induction k generalizing x with
  | zero => exact fun y l s i =>
      Code.transfer (x:=y) (v:=baseVar m) (fun _ v => h _ (K.trans l v)) (base m s i)
  | succ k ih => exact fun y l s i =>
      Code.transfer (ih (x:=y) (fun _ v => h _ (K.trans l v))) (step s i)

theorem tests (m : Bool) (n : Nat) : Tests n (G m n) := by
  refine ⟨guarded _ _,?_⟩
  intro K X Y x e h g i l b t
  exact (exits_at h l b).mpr ((Code.transfer (expanded_moves (initial e) (i+1)) (output b)).2 rfl
    ((exits_at g l b).mp t))

end IK.Few.Circuit
