import IK.ProofIsolate
/-! An address sees one of the two signal points in each row.
Rows farther down can only see the control points of an earlier row. -/
namespace IK.Few.Circuit
open F IPC Types Round Lifting Code Node
variable {m s b : Bool} {x y z : Node} {k j w : Nat} {i : Six}

theorem higher (h : j < k) : Good m (k+1) s 6 (row j i) := by
  induction h with
  | refl => exact (above_iff ..).mpr (.inr ⟨i,((isolated m j).selects s i i).mpr rfl⟩)
  | step _ ih => exact (above_iff ..).mpr (.inl ih)

theorem at_ctrl (m : Bool) (k : Nat) (i : Four) (b : Bool) :
    ¬ Good m (k+1) true (signal b).val (ctrl (k+1) i) := by
  intro u
  have t := ((isolated m k).selects true (signal b) (lift4 i)).mp u
  have g := congrArg (fun z : Six => z.val) t
  simp [signal,lift4] at g
  omega

theorem signal_invisible (l : le m (row j (signalAt w j)) y) (t : w.testBit k = b)
    (u : Good m (k+1) true (signal b).val y) : Good m (k+1) false 6 y := by
  rcases Nat.lt_trichotomy j k with a|rfl|a
  · exact (higher a).more l
  · apply (isolated m j).above false _ _ l
    rintro rfl
    have g := ((isolated m j).selects true (signal b) _).mp u
    simp [signalAt,t] at g
    cases b <;> contradiction
  · obtain ⟨i,h|h⟩ := compare_ctrl (k:=k+1) a l
    · exact (at_ctrl m k i b (u.more h)).elim
    · apply (isolated m k).selected.above false _ _ h
      rintro rfl
      exact at_ctrl m k i b u

theorem read (m : Bool) (w k : Nat) (b : Bool) :
    holds (seed m) ((output b).emit (expand m (k+1))) (addr w) ↔ w.testBit k = b := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro g
    have t : signalAt w k = signal b := by
      unfold signalAt
      cases u : w.testBit k <;> cases b <;> first | rfl | exact (g u).elim
    exact (isolated m k).absent false _ (h _ (hit m w k)
      (((isolated m k).selects true (signal b) _).mpr t))
  · intro t y l u
    rcases l with rfl|⟨j,l⟩
    · have h := (isolated m k).selects true (signal b) (signalAt w k)
      have v : Good m (k+1) true (signal b).val (addr w) := u
      have g := h.mp (v.more (hit m w k))
      simp [signalAt,t] at g
      cases b <;> contradiction
    · exact signal_invisible (j:=j) l t u

theorem dark (m : Bool) (k : Nat) (b : Bool) :
    ¬ holds (seed m) ((output b).emit (expand m (k+1))) root := by
  intro h
  exact (isolated m k).absent false (signal b) (h (row k (signal b)) trivial
    (((isolated m k).selects true (signal b) _).mpr rfl))

def assigned (m : Bool) : Point (frame m) where
  v a x := match a with
    | atom (.gate k i s) => Good m k s i x
    | atom (.out k b) => holds (seed m) ((output b).emit (expand m (k+1))) x
    | a => (seed m).v a x
  mono := by
    intro a x y l
    split <;> first | exact (seed m).model.persist _ l | exact (seed m).mono l

theorem assignment (m : Bool) (k : Nat) (s : Bool) (i : Nat) (x : Node) :
    holds (assigned m) (gate k s i) x ↔ Good m k s i x := by
  change Good m k s (min i 6) x ↔ _
  rw [Good,reduce_expand]

theorem rhs_at (m : Bool) (k : Nat) (s : Bool) (i : Nat) (x : Node) :
    holds (assigned m) (rhs m k s i) x ↔ Good m k s i x := by
  cases k with
  | zero =>
    exact Code.eval_same (v:=baseVar m) (u:=baseVar m)
      (by intro y _ s j; cases m <;> cases s <;> exact Iff.rfl) (base m s i)
  | succ k =>
    exact Code.eval_same (v:=gate k) (u:=expand m k)
      (fun y _ a j => assignment _ _ _ _ y) (step s i)

theorem holds_iff {K : Frame} {X : Point K} {a d : Form}
    (h : ∀ y, holds X a y ↔ holds X d y) (x) : holds X (iffF a d) x :=
  ⟨fun y _ => (h y).mp,fun y _ => (h y).mpr⟩

theorem correct (m : Bool) (n : Nat) (x : Node) : holds (assigned m) (G m n) x := by
  refine ⟨each_at.mpr ?_,each_at.mpr ?_,each_at.mpr ?_⟩
  · exact fun _ _ => ⟨holds_iff (fun _ => Iff.rfl) _,holds_iff (fun _ => Iff.rfl) _⟩
  · intro k _
    apply each_at.mpr
    intro i _
    have g (s : Bool) := holds_iff (X:=assigned m) (a:=gate k s i) (d:=rhs m k s i)
      (fun y => (assignment m k s i y).trans (rhs_at m k s i y).symm) x
    exact ⟨g false,g true⟩
  · intro i _
    have g (b : Bool) : holds (assigned m) (iffF (out i b) ((output b).emit (gate (i+1)))) x :=
      holds_iff (fun y => (Code.eval_same (X:=assigned m) (Y:=seed m)
        (v:=gate (i+1)) (u:=expand m (i+1)) (x:=y)
        (fun z _ s j => assignment m _ s j z) (output b)).symm) x
    exact ⟨g false,g true⟩

def addresses (m : Bool) (n : Nat) : Addresses n (G m n) where
  K := frame m
  root := root
  addr := addr
  high x := high x ∨ ∃ w, x = addr w ∧ 2^n ≤ w
  val := assigned m
  rootLow := by simp [high]
  notRoot := by simp
  addrLow := by rintro w g (t|⟨v,e,h⟩); contradiction; cases e; omega
  above _ := trivial
  complete := by
    rintro (_|w|⟨k,i⟩|i)
    · exact .inl rfl
    · by_cases h : w < 2^n
      · exact .inr (.inr ⟨_,h,rfl⟩)
      · exact .inr (.inl (.inr ⟨w,rfl,by omega⟩))
    · exact .inr (.inl (.inl trivial))
    · exact .inr (.inl (.inl trivial))
  rising := by
    rintro x y l (v|⟨w,rfl,g⟩)
    · exact .inl (high_up l v)
    · rcases low (m:=m) (w:=w) (y:=y) l with rfl|t
      · exact .inr ⟨_,rfl,g⟩
      · exact .inl t
  maximal w _ y l := (low (m:=m) (w:=w) (y:=y) l).imp_right Or.inl
  inj _ _ _ _ e := Node.addr.inj e
  correct := correct m n
  rootOut i _ b := dark m i b
  read w _ i _ b := read m w i b
  boxes _ _ := Iff.rfl
  diamonds _ _ := Iff.rfl

end IK.Few.Circuit
