import IK.ProofCap
/-! A constant-width alternative to widening the last level. Each
new row has four controls, used by the following row, and two
addresses for one bit. No later row uses those last two points. -/
namespace IK.Few.Circuit
open F IPC Types Round Lifting Code
inductive Node where
  | root
  | addr (w : Nat)
  | row (k : Nat) (i : Six)
  | cap (j : Cap)
deriving DecidableEq

open Node

def lift4 (i : Four) : Six := ⟨i.val,by omega⟩
def signal (b : Bool) : Six := ⟨4+b.toNat,by cases b <;> decide⟩
def signalAt (w k : Nat) := signal (!w.testBit k)

def ctrl : Nat → Four → Node
  | 0,i => cap (pin i)
  | k+1,i => row k (lift4 i)

def capUp (m : Bool) (i : Cap) : Node → Prop
  | cap j => aboveCap m i j
  | _ => False

def rowUp (m : Bool) : Nat → Six → Node → Prop
  | 0,i,y => y = row 0 i ∨ capUp m (pin (pair i).1) y ∨ capUp m (pin (pair i).2) y
  | k+1,i,y => y = row (k+1) i ∨ rowUp m k (lift4 (pair i).1) y ∨ rowUp m k (lift4 (pair i).2) y

def le (m : Bool) : Node → Node → Prop
  | root,_ => True
  | addr w,y => y = addr w ∨ ∃ k, rowUp m k (signalAt w k) y
  | row k i,y => rowUp m k i y
  | cap i,y => capUp m i y

variable {m s : Bool} {x y z : Node} {k j w : Nat} {i : Six}

theorem row_le : le m (row k i) y ↔
    y = row k i ∨ le m (ctrl k (pair i).1) y ∨ le m (ctrl k (pair i).2) y := by
  cases k <;> exact Iff.rfl

theorem refl (m : Bool) (x : Node) : le m x x := by
  cases x with
  | root => trivial
  | addr => exact .inl rfl
  | row => exact row_le.mpr (.inl rfl)
  | cap => exact capRefl _ _

theorem cap_trans {i : Cap} (l : le m (cap i) y) (r : le m y z) : le m (cap i) z := by
  cases y <;> try contradiction
  cases z <;> try contradiction
  exact capTrans m _ _ _ l r

theorem row_trans (l : le m (row k i) y) (r : le m y z) : le m (row k i) z := by
  induction k generalizing i with
  | zero =>
    rcases row_le.mp l with rfl|a|a
    · exact r
    · exact row_le.mpr (.inr (.inl (cap_trans a r)))
    · exact row_le.mpr (.inr (.inr (cap_trans a r)))
  | succ k ih =>
    rcases row_le.mp l with rfl|a|a
    · exact r
    · exact row_le.mpr (.inr (.inl (ih a)))
    · exact row_le.mpr (.inr (.inr (ih a)))

theorem trans (l : le m x y) (r : le m y z) : le m x z := by
  cases x with
  | root => trivial
  | addr w =>
    rcases l with rfl|⟨k,g⟩
    · exact r
    · exact .inr ⟨k,row_trans g r⟩
  | row => exact row_trans l r
  | cap => exact cap_trans l r

def frame (m : Bool) : Frame := ⟨Node,le m,refl m,fun l r => trans l r⟩

def high : Node → Prop
  | cap _ | row .. => True
  | _ => False

theorem row_high (l : le m (row k i) y) : high y := by
  induction k generalizing i with
  | zero =>
    rcases row_le.mp l with rfl|a|a
    · trivial
    all_goals cases y <;> first | trivial | contradiction
  | succ k ih =>
    rcases row_le.mp l with rfl|a|a
    · trivial
    · exact ih a
    · exact ih a

theorem high_up (l : le m x y) (h : high x) : high y := by
  cases x <;> try contradiction
  · exact row_high l
  · cases y <;> first | trivial | contradiction

theorem low (l : le m (addr w) y) : y = addr w ∨ high y := by
  rcases l with rfl|⟨k,h⟩
  · exact .inl rfl
  · exact .inr (row_high (k:=k) (i:=signalAt w k) h)

theorem pin_future {i : Cap} (l : le m (cap i) y) :
    ∃ j : Cap, y = cap j ∧ aboveCap m i j := by
  cases y <;> try contradiction
  exact ⟨_,rfl,l⟩

theorem hit (m : Bool) (w k : Nat) : le m (addr w) (row k (signalAt w k)) :=
  .inr ⟨k,refl m (row k (signalAt w k))⟩

theorem childL (m : Bool) (k : Nat) (i : Six) : le m (row k i) (ctrl k (pair i).1) :=
  row_le.mpr (.inr (.inl (refl _ _)))
theorem childR (m : Bool) (k : Nat) (i : Six) : le m (row k i) (ctrl k (pair i).2) :=
  row_le.mpr (.inr (.inr (refl _ _)))

theorem compare_ctrl (a : k ≤ j) (l : le m (row j i) y) :
    ∃ r : Four, le m y (ctrl k r) ∨ le m (ctrl k r) y := by
  induction a generalizing i with
  | refl =>
    rcases row_le.mp l with rfl|h|h
    · exact ⟨_,.inl (childL _ _ _)⟩
    · exact ⟨_,.inr h⟩
    · exact ⟨_,.inr h⟩
  | @step n t ih =>
    rcases row_le.mp l with rfl|h|h
    · have h : ∀ (v : Nat), k ≤ v → ∀ i, ∃ r : Four, le m (row v i) (ctrl k r) := by
        intro v b
        induction b with
        | refl => exact fun i => ⟨_,childL _ _ _⟩
        | step _ z =>
          intro i
          obtain ⟨r,e⟩ := z (lift4 (pair i).1)
          exact ⟨r,trans (childL _ _ _) e⟩
      obtain ⟨r,e⟩ := h _ (Nat.le_succ_of_le t) i
      exact ⟨_,.inl e⟩
    · exact ih h
    · exact ih h

def rawTruth (m : Bool) (i : Nat) : Node → Prop
  | cap y => color m i y
  | _ => False

theorem raw_up {i : Nat} (l : le m x y) (h : rawTruth m i x) : rawTruth m i y := by
  cases x <;> try contradiction
  obtain ⟨j,rfl,t⟩ := pin_future l
  exact color_up _ _ _ _ t h

def seed (m : Bool) : Point (frame m) where
  v a x := match a with
    | atom (.raw i) | box (atom (.raw i)) | dia (atom (.raw i)) => rawTruth m i x
    | _ => False
  mono := by
    intro a x y l
    split <;> first | exact raw_up l | exact id

end IK.Few.Circuit
