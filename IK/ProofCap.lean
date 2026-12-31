import IK.ProofCircuitSize
/-! The two finite initial frames. The first three points form the
initial level, 3 to 7 provide the optional upper frame, and 8 to 11
are the three pairs and the triple. -/
namespace IK.Few.Circuit
open F IPC Types Round Lifting Code
abbrev Cap := Fin 12

def pin (i : Four) : Cap := ⟨8+i.val,by omega⟩

def aboveCap (m : Bool) (x y : Cap) : Bool :=
  x == y ||
  (if 8 ≤ x.val then
    (y.val < 3 && x.val != 8+y.val) ||
    (m && (y.val == 3 || y.val == 4 ||
      (y.val == 5 && x.val != 9) ||
      ((y.val == 6 || y.val == 7) && x.val != 10)))
  else m &&
   ((x.val < 3 && (y.val == 3 || y.val == 4 ||
    (x.val == 1 && y.val == 5) || (x.val == 2 && (y.val == 6 || y.val == 7)))) ||
    (5 ≤ x.val && y.val == 4)))

def color (m : Bool) (i : Nat) (x : Cap) : Bool :=
  if m then
    if i = 0 then x.val == 4 || x.val == 6 else x.val == 4 || x.val == 7
  else if x.val < 3 then x.val == i else x.val < 8 && i == 0

def capVar (m s : Bool) (i : Nat) (x : Cap) : Bool :=
  if m then color m (if s then 0 else 1) x else s && color m (i%3) x

def capEval (m : Bool) : {s : Bool} → Code s → Cap → Bool
  | s,.var i,x => capVar m s i x
  | _,.ff,_ => false
  | _,.both a b,x => capEval m a x && capEval m b x
  | _,.either a b,x => capEval m a x || capEval m b x
  | _,.arr a b,x =>
    (List.finRange 12).all fun y => !(aboveCap m x y) || !(capEval m a y) || capEval m b y

theorem capRefl (m : Bool) (x : Cap) : aboveCap m x x := by simp [aboveCap]

set_option maxHeartbeats 1500000 in
theorem capTrans : ∀ (m : Bool) (x y z : Cap),
    aboveCap m x y → aboveCap m y z → aboveCap m x z := by decide

theorem color_up (m : Bool) (i : Nat) (x y : Cap)
    (l : aboveCap m x y) (g : color m i x) : color m i y := by
  have t : ∀ (m : Bool) (j : Fin 4) (x y : Cap),
      aboveCap m x y → color m j.val x → color m j.val y := by decide
  by_cases v : i < 4
  · exact t m ⟨i,v⟩ x y l g
  cases m with
  | false =>
    have u : x.val ≠ i ∨ 3 ≤ x.val := by omega
    simp [color] at g
    split at g <;> omega
  | true =>
    have j (w) : color true i w = color true 1 w := by simp [color,show i ≠ 0 by omega]
    rw [j] at g ⊢
    exact t _ 1 x y l g

theorem pin_up : ∀ m i j, aboveCap m (pin i) (pin j) → i = j := by decide

set_option maxHeartbeats 2000000 in
theorem cap_above : ∀ m s (x : Cap),
    capEval m (base m s 6) x = decide (x.val < 8) := by decide

set_option maxHeartbeats 2000000 in
theorem cap_select : ∀ m s (i j : Four),
    capEval m (base m s i.val) (pin j) = decide (j = i) := by decide

end IK.Few.Circuit
