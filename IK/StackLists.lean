import IK.StackSimulation
/-!
Primitive word operations with explicit instruction budgets.
The right end of each list is the bottom of its stack.
-/
namespace IK.Resource.Stack.Code
variable {i j k : Nat} {s : Mem} {w : Word}

def pushAll (i : Nat) : Word → Op
 | [] => .skip
 | x::l => .seq (pushAll i l) (.push i x)

theorem write (s i) (w : Word) :
    Cost (pushAll i w) s (2*w.length+1) (set s i (w++s i)) := by
  induction w with
  | nil => simp only [pushAll,List.nil_append,same]; exact Cost.skip _
  | cons b w ih =>
    have t := ih.seq (Cost.push _ i b)
    rw [here,overwrite] at t
    exact t.up (by simp only [List.length_cons]; omega)

def clear (i : Nat) := Op.loop i .skip .skip

theorem erase (s i) : Cost (clear i) s (2*(s i).length+1) (set s i []) := by
  generalize e : s i = w
  induction w generalizing s with
  | nil =>
    have t := same s i
    rw [e] at t
    rw [t]; exact Cost.empty e
  | cons b w ih =>
    have t := ih (set s i w) (here ..)
    rw [overwrite] at t
    have q : Cost (branch .skip .skip b) (set s i w) 1 (set s i w) := by
      cases b <;> exact Cost.skip _
    exact (Cost.more e q t).up (by simp only [List.length_cons]; omega)

def transfer (i j) := Op.loop i (.push j false) (.push j true)

theorem transfer_run (s : Mem) (e : i ≠ j) :
    Cost (transfer i j) s (2*(s i).length+1)
      (set (set s i []) j ((s i).reverse++s j)) := by
  generalize a : s i = w
  induction w generalizing s with
  | nil =>
    have t := same s i; rw [a] at t
    simp only [List.reverse_nil,List.nil_append,t,same]
    exact Cost.empty a
  | cons b w ih =>
    let x := set s i w
    have p : Cost (branch (.push j false) (.push j true) b)
        x 1 (set x j (b::x j)) := by cases b <;> exact Cost.push _ _ _
    have t := ih (set x j (b::x j)) (by simp [x,e])
    have u := Cost.more a p t
    simp only [x,here,away (Ne.symm e),commute (Ne.symm e),overwrite] at u
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact u.up (by simp only [List.length_cons]; omega)

def twice (i j k : Nat) :=
  Op.loop i (.seq (.push j false) (.push k false)) (.seq (.push j true) (.push k true))

theorem twice_run (s : Mem) (e : i ≠ j) (f : i ≠ k) (g : j ≠ k) :
    Cost (twice i j k) s (4*(s i).length+1)
      (set (set (set s i []) j ((s i).reverse++s j)) k ((s i).reverse++s k)) := by
  generalize a : s i = w
  induction w generalizing s with
  | nil =>
    have t := same s i; rw [a] at t
    simp only [List.reverse_nil,List.nil_append,t,same]
    exact Cost.empty a
  | cons b w ih =>
    let x := set s i w
    let y := set x j (b::x j)
    have p : Cost (branch (.seq (.push j false) (.push k false))
        (.seq (.push j true) (.push k true)) b)
        x 3 (set y k (b::y k)) := by
      cases b <;> exact (Cost.push _ _ _).seq (Cost.push _ _ _)
    have t := ih (set y k (b::y k)) (by simp [y,x,e,f])
    have u := Cost.more a p t
    simp only [y,x,here,away (Ne.symm e),away (Ne.symm f),away g,away (Ne.symm g),
      commute (Ne.symm e),commute (Ne.symm f),commute (Ne.symm g),overwrite] at u
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,
      List.append_assoc,List.singleton_append]
    exact u.up (by simp only [List.length_cons]; omega)

def move (i j k) := Op.seq (transfer i k) (transfer k j)
theorem move_run (s : Mem) (e : i ≠ j) (f : i ≠ k) (g : j ≠ k) (h : s k = []) :
    Cost (move i j k) s (4*(s i).length+3) (set (set s i []) j (s i ++ s j)) := by
  have t := (transfer_run s f).seq (transfer_run _ (Ne.symm g))
  simp only [here,h,List.append_nil,List.length_reverse,List.reverse_reverse,
    away g,away (Ne.symm e),overwrite] at t
  have a : set (set s i []) k [] = set s i [] := by
    rw [commute f,← h,same,h]
  rw [a] at t; exact t.up (by omega)
end IK.Resource.Stack.Code
