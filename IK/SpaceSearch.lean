import IK.SpaceFrame
/-!
Correctness of the depth-first search. The nested inductions are
over the remaining recursion depth, remaining challenges and remaining
candidate replies. None of these induction measures is a unary clock
in the compiled program.
-/
namespace IK.Resource.Stack.Code.DFS
open Classical
noncomputable section

def size (L : Nat) := 8*L + 8
def limit (L k : Nat) (z : Word) := 6 + 2*L + (k+1)*(2*size L+1) + z.length

structure Fits (G : Rules) (w : Word) (L : Nat) : Prop where
  input : w.length ≤ L
  width : G.B w ≤ L
  count : G.Q w ≤ L

variable {G : Rules} {w s z : Word} {k i j L : Nat}

theorem frame_space (a : Fits G w L) (b : k ≤ L) (h : s.length ≤ L)
    (q : i ≤ G.Q w) (r : j ≤ 2^(G.B w)) : (frameOf k s i j).length ≤ size L := by
  simp only [frameOf,data,pair_length,length_ones,size]
  have := a.width; have := a.count; have := Index.top r; omega

theorem call_space (a : Fits G w L) (b : k ≤ L) (h : s.length ≤ L)
    (q : i ≤ G.Q w) (r : j ≤ 2^(G.B w)) (z) :
    (call w k s i j z).length ≤ limit L k z := by
  have := frame_space a b h q r
  have := a.input
  simp only [limit,call,pair_length,List.length_cons,List.length_nil,Nat.succ_mul]; omega

theorem back_space (a : Fits G w L) (k z P) : (back w P z).length ≤ limit L k z := by
  have := a.input; have := flag_length P
  simp only [limit,back,pair_length,List.length_nil]; omega

theorem push_space (a : Fits G w L) (b : k+1 ≤ L) (h : s.length ≤ L)
    (q : i ≤ G.Q w) (r : j ≤ 2^(G.B w)) (z) :
    limit L k (pair (frameOf (k+1) s i j) z) ≤ limit L (k+1) z := by
  have := frame_space a b h q r
  rw [limit,limit,pair_length,Nat.succ_mul (k+1)]
  omega

def Search (G : Rules) (w : Word) (L k : Nat) :=
  ∀ s : Word, s.length ≤ L → ∀ z, Path (step G) (limit L k z)
    (true::call w k s 0 0 z) (true::back w (win G w k s) z)

theorem tries (a : Fits G w L) (b : k+1 ≤ L) (h : s.length ≤ L)
    (q : i < G.Q w) (child : Search G w L k)
    (next : Path (step G) (limit L (k+1) z)
      (true::call w (k+1) s (i+1) 0 z) (true::back w (todo G w k s (i+1)) z))
    (j : Nat) (r : j ≤ 2^(G.B w)) :
    Path (step G) (limit L (k+1) z) (true::call w (k+1) s i j z)
      (true::back w (choices G w k s i j ∧ todo G w k s (i+1)) z) := by
  have u := call_space a b h (Nat.le_of_lt q) r z
  by_cases e : j = 2^(G.B w)
  · exact .one u (endReplies G w k s i j z q e)
  have f : j < 2^(G.B w) := by omega
  have t := child (candidate j (G.B w)) (by rw [candidate_size]; exact a.width)
    (pair (frameOf (k+1) s i j) z)
  have d := (Path.one u (push G w k s i j z q f)).trans
    (t.up (push_space a b h (Nat.le_of_lt q) r z))
  have p := d.trans (.one (back_space a k _ _ |> fun v =>
    Nat.le_trans v (push_space a b h (Nat.le_of_lt q) r z)) (load G w k s i j z))
  apply p.trans
  rw [select]
  by_cases m : trial G w k s i j
  · rw [if_pos m]
    have v : (choices G w k s i j ∧ todo G w k s (i+1)) ↔ todo G w k s (i+1) := by
      rw [choices_next G w k s i j f]; simp [m]
    rw [v]; exact next
  · rw [if_neg m]
    have v : choices G w k s i j ↔ choices G w k s i (j+1) := by
      rw [choices_next G w k s i j f]; simp [m]
    rw [v]; exact tries a b h q child next (j+1) f
termination_by 2^(G.B w) - j
decreasing_by omega

theorem questions (a : Fits G w L) (b : k+1 ≤ L) (h : s.length ≤ L)
    (child : Search G w L k) (i : Nat) (q : i ≤ G.Q w) (z) :
    Path (step G) (limit L (k+1) z) (true::call w (k+1) s i 0 z)
      (true::back w (todo G w k s i) z) := by
  by_cases e : i = G.Q w
  · exact .one (call_space a b h q (Nat.zero_le _) z) (endQuestions G w k s i z e)
  have u : i < G.Q w := by omega
  have d := questions a b h child (i+1) u z
  rw [todo_next G w k s i u]
  exact tries a b h u child d 0 (Nat.zero_le _)
termination_by G.Q w - i
decreasing_by omega

theorem search (a : Fits G w L) (b : k ≤ L) : Search G w L k := by
  induction k with
  | zero =>
    intro s h z
    exact .one (call_space a b h (Nat.zero_le _) (Nat.zero_le _) z) (zero G w s z)
  | succ k ih =>
    intro s h z
    rw [← todo_zero]
    exact questions a b h (ih (by omega)) 0 (Nat.zero_le _) z

theorem run (a : Fits G w L) (b : k ≤ L) (h : s.length ≤ L) :
    Path (step G) (limit L k []) (true::call w k s 0 0 [])
      (false::flag (win G w k s)) :=
  (search a b s h []).trans (.one (back_space a k [] _) (leave G w _))

end
end IK.Resource.Stack.Code.DFS
