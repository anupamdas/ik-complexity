import IK.SpaceArena
/-!
Correctness of the individual instructions on encoded frames. The
budget has one fixed-size allowance per pending recursive call.
-/
namespace IK.Resource.Stack.Code.DFS
open Classical ProbeWord
noncomputable section
variable (G : Rules) (w : Word)

def win (k : Nat) (s : Word) := Arena.Win (G.B w) (G.Q w) (G.ok w) (G.done w) (G.reply w) k s
def trial (k : Nat) (s : Word) (i j : Nat) :=
  G.ok w s i ∧ (G.done w s i ∨
    G.reply w s i (candidate j (G.B w)) ∧ win G w k (candidate j (G.B w)))
def todo (k : Nat) (s : Word) (i : Nat) :=
  ∀ r, i ≤ r → r < G.Q w → G.ok w s r ∧
    (G.done w s r ∨ ∃ t : Word, t.length = G.B w ∧ G.reply w s r t ∧ win G w k t)
def choices (k : Nat) (s : Word) (i j : Nat) :=
  ∃ r, j ≤ r ∧ r < 2^(G.B w) ∧ trial G w k s i r

theorem todo_zero (k s) : todo G w k s 0 ↔ win G w (k+1) s := by
  simp only [todo,win,Arena.Win,Nat.zero_le,true_implies]

theorem todo_next (k s i) (h : i < G.Q w) :
    todo G w k s i ↔ choices G w k s i 0 ∧ todo G w k s (i+1) := by
  constructor
  · intro p
    refine ⟨?_,fun r u => p r (by omega)⟩
    obtain ⟨g,v⟩ := p i (Nat.le_refl _) h
    rcases v with d|⟨t,a,b,c⟩
    · exact ⟨0,Nat.zero_le _,Nat.two_pow_pos _,g,.inl d⟩
    · obtain ⟨j,l,e⟩ := exhaust t
      rw [a] at l e
      exact ⟨j,Nat.zero_le _,l,g,.inr (by rw [e]; exact ⟨b,c⟩)⟩
  · rintro ⟨⟨r,_,_,g,v⟩,p⟩ j u q
    by_cases e : i = j
    · subst j
      refine ⟨g,?_⟩
      rcases v with d|⟨b,c⟩
      · exact .inl d
      · exact .inr ⟨_,candidate_size _ _,b,c⟩
    · exact p j (by omega) q

theorem choices_next (k s i j) (h : j < 2^(G.B w)) :
    choices G w k s i j ↔ trial G w k s i j ∨ choices G w k s i (j+1) := by
  constructor
  · rintro ⟨r,l,u,v⟩
    by_cases e : r = j
    · subst r; exact .inl v
    · exact .inr ⟨r,by omega,u,v⟩
  · rintro (v|⟨r,l,u,v⟩)
    · exact ⟨j,Nat.le_refl _,h,v⟩
    · exact ⟨r,by omega,u,v⟩

def frameOf (k : Nat) (s : Word) (i j : Nat) :=
  data (ones k) s (ones i) (Index.word j)
def call (k : Nat) (s : Word) (i j : Nat) (z : Word) :=
  pair [true] (pair w (pair (frameOf k s i j) z))
def back (P : Prop) (z : Word) :=
  pair [] (pair w (pair (flag P) z))

theorem zero (s z) : step G (call w 0 s 0 0 z) = true::back w (win G w 0 s) z := by
  simp only [step,call,left_pair,right_pair,reduceCtorEq,if_false,descend,depth,
    frameOf,data,ones,List.replicate_zero,if_true,back,win,Arena.Win,send,flag]

theorem endQuestions (k s i z) (e : i = G.Q w) :
    step G (call w (k+1) s i 0 z) = true::back w (todo G w k s i) z := by
  have t : todo G w k s i := by intro r p q; omega
  have u : ones (k+1) ≠ [] := by simp [ones]
  simp only [step,call,left_pair,right_pair,reduceCtorEq,if_false,descend,depth,
    frameOf,data,if_neg u,challenge,length_ones,select,if_pos e,back,send,flag,if_pos t]

theorem endReplies (k s i j z) (l : i < G.Q w) (e : j = 2^(G.B w)) :
    step G (call w (k+1) s i j z) =
      true::back w (choices G w k s i j ∧ todo G w k s (i+1)) z := by
  have t : ¬ (choices G w k s i j ∧ todo G w k s (i+1)) := by rintro ⟨⟨r,p,q,_⟩,_⟩; omega
  have u : ones (k+1) ≠ [] := by simp [ones]
  have v : ¬ (Index.word j).length ≤ G.B w := by rw [Index.fits,e]; exact Nat.lt_irrefl _
  simp only [step,call,left_pair,right_pair,reduceCtorEq,if_false,descend,depth,
    frameOf,data,if_neg u,challenge,length_ones,select,if_neg (Nat.ne_of_lt l),
    replyIndex,if_neg v,back,send,flag,if_neg t]

theorem push (k s i j z) (l : i < G.Q w) (h : j < 2^(G.B w)) :
    step G (call w (k+1) s i j z) =
      true::call w k (candidate j (G.B w)) 0 0 (pair (frameOf (k+1) s i j) z) := by
  have u : ones (k+1) ≠ [] := by simp [ones]
  have v : (Index.word j).length ≤ G.B w := (Index.fits _ _).mpr h
  have e : (ones (k+1)).tail = ones k := by simp [ones]
  simp only [step,call,left_pair,right_pair,reduceCtorEq,if_false,descend,depth,
    frameOf,data,if_neg u,challenge,length_ones,select,if_neg (Nat.ne_of_lt l),
    replyIndex,if_pos v,e,invoke,show Index.word 0 = [] by rw [Index.word.eq_1 0,if_pos rfl]]
  rfl

theorem load (k s i j z) :
    step G (back w (win G w k (candidate j (G.B w))) (pair (frameOf (k+1) s i j) z)) =
      true::select (trial G w k s i j) (call w (k+1) s (i+1) 0 z)
        (call w (k+1) s i (j+1) z) := by
  have u : pair (frameOf (k+1) s i j) z ≠ [] := by
    intro e
    have := congrArg List.length e
    rw [pair_length,List.length_nil] at this; omega
  have e : true :: ones i = ones (i+1) := (List.replicate_succ ..).symm
  simp only [step,back,left_pair,right_pair,if_true,resume,if_neg u]
  have p : combine G w (frameOf (k+1) s i j) (flag (win G w k (candidate j (G.B w)))) ↔
      trial G w k s i j := by
    simp only [combine,frameOf,data,bundle,challenge,replyIndex,left_pair,right_pair,
      length_ones,ne_eq,flag_nil,not_not,trial]; rfl
  simp only [select,p]
  by_cases a : trial G w k s i j
  · simp only [if_pos a,invoke,call,frameOf,data,depth,bundle,challenge,replyIndex,
      left_pair,right_pair,e,show Index.word 0 = [] by rw [Index.word.eq_1 0,if_pos rfl]]
  · simp only [if_neg a,invoke,call,frameOf,data,depth,bundle,challenge,replyIndex,
      left_pair,right_pair,Index.increment]

theorem leave (P : Prop) : step G (back w P []) = false::flag P := by
  simp only [step,back,left_pair,right_pair,if_true,resume]
end
end IK.Resource.Stack.Code.DFS
