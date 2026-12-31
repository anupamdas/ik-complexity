import IK.ProofCircuit
/-! Explicit bounds on the tree syntax and exact stock of modal names. -/
namespace IK.Few.Circuit
open F IPC Types Round Lifting Code
variable {m s b : Bool} {a d : Form} {k i n : Nat}

theorem size_base (m s : Bool) (i : Nat) : (base m s i).size ≤ 500 := by
  cases m <;> cases s <;>
    simp only [base,ask,if_true,if_false] <;> split
  all_goals repeat first | decide | split

theorem size_step (s : Bool) (i : Nat) : (step s i).size ≤ 500 := by
  unfold step; split <;> simp [size,cut,above]

theorem base_len (m s : Bool) (i : Nat) : (baseVar m s i).len ≤ 2 := by
  cases m <;> cases s <;> simp [baseVar,len,raw]

theorem rhs_bound (m s : Bool) (k i : Nat) : (rhs m k s i).len ≤ 500 := by
  cases k with
  | zero => exact Nat.le_trans ((base m s i).bound (base_len m)) (size_base ..)
  | succ k => exact Nat.le_trans ((step s i).bound (v:=gate k)
      (by intros; exact Nat.le_succ _)) (size_step ..)

theorem eqs_length (m : Bool) (k : Nat) : (eqs m k).len ≤ 15000 := by
  apply Nat.le_trans (each_len (k:=2020) _)
  · simp [List.length_range]
  · intro j _
    have a := rhs_bound m true k j
    have b := rhs_bound m false k j
    simp only [iffF,len,gate]; omega

theorem g_length (m : Bool) (n : Nat) : (G m n).len ≤ 15100*n+15200 := by
  have a : (entries m).len ≤ 80 := by
    apply Nat.le_trans (each_len (k:=24) _)
    · simp
    · intro i _
      cases m <;> simp [iffF,len,baseVar,raw]
  have b := each_len (l:=List.range (n+1)) (g:=eqs m) (k:=15000) (fun k _ => eqs_length _ k)
  have c := each_len (l:=List.range n) (g:=exits) (k:=40)
    (by intro i _; simp [exits,iffF,output,cut,emit,gate,out,len])
  rw [List.length_range] at b c
  simp only [G,len]
  omega

theorem length (m : Bool) (n : Nat) : (formula n (G m n)).len ≤ 30400*n+30500 := by
  have u := g_length m n
  have v := Few.length n (G m n)
  omega

def baseList (m : Bool) : List Form :=
  if m then [box (raw 0),dia (raw 1)] else [box (raw 0),box (raw 1),box (raw 2)]

def Only (m : Bool) (a : Form) := ∀ d ∈ a.subs, Modal d → d ∈ baseList m

theorem Only.pair (h : Only m a) (g : Only m d) : Only m (conj a d) := by
  intro u e s
  simp [subs] at e
  rcases e with rfl|e|e
  · contradiction
  · exact h _ e s
  · exact g _ e s

theorem Only.arr (h : Only m a) (g : Only m d) : Only m (impl a d) := by
  intro u e s
  simp [subs] at e
  rcases e with rfl|e|e
  · contradiction
  · exact h _ e s
  · exact g _ e s

theorem Only.iff (h : Only m a) (g : Only m d) : Only m (iffF a d) :=
  (h.arr g).pair (g.arr h)

theorem only_atom (m : Bool) (p : Label) : Only m (atom p) := by
  intro a e v
  simp [subs] at e
  subst a; contradiction

theorem only_each {l : List Nat} {f : Nat → Form} (h : ∀ i, Only m (f i)) : Only m (each l f) := by
  intro d e s
  obtain ⟨i,_,u⟩ := (each_head s).mp e
  exact h i _ u s

theorem only_base (m s : Bool) (i : Nat) : Only m (baseVar m s i) := by
  intro d e v
  cases m <;> cases s <;> simp [baseVar,raw,subs] at e
  · subst d; contradiction
  · rcases e with rfl|rfl
    · have h := Nat.mod_lt i (by decide : 0 < 3)
      simp [baseList,raw]; omega
    · contradiction
  · rcases e with rfl|rfl
    · simp [baseList,raw]
    · contradiction
  · rcases e with rfl|rfl
    · simp [baseList,raw]
    · contradiction

theorem only_code {v : Vars} (a : Code s) (h : ∀ s i, Only m (v s i)) : Only m (a.emit v) := by
  intro d e g
  obtain ⟨b,i,t⟩ := a.heads g e
  exact h _ _ _ t g

theorem only_rhs (m : Bool) (k : Nat) (s : Bool) (i : Nat) : Only m (rhs m k s i) := by
  cases k with
  | zero => exact only_code (base m s i) (only_base m)
  | succ k => exact only_code (v:=gate k) (step s i) (fun _ _ => only_atom _ _)

theorem only_G (m : Bool) (n : Nat) : Only m (G m n) := by
  apply Only.pair
  · exact only_each (fun i => ((only_base m true i).iff (only_base m true i)).pair
      ((only_base m false i).iff (only_base m false i)))
  · apply Only.pair
    · exact only_each (fun k => only_each (fun i =>
        ((only_atom m _).iff (only_rhs m k false i)).pair ((only_atom m _).iff (only_rhs m k true i))))
    · have g (i b) : Only m ((output b).emit (gate (i+1))) :=
        only_code (v:=gate (i+1)) _ (fun _ _ => only_atom _ _)
      exact only_each (fun i => ((only_atom m _).iff (g i false)).pair ((only_atom m _).iff (g i true)))

def allHeads (m : Bool) (n : Nat) :=
  box t :: box (C n) :: box (H n (G m n)) :: baseList m

theorem all_heads (m : Bool) (n : Nat) (a : Form) :
    a ∈ allHeads m n ↔ a ∈ stock n (G m n) ∧ Modal a := by
  simp only [allHeads,List.mem_cons]
  constructor
  · rintro (rfl|rfl|rfl|e)
    · exact ⟨mem_t,trivial⟩
    · exact ⟨mem_C,trivial⟩
    · exact ⟨mem_H,trivial⟩
    · cases m <;> simp [baseList] at e
      · rcases e with rfl|rfl|rfl
        · exact ⟨stockG (input_mem false n true 0),trivial⟩
        · exact ⟨stockG (input_mem false n true 1),trivial⟩
        · exact ⟨stockG (input_mem false n true 2),trivial⟩
      · rcases e with rfl|rfl
        · exact ⟨stockG (input_mem true n true 0),trivial⟩
        · exact ⟨stockG (input_mem true n false 0),trivial⟩
  · rintro ⟨e,g⟩
    exact (Few.heads g e).imp_right (Or.imp_right (Or.imp_right (fun v => only_G m n a v g)))

theorem distinct (m : Bool) (n : Nat) : (allHeads m n).Nodup := by
  cases m <;> simp [allHeads,baseList,C,t,H,raw]
end IK.Few.Circuit
