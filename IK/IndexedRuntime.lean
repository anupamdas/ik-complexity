import IK.IndexedRun
/-!
A deterministic depth-first evaluator. Each transition consults the
current command once, or inspects the top continuation frame. Both
branches of a binary gate are executed, first the left, then the right.
-/
namespace IK.Indexed

variable {X : Type}

/-- Commands that can be invoked directly by an operation. -/
def Child : Op X → X → Prop
 | .stop _, _ => False
 | .go x, y | .flip x, y => y = x
 | .fork _ x y, z => z = x ∨ z = y

inductive Frame (X : Type)
 | left (g : Gate) (x : X)
 | right (g : Gate) (a : Bool)
 | flip

inductive State (X : Type)
 | call (x : X) (l : List (Frame X))
 | ret (a : Bool) (l : List (Frame X))

def State.stack : State X → List (Frame X)
 | .call _ l | .ret _ l => l

def State.Halt (s : State X) : Prop := ∃ a, s = .ret a []

/-- A command is in use if active or suspended in a left frame. -/
def State.Has : State X → X → Prop
 | .call x l, y => y = x ∨ ∃ g, Frame.left g y ∈ l
 | .ret _ l, y => ∃ g, Frame.left g y ∈ l

def tick (step : X → Op X) : State X → State X
 | .call x l =>
   match step x with
   | .stop a => .ret a l
   | .go y => .call y l
   | .flip y => .call y (.flip :: l)
   | .fork g y z => .call y (.left g z :: l)
 | .ret a [] => .ret a []
 | .ret a (.flip :: l) => .ret (!a) l
 | .ret a (.left g z :: l) => .call z (.right g a :: l)
 | .ret b (.right g a :: l) => .ret (g.eval a b) l

def run (step : X → Op X) (s : State X) : Nat → State X
 | 0 => s
 | n+1 => run step (tick step s) n

variable {step : X → Op X} {x : X} {b : Bool} {h H : Nat}

theorem run_add (step : X → Op X) (s : State X) (m n : Nat) :
    run step s (m+n) = run step (run step s m) n := by
  induction m generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,run,ih]; rfl

/-- A run segment with invariants on each source state. The endpoint can
be a return into a suspended context as well as a final answer. -/
structure Segment (step : X → Op X) (H : Nat) (P : X → Prop)
    (s : State X) (t : Nat) (s' : State X) : Prop where
  finish : run step s t = s'
  live : ∀ j < t, ¬ (run step s j).Halt
  bounds : ∀ j < t, let u := run step s j
                    u.stack.length ≤ H ∧ ∀ x, u.Has x → P x

variable {P : X → Prop} {s s' s'' : State X} {t u : Nat}

theorem Segment.chain (a : Segment step H P s t s') (e : Segment step H P s' u s'') :
    Segment step H P s (t+u) s'' where
  finish := by rw [run_add,a.finish,e.finish]
  live j h := by
    by_cases q : j < t
    · exact a.live j q
    · rw [← Nat.add_sub_of_le (Nat.le_of_not_gt q),run_add,a.finish]
      exact e.live _ (by omega)
  bounds j h := by
    by_cases q : j < t
    · exact a.bounds j q
    · dsimp only
      rw [← Nat.add_sub_of_le (Nat.le_of_not_gt q),run_add,a.finish]
      exact e.bounds _ (by omega)

/-- The only stored commands are the unevaluated right operands. -/
def Carries (P : X → Prop) (l : List (Frame X)) :=
  ∀ x, (∃ g, Frame.left g x ∈ l) → P x

variable {l : List (Frame X)} {g : Gate}

theorem Carries.flip (v : Carries P l) : Carries P (.flip :: l) := by
  intro x r
  exact v x (by simpa using r)

theorem Carries.left (v : Carries P l) (g : Gate) (a : P x) :
    Carries P (.left g x :: l) := by
  rintro y ⟨k,e⟩
  rcases List.mem_cons.mp e with eq|m
  · have := (Frame.left.inj eq).2
    exact this.symm ▸ a
  · exact v y ⟨k,m⟩

theorem Carries.right (v : Carries P l) (g : Gate) (a : Bool) :
    Carries P (.right g a :: l) := by
  intro x r
  exact v x (by simpa using r)

theorem Segment.call (e : tick step (.call x l) = s) (p : P x)
    (v : Carries P l) (cap : l.length ≤ H) : Segment step H P (.call x l) 1 s := by
  refine ⟨e,?_,?_⟩
  · intro j t
    obtain rfl : j = 0 := by omega
    simp [run,State.Halt]
  · intro j t
    obtain rfl : j = 0 := by omega
    refine ⟨cap,?_⟩
    rintro y (rfl|m)
    · exact p
    · exact v y m

theorem Segment.ret {f : Frame X} (step : X → Op X) (a : Bool)
    (v : Carries P (f :: l)) (cap : l.length+1 ≤ H) :
    Segment step H P (.ret a (f :: l)) 1 (tick step (.ret a (f :: l))) := by
  refine ⟨rfl,?_,?_⟩
  · intro j t
    obtain rfl : j = 0 := by omega
    simp [run,State.Halt]
  · intro j t
    obtain rfl : j = 0 := by omega
    exact ⟨cap,v⟩

/-- Run one derivation in any return context. The sum of the current
derivation height and its level in the original derivation is at most H.
A jump uses no frame, so the stack can be shorter than that level. -/
theorem Eval.segment (e : Eval step x h b) (R : Nat → X → Prop)
    (sub : ∀ i c, R i c → ∀ y, Child (step c) y → R (i+1) y)
    (ok : ∀ i ≤ H, ∀ c, R i c → P c)
    {i : Nat} (root : R i x) (depth : i+h ≤ H)
    (saved : Carries P l) (stack : l.length ≤ i) :
    ∃ t, t+3 ≤ 4*2^h ∧ Segment step H P (.call x l) t (.ret b l) := by
  induction e generalizing i l with
  | @stop x h a stop =>
    refine ⟨1,?_,Segment.call (by rw [tick,stop]) (ok i (by omega) x root) saved (by omega)⟩
    exact Nat.mul_le_mul_left 4 (Nat.one_le_two_pow)
  | @go x y h a go _ ih =>
    have r := sub i x root y (by rw [go]; rfl)
    obtain ⟨t,cost,body⟩ := ih r (by omega) saved (by omega)
    have start : Segment step H P (.call x l) 1 (.call y l) :=
      Segment.call (by rw [tick,go]) (ok i (by omega) x root) saved (by omega)
    refine ⟨_,?_,start.chain body⟩
    rw [Nat.pow_succ]; omega
  | @flip x y h a flip _ ih =>
    have r := sub i x root y (by rw [flip]; rfl)
    obtain ⟨t,cost,body⟩ := ih r (by omega) saved.flip (by simp; omega)
    have start : Segment step H P (.call x l) 1 (.call y (.flip :: l)) :=
      Segment.call (by rw [tick,flip]) (ok i (by omega) x root) saved (by omega)
    have done := Segment.ret step a saved.flip (H:=H) (by omega)
    refine ⟨_,?_,(start.chain body).chain done⟩
    rw [Nat.pow_succ]; omega
  | @fork x y z g h a b fork _ _ ih₁ ih₂ =>
    have r := sub i x root y (by rw [fork]; exact Or.inl rfl)
    have q := sub i x root z (by rw [fork]; exact Or.inr rfl)
    have v := saved.left g (ok _ (by omega) z q)
    have w := saved.right g a
    obtain ⟨t,cost,first⟩ := ih₁ r (by omega) v (by simp; omega)
    obtain ⟨u,price,second⟩ := ih₂ q (by omega) w (by simp; omega)
    have start : Segment step H P (.call x l) 1 (.call y (.left g z :: l)) :=
      Segment.call (by rw [tick,fork]) (ok i (by omega) x root) saved (by omega)
    have mid := Segment.ret step a v (H:=H) (by omega)
    have done := Segment.ret step b w (H:=H) (by omega)
    refine ⟨_,?_,((((start.chain first).chain mid).chain second).chain done)⟩
    rw [Nat.pow_succ]; omega

/-- The execution halts for the first time at t. Every command in the
current state, including each suspended operand, obeys the invariant at
some level bounded by the height of the original evaluation. -/
theorem Eval.runtime (e : Eval step x h b) (R : Nat → X → Prop)
    (g : ∀ i c, R i c → ∀ y, Child (step c) y → R (i+1) y) (init : R 0 x) :
    ∃ t, t+3 ≤ 4*2^h ∧ run step (.call x []) t = .ret b [] ∧
      (∀ j < t, ¬ (run step (.call x []) j).Halt) ∧
      ∀ j ≤ t, let s := run step (.call x []) j
               s.stack.length ≤ h ∧ ∀ c, s.Has c → ∃ i, i ≤ h ∧ R i c := by
  let Q := fun c => ∃ i, i ≤ h ∧ R i c
  have v : Carries Q [] := by simp [Carries]
  obtain ⟨t,cost,body⟩ :=
    e.segment R g (H:=h) (fun i hi _ u => ⟨i,hi,u⟩) init (by omega) v (by simp)
  refine ⟨t,cost,body.finish,body.live,?_⟩
  intro j u
  rcases Nat.eq_or_lt_of_le u with rfl|a
  · dsimp only
    rw [body.finish]
    exact ⟨Nat.zero_le _,v⟩
  · exact body.bounds j a

/-- A direct call edge records one descent in the evaluation tree. -/
inductive Descent (step : X → Op X) (x : X) : Nat → X → Prop
 | root : Descent step x 0 x
 | down {i y z} : Descent step x i y → Child (step y) z → Descent step x (i+1) z

theorem Eval.paths (e : Eval step x h b) :
    ∃ t, t+3 ≤ 4*2^h ∧ run step (.call x []) t = .ret b [] ∧
      (∀ j < t, ¬ (run step (.call x []) j).Halt) ∧
      ∀ j ≤ t, let s := run step (.call x []) j
               s.stack.length ≤ h ∧ ∀ c, s.Has c → ∃ i, i ≤ h ∧ Descent step x i c :=
  e.runtime (Descent step x) (fun _ _ d _ v => .down d v) .root

/-- Count a stack cell link and a tag, followed by any gate, command or
saved answer. Each suspended command is charged in full, even if some of
its data are shared. -/
def Frame.volume (size : X → Nat) : Frame X → Nat
 | .left _ c => 3 + size c
 | .right _ _ => 4
 | .flip => 2

def State.volume (size : X → Nat) : State X → Nat
 | .call c l => 2 + size c + (l.map (Frame.volume size)).sum
 | .ret _ l => 3 + (l.map (Frame.volume size)).sum

theorem State.volume_le (s : State X) (size : X → Nat) {m : Nat}
    (bounded : ∀ c, s.Has c → size c ≤ m) :
    s.volume size ≤ (s.stack.length+1)*(m+4) := by
  have aux (l : List (Frame X)) (v : Carries (fun c => size c ≤ m) l) :
      (l.map (Frame.volume size)).sum ≤ l.length * (m+4) := by
    induction l with
    | nil => simp
    | cons f l ih =>
      have tail := ih (fun c ⟨g,u⟩ => v c ⟨g,List.mem_cons_of_mem _ u⟩)
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      apply Nat.add_le_add tail
      cases f with
      | left g x =>
        have u : size x ≤ m := v x ⟨g,List.mem_cons_self⟩
        rw [Frame.volume]; omega
      | right | flip => rw [Frame.volume]; omega
  cases s with
  | call c l =>
    have u := bounded c (.inl rfl)
    have v := aux l (fun x z => bounded x (.inr z))
    rw [State.volume,State.stack,Nat.succ_mul]; omega
  | ret a l =>
    have v := aux l bounded
    rw [State.volume,State.stack,Nat.succ_mul]; omega

/-- Instantiate the level invariant with a representation bound on the
size of commands. This bound applies also in states between the two
operands of a gate. -/
theorem Eval.volume (e : Eval step x h b) (R : Nat → X → Prop)
    (g : ∀ i c, R i c → ∀ y, Child (step c) y → R (i+1) y) (init : R 0 x)
    (size : X → Nat) {m : Nat} (bound : ∀ i ≤ h, ∀ c, R i c → size c ≤ m) :
    ∃ t, t+3 ≤ 4*2^h ∧ run step (.call x []) t = .ret b [] ∧
      (∀ j < t, ¬ (run step (.call x []) j).Halt) ∧
      ∀ j ≤ t, (run step (.call x []) j).volume size ≤ (h+1)*(m+4) := by
  obtain ⟨t,cost,result,live,safe⟩ := e.runtime R g init
  refine ⟨t,cost,result,live,fun j v => ?_⟩
  obtain ⟨u,z⟩ := safe j v
  refine Nat.le_trans (State.volume_le _ size ?_) (Nat.mul_le_mul_right _ (Nat.succ_le_succ u))
  intro c a
  obtain ⟨i,k,r⟩ := z c a
  exact bound i k c r

theorem run_succ (step : X → Op X) (s : State X) (n : Nat) :
    run step s (n+1) = tick step (run step s n) := run_add step s n 1

theorem run_halt (e : run step s t = .ret b []) (a : t ≤ u) :
    run step s u = .ret b [] := by
  induction a with
  | refl => exact e
  | step _ ih => rw [run_succ, ih]; rfl

/-- A common clock suffices for every derivation of height at most h. -/
theorem Eval.clocked (e : Eval step x h b) :
    run step (.call x []) (4*2^h-3) = .ret b [] := by
  obtain ⟨_,cost,out,_⟩ := e.paths
  exact run_halt out (by omega)

theorem Eval.unique_result {c : Bool} (e : Eval step x h b) (f : Eval step x H c) : b = c := by
  obtain ⟨t,_,p,_⟩ := e.paths
  obtain ⟨u,_,q,_⟩ := f.paths
  exact (State.ret.inj ((run_halt p (Nat.le_max_left t u)).symm.trans
    (run_halt q (Nat.le_max_right t u)))).1

end IK.Indexed
