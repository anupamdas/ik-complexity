import IK.PrintBoard
/-! Printing guarded, flattened outputs. Subformula names are pointers
into the guarded syntax tree. Their equality is structural, and a
comparison is charged for all nodes of its first argument. -/
namespace IK.Print
open F Resource
variable {α : Type}

def sameTree [DecidableEq α] : F α → F α → Run Bool
 | .atom x,.atom y => ⟨decide (x=y),16⟩
 | .bot,.bot => ⟨true,16⟩
 | .conj a b,.conj c d | .disj a b,.disj c d | .impl a b,.impl c d =>
    join Bool.and (sameTree a c) (sameTree b d)
 | .box a,.box b | .dia a,.dia b => one id (sameTree a b)
 | _,_ => ⟨false,16⟩

theorem sameTree_spec [DecidableEq α] (a b : F α) :
    (sameTree a b).out = decide (a = b) ∧ (sameTree a b).steps ≤ 16*a.len := by
  induction a generalizing b with
  | atom x | bot => cases b <;> simp [sameTree,len]
  | conj a b i j | disj a b i j | impl a b i j =>
    cases b <;> simp only [sameTree,join,len,reduceCtorEq] <;> try exact ⟨rfl,by omega⟩
    all_goals
      rename_i c d
      have u := i c; have v := j d
      simp [u.1,v.1]; omega
  | box a h | dia a h =>
    cases b <;> simp only [sameTree,one,len,reduceCtorEq] <;> try exact ⟨rfl,by omega⟩
    all_goals
      rename_i b
      have u := h b
      simp [u.1]; omega

def preorder : F α → List (F α) → Run (List (F α))
 | .atom x,l => ⟨atom x::l,16⟩
 | .bot,l => ⟨bot::l,16⟩
 | c@(.conj a b),l | c@(.disj a b),l | c@(.impl a b),l =>
    let v := preorder b l
    let u := preorder a v.out
    ⟨c::u.out,u.steps+v.steps+16⟩
 | c@(.box a),l | c@(.dia a),l =>
    let u := preorder a l
    ⟨c::u.out,u.steps+16⟩

theorem preorder_ok (a : F α) (l : List (F α)) :
    (preorder a l).out = a.subs ++ l ∧ (preorder a l).steps = 16*a.len := by
  induction a generalizing l with
  | atom | bot => simp [preorder,subs,len]
  | conj a b i j | disj a b i j | impl a b i j =>
    have u := j l; have v := i (b.subs ++ l)
    simp [preorder,subs,len,v.1,v.2,u.1,u.2]; omega
  | box a h | dia a h => simp [preorder,subs,len,(h l).1,(h l).2]; omega

theorem subSize {a b : F α} (e : b ∈ a.subs) : b.len ≤ a.len := by
  induction a with
  | atom | bot => obtain rfl := List.mem_singleton.mp e; exact Nat.le_refl _
  | conj x y l r | disj x y l r | impl x y l r =>
    simp only [subs,List.mem_cons,List.mem_append] at e
    rcases e with (rfl|e)|e
    · exact Nat.le_refl _
    · have := l e; rw [len]; omega
    · have := r e; rw [len]; omega
  | box a h | dia a h =>
    rcases List.mem_cons.mp e with rfl|e
    · exact Nat.le_refl _
    · have := h e; rw [len]; omega

theorem clause_names (a : F α) : Writer.names (clause a) ⊆ a.subs := by
  have n (b : F α) : Writer.names (name b) ⊆ [b] := by
    cases b <;> simp [name,Writer.names]
  have u := n a
  have h : Writer.names (IK.layer name a) ⊆ a.subs := by
    cases a with
    | atom | bot => simp [IK.layer,Writer.names,subs]
    | conj x y | disj x y | impl x y =>
      rw [IK.layer,Writer.names]; intro b g
      rcases List.mem_append.mp g with e|e
      · obtain rfl := List.mem_singleton.mp (n _ e)
        simp [subs,mem_subs]
      · obtain rfl := List.mem_singleton.mp (n _ e)
        simp [subs,mem_subs]
    | box x | dia x =>
      rw [IK.layer,Writer.names]; intro b g
      obtain rfl := List.mem_singleton.mp (n _ g)
      simp [subs,mem_subs]
  have t : Writer.names (name a) ⊆ a.subs := by
    intro b e; obtain rfl := List.mem_singleton.mp (u e); exact mem_subs _
  simp only [clause,iffF,Writer.names]
  intro b g; simp only [List.mem_append] at g
  exact g.elim (fun q => q.elim (fun z => t z) (fun z => h z))
    (fun q => q.elim (fun z => h z) (fun z => t z))

theorem flat_names (a : F α) : Writer.names (flat a) ⊆ a.subs := by
  have d (l : List (F α)) (e : l ⊆ a.subs) : Writer.names (meet (l.map clause)) ⊆ a.subs := by
    induction l with
    | nil => simp [meet,top,Writer.names]
    | cons j l ih =>
      rw [List.map_cons,meet,Writer.names]
      intro b g; rcases List.mem_append.mp g with g|g
      · exact subs_nested (e List.mem_cons_self) (clause_names j g)
      · exact ih (fun _ m => e (List.mem_cons_of_mem _ m)) g
  have u : Writer.names (defs a) ⊆ a.subs := d _ (List.Subset.refl _)
  have f : Writer.names (name a) ⊆ a.subs := by
    cases a <;> simp [name,Writer.names,subs]
  intro b e; simp only [flat,Writer.names,List.mem_append] at e
  exact e.elim (fun q => q.elim (fun z => u z) (fun z => u z)) (fun z => f z)

/-- The guard pass, subformula enumeration and the constant-size
clauses generated for each syntax node. The clause list is shared. -/
def flatten (a : F Nat) : Run (F (F (Alphabet Nat))) :=
  let g := guard 0 a
  let s := preorder g []
  let d := meet (s.out.map clause)
  ⟨impl (conj d (box d)) (name g),
    64*a.len+s.steps+512*(s.out.length+1)⟩

theorem flatten_ok (a : F Nat) :
    (flatten a).out = flat (guard 0 a) ∧ (flatten a).steps ≤ 1700*a.len+512 := by
  have l (b : F (Alphabet Nat)) : b.subs.length = b.len := by
    induction b <;> simp [subs,len, *] <;> omega
  have t := guard_len 0 a
  simp only [flatten,(preorder_ok ..).1,(preorder_ok ..).2,List.append_nil,l]
  exact ⟨rfl,by omega⟩
end IK.Print
