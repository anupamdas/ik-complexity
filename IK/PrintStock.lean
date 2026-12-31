import IK.PrintJobs
/-! Construction of the public copy stocks and the depth-one selector.
Every occurrence is copied, including repetitions. The integer field of a
rank label is its number of old constructors. -/
namespace IK.Print
open F Rank Tile Select
variable {α β ι : Type}

/-- Incremental word representation of recursive labels. -/
abbrev Label := Nat × (Pub ⊕ Flag Bool)
def packName : A → Label
 | .pub t => (0,.inl t)
 | .mark p => (0,.inr p)
 | .old a => ((packName a).1+1,(packName a).2)
def unpackName : Label → A
 | (0,.inl t) => .pub t
 | (0,.inr p) => .mark p
 | (k+1,h) => .old (unpackName (k,h))
theorem unpack (a) : unpackName (packName a) = a := by
  induction a with
  | pub | mark => simp [unpackName,packName]
  | old a ih => rw [packName,unpackName]; exact congrArg A.old ih
theorem pack_eq (a b) : packName a = packName b ↔ a = b :=
  ⟨fun h => (unpack a).symm.trans ((congrArg unpackName h).trans (unpack b)),congrArg _⟩
def raise : Label → Label
 | (0,.inl t) => (0,.inl t)
 | (k,p) => (k+1,p)
theorem raised (a : A) : packName (up a) = raise (packName a) := by cases a <;> rfl

def volume (part : ι → F α) : List ι → Nat
 | [] => 0
 | j::l => (part j).len+1+volume part l

/-- Atom extraction uses one preorder scan per job. List mapping
and concatenation visit each variable in a job exactly once. -/
def pile (part : ι → F α) (key : α → A) : List ι → Run (List A)
 | [] => ⟨[],8⟩
 | j::l =>
    let t := collect (part j) []
    let r := pile part key l
    ⟨t.out.map key ++ r.out,t.steps+16*(t.out.length+1)+r.steps⟩
theorem pile_ok (part : ι → F α) (key : α → A) (l : List ι) :
    (pile part key l).out = l.flatMap (fun j => (vars (part j)).map key) ∧
    (pile part key l).steps ≤ 8+28*volume part l := by
  induction l with
  | nil => simp [pile,volume]
  | cons j l ih =>
    have u := collected (part j) []
    have v := var_bound (part j)
    simp only [pile,volume,List.flatMap_cons,ih.1,u.1,u.2,List.append_nil]
    exact ⟨trivial,by omega⟩

theorem volume_weight (l : Jobs) : volume Prod.snd l = weight l := by
  induction l <;> simp [volume,weight, *]
theorem volume_mass (l : Tasks) : volume (fun j : Task => j.2.2) l = Board.mass l := by
  induction l <;> simp [volume,Board.mass, *]

/-- Build the public name list (two length-m maps and d four-entry
blocks), concatenate and emit each nine-node rule. -/
def copies (part : ι → F α) (key : α → A) (rule : A → F (Var A))
    (m d : Nat) (l : List ι) : Run (F (Var A)) :=
  let v := pile part key l
  let a := names m d
  let u := tree (each (a ++ v.out) rule)
  ⟨u.out,v.steps+64*(m+d+1)+16*a.length+u.steps⟩

theorem nameCount (m d) : (names m d).length = 2*m+2+4*d := by
  induction d with
  | zero => simp [names]; omega
  | succ d ih => simp [names,ih]; omega

def copyCost (m d w k) := 8+28*w+64*(m+d+1)+16*(2*m+2+4*d)+16*k
theorem copies_spec (part : ι → F α) (key : α → A) (rule : A → F (Var A)) (m d) (l : List ι) :
    let a := each (names m d ++ l.flatMap (fun j => (vars (part j)).map key)) rule
    (copies part key rule m d l).out = a ∧
    (copies part key rule m d l).steps ≤ copyCost m d (volume part l) a.len := by
  have t := pile_ok part key l
  unfold copies copyCost; dsimp only
  rw [tree_ok,t.1,nameCount]
  exact ⟨rfl,Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right t.2 _) _) (tree_cost _)⟩

/-- Selector copy stock extracts only data leaves. -/
def selected {k} : F (Sym α k) → List α → Run (List α)
 | .atom (.data x),l => ⟨x::l,16⟩
 | .atom (.bit _ _),l | .bot,l => ⟨l,16⟩
 | .conj a b,l | .disj a b,l | .impl a b,l =>
    let v := selected b l
    let u := selected a v.out
    ⟨u.out,u.steps+v.steps+16⟩
 | .box a,l | .dia a,l =>
    let v := selected a l
    ⟨v.out,v.steps+16⟩

theorem selected_ok {k} (a : F (Sym α k)) (l : List α) :
    (selected a l).out = dataList a ++ l ∧ (selected a l).steps = 16*a.len := by
  induction a generalizing l with
  | atom x => cases x <;> simp [selected,dataList,len]
  | bot => simp [selected,dataList,len]
  | conj a b i j | disj a b i j | impl a b i j =>
    have u := j l; have v := i (dataList b ++ l)
    simp only [selected,dataList,len,v.1,v.2,u.1,u.2,List.append_assoc]; exact ⟨trivial,by omega⟩
  | box a h | dia a h => simp [selected,dataList,len,(h l).1,(h l).2]; omega

def selector {k} (s : α) (a : F (Sym α k)) : Run (F (Var α)) :=
  let t := selected a []
  let c := tree (each t.out copy)
  let r := tree (each (List.range k) (@branching α))
  let p := expand (fun x => ⟨atom (Select.emit x),8⟩) a
  let w := conj (atom (.level 0)) (conj r.out (impl (atom (.level k)) (disj (atom (.cost k)) p.out)))
  ⟨conj c.out (conj (impl (box (atom (.cost 0))) (atom (.data s)))
     (conj (impl (atom (.data s)) (box (atom (.cost k)))) (box w))),
    t.steps+c.steps+r.steps+p.steps+32*(k+1)+400⟩

theorem selector_ok {k} (s : α) (a : F (Sym α k)) :
    (selector s a).out = body s a ∧
    (selector s a).steps ≤ 200*a.len+450*k+550 := by
  have u := selected_ok a []
  have p := expansion (fun x => (⟨atom (Select.emit x),8⟩ : Run (F (Var α))))
    (c:=8) (fun _ => Nat.le_refl _) a
  have r := tree_cost (each (List.range k) (@branching α))
  have b : Cost (each (List.range k) (@branching α)) (k*26+3) := by
    simpa only [List.length_range] using
      (Cost.allOf (f:=@branching α) (i:=25) (List.range k) (fun _ _ => ⟨rfl,by apply of_decide_eq_true; rfl⟩))
  have c := tree_cost (each (dataList a) copy)
  rw [(copy_size _).1] at c
  have := var_size a; have := b.2
  unfold selector; dsimp only
  rw [u.1,List.append_nil,u.2,tree_ok,tree_ok,renamed _ Select.emit (fun _ => rfl)]
  exact ⟨rfl,by omega⟩
end IK.Print
