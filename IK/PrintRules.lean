import IK.PrintStock
/-! Instrumented guard and job expansion. Public indices in the
formula compiler never require an address of tower size. In the
only all-ones address, the bits are emitted directly. -/
namespace IK.Print
open F Rank Tile Select
variable {α β ι : Type}

/-- Translate the guard template, including generation of its nodes.
A bit test may expand to a constant when the index is out of range. -/
def guardRun (m : Nat) : Cond → Run (F (Sym α (m+m)))
 | .yes => ⟨top,48⟩
 | .no => ⟨bot,48⟩
 | .bit s k v => ⟨literal m s k v,48⟩
 | .both p q => join conj (guardRun m p) (guardRun m q)
 | .either p q => join disj (guardRun m p) (guardRun m q)

theorem guard_spec (m : Nat) (c : Cond) :
    (guardRun (α:=α) m c).out = Cond.emitC m c ∧
    (guardRun (α:=α) m c).steps ≤ 48*(Cond.emitC (α:=α) m c).len := by
  induction c with
  | bit s k v =>
    simp only [guardRun,Cond.emitC,literal]
    split <;> simp [top,len] <;> split <;> simp [top,len]
  | both _ _ i j | either _ _ i j =>
    simp only [guardRun,Cond.emitC,join,i.1,j.1,len]
    exact ⟨trivial,by omega⟩
  | _ => simp [guardRun,Cond.emitC,len,top]

/-- Every variable occurrence is expanded separately. Each expansion
is a fixed recipe or a length-m loop with constant work per cell. -/
def instanceRun (g : α → F β) (a : F α) :=
  expand (fun x => tree (g x)) a
theorem instance_spec (g : α → F β) (a : F α) :
    (instanceRun g a).out = sub g a ∧
    (instanceRun g a).steps ≤ 16*a.len+16*(sub g a).len := by
  refine ⟨expanded _ _ (fun x => tree_ok _) _,?_⟩
  unfold instanceRun
  induction a with
  | atom x =>
    have := tree_cost (g x); simp only [sub,expand,one,len]; omega
  | _ => simp only [sub,expand,join,one,len]; omega

def batch (make : ι → Run (F α)) : List ι → Run (F α)
 | [] => ⟨top,48⟩
 | j::l => join conj (make j) (batch make l)

theorem batch_spec {part : ι → F β} {make : ι → Run (F α)} {emit : ι → F α}
    (h : ∀ j, (make j).out = emit j ∧
      (make j).steps ≤ 16*(part j).len+64*(emit j).len) (l : List ι) :
    (batch make l).out = each l emit ∧
    (batch make l).steps ≤ 16*volume part l + 64*(each l emit).len := by
  induction l with
  | nil => exact ⟨rfl,by change 48 ≤ 16*0+64*3; decide⟩
  | cons j l ih =>
    have u := h j
    rw [batch,volume]
    change (make j).out.conj (batch make l).out = (emit j).conj (each l emit) ∧
      (make j).steps+(batch make l).steps+16 ≤ _+64*(1+(emit j).len+(each l emit).len)
    exact ⟨by rw [u.1,ih.1],by omega⟩

def basicClause (m) (j : Job) : Run (F (S m)) :=
  join impl (guardRun m (gate m j.1))
    (instanceRun (inp (fun p => atom (.data p)) (fun b =>
      baseCmp m (decide (j.1 = .step) && b))) j.2)
theorem basic_spec (m) (l : Jobs) :
    (batch (basicClause m) l).out = zero m l ∧
    (batch (basicClause m) l).steps ≤ 16*weight l + 64*(zero m l).len := by
  rw [←volume_weight]
  apply batch_spec
  intro j
  have g := guard_spec (α:=A) m (gate m j.1)
  have f := instance_spec (inp (fun p => atom (.data p)) (fun b =>
      baseCmp m (decide (j.1 = .step) && b))) j.2
  simp only [basicClause,join,g.1,f.1,say,inst,len]
  exact ⟨trivial,by omega⟩

def lastFast (m : Nat) : Nat → F A
 | 0 => each (List.range m) (fun k => atom (.pub (.bit k true)))
 | d+1 => all d (P d true)
theorem lastFast_ok (m d : Nat) : lastFast m d = last m d := by
  cases d
  · rw [lastFast,last,Rank.addr,each,each]
    congr 1; apply List.map_congr_left; intro i e
    simp [size,List.mem_range.mp e]
  · rfl

def qualFast (m d : Nat) : Tag → F A
 | .any => top
 | .first => all d (track Prod.fst false)
 | .last => all d (track Prod.fst true)
 | .step => on d (lastFast m d) (track Carry.out false)
theorem qualFast_ok (m d t) : qualFast m d t = qual m d t := by
  cases t <;> simp [qualFast,qual,lastFast_ok]

def rankedClause (m d : Nat) (j : Job) : Run (F A) :=
  let v := instanceRun (inp (fun p => atom (up p)) (fun b =>
    same d (decide (j.1 = .step) && b))) j.2
  let g := tree (qualFast m d j.1)
  ⟨gated g.out v.out,v.steps+g.steps+96⟩
def testRank (m d : Nat) (l : Jobs) :=
  join conj (tree (gated top (uniqueV d))) (batch (rankedClause m d) l)

theorem testRank_ok (m d : Nat) (l : Jobs) :
    (testRank m d l).out = check m d l ∧
    (testRank m d l).steps ≤ 16*weight l + 64*(check m d l).len := by
  have u := batch_spec (part:=Prod.snd) (make:=rankedClause m d)
    (emit:=fun j => gated (qual m d j.1) (inside d j)) (by
      intro j
      have g := tree_cost (qual m d j.1)
      have f := instance_spec (inp (fun p => atom (up p)) (fun b =>
        same d (decide (j.1 = .step) && b))) j.2
      simp only [rankedClause,qualFast_ok,tree_ok,f.1,inside,inst,gated,mark,len]
      exact ⟨trivial,by omega⟩) l
  have t := tree_cost (gated top (uniqueV d))
  rw [volume_weight] at u
  simp only [testRank,join,tree_ok,u.1,check,len]
  have k := Nat.add_le_add_right (Nat.add_le_add t u.2) 16
  have g (a b c : Nat) : 16*a+(16*c+64*b)+16 ≤ 16*c+64*(1+a+b) := by omega
  exact ⟨trivial,Nat.le_trans k (g _ _ _)⟩

def finalClause (m d : Nat) (j : Task) : Run (F A) :=
  let q := tree (qualFast m d j.1)
  let r := tree (qualFast m d j.2.1)
  let f := instanceRun (abbreviated d) j.2.2
  ⟨impl (conj (mark .done) (conj ((mark .done).rename up)
      (conj q.out (r.out.rename up)))) (disj ((mark .spent).rename up) f.out),
    q.steps+r.steps+16*r.out.len+f.steps+160⟩
def issue (m d : Nat) (l : Tasks) : Run (F A) :=
  let g := tree (gated top (uniqueV d))
  let t := batch (finalClause m d) l
  ⟨conj g.out (conj (g.out.rename up) t.out),g.steps+16*g.out.len+t.steps+32⟩

theorem issue_ok (m d : Nat) (l : Tasks) :
    (issue m d l).out = issued m d l ∧
    (issue m d l).steps ≤ 16*Board.mass l+64*(issued m d l).len := by
  have u := batch_spec (part:=fun j : Task => j.2.2) (make:=finalClause m d)
    (emit:=fun j => impl (conj (mark .done) (conj ((mark .done).rename up)
      (conj (qual m d j.1) ((qual m d j.2.1).rename up))))
        (disj ((mark .spent).rename up) (sub (abbreviated d) j.2.2))) (by
      intro j
      have q := tree_cost (qual m d j.1)
      have r := tree_cost (qual m d j.2.1)
      have f := instance_spec (abbreviated d) j.2.2
      simp only [finalClause,qualFast_ok,tree_ok,f.1,mark,len,re_len]
      exact ⟨trivial,by omega⟩) l
  rw [volume_mass] at u
  have t := tree_cost (gated top (uniqueV d))
  simp only [issue,tree_ok,u.1,issued,len,re_len]
  exact ⟨trivial,by omega⟩
end IK.Print
