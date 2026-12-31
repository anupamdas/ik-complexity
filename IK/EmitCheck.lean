import IK.EmitJobs
namespace IK.Emit
open F Resource Resource.Stack Resource.Stack.Code Dict Classical Select Rank Tile
variable {X : Type} {e : X → Word} {d m : X → Nat} {j : X → Job} {r : X → Task}
  {l : X → Jobs} {s : X → Tasks}

theorem internal (a : N e d) (p : W e (fun x => job (j x))) :
    Tree e label (fun x => inside (d x) (j x)) := by
  let f (x : X) := inp (fun p => F.atom (up p)) (fun b => same (d x) (decide ((j x).1 = .step) && b))
  apply (payload p).subst (f:=f)
  apply separate (f:=fun x y => stream (f x y) label)
  · exact Tree.atom (W.up (f:=Prod.snd) argument)
  · intro b
    apply W.byTag (f:=fun x t => stream (same (d x) (decide (t = .step) && b)) label) (head p)
    intro t; exact small a a _

theorem general (a : N e d) (h : N e m) (p : L e job l) :
    Tree e label (fun x => check (m x) (d x) (l x)) := by
  unfold check gated
  apply Tree.both ((Tree.const _).arr ((Tree.const _).either (unique a)))
  apply Tree.each p
  have v : W (extend e job) (fun z => job z.2) := argument
  exact ((Tree.const _).both (testTag h.weaken a.weaken (head (j:=Prod.snd) v))).arr
    ((Tree.const _).either (internal (j:=Prod.snd) a.weaken v))

theorem inventory (a : N e d) (h : N e m) (p : L e job l) :
    L e label (fun x => stock (m x) (d x) (l x)) := by
  unfold stock
  apply L.append (stock_names h a)
  apply L.flatMap p
  apply L.map (payload (j:=Prod.snd) argument).rename_vars
  apply separate (f:=fun _ y => label (letter y))
  · exact argument
  · intro b; exact W.const _

theorem copies (a : N e d) (h : N e m) (p : L e job l) :
    Tree e (ident label) (fun x => syn (m x) (d x) (l x)) := by
  unfold syn
  apply Tree.each (inventory a h p)
  have f : W (extend e label) (fun z => label z.2) := argument
  have u := W.da (a:=Prod.snd) f
  have v := W.da (a:=fun z : X × A => Rank.up z.2) (W.up (f:=Prod.snd) f)
  exact (u.arr v.box).both (v.dia.arr u)

theorem one_task (t : W e (fun x => task (r x))) :
    W e (fun x => tag (r x).1) ∧ W e (fun x => tag (r x).2.1) ∧
    Tree e coord (fun x => (r x).2.2) := by
  unfold task at t
  exact ⟨t.fst,t.snd.fst,t.snd.snd⟩

theorem book_cost (a : N e d) (h : N e m) (t : L e task s) :
    L e label (fun x => book (m x) (d x) (s x)) := by
  unfold book
  apply L.append (stock_names h (a.add (N.const 2)))
  apply L.flatMap t
  apply L.map (one_task (e:=extend e task) (r:=Prod.snd) argument).2.2.rename_vars
  apply separate2 (f:=fun _ y => label (Rank.key y))
  · exact argument
  · intro a b; exact W.const _

theorem relay_cost (a : N e d) (h : N e m) (t : L e task s) :
    Tree e (ident label) (fun x => each (book (m x) (d x) (s x)) relay) := by
  apply Tree.each (book_cost a h t)
  have f : W (extend e label) (fun z => label z.2) := argument
  have u := W.da (a:=Prod.snd) f
  have v := W.da (a:=fun z : X × A => Rank.up (Rank.up z.2))
    ((W.up (f:=Prod.snd) f).up)
  exact (u.arr v.box).both (v.dia.arr u)

theorem abbreviate (a : N e d) (t : W e (fun x => task (r x))) :
    Tree e label (fun x => sub (abbreviated (d x)) (r x).2.2) := by
  apply (one_task t).2.2.subst
  apply separate2 (f:=fun x y => stream (abbreviated (d x) y) label)
  · have u : W (extend e label) (fun z => label z.2) := argument
    exact Tree.atom (f:=fun z : X × A => Rank.up (Rank.up z.2))
      (W.up (W.up (f:=Prod.snd) u))
  · rintro (_|_) b
    · exact small a a b
    · exact lifted (small a (a.add (N.const 1)) b)

theorem issue_cost (a : N e d) (h : N e m) (t : L e task s) :
    Tree e label (fun x => issued (m x) (d x) (s x)) := by
  have q : Tree e label (fun x => gated top (uniqueV (d x))) :=
    (Tree.const _).arr ((Tree.const _).either (unique a))
  unfold issued
  apply Tree.both q
  apply Tree.both (lifted q)
  apply Tree.each t
  have v : W (extend e task) (fun z => task z.2) := argument
  obtain ⟨i,j,_⟩ := one_task (r:=Prod.snd) v
  have g := testTag h.weaken a.weaken i
  have p := lifted (testTag h.weaken a.weaken j)
  exact ((Tree.const _).both ((Tree.const _).both (g.both p))).arr
    ((Tree.const _).either (abbreviate (r:=Prod.snd) a.weaken v))

end IK.Emit
