import IK.SelectorPrintBase
import IK.TransduceBoard

/-! The game rules over parameter symbols. Their dimensions vary with
the source word. Printing after renaming forgets the dependent types. -/
namespace IK.Emit.Sel
open F Resource Resource.Stack Resource.Stack.Code Dict Classical Select Tile
variable {X α β γ : Type} {e : X → Word} {c : γ → Word} {n i : X → Nat}
  {l : X → List β} {k : β → Word} {G : X → Game γ} {v : X → γ}

theorem each_rename (f : α → γ) (p : β → F α) (r : List β) :
    (Select.each r p).rename f = Select.each r (fun i => (p i).rename f) := by
  induction r with
  | nil => rfl
  | cons i r ih => simp only [Select.each,List.map_cons,meet,rename]; rw [show
      (meet (List.map p r)).rename f = _ from ih]; rfl

theorem some_rename (f : α → γ) (p : β → F α) (r : List β) :
    (Select.someF r p).rename f = Select.someF r (fun i => (p i).rename f) := by
  induction r with
  | nil => rfl
  | cons i r ih => simp only [Select.someF,List.map_cons,joinF,rename]; rw [show
      (joinF (List.map p r)).rename f = _ from ih]; rfl

theorem each_renamed {f : (x : X) → β → F (LetterVar γ (n x))} (h : L e k l)
    (p : Tree (extend e k) (ident (badge c)) (fun z => (f z.1 z.2).rename Select.emit)) :
    Tree e (ident (badge c)) (fun x => (Select.each (l x) (f x)).rename Select.emit) :=
  (Tree.each h (f:=fun x y => (f x y).rename Select.emit) p).congr
    (fun _ => (each_rename ..).symm)

theorem ask (h : N e n) (k : N e i) (s b : Bool) :
    Tree e (ident (badge c)) (fun x => (Tile.ask (n x) s (i x) b).rename Select.emit) :=
  (printLiteral h k s b).both
    (varData (s:=fun x => Tile.Flag.bit (i x) b) ((((W.cons k b).cons true).cons false).cons true))

theorem compare (h : N e n) (s : Bool) :
    Tree e (ident (badge c)) (fun x => (Tile.compare (n x) s).rename Select.emit) :=
  each_renamed (f:=fun x j => disj (Tile.ask (n x) s j false) (Tile.ask (n x) s j true))
    h.range ((ask h.weaken index s false).either (ask h.weaken index s true))

theorem commit (h : N e n) (s : Bool) {u : X → Bool}
    (b : W e (fun x => [u x])) (q : W e (fun x => c (v x))) :
    Tree e (ident (badge c))
      (fun x => ((pattern (G x) (n x)).commit s (u x) (v x)).rename Select.emit) := by
  have t := ((b.append q).cons true).cons true
  refine (((Tree.const (atom (.data .sample))).both (compare (c:=c) h s)).arr
    (varData (c:=badge c) (s:=fun x => Tile.Flag.val (u x) (v x)) t)).congr (fun _ => rfl)

theorem respond (h : N e n) (t : L e c (fun x => (G x).tiles)) (s b : Bool) :
    Tree e (ident (badge c))
      (fun x => ((pattern (G x) (n x)).respond s b).rename Select.emit) := by
  apply (Tree.someF t (f:=fun x y =>
    ((pattern (G x) (n x)).commit s b y).rename Select.emit) ?_).congr
  · intro x; exact (some_rename Select.emit ((pattern (G x) (n x)).commit s b) (G x).tiles).symm
  · exact commit (G:=fun z => G z.1) (v:=Prod.snd) (u:=fun _ => b) h.weaken s (W.const [b]) argument

theorem filled (h : N e n) (t : L e c (fun x => (G x).tiles)) (s : Bool) :
    Tree e (ident (badge c))
      (fun x => ((pattern (G x) (n x)).filled s).rename Select.emit) :=
  (respond h t s false).either (respond h t s true)

theorem beginAt (h : N e n) (t : L e c (fun x => (G x).tiles)) :
    Tree e (ident (badge c))
      (fun x => ((pattern (G x) (n x)).beginAt false).rename Select.emit) :=
  (((Tree.const (atom (.data .active))).arr ((Tree.const (atom (.data .spent))).either (filled h t false))).arr (.const (atom (.data .start)))).congr (fun _ => rfl)

theorem goal (h : N e n) (t : L e c (fun x => (G x).tiles)) (b : Bool) (r : List Bool) :
    Tree e (ident (badge c))
      (fun x => ((pattern (G x) (n x)).goal false b r).rename Select.emit) := by
  cases r with
  | nil => exact (((respond h t false b).both (.const (atom (.data .done)))).arr (.const (atom (.data .spent)))).congr (fun _ => rfl)
  | cons s r => exact ((respond h t false b).arr ((Tree.const (atom (.data .spent))).either (filled h t s))).congr (fun _ => rfl)

theorem step (h : N e n) (t : L e c (fun x => (G x).tiles)) (b : Bool) (r : List Bool) :
    Tree e (ident (badge c))
      (fun x => ((pattern (G x) (n x)).step false b r).rename Select.emit) :=
  ((Tree.const (atom (.data .active))).arr ((goal h t b r).arr ((Tree.const (atom (.data .spent))).either (filled h t false)))).congr (fun _ => rfl)

theorem two (h : N e n) (t : L e c (fun x => (G x).tiles)) (r : List Bool) :
    Tree e (ident (badge c)) (fun x => (Tile.two (pattern (G x) (n x)) false r).rename Select.emit) :=
  (step h t false r).both (step h t true r)

theorem excl (h : N e n) (t : L e c (fun x => (G x).tiles)) :
    Tree e (ident (badge c)) (fun x => (Tile.excl (pattern (G x) (n x)) false).rename Select.emit) := by
  apply each_renamed (f:=fun x a =>
      Select.each (G x).tiles ((pattern (G x) (n x)).forbid false false true a)) t
  apply each_renamed (f:=fun z => (pattern (G z.1) (n z.1)).forbid false false true z.2) t.weaken
  have u := commit (G:=fun z => G z.1.1) (v:=fun z => z.1.2) (u:=fun _ => false)
    (e:=extend (extend e c) c) (c:=c) h.weaken.weaken false (W.const [false]) argument.weaken
  have w := commit (G:=fun z => G z.1.1) (v:=fun z => z.2) (u:=fun _ => true)
    (e:=extend (extend e c) c) (c:=c) h.weaken.weaken false (W.const [true]) argument
  exact (((Tree.const (atom (.data .active))).both (u.both w)).arr (.const (atom (.data .spent)))).congr (fun _ => rfl)

theorem pairBan (h : N e n) {p : X → Tile.Letter γ × Tile.Letter γ}
    (r : W e (fun x => Mid.duo c (p x))) :
    Tree e (ident (badge c)) (fun x =>
      (Tile.pairBan (pattern (G x) (n x)) false true (p x).1 (p x).2).rename Select.emit) := by
  have a := commit (G:=G) (v:=fun x => (p x).1.2) (u:=fun x => (p x).1.1)
    (c:=c) h false r.fst.fst r.fst.snd
  have b := commit (G:=G) (v:=fun x => (p x).2.2) (u:=fun x => (p x).2.1)
    (c:=c) h true r.snd.fst r.snd.snd
  exact (((Tree.const (atom (.data .done))).both (a.both b)).arr (.const (atom (.data .spent)))).congr (fun _ => rfl)

end IK.Emit.Sel
