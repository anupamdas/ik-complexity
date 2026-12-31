import IK.TransduceIndex
/-! Printing the play templates over the square. The unary addresses in
the value atoms are computed by looking up the original tile, inside the
current iterator, before encoding tag and payload. -/
namespace IK.Emit.Mid
open Resource Resource.Stack Resource.Stack.Code Tile Rank Rank.Board F Select
variable {X γ : Type} [DecidableEq γ] {e : X → Word} {c : γ → Word}
  {s : X → Square γ} {d : X → Nat} {u : X → Bool} {y : X → γ}

theorem emitSlot (a : N e d) :
    Tree e coord (fun x => atom (.inl (.pub (.slot (d x + 1))))) := by
  apply Tree.atom
  exact (((W.cons (a.add (N.const 1)) false).cons false).cons false).cons false

theorem emitDead (a : N e d) :
    Tree e coord (fun x => atom (.inl (.pub (.dead (d x + 1))))) := by
  apply Tree.atom
  exact (((W.cons (a.add (N.const 1)) true).cons false).cons false).cons false

theorem emitValue (t : Tables e c s) (h : W e (fun x => [u x]))
    (k : W e (fun x => c (y x))) :
    Tree e coord (fun x => atom (.inl (val (s x) (u x) (y x)))) := by
  apply Tree.atom
  have v := h.append (index t.inj t.tiles (x:=y) k)
  exact (((((v.cons true).cons true).cons false).cons true).cons true).cons false

theorem commit (t : Tables e c s) (a : N e d) (i : Place)
    (h : W e (fun x => [u x])) (k : W e (fun x => c (y x))) :
    Tree e coord (fun x => (printed (s x) (d x)).commit i (u x) (y x)) := by
  let code : F D := conj (atom (.inr (false,i.1))) (atom (.inr (true,i.2)))
  exact ((emitSlot a).both (Tree.const code)).arr
    ((emitDead a).either (emitValue t (u:=u) (y:=y) h k))

theorem respond (t : Tables e c s) (a : N e d) (i : Place) (v : Bool) :
    Tree e coord (fun x => (printed (s x) (d x)).respond i v) :=
  Tree.someF (f:=fun x => (printed (s x) (d x)).commit i v) t.tiles
    (commit t.weaken a.weaken i (u:=fun _ => v) (y:=Prod.snd) (W.const [v]) argument)

theorem filled (t : Tables e c s) (a : N e d) (i : Place) :
    Tree e coord (fun x => (printed (s x) (d x)).filled i) :=
  (respond t a i false).either (respond t a i true)

def marked (p : Flag Bool) : F D := atom (.inl (.mark p))

theorem beginAt (t : Tables e c s) (a : N e d) (i : Place) :
    Tree e coord (fun x => (printed (s x) (d x)).beginAt i) :=
  ((Tree.const (marked .active)).arr
    ((Tree.const (marked .spent)).either (filled t a i))).arr (Tree.const (marked .start))

theorem goal (t : Tables e c s) (a : N e d) (i : Place) (v : Bool) (l : List Place) :
    Tree e coord (fun x => (printed (s x) (d x)).goal i v l) := by
  cases l with
  | nil =>
    exact ((respond t a i v).both (Tree.const (marked .done))).arr
      (Tree.const (marked .spent))
  | cons j _ =>
    exact (respond t a i v).arr
      ((Tree.const (marked .spent)).either (filled t a j))

theorem step (t : Tables e c s) (a : N e d) (i : Place) (v : Bool) (l : List Place) :
    Tree e coord (fun x => (printed (s x) (d x)).step i v l) :=
  (Tree.const (marked .active)).arr ((goal t a i v l).arr
    ((Tree.const (marked .spent)).either (filled t a i)))

theorem emitTwo (t : Tables e c s) (a : N e d) (i : Place) (l : List Place) :
    Tree e coord (fun x => two (printed (s x) (d x)) i l) :=
  (step t a i false l).both (step t a i true l)

theorem emitExcl (t : Tables e c s) (a : N e d) (i : Place) :
    Tree e coord (fun x => excl (printed (s x) (d x)) i) := by
  refine Tree.each (f:=fun x y => each (s x).tiles
    ((printed (s x) (d x)).forbid i false true y)) t.tiles ?_
  refine Tree.each (f:=fun z => (printed (s z.1) (d z.1)).forbid i false true z.2)
    t.tiles.weaken ?_
  have h : W (extend (extend e c) c) (fun z => c z.1.2) := argument.weaken
  have k : W (extend (extend e c) c) (fun z => c z.2) := argument
  have r := commit (X:=(X × γ) × γ) t.weaken.weaken a.weaken.weaken i
    (u:=fun _ => false) (y:=fun z => z.1.2) (W.const _) h
  have q := commit (X:=(X × γ) × γ) t.weaken.weaken a.weaken.weaken i
    (u:=fun _ => true) (y:=Prod.snd) (W.const _) k
  exact ((Tree.const (marked .active)).both (r.both q)).arr (Tree.const (marked .spent))

theorem ban (t : Tables e c s) (a : N e d) (i j : Place)
    {p q : X → Tile.Letter γ} (r : W e (fun x => letter c (p x)))
    (v : W e (fun x => letter c (q x))) :
    Tree e coord (fun x => pairBan (printed (s x) (d x)) i j (p x) (q x)) := by
  have h := commit t a i (u:=fun x => (p x).1) (y:=fun x => (p x).2) r.fst r.snd
  have k := commit t a j (u:=fun x => (q x).1) (y:=fun x => (q x).2) v.fst v.snd
  exact ((Tree.const (marked .done)).both (h.both k)).arr (Tree.const (marked .spent))

end IK.Emit.Mid
