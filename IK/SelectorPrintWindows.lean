import IK.SelectorPrintBase

/-! Address constraints for adjacent columns and rows, including the truncated
tests at the end of each address window. -/
namespace IK.Emit.Sel
open F Resource Resource.Stack Resource.Stack.Code Dict Classical Select Tile
variable {X α : Type} {e : X → Word} {c : α → Word} {m i o n : X → Nat}
  {a b : X → Cond}

def Window (e : X → Word) (c : α → Word) (m o : X → Nat) (a : X → Cond) :=
  Tree e (ident c) (fun x =>
    (Cond.emitC (m x + m x) (Cond.window (m x) (o x) (a x))).rename Select.emit)

theorem Window.both (p : Window e c m o a) (q : Window e c m o b) :
    Window e c m o (fun x => .both (a x) (b x)) := Tree.both p q

theorem Window.either (p : Window e c m o a) (q : Window e c m o b) :
    Window e c m o (fun x => .either (a x) (b x)) := Tree.either p q

theorem Window.lit (h : N e m) (g : N e o) (k : N e i) (s v : Bool) :
    Window e c m o (fun x => .bit s (i x) v) := by
  apply (Tree.branch (k.lt h) (printLiteral (h.add h) (k.add g) s v)
    (Tree.const (if v then bot else top))).congr
  intro x; rw [Cond.window]
  split
  · rfl
  · cases v <;> rfl

theorem Window.pair (h : N e m) (g : N e o) (k : N e i) (s v : Bool) :
    Window e c m o (fun x => Cond.pair (i x) s v) :=
  (lit h g k false s).both (lit h g k true v)

theorem Window.change (h : N e m) (g : N e o) (k : N e i) :
    Window e c m o (fun x => Cond.change (i x)) :=
  (pair h g k true false).either (pair h g k false true)

theorem Window.equal (h : N e m) (g : N e o) (k : N e i) :
    Window e c m o (fun x => Cond.equal (i x)) :=
  (pair h g k false false).either (pair h g k true true)

theorem Window.stop (h : N e m) (g : N e o) (k : N e i) :
    Window e c m o (fun x => Cond.stop (i x)) :=
  (lit h g k false false).either (lit h g k true true)

theorem Window.next (h : N e m) (g : N e o) (k : N e i) :
    Window e c m o (fun x => Cond.next (i x)) :=
  let j := k.add (.const 1)
  ((pair h g k true false).both (change h g j)).either ((stop h g k).both (equal h g j))

theorem windowAll (m o i) (f : Nat → Cond) :
    Cond.window m o (Cond.all f i) = Cond.all (fun k => Cond.window m o (f k)) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Cond.all,Cond.window,ih]; rfl

theorem Window.all {f : Nat → Cond} (k : N e i)
    (p : Window (extend e ones) c (fun z => m z.1) (fun z => o z.1) (fun z => f z.2)) :
    Window e c m o (fun x => Cond.all f (i x)) := by
  unfold Window
  simp only [windowAll]
  exact printAll (f:=fun x j => Cond.window (m x) (o x) (f j)) k p

theorem Window.inc (h : N e m) (g : N e o) :
    Window e c m o (fun x => Cond.inc (m x)) :=
  let k := h.sub (.const 1)
  (change h g (.const 0)).both
    ((all (f:=Cond.next) k (next h.weaken g.weaken index)).both (stop h g k))

theorem Window.same (h : N e m) (g : N e o) :
    Window e c m o (fun x => Cond.same (m x)) :=
  all (f:=Cond.equal) h (equal h.weaken g.weaken index)

theorem horizontal (h : N e m) :
    Tree e (ident c) (fun x =>
      (Cond.emitC (m x + m x) (Cond.horizontal (m x))).rename Select.emit) :=
  Tree.both (Window.inc h (N.const 0)) (Window.same h h)

theorem vertical (h : N e m) :
    Tree e (ident c) (fun x =>
      (Cond.emitC (m x + m x) (Cond.vertical (m x))).rename Select.emit) :=
  Tree.both (Window.same h (N.const 0)) (Window.inc h h)

end IK.Emit.Sel
