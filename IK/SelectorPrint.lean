import IK.SelectorPrintLists

/-! The depth-one square reduction as a polynomial bit-stack program.
The unnumbered template is available separately for direct expansion. -/
namespace IK.Emit
open F Resource Resource.Stack Resource.Stack.Code Dict Classical Select Tile
variable {X γ : Type} [DecidableEq γ] {e : X → Word} {c : γ → Word}
    {B : X → Tile.Square γ} {m : X → Nat}

theorem printTemplate (T : Mid.Tables e c B) (h : N e m) :
    Tree e (ident (badge c)) (fun x =>
      (Tile.template ((B x).game (m x)) (m x+m x)).rename Select.emit) := by
  let G := fun x => (B x).game (m x)
  have p := h.add h
  have t : L e c (fun x => (G x).tiles) := T.tiles
  have s := (printConstBits p false false).arr (Sel.beginAt p t)
  have a := (printInc p).arr (Sel.two p t [true])
  have b := (printConstBits p false true).arr (Sel.two p t [])
  have r := Sel.meet_renamed (Sel.bans (G:=G) T h)
  exact (s.both ((Sel.excl p t).both (a.both (b.both r)))).congr (fun _ => rfl)

theorem printReduce (T : Mid.Tables e c B) (h : N e m) :
    Tree e (ident (badge c)) (fun x => (B x).reduce (m x)) := by
  have g : W e (fun _ => badge c .start) := W.const _
  have t := printBody (a:=fun x => Tile.template ((B x).game (m x)) (m x+m x))
    (s:=fun _ => Tile.Flag.start) (c:=badge c) ((h.add h).add (h.add h))
    (printTemplate T h) g
  exact (t.arr (Tree.const (atom (.data .start)))).congr (fun _ => rfl)

theorem printSquare (T : Mid.Tables e c B) (h : N e m) :
    W e (fun x => Writer.print ((B x).reduce (m x))) :=
  (printReduce T h).output (ident_unique (badge_unique T.inj))

theorem printFirst (T : Mid.Tables e c B) (h : N e m) :
    W e (fun x => Input.bits (Rank.Board.emit (B x) (m x) 0)) :=
  printSquare T h

end IK.Emit
