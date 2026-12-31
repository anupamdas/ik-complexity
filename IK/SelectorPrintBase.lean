import IK.EmitCases

/-! Uniform printing of single selectors and their numerical guards.
Public signatures (all in IK.Emit), for {e : X → Word} {c : α → Word}
{n i : X → Nat} {s : X → α} {a : (x : X) → F (Select.Sym α (n x))}

printBody (h : N e n) (p : Tree e (ident c) (fun x => (a x).rename Select.emit))
  (b : W e (fun x => c (s x))) : Tree e (ident c) (fun x => Select.body (s x) (a x))
printLiteral (h : N e n) (k : N e i) (s v : Bool) :
  Tree e (ident c) (fun x => (Tile.literal (n x) s (i x) v).rename Select.emit)
printInc (h : N e n) :
  Tree e (ident c) (fun x => (Tile.Cond.emitC (n x) (Tile.Cond.inc (n x))).rename Select.emit)
printConstBits (h : N e n) (s v : Bool) :
  Tree e (ident c) (fun x =>
    (Tile.Cond.emitC (n x) (Tile.Cond.constBits s v (n x))).rename Select.emit)
-/

namespace IK.Emit
open F Resource Resource.Stack Resource.Stack.Code Dict Classical Select Tile
variable {X α γ : Type} {e : X → Word} {c : α → Word} {n i : X → Nat} {s : X → α}
  {a : (x : X) → F (Sym α (n x))}

def badge (c : γ → Word) : Tile.Flag γ → Word
 | .start => [false,false,false]
 | .active => [false,false,true]
 | .spent => [false,true,false]
 | .done => [false,true,true]
 | .sample => [true,false,false]
 | .bit i b => true::false::true::b::ones i
 | .val u v => true::true::u::c v

theorem badge_unique {c : γ → Word} (h : ∀ a b, c a = c b → a = b) (a b) :
    badge c a = badge c b → a = b := by
  cases a <;> cases b <;> simp [badge]
  · exact fun a b => ⟨b,a⟩
  · exact fun _ e => ⟨by assumption,h _ _ e⟩

theorem varData (p : W e (fun x => c (s x))) :
    Tree e (ident c) (fun x => atom (.data (s x))) :=
  Tree.atom ((p.cons false).cons false)

theorem varBit (h : N e n) (b : Bool) :
    Tree e (ident c) (fun x => atom (.bit (n x) b)) :=
  Tree.atom (((W.cons h b).cons true).cons false)

theorem varLevel (h : N e n) :
    Tree e (ident c) (fun x => atom (.level (n x))) :=
  Tree.atom ((W.cons h false).cons true)

theorem varCost (h : N e n) :
    Tree e (ident c) (fun x => atom (.cost (n x))) :=
  Tree.atom ((W.cons h true).cons true)

theorem printJump (h : N e n) (b : Bool) :
    Tree e (ident c) (fun x => Select.jump (n x) b) :=
  let t := h.add (.const 1)
  (varLevel h).arr ((((varLevel t).both (varBit h b)).arr (varCost t)).arr (varCost h))

theorem printBranching (h : N e n) :
    Tree e (ident c) (fun x => Select.branching (n x)) :=
  (printJump h false).both ((printJump h true).both
    (((varBit h false).both (varBit h true)).arr (.const bot)))

def bare : Var α → List α
 | .data a => [a]
 | _ => []

theorem dataNames {n : Nat} (v : F (Sym α n)) :
    (Writer.names (v.rename Select.emit)).flatMap bare = dataList v := by
  induction v with
  | atom a => cases a <;> rfl
  | _ => simp [Writer.names,rename,dataList, *]

theorem dataList_print (p : Tree e (ident c) (fun x => (a x).rename Select.emit)) :
    L e c (fun x => dataList (a x)) := by
  rw [show (fun x => dataList (a x)) = (fun x => (Writer.names ((a x).rename Select.emit)).flatMap bare) from funext (fun x => (dataNames _).symm)]
  apply p.names.flatMap (f:=fun _ => bare)
  have u : W (extend e (ident c)) (fun z => ident c z.2) := argument
  have b := (u.map (Realizes.identity.take (.const [true,true]))).equals (.const [false,false])
  apply (b.branch (u.tail.tail.both (.const [])) (.const [])).congr
  rintro ⟨x,v⟩
  cases v <;> rfl

theorem printBody (h : N e n) (p : Tree e (ident c) (fun x => (a x).rename Select.emit))
    (b : W e (fun x => c (s x))) :
    Tree e (ident c) (fun x => Select.body (s x) (a x)) := by
  have z : Tree (extend e c) (ident c) (fun y => atom (.data y.2)) := varData argument
  have t := Tree.each (f:=fun _ => Select.copy) (dataList_print p)
    ((z.arr z.box).both (z.dia.arr z))
  have g : Tree e (ident c) (fun x => Select.child (a x)) :=
    (Tree.const _).both ((Tree.each (f:=fun _ => Select.branching) h.range
      (printBranching index)).both ((varLevel h).arr ((varCost h).either p)))
  exact t.both (((Tree.const _).arr (varData b)).both (((varData b).arr (varCost h).box).both g.box))

theorem printLiteral (h : N e n) (k : N e i) (s v : Bool) :
    Tree e (ident c) (fun x => (Tile.literal (n x) s (i x) v).rename Select.emit) := by
  let j := fun x => if s then n x + i x else i x
  have t : N e j := by cases s; exact k; exact h.add k
  apply (Tree.branch (k.lt h) (varBit t v) (.const (if v then bot else top))).congr
  intro x; unfold literal; split
  · cases s <;> rfl
  · cases v <;> rfl

theorem allGuards (m i : Nat) (f : Nat → Cond) :
    ((Cond.emitC (α:=α) m (Cond.all f i)).rename Select.emit) =
    Select.each (List.range i).reverse (fun j => (Cond.emitC m (f j)).rename Select.emit) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [Cond.all,Cond.emitC,rename,ih,List.range_succ,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
    rfl

theorem printAll {f : X → Nat → Cond} (k : N e i)
    (u : Tree (extend e ones) (ident c) (fun z =>
      (Cond.emitC (n z.1) (f z.1 z.2)).rename Select.emit)) :
    Tree e (ident c) (fun x => (Cond.emitC (n x) (Cond.all (f x) (i x))).rename Select.emit) :=
  (Tree.each k.reverse (f:=fun x j => (Cond.emitC (n x) (f x j)).rename Select.emit) u).congr
    (fun _ => (allGuards ..).symm)

theorem printConstBits (h : N e n) (s v : Bool) :
    Tree e (ident c) (fun x =>
      (Cond.emitC (n x) (Cond.constBits s v (n x))).rename Select.emit) :=
  printAll (f:=fun _ j => .bit s j v) h (printLiteral h.weaken index s v)

theorem printPair (h : N e n) (k : N e i) (s v : Bool) :
    Tree e (ident c) (fun x =>
      (Cond.emitC (n x) (Cond.pair (i x) s v)).rename Select.emit) :=
  (printLiteral h k false s).both (printLiteral h k true v)

theorem printChange (h : N e n) (k : N e i) :
    Tree e (ident c) (fun x =>
      (Cond.emitC (n x) (Cond.change (i x))).rename Select.emit) :=
  (printPair h k true false).either (printPair h k false true)

theorem printStop (h : N e n) (k : N e i) :
    Tree e (ident c) (fun x =>
      (Cond.emitC (n x) (Cond.stop (i x))).rename Select.emit) :=
  (printLiteral h k false false).either (printLiteral h k true true)

theorem printNext (h : N e n) (k : N e i) :
    Tree e (ident c) (fun x =>
      (Cond.emitC (n x) (Cond.next (i x))).rename Select.emit) :=
  let j := k.add (.const 1)
  ((printPair h k true false).both (printChange h j)).either
    ((printStop h k).both ((printPair h j false false).either (printPair h j true true)))

theorem printInc (h : N e n) :
    Tree e (ident c) (fun x => (Cond.emitC (n x) (Cond.inc (n x))).rename Select.emit) :=
  let k := h.sub (.const 1)
  (printChange h (.const 0)).both
    ((printAll (f:=fun _ => Cond.next) k (printNext h.weaken index)).both (printStop h k))

end IK.Emit
