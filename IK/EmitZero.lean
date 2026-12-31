import IK.EmitCheck
import IK.SelectorPrintBase
namespace IK.Emit
open F Resource Resource.Stack Resource.Stack.Code Dict Classical Select Rank Tile
variable {X α β γ : Type} {e : X → Word} {m : X → Nat} {j : X → Job} {l : X → Jobs}

theorem reEach (u : List γ) (p : γ → F α) (g : α → β) :
    (each u p).rename g = each u (fun i => (p i).rename g) := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (F.conj ((p a).rename g)) ih

theorem reSub (a : F α) (p : α → F β) (g : β → γ) :
    (sub p a).rename g = sub (fun i => (p i).rename g) a := by
  induction a <;> simp only [sub,rename, *]

theorem seal_cost_emit (h : N e m) : Tree e label (fun x => sealZero (m x)) := by
  unfold sealZero Rank.all on Samples.allOf
  apply Tree.arr (Tree.const _)
  apply Tree.either (Tree.const _)
  apply Tree.each h.range
  exact (Tree.atom (bit index false)).either (Tree.atom (bit index true))

theorem compareZero (h : N e m) (b : Bool) :
    Tree e (ident label) (fun x => (baseCmp (m x) b).rename Select.emit) := by
  simp only [baseCmp,reEach,rename,Select.emit]
  apply Tree.each h.range
  exact ((printLiteral h.weaken index b false).both (W.da (bit index false))).either
    ((printLiteral h.weaken index b true).both (W.da (bit index true)))

theorem says (h : N e m) (u : W e (fun x => job (j x))) :
    Tree e (ident label) (fun x => (say (m x) (j x)).rename Select.emit) := by
  simp only [say,inst,reSub]
  apply (payload u).subst
  let f (x : X) (y : T) := (inp (fun p => atom (Sym.data p))
    (fun b => baseCmp (m x) (decide ((j x).1 = .step) && b)) y).rename Select.emit
  apply separate (f:=fun x y => stream (f x y) (ident label))
  · exact W.da (a:=Prod.snd) argument
  · intro b
    apply W.byTag (f:=fun x t => stream
      ((baseCmp (m x) (decide (t = .step) && b)).rename Select.emit) (ident label)) (head u)
    intro t; exact compareZero h _

theorem gate_cost (h : N e m) (t : Tag) :
    Tree e (ident label) (fun x => (Cond.emitC (m x) (gate (m x) t)).rename Select.emit) := by
  cases t with
  | any => exact Tree.const top
  | first => exact printConstBits h false false
  | last => exact printConstBits h false true
  | step => exact printInc h

theorem bottom (h : N e m) (p : L e job l) :
    Tree e (ident label) (fun x => (zero (m x) (l x)).rename Select.emit) := by
  simp only [zero,reEach,rename]
  apply Tree.each p
  have v : W (extend e job) (fun z => job z.2) := argument
  apply Tree.arr _ (says h.weaken (j:=Prod.snd) v)
  apply W.byTag (f:=fun z t => stream ((Cond.emitC (m z.1) (gate (m z.1) t)).rename Select.emit)
    (ident label)) (head (j:=Prod.snd) v)
  exact gate_cost h.weaken

theorem initial (h : N e m) (p : L e job l) :
    Tree e (ident label) (fun x => Rank.compile (m x) 0 (l x) Rank.start) :=
  (data (seal_cost_emit h)).both (printBody (h.add h) (a:=fun x => zero (m x) (l x))
    (s:=fun _ => Rank.start) (bottom h p) (W.const _))
end IK.Emit
