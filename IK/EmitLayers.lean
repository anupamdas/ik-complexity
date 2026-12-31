import IK.EmitCases
namespace IK.Emit
open F Resource Resource.Stack Resource.Stack.Code Dict Classical Select Rank Tile
variable {X α β : Type} {e : X → Word} {n i d m : X → Nat} {c : α → Word}
 {l : X → List α} {v : X → α}

theorem L.fix (p : List β) {f : X → β → α} (g : ∀ b, W e (fun x => c (f x b))) :
    L e c (fun x => p.map (f x)) := by
  induction p with
  | nil => exact L.const []
  | cons b p ih =>
    exact (L.single (f:=fun x => f x b) (g b)).append ih

theorem L.one (a : W e (fun x => c (v x))) (b : L e c l) :
    L e c (fun x => v x :: l x) := (L.single (f:=v) a).append b

theorem Tree.fixed (p : List β) {f : X → β → F α} (g : ∀ b, Tree e c (fun x => f x b)) :
    Tree e c (fun x => Select.each p (f x)) := by
  induction p with
  | nil => exact Tree.const top
  | cons b p ih => exact (g b).both ih

def fields (i : Nat) : List A :=
  [.pub (.slot (i+1)),.pub (.dead (i+1)),.pub (.pay i false),.pub (.pay i true)]

theorem unroll (m d : Nat) :
    names m d = (List.range d).reverse.flatMap fields ++ names m 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [names.eq_2,List.range_succ,List.reverse_append,List.flatMap_append,List.append_assoc,← ih]; rfl

theorem stock_names (a : N e m) (b : N e d) :
    L e label (fun x => names (m x) (d x)) := by
  have t : L (extend e ones) label (fun z => fields z.2) := by
    unfold fields
    apply L.one (slot (index.add (N.const 1)))
    apply L.one (dead (index.add (N.const 1)))
    apply L.one (pay index false)
    exact L.single (pay index true)
  have f (v : Bool) : L e label (fun x => (List.range (m x)).map (fun i => A.pub (.bit i v))) :=
    a.range.map (bit index v)
  simp only [unroll (m:=m _) (d:=d _)]
  exact (b.reverse.flatMap (f:=fun _ => fields) t).append
    (((L.const [A.pub (.slot 0),A.pub (.dead 0)]).append (f false)).append (f true))

theorem lifted {a : X → F A} (p : Tree e label a) :
    Tree e label (fun x => (a x).rename up) :=
  p.rename (f:=fun _ => up) (W.up (f:=Prod.snd) argument)

theorem data {a : X → F A} (p : Tree e label a) :
    Tree e (ident label) (fun x => (a x).rename Var.data) :=
  p.rename (f:=fun _ => Var.data) ((argument.cons false).cons false)

theorem entering {a : X → F A} (p : Tree e label a) :
    Tree e col (fun x => (a x).rename Sum.inl) :=
  p.rename (f:=fun _ => Sum.inl) (argument.cons false)

theorem W.da {a : X → A} (p : W e (fun x => label (a x))) :
    Tree e (ident label) (fun x => Rank.da (a x)) :=
  Tree.atom ((p.cons false).cons false)
end IK.Emit
