import IK.EmitInner
namespace IK.Emit
open F Resource Resource.Stack Resource.Stack.Code Dict Classical Select Rank Tile
variable {X : Type} {e : X → Word} {d m i : X → Nat} {j : X → Job} {r : X → Task}

theorem separate {f : X → T → Word}
    (l : W (extend e label) (fun z => f z.1 (.inl z.2)))
    (p : ∀ b, W e (fun x => f x (.inr b))) :
    W (extend e col) (fun z => f z.1 z.2) := by
  have t := W.sum (e:=e) (k:=fun b => [b]) (f:=f) l
    (W.byBit (v:=Prod.snd) (f:=fun z b => f z.1 (.inr b)) argument (fun b => (p b).weaken))
  have a : col = sumCode label (fun b => [b]) := by funext a; cases a <;> rfl
  rw [a]; exact t

theorem separate2 {f : X → Rank.D → Word}
    (l : W (extend e label) (fun z => f z.1 (.inl z.2)))
    (p : ∀ a b, W e (fun x => f x (.inr (a,b)))) :
    W (extend e coord) (fun z => f z.1 z.2) := by
  let k := fun z : Bool × Bool => [z.1,z.2]
  have h : W (extend e k) (fun z => f z.1 (.inr z.2)) :=
    W.finite (v:=Prod.snd) (c:=k) (f:=fun z b => f z.1 (.inr b)) argument
      [(false,false),(false,true),(true,false),(true,true)]
      (by rintro ⟨_|_,_|_⟩ <;> simp) (by rintro ⟨a,b⟩ ⟨c,d⟩; simp [k])
      (fun z => (p z.1 z.2).weaken)
  have a : coord = sumCode label k := by funext a; cases a <;> rfl
  rw [a]; exact W.sum l h

theorem head (a : W e (fun x => job (j x))) :
    W e (fun x => tag (j x).1) := W.fst (g:=fun x => stream (j x).2 col) a
theorem payload (a : W e (fun x => job (j x))) :
    Tree e col (fun x => (j x).2) := W.snd (f:=fun x => tag (j x).1) a

theorem old (a : W e (fun x => job (j x))) : W e (fun x => job (older (j x))) := by
  apply W.both (head a)
  apply (payload a).rename (f:=fun _ => Sum.map up id)
  apply separate (f:=fun _ z => col (Sum.map up id z))
  · exact ((W.up (f:=Prod.snd) argument).cons false)
  · intro b; exact W.const _

theorem twins (a : N e d) : L e job (fun x => twin (d x)) :=
  (inner_cost a).append ((inner_cost a).map (f:=fun _ => older) (old (j:=Prod.snd) argument))

theorem small (a : N e d) (k : N e i) (b : Bool) :
    Tree e label (fun x => Rank.short (d x) (i x) b) := by
  unfold Rank.short Samples.matchBits Samples.onLive Samples.allOf
  exact ((initI a).both (Tree.const _)).arr ((initZ a).either
    (((initP k false).both (Tree.const _)).either ((initP k true).both (Tree.const _))))

theorem unique (a : N e d) : Tree e label (fun x => uniqueV (d x)) := by
  unfold uniqueV Rank.all on Samples.allOf
  apply Tree.arr ((initI a).both (Tree.const _))
  apply Tree.either (initZ a)
  apply Tree.fixed; intro u; apply Tree.fixed; intro v
  by_cases g : u = v
  · simp only [g,if_true]; exact Tree.const _
  · simp only [if_neg g]; exact (Tree.const _).arr (initZ a)

theorem final_bits (h : N e m) :
    Tree e label (fun x => Rank.last (m x) 0) := by
  let f := fun (i : Nat) => F.atom (A.pub (.bit i true))
  have p : Tree e label (fun x => each (List.range (m x)) f) :=
    Tree.each h.range (Tree.atom (bit index true))
  apply p.congr
  intro x; rw [Rank.last,Rank.addr,each,each]
  apply congrArg meet; apply List.map_congr_left
  intro i t; simp [f,size,Nat.testBit_two_pow_sub_one,List.mem_range.mp t]

theorem ending (h : N e m) (a : N e d) :
    Tree e label (fun x => Rank.last (m x) (d x)) := by
  have y := a.sub (N.const 1)
  have p : Tree e label (fun x => Rank.all (d x-1) (P (d x-1) true)) :=
    ((initI y).both (Tree.const _)).arr ((initZ y).either (initP y true))
  apply (Tree.branch (a.eq (N.const 0)) (final_bits h) p).congr
  intro x; cases d x <;> rfl

theorem test (h : N e m) (a : N e d) (t : Tag) :
    Tree e label (fun x => qual (m x) (d x) t) := by
  cases t with
  | any => exact Tree.const _
  | first | last => exact ((initI a).both (Tree.const _)).arr ((initZ a).either (Tree.const _))
  | step => exact ((initI a).both (ending h a)).arr ((initZ a).either (Tree.const _))

theorem testTag {t : X → Tag} (h : N e m) (a : N e d) (g : W e (fun x => tag (t x))) :
    Tree e label (fun x => qual (m x) (d x) (t x)) :=
  W.byTag (f:=fun x v => stream (qual (m x) (d x) v) label) g (test h a)
end IK.Emit
