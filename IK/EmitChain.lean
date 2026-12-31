import IK.EmitZero
/-! Serialize the recursive rank construction in two linear scans of
the height parameter. Each layer has exactly one recursive child. -/
namespace IK.Emit
open F Resource Resource.Stack Resource.Stack.Code Dict Classical Select Rank Tile
variable {X : Type} {e : X → Word} {m d : X → Nat} {l : X → Jobs}

def showLayer (a : F (Var A)) := stream a (ident label)
def glue := token [false,false,true,false]
def fixedPart := glue ++ (showLayer (impl (box (da start)) (da start)) ++
    (glue ++ (showLayer (impl (da start) (box (da (.mark .spent)))) ++
      (token [false,true,false,true] ++ glue))))
def front (m i) (l : Jobs) := glue ++ (showLayer (syn m (i+1) l) ++ fixedPart)
def back (m i) (l : Jobs) := showLayer ((check m i l).rename Var.data)
def core (m i) := showLayer (Rank.compile m i (inner i) start)

theorem pieces (m i l) :
    showLayer (Rank.compile m (i+1) l start) = front m i l ++ core m i ++ back m i l := by
  simp only [showLayer,Rank.compile.eq_2,front,back,core,fixedPart,glue,
    stream_conj,stream_box,stream_impl,List.append_assoc]

theorem split_core (m d) :
    core m d = (List.range d).reverse.flatMap (fun i => front m i (inner (i+1))) ++
      core m 0 ++ (List.range d).flatMap (fun i => back m i (inner (i+1))) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [core,pieces,ih]
    simp only [List.range_succ,List.reverse_append,show [d].reverse = [d] from rfl,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

theorem pre (h : N e m) (a : N e d) (p : L e job l) :
    W e (fun x => front (m x) (d x) (l x)) :=
  (W.const glue).append (W.append (copies (a.add (N.const 1)) h p) (W.const fixedPart))
theorem post (h : N e m) (a : N e d) (p : L e job l) :
    W e (fun x => back (m x) (d x) (l x)) := data (general a h p)

theorem core_cost (h : N e m) (a : N e d) : W e (fun x => core (m x) (d x)) := by
  have p := a.reverse.flat (f:=fun x i => front (m x) i (inner (i+1)))
    (pre h.weaken index (inner_cost (index.add (N.const 1))))
  have q := a.range.flat (f:=fun x i => back (m x) i (inner (i+1)))
    (post h.weaken index (inner_cost (index.add (N.const 1))))
  have v : W e (fun x => core (m x) 0) := initial h (L.const (inner 0))
  exact ((p.append v).append q).congr (fun _ => (split_core ..).symm)

theorem compiled (h : N e m) (a : N e d) (p : L e job l) :
    Tree e (ident label) (fun x => Rank.compile (m x) (d x) (l x) start) := by
  have r := a.sub (N.const 1)
  have f := ((pre h r p).append (core_cost h r)).append (post h r p)
  apply (B.branch (a.eq (N.const 0)) (initial h p) f).congr
  intro x; dsimp only
  cases d x with
  | zero => rfl
  | succ i => exact (pieces (m x) i (l x)).symm

theorem paired_cost {s : X → Tasks} (h : N e m) (a : N e d) (p : L e task s) :
    Tree e (ident label) (fun x => paired (m x) (d x) (s x) start) :=
  (relay_cost a h p).both ((Tree.const _).both ((Tree.const _).both
    (((compiled h a (twins a)).both (data ((Tree.const _).both (issue_cost a h p)))).box)))

theorem sentence {γ : Type} [DecidableEq γ] {G : X → Square γ}
    (h : N e m) (a : N e d) (p : L e task (fun x => Board.jobs (G x) (d x))) :
    W e (fun x => Writer.print (Board.sentence (G x) (m x) (d x))) :=
  ((paired_cost h a p).arr (Tree.const _)).output (ident_unique label_unique)
end IK.Emit
