import IK.EmitTree
namespace IK.Emit
open F Resource Resource.Stack Resource.Stack.Code Dict Classical Select Rank
variable {X α β γ : Type} {e : X → Word} {c : α → Word} {k : β → Word}
  {l : X → List β} {a : X → F α}

theorem Tree.names (p : Tree e c a) : L e c (fun x => Writer.names (a x)) := by
  apply (W.map p Dict.keep).congr
  intro x; simp [stream,scanned,keys,names_map]

def changeToken (f : Word → Word → Word) (s t : Word) :=
  if t.head? = some true then f s t.tail else token t

theorem change_poly {f} (h : BinaryPoly f) : BinaryPoly (changeToken f) := by
  apply Realizes.cases (a:=fun b s => if b = some true then f (left s) (right s).tail else token (right s))
    Realizes.identity.snd
  intro b; split
  · exact h.apply Realizes.identity.fst Realizes.identity.snd.tail
  · exact Realizes.identity.snd.pairOf (.const [])

theorem replace_tokens (v : F α) {f : Word → Word → Word} {s : Word} {g : α → F β}
    (h : ∀ y, f s (c y) = stream (g y) k) :
    (tokens (v.rename c)).flatMap (changeToken f s) = stream (sub g v) k := by
  induction v with
  | atom x =>
    simp only [rename,tokens,List.flatMap_cons,List.flatMap_nil,List.append_nil,sub]
    exact h _
  | bot => simp [rename,tokens,changeToken,sub]
  | _ =>
    simp only [rename,tokens,List.cons_append,List.flatMap_cons,List.flatMap_append,sub,
      stream_conj,stream_disj,stream_impl,stream_box,stream_dia, *]; rfl

theorem Tree.subst (p : Tree e c a) {f : X → α → F β}
    (q : Tree (extend e c) k (fun z => f z.1 z.2)) :
    Tree e k (fun x => sub (f x) (a x)) := by
  obtain ⟨r,h,u⟩ := q
  let g := fun s y => r (pair s y)
  have t : BinaryPoly g := (Realizes.identity.fst.pairOf Realizes.identity.snd).compose h
  apply (((W.input _).both p).map (collect_poly (change_poly t))).congr
  intro x; rw [stream,collect_ok]
  exact replace_tokens _ (fun y => u (x,y))

theorem Tree.rename (p : Tree e c a) {f : X → α → β}
    (q : W (extend e c) (fun z => k (f z.1 z.2))) :
    Tree e k (fun x => (a x).rename (f x)) := by
  apply (p.subst (f:=fun x y => F.atom (f x y)) (Tree.atom q)).congr
  intro x; generalize a x = v
  induction v <;> simp only [sub,F.rename , *]

theorem Tree.rename_vars (p : Tree e c a) :
    L e c (fun x => vars (a x)) := by
  apply W.congr p.names; intro x; dsimp only
  have v (t : F α) : Writer.names t = vars t := by induction t <;> simp [Writer.names,vars , *]
  rw [v]
end IK.Emit
