import IK.OneTape
/-! Compiling the depth-two translation preserving each individual
budget. The outer sweep ignores proper modal descendants. The full
sweep supplies their defining equations separately. -/
namespace IK.Resource.Transduce
open F Input Stack Stack.Code Stack.Code.Dict Round
def piece (z : Word) :=
  let w := right z
  let t := tag w
  if left z = [] then
    if t = [false,false,false] then var w else
    if t = [true,false,true] then boxTag ++ var w else
    if t = [true,true,false] then diaTag ++ var w else tok t
  else []

theorem piece_cost : Poly piece := by
  have t := Realizes.identity.snd.compose (d:=0) tag_poly
  have v := Realizes.identity.snd.compose (d:=0) var_poly
  exact Realizes.identity.fst.ifNil (ifEq t (.const _) v
    (ifEq t (.const _) ((Realizes.const boxTag).append v)
      (ifEq t (.const _) ((Realizes.const diaTag).append v) (t.compose tok_poly)))) (.const [])

theorem skip_inside (a : Formula) (d) :
    (trace (d+1) a).flatMap (fun p => piece (record p)) = [] := by
  induction a generalizing d <;>
    simp only [trace,List.flatMap_append,List.flatMap_cons, *] <;> simp [piece,record,ones,List.replicate_succ]

def surface := sweep piece
theorem surface_cost : Poly surface := sweep_poly piece_cost

theorem surface_ok (a : Formula) : surface (bits a) = stream (star a) bits := by
  rw [surface,sweep_eq]
  induction a with
  | atom x | bot => simp [trace,piece,record,bits,tag,star,ones,btm] <;> rfl
  | conj a b i j | disj a b i j | impl a b i j =>
    simp only [trace,List.flatMap_append,List.flatMap_cons,i,j,star,stream_conj,stream_disj,stream_impl]
    simp [piece,tag,bits,record,List.append_assoc,andTag,orTag,arrTag,ones]
  | box a h | dia a h =>
    simp only [trace,List.flatMap_cons,skip_inside]
    simp [star,piece,tag,bits,record,ones] <;> rfl

def law (z : Word) :=
  let w := right z
  let t := tag w
  let g := var w
  let f := surface (body w)
  let eq := andTag ++ ((arrTag ++ (g ++ f)) ++ (arrTag ++ (f ++ g)))
  andTag ++ (if t = [true,false,true] then eq else if t = [true,true,false] then eq
    else stream (top : F Formula) bits)

theorem law_cost : Poly law := by
  have t := Realizes.identity.snd.compose (d:=0) tag_poly
  have g := Realizes.identity.snd.compose (d:=0) var_poly
  have f := (Realizes.identity.snd.compose (d:=0) body_poly).compose surface_cost
  have eq := (Realizes.const andTag).append (((Realizes.const arrTag).append
    (g.append f)).append ((Realizes.const arrTag).append (f.append g)))
  exact (Realizes.const andTag).append (ifEq t (.const _) eq (ifEq t (.const _) eq (.const _)))

theorem law_correct (p : Item) :
    law (record p) = andTag ++ stream (equation p.2) bits := by
  rcases p with ⟨i,a⟩
  cases a <;> simp [law,record,tag,bits,body,equation,iffF,surface_ok] <;> rfl

def matrices (w : Word) := sweep law w ++ stream (top : F Formula) bits
theorem matrices_cost : Poly matrices := (sweep_poly law_cost).append (.const _)
theorem matrices_ok (a : Formula) : matrices (bits a) = stream (H a.subs) bits := by
  have u (l : List Item) :
      l.flatMap (fun p => law (record p)) ++ stream (top : F Formula) bits =
        stream (meet ((l.map Prod.snd).map equation)) bits := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [List.flatMap_cons,law_correct,List.append_assoc,ih,List.map_cons,List.map_cons,meet]
      simp only [stream_conj,List.append_assoc]
  rw [matrices,sweep_eq,u,trace_subs]; rfl

def shallow (w : Word) := arrTag ++ ((boxTag ++ matrices w) ++ surface w)

theorem shallow_cost : Poly shallow :=
  (Realizes.const arrTag).append (((Realizes.const boxTag).append matrices_cost).append surface_cost)

theorem shallow_ok (a : Formula) : shallow (bits a) = stream (flattenQuery a) bits := by
  simp only [shallow,flattenQuery,Round.flatten,matrices_ok,surface_ok,stream_impl,stream_box]

def squash (w : Word) := Dict.scan symbol (shallow w)
theorem squash_cost : Poly squash := shallow_cost.compose Dict.run
theorem squash_ok (a : Formula) : squash (bits a) = Writer.print (flattenQuery a) := by
  rw [squash,shallow_ok]
  exact render _ (fun _ _ _ _ t => Input.unique.mp t)

def compressed (w : Word) := squash (guarded w)
theorem compress_cost : Poly compressed := guarded_poly.compose squash_cost
def target (a : Formula) := Writer.number (flattenQuery (Writer.number (guard 0 a)))
theorem compress_ok (a : Formula) : compressed (bits a) = bits (target a) := by
  rw [compressed,guarded,(canonical_iff ..).mpr rfl]
  exact squash_ok _
theorem target_good (a : Formula) (r) (g : a.md ≤ r) :
    (target a).md ≤ 2 ∧ (Succeeds true (target a).subs (target a) r ↔ Valid .k a) := by
  unfold target
  rw [Writer.depth,Exact.number_iff F.bot,← exact_stock,Exact.number_iff (.inl 0)]
  exact ⟨flatten_md ..,guarded_round g⟩
end IK.Resource.Transduce
