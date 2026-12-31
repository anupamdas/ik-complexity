import IK.TransduceGuard
/-! Global definitions and the final implication. The dictionary
keys are the canonical binary strings of the named subformulas. -/
namespace IK.Resource.Transduce
open F Input Stack Stack.Code Stack.Code.Dict

def nameOp (w : Word) := if tag w = [false,false,true] then btm else var w
def layerOp (w : Word) :=
  let t := tag w
  let v := body w
  if t = [false,false,false] then var w else
  if t = [false,false,true] then btm else
  if t = [true,false,true] then boxTag ++ nameOp v else
  if t = [true,true,false] then diaTag ++ nameOp v else
    tok t ++ (nameOp (Scan.first v) ++ nameOp (Scan.after v))

theorem nameOp_poly : Poly nameOp :=
  ifEq tag_poly (.const _) (.const btm) var_poly
theorem layerOp_poly : Poly layerOp := by
  have v := body_poly.compose nameOp_poly
  have b := (tag_poly.compose tok_poly).append
    (((body_poly.compose Scan.first_poly).compose nameOp_poly).append
      ((body_poly.compose Scan.after_poly).compose nameOp_poly))
  exact ifEq tag_poly (.const _) var_poly (ifEq tag_poly (.const _) (.const btm)
    (ifEq tag_poly (.const _) ((Realizes.const boxTag).append v)
      (ifEq tag_poly (.const _) ((Realizes.const diaTag).append v) b)))

theorem nameOp_ok (a : Formula) : nameOp (bits a) = stream (name a) bits := by
  cases a <;> simp [nameOp,tag,bits,name]

theorem layerOp_ok (a : Formula) : layerOp (bits a) = stream (layer name a) bits := by
  cases a <;> simp [layerOp,tag,body,bits,layer,nameOp_ok,andTag,orTag,arrTag]

def clauseOp (z : Word) :=
  let n := nameOp (right z)
  let t := layerOp (right z)
  andTag ++ (andTag ++ ((arrTag ++ (n ++ t)) ++ (arrTag ++ (t ++ n))))
theorem clauseOp_poly : Poly clauseOp := by
  have n : Poly (fun z => nameOp (right z)) := Realizes.identity.snd.compose nameOp_poly
  have t : Poly (fun z => layerOp (right z)) := Realizes.identity.snd.compose layerOp_poly
  exact (Realizes.const andTag).append ((Realizes.const andTag).append
    (((Realizes.const arrTag).append (n.append t)).append
      ((Realizes.const arrTag).append (t.append n))))

theorem clauseOp_ok (p : Item) :
    clauseOp (record p) = andTag ++ stream (clause p.2) bits := by
  simp [clauseOp,record,nameOp_ok,layerOp_ok,clause,iffF]

theorem trace_subs (a : Formula) (d) : (trace d a).map Prod.snd = a.subs := by
  induction a generalizing d <;> simp [trace,subs, *]

def definitions (w : Word) := sweep clauseOp w ++ stream (top : F Formula) bits
theorem definitions_poly : Poly definitions :=
  (sweep_poly clauseOp_poly).append (.const _)

theorem definitions_ok (a : Formula) : definitions (bits a) = stream (defs a) bits := by
  have u (l : List Item) :
      l.flatMap (fun p => clauseOp (record p)) ++ stream (top : F Formula) bits =
        stream (meet ((l.map Prod.snd).map clause)) bits := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [List.flatMap_cons,clauseOp_ok,List.append_assoc,ih,List.map_cons,List.map_cons,meet]
      simp only [stream_conj,List.append_assoc]
  rw [definitions,sweep_eq,u,trace_subs]; rfl

def flatStream (w : Word) :=
  let d := definitions w
  arrTag ++ ((andTag ++ (d ++ (boxTag ++ d))) ++ nameOp w)
theorem flatStream_poly : Poly flatStream :=
  (Realizes.const arrTag).append (((Realizes.const andTag).append
    (definitions_poly.append ((Realizes.const boxTag).append definitions_poly))).append nameOp_poly)

theorem flatStream_ok (a : Formula) :
    flatStream (bits a) = stream (flat a) bits := by
  simp [flatStream,definitions_ok,nameOp_ok,flat]

def flatten (w : Word) := match canonical w with
 | none => []
 | some a => Writer.print (flat a)

theorem flatten_poly : Poly flatten := by
  apply (Scan.poly_well.ifNil (.const []) (flatStream_poly.compose Dict.run)).congr
  intro w
  rw [Scan.well_def,flatten]
  cases t : canonical w with
  | none => rfl
  | some a =>
    obtain rfl := (canonical_iff ..).mp t
    simp only [Option.isSome_some,if_true,List.cons_ne_nil,if_false,flatStream_ok]
    exact render _ (fun _ _ _ _ e => unique.mp e)
end IK.Resource.Transduce
