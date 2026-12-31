import IK.TransduceFlat
import IK.RoundTape
/-!
Construct the two matrices used by the implicit IPC query. The sharp
pass emits a token only at modal level zero. Its atom keys are the
binary strings of complete atomic or modal subformulas. Thus occurrences
in the two matrices share names before dictionary rendering.
-/
namespace IK.Resource.Transduce
open F Input Stack Stack.Code Stack.Code.Dict Round

def cutOp (z : Word) :=
  if left z = [] then
    let t := tag (right z)
    if t = [false,false,false] then var (right z) else
    if t = [true,false,true] then var (right z) else
    if t = [true,true,false] then var (right z) else tok t
  else []

theorem cutOp_poly : Poly cutOp := by
  have t := (Realizes.identity (d:=0)).snd.compose tag_poly
  have v := (Realizes.identity (d:=0)).snd.compose var_poly
  exact Realizes.identity.fst.ifNil (ifEq t (.const _) v (ifEq t (.const _) v
    (ifEq t (.const _) v (t.compose tok_poly)))) (.const [])

theorem cut_deep (a : Formula) (d) :
    (trace (d+1) a).flatMap (fun p => cutOp (record p)) = [] := by
  induction a generalizing d <;>
    simp only [trace,List.flatMap_append,List.flatMap_cons, *] <;>
    simp [cutOp,record,ones,List.replicate_succ]

def sharpPass := sweep cutOp
theorem sharpPass_poly : Poly sharpPass := sweep_poly cutOp_poly
theorem sharpPass_ok (a : Formula) : sharpPass (bits a) = stream (sharp a) bits := by
  rw [sharpPass,sweep_eq]
  induction a with
  | atom x => simp [trace,cutOp,record,bits,tag,sharp,ones]
  | bot => simp [trace,cutOp,record,bits,tag,sharp,btm,ones]
  | conj a b i j | disj a b i j | impl a b i j =>
    simp only [trace,List.flatMap_append,List.flatMap_cons,i,j,sharp,stream_conj,stream_disj,stream_impl]
    simp [cutOp,tag,bits,record,List.append_assoc,andTag,orTag,arrTag,ones]
  | box a h | dia a h =>
    simp only [trace,List.flatMap_cons,cut_deep,sharp,stream_atom]
    simp [cutOp,tag,bits,record,ones]

def tt := stream (top : F Formula) bits
def binary (t x y : Word) := t ++ (x ++ y)
def link (b : Bool) (x y : Word) := binary andTag
  (binary andTag (binary arrTag x y) (binary arrTag y x))
  (if b then binary arrTag x (boxTag ++ x) else tt)
def diamondLink (b : Bool) (x y : Word) := binary andTag
  (binary andTag (binary arrTag x y) (binary arrTag y x))
  (if b then binary arrTag (diaTag ++ x) x else tt)
def ruleOp (b : Bool) (z : Word) :=
  let w := right z
  let v := var w
  let r := sharpPass (body w)
  andTag ++ (if tag w = [true,false,true] then link b v (boxTag ++ r) else
    if tag w = [true,true,false] then diamondLink b v (diaTag ++ r) else tt)

theorem binary_poly {f g} (t) (p : Poly f) (q : Poly g) :
    Poly (fun w => binary t (f w) (g w)) := (Realizes.const t).append (p.append q)

theorem ruleOp_poly (b) : Poly (ruleOp b) := by
  have u := (Realizes.identity (d:=0)).snd
  have x := u.compose var_poly
  have r := (u.compose body_poly).compose sharpPass_poly
  have y := (Realizes.const boxTag).append r
  have z := (Realizes.const diaTag).append r
  have t := u.compose tag_poly
  have a := binary_poly andTag (binary_poly arrTag x y) (binary_poly arrTag y x)
  have d := binary_poly andTag (binary_poly arrTag x z) (binary_poly arrTag z x)
  have p := binary_poly arrTag x ((Realizes.const boxTag).append x)
  have q := binary_poly arrTag ((Realizes.const diaTag).append x) x
  cases b
  · exact (Realizes.const andTag).append (ifEq t (.const _) (binary_poly andTag a (.const tt))
      (ifEq t (.const _) (binary_poly andTag d (.const tt)) (.const tt)))
  · exact (Realizes.const andTag).append (ifEq t (.const _) (binary_poly andTag a p)
      (ifEq t (.const _) (binary_poly andTag d q) (.const tt)))

theorem ruleOp_ok (b) (p : Item) :
    ruleOp b (record p) = andTag ++ stream (rule b p.2) bits := by
  rcases p with ⟨d,a⟩
  cases a <;> cases b <;>
    simp [ruleOp,record,tag,body,bits,rule,tt,link,diamondLink,binary,iffF,sharpPass_ok]

def deltaPass (b : Bool) (w : Word) := sweep (ruleOp b) w ++ tt
theorem deltaPass_poly (b) : Poly (deltaPass b) :=
  (sweep_poly (ruleOp_poly b)).append (.const _)

theorem deltaPass_ok (b) (a : Formula) :
    deltaPass b (bits a) = stream (delta b a.subs) bits := by
  have u (l : List Item) :
      l.flatMap (fun p => ruleOp b (record p)) ++ tt =
        stream (delta b (l.map Prod.snd)) bits := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [List.flatMap_cons,ruleOp_ok,List.append_assoc,ih]
      simp only [delta,List.map_cons,meet,stream_conj,List.append_assoc]
  rw [deltaPass,sweep_eq,u,trace_subs]
end IK.Resource.Transduce
