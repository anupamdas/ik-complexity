import IK.TransduceWalk
/-! Compiled level-guard insertion. Original atom names and modal
levels have different initial bits. Dictionary lookup replaces these
words with ordinary natural-number names in the final binary text. -/
namespace IK.Resource.Transduce
open F Input Stack Stack.Code Stack.Code.Dict
variable {α : Type}

def tok (t : Word) := pair (false::t) []
def var (x : Word) := pair (true::x) []
def btm := tok [false,false,true]
def andTag := tok [false,true,false]
def orTag := tok [false,true,true]
def arrTag := tok [true,false,false]
def boxTag := tok [true,false,true]
def diaTag := tok [true,true,false]

theorem tok_cons (b : Word) (l : List Word) : pack (b::l) = pair b [] ++ pack l :=
  pack_append [b] l
@[simp] theorem stream_bot (g : α → Word) : stream bot g = btm := rfl
@[simp] theorem stream_atom (x : α) (g : α → Word) : stream (F.atom x) g = var (g x) := rfl
@[simp] theorem stream_conj (a b : F α) (g : α → Word) :
    stream (conj a b) g = andTag ++ (stream a g ++ stream b g) := by
  simp only [stream,rename,tokens,List.cons_append,tok_cons,pack_append]; rfl
@[simp] theorem stream_disj (a b : F α) (g : α → Word) :
    stream (disj a b) g = orTag ++ (stream a g ++ stream b g) := by
  simp only [stream,rename,tokens,List.cons_append,tok_cons,pack_append]; rfl
@[simp] theorem stream_impl (a b : F α) (g : α → Word) :
    stream (impl a b) g = arrTag ++ (stream a g ++ stream b g) := by
  simp only [stream,rename,tokens,List.cons_append,tok_cons,pack_append]; rfl
@[simp] theorem stream_box (a : F α) (g : α → Word) :
    stream (box a) g = boxTag ++ stream a g := by
  simp only [stream,rename,tokens,tok_cons]; rfl
@[simp] theorem stream_dia (a : F α) (g : α → Word) :
    stream (dia a) g = diaTag ++ stream a g := by
  simp only [stream,rename,tokens,tok_cons]; rfl

theorem var_poly : Poly var := (Realizes.identity.cons true).pairOf (.const [])
theorem tok_poly : Poly tok := (Realizes.identity.cons false).pairOf (.const [])
def sweep (f : Word → Word) (w : Word) := scan (fun _ z => f z) (walk w)
theorem sweep_poly {f} (h : Poly f) : Poly (sweep f) :=
  walk_poly.compose (scan_poly _ (Realizes.identity.snd.compose h))

theorem sweep_eq (a : Formula) (f) :
    sweep f (bits a) = (trace 0 a).flatMap (fun p => f (record p)) := by
  rw [sweep,walk_ok,records,scanned,List.flatMap_map]

def encode : Alphabet Nat → Word
 | .inl n => false::bits (.atom n)
 | .inr n => true::ones n

theorem distinct (l) : OneToOne l encode := by
  intro x _ y _ e
  cases x <;> cases y <;> simp only [encode,List.cons.injEq,reduceCtorEq,true_and,false_and] at e
  · have := Input.unique.mp e; cases this; rfl
  · have t := congrArg List.length e; simp only [length_ones] at t; rw [t]

def guardOp (z : Word) :=
  let t := tag (right z)
  let fresh := var (true::true::left z)
  if t = [false,false,false] then var (false::right z) else
  if t = [true,false,true] then boxTag ++ (arrTag ++ fresh) else
  if t = [true,true,false] then diaTag ++ (andTag ++ fresh) else tok t

theorem guardOp_poly : Poly guardOp := by
  have t : Poly (fun z => tag (right z)) := Realizes.identity.snd.compose tag_poly
  have f : Poly (fun z => var (true::true::left z)) :=
    ((Realizes.identity.fst.cons true).cons true).compose var_poly
  exact ifEq t (.const _) ((Realizes.identity.snd.cons false).compose var_poly)
    (ifEq t (.const _) ((Realizes.const boxTag).append ((Realizes.const arrTag).append f))
    (ifEq t (.const _) ((Realizes.const diaTag).append ((Realizes.const andTag).append f))
      (t.compose tok_poly)))

theorem guard_stream (a : Formula) (d) :
    (trace d a).flatMap (fun p => guardOp (record p)) = stream (guard d a) encode := by
  induction a generalizing d with
  | atom x =>
    simp [trace,guardOp,record,bits,tag,guard,encode]
  | bot => simp [trace,guardOp,record,bits,tag,guard,btm]
  | conj a b i j | disj a b i j | impl a b i j =>
    simp only [trace,List.flatMap_append,List.flatMap_cons,i,j,guard,stream_conj,stream_disj,stream_impl]
    simp [guardOp,tag,bits,record,List.append_assoc,andTag,orTag,arrTag]
  | box a h | dia a h =>
    simp only [trace,List.flatMap_cons,h,guard,stream_box,stream_dia,stream_impl,stream_conj,stream_atom]
    simp [guardOp,tag,bits,record,List.append_assoc,encode,ones,List.replicate_succ]

def guarded (w : Word) := match canonical w with
 | none => []
 | some a => Writer.print (guard 0 a)

theorem guarded_poly : Poly guarded := by
  apply (Scan.poly_well.ifNil (.const []) ((sweep_poly guardOp_poly).compose Dict.run)).congr
  intro w
  rw [Scan.well_def,guarded]
  cases t : canonical w with
  | none => rfl
  | some a =>
    obtain rfl := (canonical_iff ..).mp t
    simp only [Option.isSome_some,if_true,List.cons_ne_nil,if_false]
    rw [sweep_eq,guard_stream]
    exact render _ (distinct _)
end IK.Resource.Transduce
