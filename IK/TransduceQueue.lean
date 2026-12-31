import IK.ScanOffsets
import IK.DictNames
/-! Compiled preorder traversal of canonical binary formulas. A pending
record consists of the unary modal level and a complete subformula.
The parser locates both operands of a binary constructor. -/
namespace IK.Resource.Transduce
open F Input Stack Stack.Code Stack.Code.Dict
abbrev Item := Nat × Formula

def trace (d : Nat) : Formula → List Item
 | .atom x => [(d,.atom x)]
 | .bot => [(d,.bot)]
 | .conj a b => (d,.conj a b)::trace d a ++ trace d b
 | .disj a b => (d,.disj a b)::trace d a ++ trace d b
 | .impl a b => (d,.impl a b)::trace d a ++ trace d b
 | .box a => (d,.box a)::trace (d+1) a
 | .dia a => (d,.dia a)::trace (d+1) a

def children : Item → List Item
 | (d,.conj a b) | (d,.disj a b) | (d,.impl a b) => [(d,a),(d,b)]
 | (d,.box a) | (d,.dia a) => [(d+1,a)]
 | _ => []
def visit (t : Item) := trace t.1 t.2

theorem visit_step (p : Item) : visit p = p::(children p).flatMap visit := by
  rcases p with ⟨d,a⟩
  cases a <;> simp [visit,trace,children]
theorem trace_length (d) (a : Formula) : (trace d a).length = a.len := by
  induction a generalizing d <;> simp [trace,len, *] <;> omega
theorem fits (d) (a : Formula) (p : Item) (t : p ∈ trace d a) :
    p.1 + (bits p.2).length ≤ d + (bits a).length := by
  induction a generalizing d with
  | atom | bot => simp only [trace,List.mem_singleton] at t; subst p; exact Nat.le_refl _
  | conj a b i j | disj a b i j | impl a b i j =>
    simp only [trace,List.mem_cons,List.mem_append] at t
    rcases t with (rfl|e)|e
    · exact Nat.le_refl _
    · have := i d e; simp only [bits,List.length_append,List.length_cons]; omega
    · have := j d e; simp only [bits,List.length_append,List.length_cons]; omega
  | box a h | dia a h =>
    rcases List.mem_cons.mp t with rfl|e
    · exact Nat.le_refl _
    · have := h (d+1) e; simp only [bits,List.length_cons]; omega

def record (t : Item) := pair (ones t.1) (bits t.2)
def records (l : List Item) := pack (l.map record)
@[simp] theorem records_nil : records [] = [] := rfl
@[simp] theorem records_cons (p l) : records (p::l) = pair (record p) (records l) := rfl
theorem records_append (l r) : records (l++r) = records l ++ records r := by
  simp [records,pack_append]

def tag (w : Word) := w.take 3
def body (w : Word) := w.drop 3
theorem tag_poly : Poly tag := Realizes.identity.take (.const [true,true,true])
theorem body_poly : Poly body := Realizes.identity.drop (.const [true,true,true])

def splitTwo (z : Word) :=
  let v := body (right z)
  pair (pair (left z) (Scan.first v)) (pair (pair (left z) (Scan.after v)) [])
def splitOne (z : Word) := pair (pair (true::left z) (body (right z))) []
def splitNode (z : Word) :=
  let t := tag (right z)
  if t = [false,true,false] then splitTwo z else
  if t = [false,true,true] then splitTwo z else
  if t = [true,false,false] then splitTwo z else
  if t = [true,false,true] then splitOne z else
  if t = [true,true,false] then splitOne z else []

theorem splitTwo_poly : Poly splitTwo := by
  have b : Poly (fun z => body (right z)) := Realizes.identity.snd.compose body_poly
  exact (Realizes.identity.fst.pairOf (b.compose Scan.first_poly)).pairOf
    ((Realizes.identity.fst.pairOf (b.compose Scan.after_poly)).pairOf (.const []))
theorem splitOne_poly : Poly splitOne :=
  ((Realizes.identity.fst.cons true).pairOf (Realizes.identity.snd.compose body_poly)).pairOf (.const [])
theorem splitNode_poly : Poly splitNode := by
  have t : Poly (fun z => tag (right z)) := Realizes.identity.snd.compose tag_poly
  exact ifEq t (.const _) splitTwo_poly (ifEq t (.const _) splitTwo_poly
    (ifEq t (.const _) splitTwo_poly (ifEq t (.const _) splitOne_poly
      (ifEq t (.const _) splitOne_poly (.const [])))))

theorem split_correct (p : Item) : splitNode (record p) = records (children p) := by
  rcases p with ⟨d,a⟩
  cases a <;> simp [splitNode,splitOne,splitTwo,record,children,bits,tag,body,ones,
    List.replicate_succ]

def state (l r : List Item) := pair (records l) (records r)
def advance (w : Word) :=
  if left w = [] then w else
    let x := left (left w)
    pair (splitNode x ++ right (left w)) (right w ++ pair x [])
theorem advance_poly : Poly advance :=
  Realizes.identity.fst.ifNil Realizes.identity
    (((Realizes.identity.fst.fst.compose splitNode_poly).append Realizes.identity.fst.snd).pairOf
      (Realizes.identity.snd.append (Realizes.identity.fst.fst.pairOf (.const []))))

theorem advance_cons (p l r) :
    advance (state (p::l) r) = state (children p ++ l) (r++[p]) := by
  have t : records (p::l) ≠ [] := by
    intro e; have := congrArg List.length e; simp at this
  rw [advance,state,left_pair,if_neg t,records_cons]
  simp [state,records_append,split_correct]

theorem advance_nil (r) : advance (state [] r) = state [] r := by
  simp [advance,state]

def beginScan (w : Word) :=
  if Scan.well w = [] then state [] [] else pair (pair (pair [] w) []) []
theorem begin_poly : Poly beginScan :=
  Scan.poly_well.ifNil (.const _) ((((Realizes.const []).pairOf .identity).pairOf (.const [])).pairOf (.const []))
theorem begin_on (a : Formula) : beginScan (bits a) = state [(0,a)] [] := by
  rw [beginScan,if_neg ((Scan.well_spec _).mpr ⟨a,rfl⟩)]; rfl
end IK.Resource.Transduce
