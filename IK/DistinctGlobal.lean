import IK.DistinctList
/-!
Global definitions indexed by the distinct subformula table. The
program realizes the exact binary map `Classification.abbreviate`.
-/
namespace IK.Resource.Transduce.Distinct
open F Input Stack Stack.Code Stack.Code.Dict

def key (z : Word) := pair (right z) []
def stockKeys (w : Word) := uniqueKeys (sweep key w)
theorem stockKeys_poly : Poly stockKeys :=
  (sweep_poly (f:=key) (Realizes.identity.snd.pairOf (.const []))).compose uniqueKeys_poly

theorem stockKeys_ok (a : Formula) :
    stockKeys (bits a) = pack ((Shared.stock a).map bits) := by
  have t (l : List Item) :
      l.flatMap (fun p => key (record p)) = pack ((l.map Prod.snd).map bits) := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [List.flatMap_cons,ih,List.map_cons,List.map_cons,tok_cons,key,record,right_pair]
  rw [stockKeys,sweep_eq,t,trace_subs,uniqueKeys_pack,map_uniq bits (fun _ _ => Input.unique.mp)]
  rfl

def expand (op : Word → Word) (w : Word) :=
  scan (fun _ v => op (pair [] v)) (stockKeys w)
theorem expand_poly {op} (h : Poly op) : Poly (expand op) :=
  stockKeys_poly.compose (scan_poly _
    (((Realizes.const []).pairOf Realizes.identity.snd).compose h))

theorem expand_ok (op) (a : Formula) :
    expand op (bits a) = (Shared.stock a).flatMap (fun v => op (record (0,v))) := by
  rw [expand,stockKeys_ok,scanned,List.flatMap_map]
  rfl

def equations (w : Word) := expand clauseOp w ++ stream (top : F Formula) bits
theorem equations_poly : Poly equations :=
  (expand_poly clauseOp_poly).append (.const _)

theorem equations_ok (a : Formula) :
    equations (bits a) = stream (Shared.clauses a) bits := by
  rw [equations,expand_ok,Shared.clauses]
  generalize Shared.stock a = l
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons,clauseOp_ok,List.append_assoc,ih,List.map_cons,meet]
    simp only [stream_conj,List.append_assoc]

def reduced (w : Word) :=
  let d := equations w
  arrTag ++ ((andTag ++ (d ++ (boxTag ++ d))) ++ nameOp w)
theorem reduced_poly : Poly reduced :=
  (Realizes.const arrTag).append (((Realizes.const andTag).append
    (equations_poly.append ((Realizes.const boxTag).append equations_poly))).append nameOp_poly)

theorem reduced_ok (a : Formula) :
    reduced (bits a) = stream (Shared.reduce a) bits := by
  simp only [reduced,equations_ok,nameOp_ok,Shared.reduce,stream_impl,stream_conj,stream_box]

/-- Symbol bound and binary bound for exactly the same renumbering. -/
theorem print_bounds {α : Type} [DecidableEq α] (a : F α) {n : Nat} (h : a.len ≤ n) :
    (Writer.number a).len ≤ n ∧
    (Writer.print a).length ≤ (2*(n.log2+1)+4)*n := by
  refine ⟨by simpa only [Writer.number,Select.re_len] using h,?_⟩
  have q := Nat.lt_of_le_of_lt (Nat.le_trans (Writer.count a) h) (Nat.lt_log2_self (n:=n))
  exact Nat.le_trans (Rank.Board.name_bits a _ q) (Nat.mul_le_mul_left _ h)
end IK.Resource.Transduce.Distinct

namespace IK.Classification
open Resource Resource.Stack Resource.Stack.Code Dict Transduce.Distinct

theorem abbreviate_poly : Poly abbreviate := by
  apply (Scan.poly_well.ifNil (.const []) (reduced_poly.compose Dict.run)).congr
  intro w
  rw [Scan.well_def,abbreviate]
  cases t : Input.canonical w with
  | none => rfl
  | some a =>
    obtain rfl := (Input.canonical_iff ..).mp t
    simp only [Option.isSome_some,if_true,List.cons_ne_nil,if_false,reduced_ok]
    exact render _ (fun _ _ _ _ e => Input.unique.mp e)

theorem abbreviate_reduction {J : Logic} (t : J ≠ .k) (v) {d} (u : 2 ≤ d) :
    ManyOne 0 (full J v) (Writer.Target J v d) :=
  many_one abbreviate_poly.stack (abbreviate_spec t v u)

/-- One fixed binary map realizes the global reduction for every
transitive target and both polarities. Its size depends only on the
number of distinct subformulas, even on a large unshared input tree. -/
theorem global_program :
    Poly abbreviate ∧
    (∀ (J : Logic), J ≠ .k → ∀ v d, 2 ≤ d → ∀ w,
      Writer.Target J v d (abbreviate w) ↔ full J v w) ∧
    ∀ a : F Nat, let n := 24*(Shared.stock a).length+10
      ∃ b : F Nat, abbreviate (Input.bits a) = Input.bits b ∧ b.md ≤ 2 ∧ b.len ≤ n ∧
        (Input.bits b).length ≤ (2*(n.log2+1)+4)*n ∧
        ∀ J : Logic, J ≠ .k → (Valid J a ↔ Valid J b) := by
  refine ⟨abbreviate_poly,fun _ t v _ h => abbreviate_spec t v h,fun a => ?_⟩
  obtain ⟨u,v⟩ := print_bounds _ (Shared.length a)
  exact ⟨Writer.number (Shared.reduce a),by
    rw [abbreviate,(Input.canonical_iff ..).mpr rfl]; rfl,
    by rw [Writer.depth]; exact Shared.depth a,u,v,
    fun J t => (Shared.global t a).1.trans (Writer.valid J _).symm⟩
end IK.Classification
