import IK.DistinctLengths
import IK.QueryPrinter
/-!
Budget-independent binary implementation of the distinct-matrix
translation. Only box and diamond heads contribute equations.
-/
namespace IK.Resource.Transduce.Distinct
open F Input Stack Stack.Code Stack.Code.Dict Round Round.Distinct

def selected (z : Word) :=
  if tag (right z) = [true,false,true] then law z else
  if tag (right z) = [true,true,false] then law z else []

theorem selected_poly : Poly selected := by
  have t := Realizes.identity.snd.compose (d:=0) tag_poly
  exact ifEq t (.const _) law_cost (ifEq t (.const _) law_cost (.const []))

theorem selected_ok (a : Formula) :
    selected (record (0,a)) = if isHead a then andTag ++ stream (equation a) bits else [] := by
  have h := law_correct (0,a)
  cases a <;> simp only [selected,record,right_pair,bits,tag,List.take_succ_cons,
    List.take_zero,List.cons.injEq,reduceCtorEq,false_and,true_and,isHead,
    if_true,if_false,Bool.false_eq_true] <;> first | exact h | rfl

def matrixStream (w : Word) := expand selected w ++ stream (top : F Formula) bits
theorem matrixStream_poly : Poly matrixStream :=
  (expand_poly selected_poly).append (.const _)

theorem matrixStream_ok (a : Formula) :
    matrixStream (bits a) = stream (H (heads a)) bits := by
  rw [matrixStream,expand_ok,heads]
  generalize Shared.stock a = l
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons,selected_ok,List.filter_cons]
    split
    · rw [List.append_assoc,ih]
      simp only [H,List.map_cons,meet,stream_conj,List.append_assoc]
    · rw [List.nil_append,ih]

def queryStream (w : Word) := arrTag ++ ((boxTag ++ matrixStream w) ++ surface w)

theorem queryStream_poly : Poly queryStream :=
  (Realizes.const arrTag).append (((Realizes.const boxTag).append matrixStream_poly).append surface_cost)

theorem queryStream_ok (a : Formula) :
    queryStream (bits a) = stream (compress a) bits := by
  simp only [queryStream,compress,Round.flatten,matrixStream_ok,surface_ok,stream_impl,stream_box]

def query (w : Word) : Word :=
  match canonical w with
  | none => []
  | some a => Writer.print (compress a)

theorem query_poly : Poly query := by
  apply (Scan.poly_well.ifNil (.const []) (queryStream_poly.compose Dict.run)).congr
  intro w
  rw [Scan.well_def,query]
  cases t : canonical w with
  | none => rfl
  | some a =>
    obtain rfl := (canonical_iff ..).mp t
    simp only [Option.isSome_some,if_true,List.cons_ne_nil,if_false,queryStream_ok]
    exact render _ (fun _ _ _ _ e => Input.unique.mp e)
end IK.Resource.Transduce.Distinct

namespace IK.Round.Distinct
open F Resource Resource.Input Resource.Transduce.Distinct IPC Established Types

theorem subnames {α : Type} {a p : F α} (e : p ∈ a.subs) :
    Writer.names p ⊆ Writer.names a := by
  induction a with
  | bot | atom => simp only [subs,List.mem_singleton] at e; subst p; exact fun _ h => h
  | box a h | dia a h =>
    rcases List.mem_cons.mp e with rfl|u
    · exact fun _ h => h
    · exact h u
  | conj a b i j | disj a b i j | impl a b i j =>
    rcases List.mem_cons.mp e with rfl|u
    · exact fun _ h => h
    rcases List.mem_append.mp u with v|v
    · exact fun _ g => List.mem_append_left _ (i v g)
    · exact fun _ g => List.mem_append_right _ (j v g)

def idx (a : Formula) (x : Formula) := Writer.find x (Writer.names (compress a))
def target (a : Formula) := Writer.number (compress a)
def outputStock (a : Formula) := (update (heads a)).map (F.rename (idx a))

theorem output_stock (a : Formula) :
    (outputStock a).Nodup ∧ (outputStock a).length = (heads a).length+1 ∧
    ∀ p : Formula, p ∈ outputStock a ↔ p ∈ (target a).subs ∧ Modal p := by
  have inv (p) (u : p ∈ update (heads a)) :
      (p.rename (idx a)).rename (Exact.decode F.bot (Writer.names (compress a))) = p :=
    Exact.recover _ _ _ (subnames ((new_iff a p).mp u).1)
  have modal (p : F Formula) : Modal (p.rename (idx a)) ↔ Modal p := by cases p <;> rfl
  refine ⟨?_,by rw [outputStock,List.length_map,cardinal],fun p => ?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (new_once a)
    intro x y g h t e
    exact t ((inv _ g).symm.trans ((congrArg (F.rename _) e).trans (inv _ h)))
  · change _ ↔ p ∈ ((compress a).rename (idx a)).subs ∧ _
    rw [← Exact.rename_subs]
    constructor
    · intro u
      obtain ⟨q,h,rfl⟩ := List.mem_map.mp u
      have t := (new_iff a q).mp h
      exact ⟨List.mem_map_of_mem t.1,(modal _).mpr t.2⟩
    · rintro ⟨u,v⟩
      obtain ⟨q,h,rfl⟩ := List.mem_map.mp u
      exact List.mem_map_of_mem ((new_iff a q).mpr ⟨h,(modal _).mp v⟩)

theorem preserved (a : Formula) (r) :
    Ent (stage true a.subs r) (sharp a) ↔
      Ent (stage true (target a).subs r) (sharp (target a)) := by
  rw [unrolling _ _ _ (md_sharp _),unrolling _ _ _ (md_sharp _)]
  exact (same a r).trans (Exact.number_iff F.bot _ _ _).symm

/-- A single output works simultaneously at all budgets. -/
theorem program :
    Stack.Code.Poly query ∧ ∀ a : Formula, let b := target a
      let n := 10*a.len+5
      query (bits a) = bits b ∧ b.md ≤ 2 ∧ b.len ≤ n ∧
      (bits b).length ≤ (2*(n.log2+1)+4)*n ∧
      (outputStock a).Nodup ∧ (outputStock a).length = (heads a).length + 1 ∧
      (∀ p, p ∈ outputStock a ↔ p ∈ b.subs ∧ Modal p) ∧
      ∀ r, Ent (stage true a.subs r) (sharp a) ↔ Ent (stage true b.subs r) (sharp b) := by
  refine ⟨query_poly,fun a => ?_⟩
  obtain ⟨h,v⟩ := print_bounds _ (short a).2.1
  obtain ⟨u,k,t⟩ := output_stock a
  exact ⟨by rw [query,(canonical_iff ..).mpr rfl]; rfl,
    by rw [target,Writer.depth]; exact (short a).1,h,v,u,k,t,preserved a⟩
end IK.Round.Distinct

namespace IK.Classification
open Resource Resource.Schema Resource.Stack Resource.Stack.Code Resource.Input
open Round.Distinct Resource.Transduce.Distinct

/-- Transitive round tests before restricting the formula to depth two. -/
def allTransitiveTests (v : Bool) (R : Nat → Prop) (s : Word) :=
  ∃ (r : Nat) (a : WordQ), Classification.pair r a = s ∧ R r ∧ Query true v a r

def shorten (s : Word) :=
  if Scan.well (rest s) = [] then [] else field s ++ false::query (rest s)

theorem shorten_poly : Poly shorten :=
  (rest_poly.compose Scan.poly_well).ifNil (.const [])
    (field_poly.append ((rest_poly.compose query_poly).cons false))

theorem shorten_pair (a : Formula) (r) :
    shorten (Classification.pair r a) = Classification.pair r (target a) := by
  change shorten (frame r (bits a)) = frame r (bits (target a))
  have g : Scan.well (bits a) ≠ [] := (Scan.well_spec _).mpr ⟨_,rfl⟩
  rw [shorten,rest_frame,if_neg g,field_frame,(program.2 a).1]; rfl

theorem shorten_spec (v R s) :
    lang true v R (shorten s) ↔ allTransitiveTests v R s := by
  cases t : parseQ s with
  | none =>
    have g : canonical (rest s) = none := by
      rw [Scan.parse_fields] at t
      cases h : canonical (rest s) <;> first | rfl | rw [h] at t; contradiction
    rw [shorten,Scan.well_def,g]
    refine iff_of_false (bad _ _ _) ?_
    rintro ⟨r,a,h,_⟩
    rw [(parseQ_iff ..).mpr h] at t; contradiction
  | some p =>
    rcases p with ⟨r,a⟩
    obtain rfl := (parseQ_iff ..).mp t
    rw [shorten_pair]
    have g : Query true v a r ↔ Query true v (target a) r :=
      iff_congr (preserved a r) Iff.rfl
    constructor
    · rintro ⟨i,b,e,u,_,h⟩
      obtain ⟨rfl,rfl⟩ := Classification.unique e
      exact ⟨_,a,rfl,u,g.mpr h⟩
    · rintro ⟨i,b,e,u,h⟩
      obtain ⟨rfl,rfl⟩ := Classification.unique e
      exact ⟨_,_,rfl,u,fun _ => (program.2 _).2.1,g.mp h⟩

theorem restrict_tests (v R s) :
    allTransitiveTests v R (if Scan.within 2 (rest s) = [] then [] else s) ↔
      lang true v R s := by
  constructor
  · intro h
    split at h
    · obtain ⟨r,a,e,_⟩ := h
      have := (parseQ_iff ..).mpr e
      contradiction
    · rename_i u
      obtain ⟨r,a,rfl,t,h⟩ := h
      change Scan.within 2 (rest (frame r (bits a))) ≠ [] at u
      rw [rest_frame] at u
      obtain ⟨b,e,g⟩ := (Scan.check_spec _ _).mp u
      obtain rfl := Input.unique.mp ((canonical_iff ..).mp e)
      exact ⟨_,_,rfl,t,fun _ => g,h⟩
  · rintro ⟨r,a,rfl,t,g,h⟩
    have u : Scan.within 2 (rest (Classification.pair r a)) ≠ [] := by
      change Scan.within 2 (rest (frame r (bits a))) ≠ []
      rw [rest_frame]
      exact (Scan.check_spec _ _).mpr ⟨_,(canonical_iff ..).mpr rfl,g rfl⟩
    rw [if_neg u]
    exact ⟨_,_,rfl,t,h⟩

theorem distinct_reductions (v R) :
    ManyOne 0 (allTransitiveTests v R) (lang true v R) ∧
    ManyOne 0 (lang true v R) (allTransitiveTests v R) :=
  ⟨many_one shorten_poly.stack (shorten_spec v R),
    many_one ((rest_poly.compose (Scan.poly_within 2)).ifNil (.const []) Realizes.identity).stack
      (restrict_tests v R)⟩
end IK.Classification

namespace IK.Round.Distinct
open Resource.Input IPC Established

/-- Exact IPC equivalence when both lists contain only the distinct
modal heads, including after the final binary renaming. -/
theorem distinct_ipc (a : Formula) (r) :
    Ent (stage true (heads a) r) (sharp a) ↔
      Ent (stage true (outputStock a) r) (sharp (target a)) := by
  have move (b : Formula) (l : List Formula)
      (u : ∀ p : Formula, p ∈ l ↔ p ∈ b.subs ∧ Types.Modal p) :
      Ent (stage true l r) (sharp b) ↔ Ent (stage true b.subs r) (sharp b) := by
    rw [unrolling _ _ _ (md_sharp _),unrolling _ _ _ (md_sharp _)]
    exact ⟨change_list _ _ _ (fun z t _ => ((u z).mp t).1),
      change_list _ _ _ (fun z t m => (u z).mpr ⟨t,m⟩)⟩
  exact (move a _ (inHeads a)).trans
    ((preserved a r).trans (move _ _ (output_stock a).2.2).symm)
end IK.Round.Distinct
