import IK.DictPrint
import IK.BinaryTransfer
namespace IK.Resource.Stack.Code.Dict
open F Writer
variable {α β : Type} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
theorem names_map (a : F α) (f : α → β) :
    names (a.rename f) = (names a).map f := by
  induction a <;> simp [rename,names, *]

def OneToOne (l : List α) (f : α → β) :=
  ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y

theorem find_map {l : List α} {f : α → β} {x} (h : OneToOne l f) (a : x ∈ l) :
    find (f x) (l.map f) = find x l := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    rw [List.map_cons,find,find]
    by_cases q : x = y
    · simp [q]
    · have e := mt (h _ a y List.mem_cons_self) q
      rw [if_neg q,if_neg e,ih]
      · exact fun _ u _ v => h _ (List.mem_cons_of_mem _ u) _ (List.mem_cons_of_mem _ v)
      · exact (List.mem_cons.mp a).resolve_left q

theorem map_formula (a : F α) {f : α → β} {l : List α}
    (h : OneToOne l f) (e : names a ⊆ l) :
    (a.rename f).rename (fun y => find y (l.map f)) = a.rename (fun x => find x l) := by
  induction a with
  | atom x => exact congrArg F.atom (find_map h (e List.mem_cons_self))
  | bot => rfl
  | box a i | dia a i => simp only [rename,i e]
  | conj a b i j | disj a b i j | impl a b i j =>
    simp only [rename,i (fun _ x => e (List.mem_append.mpr (.inl x))),
      j (fun _ x => e (List.mem_append.mpr (.inr x)))]

theorem same_number (a : F α) {f : α → β} (h : OneToOne (names a) f) :
    number (a.rename f) = number a := by
  rw [number,names_map]
  exact map_formula a h (fun _ x => x)

theorem twice (a : F α) : number (number a) = number a := by
  apply same_number
  intro x u y v e
  have t := Writer.find_at u
  simp only at e; rw [e,Writer.find_at v] at t
  exact Option.some.inj t.symm

def stream (a : F α) (f : α → Word) := pack (tokens (a.rename f))

theorem render (a : F α) {f : α → Word} (h : OneToOne (names a) f) :
    scan symbol (stream a f) = Writer.print a := by
  rw [stream,correct,Writer.print,same_number a h]; rfl

theorem pipeline {i : Nat} {t : Word → F α} {f : α → Word}
    (h : ∀ w, OneToOne (names (t w)) f) (p : Realizes i (fun w => stream (t w) f)) :
    Realizes i (fun w => Writer.print (t w)) :=
  (p.compose run).congr fun w => render (t w) (h w)
end IK.Resource.Stack.Code.Dict
