import IK.PrintFilter
/-! Instrumented tree operations. Work is accumulated structurally.
Tree constructors charge for tag dispatch, child links and allocation.
List collectors use a tail parameter to avoid copying left operands. -/
namespace IK.Print
open F Resource Rank
variable {α β γ : Type}

def join (f : α → β → γ) (x : Run α) (y : Run β) : Run γ :=
  ⟨f x.out y.out,x.steps+y.steps+16⟩
def one (f : α → β) (x : Run α) : Run β :=
  ⟨f x.out,x.steps+16⟩

/-- Substitution includes one recursive expansion for every occurrence,
even if several occurrences are replaced by identical terms. -/
def expand (g : α → Run (F β)) : F α → Run (F β)
 | .atom x => one id (g x)
 | .bot => ⟨bot,16⟩
 | .conj a b => join conj (expand g a) (expand g b)
 | .disj a b => join disj (expand g a) (expand g b)
 | .impl a b => join impl (expand g a) (expand g b)
 | .box a => one box (expand g a)
 | .dia a => one dia (expand g a)

theorem expanded (g : α → Run (F β)) (f : α → F β) (e : ∀ x, (g x).out = f x) (a : F α) :
    (expand g a).out = sub f a := by
  induction a <;> simp [expand,sub,join,one,e, *]
theorem expansion (g : α → Run (F β)) {c} (e : ∀ x, (g x).steps ≤ c) (a : F α) :
    (expand g a).steps ≤ (16+c)*a.len := by
  induction a with
  | atom x => simp only [expand,one,len,Nat.mul_one]; have := e x; omega
  | _ => simp only [expand,join,one,len,Nat.mul_add,Nat.mul_one]; omega

theorem renamed (g : α → Run (F β)) (f : α → β) (e : ∀ x, (g x).out = atom (f x)) (a : F α) :
    (expand g a).out = a.rename f := by
  induction a <;> simp [expand,rename,join,one,e, *]

/-- Collect the preorder atom list using an accumulator. For a binary
node the right child is processed first. -/
def collect : F α → List α → Run (List α)
 | .atom x,l => ⟨x::l,12⟩
 | .bot,l => ⟨l,12⟩
 | .conj a b,l | .disj a b,l | .impl a b,l =>
    let v := collect b l
    let u := collect a v.out
    ⟨u.out,u.steps+v.steps+12⟩
 | .box a,l | .dia a,l =>
    let v := collect a l
    ⟨v.out,v.steps+12⟩
theorem collected (a : F α) (l : List α) :
    (collect a l).out = vars a ++ l ∧ (collect a l).steps = 12*a.len := by
  induction a generalizing l with
  | atom | bot => simp [collect,vars,len]
  | conj a b i j | disj a b i j | impl a b i j =>
    have u := j l; have v := i (vars b ++ l)
    simp only [collect,vars,len,v.1,v.2,u.1,u.2,List.append_assoc]; exact ⟨trivial,by omega⟩
  | box a h | dia a h => simp [collect,vars,len,(h l).1,(h l).2]; omega

theorem vars_names (a : F α) : vars a = Writer.names a := by
  induction a <;> simp [vars,Writer.names, *]

/-- Emit a copy, charging one dispatch for each source node. -/
def tree (a : F α) := expand (fun p => (⟨atom p,0⟩ : Run (F α))) a
theorem tree_ok (a : F α) : (tree a).out = a := by
  unfold tree; rw [renamed _ id (fun _ => rfl),IPC.rename_id]
theorem tree_cost (a : F α) : (tree a).steps ≤ 16*a.len :=
  expansion _ (c:=0) (fun _ => Nat.le_refl _) _

variable [DecidableEq α]
def index (l : List α) (x : α) : Run (F Nat) :=
  let v := lookup x l
  ⟨atom v.out.2,v.steps+8⟩

theorem find_eq (x : α) (l : List α) : l.idxOf x = Writer.find x l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases h : x = y
    · simp [Writer.find,List.idxOf_cons,h]
    · have t : (y == x) = false := by simp [Ne.symm h]
      simp [Writer.find,List.idxOf_cons,h,t,ih]

/-- First renumbering. This is distinct from the final binary writer. -/
def number (a : F α) : Run (F Nat) :=
  let l := collect a []
  let b := expand (index l.out) a
  ⟨b.out,l.steps+b.steps⟩
theorem number_ok (a : F α) : (number a).out = Writer.number a := by
  unfold number; dsimp only
  apply renamed
  intro x; simp [index,(collected a []).1,vars_names,(lookup_ok ..).1,find_eq]
def numberCost (n : Nat) := 12*n+(16+(12*n+2+8))*n
theorem number_bound {a : F α} {n} (e : a.len ≤ n) : (number a).steps ≤ numberCost n := by
  unfold number; dsimp only
  rw [(collected a []).2]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ e)
  apply Nat.le_trans (expansion _ (c:=12*n+2+8) _ a) (Nat.mul_le_mul_left _ e)
  intro x
  have t : (collect a []).out.length ≤ n := by
    rw [(collected a []).1,List.append_nil]; exact Nat.le_trans (var_bound _) e
  exact Nat.add_le_add_right (Nat.le_trans (lookup_ok ..).2
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ t) _)) _
end IK.Print
