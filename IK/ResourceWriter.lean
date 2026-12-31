import IK.ResourceGrid
/-!
Convert formulas over arbitrary decidable names into the binary input
language. The dictionary is the preorder list of atom occurrences.
Lookup is linear and uses no hashing. The conversion preserves all
three notions of validity, also when the dictionary is empty.
-/
namespace IK.Resource.Writer
open F IPC Input Stack
variable {α : Type}

def names : F α → List α
 | .atom x => [x]
 | .bot => []
 | .conj a b | .disj a b | .impl a b => names a ++ names b
 | .box a | .dia a => names a

theorem count (a : F α) : (names a).length ≤ a.len := by
  induction a <;> simp only [names,len,List.length_append,List.length_cons,List.length_nil] <;> omega

variable [DecidableEq α]

def find (x : α) : List α → Nat
 | [] => 0
 | y::l => if x = y then 0 else find x l + 1

theorem find_at {x : α} {l : List α} (e : x ∈ l) : l[find x l]? = some x := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    rw [find]; split
    · next h => rw [h]; rfl
    · next h => exact ih ((List.mem_cons.mp e).resolve_left h)

theorem find_le (x : α) (l : List α) : find x l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons y l ih => simp only [find,List.length_cons]; split <;> omega

def number (a : F α) := a.rename (fun x => find x (names a))
def print (a : F α) := bits (number a)

def back (M : Model α) (l : List α) : Model Nat :=
  {M with
    V := fun i w => ∃ a : α, l[i]? = some a ∧ M.V a w
    mono := by
      rintro i x y h ⟨a,e,t⟩
      exact ⟨a,e,M.mono h t⟩}

theorem recovered (M : Model α) (l : List α) (a : F α) (e : names a ⊆ l) (w : M.W) :
    (back M l).sat (a.rename (fun x => find x l)) w ↔ M.sat a w := by
  induction a generalizing w with
  | atom x =>
    change (∃ z, l[find x l]? = some z ∧ M.V z w) ↔ M.V x w
    rw [find_at (e (show x ∈ names (.atom x) from List.mem_cons_self))]
    simp
  | bot => exact Iff.rfl
  | box a h =>
    exact forall_congr' fun _ => imp_congr Iff.rfl
      (forall_congr' fun _ => imp_congr Iff.rfl (h e _))
  | dia a h => exact exists_congr fun _ => and_congr Iff.rfl (h e _)
  | conj a b i j | disj a b i j | impl a b i j =>
    have p : names a ⊆ l := fun _ h => e (List.mem_append.mpr (.inl h))
    have q : names b ⊆ l := fun _ h => e (List.mem_append.mpr (.inr h))
    first
    | exact and_congr (i p w) (j q w)
    | exact or_congr (i p w) (j q w)
    | exact forall_congr' fun _ => imp_congr Iff.rfl (imp_congr (i p _) (j q _))

theorem valid (L) (a : F α) : Valid L (number a) ↔ Valid L a := by
  constructor
  · intro h M g x
    exact (recovered M (names a) a (fun _ z => z) x).mp (h (back M (names a)) (by cases L <;> exact g) x)
  · intro h M g x
    exact (rename_sat ..).mpr (h (view M (fun x => find x (names a))) (by cases L <;> exact g) x)

theorem depth (a : F α) : (number a).md = a.md := md_rename .. 

/-- All encoded binary fragments use the same domain convention. -/
def Target (L : Logic) (v : Bool) (d : Nat) (s : Word) :=
  ∃ a : Formula, bits a = s ∧ a.md ≤ d ∧ (Valid L a ↔ v = true)

theorem printed (L v d) (a : F α) (h : a.md ≤ d) :
    Target L v d (print a) ↔ (Valid L a ↔ v = true) := by
  constructor
  · rintro ⟨c,e,_,t⟩
    obtain rfl := unique.mp e
    exact (valid _ _).symm.trans t
  · intro t
    exact ⟨number a,rfl,Nat.le_trans (Nat.le_of_eq (depth a)) h,(valid _ _).trans t⟩

theorem all_printed (v) (a : F α) : Language v (print a) ↔ (Valid .k a ↔ v = true) := by
  constructor
  · rintro ⟨c,e,t⟩
    obtain rfl := unique.mp e
    exact (valid _ _).symm.trans t
  · intro t
    exact ⟨number a,rfl,(valid _ _).trans t⟩

/-- Count a traversal, one linear dictionary scan per atom, and
digit emission. One comparison costs at most c bit operations.
The input occurrence list can be written by a single preorder pass. -/
def charge (l : List α) (c : Nat) : F α → Nat
 | .atom x => (find x l + 1)*(c+1)+(digits (find x l)).length+4
 | .bot => 4
 | .conj a b | .disj a b | .impl a b => 4+charge l c a+charge l c b
 | .box a | .dia a => 4+charge l c a

def fee (a : F α) (c : Nat) := a.len+charge (names a) c a
def allowance (n c : Nat) := (n+1)*(c+1)+(2*n+1)+4
def budget (n c : Nat) := n+allowance n c*n

theorem length (a : F α) (l : List α) (c : Nat) :
    (bits (a.rename (fun x => find x l))).length ≤ charge l c a := by
  induction a <;> simp only [bits,charge,rename,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem charge_le (a : F α) (l : List α) (c n) (e : l.length ≤ n) :
    charge l c a ≤ allowance n c * a.len := by
  have t : 4 ≤ allowance n c := Nat.le_add_left _ _
  induction a with
  | atom x =>
    have u := Nat.le_trans (find_le x l) e
    have d := digit_bound n (Nat.lt_of_le_of_lt u Nat.lt_two_pow_self)
    simp only [len,charge,Nat.mul_one,allowance]
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ u)) d) _
  | _ => simp only [charge,len,Nat.mul_add,Nat.mul_one]; omega

theorem fee_bound {a : F α} {c n w} (e : a.len ≤ n) (u : c ≤ w) :
    (print a).length ≤ fee a c ∧ fee a c ≤ budget n w := by
  refine ⟨Nat.le_trans (length a (names a) c) (Nat.le_add_left _ _),Nat.add_le_add e ?_⟩
  apply Nat.le_trans (charge_le a (names a) c n (Nat.le_trans (count _) e))
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ u)) _) _) e

omit [DecidableEq α] in
theorem budget_poly {f g} (a : Polynomial f) (b : Polynomial g) :
    Polynomial (fun n => budget (f n) (g n)) := by
  unfold budget allowance
  repeat' first | exact a | exact b | exact Polynomial.const _ | apply Polynomial.add | apply Polynomial.mul
end IK.Resource.Writer
