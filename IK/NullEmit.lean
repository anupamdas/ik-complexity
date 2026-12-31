import IK.NullWidth
/-!
Expanding the selector by a print-time substitution. Each bit test
outside the significant digits of the instance index reads false.
No numerical atom labels are fixed until dictionary rendering.
-/
namespace IK.Zero
open Resource Resource.Stack Resource.Stack.Code Dict Emit F Select
open Rank (sub)
variable {X α γ : Type} {e : X → Word} {c : α → Word} {m : X → Nat}

def literal (w : Nat) : Var α → F α
 | .data a => atom a
 | .bit i b => if w.testBit i = b then top else bot
 | .level _ | .cost _ => bot

theorem literal_sub {n : Nat} (w : Nat) (a : F (Sym α n)) :
    sub (literal w) (a.rename emit) = sub (literalAt w) a := by
  induction a with
  | atom a => cases a <;> rfl
  | _ => simp only [sub,rename, *]

def matchesBit (w i : Word) :=
  ((Index.word w.length)[i.tail.length]? = some true ↔ i[0]? = some true)

theorem matches_cost : BinaryPoly (fun w i => flag (matchesBit w i)) := by
  have t : Poly id := Realizes.identity
  exact (PD.bit (t.fst.compose Index.produce) (PN.length t.snd.tail) true).iff
    (PD.bit t.snd (PN.const 0) true)

theorem test (n i) (b : Bool) : matchesBit (ones n) (b :: ones i) ↔ n.testBit i = b := by
  simp only [matchesBit,List.tail_cons,length_ones,List.getElem?_cons_zero,Option.some.injEq,index_bit]
  cases b <;> simp

open Classical in
theorem literal_code (p : N e m) :
    Tree (extend e (ident c)) c (fun z => literal (m z.1) z.2) := by
  have a : W (extend e (ident c)) (fun z => ident c z.2) := argument
  have bit := W.two p.weaken a.tail.tail (r:=fun w i => flag (matchesBit w i)) matches_cost
  have t : B (extend e (ident c)) (fun z => matchesBit (ones (m z.1)) (ident c z.2).tail.tail) := bit
  have h := (a.map (Realizes.identity.take (.const [true]))).equals (W.const [true])
  have y := (a.tail.map (Realizes.identity.take (.const [true]))).equals (W.const [true])
  let fail := stream (bot : F α) c
  let pass := stream (top : F α) c
  apply (h.branch (W.const fail) (y.branch (t.branch (W.const pass) (W.const fail))
    ((a.tail.tail.cons true).both (W.const [])))).congr
  rintro ⟨x,v⟩
  cases v with
  | data a => simp [ident,literal,token]
  | bit i b =>
    simp only [ident,List.length_cons,List.length_nil,List.take_succ_cons,List.take_zero,
      List.tail_cons,Bool.false_eq_true,List.cons.injEq,reduceCtorEq,false_and,if_false,if_true,
      test,literal]
    by_cases u : (m x).testBit i = b <;> simp [u,pass,fail]
  | level | cost => simp [ident,fail,literal]

theorem expansion {n : X → Nat} {a : ∀ x, F (Sym α (n x))}
    (p : N e (fun x => 2^(n x)))
    (h : Tree e (ident c) (fun x => (a x).rename emit)) :
    Tree e c (fun x => listAll (a x)) := by
  have y := Tree.subst (a:=fun z : X × Nat => (a z.1).rename emit)
    (k:=c) h.weaken (f:=fun z => literal z.2) (literal_code index)
  have f : Tree (extend e ones) c (fun z => sub (literalAt z.2) (a z.1)) :=
    y.congr (by intro z; exact literal_sub _ _)
  let g := fun x w => sub (literalAt w) (a x)
  exact Tree.each (f:=g) p.range f
end IK.Zero
