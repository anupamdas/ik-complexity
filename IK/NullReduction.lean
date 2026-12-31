import IK.NullEmit
import IK.SelectorPrintBase
/-!
Assembly of the expanded square and correctness of the resulting
many-one map at modal depth zero.
-/
namespace IK.Zero
open Resource Resource.Stack Resource.Stack.Code Dict Emit F Select Tile
variable {X γ Q σ : Type} [DecidableEq γ] {e : X → Word} {c : γ → Word}
  {S : X → Square γ} {m : X → Nat}

theorem emit_square (u : ∀ a b, c a = c b → a = b)
    (p : N e (fun x => entries (m x)))
    (h : Tree e (Emit.ident (badge c))
      (fun x => (template ((S x).game (m x)) (m x + m x)).rename emit)) :
    W e (fun x => Writer.print (square (S x) (m x))) := by
  let t (x : X) := template ((S x).game (m x)) (m x + m x)
  have f := expansion (a:=t) (c:=badge c) p h
  exact (f.arr (Tree.const (atom .start))).output (badge_unique u)

variable (D : Device Q σ) (v : Bool)
theorem unary_size (k) :
    N (id : Word → Word) (fun w => narrow (D.chosen v) k w.length) :=
  ⟨_,narrow_code (D.chosen v) k,fun _ => rfl⟩
theorem unary_count (k) :
    N (id : Word → Word) (fun w => entries (narrow (D.chosen v) k w.length)) :=
  ⟨_,count_code (D.chosen v) k,fun _ => rfl⟩

variable [DecidableEq Q] [DecidableEq σ]
theorem reduction {L : Binary} {p} (a : D.Space L p) (h : Polynomial p)
    (t : ∀ k, W id (fun w => Writer.print (direct D v k w))) :
    ManyOne 0 L (Input.Fragment v 0) := by
  obtain ⟨k,u⟩ := decision D v a h
  obtain ⟨f,g,z⟩ := t k
  apply many_one g.stack
  intro w
  obtain ⟨q,b⟩ := u w
  have e : f w = Writer.print (direct D v k w) := z w
  rw [e]
  exact (Writer.printed .k v 0 _ (Nat.le_of_eq q)).trans b
end IK.Zero
