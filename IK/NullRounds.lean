import IK.NullPure
import IK.NullReduction
/-!
Every budget gives the same answer on a propositional query. This
also gives lower bounds when the set of permitted budgets need not
be an initial interval or closed under increasing the budget.
-/
namespace IK.Zero
open Resource Resource.Stack Resource.Stack.Code Classification IPC Established
variable {Q σ : Type} [DecidableEq Q] [DecidableEq σ] (D : Device Q σ) (v b : Bool)

theorem pure_query (r) {a : F Nat} (e : a.md ≤ 0) :
    Schema.Query b v a r ↔ (Valid .k a ↔ v = true) := by
  unfold Schema.Query stage
  rw [atomized]
  apply iff_congr _ Iff.rfl
  exact ⟨fun h => (depth_zero _ a e).mp (Round.sound h),
    Round.enough b (fun _ z => z) (by omega)⟩

theorem query_reduction {L : Resource.Binary} {p} (a : D.Space L p) (h : Polynomial p)
    (t : ∀ k, Poly (fun w => Writer.print (direct D v k w)))
    {R : Nat → Prop} {r : Nat} (e : R r) : ManyOne 0 L (lang b v R) := by
  obtain ⟨k,u⟩ := decision D v a h
  have g := (Realizes.const (ones r)).append ((t k).cons false)
  apply many_one g.stack
  intro w
  obtain ⟨q,h⟩ := u w
  have d : (Writer.number (direct D v k w)).md ≤ 0 := by rw [Writer.depth,q]; exact Nat.zero_le _
  change lang b v R (Classification.pair r (Writer.number (direct D v k w))) ↔ L w
  rw [encoded _ _ _ _ e (by intro; omega),pure_query _ _ _ d,Writer.valid]
  exact h
end IK.Zero
