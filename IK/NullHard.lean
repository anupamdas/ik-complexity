import IK.NullRounds
import IK.NullUnroll
import IK.SelectorPrint
/-!
The depth-zero classification, including hardness for every
nonempty set of allowed IPC round budgets. All many-one maps here
have a verified polynomial running time on the binary tape model.
-/
namespace IK.Zero
open Resource Resource.Stack Resource.Stack.Code Emit F Select Tile
variable {Q σ : Type} [DecidableEq Q] [DecidableEq σ] (D : Device Q σ) (v : Bool)

theorem machine (k : Nat) : W id (fun w => Writer.print (direct D v k w)) := by
  have g := Mid.board D v (W.input (id : Word → Word))
  exact emit_square (S:=fun w => D.board v w) (m:=fun w => narrow (D.chosen v) k w.length)
    g.inj (unary_count D v k) (printTemplate g (unary_size D v k))

theorem direct_poly (k : Nat) : Poly (fun w => Writer.print (direct D v k w)) :=
  (machine D v k).run Realizes.identity

theorem fast {L : Resource.Binary} (a : ExponentialSpace 0 L) :
    Fast L (Input.Fragment v 0) := by
  obtain ⟨p,h,Q,σ,a,b,D,t⟩ := a
  letI : DecidableEq Q := a
  letI : DecidableEq σ := b
  obtain ⟨k,u⟩ := decision D v (p:=p) t h
  refine ⟨_,direct_poly D v k,fun w => ?_⟩
  obtain ⟨q,g⟩ := u w
  exact (Writer.printed .k v 0 _ (Nat.le_of_eq q)).trans g

theorem hard : SpaceHard 0 (Input.Fragment v 0) :=
  fun _ a => (fast v a).cost

theorem complete (J : Logic) : SpaceComplete 0 (Writer.Target J v 0) := by
  rw [pure_target]
  exact ⟨Arena.Program.fragment_space _ _,hard v⟩

theorem query_hard (b : Bool) {R : Nat → Prop} {r : Nat} (e : R r) :
    SpaceHard 0 (Classification.lang b v R) := by
  rintro L ⟨p,h,Q,σ,a,b',D,t⟩
  letI : DecidableEq Q := a
  letI : DecidableEq σ := b'
  exact query_reduction D v b (p:=p) t h (direct_poly D v) e

theorem query_complete (b : Bool) :
    SpaceComplete 0 (Classification.lang b v (fun r => r = 0)) :=
  ⟨Transduce.fixed_upper b v 0,query_hard v b (r:=0) rfl⟩
end IK.Zero
