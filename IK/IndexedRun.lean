import Std
namespace IK.Indexed
inductive Gate | both | either | same
def Gate.eval : Gate → Bool → Bool → Bool
  | .both, a, b => a && b
  | .either, a, b => a || b
  | .same, a, b => a == b

inductive Op (X : Type)
 | stop (v : Bool)
 | go (x : X)
 | flip (x : X)
 | fork (g : Gate) (x y : X)

variable {X : Type} {step : X → Op X} {x y z : X} {a b : Bool} {g : Gate}
  {h k : Nat} {P Q : Prop}

inductive Eval (step : X → Op X) : X → Nat → Bool → Prop
 | stop {x h a} : step x = .stop a → Eval step x (h+1) a
 | go {x y h a} : step x = .go y → Eval step y h a → Eval step x (h+1) a
 | flip {x y h a} : step x = .flip y → Eval step y h a → Eval step x (h+1) (!a)
 | fork {x y z g h a b} : step x = .fork g y z → Eval step y h a → Eval step z h b →
     Eval step x (h+1) (g.eval a b)
end IK.Indexed
