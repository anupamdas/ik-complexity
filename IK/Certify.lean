import IK.BinaryGuess
import IK.MatrixCheck
/-! Compiling all the relations of the finite-model checker. -/
namespace IK.Matrix
open Resource Resource.Scan Resource.Stack Resource.Stack.Code

attribute [local irreducible] left right
variable {s w : Word → Word} {n i x y : Word → Nat}
theorem orders (a : PN n) (b : Poly s) (c : PN x) (d : PN y) :
    PD (fun z => le (n z) (s z) (x z) (y z)) :=
  PD.bit b ((c.mul a).add d) true

theorem edges (a : PN n) (b : Poly s) (c : PN x) (d : PN y) :
    PD (fun z => edge (n z) (s z) (x z) (y z)) :=
  PD.bit b (((a.mul a).add (c.mul a)).add d) true

theorem values (a : PN n) (b : Poly s) (c : PN x) (d : PN y) :
    PD (fun z => val (n z) (s z) (x z) (y z)) :=
  PD.bit b (((((PN.const 2).mul a).mul a).add (c.mul a)).add d) true

theorem part (a : Poly w) (b : PN i) : Poly (fun z => partAt (w z) (i z)) :=
  (PN.drop a b).compose first_poly

theorem starts (a : Poly w) (b : PN i) : PD (fun z => start (w z) (i z)) :=
  (PD.eq ((part a b).compose poly_well) (Realizes.const [])).not

theorem tag (a : Poly w) (b : PN i) (t : Word) :
    PD (fun z => tagAt (w z) (i z) = t) :=
  PD.eq (PN.take (PN.drop a b) (PN.const 3)) (Realizes.const t)

theorem second (a : Poly w) (b : PN i) : PN (fun z => sibling (w z) (i z)) :=
  (b.add (PN.const 3)).add (PN.length (part a (b.add (PN.const 3))))

theorem down {P : Word → Prop} (p : PD P) : PD (fun z => P (left z)) :=
  Realizes.identity.fst.compose p
theorem downN (p : PN n) : PN (fun z => n (left z)) := Realizes.identity.fst.compose p
theorem downW (p : Poly w) : Poly (fun z => w (left z)) := Realizes.identity.fst.compose p

theorem rightPoly : Poly right := Realizes.identity.snd
theorem downN2 (p : PN n) : PN (fun z => n (left (left z))) := by with_reducible exact (downN (downN p))
theorem downW2 (p : Poly w) : Poly (fun z => w (left (left z))) := by with_reducible exact (downW (downW p))
theorem downN3 (p : PN n) : PN (fun z => n (left (left (left z)))) := by with_reducible exact (downN (downN (downN p)))
theorem downW3 (p : Poly w) : Poly (fun z => w (left (left (left z)))) := by with_reducible exact (downW (downW (downW p)))
theorem downN4 (p : PN n) : PN (fun z => n (left (left (left (left z))))) := by with_reducible exact (downN (downN (downN (downN p))))
theorem downW4 (p : Poly w) : Poly (fun z => w (left (left (left (left z))))) := by with_reducible exact (downW (downW (downW (downW p))))
theorem downN5 (p : PN n) : PN (fun z => n (left (left (left (left (left z)))))) := by with_reducible exact (downN (downN (downN (downN (downN p)))))
theorem downW5 (p : Poly w) : Poly (fun z => w (left (left (left (left (left z)))))) := by with_reducible exact (downW (downW (downW (downW (downW p)))))


theorem firstChild (a : PN i) : PN (fun z => child (i z)) := a.add (PN.const 3)
macro "bit_check" : tactic =>
  `(tactic| with_reducible repeat' first
    | assumption | apply PD.and | apply PD.or | apply PD.iff | apply PD.ex | apply PD.all
    | apply PD.not | apply PD.imp | apply orders | apply edges | apply values | apply starts
    | apply tag | apply PD.eq | apply part | apply second | apply firstChild | apply PN.length
    | exact rightPoly | (apply downN; first | assumption | exact rightPoly) | (apply downW; first | assumption | exact rightPoly) | (apply downN2; first | assumption | exact rightPoly) | (apply downW2; first | assumption | exact rightPoly) | (apply downN3; first | assumption | exact rightPoly) | (apply downW3; first | assumption | exact rightPoly) | (apply downN4; first | assumption | exact rightPoly) | (apply downW4; first | assumption | exact rightPoly) | (apply downN5; first | assumption | exact rightPoly) | (apply downW5; first | assumption | exact rightPoly)
    | exact PN.const _)

theorem preorder (a : PN n) (b : Poly s) :
    PD (fun z => ordered (n z) (s z)) := by
  unfold ordered; bit_check

theorem zig_cost (a : PN n) (b : Poly s) : PD (fun z => zig (n z) (s z)) := by
  unfold zig; bit_check
theorem zag_cost (a : PN n) (b : Poly s) : PD (fun z => zag (n z) (s z)) := by
  unfold zag; bit_check

theorem persistent_cost (h : Poly w) (a : PN n) (b : Poly s) :
    PD (fun z => persistent (w z) (n z) (s z)) := by
  unfold persistent; bit_check

theorem consistent_cost (h : Poly w) (a : PN n) (b : Poly s) :
    PD (fun z => consistent (w z) (n z) (s z)) := by
  unfold consistent; bit_check

set_option maxHeartbeats 800000 in
theorem row_cost (h : Poly w) (a : PN n) (b : Poly s) (c : PN i) (d : PN x) :
    PD (fun z => row (w z) (n z) (s z) (i z) (x z)) := by
  unfold row; bit_check

theorem equations_cost (h : Poly w) (a : PN n) (b : Poly s) :
    PD (fun z => equations (w z) (n z) (s z)) := by
  unfold equations
  apply PD.all (PN.length h)
  apply PD.imp (starts (downW h) (PN.length rightPoly))
  apply PD.all (downN a)
  exact row_cost (downW2 h) (downN2 a) (downW2 b) (PN.length (downW rightPoly))
    (PN.length rightPoly)

theorem checker (h : Poly w) (a : PN n) (b : Poly s) :
    PD (fun z => good (w z) (n z) (s z)) := by
  unfold good
  apply PD.and (PD.eq (h.compose poly_well) (Realizes.const [])).not
  apply PD.and (preorder a b)
  apply PD.and (zig_cost a b)
  apply PD.and (zag_cost a b)
  apply PD.and (persistent_cost h a b)
  apply PD.and (consistent_cost h a b)
  apply PD.and (equations_cost h a b)
  apply PD.ex a
  exact (values (downN a) (downW b) (PN.const 0) (PN.length rightPoly)).not

theorem solve :
    Realizes 1 (fun z => flag (∃ s : Word,
      s.length = width (right z).length ∧ good (left z) (right z).length s)) := by
  have v := PN.length rightPoly
  apply guess (P:=fun z s => good (left z) (right z).length s)
    (((PN.const 3).mul v).mul v)
  exact checker (downW Realizes.identity.fst) (downN v) rightPoly
end IK.Matrix
