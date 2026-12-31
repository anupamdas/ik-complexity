import IK.ArenaCheck
import IK.Certify
namespace IK.Arena.Program
open Resource Resource.Scan Resource.Stack Resource.Stack.Code Matrix
attribute [local irreducible] left right
variable {w s t : Word → Word} {n i x y c : Word → Nat}
theorem capacity (a : PN n) (l) : PN (fun z => cap (n z) l) := by
  induction l with
  | zero => exact a
  | succ l ih => exact (ih.mul a).add a

theorem dimension (a : PN n) (d) : PN (fun z => Arena.width (n z) d) :=
  (capacity a d).mul (a.add (PN.const 1))
theorem count (a : PN n) (d) : PN (fun z => questions (n z) d) :=
  ((PN.const (d+1)).mul (capacity a d)).mul a
theorem address (a : PN n) (b : PN x) (h : PN i) (d l) :
    PN (fun z => query (n z) d l (x z) (i z)) :=
  ((((PN.const l).mul (capacity a d)).add b).mul a).add h
theorem next (a : PN n) (b : PN x) (h : PN i) :
    PN (fun z => node (n z) (x z) (i z)) :=
  (((b.add (PN.const 1)).mul a).add h)
theorem live (a : PN n) (b : Poly s) (h : PN x) :
    PD (fun z => active (n z) (s z) (x z)) :=
  PD.bit b ((h.mul (a.add (PN.const 1))).add a) true
theorem label (a : PN n) (b : Poly s) (h : PN x) (k : PN i) :
    PD (fun z => mark (n z) (s z) (x z) (i z)) :=
  PD.bit b ((h.mul (a.add (PN.const 1))).add k) true

theorem rel (h : Poly w) (a : PN i) (r) :
    PD (fun z => relevant (w z) r (i z)) :=
  (PD.eq ((part h a).compose (poly_within r)) (Realizes.const [])).not

macro "bundle" : tactic =>
  `(tactic| with_reducible repeat' first
    | assumption | apply PD.and | apply PD.or | apply PD.iff | apply PD.ex | apply PD.all
    | apply PD.not | apply PD.imp | apply live | apply label | apply rel | apply starts
    | apply Matrix.tag | apply PD.eq | apply part | apply second | apply firstChild | apply PN.length
    | apply PN.eq | apply PN.lt | apply next | apply address | apply capacity
    | exact rightPoly | (apply downN; assumption) | (apply downW; first | assumption | exact rightPoly)
    | (apply downN2; assumption) | (apply downW2; first | assumption | exact rightPoly)
    | (apply downN3; assumption) | (apply downW3; first | assumption | exact rightPoly)
    | exact PN.const _)

theorem arcs (a : PN n) (b : Poly s) (h : PN x) (k : PN y) :
    PD (fun z => arc (n z) (s z) (x z) (y z)) := by
  unfold arc; bundle

theorem reachable (a : PN n) (b : Poly s) (h : PN x) (l) :
    PD (fun z => reach (n z) (s z) l (x z)) := by
  induction l generalizing n s x with
  | zero => exact (h.lt a).and (live a b h)
  | succ l ih =>
    simp only [reach]
    apply PD.ex (capacity a l)
    exact (ih (downN a) (downW b) (PN.length rightPoly)).and
      (arcs (downN a) (downW b) (PN.length rightPoly) (downN h))

theorem inclusion (u : Poly w) (a : PN n) (b : Poly s) (g : Poly t) (h : PN x) (k : PN y) :
    PD (fun z => labels (w z) (n z) (s z) (t z) (x z) (y z)) := by
  unfold labels; bundle

theorem compare (u : Poly w) (a : PN n) (b : Poly s) (g : Poly t) (h : PN x) (k : PN y) (r) :
    PD (fun z => dominates (w z) (n z) (s z) (t z) r (x z) (y z)) := by
  induction r generalizing w n s t x y with
  | zero => exact inclusion u a b g h k
  | succ r ih =>
    simp only [dominates]
    apply PD.and (inclusion u a b g h k)
    apply PD.all a
    apply PD.imp (live (downN a) (downW b) (next (downN a) (downN h) (PN.length rightPoly)))
    apply PD.ex (downN a)
    apply PD.and (live (downN2 a) (downW2 g) (next (downN2 a) (downN2 k) (PN.length rightPoly)))
    exact ih (downW2 u) (downN2 a) (downW2 b) (downW2 g)
      (next (downN2 a) (downN2 h) (PN.length (downW rightPoly)))
      (next (downN2 a) (downN2 k) (PN.length rightPoly))

theorem paths (u : Poly w) (a : PN n) (b : Poly s) (g : Poly t) (h : PN x) (k : PN y) (l r) :
    PD (fun z => travel (w z) (n z) (s z) (t z) l r (x z) (y z)) := by
  induction l generalizing w n s t x y r with
  | zero => exact compare u a b g h k r
  | succ l ih =>
    simp only [travel]
    apply PD.and (compare u a b g h k r)
    apply PD.ex (capacity a l)
    apply PD.and (arcs (downN a) (downW b) (PN.length rightPoly) (downN h))
    apply PD.ex (capacity (downN a) l)
    apply PD.and (arcs (downN2 a) (downW2 g) (PN.length rightPoly) (downN2 k))
    exact ih (downW2 u) (downN2 a) (downW2 b) (downW2 g)
      (PN.length (downW rightPoly)) (PN.length rightPoly) (r+1)

theorem agree (u : Poly w) (a : PN n) (b : Poly s) (h : PN x) :
    PD (fun z => coherent (w z) (n z) (s z) (x z)) := by
  unfold coherent; bundle

set_option maxHeartbeats 800000 in
theorem sound (u : Poly w) (a : PN n) (b : Poly s) (h : PN x) (k : PN i) :
    PD (fun z => localAt (w z) (n z) (s z) (x z) (i z)) := by
  unfold localAt; bundle
theorem witness (u : Poly w) (a : PN n) (b : Poly s) (h : PN x) (k : PN i) :
    PD (fun z => hit (w z) (n z) (s z) (x z) (i z)) := by
  unfold hit; bundle
theorem need (u : Poly w) (a : PN n) (b : Poly s) (h : PN x) (k : PN i) :
    PD (fun z => demand (w z) (n z) (s z) (x z) (i z)) := by
  unfold demand; bundle

macro "verify_bundle" : tactic =>
  `(tactic| with_reducible repeat' first
    | apply PD.and | apply PD.all | apply PD.imp | apply PD.ex | apply reachable
    | apply agree | apply sound | apply witness | apply need | apply paths
    | bundle; done)

theorem one (u : Poly w) (a : PN n) (b : Poly s) (l r) :
    PD (fun z => checkLevel (w z) (n z) (s z) l r) := by
  unfold checkLevel; verify_bundle

theorem answer (u : Poly w) (a : PN n) (b : Poly s) (k : PN c) (g : Poly t) (d l r) :
    PD (fun z => answers (w z) (n z) d (s z) (c z) (t z) l r) := by
  unfold answers; verify_bundle

theorem valid (u : Poly w) (a : PN n) (b : Poly s) (d l) :
    PD (fun z => checks (w z) (n z) (s z) d l) := by
  induction d generalizing l with
  | zero => exact one u a b l 0
  | succ d ih => exact (one u a b l (d+1)).and (ih (l+1))

theorem responses_cost (u : Poly w) (a : PN n) (b : Poly s) (k : PN c) (g : Poly t) (d r l) :
    PD (fun z => responses (w z) (n z) d (s z) (c z) (t z) r l) := by
  induction r generalizing l with
  | zero => exact answer u a b k g d l 0
  | succ r ih => exact (answer u a b k g d l (r+1)).and (ih (l+1))

theorem first (u : Poly w) (a : PN n) (b : Poly s) (d) :
    PD (fun z => initial (w z) (n z) d (s z)) := by
  unfold initial
  apply PD.and (PD.eq (u.compose poly_well) (Realizes.const [])).not
  apply PD.and (PD.eq (u.compose (poly_within d)) (Realizes.const [])).not
  bundle
end IK.Arena.Program
