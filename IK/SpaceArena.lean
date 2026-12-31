import IK.SpaceQuantify
import IK.ArenaGame
/-!
A stack interpreter for the alternating game. Each suspended call
contains only a remaining depth, the current bundle, a unary challenge
index and a binary reply index. The return instruction either advances
to the next challenge or increments the reply index.
-/
namespace IK.Resource.Stack.Code.DFS
open Classical ProbeWord
noncomputable section

structure Rules where
  B : Word → Nat
  Q : Word → Nat
  ok : Word → Word → Nat → Prop
  done : Word → Word → Nat → Prop
  reply : Word → Word → Nat → Word → Prop

structure Ready (G : Rules) : Prop where
  B : PN G.B
  Q : PN G.Q
  ok : ∀ {w s i}, Poly w → Poly s → PN i → SD (fun x => G.ok (w x) (s x) (i x))
  done : ∀ {w s i}, Poly w → Poly s → PN i → SD (fun x => G.done (w x) (s x) (i x))
  reply : ∀ {w s i t}, Poly w → Poly s → PN i → Poly t →
    SD (fun x => G.reply (w x) (s x) (i x) (t x))

def data (k s i j : Word) := pair k (pair s (pair i j))
def depth (a : Word) := left a
def bundle (a : Word) := left (right a)
def challenge (a : Word) := left (right (right a))
def replyIndex (a : Word) := right (right (right a))

def invoke (w a z : Word) := true :: pair [true] (pair w (pair a z))
def send (w v z : Word) := true :: pair [] (pair w (pair v z))
def select (P : Prop) (x y : Word) := if P then x else y

variable (G : Rules)

def descend (w a z : Word) :=
  if depth a = [] then send w [] z else
  select ((challenge a).length = G.Q w) (send w [true] z)
    (select ((replyIndex a).length ≤ G.B w)
      (invoke w (data (depth a).tail (fill (replyIndex a) (G.B w)) [] []) (pair a z))
      (send w [] z))

def combine (w a v : Word) :=
  G.ok w (bundle a) (challenge a).length ∧
  (G.done w (bundle a) (challenge a).length ∨
    G.reply w (bundle a) (challenge a).length (fill (replyIndex a) (G.B w)) ∧ v ≠ [])

def resume (w v z : Word) :=
  if z = [] then false :: v else
  let a := left z
  let next := select (combine G w a v)
    (data (depth a) (bundle a) (true::challenge a) [])
    (data (depth a) (bundle a) (challenge a) (Index.step (replyIndex a)))
  invoke w next (right z)

def step (x : Word) :=
  let w := left (right x)
  let a := left (right (right x))
  let z := right (right (right x))
  if left x = [] then resume G w a z else descend G w a z

section Cost
variable {G} {k w a i j s z v : Word → Word}

theorem data_cost (h : Poly k) (p : Poly s) (q : Poly i) (u : Poly j) :
    Poly (fun x => data (k x) (s x) (i x) (j x)) := h.pairOf (p.pairOf (q.pairOf u))

theorem send_cost (h : Poly w) (p : Poly a) (q : Poly z) :
    SP (fun x => send (w x) (a x) (z x)) :=
  (((Realizes.const []).pairOf (h.pairOf (p.pairOf q))).cons true).space

theorem invoke_cost (h : Poly w) (p : SP a) (q : Poly z) :
    SP (fun x => invoke (w x) (a x) (z x)) :=
  (InSpace.const [true]).append
    ((InSpace.const [true]).pairOf (h.space.pairOf (p.pairOf q.space)))

theorem descend_cost (g : Ready G) (h : Poly w) (p : Poly a) (q : Poly z) :
    SP (fun x => descend G (w x) (a x) (z x)) := by
  have b : PN (fun x => G.B (w x)) := h.compose g.B
  have c : PN (fun x => G.Q (w x)) := h.compose g.Q
  have d := send_cost h (Realizes.const []) q
  have y := data_cost p.fst.tail (fill_cost p.snd.snd.snd b)
    (Realizes.const []) (Realizes.const [])
  exact p.fst.space.ifNil d (((PN.length p.snd.snd.fst).eq c).space.branch
    (send_cost h (Realizes.const [true]) q)
    (((PN.length p.snd.snd.snd).le b).space.branch (invoke_cost h y.space (p.pairOf q)) d))

theorem combine_cost (g : Ready G) (h : Poly w) (p : Poly a) (u : Poly v) :
    SD (fun x => combine G (w x) (a x) (v x)) := by
  have b : PN (fun x => G.B (w x)) := h.compose g.B
  have f := PN.length p.snd.snd.fst
  exact (g.ok h p.snd.fst f).and ((g.done h p.snd.fst f).or
    ((g.reply h p.snd.fst f (fill_cost p.snd.snd.snd b)).and
      (PD.eq u (Realizes.const [])).not.space))

theorem resume_cost (g : Ready G) (h : Poly w) (p : Poly v) (q : Poly z) :
    SP (fun x => resume G (w x) (v x) (z x)) := by
  have d := q.fst
  have y := data_cost d.fst d.snd.fst (d.snd.snd.fst.cons true) (Realizes.const [])
  have r := data_cost d.fst d.snd.fst d.snd.snd.fst (d.snd.snd.snd.compose Index.cost)
  exact q.space.ifNil (p.cons false).space (invoke_cost h
    ((combine_cost g h d p).branch y.space r.space) q.snd)

theorem step_cost (g : Ready G) : SP (step G) := by
  have a : Poly id := Realizes.identity
  exact a.fst.space.ifNil (resume_cost g a.snd.fst a.snd.snd.fst a.snd.snd.snd)
    (descend_cost g a.snd.fst a.snd.snd.fst a.snd.snd.snd)
end Cost
end
end IK.Resource.Stack.Code.DFS
