import IK.ProofMixed
/-! Substitutions of pure formulas, including the two fresh tuples
used in a step of the restoration argument. -/
namespace IK.Lifting
open F IPC Types Round
variable {α β γ : Type} {K L : Frame} {x y : K.W} {S : List (F α)}
  {A B C : Tuple K α} {P : Pitts (F α)} {s t : Nat} {a : F α}

abbrev Map (α β : Type) := α → Pure β
abbrev Change (α : Type) := Map (F α) (F α)

def put (f : Map α β) : F α → F β
  | atom i => (f i).val
  | bot => bot
  | conj a b => conj (put f a) (put f b)
  | disj a b => disj (put f a) (put f b)
  | impl a b => impl (put f a) (put f b)
  | box _ | dia _ => bot

theorem put_md (f : Map α β) (a : F α) : (put f a).md = 0 := by
  induction a with
  | atom i => exact (f i).property
  | _ => simp_all [put,md]

def Val.inst (A : Val K β) (f : Map α β) : Val K α :=
  ⟨fun i x => A.atF (f i).val x,fun l => A.model.persist _ l⟩

theorem put_at (A : Val K β) (f : Map α β) (a : F α) (z : a.md = 0) (x) :
    A.atF (put f a) x ↔ (A.inst f).atF a x := by
  induction a generalizing x with
  | atom | bot => exact Iff.rfl
  | box | dia => simp [md] at z
  | conj a b i j | disj a b i j | impl a b i j =>
    simp only [md] at z
    first
    | exact and_congr (i (by omega) x) (j (by omega) x)
    | exact or_congr (i (by omega) x) (j (by omega) x)
    | exact forall_congr' fun y => imp_congr Iff.rfl
        (imp_congr (i (by omega) y) (j (by omega) y))

theorem Val.inst_pull (A : Val K β) (f : Map α β) (p : Cover L K) :
    (A.inst f).pull p = (A.pull p).inst f :=
  Val.ext fun i x => (A.lift p _ (f i).property x).symm

def replaceOrd (B U : Tuple K α) : Tuple K α where
  v a := match a with
    | .atom _ => U.v a
    | _ => B.v a
  mono := by intro a x y l; cases a <;> first | exact U.mono l | exact B.mono l

def pick (f : Map (F α) β) (g : Map (F α) β) : Map (F α) β
  | .atom i => g (.atom i)
  | a => f a

theorem pick_at (V : Val K β) (f g : Map (F α) β) :
    V.inst (pick f g) = replaceOrd (V.inst f) (V.inst g) :=
  Val.ext (by intro i w; cases i <;> exact Iff.rfl)

def pairMap (f : Map α γ) (g : Map β γ) : Map (α ⊕ β) γ := Sum.elim f g

theorem pair_at (V : Val K γ) (f : Map α γ) (g : Map β γ) :
    V.inst (pairMap f g) = (V.inst f).pair (V.inst g) :=
  Val.ext (by rintro (i|i) w <;> exact Iff.rfl)

def varMap (f : α → β) : Map α β := fun a => ⟨atom (f a),rfl⟩

def before (f : Map α β) (g : Map β γ) : Map α γ :=
  fun i => ⟨put g (f i).val,put_md ..⟩

theorem before_at (V : Val K γ) (f : Map α β) (g : Map β γ) :
    V.inst (before f g) = (V.inst g).inst f :=
  Val.ext fun i w => put_at V g _ (f i).property w

def ordRule : F α → F (Both α)
  | box a => impl (leftF (atom (box a))) (rightF (atom (box a)))
  | dia a => impl (rightF (atom (dia a))) (leftF (atom (dia a)))
  | _ => top

def ordF (S : List (F α)) := meet (S.map ordRule)

theorem ord_md (S : List (F α)) : (ordF S).md = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply meet_depth
  intro u m
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
  cases a <;> exact Nat.le_refl _

theorem ord_at : (A.pair B).atF (ordF S) x ↔ Mixed S A B x := by
  constructor
  · intro h
    have g (a) (m : a ∈ S) : (A.pair B).atF (ordRule a) x :=
      (meet_sat ..).mp h _ (List.mem_map_of_mem m)
    exact mixed (fun y l _ m => g _ m y l) (fun y l _ m => g _ m y l)
  · intro h
    apply (meet_sat ..).mpr
    intro f q
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp q
    cases c with
    | box => exact fun _ l => (h.more l).bx m
    | dia => exact fun _ l => (h.more l).dm m
    | _ => exact (A.pair B).model.always

theorem Mixed.sameStage (h : Mixed S A B x) (g : Mixed S B A x)
    (e : Stage P S s A x) : Stage P S s B x :=
  stage (fun _ l _ k _ m u => (h.more k).bx m ((e.more k).bx l m ((g.more k).up u)))
    (fun _ l _ k _ m u => (g.more k).down ((e.more k).dm l m ((h.more k).dm m u)))

theorem replaceStage (e : Stage P S s A x) (B : Tuple K α) :
    Stage P S s (replaceOrd A B) x :=
  Mixed.sameStage (A:=A) (mixed (fun _ _ _ _ => id) (fun _ _ _ _ => id))
    (mixed (fun _ _ _ _ => id) (fun _ _ _ _ => id)) e

theorem replaceEdge (e : Edge S A B x) : Edge S A (replaceOrd B B) x := by
  rwa [show replaceOrd B B = B from Val.ext (by intro i w; cases i <;> exact Iff.rfl)]

/-- A universally quantified edge test with only the ordinary target
letters refreshed, stated using the open-map interpretation. -/
def AllOrd (S : List (F α)) (A B : Tuple K α) (x : K.W) (a : F α) :=
  ∀ (L : Frame) (p : Cover L K) (y : L.W), K.le x (p.π y) → ∀ u : Tuple L α,
    Edge S (A.pull p) (replaceOrd (B.pull p) u) y →
    (replaceOrd (B.pull p) u).atF (sharp a) y

def SomeOrd (S : List (F α)) (A B : Tuple K α) (x : K.W) (a : F α) :=
  ∃ (L : Frame) (p : Cover L K) (y : L.W) (u : Tuple L α), p.π y = x ∧
    Edge S (A.pull p) (replaceOrd (B.pull p) u) y ∧
    (replaceOrd (B.pull p) u).atF (sharp a) y

def ident (K : Frame) : Cover K K := ⟨id,fun l => l,fun {_ x} l => ⟨x,l,rfl⟩⟩

theorem AllOrd.use (h : AllOrd S A B x a) (e : Edge S A B x) : B.atF (sharp a) x := by
  have t := h K (ident K) x (K.refl _) B (replaceEdge e)
  change (replaceOrd B B).atF _ _ at t
  rwa [show replaceOrd B B = B from Val.ext (by intro i w; cases i <;> exact Iff.rfl)] at t

theorem someOrd (e : Edge S A B x) (g : B.atF (sharp a) x) : SomeOrd S A B x a := by
  refine ⟨_,ident K,x,B,rfl,replaceEdge e,?_⟩
  change (replaceOrd B B).atF _ _
  rwa [show replaceOrd B B = B from Val.ext (by intro i w; cases i <;> exact Iff.rfl)]

end IK.Lifting
