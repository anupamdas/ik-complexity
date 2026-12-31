import IK.EmitChain
import IK.SpaceIK
import IK.TowerDecision
import IK.TransduceBoard
/-! Reduction from the language of a machine to the IK languages
on binary strings. The packet holds the two unary parameters and
the input. The first field is always polynomially long. -/
namespace IK.Emit
open Resource Resource.Stack Resource.Stack.Code Dict Classical Select Rank Tile Transduce
open Machine Profiles

def Prints : Prop := ∀ {X γ : Type} [DecidableEq γ] {e : X → Word} {c : γ → Word}
    {G : X → Square γ} {m d : X → Nat},
    Mid.Tables e c G → N e m → N e d →
      W e (fun x => Writer.print (Board.emit (G x) (m x) (d x)))

theorem W.run {i} {e f : Word → Word} (h : W e f) (p : Realizes i e) :
    Realizes i f := by
  obtain ⟨_,u,x⟩ := h
  exact (p.compose u).congr x

variable {Q σ : Type} [DecidableEq Q] [DecidableEq σ] (M : Device Q σ) (v : Bool)
  {L : Resource.Binary} {k d : Nat} {r : Nat → Nat}

theorem run (p : Prints) {i} (h : Realizes i (prepare M v k r)) :
    Realizes i (Board.compiler.direct M v k r) := by
  let e := prepare M v k r
  have x : W e id := ⟨_,components.2.2.1,fun _ => (components.2.2.2 ..).2.2⟩
  have y : N e (fun w => M.parameter v k w.length) :=
    ⟨_,components.1,fun _ => (components.2.2.2 ..).1⟩
  have z : N e (fun w => r w.length) := ⟨_,components.2.1,fun _ => (components.2.2.2 ..).2.1⟩
  exact (p (Mid.board M v x) y z).run h

theorem fixed_map (p : Prints) (g : M.generates v L k (fun _ => d)) :
    ∃ f, Poly f ∧ ∀ w, Input.Fragment v (d+1) (f w) ↔ L w :=
  ⟨_,run M v p (fixed_prepare M v k d),Board.compiler.fragment M v k d g⟩

theorem uniform_map (p : Prints) (g : M.generates v L 0 (fun n => tower (TM.power k n) d)) :
    ∃ f, Realizes d f ∧ ∀ w, Input.Language v (f w) ↔ L w :=
  ⟨_,run M v p (uniform_prepare M v 0 k d),Board.compiler.lower M v 0 _ g⟩

def Fast (L K : Resource.Binary) := ∃ f, Poly f ∧ ∀ w, K (f w) ↔ L w
def Elementary (L K : Resource.Binary) := ∃ i f, Realizes i f ∧ ∀ w, K (f w) ↔ L w

theorem Fast.cost {K} (p : Fast L K) : ManyOne 0 L K := by
  obtain ⟨_,h,t⟩ := p; exact many_one h.stack t
theorem Elementary.cost {K} (p : Elementary L K) : ElementaryReduction L K := by
  obtain ⟨i,_,h,t⟩ := p; exact ⟨i,many_one h.stack t⟩
theorem Fast.thenDo {K H} (p : Fast L K) (q : Fast K H) : Fast L H := by
  obtain ⟨_,h,t⟩ := p; obtain ⟨_,e,g⟩ := q
  exact ⟨_,h.compose e,fun w => (g _).trans (t w)⟩
theorem Elementary.thenDo {K H} (p : Elementary L K) (q : Fast K H) : Elementary L H := by
  obtain ⟨i,_,h,t⟩ := p; obtain ⟨_,e,g⟩ := q
  exact ⟨i,_,h.compose e,fun w => (g _).trans (t w)⟩

theorem positive (p : Prints) (a : ExponentialSpace (d+1) L) :
    Fast L (Input.Fragment v (d+1)) := by
  obtain ⟨_,t,Q,σ,q,z,D,g⟩ := a
  letI : DecidableEq Q := q
  letI : DecidableEq σ := z
  obtain ⟨_,w⟩ := D.fixed v g t
  exact fixed_map D v p w

theorem arbitrary (p : Prints) (a : TowerTime L) :
    Elementary L (Input.Language v) := by
  obtain ⟨d,_,t,Q,σ,q,z,D,g⟩ := a
  letI : DecidableEq Q := q
  letI : DecidableEq σ := z
  obtain ⟨_,w⟩ := D.uniform v g t
  exact ⟨d,uniform_map D v p w⟩
end IK.Emit
