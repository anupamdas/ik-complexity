import IK.ExactIncrement
import IK.ProofResults
/-! An upper bound for the first successful IPC iterate. -/
namespace IK.Exact
open F Select Round P Binary
variable {n r : Nat} {N : Model (F A)} {x y : N.W}

theorem Node.count_root (p : Node n N x r) (hn : 0 < n) (hr : n ≤ r) (m : var N x .machine)
    (s : ¬var N x .escape) : ∃ j, Count n N x j := by
  obtain ⟨y,e,a,t⟩ := p.activation m s
  obtain ⟨j,hj,b⟩ := (p.later e).increment hn hr (N.mono e m) t a
  refine ⟨j,hj,fun i hi => ?_⟩
  obtain ⟨u,l,q,w⟩ := (p.later e).outgoing hn (N.mono e m) t a i
  obtain ⟨c,_,_,f,_⟩ := p.labels hn hr m s i
  have matchB := (p.later (N.trans e l)).agree (N.mono (N.trans e l) m) q w
    (f u (N.trans e l) q (.inr w)) (b i hi u l q (.inr w))
  rw [←matchB]; exact f

theorem Node.bound (hn : 0 < n) (k) (p : Node n N x (n+k))
    (m : var N x .machine) (s : ¬var N x .escape)
    {j} (c : Count n N x j) : j + k + 1 < 2^(2^n) := by
  induction k generalizing x j with
  | zero => exact c.1
  | succ k ih =>
    obtain ⟨u,l,a,t⟩ := p.activation m s
    have q := p.later l
    have mu := N.mono l m
    obtain ⟨v,e,mv,w⟩ := q.next mu t a
    have pv := q.descend e
    obtain ⟨b,hb⟩ := pv.count_root hn (Nat.le_add_right n k) mv w
    have cu : Count n N u j :=
      ⟨c.1,fun i hi y d => c.2 i hi y (N.trans l d)⟩
    have g := q.link hn mu t a e mv cu hb
    have f := ih pv mv w hb
    omega

theorem upper (hn : 0 < n) : Succeeds true (psi n).subs (psi n) (rounds n) := by
  intro N _ u x _ h y l g
  apply Classical.byContradiction
  intro e
  have p : Node n N y (n + last n) := by
    rw [Nat.add_comm]
    exact ⟨N.persist _ l h,g.2.1,g.2.2⟩
  obtain ⟨j,t⟩ := p.count_root hn (by omega) g.1 e
  have z := p.bound hn _ g.1 e t
  unfold last at z; omega

theorem upper_stage (hn : 0 < n) (h : rounds n ≤ r) :
    IPC.Ent (Established.stage true (psi n).subs r) (sharp (psi n)) := by
  apply (Established.unrolling _ _ _ (md_sharp _) _).mpr
  change Succeeds true (psi n).subs (psi n) r
  induction h with
  | refl => exact upper hn
  | step _ ih => exact monotone ih
end IK.Exact
