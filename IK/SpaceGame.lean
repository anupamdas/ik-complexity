import IK.SpaceSearch
/-!
The space theorem for game evaluation. The rules are programs on the
word containing the input and its unary padding. Their space bounds may
depend polynomially on that word. No time clock or bound for the full
search tree appears in the hypotheses.
-/
namespace IK.Resource.Stack.Code
open DFS

theorem DFS.limit_bound {f} (h : Bound 0 f) :
    Bound 0 (fun n => limit (f n) (f n) []) := by
  unfold limit size
  repeat' first | exact h | exact Bound.const _ _ | apply Bound.add | apply Bound.mul

theorem DFS.limit_mono {L k : Nat} (h : k ≤ L) :
    limit L k [] ≤ limit L L [] :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ h)) _) _

theorem SD.win {G : Rules} {R : Word → Nat} (h : Ready G) (r : PN R) :
    SD (fun x => Arena.Win (G.B (left x)) (G.Q (left x)) (G.ok (left x))
      (G.done (left x)) (G.reply (left x)) (R (left x)) (right x)) := by
  obtain ⟨B,hB,eB⟩ := h.B.size
  obtain ⟨Q,hQ,eQ⟩ := h.Q.size
  obtain ⟨D,hD,eD⟩ := r.size
  let L := fun n => n+B n+Q n+D n
  have b : Bound 0 L := (((Bound.base 0).add hB).add hQ).add hD
  have t : Poly id := Realizes.identity
  have a : Poly (fun x => true::call (left x) (R (left x)) (right x) 0 0 []) :=
    ((Realizes.const [true]).pairOf (t.fst.pairOf
      ((data_cost (t.fst.compose r) t.snd (Realizes.const (ones 0))
        (Realizes.const (Index.word 0))).pairOf (Realizes.const [])))).cons true
  refine InSpace.loop a.space (step_cost h) (limit_bound b) ?_
  intro x n l
  have u := Nat.le_trans (Dict.fst_size x) l
  have v := Nat.le_trans (Dict.snd_size x) l
  have := eB _ _ u; have := eQ _ _ u; have := eD _ _ u
  have fit : DFS.Fits G (left x) (L n) :=
    ⟨by unfold L; omega,by unfold L; omega,by unfold L; omega⟩
  have k : R (left x) ≤ L n := by unfold L; omega
  exact ⟨(DFS.run fit k (show (right x).length ≤ L n by unfold L; omega)).up (limit_mono k),
    Nat.le_trans (flag_length _) (by unfold limit; omega)⟩

theorem SD.play {G : Rules} {R : Word → Nat} {first : Word → Word → Prop}
    (h : Ready G) (r : PN R) (u : SD (fun x => first (left x) (right x))) :
    SD (fun w => Arena.Play (G.B w) (G.Q w) (R w) (first w) (G.ok w) (G.done w) (G.reply w)) :=
  SD.exWord (P:=fun w s => first w s ∧ DFS.win G w (R w) s)
    h.B (u.and (SD.win h r))

/-- The version for polynomial-time local tests. -/
theorem SD.game {B Q R : Word → Nat} {first : Word → Word → Prop}
    {ok done : Word → Word → Nat → Prop} {reply : Word → Word → Nat → Word → Prop}
    (b : PN B) (q : PN Q) (r : PN R)
    (u : ∀ {w s}, Poly w → Poly s → PD (fun x => first (w x) (s x)))
    (p : ∀ {w s i}, Poly w → Poly s → PN i → PD (fun x => ok (w x) (s x) (i x)))
    (v : ∀ {w s i}, Poly w → Poly s → PN i → PD (fun x => done (w x) (s x) (i x)))
    (y : ∀ {w s i t}, Poly w → Poly s → PN i → Poly t →
      PD (fun x => reply (w x) (s x) (i x) (t x))) :
    SD (fun w => Arena.Play (B w) (Q w) (R w) (first w) (ok w) (done w) (reply w)) := by
  have g : Ready ⟨B,Q,ok,done,reply⟩ := ⟨b,q,
    fun a b c => (p a b c).space,fun a b c => (v a b c).space,fun a b c d => (y a b c d).space⟩
  exact SD.play (first:=first) g r (u Realizes.identity.fst Realizes.identity.snd).space
end IK.Resource.Stack.Code
