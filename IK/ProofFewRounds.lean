import IK.ProofAddresses
/-! An unused address gives a successor witnessing the missing box.
When a particular address is being tested the successor depends on it. -/
namespace IK.Few
open F IPC Types Round Lifting Classical
variable {n i w : Nat} {G a : Form} {P : PI}

namespace Addresses
variable (M : Addresses n G) (T : Log n) {x y : M.K.W}

theorem extendC (b : w < 2^n) (g : w ∉ T.used) (u : M.used T x) :
    holds (M.atLog (T.add w b)) (C n) x ∧ M.used (T.add w b) x := by
  rcases u with h|⟨v,j,rfl⟩
  · exact ⟨fun _ l _ => M.rising l h,.inl h⟩
  · exact ⟨M.off_C _ (T.ran _ j) (fun e => g ((show v = w from e) ▸ j)),.inr ⟨v,.tail _ j,rfl⟩⟩

theorem extend (hn : 0 < n) (h : Guarded G) (b : w < 2^n) (g : w ∉ T.used) (x : M.K.W) :
    Edge (stock n G) (M.atLog T) (M.atLog (T.add w b)) x := by
  apply edge
  · intro y _ a m u
    rcases heads (by trivial) m with z|z|z|z
    · cases z; exact ⟨u,u⟩
    · cases z; exact M.extendC T b g u
    · cases z; exact ⟨M.facts _ hn h _,trivial⟩
    · have r := primitive h (by trivial) z
      cases a <;> try contradiction
      next p =>
        cases p <;> try contradiction
        exact ⟨(M.boxes _ _).mp u,u⟩
  · intro y _ a m u
    rcases heads (by trivial) m with z|z|z|z
    all_goals try contradiction
    have r := primitive h (by trivial) z
    cases a <;> try contradiction
    next p =>
      cases p <;> try contradiction
      exact u.elim (M.diamonds _ _).mpr id

theorem missingC (sz : T.used.length < 2^n) (q : ¬ M.used T x) :
    ∃ w, ∃ b : w < 2^n, w ∉ T.used ∧ ¬ holds (M.atLog (T.add w b)) (C n) x := by
  rcases M.complete x with rfl|u|⟨v,b,rfl⟩
  · obtain ⟨w,j,k⟩ := available T sz
    exact ⟨w,j,k,M.root_no_C _⟩
  · exact (q (.inl u)).elim
  · exact ⟨v,b,fun t => q (.inr ⟨_,t,rfl⟩),M.no_C (T.add v b)⟩

theorem witness (h : Guarded G) (sz : T.used.length < 2^n)
    (m : box a ∈ stock n G) (q : ¬ (M.atLog T).v (box a) x) :
    ∃ w, ∃ b : w < 2^n, w ∉ T.used ∧ ¬ holds (M.atLog (T.add w b)) a x := by
  obtain ⟨w,j,k⟩ := available T sz
  rcases heads (by trivial) m with z|z|z|z
  · cases z; exact ⟨w,j,k,q⟩
  · cases z; exact M.missingC T sz q
  · cases z; exact (q trivial).elim
  · have r := primitive h (by trivial) z
    cases a <;> try contradiction
    next p =>
      cases p <;> try contradiction
      exact ⟨w,j,k,mt (M.boxes _ _).mpr q⟩

theorem survives (P : PI) (hn : 0 < n) (h : Guarded G) (r : Nat)
    (sz : T.used.length + r ≤ 2^n) (x : M.K.W) :
    Stage P (stock n G) r (M.atLog T) x := by
  induction r generalizing T x with
  | zero => exact (M.atLog T).model.always
  | succ r ih =>
    refine ⟨ih T (by omega) x,(meet_sat ..).mpr ?_⟩
    intro f m
    obtain ⟨c,u,rfl⟩ := List.mem_map.mp m
    have up (w : Nat) (b : w < 2^n) (y : M.K.W) :=
      ih (T.add w b) (by simp only [Log.add,List.length_cons]; omega) y
    cases c with
    | box a =>
      intro y _ v
      apply byContradiction
      intro q
      obtain ⟨w,b,g,j⟩ := M.witness T h (by omega) u q
      exact j ((M.extend T hn h b g y).use (up w b y) v)
    | dia a =>
      intro y _ v
      obtain ⟨w,b,g⟩ := available T (by omega)
      apply (M.extend T hn h b g y).give (up w b y)
      rcases heads (by trivial) u with z|z|z|z
      all_goals try contradiction
      have j := primitive h (by trivial) z
      cases a <;> try contradiction
      next p =>
        cases p <;> try contradiction
        exact (M.diamonds _ _).mp v
    | _ => exact (M.atLog T).model.always

include M in
theorem lower (P : PI) (hn : 0 < n) (h : Guarded G) (r : Nat) (b : r < 2^n) :
    ¬ Ent (E P true (stock n G) r) (sharp (formula n G)) := by
  let T : Log n := ⟨0,[0],.head _,by simp [Nat.two_pow_pos]⟩
  intro t'
  have e := t' (M.atLog T).model M.root (M.survives T P hn h r
    (by change 1+r ≤ _; omega) _)
  exact e _ (M.K.refl _) ⟨M.facts _ hn h _,trivial⟩ rfl

end Addresses

theorem exact (P : PI) (g : Tests n G) (M : Addresses n G) (hn : 0 < n) (r : Nat) :
    Ent (E P true (stock n G) r) (sharp (formula n G)) ↔ 2^n ≤ r :=
  ⟨fun h => Nat.le_of_not_gt (fun b => M.lower P hn g.guarded r b h),
   fun b N x e => upper P g N x (earlier b e)⟩

theorem exact_round (g : Tests n G) (M : Addresses n G) (hn : 0 < n) (r : Nat) :
    Succeeds true (stock n G) (formula n G) r ↔ 2^n ≤ r :=
  (unroll (Uniform.pitts _) true _ _ (md_sharp _) _).symm.trans (exact _ g M hn r)

end IK.Few
