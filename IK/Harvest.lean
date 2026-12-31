import IK.Bridge
/-! An actual formula of depth two forcing a triply exponential antichain.
This file proves necessity. Nonvalidity needs a separate model. -/
namespace IK.Double
open F Tile Select IPC Carry
variable {K : Model A} {m : Nat} {x : K.W}

def run (m : Nat) := (body Flag.start (template (game m) m)).rename A.low

def requireAll (m : Nat) :=
  conj (copies m) (conj (impl (box (L .start)) (H .start))
    (conj (impl (H .start) (box (L .spent))) (box (conj (run m) (rules m)))))

def claim (m : Nat) := impl (requireAll m) (H .start)

theorem one (h : 0 < m) (p : K.sat (requireAll m) x) (q : ¬ K.sat (H .start) x) (w : Nat) :
    ∃ u, K.le x u ∧ ¬K.sat (H .start) u ∧ Acts (upper K m) u m w := by
  obtain ⟨a,b,e,r,f⟩ := fail_box (mt (p.2.1 x (K.refl _)) q)
  obtain ⟨t,g⟩ := p.2.2.2 a e b r
  have v := (rename_sat K A.low _ b).mp t
  obtain ⟨z,l,n,d⟩ := gather (pure_template _ _) v f (List.range (2^(m+m)))
  have dt : Duties (game m) m (reg K) z :=
    (instantiated h).mp (fun _ i => d _ (List.mem_range.mpr i))
  obtain ⟨y,j,c,k⟩ := complete h dt n w
  have by' := K.trans l j
  obtain ⟨u,i,o⟩ := K.back r by'
  have xu := K.trans e o
  have s := rules_iff.mp g y by' c.2.2 c.2.1
  have wd : Word K y m w := ⟨k,s.1.1⟩
  exact ⟨u,xu,fun b => c.2.1 (p.2.2.1 u xu b u (K.refl _) y i),
    Acts.take (along (K.persist _ xu p.1) i) (wd.actions s)⟩

theorem simultaneous (h : 0 < m) (p : K.sat (requireAll m) x) (q : ¬ K.sat (H .start) x)
    (l : List Nat) : ∃ u, K.le x u ∧ ¬K.sat (H .start) u ∧
        ∀ w ∈ l, Acts (upper K m) u m w := by
  induction l with
  | nil => exact ⟨x,K.refl _,q,by simp⟩
  | cons w l ih =>
    obtain ⟨y,e,f,g⟩ := ih
    obtain ⟨u,t,v,b⟩ := one h (K.persist _ e p) f w
    refine ⟨u,K.trans e t,v,?_⟩
    intro i j
    rcases List.mem_cons.mp j with rfl|a
    · exact b
    · exact Acts.more t (g _ a)

theorem harvest (h : 0 < m) (bad : ¬ K.sat (claim m) x) :
    ∃ l : List K.W, l.length = 2^(2^(2^m)) ∧ l.Pairwise (Play.Inc K) ∧
      ∀ y ∈ l, K.le x y := by
  obtain ⟨v,e,p,q⟩ := fail_imp bad
  obtain ⟨u,t,f,g⟩ := simultaneous h p q (List.range (size (size m)))
  have a (i) (z : i < size (size m)) := g i (List.mem_range.mpr z)
  have ps := pos (size m)
  have d : Duties free (size m) (upper K m) u :=
    ⟨(a 0 ps).1 rfl,fun _ b => (a _ b).2.1,
      fun i b => (a i (by omega)).2.2.1 b,(a (size (size m)-1) (by omega)).2.2.2 rfl,
      fun _ _ _ _ _ b => (List.not_mem_nil b).elim⟩
  obtain ⟨_,l,i,j,k⟩ := winning d f
  exact ⟨l,i,j,fun y b => K.trans e (K.trans t (k y b))⟩
end IK.Double
