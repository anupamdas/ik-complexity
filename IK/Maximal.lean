import Std
/-! A small maximal principle and an ultrafilter containing all tails.
This avoids adding library dependencies to the compactness argument. -/
namespace IK.Maximal
abbrev Pred (α : Type) := α → Prop
variable {α : Type}
def sub (A B : Pred α) := ∀ x, A x → B x
def chain (C : Pred (Pred α)) := ∀ a, C a → ∀ b, C b → sub a b ∨ sub b a
def union (C : Pred (Pred α)) : Pred α := fun x => ∃ a, C a ∧ a x
theorem refl (a : Pred α) : sub a a := fun _ h => h
theorem tr {a b c : Pred α} (h : sub a b) (k : sub b c) : sub a c :=
  fun x e => k x (h x e)
theorem anti {a b : Pred α} (h : sub a b) (k : sub b a) : a = b :=
  funext fun x => propext ⟨h x,k x⟩

/-- Chains only need upper closure when nonempty. -/
theorem maximal (good : Pred (Pred α)) (a₀ : Pred α) (init : good a₀)
    (closed : ∀ C : Pred (Pred α), (∃ a, C a) → chain C → (∀ a, C a → good a) → good (union C)) :
    ∃ a, good a ∧ ∀ b, good b → sub a b → sub b a := by
  classical
  apply Classical.byContradiction
  intro no_max
  have enlarge (a : Pred α) : ∃ b, good a → good b ∧ sub a b ∧ ¬sub b a := by
    by_cases h : good a
    · apply Classical.byContradiction
      intro contra
      apply no_max
      refine ⟨a,h,?_⟩
      intro b g ab
      exact Classical.byContradiction fun ba => contra ⟨b,fun _ => ⟨g,ab,ba⟩⟩
    · exact ⟨a,fun e => False.elim (h e)⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp enlarge
  let built := fun a => ∀ P : Pred (Pred α), P a₀ → (∀ b, P b → P (f b)) →
    (∀ C : Pred (Pred α), (∃ b, C b) → chain C → (∀ b, C b → P b) → P (union C)) → P a
  have base : built a₀ := fun _ h _ _ => h
  have step (a) (h : built a) : built (f a) := fun P z s u => s a (h P z s u)
  have sup (C : Pred (Pred α)) (h : ∃ a, C a) (c : chain C) (k : ∀ a, C a → built a) : built (union C) :=
    fun P z s u => u C h c fun a ha => k a ha P z s u
  have ok (a) (h : built a) : good a := h good init (fun b t => (hf b t).1) closed
  have grows (a) (h : built a) := (hf a (ok a h)).2.1
  have first (a) (h : built a) : sub a₀ a := by
    have r := h (fun b => built b ∧ sub a₀ b) ⟨base,refl _⟩
      (fun b t => ⟨step _ t.1,tr t.2 (grows b t.1)⟩)
    apply And.right (r ?_)
    rintro C ⟨b,k⟩ c u
    exact ⟨sup C ⟨b,k⟩ c (fun i j => (u i j).1),fun x e => ⟨b,k,(u b k).2 x e⟩⟩
  let extreme := fun a => ∀ b, built b → sub b a ∨ sub (f a) b
  let prior := fun a => ∀ b, built b → sub b a → ¬sub a b → extreme b
  have extend (a) (ha : built a) (u : prior a) : extreme a := by
    intro b hb
    have t := hb (fun c => built c ∧ (sub c a ∨ sub (f a) c)) ⟨base,.inl (first a ha)⟩
    apply And.right (t ?_ ?_)
    · rintro c ⟨hc,cc⟩
      refine ⟨step c hc,?_⟩
      rcases cc with ca|ac
      · by_cases ac : sub a c
        · have e := anti ca ac
          subst c
          exact .inr (refl _)
        · exact .inl ((u c hc ca ac a ha).resolve_left ac)
      · exact .inr (tr ac (grows c hc))
    · intro C ne ch hC
      refine ⟨sup C ne ch (fun i j => (hC i j).1),?_⟩
      by_cases all : ∀ c, C c → sub c a
      · exact .inl (by rintro x ⟨c,k,e⟩; exact all c k x e)
      · obtain ⟨c,notall⟩ := Classical.not_forall.mp all
        have hc := Classical.byContradiction fun t : ¬C c => notall (fun k => False.elim (t k))
        have v := (hC c hc).2.resolve_left (fun q => notall (fun _ => q))
        exact .inr (fun x e => ⟨c,hc,v x e⟩)
  have total (a) (ha : built a) : extreme a := by
    apply extend a ha
    have r := ha (fun b => built b ∧ prior b)
      ⟨base,fun b k _ n => False.elim (n (first b k))⟩
    apply And.right (r ?_ ?_)
    · rintro b ⟨hb,p⟩
      refine ⟨step b hb,?_⟩
      intro c hc _ n
      have eb := extend b hb p
      have cb := (eb c hc).resolve_right n
      by_cases bc : sub b c
      · rwa [anti cb bc]
      · exact p c hc cb bc
    · intro C ne ch hC
      refine ⟨sup C ne ch (fun i j => (hC i j).1),?_⟩
      intro b hb _ n
      apply Classical.byContradiction
      intro ns
      apply n
      rintro x ⟨c,hc,v⟩
      obtain ⟨bc,pc⟩ := hC c hc
      have e := extend c bc pc
      rcases e b hb with cb | fb
      · by_cases t : sub c b
        · exact t x v
        · exact False.elim (ns (pc b hb cb t))
      · exact fb x (grows c bc x v)
  have lin : chain built := by
    intro a ha b hb
    rcases total a ha b hb with k | k
    · exact .inr k
    · exact .inl (tr (grows a ha) k)
  have u := sup built ⟨_,base⟩ lin (fun _ h => h)
  exact (hf _ (ok _ u)).2.2 (fun x e => ⟨_,step _ u,e⟩)
end IK.Maximal
