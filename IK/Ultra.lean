import IK.Maximal
import IK.Selectors
/-! Ultraproducts with both lifts. -/
namespace IK
open Maximal
variable {α β : Type}

structure Ultra (ι : Type) where
  big : (ι → Prop) → Prop
  up : ∀ {p q}, big p → (∀ i, p i → q i) → big q
  both : ∀ {p q}, big p → big q → big (fun i => p i ∧ q i)
  full : big (fun _ => True)
  proper : ¬big (fun _ => False)
  alt : ∀ p, ¬big p → big (fun i => ¬ p i)

namespace Ultra
variable {τ : Type} (P : τ → τ → Prop)
structure Good (F : Pred (Pred τ)) : Prop where
  up : ∀ {p q}, F p → (∀ i, p i → q i) → F q
  both : ∀ {p q}, F p → F q → F (fun i => p i ∧ q i)
  tail : ∀ n, F (fun i => P n i)
  proper : ¬F (fun _ => False)

theorem directed (pt : τ) (r : ∀ i, P i i) (join : ∀ i j, ∃ k, ∀ l, P k l → P i l ∧ P j l) :
    ∃ U : Ultra τ, ∀ n, U.big (fun i => P n i) := by
  let base : Pred (Pred τ) := fun p => ∃ k, ∀ i, P k i → p i
  have h : Good P base := by
    constructor
    · rintro p q ⟨k,t⟩ l
      exact ⟨k,fun i e => l i (t i e)⟩
    · rintro p q ⟨k,t⟩ ⟨j,l⟩
      obtain ⟨a,b⟩ := join k j
      exact ⟨a,fun i e => ⟨t i (b i e).1,l i (b i e).2⟩⟩
    · exact fun n => ⟨n,fun _ e => e⟩
    · rintro ⟨k,f⟩
      exact f k (r k)
  have hc : ∀ C : Pred (Pred (Pred τ)), (∃ a, C a) → chain C →
      (∀ a, C a → Good P a) → Good P (union C) := by
    rintro C ⟨a,ha⟩ lin g
    constructor
    · rintro p q ⟨b,hb,k⟩ h
      exact ⟨b,hb,(g b hb).up k h⟩
    · rintro p q ⟨b,hb,k⟩ ⟨c,hc,l⟩
      rcases lin b hb c hc with t|t
      · exact ⟨c,hc,(g c hc).both (t _ k) l⟩
      · exact ⟨b,hb,(g b hb).both k (t _ l)⟩
    · exact fun n => ⟨a,ha,(g a ha).tail n⟩
    · rintro ⟨b,hb,k⟩
      exact (g b hb).proper k
  obtain ⟨f,g,m⟩ := maximal (Good P) base h hc
  have full := g.up (q:=fun _ => True) (g.tail pt) (fun _ _ => trivial)
  have alt (p : Pred τ) (k : ¬ f p) : f (fun i => ¬p i) := by
    apply Classical.byContradiction
    intro np
    let j : Pred (Pred τ) := fun r => f (fun i => p i → r i)
    have gj : Good P j := by
      constructor
      · intro a b t q
        exact g.up t (fun i l e => q i (l e))
      · intro a b t q
        exact g.up (g.both t q) (fun i l e => ⟨l.1 e,l.2 e⟩)
      · exact fun n => g.up (g.tail n) (fun _ l _ => l)
      · exact np
    have fj : sub f j := fun _ h => g.up h (fun _ e _ => e)
    exact k (m j gj fj p (g.up full (fun _ _ e => e)))
  exact ⟨⟨f,g.up,g.both,full,g.proper,alt⟩,g.tail⟩

theorem tails : ∃ U : Ultra Nat, ∀ n : Nat, U.big (fun i => n ≤ i) :=
  directed (· ≤ ·) 0 (fun _ => Nat.le_refl _) (fun i j => ⟨max i j,fun _ e => Nat.max_le.mp e⟩)

theorem fine (τ : Type) :
    ∃ U : Ultra (List τ), ∀ p : τ, U.big (fun i => p ∈ i) := by
  obtain ⟨U,h⟩ := directed (fun a b : List τ => a ⊆ b) [] (fun _ _ h => h)
    (fun a b => ⟨a++b,fun _ e => ⟨fun _ h => e (List.mem_append.mpr (.inl h)),
      fun _ h => e (List.mem_append.mpr (.inr h))⟩⟩)
  exact ⟨U,fun p => U.up (h [p]) fun _ e => e (by simp)⟩

variable {ι : Type} (U : Ultra ι)
theorem all {p : ι → Prop} (h : ∀ i, p i) : U.big p := U.up U.full fun i _ => h i
theorem conflict {p q : ι → Prop} (hp : U.big p) (hq : U.big q)
    (e : ∀ i, p i → q i → False) : False :=
  U.proper (U.up (U.both hp hq) fun i t => e i t.1 t.2)
theorem no {p : ι → Prop} (hp : U.big fun i => ¬p i) : ¬U.big p :=
  fun h => U.conflict hp h fun _ n t => n t

theorem chooseBig {X : ι → Type} (base : ∀ i, X i) {p : ∀ i, X i → Prop}
    (e : U.big (fun i => ∃ v, p i v)) : ∃ f : ∀ i, X i, U.big (fun i => p i (f i)) := by
  have h (i) : ∃ v, (∃ w, p i w) → p i v := by
    by_cases q : ∃ w, p i w
    · obtain ⟨w,r⟩ := q
      exact ⟨w,fun _ => r⟩
    · exact ⟨base i,fun k => False.elim (q k)⟩
  obtain ⟨f,t⟩ := Classical.skolem.mp h
  exact ⟨f,U.up e t⟩

variable (M : ι → Model α)

def product : Model α where
  W := ∀ i, (M i).W
  le x y := U.big fun i => (M i).le (x i) (y i)
  R x y := U.big fun i => (M i).R (x i) (y i)
  V p x := U.big fun i => (M i).V p (x i)
  refl x := U.all (fun i => (M i).refl (x i))
  trans h k := U.up (U.both h k) (fun i t => (M i).trans t.1 t.2)
  mono h k := U.up (U.both h k) (fun i t => (M i).mono t.1 t.2)
  forth := by
    intro x y z s t
    obtain ⟨v,h⟩ := U.chooseBig y (p:=fun i w => (M i).R (z i) w ∧ (M i).le (y i) w)
      (U.up (U.both s t) fun i e => (M i).forth e.1 e.2)
    exact ⟨v,U.up h (fun _ e => e.1),U.up h (fun _ e => e.2)⟩
  back := by
    intro x y z s t
    obtain ⟨v,h⟩ := U.chooseBig x (p:=fun i w => (M i).R w (z i) ∧ (M i).le (x i) w)
      (U.up (U.both s t) fun i e => (M i).back e.1 e.2)
    exact ⟨v,U.up h (fun _ e => e.1),U.up h (fun _ e => e.2)⟩

theorem los (a : F α) (x : ∀ i, (M i).W) :
    (U.product M).sat a x ↔ U.big (fun i => (M i).sat a (x i)) := by
  induction a generalizing x with
  | atom _ => exact Iff.rfl
  | bot => exact iff_of_false id U.proper
  | conj a b ia ib =>
    constructor
    · exact fun h => U.both ((ia x).mp h.1) ((ib x).mp h.2)
    · exact fun h => ⟨(ia x).mpr (U.up h (fun _ t => t.1)),(ib x).mpr (U.up h (fun _ t => t.2))⟩
  | disj a b ia ib =>
    constructor
    · rintro (p|p)
      · exact U.up ((ia x).mp p) (fun _ t => Or.inl t)
      · exact U.up ((ib x).mp p) (fun _ t => Or.inr t)
    · intro h
      by_cases p : U.big (fun i => (M i).sat a (x i))
      · exact .inl ((ia x).mpr p)
      · exact .inr ((ib x).mpr (U.up (U.both h (U.alt _ p)) (fun _ t => Or.resolve_left t.1 t.2)))
  | impl a b ia ib =>
    constructor
    · intro h
      apply Classical.byContradiction
      intro nh
      obtain ⟨y,g⟩ := U.chooseBig x (p:=fun i y =>
        (M i).le (x i) y ∧ (M i).sat a y ∧ ¬(M i).sat b y)
        (U.up (U.alt _ nh) (fun _ n => fail_imp n))
      exact U.no (U.up g (fun _ t => t.2.2))
        ((ib y).mp (h y (U.up g (fun _ t => t.1)) ((ia y).mpr (U.up g (fun _ t => t.2.1)))))
    · intro h y l p
      exact (ib y).mpr (U.up (U.both h (U.both l ((ia y).mp p)))
        fun _ t => t.1 _ t.2.1 t.2.2)
  | box a ia =>
    constructor
    · intro h
      apply Classical.byContradiction
      intro nh
      obtain ⟨y,g⟩ := U.chooseBig x (p:=fun i y => ∃ z, (M i).le (x i) y ∧
        (M i).R y z ∧ ¬(M i).sat a z) (U.up (U.alt _ nh) (fun _ n => fail_box n))
      obtain ⟨z,k⟩ := U.chooseBig x g
      exact U.no (U.up k (fun _ t => t.2.2))
        ((ia z).mp (h y (U.up k (fun _ t => t.1)) z (U.up k (fun _ t => t.2.1))))
    · intro h y l z s
      exact (ia z).mpr (U.up (U.both h (U.both l s)) fun _ t => t.1 _ t.2.1 _ t.2.2)
  | dia a ia =>
    constructor
    · rintro ⟨y,r,p⟩
      exact U.up (U.both r ((ia y).mp p)) fun i t => ⟨y i,t⟩
    · intro h
      obtain ⟨y,g⟩ := U.chooseBig x (p:=fun i y => (M i).R (x i) y ∧ (M i).sat a y) h
      exact ⟨y,U.up g (fun _ t => t.1),(ia y).mpr (U.up g (fun _ t => t.2))⟩
end Ultra
end IK
