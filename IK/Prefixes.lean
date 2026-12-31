import IK.Duties
/-! Prefix components of a winning strategy. Worlds store an extendible
history. A terminal sample attached at a prefix can choose any value
consistent with the previous moves. The sample itself is spent. -/
namespace IK.Tile
open F Select
variable {γ : Type} {m i j : Nat} {G : Game γ}

structure Pre (G : Game γ) (m : Nat) where
  k : Nat
  h : Play.Hist Nat γ
  small : k ≤ size m
  past : ∀ r ∈ h, r.1 < k
  total : ∀ i, i < k → ∃ b : Letter γ, b.2 ∈ G.tiles ∧ (i,b) ∈ h
  single : ∀ i a b, (i,a) ∈ h → (i,b) ∈ h → a = b
  good : (board G m).Wins (payoff G) (List.range' k (size m-k)) h

namespace Pre
variable {p q r : Pre G m}
def le (p q : Pre G m) := p.k ≤ q.k ∧ p.h ⊆ q.h
theorem refl (p : Pre G m) : p.le p := ⟨Nat.le_refl _,fun _ t => t⟩
theorem trans (u : p.le q) (v : q.le r) : p.le r :=
  ⟨Nat.le_trans u.1 v.1,fun _ t => v.2 (u.2 t)⟩

def empty (s : win G m) : Pre G m :=
  ⟨0,[],Nat.zero_le _,by simp,by simp,by simp,by
    unfold win at s
    rwa [Nat.sub_zero,← List.range_eq_range']⟩

theorem over (p : Pre G m) (t : p.k = size m) : payoff G p.h := by
  have g := p.good
  rw [t,Nat.sub_self,List.range'_zero] at g
  exact g

theorem advance (p : Pre G m) (l : p.k < size m) (u : Bool) :
    ∃ q, p.le q ∧ q.k = p.k+1 ∧ ∃ a ∈ G.tiles, (p.k,u,a) ∈ q.h := by
  have v := p.good
  rw [show size m-p.k = size m-(p.k+1)+1 by omega,List.range'_succ] at v
  obtain ⟨a,t,g⟩ := v u
  let h := (p.k,u,a)::p.h
  have past : ∀ r ∈ h, r.1 < p.k+1 := by
    intro r j
    rcases List.mem_cons.mp j with rfl|e
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (p.past _ e)
  have total : ∀ i, i < p.k+1 → ∃ b : Letter γ, b.2 ∈ G.tiles ∧ (i,b) ∈ h := by
    intro i j
    by_cases e : i = p.k
    · subst i; exact ⟨(u,a),t,List.mem_cons_self⟩
    obtain ⟨b,r,w⟩ := p.total i (by omega)
    exact ⟨b,r,List.mem_cons_of_mem _ w⟩
  have single : ∀ i b c, (i,b) ∈ h → (i,c) ∈ h → b = c := by
    intro i b c j z
    rcases List.mem_cons.mp j with q|w <;> rcases List.mem_cons.mp z with e|d
    · exact (Prod.mk.inj q).2.trans (Prod.mk.inj e).2.symm
    · have lt : i < p.k := p.past _ d
      have := (Prod.mk.inj q).1
      omega
    · have lt : i < p.k := p.past _ w
      have := (Prod.mk.inj e).1
      omega
    · exact p.single i b c w d
  let q : Pre G m := ⟨p.k+1,h,l,past,total,single,g⟩
  exact ⟨q,⟨Nat.le_succ _,fun _ m => List.mem_cons_of_mem _ m⟩,rfl,a,t,List.mem_cons_self⟩

theorem request (p : Pre G m) (l : p.k ≤ i) (t : i < size m) (u : Bool) :
    ∃ q, p.le q ∧ q.k = i+1 ∧ ∃ a ∈ G.tiles, (i,u,a) ∈ q.h := by
  suffices ∀ d, i = p.k+d → ∃ q, p.le q ∧ q.k = i+1 ∧ ∃ a ∈ G.tiles, (i,u,a) ∈ q.h from
    this (i-p.k) (by omega)
  intro d
  induction d generalizing p with
  | zero =>
    intro h
    have e : i = p.k := h
    subst i
    exact p.advance t u
  | succ d ih =>
    intro e
    obtain ⟨v,j,k,_⟩ := p.advance (by omega) false
    obtain ⟨q,g,z⟩ := ih v (by omega) (by omega)
    exact ⟨q,trans j g,z⟩
end Pre

abbrev Leaf (γ : Type) := Nat × Letter γ
abbrev Point (G : Game γ) (m : Nat) := Option (Pre G m × Option (Leaf γ))

def labels : Flag γ → Point G m → Prop
 | _,none => False
 | .start,some _ | .active,some _ => True
 | .done,some (p,_) => p.k = size m
 | .spent,some (_,l) => l ≠ none
 | .sample,some (_,some _) => True
 | .val u a,some (_,some (_,v)) => v = (u,a)
 | .bit k b,some (_,some (i,_)) => i.testBit k = b
 | _,_ => False

/-- Only legal samples are attached. A sample is a terminal node.
The preorder is defined on a larger carrier for convenience. -/
def legal (p : Pre G m) (r : Leaf γ) :=
  r.1 < size m ∧ ∀ b, (r.1,b) ∈ p.h → b = r.2

def order : Point G m → Point G m → Prop
 | none,none => True
 | none,some (_,none) => True
 | none,some (p,some r) => legal p r
 | some _,none => False
 | some (p,none),some (q,none) => p.le q
 | some (p,none),some (q,some r) => p.le q ∧ legal q r
 | some (p,some r),some (q,t) => p = q ∧ t = some r

theorem order_trans {x y z : Point G m} (h : order x y) (g : order y z) : order x z := by
  rcases x with _|⟨p,_|r⟩ <;> rcases y with _|⟨q,_|s⟩ <;> rcases z with _|⟨t,_|u⟩ <;>
    simp only [order,Option.some.injEq] at h g ⊢
  all_goals first | contradiction | trivial | exact g.2 | exact Pre.trans h g |
    exact ⟨Pre.trans h g.1,g.2⟩ | (obtain ⟨rfl,rfl⟩ := g; assumption) | simp_all

def tree (G : Game γ) (m : Nat) : Model (Flag γ) where
  W := Point G m
  le := order
  R _ _ := False
  V := labels
  refl := by
    rintro (_|⟨p,_|r⟩)
    · trivial
    · exact p.refl
    · exact ⟨rfl,rfl⟩
  trans := order_trans
  forth h := False.elim h
  back h := False.elim h
  mono := by
    rintro a (_|⟨p,_|r⟩) (_|⟨q,_|t⟩) h v <;> simp only [order,labels,Option.some.injEq] at h v ⊢
    all_goals try contradiction
    all_goals first | (obtain ⟨rfl,rfl⟩ := h; exact v) | exact False.elim (Option.noConfusion h.2) | skip
    all_goals cases a <;> simp only [labels] at v ⊢ <;> first | contradiction | trivial | skip
    all_goals have := q.small; first | have := h.1; omega | have := h.1.1; omega
end IK.Tile
