import IK.ResourceTrees
/-! Class members are compared for literal equality, including the
order of children and the order of the stored subformula indices. -/
namespace IK.Resource
open Profiles Diagram Probe
variable {α β : Type} {S : List (F α)} {p q : Code α} {i d B n : Nat}

def zipEq (f : β → β → Probe) : List β → List β → Probe
  | [],[] => atom true
  | x::s,y::t => both (f x y) (zipEq f s t)
  | _,_ => atom false

theorem zip_spec {f : β → β → Probe} {l s : List β}
    (h : ∀ a ∈ l, ∀ b ∈ s, (f a b).ans = true ↔ a = b) :
    (zipEq f l s).ans = true ↔ l = s := by
  induction l generalizing s with
  | nil => cases s <;> simp [zipEq]
  | cons a l ih =>
    cases s with
    | nil => simp [zipEq]
    | cons b s =>
      rw [zipEq,ans_both,Bool.and_eq_true,List.cons.injEq]
      exact and_congr (h a List.mem_cons_self b List.mem_cons_self)
        (ih (fun u e v i => h u (List.mem_cons_of_mem _ e) v (List.mem_cons_of_mem _ i)))

theorem zip_space {f : β → β → Probe} {l s : List β} {t : Nat}
    (h : ∀ a ∈ l, ∀ b ∈ s, (f a b).peak ≤ t) :
    (zipEq f l s).peak ≤ t+l.length+1 := by
  induction l generalizing s with
  | nil => cases s <;> simp [zipEq,atom]
  | cons a l ih =>
    cases s with
    | nil => simp [zipEq,atom]
    | cons b s =>
      have x := h a List.mem_cons_self b List.mem_cons_self
      have v := ih (fun u e v i => h u (List.mem_cons_of_mem _ e) v (List.mem_cons_of_mem _ i))
      simp only [zipEq,both,List.length_cons]; omega

variable [DecidableEq α]

def eqLabel (p q : Code α) :=
  zipEq (fun a b => atom (decide (a = b))) (lab p) (lab q)

def equal : Nat → Code α → Code α → Probe
  | 0,p,q => eqLabel p q
  | i+1,p,q => both (eqLabel p q) (zipEq (equal i) (kids p) (kids q))

theorem label_spec (p q : Code α) : (eqLabel p q).ans = true ↔ lab p = lab q :=
  zip_spec (fun _ _ _ _ => by simp)

theorem equal_spec (a : Small n d p) (b : Small n d q) :
    (equal d p q).ans = true ↔ p = q := by
  induction d generalizing p q with
  | zero =>
    rw [equal,label_spec]
    have e := a.2; have t := b.2
    cases p; cases q; simp only [lab,kids,Code.node.injEq] at e t ⊢
    rw [e,t]; simp
  | succ d ih =>
    rw [equal,ans_both,Bool.and_eq_true,label_spec,zip_spec (fun x m y g =>
      ih (a.2.2 x m) (b.2.2 y g))]
    cases p; cases q; exact Code.node.injEq .. |>.symm |> Iff.of_eq

theorem equal_space (a : Small n d p) (b : Small n d q) (c : Cap n d B) :
    (equal d p q).peak ≤ (d+1)*(B+3) := by
  have labFee {i} (x y : Code α) (s : Small n i x) : (eqLabel x y).peak ≤ B+2 := by
    unfold eqLabel
    apply Nat.le_trans (zip_space (t:=1) (fun _ _ _ _ => Nat.le_refl _))
    have := c.width; have := s.label; omega
  induction d generalizing p q with
  | zero =>
    rw [equal,Nat.one_mul]; have := labFee p q a; omega
  | succ d ih =>
    have u := labFee p q a
    have e := zip_space (f:=equal d) (fun x m y g =>
      ih (a.2.2 x m) (b.2.2 y g) (c.lower (Nat.le_succ d)))
    have := a.kids_le c
    rw [equal,Nat.succ_mul (d+1)]
    simp only [both]; omega

def member (d : Nat) (p : Code α) (l : List (Code α)) := some l (equal d p)
def memFee (B : Nat) := B*(B+3)+B+1

theorem member_spec {l} (a : Good S d p) (b : ∀ q ∈ l, Good S d q) :
    (member d p l).ans = true ↔ p ∈ l := by
  rw [member,ans_some]
  have k (q) (m : q ∈ l) := equal_spec (shape_small a.2 a.1) (shape_small (b q m).2 (b q m).1)
  exact ⟨fun ⟨q,m,e⟩ => (k q m).mp e |>.symm ▸ m,fun t => ⟨p,t,(k p t).mpr rfl⟩⟩

theorem member_space {l} (a : Good S d p) (b : ∀ q ∈ l, Good S d q) (c : Cap S.length d B)
    (u : l.length ≤ B) :
    (member d p l).peak ≤ memFee B := by
  exact Nat.le_trans (some_space (f:=equal d p) (fun q m =>
    equal_space (shape_small a.2 a.1) (shape_small (b q m).2 (b q m).1) c))
    (Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_right _ c.depth) u))
end IK.Resource
