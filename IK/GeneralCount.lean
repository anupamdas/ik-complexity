import IK.Tally
/-! The general bound in Proposition A.1. Lists may overcount the
types realised above any one head. -/
namespace IK.Types
open F Polarity Classical Profiles IPC Diagram
variable {α : Type} {S H : List (F α)} {p c : F α}
  {M N : Model (F α)} {x : M.W} {y : N.W}
  {P : Pitts (F α)} {k : Nat}

abbrev Theory (α : Type) := F (F α) → Prop

def typeOf (S : List (F α)) (M : Model (F α)) (x : M.W) : Theory α :=
  fun a => (∃ b, Signed S b a) ∧ M.sat a x

theorem same_type (e : typeOf S M x = typeOf S N y) : Agree S M N x y := by
  intro a b s
  have v := congrFun e a
  change ((∃ b, Signed S b a) ∧ M.sat a x) = ((∃ b, Signed S b a) ∧ N.sat a y) at v
  simpa only [show (∃ t, Signed S t a) from ⟨b,s⟩,true_and] using Iff.of_eq v

def Catalogue (P : Pitts (F α)) (S H : List (F α)) (k : Nat) (C : F α → List (Theory α)) :=
  ∀ c ∈ H, ∀ (M : Model (F α)) (x : M.W), At P S k M x → M.V c x → typeOf S M x ∈ C c

abbrev Key (α : Type) := (List (F α) × List (Theory α)) ⊕ Theory α

noncomputable def choices (H : List (F α)) (C : F α → List (Theory α)) (c : F α) :
    List (Key α) :=
  if pos c then cross (fun l t => Sum.inl (l,t)) (subsets (H.erase c)) (subsets (C c))
  else (C c).map Sum.inr

noncomputable def futureTypes (C : F α → List (Theory α)) (c : F α)
    (S : List (F α)) (M : Model (F α)) (x : M.W) :=
  bits (C c) (fun u => ∃ z, M.le x z ∧ M.V c z ∧ typeOf S M z = u)

noncomputable def generalTag (S H : List (F α)) (C : F α → List (Theory α))
    (c : F α) (M : Model (F α)) (x : M.W) : Key α :=
  if pos c then .inl (bits (H.erase c) (fun a => M.V a x),futureTypes C c S M x)
  else .inr (typeOf S M x)

variable {C : F α → List (Theory α)}
theorem move_type (cat : Catalogue P S H k C) (m : c ∈ H) (u : At P S k M x)
    (e : futureTypes C c S M x = futureTypes C c S N y) : Match S c M N x y := by
  intro z l a
  have h : typeOf S M z ∈ futureTypes C c S M x :=
    mem_bits.mpr ⟨cat c m M z ⟨u.1,M.persist _ l u.2⟩ a,z,l,a,rfl⟩
  rw [e] at h
  obtain ⟨w,j,v,q⟩ := (mem_bits.mp h).2
  exact ⟨w,j,same_type q.symm⟩

theorem bits_agree (heads : Heads S H) (u : Last M x c) (v : Last N y c)
    (e : bits (H.erase c) (fun a => M.V a x) = bits (H.erase c) (fun a => N.V a y)) :
    ∀ a ∈ S, Modal a → (M.V a x ↔ N.V a y) := by
  intro a m g
  by_cases k : a = c
  · subst a; exact iff_of_false u.1 v.1
  have h := (List.mem_erase_of_ne k).mpr (heads _ m g)
  have eq := congrArg (fun l => a ∈ l) e
  simpa only [mem_bits,h,true_and] using Iff.of_eq eq

def contribution (m : Nat) (C : F α → List (Theory α)) (c : F α) :=
  if pos c then 2^(m-1+(C c).length) else (C c).length

theorem signed_bound (L : Lyndon S) (heads : Heads S H) (cat : Catalogue P S H k C) :
    ∃ r, k ≤ r ∧ r ≤ k + (H.map (contribution H.length C)).sum ∧ Stable P S r := by
  have eq : H.map (contribution H.length C) = H.map (fun c => (choices H C c).length) := by
    apply List.map_congr_left
    intro c m
    unfold contribution choices
    split <;> simp [cross_length,subset_length,List.length_erase_of_mem m,Nat.pow_add]
  rw [eq]
  apply tally P L heads k (choices H C) (generalTag S H C)
  · intro c m M x u r h
    cases c with
    | box a =>
      simp only [choices,generalTag,pos,if_true]
      exact cross_mem _ (subset_mem _ _) (subset_mem _ _)
    | dia a => exact List.mem_map.mpr ⟨_,cat _ m M x u h.1,rfl⟩
    | _ => contradiction
  · intro c m M N x y u v r s h j e
    unfold generalTag at e
    cases c with
    | box a =>
      obtain ⟨b,w⟩ := Prod.mk.inj (Sum.inl.inj e)
      exact last_agree h.1 j.1 (bits_agree heads h.1 j.1 b)
        (move_type cat m u w) (move_type cat m v w.symm)
    | dia a => exact same_type (Sum.inr.inj e)
    | _ => contradiction
end IK.Types
