import IK.Storage
import IK.Eliminate
/-! Stream the labelled trees and lists of trees into a Boolean callback.
No list of the entire search space is needed. -/
namespace IK.Diagram
open Profiles
variable {α β : Type}

abbrev Gen (β : Type) := (β → Bool) → Bool
def Enumerates (e : Gen β) (P : β → Prop) :=
  ∀ f, e f = true ↔ ∃ x, P x ∧ f x = true

def vectors (e : Gen β) : Nat → Gen (List β)
 | 0,f => f []
 | k+1,f => f [] || e fun b => vectors e k fun l => f (b::l)

theorem vec_spec {e : Gen β} {P : β → Prop} (h : Enumerates e P) (k) :
    Enumerates (vectors e k) (fun l => l.length ≤ k ∧ ∀ x ∈ l, P x) := by
  induction k with
  | zero => intro f; simp [vectors,and_assoc]
  | succ k ih =>
    intro f
    rw [vectors,Bool.or_eq_true,h]
    constructor
    · rintro (m|⟨b,t,v⟩)
      · exact ⟨[],by simp,m⟩
      · obtain ⟨l,⟨s,w⟩,j⟩ := (ih _).mp v
        exact ⟨b::l,⟨Nat.succ_le_succ s,by simp only [List.forall_mem_cons]; exact ⟨t,w⟩⟩,j⟩
    · rintro ⟨_|⟨b,l⟩,⟨sz,all⟩,v⟩
      · exact .inl v
      · exact .inr ⟨b,all b List.mem_cons_self,(ih _).mpr ⟨l,
          ⟨Nat.le_of_succ_le_succ sz,fun a m => all a (List.mem_cons_of_mem _ m)⟩,v⟩⟩

def labelsGen : List β → Gen (List β)
 | [],f => f []
 | a::t,f => labelsGen t f || labelsGen t fun l => f (a::l)

theorem labels_spec (l : List β) : Enumerates (labelsGen l) (fun x => x ∈ subsets l) := by
  induction l with
  | nil => intro f; simp [labelsGen,subsets]
  | cons a t ih =>
    intro f
    rw [labelsGen,Bool.or_eq_true,ih,ih]
    simp only [subsets,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨x,m,w⟩|⟨x,m,w⟩)
      · exact ⟨x,.inl m,w⟩
      · exact ⟨a::x,.inr ⟨x,m,rfl⟩,w⟩
    · rintro ⟨x,m|⟨y,m,rfl⟩,w⟩
      · exact .inl ⟨x,m,w⟩
      · exact .inr ⟨y,m,w⟩

variable [DecidableEq α]
attribute [local instance] domDec upDec

mutual
def treeEq (p q : Code α) : Decidable (p = q) :=
  match p,q with
  | .node l s,.node m t => by
    letI := forestEq s t
    rw [Code.node.injEq]
    infer_instance
def forestEq (s t : List (Code α)) : Decidable (s = t) :=
  match s,t with
  | [],[] => isTrue rfl
  | [],_::_ => isFalse (by simp)
  | _::_,[] => isFalse (by simp)
  | a::s,b::t => by
    letI := treeEq a b
    letI := forestEq s t
    rw [List.cons.injEq]
    infer_instance
end

def sepDec (i : Nat) (l : List (Code α)) : Decidable (Separate i l) := by
  match l with
  | [] => exact isTrue (by simp [Separate])
  | a::s =>
    letI : Decidable (Separate i s) := sepDec i s
    apply decidable_of_iff ((∀ b ∈ s, ¬Dom i a b ∧ ¬Dom i b a) ∧ Separate i s)
    simp only [Separate,List.pairwise_cons]
attribute [local instance] sepDec

def trees (S : List (F α)) : Nat → Bool → Gen (Code α)
 | 0,_,f => labelsGen S fun l => f (.node l [])
 | i+1,flag,f => labelsGen S fun l =>
   vectors (trees S i false) (cards S.length i) fun cs =>
     decide (Separate i cs) &&
      (f (.node l cs) || (flag && trees S i true fun a =>
        decide (∀ c ∈ cs, ¬Dom i c a) && f (.node l (a::cs))))

theorem trees_spec (S : List (F α)) (d : Nat) (flag : Bool) :
    Enumerates (trees S d flag) (fun p => Fits S d p ∧ Shape d flag p) := by
  induction d generalizing flag with
  | zero =>
    intro f
    rw [trees,labels_spec]
    constructor
    · rintro ⟨l,m,t⟩
      exact ⟨.node l [],⟨m,.leaf _ _⟩,t⟩
    · rintro ⟨p,⟨m,g⟩,e⟩
      cases g
      exact ⟨_,m,e⟩
  | succ i ih =>
    intro f
    rw [trees,labels_spec]
    have vec := vec_spec (ih false) (cards S.length i)
    unfold Enumerates at vec ih
    simp only [vec,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,ih true]
    constructor
    · rintro ⟨l,m,cs,⟨_,all⟩,sep,h|⟨rfl,a,⟨fit,g⟩,q,h⟩⟩
      · exact ⟨.node l cs,⟨⟨m,fun c k => (all c k).1⟩,.plain l _ sep (fun c k => (all c k).2)⟩,h⟩
      · refine ⟨.node l (a::cs),⟨⟨m,?_⟩,.marked l g sep (fun c k => (all c k).2) q⟩,h⟩
        intro c k
        rcases List.mem_cons.mp k with rfl|e
        · exact fit
        · exact (all c e).1
    · rintro ⟨p,⟨m,g⟩,h⟩
      have lim := sibling_bound g m
      cases g with
      | @plain _ l _ cs sep all =>
        exact ⟨l,m.1,cs,⟨lim,fun c k => ⟨m.2 c k,all c k⟩⟩,sep,.inl h⟩
      | @marked _ l cs a g sep all q =>
        simp only [kids,List.length_cons] at lim
        exact ⟨l,m.1,cs,⟨by omega,fun c k => ⟨m.2 c (List.mem_cons_of_mem _ k),all c k⟩⟩,
          sep,.inr ⟨rfl,a,⟨m.2 a List.mem_cons_self,g⟩,q,h⟩⟩
end IK.Diagram
