import IK.Diagrams
/-! Effective occurrence lists and an executable version of Lemma 3.2. -/
namespace IK.Diagram
open Profiles F
variable {α : Type}

abbrev Entry (α : Type) := Nat × List (Code α)
def children : Entry α → List (Entry α)
 | (0,_) => []
 | (k+1,s) => (kids (hd s)).map fun c => (k,c::s)

def collect (d : Nat) (l : List (Code α)) : Nat → List (Entry α)
 | 0 => l.map fun p => (d,[p])
 | h+1 => let u := collect d l h
          u ++ u.flatMap children

theorem collect_sound {d h} {l : List (Code α)} {p} (m : p ∈ collect d l h) :
    Occ d (contains l) p.1 p.2 := by
  induction h generalizing p with
  | zero =>
    rw [collect] at m
    obtain ⟨q,e,rfl⟩ := List.mem_map.mp m
    exact .root e
  | succ h ih =>
    rw [collect] at m
    rcases List.mem_append.mp m with t|t
    · exact ih t
    · obtain ⟨⟨k,s⟩,g,q⟩ := List.mem_flatMap.mp t
      cases k with
      | zero => simp [children] at q
      | succ k =>
        rw [children] at q
        obtain ⟨c,mc,rfl⟩ := List.mem_map.mp q
        exact .down (ih g) mc

theorem roots {d h} {l : List (Code α)} {p} (m : p ∈ l) : (d,[p]) ∈ collect d l h := by
  induction h with
  | zero => exact List.mem_map.mpr ⟨_,m,rfl⟩
  | succ h ih => exact List.mem_append.mpr (.inl ih)

theorem collect_complete {d i} {l : List (Code α)} {s}
    (o : Occ d (contains l) i s) (h) (k : d ≤ i+h) : (i,s) ∈ collect d l h := by
  have lim {k t} (p : Occ d (contains l) k t) : k ≤ d := by
    induction p <;> omega
  induction o generalizing h with
  | root u => exact roots u
  | down p m ih =>
    cases h with
    | zero => have := lim p; omega
    | succ h =>
      rw [collect]
      exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨_,ih h (by omega),List.mem_map.mpr ⟨_,m,rfl⟩⟩))

variable [DecidableEq α]

def domDec (i : Nat) (p q : Code α) : Decidable (Dom i p q) := by
  match i with
  | 0 =>
    rw [Dom]
    exact List.decidableBAll (fun a => a ∈ lab q) _
  | k+1 =>
    rw [Dom]
    letI : Decidable (lab p ⊆ lab q) := List.decidableBAll (fun a => a ∈ lab q) _
    letI : ∀ a b : Code α, Decidable (Dom k a b) := domDec k
    infer_instance
attribute [local instance] domDec

def upDec (i : Nat) (s t : List (Code α)) : Decidable (Up i s t) := by
  match s,t with
  | [],[] => exact isTrue trivial
  | [],_::_ | _::_,[] => exact isFalse id
  | _::l,_::u =>
    rw [Up]
    letI := upDec (i+1) l u
    infer_instance
termination_by structural s
attribute [local instance] upDec

instance localDec (p : Code α) (a : F α) : Decidable (Local p a) := by
  cases a <;> rw [Local] <;> infer_instance

def existsTarget (d : Nat) (l : List (Code α)) (i : Nat) (s : List (Code α))
    (p : List (Code α) → Prop) [DecidablePred p] :
    Decidable (∃ t, Occ d (contains l) i t ∧ Up i s t ∧ p t) := by
  apply decidable_of_iff (∃ e ∈ collect d l d, e.1 = i ∧ Up i s e.2 ∧ p e.2)
  constructor
  · rintro ⟨⟨k,t⟩,m,q,h⟩
    change k = i at q
    subst k
    exact ⟨t,collect_sound m,h⟩
  · rintro ⟨t,g,h⟩
    exact ⟨_,collect_complete g d (by omega),rfl,h⟩

instance reqDec (d : Nat) (l : List (Code α)) (i : Nat) (s : List (Code α))
    (a : F α) : Decidable (Request d (contains l) i s a) := by
  cases a with
  | impl a b =>
    rw [Request]
    letI := existsTarget d l i s (fun t => a ∈ lab (hd t) ∧ b ∉ lab (hd t))
    infer_instance
  | box a =>
    rw [Request]
    letI := existsTarget d l i s (fun t => ∃ c ∈ kids (hd t), a ∉ lab c)
    infer_instance
  | _ => exact isTrue trivial

def passDec (S : List (F α)) (d : Nat) (l : List (Code α)) (c : Code α) :
    Decidable (passes S d (contains l) c) := by
  apply decidable_of_iff (∀ e ∈ collect d [c] d, ∀ a ∈ S, a.md ≤ e.1 →
    Local (hd e.2) a ∧ Request d (contains l) e.1 e.2 a)
  constructor
  · intro h i s o
    have q : Occ d (contains [c]) i s :=
      occ_mono (fun _ m => List.mem_singleton.mpr m) o
    exact h _ (collect_complete q d (by omega))
  · intro h e g
    exact h e.1 e.2 (occ_mono (fun _ m => List.mem_singleton.mp m) (collect_sound g))

def iterate (S : List (F α)) (d : Nat) : Nat → List (Code α)
 | 0 => codes S d
 | k+1 =>
   let l := iterate S d k
   l.filter fun c => @decide _ (passDec S d l c)

theorem iterate_eq (S : List (F α)) (d k) : iterate S d k = elim S d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate,elim,ih]
    unfold sweep
    apply List.filter_congr
    intro x _
    apply decide_eq_decide.mpr; exact Iff.rfl

def check (a : F α) : Bool :=
  let l := iterate a.subs a.md (cards a.subs.length a.md + 1)
  l.all (fun c => decide (a ∈ lab c))

theorem correct (a : F α) : check a = true ↔ Valid .k a := by
  simp only [check,List.all_eq_true,iterate_eq,decide_eq_true_eq]
  have z := elimination (S:=a.subs) a (fun _ h => h)
    (fun _ h => subs_nested h) (Nat.le_refl _)
  constructor
  · intro g
    apply Classical.byContradiction
    intro n
    obtain ⟨c,h,k⟩ := z.mp n
    exact k (g _ h)
  · intro v c h
    exact Classical.byContradiction fun n => z.mpr ⟨c,h,n⟩ v
end IK.Diagram
