import IK.ResourceCost
/-! Preorder occurrence traversal without repeated ancestors. Each emitted
path shares the spine of its parent. All descendants are visited once. -/
namespace IK.Resource
open Profiles Diagram
variable {α β : Type} {S : List (F α)} {p q : Code α} {i d k n B : Nat}
  {l s : List (Code α)}

def Small (n : Nat) : Nat → Code α → Prop
 | 0,p => (lab p).length ≤ n ∧ kids p = []
 | i+1,p => (lab p).length ≤ n ∧ (kids p).length ≤ cards n i ∧
   ∀ c ∈ kids p, Small n i c

theorem sublen {a b : List β} (h : a ∈ subsets b) : a.length ≤ b.length := by
  induction b generalizing a with
  | nil => simp [subsets] at h; simp [h]
  | cons c t ih =>
    rcases List.mem_append.mp h with u|u
    · exact Nat.le_succ_of_le (ih u)
    · obtain ⟨v,e,rfl⟩ := List.mem_map.mp u
      exact Nat.succ_le_succ (ih e)

theorem code_small (h : p ∈ codes S i) : Small S.length i p := by
  induction i generalizing p with
  | zero =>
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
    exact ⟨sublen m,rfl⟩
  | succ i ih =>
    obtain ⟨a,m,v⟩ := List.mem_flatMap.mp h
    obtain ⟨b,t,rfl⟩ := List.mem_map.mp v
    exact ⟨sublen m,by simpa only [count_codes] using sublen t,
      fun c u => ih (sub_stock t u)⟩

theorem shape_small {flag} (h : Shape i flag p) (e : Diagram.Fits S i p) :
    Small S.length i p := by
  induction h with
  | leaf => exact ⟨sublen e,rfl⟩
  | plain l b sep all ih =>
    exact ⟨sublen e.1,sibling_bound (.plain l b sep all) e,fun c u => ih c u (e.2 c u)⟩
  | marked l g sep all j ih ih' =>
    refine ⟨sublen e.1,sibling_bound (.marked l g sep all j) e,?_⟩
    intro c u
    rcases List.mem_cons.mp u with rfl|v
    · exact ih (e.2 c List.mem_cons_self)
    · exact ih' c v (e.2 c (List.mem_cons_of_mem _ v))

theorem Small.nodes_le (e : Small n i p) : nodes i p ≤ slots n i := by
  induction i generalizing p with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [nodes,slots_step]
    exact Nat.succ_le_succ (Nat.le_trans (sum_cap (fun a m => ih (e.2.2 a m)))
       (Nat.mul_le_mul_right _ e.2.1))

theorem Small.label (e : Small n i p) : (lab p).length ≤ n := by
  cases i <;> exact e.1

theorem cards_pos (n i : Nat) : 1 ≤ cards n i := by cases i <;> apply Nat.one_le_two_pow
theorem slots_growth (n i : Nat) : slots n i + 1 ≤ slots n (i+1) := by
  rw [slots_step]
  exact Nat.succ_le_succ (Nat.le_mul_of_pos_left _ (cards_pos ..))
theorem slots_mono (n : Nat) (h : i ≤ d) : slots n i ≤ slots n d := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_succ_le (slots_growth ..))
theorem slots_floor (n i : Nat) : i+1 ≤ slots n i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.le_trans (Nat.succ_le_succ ih) (slots_growth ..)
theorem cards_slot (n i) : cards n i ≤ slots n (i+1) := by
  rw [slots]
  exact Nat.le_succ_of_le (cards_le_runs ..)

structure Cap (n d B : Nat) : Prop where
  width : n+2 ≤ B
  count : slots n d ≤ B

theorem Cap.depth (h : Cap n d B) : d+1 ≤ B := Nat.le_trans (slots_floor ..) h.count
theorem Cap.two (h : Cap n d B) : 2 ≤ B := Nat.le_trans (by omega) h.width
theorem Cap.lower (h : Cap n d B) (e : i ≤ d) : Cap n i B :=
  ⟨h.width,Nat.le_trans (slots_mono n e) h.count⟩
theorem Small.kids_le (h : Small n d p) (c : Cap n d B) : (kids p).length ≤ B := by
  cases d with
  | zero => simp [h.2]
  | succ _ => exact Nat.le_trans h.2.1 (Nat.le_trans (cards_slot ..) c.count)

/-- Entries include the node itself and its chain of ancestors. -/
def visit : Nat → Code α → List (Code α) → List (Entry α)
 | 0,p,s => [(0,p::s)]
 | k+1,p,s => (k+1,p::s)::(kids p).flatMap (fun q => visit k q (p::s))

theorem visit_length (p : Code α) (s) (k) : (visit k p s).length = nodes k p := by
  induction k generalizing p s with
  | zero => rfl
  | succ k ih =>
    rw [visit,nodes,List.length_cons]
    congr 1
    generalize kids p = t
    induction t with
    | nil => rfl
    | cons a t e => simp only [List.flatMap_cons,List.length_append,ih,List.map_cons,List.sum_cons,e]

theorem root_visit (p : Code α) (i s) : (i,p::s) ∈ visit i p s := by
  cases i <;> exact List.mem_cons_self

theorem visit_sound {A : Fam α} {e : Entry α} (o : Occ d A i (p::s))
    (h : e ∈ visit i p s) : Occ d A e.1 e.2 := by
  induction i generalizing p s with
  | zero =>
    obtain rfl := List.mem_singleton.mp h
    exact o
  | succ i ih =>
    rcases List.mem_cons.mp h with rfl|u
    · exact o
    · obtain ⟨c,m,v⟩ := List.mem_flatMap.mp u
      exact ih (.down o m) v

theorem visit_down {k} {c : Code α} (h : (k+1,l) ∈ visit i p s)
    (u : c ∈ kids (hd l)) : (k,c::l) ∈ visit i p s := by
  induction i generalizing p s with
  | zero => simp [visit] at h
  | succ i ih =>
    rw [visit] at h ⊢
    apply List.mem_cons.mpr
    apply Or.inr
    rcases List.mem_cons.mp h with h|m
    · obtain ⟨e,rfl⟩ := Prod.mk.inj h; obtain rfl := Nat.succ.inj e
      exact List.mem_flatMap.mpr ⟨_,u,root_visit ..⟩
    · obtain ⟨a,e,t⟩ := List.mem_flatMap.mp m
      exact List.mem_flatMap.mpr ⟨a,e,ih t⟩

theorem visit_complete (o : Occ d (atRoot p) i s) : (i,s) ∈ visit d p [] := by
  induction o with
  | root u => cases u; exact root_visit ..
  | down _ e ih => exact visit_down ih e

theorem visit_iff : (i,s) ∈ visit d p [] ↔ Occ d (atRoot p) i s :=
  ⟨fun h => visit_sound (A:=atRoot p) (.root rfl) h,visit_complete⟩

def Bounds (n d : Nat) : Nat → List (Code α) → Prop
 | _,[] => True
 | i,p::s => Small n i p ∧ i ≤ d ∧ Bounds n d (i+1) s

theorem path {e : Entry α} (a : Small n d p) (m : e ∈ visit d p []) :
    Bounds n d e.1 e.2 ∧ Small n e.1 (hd e.2) ∧ e.1 ≤ d ∧ e.2.length + e.1 = d+1 := by
  suffices ∀ i s, Occ d (atRoot p) i s →
      Bounds n d i s ∧ Small n i (hd s) ∧ i ≤ d ∧ s.length + i = d+1 from
    this e.1 e.2 (visit_iff.mp m)
  intro i s o
  induction o with
  | root h => cases h; exact ⟨⟨a,Nat.le_refl _,trivial⟩,a,Nat.le_refl _,by simp [Nat.add_comm]⟩
  | down _ t ih =>
    obtain ⟨b,u,v,w⟩ := ih
    exact ⟨⟨u.2.2 _ t,by omega,b⟩,u.2.2 _ t,by omega,by rw [List.length_cons]; omega⟩
end IK.Resource
