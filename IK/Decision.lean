import IK.Finite
/-! An executable validity procedure obtained from the finite model bound.
This direct enumeration is more expensive than the algorithm of §3. -/
namespace IK.Search
open Profiles
variable {α β : Type} {n : Nat}

def points (n : Nat) : List (Fin n) := List.ofFn id
theorem all_points (i : Fin n) : i ∈ points n := List.mem_ofFn.mpr ⟨i,rfl⟩

instance finExists (p : Fin n → Prop) [DecidablePred p] : Decidable (∃ i, p i) :=
  decidable_of_iff (∃ i ∈ points n, p i)
    ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i,all_points i,h⟩⟩

structure Table (α : Type) (n : Nat) where
  ord : List (Fin n × Fin n)
  rel : List (Fin n × Fin n)
  val : List (F α × Fin n)

def tables (S : List (F α)) (n : Nat) : List (Table α n) :=
  let edges := subsets (cross Prod.mk (points n) (points n))
  let truth := subsets (cross Prod.mk S (points n))
  cross (fun p t => Table.mk p.1 p.2 t) (cross Prod.mk edges edges) truth

namespace Table
variable (T : Table α n) (S : List (F α))
def ok :=
  (∀ i, (i,i) ∈ T.ord) ∧
  (∀ i j k, (i,j) ∈ T.ord → (j,k) ∈ T.ord → (i,k) ∈ T.ord) ∧
  (∀ i j u, (i,j) ∈ T.rel → (i,u) ∈ T.ord → ∃ v, (u,v) ∈ T.rel ∧ (j,v) ∈ T.ord) ∧
  (∀ i j v, (i,j) ∈ T.rel → (j,v) ∈ T.ord → ∃ u, (u,v) ∈ T.rel ∧ (i,u) ∈ T.ord) ∧
  (∀ a ∈ S, ∀ i j, (i,j) ∈ T.ord → (a,i) ∈ T.val → (a,j) ∈ T.val)

instance okDec [DecidableEq α] : Decidable (T.ok S) := by
  unfold ok
  refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_)))
  all_goals infer_instance

def model (h : T.ok S) : Model α where
  W := Fin n
  le i j := (i,j) ∈ T.ord
  R i j := (i,j) ∈ T.rel
  V p i := F.atom p ∈ S ∧ (F.atom p,i) ∈ T.val
  refl := h.1
  trans := h.2.1 _ _ _
  forth := h.2.2.1 _ _ _
  back := h.2.2.2.1 _ _ _
  mono l v := ⟨v.1,h.2.2.2.2 _ v.1 _ _ l v.2⟩

def compute : F α → Fin n → Prop
 | .atom p,i => F.atom p ∈ S ∧ (F.atom p,i) ∈ T.val
 | .bot,_ => False
 | .conj a b,i => compute a i ∧ compute b i
 | .disj a b,i => compute a i ∨ compute b i
 | .impl a b,i => ∀ j, (i,j) ∈ T.ord → compute a j → compute b j
 | .box a,i => ∀ j, (i,j) ∈ T.ord → ∀ k, (j,k) ∈ T.rel → compute a k
 | .dia a,i => ∃ j, (i,j) ∈ T.rel ∧ compute a j

instance compDec [DecidableEq α] (a : F α) (i : Fin n) : Decidable (T.compute S a i) := by
  match a with
  | .atom _ | .bot => rw [compute]; infer_instance
  | .conj b c | .disj b c | .impl b c =>
    letI : DecidablePred (T.compute S b) := compDec b
    letI : DecidablePred (T.compute S c) := compDec c
    rw [compute]
    infer_instance
  | .box b | .dia b =>
    letI : DecidablePred (T.compute S b) := compDec b
    rw [compute]
    infer_instance

theorem compute_model [DecidableEq α] (h : T.ok S) (a : F α) (i : Fin n) :
    T.compute S a i ↔ (T.model S h).sat a i := by
  induction a generalizing i <;> simp only [compute,Model.sat, *] <;> rfl
end Table

open Classical in
noncomputable def record (l : List α) (P : α → Prop) :=
  l.filter fun a => decide (P a)

theorem record_mem (l : List α) (P : α → Prop) : record l P ∈ subsets l := subset_mem l _
theorem in_record (l : List α) (P : α → Prop) (a : α) (h : a ∈ l) :
    a ∈ record l P ↔ P a := by simp [record,h]

noncomputable def encode (S : List (F α)) (M : Model α) (f : Fin n → M.W) : Table α n :=
  let edges := cross Prod.mk (points n) (points n)
  ⟨record edges (fun p => M.le (f p.1) (f p.2)),
   record edges (fun p => M.R (f p.1) (f p.2)),
   record (cross Prod.mk S (points n)) (fun p => M.sat p.1 (f p.2))⟩
variable (S : List (F α)) (M : Model α) (f : Fin n → M.W)
theorem listed : encode S M f ∈ tables S n :=
  cross_mem (fun p t => Table.mk p.1 p.2 t)
    (cross_mem Prod.mk (record_mem _ _) (record_mem _ _)) (record_mem _ _)
theorem ord (i j : Fin n) : (i,j) ∈ (encode S M f).ord ↔ M.le (f i) (f j) :=
  in_record _ (fun p : Fin n × Fin n => M.le (f p.1) (f p.2)) (i,j)
    (cross_mem Prod.mk (all_points i) (all_points j))
theorem rel (i j : Fin n) : (i,j) ∈ (encode S M f).rel ↔ M.R (f i) (f j) :=
  in_record _ (fun p : Fin n × Fin n => M.R (f p.1) (f p.2)) (i,j)
    (cross_mem Prod.mk (all_points i) (all_points j))
theorem val {a : F α} (ha : a ∈ S) (i : Fin n) :
    (a,i) ∈ (encode S M f).val ↔ M.sat a (f i) :=
  in_record _ (fun p : F α × Fin n => M.sat p.1 (f p.2)) (a,i)
    (cross_mem Prod.mk ha (all_points i))

variable (sur : ∀ x, ∃ i, f i = x)
include sur in
theorem well_formed : (encode S M f).ok S := by
  simp only [Table.ok,ord,rel]
  refine ⟨fun i => M.refl _,fun _ _ _ => M.trans,?_,?_,?_⟩
  · intro i j k e l
    obtain ⟨v,s,t⟩ := M.forth e l
    obtain ⟨u,rfl⟩ := sur v
    exact ⟨u,s,t⟩
  · intro i j k e l
    obtain ⟨v,s,t⟩ := M.back e l
    obtain ⟨u,rfl⟩ := sur v
    exact ⟨u,s,t⟩
  · intro a ha i j l h
    exact (val S M f ha j).mpr (M.persist a l ((val S M f ha i).mp h))

include sur in
theorem encode_truth [DecidableEq α] (a : F α) (ha : a.subs ⊆ S) (i : Fin n) :
    (encode S M f).compute S a i ↔ M.sat a (f i) := by
  induction a generalizing i with
  | atom p =>
    have h := ha (F.mem_subs _)
    rw [Table.compute, val _ _ _ h]
    exact and_iff_right h
  | bot => exact Iff.rfl
  | conj a b ia ib | disj a b ia ib | impl a b ia ib =>
    have u := ia (by intro c m; apply ha; simp [F.subs,m])
    have v := ib (by intro c m; apply ha; simp [F.subs,m])
    simp only [Table.compute,Model.sat,ord,u,v]
    all_goals
      constructor
      · intro h y
        obtain ⟨j,rfl⟩ := sur y
        exact h j
      · exact fun h j => h (f j)
  | box a ia =>
    have u := ia (by intro c m; apply ha; simp [F.subs,m])
    simp only [Table.compute,Model.sat,ord,rel,u]
    constructor
    · intro h y l z
      obtain ⟨j,rfl⟩ := sur y
      obtain ⟨k,rfl⟩ := sur z
      exact h j l k
    · exact fun h j l k => h (f j) l (f k)
  | dia a ia =>
    have u := ia (by intro c m; apply ha; simp [F.subs,m])
    simp only [Table.compute,Model.sat,rel,u]
    constructor
    · exact fun ⟨_,r,t⟩ => ⟨_,r,t⟩
    · rintro ⟨y,r,t⟩
      obtain ⟨j,rfl⟩ := sur y
      exact ⟨j,r,t⟩

def test [DecidableEq α] (a : F α) (n : Nat) :=
  ∀ T ∈ tables a.subs n, T.ok a.subs → ∀ i, T.compute a.subs a i
instance testDec [DecidableEq α] (a : F α) (n : Nat) : Decidable (test a n) := by
  unfold test
  infer_instance

def check [DecidableEq α] (a : F α) : Bool :=
  (List.range (runs a.subs.length a.md + 1)).all fun i => decide (test a i)

theorem correct [DecidableEq α] (a : F α) : check a = true ↔ Valid .k a := by
  simp only [check,List.all_eq_true,decide_eq_true_eq,List.mem_range]
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    obtain ⟨N,⟨l,b,m⟩,x,k⟩ := bounded_countermodel
      (S:=a.subs) (a:=a) (d:=a.md) (fun _ z => z) (Nat.le_refl _) bad
    have onto : ∀ y, ∃ i, l.get i = y := fun y => List.get_of_mem (m y)
    obtain ⟨i,rfl⟩ := onto x
    exact k ((encode_truth a.subs N l.get onto a (fun _ z => z) i).mp
      (h l.length (by omega) _ (listed a.subs N l.get)
        (well_formed a.subs N l.get onto) i))
  · intro h i _ T _ g x
    exact (T.compute_model a.subs g a x).mpr (h _ trivial _)

def validity [DecidableEq α] (a : F α) : Decidable (Valid .k a) :=
  decidable_of_iff _ (correct a)
end IK.Search
