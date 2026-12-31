import IK.Enumerate
/-! Class-local model search using generators. A recursive call only
occurs after the target root has passed the strict comparison. -/
namespace IK.Diagram
open Profiles
variable {α β : Type} {S : List (F α)} {p : Code α} {i d k : Nat}
  {l s : List (Code α)} {A : Fam α}

theorem generator_decidable {e : Gen β} {P : β → Prop} (h : Enumerates e P)
    (Q : β → Prop) [DecidablePred Q] :
    e (fun x => decide (Q x)) = true ↔ ∃ x, P x ∧ Q x := by
  rw [h]; simp

def seek (e : Gen β) {P : β → Prop} (h : Enumerates e P)
    (Q : β → Prop) [DecidablePred Q] : Decidable (∃ x, P x ∧ Q x) :=
  decidable_of_iff _ (generator_decidable h Q)

theorem block_good (v : Block S d k p) : Good S d p := by
  cases k with
  | zero => contradiction
  | succ =>
    obtain ⟨_,m,_,h⟩ := v
    exact (h p m).1

variable [DecidableEq α]
attribute [local instance] domDec upDec
local instance : DecidableEq (Code α) := treeEq

def targets (S : List (F α)) (d : Nat) (A : Fam α) [DecidablePred A] : Gen (Code α) :=
  fun f => trees S d true fun p => decide (A p) && f p

theorem targets_spec [DecidablePred A] (g : ∀ a, A a → Good S d a) :
    Enumerates (targets S d A) A := by
  intro f
  rw [targets,trees_spec]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨p,_,h⟩ => ⟨p,h⟩,fun ⟨p,h,z⟩ => ⟨p,g p h,h,z⟩⟩

def dest (d : Nat) (A : Fam α) (e : Gen (Code α)) (g : Enumerates e A)
    (i : Nat) (s : List (Code α)) (P : List (Code α) → Prop) [DecidablePred P] :
    Decidable (∃ t, Occ d A i t ∧ Up i s t ∧ P t) := by
  let Q (q : Code α) := ∃ t, Occ d (contains [q]) i t ∧ Up i s t ∧ P t
  letI : DecidablePred Q := fun q => existsTarget d [q] i s P
  letI := seek e g Q
  apply decidable_of_iff (∃ q, A q ∧ Q q)
  constructor
  · rintro ⟨q,m,t,o,u,v⟩
    exact ⟨t,occ_mono (by intro a k; obtain rfl := List.mem_singleton.mp k; exact m) o,u,v⟩
  · rintro ⟨t,o,u,v⟩
    obtain ⟨q,m,f⟩ := single o
    exact ⟨q,m,t,occ_mono (by intro _ k; exact List.mem_singleton.mpr k) f,u,v⟩

def requestDec (d : Nat) (A : Fam α) (e : Gen (Code α)) (g : Enumerates e A)
    (i : Nat) (s : List (Code α)) (a : F α) : Decidable (Request d A i s a) := by
  cases a with
  | impl a b =>
    rw [Request]
    letI := dest d A e g i s (fun t => a ∈ lab (hd t) ∧ b ∉ lab (hd t))
    infer_instance
  | box a =>
    rw [Request]
    letI := dest d A e g i s (fun t => ∃ c ∈ kids (hd t), a ∉ lab c)
    infer_instance
  | _ => exact isTrue trivial

def passStream (S : List (F α)) (d : Nat) (A : Fam α) (e : Gen (Code α))
    (g : Enumerates e A) (c : Code α) : Decidable (passes S d A c) := by
  letI := requestDec d A e g
  apply decidable_of_iff (∀ z ∈ collect d [c] d, ∀ a ∈ S, a.md ≤ z.1 →
    Local (hd z.2) a ∧ Request d A z.1 z.2 a)
  constructor
  · intro h i s o
    have q : Occ d (contains [c]) i s :=
      occ_mono (fun _ m => List.mem_singleton.mpr m) o
    exact h _ (collect_complete q d (by omega))
  · intro h z m
    exact h z.1 z.2 (occ_mono (fun _ v => List.mem_singleton.mp v) (collect_sound m))

local instance (d : Nat) (p q : Code α) : Decidable (Above d p q) := by
  unfold Above; infer_instance

local instance (d : Nat) (p q : Code α) : Decidable (Same d p q) := by
  unfold Same; infer_instance

def witnesses (d : Nat) (p : Code α) (l : List (Code α)) (A : Fam α) : Fam α :=
  fun b => b ∈ l ∨ (Above d p b ∧ A b)

def testList (S : List (F α)) (d : Nat) (p : Code α) (A : Fam α) (l : List (Code α)) :=
  p ∈ l ∧ ∀ q ∈ l, Same d p q ∧ passes S d (witnesses d p l A) q

def checkList (S : List (F α)) (d : Nat) (p : Code α) (A : Fam α) [DecidablePred A]
    (l : List (Code α)) : Bool :=
  let W := witnesses d p l A
  letI : DecidablePred W := fun q => by unfold W witnesses; infer_instance
  let T q := Good S d q ∧ W q
  let g : Enumerates (targets S d W) T := by
    intro f
    rw [targets,trees_spec]
    simp only [T,Good,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  letI := passStream S d T _ g
  decide (p ∈ l ∧ ∀ q ∈ l, Same d p q ∧ passes S d T q)

theorem list_spec (p : Code α) (A : Fam α) [DecidablePred A] (h : ∀ q, A q → Good S d q)
    (v : ∀ q ∈ l, Good S d q) :
    checkList S d p A l = true ↔ testList S d p A l := by
  have eq : (fun q => Good S d q ∧ witnesses d p l A q) = witnesses d p l A := by
    funext q
    apply propext
    refine ⟨And.right,fun u => ⟨?_,u⟩⟩
    rcases u with m|⟨_,k⟩
    · exact v q m
    · exact h q k
  unfold checkList
  simp only [decide_eq_true_eq,eq]
  exact Iff.rfl

def blockDec (S : List (F α)) (d k : Nat) (p : Code α) : Decidable (Block S d k p) := by
  match k with
  | 0 => exact isFalse id
  | k+1 =>
    letI : DecidablePred (Block S d k) := blockDec S d k
    let V := vectors (trees S d true) (slots S.length d)
    apply decidable_of_iff (V (checkList S d p (Block S d k)) = true)
    unfold V
    rw [vec_spec (trees_spec S d true)]
    constructor
    · rintro ⟨l,⟨lim,v⟩,u⟩
      obtain ⟨m,h⟩ := (list_spec p _ (fun _ e => block_good e) v).mp u
      exact ⟨l,m,lim,fun q n => ⟨v q n,h q n⟩⟩
    · rintro ⟨l,m,lim,h⟩
      have g := fun q n => (h q n).1
      exact ⟨l,⟨lim,g⟩,(list_spec p _ (fun _ e => block_good e) g).mpr
        ⟨m,fun q n => (h q n).2⟩⟩
termination_by structural k

def stream (a : F α) : Bool :=
  let S := a.subs
  let d := a.md
  let k := heightCap S.length d + 1
  letI : DecidablePred (Block S d k) := blockDec S d k
  !(trees S d true fun p => decide (a ∉ lab p) && decide (Block S d k p))

theorem stream_correct (a : F α) : stream a = true ↔ Valid .k a := by
  have iff := blocks a (S:=a.subs) (fun _ h => h) (fun _ h => subs_nested h) (Nat.le_refl _)
  unfold stream
  rw [Bool.not_eq_true',← Bool.not_eq_true,trees_spec]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    apply Classical.byContradiction
    intro v
    obtain ⟨p,e,n⟩ := iff.mp v
    exact h ⟨p,block_good e,n,e⟩
  · rintro v ⟨p,_,n,e⟩
    exact iff.mpr ⟨p,e,n⟩ v
end IK.Diagram
