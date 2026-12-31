import IK.IndexedWalk
/-! Map a pending request to one occurrence of an offered root.
The source formula, both paths and their residual depths are explicit. -/
namespace IK.Indexed
open Profiles IndexedZero Diagram
variable {α : Type} {S : List (F α)} {p : Code α} {i r b d : Nat} {s : Forest α}
  {f : F α} {A : Fam α}

def result (f : F α) (q : Code α) :=
  match f with
  | .impl x y => x ∈ lab q ∧ y ∉ lab q
  | .box x => ∃ c ∈ kids q, x ∉ lab c
  | _ => False

def Hit (d i : Nat) (s : Forest α) (f : F α) (p : Code α) :=
  ∃ t, Occ d (fun u => u = p) i t ∧ Up i s t ∧ result f (hd t)

theorem hit_iff :
    (∃ z ∈ Resource.visit d p [], i = z.1 ∧ Up z.1 s z.2 ∧ result f (hd z.2)) ↔ Hit d i s f p := by
  constructor
  · rintro ⟨⟨j,t⟩,m,rfl,u,v⟩
    exact ⟨t,Resource.visit_iff.mp m,u,v⟩
  · rintro ⟨t,o,u,v⟩
    exact ⟨(i,t),Resource.visit_iff.mpr o,rfl,u,v⟩

theorem by_root : (∃ p, A p ∧ Hit d i s f p) ↔
    ∃ t, Occ d A i t ∧ Up i s t ∧ result f (hd t) := by
  constructor
  · rintro ⟨p,h,t,o,u,v⟩
    exact ⟨t,occ_mono (by rintro _ rfl; exact h) o,u,v⟩
  · rintro ⟨t,o,u,v⟩
    obtain ⟨p,h,q⟩ := single o
    exact ⟨p,h,t,q,u,v⟩

def Active : F α → Prop
 | .impl .. | .box .. => True
 | _ => False

theorem request (q : Active f) :
    (f ∈ lab (hd s) ∨ ∃ p, A p ∧ Hit d i s f p) ↔ Request d A i s f := by
  have t (P Q : Prop) : (P ∨ Q) ↔ (¬P → Q) :=
    ⟨fun h a => h.resolve_left a, fun h => (Classical.em P).elim Or.inl (fun g => .inr (h g))⟩
  rw [by_root,t]
  cases f <;> first | contradiction | rfl

variable [DecidableEq α]

/-- The two possible entry points for the generator, at the beginning
of the search or during an unsuccessful internal request. -/
inductive Purpose (S : List (F α)) (b d : Nat) : Want → Fam α → Prop
 | omit {f} : f ∈ S → Purpose S b d (.omit (idx S f)) (fun p => f ∉ lab p)
 | hit {f i s} : f ∈ S → PointOK S b d i s →
    Purpose S b d (.hit i (packF S s) (idx S f)) (Hit d i s f)

theorem depth_read {a : F α} (e : a ∈ S) : depth (input S a) = a.md := by
  change (fetch (input S a) (idx S a)).depth = a.md
  rw [fetch_idx _ e,row_depth]

end IK.Indexed
