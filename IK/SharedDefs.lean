import IK.Transfer
import IK.Routes
/-! Global definitions with sharing by distinct subformulas.
The number of definitions is minimal among lists of all subformulas. -/
namespace IK.Shared
open F Profiles
variable {α β : Type}

def uniq [DecidableEq β] : List β → List β
 | [] => []
 | a::l => let r := uniq l; if a ∈ r then r else a::r

@[simp] theorem mem [DecidableEq β] (a : β) (l : List β) : a ∈ uniq l ↔ a ∈ l := by
  induction l with
  | nil => simp [uniq]
  | cons b l ih =>
    simp only [uniq,List.mem_cons]
    split
    · next h =>
      rw [ih]
      exact ⟨Or.inr,fun g => g.elim (fun e => ih.mp (e.symm ▸ h)) id⟩
    · simp [ih]
theorem once [DecidableEq β] (l : List β) : (uniq l).Nodup := by
  induction l with
  | nil => simp [uniq]
  | cons b l ih =>
    simp only [uniq]
    split
    · exact ih
    · next h => exact List.nodup_cons.mpr ⟨h,ih⟩

variable [DecidableEq α]
def stock (a : F α) := uniq a.subs
def clauses (a : F α) := meet ((stock a).map clause)
def reduce (a : F α) := impl (conj (clauses a) (box (clauses a))) (name a)
theorem minimal (a : F α) (s : List (F α)) (u : a.subs ⊆ s) :
    (stock a).length ≤ s.length :=
  Diagram.nodup_le (once _) (fun _ h => u ((mem ..).mp h))

theorem same (N : Model (F α)) (a : F α) (x : N.W) :
    N.sat (clauses a) x ↔ N.sat (defs a) x := by
  simp only [clauses,defs,stock,meet_sat,List.mem_map,mem]

theorem at_point (N : Model (F α)) (a : F α) (x : N.W) :
    N.sat (reduce a) x ↔ N.sat (flat a) x := by
  simp only [reduce,flat,Model.sat,same]

theorem valid (L : Logic) (a : F α) : Valid L (reduce a) ↔ Valid L (flat a) :=
  forall_congr' fun M => imp_congr Iff.rfl (forall_congr' (at_point M a))

theorem length (a : F α) : (reduce a).len ≤ 24*(stock a).length + 10 := by
  have b (l : List (F α)) : len (meet (l.map clause)) ≤ 12*l.length + 3 := by
    induction l with
    | nil => simp [meet,top,len]
    | cons h t ih =>
      have : len (clause h) ≤ 11 := by cases h <;> simp [clause,iffF,len,layer]
      simp only [List.map_cons,meet,len,List.length_cons]; omega
  have := b (stock a)
  simp only [reduce,clauses,len,len_name]; omega

theorem depth (a : F α) : (reduce a).md ≤ 2 := by
  have h : (clauses a).md ≤ 1 := by
    apply meet_depth
    intro b t
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp t
    cases z <;> simp [clause,iffF,layer,md]
  simp only [reduce,md,md_name]; omega

theorem global {L : Logic} (t : L ≠ .k) (a : F α) :
    (Valid L a ↔ Valid L (reduce a)) ∧ (reduce a).md ≤ 2 ∧
      ∀ s : List (F α), a.subs ⊆ s → (reduce a).len ≤ 24*s.length+10 :=
  ⟨(global_definitions t a).trans (valid L a).symm,depth a,fun s u =>
    Nat.le_trans (length _) (by have := minimal a s u; omega)⟩

theorem models (a : F α) (bad : ¬ Valid .k a) :
    ∃ M : Model α, Covered M (tower ((stock a).length+3) (a.md+1)) ∧
        ∃ x, ¬M.sat a x :=
  finite_model (S:=stock a) (fun _ h => (mem ..).mpr h) (Nat.le_refl _) bad
end IK.Shared
