import IK.ProofResults
import IK.Costs
/-! Remove the auxiliary stock from the round-by-round equivalence.
The modal entries of the actual output list are exactly the required
ones. Nonmodal entries have a tautological rule at every budget. -/
namespace IK.Round
open F Types IPC Established
variable {α : Type} {q : F α} {S T : List (F α)}

def Included (S T : List (F α)) := ∀ p ∈ S, Modal p → p ∈ T

theorem shift (b : Bool) (g : Included S T) (M : Model (F α)) (x : M.W) (r) :
    M.sat (theta (delta b T) r) x → M.sat (theta (delta b S) r) x := by
  induction r generalizing x with
  | zero => exact id
  | succ r ih =>
    intro h
    refine ⟨(meet_sat ..).mpr ?_,fun y e z t => ih z (h.2 y e z t)⟩
    intro f m
    obtain ⟨p,a,rfl⟩ := List.mem_map.mp m
    cases p with
    | box | dia => exact delta_get h.1 (g _ a trivial)
    | _ => exact M.always

theorem change_list (b : Bool) (a : F α) (r) (g : Included S T) :
    Succeeds b S a r → Succeeds b T a r :=
  fun p M e x y l t => p M e x y l (shift b g M y r t)

theorem at_conj (h : Modal q) (a b : F α) :
    q ∈ (conj a b).subs ↔ q ∈ a.subs ∨ q ∈ b.subs := by
  have n : q ≠ conj a b := by rintro rfl; contradiction
  simp [subs,n]
theorem at_disj (h : Modal q) (a b : F α) :
    q ∈ (disj a b).subs ↔ q ∈ a.subs ∨ q ∈ b.subs := by
  have n : q ≠ disj a b := by rintro rfl; contradiction
  simp [subs,n]
theorem at_impl (h : Modal q) (a b : F α) :
    q ∈ (impl a b).subs ↔ q ∈ a.subs ∨ q ∈ b.subs := by
  have n : q ≠ impl a b := by rintro rfl; contradiction
  simp [subs,n]
theorem no_atom (h : Modal q) (p : α) : q ∉ (atom p).subs := by
  simp only [subs,List.mem_singleton]; rintro rfl; contradiction
theorem no_bot (h : Modal q) : q ∉ (bot : F α).subs := by
  simp only [subs,List.mem_singleton]; rintro rfl; contradiction
theorem no_top (h : Modal q) : q ∉ (top : F α).subs := by
  simp [top,at_impl h,no_bot h]

variable {p : F (F α)}
theorem pieces (h : Modal p) (L K : List (F α)) :
    p ∈ (H (L++K)).subs ↔ p ∈ (H L).subs ∨ p ∈ (H K).subs := by
  induction L with
  | nil => simp [H,meet,no_top h]
  | cons a L ih =>
    unfold H at *
    simp only [List.cons_append,List.map_cons,meet,at_conj h,ih,or_assoc]

theorem occurrence (h : Modal p) (a : F α) :
    (p ∈ (star a).subs ∨ p ∈ (H a.subs).subs) ↔ p ∈ a.subs.map star := by
  have cons (b : F α) (L : List (F α)) :
      p ∈ (H (b::L)).subs ↔ p ∈ (equation b).subs ∨ p ∈ (H L).subs := at_conj h _ _
  have none : p ∉ (H ([] : List (F α))).subs := no_top h
  have diff (z : F (F α)) (f : ¬Modal z) : p ≠ z := by rintro rfl; contradiction
  induction a with
  | atom a | bot =>
    simp only [subs,star,cons,equation,no_top h,none,List.map_cons,List.map_nil,
      List.mem_cons,List.mem_nil_iff,or_false]
  | box a ih =>
    rw [subs,star,subs,cons,equation,iffF,at_conj h,at_impl h,at_impl h]
    simp only [List.mem_cons,List.map_cons,star,no_atom h,or_false,false_or]
    simp only [← ih,or_self,or_assoc]
  | dia a ih =>
    rw [subs,star,subs,cons,equation,iffF,at_conj h,at_impl h,at_impl h]
    simp only [List.mem_cons,List.map_cons,star,no_atom h,or_false,false_or]
    simp only [← ih,or_self,or_assoc]
  | conj a b i j =>
    rw [subs,star,at_conj h,List.cons_append,cons,pieces h]
    have z := diff (conj (star a) (star b)) (by simp [Modal])
    simp only [equation,List.mem_cons,List.map_cons,List.map_append,List.mem_append,star,no_top h,z,false_or]
    simp only [← i,← j,or_assoc,or_left_comm,or_comm]
  | disj a b i j =>
    rw [subs,star,at_disj h,List.cons_append,cons,pieces h]
    have z := diff (disj (star a) (star b)) (by simp [Modal])
    simp only [equation,List.mem_cons,List.map_cons,List.map_append,List.mem_append,star,no_top h,z,false_or]
    simp only [← i,← j,or_assoc,or_left_comm,or_comm]
  | impl a b i j =>
    rw [subs,star,at_impl h,List.cons_append,cons,pieces h]
    have z := diff (impl (star a) (star b)) (by simp [Modal])
    simp only [equation,List.mem_cons,List.map_cons,List.map_append,List.mem_append,star,no_top h,z,false_or]
    simp only [← i,← j,or_assoc,or_left_comm,or_comm]

def flattenQuery (a : F α) := flatten a.subs a

theorem minimal (h : Modal p) (a : F α) :
    p ∈ (flattenQuery a).subs ↔ p ∈ update a.subs := by
  rw [flattenQuery,flatten,at_impl h,subs,List.mem_cons,update,List.mem_cons,← occurrence h]
  simp only [or_assoc,or_left_comm,or_comm]

theorem exact_stock (a : F α) (r) :
    Succeeds true a.subs a r ↔ Succeeds true (flattenQuery a).subs (flattenQuery a) r :=
  (flatten_all a.subs a r).trans
    ⟨change_list _ _ _ (fun _ t h => (minimal h a).mpr t),
     change_list _ _ _ (fun _ t h => (minimal h a).mp t)⟩

theorem exact_IPC [DecidableEq α] (a : F α) (r) :
    Ent (stage true a.subs r) (sharp a) ↔
      Ent (stage true (flattenQuery a).subs r) (sharp (flattenQuery a)) :=
  (atomized _ _ _ _ _).trans ((exact_stock a r).trans (atomized _ _ _ _ _).symm)

theorem split_cost (L K : List (F α)) :
    (H (L++K)).len+3 = (H L).len+(H K).len := by
  induction L with
  | nil => simp [H,meet,top,len,Nat.add_comm]
  | cons a L ih =>
    unfold H at *
    simp only [List.cons_append,List.map_cons,meet,len]
    omega

theorem linear_pieces (a : F α) :
    2*(star a).len + (H a.subs).len ≤ 10*a.len + 3 := by
  have cons (b : F α) (L : List (F α)) :
      (H (b::L)).len = 1+(equation b).len+(H L).len := rfl
  induction a with
  | atom a | bot => simp [subs,star,H,meet,equation,top,len]
  | box a ih | dia a ih =>
    simp only [subs,star,cons,equation,iffF,len]
    omega
  | conj a b i j | disj a b i j | impl a b i j =>
    have := split_cost a.subs b.subs
    simp only [subs,List.cons_append,star,cons,equation,top,len]
    omega

theorem linear_flattenQuery (a : F α) :
    (flattenQuery a).md ≤ 2 ∧ (flattenQuery a).len ≤ 10*a.len+5 := by
  have := linear_pieces a
  exact ⟨flatten_md .., by simp only [flattenQuery,flatten,len]; omega⟩

theorem shallow_every_round {a : F α} {r : Nat} (d : a.md ≤ r) :
    let b := flattenQuery (guard 0 a)
    b.md ≤ 2 ∧ b.len ≤ 30*a.len+5 ∧ (Succeeds true b.subs b r ↔ Valid .k a) := by
  have t := linear_flattenQuery (guard 0 a)
  have := guard_len 0 a
  exact ⟨t.1,by omega,(exact_stock _ _).symm.trans (guarded_round d)⟩
end IK.Round
