import IK.DistinctGlobal
/-!
The exact modal stock in Proposition 10.4. Keep one equation for
each distinct modal subformula, with no equations for propositional
subformulas. The output stock consists of the translated modal heads
and the additional box, each exactly once.
-/
namespace IK.Round.Distinct
open F Types IPC Established
variable {α : Type}

def isHead : F α → Bool
 | .box _ | .dia _ => true
 | _ => false

theorem isHead_iff (p : F α) : isHead p = true ↔ Modal p := by
  cases p <;> simp [isHead,Modal]

theorem inMatrix {p : F (F α)} (h : Modal p) (L : List (F α)) :
    p ∈ (H L).subs ↔ ∃ z ∈ L, Modal z ∧ p ∈ (equation z).subs := by
  induction L with
  | nil => simp [H,meet,no_top h]
  | cons x L ih =>
    have t : H (x::L) = conj (equation x) (H L) := rfl
    rw [t,at_conj h,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    cases x <;> simp [Modal,equation,no_top h]

theorem inStar {p : F (F α)} (h : Modal p) (L : List (F α)) :
    p ∈ L.map star ↔ ∃ z ∈ L, Modal z ∧ star z = p := by
  rw [List.mem_map]
  constructor
  · rintro ⟨z,e,rfl⟩
    exact ⟨z,e,by cases z <;> simp_all only [star,Modal],rfl⟩
  · rintro ⟨z,e,_,t⟩; exact ⟨z,e,t⟩

theorem updated_modal (L : List (F α)) (m : ∀ z ∈ L, Modal z)
    (p : F (F α)) (e : p ∈ update L) : Modal p := by
  rcases List.mem_cons.mp e with rfl|e
  · trivial
  obtain ⟨z,t,rfl⟩ := List.mem_map.mp e
  have := m z t
  cases z <;> first | trivial | contradiction

theorem updated_once (L : List (F α)) (m : ∀ z ∈ L, Modal z)
    (e : L.Nodup) : (update L).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,?_⟩
  · intro h
    obtain ⟨z,t,g⟩ := List.mem_map.mp h
    have := m z t
    cases z <;> cases L <;> simp [star,H,meet,top] at g
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ e
    intro x y u _ h g
    have mx := m x u
    apply h
    cases x <;> try contradiction
    all_goals cases y <;> simp [star] at g ⊢ <;> assumption

variable [DecidableEq α]
def heads (a : F α) := (Shared.stock a).filter isHead
def compress (a : F α) := flatten (heads a) a

theorem inHeads (a z : F α) : z ∈ heads a ↔ z ∈ a.subs ∧ Modal z := by
  simp [heads,Shared.stock,isHead_iff]

theorem modal_heads (a : F α) : ∀ z ∈ heads a, Modal z :=
  fun z t => ((inHeads a z).mp t).2

theorem stock_once (a : F α) : (heads a).Nodup :=
  List.Nodup.sublist List.filter_sublist (Shared.once _)

theorem new_once (a : F α) : (update (heads a)).Nodup :=
  updated_once _ (modal_heads a) (stock_once a)

theorem new_iff (a : F α) (p : F (F α)) :
    p ∈ update (heads a) ↔ p ∈ (compress a).subs ∧ Modal p := by
  by_cases h : Modal p
  · have eqH : p ∈ (H (heads a)).subs ↔ p ∈ (H a.subs).subs := by
      simp only [inMatrix h,inHeads,and_assoc,and_self, and_left_comm, and_comm]
    have eqM : p ∈ (heads a).map star ↔ p ∈ a.subs.map star := by
      simp only [inStar h,inHeads,and_assoc,and_self, and_left_comm, and_comm]
    rw [update,List.mem_cons,eqM,compress,flatten,at_impl h,subs,List.mem_cons,eqH,← occurrence h]
    simp only [h,and_true,or_assoc,or_comm,or_left_comm]
  · exact iff_of_false (fun g => h (updated_modal _ (modal_heads a) p g)) (fun g => h g.2)

theorem same (a : F α) (r) :
    Succeeds true a.subs a r ↔ Succeeds true (compress a).subs (compress a) r := by
  have old : Succeeds true a.subs a r ↔ Succeeds true (heads a) a r :=
    ⟨change_list _ _ _ (fun z t m => (inHeads a z).mpr ⟨t,m⟩),
     change_list _ _ _ (fun z t _ => ((inHeads a z).mp t).1)⟩
  refine old.trans ((flatten_all _ _ _).trans ?_)
  exact ⟨change_list _ _ _ (fun z t _ => ((new_iff a z).mp t).1),
    change_list _ _ _ (fun z t m => (new_iff a z).mpr ⟨t,m⟩)⟩

theorem ipc (a : F α) (r) :
    Ent (stage true a.subs r) (sharp a) ↔
      Ent (stage true (compress a).subs r) (sharp (compress a)) :=
  (atomized _ _ _ _ _).trans ((same a r).trans (atomized _ _ _ _ _).symm)
end IK.Round.Distinct
