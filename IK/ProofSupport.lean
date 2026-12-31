import IK.ProofPitts
/-! The compiler introduces no new variables. In particular its
output contains only left variables of the input. -/
namespace IK.Uniform
open F IPC Profiles Probe
variable {α β : Type}

def Uses (T : α → Prop) (a : F α) := ∀ p, atom p ∈ a.subs → T p
def Safe (T : α → Prop) (p : Probe α) :=
  ∀ t ∈ p, Uses T t.1.val ∧ Uses T t.2.val

variable {T : α → Prop} {p q : Probe α} {a b : F α}

theorem Uses.conj (g : Uses T a) (h : Uses T b) : Uses T (F.conj a b) := by
  intro i e
  simp [subs] at e
  exact e.elim (g _) (h _)
theorem Uses.disj (g : Uses T a) (h : Uses T b) : Uses T (F.disj a b) := by
  intro i e
  simp [subs] at e
  exact e.elim (g _) (h _)
theorem Uses.impl (g : Uses T a) (h : Uses T b) : Uses T (F.impl a b) := by
  intro i e
  simp [subs] at e
  exact e.elim (g _) (h _)
theorem Uses.ff : Uses T bot := by simp [Uses,subs]
theorem Uses.tt : Uses T top := Uses.ff.impl Uses.ff

namespace Safe
theorem empty : Safe T no := by simp [Safe,no]
theorem triv : Safe T yes := by
  rintro t g
  obtain rfl := List.mem_singleton.mp g
  exact ⟨Uses.tt,Uses.ff⟩
theorem var {i} (h : T i) : Safe T (atomQ i) := by
  rintro t g
  obtain rfl := List.mem_singleton.mp g
  exact ⟨fun _ e => by simp [subs] at e; rwa [e],Uses.ff⟩
theorem ifQ (b : Prop) [Decidable b] : Safe T (cond b) := by
  unfold Probe.cond
  split
  · exact triv
  · exact empty
theorem union (g : Safe T p) (h : Safe T q) : Safe T (either p q) :=
  fun _ e => (List.mem_append.mp e).elim (g _) (h _)
theorem inter (g : Safe T p) (h : Safe T q) : Safe T (both p q) := by
  rintro t e
  obtain ⟨v,m,k⟩ := List.mem_flatMap.mp e
  obtain ⟨u,n,rfl⟩ := List.mem_map.mp k
  exact ⟨(g v m).1.conj (h u n).1,(g v m).2.disj (h u n).2⟩
theorem trueQ {a : Pure α} (g : Uses T a.val) : Safe T (holds a) := by
  rintro t e
  obtain rfl := List.mem_singleton.mp e
  exact ⟨g,Uses.ff⟩
theorem falseQ {a : Pure α} (g : Uses T a.val) : Safe T (misses a) := by
  rintro t e
  obtain rfl := List.mem_singleton.mp e
  exact ⟨Uses.tt,g⟩
theorem invert (g : Safe T p) : Safe T (neg p) := by
  induction p with
  | nil => exact triv
  | cons t l ih =>
    obtain ⟨h,k⟩ := g t List.mem_cons_self
    exact ((falseQ h).union (trueQ k)).inter (ih (fun _ m => g _ (List.mem_cons_of_mem _ m)))
theorem exclude_ok (g : Safe T p) : Uses T (exclude p).val := by
  induction p with
  | nil => exact Uses.tt
  | cons t l ih =>
    obtain ⟨h,k⟩ := g t List.mem_cons_self
    exact (h.impl k).conj (ih (fun _ m => g _ (List.mem_cons_of_mem _ m)))
theorem future (g : Safe T p) : Safe T (above p) := trueQ g.invert.exclude_ok
theorem eventually (g : Safe T p) : Safe T (later p) := falseQ g.exclude_ok
theorem allQ (l : List β) {f : β → Probe α} (g : ∀ i ∈ l, Safe T (f i)) :
    Safe T (every l f) := by
  induction l with
  | nil => exact triv
  | cons t l ih =>
    exact (g t List.mem_cons_self).inter (ih (fun _ m => g _ (List.mem_cons_of_mem _ m)))
theorem someQ (l : List β) {f : β → Probe α} (g : ∀ i ∈ l, Safe T (f i)) :
    Safe T (anyOf l f) := by
  induction l with
  | nil => exact empty
  | cons t l ih =>
    exact (g t List.mem_cons_self).union (ih (fun _ m => g _ (List.mem_cons_of_mem _ m)))
end Safe

variable [DecidableEq α] {s : Lab α}
def present (s : Lab α) (i : α) := atom (.inl i) ∈ s

theorem test_clean (s : Lab α) (n) (c : Lab α) : Safe (present s) (test s n c) := by
  induction n generalizing c with
  | zero => exact Safe.empty
  | succ n ih =>
    have g : Safe (present s) (here s c (test s n)) := by
      apply Safe.allQ
      intro a t
      cases a with
      | atom i =>
        cases i with
        | inl i =>
          have h : present s i := t
          rw [localTest]; split
          · exact Safe.var h
          · exact (Safe.var h).invert
        | inr => exact Safe.triv
      | box | dia => exact Safe.triv
      | bot | conj | disj => exact Safe.ifQ _
      | impl a b =>
        rw [localTest]
        split
        · exact Safe.ifQ _
        · exact (Safe.ifQ _).union (Safe.eventually (Safe.someQ _ fun d _ =>
            (Safe.ifQ _).inter (ih d)))
    exact g.inter ((g.union (Safe.someQ _ fun d _ => (Safe.ifQ _).inter (ih d))).future)

theorem clean (a : Form α) :
    Uses (present a.subs) ((pitts α).univ a) ∧ Uses (present a.subs) ((pitts α).exis a) := by
  have t (b) : Safe (present a.subs) (hitLabel a b) := by
    exact Safe.someQ _ (fun d _ => (Safe.ifQ _).inter (test_clean _ _ d))
  exact ⟨(t false).exclude_ok,(t true).invert.exclude_ok⟩
end IK.Uniform
