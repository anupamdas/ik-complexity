import IK.Prune
/-! Class codes for §3.4. The two coordinates record the root label
and the downwards closure of the children. -/
namespace IK.Diagram
open Profiles Classical
variable {α β : Type} {S : List (F α)} {p q r : Code α} {i d : Nat}

theorem sub_stock {s t : List β} (h : s ∈ subsets t) : s ⊆ t := by
  induction t generalizing s with
  | nil => simp [subsets] at h; simp [h]
  | cons a t ih =>
    rcases List.mem_append.mp h with e|e
    · exact fun _ m => List.mem_cons_of_mem _ (ih e m)
    · obtain ⟨l,g,rfl⟩ := List.mem_map.mp e
      exact List.cons_subset_cons _ (ih g)

def Fits (S : List (F α)) : Nat → Code α → Prop
 | 0,p => lab p ∈ subsets S
 | i+1,p => lab p ∈ subsets S ∧ ∀ c ∈ kids p, Fits S i c

theorem Fits.label (h : Fits S i p) : lab p ⊆ S := by
  cases i with
  | zero => exact sub_stock h
  | succ => exact sub_stock h.1

theorem Fits.fold (h : Fits S i p) (e : Fold i p q) : Fits S i q := by
  induction i generalizing p q with
  | zero => rw [Fits,← e.label]; exact h
  | succ i ih =>
    refine ⟨by rw [← e.label]; exact h.1,?_⟩
    intro b m
    obtain ⟨a,t,f⟩ := e.2.2 b m
    exact ih (h.2 a t) f

theorem fits_code (h : p ∈ codes S i) : Fits S i p := by
  induction i generalizing p with
  | zero =>
    obtain ⟨l,m,rfl⟩ := List.mem_map.mp h
    exact m
  | succ i ih =>
    obtain ⟨l,m,e⟩ := List.mem_flatMap.mp h
    obtain ⟨cs,k,rfl⟩ := List.mem_map.mp e
    exact ⟨m,fun _ e => ih (sub_stock k e)⟩

def Same (i : Nat) (p q : Code α) := Dom i p q ∧ Dom i q p

theorem Same.symm (e : Same i p q) : Same i q p := ⟨e.2,e.1⟩
theorem Same.trans (h : Same i p q) (e : Same i q r) : Same i p r :=
  ⟨dom_trans h.1 e.1,dom_trans e.2 h.2⟩

noncomputable def bits (l : List β) (P : β → Prop) := l.filter fun b => decide (P b)
@[simp] theorem mem_bits {l : List β} {P : β → Prop} {b : β} :
    b ∈ bits l P ↔ b ∈ l ∧ P b := by simp [bits]
theorem bits_below (l : List β) {P Q : β → Prop} (h : ∀ a, P a → Q a) :
    (bits l P).Sublist (bits l Q) := by
  have eq : bits (bits l Q) P = bits l P := by
    unfold bits
    rw [List.filter_filter]
    congr 1
    funext a
    by_cases g : P a
    · simp [g,h a g]
    · simp [g]
  rw [← eq]
  exact List.filter_sublist

def below (i : Nat) (p c : Code α) := ∃ a ∈ kids p, Dom i c a
noncomputable def rep (S : List (F α)) : Nat → Code α → Code α
 | 0,p => .node (bits S (· ∈ lab p)) []
 | i+1,p => .node (bits S (· ∈ lab p)) (bits (codes S i) (below i p))

theorem rep_mem (S : List (F α)) (i) (p) : rep S i p ∈ codes S i := by
  cases i with
  | zero => exact List.mem_map.mpr ⟨_,subset_mem _ _,rfl⟩
  | succ => exact cross_mem _ (subset_mem _ _) (subset_mem _ _)

theorem rep_same (h : Fits S i p) : Same i p (rep S i p) := by
  have l : lab p ⊆ lab (rep S i p) ∧ lab (rep S i p) ⊆ lab p := by
    cases i <;> simp only [rep,lab] <;> exact
      ⟨fun _ m => mem_bits.mpr ⟨h.label m,m⟩,fun _ e => (mem_bits.mp e).2⟩
  induction i generalizing p with
  | zero => exact l
  | succ i ih =>
    refine ⟨⟨l.1,?_⟩,⟨l.2,?_⟩⟩
    · intro a m
      have u := h.2 a m
      have v := ih u (by
        cases i <;> simp only [rep,lab] <;> exact
          ⟨fun _ t => mem_bits.mpr ⟨u.label t,t⟩,fun _ e => (mem_bits.mp e).2⟩)
      exact ⟨_,mem_bits.mpr ⟨rep_mem S i a,a,m,v.2⟩,v.1⟩
    · intro a m
      exact (mem_bits.mp m).2

def heightCap (n : Nat) : Nat → Nat
 | 0 => n
 | i+1 => n + cards n i

noncomputable def weight (S : List (F α)) (i : Nat) (p : Code α) :=
  (lab (rep S i p)).length + (kids (rep S i p)).length

theorem weight_le (S : List (F α)) (i) (p) : weight S i p ≤ heightCap S.length i := by
  cases i with
  | zero => simp [weight,rep,lab,kids,heightCap,bits,List.length_filter_le]
  | succ i =>
    simp only [weight,rep,lab,kids,heightCap,bits,← count_codes S i]
    exact Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)

theorem weight_lt (hp : Fits S i p) (hq : Fits S i q) (f : Dom i p q) (g : ¬Dom i q p) :
    weight S i p < weight S i q := by
  have le : lab p ⊆ lab q := by cases i; exact f; exact f.1
  have a : (lab (rep S i p)).Sublist (lab (rep S i q)) := by
    cases i <;> exact bits_below S (fun _ m => le m)
  have b : (kids (rep S i p)).Sublist (kids (rep S i q)) := by
    cases i with
    | zero => exact .slnil
    | succ i =>
      apply bits_below
      rintro c ⟨x,u,v⟩
      obtain ⟨y,e,w⟩ := f.2 x u
      exact ⟨y,e,dom_trans v w⟩
  have la := a.length_le
  have lb := b.length_le
  unfold weight
  apply byContradiction
  intro hn
  have x := a.eq_of_length (by omega)
  have y := b.eq_of_length (by omega)
  have eq : rep S i p = rep S i q := by
    cases i <;> simp only [rep,lab,kids] at x y ⊢ <;> rw [x] <;> try rw [y]
  have z := (rep_same hq).1
  rw [← eq] at z
  exact g (dom_trans z (rep_same hp).2)

theorem chain_bound {l : List (Code α)} (fit : ∀ a ∈ l, Fits S i a)
    (chain : l.Pairwise fun p q => Dom i p q ∧ ¬Dom i q p) :
    l.length ≤ heightCap S.length i + 1 := by
  suffices ∀ k, k ≤ heightCap S.length i + 1 → (∀ a ∈ l, k ≤ weight S i a) → l.length + k ≤ heightCap S.length i + 1 by
    exact this 0 (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  induction l with
  | nil => intro k g _; simpa
  | cons a t ih =>
    obtain ⟨h,g⟩ := List.pairwise_cons.mp chain
    have qa := fit a List.mem_cons_self
    have qt := fun b m => fit b (List.mem_cons_of_mem a m)
    intro k _ hl
    have u := hl a List.mem_cons_self
    have v := weight_le S i a
    cases t with
    | nil => simp; omega
    | cons b r =>
      have e := ih qt g (weight S i a + 1) (by omega)
        (fun c m => weight_lt qa (qt c m) (h c m).1 (h c m).2)
      simp only [List.length_cons] at e ⊢
      omega
end IK.Diagram
