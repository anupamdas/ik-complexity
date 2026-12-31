import IK.ProofFewSyntax
/-! Proof of the history implication. The case splitter is used
contrapositively to find a complete valuation that still misses t. -/
namespace IK.Few
open F IPC Types Round Lifting Classical
variable {K L : Frame} {X Y : Point K} {x y : K.W} {n i w : Nat} {G a : Form} {P : PI}

def D (n w : Nat) (X : Point K) (x : K.W) :=
  ∀ i, i < n → X.v (out i (w.testBit i)) x
def Pattern (n w : Nat) (X : Point K) (x : K.W) :=
  ∀ i, i < n → holds X (lit i (w.testBit i)) x

theorem Pattern.more (p : Pattern n w X x) (l : K.le x y) : Pattern n w X y :=
  fun i b => X.model.persist _ l (p i b)

theorem Pattern.iffD (p : Pattern n w X x) : holds X (A n) x ↔ D n w X x := by
  constructor
  · intro h i b
    have j := each_at.mp h _ (List.mem_range.mpr b)
    have t' := p i b
    cases e : w.testBit i
    · rw [e] at t'; exact j.1 _ (K.refl _) t'
    · rw [e] at t'; exact j.2 _ (K.refl _) t'
  · intro h
    apply each_at.mpr
    intro i b
    have j := h _ (List.mem_range.mp b)
    have v := p _ (List.mem_range.mp b)
    cases e : w.testBit i <;> rw [e] at j v
    · exact ⟨fun _ l _ => X.mono l j,fun y l t' => (v y l t').elim⟩
    · exact ⟨fun y l t' => False.elim (t' y (K.refl _) (X.mono l v)),fun _ l _ => X.mono l j⟩

theorem split (h : holds X (J i) x) (b : ¬ X.v t x) :
    ∃ y, K.le x y ∧ ¬ X.v t y ∧ (X.v (bit i) y ∨ ∀ z, K.le y z → ¬ X.v (bit i) z) := by
  apply byContradiction
  intro no
  apply b
  exact h x (K.refl _) (fun y l v => byContradiction (fun g => no ⟨y,l,g,.inl v⟩))
    x (K.refl _) (fun y l v => byContradiction (fun g => no ⟨y,l,g,.inr v⟩))

theorem cases_word (h : holds X (H n G) x) (b : ¬ X.v t x) :
    ∃ y, K.le x y ∧ ¬ X.v t y ∧ ∃ w, w < 2^n ∧ Pattern n w X y := by
  have pick (i : Nat) (hi : i ≤ n) : ∃ y, K.le x y ∧ ¬ X.v t y ∧
      ∀ j, j < i → X.v (bit j) y ∨ ∀ z, K.le y z → ¬ X.v (bit j) z := by
    induction i with
    | zero => exact ⟨x,K.refl _,b,by simp⟩
    | succ i ih =>
      obtain ⟨y,l,q,r⟩ := ih (by omega)
      have v : holds X (J i) y := X.model.persist _ l (each_at.mp h.2.1 _ (List.mem_range.mpr hi))
      obtain ⟨z,k,j,s⟩ := split v q
      refine ⟨z,K.trans l k,j,?_⟩
      intro a u
      by_cases m : a = i
      · rwa [m]
      · exact (r a (by omega)).imp (X.mono k) (fun d w e => d w (K.trans k e))
  obtain ⟨y,l,q,r⟩ := pick n (Nat.le_refl _)
  obtain ⟨w,v,u⟩ := Double.put_bits (fun i => decide (X.v (bit i) y)) n
  refine ⟨y,l,q,w,v,?_⟩
  intro i j
  rw [u i j]
  by_cases f : X.v (bit i) y
  · rw [decide_eq_true f]; exact f
  · rw [decide_eq_false f]; exact (r _ j).resolve_left f

def Past (n : Nat) (T : List Nat) (X : Point K) (x : K.W) :=
  ∀ w ∈ T, ∀ y, K.le x y → D n w X y → X.v (box (C n)) y ∧ holds X (C n) y

theorem finish {T : List Nat} (p : Past n T X x) (h : holds X (H n G) x)
    (j : Pattern n w X x) (m : w ∈ T) : X.v t x := by
  apply h.2.2.2.1 x (K.refl _)
  intro y l g
  exact (p w m y l ((j.more l).iffD.mp g)).2 y (K.refl _) g

theorem past_step {T : List Nat} (g : Tests n G) (p : Past n T X x)
    (h : holds X (H n G) x) (b : X.v (box (H n G)) x)
    (j : Pattern n w X x) {u : L.W} (q : Cover L K) (l : K.le x (q.π u))
    {Z : Point L} (e : Edge (stock n G) (X.pull q) Z u) :
    Past n (w::T) Z u := by
  intro v m z k d
  have e' := e.more k
  have r := K.trans l (q.up k)
  have f' : holds X (H n G) (q.π z) := X.model.persist _ r h
  have h' : holds (X.pull q) G z := (X.lift q _ (md_sharp _) _).mpr f'.1
  have a' : holds Z (H n G) z := (e'.bx mem_H (X.mono r b)).1
  have d' : D n v X (q.π z) :=
    fun i a => g.transfers (mono_edge stockG e') h' a'.1 i a _ (d i a)
  have u' : X.v (box (C n)) (q.π z) := by
    rcases List.mem_cons.mp m with rfl|a
    · exact f'.2.2.1 _ (K.refl _) ((j.more r).iffD.mpr d')
    · exact (p v a _ r d').1
  exact (e'.bx mem_C u').symm

theorem history (g : Tests n G) (r : Nat) (T : List Nat) (nd : T.Nodup)
    (sz : 2^n ≤ r+T.length) (ran : ∀ i ∈ T, i < 2^n)
    (st : Stage P (stock n G) r X x) (h : holds X (H n G) x)
    (b : X.v (box (H n G)) x) (p : Past n T X x) : X.v t x := by
  induction r generalizing K T with
  | _ =>
    apply byContradiction
    intro no
    obtain ⟨y,l,u,w,j,q⟩ := cases_word h no
    have h' : holds X (H n G) y := X.model.persist _ l h
    have p' : Past n T X y := fun v m z k => p _ m _ (K.trans l k)
    have m : w ∉ T := fun i => u (finish p' h' q i)
    have nd' := List.nodup_cons.mpr ⟨m,nd⟩
    have ran' : ∀ i ∈ w::T, i < 2^n := by
      intro i f; rcases List.mem_cons.mp f with rfl|v; exact j; exact ran i v
    first
    | have sub : w::T ⊆ List.range (2^n) := fun _ a => List.mem_range.mpr (ran' _ a)
      have len := Diagram.nodup_le nd' sub
      simp only [List.length_cons,List.length_range] at len
      omega
    | rename_i r ih
      apply u
      apply h'.2.2.2.2 y (K.refl _)
      apply (st.more l).bx (Nat.lt_succ_self _) mem_t
      apply byContradiction
      intro t'
      obtain ⟨L,q',z,Z,k,e,s,v⟩ := needU t'
      have bh := X.mono l b
      have hh := e.bx mem_H (X.mono k bh)
      exact v (ih (w::T) nd' (by simp only [List.length_cons]; omega) ran' s hh.1 hh.2
        (past_step g p' h' bh q q' k e))

theorem upper (P : PI) (g : Tests n G) :
    Ent (E P true (stock n G) (2^n)) (sharp (formula n G)) := by
  intro M x e
  apply (ordinary M _ (md_sharp _) _).mp
  intro y l h
  exact history g _ [] (.nil) (Nat.le_refl _) (by simp)
    ((ordinary M _ (E_md ..) _).mpr (M.persist _ l e)) h.1 h.2 (by simp [Past])

end IK.Few
