import IK.IndexedForest

/-!
Semantic correctness of the bounded forest game. A list has a budget
for its total number of nodes, across all of its roots. The algorithm
does not check the class or pruning restrictions. They are used only to
prove that enough room is available for a successful play.
-/

namespace IK.Indexed
open Profiles Diagram Resource
variable {α : Type} {S : List (F α)} {p : Code α} {l : Forest α} {r b c k d : Nat}

theorem Fits.mono (e : Fits S r b l) (v : b ≤ c) : Fits S r c l := by
  induction e generalizing c with
  | nil => exact .nil
  | leaf u a t ih =>
    cases c with
    | zero => omega
    | succ c => exact .leaf u a (ih (by omega))
  | @cons r b i j t l cs u a eq f g _ ih =>
    cases c with
    | zero => omega
    | succ c => exact .cons u a (j:=c-i) (by omega) f (ih (by omega))

theorem Fits.length (e : Fits S r b l) : l.length ≤ b := by
  induction e with
  | nil => simp
  | leaf => simp only [List.length_cons]; omega
  | cons => simp only [List.length_cons]; omega

theorem Fits.subset (e : Fits S r b l) (m : p ∈ l) : lab p ⊆ S := by
  induction e with
  | nil => contradiction
  | leaf u _ _ ih | cons u _ _ _ _ _ ih =>
    rcases List.mem_cons.mp m with rfl|a
    · exact u
    · exact ih a

theorem Fits.member (e : Fits S r b l) (m : p ∈ l) :
    (lab p).length ≤ S.length ∧ Fits S (r-1) b (kids p) ∧ (r = 0 → kids p = []) := by
  induction e with
  | nil => contradiction
  | leaf u a t ih =>
    rcases List.mem_cons.mp m with rfl|v
    · exact ⟨a,.nil,fun _ => rfl⟩
    · obtain ⟨j,f,g⟩ := ih v
      exact ⟨j,f.mono (by omega),g⟩
  | cons u a eq f g _ ih =>
    rcases List.mem_cons.mp m with rfl|v
    · exact ⟨a,f.mono (by omega),by omega⟩
    · obtain ⟨j,x,y⟩ := ih v
      exact ⟨j,x.mono (by omega),y⟩

/-- Each tree gets its own maximal node budget, shared by its children. -/
theorem pack (h : ∀ q ∈ l, Diagram.Fits S r q ∧ Small S.length r q) :
    Fits S r (l.length * slots S.length r) l := by
  induction r generalizing l with
  | zero =>
    induction l with
    | nil => exact .nil
    | cons p l ih =>
      cases p with
      | node L cs =>
        obtain ⟨e,g⟩ := h _ List.mem_cons_self
        have v : cs = [] := g.2
        subst cs
        rw [List.length_cons,Nat.succ_mul,slots]
        exact .leaf e.label g.1 (ih (fun q m => h q (List.mem_cons_of_mem _ m)))
  | succ r lower =>
    induction l with
    | nil => exact .nil
    | cons p l ih =>
      cases p with
      | node L cs =>
        obtain ⟨e,g⟩ := h _ List.mem_cons_self
        have children : Fits S r (cards S.length r * slots S.length r) cs :=
          (lower (l:=cs) (fun q m => ⟨e.2 q m,g.2.2 q m⟩)).mono (Nat.mul_le_mul_right _ g.2.1)
        have tail := ih (fun q m => h q (List.mem_cons_of_mem _ m))
        rw [List.length_cons,Nat.succ_mul,slots_step,← Nat.add_assoc,← slots_step]
        exact .cons e.label g.1 (by omega) children tail

/-- A winning pruned block yields a winning forest. -/
theorem of_block (e : Block S d k p) (t : k ≤ r) (s : slots S.length d ≤ b) :
    Alive S d (b*b) r p := by
  induction k generalizing r p with
  | zero => contradiction
  | succ k ih =>
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨l,m,v,f⟩ := e
      have u : Fits S d (b*b) l := by
        apply Fits.mono (pack (fun q w => ?_)) (Nat.mul_le_mul (Nat.le_trans v s) s)
        have g := (f q w).1
        exact ⟨g.1,shape_small g.2 g.1⟩
      refine ⟨l,u,m,?_⟩
      intro q w i z o a h y
      obtain ⟨loc,req⟩ := (f q w).2.2 i z o a h y
      refine ⟨loc,req_mono ?_ req⟩
      rintro x (j|⟨_,j⟩)
      · exact .inl j
      · exact .inr (ih j (by omega))

/-- Closure requires no restrictions other than the local and request tests. -/
theorem closed (S : List (F α)) (d b : Nat) :
    Closed S d (fun p => ∃ k, Alive S d b k p) := by
  intro i s o a m t
  obtain ⟨p,⟨_|k,e⟩,u⟩ := single o
  · contradiction
  obtain ⟨l,f,v,g⟩ := e
  obtain ⟨loc,req⟩ := g p v i s u a m t
  refine ⟨loc,req_mono ?_ req⟩
  rintro q (n|z)
  · exact ⟨k+1,l,f,n,g⟩
  · exact ⟨k,z⟩

theorem answer (a : F α) [DecidableEq α] :
    let S := Shared.stock a
    let B := tower (S.length+3) a.md
    (¬Valid .k a) ↔ ∃ p, Alive S a.md (B*B) B p ∧ a ∉ lab p := by
  obtain ⟨h,cl⟩ := stock_input a
  obtain ⟨s,t,_⟩ := basic (Shared.stock a).length a.md
  constructor
  · intro non
    obtain ⟨p,e,v⟩ := (blocks a h cl (Nat.le_refl _)).mp non
    exact ⟨p,of_block e t s,v⟩
  · rintro ⟨p,e,v⟩ valid
    exact v ((Diagram.truth (closed _ _ _) a h (.root ⟨_,e⟩) (Nat.le_refl _)).mp
      (valid (Diagram.world _ _) trivial _))

end IK.Indexed
