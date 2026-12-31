import IK.ProofTest
/-! Realise every successful label simultaneously. The projection
onto the old model has the future lifting property wherever defined,
so it preserves all IPC formulas in the retained language, including
formulas with variables not mentioned in the stock. -/
namespace IK.Uniform
open F IPC Profiles Probe
variable {α : Type} [DecidableEq α]

structure World (s : Lab α) (M : Model α) where
  pt : M.W
  fuel : Nat
  c : Lab α
  good : Good s M pt fuel c

def expand (s : Lab α) (M : Model α) : Model (α ⊕ α) where
  W := World s M
  le u v := M.le u.pt v.pt ∧ u.c ⊆ v.c
  V p u := Sum.elim (fun a => M.V a u.pt) (fun b => atom (.inr b) ∈ u.c) p
  R _ _ := False
  refl _ := ⟨M.refl _,fun _ t => t⟩
  trans u v := ⟨M.trans u.1 v.1,fun _ e => v.2 (u.2 e)⟩
  mono := by
    intro p x y e z
    cases p
    · exact M.mono e.1 z
    · exact e.2 z
  forth e := e.elim
  back e := e.elim

variable {s : Lab α} {M : Model α}
theorem old_truth (u : World s M) {a : F α} (z : a.md = 0) :
    (X (expand s M)).sat a u ↔ M.sat a u.pt := by
  induction a generalizing u with
  | atom | bot => exact Iff.rfl
  | box | dia => simp [md] at z
  | conj a b i j | disj a b i j =>
    simp only [md] at z
    first
    | exact and_congr (i u (by omega)) (j u (by omega))
    | exact or_congr (i u (by omega)) (j u (by omega))
  | impl a b i j =>
    simp only [md] at z
    constructor
    · intro t y e h
      obtain ⟨k,d,g,p⟩ := u.good.follow e
      let v : World s M := ⟨y,k,d,p⟩
      exact (j v (by omega)).mp (t v ⟨e,g⟩ ((i v (by omega)).mpr h))
    · intro t v l h
      exact (j v (by omega)).mpr (t _ l.1 ((i v (by omega)).mp h))

theorem tracked (u : World s M) {a : Form α} (z : a.md = 0) (g : a.subs ⊆ s) :
    (expand s M).sat a u ↔ a ∈ u.c := by
  have t := u.good.localAt _ (g (mem_subs a))
  induction a generalizing u with
  | atom p =>
    cases p
    · exact (atom_test _).mp t
    · exact Iff.rfl
  | bot =>
    rw [localTest,condition] at t
    exact iff_of_false id t
  | box | dia => simp [md] at z
  | conj a b i j | disj a b i j | impl a b i j =>
    simp only [md] at z
    have la : a.subs ⊆ s := fun _ h => g (by simp [subs,h])
    have lb : b.subs ⊆ s := fun _ h => g (by simp [subs,h])
    have left (v : World s M) := i v (by omega) la (v.good.localAt _ (la (mem_subs _)))
    have right (v : World s M) := j v (by omega) lb (v.good.localAt _ (lb (mem_subs _)))
    first
    | exact (and_congr (left u) (right u)).trans ((condition.mp t).symm)
    | exact (or_congr (left u) (right u)).trans ((condition.mp t).symm)
    | constructor
      · intro p
        apply Classical.byContradiction
        intro n
        rcases (neg_test n).mp t with ⟨e,h⟩|⟨y,l,d,_,⟨f,e,h⟩,q⟩
        · exact h ((right u).mp (p u ((expand s M).refl _) ((left u).mpr e)))
        · let v : World s M := ⟨y,u.fuel-1,d,q⟩
          exact h ((right v).mp (p v ⟨l,f⟩ ((left v).mpr e)))
      · intro p v l k
        exact (right v).mpr ((pos_test (l.2 p)).mp
          (v.good.localAt _ (g (mem_subs _))) ((left v).mp k))
end IK.Uniform
