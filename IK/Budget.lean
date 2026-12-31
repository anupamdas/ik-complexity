import IK.Unrolling
/-! Lemma C.3. A budget is its initial segment of affordable indices.
The full segment represents infinity. We derive both lifts after deletion. -/
namespace IK.Budget
open F Round IPC
variable {α : Type} {N : Model (F α)}

structure Plan (N : Model (F α)) where
  pay : N.W → Nat → Prop
  zero : ∀ x, pay x 0
  down : ∀ {x k r}, k ≤ r → pay x r → pay x k
  constant : ∀ {x y}, N.le x y → ∀ r, pay x r ↔ pay y r

variable (B : Plan N)

def keep (x y : N.W) :=
  N.R x y ∧ B.pay x 1 ∧ ∀ k, B.pay x (k+1) → B.pay y k

def thin : Model (F α) where
  W := N.W
  V := N.V
  le := N.le
  R := keep B
  mono := N.mono
  refl := N.refl
  trans := N.trans
  forth := by
    rintro x y u ⟨r,p,k⟩ l
    obtain ⟨v,e,t⟩ := N.forth r l
    exact ⟨v,⟨e,(B.constant l _).mp p,fun i h =>
      (B.constant t _).mp (k i ((B.constant l _).mpr h))⟩,t⟩
  back := by
    rintro x y v ⟨r,p,k⟩ t
    obtain ⟨u,e,l⟩ := N.back r t
    exact ⟨u,⟨e,(B.constant l _).mp p,fun i h =>
      (B.constant t _).mp (k i ((B.constant l _).mpr h))⟩,l⟩

theorem unchanged (a : F (F α)) (m : a.md = 0) (x : N.W) :
    (thin B).sat a x ↔ N.sat a x := by
  induction a generalizing x with
  | atom | bot => exact Iff.rfl
  | box | dia => simp [md] at m
  | conj a b i j | disj a b i j | impl a b i j =>
    simp only [md] at m
    have u := i (by omega)
    have v := j (by omega)
    first
    | exact and_congr (u x) (v x)
    | exact or_congr (u x) (v x)
    | exact forall_congr' fun y => imp_congr Iff.rfl (imp_congr (u y) (v y))

structure Obligations (S : List (F α)) : Prop where
  boxes : ∀ {x y a}, N.R x y → box a ∈ S → N.V (box a) x →
    N.sat (sharp a) y ∧ N.V (box a) y
  diamonds : ∀ {x y a}, N.R x y → dia a ∈ S →
    N.sat (sharp a) y ∨ N.V (dia a) y → N.V (dia a) x
  missing : ∀ {x a}, B.pay x 1 → box a ∈ S → ¬N.V (box a) x →
    ∃ u v, N.le x u ∧ keep B u v ∧ ¬N.sat (sharp a) v
  present : ∀ {x a}, B.pay x 1 → dia a ∈ S → N.V (dia a) x →
    ∃ y, keep B x y ∧ N.sat (sharp a) y

variable {B} {S : List (F α)} {x : N.W} {r : Nat}

theorem one (h : Obligations B S) (p : B.pay x 1) :
    (thin B).sat (delta true S) x := by
  apply (meet_sat ..).mpr
  intro u m
  obtain ⟨a,t,rfl⟩ := List.mem_map.mp m
  cases a with
  | box a =>
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro y _ f z l w e
      exact (unchanged B _ (md_sharp a) w).mpr (h.boxes e.1 t (N.mono l f)).1
    · intro y l g
      apply Classical.byContradiction
      intro c
      obtain ⟨z,w,k,e,f⟩ := h.missing ((B.constant l _).mp p) t c
      exact f ((unchanged B _ (md_sharp a) w).mp (g z k w e))
    · intro y _ f z l w e
      exact (h.boxes e.1 t (N.mono l f)).2
  | dia a =>
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro y l f
      obtain ⟨z,e,u⟩ := h.present ((B.constant l _).mp p) t f
      exact ⟨z,e,(unchanged B _ (md_sharp a) z).mpr u⟩
    · rintro y l ⟨z,e,u⟩
      exact h.diamonds e.1 t (.inl ((unchanged B _ (md_sharp a) z).mp u))
    · rintro y l ⟨z,e,u⟩
      exact h.diamonds e.1 t (.inr u)
  | _ => exact (thin B).always

theorem affordable (h : Obligations B S) (p : B.pay x r) :
    (thin B).sat (theta (delta true S) r) x := by
  induction r generalizing x with
  | zero => exact (thin B).always
  | succ k ih =>
    refine ⟨one h (B.down (by omega) p),?_⟩
    intro u l v e
    exact ih (e.2.2 k ((B.constant l _).mp p))

theorem stages (P : Pitts (F α)) (h : Obligations B S) (p : B.pay x r) :
    N.sat (E P true S r) x :=
  (unchanged B _ (E_md P true S r) x).mp (theta_E P r (affordable h p))

theorem delay (h : Obligations B S) (p : B.pay x r) {a} (e : ¬N.sat (sharp a) x) :
    ¬Succeeds true S a r := by
  intro t
  exact e ((unchanged B _ (md_sharp a) x).mp
    (t (thin B) trivial x x (N.refl x) (affordable h p)))
end IK.Budget
