import IK.Polarity
/-! The four signed types over one varying name in Proposition A.1.
An asymmetric relation suffices for both signs of implication. -/
namespace IK.Types
open F Polarity Classical
variable {α : Type} {S : List (F α)} {p c : F α}
  {M N : Model (F α)} {x : M.W} {y : N.W}

def Modal : F α → Prop
 | .box _ | .dia _ => True
 | _ => False

def pos : F α → Bool
 | .box _ => true
 | _ => false

def Rest (S : List (F α)) (c p : F α) :=
  ∀ a ∈ S, Modal a → a = c ∨ a = p

def Z (M : Model (F α)) (x : M.W) (p : F α) :=
  ∀ t, M.le x t → ¬M.V p t
def D (M : Model (F α)) (x : M.W) (p : F α) :=
  ∀ t, M.le x t → ¬Z M t p

structure Rel (p : F α) (M N : Model (F α)) (x : M.W) (y : N.W) : Prop where
  now : M.V p x → N.V p y
  never : Z N y p → Z M x p
  dense : D M x p → D N y p

theorem Rel.forth (h : Rel p M N x y) {u} (e : M.le x u) :
    ∃ v, N.le y v ∧ Rel p M N u v := by
  by_cases m : Z N y p
  · have g := h.never m
    have z : Z M u p := fun w f => g w (M.trans e f)
    exact ⟨y,N.refl _,fun t => False.elim (z u (M.refl _) t),fun _ => z,
      fun t => False.elim (t u (M.refl _) z)⟩
  · have g : ∃ v, N.le y v ∧ N.V p v :=
      byContradiction fun t => m (fun v l a => t ⟨v,l,a⟩)
    obtain ⟨v,l,a⟩ := g
    exact ⟨v,l,fun _ => a,fun t => False.elim (t v (N.refl _) a),
      fun _ w f z => z w (N.refl _) (N.mono f a)⟩

theorem Rel.back (h : Rel p M N x y) {v} (l : N.le y v) :
    ∃ u, M.le x u ∧ Rel p M N u v := by
  by_cases m : Z N v p
  · have g : ∃ u, M.le x u ∧ Z M u p :=
      byContradiction fun t => h.dense (fun u e a => t ⟨u,e,a⟩) v l m
    obtain ⟨u,e,z⟩ := g
    exact ⟨u,e,fun a => False.elim (z u (M.refl _) a),fun _ => z,
      fun t => False.elim (t u (M.refl _) z)⟩
  · exact ⟨x,M.refl _,fun a => N.mono l (h.now a),fun z => False.elim (m z),
      fun g w t => h.dense g w (N.trans l t)⟩

theorem signed_move {a b} (s : Signed S b a) (rest : Rest S c p)
    (u : M.V c x) (v : N.V c y) (e : Rel p M N x y) :
    (b = pos p → M.sat a x → N.sat a y) ∧ (b ≠ pos p → N.sat a y → M.sat a x) := by
  induction s generalizing x y with
  | tt => exact ⟨fun _ _ => N.always,fun _ _ => M.always⟩
  | ff => exact ⟨fun _ h => h,fun _ h => h⟩
  | bx k | dm k =>
    rcases rest _ k trivial with rfl|rfl
    · exact ⟨fun _ _ => v,fun _ _ => u⟩
    · exact ⟨fun _ => e.now,fun f => False.elim (f rfl)⟩
  | both _ _ i j =>
    exact ⟨fun t h => ⟨(i u v e).1 t h.1,(j u v e).1 t h.2⟩,
      fun t h => ⟨(i u v e).2 t h.1,(j u v e).2 t h.2⟩⟩
  | either _ _ i j =>
    exact ⟨fun t => Or.imp ((i u v e).1 t) ((j u v e).1 t),
      fun t => Or.imp ((i u v e).2 t) ((j u v e).2 t)⟩
  | @arrow b a d _ _ i j =>
    constructor
    · intro t h w l k
      obtain ⟨z,f,g⟩ := e.back l
      have u' := M.mono f u
      have v' := N.mono l v
      exact (j u' v' g).1 t (h z f ((i u' v' g).2 (by rw [t]; simp) k))
    · intro t h z f k
      obtain ⟨w,l,g⟩ := e.forth f
      have u' := M.mono f u
      have v' := N.mono l v
      exact (j u' v' g).2 t (h w l ((i u' v' g).1
        (by cases b <;> cases a' : pos p <;> simp_all) k))

inductive Status where | yes | zero | dense | mixed
deriving DecidableEq, Repr

open Status
noncomputable def state (M : Model (F α)) (x : M.W) (p : F α) : Status :=
  if M.V p x then yes else if Z M x p then zero else if D M x p then dense else mixed

theorem yes_iff : state M x p = yes ↔ M.V p x := by
  unfold state; by_cases a : M.V p x <;> by_cases b : Z M x p <;> by_cases d : D M x p
  all_goals simp_all

theorem zero_iff : state M x p = zero ↔ Z M x p := by
  have g : M.V p x → ¬Z M x p := fun v z => z x (M.refl _) v
  unfold state; by_cases a : M.V p x <;> by_cases b : Z M x p <;> by_cases d : D M x p
  all_goals simp_all

theorem dense_iff : state M x p = yes ∨ state M x p = dense ↔ D M x p := by
  have g : M.V p x → D M x p := fun v y l z => z y (M.refl _) (M.mono l v)
  have f : Z M x p → ¬D M x p := fun z h => h x (M.refl _) z
  unfold state; by_cases a : M.V p x <;> by_cases b : Z M x p <;> by_cases d : D M x p
  all_goals simp_all

theorem state_rel (h : state M x p = state N y p) : Rel p M N x y :=
  ⟨by rw [← yes_iff,h,yes_iff]; exact id,by rw [← zero_iff,h.symm,zero_iff]; exact id,
    by rw [← dense_iff,h,dense_iff]; exact id⟩

def Agree (S : List (F α)) (M N : Model (F α)) (x : M.W) (y : N.W) :=
  ∀ {a b}, Signed S b a → (M.sat a x ↔ N.sat a y)

theorem one_name (rest : Rest S c p) (u : M.V c x) (v : N.V c y)
    (h : state M x p = state N y p) : Agree S M N x y := by
  intro a b s
  have f := signed_move s rest u v (state_rel h)
  have g := signed_move s rest v u (state_rel h.symm)
  by_cases k : b = pos p
  · exact ⟨f.1 k,g.1 k⟩
  · exact ⟨g.2 k,f.2 k⟩
end IK.Types
