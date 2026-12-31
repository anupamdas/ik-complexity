import IK.Permanent
/-! Terminal vectors in Corollary A.2. The parameter b is the sign
whose theory is read from the terminal point. -/
namespace IK.Types
open F Polarity Classical Profiles IPC Diagram
variable {α : Type} {S H : List (F α)} {p c : F α}
  {M N : Model (F α)} {x t : M.W} {y u : N.W}
  {P : Pitts (F α)} {k : Nat} {b : Bool}

def Relates (b : Bool) (S : List (F α)) (M N : Model (F α)) (x : M.W) (y : N.W) :=
  ∀ a ∈ S, Modal a →
    (pos a = b → M.V a x → N.V a y) ∧ (pos a ≠ b → N.V a y → M.V a x)

theorem compare_all {s a} (f : Signed S s a)
    (h : ∀ w, M.le x w → ∀ z, N.le y z → Relates b S M N w z) :
    (s = b → M.sat a x → N.sat a y) ∧ (s ≠ b → N.sat a y → M.sat a x) := by
  induction f generalizing x y with
  | tt => exact ⟨fun _ _ => N.always,fun _ _ => M.always⟩
  | ff => exact ⟨fun _ v => v,fun _ v => v⟩
  | bx k | dm k => exact h x (M.refl _) y (N.refl _) _ k trivial
  | both _ _ i j =>
    exact ⟨fun e v => ⟨(i h).1 e v.1,(j h).1 e v.2⟩,
      fun e v => ⟨(i h).2 e v.1,(j h).2 e v.2⟩⟩
  | either _ _ i j =>
    exact ⟨fun e => Or.imp ((i h).1 e) ((j h).1 e),fun e => Or.imp ((i h).2 e) ((j h).2 e)⟩
  | @arrow s a d _ _ i j =>
    constructor
    · intro e v z l w
      have g := fun t r u q => h t r u (N.trans l q)
      exact (j g).1 e (v x (M.refl _) ((i g).2 (by rw [e]; simp) w))
    · intro e v z l w
      have g := fun t r u q => h t (M.trans l r) u q
      exact (j g).2 e (v y (N.refl _) ((i g).1 (by cases s <;> cases b <;> simp_all) w))

def Extreme (S : List (F α)) (b : Bool) (M : Model (F α)) (x t : M.W) :=
  M.le x t ∧ (∀ z, M.le t z → M.le z t) ∧ ∀ z, M.le x z → Relates b S M M t z

noncomputable def vector (H : List (F α)) (M : Model (F α)) (x : M.W) :=
  bits H (fun a => M.V a x)

theorem vector_same (h : vector H M x = vector H N y) (a) (m : a ∈ H) :
    M.V a x ↔ N.V a y := by
  have v := congrArg (fun l => a ∈ l) h
  simpa only [vector,mem_bits,m,true_and] using Iff.of_eq v

def part (S : List (F α)) (b : Bool) (M : Model (F α)) (x : M.W) : Theory α :=
  fun a => Signed S b a ∧ M.sat a x

theorem extreme_same (heads : Heads S H) (h : Extreme S b M x t) (g : Extreme S b N y u)
    (e : vector H M t = vector H N u) : part S b M x = part S b N y := by
  have dir {A B : Model (F α)} {z w : A.W} {z' w' : B.W}
      (v : Extreme S b A z w) (r : Extreme S b B z' w')
      (eq : vector H A w = vector H B w') :
      ∀ a, part S b A z a → part S b B z' a := by
    rintro a ⟨s,f⟩
    refine ⟨s,(compare_all (x:=w) (y:=z') (b:=b) s ?_).1 rfl (A.persist _ v.1 f)⟩
    intro w0 l z0 k p m j
    have same := vector_same eq p (heads p m j)
    have rr := r.2.2 z0 k p m j
    exact ⟨fun t a => rr.1 t (same.mp (A.mono (v.2.1 w0 l) a)),
      fun t a => A.mono l (same.mpr (rr.2 t a))⟩
  exact funext fun a => propext ⟨dir h g e a,dir g h e.symm a⟩

def Terminal (P : Pitts (F α)) (S : List (F α)) (k : Nat) (c : F α) (b : Bool) :=
  ∀ M : Model (F α), ∀ x, At P S k M x → M.V c x → ∃ t, Extreme S b M x t

def Pool (P : Pitts (F α)) (S : List (F α)) (k : Nat) (c : F α) (b : Bool)
    (l : List (Theory α)) :=
  ∀ M : Model (F α), ∀ x, At P S k M x → M.V c x → part S b M x ∈ l

theorem pooling (heads : Heads S H) (g : Terminal P S k c b) :
    ∃ l, l.length = 2^H.length ∧ Pool P S k c b l := by
  let R (w : List (F α)) (d : Theory α) :=
    ∃ M : Model (F α), ∃ x t, Extreme S b M x t ∧ vector H M t = w ∧ d = part S b M x
  have pick : ∀ w, ∃ d, (∃ z, R w z) → R w d := by
    intro w
    by_cases v : ∃ z, R w z
    · exact ⟨v.choose,fun _ => v.choose_spec⟩
    · exact ⟨fun _ => False,fun e => False.elim (v e)⟩
  obtain ⟨f,t⟩ := Classical.skolem.mp pick
  refine ⟨(subsets H).map f,by simp [subset_length],?_⟩
  intro M x a m
  obtain ⟨u,h⟩ := g M x a m
  obtain ⟨N,y,v,j,e,q⟩ := t (vector H M u) ⟨_,M,x,u,h,rfl,rfl⟩
  exact List.mem_map.mpr ⟨_,subset_mem _ _,q.trans (extreme_same heads j h e)⟩
end IK.Types
