import IK.Decision
import IK.Selectors
/-! Transferring a finite size bound through the depth-two reduction. -/
namespace IK
open F Profiles
variable {α : Type}

def bounded (M : Model α) (d : Nat) : Model α where
  W := Fin (d+1) × M.W
  le x y := x.1 = y.1 ∧ M.le x.2 y.2
  R x y := y.1.val = x.1.val + 1 ∧ M.R x.2 y.2
  V p x := M.V p x.2
  refl _ := ⟨rfl,M.refl _⟩
  trans s t := ⟨s.1.trans t.1,M.trans s.2 t.2⟩
  mono l := M.mono l.2
  forth := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ ⟨p,r⟩ ⟨rfl,l⟩
    obtain ⟨v,s,w⟩ := M.forth r l
    exact ⟨(j,v),⟨p,s⟩,rfl,w⟩
  back := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ ⟨p,r⟩ ⟨rfl,l⟩
    obtain ⟨v,s,w⟩ := M.back r l
    exact ⟨(i,v),⟨p,s⟩,rfl,w⟩

theorem bounded_truth (M : Model α) (d : Nat) (i : Fin (d+1)) (a : F α) (x : M.W)
    (h : i.val + a.md ≤ d) : (bounded M d).sat a (i,x) ↔ M.sat a x := by
  induction a generalizing i x with
  | atom _ | bot => exact Iff.rfl
  | conj a b ia ib | disj a b ia ib | impl a b ia ib =>
    simp only [md] at h
    have u (y) := ia i y (by omega)
    have v (y) := ib i y (by omega)
    first
    | exact and_congr (u x) (v x)
    | exact or_congr (u x) (v x)
    | constructor
      · exact fun g y l p => (v y).mp (g (i,y) ⟨rfl,l⟩ ((u y).mpr p))
      · rintro g ⟨j,y⟩ ⟨rfl,l⟩ p
        exact (v y).mpr (g y l ((u y).mp p))
  | box a ia =>
    simp only [md] at h
    let j : Fin (d+1) := ⟨i.val+1,by omega⟩
    constructor
    · intro p y l z s
      exact (ia j z (by dsimp [j]; omega)).mp (p (i,y) ⟨rfl,l⟩ (j,z) ⟨rfl,s⟩)
    · rintro p ⟨k,y⟩ ⟨rfl,l⟩ ⟨o,z⟩ ⟨e,s⟩
      change o.val = i.val + 1 at e
      exact (ia o z (by omega)).mpr (p y l z s)
  | dia a ia =>
    simp only [md] at h
    let j : Fin (d+1) := ⟨i.val+1,by omega⟩
    constructor
    · rintro ⟨⟨o,z⟩,⟨e,s⟩,p⟩
      change o.val = i.val + 1 at e
      exact ⟨z,s,(ia o z (by omega)).mp p⟩
    · rintro ⟨z,r,p⟩
      exact ⟨(j,z),⟨rfl,r⟩,(ia j z (by dsimp [j]; omega)).mpr p⟩

/-- Cut a filtration back to the levels reachable by a query of depth d. -/
def boundedFilter (N : Model (Alphabet α)) (d : Nat) : Model α where
  W := Fin (d+1) × N.W
  le x y := x.1 = y.1 ∧ N.le x.2 y.2
  R x y := y.1.val = x.1.val + 1 ∧ N.R x.2 y.2 ∧ N.V (.inr y.1.val) y.2
  V p x := N.V (.inl p) x.2
  refl _ := ⟨rfl,N.refl _⟩
  trans s t := ⟨s.1.trans t.1,N.trans s.2 t.2⟩
  mono l := N.mono l.2
  forth := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ ⟨p,r,t⟩ ⟨rfl,l⟩
    obtain ⟨v,s,w⟩ := N.forth r l
    exact ⟨(j,v),⟨p,s,N.mono w t⟩,rfl,w⟩
  back := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ ⟨p,r,t⟩ ⟨rfl,l⟩
    obtain ⟨v,s,w⟩ := N.back r l
    exact ⟨(i,v),⟨p,s,N.mono l t⟩,rfl,w⟩

theorem bounded_filter_truth (N : Model (Alphabet α)) (d : Nat) (i : Fin (d+1))
    (a : F α) (x : N.W) (h : i.val + a.md ≤ d) :
    (boundedFilter N d).sat a (i,x) ↔ N.sat (guard i.val a) x := by
  induction a generalizing i x with
  | atom _ | bot => exact Iff.rfl
  | conj a b ia ib | disj a b ia ib | impl a b ia ib =>
    simp only [md] at h
    have u (y) := ia i y (by omega)
    have v (y) := ib i y (by omega)
    first
    | exact and_congr (u x) (v x)
    | exact or_congr (u x) (v x)
    | constructor
      · exact fun g y l p => (v y).mp (g (i,y) ⟨rfl,l⟩ ((u y).mpr p))
      · rintro g ⟨j,y⟩ ⟨rfl,l⟩ p
        exact (v y).mpr (g y l ((u y).mp p))
  | box a ia =>
    simp only [md] at h
    let j : Fin (d+1) := ⟨i.val+1,by omega⟩
    constructor
    · intro p y l z s u m t
      obtain ⟨v,r,f⟩ := N.back s m
      exact (ia j u (by dsimp [j]; omega)).mp (p (i,v) ⟨rfl,N.trans l f⟩ (j,u) ⟨rfl,r,t⟩)
    · rintro p ⟨k,y⟩ ⟨rfl,l⟩ ⟨o,z⟩ ⟨e,s,t⟩
      change o.val = i.val + 1 at e
      have eq : o = j := Fin.ext e
      subst o
      exact (ia j z (by dsimp [j]; omega)).mpr (p y l z s z (N.refl _) t)
  | dia a ia =>
    simp only [md] at h
    let j : Fin (d+1) := ⟨i.val+1,by omega⟩
    constructor
    · rintro ⟨⟨o,z⟩,⟨e,s,t⟩,p⟩
      change o.val = i.val + 1 at e
      have eq : o = j := Fin.ext e
      subst o
      exact ⟨z,s,t,(ia j z (by dsimp [j]; omega)).mp p⟩
    · rintro ⟨z,r,t,p⟩
      exact ⟨(j,z),⟨rfl,r,t⟩,(ia j z (by dsimp [j]; omega)).mpr p⟩

theorem finite_transfer (a : F α) (N : Model (F (Alphabet α))) (t : N.Tr) {n : Nat}
    (c : Covered N n) (x : N.W) (h : ¬ N.sat (flat (guard 0 a)) x) :
    ∃ M : Model α, Covered M ((a.md+1)*n) ∧ ∃ y, ¬M.sat a y := by
  obtain ⟨v,_,g,f⟩ := fail_imp h
  obtain ⟨l,s,m⟩ := c
  let M := boundedFilter (strip N) a.md
  refine ⟨M,⟨cross Prod.mk (Search.points (a.md+1)) l,?_,?_⟩,(0,v),?_⟩
  · rw [cross_length,Search.points,List.length_ofFn]
    exact Nat.mul_le_mul_left _ s
  · rintro ⟨j,u⟩
    exact cross_mem Prod.mk (Search.all_points _) (m _)
  · intro p
    have prior := (bounded_filter_truth (strip N) a.md 0 a v (by simp)).mp p
    exact f ((definitions_truth N t _ v g _ (mem_subs _) v (.inl (N.refl _))).mpr prior)

theorem lower_transfer (a : F α) (n : Nat)
    (h : ∀ M : Model α, Covered M ((a.md+1)*n) → ∀ w, M.sat a w)
    (N : Model (F (Alphabet α))) (t : N.Tr) (c : Covered N n) (x : N.W) :
    N.sat (flat (guard 0 a)) x := by
  apply Classical.byContradiction
  intro p
  obtain ⟨M,k,y,u⟩ := finite_transfer a N t c x p
  exact u (h M k y)
end IK
