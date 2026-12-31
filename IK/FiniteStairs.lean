import IK.SharedDefs
/-! The converse finite copy bound of §9. Copying an IK countermodel
at d+1 levels suffices even for a reflexive transitive target. -/
namespace IK
open F Profiles
variable {α : Type}

def finiteStairs (M : Model α) (d : Nat) : Model (Alphabet α) where
  W := Fin (d+1) × M.W
  le x y := x.1 = y.1 ∧ M.le x.2 y.2
  R x y := ∃ k, y.1.val = x.1.val+k ∧ Walk M x.2 y.2 k
  V p x := Sum.elim (fun q => M.V q x.2) (fun i => x.1.val = i) p
  refl _ := ⟨rfl,M.refl _⟩
  trans s t := ⟨s.1.trans t.1,M.trans s.2 t.2⟩
  mono := by
    intro p x y h v
    cases p with
    | inl q => exact M.mono h.2 v
    | inr i => exact (congrArg Fin.val h.1.symm).trans v
  forth := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ ⟨n,e,h⟩ ⟨rfl,l⟩
    obtain ⟨v,s,w⟩ := h.forth l
    exact ⟨(j,v),⟨n,e,s⟩,rfl,w⟩
  back := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ ⟨n,e,h⟩ ⟨rfl,l⟩
    obtain ⟨v,s,w⟩ := h.back l
    exact ⟨(i,v),⟨n,e,s⟩,rfl,w⟩

theorem finiteStairs_fit (M : Model α) (d : Nat) (L : Logic) : Fits L (finiteStairs M d) := by
  have t : (finiteStairs M d).Tr := by
    rintro x y z ⟨n,p,h⟩ ⟨m,q,k⟩
    exact ⟨n+m,by rw [q,p,Nat.add_assoc],h.add k⟩
  cases L with
  | k => trivial
  | k4 => exact t
  | s4 => exact ⟨t,fun _ => ⟨0,rfl,.nil _⟩⟩

theorem finiteStairs_truth (M : Model α) (d : Nat) (a : F α) (i : Fin (d+1))
    (x : M.W) (e : i.val + a.md ≤ d) :
    (finiteStairs M d).sat (guard i.val a) (i,x) ↔ M.sat a x := by
  induction a generalizing i x with
  | atom _ | bot => exact Iff.rfl
  | conj a b ia ib | disj a b ia ib | impl a b ia ib =>
    simp only [md] at e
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
    simp only [md] at e
    let j : Fin (d+1) := ⟨i.val+1,by omega⟩
    constructor
    · intro h y l z r
      exact (ia j z (by dsimp [j]; omega)).mp (h (i,y) ⟨rfl,l⟩ (j,z) ⟨1,rfl,.next r (.nil _)⟩
        (j,z) ⟨rfl,M.refl _⟩ rfl)
    · rintro h ⟨k,y⟩ ⟨rfl,l⟩ ⟨o,z⟩ ⟨n,g,r⟩ ⟨p,v⟩ ⟨rfl,q⟩ t
      change o.val = i.val+1 at t
      change o.val = i.val+n at g
      have : n = 1 := Nat.add_left_cancel (g.symm.trans t)
      subst n
      rw [← t]
      exact (ia o v (by omega)).mpr (M.persist a q (h y l z r.one))
  | dia a ia =>
    simp only [md] at e
    let j : Fin (d+1) := ⟨i.val+1,by omega⟩
    constructor
    · rintro ⟨⟨o,y⟩,⟨n,g,r⟩,t,p⟩
      change o.val = i.val+1 at t
      change o.val = i.val+n at g
      have : n = 1 := Nat.add_left_cancel (g.symm.trans t)
      subst n
      rw [← t] at p
      exact ⟨y,r.one,(ia o y (by omega)).mp p⟩
    · rintro ⟨y,r,p⟩
      exact ⟨(j,y),⟨1,rfl,.next r (.nil _)⟩,rfl,(ia j y (by dsimp [j]; omega)).mpr p⟩

theorem cover_stairs {n} (M : Model α) (d) (c : Covered M n) :
    Covered (finiteStairs M d) ((d+1)*n) := by
  obtain ⟨l,s,m⟩ := c
  refine ⟨cross Prod.mk (Search.points (d+1)) l,?_,?_⟩
  · rw [cross_length,Search.points,List.length_ofFn]
    exact Nat.mul_le_mul_left _ s
  · rintro ⟨j,u⟩
    exact cross_mem Prod.mk (Search.all_points _) (m _)

theorem finite_forward (a : F α) (M : Model α) {n : Nat} (c : Covered M n)
    (x : M.W) (h : ¬ M.sat a x) :
    ∃ N : Model (F (Alphabet α)), (∀ L, Fits L N) ∧ Covered N ((a.md+1)*n) ∧
      ∃ y, ¬ N.sat (flat (guard 0 a)) y := by
  let T := finiteStairs M a.md
  let y : T.W := (0,x)
  refine ⟨genuine T,fun L => (fits_genuine T L).mpr (finiteStairs_fit M _ L),
    cover_stairs M a.md c,y,?_⟩
  intro t
  have v := (genuine_name T (guard 0 a) y).mp
    (t y (T.refl _) ⟨genuine_defs T _ _,fun _ _ z _ => genuine_defs T _ z⟩)
  exact h ((finiteStairs_truth M a.md a 0 x (by simp)).mp v)
end IK
