import IK.Decision
/-! Transitive fragments at depth one, the last paragraph of §9. -/
namespace IK
open F
variable {α : Type}

def twoFloors (M : Model α) : Model α where
  W := Bool × M.W
  le x y := x.1 = y.1 ∧ M.le x.2 y.2
  R x y := x.1 = false ∧ y.1 = true ∧ M.R x.2 y.2
  V p x := M.V p x.2
  refl x := ⟨rfl,M.refl _⟩
  trans s t := ⟨s.1.trans t.1,M.trans s.2 t.2⟩
  mono l := M.mono l.2
  forth := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ ⟨_,_,r⟩ ⟨rfl,l⟩
    obtain ⟨v,s,w⟩ := M.forth r l
    exact ⟨(j,v),⟨by assumption,by assumption,s⟩,rfl,w⟩
  back := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ ⟨_,_,r⟩ ⟨rfl,l⟩
    obtain ⟨v,s,w⟩ := M.back r l
    exact ⟨(i,v),⟨by assumption,by assumption,s⟩,rfl,w⟩

theorem two_truth (M : Model α) (a : F α) (i : Bool) (x : M.W)
    (h : md a ≤ if i then 0 else 1) : (twoFloors M).sat a (i,x) ↔ M.sat a x := by
  induction a generalizing i x with
  | atom _ | bot => exact Iff.rfl
  | conj a b ia ib | disj a b ia ib | impl a b ia ib =>
    simp only [md,Nat.max_le] at h
    first
    | exact and_congr (ia i x h.1) (ib i x h.2)
    | exact or_congr (ia i x h.1) (ib i x h.2)
    | constructor
      · intro t y l p
        exact (ib i y h.2).mp (t (i,y) ⟨rfl,l⟩ ((ia i y h.1).mpr p))
      · rintro t ⟨j,y⟩ ⟨rfl,l⟩ p
        exact (ib i y h.2).mpr (t y l ((ia i y h.1).mp p))
  | box a ia =>
    cases i <;> simp [md] at h
    constructor
    · intro t y l z s
      exact (ia true z (by simp [h])).mp (t (false,y) ⟨rfl,l⟩ (true,z) ⟨rfl,rfl,s⟩)
    · rintro t ⟨j,y⟩ ⟨rfl,l⟩ ⟨k,z⟩ ⟨_,rfl,r⟩
      exact (ia true z (by simp [h])).mpr (t y l z r)
  | dia a ia =>
    cases i <;> simp [md] at h
    constructor
    · rintro ⟨⟨j,y⟩,⟨_,rfl,r⟩,p⟩
      exact ⟨y,r,(ia true y (by simp [h])).mp p⟩
    · rintro ⟨y,r,p⟩
      exact ⟨(true,y),⟨rfl,rfl,r⟩,(ia true y (by simp [h])).mpr p⟩

theorem shallow_k4 (a : F α) (h : a.md ≤ 1) : Valid .k4 a ↔ Valid .k a := by
  refine ⟨?_,weaken⟩
  intro t M _ x
  have tr : (twoFloors M).Tr := by
    intro u v w e f
    have := e.2.1.symm.trans f.1
    contradiction
  exact (two_truth M a false x h).mp (t _ tr (false,x))

def reflClose (M : Model α) : Model α :=
  { M with
    R := fun x y => M.R x y ∨ x = y
    forth := by
      rintro x y u (r|rfl) h
      · obtain ⟨v,l,p⟩ := M.forth r h
        exact ⟨v,.inl l,p⟩
      · exact ⟨u,.inr rfl,h⟩
    back := by
      rintro x y v (r|rfl) h
      · obtain ⟨u,l,p⟩ := M.back r h
        exact ⟨u,.inl l,p⟩
      · exact ⟨v,.inr rfl,h⟩ }

def addLoops : F α → F α
 | .atom p => atom p
 | .bot => bot
 | .conj a b => conj (addLoops a) (addLoops b)
 | .disj a b => disj (addLoops a) (addLoops b)
 | .impl a b => impl (addLoops a) (addLoops b)
 | .box a => conj (addLoops a) (box (addLoops a))
 | .dia a => disj (addLoops a) (dia (addLoops a))

theorem loops_depth (a : F α) : (addLoops a).md = a.md := by
  induction a <;> simp [md,addLoops, *]

theorem loops_length (a : F α) (h : a.md ≤ 1) : (addLoops a).len ≤ 2*a.len := by
  suffices (addLoops a).len ≤ (a.md + 1)*a.len from
    Nat.le_trans this (Nat.mul_le_mul_right _ (by omega))
  induction a with
  | bot | atom _ => simp [addLoops,md,len]
  | conj a b ia ib | disj a b ia ib | impl a b ia ib =>
    simp only [md,Nat.max_le] at h
    have u := Nat.le_trans (ia h.1)
      (Nat.mul_le_mul_right a.len (show a.md+1 ≤ max a.md b.md + 1 by omega))
    have v := Nat.le_trans (ib h.2)
      (Nat.mul_le_mul_right b.len (show b.md+1 ≤ max a.md b.md + 1 by omega))
    simp only [md,len,addLoops,Nat.mul_add,Nat.mul_one]
    omega
  | box a ia | dia a ia =>
    simp [md] at h
    have := ia (by omega)
    simp [md,len,addLoops,h] at *
    omega

theorem loops_truth (M : Model α) (a : F α) (x : M.W) :
    M.sat (addLoops a) x ↔ (reflClose M).sat a x := by
  induction a generalizing x with
  | atom _ | bot => exact Iff.rfl
  | conj a b ia ib => exact and_congr (ia x) (ib x)
  | disj a b ia ib => exact or_congr (ia x) (ib x)
  | impl a b ia ib =>
    exact forall_congr' fun y => imp_congr Iff.rfl (imp_congr (ia y) (ib y))
  | box a ia =>
    constructor
    · rintro ⟨p,q⟩ y l z (r|rfl)
      · exact (ia z).mp (q y l z r)
      · exact (ia y).mp (M.persist _ l p)
    · intro h
      exact ⟨(ia x).mpr (h x (M.refl x) x (.inr rfl)),
        fun y l z r => (ia z).mpr (h y l z (.inl r))⟩
  | dia a ia =>
    constructor
    · rintro (p|⟨y,r,q⟩)
      · exact ⟨x,.inr rfl,(ia x).mp p⟩
      · exact ⟨y,.inl r,(ia y).mp q⟩
    · rintro ⟨y,(r|rfl),h⟩
      · exact .inr ⟨y,r,(ia y).mpr h⟩
      · exact .inl ((ia x).mpr h)

theorem loops_reduction (a : F α) : Valid .s4 a ↔ Valid .k4 (addLoops a) := by
  constructor
  · intro h M t x
    apply (loops_truth M a x).mpr
    apply h
    refine ⟨?_,fun _ => .inr rfl⟩
    rintro x y z (r|rfl) (s|rfl)
    · exact .inl (t r s)
    · exact .inl r
    · exact .inl s
    · exact .inr rfl
  · intro h M t x
    have e : reflClose M = M := by
      have r : (fun x y => M.R x y ∨ x = y) = M.R := by
        funext x y
        apply propext
        exact ⟨fun h => h.elim id (by rintro rfl; exact t.2 x), Or.inl⟩
      cases M
      simp only [reflClose] at r ⊢
      congr
    have q : ∀ y, (reflClose M).sat a y := fun y => (loops_truth M a y).mp (h M t.1 y)
    rw [e] at q
    exact q x

theorem shallow_s4 (a : F α) (h : a.md ≤ 1) : Valid .s4 a ↔ Valid .k (addLoops a) :=
  (loops_reduction a).trans (shallow_k4 _ (by rwa [loops_depth]))

end IK
