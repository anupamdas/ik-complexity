import IK.SelectOne
/-! Product construction for the converse. A selector state stores
a prefix length and an arbitrary extension of its bits. -/
namespace IK.Select
open F
variable {α : Type} {n : Nat}
abbrev Phase := Option (Nat × Nat)

def extend : Phase → Phase → Prop
 | none,none => True
 | some (j,w),some (k,v) => j ≤ k ∧ ∀ i, i < j → w.testBit i = v.testBit i
 | _,_ => False

theorem samePhase (p : Phase) : extend p p := by
  cases p <;> simp [extend]

theorem further {p q r} (h : extend p q) (e : extend q r) : extend p r := by
  cases p <;> cases q <;> cases r <;> simp only [extend] at * <;>
    first | contradiction | trivial | exact ⟨Nat.le_trans h.1 e.1,
      fun i l => (h.2 i l).trans (e.2 i (Nat.lt_of_lt_of_le l h.1))⟩

variable (M : Model α) (s : α)

def valuation : Var α → M.W × Phase → Prop
 | .data a,(x,_) => M.V a x
 | .level i,(_,some (j,_)) => i ≤ j
 | .cost i,(x,some (j,_)) => i < j ∨ M.V s x
 | .bit i b,(_,some (j,w)) => i < j ∧ w.testBit i = b
 | _,_ => False

def product : Model (Var α) where
  W := M.W × Phase
  R x y := x.1 = y.1 ∧ x.2 = none ∧ y.2 ≠ none
  le x y := M.le x.1 y.1 ∧ extend x.2 y.2
  V := valuation M s
  refl x := ⟨M.refl _,samePhase _⟩
  trans u v := ⟨M.trans u.1 v.1,further u.2 v.2⟩
  forth := by
    rintro ⟨x,p⟩ ⟨y,q⟩ ⟨u,t⟩ ⟨e,h,j⟩ ⟨l,g⟩
    change x = y at e
    change p = none at h
    subst y p
    have z : t = none := by cases t; rfl; contradiction
    exact ⟨(u,q),⟨rfl,z,j⟩,l,samePhase _⟩
  back := by
    rintro ⟨x,p⟩ ⟨y,q⟩ ⟨u,t⟩ ⟨e,h,j⟩ ⟨l,g⟩
    change x = y at e
    change p = none at h
    change q ≠ none at j
    subst y p
    have z : t ≠ none := by rintro rfl; cases q <;> contradiction
    exact ⟨(u,none),⟨rfl,rfl,z⟩,l,trivial⟩
  mono := by
    rintro a ⟨x,p⟩ ⟨y,q⟩ ⟨l,g⟩ u
    change extend p q at g
    cases a with
    | data => exact M.mono l u
    | level i | cost i | bit i b =>
      cases p <;> cases q <;> simp only [valuation,extend] at g u ⊢ <;> first | contradiction | skip
      all_goals first
        | exact Nat.le_trans u g.1
        | exact Or.imp (fun t => Nat.lt_of_lt_of_le t g.1) (M.mono l) u
        | exact ⟨Nat.lt_of_lt_of_le u.1 g.1,(g.2 i u.1).symm.trans u.2⟩

theorem copies (x : M.W) (a : α) : (product M s).sat (copy a) (x,none) := by
  constructor
  · intro y _ h z l u e
    change M.V a u.1
    rw [← e.1]
    exact M.mono l.1 h
  · rintro y l ⟨z,e,h⟩
    change M.V a y.1
    rw [e.1]; exact h

theorem addBit (w i : Nat) (b : Bool) :
    ∃ v, extend (some (i,w)) (some (i+1,v)) ∧ v.testBit i = b := by
  let a := if b then 1 else 0
  let u := w % 2^i
  have t : u < 2^i := Nat.mod_lt _ (Nat.two_pow_pos _)
  refine ⟨2^i*a+u,⟨Nat.le_succ _,?_⟩,?_⟩
  · intro k l
    rw [Nat.testBit_two_pow_mul_add a t k,if_pos l]
    simp [u,Nat.testBit_mod_two_pow,l]
  · rw [Nat.testBit_two_pow_mul_add a t i]
    cases b <;> simp [a,Nat.testBit_zero]

theorem branches (x : M.W) (j w i : Nat) :
    (product M s).sat (branching i) (x,some (j,w)) := by
  have selectOne (b : Bool) : (product M s).sat (jump i b) (x,some (j,w)) := by
    rintro ⟨y,_|⟨k,v⟩⟩ _ level ⟨z,_|⟨r,t⟩⟩ l f
    all_goals first | exact False.elim l.2 | exact False.elim level | skip
    change i ≤ k at level
    have kr : k ≤ r := l.2.1
    change i < r ∨ M.V s z
    by_cases h : i < r
    · exact .inl h
    have ir : i = r := by omega
    subst r
    obtain ⟨u,e,g⟩ := addBit t i b
    have result : i+1 < i+1 ∨ M.V s z :=
      f (z,some (i+1,u)) ⟨M.refl _,e⟩ ⟨Nat.le_refl _,Nat.lt_succ_self _,g⟩
    exact .inr (result.resolve_left (by omega))
  refine ⟨selectOne false,selectOne true,?_⟩
  rintro ⟨y,_|⟨k,v⟩⟩ _ h
  · exact h.1
  · exact Bool.false_ne_true (h.1.2.symm.trans h.2.2)

theorem at_source (a : F (Sym α n)) (m : a.md = 0) (w : Nat) (x : M.W) :
    (atWord (base (product M s)) w n).sat a (x,none) ↔ (atWord M w n).sat a x := by
  induction a generalizing x with
  | atom a => cases a <;> exact Iff.rfl
  | bot => exact Iff.rfl
  | box | dia => simp [md] at m
  | conj a b i j | disj a b i j | impl a b i j =>
    simp only [md] at m
    have u := i (by omega)
    have v := j (by omega)
    first
    | exact and_congr (u x) (v x)
    | exact or_congr (u x) (v x)
    | constructor
      · exact fun h y l e => (v y).mp (h (y,none) ⟨l,trivial⟩ ((u y).mpr e))
      · rintro h ⟨y,_|q⟩ l g
        · exact (v y).mpr (h y l.1 ((u y).mp g))
        · exact False.elim l.2

theorem fixed_word (x : M.W) {k} (m : n ≤ k) (v : Nat) :
    Fixed (product M s) (x,some (k,v)) n (v % 2^n) := by
  rintro ⟨y,_|⟨l,w⟩⟩ h i u b
  · exact False.elim h.2
  · have g : i < k := by omega
    have z : i < l := Nat.lt_of_lt_of_le g h.2.1
    change (i < l ∧ w.testBit i = b) ↔ _
    have eq : v.testBit i = w.testBit i := h.2.2 i g
    simp [Nat.testBit_mod_two_pow,u,eq,z]

theorem realize {a : F (Sym α n)} (m : a.md = 0) (x : M.W)
    (all : ∀ w, w < 2^n → (atWord M w n).sat a x) :
    (product M s).sat (body s a) (x,none) := by
  refine ⟨each_sat.mpr (fun b _ => copies M s x b),?_,?_,?_⟩
  · rintro ⟨u,_|p⟩ l f
    · have h : 0 < 0 ∨ M.V s u :=
        f (u,none) ⟨M.refl _,trivial⟩ (u,some (0,0)) ⟨rfl,rfl,by simp⟩
      exact h.resolve_left (by omega)
    · exact False.elim l.2
  · rintro u _ g v l ⟨y,_|⟨j,w⟩⟩ e
    · exact False.elim (e.2.2 rfl)
    · have f : M.V s v.1 := M.mono l.1 g
      have eq : v.1 = y := e.1
      rw [eq] at f
      exact Or.inr f
  · rintro u l ⟨y,_|⟨j,w⟩⟩ e
    · exact False.elim (e.2.2 rfl)
    have xy : M.le x y := by
      have eq : u.1 = y := e.1
      rw [← eq]; exact l.1
    refine ⟨Nat.zero_le _,each_sat.mpr (fun i _ => branches M s y j w i),?_⟩
    rintro ⟨z,_|⟨k,v⟩⟩ h m'
    · exact False.elim h.2
    have word := (atWord M (v%2^n) n).persist a (M.trans xy h.1)
      (all _ (Nat.mod_lt _ (Nat.two_pow_pos _)))
    have eq := (at_source M s a m _ z).mpr word
    exact Or.inr ((transport (K:=product M s) (x:=(z,none)) (y:=(z,some (k,v))) a m (fun b _ => copies M s z b)
      ⟨rfl,rfl,by simp⟩ (fixed_word M s z m' v)).mp eq)

theorem equivalence {s : α} {a : F (Sym α n)} (m : a.md = 0) :
    (¬Valid .k (query s a)) ↔ ∃ M : Model α, ∃ x, ¬M.V s x ∧
        ∀ w, w < 2^n → (atWord M w n).sat a x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro K _ x
    apply Classical.byContradiction
    intro f
    obtain ⟨y,_,g,v⟩ := expand m f
    exact no ⟨base K,y,g,v⟩
  · rintro ⟨M,x,g,v⟩ h
    exact g (h (product M s) trivial (x,none) (x,none)
      ((product M s).refl _) (realize M s m x v))
end IK.Select
