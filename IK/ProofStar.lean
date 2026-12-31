import IK.ProofFewRounds
/-! Part (i) of the few-names theorem, with a star of addresses. -/
namespace IK.Few.Star
open F IPC Types Round Lifting Classical
variable {K : Frame} {X Y : Point K} {x y : K.W} {n i j w : Nat} {b : Bool}

def key (i : Nat) (b : Bool) := 2*i+b.toNat
def gate (i : Nat) (b : Bool) := iffF (out i b) (impl (box (raw (key i b))) bot)
def G (n : Nat) := each (List.range n) fun i => conj (gate i false) (gate i true)

theorem each_guarded {α : Type} (l : List α) (g : α → Form) (h : ∀ i, Guarded (g i)) :
    Guarded (each l g) := by
  induction l with
  | nil => exact ⟨trivial,trivial⟩
  | cons i l ih => exact ⟨h i,ih⟩

theorem guarded (n : Nat) : Guarded (G n) :=
  each_guarded _ _ (by intro i; simp [Guarded,gate,iffF,raw,out])

theorem cleanG (n : Nat) : Clean (G n) :=
  each_clean _ _ (by intro i; simp [Clean,gate,iffF,raw,out])

theorem lengthG (n : Nat) : (G n).len ≤ n*(13+13+2)+3 := by
  simpa [G] using each_len (l:=List.range n) (g:=fun i => conj (gate i false) (gate i true))
    (k:=27) (by intro i _; simp [gate,iffF,raw,out,len])

theorem readG (h : holds X (G n) x) (t : i < n) (b : Bool) :
    X.v (out i b) x ↔ ∀ y, K.le x y → ¬ X.v (box (raw (key i b))) y := by
  have g : holds X (gate i b) x := by
    have j := each_at.mp h _ (List.mem_range.mpr t)
    cases b; exact j.1; exact j.2
  exact ⟨g.1 x (K.refl _),g.2 x (K.refl _)⟩

theorem tests (n : Nat) : Tests n (G n) := by
  refine ⟨guarded _,?_⟩
  intro K X Y x e h g i l b t
  have m : box (raw (key i b)) ∈ (G n).subs := by
    apply (each_head (by trivial)).mpr
    refine ⟨i,List.mem_range.mpr l,?_⟩
    cases b <;> simp [gate,iffF,subs,mem_subs]
  exact (readG h l b).mpr (fun y r v => (readG g l b).mp t y r ((e.more r).bx m v).2)

def star : Frame where
  W := Option Nat
  le x y := x = none ∨ x = y
  refl _ := .inr rfl
  trans u v := u.elim Or.inl (by rintro rfl; exact v)

def value (j : Nat) (x : star.W) :=
  ∃ i b w, j = key i b ∧ x = some w ∧ Nat.testBit w i ≠ b

theorem value_mono {x y : star.W} (l : star.le x y) : value j x → value j y := by
  rintro ⟨i,b,w,rfl,rfl,v⟩
  rcases l with r|rfl
  · contradiction
  · exact ⟨i,b,w,rfl,rfl,v⟩

def val : Point star where
  v a x := match a with
    | atom (.raw i) | box (atom (.raw i)) | dia (atom (.raw i)) => value i x
    | atom (.out i b) => ∀ y, star.le x y → ¬ value (key i b) y
    | _ => False
  mono := by
    intro a x y l
    split
    all_goals first | exact value_mono l | exact fun g z e => g z (star.trans l e) | exact id

theorem correct (n : Nat) (x : star.W) : holds val (G n) x := by
  apply each_at.mpr
  intro i _
  exact ⟨⟨fun _ _ => id,fun _ _ => id⟩,⟨fun _ _ => id,fun _ _ => id⟩⟩

theorem read (w i : Nat) (b : Bool) : val.v (out i b) (some w) ↔ w.testBit i = b := by
  constructor
  · intro h
    exact byContradiction fun g => h _ (star.refl _) ⟨i,b,w,rfl,rfl,g⟩
  · rintro e y l ⟨k,c,v,m,rfl,r⟩
    have h : w = v := Option.some.inj (l.resolve_left (by simp))
    subst v
    unfold key at m
    cases b <;> cases c <;> simp at m
    all_goals try omega
    all_goals have q : i = k := by omega
    all_goals subst k; contradiction

def addresses (n : Nat) : Addresses n (G n) where
  K := star
  root := none
  addr := some
  high x := ∃ v, x = some v ∧ 2^n ≤ v
  val := val
  rootLow := by simp
  notRoot := by simp
  addrLow := by rintro w g ⟨v,e,h⟩; cases e; omega
  above _ := .inl rfl
  complete := by
    rintro (_|v)
    · exact .inl rfl
    · by_cases h : v < 2^n
      · exact .inr (.inr ⟨_,h,rfl⟩)
      · exact .inr (.inl ⟨v,rfl,by omega⟩)
  rising := by
    rintro x y l ⟨v,rfl,h⟩
    exact ⟨_,(l.resolve_left (by simp)).symm,h⟩
  maximal w _ y l := .inl (l.resolve_left (by simp)).symm
  inj _ _ _ _ e := Option.some.inj e
  correct := correct n
  rootOut := by
    intro i _ b g
    cases b
    · exact g _ (.inl rfl) ⟨i,false,2^i,rfl,rfl,by simp [Nat.testBit_two_pow]⟩
    · exact g _ (.inl rfl) ⟨i,true,0,rfl,rfl,by simp⟩
  read w _ i _ b := read w i b
  boxes _ _ := Iff.rfl
  diamonds _ _ := Iff.rfl

theorem first (n : Nat) (hn : 0 < n) :
    ∃ a : Form, a.md = 2 ∧ a.len ≤ 160*n+106 ∧ Clean a ∧
      ∀ r, Succeeds true a.subs a r ↔ 2^n ≤ r := by
  refine ⟨formula n (G n),depth n (guarded n),?_,clean (cleanG n),
    exact_round (tests n) (addresses n) hn⟩
  have u := length n (G n)
  have v := lengthG n
  omega

end IK.Few.Star
