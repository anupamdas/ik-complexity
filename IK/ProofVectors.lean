import IK.ProofRestoration
/-! Boolean vectors for A.4. A credit means a box already holds or
a diamond is absent on the whole future cone. -/
namespace IK.Lifting
open F IPC Types Round Classical
variable {α : Type} {K L : Frame} {x y : K.W} {S H : List (F α)}
  {A B : Tuple K α} {P : Pitts (F α)} {s t : Nat} {a : F α}

def credit (A : Tuple K α) (x : K.W) (a : F α) : Prop :=
  if pos a then A.v a x else ∀ y, K.le x y → ¬ A.v a y

theorem credit_bx : credit A x (box a) ↔ A.v (box a) x := Iff.rfl
theorem credit_dm : credit A x (dia a) ↔ ∀ y, K.le x y → ¬ A.v (dia a) y := Iff.rfl

def decided (a : F α) : F (F α) := disj (atom a) (impl (atom a) bot)
def choiceF (S : List (F α)) : Pure (F α) :=
  ⟨meet (S.map fun a => if pos a || (match a with | .dia _ => true | _ => false)
       then decided a else top),by
    apply Nat.eq_zero_of_le_zero
    apply meet_depth
    intro f m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    cases a <;> exact Nat.le_refl _⟩

theorem choice_at : A.atF (choiceF S).val x ↔ ∀ a ∈ S, Modal a →
    A.v a x ∨ ∀ y, K.le x y → ¬ A.v a y := by
  constructor
  · intro h a m b
    have r := (meet_sat ..).mp h _ (List.mem_map_of_mem m)
    cases a <;> first | exact r | contradiction
  · intro h
    apply (meet_sat ..).mpr
    intro u v
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp v
    cases a <;> first | exact h _ m trivial | exact A.model.always

def creditF : F α → F (F α)
  | box a => atom (box a)
  | dia a => impl (atom (dia a)) bot
  | _ => top

noncomputable def lower (S : List (F α)) (q : F α → Prop) : Pure (F α) :=
  ⟨meet (S.map fun a => if q a then creditF a else top),by
    apply Nat.eq_zero_of_le_zero
    apply meet_depth
    intro f m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    split <;> cases a <;> exact Nat.le_refl _⟩

theorem lower_at {q : F α → Prop} :
    A.atF (lower S q).val x ↔ ∀ a ∈ S, Modal a → q a → credit A x a := by
  constructor
  · intro h a m b t
    have r := (meet_sat ..).mp h _ (List.mem_map_of_mem m)
    rw [if_pos t] at r
    cases a <;> first | exact r | contradiction
  · intro h
    apply (meet_sat ..).mpr
    intro u v
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp v
    split
    · next t => cases a <;> first | exact h _ m trivial t | exact A.model.always
    · exact A.model.always

theorem inherited_lower (q : F α → Prop) : Inherited S (lower S q) := by
  intro K A B x h e
  apply lower_at.mpr
  intro a m b t
  have z := lower_at.mp e a m b t
  cases a with
  | box => exact h.bx m z
  | dia => exact fun _ l v => z _ l ((h.more l).dm m v)
  | _ => contradiction

def vec (K : Frame) (q : F α → Prop) : Tuple K α :=
  ⟨fun i _ => if pos i then q i else ¬q i,fun _ => id⟩

theorem vec_lower (A : Tuple K α) (x : K.W) :
    Mixed S (vec K (credit A x)) A x :=
  mixed (fun _ l _ _ t => A.mono l t) (fun _ l _ _ t z => z _ l t)

theorem vec_upper (t : A.atF (choiceF S).val x) :
    Mixed S A (vec K (credit A x)) x := by
  apply mixed
  · intro y l a m v
    exact (choice_at.mp t _ m trivial).resolve_right (fun k => k _ l v)
  · intro y l a m v
    exact A.mono l ((choice_at.mp t _ m trivial).resolve_right v)

def unitFrame : Frame := ⟨Unit,fun _ _ => True,fun _ => trivial,fun _ _ => trivial⟩
def collapse (K : Frame) : Cover K unitFrame :=
  ⟨fun _ => (),fun _ => trivial,fun {x _} _ => ⟨x,K.refl _,rfl⟩⟩

theorem vec_same (q : F α → Prop) (x : K.W) (z : L.W) (a : F (F α)) (h : a.md = 0) :
    (vec K q).atF a x ↔ (vec L q).atF a z :=
  ((vec unitFrame q).lift (collapse K) a h x).trans
    ((vec unitFrame q).lift (collapse L) a h z).symm

theorem vec_stage (e : Stage P S s A x) {z : L.W} :
    Stage P S s (vec L (credit A x)) z := by
  have h : Mixed S (vec K (credit A x)) A x := vec_lower _ _
  apply stage
  · intro t l y _ b m u
    exact e.bx l m (h.up ((vec_same _ y x _ udepth).mp u))
  · intro t l y _ b m u
    have w : ∃ v, K.le x v ∧ A.v (dia b) v :=
      byContradiction fun g => u (fun v j k => g ⟨v,j,k⟩)
    obtain ⟨v,j,k⟩ := w
    exact (vec_same _ y v _ vdepth).mpr ((h.more j).down ((e.more j).dm l m k))

theorem same_stage {B : Tuple L α} {z : L.W} (e : Stage P S s A x)
    (t : B.atF (choiceF S).val z)
    (h : ∀ a ∈ S, Modal a → (credit A x a ↔ credit B z a)) : Stage P S s B z := by
  have p : Mixed S (vec L (credit A x)) (vec L (credit B z)) z :=
    mixed (fun _ _ _ m => (h _ m trivial).mp) (fun _ _ _ m => mt (h _ m trivial).mp)
  have q : Mixed S (vec L (credit B z)) (vec L (credit A x)) z :=
    mixed (fun _ _ _ m => (h _ m trivial).mpr) (fun _ _ _ m => mt (h _ m trivial).mpr)
  exact (p.trans (vec_lower _ _)).sameStage ((vec_upper t).trans q) (vec_stage e)

noncomputable def debt (H : List (F α)) (A : Tuple K α) (x : K.W) : List (F α) :=
  H.filter fun a => decide (¬credit A x a)

theorem debt_mono {B : Tuple L α} {z : L.W}
    (h : ∀ a ∈ H, credit A x a → credit B z a) :
    (debt H B z).Sublist (debt H A x) := by
  induction H with
  | nil => exact .slnil
  | cons a t ih =>
    have j := ih (fun i m => h _ (.tail _ m))
    simp only [debt,List.filter_cons,decide_eq_true_eq] at *
    split
    · next w => rw [if_pos (mt (h _ (.head _)) w)]; exact .cons₂ _ j
    · split
      · exact .cons _ j
      · exact j

theorem max_stage (hh : Heads S H) (h : (debt H A x).length = 0) (t : Nat) :
    Stage P S t A x := by
  have g (a) (m : a ∈ S) (b : Modal a) : credit A x a := by
    apply byContradiction
    intro n
    have j : a ∈ debt H A x := List.mem_filter.mpr ⟨hh a m b,decide_eq_true n⟩
    rw [List.eq_nil_of_length_eq_zero h] at j
    contradiction
  exact stage (fun _ _ _ l _ m _ => A.mono l (g _ m trivial))
    (fun _ _ _ l _ m v => False.elim (g _ m trivial _ l v))

end IK.Lifting
