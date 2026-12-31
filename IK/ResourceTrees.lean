import IK.ResourceFeed
/-! Full memory accounting for the generator, including trials that
fail the pruning tests. A vector generator retains previous children
while producing the next. -/
namespace IK.Resource
open Profiles Diagram Probe
variable {α : Type} {S : List (F α)} {p q : Code α} {i d B t n : Nat}

def Kind (S : List (F α)) (i) (flag) (p : Code α) :=
  Diagram.Fits S i p ∧ Shape i flag p

theorem Kind.good {b : Bool} (k : Kind S i b p) : Good S i p := by
  cases b
  · exact ⟨k.1,mark k.2⟩
  · exact k

def unitFee (B : Nat) := rootWork B + 20*B + 30
def treeFee (n i B : Nat) := (slots n i * slots n i) * unitFee B

theorem slots_sq (n i) :
    (cards n i + 1)*(slots n i * slots n i) + 1 ≤ slots n (i+1) * slots n (i+1) := by
  rw [slots_step]
  have low : 2 ≤ cards n i ∨ slots n i = 1 := by
    cases i with
    | zero => exact Or.inr rfl
    | succ i =>
      have := cards_pos n i
      exact .inl (Nat.le_trans (show 2 ≤ 2^1 from Nat.le_refl _)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  rcases low with h|h
  · have x : cards n i + 1 ≤ cards n i * cards n i := by
      have u := Nat.mul_le_mul_right (cards n i) h
      omega
    have e := Nat.mul_le_mul_right (slots n i * slots n i) x
    rw [show cards n i * cards n i * (slots n i * slots n i) =
      cards n i * slots n i * (cards n i * slots n i) by ac_rfl] at e
    rw [Nat.add_mul (cards n i * slots n i),Nat.mul_add (cards n i * slots n i),
      Nat.mul_one,Nat.one_mul]; omega
  · have j := cards_pos n i
    rw [h,Nat.mul_one,Nat.mul_one,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega

theorem fee_step (c : Cap n (i+1) B) :
    treeFee n i B + cards n i*(treeFee n i B + 4) + rootWork B + 6*B + 24 ≤
      treeFee n (i+1) B := by
  have w := Nat.le_trans (cards_slot n i) c.count
  have e := Nat.mul_le_mul_right (unitFee B) (slots_sq n i)
  rw [Nat.add_mul _ 1, Nat.one_mul,Nat.succ_mul,Nat.add_mul,Nat.mul_assoc] at e
  rw [Nat.mul_add (cards n i)]
  unfold treeFee unitFee at *
  omega

variable [DecidableEq α]

def extra (i) (l : List (Code α)) (a : Code α) := every l fun c => neg (dom i c a)
theorem extra_spec (i) (l : List (Code α)) (a : Code α) :
    (extra i l a).ans = true ↔ ∀ c ∈ l, ¬ Dom i c a := by
  simp [extra,← Bool.not_eq_true]

theorem extra_bound {l : List (Code α)} (c : Cap S.length i B) (u : Good S i p)
    (e : ∀ q ∈ l, Good S i q) : (extra i l p).peak ≤ rootWork B + l.length+1 := by
  apply every_space
  intro q h
  have t := dom_cap (shape_small (e q h).2 (e q h).1) (shape_small u.2 u.1) c
  simp only [load,neg] at t ⊢
  omega

def grow (S : List (F α)) : Nat → Bool → Supply (Code α)
 | 0,_,f => labels S fun l => hold 2 (f (.node l []))
 | i+1,b,f => labels S fun l =>
   vec (grow S i false) (cards S.length i) fun cs =>
    guardP (separate i cs) fun _ =>
    alt (hold 2 (f (.node l cs))) (thenDo b fun _ =>
      grow S i true fun a => guardP (extra i cs a) fun _ => hold 3 (f (.node l (a::cs))))

theorem grow_spec (S : List (F α)) (d flag) : Feeds (grow S d flag) (Kind S d flag) := by
  induction d generalizing flag with
  | zero =>
    intro f
    rw [grow,labels_yield]
    constructor
    · rintro ⟨l,m,t⟩
      exact ⟨.node l [],⟨m,.leaf _ _⟩,t⟩
    · rintro ⟨p,⟨m,g⟩,e⟩
      cases g
      exact ⟨_,m,e⟩
  | succ i ih =>
    intro f
    rw [grow,labels_yield]
    have v := vec_yield (ih false) (cards S.length i)
    unfold Feeds at v ih
    simp only [v,guard_ans,separate_spec,ans_hold,ans_alt,Bool.or_eq_true,ans_then,
      Bool.and_eq_true,ih true,extra_spec]
    constructor
    · rintro ⟨l,m,cs,⟨_,all⟩,sep,h|⟨rfl,a,⟨fit,g⟩,q,h⟩⟩
      · exact ⟨.node l cs,⟨⟨m,fun c k => (all c k).1⟩,.plain l _ sep (fun c k => (all c k).2)⟩,h⟩
      · refine ⟨.node l (a::cs),⟨⟨m,?_⟩,.marked l g sep (fun c k => (all c k).2) q⟩,h⟩
        intro c k
        rcases List.mem_cons.mp k with rfl|e
        · exact fit
        · exact (all c e).1
    · rintro ⟨p,⟨m,g⟩,e⟩
      have lim := sibling_bound g m
      cases g with
      | @plain _ l _ cs sep all =>
        exact ⟨l,m.1,cs,⟨lim,fun c k => ⟨m.2 c k,all c k⟩⟩,sep,.inl e⟩
      | @marked _ l cs a g sep all q =>
        simp only [kids,List.length_cons] at lim
        exact ⟨l,m.1,cs,⟨by omega,fun c k => ⟨m.2 c (List.mem_cons_of_mem _ k),all c k⟩⟩,
          sep,.inr ⟨rfl,a,⟨m.2 _ List.mem_cons_self,g⟩,q,e⟩⟩

theorem grow_bound (c : Cap S.length d B) (flag) :
    Budget (grow S d flag) (Kind S d flag) (treeFee S.length d B) := by
  induction d generalizing flag with
  | zero =>
    intro t f h
    rw [grow]
    have w := labels_bound S (t+2) (fun l => hold 2 (f (.node l [])))
      (fun l e => Nat.add_le_add_right (h (.node l []) ⟨e,.leaf _ _⟩) _)
    apply Nat.le_trans w
    have := c.width
    unfold treeFee unitFee
    rw [slots,Nat.one_mul]; omega
  | succ i ih =>
    intro t f h
    rw [grow]
    have cap := c.lower (Nat.le_succ i)
    have plain := ih cap false
    have marked := ih cap true
    let T := treeFee S.length i B
    let C := cards S.length i
    have cb : C ≤ B := Nat.le_trans (cards_slot ..) c.count
    have vb := vec_bound plain C
    have step : t+(T+rootWork B+2*B+16)+(C*(T+4)+1)+(3*S.length+1) ≤
          t+treeFee S.length (i+1) B := by
      have := fee_step c
      have := c.width
      unfold T C; omega
    apply Nat.le_trans _ step
    apply labels_bound S
    intro l mem
    apply vb
    intro cs e
    have len : cs.length ≤ B := Nat.le_trans e.1 cb
    have ok : ∀ a ∈ cs, Good S i a := fun a m => (e.2 a m).good
    apply Nat.le_trans (guard_bound (separate_bound cap ok)
      (w:=t+T+rootWork B+B+11) ?_) (by omega)
    intro sh
    have sep := (separate_spec ..).mp sh
    have norm := h (.node l cs) ⟨⟨mem,fun a m => (e.2 a m).1⟩,
      .plain l _ sep (fun a m => (e.2 a m).2)⟩
    simp only [alt,thenDo]
    split
    · next on =>
      subst flag
      have g := marked (t+rootWork B+B+8)
        (fun a => guardP (extra i cs a) fun _ => hold 3 (f (.node l (a::cs)))) (by
          intro a j
          apply Nat.le_trans (guard_bound (extra_bound cap j.good ok) (w:=t+3) ?_) (by omega)
          intro b
          apply Nat.add_le_add_right
          apply h
          refine ⟨⟨mem,?_⟩,.marked l j.2 sep (fun x v => (e.2 x v).2) ((extra_spec ..).mp b)⟩
          intro x u
          rcases List.mem_cons.mp u with rfl|u
          · exact j.1
          · exact (e.2 _ u).1)
      simp only [hold] at g ⊢
      unfold T; omega
    · simp only [hold,atom]; omega

def genFee (B : Nat) := (B*B)*unitFee B
theorem grow_space (c : Cap S.length d B) :
    Budget (grow S d true) (Good S d) (genFee B) := by
  intro t f h
  exact Nat.le_trans (grow_bound c true t f h) (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul c.count c.count)) _)
end IK.Resource
