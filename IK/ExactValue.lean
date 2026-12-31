import IK.ExactFrame
namespace IK.Exact.Witness
open F Select Round World
variable {n i : Nat} {p q : Place} {a b : C n i} {x y : World n}

def addr (n w : Nat) := w % 2^n
theorem addr_lt (n w) : addr n w < 2^n := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem addr_bit (w) {j} (h : j < n) : (addr n w).testBit j = w.testBit j := by
  simp [addr,h]
theorem Rise.addr (l : Rise p q) (e : n ≤ p.len) : Witness.addr n p.word = Witness.addr n q.word := by
  apply Binary.bit_eq (addr_lt ..) (addr_lt ..); intro j hj
  rw [addr_bit _ hj,addr_bit _ hj]; exact l.2.2.2 _ (by omega)

def info (n : Nat) (p : Place) : Flag → Prop
 | .full => n ≤ p.len
 | .m j v => j < p.len ∧ p.word.testBit j = v
 | .g _ _ => False

def tags (n : Nat) (a : C n i) (p : Place) : Flag → Prop
 | .g j v => j ≤ a.j ∧ j ≠ a.hole ∧ a.w.testBit j = v
 | f => info n p f

def display (n : Nat) (a : C n i) (b c : Pair) :=
  a.real = true → (b = letter n i (addr n a.w) ∧
    (addr n a.w + 1 < 2^n → c = letter n i (addr n a.w + 1)))

def label : World n → A → Prop
 | mac i p, d => match d with
    | .machine => True
    | .active => 1 ≤ p.mode
    | .escape => p.mode = 2 ∨ 0 < p.len
    | .phase h => p.mode = 2 ∨ h = phase i
    | .lev j => p.mode = 1 ∧ j ≤ p.len ∧ 0 < j
    | .cost j => p.mode = 2 ∨ j < p.len
    | .endIn => p.mode ≠ 0
    | .endOut => p.mode = 2 ∨ (p.mode = 0 ∧ 0 < p.len)
    | .val b => p.mode = 2 ∨ (n ≤ p.len ∧ b = letter n i (addr n p.word))
    | .bit f => info n p f
    | _ => False
 | chk a p, d => match d with
    | .bit f => tags n a p f
    | .mark h j => h = a.h ∧ j = a.j
    | .showPair b c => display n a b c
    | _ => False

-- The two end flags must persist from the start of the corresponding
-- prefix. They are only used on completed samples.
theorem info_up {f} (l : Rise p q) (e : info n p f) : info n q f := by
  cases f with
  | full => exact Nat.le_trans e l.2.2.1
  | m j v =>
    exact ⟨Nat.lt_of_lt_of_le e.1 l.2.2.1,(l.2.2.2 _ e.1).symm.trans e.2⟩
  | g => exact e
theorem label_up {d} (l : Le x y) (e : label x d) : label y d := by
  cases l with
  | mac i l =>
    have u := l.1; have v := l.2.1; have w := l.2.2.1
    cases d with
    | bit => exact info_up l e
    | val =>
      simp only [label] at *
      rcases e with e|⟨t,z⟩
      · left; omega
      · right; rw [←l.addr t]; exact ⟨by omega,z⟩
    | phase =>
      simp only [label] at *
      rcases e with e|e
      · left; omega
      · exact .inr e
    | _ => simp only [label] at * <;> first | assumption | omega
  | chk c l =>
    cases d with
    | bit f =>
      cases f with
      | g => exact e
      | full => exact info_up (n:=n) (f:=.full) l e
      | m i v => exact info_up (n:=n) (f:=.m i v) l e
    | _ => exact e

def plain (n : Nat) : Model A where
  W := World n
  le := Le
  R := Edge
  V := fun d x => label x d
  refl := Le.refl
  trans := Le.trans
  forth := Edge.forth
  back := Edge.back
  mono := label_up

def paid : World n → Nat → Prop
 | mac i _,k => k ≤ credit n i
 | chk a _,k => a.cap = n ∨ a.j+1+k ≤ a.cap
def endCheck : World n → Prop
 | mac _ _ => False
 | chk a _ => a.j+1 = a.cap

def idle : World n → Prop
 | mac i p => credit n i = 0 ∧ 1 ≤ p.mode
 | chk _ _ => False

def unspent : World n → Bool → Nat → Prop
 | mac i _,h,k => credit n i = 0 ∧ h = phase i ∧ k < n
 | chk a _,h,k => a.cap < n ∧ a.j+1 = a.cap ∧ h = a.h ∧ a.j < k ∧ k < n

def ghost (x : World n) (u : F A) :=
  (u = arg n .alive ∧ idle x) ∨ ∃ h k v, u = arg n (.choose h k v) ∧ unspent x h k

def listed (x : World n) (u : F A) := (plain n).sat (dia u) x ∨ ghost x u
def boxed (x : World n) (u : F A) :=
  u = G n ∨ ∃ f, u = bit f ∧ (label x (.bit f) ∨ endCheck x)
def value (x : World n) : F A → Prop
 | atom d => label x d
 | box u => boxed x u
 | dia u => listed x u
 | _ => False

theorem ghost_up {u} (l : Le x y) (e : ghost x u) : ghost y u := by
  rcases e with ⟨a,b⟩|⟨h,k,v,a,b⟩
  · left; refine ⟨a,?_⟩
    cases l with
    | mac _ l => exact ⟨b.1,Fin.le_trans b.2 l.1⟩
    | chk => exact b
  · right; exact ⟨h,k,v,a,by cases l <;> exact b⟩
theorem value_up {u} (l : Le x y) (e : value x u) : value y u := by
  cases u with
  | atom => exact label_up l e
  | box =>
    rcases e with a|⟨f,a,b⟩
    · exact .inl a
    · exact .inr ⟨f,a,b.imp (label_up l) (by cases l <;> exact id)⟩
  | dia => exact Or.imp ((plain n).persist _ l) (ghost_up l) e
  | _ => exact e

def model (n : Nat) : Model (F A) where
  W := World n
  le := Le
  R := Edge
  V := fun d x => value x d
  refl := Le.refl
  trans := Le.trans
  forth := Edge.forth
  back := Edge.back
  mono := value_up

def plan (n) : Budget.Plan (model n) where
  pay := paid
  zero := by
    intro x; cases x with
    | mac => exact Nat.zero_le _
    | chk a => exact Or.inr a.below
  down := by
    intro x j k e h; cases x with
    | mac => exact Nat.le_trans e h
    | chk => exact h.imp_right (fun v => Nat.le_trans (Nat.add_le_add_left e _) v)
  constant := by intro x y l k; cases l <;> rfl

theorem keep (e : Edge x y) (p : paid x 1) : Budget.keep (plan n) x y := by
  refine ⟨e,p,?_⟩
  intro k
  change paid x (k+1) → paid y k
  cases e with
  | next => simp [paid,credit]; omega
  | loop => simp [paid]; omega
  | @start i p a h =>
    simp only [paid]
    rcases h with ⟨_,u,_⟩|⟨_,_,⟨_,r⟩|⟨_,_,⟨v,u,_⟩|⟨_,u,_⟩⟩⟩
    · exact fun _ => .inl u
    · exact fun _ => .inl (a.sound r).2.1
    · intro; right; omega
    · exact fun _ => .inl u
  | step h =>
    simp only [paid]
    rcases h.2.2.2.2 with ⟨⟨u,_⟩,v⟩|⟨_,_,u,_⟩
    · omega
    · exact fun _ => .inl u

theorem no_ghost {u} (p : paid x 1) (e : ghost x u) : False := by
  rcases e with ⟨_,e⟩|⟨_,_,_,_,e⟩ <;> cases x <;> simp only [paid,unspent,idle] at * <;>
    first | contradiction | omega
end IK.Exact.Witness
