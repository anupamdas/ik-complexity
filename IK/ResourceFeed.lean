import IK.ResourceTime
/-! Stream the next candidate into a continuation. A producer holds the
space occupied by its output until its continuation returns. Earlier
candidates are reclaimed. Probe fields other than the answer are
analysis annotations, never stored as counters of the search. -/
namespace IK.Resource
open Profiles Diagram Probe
variable {α β : Type} {S : List (F α)} {p q : Code α} {i d B w t k : Nat}

def guardP (a : Probe) (f : Unit → Probe) : Probe :=
  let b := thenDo a.ans f
  ⟨b.ans,a.ticks+b.ticks+1,max a.peak b.peak + 1⟩

@[simp] theorem guard_ans (a : Probe) (f : Unit → Probe) :
    (guardP a f).ans = true ↔ a.ans = true ∧ (f ()).ans = true := by
  simp [guardP]

theorem guard_bound {a : Probe} {f : Unit → Probe} (e : a.peak ≤ t)
    (h : a.ans = true → (f ()).peak ≤ w) :
    (guardP a f).peak ≤ max t w + 2 := by
  unfold guardP thenDo; split
  · next g => have := h g; simp only; omega
  · simp only [atom]; omega

abbrev Supply (α : Type) := (α → Probe) → Probe
def Feeds (E : Supply α) (P : α → Prop) :=
  ∀ f, (E f).ans = true ↔ ∃ q, P q ∧ (f q).ans = true

def Budget (E : Supply α) (P : α → Prop) (w : Nat) :=
  ∀ (t : Nat) (f : α → Probe), (∀ x, P x → (f x).peak ≤ t) → (E f).peak ≤ t+w

def labels : List α → Supply (List α)
 | [],f => hold 1 (f [])
 | a::l,f => hold 2 (alt (labels l f) (labels l (fun s => f (a::s))))

theorem labels_yield (l : List α) : Feeds (labels l) (fun s => s ∈ subsets l) := by
  induction l with
  | nil => intro f; simp [labels,subsets]
  | cons a t ih =>
    intro f
    rw [labels,ans_hold,ans_alt,Bool.or_eq_true,ih,ih]
    simp only [subsets,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨x,m,v⟩|⟨x,m,v⟩)
      · exact ⟨x,.inl m,v⟩
      · exact ⟨a::x,.inr ⟨x,m,rfl⟩,v⟩
    · rintro ⟨x,m|⟨y,m,rfl⟩,v⟩
      · exact .inl ⟨x,m,v⟩
      · exact .inr ⟨y,m,v⟩

theorem labels_bound (l : List α) : Budget (labels l) (fun s => s ∈ subsets l) (3*l.length+1) := by
  induction l with
  | nil =>
    intro t f h
    have := h [] (by simp [subsets])
    simp only [labels,hold,List.length_nil]; omega
  | cons a l ih =>
    intro t f h
    have v := ih t f (fun x m => h x (List.mem_append.mpr (.inl m)))
    have u := ih t (fun s => f (a::s))
      (fun x m => h _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,m,rfl⟩))))
    simp only [labels,hold,alt,List.length_cons]; omega

def vec (E : Supply β) : Nat → Supply (List β)
 | 0,f => hold 1 (f [])
 | k+1,f => hold 3 (alt (f []) (E fun x => vec E k (fun l => f (x::l))))

def Vec (P : β → Prop) (k : Nat) (l : List β) := l.length ≤ k ∧ ∀ x ∈ l, P x

variable {E : Supply β} {P : β → Prop}
theorem vec_yield (h : Feeds E P) (k : Nat) : Feeds (vec E k) (Vec P k) := by
  induction k with
  | zero => intro f; simp [vec,Vec,and_assoc]
  | succ k ih =>
    intro f
    rw [vec,ans_hold,ans_alt,Bool.or_eq_true,h]
    constructor
    · rintro (a|⟨x,g,r⟩)
      · exact ⟨[],by simp [Vec],a⟩
      · obtain ⟨l,⟨s,w⟩,t⟩ := (ih _).mp r
        exact ⟨x::l,⟨Nat.succ_le_succ s,List.forall_mem_cons.mpr ⟨g,w⟩⟩,t⟩
    · rintro ⟨_|⟨x,l⟩,⟨s,v⟩,u⟩
      · exact .inl u
      · obtain ⟨a,b⟩ := List.forall_mem_cons.mp v
        exact .inr ⟨x,a,(ih _).mpr ⟨l,⟨Nat.le_of_succ_le_succ s,b⟩,u⟩⟩

theorem vec_bound (h : Budget E P w) (k : Nat) :
    Budget (vec E k) (Vec P k) (k*(w+4)+1) := by
  induction k with
  | zero =>
    intro t f u
    have := u [] (by simp [Vec])
    simp only [vec,hold,Nat.zero_mul]; omega
  | succ k ih =>
    intro t f u
    have a := u [] (by simp [Vec])
    have b := h _ (fun x => vec E k (fun l => f (x::l)))
      (fun x g => ih t _ fun l v => u _ ⟨Nat.succ_le_succ v.1,List.forall_mem_cons.mpr ⟨g,v.2⟩⟩)
    simp only [vec,alt,hold,Nat.succ_mul]; omega

variable [DecidableEq α]

def incomparable (i) (p q : Code α) :=
  both (neg (dom i p q)) (neg (dom i q p))

def separate (i : Nat) : List (Code α) → Probe
 | [] => atom true
 | p::l => both (every l (incomparable i p)) (separate i l)

theorem separate_spec (i) (l : List (Code α)) : (separate i l).ans = true ↔ Separate i l := by
  induction l with
  | nil => simp [separate,Separate]
  | cons p l ih =>
    simp [separate,incomparable,ih,Separate,List.pairwise_cons,← Bool.not_eq_true]

theorem separate_bound {l : List (Code α)} (c : Cap S.length i B)
    (e : ∀ p ∈ l, Good S i p) :
    (separate i l).peak ≤ rootWork B + 2*l.length+4 := by
  induction l with
  | nil => simp [separate,atom]
  | cons p l ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp e
    have t := ih v
    have g (q) (m : q ∈ l) : (incomparable i p q).peak ≤ rootWork B + 2 := by
      have a := shape_small u.2 u.1
      have b := shape_small (v _ m).2 (v _ m).1
      have h := dom_cap a b c
      have j := dom_cap b a c
      simp only [incomparable,both,neg,load] at h j ⊢
      omega
    have f := every_space g
    simp only [separate,both,List.length_cons]
    omega
end IK.Resource
