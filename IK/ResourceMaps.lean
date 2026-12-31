import IK.ResourceWalk
/-! Instrumented diagram comparisons. Every pair of subtrees is reached
at most once by a root comparison. The bound also covers the work space
if a complete trace of the comparison is retained. -/
namespace IK.Resource
open Profiles Diagram
open Probe
variable {α β : Type} {n i d B : Nat} {p q : Code α} {l s : List (Code α)}

theorem Probe.scan_load {f : β → Probe} {l : List β} {t : Nat}
    (h : ∀ a ∈ l, (f a).load+1 ≤ t) : (some l f).load ≤ l.length*t+1 := by
  induction l with
  | nil => simp [load,some,atom]
  | cons a l ih =>
    have u := ih (fun x m => h _ (List.mem_cons_of_mem _ m))
    have v := h a List.mem_cons_self
    simp only [load,some,alt,List.length_cons,Nat.succ_mul] at u v ⊢
    omega

def work (n i : Nat) := (2*n+8)*(slots n i * slots n i)
theorem work_step (n i) :
    cards n i * (cards n i * work n i + 2) + (2*n+4) ≤ work n (i+1) := by
  let c := cards n i
  let s := slots n i
  let a := 2*n+8
  have e : c * (c * work n i + 2) = a*(c*s*(c*s)) + c*2 := by
    rw [Nat.mul_add]; unfold work a c s; ac_rfl
  change c * (c * work n i + 2) + _ ≤ _
  rw [e,work,slots_step]
  change _ ≤ a*((c*s+1)*(c*s+1))
  rw [Nat.mul_add (c*s+1),Nat.add_mul (c*s) 1, Nat.mul_one,Nat.one_mul,Nat.mul_add a,
    Nat.mul_add a (c*s*(c*s))]
  have pos : 1 ≤ s := Nat.le_trans (Nat.succ_pos _) (slots_floor ..)
  have f : c*2 ≤ a*(c*s) := by
    rw [Nat.mul_comm c 2]
    exact Nat.mul_le_mul (by unfold a; omega) (Nat.le_mul_of_pos_right _ pos)
  have g : a ≤ a*(c*s+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold a at *
  omega

variable [DecidableEq α]

def subset (p q : Code α) := every (lab p) fun a => atom (decide (a ∈ lab q))
def dom : Nat → Code α → Code α → Probe
  | 0,p,q => subset p q
  | i+1,p,q => both (subset p q)
    (every (kids p) fun x => some (kids q) fun y => dom i x y)

def up : Nat → List (Code α) → List (Code α) → Probe
  | _,[],[] => atom true
  | i,p::s,q::t => both (dom i p q) (up (i+1) s t)
  | _,_,_ => atom false
termination_by structural _ s _ => s

@[simp] theorem subset_spec : (subset p q).ans = true ↔ lab p ⊆ lab q := by
  simp [subset,List.subset_def]
@[simp] theorem dom_spec : (dom i p q).ans = true ↔ Dom i p q := by
  induction i generalizing p q with
  | zero => exact subset_spec
  | succ i ih => simp [dom,Dom,ih]

@[simp] theorem up_spec : (up i l s).ans = true ↔ Up i l s := by
  induction l generalizing i s <;> cases s <;> simp [up,Up, *]

theorem subset_load (u : Small n i p) : (subset p q).load ≤ 2*n+1 := by
  exact Nat.le_trans (every_load (t:=1) (fun _ _ => Nat.le_refl _))
    (by have := u.label; unfold T; omega)

theorem dom_load (a : Small n i p) (b : Small n i q) :
    (dom i p q).load+1 ≤ work n i := by
  induction i generalizing p q with
  | zero =>
    have t := subset_load (q:=q) a
    rw [dom,work,slots]; omega
  | succ i ih =>
    let f (x : Code α) := some (kids q) fun y => dom i x y
    have e (x) (m : x ∈ kids p) : (f x).load ≤ cards n i * work n i + 1 :=
      Nat.le_trans (scan_load (fun y r => ih (a.2.2 x m) (b.2.2 y r)))
        (Nat.succ_le_succ (Nat.mul_le_mul_right _ b.2.1))
    have t := Nat.le_trans (every_load e) (timed a.2.1 _)
    have h := subset_load (q:=q) a
    rw [show cards n i * work n i + 1 + 1 = cards n i * work n i + 2 from rfl] at t
    apply Nat.le_trans _ (work_step n i)
    change (both (subset p q) (every (kids p) f)).load + 1 ≤ _
    simp only [load,both] at t h ⊢
    omega

def rootWork (B : Nat) := (2*B+8)*(B*B)
theorem dom_cap (a : Small n i p) (b : Small n i q) (c : Cap n i B) :
    (dom i p q).load+1 ≤ rootWork B :=
  Nat.le_trans (dom_load a b)
    (Nat.mul_le_mul (by have := c.width; omega) (Nat.mul_le_mul c.count c.count))

theorem up_load (a : Bounds n d i l) (b : Bounds n d i s) (c : Cap n d B) :
    (up i l s).load ≤ l.length * rootWork B + 1 := by
  induction l generalizing i s with
  | nil => cases s <;> simp [up,atom,load]
  | cons p l ih =>
    cases s with
    | nil => simp [up,atom,load]
    | cons q s =>
      have t := ih a.2.2 b.2.2
      have u := dom_cap a.1 b.1 (c.lower a.2.1)
      simp only [load,up,both,List.length_cons,Nat.succ_mul] at t u ⊢
      omega

/-- Subformula and child lookups implement the local tests. -/
def bit (p : Code α) (a : F α) := atom (decide (a ∈ lab p))
def sameBit (a b : Probe) := Probe.mk (a.ans == b.ans) (a.ticks+b.ticks+1) (max a.peak b.peak+1)
def localCheck (p : Code α) (a : F α) :=
  match a with
  | .atom _ => atom true
  | .bot => neg (bit p a)
  | .conj b c => sameBit (bit p a) (both (bit p b) (bit p c))
  | .disj b c => sameBit (bit p a) (alt (bit p b) (bit p c))
  | .impl b c => alt (neg (bit p a)) (alt (neg (bit p b)) (bit p c))
  | .box b => alt (neg (bit p a)) (every (kids p) fun q => bit q b)
  | .dia b => sameBit (bit p a) (some (kids p) fun q => bit q b)

theorem local_spec (p : Code α) (a : F α) :
    (localCheck p a).ans = true ↔ Local p a := by
  have x (u v : Probe) : (sameBit u v).ans = true ↔ (u.ans = true ↔ v.ans = true) := by
    unfold sameBit; simp only [beq_iff_eq]; exact Bool.eq_iff_iff
  have o (P Q : Prop) : (¬P ∨ Q) ↔ (P → Q) :=
    ⟨fun h t => h.resolve_left (fun f => f t),fun h => (Classical.em P).elim (fun t => .inr (h t)) Or.inl⟩
  cases a <;> simp [localCheck,Local,x,bit,← Bool.not_eq_true,o]

theorem local_load (a : F α) (e : (kids p).length ≤ B) :
    (localCheck p a).load ≤ 2*B+8 := by
  have u (b : F α) : (every (kids p) fun q => bit q b).load ≤ B*(1+1)+1 :=
    Nat.le_trans (every_load (t:=1) (fun _ _ => Nat.le_refl _)) (timed e _)
  have v (b : F α) : (some (kids p) fun q => bit q b).load ≤ B*(1+1)+1 :=
    Nat.le_trans (some_load (t:=1) (fun _ _ => Nat.le_refl _)) (timed e _)
  cases a with
  | box b => specialize u b; simp only [load,localCheck,bit,neg,atom,alt] at u ⊢; omega
  | dia b => specialize v b; simp only [load,localCheck,bit,atom,sameBit] at v ⊢; omega
  | _ => simp only [load,localCheck,bit,atom,sameBit,both,neg,alt]; omega
end IK.Resource
