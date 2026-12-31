import IK.Frontier
/-! An arbitrary-height compiler for propositional tests on an
address and its successor. -/
namespace IK.Rank
open Tile F Select IPC Carry
inductive Pub where
 | slot (d : Nat)
 | dead (d : Nat)
 | pay (d : Nat) (v : Bool)
 | bit (i : Nat) (v : Bool)
deriving DecidableEq, Repr
inductive A where
 | pub (b : Pub)
 | mark (p : Flag Bool)
 | old (a : A)
deriving DecidableEq, Repr
def up : A → A
 | .pub p => .pub p
 | a => .old a
abbrev T := A ⊕ Bool
inductive Tag where
 | any | first | last | step
deriving DecidableEq, Repr
abbrev Job := Tag × F T
abbrev Jobs := List Job
def Pure (l : Jobs) := ∀ j ∈ l, j.2.md = 0

def width (m d : Nat) := Profiles.tower m d
def count (m d : Nat) := size (width m d)
theorem positive (m d) : 0 < count m d := pos _
theorem width_pos {m : Nat} (h : 0 < m) (d) : 0 < width m d := by
  cases d; exact h; exact pos _

def need (n i : Nat) : Tag → Prop
 | .any => True
 | .first => i = 0
 | .last => i = n-1
 | .step => i+1 < n
def sub {α β} (f : α → F β) : F α → F β
 | atom p => f p
 | bot => bot
 | conj a b => conj (sub f a) (sub f b)
 | disj a b => disj (sub f a) (sub f b)
 | impl a b => impl (sub f a) (sub f b)
 | box a => box (sub f a)
 | dia a => dia (sub f a)
def inp {α} (g : A → F α) (h : Bool → F α) : T → F α := Sum.elim g h
def inst {α} (g : A → F α) (h : Bool → F α) (j : Job) :=
  sub (inp g (fun b => h (decide (j.1 = .step) && b))) j.2
def I (d : Nat) : F A := atom (.pub (.slot d))
def Z (d : Nat) : F A := atom (.pub (.dead d))
def P (d : Nat) (v : Bool) : F A := atom (.pub (.pay d v))
def mark (p : Flag Bool) : F A := atom (.mark p)
def on (d : Nat) (q b : F A) := Samples.allOf (I d) (Z d) q b
def all (d : Nat) (b : F A) := on d top b
def addr (m : Nat) : Nat → Nat → F A
 | 0,i => each (List.range m) (fun k => atom (.pub (.bit k (i.testBit k))))
 | d+1,i => each (List.range (count m d)) fun k =>
    on d (addr m d k) (P d (i.testBit k))
def ext (m d i) (j : Job) :=
  inst atom (fun b => addr m d (if b then i+1 else i)) j
def All (m d : Nat) (l : Jobs) (M : Model A) (x : M.W) :=
  ∀ i, i < count m d → ∀ j ∈ l, need (count m d) i j.1 → M.sat (ext m d i j) x
def Live (M : Model A) (d : Nat) (x : M.W) := Samples.live M (I d) (Z d) x
def Total (m d : Nat) (M : Model A) (x : M.W) :=
  ∀ r, r ≤ d → ∀ y, M.le x y → Live M r y → ∃ i, i < count m r ∧ M.sat (addr m r i) y

variable {α β : Type} {m d i : Nat} {M : Model A} {x y : M.W}
theorem All.more {l : Jobs} (p : All m d l M x) (e : M.le x y) : All m d l M y :=
  fun i a j t u => M.persist _ e (p i a j t u)
theorem Total.more (p : Total m d M x) (e : M.le x y) : Total m d M y :=
  fun r a _ t => p r a _ (M.trans e t)

theorem sub_pure (f : α → F β) (h : ∀ a, (f a).md = 0) {a : F α} (z : a.md = 0) :
    (sub f a).md = 0 := by
  induction a <;> simp only [sub,md,h] at * <;> first | omega | skip
  all_goals rename_i a b l r; have := l (by omega); have := r (by omega); omega

theorem each_pure {f : α → F β} {l : List α} (h : ∀ i ∈ l, (f i).md = 0) :
    (each l f).md = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    change max (f a).md (each t f).md = 0
    rw [h _ List.mem_cons_self,ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]; rfl

theorem addr_pure (m d i) : (addr m d i).md = 0 := by
  induction d generalizing i with
  | zero => rw [addr]; exact each_pure (fun _ _ => rfl)
  | succ d ih =>
    rw [addr]; apply each_pure
    intro k _; simp [on,Samples.allOf,I,Z,P,md,ih]

theorem ext_pure (m d i) {j : Job} (z : j.2.md = 0) : (ext m d i j).md = 0 := by
  apply sub_pure _ _ z
  rintro (a|a)
  · rfl
  · exact addr_pure _ _ _

theorem on_iff {a b : F A} : M.sat (on d a b) x ↔
    ∀ y, M.le x y → Live M d y → M.sat a y → M.sat b y := Samples.test

theorem all_iff {b : F A} : M.sat (all d b) x ↔
    ∀ y, M.le x y → Live M d y → M.sat b y :=
  ⟨fun h y e u => on_iff.mp h y e u M.always,
    fun h => on_iff.mpr (fun y e u _ => h y e u)⟩

theorem addr_iff : M.sat (addr m (d+1) i) x ↔
    ∀ j, j < count m d → M.sat (on d (addr m d j) (P d (i.testBit j))) x := by
  rw [addr,each_sat]; simp only [List.mem_range]

theorem total_step (u : ∀ j, j < count m d →
      M.sat (all (d+1) (disj (on d (addr m d j) (P d false))
        (on d (addr m d j) (P d true)))) x) (v : Total m d M x) : Total m (d+1) M x := by
  intro r a y e b
  by_cases z : r ≤ d
  · exact v r z y e b
  have t : r = d+1 := by omega
  subst r
  have q (j) : ∃ c, j < count m d → M.sat (on d (addr m d j) (P d c)) y := by
    by_cases h : j < count m d
    · rcases all_iff.mp (u j h) y e b with k|k
      · exact ⟨false,fun _ => k⟩
      · exact ⟨true,fun _ => k⟩
    · exact ⟨true,fun p => (h p).elim⟩
  obtain ⟨f,g⟩ := Classical.skolem.mp q
  obtain ⟨i,t,l⟩ := Double.put_bits f (count m d)
  exact ⟨i,t,addr_iff.mpr fun j h => by rw [l j h]; exact g _ h⟩
end IK.Rank
