import IK.ProofProbe
/-! Construction underlying uniform interpolation. For a finite
stock, use subsets as candidate local IPC theories. A change to a
strictly larger label spends one unit. At every future there must
either be another local realisation of the same label or a possible
extension with smaller budget. -/
namespace IK.Uniform
open F IPC Profiles Probe
abbrev Form (α : Type) := F (α ⊕ α)
abbrev Lab (α : Type) := List (Form α)
variable {α : Type} [DecidableEq α]

def move (s c : Lab α) (R : Lab α → Probe α) :=
  anyOf (subsets s) fun d => both (cond (c ⊆ d)) (R d)

def witness (s c : Lab α) (R : Lab α → Probe α) (a b : Form α) :=
  later (anyOf (subsets s) fun d => both (cond (c ⊆ d ∧ a ∈ d ∧ b ∉ d)) (R d))

def localTest (s c : Lab α) (R : Lab α → Probe α) : Form α → Probe α
 | atom (.inl p) => if atom (.inl p) ∈ c then atomQ p else neg (atomQ p)
 | atom (.inr _) | box _ | dia _ => yes
 | bot => cond (bot ∉ c)
 | conj a b => cond (conj a b ∈ c ↔ a ∈ c ∧ b ∈ c)
 | disj a b => cond (disj a b ∈ c ↔ a ∈ c ∨ b ∈ c)
 | impl a b =>
    if impl a b ∈ c then cond (a ∈ c → b ∈ c)
    else either (cond (a ∈ c ∧ b ∉ c)) (witness s c R a b)

def here (s c : Lab α) (R : Lab α → Probe α) :=
  every s (localTest s c R)
def test (s : Lab α) : Nat → Lab α → Probe α
 | 0, _ => no
 | n+1, c =>
   both (here s c (test s n))
     (above (either (here s c (test s n)) (move s c (test s n))))

def Good (s : Lab α) (M : Model α) (x : M.W) (n : Nat) (c : Lab α) :=
  Probe.sat (test s n c) M x

variable {s c : Lab α} {M : Model α} {x y : M.W} {n : Nat} {R : Lab α → Probe α}
@[simp] theorem move_iff :
    Probe.sat (move s c R) M x ↔ ∃ d ∈ subsets s, c ⊆ d ∧ Probe.sat (R d) M x := by
  simp [move]
@[simp] theorem witness_iff (a b : Form α) :
    Probe.sat (witness s c R a b) M x ↔
      ∃ y, M.le x y ∧ ∃ d ∈ subsets s, (c ⊆ d ∧ a ∈ d ∧ b ∉ d) ∧ Probe.sat (R d) M y := by
  simp [witness]
@[simp] theorem atom_test (p : α) :
    Probe.sat (localTest s c R (atom (.inl p))) M x ↔
      (M.V p x ↔ atom (.inl p) ∈ c) := by
  rw [localTest]; split <;> simp_all
theorem pos_test {a b} (t : impl a b ∈ c) :
    Probe.sat (localTest s c R (impl a b)) M x ↔ (a ∈ c → b ∈ c) := by
  rw [localTest,if_pos t,condition]
theorem neg_test {a b} (t : impl a b ∉ c) :
    Probe.sat (localTest s c R (impl a b)) M x ↔
      (a ∈ c ∧ b ∉ c) ∨ ∃ y, M.le x y ∧ ∃ d ∈ subsets s,
        (c ⊆ d ∧ a ∈ d ∧ b ∉ d) ∧ Probe.sat (R d) M y := by
  rw [localTest,if_neg t,disjoin,condition,witness_iff]

theorem good_succ :
    Good s M x (n+1) c ↔ Probe.sat (here s c (test s n)) M x ∧
      ∀ y, M.le x y → Probe.sat (here s c (test s n)) M y ∨
        ∃ d ∈ subsets s, c ⊆ d ∧ Good s M y n d := by
  simp only [Good,test,conjoin,above_iff,disjoin,move_iff]

theorem Good.localAt (h : Good s M x n c) (a) (t : a ∈ s) :
    Probe.sat (localTest s c (test s (n-1)) a) M x := by
  cases n
  · exact False.elim (miss h)
  · exact Probe.all _ _ |>.mp (good_succ.mp h).1 a t

theorem Good.follow (h : Good s M x n c) (e : M.le x y) :
    ∃ k d, c ⊆ d ∧ Good s M y k d := by
  cases n with
  | zero => exact False.elim (miss h)
  | succ n =>
    have u := (good_succ.mp h).2
    rcases u y e with v|⟨d,_,f,z⟩
    · exact ⟨n+1,c,fun _ m => m,good_succ.mpr ⟨v,fun w t => u w (M.trans e t)⟩⟩
    · exact ⟨n,d,f,z⟩
end IK.Uniform
