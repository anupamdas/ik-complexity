import IK.ProofCloseCount
import IK.ProofAddressesFinite
import IK.ExactAppendix

/-! Further conclusions on finite IPC witnesses and the budget lemma.
The raw edge relation is independent of the order model and is only
required to have both lifts after deletion. -/
namespace IK.Budget
open F Round IPC
variable {α : Type} {S : List (F α)} {N : Model (F α)} {B : Plan N}
  {R : N.W → N.W → Prop}

def retained (B : Plan N) (R : N.W → N.W → Prop) (x y : N.W) :=
  R x y ∧ B.pay x 1 ∧ ∀ k, B.pay x (k+1) → B.pay y k

structure AfterDeletion (B : Plan N) (R : N.W → N.W → Prop) (S : List (F α)) : Prop where
  forth : ∀ {x y u}, retained B R x y → N.le x u → ∃ v, retained B R u v ∧ N.le y v
  back : ∀ {x y v}, retained B R x y → N.le y v → ∃ u, retained B R u v ∧ N.le x u
  boxes : ∀ {x y a}, R x y → box a ∈ S → N.V (box a) x →
    N.sat (sharp a) y ∧ N.V (box a) y
  diamonds : ∀ {x y a}, R x y → dia a ∈ S →
    N.sat (sharp a) y ∨ N.V (dia a) y → N.V (dia a) x
  missing : ∀ {x a}, B.pay x 1 → box a ∈ S → ¬N.V (box a) x →
    ∃ u v, N.le x u ∧ retained B R u v ∧ ¬N.sat (sharp a) v
  present : ∀ {x a}, B.pay x 1 → dia a ∈ S → N.V (dia a) x →
    ∃ y, retained B R x y ∧ N.sat (sharp a) y

def chosen (h : AfterDeletion B R S) : Model (F α) :=
  { N with R := retained B R, forth := h.forth, back := h.back }

theorem raw_budget (P : Pitts (F α)) (h : AfterDeletion B R S)
    {x : N.W} {r : Nat} (t : B.pay x r) : N.sat (E P true S r) x := by
  let C : Plan (chosen h) := ⟨B.pay,B.zero,B.down,B.constant⟩
  have move (a : F (F α)) (d : a.md = 0) (y : N.W) :
      (chosen h).sat a y ↔ N.sat a y := by
    have q := ipc_transfer (chosen h) N (fun v i => v = i) id
      (by rintro v _ v' rfl e; exact ⟨_,rfl,e⟩)
      (by rintro v _ v' rfl e; exact ⟨_,rfl,e⟩)
      (by rintro v _ rfl p; exact Iff.rfl) a d (x:=y) rfl
    rwa [rename_id] at q
  have g : Obligations C S := by
    constructor
    · intro u v a e m b
      have q := h.boxes e.1 m b
      exact ⟨(move _ (md_sharp a) _).mpr q.1,q.2⟩
    · intro u v a e m b
      exact h.diamonds e.1 m (b.imp (move _ (md_sharp a) _).mp id)
    · intro u a p m b
      obtain ⟨w,v,l,e,q⟩ := h.missing p m b
      exact ⟨w,v,l,⟨e,e.2⟩,fun j => q ((move _ (md_sharp a) _).mp j)⟩
    · intro u a p m b
      obtain ⟨v,e,q⟩ := h.present p m b
      exact ⟨v,⟨e,e.2⟩,(move _ (md_sharp a) _).mpr q⟩
  exact (move _ (E_md ..) _).mp (stages (B:=C) P g (x:=x) t)
end IK.Budget

namespace IK.Types
open F IPC Round Profiles
variable {α : Type} {a : F α} {S : List (F α)} {r : Nat} {P : Pitts (F α)}

/-- A failed test has a finite rooted poset witness, even if the
construction used to prove failure has infinitely many worlds. -/
theorem failed_iff :
    ¬ Ent (E P true S r) (sharp a) ↔
      ∃ (M : Model (F α)), ∃ x, Whole P S r M x ∧ ¬M.sat (sharp a) x := by
  constructor
  · intro h
    have b : ¬ Valid .k (impl (E P true S r) (sharp a)) :=
      fun v => h (fun M x => v M trivial x x (M.refl x))
    obtain ⟨M,fin,x,b⟩ := finite_model (fun _ u => u) (Nat.le_refl _) b
    obtain ⟨y,_,g,no⟩ := fail_imp b
    have f : At P S r M y := ⟨⟨_,fin⟩,g⟩
    exact ⟨_,_,Cone.all f,fun t => no ((Cone.at_form (M.refl y) _ (md_sharp _)).mpr t)⟩
  · rintro ⟨M,x,g,t⟩ c
    exact t (c M x (g.stage _))

def ExactFirst (P : Pitts (F α)) (a : F α) (n : Nat) :=
  Valid .k4 a ∧
  (∀ r, Ent (E P true a.subs r) (sharp a) ↔ n ≤ r) ∧
  (∀ r, r < n → ¬Stable P a.subs r ∧
    ∃ (M : Model (F α)), ∃ x, Whole P a.subs r M x ∧ ¬M.sat (sharp a) x)

theorem exact_first {n : Nat} (e : ∀ r, Ent (E P true a.subs r) (sharp a) ↔ n ≤ r) :
    ExactFirst P a n := by
  have t := (e n).mpr (Nat.le_refl _)
  refine ⟨Round.sound ((IPC.unroll P true a.subs _ (md_sharp a) n).mp t),e,?_⟩
  intro r h
  have g : ¬Ent (E P true a.subs r) (sharp a) := fun j => Nat.not_le.mpr h ((e r).mp j)
  exact ⟨fun q => g (fun M x u => t M x (permanent q n M x u)),failed_iff.mp g⟩

end IK.Types

namespace IK.Few.Binary
open F IPC Types Round

theorem unbounded (b : Nat → Nat → Nat) :
    ∃ (a : F Nat) (l : List (F Nat)) (n : Nat),
      Names a l ∧ a.md = 2 ∧ l.length = 5 ∧ b l.length a.md < n ∧
      ExactFirst (Uniform.pitts _) a n := by
  obtain ⟨_,_,a,_,_,_,_,_,t,h⟩ := few (b 5 2 + 1) (by omega)
  obtain ⟨e,_,_,_,g⟩ := t
  refine ⟨_,_,_,h,e,rfl,?_,exact_first g⟩
  rw [e]
  change b 5 2 < 2^(b 5 2 + 1)
  exact Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
end IK.Few.Binary

namespace IK.Exact
theorem finite_failures {n : Nat} (h : 0 < n) :
    Types.ExactFirst (Uniform.pitts _) (binary n) (2^(2^n)+n-1) :=
  Types.exact_first (binary_rounds h)
end IK.Exact
