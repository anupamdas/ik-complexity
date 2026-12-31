import IK.ProofReal
/-! An explicit uniform interpolation algorithm for IPC.
The finite tests can be extremely large. Only correctness of the
adjunctions is claimed here, independently of any efficiency bound. -/
namespace IK.Uniform
open F IPC Profiles Probe
variable {α : Type} [DecidableEq α]

def hitLabel (a : Form α) (b : Bool) : Probe α :=
  let s := a.subs
  anyOf (subsets s) fun c =>
    both (cond (a ∈ c ↔ b = true)) (test s (s.length+1) c)

def univ (a : Form α) := exclude (hitLabel a false)
def exis (a : Form α) := always (hitLabel a true)

variable {a : Form α} {M : Model α} {x : M.W} {b : Bool}

theorem hit_iff :
    Probe.sat (hitLabel a b) M x ↔
      ∃ c ∈ subsets a.subs, (a ∈ c ↔ b = true) ∧ Good a.subs M x (a.subs.length+1) c := by
  simp [hitLabel,Good]

theorem test_joint (N : Model (α ⊕ α)) (x : N.W) (t : N.sat a x ↔ b = true) :
    Probe.sat (hitLabel a b) (X N) x :=
  hit_iff.mpr ⟨_,Search.record_mem _ _,(at_label (mem_subs _)).trans t,
    checked (sub_closed a) N x⟩

theorem realization (z : a.md = 0) (t : Probe.sat (hitLabel a b) M x) :
    ∃ (N : Model (α ⊕ α)) (y : N.W), (N.sat a y ↔ b = true) ∧
      ∀ d, d.md = 0 → ((X N).sat d y ↔ M.sat d x) := by
  obtain ⟨c,_,e,h⟩ := hit_iff.mp t
  let u : World a.subs M := ⟨x,a.subs.length+1,c,h⟩
  exact ⟨expand _ M,u,(tracked u z (fun _ m => m)).trans e,fun _ g => old_truth u g⟩

theorem adjU (a : Form α) (d : F α) (z : a.md = 0) (g : d.md = 0) :
    Ent d (univ a).val ↔ ∀ N : Model (α ⊕ α), ∀ y, (X N).sat d y → N.sat a y := by
  constructor
  · intro h N y p
    apply Classical.byContradiction
    intro f
    have e := h (X N) y p
    exact excluded.mp e y (N.refl _) (test_joint _ _ (iff_of_false f Bool.false_ne_true))
  · intro h M x p
    apply excluded.mpr
    intro y l t
    obtain ⟨N,v,e,s⟩ := realization z t
    exact Bool.false_ne_true (e.mp (h N v ((s d g).mpr (M.persist d l p))))

theorem adjE (a : Form α) (d : F α) (z : a.md = 0) (g : d.md = 0) :
    Ent (exis a).val d ↔ ∀ N : Model (α ⊕ α), ∀ y, N.sat a y → (X N).sat d y := by
  constructor
  · intro h N y p
    apply h
    apply always_iff.mpr
    intro w e
    exact test_joint N w (iff_of_true (N.persist a e p) rfl)
  · intro h M x p
    have t := always_iff.mp p x (M.refl x)
    obtain ⟨N,v,e,s⟩ := realization z t
    exact (s d g).mp (h N v (e.mpr rfl))

def pitts (α : Type) [DecidableEq α] : IPC.Pitts α where
  univ a := (Uniform.univ a).val
  exis a := (Uniform.exis a).val
  umd a _ := (Uniform.univ a).property
  emd a _ := (Uniform.exis a).property
  adjU := Uniform.adjU
  adjE := Uniform.adjE

open Classical in
noncomputable def arbitrary (α : Type) : IPC.Pitts α := pitts α

theorem exists_pitts (α : Type) : Nonempty (IPC.Pitts α) := ⟨arbitrary α⟩
end IK.Uniform
