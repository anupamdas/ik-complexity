import IK.ProofResults
/-! Uniform interpolation in the presence of arbitrary parameters.
Use an open order map to keep every parameter, including ones not
appearing in the formula, when realising a fresh tuple of witnesses. -/
namespace IK.Lifting
open IPC F Uniform
variable {α β γ : Type}

structure Frame where
  W : Type
  le : W → W → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z

def frame (M : Model α) : Frame := ⟨M.W,M.le,M.refl,@M.trans⟩

structure Val (K : Frame) (α : Type) where
  v : α → K.W → Prop
  mono : ∀ {p x y}, K.le x y → v p x → v p y

abbrev Tuple (K : Frame) (α : Type) := Val K (F α)

def given (M : Model α) : Val (frame M) α := ⟨M.V,@M.mono⟩
variable {K L : Frame}

theorem Val.ext {A B : Val K α} (g : ∀ i w, A.v i w ↔ B.v i w) : A = B := by
  have t : A.v = B.v := funext fun i => funext fun w => propext (g i w)
  cases A; cases B; congr

def Val.model (A : Val K α) : Model α where
  W := K.W
  le := K.le
  refl := K.refl
  trans := K.trans
  R _ _ := False
  forth e := e.elim
  back e := e.elim
  V := A.v
  mono := A.mono

abbrev Val.atF (A : Val K α) (a : F α) (x : K.W) := A.model.sat a x

theorem ordinary (M : Model α) (a : F α) (z : a.md = 0) (x : M.W) :
    (given M).atF a x ↔ M.sat a x := by
  have e := ipc_transfer (given M).model M Eq id
    (by rintro x _ u rfl l; exact ⟨u,rfl,l⟩)
    (by rintro x _ u rfl l; exact ⟨u,rfl,l⟩)
    (by rintro x _ rfl p; exact Iff.rfl) a z (x:=x) rfl
  rw [rename_id] at e
  exact e

def Val.pair (A : Val K α) (B : Val K β) : Val K (α ⊕ β) where
  v := Sum.elim A.v B.v
  mono := by rintro (p|q) x y l; exact A.mono l; exact B.mono l

def Val.map (A : Val K α) (f : β → α) : Val K β :=
  ⟨fun i => A.v (f i),fun h => A.mono h⟩

structure Cover (L K : Frame) where
  π : L.W → K.W
  up : ∀ {u v}, L.le u v → K.le (π u) (π v)
  back : ∀ {u x}, K.le (π u) x → ∃ v, L.le u v ∧ π v = x

def Val.pull (A : Val K α) (p : Cover L K) : Val L α :=
  ⟨fun i x => A.v i (p.π x),fun l => A.mono (p.up l)⟩

theorem Val.lift (A : Val K α) (p : Cover L K) (a : F α) (z : a.md = 0) (x : L.W) :
    (A.pull p).atF a x ↔ A.atF a (p.π x) := by
  have h := ipc_transfer (A.pull p).model A.model (fun x y => p.π x = y) id
    (by rintro x _ u rfl l; exact ⟨p.π u,rfl,p.up l⟩)
    (by rintro x _ y rfl l; obtain ⟨v,q,r⟩ := p.back l; exact ⟨v,r,q⟩)
    (by rintro x _ rfl i; exact Iff.rfl) a z (x:=x) rfl
  rw [rename_id] at h
  exact h

variable {a : F (α ⊕ α)} {A : Val K α} {x : K.W}

theorem Val.witness [DecidableEq α] (z : a.md = 0) {b}
    (t : Probe.sat (hitLabel a b) A.model x) :
    ∃ (L : Frame) (p : Cover L K) (y : L.W) (B : Val L α),
      p.π y = x ∧ (((A.pull p).pair B).atF a y ↔ b = true) := by
  obtain ⟨c,_,e,h⟩ := hit_iff.mp t
  let N := expand a.subs A.model
  let p : Cover (frame N) K := {
    π := fun u => u.pt
    up := fun l => l.1
    back := by
      intro u x l
      obtain ⟨k,d,g,r⟩ := u.good.follow l
      exact ⟨⟨x,k,d,r⟩,⟨l,g⟩,rfl⟩ }
  let y : World a.subs A.model := ⟨x,a.subs.length+1,c,h⟩
  refine ⟨_,p,y,(given N).map Sum.inr,rfl,?_⟩
  rw [show (A.pull p).pair ((given N).map Sum.inr) = given N from
    Val.ext (by rintro (i|i) w <;> exact Iff.rfl)]
  exact (ordinary N a z y).trans ((tracked y z (fun _ q => q)).trans e)

variable (P : Pitts α)

theorem Val.counter (z : a.md = 0) (h : ¬A.atF (P.univ a) x) :
    ∃ (L : Frame) (p : Cover L K) (y : L.W) (B : Val L α),
      K.le x (p.π y) ∧ ¬((A.pull p).pair B).atF a y := by
  classical
  have u := P.umd _ z
  have q := (univ a).property
  have t := (P.adjU _ _ z q).mpr ((Uniform.adjU _ _ z q).mp (fun _ _ g => g))
  have bad := mt Probe.excluded.mpr (mt (t A.model x) h)
  obtain ⟨v,bad⟩ := Classical.not_forall.mp bad
  obtain ⟨l,g⟩ := Classical.not_imp.mp bad
  obtain ⟨L,p,y,B,r,j⟩ := Val.witness (A:=A) z (Classical.byContradiction g)
  exact ⟨L,p,y,B,r.symm ▸ l,mt j.mp Bool.false_ne_true⟩

theorem Val.existsAt (z : a.md = 0) (h : A.atF (P.exis a) x) :
    ∃ (L : Frame) (p : Cover L K) (y : L.W) (B : Val L α),
      p.π y = x ∧ ((A.pull p).pair B).atF a y := by
  classical
  have q := (exis a).property
  have t := (P.adjE _ _ z q).mpr ((Uniform.adjE _ _ z q).mp (fun _ _ g => g))
  have g := Probe.always_iff.mp (t A.model x h) x (K.refl _)
  obtain ⟨L,p,y,B,r,j⟩ := Val.witness (A:=A) z g
  exact ⟨L,p,y,B,r,j.mpr rfl⟩

theorem Val.useAll (z : a.md = 0) (h : A.atF (P.univ a) x) (B : Val K α) :
    (A.pair B).atF a x :=
  (P.adjU _ _ z (P.umd _ z)).mp (fun _ _ g => g) (A.pair B).model x h

theorem Val.give (z : a.md = 0) (B : Val K α) (h : (A.pair B).atF a x) :
    A.atF (P.exis a) x :=
  (P.adjE _ _ z (P.emd _ z)).mp (fun _ _ g => g) (A.pair B).model x h

end IK.Lifting
