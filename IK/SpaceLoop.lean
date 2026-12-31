import IK.SpaceBuild
/-!
Unclocked iteration. A true header requests another transition. A
false header returns the remaining bits to the caller. A finite path
in the specification proves termination, even when its length is
exponential in the bound on configurations.
-/
namespace IK.Resource.Stack.Code
open Profiles Machine

inductive Path (step : Word → Word) (B : Nat) : Word → Word → Prop
 | refl (x) : Path step B x x
 | more {x y} (b : List.length x ≤ B) (h : Path step B (step x) y) :
    Path step B (true::x) y

variable {step f g : Word → Word} {B C : Nat} {x y z : Word}

theorem Path.trans (p : Path step B x y) (q : Path step B y z) : Path step B x z := by
  induction p with
  | refl => exact q
  | more b _ ih => exact .more b (ih q)
theorem Path.up (p : Path step B x y) (h : B ≤ C) : Path step C x y := by
  induction p with
  | refl => exact .refl _
  | more b _ ih => exact .more (Nat.le_trans b h) ih

theorem Path.one (b : x.length ≤ B) (e : step x = y) : Path step B (true::x) y :=
  .more b (e ▸ Path.refl _)

theorem Path.run {i j T N : Nat} {s : Mem} {c : Op} (e : j < i)
    (u : Free s i) (h : short s C)
    (p : ∀ a, Free a (i+1) → (a i).length ≤ B → short a (C+B) →
      Segment c a (C+B+T) (set a i (step (a i))))
    (a : Path step B x (false::y)) (t : y.length ≤ B)
    (l : C+B+T+(4*B+3) ≤ N) :
    Segment (.loop i (move i j (i+1)) c) (set s i x) N (set s j (y ++ s j)) := by
  have v := Nat.ne_of_lt e
  have r := u i (Nat.le_refl _)
  have f := u.weaken (Nat.le_succ i)
  generalize q : false::y = w at a
  induction a with
  | refl =>
    rw [← q]
    have d := move_run (set s i y) (Ne.symm v) (by omega : i ≠ i+1) (by omega)
      (by simp [u (i+1) (Nat.le_succ _)])
    rw [here,away v,overwrite,restore s r] at d
    have k := d.segment (written (i:=i) h (show C ≤ C+B by omega) (by omega))
      (show C+B+(4*y.length+3) ≤ N by omega)
    refine .more (written h (by omega) (by rw [List.length_cons]; omega))
      (here s i (false::y)) ?_ (.empty k.finish (by rw [away (Ne.symm v),r]))
    rw [overwrite]; exact k
  | @more x z b _ ih =>
    have d := p (set s i x) (f.put (Nat.lt_succ_self _) _) (by rwa [here])
      (written h (by omega) (by omega))
    rw [here,overwrite] at d
    refine .more (written h (by omega) (by rw [List.length_cons]; omega))
      (here s i (true::x)) ?_ (ih q)
    rw [overwrite]; exact d.up (by omega)

theorem InSpace.loop {A : Nat → Nat} (a : SP f) (b : SP step)
    (q : Bound 0 A)
    (t : ∀ w n, w.length ≤ n → Path step (A n) (f w) (false::g w) ∧ (g w).length ≤ A n) :
    SP g := by
  obtain ⟨T,h,u⟩ := a
  obtain ⟨U,v,z⟩ := b
  let S := fun n => T n + A n + inPlaceTime U (A n) + (4*A n+3)
  have r : Bound 0 (fun n => inPlaceTime U (A n)) := q.compose (inPlace_bound v)
  have l : Bound 0 S := ((h.add q).add r).add (((Bound.const 0 4).mul q).add (Bound.const 0 3))
  refine ⟨S,l,?_,?_⟩
  · intro w n e
    have := (t w n e).2
    unfold S; omega
  intro i j m _ e d
  obtain ⟨c,k⟩ := u.code i m (m+1) (by omega) (by omega) (by omega)
  obtain ⟨p,hp⟩ := z.inPlace m (m+1) (Nat.lt_succ_self _)
  refine ⟨.seq c (.loop m (move m j (m+1)) p),fun s n C free bnd small => ?_⟩
  have g' := k s n C (free.weaken (Nat.le_succ _)) bnd small
  rw [free m (Nat.le_refl _),List.append_nil] at g'
  obtain ⟨path,len⟩ := t _ _ bnd
  exact (g'.up (N:=C+S n) (by unfold S; omega)).seq
    (path.run d free small (T:=inPlaceTime U (A n)) (fun s => hp s _ _) len (by unfold S; omega))

namespace SD
open Classical
variable {P Q : Word → Prop}
theorem congr (a : SD P) (h : ∀ w, P w ↔ Q w) : SD Q :=
  InSpace.congr a fun w => flag_congr (h w)
theorem const (p : Prop) : SD (fun _ => p) := InSpace.const _
theorem pre (a : SD P) (b : SP f) : SD (fun w => P (f w)) := b.compose a
theorem branch (a : SD P) (b : SP f) (c : SP g) :
    SP (fun w => if P w then f w else g w) :=
  (InSpace.ifNil a c b).congr (by intro w; simp)
theorem not (a : SD P) : SD (fun w => ¬ P w) := by
  apply (a.branch (InSpace.const []) (InSpace.const [true])).congr
  intro w; simp [flag]
theorem and (a : SD P) (b : SD Q) : SD (fun w => P w ∧ Q w) := by
  apply (a.branch b (InSpace.const [])).congr
  intro w; by_cases e : P w <;> simp [e,flag]
theorem or (a : SD P) (b : SD Q) : SD (fun w => P w ∨ Q w) := by
  apply (a.branch (InSpace.const [true]) b).congr
  intro w; by_cases e : P w <;> simp [e,flag]
theorem imp (a : SD P) (b : SD Q) : SD (fun w => P w → Q w) :=
  (a.not.or b).congr fun _ => or_iff_not_imp_left.trans (by simp)
theorem iff (a : SD P) (b : SD Q) : SD (fun w => P w ↔ Q w) :=
  ((a.imp b).and (b.imp a)).congr (fun _ => iff_iff_implies_and_implies.symm)
end SD
end IK.Resource.Stack.Code
