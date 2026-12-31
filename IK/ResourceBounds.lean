import IK.ResourceTransfer
/-!
Standard many-one reductions on binary strings. The transducer has
a designated output track, and halts with its head back at the origin.
Height zero gives a polynomial time bound. Allowing an arbitrary fixed
height gives the elementary reductions.
-/
namespace IK.Resource
open Profiles Machine Stack
abbrev Binary := Word → Prop
def Bound (i : Nat) (f : Nat → Nat) := ∃ p, Polynomial p ∧ ∀ n, f n ≤ tower (p n) i
namespace Bound
variable {f g : Nat → Nat} {i j : Nat}

theorem mono (a : Bound i f) (h : ∀ n, g n ≤ f n) : Bound i g := by
  obtain ⟨p,b,u⟩ := a
  exact ⟨p,b,fun n => Nat.le_trans (h n) (u n)⟩
theorem lift (a : Bound i f) (h : i ≤ j) : Bound j f := by
  obtain ⟨p,b,u⟩ := a
  exact ⟨p,b,fun n => Nat.le_trans (u n) (level_mono _ h)⟩
theorem poly (a : Polynomial f) (i) : Bound i f :=
  (show Bound 0 f from ⟨f,a,fun _ => Nat.le_refl _⟩).lift (Nat.zero_le _)
theorem base (i) : Bound i (fun n => n) := poly Polynomial.base i
theorem const (i k) : Bound i (fun _ => k) := poly (Polynomial.const k) i
theorem power (a : Bound i f) (k) : Bound i (fun n => f n ^ k) := by
  obtain ⟨p,b,u⟩ := a
  cases i with
  | zero => exact ⟨_,b.power k,fun n => Nat.pow_le_pow_left (u n) k⟩
  | succ i =>
    exact ⟨_,(b.add (Polynomial.const 1)).mul (Polynomial.const (k+1)),fun n =>
      Nat.le_trans (Nat.pow_le_pow_left (u n) k) (Diagram.absorb _ k _)⟩
theorem both (a : Bound i f) (b : Bound i g) :
    ∃ B, Bound i B ∧ ∀ n, f n ≤ B n ∧ g n ≤ B n ∧ 2 ≤ B n := by
  obtain ⟨p,u,h⟩ := a
  obtain ⟨q,v,k⟩ := b
  let r := fun n => p n + q n + 2
  refine ⟨fun n => tower (r n) i,⟨r,(u.add v).add (Polynomial.const 2),fun n => Nat.le_refl _⟩,
    fun n => ⟨Nat.le_trans (h n) (tower_mono (by unfold r; omega) i),
      Nat.le_trans (k n) (tower_mono (by unfold r; omega) i),?_⟩⟩
  exact Nat.le_trans (show 2 ≤ r n by unfold r; omega) (level_mono (r n) (Nat.zero_le _))

theorem add (a : Bound i f) (b : Bound i g) : Bound i (fun n => f n + g n) := by
  obtain ⟨B,h,u⟩ := a.both b
  refine (h.power 2).mono fun n => ?_
  obtain ⟨x,y,z⟩ := u n
  exact Nat.le_trans (Nat.add_le_add x y)
    (by rw [← Nat.mul_two,Nat.pow_two]; exact Nat.mul_le_mul_left _ z)
theorem mul (a : Bound i f) (b : Bound i g) : Bound i (fun n => f n * g n) := by
  obtain ⟨B,h,u⟩ := a.both b
  refine (h.power 2).mono fun n => ?_
  rw [Nat.pow_two]; exact Nat.mul_le_mul (u n).1 (u n).2.1
theorem apply_poly (a : Bound i f) (b : Polynomial g) : Bound i (fun n => g (f n)) := by
  obtain ⟨k,u⟩ := TM.power_majorant b
  exact ((a.add (const _ 2)).power k).mono (fun n => u _)
end Bound

def OutputsIn (f : Word → Word) (T : Nat → Nat) :=
  ∃ (Q σ : Type) (D : Device Q σ) (track : σ → Option Bool),
    track D.raw.blank = none ∧ ∀ w, ∃ s t b,
      D.Trace w s t b ∧ t ≤ T w.length ∧ (D.run w t).head = 0 ∧
        ∀ i, track ((D.run w t).tape i) = (f w)[i]?
def TapeCost (i : Nat) (f : Word → Word) := ∃ T, Bound i T ∧ OutputsIn f T
def StackCost (i : Nat) (f : Word → Word) :=
  ∃ (Q R : Type) (r : DecidableEq R),
    letI : DecidableEq R := r
    ∃ (P : Program Q R) (T S : Nat → Nat), Bound i T ∧ Bound i S ∧
      P.Outputs f (fun w => T w.length) (fun w => S w.length)
def ManyOne (i : Nat) (L K : Binary) :=
  ∃ f, TapeCost i f ∧ ∀ w, K (f w) ↔ L w
def ElementaryReduction (L K : Binary) := ∃ i, ManyOne i L K
def SpaceHard (d : Nat) (K : Binary) := ∀ L, ExponentialSpace d L → ManyOne 0 L K
def TowerHard (K : Binary) := ∀ L, TowerTime L → ElementaryReduction L K
def SpaceComplete (d : Nat) (K : Binary) := ExponentialSpace d K ∧ SpaceHard d K
def TowerComplete (K : Binary) := TowerTime K ∧ TowerHard K

theorem to_tape {i f} (e : StackCost i f) : TapeCost i f := by
  obtain ⟨Q,R,r,P,T,S,h,g,u⟩ := e
  letI : DecidableEq R := r
  refine ⟨_,(((Bound.const i 2).mul g).add (Bound.const i 3)).mul h,_,_,P.compile,
    (fun z => z.2 P.input),rfl,fun w => ?_⟩
  obtain ⟨k,b,a,c,t⟩ := P.transducer u w
  exact ⟨_,k,b,a,c,t⟩

theorem many_one {i f} {L K : Binary} (e : StackCost i f) (h : ∀ w, K (f w) ↔ L w) :
    ManyOne i L K := ⟨f,to_tape e,h⟩
end IK.Resource
