import IK.StackBuilder
/-!
Conversions to one-stack transducers and closure under polynomial-time
composition. The height bound follows from the actual instruction count.
-/
namespace IK.Resource.Stack.Code
open Profiles Machine

def inPlaceTime (T : Nat → Nat) (n) := 2+T n+(2*n+1)+(4*T n+3)

def InPlace (f : Word → Word) (T : Nat → Nat) :=
  ∀ i m, i < m → ∃ c : Op,
    ∀ s n, Free s m → (s i).length ≤ n → Cost c s (T n) (set s i (f (s i)))

variable {f g : Word → Word} {T U : Nat → Nat} {d : Nat}

theorem Builds.inPlace (a : Builds f T) : InPlace f (inPlaceTime T) := by
  intro i m l
  have x := Nat.ne_of_lt l
  obtain ⟨p,h⟩ := a i m (m+1) x (by omega) (by omega)
  refine ⟨.seq (.seq p (clear i)) (move m i (m+1)),fun s n v t => ?_⟩
  have e := v m (Nat.le_refl _)
  have g := h s n (v.weaken (Nat.le_succ m)) t
  rw [e,List.append_nil] at g
  have k := a.output t
  have y : i ≠ m+1 := by omega
  have w := (g.seq (erase _ i)).seq (move_run _ (Ne.symm x) (by omega) y
    (by simp [Ne.symm y,v (m+1) (Nat.le_succ _)]))
  simp only [away (Ne.symm x),away x,here,commute x,overwrite,List.append_nil,restore s e] at w
  exact w.up (by unfold inPlaceTime; omega)

theorem InPlace.stack (a : InPlace f T) (h : Bound d T) : StackCost d f := by
  obtain ⟨c,p⟩ := a 0 1 (by decide)
  refine compile (p:=c) h (fun w => ?_)
  have g : Free (init w) 1 := by intro i e; simp [init,show i ≠ 0 by omega]
  exact ⟨_,p _ _ g (by simp [init]),by simp [init]⟩

theorem inPlace_bound (b : Bound d T) : Bound d (inPlaceTime T) := by
  unfold inPlaceTime
  repeat' first | exact b | exact Bound.base _ | exact Bound.const _ _ | apply Bound.add | apply Bound.mul

namespace Realizes

theorem stack (a : Realizes d f) : StackCost d f := by
  obtain ⟨_,b,p⟩ := a
  exact p.inPlace.stack (inPlace_bound b)

theorem tape (a : Realizes d f) : TapeCost d f := to_tape a.stack

theorem length (a : Realizes d f) : ∃ T, Bound d T ∧ ∀ w, (f w).length ≤ T w.length := by
  obtain ⟨_,b,p⟩ := a
  exact ⟨_,b,fun w => p.output (Nat.le_refl _)⟩

theorem lift (a : Realizes d f) {i} (h : d ≤ i) : Realizes i f := by
  obtain ⟨_,b,p⟩ := a; exact ⟨_,b.lift h,p⟩

theorem identity : Realizes d id :=
  ⟨_,((Bound.const d 6).mul (Bound.base d)).add (Bound.const d 3),Builds.identity⟩
theorem reverse : Realizes d List.reverse :=
  ⟨_,((Bound.const d 6).mul (Bound.base d)).add (Bound.const d 3),Builds.reverse⟩
theorem const (w : Word) : Realizes d (fun _ => w) := ⟨_,Bound.const _ _,Builds.const w⟩

theorem append (a : Realizes d f) (b : Realizes d g) : Realizes d (fun w => f w ++ g w) := by
  obtain ⟨_,x,p⟩ := a
  obtain ⟨_,y,q⟩ := b
  exact ⟨_,((Bound.const d 1).add y).add x,p.append q⟩

theorem congr (a : Realizes d f) (e : ∀ w, f w = g w) : Realizes d g := by
  rw [← funext e]; exact a

theorem compose (a : Realizes d f) (b : Poly g) : Realizes d (fun w => g (f w)) := by
  obtain ⟨T,x,p⟩ := a
  obtain ⟨U,⟨r,z,v⟩,q⟩ := b
  have u : Bound d (fun n => U (T n)) := (x.apply_poly z).mono (fun n => v _)
  exact ⟨_,(((Bound.const d 2).add x).add u).add
    (((Bound.const d 2).mul x).add (Bound.const d 1)),p.compose q⟩

theorem duplicate (d) : Realizes d (fun w => w ++ w) := identity.append identity
end Realizes
end IK.Resource.Stack.Code
