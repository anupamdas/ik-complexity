import IK.ScanDecide
/-!
Time bounds with a tower of elementary height. Postcomposition with a
fixed elementary bound adds a constant to the height. This is used for
the time of one compiled loop body and for the final tape simulation.
-/
namespace IK.Resource.Stack.Code
open Profiles Machine

def Tall (f : Nat → Nat) := ∃ i H, Bound i H ∧ ∀ n, f n ≤ tower 1 (H n)

namespace Tall
variable {f g : Nat → Nat} {d : Nat}

theorem mono (a : Tall f) (e : ∀ n, g n ≤ f n) : Tall g := by
  obtain ⟨i,H,b,u⟩ := a
  exact ⟨i,H,b,fun n => Nat.le_trans (e _) (u n)⟩
theorem base : Tall id :=
  ⟨0,id,Bound.base 0,fun n => tower_input n 0⟩

theorem post (a : Tall f) (e : Bound d g) : Tall (fun n => g (f n)) := by
  obtain ⟨i,H,b,u⟩ := a
  obtain ⟨p,h,t⟩ := e
  obtain ⟨k,_,v⟩ := Clock.majorant h d
  refine ⟨i,_,b.add (Bound.const i k),fun n => ?_⟩
  apply Nat.le_trans (t (f n))
  apply Nat.le_trans (v _)
  rw [← Clock.shift]
  exact tower_mono (u _) _

theorem of_bound (e : Bound d f) : Tall f := base.post e
theorem const (n : Nat) : Tall (fun _ => n) := of_bound (Bound.const 0 n)
theorem pair (a : Tall f) (b : Tall g) :
    ∃ B, Tall B ∧ ∀ n, f n ≤ B n ∧ g n ≤ B n := by
  obtain ⟨i,H,u,e⟩ := a
  obtain ⟨j,K,v,t⟩ := b
  have x := (u.lift (Nat.le_max_left i j)).add (v.lift (Nat.le_max_right i j))
  exact ⟨fun n => tower 1 (H n+K n),⟨_,_,x,fun _ => Nat.le_refl _⟩,
    fun n => ⟨Nat.le_trans (e _) (level_mono _ (Nat.le_add_right _ _)),
      Nat.le_trans (t _) (level_mono _ (Nat.le_add_left _ _))⟩⟩

theorem add (a : Tall f) (b : Tall g) : Tall (fun n => f n+g n) := by
  obtain ⟨B,h,u⟩ := a.pair b
  exact (h.post ((Bound.base 0).add (Bound.base 0))).mono
    (fun n => Nat.add_le_add (u n).1 (u n).2)

theorem mul (a : Tall f) (b : Tall g) : Tall (fun n => f n*g n) := by
  obtain ⟨B,h,u⟩ := a.pair b
  exact (h.post ((Bound.base 0).mul (Bound.base 0))).mono
    (fun n => Nat.mul_le_mul (u n).1 (u n).2)

theorem height (a : Bound d f) (b : Bound d g) : Tall (fun n => tower (f n) (g n)) :=
  ⟨d,_,a.add b,fun _ => tower_input ..⟩

theorem in_place (a : Tall f) : Tall (inPlaceTime f) :=
  (((const 2).add a).add (((const 2).mul base).add (const 1))).add
    (((const 4).mul a).add (const 3))
end Tall

theorem InPlace.tower {T f} (e : InPlace f T) (h : Tall T) :
    TowerTime (fun w => f w ≠ []) := by
  obtain ⟨c,p⟩ := e 0 1 (by decide)
  have out : c.machine.Outputs f (fun w => T w.length) (fun w => w.length + T w.length) := by
    intro w
    have g : Free (init w) 1 := by intro i v; simp [init,show i ≠ 0 by omega]
    obtain ⟨t,r,u⟩ := p _ _ g (show (init w 0).length ≤ w.length by simp [init])
    exact ⟨_,_,_,complete r (Nat.add_le_add_left u _),u,
      by rw [show c.machine.input = c.slot 0 from rfl,Op.at_slot List.mem_cons_self,here]; simp [init]⟩
  have t := c.machine.test.simulation (c.machine.test_run out)
  letI : DecidableEq (Letter c.Reg) := c.machine.test.decideLetter
  obtain ⟨i,H,⟨r,j,b⟩,s⟩ := (((Tall.const 2).mul (Tall.base.add h)).add (Tall.const 3)).mul
    (h.add (Tall.const 1))
  refine ⟨i,r,j,_,_,inferInstance,inferInstance,c.machine.test.compile,fun w => ?_⟩
  obtain ⟨k,v,e,x,y⟩ := t w
  exact ⟨_,k,v,e,Nat.le_trans (Nat.le_trans x (s w.length))
    (level_mono _ (Nat.le_succ_of_le (b _))),y⟩
end IK.Resource.Stack.Code
