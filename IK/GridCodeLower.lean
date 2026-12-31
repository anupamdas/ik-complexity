import IK.GridCodeValidate
/-!
The tape reduction first produces unary parameters and then writes
the full five tables with the injective midpoint tile names. No device
description or promise on the game input is used by the game decoder.
-/
namespace IK.GridCode
open Resource Resource.Stack.Code Dict Emit Machine Profiles
open Resource.Stack (Word)

variable {Q σ : Type} [DecidableEq Q] [DecidableEq σ] (M : Device Q σ)
  {L : Resource.Binary} {k d : Nat} {r : Nat → Nat}

def produce (k : Nat) (r : Nat → Nat) (w : Word) :=
  encode (M.parameter false k w.length) (r w.length + 1)
    (rename (Mid.tile (M.chosen false).pad) (M.board false w))

theorem produce_cost {i} (h : Realizes i (prepare M false k r)) :
    Realizes i (produce M k r) := by
  let e := prepare M false k r
  have x : W e id := ⟨_,components.2.2.1,fun _ => (components.2.2.2 ..).2.2⟩
  have y : N e (fun w => M.parameter false k w.length) :=
    ⟨_,components.1,fun _ => (components.2.2.2 ..).1⟩
  have z : N e (fun w => r w.length) := ⟨_,components.2.1,fun _ => (components.2.2.2 ..).2.1⟩
  exact (encode_cost y (z.add (N.const 1)) (Mid.board M false x)).run h

theorem produce_ok (g : M.generates false L k r) (w : Word) :
    uniform (produce M k r w) ↔ L w := by
  have h : 2 ≤ M.parameter false k w.length := by unfold Device.parameter TM.widen; omega
  have t := admissible (Mid.tile (M.chosen false).pad) (board_admissible M false w)
  rw [produce,encoded h (Nat.succ_pos _) t,Nat.succ_sub_one,
    wins (Mid.tile_inj (M.chosen false).pad),g]
  simp

theorem fixed_map (g : M.generates false L k (fun _ => d)) : Fast L (fixed (d+1)) := by
  refine ⟨_,produce_cost M (fixed_prepare M false k d),?_⟩
  intro w
  rw [fixed,produce_ok M g,produce,rank_read]
  simp

theorem uniform_map (g : M.generates false L 0 (fun n => tower (TM.power k n) d)) :
    Elementary L uniform :=
  ⟨d,_,produce_cost M (uniform_prepare M false 0 k d),produce_ok M g⟩

theorem fixed_reduction (a : ExponentialSpace (d+1) L) : Fast L (fixed (d+1)) := by
  obtain ⟨_,t,Q,σ,q,z,D,g⟩ := a
  letI : DecidableEq Q := q
  letI : DecidableEq σ := z
  obtain ⟨_,w⟩ := D.fixed false g t
  exact fixed_map D w

theorem uniform_reduction (a : TowerTime L) : Elementary L uniform := by
  obtain ⟨_,_,t,Q,σ,q,z,D,g⟩ := a
  letI : DecidableEq Q := q
  letI : DecidableEq σ := z
  obtain ⟨_,w⟩ := D.uniform false g t
  exact uniform_map D w

theorem fixed_hard (d) : SpaceHard (d+1) (fixed (d+1)) :=
  fun _ h => (fixed_reduction h).cost
theorem uniform_hard : TowerHard uniform :=
  fun _ h => (uniform_reduction h).cost
end IK.GridCode
