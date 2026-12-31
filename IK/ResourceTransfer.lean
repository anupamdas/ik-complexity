import IK.ResourceWriter
/-!
The precise interface for turning an indexed-cell bound into a machine
bound. A realisation is a single finite bit-stack program for all inputs,
with polynomial overhead measured on the charged run. No statement in
this module treats an arbitrary function returning a Probe as executable.
-/
namespace IK.Resource
open Stack Machine Profiles Diagram
variable {L : Word → Prop} {A : Word → Probe}
def TimeCode (A : Word → Probe) : Prop :=
  ∃ (Q R : Type) (_ : DecidableEq Q) (decR : DecidableEq R),
    letI : DecidableEq R := decR
    ∃ (P : Program Q R) (k : Nat), ∀ w, ∃ t N, P.Eval w N t (A w).ans ∧
        t ≤ (w.length+3+(A w).ticks)^k
def SpaceCode (A : Word → Probe) : Prop :=
  ∃ (Q R : Type) (_ : DecidableEq Q) (decR : DecidableEq R),
    letI : DecidableEq R := decR
    ∃ (P : Program Q R) (k : Nat), ∀ w, ∃ t, P.Eval w ((w.length+3+(A w).peak)^k) t (A w).ans

theorem poly_lift {f g : Nat → Nat} (a : Polynomial f) (b : Polynomial g) :
    Polynomial (fun n => f (g n)) := by
  obtain ⟨k,g⟩ := TM.power_majorant a
  obtain ⟨l,u⟩ := (b.add (Polynomial.const 2)).power k
  exact ⟨l,fun n h => Nat.le_trans (g _) (u n h)⟩

theorem machine_space (h : SpaceCode A) (e : ∀ w, (A w).ans = true ↔ L w)
    (d r : Nat) (u : ∀ w, (A w).peak ≤ (tower (w.length+3) d)^r) :
    ExponentialSpace d L := by
  obtain ⟨Q,R,q,z,P,k,p⟩ := h
  letI : DecidableEq Q := q
  letI : DecidableEq R := z
  letI : DecidableEq (Letter R) := P.decideLetter
  obtain ⟨i,g⟩ := (Polynomial.base.add (Polynomial.base.power r)).power k
  have t (w : Word) : (w.length+3+(A w).peak)^k ≤ (tower (w.length+3) d)^i := by
    have f := floor w.length d
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add f (u w)) k) (g _ (by omega))
  cases d with
  | zero =>
    refine ⟨_,((Polynomial.base.add (Polynomial.const 3)).power i),(State Q R),_,inferInstance,
      inferInstance,P.compile,fun w => ?_⟩
    obtain ⟨j,a,y⟩ := p w
    obtain ⟨b,_,s,_⟩ := P.simulate y
    exact ⟨b,_,s.resize (t w),e w⟩
  | succ d =>
    refine ⟨_,((Polynomial.base.add (Polynomial.const 4)).mul (Polynomial.const (i+1))),(State Q R),_,inferInstance,
      inferInstance,P.compile,fun w => ?_⟩
    obtain ⟨j,a,y⟩ := p w
    obtain ⟨b,_,s,_⟩ := P.simulate y
    exact ⟨b,_,s.resize (Nat.le_trans (t w) (absorb _ _ _)),e w⟩

theorem machine_time (h : TimeCode A) (e : ∀ w, (A w).ans = true ↔ L w)
    (r : Nat) (u : ∀ w, (A w).ticks ≤ (tower (w.length+3) (w.length+1))^r) :
    TowerTime L := by
  obtain ⟨Q,R,q,z,P,k,p⟩ := h
  letI : DecidableEq Q := q
  letI : DecidableEq R := z
  letI : DecidableEq (Letter R) := P.decideLetter
  have a := (Polynomial.base.add (Polynomial.base.power r)).power k
  obtain ⟨i,g⟩ := (((Polynomial.const 2).mul (Polynomial.base.add a)).add
    (Polynomial.const 3)).mul a
  have l := ((Polynomial.base.add (Polynomial.const 4)).mul (Polynomial.const (i+1))).add Polynomial.base
  refine ⟨0,_,l,_,_,inferInstance,inferInstance,P.compile,fun w => ?_⟩
  obtain ⟨t,N,h,b⟩ := p w
  obtain ⟨x,y⟩ := P.time_space h
  obtain ⟨j,d,s,_⟩ := P.simulate y
  refine ⟨_,j,_,s,?_,e w⟩
  let B := tower (w.length+3) (w.length+1)
  have f : w.length+3 ≤ B := floor ..
  have m := Nat.le_trans b (Nat.pow_le_pow_left (Nat.add_le_add f (u w)) k)
  have r := Nat.mul_le_mul (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (Nat.add_le_add (show w.length ≤ B by omega) m)) 3) m
  have t := Nat.le_trans d (Nat.le_trans r (g B (by omega)))
  exact Nat.le_trans t (Nat.le_trans (absorb (w.length+3) i w.length) (tower_input ..))

theorem ik_time (v) (a : TimeCode (Input.time v)) : TowerTime (Input.Language v) := by
  obtain ⟨r,g⟩ := Input.raw_time
  exact machine_time a (Input.time_language v) r (g v)
theorem ik_space (v d) (a : SpaceCode (Input.space v d)) :
    ExponentialSpace d (Input.Fragment v d) := by
  obtain ⟨r,g⟩ := Input.raw_space
  exact machine_space a (Input.space_language v d) d r (g v d)

/-- The concrete IPC stages now have both instrumented
solvers, without a uniform interpolation assumption. -/
theorem ipc_stages {α : Type} [DecidableEq α] (b : Bool) (S : List (F α)) (a : F α) (r) :
    ((Rounds.bounded b S a r).ans = true ↔ IPC.Ent (Established.stage b S r) (Round.sharp a)) ∧
    ((Rounds.unrestricted b S a r).ans = true ↔ IPC.Ent (Established.stage b S r) (Round.sharp a)) :=
  Rounds.implicit_test (Uniform.pitts (F α)) b S a r
end IK.Resource
