import IK.ResourcePasses
import IK.ResourceDevice
/-!
Every deterministic finite bit-stack program has a single-tape
implementation with at most (2 S + 3) T transitions and largest
visited index at most S. The final stack contents are preserved.
The same compiler therefore also gives tape transducers.
-/
namespace IK.Resource.Stack.Program
open Machine
variable {Q R : Type} [DecidableEq R]
variable (P : Program Q R) (v : Bool) {N : Nat} {q p : Q} {s : Store R} {c : Cmd R}

theorem right_steps (h : (s c.1).length < N) (i) (u : i ≤ (s c.1).length) :
    P.Goes v N (out p s c 0) i (out p s c i) := by
  induction i with
  | zero => exact Goes.refl _
  | succ i ih => exact (ih (by omega)).add (P.outward v u h)

theorem left_steps (i) : P.Goes v N (ret p s c i) (i+1) (ready p (edit s c)) := by
  induction i with
  | zero => exact P.end_pass v
  | succ i ih =>
    rw [Nat.add_comm (i+1) 1]
    exact (P.inward v i).add ih

theorem full_step (a : P.stop q = none) (h : P.next q (read s 0) = (p,c)) (e : short s N) :
    P.Goes v (N+1) (ready q s) (2*(s c.1).length+3) (ready p (edit s c)) := by
  let n := (s c.1).length
  rw [show 2*(s c.1).length+3 = 1+n+1+(n+1) by unfold n; omega]
  exact (((P.begin_pass v a h).add
    (P.right_steps v (Nat.lt_succ_of_le (e c.1)) _ (Nat.le_refl _))).add
      (P.reverse_at v rfl)).add (P.left_steps v n)

variable {P}
theorem Runs.simulate {t b z} (e : P.Runs N q s t b z) :
    ∃ k q', k ≤ (2*N+3)*t ∧ P.Goes v (N+1) (ready q s) k (ready q' z) ∧
      P.stop q' = some b := by
  induction e with
  | done _ a => exact ⟨0,_,Nat.zero_le _,Goes.refl _,a⟩
  | @step q s q' c t b a h m l _ ih =>
    obtain ⟨k,w,d,g,u⟩ := ih
    refine ⟨_,w,?_,(P.full_step v m l h).add g,u⟩
    have := h c.1
    rw [Nat.mul_succ]; omega

variable (P)
def compile : Device (State Q R) (Letter R) where
  raw := P.machine true
  code := P.code
  injective := P.code_inj
  nonblank b := P.code_live b true
  stop := P.observe

theorem simulate {t b z w} (e : P.Runs N P.init (P.initial w) t b z) :
    ∃ k, k ≤ (2*N+3)*t ∧ P.compile.Trace w N k b ∧
      (P.compile.run w k).head = 0 ∧
      ∀ i r, ((P.compile.run w k).tape i).2 r = (z r)[i]? := by
  obtain ⟨k,q',d,g,u⟩ := e.simulate true
  have a : P.compile.start w = ready P.init (P.initial w) := initial_tape P true w
  have j : P.compile.run w k = ready q' z := by rw [Device.run,a]; exact g.eq
  refine ⟨k,d,⟨?_,?_,?_⟩,?_,?_⟩
  · rw [a]; exact g.safe
  · intro i h; rw [Device.run,a]; exact g.pending _ h
  · rw [j]; exact u
  · rw [j]; rfl
  · rw [j]; exact fun _ _ => rfl

theorem simulation {L T S} (e : P.Answers L T S) :
    P.compile.Decides L (fun w => (2*S w+3)*T w) S := by
  intro w
  obtain ⟨t,b,⟨z,g⟩,q,h⟩ := e w
  obtain ⟨k,u,v,_⟩ := P.simulate g
  exact ⟨k,b,v,Nat.le_trans u (Nat.mul_le_mul_left _ q),h⟩

theorem transducer {f T S} (e : P.Outputs f T S) (w : Word) :
    ∃ k b, P.compile.Trace w (S w) k b ∧ k ≤ (2*S w+3)*T w ∧
      (P.compile.run w k).head = 0 ∧
      ∀ i, ((P.compile.run w k).tape i).2 P.input = (f w)[i]? := by
  obtain ⟨t,b,z,g,q,h⟩ := e w
  obtain ⟨k,u,v,x,y⟩ := P.simulate g
  exact ⟨k,b,v,Nat.le_trans u (Nat.mul_le_mul_left _ q),x,fun i => by rw [y,h]⟩
end IK.Resource.Stack.Program
