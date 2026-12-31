import IK.ScanCompile
/-!
Convert a predicate-valued word program to a two-outcome, single-tape
decider. One final stack instruction inspects the designated output
stack. A nonempty output means acceptance.
-/
namespace IK.Resource.Stack.Program
variable {Q R : Type} (P : Program Q R)
def test : Program (Q ⊕ Bool) R where
  states := (.inr false)::(.inr true)::P.states.map Sum.inl
  allQ := by
    rintro (q|(_|_))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (P.allQ q)))
    all_goals simp
  regs := P.regs
  allR := P.allR
  init := .inl P.init
  input := P.input
  stop := fun z => match z with | .inl _ => none | .inr b => some b
  next := fun z col =>
    match z with
    | .inr b => (.inr b,P.input,none)
    | .inl q =>
      match P.stop q with
      | none => (.inl (P.next q col).1,(P.next q col).2)
      | some _ => (.inr (col P.input).isSome,P.input,none)

variable [DecidableEq R]
theorem result {N q s t b z} (e : P.Runs N q s t b z) :
    P.test.Runs N (.inl q) s (t+1) (!(z P.input).isEmpty) (edit z (P.input,none)) := by
  induction e with
  | @done q s b u h =>
    refine .step (c:=(P.input,none)) (q':=.inr (!(s P.input).isEmpty)) u rfl ?_
      (.done ?_ rfl)
    · simp only [test,h,read]; cases s P.input <;> rfl
    · intro r; have := u r
      simp only [edit]; split <;> (try simp only [List.length_tail]) <;> omega
  | step u h g _ ih =>
    refine .step u rfl ?_ ih
    simp only [test,h,g]

theorem test_run {T S f} (h : P.Outputs f T S) :
    P.test.Answers (fun w => f w ≠ []) (fun w => T w + 1) S := by
  intro w
  obtain ⟨t,b,z,u,c,l⟩ := h w
  exact ⟨_,_,⟨_,P.result u⟩,Nat.succ_le_succ c,by simp [l]⟩
end IK.Resource.Stack.Program

namespace IK.Resource.Stack.Code
open Profiles Machine
variable {f : Word → Word} {d : Nat}

theorem InPlace.decider {T} (e : InPlace f T) (h : Bound d T) :
    ∃ B, Bound d B ∧ DTime (fun w => f w ≠ []) B := by
  obtain ⟨c,p⟩ := e 0 1 (by decide)
  have out : c.machine.Outputs f (fun w => T w.length) (fun w => w.length + T w.length) := by
    intro w
    have g : Free (init w) 1 := by intro i v; simp [init,show i ≠ 0 by omega]
    obtain ⟨t,r,u⟩ := p _ _ g (show (init w 0).length ≤ w.length by simp [init])
    exact ⟨_,_,_,complete r (Nat.add_le_add_left u _),u,
      by rw [show c.machine.input = c.slot 0 from rfl,Op.at_slot List.mem_cons_self,here]; simp [init]⟩
  have t := c.machine.test.simulation (c.machine.test_run out)
  letI : DecidableEq (Letter c.Reg) := c.machine.test.decideLetter
  have b := (((Bound.const d 2).mul ((Bound.base d).add h)).add (Bound.const d 3)).mul
    (h.add (Bound.const d 1))
  refine ⟨_,b,_,_,inferInstance,inferInstance,c.machine.test.compile,fun w => ?_⟩
  obtain ⟨k,v,e,x,y⟩ := t w
  exact ⟨_,k,v,e,x,y⟩

theorem Realizes.decider (e : Realizes d f) :
    ∃ B, Bound d B ∧ DTime (fun w => f w ≠ []) B := by
  obtain ⟨_,h,p⟩ := e
  exact p.inPlace.decider (inPlace_bound h)

theorem Realizes.decides {L : Binary} (e : Realizes d f) (s : ∀ w, f w ≠ [] ↔ L w) :
    ∃ B, Bound d B ∧ DTime L B := by
  have g : (fun w => f w ≠ []) = L := funext (fun w => propext (s w))
  rw [← g]; exact e.decider
end IK.Resource.Stack.Code
