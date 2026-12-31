import IK.StackCompile
namespace IK.Resource.Stack.Code
/-!
Correctness of the lowering to finite control. Each charged source
step is matched by exactly one stack instruction. The derived maximum
height is initial height plus elapsed instructions.
-/
variable {Q R : Type} [DecidableEq R]
inductive Walk (P : Program Q R) : Q → Store R → Nat → Q → Store R → Prop
 | refl (q s) : Walk P q s 0 q s
 | step {q s p c t r y} (a : P.stop q = none) (g : P.next q (Stack.read s 0) = (p,c))
    (h : Walk P p (edit s c) t r y) : Walk P q s (t+1) r y

namespace Walk
variable {P : Program Q R} {q p r : Q} {s z y : Store R} {t u : Nat}
theorem add (h : Walk P q s t p z) (k : Walk P p z u r y) :
    Walk P q s (t+u) r y := by
  induction h with
  | refl => rw [Nat.zero_add]; exact k
  | step a g _ ih =>
    rw [Nat.succ_add]; exact .step a g (ih k)

theorem one {c} (a : P.stop q = none) (g : P.next q (Stack.read s 0) = (p,c))
    (e : edit s c = y) : Walk P q s 1 p y := by
  subst y; exact .step a g (.refl ..)

theorem finish (h : Walk P q s t p z) {n N} (fits : short s n)
    (b : n + t ≤ N) (e : P.stop p = some true) : P.Runs N q s t true z := by
  induction h generalizing n with
  | refl => exact .done (fun r => Nat.le_trans (fits r) (by omega)) e
  | step a g _ ih =>
    exact .step (fun r => Nat.le_trans (fits r) (by omega)) a g
      (ih (Program.move_bound fits _) (by omega) e)
end Walk

open Op
variable {a p : Op} {l : List Op} {s y : Mem} {t : Nat}
theorem active (h : Inside p a l) : p.machine.stop (p.entry (a::l)) = none := by
  simp only [machine,h.counter]; rfl

theorem simulate (g : Run a s t y) (h : Inside p a l) :
    Walk p.machine (p.entry (a::l)) (p.store s) t (p.entry l) (p.store y) := by
  induction g generalizing l with
  | skip s =>
    apply Walk.one (c:=(none,none)) (active h) _ (p.idle _)
    change p.next _ _ = _
    rw [Op.next,h.counter]
  | push s r b =>
    have u : r ∈ 0::p.names := h.slots List.mem_cons_self
    apply Walk.one (c:=(p.slot r,some b)) (active h) _ (add_bit u s b)
    change p.next _ _ = _
    rw [Op.next,h.counter]
  | @seq a b s x y t u _ _ f j =>
    have e : Walk p.machine (p.entry (.seq a b::l)) (p.store s) 1
        (p.entry (a::b::l)) (p.store s) := by
      apply Walk.one (c:=(none,none)) (active h) _ (p.idle _)
      change p.next _ _ = _
      rw [Op.next,h.counter]
    exact (e.add (f h.split.1)).add (j h.split.2)
  | @empty s r a b u =>
    have v := h.loop.1
    apply Walk.one (c:=(p.slot r,none)) (active h)
    · change p.next _ _ = _
      rw [Op.next,h.counter]
      simp only [Stack.read,at_slot v,u,List.getElem?_nil]
    · rw [pop v,u,List.tail_nil]
      have x := same s r
      rw [u] at x; rw [x]
  | @more s r a b c w x y t u e _ _ f j =>
    have v := h.loop.1
    have d : Walk p.machine (p.entry (.loop r a b::l)) (p.store s) 1
        (p.entry (branch a b c::.loop r a b::l)) (p.store (set s r w)) := by
      apply Walk.one (c:=(p.slot r,none)) (active h)
      · change p.next _ _ = _
        rw [Op.next,h.counter]
        simp only [Stack.read,at_slot v,e,List.getElem?_cons_zero]
      · rw [pop v,e]; rfl
    exact (d.add (f (h.loop.2 c))).add (j h)

def init (w : Word) : Mem := fun r => if r = 0 then w else []
theorem init_eq (p : Op) (w) : p.store (init w) = p.machine.initial w := by
  funext i
  cases i with
  | none => simp [Program.initial,machine,slot,store]
  | some i => simp [Program.initial,machine,slot,store,init,Subtype.ext_iff]

theorem complete {w : Word} {N} (h : Run p (init w) t y) (e : w.length+t ≤ N) :
    p.machine.Runs N p.machine.init (p.machine.initial w) t true (p.store y) := by
  have g : Inside p p [] := ⟨fun _ a => List.mem_cons_of_mem _ a,fun _ a => List.mem_cons_of_mem _ a⟩
  have v := simulate h g
  rw [init_eq] at v
  refine v.finish (n:=w.length) ?_ e ?_
  · intro r; unfold Program.initial; split <;> simp
  · simp [machine,entry]

theorem compile {f : Word → Word} {T : Nat → Nat} {i} (b : Bound i T)
    (h : ∀ w, ∃ s, Cost p (init w) (T w.length) s ∧ s 0 = f w) : StackCost i f := by
  refine ⟨_,_,inferInstance,p.machine,T,_,b,(Bound.base i).add b,fun w => ?_⟩
  obtain ⟨s,⟨t,g,u⟩,e⟩ := h w
  refine ⟨_,_,_,complete g (Nat.add_le_add_left u _),u,?_⟩
  exact (at_slot (p:=p) (r:=0) List.mem_cons_self s).trans e
end IK.Resource.Stack.Code
