import IK.ScanDecide
/-!
Height accounting for compiled stack programs. A certificate describes
a segment at any valid continuation label, including continuations inside
a loop. All instructions in the segment fit the same absolute bound.
The composition rule uses a maximum, independently of elapsed time.
-/
namespace IK.Resource.Stack.Code
open Op
variable {s y z : Mem} {N B M i m j : Nat} {a b : Op}

theorem taller (h : short s B) (e : B ≤ N) : short s N :=
  fun i => Nat.le_trans (h i) e

theorem written (h : short s B) (e : B ≤ N) {w : Word} (r : w.length ≤ N) :
    short (set s i w) N := by
  intro l
  by_cases u : l = i
  · rw [u,here]; exact r
  · rw [away u]; exact Nat.le_trans (h l) e

theorem Walk.plug {Q R : Type} [DecidableEq R] {P : Program Q R}
    {q p : Q} {x y z : Store R} {t u : Nat}
    (h : Walk P q x t p y) (fits : short x B)
    (b : B + t ≤ N) (e : P.Runs N p y u true z) :
    P.Runs N q x (u+t) true z := by
  induction h generalizing B with
  | refl => exact e
  | step a g _ ih =>
    exact .step (fun r => Nat.le_trans (fits r) (by omega)) a g
      (ih (Program.move_bound fits _) (by omega) e)

/-- A space-bounded segment can precede any terminating continuation
whose entry point is the instruction immediately after this segment. -/
structure Segment (a : Op) (s : Mem) (N : Nat) (y : Mem) : Prop where
  start : short s N
  finish : short y N
  run : ∀ {p l}, Inside p a l → ∀ {M t z}, N ≤ M →
    p.machine.Runs M (p.entry l) (p.store y) t true z →
    ∃ k, p.machine.Runs M (p.entry (a::l)) (p.store s) k true z

theorem Cost.segment {t} (h : Cost a s t y) (u : short s B) (e : B+t ≤ N) :
    Segment a s N y := by
  refine ⟨taller u (by omega),fun i => Nat.le_trans (h.grow i)
    (Nat.le_trans (Nat.add_le_add_right (u i) _) e),?_⟩
  intro p l inside M t' z r k
  obtain ⟨t,g,v⟩ := h
  refine ⟨_,(simulate g inside).plug (B:=B) ?_ (by omega) k⟩
  rintro (_|i)
  · exact Nat.zero_le _
  · exact u i.val

namespace Segment
theorem up (h : Segment a s B y) (u : B ≤ N) : Segment a s N y :=
  ⟨taller h.start u,taller h.finish u,by intro p l g M t z e; exact h.run g (Nat.le_trans u e)⟩

theorem seq (h : Segment a s N y) (v : Segment b y N z) :
    Segment (.seq a b) s N z := by
  refine ⟨h.start,v.finish,?_⟩
  intro p l g M t w r k
  obtain ⟨_,u⟩ := v.run g.split.2 r k
  obtain ⟨j,d⟩ := h.run g.split.1 r u
  refine ⟨j+1,.step (q':=p.entry (a::b::l)) (c:=(none,none)) ?_ (active g) ?_ ?_⟩
  · rintro (_|i)
    · exact Nat.zero_le _
    · exact Nat.le_trans (h.start i.val) r
  · change p.next _ _ = _
    rw [Op.next,g.counter]
  · rwa [p.idle]

theorem empty (u : short s N) (e : s i = []) : Segment (.loop i a b) s N s := by
  refine ⟨u,u,?_⟩
  intro p l g M t w r k
  refine ⟨t+1,.step (q':=p.entry l) (c:=(p.slot i,none)) ?_ (active g) ?_ ?_⟩
  · rintro (_|i)
    · exact Nat.zero_le _
    · exact Nat.le_trans (u i.val) r
  · change p.next _ _ = _
    rw [Op.next,g.counter]
    simp only [Stack.read,at_slot g.loop.1,e,List.getElem?_nil]
  · rwa [pop g.loop.1,e,List.tail_nil,restore s e]

theorem more {c : Bool} {w : Word} (v : short s N) (e : s i = c::w)
    (h : Segment (branch a b c) (set s i w) N y)
    (q : Segment (.loop i a b) y N z) : Segment (.loop i a b) s N z := by
  refine ⟨v,q.finish,?_⟩
  intro p l g M t x r k
  obtain ⟨_,u⟩ := q.run g r k
  obtain ⟨j,d⟩ := h.run (g.loop.2 c) r u
  refine ⟨j+1,.step (q':=p.entry (branch a b c::.loop i a b::l))
    (c:=(p.slot i,none)) ?_ (active g) ?_ ?_⟩
  · rintro (_|i)
    · exact Nat.zero_le _
    · exact Nat.le_trans (v i.val) r
  · change p.next _ _ = _
    rw [Op.next,g.counter]
    simp only [Stack.read,at_slot g.loop.1,e,List.getElem?_cons_zero]
  · rwa [pop g.loop.1,e,List.tail_cons]

theorem complete {w : Word} (h : Segment a (init w) N y) :
    ∃ t, a.machine.Runs N a.machine.init (a.machine.initial w) t true (a.store y) := by
  have g : Inside a a [] := ⟨fun _ u => List.mem_cons_of_mem _ u,fun _ u => List.mem_cons_of_mem _ u⟩
  rw [← init_eq]
  refine h.run g (Nat.le_refl _) (.done ?_ ?_)
  · rintro (_|i)
    · exact Nat.zero_le _
    · exact h.finish i.val
  · simp [machine,entry]
end Segment
end IK.Resource.Stack.Code
