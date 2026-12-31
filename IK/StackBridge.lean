import IK.StackPackets
/-!
Assembly at the binary interface. A polynomial-time back end receiving
the two unary fields suffices even for variable tower height. For an
elementary-time back end, composing its fixed number of exponentials
adds that many levels to the cost.
-/
namespace IK.Resource
open Stack Stack.Code Profiles Machine
variable {i j : Nat}
theorem Bound.compose {f g : Nat → Nat} (a : Bound i f) (b : Bound j g) :
    Bound (i+j) (fun n => g (f n)) := by
  obtain ⟨p,h,u⟩ := b
  obtain ⟨q,z,e⟩ := a.apply_poly h
  refine ⟨q,z,fun n => Nat.le_trans (u _) ?_⟩
  rw [← Clock.shift]
  exact tower_mono (e _) j

theorem Stack.Code.Realizes.comp {f g : Word → Word} (a : Realizes i f) (b : Realizes j g) :
    Realizes (i+j) (fun w => g (f w)) := by
  obtain ⟨T,e,x⟩ := a; obtain ⟨U,h,y⟩ := b
  have t := e.lift (Nat.le_add_right i j)
  exact ⟨_,(((Bound.const _ 2).add t).add (e.compose h)).add
    (((Bound.const _ 2).mul t).add (Bound.const _ 1)),x.compose y⟩

namespace Schema
variable {Q σ : Type} [DecidableEq Q] [DecidableEq σ]
  (C : Schema) (D : Device Q σ) (v : Bool)

/-- Logical task on encoded input. The table is specified by a fixed
machine and a variable input, rather than supplied as a redundant
second list in the packet. -/
def square (s : Word) :=
  ∃ m d w, unpack s = some (m,d,w) ∧ ((D.board v w).wins (tower m d) ↔ v = false)

def render (flatOutput : Bool) (s : Word) : Word :=
  match unpack s with
  | none => []
  | some (m,d,w) =>
    let a := C.emit (D.board v w) m d
    if flatOutput then Writer.print (flat (guard 0 a)) else Writer.print a

theorem assembled (k d) (w : Word) :
    C.render D v false (prepare D v k d w) = C.direct D v k d w ∧
    C.render D v true (prepare D v k d w) = C.flatMap D v k d w := by
  simp [render,prepare,direct,flatMap,expr]

theorem square_map {L k d} (e : D.generates v L k d) (w : Word) :
    square D v (prepare D v k d w) ↔ L w := by
  simp only [square,prepare,parse_packet,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩
    rw [e] at h; cases v <;> simpa using h
  · intro h
    exact ⟨_,_,_,⟨rfl,rfl,rfl⟩,by rw [e]; simp [h]⟩

theorem to_square_fixed {L p d} (e : D.Space L (fun n => tower (p n) (d+1)))
    (h : Polynomial p) : ManyOne 0 L (square D v) := by
  obtain ⟨k,g⟩ := D.fixed v e h
  exact many_one (fixed_prepare D v k d).stack (square_map D v g)

theorem to_square_uniform {L p d} (e : D.Time L (fun n => tower 1 (tower (p n) d+1)))
    (h : Polynomial p) : ManyOne d L (square D v) := by
  obtain ⟨k,g⟩ := D.uniform v e h
  exact many_one (uniform_prepare D v 0 k d).stack (square_map D v g)

def Backend (i : Nat) (C : Schema) (v flatOutput : Bool) :=
  ∀ {Q σ : Type} [DecidableEq Q] [DecidableEq σ] (M : Device Q σ),
    Realizes i (C.render M v flatOutput)

theorem fixed_code (c : Backend 0 C v false) (d) : C.FixedCode v d := by
  intro Q σ q s M k
  exact (((fixed_prepare M v k d).compose (c M)).congr (fun w => (C.assembled M v k _ w).1)).stack

theorem uniform_code (c : Backend i C v false) : C.UniformCode v := by
  intro Q σ q s M k r
  exact ⟨r+i,(((uniform_prepare M v 0 k r).comp (c M)).congr
    (fun w => (C.assembled M v 0 _ w).1)).stack⟩

theorem transitive_code (c : Backend i C v true) : C.TransitiveCode v := by
  intro Q σ q s M k r
  exact ⟨r+i,(((uniform_prepare M v 0 k r).comp (c M)).congr
    (fun w => (C.assembled M v 0 _ w).2)).stack⟩

theorem clocked_code (b : Bool) (c : Backend i C v b) : Clocked b C v := by
  intro Q σ q s M k _
  have g := (height_prepare M v 0 k).comp (c M)
  cases b
  · exact ⟨k+i,(g.congr (fun w => (C.assembled M v 0 _ w).1)).stack⟩
  · exact ⟨k+i,(g.congr (fun w => (C.assembled M v 0 _ w).2)).stack⟩
end Schema
end IK.Resource
