import IK.DictCompare
import IK.ScanSlices
/-! Compiling bounded first-order tests on unary indices and binary words.
The predicate is a specification. The executable witness is a closed
program on finitely many stacks. -/
namespace IK.Resource.Stack.Code
open Classical
noncomputable def flag (p : Prop) : Word := if p then [true] else []
@[simp] theorem flag_nil (p) : flag p = [] ↔ ¬p := by simp [flag]
@[simp] theorem flag_length (p) : (flag p).length ≤ 1 := by unfold flag; split <;> simp
theorem flag_congr {p q} (h : p ↔ q) : flag p = flag q := congrArg flag (propext h)

def PN (f : Word → Nat) := Poly (fun w => ones (f w))
def PD (P : Word → Prop) := Poly (fun w => flag (P w))
variable {f g : Word → Nat} {s t : Word → Word} {P Q : Word → Prop}
theorem PD.congr (a : PD P) (h : ∀ w, P w ↔ Q w) : PD Q :=
  Realizes.congr a fun w => flag_congr (h w)
theorem PD.const (p : Prop) : PD (fun _ => p) := Realizes.const _
theorem PD.branch (a : PD P) (b : Poly s) (c : Poly t) :
    Poly (fun w => if P w then s w else t w) :=
  (Realizes.ifNil a c b).congr (by intro w; simp)
theorem PD.not (a : PD P) : PD (fun w => ¬ P w) := by
  apply (a.branch (Realizes.const []) (Realizes.const [true])).congr
  intro w; simp [flag]
theorem PD.and (a : PD P) (b : PD Q) : PD (fun w => P w ∧ Q w) := by
  apply (a.branch b (Realizes.const [])).congr
  intro w; by_cases e : P w <;> simp [e,flag]
theorem PD.or (a : PD P) (b : PD Q) : PD (fun w => P w ∨ Q w) := by
  apply (a.branch (Realizes.const [true]) b).congr
  intro w; by_cases e : P w <;> simp [e,flag]
theorem PD.imp (a : PD P) (b : PD Q) : PD (fun w => P w → Q w) :=
  (a.not.or b).congr fun _ => or_iff_not_imp_left.trans (by simp)
theorem PD.iff (a : PD P) (b : PD Q) : PD (fun w => P w ↔ Q w) :=
  ((a.imp b).and (b.imp a)).congr (fun _ => iff_iff_implies_and_implies.symm)
theorem PD.eq (a : Poly s) (b : Poly t) : PD (fun w => s w = t w) :=
  (Dict.ifEq a b (Realizes.const [true]) (Realizes.const [])).congr
    (by intro w; simp [flag])

theorem PD.bit (a : Poly s) (b : PN f) (z : Bool) :
    PD (fun w => (s w)[f w]? = some z) := by
  apply (PD.eq (a.atIndex b) (Realizes.const [z])).congr
  intro w
  rw [length_ones,← List.head?_drop]
  cases (s w).drop (f w) <;> simp
theorem PN.length (a : Poly s) : PN (fun w => (s w).length) :=
  (a.map (fun _ => true)).congr (by intro w; rw [List.map_const']; rfl)
theorem PN.const (n) : PN (fun _ => n) := Realizes.const _
theorem PN.add (a : PN f) (b : PN g) : PN (fun w => f w + g w) :=
  (Realizes.append a b).congr (fun _ => ones_add ..)
theorem PN.mul (a : PN f) (b : PN g) : PN (fun w => f w * g w) :=
  (Realizes.repeat a b).congr (by intro w; rw [length_ones,ones_mul])
theorem PN.sub (a : PN f) (b : PN g) : PN (fun w => f w - g w) :=
  (Realizes.drop a b).congr (by intro w; simp [ones])
theorem PN.eq (a : PN f) (b : PN g) : PD (fun w => f w = g w) := by
  apply (PD.eq a b).congr
  intro w; exact ⟨fun h => by simpa using congrArg List.length h,fun h => congrArg ones h⟩
theorem PN.le (a : PN f) (b : PN g) : PD (fun w => f w ≤ g w) :=
  ((a.sub b).eq (.const 0)).congr fun _ => Nat.sub_eq_zero_iff_le
theorem PN.lt (a : PN f) (b : PN g) : PD (fun w => f w < g w) :=
  (b.le a).not.congr fun _ => Nat.not_le
theorem PN.drop (a : Poly s) (b : PN f) : Poly (fun w => (s w).drop (f w)) :=
  (a.drop b).congr (by intro w; rw [length_ones])
theorem PN.take (a : Poly s) (b : PN f) : Poly (fun w => (s w).take (f w)) :=
  (a.take b).congr (by intro w; rw [length_ones])
end IK.Resource.Stack.Code
