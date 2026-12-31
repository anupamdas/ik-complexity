import IK.StackDecode
/-!
Self-delimiting pairs and projections, including variable-length
prefix and suffix extraction. Prefix extraction remains correct when
the requested length exceeds the available data.
-/
namespace IK.Resource.Stack.Code
open Profiles Machine

def pair (x y : Word) := frame x.length (x++y)
def left (s : Word) := (rest s).take (field s).length
def right (s : Word) := (rest s).drop (field s).length

@[simp] theorem pair_length (x y) : (pair x y).length = 2*x.length + y.length + 1 := by
  simp only [pair,frame,List.length_append,length_ones,List.length_cons]; omega
@[simp] theorem left_pair (x y) : left (pair x y) = x := by simp [left,pair]
@[simp] theorem right_pair (x y) : right (pair x y) = y := by simp [right,pair]

theorem cut_tail (w : Word) (n) : iter List.tail w n = w.drop n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [iter,ih,List.drop_tail]

namespace Realizes
variable {d : Nat} {f g : Word → Word}
theorem drop (a : Realizes d f) (b : Realizes d g) :
    Realizes d (fun w => (f w).drop (g w).length) := by
  obtain ⟨T,e,x⟩ := a
  apply (iterate ⟨T,e,x⟩ b (step:=List.tail) identity.tail e ?_).congr
  · intro w; exact cut_tail _ _
  · intro w n j u _
    rw [cut_tail,List.length_drop]
    exact Nat.le_trans (Nat.sub_le _ _) (x.output u)

theorem take (a : Realizes d f) (b : Realizes d g) :
    Realizes d (fun w => (f w).take (g w).length) := by
  apply (((a.compose reverse).drop (a.drop b)).compose reverse).congr
  intro w
  rw [List.length_drop,← List.reverse_take,List.reverse_reverse]

theorem atIndex (a : Realizes d f) (b : Realizes d g) :
    Realizes d (fun w => ((f w).drop (g w).length).take 1) :=
  (a.drop b).take (const [true])

theorem pairOf (a : Realizes d f) (b : Realizes d g) :
    Realizes d (fun w => pair (f w) (g w)) := by
  have t := (a.map (fun _ => true)).append ((a.append b).cons false)
  exact t.congr (by intro w; rw [List.map_const']; rfl)

theorem fst (a : Realizes d f) : Realizes d (fun w => left (f w)) :=
  (a.compose rest_poly).take (a.compose field_poly)

theorem snd (a : Realizes d f) : Realizes d (fun w => right (f w)) :=
  (a.compose rest_poly).drop (a.compose field_poly)
end Realizes

/-- A binary operation has one program on the encoded pair. -/
def BinaryPoly (p : Word → Word → Word) := Poly (fun s => p (left s) (right s))

theorem BinaryPoly.apply {p} {f g} {d} (h : BinaryPoly p) (a : Realizes d f) (b : Realizes d g) :
    Realizes d (fun w => p (f w) (g w)) :=
  ((a.pairOf b).compose h).congr (by intro w; simp)
end IK.Resource.Stack.Code
