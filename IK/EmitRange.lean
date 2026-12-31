import IK.EmitList
import IK.Quantify
namespace IK.Emit
open Resource Resource.Stack Resource.Stack.Code Dict Classical
variable {X α β : Type} {e : X → Word} {c : α → Word} {k : β → Word}
  {l r : X → List α} {n : X → Nat}

def more (b : Bool) (z : Word) : Word :=
  let v := pair (left z) []
  pair (true::left z) (if b then v ++ right z else right z ++ v)
def count (b : Bool) (i : Nat) := if b then (List.range i).reverse else List.range i

theorem more_cost (b) : Poly (more b) := by
  have t := Realizes.identity.fst.pairOf (Realizes.const (d:=0) [])
  cases b
  · exact (Realizes.identity.fst.cons true).pairOf (Realizes.identity.snd.append t)
  · exact (Realizes.identity.fst.cons true).pairOf (t.append Realizes.identity.snd)

theorem made (b i) : iter (more b) (pair [] []) i =
    pair (ones i) (pack ((count b i).map ones)) := by
  induction i with
  | zero => simp [iter,ones,count,pack]
  | succ i ih =>
    rw [iter_last,ih,more,left_pair,right_pair]
    cases b <;> simp [count,List.range_succ,pack_append,ones,List.replicate_succ,pack,pair,frame]

theorem more_size (b i) :
    (iter (more b) (pair [] []) i).length ≤ (i+2)^2 := by
  induction i with
  | zero => simp [iter,pair_length]
  | succ i ih =>
    rw [iter_last,made,more,left_pair,right_pair]
    rw [made,pair_length,length_ones,Nat.pow_two] at ih
    cases b <;> simp only [pair_length,List.length_cons,length_ones,ite_true,Bool.false_eq_true,
      ite_false,List.length_append,List.length_nil,Nat.pow_two,Nat.succ_mul,Nat.mul_succ] at ih ⊢ <;> omega

theorem range_cost (b) : Poly (fun w => pack ((count b w.length).map ones)) := by
  have t := Realizes.iterate (Realizes.const (pair [] [])) Realizes.identity (more_cost b)
    (((Bound.base 0).add (Bound.const 0 2)).power 2)
    (fun w n j a h => Nat.le_trans (more_size b j)
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_trans h a) 2) 2))
  exact t.snd.congr (by intro w; rw [made,right_pair]; rfl)
theorem N.range (a : N e n) : L e ones (fun x => List.range (n x)) :=
  (W.map a (range_cost false)).congr (by intro x; rw [length_ones]; rfl)
theorem N.reverse (a : N e n) : L e ones (fun x => (List.range (n x)).reverse) :=
  (W.map a (range_cost true)).congr (by intro x; rw [length_ones]; rfl)

theorem index : N (extend e ones) (fun z => z.2) := argument

end IK.Emit
