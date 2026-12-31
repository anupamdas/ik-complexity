import IK.BinaryTransfer
import IK.StackPair
import IK.PrintDigits
/-! An actual one-tape program for the uniform unrolling step when
the two matrices are supplied in binary under a common dictionary.
It takes the depth in unary and works for both propagations. -/
namespace IK.RoundTape
open Resource Resource.Stack Resource.Stack.Code F Round IPC Established
variable {α : Type} [DecidableEq α]

def headWord (s : Word) : Word := [false,true,false] ++ s ++ [true,false,true]
def emit (s : Word) : Word :=
  [true,false,false] ++ copies (headWord (left (right s))) (left s).length ++
    Input.bits F.top ++ right (right s)

theorem code : Poly emit := by
  have p : Poly (fun s => headWord (left (right s))) :=
    ((Realizes.const [false,true,false]).append Realizes.identity.snd.fst).append (.const _)
  exact (((Realizes.const [true,false,false]).append
    (p.repeat Realizes.identity.fst)).append (.const _)).append Realizes.identity.snd.snd

theorem program : TapeCost 0 emit := code.tape

theorem repeat_head (w : Word) (n) : copies w (n+1) = w ++ copies w n := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies,ih,List.append_assoc,← ih]; rfl

theorem theta_bits (a : F Nat) (r) :
    Input.bits (theta a r) = copies (headWord (Input.bits a)) r ++ Input.bits F.top := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [theta,Input.bits,Input.bits,ih,repeat_head]
    simp [headWord]

def dictionary (a b : F α) := Writer.names a ++ Writer.names b
def idOf (a b : F α) (x : α) := Writer.find x (dictionary a b)
def fields (a b : F α) (r : Nat) :=
  pair (ones r) (pair (Input.bits (a.rename (idOf a b))) (Input.bits (b.rename (idOf a b))))

theorem output (a b : F α) (r) :
    emit (fields a b r) = Input.bits ((impl (theta a r) b).rename (idOf a b)) := by
  simp [emit,fields,rename,Exact.rename_theta,Input.bits,theta_bits]

theorem reversible (a b : F α) (r) :
    Valid .k ((impl (theta a r) b).rename (idOf a b)) ↔ Valid .k (impl (theta a r) b) := by
  have n : Writer.names (theta a r) ⊆ dictionary a b := by
    induction r with
    | zero => simp [theta,top,Writer.names]
    | succ r ih =>
      intro x m
      rcases List.mem_append.mp (show x ∈ Writer.names a ++ Writer.names (theta a r) from m) with u|u
      · exact List.mem_append.mpr (.inl u)
      · exact ih u
  have sub : Writer.names (impl (theta a r) b) ⊆ dictionary a b := by
    intro x h
    rcases List.mem_append.mp h with u|u
    · exact n u
    · exact List.mem_append.mpr (.inr u)
  constructor
  · intro h M _ x
    exact (Writer.recovered M (dictionary a b) _ sub x).mp (h _ trivial _)
  · intro h M _ x
    exact (rename_sat ..).mpr (h (view M _) trivial x)

def record (propagate : Bool) (S : List (F α)) (a : F α) (r) :=
  fields (delta propagate S) (sharp a) r

theorem instance_spec (p v : Bool) (S : List (F α)) (a : F α) (r) :
    Input.Fragment v r (emit (record p S a r)) ↔
      (Ent (stage p S r) (sharp a) ↔ v = true) := by
  rw [record,output,unrolling _ _ _ (md_sharp _) _]
  constructor
  · rintro ⟨b,h,_,t⟩
    obtain rfl := Input.unique.mp h
    exact (reversible ..).symm.trans t
  · intro t
    exact ⟨_,rfl,by rw [md_rename]; exact test_depth ..,(reversible ..).trans t⟩
end IK.RoundTape
