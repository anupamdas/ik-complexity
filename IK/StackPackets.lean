import IK.StackArithmetic
/-!
Self-delimiting binary packets for square compilers. Width and rank
are unary fields followed by the unchanged source input. The verified
one-tape transducer produces all three fields together.
-/
namespace IK.Resource.Stack.Code
open Profiles Machine

def frame (n : Nat) (w : Word) := ones n ++ false::w
def split : Word → Option (Nat × Word)
 | [] => none
 | false::w => some (0,w)
 | true::w => (split w).map fun z => (z.1+1,z.2)

@[simp] theorem parse_field (n w) : split (frame n w) = some (n,w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show frame (n+1) w = true::frame n w by simp [frame,ones,List.replicate_succ]]
    rw [split,ih]; rfl

def packet (m d : Nat) (w : Word) := frame m (frame d w)
def unpack (w : Word) : Option (Nat × Nat × Word) := do
  let (m,x) ← split w
  let (d,y) ← split x
  return (m,d,y)

@[simp] theorem parse_packet (m d w) : unpack (packet m d w) = some (m,d,w) := by
  simp [unpack,packet]

theorem packet_size (m d w) : (packet m d w).length = m+d+w.length+2 := by
  simp only [packet,frame,List.length_append,length_ones,List.length_cons]; omega

variable {i : Nat} {f g : Nat → Nat}
theorem frames (a : Unary i f) {h : Word → Word} (b : Realizes i h) :
    Realizes i (fun w => frame (f w.length) (h w)) :=
  Realizes.append a ((Realizes.const [false]).append b)
theorem packets (a : Unary i f) (b : Unary i g) :
    Realizes i (fun w => packet (f w.length) (g w.length) w) :=
  frames a (frames b Realizes.identity)

variable {Q σ : Type} (D : Device Q σ) (v : Bool)
def prepare (k : Nat) (d : Nat → Nat) (w : Word) :=
  packet (D.parameter v k w.length) (d w.length) w

theorem fixed_prepare (k d) : Poly (prepare D v k (fun _ => d)) :=
  packets (Unary.padded D v k) (Unary.const 0 d)
theorem height_prepare (k j) : Realizes j (prepare D v k (Schema.height j)) :=
  packets ((Unary.padded D v k).lift (Nat.zero_le _)) (Unary.tower_word j)
theorem uniform_prepare (k e j) :
    Realizes j (prepare D v k (fun n => tower (TM.power e n) j)) := by
  have t := (Unary.width e).tower_height j
  rw [Nat.zero_add] at t
  exact packets ((Unary.padded D v k).lift (Nat.zero_le _)) t

theorem padded_machine (k d) : TapeCost 0 (prepare D v k (fun _ => d)) :=
  (fixed_prepare D v k d).tape
theorem tower_machine (k j) : TapeCost j (prepare D v k (Schema.height j)) :=
  (height_prepare D v k j).tape
end IK.Resource.Stack.Code
