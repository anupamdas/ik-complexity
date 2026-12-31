import IK.SelectModel
/-! Boolean guards on two m-bit addresses. The pair is encoded as
the low and high halves of a 2m-bit selector. Bit zero is the LSB. -/
namespace IK.Tile
open F Select
variable {α : Type} {m i j w : Nat}

def size (m : Nat) := 2^m
theorem pos (m) : 0 < size m := Nat.two_pow_pos _
def pack (m i j : Nat) := size m * j + i
def lo (m w : Nat) := w % size m
def hi (m w : Nat) := w / size m

theorem packed (a : i < size m) (b : j < size m) : pack m i j < 2^(m+m) := by
  rw [Nat.pow_add]
  have h := Nat.mul_le_mul_left (size m) b
  rw [Nat.mul_succ] at h
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left a _) h

theorem unpack (m w : Nat) : pack m (lo m w) (hi m w) = w := by
  unfold pack lo hi; rw [Nat.add_comm,Nat.mod_add_div]
theorem lo_pack (a : i < size m) (j) : lo m (pack m i j) = i := by
  simp [lo,pack,Nat.add_mod,Nat.mod_eq_of_lt a]
theorem hi_pack (a : i < size m) (j) : hi m (pack m i j) = j := by
  rw [hi,pack,Nat.add_comm,Nat.add_mul_div_left _ _ (pos m),Nat.div_eq_of_lt a,Nat.zero_add]
theorem halves (h : w < 2^(m+m)) : lo m w < size m ∧ hi m w < size m := by
  rw [Nat.pow_add] at h
  exact ⟨Nat.mod_lt _ (pos m),(Nat.div_lt_iff_lt_mul (pos m)).mpr h⟩

def addr (s : Bool) (x y : Nat) := if s then y else x

def literal (m : Nat) (s : Bool) (i : Nat) (v : Bool) : F (Sym α (m+m)) :=
  if h : i < m then
    atom (.bit (if s then ⟨m+i,by omega⟩ else ⟨i,by omega⟩) v)
  else if v then bot else top

theorem bit_read (M : Model α) (x : M.W) (a : i < size m) (b : j < size m)
    (s : Bool) (k) (v) :
    (atWord M (pack m i j) (m+m)).sat (literal m s k v) x ↔
      (addr s i j).testBit k = v := by
  unfold literal
  split
  · next h =>
    cases s
    · change (2^m*j+i).testBit k = v ↔ i.testBit k = v
      rw [Nat.testBit_two_pow_mul_add j a,if_pos h]
    · change (2^m*j+i).testBit (m+k) = v ↔ j.testBit k = v
      rw [Nat.testBit_two_pow_mul_add j a,if_neg (by omega),Nat.add_sub_cancel_left]
  · next h =>
    have u := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_gt h)
    have z : addr s i j < 2^k := Nat.lt_of_lt_of_le (by cases s; exact a; exact b) u
    rw [Nat.testBit_lt_two_pow z]
    cases v
    · exact iff_of_true (Model.always _) rfl
    · exact iff_of_false id (by decide)

inductive Cond where
 | yes
 | no
 | bit (s : Bool) (i : Nat) (v : Bool)
 | both (a b : Cond)
 | either (a b : Cond)
deriving Repr, DecidableEq

namespace Cond
def holds (i j : Nat) : Cond → Prop
 | yes => True
 | no => False
 | bit s k v => (addr s i j).testBit k = v
 | both a b => holds i j a ∧ holds i j b
 | either a b => holds i j a ∨ holds i j b

def emitC (m : Nat) : Cond → F (Sym α (m+m))
 | yes => top
 | no => bot
 | bit s i v => literal m s i v
 | both a b => conj (emitC m a) (emitC m b)
 | either a b => disj (emitC m a) (emitC m b)

theorem read (M : Model α) (x : M.W) (a : i < size m) (b : j < size m) (c : Cond) :
    (atWord M (pack m i j) (m+m)).sat (emitC m c) x ↔ holds i j c := by
  induction c with
  | yes => exact iff_of_true (Model.always _) trivial
  | no => exact Iff.rfl
  | bit s k v => exact bit_read M x a b s k v
  | both _ _ g h => exact and_congr g h
  | either _ _ g h => exact or_congr g h

def all (f : Nat → Cond) : Nat → Cond
 | 0 => yes
 | k+1 => both (f k) (all f k)

theorem holds_all (f : Nat → Cond) (n) : holds i j (all f n) ↔ ∀ k, k < n → holds i j (f k) := by
  induction n with
  | zero => simp [all,holds]
  | succ n ih =>
    rw [all,holds,ih]
    exact ⟨fun h k l => by by_cases e : k = n; subst k; exact h.1; exact h.2 k (by omega),
      fun h => ⟨h n (by omega),fun k l => h k (by omega)⟩⟩

def pair (k) (x y : Bool) := both (bit false k x) (bit true k y)
def change (k) := either (pair k true false) (pair k false true)
def equal (k) := either (pair k false false) (pair k true true)
def stop (k) := either (bit false k false) (bit true k true)
def next (k) := either (both (pair k true false) (change (k+1))) (both (stop k) (equal (k+1)))
def inc (m : Nat) := both (change 0) (both (all next (m-1)) (stop (m-1)))
def constBits (s v : Bool) (m : Nat) := all (fun k => bit s k v) m

theorem change_iff (k) :
    holds i j (change k) ↔ Binary.lead (Binary.pairAt i j k) := by
  simp [change,pair,holds,addr,Binary.lead,Binary.pairAt]
theorem stop_iff (k) :
    holds i j (stop k) ↔ Binary.ends (Binary.pairAt i j k) := by
  simp [stop,holds,addr,Binary.ends,Binary.pairAt]
  cases i.testBit k <;> cases j.testBit k <;> simp
theorem equal_iff (k) : holds i j (equal k) ↔ i.testBit k = j.testBit k := by
  simp [equal,pair,holds,addr]
  cases i.testBit k <;> cases j.testBit k <;> simp
theorem next_iff (k) :
    holds i j (next k) ↔ Binary.ok (Binary.pairAt i j k) (Binary.pairAt i j (k+1)) := by
  have t : holds i j (pair k true false) ↔ Binary.pairAt i j k = (true,false) := by
    simp [pair,holds,addr,Binary.pairAt]
  rw [next,holds,holds,holds,t,change_iff,stop_iff,equal_iff]
  unfold Binary.ok Binary.ends
  split <;> simp_all [Binary.pairAt]
theorem inc_iff (hm : 0 < m) (a : i < size m) (b : j < size m) :
    holds i j (inc m) ↔ j = i+1 := by
  rw [inc,holds,holds,change_iff,holds_all,stop_iff,← Binary.increment hm a b]
  unfold Binary.accepted Binary.adjacent
  exact and_congr Iff.rfl (and_congr (forall_congr' fun k => imp_congr (by omega) (next_iff k)) Iff.rfl)
theorem const_iff (s v : Bool) (a : i < size m) (b : j < size m) :
    holds i j (constBits s v m) ↔ addr s i j = (if v then size m-1 else 0) := by
  have h : addr s i j < 2^m := by cases s; exact a; exact b
  have g : (if v then size m-1 else 0) < 2^m := by
    change _ < size m; have := pos m; split <;> omega
  have e (k) (l : k < m) : (if v then size m-1 else 0).testBit k = v := by
    cases v <;> simp [size,Nat.testBit_two_pow_sub_one,l]
  rw [constBits,holds_all]
  exact ⟨fun f => Binary.bit_eq h g (fun k l => (show (addr s i j).testBit k = v from f k l).trans (e k l).symm),
    fun t k l => by rw [holds,t,e k l]⟩
end Cond
end IK.Tile
