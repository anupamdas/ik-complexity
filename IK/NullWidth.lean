import IK.SpaceQuantify
import IK.ZeroSpace
import IK.EmitCases
/-!
Constructing the logarithmic selector width at depth zero. The initial
counter is binary. Its length determines the number of bits in a
position. Repeated doubling is polynomial here because of the certified
bound on the number of instances.
-/
namespace IK.Zero
open Resource Resource.Stack Resource.Stack.Code Machine Emit
variable {Q σ : Type} (M : TM Q σ)

theorem index_width {i : Nat} (p : 0 < i) : (Index.word i).length = i.log2+1 := by
  have u := (Index.fits i (i.log2+1)).mpr Nat.lt_log2_self
  have t := mt (Index.fits i i.log2).mp (Nat.not_lt.mpr (Nat.log2_self_le (Nat.ne_of_gt p)))
  omega

theorem narrow_code (k) : Unary 0 (narrow M k) := by
  have u : Poly (fun w => Index.word (TM.power k w.length)) :=
    (Realizes.compose (Unary.width k) Index.produce).congr (by intro w; rw [length_ones])
  have t : Unary 0 (bits k) := by
    apply Realizes.congr (PN.length u)
    intro w
    have p : 0 < TM.power k w.length := Nat.pow_pos (by omega : 0 < w.length + 2)
    dsimp only; rw [index_width p]; rfl
  exact t.add (Unary.const 0 _)

theorem small_power {f} (h : Unary 0 f) (p : Polynomial (fun n => 2^(f n))) :
    Unary 0 (fun n => 2^(f n)) := by
  obtain ⟨k,u⟩ := TM.power_majorant p
  have a := Realizes.iterate (Realizes.const (ones 1)) h (Realizes.duplicate 0)
    (((Bound.base 0).add (Bound.const 0 2)).power k) (by
      intro w n j l r
      rw [length_ones] at r
      rw [doubled,length_ones]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) r)
        (Nat.le_trans (u _) (Nat.pow_le_pow_left (Nat.add_le_add_right l 2) _)))
  exact a.congr (by intro w; rw [length_ones,doubled])

def entries (m : Nat) := 2^(m+m+(m+m))
theorem count_code (k) : Unary 0 (fun n => entries (narrow M k n)) := by
  have g := narrow_code M k
  apply small_power ((g.add g).add (g.add g))
  have p := (measure M k).2
  have a := p.mul p
  simpa only [Nat.pow_add] using a.mul a

theorem index_bit (w i : Nat) : (Index.word w)[i]? = some true ↔ w.testBit i = true := by
  induction i generalizing w with
  | zero =>
    rw [Index.word.eq_1 w]
    split
    · subst w; simp
    · simp [Nat.testBit_zero]
  | succ i ih =>
    rw [Index.word.eq_1 w]
    split
    · subst w; simp
    · rw [Nat.testBit_succ,List.getElem?_cons_succ,ih]

end IK.Zero
