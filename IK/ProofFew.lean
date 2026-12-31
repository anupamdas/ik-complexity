import IK.ProofSignal
/-! Theorem B.1, with explicit constants. The middle construction uses
six boxes. The last uses four boxes and one diamond. The hypotheses
on n can be relaxed to n > 0 throughout. -/
namespace IK.Few
open F IPC Types Round Lifting

def ExactDelay (n : Nat) (a : Form) :=
  a.md = 2 ∧ a.len ≤ 60900*n ∧ ∀ r, Succeeds true a.subs a r ↔ 2^n ≤ r

def StockIs (a : Form) (H : List Form) :=
  H.Nodup ∧ ∀ d, d ∈ H ↔ d ∈ a.subs ∧ Modal d

theorem no_disj_dia (n : Nat) (h : 0 < n) : ∃ a : Form, ExactDelay n a ∧ Clean a := by
  obtain ⟨a,d,b,c,r⟩ := Star.first n h
  exact ⟨a,⟨d,by omega,r⟩,c⟩

namespace Circuit

theorem exact_delay (m : Bool) (n : Nat) (h : 0 < n) : ExactDelay n (formula n (G m n)) := by
  have t := length m n
  exact ⟨depth n (guarded m n),by omega,exact_round (tests m n) (addresses m n) h⟩

theorem stock_is (m : Bool) (n : Nat) : StockIs (formula n (G m n)) (allHeads m n) :=
  ⟨distinct m n,all_heads m n⟩

end Circuit

theorem six_boxes (n : Nat) (h : 0 < n) :
    ∃ a b c d e f g : Form, ExactDelay n a ∧ StockIs a [box b,box c,box d,box e,box f,box g] :=
  ⟨_,_,_,_,_,_,_,Circuit.exact_delay false n h,Circuit.stock_is false n⟩

theorem four_one (n : Nat) (h : 0 < n) :
    ∃ a b c d e f : Form, ExactDelay n a ∧ StockIs a [box b,box c,box d,box e,dia f] :=
  ⟨_,_,_,_,_,_,Circuit.exact_delay true n h,Circuit.stock_is true n⟩

theorem few (n : Nat) (h : 4 ≤ n) :
    (∃ a : Form, ExactDelay n a ∧ Clean a) ∧
    (∃ a b c d e f g : Form, ExactDelay n a ∧ StockIs a [box b,box c,box d,box e,box f,box g]) ∧
    (∃ a b c d e f : Form, ExactDelay n a ∧ StockIs a [box b,box c,box d,box e,dia f]) :=
  ⟨no_disj_dia n (by omega),six_boxes n (by omega),four_one n (by omega)⟩

theorem unbounded (b : Nat → Nat → Nat) :
    ∃ (a : Form) (l : List Form), StockIs a l ∧ a.md = 2 ∧ l.length = 5 ∧ Valid .k4 a ∧
      ∀ r, r ≤ b l.length a.md → ¬ Succeeds true a.subs a r := by
  obtain ⟨a,d,e,f,g,h,⟨m,_,j⟩,w⟩ := four_one (b 5 2 + 1) (by omega)
  refine ⟨a,_,w,m,rfl,Round.sound ((j _).mpr (Nat.le_refl _)),?_⟩
  intro r k t
  rw [m] at k
  change r ≤ b 5 2 at k
  have u := (j _).mp t
  have z := Nat.lt_two_pow_self (n:=b 5 2+1)
  omega

theorem unbounded_stage (P : PI) (r : Nat) :
    ∃ a : Form, a.md = 2 ∧ ¬ Stable P a.subs r ∧
      ∃ c d e f g h : Form, StockIs a [box c,box d,box e,box f,box g,box h] := by
  obtain ⟨a,c,d,e,f,g,h,⟨m,_,j⟩,w⟩ := six_boxes (r+1) (by omega)
  refine ⟨a,m,?_,c,d,e,f,g,h,w⟩
  intro q
  have t := (IPC.unroll P true a.subs _ (md_sharp a) _).mpr ((j _).mpr (Nat.le_refl _))
  have u := (IPC.unroll P true a.subs _ (md_sharp a) r).mp
    (fun M x v => t M x (permanent q _ M x v))
  have z := Nat.lt_two_pow_self (n:=r+1)
  have b := (j _).mp u
  omega

end IK.Few
