import IK.Main
/-! The depth-two obstruction persists for ordinary binary input length.
We compare it with every fixed-height tower over a polynomial, with
no computability hypothesis on the proposed majorised function. -/
namespace IK.Main
open Rank Profiles Resource
theorem binary_width {k : Nat} {f : Nat → Nat} (h : Bound k f) :
    ∃ a : F Nat, a.md ≤ 2 ∧
      (∃ N : Model Nat, (∀ L, Fits L N) ∧ (∃ n, Covered N n) ∧ ∃ x, ¬N.sat a x) ∧
      ∀ N : Model Nat, N.Tr → ∀ x, ¬N.sat a x →
        ∃ ys : List N.W, f (Input.bits a).length < ys.length ∧ ys.Pairwise (Play.Inc N) := by
  obtain ⟨p,h,t⟩ := h
  obtain ⟨j,g⟩ := Machine.TM.power_majorant h
  have b := Writer.budget_poly Polynomial.base (Polynomial.const 1)
  obtain ⟨r,z⟩ := Machine.TM.power_majorant ((b.add (Polynomial.const 2)).power j)
  obtain ⟨a,d,⟨N,e,w,x,v⟩,s⟩ := nonelementary k (2^r) r
  have l := Writer.fee_bound (a:=a) (Nat.le_refl _) (Nat.le_refl 1)
  have lim : p (Input.bits (Writer.number a)).length ≤ 2^r*(a.len+1)^r := by
    refine Nat.le_trans (g _) (Nat.le_trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_trans l.1 l.2) 2) j)
      (Nat.le_trans (z a.len) ?_))
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  refine ⟨Writer.number a,Nat.le_trans (Nat.le_of_eq (Writer.depth a)) d,
    ⟨Writer.back N (Writer.names a),fun L => ?_,w,x,
     mt (Writer.recovered N (Writer.names a) a (fun _ z => z) x).mp v⟩,?_⟩
  · have f := e L; cases L <;> exact f
  · intro M u y q
    let j := fun z => Writer.find z (Writer.names a)
    obtain ⟨ys,b,r⟩ := s (IPC.view M j) u y (mt (IPC.rename_sat M j a y).mpr q)
    exact ⟨ys,Nat.lt_of_le_of_lt (Nat.le_trans (t _) (tower_mono lim k)) b,r⟩

theorem no_binary_bound (L : Logic) (u : L ≠ .k) {k : Nat} {f : Nat → Nat} (h : Bound k f) :
    ¬ ∀ a : F Nat, a.md ≤ 2 → ¬ Valid L a →
      ∃ N : Model Nat, Fits L N ∧ Covered N (f (Input.bits a).length) ∧
        ∃ x, ¬ N.sat a x := by
  intro b
  obtain ⟨a,e,⟨N,g,_,x,y⟩,j⟩ := binary_width h
  obtain ⟨M,t,⟨l,u',w⟩,z,v⟩ := b a e (fun h => y (h N (g L) x))
  obtain ⟨ys,d,r⟩ := j M (fits_trans u t) z v
  have q : ys.Nodup := by
    apply List.Pairwise.imp _ r
    intro x y g e
    subst y; exact g.1 (M.refl x)
  exact Nat.not_lt_of_le (Nat.le_trans (Diagram.nodup_le q (fun w' _ => w w')) u') d
end IK.Main
