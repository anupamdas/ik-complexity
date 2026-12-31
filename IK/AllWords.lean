import IK.TopStage
/-! Correctness of all three qualifications at every unspent completion. -/
namespace IK.Double
open Tile F Select IPC Carry
variable {m w : Nat}

theorem put_bits (f : Nat → Bool) (n : Nat) :
    ∃ w, w < size n ∧ ∀ i, i < n → w.testBit i = f i := by
  induction n with
  | zero => exact ⟨0,pos _,by simp⟩
  | succ n ih =>
    obtain ⟨v,_,g⟩ := ih
    obtain ⟨z,l,e⟩ := addBit v n (f n)
    refine ⟨z%2^(n+1),Nat.mod_lt _ (pos _),fun i a => ?_⟩
    simp only [Nat.testBit_mod_two_pow,a,decide_true,Bool.true_and]
    by_cases h : i = n
    · rwa [h]
    · exact (l.2 i (by omega)).symm.trans (g i (by omega))

def tip (p : InnerP m) := dest (lowP p)
theorem pointwise (p : InnerP m) : (combined m).sat exactV (tip p) := by
  apply distinct.mpr
  rintro (z|⟨⟨⟨x,_|i⟩,_|q⟩,s⟩) e a b g k
  · exact False.elim e
  · exact False.elim g
  · exact False.elim g
  · exact False.elim g
  · exact q.single i a b g k

theorem at_tip (h : 0 < m) (p : InnerP m) (e : p.k = size m) :
    ∃ w, w < size (size m) ∧ Word (combined m) (tip p) m w := by
  have all (i : Nat) : ∃ b : Letter Bool, i < size m → b.2 ∈ (game m).tiles ∧ (i,b) ∈ p.h := by
    by_cases a : i < size m
    · obtain ⟨b,t⟩ := p.total i (by omega)
      exact ⟨b,fun _ => t⟩
    · exact ⟨(false,false),fun k => (a k).elim⟩
  obtain ⟨f,t⟩ := Classical.skolem.mp all
  obtain ⟨w,a,g⟩ := put_bits (fun i => (f i).1) (size m)
  let s := lowStage m
  have r : Encodes (seed m) (lowP p) m w := by
    apply recover h (s.duties (strategy h)) (s.above p)
      ⟨s.running p,s.live p,(s.ended p).mpr e⟩
    intro i u
    rw [g i u]
    exact ⟨(f i).2,(t i u).1,(s.record p i u _ _).mpr (t i u).2⟩
  refine ⟨w,a,?_,pointwise p⟩
  intro i u
  have v := r i u
  rintro (y|⟨y,s'⟩) l b
  · exact False.elim l
  exact v y l.1 ⟨b.1,each_sat.mpr fun k a => each_sat.mp b.2 k a⟩

theorem sample_above (p : InnerP m) (i : Nat) (a : i < size m) :
    ∃ y, (combined m).le (tip p) y ∧ indices (combined m) m y i :=
  ⟨dest (indexPoint m i,some p),⟨⟨⟨trivial,.inl rfl⟩,p.refl⟩,trivial⟩,
    ⟨i,rfl,a⟩,each_sat.mpr fun _ _ => rfl⟩

theorem is_const {p : InnerP m} (t : Word (combined m) (tip p) m w)
    (b : Bool) (g : (combined m).sat (constant m b) (tip p)) :
    ∀ i, i < size m → w.testBit i = b := by
  intro i u
  obtain ⟨y,l,q⟩ := sample_above p i u
  exact (t.result Prod.fst b l u q).mp (g y l (index_iff.mpr ⟨_,u,q⟩))

theorem can_step {p : InnerP m} (t : Word (combined m) (tip p) m w) (a : w < size (size m))
    (g : (combined m).sat (nowrap m) (tip p)) : w+1 < size (size m) := by
  have d := pos m
  have u : size m-1 < size m := by omega
  obtain ⟨y,l,q⟩ := sample_above p _ u
  have r : c w (size m-1+1) = false := (t.result out false l u q).mp
    (g y l ⟨q.1,(rename_sat (combined m) (fun p => A.low (.data p)) _ _).mpr q.2⟩)
  rw [Nat.sub_add_cancel d] at r
  have b : w ≠ size (size m)-1 := fun e => Bool.false_ne_true (r.symm.trans ((wrap a).mpr e))
  omega

theorem at_end (h : 0 < m) (p : InnerP m) (e : p.k = size m) :
    AtEnd (combined m) (tip p) m := by
  obtain ⟨w,a,t⟩ := at_tip h p e
  have ag := @along (combined m) m (basepoint m) (tip p) (transfer m) ⟨rfl,rfl⟩
  have acts := Acts.pass (N:=topM m) (v:=tip p) (fun f z => (ag f z).mp) (available m w a)
  apply t.realize_rules acts _ _ (can_step t a)
  · intro l
    exact Binary.bit_eq a (pos _) (fun i u => by simp [is_const t false l i u])
  · intro l
    apply Binary.bit_eq a (by have := pos (size m); change size (size m)-1 < size (size m); omega)
    intro i u
    rw [is_const t true l i u,size,Nat.testBit_two_pow_sub_one]; simp [u]

theorem all_rules (h : 0 < m) : (combined m).sat (rules m) (opened m) := by
  apply rules_iff.mpr
  rintro (z|⟨⟨x,_|p⟩,s⟩) l d f
  · exact False.elim l
  · exact False.elim d
  have z : x = origin m := Classical.byContradiction f
  have r : s = none := by cases s; rfl; exact False.elim l.2
  subst x s
  exact at_end h p d
end IK.Double
