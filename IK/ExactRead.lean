import IK.ExactChoice
/-! Readouts require both full addresses. In particular a shortcut
with a hole cannot generate any readout, even at a terminal tag. -/
namespace IK.Exact.Witness
open F Select Round World
variable {n i j : Nat} {h k : Bool} {p q : Place} {a : C n i}

theorem g_known (a : C n i) (p : Place) :
    Known (plain n) (chk a p) Flag.g n (addr n a.w) := by
  intro j hj v e
  exact (addr_bit _ hj).trans e.2.2
theorem m_known (a : C n i) (p : Place) :
    Known (plain n) (chk a p) Flag.m n (addr n p.word) := by
  intro j hj v e
  exact (addr_bit _ hj).trans e.2

theorem g_bits (p : Place) (l : a.j = n-1) (e : a.hole = n) :
    Bits (plain n) (chk a p) Flag.g n (addr n a.w) :=
  fun _ hj => ⟨by omega,by omega,(addr_bit _ hj).symm⟩
theorem m_bits (a : C n i) (l : n ≤ p.len) :
    Bits (plain n) (chk a p) Flag.m n (addr n p.word) :=
  fun _ hj => ⟨by omega,(addr_bit _ hj).symm⟩

theorem read_spec (hn : 0 < n) {b c} :
    (plain n).sat (arg n (.read h b c k)) (chk a p) ↔
      (h = a.h ∧ n-1 = a.j) ∧ display n a b c ∧ a.hole = n ∧ n ≤ p.len ∧
      addr n p.word = (if k then addr n a.w+1 else addr n a.w) := by
  constructor
  · rintro ⟨⟨d,l⟩,s,t⟩
    have e : a.hole = n := by
      rcases a.skipOK with z|⟨z,_⟩
      · exact z
      obtain ⟨v,u⟩ := total (N:=plain n) (x:=chk a p) (k:=k) t (Nat.lt_trans z a.lt)
      exact False.elim (u.2.1 rfl)
    have f : n ≤ p.len := by
      have z : ∃ v, info n p (.m (n-1) v) := by
        cases k
        · rcases each_sat.mp (show (plain n).sat (eqTest n) (chk a p) from t)
            (n-1) (List.mem_range.mpr (by omega)) with u|u
          · exact ⟨false,u.2⟩
          · exact ⟨true,u.2⟩
        · change (plain n).sat (nextTest n) (chk a p) at t
          rcases t.2.2 with u|u|u
          · exact ⟨false,u.2⟩
          · exact ⟨true,u.2⟩
          · exact ⟨true,u.2⟩
      obtain ⟨_,u⟩ := z
      have : n-1 < p.len := u.1
      omega
    refine ⟨⟨d,l⟩,s,e,f,?_⟩
    cases k
    · exact eq_inv (g_known a p) (m_known a p) (addr_lt ..) (addr_lt ..) t
    · exact succ_inv hn (g_known a p) (m_known a p) (addr_lt ..) (addr_lt ..) t
  · rintro ⟨d,s,e,f,v⟩
    refine ⟨d,s,?_⟩
    have g := g_bits p d.2.symm e
    have m := m_bits a f
    cases k
    · simp only [Bool.false_eq_true,if_false] at v
      rw [v] at m; exact eq_true g m
    · simp only [if_true] at v
      rw [v] at m
      exact succ_true hn (v ▸ addr_lt n p.word) g m

theorem To.wild (t : To p q) {a' : C n (i+1)} (e : Entry n (i+1) q a') (d : h = a'.h) :
    wild i p h := by
  subst h
  rcases t.2.2 with t|⟨t,z⟩
  · exact .inl t
  rcases e with ⟨u,_⟩|⟨u,_⟩
  · unfold Witness.wild at u; omega
  · exact .inr ⟨t,by rw [u,phase]; simp⟩

theorem To.copy (hn : 0 < n) (t : To p q) {a' : C n (i+1)} (e : Entry n (i+1) q a')
    {b c} (r : (plain n).sat (arg n (.read h b c k)) (chk a' q)) :
    listed (mac (n:=n) i p) (arg n (.read h b c k)) := by
  obtain ⟨⟨u,l⟩,_,_,f,v⟩ := (read_spec hn).mp r
  let c' := free i h a'.w a'.lt
  have E := startFree (t.wild e u) a'.w a'.lt
  refine Or.inl ⟨chk c' p,Edge.start E,(read_spec hn).mpr ⟨⟨rfl,l⟩,?_,rfl,?_,?_⟩⟩
  · intro j; exact False.elim (Bool.noConfusion (show false = true from j))
  · rw [t.1]; exact f
  · rw [t.2.1]; exact v
end IK.Exact.Witness
