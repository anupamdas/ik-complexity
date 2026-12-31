import IK.FiniteStairs
import IK.SharpTwo
import IK.Prefix
/-! An upper and a lower bound for the same finite countermodels.
The lower bound excludes every cover, even one with repeated worlds. -/
namespace IK.Frontier
open F Profiles
variable {α : Type}

def Has (a : F α) (n : Nat) :=
  ∃ M : Model α, Covered M n ∧ ∃ x, ¬M.sat a x

def Wide (a : F α) (n : Nat) :=
  ∀ M : Model α, ∀ x, ¬M.sat a x →
    ∃ ys : List M.W, ys.length = n ∧ ys.Pairwise (Play.Inc M)

theorem worlds {a : F α} {n k} (h : Wide a n) (p : Has a k) : n ≤ k := by
  obtain ⟨M,⟨l,u,g⟩,x,v⟩ := p
  obtain ⟨ys,e,b⟩ := h M x v
  have t : ys.Nodup := by
    apply List.Pairwise.imp _ b
    intro x y g h
    subst y
    exact g.1 (M.refl x)
  rw [← e]
  exact Nat.le_trans (Diagram.nodup_le t (fun z _ => g z)) u

theorem cover {a : F α} (b : ¬ Valid .k a) :
    Has a (tower (a.len+3) (a.md+1)) := by
  have e : a.subs.length = a.len := by
    clear b; induction a <;> simp [subs,len, *] <;> omega
  rw [← e]
  exact finite_model (S:=a.subs) (fun _ h => h) (Nat.le_refl _) b

def Sharp (d m : Nat) (a : F α) :=
  a.md = d ∧ a.len ≤ 37000*m+34000 ∧ ¬ Valid .k a ∧ Wide a (tower m (d+1))

theorem low_depth (d m : Nat) (z : d ≤ 2) (h : 0 < m) :
    ∃ α : Type, ∃ a : F α, Sharp d m a := by
  match d with
  | 0 =>
    have e : m-1+1 = m := Nat.sub_add_cancel h
    obtain ⟨p,q⟩ := Prefix.linear (m-1)
    refine ⟨_,Prefix.query (m-1),p,by omega,Prefix.nonvalid _,?_⟩
    unfold Wide
    simpa only [e,tower] using Prefix.lower (m-1)
  | 1 =>
    obtain ⟨a,p,q,r,s⟩ := Tile.sharp_one m h
    exact ⟨_,a,p,by omega,r,s⟩
  | 2 =>
    obtain ⟨a,p,q,r,s⟩ := Double.sharp_two m h
    exact ⟨_,a,p,q,r,s⟩
  | _+3 => omega

theorem bounds (d m : Nat) (z : d ≤ 2) (h : 0 < m) :
    ∃ α : Type, ∃ a : F α, Sharp d m a ∧
      Has a (tower (a.len+3) (d+1)) ∧ ∀ n, Has a n → tower m (d+1) ≤ n := by
  obtain ⟨α,a,s⟩ := low_depth d m z h
  have t := cover s.2.2.1
  rw [s.1] at t
  exact ⟨α,a,s,t,fun _ => worlds s.2.2.2⟩

/-- All logics have a common finite countermodel to the guarded family.
The antichain lower bound applies even to infinite countermodels. -/
theorem simultaneous (d m : Nat) (z : d = 1 ∨ d = 2) (h : 0 < m) :
    ∃ α : Type, ∃ a : F α, a.md = d ∧ a.len ≤ 111000*m+102000 ∧
      (∃ M : Model α, (∀ L, Fits L M) ∧ Covered M ((d+1)*tower (37000*m+34003) (d+1)) ∧
        ∃ x, ¬M.sat a x) ∧ Wide a (tower m (d+1)) := by
  have aux {β : Type} (b : F β) (e : b.md = d) (k : b.len ≤ 37000*m+34000)
      (u : ¬Valid .k b) (w : Wide (guard 0 b) (tower m (d+1))) :
      (guard 0 b).md = d ∧ (guard 0 b).len ≤ 111000*m+102000 ∧
      (∃ M : Model (Alphabet β), (∀ L, Fits L M) ∧
        Covered M ((d+1)*tower (37000*m+34003) (d+1)) ∧
        ∃ x, ¬M.sat (guard 0 b) x) ∧ Wide (guard 0 b) (tower m (d+1)) := by
    have mono {n r : Nat} (a : n ≤ r) (j : Nat) : tower n j ≤ tower r j := by
      induction j with
      | zero => exact a
      | succ _ ih => exact Nat.pow_le_pow_right (by decide : 0 < 2) ih
    obtain ⟨N,⟨l,g,p⟩,y,f⟩ := cover u
    rw [e] at g
    have c : Covered N (tower (37000*m+34003) (d+1)) :=
      ⟨l,Nat.le_trans g (mono (by omega) _),p⟩
    refine ⟨(guard_md 0 _).trans e,Nat.le_trans (guard_len _ _) (by omega),
      ⟨finiteStairs N d,finiteStairs_fit _ _,cover_stairs _ _ c,(0,y),?_⟩,w⟩
    exact mt (finiteStairs_truth N d b 0 y (by simp [e])).mp f
  rcases z with rfl|rfl
  · obtain ⟨e,k⟩ := Tile.linear m
    exact ⟨_,_,aux (Tile.formula Tile.free m) e (by omega)
      ((Tile.correct _ h).mpr (Tile.trivial_win _)) (fun _ _ => Tile.guarded_antichain h _ _)⟩
  · refine ⟨_,_,aux (Double.claim m) (Double.length m).1 (Double.length m).2
      (Double.nonvalid h) ?_⟩
    intro M x f
    have t := mt (filtered_truth M (Double.claim m) 0 x).mp f
    obtain ⟨l,a,b,c⟩ := Double.harvest h t
    refine ⟨l.map Prod.snd,by rwa [List.length_map],List.pairwise_map.mpr ?_⟩
    apply List.Pairwise.imp_of_mem _ b
    intro p q u v g
    have eq := (c p u).1.symm.trans (c q v).1
    exact ⟨fun t => g.1 ⟨eq,t⟩,fun t => g.2 ⟨eq.symm,t⟩⟩
end IK.Frontier
