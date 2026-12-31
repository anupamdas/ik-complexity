import IK.ArenaRequests
/-! Closure of the family of roots in all winning words. The resulting
diagram model proves soundness without any certificate of pruning,
equivalence of roots or strict descent. -/
namespace IK.Arena
open F Resource Resource.Input Resource.Stack Resource.Scan Diagram Profiles Classical
variable {w s t : Word} {n i j l d k r x y : Nat} {a b : Formula}
  {p q c : Code Nat} {u v : List (Code Nat)} {A B : Fam Nat}

noncomputable def readLabel (w : Word) (n : Nat) (s : Word) (x : Nat) :=
  (stock w).filter fun a => decide (∃ i, Matrix.At w i a ∧ mark n s x i)

theorem read_names (h : coherent w n s x) (v : List (Code Nat)) :
    Names w n s x (.node (readLabel w n s x) v) := by
  constructor
  · exact fun _ j => (List.mem_filter.mp j).1
  intro i a q
  constructor
  · exact fun g => List.mem_filter.mpr ⟨mem_stock.mpr ⟨_,q⟩,decide_eq_true ⟨_,q,g⟩⟩
  · intro j
    obtain ⟨b,t,f⟩ := of_decide_eq_true (List.mem_filter.mp j).2
    exact h _ t.lt t.begins _ q.lt q.begins (t.part.trans q.part.symm) f

theorem level (h : checks w n s d 0) (e : l+r = d) : checkLevel w n s l r :=
  checks_iff.mp h _ _ (Nat.zero_le _) (by omega)

theorem read_tree (h : checks w n s d 0) (e : l+r = d) (q : reach n s l x) :
    ∃ p, Real w n s r x p := by
  have f := (level h e _ q.lt q).1
  induction r generalizing l x with
  | zero => exact ⟨_,read_names f []⟩
  | succ r ih =>
    let J (j : Nat) := j < n ∧ active n s (node n x j)
    have t : ∀ j, ∃ p, J j → Real w n s r (node n x j) p := by
      intro j
      by_cases u : J j
      · have v : reach n s (l+1) (node n x j) := ⟨x,q.lt,q,j,u.1,rfl,u.2⟩
        have a : l+1+r = d := by omega
        obtain ⟨p,g⟩ := ih a v (level h a _ v.lt v).1
        exact ⟨_,fun _ => g⟩
      · exact ⟨.node [] [],fun w => (u w).elim⟩
    obtain ⟨p,b⟩ := Classical.skolem.mp t
    let js := (List.range n).filter (fun j => decide (J j))
    have mem (j) : j ∈ js ↔ J j :=
      ⟨fun g => of_decide_eq_true (List.mem_filter.mp g).2,
       fun g => List.mem_filter.mpr ⟨List.mem_range.mpr g.1,decide_eq_true g⟩⟩
    refine ⟨.node (readLabel w n s x) (js.map p),read_names f _,?_,?_⟩
    · intro j a v
      exact ⟨_,List.mem_map_of_mem ((mem j).mpr ⟨a,v⟩),b j ⟨a,v⟩⟩
    · intro c m
      obtain ⟨j,g,rfl⟩ := List.mem_map.mp m
      exact ⟨j,((mem j).mp g).1,((mem j).mp g).2,b j ((mem j).mp g)⟩

def roots (w : Word) (n d : Nat) (s : Word) : Fam Nat :=
  fun p => ∃ x, reach n s 0 x ∧ Real w n s d x p

theorem represented (h : checks w n s d 0) : Bundle w n d s (roots w n d s) := by
  constructor
  · intro x g
    obtain ⟨p,f⟩ := read_tree h (r:=d) (Nat.zero_add _) g
    exact ⟨_,⟨x,g,f⟩,f⟩
  · exact fun _ e => e

abbrev Won (w : Word) (n d : Nat) (k : Nat) (s : Word) :=
  Win (width n d) (questions n d) (ok w n d) (done w n d) (reply w n d) k s

def living (w : Word) (n d : Nat) : Fam Nat :=
  fun p => ∃ s k, Won w n d k s ∧ roots w n d s p

theorem questions_pos (h : Pad w n d) : 0 < questions n d := by
  have z : 0 < n := Nat.lt_of_lt_of_le (by omega) h.room
  exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.lt_of_lt_of_le z (cap_ge _ _))) z

theorem Won.checks (h : Won w n d k s) (pad : Pad w n d) : Arena.checks w n s d 0 := by
  cases k with
  | zero => contradiction
  | succ k => exact (h 0 (questions_pos pad)).1

theorem Won.answer (h : Won w n d k s) (u : i < questions n d) :
    ∃ t k', reply w n d s i t ∧ Won w n d k' t := by
  cases k with
  | zero => contradiction
  | succ k =>
    rcases (h _ u).2 with g|⟨t,_,e,v⟩
    · exact ⟨s,_,g,h⟩
    · exact ⟨t,_,e,v⟩

theorem living_closed (pad : Pad w n d) : Closed (stock w) d (living w n d) := by
  intro r u o a m bound
  obtain ⟨p,⟨s,k,h,e⟩,q⟩ := single o
  have b := h.checks pad
  obtain ⟨l,x,z⟩ := (represented b).encode
    (occ_mono (B:=roots w n d s) (by rintro _ rfl; exact e) q)
  obtain ⟨i,t⟩ := mem_stock.mp m
  have rel := (relevant_at t).mpr bound
  refine ⟨(local_iff z.real t bound).mp
    ((level b z.index _ z.pos.lt z.pos).2 _ t.lt t.begins rel), request_iff.mpr ?_⟩
  intro g
  have r1 := z.index
  obtain ⟨u',k',v,j⟩ := h.answer (query_lt (by omega : l ≤ d) z.pos.lt
    (Nat.lt_of_lt_of_le t.lt (by have := pad.room; omega)))
  have ans := responses_iff.mp v l r (Nat.zero_le _) (by omega)
  obtain ⟨y,_,f,w',p'⟩ := ans _ z.pos.lt z.pos _ t.lt t.begins rel rfl ((demand_iff z.real t).mpr g)
  obtain ⟨u'',g'⟩ := (represented (j.checks pad)).decode f r1
  exact ⟨_,occ_mono (fun _ m => ⟨u',k',j,m⟩) g'.occ,(travel_iff z g').mp w',
    (hit_iff g'.real t bound).mp p'⟩

theorem game.sound (pad : Pad w n d) (g : game w n d) : Fragment false d w := by
  obtain ⟨s,_,⟨v,u,x,b,m,f⟩,h⟩ := g
  obtain ⟨a,rfl⟩ := (well_spec _).mp v
  have t := (within_at a d).mp u
  have e : Won (Input.bits a) n d n s := h
  obtain ⟨p,r,z⟩ := (represented (e.checks pad)).read x ⟨b,m⟩
  have at0 := Matrix.at_zero a
  refine ⟨a,rfl,t,iff_of_false ?_ Bool.false_ne_true⟩
  intro y
  have root : living (Input.bits a) n d p := ⟨s,n,e,r⟩
  exact f ((z.at at0).mpr ((Diagram.truth (living_closed pad) a
    (closed _ _ (mem_stock.mpr ⟨_,at0⟩)) (.root root) t).mp (y _ trivial _)))

end IK.Arena
