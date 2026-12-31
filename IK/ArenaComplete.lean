import IK.ArenaPack
/-! Class-local blocks give winning strategies. An actual challenge
identifies one level, one node and one offset. All other challenges
can be discharged without another word. -/
namespace IK.Arena
open F Resource Resource.Input Resource.Stack Resource.Scan Diagram Profiles Classical
variable {w s t : Word} {n i j l d k r x y z : Nat} {a b : Formula}
  {p q c : Code Nat} {u v : List (Code Nat)} {A B C : Fam Nat}

def Issue (w : Word) (n d : Nat) (s : Word) (z : Nat) :=
  ∃ l r, l+r = d ∧ ∃ x, reach n s l x ∧ ∃ i a, Matrix.At w i a ∧ a.md ≤ r ∧
    query n d l x i = z ∧ demand w n s x i

theorem no_issue (h : ¬Issue w n d s z) : done w n d s z := by
  apply responses_iff.mpr
  intro l r _ t x _ m i _ f u j g
  obtain ⟨a,e⟩ := (offset_spec w i).mp f
  have p : Matrix.At w i a := e
  exact (h ⟨l,r,by omega,x,m,i,a,p,(relevant_at p).mp u,j,g⟩).elim

theorem discharge (pad : Pad w n d) (h : Trace w n d s A l r x u)
    (e : Matrix.At w i a) (b : a.md ≤ r) (z' : query n d l x i = z)
    (g : Bundle w n d t B) (o : Occ d B r v) (up : Up r u v) (hit' : Answer (hd v) a) :
    reply w n d s z t := by
  obtain ⟨l',y,f⟩ := g.encode o
  have j := h.index
  have k := f.index
  have same : l' = l := by omega
  subst l'
  apply responses_iff.mpr
  intro p q _ eq v' m' _ i' u' _ _ e' _
  have room := pad.room
  obtain ⟨rfl,rfl,rfl⟩ := query_inj (by omega : l ≤ d) (by omega : p ≤ d) h.pos.lt
    (Nat.lt_of_lt_of_le e.lt (by omega : w.length ≤ n)) m' (by omega : i' < n) (z'.trans e'.symm)
  have r' : q = r := by omega
  subst q
  exact ⟨_,f.pos.lt,f.pos,(travel_iff h f).mpr up,(hit_iff f.real e b).mpr hit'⟩

theorem Bundle.check (h : Bundle w n d s A) (v : ∀ p, A p → passes (stock w) d B p) :
    checks w n s d 0 := by
  apply checks_iff.mpr
  intro l r _ t x _ m
  obtain ⟨u,f⟩ := h.decode m (by omega : l+r = d)
  obtain ⟨p,g,o⟩ := single f.occ
  refine ⟨f.real.coherent,?_⟩
  intro i _ z y
  obtain ⟨a,e⟩ := (offset_spec w i).mp z
  have j : Matrix.At w i a := e
  have b := (relevant_at j).mp y
  exact (local_iff f.real j b).mpr (v p g r u o _ (mem_stock.mpr ⟨_,e⟩) b).1

def Witness (w : Word) (n d k : Nat) (p : Code Nat) :=
  ∃ s : Word, s.length = width n d ∧ Won w n d k s ∧ roots w n d s p

theorem block_wins (pad : Pad w n d) (z : Block (stock w) d k p) (e : k ≤ r) :
    Witness w n d r p := by
  induction k generalizing r p with
  | zero => contradiction
  | succ k ih =>
    cases r with
    | zero => contradiction
    | succ r =>
      obtain ⟨b,m,sz,g⟩ := z
      let s := pack w n d b
      let D : Fam Nat := fun a => a ∈ b ∨ (Above d p a ∧ Block (stock w) d k a)
      have v : Bundle w n d s (contains b) :=
        bundle pad (Nat.le_trans sz pad.slots) (fun q u => (g q u).1)
      have t (q) (u : contains b q) : passes (stock w) d D q := (g q u).2.2
      refine ⟨s,pack_size ..,?_,v.write _ m⟩
      intro c _
      refine ⟨v.check t,?_⟩
      by_cases ask : Issue w n d s c
      · obtain ⟨l,j,f,x,mx,i,a,atA,mdA,idx,req⟩ := ask
        obtain ⟨u,o⟩ := v.decode mx f
        obtain ⟨q,mq,oq⟩ := single o.occ
        have j' := (t q mq j _ oq a (mem_stock.mpr ⟨_,atA⟩) mdA).2
        obtain ⟨y,yv,h,hy⟩ := request_iff.mp j' ((demand_iff o.real atA).mp req)
        obtain ⟨q',b',z⟩ := single yv
        rcases b' with m'|⟨_,ext⟩
        · exact .inl (discharge pad o atA mdA idx v
            (occ_mono (by rintro _ rfl; exact m') z) h hy)
        · obtain ⟨s',len,k',v'⟩ := ih ext (by omega : k ≤ r)
          exact .inr ⟨s',len,discharge pad o atA mdA idx (represented (k'.checks pad))
            (occ_mono (by rintro _ rfl; exact v') z) h hy,k'⟩
      · exact .inl (no_issue ask)

theorem game.complete (pad : Pad w n d) (g : Fragment false d w) : game w n d := by
  obtain ⟨a,rfl,e,v⟩ := g
  have u := Matrix.at_zero a
  obtain ⟨p,b,f⟩ := (blocks a (closed _ _ (mem_stock.mpr ⟨_,u⟩)) (closed _) e).mp
    (mt v.mp Bool.false_ne_true)
  obtain ⟨s,sz,h,x,q,z⟩ := block_wins pad b pad.height
  exact ⟨s,sz,⟨(well_spec _).mpr ⟨a,rfl⟩,(within_at _ _).mpr e,x,q.1,q.2,mt (z.at u).mp f⟩,h⟩

theorem game_iff (w : Word) (n d : Nat) (pad : Profiles.tower (w.length+3) d ≤ n) :
    game w n d ↔ Fragment false d w := ⟨game.sound pad,game.complete pad⟩

theorem valid_iff (w : Word) (n d : Nat) (pad : Profiles.tower (w.length+3) d ≤ n) :
    (within d w ≠ [] ∧ ¬game w n d) ↔ Fragment true d w := by
  rw [game_iff w n d pad,within,check_spec]
  constructor
  · rintro ⟨⟨a,e,m⟩,g⟩
    obtain rfl := (canonical_iff ..).mp e
    exact ⟨a,rfl,m,iff_of_true (Classical.byContradiction fun t =>
      g ⟨a,rfl,m,iff_of_false t Bool.false_ne_true⟩) rfl⟩
  · rintro ⟨a,rfl,e,h⟩
    refine ⟨⟨a,(canonical_iff ..).mpr rfl,e⟩,?_⟩
    rintro ⟨b,u,_,v⟩
    obtain rfl := Input.unique.mp u
    exact Bool.false_ne_true (v.mp (h.mpr rfl))

end IK.Arena
