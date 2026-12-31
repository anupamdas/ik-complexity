import IK.RankPlay
namespace IK.Rank
open Tile F Select IPC Carry
variable {M : Model A} {m d i : Nat} {x : M.W}
def ban (d : Nat) (t : Tag) (a : Letter Bool × Letter Bool) : Job :=
  (t,pairBan (gameForm d) false true a.1 a.2)
def firsts := alphabet.pairs.filter (fun a => !a.1.2)
def follows := alphabet.pairs.filter (fun a => decide (a.2.2 ≠ out a.1))
def law (d : Nat) : Jobs :=
 [(.first,(gameForm d).beginAt false),(.any,excl (gameForm d) false),
  (.step,two (gameForm d) false [true]),(.last,two (gameForm d) false [])] ++
 firsts.map (ban d .first) ++ follows.map (ban d .step)

def uniform (d : Nat) : Job :=
  let now := atom (Sum.inr false : T)
  let bit (b) := Samples.allOf ((I d).rename Sum.inl) ((Z d).rename Sum.inl) now
      ((P d b).rename Sum.inl)
  (.any,Samples.onLive ((I (d+1)).rename Sum.inl) ((Z (d+1)).rename Sum.inl)
    (disj (bit false) (bit true)))
def inner (d : Nat) := uniform d :: law d
theorem inner_pure (d) : Pure (inner d) := by
  intro j u
  simp only [inner,law,List.mem_cons,List.mem_append,List.mem_nil_iff,List.mem_map] at u
  rcases u with rfl|(((rfl|rfl|rfl|rfl|h)|⟨a,_,rfl⟩)|⟨a,_,rfl⟩)
  all_goals try contradiction
  all_goals simp [uniform,gameForm,ban,excl,pairBan,two,Play.beginAt,Play.respond,Play.filled,Play.goal,Play.step,Play.forbid,play,raw,mark,I,Z,P,each,meet,joinF,md,top,Samples.onLive,Samples.allOf]

theorem gets_total (t : All m d (inner d) M x) (q : Total m d M x) : Total m (d+1) M x :=
  total_step (fun i a => t i a _ List.mem_cons_self trivial) q

theorem duties (h : 0 < m) (t : All m d (inner d) M x) :
    Duties (game (width m d)) (width m d) (table m d M) x := by
  have v := positive m d
  have n := width_pos h d
  have basic (i) (p : i < count m d) (a : Job)
      (u : a ∈ [(.first,(gameForm d).beginAt false),(.any,excl (gameForm d) false),
        (.step,two (gameForm d) false [true]),(.last,two (gameForm d) false [])]) :=
    t i p a (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl u)))))
  refine ⟨(Corr.beginAt (m:=m) (d:=d) (i:=0) M x).mp (basic 0 v _ List.mem_cons_self rfl),
    fun i a => (Corr.unique (m:=m) (d:=d) (i:=i) M x).mp (basic i a (.any,excl (gameForm d) false) (List.mem_cons_of_mem _ List.mem_cons_self) trivial),?_,?_,?_⟩
  · intro i a
    change i+1 < count m d at a
    exact (Corr.moves (m:=m) (d:=d) (i:=i) (t:=.step) [true] M x).mp
      (basic i (by omega) (.step,two (gameForm d) false [true]) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) a)
  · exact (Corr.moves (m:=m) (d:=d) (i:=count m d-1) (t:=.last) [] M x).mp
      (basic (count m d-1) (by omega) (.last,two (gameForm d) false []) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) rfl)
  · rintro i a j b ⟨g,p,q⟩ u f
    rcases (bans ..).mp u with ⟨rfl,z⟩|⟨rfl,z⟩
    · have l : i = 0 := (Cond.const_iff _ _ a b).mp f
      have r : (p,p) ∈ firsts := List.mem_filter.mpr ⟨all_pairs ..,by simp [z]⟩
      have k := t i a (ban d .first (p,p)) (List.mem_cons_of_mem _
        (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,r,rfl⟩)))))) l
      have s := (Corr.pair (m:=m) (d:=d) (i:=i) (t:=.first) p p M x).mp k
      exact fun y e r => s y e ⟨r.1,r.2.1,r.2.1⟩
    · have l := (Cond.inc_iff n a b).mp f
      subst j
      have r : (p,q) ∈ follows := List.mem_filter.mpr ⟨all_pairs ..,decide_eq_true z⟩
      exact (Corr.pair (m:=m) (d:=d) (i:=i) (t:=.step) p q M x).mp
        (t i a (ban d .step (p,q)) (List.mem_cons_of_mem _
          (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,r,rfl⟩)))) b)

theorem supplies (h : 0 < m)
    (u : ∀ i, i < count m d → M.sat (ext m d i (uniform d)) x)
    (t : Duties (game (width m d)) (width m d) (table m d M) x) :
    All m d (inner d) M x := by
  intro i a j k r
  simp only [inner,law,List.mem_cons,List.mem_append,List.mem_nil_iff,List.mem_map] at k
  rcases k with rfl|(((rfl|rfl|rfl|rfl|f)|⟨⟨p,q⟩,b,rfl⟩)|⟨⟨p,q⟩,b,rfl⟩)
  · exact u i a
  · change i = 0 at r; subst i
    exact (Corr.beginAt (m:=m) (d:=d) (i:=0) M x).mpr t.1
  · exact (Corr.unique (m:=m) (d:=d) (i:=i) M x).mpr (t.2.1 i a)
  · exact (Corr.moves (m:=m) (d:=d) (i:=i) (t:=.step) [true] M x).mpr (t.2.2.1 _ r)
  · change i = count m d-1 at r; subst i
    exact (Corr.moves (m:=m) (d:=d) (i:=count m d-1) (t:=.last) [] M x).mpr t.2.2.2.1
  · contradiction
  · have g : p.2 = false := by simpa using (List.mem_filter.mp b).2
    exact (Corr.pair (m:=m) (d:=d) (i:=i) (t:=.first) p q M x).mpr
      (t.2.2.2.2 i a i a _ ((bans _ _ p q).mpr (.inl ⟨rfl,g⟩))
        ((Cond.const_iff _ _ a a).mpr r))
  · have g : q.2 ≠ out p := of_decide_eq_true (List.mem_filter.mp b).2
    exact (Corr.pair (m:=m) (d:=d) (i:=i) (t:=.step) p q M x).mpr
      (t.2.2.2.2 i a (i+1) r _ ((bans _ _ p q).mpr (.inr ⟨rfl,g⟩))
        ((Cond.inc_iff (width_pos h d) a r).mpr rfl))
end IK.Rank
