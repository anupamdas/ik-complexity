import IK.Prefixes
/-! Readout at a genuine prefix, with explicit counterexamples
to all commitments at unfinished positions. -/
namespace IK.Tile
open F Select
variable {γ : Type} {m i j : Nat} {G : Game γ}

def node (p : Pre G m) : (tree G m).W := some (p,none)
def leaf (p : Pre G m) (t : Leaf γ) : (tree G m).W := some (p,some t)

theorem code_read (p : Pre G m) (a : i < size m) (b : j < size m) (v : Letter γ) :
    (tree G m).sat (code m i) (leaf p (j,v)) ↔ j = i := by
  rw [code,each_sat]
  exact ⟨fun h => Binary.bit_eq b a (fun k l => h k (List.mem_range.mpr l)),
    by rintro rfl; exact fun _ _ => rfl⟩

theorem leaf_use (p : Pre G m) (a : i < size m) (u : Bool) (t : γ)
    (h : (tree G m).sat ((board G m).commit i u t) (node p))
    (v : Letter γ) (free : ∀ b, (i,b) ∈ p.h → b = v) : v = (u,t) :=
  h (leaf p (i,v)) ⟨p.refl,a,free⟩ ⟨trivial,(code_read p a a v).mpr rfl⟩

theorem committed (p : Pre G m) (a : i < size m) (u : Bool) (t : γ) :
    (tree G m).sat ((board G m).commit i u t) (node p) ↔ (i,u,t) ∈ p.h := by
  constructor
  · intro h
    by_cases q : i < p.k
    · obtain ⟨b,_,m⟩ := p.total i q
      have e := leaf_use p a u t h b (fun c l => p.single i c b l m)
      rw [← e]; exact m
    · have e := leaf_use p a u t h (!u,t) (by
        intro c r
        exact False.elim (q (p.past _ r)))
      have eq := (Prod.mk.inj e).1
      cases u <;> contradiction
  · rintro h (_|⟨q,_|⟨j,v⟩⟩) l f
    · exact False.elim l
    · exact False.elim f.1
    have e : j = i := (code_read q a l.2.1 v).mp f.2
    subst j
    exact (l.2.2 (u,t) (l.1.2 h)).symm

theorem response (p : Pre G m) (a : i < size m) (u : Bool) :
    (tree G m).sat ((board G m).respond i u) (node p) ↔
      ∃ t ∈ G.tiles, (i,u,t) ∈ p.h := by
  change (tree G m).sat (someF G.tiles ((board G m).commit i u)) (node p) ↔ _
  rw [some_sat]
  exact exists_congr fun t => and_congr Iff.rfl (committed p a u t)

theorem full_iff (p : Pre G m) (a : i < size m) :
    (tree G m).sat ((board G m).filled i) (node p) ↔ i < p.k := by
  rw [Play.filled,Model.sat,response p a,response p a]
  constructor
  · rintro (⟨t,_,e⟩|⟨t,_,e⟩) <;> exact p.past _ e
  · intro h
    obtain ⟨⟨u,t⟩,k,v⟩ := p.total i h
    cases u
    · exact Or.inl ⟨_,k,v⟩
    · exact Or.inr ⟨_,k,v⟩

theorem unique (G : Game γ) (a : i < size m) :
    (tree G m).sat (excl (board G m) i) none := by
  apply each_sat.mpr
  intro t _
  apply each_sat.mpr
  rintro v _ (_|⟨p,_|l⟩) _ k
  · exact False.elim k.1
  · have g := p.single i _ _ ((committed p a false t).mp k.2.1)
      ((committed p a true v).mp k.2.2)
    exact False.elim (Bool.false_ne_true (Prod.mk.inj g).1)
  · exact fun h => Option.noConfusion h

theorem passed (a : i < size m) (b : j < size m) {t : Ban γ}
    (mem : t ∈ G.bans) (guard : Cond.holds i j t.1) :
    (tree G m).sat (pairBan (board G m) i j t.2.1 t.2.2) none := by
  rintro (_|⟨p,_|l⟩) _ h
  · exact False.elim h.1
  · exact False.elim (p.over h.1 (i,t.2.1) ((committed p a _ _).mp h.2.1)
      (j,t.2.2) ((committed p b _ _).mp h.2.2) t mem guard rfl rfl)
  · exact fun k => Option.noConfusion k

theorem first (h : win G m) : (tree G m).sat ((board G m).beginAt 0) none := by
  rintro (_|⟨p,l⟩) _ f
  · let p := Pre.empty h
    have g := (f (node p) trivial trivial).resolve_left (fun k => k rfl)
    exact Nat.not_lt_zero _ ((full_iff p (pos m)).mp g)
  · trivial

theorem progress (p : Pre G m) (a : i < size m) (u : Bool)
    (l : List Nat) (shape : (i+1 = size m ∧ l = []) ∨ (i+1 < size m ∧ l = [i+1]))
    (g : (tree G m).sat ((board G m).goal i u l) (node p)) :
    (tree G m).sat ((board G m).filled i) (node p) := by
  apply (full_iff p a).mpr
  apply Classical.byContradiction
  intro no
  obtain ⟨q,e,v,t,y,h⟩ := p.request (Nat.le_of_not_gt no) a u
  have move := (response q a u).mpr ⟨t,y,h⟩
  rcases shape with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact g (node q) e ⟨move,v.trans k⟩ rfl
  · have t := (g (node q) e move).resolve_left (fun k => k rfl)
    have r := (full_iff q k).mp t
    omega

theorem both_steps (G : Game γ) (a : i < size m) (l : List Nat)
    (shape : (i+1 = size m ∧ l = []) ∨ (i+1 < size m ∧ l = [i+1])) :
    (tree G m).sat (two (board G m) i l) none := by
  have step (u) : (tree G m).sat ((board G m).step i u l) none := by
    rintro y _ h (_|⟨p,_|t⟩) e g
    · exact False.elim ((tree G m).persist (atom .active) e h)
    · exact Or.inr (progress p a u l shape g)
    · exact Or.inl (fun k => Option.noConfusion k)
  exact ⟨step false,step true⟩

theorem from_strategy (v : win G m) : Duties G m (tree G m) none := by
  have p := pos m
  exact ⟨first v,fun i a => unique G a,
    fun i a => both_steps G (by omega) _ (.inr ⟨a,rfl⟩),
    both_steps G (by omega) _ (.inl ⟨by omega,rfl⟩),
    fun _ a _ b _ c t => passed a b c t⟩
end IK.Tile
