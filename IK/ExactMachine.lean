import IK.ExactDiamond
/-! Verification of the machine part of the global constraints. -/
namespace IK.Exact.Witness
open F Select Round World P
variable {n i j : Nat} {p q : Place} {x y : World n}

abbrev atP (x : World n) := sat n (model n) x
abbrev atM (n i : Nat) (p : Place) := atP (mac (n:=n) i p)

theorem noFake {d} (z : d ≠ Demand.alive ∧ ∀ h j v, d ≠ .choose h j v)
    (u : listed x (arg n d)) : (plain n).sat (dia (arg n d)) x := by
  rcases u with u|g
  · exact u
  · have t := z
    cases d with
    | alive => exact (t.1 rfl).elim
    | choose => exact (t.2 _ _ _ rfl).elim
    | _ => simp [ghost,arg,bit] at g

theorem macAlive (u : 1 ≤ p.mode) : listed (mac (n:=n) i p) (arg n .alive) := by
  by_cases t : 0 < credit n i
  · refine .inl ⟨mac (i+1) ⟨0,p.len,p.word⟩,Edge.next t ⟨rfl,rfl,?_⟩,ready⟩
    change p.mode = 2 ∨ p.mode = 1 ∧ (0 : Fin 3) = 0; omega
  · exact .inr (.inl ⟨rfl,by omega,u⟩)

theorem macW : atM n i p W := (ready (n:=n) (i:=i) (p:=p)).2

theorem macEscape (g : listed (mac (n:=n) i p) (arg n .escape)) :
    p.mode = 2 ∨ 0 < p.len := by
  obtain ⟨_,e,t⟩ := noFake (by simp) g
  cases e with
  | start => exact False.elim t.1
  | loop z => exact .inl z
  | @next _ _ q _ a =>
    have v : q.mode = 2 ∨ 0 < q.len := t.2
    have := a.1; have := a.2.2; omega

theorem macPhase {h} (g : listed (mac (n:=n) i p) (arg n (.phase h)))
    (d : p.mode = 2 ∨ h = phase i) : p.mode = 2 ∨ 0 < p.len := by
  obtain ⟨_,e,t⟩ := noFake (by simp) g
  cases e with
  | start => exact False.elim t.1
  | loop z => exact .inl z
  | @next _ _ q _ a =>
    have v : q.mode = 2 ∨ h = phase (i+1) := t.2
    rcases d with d|rfl
    · exact .inl d
    · rcases v with v|v
      · have := a.2.2; omega
      · simp [phase] at v

theorem transition_ok (x : World n) : atP x transition := by
  intro y _ m
  cases y with
  | chk => exact False.elim m
  | mac i p =>
    refine ⟨⟨?_,?_⟩,macW,?_⟩
    · cases h : phase i
      · exact .inl (.inr h.symm)
      · exact .inr (.inr h.symm)
    · intro z l a
      cases l with | @mac _ _ q e =>
        rcases a with ⟨u|u,v|v⟩
        · exact .inl u
        · exact .inl u
        · exact .inl v
        · have e : false = true := u.trans v.symm
          contradiction
    intro z l a
    cases l with | mac _ u =>
      refine ⟨macAlive a,?_,every.mpr ?_⟩
      · intro w e b
        cases e with | mac => exact macEscape b
      · intro h _ w e b
        cases e with | mac => exact macPhase b.2 b.1

theorem extendPlace (b : Bool) (t : j < n) (l : atM n i p (L j))
    (u : ¬atM n i p (Exact.cost n j)) :
    ∃ q, Rise p q ∧ atM n i q (L (j+1)) ∧ info n q (.m j b) ∧
      ¬atM n i q (Exact.cost n (j+1)) := by
  have s : p.mode = 1 ∧ p.len = j := by
    cases j with
    | zero =>
      change 1 ≤ p.mode at l; change ¬(p.mode = 2 ∨ 0 < p.len) at u
      omega
    | succ j =>
      change p.mode = 1 ∧ j+1 ≤ p.len ∧ 0 < j+1 at l
      rw [Exact.cost,if_neg (by omega),if_neg (by omega)] at u
      change ¬(p.mode = 2 ∨ j+1 < p.len) at u; omega
  obtain ⟨w,e,v⟩ := addBit p.word j b
  let q : Place := ⟨1,j+1,w⟩
  refine ⟨q,⟨by show p.mode ≤ 1; omega,.inr s.1,by show p.len ≤ j+1; omega,?_⟩,
    ⟨rfl,Nat.le_refl _,by omega⟩,⟨by exact Nat.lt_succ_self _,v⟩,?_⟩
  · intro k h; exact e.2 k (by omega)
  · rw [Exact.cost,if_neg (by omega)]
    split
    · show ¬(q.mode = 2 ∨ q.mode = 0 ∧ 0 < q.len)
      simp [q]
    · show ¬(q.mode = 2 ∨ j+1 < q.len)
      simp [q]

theorem samples_ok (hn : 0 < n) (x : World n) : atP x (samples n) := by
  intro y _ m
  cases y with
  | chk => exact False.elim m
  | mac i p =>
    refine ⟨?_,every.mpr ?_⟩
    · intro z l b
      cases l with | mac _ e =>
        cases n with
        | zero => omega
        | succ n => exact b.2.1
    intro j h
    apply every.mpr; intro v _ z l b u d g
    cases l with | mac _ l =>
      cases d with | mac _ d =>
        apply Classical.byContradiction; intro r
        have f := (model n).persist _ (Le.mac _ d) b
        obtain ⟨q,e,a,c,t⟩ := extendPlace v (List.mem_range.mp h) f r
        exact t (g _ (Le.mac _ e) ⟨a,c⟩)

theorem distinct_ok (n i p) : atM n i p distinct := by
  apply every.mpr; intro b _
  apply every.mpr; intro c _
  split
  · exact (model n).always
  · rename_i h; intro y l g
    cases l with | @mac _ _ q l =>
      have s : q.mode = 2 := by
        rcases g with ⟨u|⟨_,u⟩,v|⟨_,v⟩⟩
        · exact u
        · exact u
        · exact v
        · exact (h (u.trans v.symm)).elim
      exact ⟨by show q.mode ≠ 0; omega,.inl s⟩

theorem relayIn (u : listed (mac (n:=n) i p) (arg n .incoming)) :
    p.mode = 2 ∨ (p.mode = 0 ∧ 0 < p.len) := by
  obtain ⟨_,e,t⟩ := noFake (by simp) u
  cases e with
  | start => exact False.elim t.1
  | loop z => exact .inl z
  | @next _ _ q _ a =>
    have v : q.mode ≠ 0 := t.2
    have := a.2.2; omega

theorem relayBit {b c : Pair} (h : b.2 ≠ c.1)
    (v : label (mac (n:=n) i p) (.val b)) (u : listed (mac (n:=n) i p) (arg n (.letter c))) :
    p.mode = 2 ∨ (p.mode = 0 ∧ 0 < p.len) := by
  obtain ⟨_,e,t⟩ := noFake (by simp) u
  cases e with
  | start => exact False.elim t.1
  | loop z => exact .inl z
  | @next _ _ q _ a =>
    rcases v with v|⟨_,v⟩
    · exact .inl v
    rcases t.2 with z|⟨_,z⟩
    · have l : q.mode = 2 := z; have := a.2.2; omega
    · apply False.elim; apply h
      rw [v,z,a.2.1]; rfl

theorem relay_ok (x : World n) : atP x relay := by
  intro y _ m
  cases y with
  | chk => exact False.elim m.1
  | mac i p =>
    refine ⟨P.some.mpr ⟨letter n i (addr n p.word),contains _,.inr ⟨m.2,rfl⟩⟩,distinct_ok ..,?_⟩
    intro z l _
    cases l with | mac _ l =>
      refine ⟨?_,every.mpr ?_⟩
      · intro w d u
        cases d with | mac => exact relayIn u
      · intro b _; apply every.mpr; intro c _
        split
        · exact (model n).always
        · rename_i h; intro w d u
          cases d with | mac => exact relayBit h u.1 u.2
end IK.Exact.Witness
