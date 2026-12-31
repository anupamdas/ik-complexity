import IK.RankCompile
/-! Product with a prefix order. The existing public data are preserved
at the first coordinate, independently of what has been played. -/
namespace IK.Rank
open Tile F Select IPC Carry
variable {M : Model A} {m d : Nat} {s : A} {o : M.W}
structure Good (M : Model A) (o : M.W) (m d : Nat) (s : A) : Prop where
  fresh : ∀ x, M.V s x ↔ x ≠ o
  total : Total m d M o
  dense : ∀ r, r ≤ d → Dense m r M o
  single : ∀ r, r ≤ d → ∀ y, M.le o y → Live M r y →
    ∀ i, i < count m r → ∀ j, j < count m r →
      M.sat (addr m r i) y → M.sat (addr m r j) y → i = j

abbrev History (m d : Nat) := Pre (game (width m d)) (width m d)
def prefixOrder (m d : Nat) : Join.Order (Option (History m d)) :=
  Join.rooted ⟨Pre.le,Pre.refl,fun a b => Pre.trans a b⟩

def written (M : Model A) (m d) (x : M.W) (p : History m d) (u b : Bool) :=
  ∃ i, i < count m d ∧ M.sat (addr m d i) x ∧ (i,u,b) ∈ p.h
def valn (M : Model A) (m d) (s : A) : A → M.W × Option (History m d) → Prop
 | .pub a,(x,_) => M.V (.pub a) x
 | .old a,(x,_) => M.V a x
 | .mark .start,(x,q) => M.V s x ∨ q ≠ none
 | .mark .active,(_,q) => q ≠ none
 | .mark .spent,(x,_) => M.V s x
 | .mark .done,(_,some p) => p.k = count m d
 | .mark (.val u b),(x,some p) => written M m d x p u b
 | _,_ => False

def seed (M : Model A) (m d : Nat) (s : A) : Model A where
  W := M.W × Option (History m d)
  V := valn M m d s
  le x y := M.le x.1 y.1 ∧ (prefixOrder m d).le x.2 y.2
  R _ _ := False
  refl _ := ⟨M.refl _,(prefixOrder _ _).refl _⟩
  trans l r := ⟨M.trans l.1 r.1,(prefixOrder _ _).trans l.2 r.2⟩
  forth e := e.elim
  back e := e.elim
  mono := by
    rintro a ⟨x,p⟩ ⟨y,q⟩ ⟨e,g⟩ t
    have ne : p ≠ none → q ≠ none := by
      rintro u rfl; cases p; exact u rfl; contradiction
    cases a with
    | pub | old => exact M.mono e t
    | mark a =>
      cases a with
      | active => exact ne t
      | start => exact Or.imp (M.mono e) ne t
      | spent => exact M.mono e t
      | sample | bit => exact False.elim t
      | done =>
        rcases p with _|p <;> rcases q with _|q <;> try contradiction
        have h : p.le q := g
        exact Nat.le_antisymm q.small (Nat.le_trans (Nat.le_of_eq (Eq.symm t)) h.1)
      | val u b =>
        rcases p with _|p <;> rcases q with _|q <;> try contradiction
        obtain ⟨i,a,r,j⟩ := t
        exact ⟨i,a,M.persist _ e r,(show p.le q from g).2 j⟩

def lift (M : Model A) (m d : Nat) (s : A) : Span (view (seed M m d s) up) M where
  rel y x := y.1 = x
  forth := by rintro x _ u rfl g; exact ⟨_,rfl,g.1⟩
  back := by rintro x _ v rfl g; exact ⟨(v,x.2),rfl,g,(prefixOrder _ _).refl _⟩

theorem lifted (a : F A) (z : a.md = 0) (p : Option (History m d)) (x : M.W) :
    (view (seed M m d s) up).sat a (x,p) ↔ M.sat a x := by
  apply (lift M m d s).preserve _ (show (lift M m d s).rel (x,p) x from rfl) z (fun _ t => t)
  intro y u g q _
  change y.1 = u at g
  subst u; cases q <;> exact Iff.rfl

theorem seed_addr (i r) (p : Option (History m d)) (x : M.W) :
    (seed M m d s).sat (addr m r i) (x,p) ↔ M.sat (addr m r i) x :=
  (addr_view ..).trans (lifted _ (addr_pure ..) p x)

theorem inherited {k} (g : Good M o m k s) :
    Good (seed M m d s) (o,none) m k start := by
  constructor
  · rintro ⟨x,_|p⟩
    · change (M.V s x ∨ none ≠ (none : Option (History m d))) ↔ _
      simp only [g.fresh,ne_eq,not_true_eq_false,or_false]; exact not_congr ⟨fun h => by rw [h],fun h => congrArg Prod.fst h⟩
    · exact iff_of_true (.inr (by simp)) (fun e => Option.noConfusion (congrArg Prod.snd e))
  · rintro r a ⟨x,p⟩ e b
    obtain ⟨i,j,t⟩ := g.total r a x e.1 b
    exact ⟨i,j,(seed_addr ..).mpr t⟩
  · intro r a i b
    obtain ⟨y,e,t,v⟩ := g.dense r a i b
    exact ⟨(y,none),⟨e,trivial⟩,t,(seed_addr ..).mpr v⟩
  · rintro r a ⟨x,p⟩ e t i b j c v w
    exact g.single r a x e.1 t i b j c ((seed_addr ..).mp v) ((seed_addr ..).mp w)

theorem written_iff {k} (g : Good M o m k s) (a : d ≤ k) (p : History m d) (i)
    (b : i < count m d) (u v) :
    (table m d (seed M m d s)).sat ((sq m d).commit i u v) (o,some p) ↔
      (i,u,v) ∈ p.h := by
  constructor
  · intro h
    obtain ⟨y,e,t,w⟩ := g.dense d a i b
    have r := h (y,some p) ⟨e,p.refl⟩ ⟨t.1,(Corr.read _).mp ((seed_addr ..).mpr w)⟩
    obtain ⟨j,c,f,l⟩ := r.resolve_left t.2
    have q := g.single d a y e t i b j c w f
    rwa [q]
  · rintro l ⟨x,_|q⟩ e f
    · exact False.elim e.2
    · have r : p.le q := e.2
      exact .inr ⟨i,b,(seed_addr ..).mp ((Corr.read _).mpr f.2),r.2 l⟩

def stage {k} (g : Good M o m k s) (a : d ≤ k) :
    Stage (game (width m d)) (width m d) (table m d (seed M m d s)) (o,none) where
  atP p := (o,some p)
  above _ := ⟨M.refl _,trivial⟩
  mono _ _ e := ⟨M.refl _,e⟩
  idle f := f rfl
  running _ := by change some _ ≠ none; simp
  live _ f := (g.fresh o).mp f rfl
  ended _ := Iff.rfl
  fresh := by
    intro y _ f
    exact Classical.byContradiction fun z => f (((inherited (d:=d) g).fresh y).mpr z)
  genuine := by
    rintro ⟨x,_|p⟩ l f h
    · exact (h.elim (fun v => v rfl) id).elim
    · have e : x = o := Classical.byContradiction fun z => f ((g.fresh _).mpr z)
      subst x; exact ⟨p,rfl⟩
  record := written_iff g a

theorem Good.restrict {k} (g : Good M o m k s) (a : d ≤ k) : Good M o m d s :=
  ⟨g.fresh,fun r h => g.total r (Nat.le_trans h a),
    fun r h => g.dense r (Nat.le_trans h a),fun r h => g.single r (Nat.le_trans h a)⟩

theorem well (g : Total m (d+1) M o) (i) (a : i < count m d) :
    M.sat (ext m d i (uniform d)) o := by
  change M.sat (all (d+1) (disj (on d (addr m d i) (P d false))
    (on d (addr m d i) (P d true)))) o
  apply all_iff.mpr
  intro y l u
  obtain ⟨w,_,v⟩ := g _ (Nat.le_refl _) y l u
  have t := addr_iff.mp v i a
  cases b : w.testBit i
  · rw [b] at t; exact .inl t
  · rw [b] at t; exact .inr t

theorem seed_ready (h : 0 < m) (g : Good M o m (d+1) s) :
    All m d (inner d) (seed M m d s) (o,none) :=
  supplies h (well (inherited g).total)
    ((stage g (Nat.le_succ d)).duties (strategy (width_pos h d)))
end IK.Rank
