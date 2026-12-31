import IK.BoardGrid
namespace IK.Rank.Board
open Tile F Select IPC Carry Grid
variable {γ : Type} [DecidableEq γ] {m d n i j r : Nat} {x : W}

abbrev Run (B : Square γ) (m d) := Pre (B.game (N m d)) (dim m d)
def order (B : Square γ) (m d) : Join.Order (Option (Run B m d)) :=
  Join.rooted ⟨Pre.le,Pre.refl,fun a b => Pre.trans a b⟩
variable (B : Square γ)
def written (m d) (x : W) (p : Run B m d) (k : Nat) (u : Bool) :=
  ∃ i, i < size (dim m d) ∧ sample B m d i x ∧ ∃ a, (i,u,a) ∈ p.h ∧ B.tiles.idxOf a = k
def copy (m d) : A → W × Option (Run B m d) → Prop
 | .pub a,(x,_) => (space m d).V (.pub a) x
 | .old (.pub (.bit k b)),(x,some p) => written B m d x p k b
 | .mark .start,(x,q) => x ≠ orig ∨ q ≠ none
 | .mark .active,(_,q) => q ≠ none
 | .mark .spent,(x,_) => x ≠ orig
 | .mark .done,(_,some p) => p.k = size (dim m d)
 | _,_ => False

def tree (m d : Nat) : Model A where
  W := W × Option (Run B m d)
  V := copy B m d
  le x y := Grid.le x.1 y.1 ∧ (order B m d).le x.2 y.2
  R _ _ := False
  refl _ := ⟨(grid m).refl _,(order _ _ _).refl _⟩
  trans l r := ⟨(grid m).trans l.1 r.1,(order _ _ _).trans l.2 r.2⟩
  forth e := e.elim
  back e := e.elim
  mono := by
    rintro a ⟨x,p⟩ ⟨y,q⟩ ⟨e,g⟩ t
    have ne : p ≠ none → q ≠ none := by
      rintro u rfl; cases p; exact u rfl; contradiction
    have nz : x ≠ orig → y ≠ orig := (grid m).mono (p:=start) e
    cases a with
    | pub a => exact (space m d).mono (p:=.pub a) e t
    | old a =>
      cases a with
      | old | mark => exact False.elim t
      | pub a =>
        cases a with
        | bit k u =>
          rcases p with _|p <;> rcases q with _|q <;> try contradiction
          obtain ⟨i,a,r,j,b,l⟩ := t
          exact ⟨i,a,(U B m d (space m d)).persist _ e r,j,(show p.le q from g).2 b,l⟩
        | _ => exact False.elim t
    | mark a =>
      cases a with
      | active => exact ne t
      | start => exact Or.imp nz ne t
      | spent => exact nz t
      | done =>
        rcases p with _|p <;> rcases q with _|q <;> try contradiction
        have h : p.le q := g
        exact Nat.le_antisymm q.small (Nat.le_trans (Nat.le_of_eq (Eq.symm t)) h.1)
      | _ => exact False.elim t

def projection (m d) : Span (tree B m d) (space m d) where
  rel y x := y.1 = x
  forth := by rintro x _ u rfl g; exact ⟨_,rfl,g.1⟩
  back := by rintro x _ v rfl g; exact ⟨(v,x.2),rfl,g,(order _ _ _).refl _⟩

theorem transfer (p : Option (Run B m d)) (x : W) (r i) :
    (tree B m d).sat (addr m r i) (x,p) ↔ (space m d).sat (addr m r i) x := by
  apply (projection B m d).preserve _ (show (projection B m d).rel (x,p) x from rfl)
    (addr_pure ..) (addr_vars ..)
  rintro ⟨y,q⟩ _ rfl a ha
  have t := public_names ha
  cases a <;> first | exact Iff.rfl | simp [up] at t
  have h := congrArg (fun a : A => sizeOf a) t
  simp at h

theorem regular (m d) : Good (tree B m d) (orig,none) m (d+1) start := by
  have g := ok m d
  constructor
  · rintro ⟨x,_|p⟩
    · change (x ≠ orig ∨ none ≠ (none : Option (Run B m d))) ↔ _
      simp
      exact not_congr ⟨fun h => by rw [h],fun h => congrArg Prod.fst h⟩
    · exact iff_of_true (.inr (by simp)) (fun e => Option.noConfusion (congrArg Prod.snd e))
  · rintro r a ⟨x,p⟩ e b
    obtain ⟨i,j,t⟩ := g.total r a x e.1 b
    exact ⟨i,j,(transfer ..).mpr t⟩
  · intro r a i b
    obtain ⟨y,e,t,v⟩ := g.dense r a i b
    exact ⟨(y,none),⟨e,trivial⟩,t,(transfer ..).mpr v⟩
  · rintro r a ⟨x,p⟩ e t i b j c v w
    exact g.single r a x e.1 t i b j c ((transfer ..).mp v) ((transfer ..).mp w)

theorem lifted (p : Option (Run B m d)) (x : W) (k i) :
    (tree B m d).sat (coord m d k i) (x,p) ↔ (space m d).sat (coord m d k i) x := by
  rw [coord_iff,coord_iff]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  rw [on_iff,on_iff]
  constructor
  · intro f y e g v
    exact f (y,p) ⟨e,(order B m d).refl p⟩ g ((transfer ..).mpr v)
  · rintro f ⟨y,q⟩ e g v
    exact f y e.1 g ((transfer ..).mp v)

theorem sync (p : Option (Run B m d)) (x : W) (a : i < size (dim m d)) :
    (U B m d (tree B m d)).sat (code (dim m d) i) (x,p) ↔ sample B m d i x := by
  have t := decode (M:=tree B m d) (x:=(x,p)) B (halves a).1 (hi (N m d) i)
  have f := decode (M:=space m d) (x:=x) B (halves a).1 (hi (N m d) i)
  rw [unpack,lifted,lifted] at t
  rw [unpack] at f
  exact t.trans f.symm

theorem number {a b : γ} {l : List γ} (t : a ∈ l) (e : l.idxOf a = l.idxOf b) : a = b := by
  induction l with
  | nil => contradiction
  | cons c l ih =>
    rw [List.idxOf_cons,List.idxOf_cons] at e
    by_cases v : c = a
    · subst c; by_cases q : a = b
      · exact q
      · simp [beq_eq_false_iff_ne.mpr q] at e
    · by_cases q : c = b
      · simp [beq_eq_false_iff_ne.mpr v,beq_iff_eq.mpr q] at e
      · apply ih ((List.mem_cons.mp t).resolve_left (Ne.symm v))
        simpa [beq_eq_false_iff_ne.mpr v,beq_eq_false_iff_ne.mpr q] using e

theorem record (p : Run B m d) (i) (b : i < size (dim m d)) (u v) :
    (U B m d (tree B m d)).sat ((Q B m d).commit i u v) (orig,some p) ↔
      (i,u,v) ∈ p.h := by
  constructor
  · intro h
    obtain ⟨y,e,t,w⟩ := dense B b
    have r := h (y,some p) ⟨e,p.refl⟩ ⟨t.1,(sync B _ _ b).mpr w⟩
    obtain ⟨j,c,f,a,l,k⟩ := r.resolve_left t.2
    have q := single B t b c w f
    subst j
    obtain ⟨⟨u',a'⟩,m',l'⟩ := p.total i (p.past _ l)
    have z := p.single i _ _ l' l
    cases z
    rwa [← number (l:=B.tiles) m' k]
  · rintro l ⟨x,_|q⟩ e f
    · exact False.elim e.2
    · have r : p.le q := e.2
      exact .inr ⟨i,b,(sync B _ _ b).mp f.2,v,r.2 l,rfl⟩

def ready (m d : Nat) :
    Stage (B.game (N m d)) (dim m d) (U B m d (tree B m d)) (orig,none) where
  atP p := (orig,some p)
  above _ := ⟨(grid m).refl _,trivial⟩
  mono _ _ e := ⟨(grid m).refl _,e⟩
  idle f := f rfl
  running _ := by change some _ ≠ none; simp
  live _ f := f rfl
  ended _ := Iff.rfl
  fresh := by
    intro y _ f
    exact Classical.byContradiction fun z => f (((regular B m d).fresh y).mpr z)
  genuine := by
    rintro ⟨x,_|p⟩ l f h
    · exact (h.elim (fun v => v rfl) id).elim
    · have e : x = orig := Classical.byContradiction fun z => f z
      subst x; exact ⟨p,rfl⟩
  record := record B
end IK.Rank.Board
