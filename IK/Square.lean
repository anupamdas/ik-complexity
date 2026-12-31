import IK.Windows
/-! Definition 4.1 at depth one. Encode the two coordinate pairs
by a single 4m-bit selector. Only the finite letter tables are enumerated. -/
namespace IK.Tile
open Profiles
variable {γ : Type} {m i j : Nat}

structure Square (γ : Type) where
  tiles : List γ
  horizontal : List (Letter γ × Letter γ)
  vertical : List (Letter γ × Letter γ)
  initial : List (Letter γ)
  final : List (Letter γ)
deriving Repr

namespace Square
variable (B : Square γ)
abbrev Entry (γ : Type) := Nat × Letter γ
abbrev History (γ : Type) := List (Entry γ)

def legalPair (m : Nat) (r s : Entry γ) : Prop :=
  (lo m s.1 = lo m r.1 + 1 → hi m r.1 = hi m s.1 → (r.2,s.2) ∈ B.horizontal) ∧
  (lo m r.1 = lo m s.1 → hi m s.1 = hi m r.1 + 1 → (r.2,s.2) ∈ B.vertical) ∧
  (lo m r.1 = 0 → hi m r.1 = 0 → r.2 ∈ B.initial) ∧
  (lo m r.1 = size m-1 → hi m r.1 = size m-1 → r.2 ∈ B.final)

/-- At each index the request precedes the response. A history is
recorded in reverse order. Universal quantification includes r = s,
so both corner conditions apply even to a singleton board. -/
def playFrom (m : Nat) : List Nat → History γ → Prop
 | [],h => ∀ r ∈ h, ∀ s ∈ h, B.legalPair m r s
 | i::l,h => ∀ u, ∃ t ∈ B.tiles, playFrom m l ((i,u,t)::h)

def wins (m : Nat) := B.playFrom m (List.range (size m * size m)) []

def letters := cross Prod.mk [false,true] B.tiles
def pairs := cross Prod.mk B.letters B.letters

def family (g : Cond) (allowed : Letter γ × Letter γ → Bool) : List (Ban γ) :=
  (B.pairs.filter fun t => !(allowed t)).map (Prod.mk g)

theorem family_iff (g : Cond) (f : Letter γ × Letter γ → Bool) (z : Ban γ) :
    z ∈ B.family g f ↔ z.1 = g ∧ z.2 ∈ B.pairs ∧ f z.2 = false := by
  rcases z with ⟨q,t⟩
  simp [family]
  rw [and_comm,eq_comm (a:=g)]

variable [DecidableEq γ]
def game (m : Nat) : Game γ :=
  ⟨B.tiles,
    B.family (Cond.horizontal m) (fun t => decide (t ∈ B.horizontal)) ++
    B.family (Cond.vertical m) (fun t => decide (t ∈ B.vertical)) ++
    B.family (Cond.constBits false false (m+m)) (fun t => decide (t.1 ∈ B.initial)) ++
    B.family (Cond.constBits false true (m+m)) (fun t => decide (t.1 ∈ B.final))⟩

theorem forbidden (m) (z : Ban γ) :
    z ∈ (B.game m).bans ↔ z.2 ∈ B.pairs ∧
      ((z.1 = Cond.horizontal m ∧ z.2 ∉ B.horizontal) ∨
       (z.1 = Cond.vertical m ∧ z.2 ∉ B.vertical) ∨
       (z.1 = Cond.constBits false false (m+m) ∧ z.2.1 ∉ B.initial) ∨
       (z.1 = Cond.constBits false true (m+m) ∧ z.2.1 ∉ B.final)) := by
  simp only [game,List.mem_append,family_iff,decide_eq_false_iff_not]
  simp only [or_assoc,and_left_comm, and_or_left]

theorem bans_count (m) :
    (B.game m).bans.length ≤ 4*((2*B.tiles.length)*(2*B.tiles.length)) := by
  have bound (g f) : (B.family g f).length ≤ (2*B.tiles.length)*(2*B.tiles.length) := by
    rw [family,List.length_map]
    apply Nat.le_trans (List.length_filter_le _ _)
    simp [pairs,letters,cross_length]
  unfold game
  simp only [List.length_append]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bound ..) (bound ..))
    (bound ..)) (bound ..)) (by omega)

theorem cap (m) : Capped (B.game m) (64*m+34) := by
  intro t u
  obtain ⟨_,w⟩ := (B.forbidden m t).mp u
  rcases w with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩|⟨a,_⟩ <;> rw [a]
  · exact (Cond.table_cost m).1
  · exact (Cond.table_cost m).2
  · exact Nat.le_trans (Cond.amount_const ..) (by omega)
  · exact Nat.le_trans (Cond.amount_const ..) (by omega)

def legalEntry (m : Nat) (r : Entry γ) := r.1 < size (m+m) ∧ r.2.2 ∈ B.tiles

theorem tables (h : 0 < m) (r s : Entry γ) (a : B.legalEntry m r) (b : B.legalEntry m s) :
    B.legalPair m r s ↔
      ∀ z ∈ (B.game m).bans, Cond.holds r.1 s.1 z.1 →
        z.2.1 = r.2 → z.2.2 = s.2 → False := by
  have pair : (r.2,s.2) ∈ B.pairs := by
    have l (u : Bool) : u ∈ [false,true] := by cases u <;> simp
    exact cross_mem Prod.mk (cross_mem Prod.mk (l r.2.1) a.2) (cross_mem Prod.mk (l s.2.1) b.2)
  have hor := Cond.horizontal_iff h a.1 b.1
  have ver := Cond.vertical_iff h a.1 b.1
  have init : Cond.holds r.1 s.1 (Cond.constBits false false (m+m)) ↔
      lo m r.1 = 0 ∧ hi m r.1 = 0 := (Cond.const_iff _ _ a.1 b.1).trans (first_iff ..)
  have fin : Cond.holds r.1 s.1 (Cond.constBits false true (m+m)) ↔
      lo m r.1 = size m-1 ∧ hi m r.1 = size m-1 :=
    (Cond.const_iff _ _ a.1 b.1).trans (last_iff ..)
  constructor
  · rintro ⟨p,q,u,v⟩ ⟨g,i,j⟩ e k eq eq'
    change i = r.2 at eq
    change j = s.2 at eq'
    subst i j
    obtain ⟨_,z⟩ := (B.forbidden ..).mp e
    change Cond.holds r.1 s.1 g at k
    simp only at z
    rcases z with ⟨rfl,t⟩|⟨rfl,t⟩|⟨rfl,t⟩|⟨rfl,t⟩
    · exact t (p (hor.mp k).1 (hor.mp k).2)
    · exact t (q (ver.mp k).1 (ver.mp k).2)
    · exact t (u (init.mp k).1 (init.mp k).2)
    · exact t (v (fin.mp k).1 (fin.mp k).2)
  · intro p
    have notBan (g) (q : Cond.holds r.1 s.1 g) (k : (g,r.2,s.2) ∈ (B.game m).bans) :=
      p _ k q rfl rfl
    refine ⟨?_,?_,?_,?_⟩ <;> intro k l <;> apply Classical.byContradiction <;> intro t
    · exact notBan _ (hor.mpr ⟨k,l⟩) ((B.forbidden ..).mpr ⟨pair,.inl ⟨rfl,t⟩⟩)
    · exact notBan _ (ver.mpr ⟨k,l⟩) ((B.forbidden ..).mpr ⟨pair,.inr (.inl ⟨rfl,t⟩)⟩)
    · exact notBan _ (init.mpr ⟨k,l⟩) ((B.forbidden ..).mpr ⟨pair,.inr (.inr (.inl ⟨rfl,t⟩))⟩)
    · exact notBan _ (fin.mpr ⟨k,l⟩) ((B.forbidden ..).mpr ⟨pair,.inr (.inr (.inr ⟨rfl,t⟩))⟩)

theorem win_iff (h : 0 < m) : B.wins m ↔ win (B.game m) (m+m) := by
  have go (l : List Nat) (a : ∀ i ∈ l, i < size (m+m))
      (his : History γ) (b : ∀ t ∈ his, B.legalEntry m t) :
      B.playFrom m l his ↔
        (board (B.game m) (m+m)).Wins (payoff (B.game m)) l his := by
    induction l generalizing his with
    | nil =>
      exact ⟨fun g r u s v => (B.tables h r s (b _ u) (b _ v)).mp (g r u s v),
        fun g r u s v => (B.tables h r s (b _ u) (b _ v)).mpr (g r u s v)⟩
    | cons i l ih =>
      have step (u) (t) (e : t ∈ B.tiles) :=
        ih (fun _ z => a _ (List.mem_cons_of_mem _ z)) ((i,u,t)::his)
          (by
            intro r j
            rcases List.mem_cons.mp j with rfl|g
            · exact ⟨a i List.mem_cons_self,e⟩
            · exact b _ g)
      constructor
      · intro w u
        obtain ⟨t,e,v⟩ := w u
        exact ⟨t,e,(step u t e).mp v⟩
      · intro w u
        obtain ⟨t,e,v⟩ := w u
        exact ⟨t,e,(step u t e).mpr v⟩
  unfold wins win
  rw [show size m * size m = size (m+m) from (Nat.pow_add ..).symm]
  exact go _ (fun _ u => List.mem_range.mp u) _ (by simp)

def reduce (m : Nat) := formula (B.game m) (m+m)
theorem reduction (h : 0 < m) : (¬Valid .k (B.reduce m)) ↔ B.wins m :=
  (correct (B.game m) (by omega)).trans (B.win_iff h).symm

theorem size_bound (m) :
    (B.reduce m).md = 1 ∧ (B.reduce m).len ≤
      11 * templateCost (m+m) B.tiles.length (4*((2*B.tiles.length)*(2*B.tiles.length)))
        (64*m+34) + 52*(m+m)+30 := by
  obtain ⟨e,g⟩ := depth_size (m+m) (B.cap m)
  refine ⟨e,Nat.le_trans g ?_⟩
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  unfold templateCost
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (B.bans_count m)) _) _

theorem lower (h : 0 < m) (M : Model (Select.Var (Flag γ))) (x : M.W)
    (f : ¬ M.sat (B.reduce m) x) :
    B.wins m ∧ ∃ l : List M.W, l.length = 2^(size m * size m) ∧ l.Pairwise (Play.Inc M) ∧
      ∀ y ∈ l, M.le x y := by
  obtain ⟨g,l,t⟩ := countermodel (G:=B.game m) (m:=m+m) (by omega) M x f
  rw [show size m * size m = 2^(m+m) from (Nat.pow_add ..).symm]
  exact ⟨(B.win_iff h).mpr g,l,t⟩
end Square
end IK.Tile
