import IK.TransduceBoard
import IK.SelectorPrintLists
/-!
Raw games with arbitrary binary tile names. Input lists may contain
duplicates, since all five tests of table entries are by membership.
Injectively naming the tiles preserves the entire alternating game,
including the order of the two moves at each cell.
-/
namespace IK.GridCode
open Resource Tile Tile.Square Profiles
open Resource.Stack (Word)

def Admissible {γ : Type} (S : Square γ) :=
  S.tiles ≠ [] ∧ S.horizontal ⊆ S.pairs ∧ S.vertical ⊆ S.pairs ∧
  S.initial ⊆ S.letters ∧ S.final ⊆ S.letters

variable {γ : Type} (c : γ → Word)
def letter (p : Letter γ) : Letter Word := (p.1,c p.2)
def duo (p : Letter γ × Letter γ) := (letter c p.1,letter c p.2)
def entry (p : Entry γ) : Entry Word := (p.1,letter c p.2)

def rename (S : Square γ) : Square Word :=
  ⟨S.tiles.map c,S.horizontal.map (duo c),S.vertical.map (duo c),
    S.initial.map (letter c),S.final.map (letter c)⟩

theorem in_letters (S : Square γ) (p : Letter γ) (e : p ∈ S.letters) :
    letter c p ∈ (rename c S).letters :=
  cross_mem Prod.mk (Machine.Local.uncross e).1
    (List.mem_map_of_mem (Machine.Local.uncross e).2)

theorem in_pairs (S : Square γ) (p : Letter γ × Letter γ) (e : p ∈ S.pairs) :
    duo c p ∈ (rename c S).pairs :=
  cross_mem Prod.mk (in_letters c S _ (Machine.Local.uncross e).1)
    (in_letters c S _ (Machine.Local.uncross e).2)

theorem admissible {S : Square γ} (t : Admissible S) : Admissible (rename c S) := by
  obtain ⟨n,h,v,i,f⟩ := t
  refine ⟨by simpa [rename] using n,?_,?_,?_,?_⟩
  · intro p e; obtain ⟨q,a,rfl⟩ := List.mem_map.mp e
    exact in_pairs c S q (h a)
  · intro p e; obtain ⟨q,a,rfl⟩ := List.mem_map.mp e
    exact in_pairs c S q (v a)
  · intro p e; obtain ⟨q,a,rfl⟩ := List.mem_map.mp e
    exact in_letters c S q (i a)
  · intro p e; obtain ⟨q,a,rfl⟩ := List.mem_map.mp e
    exact in_letters c S q (f a)

theorem mapped {α β} {f : α → β} (inj : ∀ a b, f a = f b → a = b)
    {x : α} {l : List α} : f x ∈ l.map f ↔ x ∈ l := by
  constructor
  · intro h
    obtain ⟨y,e,q⟩ := List.mem_map.mp h
    rwa [← inj y x q]
  · exact List.mem_map_of_mem

variable {c} (inj : ∀ a b, c a = c b → a = b) (S : Square γ) (m : Nat)
include inj

theorem letters_inj (a b) : letter c a = letter c b → a = b := by
  intro t
  have u := congrArg Prod.fst t
  have v := congrArg Prod.snd t
  exact Prod.ext u (inj _ _ v)
theorem pairs_inj (a b) : duo c a = duo c b → a = b := by
  intro t
  exact Prod.ext (letters_inj inj _ _ (congrArg Prod.fst t))
    (letters_inj inj _ _ (congrArg Prod.snd t))

theorem legal (r s : Entry γ) :
    (rename c S).legalPair m (entry c r) (entry c s) ↔ S.legalPair m r s := by
  have P (l : List (Letter γ × Letter γ)) :
      (letter c r.2,letter c s.2) ∈ l.map (duo c) ↔ (r.2,s.2) ∈ l :=
    mapped (pairs_inj inj) (x:=(r.2,s.2))
  simp only [legalPair,rename,entry,P,mapped (letters_inj inj)]

theorem play (l : List Nat) (h : History γ) :
    (rename c S).playFrom m l (h.map (entry c)) ↔ S.playFrom m l h := by
  induction l generalizing h with
  | nil =>
    simp only [playFrom,List.forall_mem_map,legal inj]
  | cons i l ih =>
    rw [playFrom,playFrom]
    constructor
    · intro p u
      obtain ⟨t,a,b⟩ := p u
      obtain ⟨y,e,rfl⟩ := List.mem_map.mp a
      exact ⟨y,e,(ih ((i,u,y)::h)).mp b⟩
    · intro p u
      obtain ⟨t,a,b⟩ := p u
      exact ⟨c t,List.mem_map_of_mem a,(ih ((i,u,t)::h)).mpr b⟩

theorem wins : (rename c S).wins m ↔ S.wins m :=
  play inj S m _ []

omit inj in
theorem grid_admissible {σ} [DecidableEq σ] (M : Machine.Local σ)
    (h : (Machine.Midpoint.grid M).tiles ≠ []) : Admissible (Machine.Midpoint.grid M) := by
  refine ⟨h,?_,?_,?_,?_⟩
  all_goals
    simp only [Machine.Midpoint.grid,Square.pairs,Square.letters,Machine.Midpoint.pairs,
      Machine.Midpoint.letters,Machine.bits]
    exact fun _ e => (List.mem_filter.mp e).1

omit inj in
theorem board_admissible {Q σ : Type} [DecidableEq Q] [DecidableEq σ]
    (D : Device Q σ) (v) (w) : Admissible (D.board v w) :=
  grid_admissible ((D.chosen v).pad.localize (w.map D.code)) (D.table v w).1
end IK.GridCode
