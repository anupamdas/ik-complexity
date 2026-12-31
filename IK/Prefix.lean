import IK.Generation
import IK.Decision
/-! An unconditional exponential antichain family at rank zero.
The alphabet is Boolean. Worlds store an arbitrary total extension
of each finite prefix. The unused suffix is invisible to forcing. -/
namespace IK.Prefix
open F Play
abbrev Letters := Nat × Bool
abbrev Stream := Nat → Bool
abbrev Node := Nat × Stream
def tree : Model Letters where
  W := Node
  le x y := x.1 ≤ y.1 ∧ ∀ i, i < x.1 → x.2 i = y.2 i
  R _ _ := False
  V p x := p.1 < x.1 ∧ x.2 p.1 = p.2
  refl _ := ⟨Nat.le_refl _,fun _ _ => rfl⟩
  trans s t := ⟨Nat.le_trans s.1 t.1,fun i h =>
    (s.2 i h).trans (t.2 i (Nat.lt_of_lt_of_le h s.1))⟩
  forth h := False.elim h
  back h := False.elim h
  mono l v := ⟨Nat.lt_of_lt_of_le v.1 l.1,(l.2 _ v.1).symm.trans v.2⟩

def G : Play Letters Nat Unit where
  start := disj (atom (0,false)) (atom (0,true))
  active := top
  spent := bot
  done := top
  tiles := [()]
  commit e u _ := atom (e,u)

def rules (i : Nat) : List Nat → F Letters
  | l => conj (G.step i false l)
     (conj (G.step i true l) (G.forbid i false true () ()))
def allRules : List Nat → F Letters
  | [] => top
  | i::l => conj (rules i l) (allRules l)
def query (n : Nat) := impl (conj (G.beginAt 0) (allRules (List.range (n+1)))) G.start

theorem schedule (M : Model Letters) (w : M.W) (l : List Nat) :
    M.sat (allRules l) w ↔ G.Schedule M w l := by
  induction l with
  | nil => exact iff_of_true M.always trivial
  | cons i l ih =>
    rw [allRules,Model.sat,ih,Play.Schedule]
    constructor
    · rintro ⟨p,h⟩
      exact ⟨fun u => by cases u; exact p.1; exact p.2.1,fun _ _ _ _ => p.2.2,h⟩
    · rintro ⟨p,q,h⟩
      exact ⟨⟨p false,p true,q () (by simp [G]) () (by simp [G])⟩,h⟩

theorem committed (x : Node) (i : Nat) (u : Bool) :
    tree.sat (G.respond i u) x ↔ i < x.1 ∧ x.2 i = u := by
  change (_ ∨ False) ↔ _
  exact ⟨fun h => h.resolve_right id,Or.inl⟩
theorem filled (x : Node) (i : Nat) :
    tree.sat (G.filled i) x ↔ i < x.1 := by
  rw [Play.filled,Model.sat,committed,committed]
  cases x.2 i <;> simp

theorem choose (x : Node) (i : Nat) (u : Bool) (h : x.1 ≤ i) :
    ∃ y : Node, tree.le x y ∧ tree.sat (G.respond i u) y ∧ y.1 = i+1 := by
  let y : Node := (i+1,fun j => if j = i then u else x.2 j)
  refine ⟨y,⟨by change x.1 ≤ i+1; omega,?_⟩,(committed y i u).mpr
    ⟨Nat.lt_succ_self _,by simp [y]⟩,rfl⟩
  intro j l
  simp [y,show j ≠ i by omega]

theorem steps (x : Node) (i k : Nat) (u : Bool) :
    tree.sat (G.step i u (List.range' (i+1) k)) x := by
  intro _ _ _ v _ h
  apply Or.inr
  apply (filled v i).mpr
  by_cases a : i < v.1
  · exact a
  obtain ⟨y,l,p,q⟩ := choose v i u (Nat.le_of_not_gt a)
  cases k with
  | zero => exact False.elim (h y l ⟨p,tree.always⟩)
  | succ k =>
    rw [List.range'_succ] at h
    have e := Or.resolve_left (h y l p) (fun z => z)
    have f := (filled y (i+1)).mp e
    omega

theorem rules_ok (x : Node) (k i : Nat) :
    tree.sat (allRules (List.range' i k)) x := by
  induction k generalizing i with
  | zero => exact tree.always
  | succ k ih =>
    rw [List.range'_succ]
    refine ⟨⟨steps x i k false,steps x i k true,?_⟩,ih (i+1)⟩
    intro y _ h
    have p : y.2 i = false := h.2.1.2
    have q : y.2 i = true := h.2.2.2
    exact Bool.false_ne_true (p.symm.trans q)

theorem nonvalid (n : Nat) : ¬ Valid .k (query n) := by
  let x : Node := (0,fun _ => false)
  have st : tree.sat (G.beginAt 0) x := by
    intro y _ h
    have f := Or.resolve_left (h y (tree.refl y) tree.always) (fun p => p)
    rcases f with p|p
    · exact .inl ((committed y _ _).mp p)
    · exact .inr ((committed y _ _).mp p)
  intro h
  have t := h tree trivial x x (tree.refl x)
    ⟨st,by rw [List.range_eq_range']; exact rules_ok x _ _⟩
  exact Or.elim t (fun p => Nat.not_lt_zero _ p.1) (fun p => Nat.not_lt_zero _ p.1)

theorem lower (n : Nat) (M : Model Letters) (x : M.W) (bad : ¬ M.sat (query n) x) :
    ∃ l : List M.W, l.length = 2^(n+1) ∧ l.Pairwise (Inc M) := by
  obtain ⟨w,_,h,t⟩ := fail_imp bad
  have s := (schedule M w _).mp h.2
  rw [List.range_eq_range',List.range'_succ] at s
  obtain ⟨_,l,c,i⟩ := G.prepared (fun _ => True) _ _ h.1 t s
    (fun _ _ _ _ _ => trivial)
  exact ⟨l,by rw [List.length_range'] at c; exact c,i⟩

theorem linear (n : Nat) : (query n).md = 0 ∧ (query n).len ≤ 100*(n+1)+30 := by
  have q (l : List Nat) : (allRules l).md = 0 ∧ (allRules l).len ≤ 100*l.length+3 := by
    induction l with
    | nil => exact ⟨rfl,by decide⟩
    | cons i l ih =>
      have t : (rules i l).md = 0 ∧ (rules i l).len ≤ 99 := by
        cases l <;> exact ⟨rfl,by apply of_decide_eq_true; rfl⟩
      simp only [allRules,md,len,List.length_cons]
      omega
  have h := q (List.range (n+1))
  rw [List.length_range] at h
  change max (max 0 (allRules (List.range (n+1))).md) 0 = 0 ∧ _
  have g : (G.beginAt 0).len ≤ 20 := by decide
  have b : G.start.len = 3 := rfl
  simp only [query,len,b]
  omega
end IK.Prefix
