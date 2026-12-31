import IK.MachineRows
/-! Restoring arbitrary challenges away from the first column.
The hypotheses are consequences of the explicit local tables. -/
namespace IK.Machine
open Tile Tile.Square
variable {γ : Type} {m k n : Nat} {B : Square γ} {p r : Row γ}

structure Insensitive (B : Square γ) : Prop where
  hor : ∀ a b c d : Letter γ, (a,b) ∈ B.horizontal →
    a.2 = c.2 → b.2 = d.2 → (a.1 = c.1 ∨ ∃ u, (u,a) ∈ B.horizontal) →
      (c,d) ∈ B.horizontal
  ver : ∀ a b c d : Letter γ, (a,b) ∈ B.vertical → a.2 = c.2 → b.2 = d.2 →
      (c,d) ∈ B.vertical
  fin : ∀ a b : Letter γ, a ∈ B.final → a.2 = b.2 → b ∈ B.final

structure Before (m k : Nat) (p : Row γ) (a : Entry γ) : Prop where
  small : hi m a.1 < k
  agrees : hi m a.1 + 1 = k → (p (lo m a.1)).2 = a.2.2
structure Here (m k : Nat) (r : Row γ) (a : Entry γ) : Prop where
  row : hi m a.1 = k
  tile : (r (lo m a.1)).2 = a.2.2
  left : lo m a.1 = 0 → (r (lo m a.1)).1 = a.2.1

theorem add_coherent (s : Insensitive B) {h : History γ}
    (c : Coherent B m h) (o : ∀ a ∈ h, Before m k p a)
    (t : Whole B m k r) (v : 0 < k → Follows B m p r)
    {g : History γ} (part : ∀ a ∈ g, a ∈ h ∨ Here m k r a) :
    Coherent B m g := by
  intro a u b z
  have sm (i) : lo m i < size m := Nat.mod_lt _ (pos _)
  have old (u : a ∈ h) := c a u a u
  have ends (i : Here m k r a) :
      (lo m a.1 = 0 → hi m a.1 = 0 → a.2 ∈ B.initial) ∧
      (lo m a.1 = size m - 1 → hi m a.1 = size m - 1 → a.2 ∈ B.final) := by
    constructor
    · intro l d
      have e : r (lo m a.1) = a.2 := Prod.ext (i.left l) i.tile
      rw [← e,l]; exact t.init (i.row.symm.trans d)
    · intro l d
      exact s.fin _ _ (t.final (i.row.symm.trans d)) (by rw [← l]; exact i.tile)
  rcases part a u with f|f <;> rcases part b z with j|j
  · exact c a f b j
  · refine ⟨?_,?_,(old f).2.2⟩
    · intro _ d
      have := (o _ f).small
      have := j.row; omega
    · intro l d
      have e := d.symm.trans j.row
      apply s.ver _ _ _ _ (v (by omega) _ (sm a.1)) ((o _ f).agrees e)
      rw [l]; exact j.tile
  · have := (o _ j).small
    have := f.row
    exact ⟨fun _ _ => by omega,fun _ _ => by omega,ends f⟩
  · refine ⟨?_,?_,ends f⟩
    · intro l _
      have e : lo m a.1 + 1 < size m := by rw [← l]; exact sm _
      apply s.hor _ _ _ _ (t.adj _ e) f.tile (by rw [← l]; exact j.tile)
      by_cases d : lo m a.1 = 0
      · exact .inl (f.left d)
      · have q : lo m a.1 - 1 + 1 = lo m a.1 := by omega
        have b := t.adj (lo m a.1 - 1) (by rw [q]; exact sm _)
        rw [q] at b
        exact .inr ⟨_,b⟩
    · intro _ d
      have := f.row
      have := j.row; omega

theorem place (a : i < size m) (q : i = 0 → (r i).1 = u) :
    Here m k r (pack m i k,u,(r i).2) := by
  refine ⟨hi_pack a _,?_,?_⟩
  · simp [lo_pack a]
  · simp only [lo_pack a]; exact q

theorem sendTail {h : History γ} {l : List Nat} (i k n : Nat)
    (a : 0 < i) (e : i+n = size m) (t : Whole B m k r)
    (f : ∀ g : History γ, (∀ a ∈ g, a ∈ h ∨ Here m k r a) → B.playFrom m l g) :
    B.playFrom m (List.range' (pack m i k) n ++ l) h := by
  induction n generalizing i h with
  | zero =>
    rw [List.range'_zero,List.nil_append]
    exact f h (fun _ z => .inl z)
  | succ n ih =>
    rw [List.range'_succ,List.cons_append]
    intro u
    refine ⟨(r i).2,t.tile i (by omega),
      ih (i+1) (by omega) (by omega) ?_⟩
    intro g b
    apply f
    intro x z
    rcases b x z with v|v
    · rcases List.mem_cons.mp v with rfl|d
      · exact .inr (place (by omega) (by omega))
      · exact .inl d
    · exact .inr v

theorem play_of_runs {h : History γ} (s : Insensitive B) (d : k+n = size m)
    (o : ∀ a ∈ h, Before m k p a) (c : Coherent B m h)
    (t : Runs B m k n p) :
    B.playFrom m (List.range' (size m*k) (size m*n)) h := by
  induction n generalizing k p h with
  | zero => rw [Nat.mul_zero,List.range'_zero]; exact c
  | succ n ih =>
    rw [blocks]
    have b := pos m
    have e : List.range' (pack m 0 k) (size m) =
        pack m 0 k :: List.range' (pack m 1 k) (size m-1) := by
      conv => lhs; arg 2; rw [← Nat.sub_add_cancel b]
      rw [List.range'_succ]; rfl
    rw [e,List.cons_append]
    intro u
    obtain ⟨r,j,a,v,w⟩ := t u
    refine ⟨(r 0).2,a.tile _ b,sendTail 1 k _ (by omega) (by omega) a ?_⟩
    intro g q
    have part : ∀ z ∈ g, z ∈ h ∨ Here m k r z := by
      intro z f
      rcases q z f with l|l
      · rcases List.mem_cons.mp l with rfl|l
        · exact .inr (place b (fun _ => j))
        · exact .inl l
      · exact .inr l
    apply ih (by omega) _ (add_coherent s c o a v part) w
    intro z f
    rcases part z f with l|l
    · have := (o z l).small
      exact ⟨by omega,fun _ => by omega⟩
    · have := l.row
      exact ⟨by omega,fun _ => l.tile⟩

theorem equivalence (p : Row γ) (s : Insensitive B) : B.wins m ↔ Runs B m 0 (size m) p := by
  refine ⟨runs p,fun t => ?_⟩
  rw [wins,List.range_eq_range']
  exact play_of_runs s (Nat.zero_add _) (by simp) (by intro a e; contradiction) t
end IK.Machine
