import IK.Square
/-! An online two-track selector. The universal bit is the old
digit. The response is the incoming carry. Reading their exclusive
or gives the next word. An outgoing carry at the last digit detects
wraparound. Only two guarded tables are needed. -/
namespace IK.Carry
open Tile Select
variable {m w i j : Nat}

def c (w : Nat) : Nat → Bool
  | 0 => true
  | i+1 => w.testBit i && c w i

def digit (w i : Nat) : Letter Bool := (w.testBit i,c w i)

theorem low_eq {v : Nat} (h : ∀ k, k < i → w.testBit k = v.testBit k) :
    c w i = c v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [c,c,h i (by omega),ih (fun k a => h k (by omega))]

theorem ones (w i) : c w i = true ↔ ∀ k, k < i → w.testBit k = true := by
  induction i with
  | zero => simp [c]
  | succ i ih =>
    rw [c,Bool.and_eq_true,ih]
    exact ⟨fun ⟨u,v⟩ k a => if e : k = i then e.symm ▸ u else v k (by omega),
      fun r => ⟨r i (by omega),fun k l => r k (by omega)⟩⟩

theorem wrap (a : w < 2^i) : c w i = true ↔ w = 2^i-1 := by
  rw [ones]
  constructor
  · intro u
    apply Binary.bit_eq a (by have := Nat.two_pow_pos i; omega)
    intro k b
    simp [Nat.testBit_two_pow_sub_one,b,u k b]
  · rintro rfl k b
    simp [Nat.testBit_two_pow_sub_one,b]

theorem shift (w i : Nat) : c w (i+1) = (w.testBit 0 && c (w/2) i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [c,ih,Nat.testBit_succ,c]
    cases w.testBit 0 <;> simp

def next (p : Letter Bool) := xor p.1 p.2
def out (p : Letter Bool) := p.1 && p.2

theorem successor (w i) : next (digit w i) = (w+1).testBit i := by
  simp only [next,digit]
  induction i generalizing w with
  | zero =>
    by_cases h : w%2 = 1
    · simp [c,Nat.testBit_zero,h,show (w+1)%2 = 0 by omega]
    · simp [c,Nat.testBit_zero,h,show (w+1)%2 = 1 by omega]
  | succ i ih =>
    rw [shift,Nat.testBit_succ,Nat.testBit_succ]
    by_cases h : w%2 = 1
    · rw [show (w+1)/2 = w/2+1 by omega,← ih]
      simp [Nat.testBit_zero,h]
    · rw [show (w+1)/2 = w/2 by omega]
      simp [Nat.testBit_zero,h]

def alphabet : Square Bool := ⟨[false,true],[],[],[],[]⟩
def game (m : Nat) : Game Bool :=
  ⟨alphabet.tiles,
   alphabet.family (Cond.constBits false false m) (fun z => z.1.2) ++
   alphabet.family (Cond.inc m) (fun z => decide (z.2.2 = out z.1))⟩

theorem all_pairs (p q : Letter Bool) : (p,q) ∈ alphabet.pairs := by
  rcases p with ⟨u,v⟩
  rcases q with ⟨a,b⟩
  cases u <;> cases v <;> cases a <;> cases b <;> decide

theorem bans (m : Nat) (g : Cond) (p q : Letter Bool) :
    (g,p,q) ∈ (game m).bans ↔
      (g = Cond.constBits false false m ∧ p.2 = false) ∨
      (g = Cond.inc m ∧ q.2 ≠ out p) := by
  simp only [game,List.mem_append,Square.family_iff,all_pairs,true_and,decide_eq_false_iff_not]

theorem permitted (h : 0 < m) (a : i < size m) (b : j < size m) (p q : Letter Bool) :
    (∀ g, (g,p,q) ∈ (game m).bans → ¬ Cond.holds i j g) ↔
    (i = 0 → p.2 = true) ∧ (j = i+1 → q.2 = out p) := by
  have z : Cond.holds i j (Cond.constBits false false m) ↔ i = 0 := Cond.const_iff _ _ a b
  have t := Cond.inc_iff h a b
  constructor
  · intro u
    constructor
    · intro l
      cases e : p.2 with
      | true => rfl
      | false => exact (u _ ((bans ..).mpr (.inl ⟨rfl,e⟩)) (z.mpr l)).elim
    · intro l
      exact Classical.byContradiction fun e => u _ ((bans ..).mpr (.inr ⟨rfl,e⟩)) (t.mpr l)
  · rintro ⟨s,r⟩ g k e
    rcases (bans ..).mp k with ⟨rfl,f⟩|⟨rfl,f⟩
    · have := s (z.mp e); simp [f] at this
    · exact f (r (t.mp e))

theorem strategy (h : 0 < m) : win (game m) m := by
  have aux (n k w : Nat) (a : k+n = size m) (l : Play.Hist Nat Bool)
      (b : ∀ r ∈ l, r.1 < k ∧ r.2 = digit w r.1) :
      (board (game m) m).Wins (payoff (game m)) (List.range' k n) l := by
    induction n generalizing k w l with
    | zero =>
      intro r u s v t e g f d
      obtain ⟨i,p⟩ := b r u
      obtain ⟨j,q⟩ := b s v
      have ok := (permitted h (i:=r.1) (by omega) (j:=s.1) (by omega) r.2 s.2).mpr
        (by rw [p,q]; exact ⟨fun l => by rw [l]; rfl,fun l => by rw [l]; rfl⟩)
      exact ok t.1 (by rwa [← f,← d]) g
    | succ n ih =>
      rw [List.range'_succ]
      intro u
      obtain ⟨v,t,e⟩ := addBit w k u
      refine ⟨c w k,by change c w k ∈ [false,true]; cases c w k <;> decide,ih (k+1) v (by omega) _ ?_⟩
      intro r d
      rcases List.mem_cons.mp d with rfl|u'
      · exact ⟨Nat.lt_succ_self _,Prod.ext e.symm (low_eq t.2)⟩
      · obtain ⟨i,p⟩ := b _ u'
        exact ⟨by omega,p.trans (Prod.ext (t.2 _ i) (low_eq (fun j a => t.2 j (by omega))))⟩
  unfold win
  rw [List.range_eq_range']
  exact aux _ _ 0 (Nat.zero_add _) _ (by simp)

end IK.Carry
