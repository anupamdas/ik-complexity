import IK.Carry
/-! Follow a prescribed sequence of universal moves. In the carry
selector this identifies every response, even in an arbitrary model. -/
namespace IK
open Tile Select F
namespace Play
variable {α ι γ : Type} (P : Play α ι γ) {M : Model α} {x y : M.W}

theorem prescribe (f : ι → Bool) (l : List ι) (s : P.Schedule M x l)
    (u : M.le x y) (q : P.Current M y l) :
    ∃ z, M.le y z ∧ P.Current M z [] ∧
        ∀ i ∈ l, ∃ t ∈ P.tiles, M.sat (P.commit i (f i) t) z := by
  induction l generalizing y with
  | nil => exact ⟨y,M.refl _,q,by simp⟩
  | cons i l ih =>
    obtain ⟨v,e,r,a,h,d⟩ := P.one_move u q (f i) (s.1 _)
    obtain ⟨z,k,b,c⟩ := ih s.2.2 (M.trans u e) r
    refine ⟨z,M.trans e k,b,?_⟩
    intro j t
    rcases List.mem_cons.mp t with rfl|g
    · exact ⟨a,h,M.persist _ k d⟩
    · exact c j g
end Play

namespace Tile
variable {γ : Type} {G : Game γ} {M : Model (Flag γ)} {x : M.W} {m : Nat}
theorem finish_word (t : Duties G m M x) (f : ¬ M.V Flag.start x) (w : Nat) :
    ∃ z, M.le x z ∧ (board G m).Current M z [] ∧
      ∀ i, i < size m → ∃ a ∈ G.tiles, M.sat ((board G m).commit i (w.testBit i) a) z := by
  have st := mt (t.1 x (M.refl _)) f
  obtain ⟨y,xy,act,miss⟩ := fail_imp st
  have u := schedule t 0 (size m) (Nat.zero_add _)
  let n := size m-1
  have e : size m = n+1 := by have := pos m; unfold n; omega
  rw [e,List.range'_succ] at u
  obtain ⟨z,yz,v,r⟩ := (board G m).prescribe (Nat.testBit w) _ u xy
    ⟨act,fun a => miss (.inl a),fun a => miss (.inr a)⟩
  refine ⟨z,M.trans xy yz,v,fun i a => r i ?_⟩
  have b := List.mem_range.mpr a
  rwa [List.range_eq_range',e,List.range'_succ] at b

theorem legal_completion (t : Duties G m M x) {z} (e : M.le x z)
    (v : (board G m).Current M z []) {i j} (a : i < size m) (b : j < size m)
    {p q : Letter γ} (r : M.sat ((board G m).commit i p.1 p.2) z)
    (s : M.sat ((board G m).commit j q.1 q.2) z) :
    ∀ g, (g,p,q) ∈ G.bans → ¬ Cond.holds i j g := by
  intro g h l
  exact v.2.1 (t.2.2.2.2 i a j b _ h l z e ⟨v.2.2,r,s⟩)
end Tile

namespace Carry
variable {m w : Nat} {M : Model (Flag Bool)} {x y : M.W}

def Encodes (M : Model (Flag Bool)) (y : M.W) (m w : Nat) :=
  ∀ i, i < size m → M.sat ((board (game m) m).commit i (w.testBit i) (c w i)) y

theorem recover (h : 0 < m) (t : Duties (game m) m M x) (e : M.le x y)
    (v : (board (game m) m).Current M y [])
    (r : ∀ i, i < size m → ∃ a ∈ (game m).tiles,
      M.sat ((board (game m) m).commit i (w.testBit i) a) y) :
    Encodes M y m w := by
  intro i
  induction i with
  | zero =>
    intro a
    obtain ⟨b,_,g⟩ := r 0 a
    have d := (permitted h a a (w.testBit 0,b) (w.testBit 0,b)).mp
      (legal_completion t e v a a g g)
    have k : b = true := d.1 rfl
    rwa [k] at g
  | succ i ih =>
    intro a
    have u : i < size m := by omega
    obtain ⟨b,_,g⟩ := r _ a
    have d := (permitted h u a (digit w i) (w.testBit (i+1),b)).mp
      (legal_completion t e v u a (ih u) g)
    have k : b = c w (i+1) := d.2 rfl
    rwa [k] at g

theorem complete (h : 0 < m) (t : Duties (game m) m M x) (f : ¬ M.V .start x) (w : Nat) :
    ∃ z, M.le x z ∧ (board (game m) m).Current M z [] ∧ Encodes M z m w := by
  obtain ⟨z,e,v,r⟩ := finish_word t f w
  exact ⟨z,e,v,recover h t e v r⟩

theorem incompat (t : Duties (game m) m M x) {w v : Nat}
    (a : w < 2^(size m)) (b : v < 2^(size m))
    (e : M.le x y) (r : (board (game m) m).Current M y [])
    (j : Encodes M y m w) (k : Encodes M y m v) : w = v := by
  apply Binary.bit_eq a b
  intro i u
  have both (c d : Bool) := each_sat.mp
    (each_sat.mp (t.2.1 i u) c (by change c ∈ [false,true]; cases c <;> decide))
    d (by change d ∈ [false,true]; cases d <;> decide)
  have f := j i u
  have g := k i u
  cases h : w.testBit i <;> cases l : v.testBit i <;> try rfl
  · rw [h] at f; rw [l] at g
    exact (r.2.1 (both _ _ y e ⟨r.1,f,g⟩)).elim
  · rw [h] at f; rw [l] at g
    exact (r.2.1 (both _ _ y e ⟨r.1,g,f⟩)).elim

theorem present (h : 0 < m) {K : Model (Var (Flag Bool))} {x : K.W}
    (bad : ¬ K.sat (formula (game m) m) x) :
    ∃ f : Fin (2^(size m)) → K.W,
      (∀ w, K.le x (f w) ∧ (board (game m) m).Current (base K) (f w) [] ∧
        Encodes (base K) (f w) m w.val) ∧
      ∀ w v, K.le (f w) (f v) → w = v := by
  obtain ⟨u,e,g,d⟩ := expand (pure_template _ _) bad
  have t := (instantiated h).mp d
  let z (w : Fin (2^(size m))) := complete h t g w.val
  let f (w) := (z w).choose
  have p (w) : K.le u (f w) ∧ (board (game m) m).Current (base K) (f w) [] ∧
      Encodes (base K) (f w) m w.val := (z w).choose_spec
  refine ⟨f,fun w => ⟨K.trans e (p w).1,(p w).2⟩,?_⟩
  intro w v l
  exact Fin.ext (incompat t w.isLt v.isLt (p v).1 (p v).2.1
    (fun i a => (base K).persist _ l ((p w).2.2 i a)) (p v).2.2)

end Carry
end IK
