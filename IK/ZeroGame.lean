import IK.BoardSchema
/-! Width logarithmic in the space bound lets us expand the outermost
selector into a polynomial list of IPC formulas, even at depth zero. -/
namespace IK.Zero
open Tile F Select IPC Resource Machine Rank
variable {α γ : Type} {n : Nat}
def literalAt (w : Nat) : Sym α n → F α
 | .data a => atom a
 | .bit i b => if w.testBit i.val = b then top else bot
theorem basic (w : Nat) (x : Sym α n) : Cost (literalAt w x) 3 := by
  cases x with
  | data a => exact (Cost.lit a).up (by decide)
  | bit i b => rw [literalAt]; split; exact Cost.tt; exact Cost.ff.up (by decide)

theorem instanceAt (M : Model α) (w : Nat) (x : M.W) (a : F (Sym α n)) :
    M.sat (sub (literalAt w) a) x ↔ (atWord M w n).sat a x := by
  induction a generalizing x with
  | atom a =>
    cases a with
    | data => exact Iff.rfl
    | bit i b =>
      change M.sat (if w.testBit i.val = b then top else bot) x ↔ w.testBit i.val = b
      split
      · exact iff_of_true M.always ‹_›
      · exact iff_of_false id ‹_›
  | bot => exact Iff.rfl
  | conj a b i j => exact and_congr (i x) (j x)
  | disj a b i j => exact or_congr (i x) (j x)
  | impl a b i j => exact forall_congr' fun y => imp_congr Iff.rfl (imp_congr (i y) (j y))
  | box a i =>
    exact forall_congr' fun y => imp_congr Iff.rfl (forall_congr' fun z => imp_congr Iff.rfl (i z))
  | dia a i => exact exists_congr fun y => and_congr Iff.rfl (i y)

def listAll (a : F (Sym α n)) := each (List.range (2^n)) fun w => sub (literalAt w) a
theorem bill (a : F (Sym α n)) (e : a.md = 0) : Cost (listAll a) (2^n*(3*a.len+1)+3) := by
  unfold listAll
  simpa only [List.length_range] using Cost.allOf (List.range (2^n))
    (f:=fun w => sub (literalAt w) a) (i:=3*a.len) (fun w _ =>
      ⟨sub_pure _ (fun x => (basic w x).1) e,sub_bound _ _ (by decide) (fun x => (basic w x).2) a⟩)

def sentence (G : Game γ) (m) := impl (listAll (template G m)) (atom .start)
theorem correct (G : Game γ) {m} (h : 0 < m) :
    ¬Valid .k (sentence G m) ↔ win G m := by
  have spec (M : Model (Flag γ)) (x : M.W) :
      M.sat (listAll (template G m)) x ↔ Duties G m M x := by
    rw [listAll,each_sat,← instantiated h]
    simp only [List.mem_range,instanceAt]
  constructor
  · intro f
    apply Classical.byContradiction
    intro z
    apply f
    intro M _ x y _ g
    exact Classical.byContradiction fun w => z (winning ((spec M y).mp g) w).1
  · intro u v
    exact v (tree G m) trivial none none ((tree G m).refl _) ((spec _ _).mpr (from_strategy u))

variable [DecidableEq γ] (B : Square γ)
def square (m : Nat) := sentence (B.game m) (m+m)
theorem grid {m} (h : 0 < m) : ¬Valid .k (square B m) ↔ B.wins m :=
  (correct _ (by omega : 0 < m+m)).trans (B.win_iff h).symm

theorem size (m) : Cost (square B m) (2^(m+m+(m+m))*(3*formulaSize B.tiles.length m+1)+5) := by
  have g := bill (template (B.game m) (m+m)) (pure_template ..)
  have e : (template (B.game m) (m+m)).len ≤ formulaSize B.tiles.length m := by
    have := (template_size (m+m) (B.cap m)).2
    have h := B.bans_count m
    apply Nat.le_trans this
    refine Nat.le_trans (show _ ≤ templateCost (m+m) B.tiles.length (4*(2*B.tiles.length*(2*B.tiles.length))) (64*m+34) from ?_) ?_
    · unfold templateCost
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _) _
    · unfold formulaSize; omega
  apply (g.arr (Cost.lit .start)).up
  have := Nat.mul_le_mul_left (2^(m+m+(m+m))) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 e) 1)
  omega
end IK.Zero
