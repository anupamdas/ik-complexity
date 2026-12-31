import IK.SelectSize
import IK.Commitments
/-! An explicit polynomial bound in the width, number of tiles and
total number and maximum size of the forbidden-pair guards. -/
namespace IK.Tile
open F Select
variable {α γ : Type} {m i k : Nat} {G : Game γ}
namespace Cond

def units : Cond → Nat
 | .yes | .no | .bit _ _ _ => 3
 | .both a b | .either a b => 1 + units a + units b

theorem lit_cost (s : Bool) (k) (v) : Cost (@literal α m s k v) 3 := by
  unfold literal
  split
  · exact (Cost.lit _).up (by decide)
  · split; exact Cost.ff.up (by decide); exact Cost.tt

theorem amount (c) : Cost (@emitC α m c) (units c) := by
  induction c with
  | yes => exact Cost.tt
  | no => exact Cost.ff.up (by decide)
  | bit s k v => exact lit_cost s k v
  | both _ _ a b => exact a.both b
  | either _ _ a b => exact a.either b

theorem amount_all {f : Nat → Cond} (b : ∀ i, units (f i) ≤ k) (m) :
    units (all f m) ≤ m*(k+1)+3 := by
  induction m with
  | zero => simp [all,units]
  | succ m ih => rw [all,units,Nat.succ_mul]; have := b m; omega

theorem amount_inc (m) : units (inc m) ≤ 48*m+30 := by
  have t := amount_all (f:=next) (k:=47) (fun _ => by apply of_decide_eq_true; rfl) (m-1)
  change 1 + 15 + (1 + units (all next (m-1)) + 7) ≤ _
  omega

theorem amount_const (m s v) : units (constBits s v m) ≤ 4*m+3 :=
  Nat.le_trans (amount_all (f:=fun i => bit s i v) (k:=3) (fun _ => Nat.le_refl _) m) (by omega)
end Cond

def cellCost (m : Nat) := 12*m+7
def answerCost (m t : Nat) := t*(cellCost m+1)+1
def templateCost (m t r k : Nat) :=
  60*m + 30*answerCost m t + t*(t*(2*cellCost m+6)+4) +
    r*(k+2*cellCost m+6+1) + 200

theorem commit_cost (G : Game γ) (m) (s u a) :
    Cost ((pattern G m).commit s u a) (cellCost m) := by
  have test (i) : Cost (disj (ask (γ:=γ) m s i false) (ask m s i true)) 11 :=
    ((Cond.lit_cost ..).both (Cost.lit _)).either ((Cond.lit_cost ..).both (Cost.lit _))
  have g : Cost (compare (γ:=γ) m s) (12*m+3) :=
    (Cost.allOf _ (fun i _ => test i)).up (by rw [List.length_range]; omega)
  exact (((Cost.lit _).both g).arr (Cost.lit _)).up (by unfold cellCost; omega)

theorem respond_cost (G : Game γ) (m s u) :
    Cost ((pattern G m).respond s u) (answerCost m G.tiles.length) :=
  Cost.anyOf G.tiles fun t _ => commit_cost G m s u t

theorem filled_cost (G : Game γ) (m s) :
    Cost ((pattern G m).filled s) (2*answerCost m G.tiles.length+1) :=
  ((respond_cost G m s false).either (respond_cost G m s true)).up (by omega)

theorem two_cost (G : Game γ) (m s l) :
    Cost (two (pattern G m) s l) (10*answerCost m G.tiles.length+24) := by
  have goal (u) : Cost ((pattern G m).goal s u l) (3*answerCost m G.tiles.length+4) := by
    cases l with
    | nil => exact (((respond_cost G m s u).both (Cost.lit _)).arr (Cost.lit _)).up (by omega)
    | cons t l =>
      exact ((respond_cost G m s u).arr ((Cost.lit _).either (filled_cost G m t))).up (by omega)
  have step (u) : Cost ((pattern G m).step s u l) (5*answerCost m G.tiles.length+11) :=
    ((Cost.lit _).arr ((goal u).arr ((Cost.lit _).either (filled_cost G m s)))).up (by omega)
  exact ((step false).both (step true)).up (by omega)

theorem excl_cost (G : Game γ) (m) :
    Cost (excl (pattern G m) false)
      (G.tiles.length*(G.tiles.length*(2*cellCost m+6)+4)+3) := by
  have f (a b) : Cost ((pattern G m).forbid false false true a b) (2*cellCost m+5) :=
    (((Cost.lit _).both ((commit_cost G m false false a).both
      (commit_cost G m false true b))).arr (Cost.lit _)).up (by omega)
  exact Cost.allOf G.tiles fun a _ => Cost.allOf G.tiles fun b _ => f a b

def Capped (G : Game γ) (k : Nat) := ∀ t ∈ G.bans, t.1.units ≤ k

theorem template_size (m : Nat) (cap : Capped G k) :
    Cost (template G m) (templateCost m G.tiles.length G.bans.length k) := by
  have f (t : Ban γ) (v : t ∈ G.bans) :
      Cost (impl (Cond.emitC m t.1) (pairBan (pattern G m) false true t.2.1 t.2.2))
        (k+2*cellCost m+6) := by
    have j : Cost (pairBan (pattern G m) false true t.2.1 t.2.2) (2*cellCost m+5) :=
      (((Cost.lit _).both ((commit_cost G m false t.2.1.1 t.2.1.2).both
        (commit_cost G m true t.2.2.1 t.2.2.2))).arr (Cost.lit _)).up (by omega)
    exact (((Cond.amount _).up (cap t v)).arr j).up (by omega)
  have b : Cost ((pattern G m).beginAt false) (2*answerCost m G.tiles.length+7) :=
    (((Cost.lit _).arr ((Cost.lit _).either (filled_cost G m false))).arr (Cost.lit _)).up (by omega)
  have q (v : Bool) := (@Cond.amount (Flag γ) m (Cond.constBits false v m)).up (Cond.amount_const ..)
  have j := (@Cond.amount (Flag γ) m (Cond.inc m)).up (Cond.amount_inc m)
  have full := ((q false).arr b).both ((excl_cost G m).both
    ((j.arr (two_cost G m false [true])).both
      (((q true).arr (two_cost G m false [])).both (Cost.allOf G.bans f))))
  exact full.up (by unfold templateCost; omega)

theorem depth_size (m : Nat) (cap : Capped G k) :
    (formula G m).md = 1 ∧
    (formula G m).len ≤ 11*templateCost m G.tiles.length G.bans.length k + 52*m + 30 := by
  obtain ⟨a,b⟩ := template_size m cap
  obtain ⟨z,t⟩ := compiled Flag.start a
  exact ⟨z,by unfold formula; omega⟩
end IK.Tile
