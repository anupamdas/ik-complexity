import IK.PrintRules
/-! Instrumentation of the d=0 case (the one-modal-layer
two-address selector). Generation of the four guard families, all
banned-pair clauses and the copy obligations is included. -/
namespace IK.Print
open F Tile Select Resource
variable {γ : Type}

def games (l : List γ) (m : Nat) (t : Missing γ) : Game γ :=
  ⟨l,t.hor.map (Prod.mk (Cond.horizontal m)) ++
     t.ver.map (Prod.mk (Cond.vertical m)) ++
     t.ini.map (Prod.mk (Cond.constBits false false (m+m))) ++
     t.fin.map (Prod.mk (Cond.constBits false true (m+m)))⟩

theorem games_ok [DecidableEq γ] (B : Square γ) (m) :
    games B.tiles m (forbidden B) = B.game m := by
  simp [games,forbidden,Rank.Board.illegal,Square.game,Square.family]

def bans (G : Game γ) (m : Nat) : List (Ban γ) → Run (F (LetterVar γ m))
 | [] => ⟨top,48⟩
 | t::l =>
   join conj (join impl (guardRun m t.1)
     (tree (pairBan (pattern G m) false true t.2.1 t.2.2))) (bans G m l)

def clauses (G : Game γ) (m : Nat) (l : List (Ban γ)) : F (LetterVar γ m) :=
  each l (fun t => impl (Cond.emitC m t.1) (pairBan (pattern G m) false true t.2.1 t.2.2))

theorem bans_spec (G : Game γ) (m : Nat) (l) :
    (bans G m l).out = clauses G m l ∧
    (bans G m l).steps ≤ 64*(clauses G m l).len := by
  induction l with
  | nil => exact ⟨rfl,by change 48 ≤ 64*3; decide⟩
  | cons t l ih =>
    have u := guard_spec (α:=Flag γ) m t.1
    have v := tree_cost (pairBan (pattern G m) false true t.2.1 t.2.2)
    have h : clauses G m (t::l) = conj (impl (Cond.emitC m t.1)
      (pairBan (pattern G m) false true t.2.1 t.2.2)) (clauses G m l) := rfl
    simp only [bans,h,join,u.1,tree_ok,ih.1,len]
    exact ⟨trivial,by omega⟩

def blueprint (G : Game γ) (m : Nat) : Run (F (LetterVar γ m)) :=
  let p := pattern G m
  join conj (join impl (guardRun m (Cond.constBits false false m)) (tree (p.beginAt false)))
    (join conj (tree (excl p false))
      (join conj (join impl (guardRun m (Cond.inc m)) (tree (two p false [true])))
        (join conj (join impl (guardRun m (Cond.constBits false true m)) (tree (two p false [])))
          (bans G m G.bans))))

theorem blueprint_spec (G : Game γ) (m : Nat) :
    (blueprint G m).out = template G m ∧
    (blueprint G m).steps ≤ 64*(template G m).len := by
  have a := guard_spec (α:=Flag γ) m (Cond.constBits false false m)
  have b := guard_spec (α:=Flag γ) m (Cond.inc m)
  have c := guard_spec (α:=Flag γ) m (Cond.constBits false true m)
  have d := tree_cost ((pattern G m).beginAt false)
  have e := tree_cost (excl (pattern G m) false)
  have f := tree_cost (two (pattern G m) false [true])
  have g := tree_cost (two (pattern G m) false [])
  have h := bans_spec G m G.bans
  simp only [blueprint,join,tree_ok,a.1,b.1,c.1,h.1]
  refine ⟨rfl,?_⟩
  unfold template
  dsimp only [len]
  unfold clauses at h
  omega

def firstLayer (l : List γ) (m : Nat) (t : Missing γ) : Run (F (Var (Flag γ))) :=
  let g := games l m t
  let a := blueprint g (m+m)
  let b := selector Flag.start a.out
  ⟨impl b.out (atom (.data .start)),a.steps+b.steps+64*(g.bans.length+m+1)⟩

def firstCost (n : Nat) :=
  264*Rank.Board.allowance n + 450*((n+n)+(n+n))+550+64*(4*((2*n)*(2*n))+n+1)
theorem first_spec [DecidableEq γ] (B : Square γ) {m n} (a : m ≤ n) (t : B.tiles.length ≤ n) :
    (firstLayer B.tiles m (forbidden B)).out = B.reduce m ∧
    (firstLayer B.tiles m (forbidden B)).steps ≤ firstCost n := by
  obtain ⟨u,b⟩ := blueprint_spec (B.game m) (m+m)
  obtain ⟨v,c⟩ := selector_ok Flag.start (template (B.game m) (m+m))
  have g : (B.game m).bans.length ≤ 4*((2*n)*(2*n)) := Nat.le_trans (B.bans_count _)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ t) (Nat.mul_le_mul_left _ t)))
  have e := Rank.Board.upper B m 0 n a (Nat.zero_le _) t
  rw [Rank.Board.emit,Writer.number,re_len] at e
  have w : (template (B.game m) (m+m)).len ≤ Rank.Board.allowance n := by
    apply Nat.le_trans _ e
    simp only [Square.reduce,formula,query,body,child,len,re_len]; omega
  simp only [firstLayer,games_ok,u,v,firstCost]
  exact ⟨rfl,by omega⟩
end IK.Print
