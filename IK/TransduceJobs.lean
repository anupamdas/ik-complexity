import IK.TransducePlay
/-! Polynomial transducers for all two-dimensional tasks, including
the four separately filtered lists of missing relations. -/
namespace IK.Emit.Mid
open Resource Resource.Stack Resource.Stack.Code Tile Rank Rank.Board
variable {X γ : Type} [DecidableEq γ] {e : X → Word} {c : γ → Word}
  {s : X → Square γ} {d : X → Nat} {f : X → F D}
  {l : X → List (Tile.Letter γ × Tile.Letter γ)} {k : X → List (Tile.Letter γ)}

theorem send (i j : Tag) (h : Tree e coord f) :
    W e (fun x => task (i,j,f x)) :=
  (W.const (tag i)).both ((W.const (tag j)).both h)

theorem one (i j : Tag) (h : Tree e coord f) :
    L e task (fun x => [(i,j,f x)]) :=
  L.single (send i j h)

theorem start (t : Tables e c s) (a : N e d) :
    L e task (fun x => basics (s x) (d x)) :=
  ((((one .first .first (beginAt t a here)).append
    (one .any .any (emitExcl t a here))).append
    (one .step .any (emitTwo t a here [east]))).append
    (one .last .step (emitTwo t a here [wrap]))).append
    (one .last .last (emitTwo t a here []))

theorem omitPair (t : Tables e c s) (v : L e (duo c) l) :
    L e (duo c) (fun x => illegal (s x) (fun p => p ∈ l x)) := by
  refine filter_l t.pairs (p:=fun x p => p ∉ l x) ?_
  exact (member (duo_inj t.inj) v.weaken (x:=Prod.snd) argument).not

theorem omitLetter (t : Tables e c s) (v : L e (letter c) k) :
    L e (duo c) (fun x => illegal (s x) (fun p => p.1 ∈ k x)) := by
  refine filter_l t.pairs (p:=fun x p => p.1 ∉ k x) ?_
  have h : W (extend e (duo c)) (fun z => letter c z.2.1) :=
    (argument (e:=e) (c:=duo c)).fst
  exact (member (letter_inj t.inj) (v.weaken (k:=duo c)) (x:=fun z => z.2.1) h).not

theorem emitBan (t : Tables e c s) (a : N e d) (v : L e (duo c) l)
    (i j : Tag) (r : Place) :
    L e task (fun x => (l x).map (forbid (s x) (d x) i j r)) := by
  refine v.map (f:=fun x => forbid (s x) (d x) i j r) ?_
  have h : W (extend e (duo c)) (fun z => duo c z.2) := argument
  exact send i j (ban (t.weaken (k:=duo c)) a.weaken here r
    (p:=fun z => z.2.1) (q:=fun z => z.2.2) h.fst h.snd)

theorem emitEndpoint (t : Tables e c s) (a : N e d) (v : L e (duo c) l) (i : Tag) :
    L e task (fun x => (l x).map (endpoint (s x) (d x) i)) := by
  refine v.map (f:=fun x => endpoint (s x) (d x) i) ?_
  have h : W (extend e (duo c)) (fun z => duo c z.2) := argument
  exact send i i (ban (t.weaken (k:=duo c)) a.weaken here here
    (p:=fun z => z.2.1) (q:=fun z => z.2.1) h.fst h.fst)

theorem jobs (t : Tables e c s) (a : N e d) :
    L e task (fun x => Rank.Board.jobs (s x) (d x)) :=
  ((((start t a).append (emitBan t a (omitPair t t.horizontal) .step .any east)).append
    (emitBan t a (omitPair t t.vertical) .any .step north)).append
    (emitEndpoint t a (omitLetter t t.initial) .first)).append
    (emitEndpoint t a (omitLetter t t.final) .last)

theorem Tables.jobs (t : Tables e c s) (a : N e d) :
    L e task (fun x => Rank.Board.jobs (s x) (d x)) := Mid.jobs t a

open Machine Profiles

theorem board_jobs {Q σ : Type} [DecidableEq Q] [DecidableEq σ]
    (D : Device Q σ) (v : Bool) {w : X → Word} (h : W e w) (a : N e d) :
    L e task (fun x => Rank.Board.jobs (D.board v (w x)) (d x)) :=
  (board D v h).jobs a

end IK.Emit.Mid
