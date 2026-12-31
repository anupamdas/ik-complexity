import IK.GridCodeDecode
/-!
Validation of the entire encoding. The adjacency and boundary tables
are checked against the alphabet induced by the supplied tile list,
so an entry mentioning an undeclared tile makes the input malformed.
-/
namespace IK.GridCode
open Resource Resource.Stack.Code Dict Emit
open Resource.Stack (Word)

variable {α X : Type} {e : X → Word} {k : α → Word} {l t : X → List α}

theorem included [DecidableEq α] (u : ∀ a b, k a = k b → a = b)
    (a : L e k l) (b : L e k t) : B e (fun x => l x ⊆ t x) := by
  have p := Sel.member (v:=Prod.snd) (e:=extend e k) b.weaken u argument
  have q := Mid.filter_l (p:=fun x y => y ∉ t x) a p.not
  apply (W.equals q (.const [])).congr
  intro x
  simp only [Sel.packed_empty,List.map_eq_nil_iff,List.filter_eq_nil_iff,
    decide_eq_true_eq,Classical.not_not]
  exact ⟨fun h _ a => h _ a,fun h _ a => h a⟩

theorem valid_tables {γ} [DecidableEq γ] {G : X → Tile.Square γ}
    {c : γ → Word} (h : Mid.Tables e c G) : B e (fun x => Admissible (G x)) := by
  have p := (W.equals h.tiles (.const [])).not.congr (q:=fun x => (G x).tiles ≠ [])
    (by intro x; simp [Sel.packed_empty])
  have r := included (Sel.duo_unique h.inj) h.horizontal (Sel.pairs h)
  have s := included (Sel.duo_unique h.inj) h.vertical (Sel.pairs h)
  have t := included (Sel.letter_unique h.inj) h.initial (Sel.letters h)
  have u := included (Sel.letter_unique h.inj) h.final (Sel.letters h)
  exact p.and (r.and (s.and (t.and u)))

theorem well_cost : PD Well := by
  have a := reprint.equals (W.input id)
  have b := (N.const 2).le base_cost
  have c := (N.const 1).le rank_cost
  exact W.run (a.and (b.and (c.and (valid_tables decoded)))) Realizes.identity

theorem fixed_cost (d : Nat) : PD (fun s => rank s = d ∧ Well s) :=
  PD.and (W.run (rank_cost.eq (N.const d)) Realizes.identity) well_cost

theorem accepted (s : Word) :
    Well s ↔ ∃ m d S, encode m d S = s ∧ 2 ≤ m ∧ 1 ≤ d ∧ Admissible S := by
  constructor
  · intro h
    exact ⟨_,_,_,h⟩
  · rintro ⟨m,d,S,rfl,p,q,t⟩
    simp [Well,p,q,t]

theorem check : ∃ T, Bound 0 T ∧ DTime Well T :=
  Realizes.decides well_cost (by intro; simp)
end IK.GridCode
