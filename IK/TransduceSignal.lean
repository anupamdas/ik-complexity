import IK.TransduceStatic
import IK.EmitRange
/-! Compiled tests for fixed-control panel data, arbitrary input
indices and the cap function. A finite lookup is compiled by nested
equality tests. The program can depend on the machine, but not on
the input word or the selected cell. -/
namespace IK.Emit.Mid
open Resource Resource.Stack Resource.Stack.Code Machine Machine.Midpoint Profiles
variable {Q σ X α β : Type} {e : X → Word} {x : X → α} {y : X → β}
  {n : X → Nat} {w : X → Word}

def Signal (e : X → Word) (x : X → α) :=
  ∃ (l : List α) (c : α → Word), (∀ a, a ∈ l) ∧ (∀ a b, c a = c b → a = b) ∧
    W e (fun s => c (x s))

theorem Signal.and (a : Signal e x) (b : Signal e y) : Signal e (fun s => (x s,y s)) := by
  obtain ⟨l,c,t,i,u⟩ := a
  obtain ⟨r,d,h,j,v⟩ := b
  refine ⟨cross Prod.mk l r,fun z => pair (c z.1) (d z.2),
    fun z => cross_mem _ (t _) (h _),?_,u.both v⟩
  intro z q r
  exact Prod.ext (i _ _ (pair_inj r).1) (j _ _ (pair_inj r).2)

theorem Signal.test (a : Signal e x) (p : α → Prop) : B e (fun s => p (x s)) := by
  obtain ⟨l,c,t,i,u⟩ := a
  obtain ⟨f,g,h⟩ := finite_lookup l c (fun z => flag (p z)) i
  exact (u.map g).congr (fun _ => h _ (t _))

theorem boolean {x : X → Bool} (u : W e (fun s => [x s])) : Signal e x :=
  ⟨bits,fun b => [b],bit_mem,fun _ _ h => List.cons.inj h |>.1,u⟩

theorem signalZero (a : N e n) : Signal e (fun s => decide (n s = 0)) := by
  apply boolean
  exact ((a.eq (N.const 0)).branch (W.const [true]) (W.const [false])).congr
    (by intro s; by_cases h : n s = 0 <;> simp [h])

theorem inputSignal (g : W e w) (a : N e n) : Signal e (fun s => (w s)[n s]?) := by
  refine ⟨[none,some false,some true],Option.toList,?_,?_,?_⟩
  · intro b; cases b with
    | none => simp
    | some v => cases v <;> simp
  · intro b d t; cases b <;> cases d <;> simp_all
  · apply (g.two a (r:=fun v i => (v.drop i.length).take 1)
      (Realizes.identity.fst.atIndex Realizes.identity.snd)).congr
    intro s; dsimp only; rw [length_ones,←List.head?_drop]
    cases (w s).drop (n s) <;> rfl

theorem slots_n (v : W e w) : N e (fun s => slots (w s).length) :=
  (v.length.sub (N.const 1)).add (N.const 1)
theorem minimum {m} (a : N e n) (b : N e m) : N e (fun s => min (n s) (m s)) :=
  ((a.le b).branch a b).congr (by
    intro s; dsimp only; split
    · rw [Nat.min_eq_left (by assumption)]
    · rw [Nat.min_eq_right (by omega)])

variable [DecidableEq Q] [DecidableEq σ] (M : TM Q σ)
  {p q : X → Pane Q σ}
theorem fixedSignal (u : W e (fun s => tile M (p s))) : Signal e (fun s => static (p s)) :=
  ⟨entries M,key M,complete M,key_inj M,u.fst⟩

theorem getIndex (u : W e (fun s => tile M (p s))) : N e (fun s => (p s).index) :=
  u.snd

theorem good (f : Bool → σ) (v : W e w) (u : W e (fun s => tile M (p s))) :
    B e (fun s => Good (M.localize ((w s).map f)) (p s)) := by
  have t := getIndex M u
  have a := (fixedSignal M u).and ((signalZero t).and (inputSignal v t))
  exact (a.test (fun z => ready M f z.1 z.2.1 z.2.2)).congr
    (fun s => (good_iff M f (w s) (p s)).symm)

theorem horizontal (f : Bool → σ) {r : X → Bool} (v : W e w) (g : W e (fun s => [r s]))
    (u : W e (fun s => tile M (p s))) (t : W e (fun s => tile M (q s))) (b : X → Bool) :
    B e (fun s => (base (M.localize ((w s).map f))).Adj (r s,p s) (b s,q s)) := by
  have a := (boolean g).and ((fixedSignal M u).and (fixedSignal M t))
  have z := a.test (fun x => adjacent x.1 x.2.1 x.2.2)
  have i := (getIndex M t).eq (minimum ((getIndex M u).add (N.const 1)) (slots_n v))
  apply (z.and i).congr
  intro s
  rw [adj_iff,List.length_map]

theorem vertical (u : W e (fun s => tile M (p s))) (t : W e (fun s => tile M (q s))) :
    B e (fun s => Half (p s) (q s)) :=
  ((fixedSignal M u).and (fixedSignal M t)).test (fun x => Half (fill x.1 0) (fill x.2 0))

theorem begins (u : W e (fun s => tile M (p s))) (b : X → Bool) :
    B e (fun s => Local.Begins (b s,p s)) :=
  (fixedSignal M u).test (fun x => Local.Begins (false,fill x 0))
theorem ends (u : W e (fun s => tile M (p s))) (b : X → Bool) :
    B e (fun s => Local.Ends (b s,p s)) :=
  (fixedSignal M u).test (fun x => Local.Ends (false,fill x 0))
end IK.Emit.Mid
