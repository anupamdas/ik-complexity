import IK.TransduceReduction
/-! Fixed finite controls for the midpoint square. Only the capped
input position is unbounded in a panel. Everything else is encoded
by offsets in a fixed complete list (duplicates are allowed). -/
namespace IK.Emit.Mid
open Resource Resource.Stack Resource.Stack.Code Machine Machine.Midpoint Profiles
variable {Q σ α β : Type}

theorem finite_lookup (l : List α) (f g : α → Word) (h : ∀ a b, f a = f b → a = b) :
    ∃ p, Poly p ∧ ∀ a ∈ l, p (f a) = g a := by
  induction l with
  | nil => exact ⟨_,Realizes.const [],by simp⟩
  | cons a l ih =>
    obtain ⟨p,t,u⟩ := ih
    refine ⟨_,Dict.ifEq Realizes.identity (.const (f a)) (.const (g a)) t,?_⟩
    intro b m
    by_cases e : b = a
    · simp [e]
    have n : f b ≠ f a := mt (h _ _) e
    simpa [n] using u b ((List.mem_cons.mp m).resolve_left e)

theorem pair_inj {a b c d : Word} (h : pair a b = pair c d) : a = c ∧ b = d :=
  ⟨by simpa using congrArg left h,by simpa using congrArg right h⟩
theorem unary_inj {i j} (h : ones i = ones j) : i = j := by
  simpa only [length_ones] using congrArg List.length h

abbrev Pane (Q σ : Type) := Panel (Mark Q σ)
abbrev Data (Q σ : Type) := Window (Triple (Mark Q σ)) × Control
def static (p : Pane Q σ) : Data Q σ := (p.tape,p.ctl)
def fill (a : Data Q σ) (i : Nat) : Pane Q σ := ⟨a.1,a.2,i⟩

variable (M : TM Q σ)
def entries : List (Data Q σ) := cross Prod.mk (base (M.localize [])).windows masks
theorem complete (s : Data Q σ) : s ∈ entries M :=
  cross_mem _ (Local.window_mem _ _) (mask_mem _)

def slots (n : Nat) := (n-1)+1
theorem slots_eq (x : List σ) : (base (M.localize x)).input.length = slots x.length := by
  simp [slots,base,TM.localize,TM.encode]

theorem regroup {α β γ δ : Type} (a : List α) (b : List β) (c : List γ)
    (f : α → β → γ → δ) :
    cross (fun x z => f x z.1 z.2) a (cross Prod.mk b c) =
    cross (fun x z => f x.1 x.2 z) (cross Prod.mk a b) c := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    unfold cross at *
    simp only [List.flatMap_cons,List.flatMap_append,List.map_flatMap,
      List.flatMap_map,List.map_map,Function.comp_def,ih]

    simpa [List.map_flatMap,List.map_map,Function.comp_def] using congrArg (List.append (b.flatMap (fun y => c.map (f x y)))) ih
theorem raw_eq (x : List σ) :
    (base (M.localize x)).raw =
      cross fill (entries M) (List.range (slots x.length + 1)) := by
  rw [Local.raw,slots_eq]
  exact regroup _ _ _ Cell.mk

def adjacent (u : Bool) (x y : Data Q σ) :=
  x.1.right = some y.1.center ∧ y.1.left = some x.1.center ∧ x.2 = y.2 ∧
  (x.1.left = none → x.2.request = u)

theorem adj_iff (w : List σ) (x y : Tile.Letter (Pane Q σ)) :
    (base (M.localize w)).Adj x y ↔
      adjacent x.1 (static x.2) (static y.2) ∧
      y.2.index = min (x.2.index+1) (slots w.length) := by
  rw [Local.Adj,Local.cap,slots_eq,adjacent,static,static]
  simp only; exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨⟨a,b,c,e⟩,d⟩,fun ⟨⟨a,b,c,e⟩,d⟩ => ⟨a,b,c,d,e⟩⟩

def ready (f : Bool → σ) (s : Data Q σ) (z : Bool) (b : Option Bool) :=
  (s.1.left = none → z = true) ∧
  (s.2.first = true →
    s.1.center.src = ((b.map f).getD M.blank,if z then some M.start else none) ∧
    M.accepts s.1.center.dst = true) ∧
  (s.2.last = true → M.permitted (project s.1) false false = true ∧
    s.1.center.dst = M.update (project s.1) false)

theorem good_iff (f : Bool → σ) (w : Word) (p : Pane Q σ) :
    Good (M.localize (w.map f)) p ↔ ready M f (static p) (decide (p.index = 0)) w[p.index]? := by
  rw [Good,TM.init]
  simp [ready,static,Machine.code,TM.startAt,TM.localize]

variable [DecidableEq Q] [DecidableEq σ]
def key (s : Data Q σ) := ones (@List.idxOf _ instBEqOfDecidableEq s (entries M))
def tile (p : Pane Q σ) := pair (key M (static p)) (ones p.index)

theorem key_inj (a b : Data Q σ) (h : key M a = key M b) : a = b :=
  Rank.Board.number (complete M a) (unary_inj h)

theorem tile_inj (a b : Pane Q σ) (h : tile M a = tile M b) : a = b := by
  obtain ⟨p,q⟩ := pair_inj h
  have t := key_inj M _ _ p
  have i := unary_inj q
  rcases a with ⟨s,c,j⟩; rcases b with ⟨u,v,k⟩
  simp [static] at t
  simp only at i; rw [t.1,t.2,i]
end IK.Emit.Mid
