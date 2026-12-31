import IK.TransduceSignal
/-! Polynomial bit-stack emission of the five lists of a midpoint
square, with no change in their order or multiplicities. -/
namespace IK.Emit.Mid
open Resource Resource.Stack Resource.Stack.Code Machine Machine.Midpoint Profiles
variable {Q σ X α β γ : Type} {e : X → Word} {w : X → Word}
  {l : X → List α} {r : X → List β} {a : α → Word} {b : β → Word}

def productCode (a : α → Word) (b : β → Word) (z : α × β) := pair (a z.1) (b z.2)
def sign (x : Bool) : Word := [x]
def letter (c : γ → Word) := productCode sign c
def duo (c : γ → Word) := productCode (letter c) (letter c)

theorem product_list {f : α → β → γ} {c : γ → Word}
    (h : L e a l) (g : L e b r) (u : ∀ x y, c (f x y) = pair (a x) (b y)) :
    L e c (fun s => cross f (l s) (r s)) := by
  apply h.flatMap (f:=fun s x => (r s).map (f x))
  apply (g.weaken (k:=a)).map (f:=fun z y => f z.2 y)
  have x : W (extend (extend e a) b) (fun z => a z.1.2) := argument.weaken
  exact (x.both argument).congr (by intro z; exact (u _ _).symm)

theorem products (h : L e a l) (g : L e b r) :
    L e (productCode a b) (fun s => cross Prod.mk (l s) (r s)) :=
  product_list h g (fun _ _ => rfl)

theorem filter_l {p : X → α → Prop} [∀ x, DecidablePred (p x)] (h : L e a l)
    (u : B (extend e a) (fun z => p z.1 z.2)) :
    L e a (fun x => (l x).filter (fun t => decide (p x t))) :=
  h.filter (p:=fun x t => decide (p x t)) (u.congr (by intro; simp))

variable [DecidableEq Q] [DecidableEq σ] (M : TM Q σ) (f : Bool → σ)
def localAt (s : Word) := M.localize (s.map f)
theorem raw (v : W e w) :
    L e (tile M) (fun x => (base (localAt M f (w x))).raw) := by
  have t := ((slots_n v).add (N.const 1)).range
  have r := product_list (e:=e) (f:=fill) (c:=tile M)
    (L.const (c:=key M) (entries M)) t (fun _ _ => rfl)
  have h (x) : (base (localAt M f (w x))).raw =
      cross fill (entries M) (List.range (slots (w x).length + 1)) := by
    rw [localAt,raw_eq,List.length_map]
  simp only [h]; exact r

theorem panels (v : W e w) :
    L e (tile M) (fun x => cells (localAt M f (w x))) := by
  apply filter_l (raw M f v) (p:=fun x p => Good (localAt M f (w x)) p)
  exact good M f v.weaken (p:=Prod.snd) argument

theorem symbols (v : W e w) :
    L e (letter (tile M)) (fun x => letters (localAt M f (w x))) :=
  products (L.const bits) (panels M f v)

theorem neighbors (v : W e w) :
    L e (duo (tile M)) (fun x => pairs (localAt M f (w x))) :=
  products (symbols M f v) (symbols M f v)

abbrev Message (Q σ : Type) := Tile.Letter (Pane Q σ)
abbrev Adjacent (Q σ : Type) := Message Q σ × Message Q σ

theorem split_left {p : X → α × β} (h : W e (fun x => productCode a b (p x))) :
    W e (fun x => a (p x).1) := W.fst (g:=fun x => b (p x).2) h

theorem split_right {p : X → α × β} (h : W e (fun x => productCode a b (p x))) :
    W e (fun x => b (p x).2) := W.snd (f:=fun x => a (p x).1) h

section
variable {c : Panel σ → Word} {m : X → Local σ}
theorem doAcross (a : L e (duo c) (fun x => pairs (m x)))
    (h : B (extend e (duo c)) (fun z => (base (m z.1)).Adj z.2.1 z.2.2)) :
    L e (duo c) (fun x => (grid (m x)).horizontal) := by
  simp only [grid]
  generalize @pairs σ = ps at a ⊢
  exact filter_l a (p:=fun x p => (base (m x)).Adj p.1 p.2) h

theorem doBelow (a : L e (duo c) (fun x => pairs (m x)))
    (h : B (extend e (duo c)) (fun z => Half z.2.1.2 z.2.2.2)) :
    L e (duo c) (fun x => (grid (m x)).vertical) := by
  simp only [grid]
  generalize @pairs σ = ps at a ⊢
  exact filter_l a (p:=fun _ p => Half p.1.2 p.2.2) h

theorem doInitial (a : L e (letter c) (fun x => letters (m x)))
    (h : B (extend e (letter c)) (fun z => Local.Begins z.2)) :
    L e (letter c) (fun x => (grid (m x)).initial) := by
  simp only [grid]
  generalize @letters σ = ps at a ⊢
  exact filter_l a (p:=fun _ p => Local.Begins p) h

theorem doFinal (a : L e (letter c) (fun x => letters (m x)))
    (h : B (extend e (letter c)) (fun z => Local.Ends z.2)) :
    L e (letter c) (fun x => (grid (m x)).final) := by
  simp only [grid]
  generalize @letters σ = ps at a ⊢
  exact filter_l a (p:=fun _ p => Local.Ends p) h
end

theorem duoSign (e : X → Word) (c : γ → Word) :
    W (extend e (duo c)) (fun z => [z.2.1.1]) :=
  (argument (e:=e) (c:=duo c)).fst.fst

theorem duoLeft (e : X → Word) (c : γ → Word) :
    W (extend e (duo c)) (fun z => c z.2.1.2) :=
  (argument (e:=e) (c:=duo c)).fst.snd

theorem duoRight (e : X → Word) (c : γ → Word) :
    W (extend e (duo c)) (fun z => c z.2.2.2) :=
  (argument (e:=e) (c:=duo c)).snd.snd

theorem letterRight (e : X → Word) (c : γ → Word) :
    W (extend e (letter c)) (fun z => c z.2.2) :=
  (argument (e:=e) (c:=letter c)).snd

theorem across (v : W e w) :
    L e (duo (tile M)) (fun x => (grid (localAt M f (w x))).horizontal) := by
  refine doAcross (σ:=Mark Q σ) (c:=tile M) (m:=fun x => localAt M f (w x)) (neighbors M f v) ?_
  exact horizontal M f (X:=X × Adjacent Q σ) (e:=extend e (duo (tile M))) (w:=fun z => w z.1)
    (r:=fun z => z.2.1.1) (p:=fun z => z.2.1.2) (q:=fun z => z.2.2.2)
    v.weaken (duoSign e (tile M)) (duoLeft e (tile M)) (duoRight e (tile M)) (fun z => z.2.2.1)

theorem below (v : W e w) :
    L e (duo (tile M)) (fun x => (grid (localAt M f (w x))).vertical) := by
  refine doBelow (σ:=Mark Q σ) (c:=tile M) (m:=fun x => localAt M f (w x)) (neighbors M f v) ?_
  exact vertical M (X:=X × Adjacent Q σ) (e:=extend e (duo (tile M)))
    (p:=fun z => z.2.1.2) (q:=fun z => z.2.2.2) (duoLeft e (tile M)) (duoRight e (tile M))

theorem initial (v : W e w) :
    L e (letter (tile M)) (fun x => (grid (localAt M f (w x))).initial) := by
  refine doInitial (σ:=Mark Q σ) (c:=tile M) (m:=fun x => localAt M f (w x)) (symbols M f v) ?_
  exact begins M (X:=X × Message Q σ) (e:=extend e (letter (tile M)))
    (p:=fun z => z.2.2) (letterRight e (tile M)) (fun z => z.2.1)

theorem final (v : W e w) :
    L e (letter (tile M)) (fun x => (grid (localAt M f (w x))).final) := by
  refine doFinal (σ:=Mark Q σ) (c:=tile M) (m:=fun x => localAt M f (w x)) (symbols M f v) ?_
  exact ends M (X:=X × Message Q σ) (e:=extend e (letter (tile M)))
    (p:=fun z => z.2.2) (letterRight e (tile M)) (fun z => z.2.1)

structure Tables (e : X → Word) (c : γ → Word) (B : X → Tile.Square γ) : Prop where
  inj : ∀ x y, c x = c y → x = y
  tiles : L e c (fun x => (B x).tiles)
  horizontal : L e (duo c) (fun x => (B x).horizontal)
  vertical : L e (duo c) (fun x => (B x).vertical)
  initial : L e (letter c) (fun x => (B x).initial)
  final : L e (letter c) (fun x => (B x).final)

theorem machine (v : W e w) :
    Tables e (tile M) (fun x => grid (M.localize ((w x).map f))) :=
  ⟨tile_inj M,panels M f v,across M f v,below M f v,initial M f v,final M f v⟩

theorem board (D : Device Q σ) (v : Bool) (h : W e w) :
    Tables e (tile (D.chosen v).pad) (fun x => D.board v (w x)) :=
  machine (D.chosen v).pad D.code h

theorem board_code (D : Device Q σ) (v : Bool) (h : W e w) :
    ∃ c : Pane Q σ → Word, (∀ a b, c a = c b → a = b) ∧
      L e c (fun x => (D.board v (w x)).tiles) ∧
      L e (duo c) (fun x => (D.board v (w x)).horizontal) ∧
      L e (duo c) (fun x => (D.board v (w x)).vertical) ∧
      L e (letter c) (fun x => (D.board v (w x)).initial) ∧
      L e (letter c) (fun x => (D.board v (w x)).final) := by
  have a := board D v h
  exact ⟨_,a.inj,a.tiles,a.horizontal,a.vertical,a.initial,a.final⟩
end IK.Emit.Mid
