import IK.TransduceBoard
import IK.EmitNames
import IK.PrintTree
/-! Reading a numbered tile and recognizing table membership on ordered
lists of codes. The first occurrence is used, including for repeated tiles. -/
namespace IK.Emit.Mid
open Resource Resource.Stack Resource.Stack.Code Tile
variable {X α β γ : Type} {e : X → Word} {a : α → Word} {b : β → Word}
  {c : γ → Word} {s : X → Square γ} {l : X → List α} {x : X → α}

theorem Tables.weaken {k : α → Word} (t : Tables e c s) :
    Tables (extend e k) c (fun z => s z.1) :=
  ⟨t.inj,t.tiles.weaken,t.horizontal.weaken,t.vertical.weaken,t.initial.weaken,t.final.weaken⟩

theorem product_inj (h : ∀ x y, a x = a y → x = y) (g : ∀ x y, b x = b y → x = y) :
    ∀ x y, productCode a b x = productCode a b y → x = y := by
  rintro ⟨u,v⟩ ⟨r,s⟩ t
  exact Prod.ext (h _ _ (by simpa [productCode] using congrArg Code.left t))
    (g _ _ (by simpa [productCode] using congrArg Code.right t))

theorem letter_inj (h : ∀ x y, c x = c y → x = y) :
    ∀ x y, letter c x = letter c y → x = y :=
  product_inj (by intro x y; simp [sign]) h

theorem duo_inj (h : ∀ x y, c x = c y → x = y) :
    ∀ x y, duo c x = duo c y → x = y :=
  product_inj (letter_inj h) (letter_inj h)

theorem count_list (h : L e a l) : N e (fun s => (l s).length) := by
  apply (h.flat (f:=fun _ _ => [true]) (W.const _)).congr
  intro s
  dsimp only [ones]
  generalize l s = v
  induction v with
  | nil => rfl
  | cons y v ih =>
    rw [List.flatMap_cons,ih,List.length_cons,List.replicate_succ]
    rfl

variable [DecidableEq α]

theorem search_map (i : ∀ x y, a x = a y → x = y) (v : List α) (x : α) :
    Writer.find (a x) (v.map a) = v.idxOf x := by
  rw [Print.find_eq]
  induction v with
  | nil => rfl
  | cons y v ih =>
    rw [List.map_cons,Writer.find,Writer.find,ih]
    simp only [show a x = a y ↔ x = y from ⟨i _ _,congrArg a⟩]

theorem index (i : ∀ x y, a x = a y → x = y) (h : L e a l)
    (u : W e (fun t => a (x t))) :
    N e (fun t => (l t).idxOf (x t)) := by
  apply ((u.both h).map Dict.search_poly).congr
  intro t; rw [Dict.found,search_map i]

theorem member (i : ∀ x y, a x = a y → x = y) (h : L e a l)
    (u : W e (fun t => a (x t))) :
    B e (fun t => x t ∈ l t) := by
  apply ((index i h (x:=x) u).lt (count_list h)).congr
  intro t
  constructor
  · intro j
    by_cases v : x t ∈ l t
    · exact v
    · rw [List.idxOf_eq_length v] at j; exact False.elim (Nat.lt_irrefl _ j)
  · exact List.idxOf_lt_length

theorem Tables.letters (t : Tables e c s) :
    L e (letter c) (fun x => (s x).letters) :=
  products (L.const [false,true]) t.tiles

theorem Tables.pairs (t : Tables e c s) :
    L e (duo c) (fun x => (s x).pairs) :=
  products t.letters t.letters

end IK.Emit.Mid
