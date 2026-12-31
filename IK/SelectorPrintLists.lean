import IK.SelectorPrintPlay
import IK.SelectorPrintWindows

/-! Filtering the possible pairs by the printed local tables, preserving
order and multiplicity. -/
namespace IK.Emit.Sel
open F Resource Resource.Stack Resource.Stack.Code Dict Classical Select Tile
variable {X α β γ : Type} {e : X → Word} {c : γ → Word} {n i : X → Nat}
  {l : X → List α} {k : α → Word} {G : X → Game γ} {v : X → α}

theorem packed_empty (s : List Word) : Dict.pack s = [] ↔ s = [] := by
  cases s with
  | nil => simp [Dict.pack]
  | cons a t => simp [Dict.pack,pair,frame]

theorem member (t : L e k l) (h : ∀ a b, k a = k b → a = b) (p : W e (fun x => k (v x))) :
    B e (fun x => v x ∈ l x) := by
  have b : B (extend e k) (fun z => z.2 = v z.1) :=
    (W.equals argument p.weaken).congr (fun z => ⟨h _ _,fun h => congrArg k h⟩)
  have f := Mid.filter_l (p:=fun x y => y = v x) t b
  apply (W.equals f (.const [])).not.congr
  intro x; simp [packed_empty,List.filter_eq_nil_iff]

theorem letter_unique (u : ∀ a b, c a = c b → a = b) (a b) :
    Mid.letter c a = Mid.letter c b → a = b := by
  intro h; obtain ⟨s,t⟩ := Mid.pair_inj h
  exact Prod.ext (by simpa [Mid.sign] using s) (u _ _ t)

theorem duo_unique (u : ∀ a b, c a = c b → a = b) (a b) :
    Mid.duo c a = Mid.duo c b → a = b := by
  intro h; obtain ⟨s,t⟩ := Mid.pair_inj h
  exact Prod.ext (letter_unique u _ _ s) (letter_unique u _ _ t)

abbrev Double (γ : Type) := Tile.Letter γ × Tile.Letter γ
variable {S : X → Square γ}

theorem letters (t : Mid.Tables e c S) : L e (Mid.letter c) (fun x => (S x).letters) :=
  Mid.products (.const [false,true]) t.tiles

theorem pairs (t : Mid.Tables e c S) : L e (Mid.duo c) (fun x => (S x).pairs) :=
  Mid.products (letters t) (letters t)

theorem allowedPair (t : Mid.Tables e c S) {f : X → List (Double γ)}
    (p : L e (Mid.duo c) f) :
    B (extend e (Mid.duo c)) (fun z => z.2 ∈ f z.1) :=
  member (v:=Prod.snd) p.weaken (duo_unique t.inj) argument

theorem allowedCorner (t : Mid.Tables e c S) {f : X → List (Tile.Letter γ)}
    (p : L e (Mid.letter c) f) :
    B (extend e (Mid.duo c)) (fun z => z.2.1 ∈ f z.1) :=
  member (e:=extend e (Mid.duo c)) (v:=fun z => z.2.1) p.weaken (letter_unique t.inj)
    (Mid.split_left (p:=Prod.snd) (a:=Mid.letter c) (b:=Mid.letter c) argument)

def ticket (G : Game γ) (n : Nat) (t : Ban γ) :=
  impl (Cond.emitC n t.1) (Tile.pairBan (pattern G n) false true t.2.1 t.2.2)

def BanList (e : X → Word) (c : γ → Word) (G : X → Game γ) (n : X → Nat)
    (f : X → List (Ban γ)) :=
  L e (fun y => stream y (ident (badge c))) (fun x =>
    (f x).map fun t => (ticket (G x) (n x) t).rename Select.emit)

theorem BanList.append {f g : X → List (Ban γ)}
    (h : BanList e c G n f) (j : BanList e c G n g) :
    BanList e c G n (fun x => f x ++ g x) := by
  unfold BanList
  simp only [List.map_append]
  exact L.append h j

theorem family (t : Mid.Tables e c S) (h : N e n) {a : X → Cond}
    (j : Tree e (ident (badge c)) (fun x => (Cond.emitC (n x) (a x)).rename Select.emit))
    {allowed : X → Double γ → Bool}
    (b : B (extend e (Mid.duo c)) (fun z => allowed z.1 z.2 = true)) :
    BanList e c G n (fun x => (S x).family (a x) (allowed x)) := by
  have f := (pairs t).filter (p:=fun x y => !(allowed x y))
    (b.not.congr (by intro z; simp))
  have p := pairBan (G:=fun z => G z.1) (p:=Prod.snd) (c:=c)
    (e:=extend e (Mid.duo c)) h.weaken argument
  unfold BanList
  simp only [Square.family,List.map_map]
  apply f.map (f:=fun x y => (ticket (G x) (n x) (a x,y)).rename Select.emit)
  exact (j.weaken.arr p).congr (fun _ => rfl)

theorem bans [DecidableEq γ] (t : Mid.Tables e c S) (h : N e n) :
    BanList e c G (fun x => n x + n x) (fun x => ((S x).game (n x)).bans) := by
  have p := h.add h
  apply BanList.append
  · apply BanList.append
    · apply BanList.append
      · apply family (a:=fun x => Cond.horizontal (n x)) t p (horizontal h)
        exact (allowedPair t t.horizontal).congr (by intro; simp)
      · apply family (a:=fun x => Cond.vertical (n x)) t p (vertical h)
        exact (allowedPair t t.vertical).congr (by intro; simp)
    · apply family (a:=fun x => Cond.constBits false false (n x + n x)) t p (printConstBits p false false)
      exact (allowedCorner t t.initial).congr (by intro; simp)
  · apply family (a:=fun x => Cond.constBits false true (n x + n x)) t p (printConstBits p false true)
    exact (allowedCorner t t.final).congr (by intro; simp)

theorem meet_renamed {l : X → List (Ban γ)} (s : BanList e c G n l) :
    Tree e (ident (badge c)) (fun x =>
      (Select.each (l x) (ticket (G x) (n x))).rename Select.emit) := by
  have p : Tree (extend e (fun y => stream y (ident (badge c)))) (ident (badge c))
      (fun z => z.2) := argument
  apply (Tree.each (f:=fun _ => id) s p).congr
  intro x; rw [each_rename,Select.each,List.map_id]; rfl

end IK.Emit.Sel
