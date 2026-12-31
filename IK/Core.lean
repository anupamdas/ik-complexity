import Std
/-! Fischer Servi–Simpson semantics. The carrier may be any small type.
The point in the definition of validity makes the empty case immaterial. -/
namespace IK
inductive F (α : Type) where
  | atom (p : α)
  | bot
  | conj (a b : F α)
  | disj (a b : F α)
  | impl (a b : F α)
  | box (a : F α)
  | dia (a : F α)
deriving DecidableEq, Repr
variable {α β : Type}

namespace F
def top : F α := impl bot bot
def iffF (a b : F α) := conj (impl a b) (impl b a)
def md : F α → Nat
 | atom _ | bot => 0
 | conj a b | disj a b | impl a b => max a.md b.md
 | box a | dia a => a.md + 1
def len : F α → Nat
 | atom _ | bot => 1
 | conj a b | disj a b | impl a b => 1 + a.len + b.len
 | box a | dia a => 1 + a.len
def subs : F α → List (F α)
 | atom p => [atom p]
 | bot => [bot]
 | conj a b => conj a b :: a.subs ++ b.subs
 | disj a b => disj a b :: a.subs ++ b.subs
 | impl a b => impl a b :: a.subs ++ b.subs
 | box a => box a :: a.subs
 | dia a => dia a :: a.subs
theorem mem_subs (a : F α) : a ∈ a.subs := by cases a <;> simp [subs]
def rename (g : α → β) : F α → F β
 | atom p => atom (g p)
 | bot => bot
 | conj a b => conj (rename g a) (rename g b)
 | disj a b => disj (rename g a) (rename g b)
 | impl a b => impl (rename g a) (rename g b)
 | box a => box (rename g a)
 | dia a => dia (rename g a)
end F

structure Model (α : Type) where
  W : Type
  le : W → W → Prop
  R : W → W → Prop
  V : α → W → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  forth : ∀ {x y u}, R x y → le x u → ∃ v, R u v ∧ le y v
  back : ∀ {x y v}, R x y → le y v → ∃ u, R u v ∧ le x u
  mono : ∀ {p x y}, le x y → V p x → V p y

namespace Model
def Tr (M : Model α) := ∀ ⦃x y z⦄, M.R x y → M.R y z → M.R x z
def ReflR (M : Model α) := ∀ x, M.R x x
def sat (M : Model α) : F α → M.W → Prop
 | .atom p, x => M.V p x
 | .bot, _ => False
 | .conj a b, x => M.sat a x ∧ M.sat b x
 | .disj a b, x => M.sat a x ∨ M.sat b x
 | .impl a b, x => ∀ y, M.le x y → M.sat a y → M.sat b y
 | .box a, x => ∀ y, M.le x y → ∀ z, M.R y z → M.sat a z
 | .dia a, x => ∃ y, M.R x y ∧ M.sat a y

variable (M : Model α)
theorem persist (a : F α) {x y : M.W} (xy : M.le x y) : M.sat a x → M.sat a y := by
  induction a generalizing x y with
  | atom p => exact M.mono xy
  | bot => exact id
  | conj a b ia ib => exact fun h => ⟨ia xy h.1, ib xy h.2⟩
  | disj a b ia ib => exact Or.imp (ia xy) (ib xy)
  | impl a b | box a => exact fun h z hz => h z (M.trans xy hz)
  | dia a ia =>
    rintro ⟨z,h,t⟩
    obtain ⟨w,r,l⟩ := M.forth h xy
    exact ⟨w,r,ia l t⟩

theorem eq_at {x : M.W} {a b : F α} (e : M.sat (a.iffF b) x) :
    M.sat a x ↔ M.sat b x := ⟨e.1 x (M.refl x), e.2 x (M.refl x)⟩

theorem always {x : M.W} : M.sat .top x := fun _ _ h => h

theorem box_pass (t : M.Tr) {x y : M.W} (r : M.R x y) (a : F α)
    (h : M.sat (.box a) x) : M.sat (.box a) y := by
  intro u l v p
  obtain ⟨w,s,q⟩ := M.back r l
  exact h w q v (t s p)

theorem dia_pass (t : M.Tr) {x y : M.W} (r : M.R x y) (a : F α)
    (h : M.sat (.dia a) y) : M.sat (.dia a) x := by
  obtain ⟨z,s,p⟩ := h
  exact ⟨z,t r s,p⟩
end Model

inductive Logic where | k | k4 | s4
deriving DecidableEq, Repr
def Fits (L : Logic) (M : Model α) : Prop :=
  match L with
  | .k => True
  | .k4 => M.Tr
  | .s4 => M.Tr ∧ M.ReflR

def Valid (L : Logic) (a : F α) := ∀ M : Model α, Fits L M → ∀ x, M.sat a x

theorem weaken {a : F α} {L : Logic} (h : Valid .k a) : Valid L a :=
  fun M _ => h M trivial
theorem fromK4 {a : F α} (h : Valid .k4 a) : Valid .s4 a :=
  fun M t => h M t.1

theorem fits_trans {L : Logic} {M : Model α} (hl : L ≠ .k) (t : Fits L M) :
    M.Tr := by cases L with
  | k => contradiction
  | k4 => exact t
  | s4 => exact t.1

/-- Preservation on propositional formulas by a relation with both lifts. -/
theorem ipc_transfer (M : Model α) (N : Model β)
    (S : M.W → N.W → Prop) (f : α → β)
    (forth : ∀ {x y u}, S x y → M.le x u → ∃ v, S u v ∧ N.le y v)
    (back : ∀ {x y v}, S x y → N.le y v → ∃ u, S u v ∧ M.le x u)
    (agree : ∀ {x y}, S x y → ∀ p, M.V p x ↔ N.V (f p) y)
    (a : F α) (zero : a.md = 0) {x y} (s : S x y) :
    M.sat a x ↔ N.sat (a.rename f) y := by
  induction a generalizing x y with
  | atom p => exact agree s p
  | bot => exact Iff.rfl
  | box a | dia a => simp [F.md] at zero
  | conj a b ia ib =>
    simp only [F.md] at zero
    exact and_congr (ia (by omega) s) (ib (by omega) s)
  | disj a b ia ib =>
    simp only [F.md] at zero
    exact or_congr (ia (by omega) s) (ib (by omega) s)
  | impl a b ia ib =>
    simp only [F.md] at zero
    constructor
    · intro h v l av
      obtain ⟨u,t,m⟩ := back s l
      exact (ib (by omega) t).mp (h u m ((ia (by omega) t).mpr av))
    · intro h u l au
      obtain ⟨v,t,m⟩ := forth s l
      exact (ib (by omega) t).mpr (h v m ((ia (by omega) t).mp au))

/-- Lemma 2.1, with all source letters paired via f. -/
theorem copying (M : Model α) (w : M.W) (Y : α) (f : α → α)
    (h : ∀ p, M.sat (.impl (.atom p) (.box (.impl (.atom Y) (.atom (f p))))) w)
    (g : ∀ p, M.sat (.impl (.dia (.conj (.atom Y) (.atom (f p)))) (.atom p)) w)
    (a : F α) (z : a.md = 0) {x y} (l : M.le w x) (r : M.R x y) (t : M.V Y y) :
    M.sat a x ↔ M.sat (a.rename f) y := by
  apply ipc_transfer M M (fun u v => M.le w u ∧ M.R u v ∧ M.V Y v) f _ _ _ a z ⟨l,r,t⟩
  · rintro u v u' ⟨wu,uv,tv⟩ uu
    obtain ⟨v',s,m⟩ := M.forth uv uu
    exact ⟨v',⟨M.trans wu uu,s,M.mono m tv⟩,m⟩
  · rintro u v v' ⟨wu,uv,tv⟩ vv
    obtain ⟨u',s,m⟩ := M.back uv vv
    exact ⟨u',⟨M.trans wu m,s,M.mono vv tv⟩,m⟩
  · rintro u v ⟨wu,uv,tv⟩ p
    exact ⟨fun hp => h p u wu hp u (M.refl u) v uv v (M.refl v) tv,
      fun hv => g p u wu ⟨v,uv,tv,hv⟩⟩
end IK
