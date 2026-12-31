import IK.ReaderRefusal
/-! Construction of the reader's four marker flags. The flags are
upward closures of prescribed addresses. On a live lower sample the
address is unique, so exactly one flag holds. -/
namespace IK.Reader
open F Samples
variable {α ι : Type} {M : Model α} {w : M.W}
abbrev Pair := Bool × Bool

structure Addresses (M : Model α) (w : M.W) (ι : Type) where
  I : F α
  Z : F α
  code : ι → F α
  pi : I.md = 0
  pz : Z.md = 0
  pure : ∀ i, (code i).md = 0
  total : ∀ y, M.le w y → live M I Z y → ∃ i, M.sat (code i) y
  single : ∀ y, M.le w y → live M I Z y → ∀ i j,
    M.sat (code i) y → M.sat (code j) y → i = j

abbrev data (p : F α) : F (Name α Pair) := p.rename Name.data
abbrev marker (p : Pair) : F (Name α Pair) := atom (.mark p)
def left (b : Bool) : F (Name α Pair) := disj (marker (b,false)) (marker (b,true))
def right (b : Bool) : F (Name α Pair) := disj (marker (false,b)) (marker (true,b))

namespace Addresses
variable (a : Addresses M w ι) (u v : ι → Bool)

def label (u v : ι → Bool) (i : ι) : Pair := (u i,v i)
def marks : Marking M w Pair where
  flag p y := ∃ i, M.sat (a.code i) y ∧ p = label u v i
  mono := by
    rintro p x y _ g ⟨i,t,rfl⟩
    exact ⟨i,M.persist _ g t,rfl⟩

abbrev reader := (a.marks u v).cone
abbrev edge := (a.marks u v).bridge

theorem origin (x : M.W) (h : M.le w x) :
    live (a.reader u v) (data a.I) (data a.Z) ((a.edge u v).put x h) ↔ live M a.I a.Z x :=
  and_congr ((a.edge u v).transfer a.pi h) (not_congr ((a.edge u v).transfer a.pz h))

theorem describes {y} (h : M.le w y) (l : live M a.I a.Z y) {i}
    (c : M.sat (a.code i) y) (p : Pair) :
    (a.reader u v).sat (marker p) ((a.edge u v).put y h) ↔ p = label u v i := by
  constructor
  · rintro ⟨j,t,rfl⟩
    rw [a.single y h l j i t c]
  · intro e; exact ⟨i,c,e⟩

theorem unique (y : (a.reader u v).W) (l : live (a.reader u v) (data a.I) (data a.Z) y) :
    ∃ p, ∀ q : Pair, (a.reader u v).sat (marker q) y ↔ q = p := by
  rcases y with ⟨y,h⟩
  have g := (a.origin u v y h).mp l
  obtain ⟨i,c⟩ := a.total _ h g
  exact ⟨_,a.describes u v h g c⟩

theorem lower (i : ι) :
    (a.reader u v).sat (allOf (data a.I) (data a.Z) (data (a.code i))
      (marker (label u v i))) (a.edge u v).root := by
  apply Samples.test.mpr
  rintro ⟨y,h⟩ _ _ e
  exact ⟨i,((a.edge u v).transfer (a.pure i) h).mp e,rfl⟩

theorem adjacent {J : List (Pair × Pair)} {i j : ι}
    (g : (label u v i,label u v j) ∈ J) :
    (a.reader u v).sat (pass J (data a.I) (data a.Z) marker
      (data (a.code i)) (data (a.code j))) (a.edge u v).root :=
  Select.some_sat.mpr ⟨_,g,a.lower u v i,a.lower u v j⟩

theorem match_track {x : M.W} (h : M.le w x) {B : Bool → F α} (pb : ∀ k, (B k).md = 0)
    (t : ι → Bool) (U : Bool → F (Name α Pair))
    (pick : ∀ y i, (a.reader u v).sat (marker (label u v i)) y →
      (a.reader u v).sat (U (t i)) y)
    (r : Represents M x a.I a.Z a.code B t) :
    (a.reader u v).sat (matchBits (data a.I) (data a.Z) (fun b => data (B b)) U)
      ((a.edge u v).put x h) := by
  apply Samples.test.mpr
  rintro ⟨y,h'⟩ e l _
  have g := (a.origin u v y h').mp l
  obtain ⟨i,c⟩ := a.total _ h' g
  have f := ((a.edge u v).transfer (pb (t i)) h').mpr (Samples.test.mp (r i) y e g c)
  have k := pick ((a.edge u v).put y h') i ⟨i,c,rfl⟩
  cases s : t i <;> rw [s] at f k
  · exact .inl ⟨f,k⟩
  · exact .inr ⟨f,k⟩

theorem matches_left {x : M.W} (h : M.le w x) {B : Bool → F α} (pb : ∀ k, (B k).md = 0)
    (r : Represents M x a.I a.Z a.code B u) :
    (a.reader u v).sat (matchBits (data a.I) (data a.Z) (fun b => data (B b)) left)
      ((a.edge u v).put x h) := by
  apply a.match_track u v h pb u _ _ r
  intro y i t
  unfold label at t
  cases e : v i <;> rw [e] at t
  · exact .inl t
  · exact .inr t

theorem matches_right {x : M.W} (h : M.le w x) {B : Bool → F α} (pb : ∀ k, (B k).md = 0)
    (r : Represents M x a.I a.Z a.code B v) :
    (a.reader u v).sat (matchBits (data a.I) (data a.Z) (fun b => data (B b)) right)
      ((a.edge u v).put x h) := by
  apply a.match_track u v h pb v _ _ r
  intro y i t
  unfold label at t
  cases e : u i <;> rw [e] at t
  · exact .inl t
  · exact .inr t

end Addresses
end IK.Reader
