import IK.TwinAttach
namespace IK.Rank.Board
open Tile F Select IPC Carry
variable {γ : Type} [DecidableEq γ] {M : Model A} {m d n i j : Nat} {x : M.W}

def val (B : Square γ) (u : Bool) (a : γ) : A := .old (.pub (.bit (B.tiles.idxOf a) u))
def flags (B : Square γ) (d : Nat) : Flag γ → F A
 | .sample => I (d+1)
 | .val u a => disj (Z (d+1)) (atom (val B u a))
 | .start => mark .start
 | .done => mark .done
 | .active => mark .active
 | .spent => mark .spent
 | .bit _ _ => bot
def read (B : Square γ) (m d : Nat) : Flag γ → F A
 | .bit k b => if k < count m d then on d (addr m d k) (P d b)
      else on d (addr m d (k-count m d)) (P (d+1) b)
 | a => flags B d a
def model (B : Square γ) (m d : Nat) (M : Model A) : Model (Flag γ) :=
  {M with V := fun q x => M.sat (read B m d q) x,mono := fun h => M.persist _ h}

abbrev Place := Bool × Bool
def printed (B : Square γ) (d) := play B.tiles (fun p => (flags B d p).rename Sum.inl)
  (fun t : Place => conj (atom (Sum.inr (false,t.1) : D)) (atom (.inr (true,t.2))))
def big (B : Square γ) (n) := board (B.game n) (n+n)
def position (n i j : Nat) (p : Place) :=
  pack n (bump (size n) i p.1) (bump (size n) j p.2)
theorem small (a : i < size n) (b) : bump (size n) i b < size n := by
  cases b; exact a; exact Nat.mod_lt _ (pos _)

variable (B : Square γ)
theorem decode (a : i < size (count m d)) (j : Nat) :
    (model B m d M).sat (code (count m d+count m d) (pack (count m d) i j)) x ↔
      M.sat (coord m d d i) x ∧ M.sat (coord m d (d+1) j) x := by
  rw [code,each_sat,coord_iff,coord_iff]
  have low (k) (e : k < count m d) :
      read B m d (.bit k ((pack (count m d) i j).testBit k)) =
        on d (addr m d k) (P d (i.testBit k)) := by
    rw [read,if_pos e,pack,size,Nat.testBit_two_pow_mul_add j a,if_pos e]
  have high (k) (e : count m d ≤ k) :
      read B m d (.bit k ((pack (count m d) i j).testBit k)) =
        on d (addr m d (k-count m d)) (P (d+1) (j.testBit (k-count m d))) := by
    rw [read,if_neg (Nat.not_lt.mpr e),pack,size,Nat.testBit_two_pow_mul_add j a,if_neg (Nat.not_lt.mpr e)]
  simp only [List.mem_range]
  change (∀ k, k < _ → M.sat (read B m d (.bit k _)) x) ↔ _
  constructor
  · intro g
    constructor
    · intro k e; rw [← low k e]; exact g _ (by omega)
    · intro k e
      have u := g (count m d+k) (by omega)
      rw [high _ (by omega),Nat.add_sub_cancel_left] at u; exact u
  · rintro ⟨f,g⟩ k e
    by_cases b : k < count m d
    · rw [low _ b]; exact f k b
    · rw [high _ (by omega)]; exact g _ (by omega)

def Matches (m d i j : Nat) (a : F D) (b : F (Flag γ)) :=
  ∀ (M : Model A) (x : M.W), M.sat (sub (actual m d i j) a) x ↔ (model B m d M).sat b x
end IK.Rank.Board

namespace IK.Rank.Board
open Tile F Select IPC Carry
variable {γ : Type} [DecidableEq γ] {M : Model A} {m d n i j : Nat} {x : M.W} {B : Square γ}
namespace Matches
variable {a c : F D} {b f : F (Flag γ)} {ι : Type}
theorem both (u : Matches B m d i j a b) (v : Matches B m d i j c f) :
    Matches B m d i j (conj a c) (conj b f) := fun M x => and_congr (u M x) (v M x)
theorem either (u : Matches B m d i j a b) (v : Matches B m d i j c f) :
    Matches B m d i j (disj a c) (disj b f) := fun M x => or_congr (u M x) (v M x)
theorem arr (u : Matches B m d i j a b) (v : Matches B m d i j c f) :
    Matches B m d i j (impl a c) (impl b f) := fun M _ =>
  forall_congr' fun y => imp_congr Iff.rfl (imp_congr (u M y) (v M y))
theorem every {l : List ι} {f : ι → F D} {g : ι → F (Flag γ)}
    (h : ∀ a, Matches B m d i j (f a) (g a)) : Matches B m d i j (each l f) (each l g) := by
  induction l with
  | nil => exact fun _ _ => Iff.rfl
  | cons a l ih => exact (h a).both ih
theorem someOf {l : List ι} {f : ι → F D} {g : ι → F (Flag γ)}
    (h : ∀ a, Matches B m d i j (f a) (g a)) : Matches B m d i j (someF l f) (someF l g) := by
  induction l with
  | nil => exact fun _ _ => Iff.rfl
  | cons a l ih => exact (h a).either ih

theorem lit (q : Flag γ) (z : ∀ i b, q ≠ .bit i b) :
    Matches B m d i j ((flags B d q).rename Sum.inl) (atom q) := by
  cases q <;> first | exact fun _ _ => Iff.rfl | exact False.elim (z _ _ rfl)

variable (B) (ha : i < size (count m d)) (b : j < size (count m d))
include ha
theorem commit (p u t) : Matches B m d i j ((printed B d).commit p u t)
    ((big B (count m d)).commit (position (count m d) i j p) u t) := by
  intro M x
  exact forall_congr' fun y => imp_congr Iff.rfl (imp_congr
    (and_congr Iff.rfl (decode B (M:=M) (x:=y) (small ha p.1) (bump _ j p.2)).symm) Iff.rfl)
theorem res (p u) : Matches B m d i j ((printed B d).respond p u)
    ((big B (count m d)).respond (position (count m d) i j p) u) :=
  someOf (l:=B.tiles) (commit B ha p u)
theorem fill (p) : Matches B m d i j ((printed B d).filled p)
    ((big B (count m d)).filled (position (count m d) i j p)) :=
  (res B ha p false).either (res B ha p true)
theorem beginAt : Matches B m d i j ((printed B d).beginAt (false,false))
    ((big B (count m d)).beginAt (pack (count m d) i j)) :=
  ((lit .active (by simp)).arr ((lit .spent (by simp)).either (fill B ha (false,false)))).arr
    (lit .start (by simp))
theorem unique : Matches B m d i j (excl (printed B d) (false,false))
    (excl (big B (count m d)) (pack (count m d) i j)) :=
  every (l:=B.tiles) fun u => every (l:=B.tiles) fun v =>
    ((lit .active (by simp)).both ((commit B ha (false,false) false u).both
      (commit B ha (false,false) true v))).arr (lit .spent (by simp))
theorem pair (p : Place) (u v : Letter γ) :
    Matches B m d i j (pairBan (printed B d) (false,false) p u v)
      (pairBan (big B (count m d)) (pack (count m d) i j) (position (count m d) i j p) u v) :=
  ((lit .done (by simp)).both ((commit B ha (false,false) u.1 u.2).both
    (commit B ha p v.1 v.2))).arr (lit .spent (by simp))
theorem moves (l : List Place) : Matches B m d i j (two (printed B d) (false,false) l)
    (two (big B (count m d)) (pack (count m d) i j) (l.map (position (count m d) i j))) := by
  have g (u) : Matches B m d i j ((printed B d).goal (false,false) u l)
      ((big B (count m d)).goal (pack (count m d) i j) u (l.map (position (count m d) i j))) := by
    cases l with
    | nil => exact ((res B ha (false,false) u).both (lit .done (by simp))).arr (lit .spent (by simp))
    | cons s l => exact (res B ha (false,false) u).arr ((lit .spent (by simp)).either (fill B ha s))
  have p (u) := (lit .active (by simp)).arr ((g u).arr
    ((lit .spent (by simp)).either (fill B ha (false,false))))
  exact (p false).both (p true)
end Matches
end IK.Rank.Board
