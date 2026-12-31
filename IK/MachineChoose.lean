import IK.MachineMidpoint
/-! Recover the two recursive subgames by varying just the next
row's first request. The earlier midpoint is the same in both. -/
namespace IK.Machine.Midpoint
open Tile
variable {σ : Type} [DecidableEq σ] {L : Local σ} {m k n : Nat} {r p : Line σ}

def source (r : Line σ) : Tape σ := fun i => (r i).2.tape.center.src
def middle (r : Line σ) : Tape σ := fun i => (r i).2.tape.center.mid
def target (r : Line σ) : Tape σ := fun i => (r i).2.tape.center.dst

theorem control (t : Whole (grid L) m k r) (i) (b : i < size m) :
    (r i).2.ctl = (r 0).2.ctl := by
  induction i with
  | zero => rfl
  | succ i ih => exact (hor L (t.adj i b)).2.2.1.symm.trans (ih (by omega))

theorem cursor (t : Whole (grid L) m k r) (l : (r 0).2.tape.left = none)
    (i) (b : i < size m) : (r i).2.index = L.cap i := by
  induction i with
  | zero =>
    rw [(good L (t.tile _ b)).1 l]
    simp [Local.cap]
  | succ i ih =>
    rw [(hor L (t.adj i b)).2.2.2.1,ih (by omega),L.cap_step i]
    simp [Local.cap,base]

theorem right_edge (d : k + n + 1 = size m) (t : Whole (grid L) m k r)
    (z : Runs (grid L) m (k+1) n r) : (r (size m-1)).2.tape.right = none := by
  induction n generalizing k r with
  | zero => exact (final L (t.final (by omega))).1
  | succ n ih =>
    obtain ⟨s,_,a,v,w⟩ := z false
    have := pos m
    exact (ver L (v (by omega) (size m-1) (by omega))).2.1.mpr
      (ih (by omega) a w)

theorem read_window (t : Whole (grid L) m k r)
    (l : (r 0).2.tape.left = none) (b : (r (size m-1)).2.tape.right = none)
    (i) (e : i < size m) :
    project (r i).2.tape = window (size m) (source r) i := by
  have left : (r i).2.tape.left.map Triple.src =
      if i = 0 then none else some (source r (i-1)) := by
    split
    · next q => rw [q,l]; rfl
    · have h : i-1+1 = i := by omega
      have g := (hor L (t.adj (i-1) (by omega))).2.1
      rw [h] at g; rw [g]; rfl
  have right : (r i).2.tape.right.map Triple.src =
      if i+1 < size m then some (source r (i+1)) else none := by
    split
    · next q => rw [(hor L (t.adj _ q)).1]; rfl
    · rw [show i = size m-1 by omega,b]; rfl
  unfold window project
  rw [← left,← right]
  rfl

theorem follow (q : 1 < size m) (t : Whole (grid L) m k r)
    (l : (p 0).2.tape.left = none) (v : Follows (grid L) m p r) {u} (c : (r 0).1 = u) :
    (r 0).2.tape.left = none ∧
    agree (size m) (source r) (if u then middle p else source p) ∧
    agree (size m) (target r) (if u then target p else middle p) := by
  have a := (ver L (v 0 (pos m))).1.mp l
  have e := ((hor L (t.adj 0 q)).2.2.2.2 a).trans c
  have pair (i) (b : i < size m) :
      source r i = (if u then middle p else source p) i ∧
      target r i = (if u then target p else middle p) i := by
    have h := (ver L (v i b)).2.2
    rw [control t i b,e] at h
    cases u <;> exact h
  exact ⟨a,fun i b => (pair i b).1,fun i b => (pair i b).2⟩

theorem descend (q : 1 < size m) (d : k+n+1 = size m)
    (t : Whole (grid L) m k r) (l : (r 0).2.tape.left = none)
    (z : Runs (grid L) m (k+1) n r) :
    Reach L (size m) n (source r) (target r) := by
  induction n generalizing k r with
  | zero =>
    intro i b
    have h : (r i).2.ctl.last = true := by
      rw [control t i b,← control t (size m-1) (by omega)]
      exact (final L (t.final (by omega))).2
    have g := (good L (t.tile i b)).2.2 h
    rw [read_window t l (right_edge (n:=0) d t z) i b] at g
    exact g
  | succ n ih =>
    have child (u : Bool) : Reach L (size m) n
        (if u then middle r else source r) (if u then target r else middle r) := by
      obtain ⟨s,c,a,b,p⟩ := z u
      obtain ⟨e,f,g⟩ := follow q a l (b (by omega)) c
      exact substReach L (ih (by omega) a e p) f g
    exact ⟨middle r,child false,child true⟩

theorem read (q : 1 < size m) (t : (grid L).wins m) :
    ∃ g, L.won (size m) g ∧ Reach L (size m) (size m-1) L.inputAt g := by
  let p : Line σ := fun _ => (false,
    ⟨⟨none,⟨L.blank,L.blank,L.blank⟩,none⟩,⟨false,false,false,false⟩,0⟩)
  have z : Runs (grid L) m 0 (size m-1+1) p := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ size m)]
    exact runs p t
  obtain ⟨r,_,b,_,h⟩ := z false
  have start := init L (b.init rfl)
  have first (i) (a : i < size m) : source r i = L.inputAt i ∧ L.accepts (target r i) = true := by
    have e : (r i).2.ctl.first = true := by rw [control b i a]; exact start.2
    have g := (good L (b.tile i a)).2.1 e
    rw [cursor b start.1 i a,L.read] at g
    exact g
  exact ⟨target r,fun i a => (first i a).2,
    substReach L (descend q (by omega) b start.1 h) (fun i a => (first i a).1) (fun _ _ => rfl)⟩
end IK.Machine.Midpoint
