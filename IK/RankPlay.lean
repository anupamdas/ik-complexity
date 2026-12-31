import IK.RankZero
namespace IK.Rank
open Tile F Select IPC Carry
variable {M : Model A} {m d i : Nat} {x : M.W}

def bitF (m : Nat) : Nat → Nat → Bool → F A
 | 0,k,v => atom (.pub (.bit k v))
 | d+1,k,v => on d (addr m d k) (P d v)
def raw (d : Nat) : Flag Bool → F A
 | .sample => I d
 | .val u v => disj (Z d) (mark (.val u v))
 | a => mark a
def asFlag (m d : Nat) : Flag Bool → F A
 | .bit k v => bitF m d k v
 | a => raw d a
def table (m d : Nat) (M : Model A) : Model (Flag Bool) :=
  { M with V := fun q x => M.sat (asFlag m d q) x,mono := fun h => M.persist _ h }

def gameForm (d) := play [false,true] (fun p => (raw d p).rename Sum.inl)
  (fun b => atom (Sum.inr b : T))
def sq (m d) := board (game (width m d)) (width m d)
def assign (m d i) (t : Tag) :=
  inp atom (fun b => addr m d (if decide (t = .step) && b then i+1 else i))
def Corr (m d i) (t : Tag) (a : F T) (b : F (Flag Bool)) :=
  ∀ (M : Model A) (x : M.W), M.sat (sub (assign m d i t) a) x ↔ (table m d M).sat b x

namespace Corr
variable {t : Tag} {a c : F T} {b f : F (Flag Bool)} {ι : Type}
theorem both (u : Corr m d i t a b) (v : Corr m d i t c f) :
    Corr m d i t (conj a c) (conj b f) := fun M x => and_congr (u M x) (v M x)
theorem either (u : Corr m d i t a b) (v : Corr m d i t c f) :
    Corr m d i t (disj a c) (disj b f) := fun M x => or_congr (u M x) (v M x)
theorem arr (u : Corr m d i t a b) (v : Corr m d i t c f) :
    Corr m d i t (impl a c) (impl b f) := fun M _ =>
  forall_congr' fun y => imp_congr Iff.rfl (imp_congr (u M y) (v M y))
theorem every {l : List ι} {f : ι → F T} {g : ι → F (Flag Bool)}
    (h : ∀ a, Corr m d i t (f a) (g a)) : Corr m d i t (each l f) (each l g) := by
  induction l with
  | nil => exact fun _ _ => Iff.rfl
  | cons a l ih => exact (h a).both ih
theorem someOf {l : List ι} {f : ι → F T} {g : ι → F (Flag Bool)}
    (h : ∀ a, Corr m d i t (f a) (g a)) : Corr m d i t (someF l f) (someF l g) := by
  induction l with
  | nil => exact fun _ _ => Iff.rfl
  | cons a l ih => exact (h a).either ih

def loc (i) (t : Tag) (b : Bool) := if decide (t = .step) && b then i+1 else i
theorem read (w) : M.sat (addr m d w) x ↔ (table m d M).sat (code (width m d) w) x := by
  cases d <;> rw [addr,code,each_sat,each_sat] <;> exact Iff.rfl

theorem commit (b u a) : Corr m d i t ((gameForm d).commit b u a)
    ((sq m d).commit (loc i t b) u a) := by
  intro M x
  exact forall_congr' fun y => imp_congr Iff.rfl
    (imp_congr (and_congr Iff.rfl (read (m:=m) (d:=d) (M:=M) (x:=y) (loc i t b))) Iff.rfl)
theorem res (b u) : Corr m d i t ((gameForm d).respond b u)
    ((sq m d).respond (loc i t b) u) := someOf (l:=[false,true]) (commit b u)
theorem fill (b) : Corr m d i t ((gameForm d).filled b) ((sq m d).filled (loc i t b)) :=
  (res b false).either (res b true)
theorem lit (q : Flag Bool) (z : ∀ i b, q ≠ .bit i b) :
    Corr m d i t ((raw d q).rename Sum.inl) (atom q) := by
  cases q <;> first | exact fun _ _ => Iff.rfl | exact False.elim (z _ _ rfl)
theorem beginAt : Corr m d i .first ((gameForm d).beginAt false) ((sq m d).beginAt i) :=
  ((lit .active (by simp)).arr ((lit .spent (by simp)).either (fill false))).arr
    (lit .start (by simp))
theorem unique : Corr m d i .any (excl (gameForm d) false) (excl (sq m d) i) :=
  every (l:=[false,true]) fun a => every (l:=[false,true]) fun b =>
    ((lit .active (by simp)).both ((commit false false a).both
      (commit false true b))).arr (lit .spent (by simp))
theorem pair (p q : Letter Bool) : Corr m d i t (pairBan (gameForm d) false true p q)
    (pairBan (sq m d) (loc i t false) (loc i t true) p q) :=
  ((lit .done (by simp)).both ((commit false p.1 p.2).both
    (commit true q.1 q.2))).arr (lit .spent (by simp))
theorem moves (l : List Bool) : Corr m d i t (two (gameForm d) false l)
    (two (sq m d) (loc i t false) (l.map (loc i t))) := by
  have g (u) : Corr m d i t ((gameForm d).goal false u l)
      ((sq m d).goal (loc i t false) u (l.map (loc i t))) := by
    cases l with
    | nil => exact ((res false u).both (lit .done (by simp))).arr (lit .spent (by simp))
    | cons s l => exact (res false u).arr ((lit .spent (by simp)).either (fill s))
  have p (u) := (lit .active (by simp)).arr ((g u).arr
    ((lit .spent (by simp)).either (fill false)))
  exact (p false).both (p true)
end Corr
end IK.Rank
