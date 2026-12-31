import IK.RankRules
namespace IK.Rank
open Tile F Select IPC Carry
variable {M : Model A} {m d i w : Nat} {x y : M.W}
def V (p : Letter Bool) := mark (.val p.1 p.2)
def uniqueV (d : Nat) := all d (each Double.alphabet4 fun p => each Double.alphabet4 fun q =>
  if p = q then top else impl (conj (V p) (V q)) (Z d))
def track (f : Letter Bool → Bool) (b : Bool) :=
  someF (Double.alphabet4.filter fun p => f p == b) V
def same (d : Nat) (s : Bool) := Samples.matchBits (I d) (Z d) (P d)
  (track (if s then next else Prod.fst))
def last (m : Nat) : Nat → F A
 | 0 => addr m 0 (size m-1)
 | d+1 => all d (P d true)
def qual (m d : Nat) : Tag → F A
 | .any => top
 | .first => all d (track Prod.fst false)
 | .last => all d (track Prod.fst true)
 | .step => on d (last m d) (track out false)
def inside (d : Nat) (j : Job) := inst (fun p => atom (up p)) (same d) j

theorem unique_iff : M.sat (uniqueV d) x ↔
    ∀ y, M.le x y → Live M d y → ∀ p q, M.sat (V p) y → M.sat (V q) y → p = q := by
  rw [uniqueV,all_iff]
  constructor
  · intro h y l u p q r s
    have g := each_sat.mp (each_sat.mp (h y l u) p (Double.contains _)) q (Double.contains _)
    by_cases b : p = q
    · exact b
    rw [if_neg b] at g
    exact (u.2 (g _ (M.refl y) ⟨r,s⟩)).elim
  · intro h y l u
    refine each_sat.mpr (fun p _ => each_sat.mpr fun q _ => ?_)
    split
    · exact M.always
    · next ne =>
      intro z e t
      exact Classical.byContradiction fun g =>
        ne (h z (M.trans l e) ⟨M.persist _ e u.1,g⟩ p q t.1 t.2)

theorem last_iff (p : Total m d M x) :
    M.sat (last m d) x ↔ M.sat (addr m d (count m d-1)) x := by
  cases d with
  | zero => exact Iff.rfl
  | succ d =>
    have e (k) (a : k < count m d) : (count m (d+1)-1).testBit k = true := by
      change (2^(count m d)-1).testBit k = true
      simp [a]
    rw [last,all_iff,addr_iff]
    constructor
    · intro t j a
      rw [e j a]
      exact on_iff.mpr fun y l v _ => t y l v
    · intro g y l v
      obtain ⟨i,a,u⟩ := p _ (Nat.le_succ _) y l v
      have t := on_iff.mp (g _ a) y l v u
      rw [e i a] at t; exact t

structure Rep (M : Model A) (x : M.W) (m d w : Nat) : Prop where
 total : Total m d M x
 enc : Encodes (table m d M) x (width m d) w
 single : M.sat (uniqueV d) x
namespace Rep
variable (h : Rep M x m d w)
include h
theorem more (e : M.le x y) : Rep M y m d w :=
  ⟨h.total.more e,fun _ a => (table m d M).persist _ e (h.enc _ a),M.persist _ e h.single⟩
theorem digit_at (f : Letter Bool → Bool) (b : Bool)
    (l : M.le x y) (u : Live M d y) (a : i < count m d) (s : M.sat (addr m d i) y) :
    M.sat (track f b) y ↔ f (digit w i) = b := by
  have z : M.sat (V (digit w i)) y :=
    (h.enc i a y l ⟨u.1,(Corr.read _).mp s⟩).resolve_left u.2
  rw [track,some_sat]
  constructor
  · rintro ⟨p,g,t⟩
    rw [← unique_iff.mp h.single y l u p _ t z]
    exact beq_iff_eq.mp (List.mem_filter.mp g).2
  · exact fun g => ⟨_,List.mem_filter.mpr ⟨Double.contains _,beq_iff_eq.mpr g⟩,z⟩

theorem matching (b : Bool) :
    M.sat (same d b) x ↔ M.sat (addr m (d+1) (if b then w+1 else w)) x := by
  let f : Letter Bool → Bool := if b then next else Prod.fst
  let v : Nat := if b then w+1 else w
  have z (i) : f (digit w i) = v.testBit i := by
    cases b; rfl; exact successor _ _
  rw [addr_iff]
  change M.sat (all d (disj (conj (P d false) (track f false))
    (conj (P d true) (track f true)))) x ↔ _
  rw [all_iff]
  constructor
  · intro t i a
    apply on_iff.mpr
    intro y l u g
    have e := h.digit_at f false l u a g
    have j := h.digit_at f true l u a g
    rw [z] at e j
    rcases t y l u with ⟨p,k⟩|⟨p,k⟩
    · rw [e.mp k]; exact p
    · rw [j.mp k]; exact p
  · intro t y l u
    obtain ⟨i,a,g⟩ := h.total d (Nat.le_refl _) y l u
    have p := on_iff.mp (t i a) y l u g
    rw [← z] at p
    cases e : f (digit w i)
    · rw [e] at p; exact .inl ⟨p,(h.digit_at _ _ l u a g).mpr e⟩
    · rw [e] at p; exact .inr ⟨p,(h.digit_at _ _ l u a g).mpr e⟩
end Rep

def Dense (m d : Nat) (M : Model A) (x : M.W) :=
  ∀ i, i < count m d → ∃ y, M.le x y ∧ Live M d y ∧ M.sat (addr m d i) y

namespace Rep
variable (h : Rep M x m d w)
include h
theorem resolve (a : Job) (z : a.2.md = 0) :
    M.sat (inside d a) x ↔ (view M up).sat (ext m (d+1) w a) x := by
  let s : Span M (view M up) :=
    ⟨fun u v => M.le x u ∧ u = v, by
      rintro u _ v ⟨e,rfl⟩ l; exact ⟨v,⟨M.trans e l,rfl⟩,l⟩, by
      rintro u _ v ⟨e,rfl⟩ l; exact ⟨v,⟨M.trans e l,rfl⟩,l⟩⟩
  apply s.subst _ _ _ z _ (show s.rel x x from ⟨M.refl _,rfl⟩)
  rintro u _ ⟨l,rfl⟩ (p|b) _
  · exact Iff.rfl
  · exact ((h.more l).matching (decide (a.1 = .step) && b)).trans (addr_view ..)
theorem const_bits (b : Bool) (t : ∀ i, i < count m d → w.testBit i = b) :
    M.sat (all d (track Prod.fst b)) x := by
  apply all_iff.mpr
  intro y l u
  obtain ⟨i,a,s⟩ := h.total d (Nat.le_refl _) y l u
  exact (h.digit_at _ _ l u a s).mpr (t _ a)
theorem eligible (t : Tag) (a : need (count m (d+1)) w t) : M.sat (qual m d t) x := by
  cases t with
  | any => exact M.always
  | first =>
    change w = 0 at a
    exact h.const_bits false (by simp [a])
  | last =>
    change w = 2^(count m d)-1 at a
    exact h.const_bits true (by intro i u; simp [a,u])
  | step =>
    change w+1 < 2^(count m d) at a
    have e := wrap (show w < 2^(count m d) by omega)
    have g : c w (count m d) = false := Bool.eq_false_iff.mpr (mt e.mp (by omega))
    have p := positive m d
    apply on_iff.mpr
    intro y l u r
    have s := (last_iff (h.total.more l)).mp r
    apply (h.digit_at _ _ l u (by omega) s).mpr
    change c w (count m d-1+1) = false
    rwa [Nat.sub_add_cancel p]

theorem necessary (t : Tag) (a : w < count m (d+1)) (v : Dense m d M x)
    (g : M.sat (qual m d t) x) : need (count m (d+1)) w t := by
  have check (b : Bool) (p : M.sat (all d (track Prod.fst b)) x)
      (i) (u : i < count m d) : w.testBit i = b := by
    obtain ⟨y,e,f,s⟩ := v i u
    exact (h.digit_at _ _ e f u s).mp (all_iff.mp p y e f)
  change w < 2^(count m d) at a
  cases t with
  | any => trivial
  | first => exact Binary.bit_eq a (Nat.two_pow_pos _) (fun i u => by simp [check false g i u])
  | last =>
    change w = 2^(count m d)-1
    exact Binary.bit_eq a (by have := Nat.two_pow_pos (count m d); omega)
      (fun i u => by simp [check true g i u,u])
  | step =>
    have p := positive m d
    have l : count m d-1 < count m d := by omega
    obtain ⟨y,e,f,s⟩ := v _ l
    have r : c w (count m d-1+1) = false :=
      (h.digit_at _ _ e f l s).mp (on_iff.mp g y e f ((last_iff (h.total.more e)).mpr s))
    rw [Nat.sub_add_cancel p] at r
    have n : w ≠ 2^(count m d)-1 := fun z => Bool.false_ne_true (r.symm.trans ((wrap a).mpr z))
    change w+1 < 2^(count m d)
    omega
end Rep
end IK.Rank
