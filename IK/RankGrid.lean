import IK.RankAttach
/-! An address model with one optional coordinate at each rank.
A rank is live while its coordinate is fixed and no smaller coordinate
has been chosen. Every live point can be tested at each lower index. -/
namespace IK.Rank
open Tile F Select IPC Carry
namespace Grid
abbrev W := Nat → Option Nat
def orig : W := fun _ => none
def le (x y : W) := ∀ i w, x i = some w → y i = some w
def valn (m : Nat) : A → W → Prop
 | .pub (.slot d),x => ∃ w, x d = some w ∧ w < count m d
 | .pub (.dead d),x => ∃ i, i < d ∧ ∃ w, x i = some w
 | .pub (.pay d b),x => ∃ w, x (d+1) = some w ∧ ∃ i, x d = some i ∧ w.testBit i = b
 | .pub (.bit k b),x => ∃ w, x 0 = some w ∧ w.testBit k = b
 | .mark .start,x => x ≠ orig
 | _,_ => False

def grid (m : Nat) : Model A where
  W := W
  le := le
  R _ _ := False
  V := valn m
  refl _ _ _ p := p
  trans u v i w e := v i w (u i w e)
  forth t := t.elim
  back t := t.elim
  mono := by
    intro p x y t f
    cases p with
    | old => exact False.elim f
    | mark a =>
      cases a <;> try exact False.elim f
      rintro rfl
      apply f; funext i
      cases h : x i
      · rfl
      · exact Option.noConfusion (t _ _ h)
    | pub a =>
      cases a with
      | slot | bit => obtain ⟨i,e,a⟩ := f; exact ⟨i,t _ _ e,a⟩
      | dead => obtain ⟨i,l,w,e⟩ := f; exact ⟨i,l,w,t _ _ e⟩
      | pay => obtain ⟨w,e,i,f,z⟩ := f; exact ⟨w,t _ _ e,i,t _ _ f,z⟩

variable {m d i w : Nat} {x : W}
def put (x : W) (d i : Nat) : W := fun j => if j = d then some i else x j

theorem choose (h : ¬ (grid m).sat (Z (d+1)) x) (t : i < count m d) :
    le x (put x d i) ∧ Live (grid m) d (put x d i) := by
  refine ⟨?_,⟨i,by simp [put],t⟩,?_⟩
  · intro j w e
    by_cases q : j = d
    · exact (h ⟨j,by omega,w,e⟩).elim
    · simp [put,q,e]
  · rintro ⟨j,l,w,e⟩
    exact h ⟨j,by omega,w,by simpa [put,Nat.ne_of_lt l] using e⟩

theorem agrees (h : Live (grid m) d x) (t : i < count m d) :
    (grid m).sat (addr m d i) x ↔ x d = some i := by
  induction d generalizing x i with
  | zero =>
    rw [addr,each_sat]
    constructor
    · intro u
      obtain ⟨w,e,a⟩ := h.1
      have z : w = i := Binary.bit_eq (n:=m) a t (by
        intro k b
        obtain ⟨v,f,g⟩ := u k (List.mem_range.mpr b)
        rwa [Option.some.inj (e.symm.trans f)])
      rwa [← z]
    · exact fun g _ _ => ⟨_,g,rfl⟩
  | succ d ih =>
    rw [addr_iff]
    constructor
    · intro u
      obtain ⟨w,e,a⟩ := h.1
      have z : w = i := by
        apply Binary.bit_eq (n:=count m d) a t
        intro k b
        obtain ⟨l,r⟩ := choose h.2 b
        have j : put x d k d = some k := by simp [put]
        obtain ⟨v,f,q,g,y⟩ := on_iff.mp (u k b) _ l r ((ih r b).mpr j)
        have eq := Option.some.inj ((l _ _ e).symm.trans f)
        have eq' := Option.some.inj (j.symm.trans g)
        rwa [← eq,← eq'] at y
      rwa [← z]
    · intro g k b
      exact on_iff.mpr fun y l v f => ⟨i,l _ _ g,k,(ih v b).mp f,rfl⟩

theorem regular (m d : Nat) : Good (grid m) orig m d start := by
  constructor
  · exact fun _ => Iff.rfl
  · intro r _ y _ g
    obtain ⟨i,e,b⟩ := g.1
    exact ⟨i,b,(agrees g b).mpr e⟩
  · intro r _ i b
    have z : ¬ (grid m).sat (Z (r+1)) orig := by
      rintro ⟨j,_,w,e⟩; contradiction
    obtain ⟨l,g⟩ := choose z b
    exact ⟨_,l,g,(agrees g b).mpr (by simp [put])⟩
  · intro r _ y _ v i a j b p q
    exact Option.some.inj (((agrees v a).mp p).symm.trans ((agrees v b).mp q))
end Grid

theorem nonvalid {m} (h : 0 < m) (d : Nat) : ¬ Valid .k (query m d) := by
  have g := Grid.regular m (d+1)
  have f := (inherited (d:=d) g).restrict (Nat.le_succ d)
  obtain ⟨B,e,t⟩ := realize h (inner_pure d) f (seed_ready h g)
  intro v
  exact (f.fresh _).mp ((e.val start _).mp (v B trivial _ _ (B.refl _) t)) rfl
end IK.Rank
