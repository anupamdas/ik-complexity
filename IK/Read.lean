import IK.Prescribe
/-! Read an exponentially long address in a completed selector.
A slot with no complete index is ignored on both sides of the comparison. -/
namespace IK.Double
open Tile Select F IPC Carry
inductive A where
 | high (q : Flag Unit)
 | low (q : Var (Flag Bool))
 | payload (v : Bool)
deriving DecidableEq, Repr

def lower (K : Model A) := view K A.low
def reg (K : Model A) := base (lower K)
def L (q : Flag Bool) : F A := atom (.low (.data q))
def H (q : Flag Unit) : F A := atom (.high q)

def read (m i : Nat) (v : Bool) :=
  impl (conj (L .sample) ((code (γ:=Bool) m i).rename (fun p => A.low (.data p))))
    (atom (A.payload v))

def external (m : Nat) : Flag Unit → F A
 | .bit i v => read m i v
 | q => H q

def upper (K : Model A) (m : Nat) : Model (Flag Unit) :=
  { K with V := fun q x => K.sat (external m q) x,
           mono := fun h => K.persist _ h }

def bits (m : Nat) := each (List.range m) fun k => disj (L (.bit k false)) (L (.bit k true))
def slot (m : Nat) := conj (L .sample) (bits m)
def indices (K : Model A) (m : Nat) (x : K.W) (i : Nat) :=
  K.sat (L .sample) x ∧ (reg K).sat (code m i) x

variable {K : Model A} {m i w : Nat} {x y : K.W}

theorem index_iff : K.sat (slot m) x ↔ ∃ i, i < size m ∧ indices K m x i := by
  rw [slot,Model.sat,bits,each_sat]
  constructor
  · rintro ⟨s,t⟩
    have aux (n) (e : n ≤ m) : ∃ v : Nat, ∀ k, k < n →
        K.V (.low (.data (.bit k (v.testBit k)))) x := by
      induction n with
      | zero => exact ⟨0,fun _ l => (Nat.not_lt_zero _ l).elim⟩
      | succ n ih =>
        obtain ⟨v,q⟩ := ih (by omega)
        have u : ∃ b, K.V (.low (.data (.bit n b))) x := by
          rcases t n (List.mem_range.mpr e) with a|a
          · exact ⟨false,a⟩
          · exact ⟨true,a⟩
        obtain ⟨b,h⟩ := u
        obtain ⟨z,d,f⟩ := addBit v n b
        refine ⟨z,fun k l => ?_⟩
        by_cases p : k = n
        · rwa [p,f]
        · rw [← d.2 k (by omega)]; exact q k (by omega)
    obtain ⟨v,r⟩ := aux m (Nat.le_refl _)
    refine ⟨v%2^m,Nat.mod_lt _ (pos m),s,each_sat.mpr ?_⟩
    intro k b
    have e := List.mem_range.mp b
    simp only [Nat.testBit_mod_two_pow,e,decide_true,Bool.true_and]
    exact r _ e
  · rintro ⟨i,_,s,u⟩
    refine ⟨s,fun k b => ?_⟩
    have r := each_sat.mp u k b
    cases t : i.testBit k
    · rw [t] at r; exact Or.inl r
    · rw [t] at r; exact Or.inr r

theorem read_iff (b : Bool) :
    (upper K m).V (.bit i b) x ↔ ∀ y, K.le x y → indices K m y i → K.V (.payload b) y := by
  change K.sat (read m i b) x ↔ _
  unfold read
  simp only [Model.sat,rename_sat]
  exact Iff.rfl

def alphabet4 : List (Letter Bool) := [(false,false),(false,true),(true,false),(true,true)]
theorem contains (p : Letter Bool) : p ∈ alphabet4 := by
  rcases p with ⟨a,b⟩; cases a <;> cases b <;> decide

def V (p : Letter Bool) := L (.val p.1 p.2)
def exactV := each alphabet4 fun p => each alphabet4 fun q =>
  if p = q then top else impl (conj (V p) (V q)) bot

theorem distinct :
    K.sat exactV x ↔ ∀ y, K.le x y → ∀ p q, K.sat (V p) y → K.sat (V q) y → p = q := by
  constructor
  · intro h y l p q r s
    have b := each_sat.mp (each_sat.mp h p (contains p)) q (contains q)
    by_cases z : p = q
    · exact z
    · rw [if_neg z] at b; exact (b y l ⟨r,s⟩).elim
  · intro h
    refine each_sat.mpr (fun p _ => each_sat.mpr fun q _ => ?_)
    split
    · exact K.always
    · next z => exact fun y l a => z (h y l p q a.1 a.2)

def test (f : Letter Bool → Bool) (b : Bool) :=
  someF (alphabet4.filter fun p => f p == b) V
def same (m : Nat) (f : Letter Bool → Bool) :=
  impl (slot m) (disj (conj (test f false) (atom (.payload false)))
    (conj (test f true) (atom (.payload true))))
def constant (m : Nat) (b : Bool) := impl (slot m) (test Prod.fst b)
def nowrap (m : Nat) :=
  impl (conj (L .sample)
    ((code (γ:=Bool) m (size m-1)).rename (fun p => A.low (.data p)))) (test out false)

structure Word (K : Model A) (x : K.W) (m w : Nat) : Prop where
  encoded : Encodes (reg K) x m w
  unique : K.sat exactV x

namespace Word
variable (h : Word K x m w)
include h
theorem more (e : K.le x y) : Word K y m w :=
  ⟨fun i a => (reg K).persist _ e (h.encoded i a),K.persist _ e h.unique⟩

theorem result (f : Letter Bool → Bool) (b : Bool) (e : K.le x y) (a : i < size m)
    (u : indices K m y i) : K.sat (test f b) y ↔ f (digit w i) = b := by
  have v : K.sat (V (digit w i)) y := h.encoded i a y e u
  rw [test,some_sat]
  constructor
  · rintro ⟨p,g,s⟩
    have d := (distinct.mp h.unique) y e p _ s v
    rw [← d]
    exact beq_iff_eq.mp (List.mem_filter.mp g).2
  · intro g
    exact ⟨_,List.mem_filter.mpr ⟨contains _,beq_iff_eq.mpr g⟩,v⟩

theorem matching (f : Letter Bool → Bool) {v : Nat}
    (d : ∀ i, i < size m → f (digit w i) = v.testBit i) :
    K.sat (same m f) x ↔ (upper K m).sat (code (size m) v) x := by
  rw [code,each_sat]
  constructor
  · intro t i g
    have a := List.mem_range.mp g
    apply (read_iff _).mpr
    intro y e u
    rcases t y e (index_iff.mpr ⟨i,a,u⟩) with ⟨b,p⟩|⟨b,p⟩
    · rw [← d i a,(h.result _ _ e a u).mp b]; exact p
    · rw [← d i a,(h.result _ _ e a u).mp b]; exact p
  · intro t y e g
    obtain ⟨i,a,u⟩ := index_iff.mp g
    have p := (read_iff _).mp (t i (List.mem_range.mpr a)) y e u
    rw [← d i a] at p
    cases b : f (digit w i)
    · rw [b] at p; exact .inl ⟨(h.result _ _ e a u).mpr b,p⟩
    · rw [b] at p; exact .inr ⟨(h.result _ _ e a u).mpr b,p⟩

theorem fixed (b : Bool) (e : ∀ i, i < size m → w.testBit i = b) :
    K.sat (constant m b) x := by
  intro y l s
  obtain ⟨i,a,u⟩ := index_iff.mp s
  exact (h.result _ _ l a u).mpr (e i a)

theorem no_overflow (e : w+1 < size (size m)) : K.sat (nowrap m) x := by
  have t := pos m
  have z : w < 2^(size m) := Nat.lt_trans (Nat.lt_succ_self _) e
  have q : out (digit w (size m-1)) = false := by
    have d := wrap z
    change c w (size m-1+1) = false
    rw [Nat.sub_add_cancel t]
    unfold size at e
    by_cases r : c w (size m) = true
    · have a := d.mp r
      change w+1 < 2^(size m) at e
      omega
    · exact Bool.eq_false_iff.mpr r
  intro y l u
  exact (h.result _ _ l (show size m-1 < size m by omega)
    ⟨u.1,(rename_sat K (fun p => A.low (.data p)) _ _).mp u.2⟩).mpr q
end Word
end IK.Double
