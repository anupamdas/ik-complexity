import IK.ResourceBounds
import IK.MachineUniform
/-!
Reference machine characterisations of the complexity predicates.
Dir, Action and Config are reused as data types. The reference transition
semantics and the resource conditions do not use Device.Trace or TM.run.
-/
namespace AuditMachine
open IK IK.Machine IK.Resource IK.Profiles
abbrev Bits := List Bool
abbrev Language := Bits → Prop

structure Control (Q Γ : Type) where
  states : List Q
  alphabet : List Γ
  totalQ : ∀ q, q ∈ states
  totalΓ : ∀ g, g ∈ alphabet
  q₀ : Q
  blank : Γ
  input : Bool → Γ
  inj : ∀ {i j}, input i = input j → i = j
  sep : ∀ b, input b ≠ blank
  halt : Q → Option Bool
  step : Q → Γ → Action Q Γ

variable {Q Γ : Type}
namespace Control
variable (C : Control Q Γ)

def readAction (c : Config Q Γ) := C.step c.state (c.tape c.head)

def advance (c : Config Q Γ) : Config Q Γ :=
  let a := C.readAction c
  ⟨a.state, match a.way with
    | .left => c.head - 1
    | .stay => c.head
    | .right => c.head + 1,
   fun i => if i = c.head then a.write else c.tape i⟩

def atTime (w : Bits) : Nat → Config Q Γ
 | 0 => ⟨C.q₀, 0, fun i => (w[i]?.map C.input).getD C.blank⟩
 | j+1 => C.advance (atTime w j)

def Stops (w : Bits) (t : Nat) (b : Bool) : Prop :=
  (∀ j < t, C.halt (C.atTime w j).state = none) ∧
  C.halt (C.atTime w t).state = some b ∧
  ∀ j < t, (C.readAction (C.atTime w j)).way = .left → (C.atTime w j).head ≠ 0

def Within (w : Bits) (t s : Nat) := ∀ j ≤ t, (C.atTime w j).head ≤ s

theorem travel (w : Bits) (j : Nat) : (C.atTime w j).head ≤ j := by
  induction j with
  | zero => exact Nat.le_refl 0
  | succ j ih =>
    rw [atTime]
    simp only [advance]
    split <;> omega

theorem bounded (w : Bits) (t) : C.Within w t t :=
  fun i h => Nat.le_trans (C.travel w i) h

def device : Device Q Γ where
  raw := ⟨C.states, C.alphabet, C.totalQ, C.totalΓ, C.q₀, C.blank,
    fun _ => false, fun _ => false, fun q x _ => C.step q x⟩
  code := C.input
  injective := C.inj
  nonblank := C.sep
  stop := C.halt
end Control

def readControl (D : Device Q Γ) : Control Q Γ where
  states := D.raw.states
  alphabet := D.raw.letters
  totalQ := D.raw.allStates
  totalΓ := D.raw.allLetters
  q₀ := D.raw.start
  blank := D.raw.blank
  input := D.code
  inj := D.injective
  sep := D.nonblank
  halt := D.stop
  step := fun q x => D.raw.delta q x false

@[simp] theorem roundTrip (C : Control Q Γ) : readControl C.device = C := rfl
variable (D : Device Q Γ) (w : Bits)

theorem agree (t : Nat) : (readControl D).atTime w t = D.run w t := by
  induction t with
  | zero =>
    simp [Control.atTime, readControl, Device.run, Device.start, TM.startAt, TM.run]
  | succ j ih =>
    rw [Control.atTime, ih]
    change (readControl D).advance (D.run w j) = D.raw.after (D.run w j) false
    simp only [Control.advance,Control.readAction,readControl,TM.after,TM.act]
    cases (D.raw.delta (D.run w j).state ((D.run w j).tape (D.run w j).head) false).way <;> rfl

theorem trace (t s : Nat) (b : Bool) :
    D.Trace w s t b ↔ (readControl D).Stops w t b ∧ (readControl D).Within w t s := by
  simp only [Control.Stops, Control.Within, agree]
  constructor
  · intro h
    refine ⟨⟨h.pending, h.answer, ?_⟩, ?_⟩
    · intro i e d
      have u := h.safe i e
      change room (s+1) (D.run w i).head ((readControl D).readAction (D.run w i)).way at u
      rw [d] at u
      exact u
    · intro i e
      exact Nat.le_of_lt_succ (D.raw.stays (c:=D.start w) (t:=i) (N:=s+1)
        (Nat.succ_pos _) (fun j l => h.safe j (Nat.lt_of_lt_of_le l e)))
  · rintro ⟨⟨u,v,g⟩,l⟩
    refine ⟨?_,u,v⟩
    intro i e
    change room (s+1) (D.run w i).head ((readControl D).readAction (D.run w i)).way
    cases z : ((readControl D).readAction (D.run w i)).way with
    | left => exact g i e z
    | stay => exact True.intro
    | right =>
      have q := l (i+1) e
      rw [← agree,Control.atTime,agree] at q
      simp only [Control.advance,z] at q
      change (D.run w i).head + 1 < s+1
      omega

theorem uniqueStop (C : Control Q Γ) {u t : Nat} {b c : Bool}
    (h : C.Stops w t b) (g : C.Stops w u c) : t = u ∧ b = c := by
  have same : t = u := by
    by_cases q : t < u
    · exact False.elim (by have z := g.1 t q; rw [h.2.1] at z; contradiction)
    by_cases r : u < t
    · exact False.elim (by have z := h.1 u r; rw [g.2.1] at z; contradiction)
    omega
  subst u
  exact ⟨rfl,Option.some.inj (h.2.1.symm.trans g.2.1)⟩

/-- Space is the largest visited index, including the halting position. -/
def UsesSpace (L : Language) (S : Nat → Nat) :=
  ∃ (Q Γ : Type) (C : Control Q Γ), ∀ w, ∃ t b,
    C.Stops w t b ∧ C.Within w t (S w.length) ∧ (b = true ↔ L w)

def UsesTime (L : Language) (T : Nat → Nat) :=
  ∃ (Q Γ : Type) (C : Control Q Γ), ∀ w, ∃ t b,
    C.Stops w t b ∧ t ≤ T w.length ∧ (b = true ↔ L w)

def Writes (f : Bits → Bits) (T : Nat → Nat) :=
  ∃ (Q Γ : Type) (C : Control Q Γ) (read : Γ → Option Bool),
    read C.blank = none ∧ ∀ w, ∃ t b,
    C.Stops w t b ∧ t ≤ T w.length ∧ (C.atTime w t).head = 0 ∧
    ∀ i, read ((C.atTime w t).tape i) = (f w)[i]?

variable (L K : Language) (T S : Nat → Nat)

theorem space : DSpace L S ↔ UsesSpace L S := by
  classical
  constructor
  · rintro ⟨Q,Γ,_,_,D,h⟩
    refine ⟨Q,Γ,readControl D,fun x => ?_⟩
    obtain ⟨t,b,z,v⟩ := h x
    obtain ⟨u,g⟩ := (trace ..).mp z
    exact ⟨t,b,u,g,v⟩
  · rintro ⟨Q,Γ,C,h⟩
    refine ⟨Q,Γ,inferInstance,inferInstance,C.device,fun x => ?_⟩
    obtain ⟨t,b,u,g,v⟩ := h x
    exact ⟨t,b,(trace ..).mpr ⟨u,g⟩,v⟩

theorem time : DTime L T ↔ UsesTime L T := by
  classical
  constructor
  · rintro ⟨Q,Γ,_,_,D,h⟩
    refine ⟨Q,Γ,readControl D,fun x => ?_⟩
    obtain ⟨s,t,b,z,l,v⟩ := h x
    exact ⟨t,b,((trace ..).mp z).1,l,v⟩
  · rintro ⟨Q,Γ,C,h⟩
    refine ⟨Q,Γ,inferInstance,inferInstance,C.device,fun x => ?_⟩
    obtain ⟨t,b,u,l,v⟩ := h x
    exact ⟨t,t,b,(trace ..).mpr ⟨u,C.bounded x t⟩,l,v⟩

theorem writes (f : Bits → Bits) : OutputsIn f T ↔ Writes f T := by
  constructor
  · rintro ⟨Q,Γ,D,r,m,h⟩
    refine ⟨Q,Γ,readControl D,r,m,fun x => ?_⟩
    obtain ⟨s,t,b,z,l,u,v⟩ := h x
    refine ⟨t,b,((trace ..).mp z).1,l,?_,?_⟩
    · rwa [agree]
    · rwa [agree]
  · rintro ⟨Q,Γ,C,r,m,h⟩
    refine ⟨Q,Γ,C.device,r,m,fun x => ?_⟩
    obtain ⟨t,b,z,l,u,v⟩ := h x
    refine ⟨t,t,b,(trace ..).mpr ⟨z,C.bounded x t⟩,l,?_,?_⟩
    · rwa [← agree,roundTrip]
    · rwa [← agree,roundTrip]

/-- No existentially chosen numerical majorants in these predicates. -/
def budget (d k n : Nat) := tower ((n + 2)^k) d
def SpaceClass (d : Nat) (A : Language) := ∃ k, UsesSpace A (budget d k)
def Reduces (i : Nat) (A B : Language) :=
  ∃ (k : Nat) (f : Bits → Bits), Writes f (budget i k) ∧ ∀ x, A x ↔ B (f x)

theorem powerPoly (k : Nat) : Polynomial (fun n => (n + 2)^k) :=
  (Polynomial.base.add (Polynomial.const 2)).power k

theorem spaceClass (d : Nat) : ExponentialSpace d L ↔ SpaceClass d L := by
  constructor
  · rintro ⟨p,h,r⟩
    obtain ⟨k,g⟩ := TM.power_majorant h
    obtain ⟨A,B,C,s⟩ := (space ..).mp r
    refine ⟨k,A,B,C,fun x => ?_⟩
    obtain ⟨t,b,e,v,l⟩ := s x
    exact ⟨t,b,e,fun i z => Nat.le_trans (v i z) (tower_mono (g _) d),l⟩
  · rintro ⟨k,s⟩
    exact ⟨_,powerPoly k,(space ..).mpr s⟩

theorem cost (i : Nat) (f : Bits → Bits) :
    TapeCost i f ↔ ∃ k, Writes f (budget i k) := by
  constructor
  · rintro ⟨a,⟨p,h,b⟩,r⟩
    obtain ⟨k,g⟩ := TM.power_majorant h
    obtain ⟨A,B,C,j,u,s⟩ := (writes ..).mp r
    refine ⟨k,A,B,C,j,u,fun x => ?_⟩
    obtain ⟨t,v,e,l,z⟩ := s x
    exact ⟨t,v,e,Nat.le_trans (Nat.le_trans l (b _)) (tower_mono (g _) i),z⟩
  · rintro ⟨k,r⟩
    exact ⟨budget i k,⟨_,powerPoly k,fun _ => Nat.le_refl _⟩,(writes ..).mpr r⟩

theorem reduces (i : Nat) : ManyOne i L K ↔ Reduces i L K := by
  constructor
  · rintro ⟨f,c,h⟩
    obtain ⟨k,g⟩ := (cost ..).mp c
    exact ⟨k,f,g,fun x => (h x).symm⟩
  · rintro ⟨k,f,g,h⟩
    exact ⟨f,(cost ..).mpr ⟨k,g⟩,fun x => (h x).symm⟩

def Complete (d : Nat) (B : Language) :=
  SpaceClass d B ∧ ∀ A, SpaceClass d A → Reduces 0 A B

theorem complete (d : Nat) : SpaceComplete d L ↔ Complete d L := by
  simp only [SpaceComplete, SpaceHard, Complete, spaceClass, reduces]

end AuditMachine
