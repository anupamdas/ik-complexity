import IK.Stage
import IK.Join
/-! Product for the inner generator. A source challenge can be
extended by selecting an index. The index, once present, is immutable. -/
namespace IK.Double
open Tile F Select IPC Carry
variable {m : Nat}

abbrev OuterP (m : Nat) := Pre free (size m)
abbrev InnerP (m : Nat) := Pre (game m) m
abbrev X (m : Nat) := Point free (size m) × Option Nat
abbrev Y (m : Nat) := X m × Option (InnerP m)
def origin (m : Nat) : X m := (none,none)
def startY (m : Nat) : Y m := (origin m,none)
def highP (p : OuterP m) : X m := (node p,none)
def lowP (p : InnerP m) : Y m := (origin m,some p)

def Xord (m) : Join.Order (X m) where
  le x y := order x.1 y.1 ∧ (x.2 = none ∨ x.2 = y.2)
  refl x := ⟨(tree free (size m)).refl _,.inr rfl⟩
  trans := by
    rintro a b c ⟨u,v⟩ ⟨f,g⟩
    refine ⟨order_trans u f,?_⟩
    rcases v with v|v
    · exact .inl v
    · rw [v]; exact g

theorem none_le {p q : Point free (size m)} (e : order p q) (b : q = none) : p = none := by
  subst q; rcases p with _|⟨_,_|_⟩ <;> simp [order] at *

theorem not_origin {x y : X m} (e : (Xord m).le x y) (g : x ≠ origin m) : y ≠ origin m := by
  rintro rfl
  exact g (Prod.ext (none_le e.1 rfl) (e.2.elim id id))

def Pord (m) : Join.Order (Option (InnerP m)) :=
  Join.rooted ⟨Pre.le,Pre.refl,fun a b => Pre.trans a b⟩

def flag : Flag Bool → Y m → Prop
 | .start,(x,p) => p ≠ none ∨ x ≠ origin m
 | .active,(_,p) => p ≠ none
 | .spent,(x,_) => x ≠ origin m
 | .done,(_,some p) => p.k = size m
 | .sample,(x,_) => ∃ j, x.2 = some j ∧ j < size m
 | .bit k b,((_,some i),_) => i.testBit k = b
 | .val u a,((_,some i),some p) => (i,u,a) ∈ p.h
 | _,_ => False

theorem fixed {x y : X m} (e : (Xord m).le x y) (u : x.2 ≠ none) : x.2 = y.2 :=
  e.2.resolve_left u

theorem flags {p : Flag Bool} {x y : Y m}
    (l : (Xord m).le x.1 y.1 ∧ (Pord m).le x.2 y.2) (t : flag p x) : flag p y := by
  rcases x with ⟨x,a⟩
  rcases y with ⟨y,b⟩
  have xa : (Xord m).le x y := l.1
  have ab : (Pord m).le a b := l.2
  have more : a ≠ none → b ≠ none := by
    rintro g rfl; cases a; exact g rfl; contradiction
  cases p with
  | start => exact Or.imp more (not_origin xa) t
  | active => exact more t
  | spent => exact not_origin xa t
  | done =>
    cases a with
    | none => exact False.elim t
    | some p =>
      cases b with
      | none => contradiction
      | some q =>
        change p.le q at ab
        change p.k = size m at t
        exact Nat.le_antisymm q.small (t ▸ ab.1)
  | sample =>
    obtain ⟨j,r,h⟩ := t
    exact ⟨j,(fixed xa (by rw [r]; simp)).symm.trans r,h⟩
  | bit | val =>
    rcases x with ⟨u,_|i⟩ <;> try contradiction
    rcases y with ⟨v,j⟩
    have e : some i = j := fixed xa (by simp)
    subst j
    first | exact t | cases a <;> cases b <;> first | contradiction | exact (show Pre.le _ _ from ab).2 t

def seed (m : Nat) : Model (Flag Bool) where
  W := Y m
  le x y := (Xord m).le x.1 y.1 ∧ (Pord m).le x.2 y.2
  V := flag
  R _ _ := False
  refl _ := ⟨(Xord _).refl _,(Pord _).refl _⟩
  trans e f := ⟨(Xord _).trans e.1 f.1,(Pord _).trans e.2 f.2⟩
  mono := flags
  forth e := e.elim
  back e := e.elim

def indexPoint (m i : Nat) : X m := (none,some i)
theorem hasCode {i j : Nat} (p : Option (InnerP m)) (x : Point free (size m)) :
    (seed m).sat (code m i) ((x,some j),p) ↔
       ∀ k, k < m → j.testBit k = i.testBit k := by
  rw [code,each_sat]
  simp only [List.mem_range]
  exact Iff.rfl

theorem seed_commit (p : InnerP m) (i : Nat) (_a : i < size m) (u v : Bool) :
    (seed m).sat ((board (game m) m).commit i u v) (lowP p) ↔ (i,u,v) ∈ p.h := by
  constructor
  · intro h
    exact h (indexPoint m i,some p) ⟨⟨trivial,.inl rfl⟩,p.refl⟩
      ⟨⟨i,rfl,_a⟩,(hasCode ..).mpr (fun _ _ => rfl)⟩
  · rintro b ⟨⟨x,_|j⟩,_|q⟩ e g
    · obtain ⟨_,d,_⟩ := g.1; contradiction
    · obtain ⟨_,d,_⟩ := g.1; contradiction
    · exact False.elim e.2
    have a := (hasCode ..).mp g.2
    have d : p.le q := e.2
    obtain ⟨k,eq,h⟩ := g.1
    have jsmall : j < size m := (Option.some.inj eq).symm ▸ h
    have z := Binary.bit_eq jsmall _a a
    subst j
    exact d.2 b

def lowStage (m) : Stage (game m) m (seed m) (startY m) where
  atP := lowP
  above p := ⟨(Xord _).refl _,trivial⟩
  mono _ _ e := ⟨(Xord _).refl _,e⟩
  idle f := f rfl
  running _ := by change some _ ≠ none; simp
  live _ f := f rfl
  ended _ := Iff.rfl
  fresh := by
    rintro ⟨x,_|p⟩ _ f
    · by_cases s : x = origin m
      · subst x; rfl
      · exact False.elim (f (.inr s))
    · exact False.elim (f (.inl (by simp)))
  genuine := by
    rintro ⟨x,_|p⟩ _ f g
    · exact (g.elim (fun v => v rfl) id).elim
    · have h : x = origin m := Classical.byContradiction f
      subst x; exact ⟨p,rfl⟩
  record := seed_commit
end IK.Double
