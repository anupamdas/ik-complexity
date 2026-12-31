import IK.Predicates
import IK.DictNames
/-! Construction of binary transducers on represented data.
Only the values on the specified representations are prescribed.
Each program has a polynomial bound even on unrelated input strings. -/
namespace IK.Emit
open Resource Resource.Stack Resource.Stack.Code Dict Classical
variable {X Y α : Type} {e : X → Word} {f g : X → Word} {n m : X → Nat}
  {p q : X → Prop} {d : Y → Word} {u : Y → X}
def W (e f : X → Word) := ∃ r, Poly r ∧ ∀ x, r (e x) = f x
def N (e : X → Word) (n : X → Nat) := W e (fun x => ones (n x))
def B (e : X → Word) (p : X → Prop) := W e (fun x => flag (p x))
def L (e : X → Word) (c : α → Word) (l : X → List α) :=
  W e (fun x => pack ((l x).map c))
def extend (e : X → Word) (c : α → Word) (z : X × α) := pair (e z.1) (c z.2)
theorem W.input (e : X → Word) : W e e := ⟨_,Realizes.identity,fun _ => rfl⟩
theorem W.const (a : Word) : W e (fun _ => a) := ⟨_,Realizes.const _,fun _ => rfl⟩
theorem W.congr (a : W e f) (h : ∀ x, f x = g x) : W e g := funext h ▸ a
theorem W.map {r} (a : W e f) (b : Poly r) : W e (fun x => r (f x)) := by
  obtain ⟨_,t,h⟩ := a
  exact ⟨_,t.compose b,by intro x; rw [h]⟩
theorem W.pull (a : W e f) (b : W d (fun y => e (u y))) : W d (fun y => f (u y)) := by
  obtain ⟨_,t,h⟩ := a
  exact (b.map t).congr (fun _ => h _)
theorem W.two {r} (a : W e f) (b : W e g) (p : BinaryPoly r) :
    W e (fun x => r (f x) (g x)) := by
  obtain ⟨_,t,h⟩ := a; obtain ⟨_,s,v⟩ := b
  exact ⟨_,p.apply t s,by intro x; rw [h,v]⟩
theorem W.append (a : W e f) (b : W e g) : W e (fun x => f x ++ g x) :=
  a.two b (Realizes.identity.fst.append Realizes.identity.snd)
theorem W.both (a : W e f) (b : W e g) : W e (fun x => pair (f x) (g x)) :=
  a.two b (Realizes.identity.fst.pairOf Realizes.identity.snd)
theorem W.cons (a : W e f) (v) : W e (fun x => v::f x) := a.map (Realizes.identity.cons v)
theorem W.left (a : W e f) : W e (fun x => Code.left (f x)) := a.map Realizes.identity.fst
theorem W.right (a : W e f) : W e (fun x => Code.right (f x)) := a.map Realizes.identity.snd
theorem W.fst (a : W e (fun x => pair (f x) (g x))) : W e f :=
  a.left.congr (fun _ => left_pair ..)
theorem W.snd (a : W e (fun x => pair (f x) (g x))) : W e g :=
  a.right.congr (fun _ => right_pair ..)
theorem parent {c : α → Word} : W (extend e c) (fun z => e z.1) :=
  (W.input (extend e c)).fst
theorem argument {c : α → Word} : W (extend e c) (fun z => c z.2) :=
  (W.input (extend e c)).snd
theorem W.weaken {c : α → Word} (h : W e f) : W (extend e c) (fun z => f z.1) :=
  h.pull (u:=Prod.fst) parent
theorem N.weaken {c : α → Word} (h : N e n) : N (extend e c) (fun z => n z.1) :=
  W.weaken h
theorem W.equals (a : W e f) (b : W e g) : B e (fun x => f x = g x) := by
  obtain ⟨_,t,h⟩ := a; obtain ⟨_,s,v⟩ := b
  exact ⟨_,PD.eq t s,by intro x; simp only [h,v]⟩
theorem W.length (a : W e f) : N e (fun x => (f x).length) :=
  a.map (PN.length Realizes.identity)
theorem N.const (k) : N e (fun _ => k) := W.const _
theorem N.add (a : N e n) (b : N e m) : N e (fun x => n x + m x) :=
  (W.append a b).congr (fun _ => ones_add ..)
theorem N.sub (a : N e n) (b : N e m) : N e (fun x => n x - m x) :=
  (W.two a b (r:=fun w t => w.drop t.length) (Realizes.identity.fst.drop Realizes.identity.snd)).congr
    (by intro x; simp [ones])
theorem N.lt (a : N e n) (b : N e m) : B e (fun x => n x < m x) :=
  (W.two a b (r:=fun w t => flag (w.length < t.length))
    (PN.lt (PN.length Realizes.identity.fst) (PN.length Realizes.identity.snd))).congr
    (by intro x; simp)

theorem B.congr (a : B e p) (h : ∀ x, p x ↔ q x) : B e q :=
  W.congr a (fun x => flag_congr (h x))
theorem B.const (r : Prop) : B e (fun _ => r) := W.const _
theorem B.not (a : B e p) : B e (fun x => ¬ p x) := by
  obtain ⟨_,t,h⟩ := a
  exact ⟨_,t.ifNil (.const [true]) (.const []),by intro x; simp [h,flag]⟩
theorem B.branch [DecidablePred p] (a : B e p) (b : W e f) (c : W e g) :
    W e (fun x => if p x then f x else g x) := by
  obtain ⟨_,r,h⟩ := a; obtain ⟨_,t,z⟩ := b; obtain ⟨_,s,v⟩ := c
  exact ⟨_,r.ifNil s t,by intro x; by_cases j : p x <;> simp [h,v,z,j,flag]⟩
theorem B.and (a : B e p) (b : B e q) : B e (fun x => p x ∧ q x) :=
  (a.branch b (W.const [])).congr (by intro x; by_cases h : p x <;> simp [flag,h])
theorem B.or (a : B e p) (b : B e q) : B e (fun x => p x ∨ q x) :=
  (a.branch (W.const [true]) b).congr (by intro x; by_cases h : p x <;> simp [flag,h])
theorem B.imp (a : B e p) (b : B e q) : B e (fun x => p x → q x) :=
  (a.not.or b).congr (by intro x; by_cases h : p x <;> simp [h])
theorem B.iff (a : B e p) (b : B e q) : B e (fun x => p x ↔ q x) :=
  ((a.imp b).and (b.imp a)).congr (fun _ => iff_iff_implies_and_implies.symm)
theorem N.eq (a : N e n) (b : N e m) : B e (fun x => n x = m x) :=
  (W.equals a b).congr (fun _ =>
    ⟨fun h => by simpa using congrArg List.length h,fun h => congrArg ones h⟩)
theorem N.le (a : N e n) (b : N e m) : B e (fun x => n x ≤ m x) :=
  (b.lt a).not.congr (fun _ => Nat.not_lt)
end IK.Emit
