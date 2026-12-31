import IK.ReaderPass
/-! An identity reader on the upward closed cone. In a preorder the
private flag holds precisely outside the equivalence class of the root.
The extension theorem also accepts a component with lower calls attached. -/
namespace IK.Reader
open F Samples
variable {α β γ : Type} {M : Model α} {w : M.W} {N : Model (Name α β)}

structure Marking (M : Model α) (w : M.W) (β : Type) where
  flag : β → M.W → Prop
  mono : ∀ p x y, M.le w x → M.le x y → flag p x → flag p y

namespace Marking
variable (u : Marking M w β)
def value : Name α β → {x // M.le w x} → Prop
 | .old _,_ => False
 | .data p,x => M.V p x.val
 | .mark p,x => u.flag p x.val
 | .tag,_ => True
 | .tau,x => ¬M.le x.val w

def cone : Model (Name α β) where
  W := {x // M.le w x}
  le x y := M.le x.val y.val
  R _ _ := False
  V := u.value
  refl _ := M.refl _
  trans e f := M.trans e f
  forth e := e.elim
  back e := e.elim
  mono := by
    intro p x y l t
    cases p with
    | old => exact t
    | data => exact M.mono l t
    | mark p => exact u.mono p _ _ x.property l t
    | tag => trivial
    | tau => exact fun g => t (M.trans l g)

def bridge : Bridge M w u.cone where
  put x e := ⟨x,e⟩
  up _ t := t
  back := by
    rintro x ⟨z,e⟩ h l
    exact ⟨z,l,rfl⟩
  tagged _ _ := True.intro
  fresh _ _ _ := id
  copied _ _ _ := Iff.rfl
end Marking

namespace Bridge
variable (b : Bridge M w N)
abbrev root := b.put w (M.refl w)

theorem markedBox {a : F (Name α β)} (h : N.sat a b.root) :
    b.attach.sat (box (impl K a)) (.inl w) := by
  rintro (x|x) e (y|y) r (z|z) l t <;>
    first | exact False.elim e | exact False.elim l | exact False.elim t | skip
  obtain ⟨q,rfl⟩ := r
  exact (b.right _ _).mpr (N.persist _ (N.trans (b.up (M.refl _) q) l) h)

theorem reject {D : F (Name α β)}
    (time : ∀ x e, N.sat T (b.put x e) ↔ ¬M.le x w)
    (n : ¬N.sat D b.root) : ¬b.attach.sat (Reader.test K T D) (.inl w) := by
  intro h
  have g : N.sat (impl D T) b.root := by
    intro y l t
    obtain ⟨x,q,rfl⟩ := b.back (M.refl w) l
    exact (time x _).mpr (fun u => n (N.persist D (b.up q u) t))
  have p := h (.inl w) (M.refl w) (.inr b.root) ⟨M.refl _,rfl⟩
    (.inr b.root) (N.refl _) (b.tagged _ _) (.inr b.root) (N.refl _) ((b.right _ _).mpr g)
  exact (time _ _).mp ((b.right _ _).mp p) (M.refl _)

/-- An offending pair, read at two matched live samples, refutes the
reader. All lower-call rules already true at the new root may be boxed. -/
theorem incorrect {J : List (γ × γ)} {V : γ → F α} {I Z : F α}
    {E E' aux : F (Name α β)} {x y : M.W} {i j : γ}
    (l : M.le w x) (r : M.le w y) (a : live M I Z x) (c : live M I Z y)
    (pi : I.md = 0) (pz : Z.md = 0) (pv : ∀ k, (V k).md = 0)
    (f : ∀ k, M.sat (V k) x → k = i) (g : ∀ k, M.sat (V k) y → k = j)
    (off : (i,j) ∉ J)
    (first : N.sat E (b.put x l)) (second : N.sat E' (b.put y r))
    (time : ∀ z e, N.sat T (b.put z e) ↔ ¬M.le z w)
    (valid : N.sat aux b.root) :
    b.attach.sat (box (impl K aux)) (.inl w) ∧
    ¬ b.attach.sat (Reader.test K T (pass J (I.rename Name.data) (Z.rename Name.data)
      (fun p => (V p).rename Name.data) E E')) (.inl w) := by
  refine ⟨b.markedBox valid,b.reject time ?_⟩
  exact refused (b.up (M.refl _) l) (b.up (M.refl _) r)
    ⟨(b.transfer pi l).mpr a.1,mt (b.transfer pz l).mp a.2⟩
    ⟨(b.transfer pi r).mpr c.1,mt (b.transfer pz r).mp c.2⟩ first second
    (fun k t => f k ((b.transfer (pv k) l).mp t))
    (fun k t => g k ((b.transfer (pv k) r).mp t)) off
end Bridge
end IK.Reader
