import IK.Plateau

/-! Signed formulas and the two purely propositional interpolation
properties used to count stages of the transitive update. -/
namespace IK.Polarity
open IPC F Round
variable {α : Type}

inductive Signed (S : List (F α)) : Bool → F (F α) → Prop
 | tt (b) : Signed S b top
 | ff (b) : Signed S b bot
 | bx {a} : box a ∈ S → Signed S true (atom (box a))
 | dm {a} : dia a ∈ S → Signed S false (atom (dia a))
 | both {b u s} : Signed S b u → Signed S b s → Signed S b (conj u s)
 | either {b u s} : Signed S b u → Signed S b s → Signed S b (disj u s)
 | arrow {b u s} : Signed S (!b) u → Signed S b s → Signed S b (impl u s)

structure Lyndon (S : List (F α)) : Prop where
  positive : ∀ (e d : F (F α)) (a : F α), box a ∈ S → md e = 0 → md d = 0 →
    (∀ M : Model (Both α), ∀ x, (X M).sat d x → M.sat (boxTest (gate true S e) a) x) →
    ∃ c, Signed S true c ∧ c.md = 0 ∧ Ent d c ∧
      ∀ M : Model (Both α), ∀ x, (X M).sat c x → M.sat (boxTest (gate true S e) a) x
  negative : ∀ (e d : F (F α)) (a : F α), dia a ∈ S → md e = 0 → md d = 0 →
    (∀ M : Model (Both α), ∀ x, M.sat (diaTest (gate true S e) a) x → (X M).sat d x) →
    ∃ c, Signed S false c ∧ c.md = 0 ∧ Ent c d ∧
      ∀ M : Model (Both α), ∀ x, M.sat (diaTest (gate true S e) a) x → (X M).sat c x

end IK.Polarity
