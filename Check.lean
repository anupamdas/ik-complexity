import IK

/-!
Run with `lake env lean Check.lean` after `lake build IK`.
This file only inspects the declarations imported from the project.
-/

-- Encoding, complexity classes and reduction conventions.
#print IK.Resource.Input.Fragment
#print IK.Resource.ManyOne
#print IK.Resource.ElementaryReduction
#print IK.Resource.SpaceComplete
#print IK.Resource.PolyTowerComplete
#print IK.Resource.TowerComplete

-- Theorems 1.1–1.3, the square game and the bounded IPL tests.
#check IK.Paper.main_both
#print axioms IK.Paper.main_both
#check IK.Paper.quantitative
#print axioms IK.Paper.quantitative
#check IK.Paper.transitive_both
#print axioms IK.Paper.transitive_both
#check IK.Paper.boards_both
#print axioms IK.Paper.boards_both
#check IK.Paper.budgets_both
#print axioms IK.Paper.budgets_both

-- Countermodels, the hypothesis of the conditional upper bound,
-- signed interpolation and the first-success threshold of Appendix C.
#check AuditWidth.sharp_binary_cone
#print axioms IK.Polarity.lyndon
#check IK.Complexity.ceiling
#print axioms IK.Complexity.ceiling
#check IK.Exact.family
#print axioms IK.Exact.family
