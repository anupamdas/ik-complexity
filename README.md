# The complexity of intuitionistic modal logic by modal depth

[Read the paper (PDF)](paper/ik-complexity.pdf) · [LaTeX source](paper/ik-complexity.tex) · [Guide to the Lean proofs](COVERAGE.md) · [Independent verification](#independent-verification)

How does the complexity of intuitionistic modal logic change when we bound modal depth? For **IK**, each extra level of nesting adds one exponential to the space complexity. For **IK4** and **IS4**, depth two already captures the complexity of the unrestricted problem.

This repository contains the paper and the complete Lean 4 project for the paper and its appendices. The formalisation uses Lean's standard library and has no external package dependencies.

## Main results

The classifications apply to both validity and nonvalidity. The depth fragment consists of formulas of modal depth **at most** $d$.

| Modal depth | IK | IK4 and IS4 |
|---|---|---|
| 0 | PSPACE-complete | PSPACE-complete |
| 1 | EXPSPACE-complete | EXPSPACE-complete |
| Fixed $d \ge 2$ | $d$-EXPSPACE-complete | TOWER-hard and polynomial-time equivalent to the corresponding unrestricted problem |
| Unrestricted | TOWER-complete | TOWER-hard |

The fixed space classes use polynomial-time many-one reductions. Each TOWER result is proved under two conventions, with polynomial-time reductions for polynomial tower heights and elementary-time reductions for elementary tower heights. **The upper bounds for unrestricted IK4 and IS4 remain open in this paper.** The [conditional IK4 result](IK/Ceiling.lean) assumes an elementary bound on successful depth-two interpolation rounds.

The paper also studies a bounded test based on intuitionistic propositional logic (IPL). For IK and IK4 the test is $d$-EXPSPACE-complete at each fixed round budget $d$, and TOWER-complete when the budget is supplied in unary. [Appendix C](IK/ExactBinary.lean) gives a depth-two IK4 family whose first successful round is exactly $2^{2^n}+n-1$ for $n \ge 1$.

## Independent verification

Use Git, Bash and **Lean 4.19.0** with Lake. If you use [Elan](https://github.com/leanprover/elan), the [toolchain file](lean-toolchain) selects the pinned version inside the repository. The first run may download the toolchain. The Lean checks do not require TeX, Python or Mathlib.

```sh
git clone https://github.com/anupamdas/ik-complexity.git
cd ik-complexity
git rev-parse HEAD
lean --version
lake clean
bash verify.sh
```

Record the commit printed by `git rev-parse HEAD` when reporting a check. A successful run exits with status zero and ends with `All checks passed.` The [sample log](verification.log) records a clean run. Build order and the order in which axioms are listed may vary.

### What gets checked

[verify.sh](verify.sh) runs the following commands in order. You can also run them individually from the repository root.

| Command | Purpose |
|---|---|
| `lake build` | Build the full [IK import graph](IK.lean) from the Lean sources. |
| `lake env lean Examples.lean` | Check [small computations and instances](Examples.lean), including failure at round 16 and success at round 17 in Appendix C. |
| `lake env lean Audit.lean` | Print statements and dependencies. [The audit](Audit.lean) checks the imported modules, the logical axioms of theorems under `IK` and the operational dependencies of Theorem 1.2. |
| `lake env lean --run Replay.lean IK` | [Replay the safe declarations](Replay.lean) added beyond a fresh `Std` environment, compare types and bodies, and check the axioms reachable from all theorems, including private and generated ones. |

Replay uses the **same Lean kernel** as the build. It excludes unsafe and partial declarations and rejects any new safe axiom. The allowed logical dependencies are `propext`, `Classical.choice` and `Quot.sound`. The audit also checks that the quantitative theorem uses the actual instruction tables and storage proof and has no dependency on `IK.Resource.Probe`.

### Inspect the statements yourself

After `lake build`, run `lake env lean Check.lean`. This [short file](Check.lean) uses only `import IK`, `#check`, `#print` and `#print axioms`. It shows the definitions of the input language, reductions and completeness predicates alongside the principal statements. To inspect just one result, put the following in a fresh `Inspect.lean` and run `lake env lean Inspect.lean`.

```lean
import IK
#check IK.Paper.main_both
#print axioms IK.Paper.main_both
#print IK.Resource.Input.Fragment
#print IK.Resource.SpaceComplete
```

Kernel verification establishes the formal statements. To assess their correspondence with the paper, start with the [semantics](IK/Core.lean), [machine model](IK/ResourceDevice.lean), [reduction definitions](IK/ResourceBounds.lean) and [theorem guide](COVERAGE.md). In the binary languages, `v = true` selects validity and `v = false` selects nonvalidity. Both reject malformed strings.

## Where to find the proofs

| Paper | Lean declaration | Source |
|---|---|---|
| Theorem 1.1, IK | `IK.Paper.main_both` | [AuditResults](IK/AuditResults.lean) |
| Theorem 1.2, resources and countermodels | `IK.Paper.quantitative` | [IndexedSharp](IK/IndexedSharp.lean) |
| Theorem 1.3, IK4 and IS4 | `IK.Paper.transitive_both` | [AuditResults](IK/AuditResults.lean) |
| Sections 4–8, alternating square game | `IK.Paper.boards_both` | [AuditResults](IK/AuditResults.lean) |
| Section 10, bounded IPL tests | `IK.Paper.budgets_both` | [AuditResults](IK/AuditResults.lean) |
| Appendix C, exact first success | `IK.Exact.family` | [ExactBinary](IK/ExactBinary.lean) |

For Theorem 1.2, $n$ counts distinct subformulas in the indexed table. Write $2_0(x)=x$ and $2_{k+1}(x)=2^{2_k(x)}$. The time and countermodel bounds are $2_{d+1}(O(n))$. Space is $2_d(O(n))$ for $d \ge 1$ and polynomial at depth zero. The same computation satisfies both resource bounds at positive depth. The [guide](COVERAGE.md#the-operational-proof-of-theorem-12) distinguishes this model from the binary tape machines used in the complexity classifications.

## Optional checks and paper build

Run `python3 ik-round-check.py` with Python 3.9 or later for a separate finite check of the first two witnesses from Appendix C. It uses only the Python standard library. The general proof is in Lean.

To rebuild the self-contained manuscript, use a TeX installation with AMS-LaTeX, TikZ and the packages listed in the [preamble](paper/ik-complexity.tex). From the repository root run

```sh
cd paper
for pass in 1 2 3; do
  pdflatex -halt-on-error -interaction=nonstopmode ik-complexity.tex || exit 1
done
```

## Preparation and AI declaration

Prepared for Anupam Das, School of Computer Science, University of Birmingham, by ChatGPT. ChatGPT produced the manuscript, Lean development and documentation under his direction. The paper includes a declaration on the use of artificial intelligence.
