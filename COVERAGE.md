# The complexity of intuitionistic modal logic by modal depth

## Guide to the Lean proofs

Prepared for Anupam Das by ChatGPT  
School of Computer Science, University of Birmingham  
Companion to the manuscript of 31 December 2026

The main classifications are proved for binary languages with deterministic tape machines. They include validity and nonvalidity for IK at every fixed modal depth, unrestricted IK, both transitive logics at depth one, the transitive lower bounds from depth two onwards, and both round problems. Unrestricted IK, the unary-rank square game and the unary round problems are complete under both TOWER conventions. IK4 and IS4 are hard under both conventions already at depth two. The paper’s implication from an elementary ceiling on rounds to a TOWER upper bound for full IK4 is formalised with its premise explicit. No such ceiling is established here.

[Paper](paper/ik-complexity.pdf) · [Verification instructions](README.md#independent-verification) · [Short inspection file](Check.lean) · [Sample verification log](verification.log)

This guide maps the paper and its three appendices to declarations exported by `import IK`. IPL denotes intuitionistic propositional logic. Lean identifiers retain their original spelling. Names starting with `Audit` are absolute. Other declaration names are relative to `IK`. After building, run `lake env lean Check.lean` to see the main statements, then add further `#check` or `#print axioms` commands for individual results.

### Main statements

| Manuscript | Lean entry points | Conclusion |
|---|---|---|
| 1.1 | `Paper.main_both` | IK is complete for polynomial-height TOWER under polynomial-time reductions and elementary-height TOWER under elementary reductions. At each fixed depth bound d it is d-EXPSPACE-complete under polynomial-time reductions, including PSPACE for d = 0. |
| 1.2 | `Paper.quantitative`, `Indexed.sharp`, `Shared.models`, `AuditWidth.sharp_binary_cone` | Deterministic time, peak live storage, finite countermodels and an antichain of size at least $2_{d+1}(m)$ above every refuting point of the lower-bound family. |
| 1.3 | `Paper.transitive_both`, `Complexity.shallow`, `Complexity.ik4`, `Complexity.is4` | Depth one is EXPSPACE-complete. From depth two onwards each fixed fragment is polynomial-time equivalent to its full logic and TOWER-hard in both senses. No elementary finite countermodel bound exists at depth two. |
| 4.2 and §§5–8 | `Paper.boards_both`, `Paper.square` | Square-game classifications and a single translation witnessing exact depth, semantic equivalence, a bounded finite countermodel when the game is won, and the antichain lower bound on every refutation. |
| §10 | `Paper.budgets_both`, `Complexity.uniform_reductions`, `Round.Distinct.program` | The fixed and unary round problems have the same classifications as the corresponding IK depth problems. The IK4 translation to depth two preserves every test simultaneously. |
| Appendix C | `Exact.family`, `Exact.binary_rounds` | The first successful IPL round for the explicit family is exactly $2^{2^n}+n-1$. |

### Mathematical conventions and §2

* `Core.lean` defines formulas, the intuitionistic preorder, the modal relation, the two frame lifts, hereditary valuations, forcing and validity. The IK4 and IS4 tags respectively require transitivity and reflexive transitivity. Validity ranges over arbitrary models. `Model.persist`, `ipc_transfer` and `copy_letters` give the persistence and copying arguments of Lemma 2.1.
* The formula size `F.len` counts one symbol per letter. A formula's list `F.subs` may contain duplicates. `Shared.stock` keeps one copy of each distinct subformula. `Resource.Input.bits` is ordinary prefix tree syntax with constructor tags and self-delimiting binary letter indices. The formalisation distinguishes these three lengths.
* Write $2_d(n)$ for `Profiles.tower n d`. Thus $2_0(n)=n$ and $2_{d+1}(n)=2^{2_d(n)}$. Depth d is an inclusive bound unless a statement specifies equality. The polarity argument v = true selects validity and v = false selects nonvalidity. Both languages reject malformed inputs. Complementation is applied to languages on all words with syntax checks where needed.

### Machine model and resource accounting

`Resource.Device` uses one deterministic, one-sided tape with a finite state set, a finite work alphabet and two distinguished, nonblank input codes. A trace checks each step up to the first halt. Space S permits head positions 0 through S. `Resource.OutputsIn` charges a halting transducer with an output track and the head returned to the origin.

* `Resource.ExponentialSpace d` uses $2_d(p(n))$ space for polynomially bounded p. `Resource.TowerTime` uses $2_{2_k(p(n))+1}(1)$ time for some fixed k. This specifies the elementary upper bound on the height explicitly.
* `Resource.PolyTowerTime` is the union over k of time $2_{(n+2)^k}(1)$. `Resource.polyTowerTime_height` gives an equivalent polynomial bound on height. The hard and complete versions use `Resource.ManyOne 0`. `AuditPolynomial.short_time` establishes membership by controlling the height of the search and `AuditPolynomial.fast` gives polynomial reductions from arbitrary languages in this class. See `AuditPolynomial.ik`, `transitive`, `boards` and `rounds` in `AuditPolynomialHeight.lean`.
* `Resource.ManyOne 0` uses polynomial-time transducers. `Resource.ElementaryReduction` existentially quantifies a fixed tower height for the transducer's time bound. Both require correctness on every input word.
* The namespace `Resource.Stack.Code` contains compositional proofs of what bit-stack programs compute and how much time and storage they use. `Resource.Stack.Code.compile` verifies compilation into finite control. `Resource.Stack.Program.simulation` and `Resource.Stack.Program.transducer` implement finite-control stack programs on the tape. For a decider with bounds T and S, the simulation costs at most (2S+3)T transitions and visits indices at most S. The compiler, clocks, dictionary operations and binary scans are part of the development.
* Closure facts include `Resource.ExponentialSpace.complement` and `Resource.TowerTime.complement`. The more general transfer theorems in `Main.lean` are useful separately. No compiler hypothesis, interpolation premise or complexity-class equality occurs in `Paper.main`, `Paper.transitive` or `Paper.budgets`.

Independent definitions of forcing and of the deterministic machine appear in `AuditClaims.lean` and `AuditMachines.lean`. `AuditClaims.valid` compares with nonempty frames. `AuditMachine.trace` checks first halt, the left boundary and all head positions. `AuditMachine.spaceClass` and `AuditMachine.reduces` normalise the resource predicates, including the complete output word. `AuditHeight.towerTime_effective` and `AuditHeight.elementaryReduction_iff` compare the elementary convention with explicit growth rates. The transducer can reuse input cells. `Resource.OutputsIn.length` allows the full input length as well as running time and the endpoint cell. The standard simulation of multiple ordinary tapes by tracks is an external model comparison.

### §3. Diagrams, time, space and finite models

| Part | Lean entry points | What is proved |
|---|---|---|
| Diagrams | `Diagram.truth`, `Diagram.elimination`, `Diagram.correct`, `Search.correct`, `Search.validity` | Truth at the remaining modal depth, correctness of iterated deletion with a finite iteration cutoff, and decision procedures. |
| Counting | `Profiles.count_codes`, `Profiles.cards_bound`, `Profiles.runs_bound`, `Profiles.finite_model`, `Shared.models` | A history stores realised successor profiles at one smaller depth. A list covering the worlds gives an upper bound even when it contains repeated entries. |
| Pruning | `Diagram.prune_closed`, `Diagram.pruned_characterisation`, `Diagram.retract` | Pruning off a distinguished path preserves the relevant conditions. The retraction fixes retained children. |
| Class lists | `Diagram.blocks`, `Diagram.chain_bound`, `Diagram.representatives`, `Diagram.stream_correct`, `Diagram.node_bound`, `Diagram.stack_size`, `Diagram.positive_depth_stack` | Search by classes with bounded representatives and recursion on strictly increasing classes. The proofs control the number of nodes and the stored lists. |

#### The operational proof of Theorem 1.2

For n distinct subformulas and modal depth d put D = $2_d(n+3)$. In `Paper.quantitative` the constants c,k are chosen before the alphabet, its equality instance and the formula. The common indexed input `IndexedZero.input` consists of a finite array of rows, a root address and the address list. The costs start with this representation. Neither atom indices nor syntax-tree equality are consulted during the search.

* `Indexed.InTime` gives at most $2_{d+1}((n+4)c)$ transitions including a dispatch on the root depth. `Indexed.Trace` gives a first halt of the depth-first program within 2^(D^k) steps and charges the input and every configuration up to and including halt. Its space bound is (n+3)^k at depth zero and $2_d((n+4)(k+1))$ at positive depth.
* `Indexed.dfs` and `Indexed.short_positive` show why the **same run** suffices at every positive depth. At depth zero the exponential time estimate uses `IndexedZero.sharp`. The space estimate still uses the depth-first program. The formal units are indexed transitions and storage words in the abstract machine. They measure neither the execution of the Lean evaluator nor the cost of constructing the input table from bits.
* `Shared.models` bounds a finite witness by $2_{d+1}(n+3)$. `AuditWidth.sharp_binary_cone` uses `Rank.harvest` and transports the location of the antichain through letter numbering. `AuditWidth.wide_without_cone` demonstrates why width somewhere in the model would be insufficient.

| Proof component | Files in IK/ | Checked argument |
|---|---|---|
| Input and depth-zero time | `IndexedZeroTable`, `IndexedZeroMachine`, `IndexedZeroChecks`, `IndexedZeroSchedule`, `IndexedZeroCorrect`, `IndexedZero` | Generate the 2^n labels, perform 2^n+1 deletion passes with explicit cursors and search the survivors. The actual work is polynomial in 2^n. |
| Candidate forests | `IndexedForest`, `IndexedSound`, `IndexedEncode` | `Indexed.Alive` allows repeated labels and up to D² nodes in total. Pruned class lists supply completeness. Closure under requests gives soundness for this larger set of candidates. |
| Execution | `IndexedProgram`, `IndexedRun`, `IndexedRuntime` | `Indexed.step` has a finite list of cases. `Indexed.Eval.runtime` turns an evaluation of height h into a deterministic stack run with first halt by 4·2^h − 3. |
| Height | `IndexedChecks`, `IndexedTestsLocal`, `IndexedTests`, `IndexedWalk`, `IndexedRequest`, `IndexedGenerate`, `IndexedSearch`, `IndexedPrep`, `IndexedBound` | Branch costs include label scans, constructing and splitting the node budget, tree walks, replies, and preparing D and D². `Indexed.computed` bounds height by an absolute polynomial in D. |
| Peak storage | `IndexedStorageData`, `IndexedStorageGrow`, `IndexedStorage` | `Indexed.Store.Room` and `Indexed.Store.preserve` bound live operands along both successors. `Indexed.storage_with_input` includes suspended commands, counters, returned bits and input. Expanded occurrences are charged even if shared. |
| Assembly | `IndexedSharp`, `AuditSharp` | `Indexed.sharp`, `AuditWidth.sharp_binary_cone` and `Paper.quantitative` combine the results. |

The earlier `Main.quantitative` bounds numerical fields in `Resource.Probe`. It remains available for comparison. `Audit.lean` checks that the new `Paper.quantitative` reaches both instruction tables and the storage proof, and is independent of these earlier annotations.

#### Binary inputs

The ordinary binary tape bounds use two independent implementations.

* `Matrix.counter_iff`, `Matrix.checker` and `Matrix.binary_time` verify exhaustive search through finite-model certificates, including the frame relations and truth data. The unary size bound is built by `Resource.Stack.Code.pad_tower`.
* `Arena.game_iff`, `Arena.valid_iff` and `Arena.Program.fragment_space` use a bounded game on bundles of diagram witnesses. `Resource.Stack.Code.SD.game` implements depth-first evaluation. For fixed d the workspace is polynomial in $2_d(|w|+3)$ for the binary input w.

These tape implementations establish the class inclusions under the same machine definitions used for hardness. The estimates with a linear bottom argument in the number of distinct subformulas belong to the separate indexed procedures.

### §4. Square games

`Tile.Square` uses row-major play. At each cell a challenge bit is supplied before a tile is chosen. The argument to `Tile.Square.wins` is the logarithm to base two of the side length. For rank d ≥ 1 and parameter m the side length is $2_d(m)$.

* `GridCode.constant_complete` omits a fixed positive rank from inputs. `GridCode.fixed_complete` includes the rank and checks equality. `GridCode.uniform_complete` takes the rank in unary. `Paper.boards_both` includes the polynomial-height classification as well. The decoder checks m ≥ 2, positive rank, the nonempty list of tiles, declarations of references, and the explicit tables and delimiters. Repeated entries are allowed.
* `Machine.TM.simulation` formalises the alternating machine simulation. `Machine.Midpoint.correct` also supplies a direct route from deterministic space. A row commits to a whole intermediate configuration before the next row's first challenge selects which half to verify. This order prevents the configuration from depending on the challenge.
* `Machine.TM.fixed_reduction`, `Machine.TM.uniform_reduction` and `Emit.Mid.board` connect computations with boards. `Zero.hard` handles propositional depth by the narrow-board construction. The space base case is proved internally.

### §§5–8. Strategies, countermodels and syntax

For each m > 0 and d ≥ 0, `Rank.Board.emit B m d` has depth **d+1**. Put N = $2_{d+1}(m)$. The formula is IK-nonvalid exactly when the answering player wins on the N by N board. In every refutation there are $2^{N^2}$ pairwise incomparable intuitionistic extensions of the refuting point. `Paper.square` proves these conclusions together with the finite witness for the same output.

The general reduction in Lean records each incoming binary carry during play. A current bit and its carry determine the successor bit. Endpoint conditions rule out wraparound where required. Independent histories carry the two coordinates. This is the construction in §§5–8 of the revised paper.

| Part | Lean entry points | Scope |
|---|---|---|
| §§5–6 and binary successor | `Samples.samples_exist`, `Samples.unique_address`, `Samples.comparison`, `Samples.replace_test`, `Binary.increment`, `Carry.successor`, `Carry.wrap` | Existence, comparison, test substitution, the local criterion for increment, and its carry version. |
| §6 | `Call.collect`, `Play.one_move`, `Play.extract`, `Play.prepared`, `Rank.Board.extraction` | Collection and online play from prepared duties, including incompatible completions. The all-rank board theorem discharges the obligations of the carry construction. |
| 7.1 | `Prefix.committed`, `Prefix.filled`, `Prefix.steps`, `Rank.seed_ready` | Prefix commitments, extensions and the recursive history model. |
| 7.2 | `Join.source`, `Join.spent`, `Join.join_lifts`, `Rank.realize` | Bounded projections, the two frame lifts, and attaching the recursive calls. |
| Additional reader lemmas | `Reader.Bridge.preserve`, `Reader.Bridge.incorrect`, `Reader.Addresses.genuine`, `Reader.Addresses.bad_pair`, `Reader.survives` | The marked cone preserves old guarded formulas. A forbidden pair at consecutive addresses refutes the reader. The abstract bridge accepts realised lower calls. The preservation of a correct pass assumes the specified collection property. |
| §7 | `Rank.Board.inverse`, `Rank.Board.correct`, `Rank.Board.specification` | Winning strategies give countermodels at all ranks. The history model can be infinite. The independent profile theorem supplies a finite witness. |
| §8 | `Rank.Board.uniform`, `Rank.Board.fixed_tiles`, `Rank.Board.fixed_bits`, `Emit.printer`, `Emit.positive`, `Emit.arbitrary` | Uniform polynomial symbol bound in m, d and the tile-list length. For fixed d and tile count the output is linear in m symbols and O(m log m) bits. The reductions charge the actual binary printer. |

The reader lemmas are an independent alternative for certain local arguments. The full strategy equivalence uses the incoming carry construction.

`Prefix.linear`, `Prefix.nonvalid` and `Prefix.lower` handle depth zero. For every fixed positive d, `AuditWidth.sharp_binary_cone` gives a family of exact depth d, at most c(d)m symbols and $O_d(m \log m)$ bits, with a bounded finite countermodel and an antichain of at least $2_{d+1}(m)$ points above **every** refuting point.

### §9. Transitivity

* Lemma 9.1 is covered by `level_guards`, `guard_md` and `guard_len`. The guards preserve depth and have a factor-three symbol bound. `finite_transfer` and `finite_forward` control finite copies in the two directions.
* Lemma 9.2 is covered by `global_definitions`, `Shared.minimal` and `Classification.global_program`. The binary polynomial-time abbreviation has depth at most two and length at most 24n+10 symbols for n distinct subformulas. `Resource.Transduce.equivalence` supplies both polynomial reductions for every fixed d ≥ 2. `shallow_k4`, `shallow_s4` and `Complexity.shallow` handle the smaller depths.
* `Rank.nonelementary`, `Rank.no_bound`, `Main.binary_width` and `Main.no_binary_bound` give the depth-two obstruction. In particular the binary-input statement quantifies over each fixed k and every proposed bound f dominated by $2_k(p(n))$. The lower bound applies even to inputs admitting finite countermodels. It is a model-size result and supplies no matching decision-time upper bound.

### §10. Canonical IPL rounds

`Established.stage b S r` chooses the concrete uniform interpolants. The value true for b propagates the transitive constraints. `Uniform.exists_pitts` and `Uniform.pitts` supply the elimination operations. `Stock.Closed` requires the operands of the stock’s modal formulas to be scoped over the stock. `Stock.Scoped` requires each outermost modal subformula of the query to belong to the stock. `Stock.closed_subs` and `Stock.scoped_of_subs` cover the subformula stock. Generic results parameterised by these operations are specialised inside the development.

| Part | Lean entry points | Scope |
|---|---|---|
| 10.1 | `Established.unrolling`, `IPC.failure_layers`, `Resource.Transduce.total_unroll` | IPL entailment agrees with the modal test. A failure at r gives levels 0 through r, constant on intuitionistic extensions. Modal edges decrease the level by exactly one. The local constraints hold throughout the positive levels and the query fails at level r. |
| 10.2 | `AuditStocks.validity`, `AuditStocks.ik_plateau`, `AuditStocks.sharp_plateau`, `Established.eventual` | IK stabilises by the depth of a closed stock. The iterated boxes witness sharpness for the stock. `AuditStocks.permanent` propagates a plateau and `AuditStocks.explicit_stock` treats closed stocks with scoped queries. IK4 validity is equivalent to success at some finite round. |
| 10.3 | `Paper.budgets_both`, `AuditClaims.fully_uniform`, `AuditClaims.limited_uniform` | For each format the same two polynomial transducers preserve the unary budget and work with arbitrary restrictions on the allowed budgets. Both polarities and both iterations are covered. The IK4 input can also be restricted to depth two. |
| 10.4 | `Established.flattened`, `Round.exact_stock`, `Round.Distinct.program`, `Round.Distinct.preserved`, `Round.Distinct.distinct_ipc`, `Classification.distinct_reductions` | The stock update respects each stage. The polynomial binary translation on a formula a has at most 10·len(a)+5 symbols. Its duplicate-free output stock has exactly one more modal name. |
| 10.5 | `Round.cutoff_height`, `Complexity.ceiling` | If successful depth-two IK4 inputs of symbol length n always succeed by e(n), and e is bounded by a fixed-height tower over a polynomial, then full IK4 is elementary-height TOWER-complete under elementary reductions. The proof uses a computable majorant. |

The existential statement in 10.2 gives a semidecision characterisation for IK4. The additional ceiling in 10.5 remains a hypothesis. The explicit counter families below constrain this iteration, without excluding different algorithms.

### Appendix A. First plateaux

The sign argument in A.1 uses the adjunctions (10.1) and two instances of IPL Lyndon interpolation. The proof of `Polarity.lyndon` uses only the semantics. Section 11 describes this argument.

| Source in `IK/` | Role |
|---|---|
| `Polarity.lean` | `Polarity.Signed` defines the allowed polarities of modal names. `Polarity.Lyndon` specifies the box and diamond interpolation properties. |
| `ProofSigned.lean` | `Polarity.Realized` describes the full truth set of a model point. `Polarity.compact_two` uses `IPC.compactSigns` to enforce simultaneous truths and failures. The two projections from the paired model lift extensions by `Polarity.liftL` and `Polarity.liftR`. The truth lemmas `Polarity.truthL` and `Polarity.truthR` apply to formulas of modal depth zero. |
| `ProofLyndon.lean` | `Polarity.positive` and `Polarity.negative` extract the two interpolants. `Polarity.lyndon` supplies both for each finite stock. |

* A.1–A.2. `Types.whole_bound` and `Types.whole_terminal` handle signed types over finite rooted orders, including the terminal-vector condition. `Types.small_charge` gives 10b+4d ≤ 20 for at most two names, where b and d here count boxes and diamonds. The terminal-vector bound is conditional on the stated extremal-point property for each name.
* A.3–A.4. `Lifting.splitU`, `Lifting.splitV`, `Lifting.restore`, `Lifting.plateau` and `Lifting.no_condition` implement the change of target tuple. With the respective lifting premises the bounds are ℓ+mD and ℓ+D for m modal names and maximum depth D. `AuditStocks.both_plateaus` collects the two conditional estimates with the unique-head condition.
* A.5. `Lifting.monotone`, `Lifting.quadratic` and `Lifting.concrete_three` give the special cases D, mD ≤ m² and 20+D ≤ 23 under the corresponding restrictions. They do not impose a bound on arbitrary stocks.

### Appendix B. Few modal names

`Few.Binary.paper_few` proves the three alternatives for n ≥ 4, using the bottom-valued star for the first alternative. `Few.Binary.few` gives families for all positive n. They have depth two, at most 60900n symbols, at most (4+2(⌊log₂ n⌋+17))60900n bits, and first success exactly at 2^n for their own stock. `AuditStocks.three_families` packages all three restrictions and the positive range.

The first alternative excludes both disjunction and diamond. The second has exactly six different boxes. The third has four boxes and one diamond. For the latter two cases Lean uses bounded-width circuits. `Few.Addresses.finite_addresses` obtains finite address models. `Few.Binary.unbounded` rules out every bound on first success depending only on the number of names and the modal depth, already for five names and depth two.

### Appendix C. Exact double exponential

| Part | Lean entry points | Scope |
|---|---|---|
| C.1 | `Exact.family`, `Exact.binary_rounds`, `Exact.finite_failures` | At every n ≥ 1 the formula has depth two, at most 12000+6400n symbols and at most that many distinct subformulas. Its bit length is at most (4+2(⌊log₂ n⌋+16))(12000+6400n). It succeeds at budget r exactly when r ≥ $2^{2^n}+n-1$. Every shorter budget has a finite IPL counterexample. |
| C.2 | `Exact.Node.common` | A common activation with outgoing samples and a coherent nonwrapping increment. |
| C.3 | `Budget.raw_budget`, `Budget.stages`, `Budget.delay` | The two frame lifts are required after deletion at each relevant budget. |
| C.4 | `Exact.Witness.checklong`, `Exact.Witness.last_failure` | The formula and the edge clauses hold after adding shortcuts. The capped-path witness keeps a missing bit on a shortcut and establishes failure one round before the threshold. |

`Exact.Enumeration.distinct_counts` separately verifies counts of 150 and 3,878 distinct enumerated coordinates in the two small examples. The Python program mentioned in the manuscript is outside the formalisation. The semantic proof for arbitrary n is independent of those computations. The checker index in Appendix C includes the origin i, as in `ExactFrame.lean`. Run `python3 ik-round-check.py` to reproduce the finite checks.

### Reproduction and scope

Run `lake clean` and then `bash verify.sh` at the repository root with Lean 4.19.0. The audit checks the logical dependencies of every imported theorem in namespace `IK`, including generated theorems. Its permitted list is `propext`, `Classical.choice` and `Quot.sound`. The audit verifies the instruction and storage dependencies of Theorem 1.2 and rejects module imports outside `IK`, `Init`, `Std` and `Lean`.

`Replay.lean` rechecks exported safe declarations module by module above a fresh Std environment with the same Lean 4.19.0 kernel. It excludes unsafe and partial declarations. The supplied clean run used an isolated directory containing only the main project. It processed 404 IK modules including the root and replayed 17,767 safe declarations across the entire difference from Std. It recovered 11,923 theorems, including 10,694 in IK modules and 8,657 under the IK namespace. The counts differ because of private and generated names, the top-level audit namespaces and extra toolchain imports. There were no new safe axioms.

ChatGPT produced the Lean development and this guide under Anupam Das's direction. The formal statements are the objects checked by Lean. The comparisons with the manuscript, identification of the complexity conventions, and discussion of alternative proofs are supplied to support independent mathematical review.
