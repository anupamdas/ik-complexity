import IK
import Lean
open IK
#print axioms IK.Shared.global
#print axioms IK.Shared.models
#print axioms IK.finiteStairs_truth
#print axioms IK.finite_forward
#print axioms IK.Frontier.bounds
#print axioms IK.Frontier.simultaneous
#check IK.Shared.global
#check IK.finite_forward
#check IK.Frontier.bounds
#check IK.Frontier.simultaneous
#print axioms IK.Carry.successor
#print axioms IK.Carry.strategy
#print axioms IK.Carry.present
#print axioms IK.Double.harvest
#print axioms IK.Double.refutation
#print axioms IK.Double.length
#print axioms IK.Double.sharp_two
#print axioms IK.Double.sharp_transfer
#check IK.Carry.present
#check IK.Double.sharp_two
#check IK.Double.sharp_transfer
#print axioms IK.Select.equivalence
#print axioms IK.Select.compiled
#print axioms IK.Tile.committed
#print axioms IK.Tile.instantiated
#print axioms IK.Tile.winning
#print axioms IK.Tile.from_strategy
#print axioms IK.Tile.correct
#print axioms IK.Tile.Square.reduction
#print axioms IK.Tile.Square.size_bound
#print axioms IK.Tile.Square.lower
#print axioms IK.Tile.sharp_one
#print axioms IK.Tile.sharp_transfer
#check IK.Select.equivalence
#check IK.Tile.Square.reduction
#check IK.Tile.Square.size_bound
#check IK.Tile.Square.lower
#check IK.Tile.sharp_one
#check IK.Tile.sharp_transfer
#print axioms IK.Diagram.retract
#print axioms IK.Types.terminal_bound
#print axioms IK.Types.describe_agree
#check IK.Types.signed_bound
#check IK.Types.terminal_bound
#print axioms IK.Types.signed_bound
#print axioms IK.Types.twenty
#print axioms IK.Types.permanent
#print axioms IK.Types.twenty_test
#check IK.Types.twenty_test
#print axioms IK.Diagram.stream_correct
#check IK.Diagram.stream_correct
#print axioms IK.Diagram.positive_depth_stack
#print axioms IK.Diagram.node_bound
#print axioms IK.Diagram.stack_size
#print axioms IK.Diagram.blocks
#print axioms IK.Diagram.representatives
#print axioms IK.Diagram.sibling_bound
#print axioms IK.Diagram.chain_bound
#print axioms IK.Budget.affordable
#print axioms IK.Budget.stages
#print axioms IK.Budget.delay
#print axioms IK.Diagram.prune_closed
#print axioms IK.Diagram.pruned_characterisation
#print axioms IK.copy_letters
#print axioms IK.finite_transfer
#print axioms IK.Diagram.elimination
#print axioms IK.Diagram.correct
#print axioms IK.Round.len_test
#print axioms IK.Round.len_update
#print axioms IK.Round.len_flatten
#print axioms IK.Round.len_subs
#print axioms IK.Join.join_lifts
#check IK.Diagram.correct
#check IK.finite_transfer
#print axioms IK.copying
#print axioms IK.Profiles.truth
#print axioms IK.Profiles.finite_model
#print axioms IK.Search.correct
#print axioms IK.Search.validity
#print axioms IK.Call.collect
#print axioms IK.Samples.unique_address
#print axioms IK.Samples.comparison
#print axioms IK.Play.prepared
#print axioms IK.Binary.increment
#print axioms IK.Binary.long_count
#print axioms IK.Prefix.linear
#print axioms IK.Prefix.nonvalid
#print axioms IK.Prefix.lower
#print axioms IK.level_guards
#print axioms IK.global_definitions
#print axioms IK.depth_two_reduction
#print axioms IK.shallow_k4
#print axioms IK.shallow_s4
#print axioms IK.Round.cutoff
#print axioms IK.Round.exact_budget
#print axioms IK.Round.eventual
#print axioms IK.Round.complete_search
#print axioms IK.Round.guarded_round
#print axioms IK.Round.flatten_all
#print axioms IK.IPC.unroll
#print axioms IK.IPC.eventual_k4
#print axioms IK.IPC.plateau
#print axioms IK.IPC.sharp_budget
#print axioms IK.IPC.flatten_every_round
#check IK.Profiles.finite_model
#check IK.Search.correct
#check IK.depth_two_reduction
#check IK.Play.prepared
#check IK.Round.eventual
#check IK.IPC.unroll
-- Binary machine classifications and the semantic round bounds.
#print axioms IK.Paper.main
#print axioms IK.Paper.transitive
#print axioms IK.Paper.budgets
#print axioms IK.Complexity.ik
#print axioms IK.Complexity.depth
#print axioms IK.Complexity.ik4
#print axioms IK.Complexity.is4
#print axioms IK.Complexity.bounded
#print axioms IK.Complexity.shallow
#print axioms IK.Complexity.fixed_rounds
#print axioms IK.Complexity.unary_rounds
#print axioms IK.Complexity.raw_fixed
#print axioms IK.Complexity.raw_unary
#print axioms IK.Complexity.uniform_reductions
#print axioms IK.Complexity.round_reductions
#print axioms IK.Complexity.ceiling
#print axioms IK.GridCode.fixed_complete
#print axioms IK.GridCode.uniform_complete
#print axioms IK.GridCode.constant_complete
#print axioms IK.Classification.distinct_reductions
#print axioms IK.Round.Distinct.distinct_ipc
#check IK.GridCode.fixed_complete
#check IK.GridCode.uniform_complete
#check IK.GridCode.constant_complete
#print axioms IK.GridCode.fixed_upper
#print axioms IK.GridCode.fixed_hard
#print axioms IK.GridCode.uniform_upper
#print axioms IK.GridCode.uniform_hard
#print axioms IK.Matrix.counter_iff
#print axioms IK.Matrix.checker
#print axioms IK.Matrix.binary_time
#print axioms IK.Arena.game_iff
#print axioms IK.Arena.Program.fragment_space
#print axioms IK.Resource.Stack.Code.SD.game
#print axioms IK.Resource.Stack.Code.pad_tower
#print axioms IK.Resource.Stack.Code.Dict.transducer
#print axioms IK.Resource.Stack.Program.simulation
#print axioms IK.Resource.Stack.Program.transducer
#print axioms IK.Resource.Scan.fixed_queries
#print axioms IK.Resource.Transduce.equivalence
#print axioms IK.Resource.Transduce.ik_to_two
#print axioms IK.Resource.Transduce.total_unroll
#print axioms IK.Emit.printer
#print axioms IK.Emit.positive
#print axioms IK.Emit.arbitrary
#print axioms IK.Emit.Mid.board
#print axioms IK.Zero.hard
#print axioms IK.Rank.every_depth
#print axioms IK.Rank.no_bound
#print axioms IK.Rank.nonelementary
#print axioms IK.Rank.Board.specification
#print axioms IK.Rank.Board.uniform
#print axioms IK.Rank.Board.fixed_tiles
#print axioms IK.Rank.Board.fixed_bits
#print axioms IK.Main.quantitative
#print axioms IK.Main.sharp_binary
#print axioms IK.Main.binary_width
#print axioms IK.Main.no_binary_bound
#print axioms IK.Machine.TM.simulation
#print axioms IK.Machine.Midpoint.correct
#print axioms IK.Machine.DFS.classes
#print axioms IK.Print.compiler_time
#print axioms IK.Print.render_spec
#print axioms IK.Resource.Input.binary_search
#print axioms IK.Resource.ExponentialSpace.complement
#print axioms IK.Resource.TowerTime.complement
#print axioms IK.Classification.global_program
#print axioms IK.Round.Distinct.program
#print axioms IK.Round.exact_stock
#print axioms IK.Round.exact_IPC
#print axioms IK.Round.cutoff_height
#print axioms IK.Round.shallow_every_round
#print axioms IK.Established.unrolling
#print axioms IK.Established.cutoff
#print axioms IK.Established.exact
#print axioms IK.Established.plateau
#print axioms IK.Established.eventual
#print axioms IK.Established.flattened
#print axioms IK.Established.twenty
#print axioms IK.Established.terminal
#print axioms IK.Uniform.exists_pitts
#print axioms IK.Polarity.lyndon
#print axioms IK.Types.whole_bound
#print axioms IK.Types.whole_terminal
#print axioms IK.Types.small_charge
#print axioms IK.Lifting.splitU
#print axioms IK.Lifting.splitV
#print axioms IK.Lifting.restore
#print axioms IK.Lifting.plateau
#print axioms IK.Lifting.no_condition
#print axioms IK.Lifting.monotone
#print axioms IK.Lifting.quadratic
#print axioms IK.Lifting.concrete_three
#print axioms IK.Few.Addresses.finite_addresses
#print axioms IK.Few.Binary.few
#print axioms IK.Few.Binary.unbounded
#print axioms IK.Exact.family
#print axioms IK.Exact.finite_failures
#print axioms IK.Exact.Node.common
#print axioms IK.Budget.raw_budget
#print axioms IK.Exact.Witness.checklong
#print axioms IK.Exact.Witness.last_failure
#print axioms IK.Exact.Enumeration.distinct_counts
#check IK.Paper.main
#check IK.Paper.transitive
#check IK.Paper.budgets
#check IK.Complexity.uniform_reductions
#check IK.Complexity.ceiling
#check IK.Main.quantitative
#check IK.Main.sharp_binary
#check IK.Main.no_binary_bound
#check IK.Rank.Board.specification
#check IK.Rank.Board.fixed_bits
#check IK.GridCode.fixed_hard
#check IK.GridCode.uniform_hard
#check IK.Resource.Input.binary_search
#check IK.Resource.Stack.Program.simulation
#check IK.Emit.printer
#check IK.Round.Distinct.program
#check IK.Classification.global_program
#check IK.Established.unrolling
#check IK.Established.cutoff
#check IK.Established.eventual
#check IK.Established.twenty
#check IK.Lifting.concrete_three
#check IK.Few.Binary.few
#check IK.Exact.family
#check IK.Exact.Witness.last_failure

#print axioms IK.Paper.square
#check IK.Paper.square
#print axioms IK.Few.Binary.paper_few
#check IK.Few.Binary.paper_few
#print axioms IK.Reader.Bridge.preserve
#print axioms IK.Reader.Bridge.incorrect
#print axioms IK.Reader.survives
#print axioms IK.Reader.Addresses.matches_left
#print axioms IK.Reader.Addresses.matches_right
#print axioms IK.Reader.Addresses.genuine
#print axioms IK.Reader.Addresses.bad_pair
#check IK.Reader.Addresses.bad_pair
#print axioms IK.IPC.failure_layers
#check IK.IPC.failure_layers
#check IK.Paper.quantitative
#print axioms IK.Paper.quantitative
#check IK.Indexed.sharp
#print axioms IK.Indexed.sharp
#check IK.Indexed.dfs
#print axioms IK.Indexed.dfs
#check IK.Indexed.storage_with_input
#print axioms IK.Indexed.storage_with_input
#check IK.IndexedZero.sharp
#print axioms IK.IndexedZero.sharp
#check IK.Paper.main_both
#print axioms IK.Paper.main_both
#check IK.Paper.transitive_both
#print axioms IK.Paper.transitive_both
#check IK.Paper.boards_both
#print axioms IK.Paper.boards_both
#check IK.Paper.budgets_both
#print axioms IK.Paper.budgets_both
#check AuditMachine.reduces
#print axioms AuditMachine.reduces
#check AuditHeight.towerTime_effective
#print axioms AuditHeight.towerTime_effective
#check AuditWidth.sharp_binary_cone
#print axioms AuditWidth.sharp_binary_cone
#check AuditWidth.wide_without_cone
#print axioms AuditWidth.wide_without_cone
#check AuditStocks.validity
#print axioms AuditStocks.validity
#check AuditStocks.permanent
#print axioms AuditStocks.permanent
#check AuditStocks.both_plateaus
#print axioms AuditStocks.both_plateaus
#check AuditClaims.conditional
#print axioms AuditClaims.conditional
#check IK.Polarity.lyndon
#check IK.Stock.Closed
#check IK.Stock.Scoped
#check IK.Exact.binary_rounds
#print axioms IK.Exact.binary_rounds
#check AuditStocks.sharp_plateau
#check AuditStocks.explicit_stock
#check AuditStocks.three_families
open Lean
run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames do
    unless [`IK, `Init, `Std, `Lean].any (fun root => root.isPrefixOf mod) do
      throwError "Unexpected import {mod}"
  logInfo "Verified that the only imports are IK and Lean toolchain modules."
  let (_, proof) := (CollectAxioms.collect `IK.Paper.quantitative).run env |>.run {}
  if proof.visited.contains `IK.Resource.Probe || proof.visited.contains `IK.Main.quantitative then
    throwError "Unexpected dependence of the operational bound on annotations"
  for n in [`IK.Indexed.run,`IK.Indexed.step,`IK.Indexed.storage,`IK.IndexedZero.step] do
    unless proof.visited.contains n do throwError "Missing operational dependency {n}"
  logInfo "Verified both instruction tables and the storage proof occur in the dependency graph of Paper.quantitative. No Probe dependence."
  let names := env.constants.toList.filterMap fun (n, ci) =>
    if (`IK).isPrefixOf n && ci.isTheorem then some n else none
  let (_, report) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in report.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected dependency {ax}"
  logInfo m!"Inspected {names.length} theorem declarations in namespace IK (including generated theorems). Logical dependencies are {report.axioms}"
