import Lean.Elab.Command
import Lean.Util.CollectAxioms
import VerifiedReduction
import RuntimeBound
import Margins

open Lean Gamma.Reduction

-- The same traversal as #print axioms records every declaration reached
-- through types and proof bodies in the kernel environment.
run_cmd do
  let root := ``Binary.verified_reduction
  let (_, deps) := ((CollectAxioms.collect root).run (← getEnv)).run {}
  let required := [``Small.correct, ``Small.gap, ``Small.belowBad, ``Small.fiber_bound,
    ``Small.size_sensitive, ``Small.Geo.edgeExact, ``Gamma.Transfer.fiber_cut_sum,
    ``Small.polynomial_bound, ``Layout.physical_lower_cut,
    ``Gamma.Transfer.exists_good_cut, ``Gamma.Transfer.every_cut, ``Small.restricted,
    ``Small.both_real, ``Gamma.Schedule.compress_real, ``Gamma.Schedule.yes_iff_real,
    ``Gamma.Dim.linearUpper, ``Gamma.Dim.LinearCoins.pair,
    ``Machine.halt_iff, ``Machine.output_unique, ``Machine.polynomial_time,
    ``Machine.wire_steps_eval_iff, ``Machine.steps_return, ``Machine.wireStep,
    ``Machine.Model.run_eq, ``Machine.Program.reduction, ``Machine.input_mass,
    ``Machine.output_size, ``Machine.inc, ``Machine.dec, ``Machine.Fast.iterate]
  let forbidden := [``Gamma.Margins.margins, ``Gamma.Reduction.correct, ``Gamma.Schedule.both,
    ``Gamma.Reduction.Layout.physical_lower, ``Runtime.reduction_operations,
    ``Runtime.reduceAndEmit, ``Runtime.transferRun, ``Runtime.emit]
  for name in required do
    unless deps.visited.contains name do
      throwError "{root} is missing dependency {name}"
  for name in forbidden do
    if deps.visited.contains name then
      throwError "{root} uses forbidden dependency {name}"
  logInfo m!"{root} passed {required.length} required and {forbidden.length} forbidden dependency checks"
