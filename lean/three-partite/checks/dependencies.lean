import Lean.Elab.Command
import Lean.Util.CollectAxioms
import VerifiedReduction
import RuntimeBound

open Lean Gamma.Reduction

-- The same traversal as #print axioms records every declaration reached
-- through types and proof bodies in the kernel environment.
run_cmd do
  let root := ``Binary.verified_reduction
  let (_, deps) := ((CollectAxioms.collect root).run (← getEnv)).run {}
  let required := [``Small.correct, ``Small.gap, ``Gamma.Margins.margins,
    ``Small.polynomial_bound, ``Layout.physical_lower_cut,
    ``Gamma.Transfer.exists_good_cut, ``Small.restricted,
    ``Small.both_real, ``Gamma.Schedule.compress_real, ``Gamma.Schedule.yes_iff_real,
    ``Gamma.Dim.linearUpper, ``Gamma.Dim.LinearCoins.pair, ``Binary.output_exact,
    ``Binary.convert_matrix, ``Binary.polynomial_time, ``Binary.arithmetic,
    ``Small.Direct.reduction_words, ``Small.Direct.reduction_operations]
  let forbidden := [``Gamma.Reduction.correct, ``Gamma.Schedule.both,
    ``Gamma.Reduction.Layout.physical_lower, ``Runtime.reduction_operations]
  for name in required do
    unless deps.visited.contains name do
      throwError "{root} is missing dependency {name}"
  for name in forbidden do
    if deps.visited.contains name then
      throwError "{root} uses forbidden dependency {name}"
  logInfo m!"{root} passed {required.length} required and {forbidden.length} forbidden dependency checks"
