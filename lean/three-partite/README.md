# Scheduling and minimum linear arrangement on interval orders

## Scheduling near fractional dimension two

Run `lake build` and `python checks/audit.py` in this directory with Lean 4.24.0. The audit includes [Cap.verified](CapVerified.lean). A single program and polynomial bound are chosen for each real cap c > 2, before the input graph and target are supplied.

| Part | What the theorem uses |
| --- | --- |
| [Two-page input](CapTriangle.lean) | A simple ordered graph with page labels and no alternating endpoints on one page. Adding a disjoint triangle increases the independent set target by one. |
| [Energy](CapEnergyBridge.lean) | The sum over all crossing pairs and origin terms detects the independent set target. |
| [Scheduling](CapCorrect.lean) | The common order has two positive integer job profiles. Both decisions allow real start times and idle time. |
| [Dimension](CapDimension.lean) | A list of 2R extensions covers each incomparable direction at least R−1 times. A uniform lower gap for every fold multiplicity proves strictness above two. Three extensions suffice and two cannot. |
| [Program](CapAssemble.lean) | A fixed table program emits the counts, thresholds, scaled mobile cuts, weights and processing times. The guard coordinates follow from row order. |
| [Cost](CapProgramTable.lean) | The arithmetic interpreter counts input reads, integer operations, bounded loops and scalar writes. Both its step count and all integer magnitudes have polynomial bounds in n+e for explicitly listed graphs with 0 ≤ k ≤ n. |

The program emits the scheduling data. The formal dimension proof constructs witnesses separately. The proof uses the infimum over finite fold ratios as the definition of fractional dimension. The source hardness results and binary simulation argument are given in the [paper](../../papers/Threshold.pdf).

## Height-three construction

Start with [VerifiedReduction.lean](VerifiedReduction.lean). The theorem `Gamma.Reduction.Binary.verified_reduction` combines the decoded binary output, cost bound, three decision equivalences and structural certificates. The input graph uses the strict upper triangle of a Boolean matrix on n vertices. The target k is a natural number, with 0 < n and k ≤ n.

[IntervalClass.lean](IntervalClass.lean) proves the equivalence with interval orders and verifies that no orientation of the permutation graph of 2143 is Γ-oriented. The [worked example](../../examples/quintic.md) and the [cut counterexample](../../papers/Review-responses.md) describe the two new integer checks.

## Why the vertex bound is quintic

[SpacedSource](SpacedSource.lean) replaces each of the e edges by a three-edge path. It uses five bands of width n+e and isolated vertices to separate endpoints. The target increases by 4(n+e). [MachineSpace](MachineSpace.lean) implements the conversion on the binary tree machine. [Quintic](Quintic.lean) proves that the composed reduction `Spaced.reduce` has Θ((n+e)⁵) vertices for n ≥ 1. The theorem `Spaced.sparse_bound` specializes this to O(n⁵) for e ≤ 2n, including the NP-hard subcubic family. The dense bound remains O(n¹⁰). The verified entry point `Program.full.code` runs on the original matrix and performs the entire conversion.

The remaining paragraphs use n for the **prepared** graph size. Spacing makes n ≥ 5 for every nonempty input. It has at most n edges, each with index span at least u = ⌊n/16⌋+1. The direct construction is in [SmallData.lean](SmallData.lean). The following theorems belong to Gamma.Reduction.Small.

| Result | What Lean checks |
|---|---|
| transfer_bounds | A labeling that leaves room for the canonical error gives an arrangement below or at the threshold. Any accepted arrangement gives a labeling at or below the point target. |
| midpoint_test | At the midpoint the labeling and arrangement decisions are equivalent. The score gap absorbs the canonical error. |
| correct | Independent Set is equivalent to a feasible arrangement under the exact computed length bound. Every comparable pair is an arc. |
| midpoint_formula | The threshold uses a midpoint plus a lower bound on the contribution of triples with one ordinary middle vertex. The physical core unit has multiplicity TM. |
| reduction_family and polynomial_bound | Nested out-neighborhoods, height at most three and at most cSize (1+n)⁵ vertices. |
| both | The same Independent Set decision is equivalent to each of two scheduling decisions with a common bound. Unit durations use the original order and unit weights use its dual. |
| both_timed | Both equivalences with nonnegative integer starts and arbitrary idle time. Both orders have height and dimension three, fractional dimension in [7/3, 8/3], an interval representation and all minima below all maxima. Job parameters are positive and at most 2N−1. The decision bound is at most 2N³. |
| both_real | Both equivalences and the same bounds with arbitrary nonnegative real starts, including initial and intermediate idle time. |

## How the shorter proof fits together

- [Balanced](Balanced.lean), [BalancedEdge](BalancedEdge.lean), [SmallModel](SmallModel.lean), [SmallParts](SmallParts.lean), [SmallEdge](SmallEdge.lean), [SmallEstimate](SmallEstimate.lean) and [SmallScore](SmallScore.lean) formalize the planar configurations, auxiliary error and cancellation. They specialize the geometric arguments to the new scales. [SmallDecision](SmallDecision.lean) preserves the full forward margin.
- The normalized core unit is M = 2²⁴s³ with s = n+1. The executable graph multiplies every ordinary point count by T = 2²⁶s once. Each energy is then measured in T² units. The proof uses the zero-slack case of Copies.amplification for this exact change of units.
- [SmallFiber](SmallFiber.lean) and [SmallSize](SmallSize.lean) prove the numerical inequalities, including the bound on the sum of both errors. [Cut](Cut.lean), [LayoutCut](LayoutCut.lean) and [SmallLayout](SmallLayout.lean) show that cutting at any special middle vertex in any feasible permutation gives a labeling within the excess budget. At most 2TM ordinary vertices share a coordinate. The charge for each pair and the effective excess are each capped at half the boundary size. Hence 16m special vertices suffice for m ordinary ones. The binary theorem includes the exact total 2a + 17m. [SmallProfile](SmallProfile.lean) gives the structural restrictions on both precedence orders.
- [RealTime](RealTime.lean) defines real numbers by Dedekind cuts over the rationals. [RealSchedules](RealSchedules.lean) proves that packing a feasible permutation decreases or preserves each real completion time and the weighted objective.
- [LinearCoins](LinearCoins.lean) proves the pairwise distribution by recursion on the seed length. [LinearUpper](LinearUpper.lean) labels all N jobs, although only the middle jobs use coins. Each order has a fractional realizer with at most 16(N+1) extensions counting repetitions. The certificate is separate from the reduction output.

[SameOrder](SameOrder.lean) also proves the two objectives agree on each packed sequence of a common order when weights and processing times use opposite degree differences. This is a corollary. The binary output still supplies one shared numerical vector and the two dual orders.

[PinWitness](PinWitness.lean) proves that sufficiently short extensions have a tight job on each side at every site. [PinnedSingle](PinnedSingle.lean), [PinnedLayout](PinnedLayout.lean) and [SmallPins](SmallPins.lean) count the triples involving one middle vertex without assuming sorted sources or sinks. [PinnedMargins](PinnedMargins.lean) bounds the residual and proves that every yes witness is short enough. Using the lower bound reduces the uncertainty from quadratic to linear per core job.

## Binary running time

[MachineTime](MachineTime.lean) defines one closed program and its input and output. For every valid packet x, the first halt occurs after exactly |x| + 2D + |y| + 3 transitions, where D counts instruction dispatches and y is the output packet. The theorem `halt_iff` characterizes the final bits for every fuel budget, including budgets too small to finish. The theorem `polynomial_time` gives uniform constants c and d bounding that time by c(|x| + 1)^d.

* [MachineCore](MachineCore.lean) defines instructions on immutable binary trees. [MachineSteps](MachineSteps.lean) gives a deterministic transition function with a stack. One transition examines or creates a bounded number of nodes and can reuse subtree references. Every dispatch has a matching return. [MachineWire](MachineWire.lean) proves the exact cost including one transition per bit and three phase changes.
* Packets use postfix trees. A leaf is 0 and an internal node is the encodings of its two children followed by 1. Numbers are canonical little-endian lists of Booleans. False is a leaf, true a pair of leaves. The input is (n, k, row-major list of n² entries). The output is (N, forward rows, reverse rows, shared loads, arrangement threshold, schedule threshold). Tuples associate to the right. Unit data are implicit. Both formats are injective.
* [MachineDigits](MachineDigits.lean) and [MachineArith](MachineArith.lean) implement arithmetic with digit folds and iteration. [MachineLists](MachineLists.lean), [MachineMap](MachineMap.lean) and [MachineRanges](MachineRanges.lean) implement list operations. The instruction set has no primitive natural-number arithmetic or array access.
* [MachineModel](MachineModel.lean) proves that the first-order computation returns the six fields of [ScheduleOutput](ScheduleOutput.lean). [MachineBuild](MachineBuild.lean) and [MachineEmit](MachineEmit.lean) implement it as machine code. [MachineFast](MachineFast.lean) and [BitPolynomial](BitPolynomial.lean) bound dispatches and result sizes together using numeric values and list lengths. [MachineSize](MachineSize.lean) relates this measure to packet lengths. The dense matrix and k ≤ n are essential to this argument.

The implementation favors simple proofs over speed. The time theorem covers valid inputs and excludes printing optional realizers. It measures tree-machine steps with shared references. A simulation by a tape machine, timing of native Lean code, and the hardness of Independent Set are outside the formalization. The separate [BinaryCodec](BinaryCodec.lean) arithmetic examples and the earlier word-operation bounds below play no role in the joint theorem.

## Build and audit

Use Lean and Lake 4.24.0 and Python 3.10 or later. No additional Lean packages or Python dependencies are needed.

~~~sh
lake build
python checks/audit.py
lake env lean checks/dependencies.lean
lake env lean checks/machine.lean
python checks/direct.py
python checks/quintic_example.py
python checks/cut_lower.py
python checks/every_cut.py
python checks/seven.py
python checks/check_pairs.py
~~~

The audit checks the dependencies on axioms of public named theorems, allowing only propext, Classical.choice and Quot.sound. The Lean dependency test traces the joint theorem through the cut, margins, real-time compression, linear realizer and machine proofs. It rejects dependence on the older decision and runtime proofs. The machine test checks bit carries, borrowing, input parsing, edge extraction, subdivision and both schedules on a three-job example, including the transition just before halting. The direct test independently checks the mathematical construction for every labeled graph on one to four vertices and every valid target. The every-cut test checks the strengthened converse on small orders. The remaining tests check the seven-job obstruction and the special-vertex inequality.

## Earlier construction and shared results

Gamma.Reduction.correct and Gamma.Schedule.both_timed retain the previous construction with the exponent 57. The runtime model below concerns that construction. The direct reduction has a separate proof of its vertex bound.

| Source | What it checks |
| --- | --- |
| [Gamma](Gamma.lean) and [Reduction](Reduction.lean) | The graph class, feasibility, arc cost, height bound, and executable construction of the target graph and threshold. |
| [PointDecision](PointDecision.lean) and [Copies](Copies.lean) | Encoding Independent Set in weighted points, including the threshold gap, uniform labels and amplification. |
| [LayoutPhysical](LayoutPhysical.lean), [LayoutSetup](LayoutSetup.lean) and [PointPacking](PointPacking.lean) | How point labels give vertex arrangements and how arrangements yield the bounds on point energy. |
| [RuntimeReduction](RuntimeReduction.lean), [RuntimeBound](RuntimeBound.lean) and [RuntimeWords](RuntimeWords.lean) | Agreement of the full adjacency-matrix emitter with the reduction, a degree-114 polynomial bound on charged word operations, and bounds on the sizes of the numbers used. |
| [Membership](Membership.lean) and [MembershipMachine](MembershipMachine.lean) | The decision verifier and its bound of 300(n + 1)⁴ operations in the stated word model. |
| [Refutation](Refutation.lean) | The two-source instance with unrestricted optimum 226. The prefix-or-suffix restriction on eligible middle vertices raises the optimum to 227, counting all degree ties. |

The manuscript's NP-completeness argument uses the classical NP-completeness of Independent Set and the usual polynomial simulation of bounded local operations on shared trees.

## Independent calculations

```sh
python checks/counterexample.py
python checks/independent_set_check.py
python checks/triples_test.py
```

The scripts check the two-source optimum, geometric instances and the arc-counting identities. To regenerate the finite certificate tables, run `python checks/generate.py` and rebuild. The generator writes [Data.lean](Data.lean), whose tables Lean checks independently.
