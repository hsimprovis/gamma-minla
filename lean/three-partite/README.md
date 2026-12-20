# Scheduling and minimum linear arrangement on height-three interval orders

Start with [VerifiedReduction.lean](VerifiedReduction.lean). The theorem `Gamma.Reduction.Binary.verified_reduction` combines the decoded binary output, cost bound, three decision equivalences and structural certificates. The input graph uses the strict upper triangle of a Boolean matrix on n vertices. The target k is a natural number, with 0 < n and k ≤ n.

The direct construction is in [SmallData.lean](SmallData.lean). The following theorems belong to Gamma.Reduction.Small.

| Result | What Lean checks |
|---|---|
| correct | Independent Set is equivalent to a feasible arrangement under the exact computed length bound. Every comparable pair is an arc. |
| midpoint_formula and core_mass | The threshold uses the midpoint with no additional correction. The physical core unit has multiplicity L⁷. |
| reduction_family and polynomial_bound | Nested out-neighborhoods, height at most three and at most cSize (n+3)²⁶ vertices. |
| both | The same Independent Set decision is equivalent to each of two scheduling decisions with a common bound. Unit durations use the original order and unit weights use its dual. |
| both_timed | Both equivalences with nonnegative integer starts and arbitrary idle time. Both orders have height and dimension three, fractional dimension in [7/3, 8/3], an interval representation and all minima below all maxima. Job parameters are positive and at most 2N−1. The decision bound is at most 2N³. |
| both_real | Both equivalences and the same bounds with arbitrary nonnegative real starts, including initial and intermediate idle time. |

## How the shorter proof fits together

- [SmallModel](SmallModel.lean), [SmallParts](SmallParts.lean), [SmallEdge](SmallEdge.lean), [SmallEstimate](SmallEstimate.lean) and [SmallScore](SmallScore.lean) formalize the planar configurations, auxiliary error and cancellation. They specialize the geometric arguments to the new scales. [SmallDecision](SmallDecision.lean) preserves the full forward margin.
- The normalized point unit is L⁵. The executable graph multiplies every point count by T = L² once. Each energy is then measured in T² units. The proof uses the zero-slack case of Copies.amplification for this exact change of units.
- [Margins](Margins.lean) and [SmallSize](SmallSize.lean) prove the numerical inequalities, including the bound on the sum of both errors. [Cut](Cut.lean), [LayoutCut](LayoutCut.lean) and [SmallLayout](SmallLayout.lean) connect a cut through a special middle vertex to arbitrary feasible permutations. [SmallProfile](SmallProfile.lean) gives the structural restrictions on both precedence orders.
- [RealTime](RealTime.lean) defines real numbers by Dedekind cuts over the rationals. [RealSchedules](RealSchedules.lean) proves that packing a feasible permutation decreases or preserves each real completion time and the weighted objective.
- [LinearCoins](LinearCoins.lean) proves the pairwise distribution by recursion on the seed length. [LinearUpper](LinearUpper.lean) labels all N jobs, although only the middle jobs use coins. Each order has a fractional realizer with at most 16(N+1) extensions counting repetitions. The certificate is separate from the reduction output.

## Binary running time

[DirectRuntime](DirectRuntime.lean) counts the construction and full matrix emission. [DirectWords](DirectWords.lean) bounds observed values. [ScheduleOutput](ScheduleOutput.lean) transposes the emitted rows and computes the shared load vector and capped schedule bound. [BinaryProgram](BinaryProgram.lean) combines these passes. The input format has two unsigned binary headers of the bit length of n and a flat row-major array of n² bits. The packet contains N, both matrices, one load vector and both thresholds. Unit entries are implicit. [BinaryBound](BinaryBound.lean) proves exact recovery for valid inputs.

The time bound is for a bit-cost RAM. Its word width depends only on n and is logarithmic by `logarithmic_width`. [BinaryCost](BinaryCost.lean) charges 3(w+1)² bit units for each counted word operation and each input or streamed output bit. Addresses use consecutive allocation with at most one fresh cell per store. [BinaryCodec](BinaryCodec.lean) proves the codec, ripple-carry addition and schoolbook multiplication correct and bounds the bit-column counts. [BitPolynomial](BitPolynomial.lean) supplies the polynomial closure rules. The theorem chooses polynomial constants before quantifying over inputs.

The loop charges and the list of monitored intermediate values are explicit parts of the model. The proof does not derive them from compiled machine instructions. Independent Set hardness is invoked separately. The running-time bound covers the decision instances and excludes printing optional realizers.

## Build and audit

Use Lean and Lake 4.24.0 and Python 3.10 or later. No additional Lean packages or Python dependencies are needed.

~~~sh
lake build
python checks/audit.py
lake env lean checks/dependencies.lean
python checks/direct.py
python checks/seven.py
python checks/check_pairs.py
~~~

The audit checks the dependencies on axioms of public named theorems, allowing only propext, Classical.choice and Quot.sound. The Lean dependency test traces the joint theorem through the cut, margins, real-time compression, linear realizer and binary cost proofs. It rejects dependence on the older decision and runtime proofs. The direct test compares the compiled reduction with separate formulas for every labeled graph on one to four vertices and every valid target. The remaining tests check the seven-job obstruction and the special-vertex inequality.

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

The manuscript's NP-completeness argument uses the classical NP-completeness of Independent Set and polynomial simulation of the stated word operations.

## Independent calculations

```sh
python checks/counterexample.py
python checks/independent_set_check.py
python checks/triples_test.py
```

The scripts check the two-source optimum, geometric instances and the arc-counting identities. To regenerate the finite certificate tables, run `python checks/generate.py` and rebuild. The generator writes [Data.lean](Data.lean), whose tables Lean checks independently.
