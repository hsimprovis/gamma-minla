# Minimum Linear Arrangement on Γ-oriented graphs

**[Minimum Linear Arrangement on Three-Partite Γ-Oriented Graphs and Single-Machine Scheduling](papers/Gamma-Scheduling-Preprint.pdf)**

Dr. Hovhannes Sargsyan, Improvis Olympic Center (IOC), Gyumri, Armenia

For a directed graph, a feasible arrangement numbers the vertices so that every arc points forward. Its cost is the sum of the lengths of **all** arcs, including transitive arcs. A graph is Γ-oriented when its out-neighborhoods are nested by inclusion.

**The research manuscript proves that the decision problem is NP-complete on three-partite Γ-oriented graphs.** The reduction from Independent Set produces instances of height exactly three. On bipartite Γ-oriented graphs the problem has a polynomial-time algorithm. H. E. Sargsyan posed the question for the unrestricted Γ class in 2013. [Rafayelyan’s bipartite result](https://mpcs.sci.am/index.php/mpcs/article/view/356) · [Sargsyan’s 2013 paper, p. 96](https://csit.am/2013/proceedings/DMCA15.pdf#page=3) · [Sargsyan’s recursive proof](https://doi.org/10.46991/PYSUA.2014.48.1.048)

## Scheduling arbitrarily close to fractional dimension two

**[Read the seven-page paper](papers/Threshold.pdf)** · [LaTeX source](papers/Threshold.tex) · [Lean theorem](lean/three-partite/CapVerified.lean)

For every fixed real c > 2, both scheduling problems are strongly NP-hard on interval orders P with **2 < fdim(P) < c** and ordinary dimension three. One minimizes total completion time with equal weights. The other minimizes weighted completion time with unit processing times. Both use the same precedence order. The height grows with the input.

The proof starts from Independent Set with a supplied two-page layout. A chain of guard jobs creates windows. Crossing windows encode penalties, while long paths between successive contacts make it possible to balance the orders of incomparable jobs in almost every pair of extensions.

`Cap.verified` checks the transformation from this source, the two decision equivalences with real start times, the dimension certificates and polynomial bounds on arithmetic program steps and integer magnitudes. The paper gives the published hardness basis for the source and the binary implementation argument. [Details of the formal model](lean/three-partite/README.md#scheduling-near-fractional-dimension-two)

## Height-three scheduling and the direct reduction

[Theorem 1 on MinLA](papers/Gamma-Scheduling-Preprint.pdf#page=2) · [Theorem 2 on scheduling](papers/Gamma-Scheduling-Preprint.pdf#page=7) · [LaTeX source](papers/src/Gamma-Scheduling-Preprint.tex) · [Lean proof guide](lean/three-partite/README.md)

For a source graph with r vertices and e edges, the reduction produces **Θ((r+e)⁵) vertices or jobs**. This is Θ(r⁵) on graphs with O(r) edges, including the NP-hard family of maximum degree three. For e = Θ(r²) the output has Θ(r¹⁰) vertices.

On height-three interval orders, both minimizing total completion time with equal weights and minimizing weighted completion time with unit durations are strongly NP-hard. The orders have dimension three and fractional dimension between 7/3 and 8/3.

### How the shorter proof works

The decision threshold lies halfway between two consecutive independent-set scores. A labeling that reaches this threshold yields an independent set. From that set we can choose a labeling with enough room to pay for placing the jobs in their prescribed gaps. This gives an exact decision equivalence even though the two costs can differ.

In [SmallComplete.lean](lean/three-partite/SmallComplete.lean), `transfer_bounds` proves the two cost implications and `midpoint_test` combines them with the score gap. The [longer proof](https://github.com/hsimprovis/gamma-minla/blob/904089a3f6879191f400d6b5eb1925c1c0bedcc3/papers/Gamma-Scheduling-Preprint.pdf) gives more detail on the same construction.

### Where the exponent comes from

[SpacedSource.lean](lean/three-partite/SpacedSource.lean) replaces every edge by a three-edge path and adds isolated vertices. The prepared graph has n = 5(r+e) vertices and at most n edges. Every edge spans at least ⌊n/16⌋+1 positions in the numbering. This lets us increase the reward for selecting a vertex while keeping the penalty for selecting both ends of an edge large enough.

The [previous construction](https://github.com/hsimprovis/gamma-minla/tree/0860b087d933c51c26c4520231210a01d17f82bf) used a cubic scale to cover the entire cost of triples containing one ordinary middle vertex. In every sufficiently cheap arrangement we can now identify jobs that fix the relevant boundary prefixes at each site. Subtracting the resulting common lower bound leaves a smaller error. A linear scale suffices.

| Quantity | Formula with s = n+1 |
| --- | --- |
| Core unit M | 2²⁴s³ |
| Replication factor T | 2²⁶s |
| Ordinary vertices m | T(6nM + P), where P ≤ M counts auxiliary points before replication |
| Output size N | 2a + 513m, where a = 64n + 132 |

The n sites, cubic core unit and linear replication factor give degree 1 + 3 + 1 = 5. [Quintic.lean](lean/three-partite/Quintic.lean) proves matching upper and lower bounds for this construction. The two output matrices together contain 2N² entries. The binary tree machine has a verified polynomial running time with unspecified degree.

### Reproducing the reduction

Start with [the joint Lean theorem](lean/three-partite/VerifiedReduction.lean), `Gamma.Reduction.Binary.verified_reduction`. The verified entry point in [MachineTime.lean](lean/three-partite/MachineTime.lean) is `Program.full.code`. It includes subdivision, which the separate `Program.reduction` omits. The theorem connects the decoded output to all three decision problems, including schedules with real start times. It also gives linear-size fractional realizers for both orders and a polynomial bound on the exact first halting time of a fixed binary tree machine, including bit-serial input and output. The earlier manuscript and its original formalization remain available for comparison.

## Reading and reproducing the results

The [graph-family map](papers/MinLA-graph-family-map.pdf) and [27-second animation](media/Gamma-MinLA-family-map.mp4) show where the complexity changes. The [illustrated examples](papers/MinLA-2012-annotated-excerpts.pdf) and [reduction walkthrough](media/Gamma-reduction-walkthrough.mp4) show how the middle vertices encode a path or cycle.

| Directory | Contents |
| --- | --- |
| [papers](papers/) | Research manuscript, proof notes, corrected 2012 audit and a literature map with links to the authors’ results. |
| [lean/three-partite](lean/three-partite/) | The direct construction, both scheduling results, binary running time and structural certificates. `Gamma.Reduction.Spaced.correct` handles the subdivision and `Gamma.Reduction.Small.correct` handles the prepared graph. |
| [lean/audit-2012](lean/audit-2012/) | Formal audit of the earlier bipartite reduction. Start with `Audit.lean` for the explicit arc-list equivalence and the counterexample to the printed sign. |
| [examples](examples/) | Exact compressed reductions for the three-vertex chain, three-edge path and four-cycle, with multiplicities, thresholds and witnesses. |
| [media](media/) | Graph drawings, animated walkthroughs and interactive illustrations. |

Both Lean projects use **Lean 4.24.0** and the standard library. From a clone of this repository, with Lean and Lake installed, run each command from the repository root.

```sh
(cd lean/three-partite && lake build)
(cd lean/audit-2012 && lake build)
```

On Windows, enter each of the two project directories in turn and run `lake build`. Each project has its own `lean-toolchain` file.

## Worked example

For the three-edge path on vertices 0, 1, 2 and 3, the small orientation **0 → 1 ← 2 → 3** has nested out-neighborhoods ∅ ⊂ {1} ⊂ {1, 3}. The earlier reduction in the linked examples encodes an Independent Set instance using sources, middle vertices and sinks. At target size two it gives **24 middle-vertex types** for that path and **25** for the four-cycle. The examples store the repeated vertices by type so the exact instances can be inspected on an ordinary computer. The set {0, 2} is a witness for both inputs. [Exact instances](examples/Gamma-path-cycle-instances.json)

## What Lean verifies

The three-partite project checks the decision equivalence, the target graph properties, the verifier and polynomial bounds in its stated cost model. The NP-completeness conclusion uses the classical NP-completeness of Independent Set. An independent GPT agent examined both directions of the reduction and recorded its checks and one wording ambiguity in an earlier draft. [Read the GPT review](papers/Independent-GPT-review.txt)

The 2012 paper addresses the larger family of transitively oriented bipartite graphs. Its printed condition (2) reverses the sign of the arc length. The independent audit uses the positive length and one arc from each edge predecessor to each endpoint. It proves both directions with the published threshold and gives concrete counterexamples to two printed shift counts. [Sargsyan and Markosyan (2012)](https://doi.org/10.46991/PYSUA.2012.46.2.050)

## About the Improvis Olympic Center

The Improvis Olympic Center opened in 2020 in Gyumri, Armenia. It offers free advanced courses in mathematics, programming and physics. Former Olympiad medalists are among the instructors who prepare students for national and international competitions. [IOC website](https://ioc.am/) · [Student and coach achievements](https://ioc.am/achievements)
