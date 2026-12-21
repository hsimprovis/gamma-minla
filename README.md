# Minimum Linear Arrangement on Γ-oriented graphs

**[Minimum Linear Arrangement on Three-Partite Γ-Oriented Graphs and Single-Machine Scheduling](papers/Gamma-Scheduling-Preprint.pdf)**

Hovhannes Sargsyan, Improvis Olympic Center (IOC), Gyumri, Armenia

Lean 4 proofs and checks for both preprints · [Zenodo DOI 10.5281/zenodo.25472489](https://doi.org/10.5281/zenodo.25472489) · [Source at 4e4f5e9](https://github.com/hsimprovis/gamma-minla/tree/4e4f5e97b58d742e71326aa7b3e1877e7bc1afbf/lean)

For a directed graph, a feasible arrangement numbers the vertices so that every arc points forward. Its cost is the sum of the lengths of **all** arcs, including transitive arcs. A graph is Γ-oriented when its out-neighborhoods are nested by inclusion.

For Hovhannes Sargsyan’s PhD research, **Prof. Stepan Markosyan** posed the problem of determining the computational complexity of Minimum Linear Arrangement on Γ-oriented graphs. Sargsyan’s [2013 paper (p. 96)](https://csit.am/2013/proceedings/DMCA15.pdf#page=3) asks whether the decision problem is NP-complete on this class.

These graphs are exactly the full strict relations of interval orders. For example, the permutation 2143 has just two inversions, giving two disjoint edges. In every orientation the two tails have distinct singleton out-neighborhoods, so this permutation graph admits no Γ-orientation. [Lean proof of both statements](lean/three-partite/IntervalClass.lean)

[Worked example with one edge](examples/quintic.md) · [Responses to the Opus review](papers/Review-responses.md) · [Prior results and search scope](papers/literature-check.md)

## Three questions about arrangement and scheduling

| Original question | Answer in the 2026 preprints |
| --- | --- |
| [2013 · H. E. Sargsyan, p. 96](https://csit.am/2013/proceedings/DMCA15.pdf#page=3) · Is the MinLA decision problem NP-complete on Γ-oriented graphs in general? | [Theorem 1](papers/Gamma-Scheduling-Preprint.pdf#page=2) proves strong NP-completeness on three-partite Γ-oriented graphs of height exactly three. |
| [2018 · D. Prot and O. Bellenguez-Morineau, §4.3](https://arxiv.org/pdf/1510.04833#page=13) · How hard is minimizing total weighted completion time when the fractional dimension of the precedence order lies strictly between two and three? | **Strongly NP-hard** even with unit processing times on [height-three interval orders with 7/3 ≤ fdim(P) ≤ 8/3](papers/src/Gamma-Scheduling-Preprint.tex#L570-L576). |
| [2018 · Prot and Bellenguez-Morineau, §4.3](https://arxiv.org/pdf/1510.04833#page=13) · Can we minimize total completion time in polynomial time on interval orders with equal weights? | **Strongly NP-hard** even at height three when processing times may vary. [Theorem 2](papers/Gamma-Scheduling-Preprint.pdf#page=8) |

[A second construction](papers/Threshold.tex#L55-L64) proves strong NP-hardness for **both single-machine problems** on interval orders with 2 < fdim(P) < c for every fixed c > 2. Here the height grows with the input.

## A timeline of MinLA and scheduling

The highlighted year follows each result. When a question appears, it stays below the timeline until the end. A check mark shows when a preprint in this repository answers it.

![Timeline from general MinLA through the 2013 Γ question and the 2018 scheduling questions to the height-three and fractional-dimension results](media/MinLA-history.gif)

**[Download the timeline video (MP4)](https://github.com/hsimprovis/gamma-minla/raw/refs/heads/main/media/MinLA-history-1974-2026.mp4?download=1)** · 4 min 51 s · 10.9 MB · 50 chapters

[Browse graph families and sources](media/MinLA-history.md) · [The 2013 question](media/MinLA-history.md#the-2013-question-on-γ-oriented-graphs) · [The 2018 questions](media/MinLA-history.md#the-2018-scheduling-questions) · [Step through the diagrams](media/interactive/minla-history.html) (download the HTML file and open it offline).

Each outline encloses a family. A smaller outline inside it marks a subclass. In the 2013 diagram, two disjoint arcs give a transitive bipartite graph outside Γ, while a transitive triangle belongs to Γ and needs three parts. The overlap consists of **bipartite Γ graphs**, where MinLA is polynomial by [Rafayelyan’s algorithm](https://mpcs.sci.am/index.php/mpcs/article/view/356) and [Sargsyan’s recursive proof](https://doi.org/10.46991/PYSUA.2014.48.1.048).

## Scheduling arbitrarily close to fractional dimension two

**[Read the seven-page paper](papers/Threshold.pdf)** · [LaTeX source](papers/Threshold.tex) · [Lean theorem](lean/three-partite/CapVerified.lean)

For every fixed real c > 2, both scheduling problems are strongly NP-hard on interval orders P with **2 < fdim(P) < c** and ordinary dimension three. One minimizes total completion time with equal weights. The other minimizes weighted completion time with unit processing times. Both use the same precedence order. The height grows with the input.

The proof starts from Independent Set with a supplied two-page layout. A chain of guard jobs creates windows. Crossing windows encode penalties, while long paths between successive contacts make it possible to balance the orders of incomparable jobs in almost every pair of extensions.

`Cap.verified` checks the transformation from this source, the two decision equivalences with real start times, the dimension certificates and polynomial bounds on arithmetic program steps and integer magnitudes. The paper gives the published hardness basis for the source and the binary implementation argument. [Details of the formal model](lean/three-partite/README.md#scheduling-near-fractional-dimension-two)

## Height-three scheduling and the direct reduction

[Theorem 1 on MinLA](papers/Gamma-Scheduling-Preprint.pdf#page=2) · [Theorem 2 on scheduling](papers/Gamma-Scheduling-Preprint.pdf#page=8) · [LaTeX source](papers/src/Gamma-Scheduling-Preprint.tex) · [Lean proof guide](lean/three-partite/README.md)

For a source graph with r vertices and e edges, the reduction produces **Θ((r+e)⁵) vertices or jobs**. This is Θ(r⁵) on graphs with O(r) edges, including the NP-hard family of maximum degree three. For e = Θ(r²) the output has Θ(r¹⁰) vertices.

On height-three interval orders, both minimizing total completion time with equal weights and minimizing weighted completion time with unit durations are strongly NP-hard. The orders have dimension three and fractional dimension between 7/3 and 8/3.

### How the shorter proof works

The decision threshold lies halfway between two consecutive independent-set scores. A labeling that reaches this threshold yields an independent set. From that set we can choose a labeling with enough room to pay for placing the jobs in their prescribed gaps. This gives an exact decision equivalence even though the two costs can differ.

In [SmallComplete.lean](lean/three-partite/SmallComplete.lean), `transfer_bounds` proves the two cost implications and `midpoint_test` combines them with the score gap. The [longer proof](https://github.com/hsimprovis/gamma-minla/blob/904089a3f6879191f400d6b5eb1925c1c0bedcc3/papers/Gamma-Scheduling-Preprint.pdf) describes the earlier version with 512m special vertices.

### Where the exponent comes from

[SpacedSource.lean](lean/three-partite/SpacedSource.lean) replaces every edge by a three-edge path and adds isolated vertices. The prepared graph has n = 5(r+e) vertices and at most n edges. Every edge spans at least ⌊n/16⌋+1 positions in the numbering. This lets us increase the reward for selecting a vertex while keeping the penalty for selecting both ends of an edge large enough.

The [previous construction](https://github.com/hsimprovis/gamma-minla/tree/0860b087d933c51c26c4520231210a01d17f82bf) used a cubic scale to cover the entire cost of triples containing one ordinary middle vertex. In every sufficiently cheap arrangement we can now identify jobs that fix the relevant boundary prefixes at each site. Subtracting the resulting common lower bound leaves a smaller error. A linear scale suffices.

| Quantity | Formula with s = n+1 |
| --- | --- |
| Core unit M | 2²⁴s³ |
| Replication factor T | 2²⁶s |
| Ordinary vertices m | T(6nM + P), where P ≤ M counts auxiliary points before replication |
| Output size N | 2a + 17m, where a = 64n + 132 |

The construction uses **16 special middles per ordinary middle**. At most 2TM ordinary vertices share a coordinate. The [cut proof](lean/three-partite/Cut.lean) caps each vertex’s excess at a/2. Together these bounds reduce the earlier factor of 512 to 16. [Why a single special fails](papers/Review-responses.md#4-is-a-single-special-vertex-enough-is-the-factor-512-necessary)

The n sites, cubic core unit and linear replication factor give degree 1 + 3 + 1 = 5. [Quintic.lean](lean/three-partite/Quintic.lean) proves matching upper and lower bounds for this construction. The two output matrices together contain 2N² entries. The binary tree machine has a verified polynomial running time with unspecified degree.

## Reviewer’s guide to the proofs

| What to check | Manuscript and Lean source |
| --- | --- |
| Height-three reduction | [§6, Formal verification and scope](papers/src/Gamma-Scheduling-Preprint.tex#L676) explains how [`Gamma.Reduction.Binary.verified_reduction`](lean/three-partite/VerifiedReduction.lean#L13) connects one binary output to MinLA and both scheduling decisions with real start times. Lean also proves that both orders have linear-size fractional realizers. |
| The shorter proof | Compare [§3](papers/src/Gamma-Scheduling-Preprint.tex#L336) with [`transfer_bounds`](lean/three-partite/SmallComplete.lean#L39), [`midpoint_test`](lean/three-partite/SmallComplete.lean#L80) and [`correct`](lean/three-partite/SmallComplete.lean#L92) on the prepared graph. |
| Binary running time | [`Program.full.code`](lean/three-partite/MachineTime.lean#L19-L29) includes subdivision, which `Program.reduction` omits. [`halt_iff`](lean/three-partite/MachineTime.lean#L41) identifies the first halt and output. [`polynomial_time`](lean/three-partite/MachineTime.lean#L81) bounds transitions on valid inputs, including bitwise input and output. |
| Every fixed c > 2 | [`Cap.verified`](lean/three-partite/CapVerified.lean#L33) checks both scheduling decisions, dimension certificates and polynomial bounds on arithmetic steps and integer magnitudes. [§6 of the second paper](papers/Threshold.tex#L375) gives the binary implementation argument. |
| Worked four-cycle | In the [earlier construction](examples/README.md#inspect-the-lean-examples), [`decisionTwo` and `decisionThree`](examples/lean/CycleExample.lean#L41-L45) check that the answer changes from yes to no when the target increases from two to three. [Inspect the compressed graph](examples/Four-cycle-reduced-graph.json). |

After `lake build` in `lean/three-partite`, run `python checks/audit.py` there. The [axiom audit](lean/three-partite/checks/audit.py) checks public named theorems against an allowlist of `propext`, `Classical.choice` and `Quot.sound`. The papers rely on published hardness results for the source problems. The [binary time proof](lean/three-partite/README.md#binary-running-time) counts shared-tree machine transitions. Tape-machine simulation and native Lean execution times lie outside its scope.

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

## Worked examples

The [current one-edge example](examples/quintic.md) computes both decision thresholds and the exact cost of a feasible arrangement from compressed groups. Its [checker](lean/three-partite/checks/quintic_example.py) enumerates all 32,768 subsets of the prepared graph.

For the three-edge path on vertices 0, 1, 2 and 3, the small orientation **0 → 1 ← 2 → 3** has nested out-neighborhoods ∅ ⊂ {1} ⊂ {1, 3}. The earlier reduction in the linked examples encodes an Independent Set instance using sources, middle vertices and sinks. At target size two it gives **24 middle-vertex types** for that path and **25** for the four-cycle. The examples store the repeated vertices by type so the exact instances can be inspected on an ordinary computer. The set {0, 2} is a witness for both inputs. [Exact instances](examples/Gamma-path-cycle-instances.json)

## What Lean verifies

The three-partite project checks the decision equivalence, the target graph properties, the verifier and polynomial bounds in its stated cost model. The NP-completeness conclusion uses the classical NP-completeness of Independent Set. The [archived GPT review](papers/Independent-GPT-review.txt) discusses the superseded O(n⁵⁷) construction only.

The 2012 paper addresses the larger family of transitively oriented bipartite graphs. Its printed condition (2) reverses the sign of the arc length. The independent audit uses the positive length and one arc from each edge predecessor to each endpoint. It proves both directions with the published threshold and gives concrete counterexamples to two printed shift counts. [Sargsyan and Markosyan (2012)](https://doi.org/10.46991/PYSUA.2012.46.2.050)

## Contributors

Hovhannes Sargsyan thanks the [project contributors](CONTRIBUTORS.md) for their work on this research.

## About the Improvis Olympic Center

The Improvis Olympic Center opened in 2020 in Gyumri, Armenia. It offers free advanced courses in mathematics, programming and physics. Former Olympiad medalists are among the instructors who prepare students for national and international competitions.

IOC also conducts extensive research and development in artificial intelligence (AI), medical technology (MedTech), robotics, unmanned aircraft systems (UAS), unmanned aerial vehicles (UAVs), and related fields.

[IOC website](https://ioc.am/) · [Student and coach achievements](https://ioc.am/achievements)
