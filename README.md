# Minimum Linear Arrangement on Γ-oriented graphs

This is the first publication candidate from members of the **Improvis Olympic Center (IOC)** on the classical Minimum Linear Arrangement (MinLA) problem. [Read the research manuscript](papers/Three-partite-Gamma-MinLA.pdf)

For a directed graph, a feasible arrangement numbers the vertices so that every arc points forward. Its cost is the sum of the lengths of **all** arcs, including transitive arcs. A graph is Γ-oriented when its out-neighborhoods are nested by inclusion.

**The research manuscript proves that the decision problem is NP-complete on three-partite Γ-oriented graphs.** The reduction from Independent Set produces instances of height exactly three. On bipartite Γ-oriented graphs the problem has a polynomial-time algorithm. H. E. Sargsyan posed the question for the unrestricted Γ class in 2013. [Rafayelyan’s bipartite result](https://mpcs.sci.am/index.php/mpcs/article/view/356) · [Sargsyan’s 2013 paper, p. 96](https://csit.am/2013/proceedings/DMCA15.pdf#page=3) · [Sargsyan’s recursive proof](https://doi.org/10.46991/PYSUA.2014.48.1.048)

## Height-three scheduling and the direct reduction

[Anonymous preprint](papers/Gamma-Scheduling-Preprint.pdf) · [LaTeX source](papers/src/Gamma-Scheduling-Preprint.tex) · [Lean proof guide](lean/three-partite/README.md)

The construction produces Θ(n⁶(n+e)²) vertices for n input vertices and e edges. This gives Θ(n¹⁰) for dense graphs and Θ(n⁸) for graphs with O(n) edges. It proves strong NP-hardness of minimizing total completion time with equal weights and of minimizing weighted completion time with unit durations. Both results hold on height-three interval orders of dimension three and fractional dimension between 7/3 and 8/3.

### Where the exponent comes from

In the [previous construction](https://github.com/hsimprovis/gamma-minla/blob/19ccfab305e30c1e84afb42a2b91a4a34527031a/lean/three-partite/SmallData.lean), spacing L grew cubically to control the accumulated approximation error. Each site used 6L⁷ core copies, and the number of special vertices was the ordinary count times a boundary length of order nL. The resulting exponent was 1 + 21 + 4 = 26.

In the new construction, changing an intervening site's orientation changes the edge cost by the same amount for either label. A second local group cancels that change exactly, allowing constant spacing 32. The new cut proof bounds the number of missing interactions by counting copies in an interval of coordinates. This lets us use a constant number of special vertices per ordinary vertex.

| Quantity | Formula with s = n+1 and z = s+e | Role |
| --- | --- | --- |
| Normalized core unit M | 4096s²z² | Controls the cost of pairs involving an edge point and another auxiliary point |
| Scale T | 262144s³ | Controls the remaining triples with one ordinary middle vertex |
| Ordinary count m | T(6nM + P), where P ≤ M | Six core units per site plus auxiliary points |
| Output size N | 2a + 513m, where a = 64n + 132 | Includes both boundary layers and 512m special vertices |

[SmallSize.lean](lean/three-partite/SmallSize.lean) proves matching upper and lower bounds for this construction. Further reductions in size may be possible. Both output matrices together have 2N² entries, or Θ(n²⁰) on dense inputs. The degree of the polynomial running-time bound on the binary tree machine is unspecified.

### Reproducing the reduction

Start with [the joint Lean theorem](lean/three-partite/VerifiedReduction.lean), `Gamma.Reduction.Binary.verified_reduction`. It connects the decoded output to all three decision problems, including schedules with real start times. It also gives linear-size fractional realizers for both orders and a polynomial bound on the exact first halting time of a fixed binary tree machine, including bit-serial input and output. The earlier manuscript and its original formalization remain available for comparison.

## Reading and reproducing the results

The [graph-family map](papers/MinLA-graph-family-map.pdf) and [27-second animation](media/Gamma-MinLA-family-map.mp4) show where the complexity changes. The [illustrated examples](papers/MinLA-2012-annotated-excerpts.pdf) and [reduction walkthrough](media/Gamma-reduction-walkthrough.mp4) show how the middle vertices encode a path or cycle.

| Directory | Contents |
| --- | --- |
| [papers](papers/) | Research manuscript, proof notes, corrected 2012 audit and a literature map with links to the authors’ results. |
| [lean/three-partite](lean/three-partite/) | The direct construction, both scheduling results, binary running time and structural certificates. The graph equivalence is `Gamma.Reduction.Small.correct`. |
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

For the three-edge path on vertices 0, 1, 2 and 3, the small orientation **0 → 1 ← 2 → 3** has nested out-neighborhoods ∅ ⊂ {1} ⊂ {1, 3}. The actual complexity reduction encodes an Independent Set instance using sources, middle vertices and sinks. At target size two it gives **24 middle-vertex types** for that path and **25** for the four-cycle. The examples store the repeated vertices by type so the exact instances can be inspected on an ordinary computer. The set {0, 2} is a witness for both inputs. [Exact instances](examples/Gamma-path-cycle-instances.json)

## What Lean verifies

The three-partite project checks the decision equivalence, the target graph properties, the verifier and polynomial bounds in its stated cost model. The NP-completeness conclusion uses the classical NP-completeness of Independent Set. An independent GPT agent examined both directions of the reduction and recorded its checks and one wording ambiguity in an earlier draft. [Read the GPT review](papers/Independent-GPT-review.txt)

The 2012 paper addresses the larger family of transitively oriented bipartite graphs. Its printed condition (2) reverses the sign of the arc length. The independent audit uses the positive length and one arc from each edge predecessor to each endpoint. It proves both directions with the published threshold and gives concrete counterexamples to two printed shift counts. [Sargsyan and Markosyan (2012)](https://doi.org/10.46991/PYSUA.2012.46.2.050)

## About the Improvis Olympic Center

The Improvis Olympic Center opened in 2020 in Gyumri, Armenia. It offers free advanced courses in mathematics, programming and physics. Former Olympiad medalists are among the instructors who prepare students for national and international competitions. [IOC website](https://ioc.am/) · [Student and coach achievements](https://ioc.am/achievements)
