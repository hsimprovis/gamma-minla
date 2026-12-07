# MinLA on three-partite Γ-oriented graphs

An arrangement assigns positions to vertices and puts every tail before its head. Its cost sums the differences in position over all arcs. For a graph on n > 0 vertices and k ≤ n, `Gamma.Reduction.correct` proves that an independent set of size at least k exists exactly when some feasible arrangement of the constructed graph meets its computed bound. [Reduction definition](Reduction.lean) · [Equivalence proof](Complete.lean)

## Build and audit

Use Lean 4.24.0 and its bundled Lake. From this directory run

```sh
lake build
python checks/audit.py
```

The Python audit queries Lean for the axioms of every public named theorem and checks their union against `propext`, `Classical.choice` and `Quot.sound`. The build also checks the anonymous examples and finite certificates. The Python programs use Python 3.10 or newer and its standard library.

## Proof guide

| Source | What it checks |
| --- | --- |
| [Gamma](Gamma.lean) and [Reduction](Reduction.lean) | The graph class, feasibility, arc cost, height bound, and executable construction of the target graph and threshold. |
| [PointDecision](PointDecision.lean) and [Copies](Copies.lean) | Encoding Independent Set in weighted points, including the threshold gap, uniform labels and amplification. |
| [LayoutPhysical](LayoutPhysical.lean), [LayoutSetup](LayoutSetup.lean) and [PointPacking](PointPacking.lean) | How point labels give vertex arrangements and how arrangements yield the bounds on point energy. |
| [RuntimeReduction](RuntimeReduction.lean), [RuntimeBound](RuntimeBound.lean) and [RuntimeWords](RuntimeWords.lean) | Agreement of the full adjacency-matrix emitter with the reduction, a degree-114 polynomial bound on charged word operations, and bounds on the sizes of the numbers used. |
| [Membership](Membership.lean) and [MembershipMachine](MembershipMachine.lean) | The decision verifier and its bound of 300(n + 1)⁴ operations in the stated word model. |
| [Refutation](Refutation.lean) | The two-source instance with unrestricted optimum 226. The prefix-or-suffix restriction on eligible middle vertices raises the optimum to 227, counting all degree ties. |

The manuscript's NP-completeness argument uses the classical NP-completeness of Independent Set and polynomial simulation of the stated word operations. The [repository overview](../../README.md) links the argument and the earlier bipartite results.

## Independent calculations

```sh
python checks/counterexample.py
python checks/independent_set_check.py
python checks/triples_test.py
```

The scripts check the two-source optimum, geometric instances and the arc-counting identities. To regenerate the finite certificate tables, run `python checks/generate.py` and rebuild. The generator writes [Data.lean](Data.lean), whose tables Lean checks independently. The [example data and generators](../../examples/) cover the path and cycle reductions.
