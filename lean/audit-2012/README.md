# A Lean audit of the 2012 MinLA reduction

H. E. Sargsyan and S. Ye. Markosyan, *Minimum linear arrangement of the transitive oriented, bipartite graphs*, Proceedings of the Yerevan State University, 46(2), 50–54. [Journal article](https://doi.org/10.46991/PYSUA.2012.46.2.050)

## Build

From this directory, run the following command with Lean 4.24.0 and its bundled Lake tool installed.

```sh
lake build
```

The project depends only on Lean's standard library. The build compiles all modules and prints the axioms used by the public theorems. The decision equivalence uses the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Results

| Theorem | Statement |
| --- | --- |
| `Audit2012.corrected_reduction` in `Main.lean` | For every finite simple undirected graph and every integer input bound, the source decision is equivalent to the positive-length target decision with the published threshold. Each shared predecessor has one arc to each endpoint, as described at the bottom of p. 51. |
| `Audit2012.explicit_reduction` in `Audit.lean` | The same equivalence stated directly for a generic directed-graph layout predicate on the actual vertex count and arc list. |
| `Audit2012.printed_sign_failure` in `Audit.lean` | Keeping both endpoint arcs and switching to the sign in condition (2) maps a no-instance to a yes-instance. `Literal.lean` checks the path minimum, the output permutation and its exact signed cost. |
| `Audit2012.Pitfalls.First.first_shift_facts`, `Audit2012.Pitfalls.Second.second_shift_facts` | Exact counterexamples to the specific counts printed on pp. 52 and 53. Both moves in these examples still lower the positive objective. |
| `Audit2012.Gadget.bipartite`, `transitive`, `published_counts`, `valid_iff`, `cost_eq` in `Structure.lean` | The explicit graph belongs to the claimed class. Its size, arc list, precedence constraints and positive cost agree with the reduction. |
| `Audit2012.Certificate.certificate_correct` | On any finite directed arc list, some certificate passes the Boolean checker exactly when a feasible permutation meets the given integer bound. |

The [repository overview](../../README.md) links to the illustrated proof audit and the three-partite reduction.

## Reading the formalization

1. `Shared.lean`, `Orders.lean` and `Transport.lean` define the actual vertices, arrangements, costs, endpoints and relabeling. Positions start at zero. Translating every position by one gives the paper's numbering with the same lengths.
2. `ForwardBlocks.lean` and `Forward.lean` construct a full target permutation from any source order. The private arcs have an exact cost. Each edge source contributes at most the scaled rank difference plus twice the number of input edges.
3. `ReverseCount.lean`, `ReversePack.lean` and `Reverse.lean` count interior vertices of actual arcs from an arbitrary layout. Sorting the terminals gives the recovered order. This proves the lower bound directly.
4. `Density.lean` proves the integer margin and the baseline identity. `Decision.lean` transports the two bounds to arbitrary input labels and integer thresholds. `Main.lean` instantiates the reverse bound and proves the decision equivalence.

Under the usual explicit graph encoding the gadget can be listed in polynomial time. The certificate checker makes passes over the vertex table and arcs using polynomial-bit arithmetic. The cost model and the classical hardness of undirected MinLA are external to the Lean project. [Garey, Johnson and Stockmeyer (1976)](https://doi.org/10.1016/0304-3975(76)90059-1)
