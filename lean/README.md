# Lean formalizations

Each directory is an independent Lake project pinned to Lean 4.24.0. Open the directory for the result you want to check and run `lake build`. Both projects use the Lean standard library.

| Project | Main result |
| --- | --- |
| [Three-partite Γ-oriented graphs](three-partite/) | A reduction from Independent Set to a positive, orientation-respecting arrangement bound on Γ-oriented graphs of height at most three. |
| [Audit of the 2012 bipartite reduction](audit-2012/) | The reduction from undirected MinLA to transitively oriented bipartite MinLA with the paper's threshold, positive arc lengths and two endpoint arcs per input edge. |

The [worked examples](../examples/) include executable checks for the paths and four-cycle. The [repository overview](../README.md) links to the manuscripts and diagrams.
