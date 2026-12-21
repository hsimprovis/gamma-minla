# Papers on minimum linear arrangement

The directed problem asks for a topological numbering that minimizes the sum of the positive arc lengths. In the undirected problem, every vertex order is admissible and each edge contributes the absolute distance between its endpoints.

| Document | Contents |
| --- | --- |
| [MinLA and single-machine scheduling](Gamma-Scheduling-Preprint.pdf) | Theorem 1 proves NP-completeness for three-partite Γ-oriented graphs. Theorem 2 applies the same construction to two scheduling problems on height-three interval orders. [LaTeX source](src/Gamma-Scheduling-Preprint.tex) |
| [Earlier graph manuscript](Three-partite-Gamma-MinLA.pdf) | Reduction from Independent Set, the NP-completeness theorem at height three, and drawings of the chain and square. [Typst source](src/Three-partite-Gamma-MinLA.typ) |
| [Height-three technical supplement](Height-three-proof.pdf) | Calculations for the reduction, error bounds, and the separate example with exactly two sources. [Typst source](src/Height-three-proof.typ) |
| [Audit of the 2012 bipartite transitive reduction](MinLA-2012-proof-audit.pdf) | A sign counterexample, shift counterexamples, and a replacement argument preserving the construction and threshold of H. E. Sargsyan and S. Ye. Markosyan. [Typst source](src/MinLA-2012-proof-audit.typ) · [Journal article](https://doi.org/10.46991/PYSUA.2012.46.2.050) |
| [Annotated excerpts and worked graph examples](MinLA-2012-annotated-excerpts.pdf) | The first three sheets place selected lines of the 2012 proof beside the corrections. The last three draw small Γ graphs and the actual grouped reductions of a three-vertex path, a three-edge path and a four-cycle. [Typst source](src/MinLA-2012-annotated-excerpts.typ) · [Complete example data](../examples/Gamma-path-cycle-instances.json) |
| [Graph-family map and linked bibliography](MinLA-graph-family-map.pdf) | Polynomial-time and NP-complete families for the directed and undirected problems. The entry for three-partite Γ-oriented graphs is a research manuscript. [Typst source](src/MinLA-graph-family-map.typ) · [Reference links](references.md) |

The formal developments are in [lean/three-partite](../lean/three-partite/) and [lean/audit-2012](../lean/audit-2012/).

## Rebuild

For the scheduling preprint, run `tectonic -o papers papers/src/Gamma-Scheduling-Preprint.tex` from the repository root. The remaining five documents use Typst.

Run `python papers/build.py` from the repository root with Typst 0.15 available as a command or the Python `typst` binding installed. The published render used `typst` Python package 0.15.2 on Windows. Matching the original typography requires Libertinus Serif, Segoe UI, and Arial. Typst can select fallbacks on other systems. The map embeds the built main manuscript. The illustrated sheets embed the repository’s example JSON.

## Attribution for the 2012 excerpts

The seven image crops in [src/excerpts](src/excerpts/) come from H. E. Sargsyan and S. Ye. Markosyan, *Minimum Linear Arrangement of the Transitive Oriented, Bipartite Graphs*, Proceedings of Yerevan State University, Physical and Mathematical Sciences 46(2), 50–54 (2012). The journal distributes the article under [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/). The illustrated sheets crop the published pages, add underlines and present the corrections beside them. These terms also apply to the excerpts in the rendered sheets and PNGs. [Original publication](https://doi.org/10.46991/PYSUA.2012.46.2.050)
