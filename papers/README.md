# Papers on minimum linear arrangement and scheduling

The directed problem asks for a topological numbering that minimizes the sum of the positive arc lengths. In the undirected problem, every vertex order is admissible and each edge contributes the absolute distance between its endpoints.

| Document | Contents |
| --- | --- |
| [MinLA and single-machine scheduling](Gamma-Scheduling-Preprint.pdf) | Theorem 1 proves strong NP-completeness on three-partite Γ-oriented graphs. Theorem 2 proves strong NP-hardness for two scheduling problems on height-three interval orders with 7/3 ≤ fdim(P) ≤ 8/3. [LaTeX source](src/Gamma-Scheduling-Preprint.tex) · [Lean theorem](../lean/three-partite/VerifiedReduction.lean#L13) |
| [Scheduling on interval orders of fractional dimension arbitrarily close to two](Threshold.pdf) | Both scheduling problems remain strongly NP-hard on interval orders with 2 < fdim(P) < c for every fixed c > 2. This construction allows height to grow. [LaTeX source](Threshold.tex) · [Lean theorem](../lean/three-partite/CapVerified.lean#L33) |
| [Audit of the 2012 bipartite transitive reduction](MinLA-2012-proof-audit.pdf) | A sign counterexample, shift counterexamples, and a replacement argument preserving the construction and threshold of H. E. Sargsyan and S. Ye. Markosyan. [Typst source](src/MinLA-2012-proof-audit.typ) · [Journal article](https://doi.org/10.46991/PYSUA.2012.46.2.050) |
| [Annotated excerpts and worked graph examples](MinLA-2012-annotated-excerpts.pdf) | The first three sheets place selected lines of the 2012 proof beside the corrections. The last three draw small Γ graphs and the archived grouped reductions of a three-vertex path, a three-edge path and a four-cycle. [Typst source](src/MinLA-2012-annotated-excerpts.typ) · [Complete example data](../examples/Gamma-path-cycle-instances.json) |
| [Graph-family map and linked bibliography](MinLA-graph-family-map.pdf) | Directed and undirected MinLA results and the scheduling questions. Both current preprints are attached to the map. [Typst source](src/MinLA-graph-family-map.typ) · [Reference links](references.md) |

The formal developments are in [lean/three-partite](../lean/three-partite/) and [lean/audit-2012](../lean/audit-2012/).

[Responses to the Opus review](Review-responses.md) · [Literature and search scope](literature-check.md) · [Worked quintic construction](../examples/quintic.md)

## Historical archive

The original graph-only reduction gave an O(n⁵⁷) upper bound on the vertex count. Its path and cycle instances use different coordinates and multiplicities from the current [quintic example](../examples/quintic.md). The [Lean dependency check](../lean/three-partite/checks/dependencies.lean) excludes the original theorem `Gamma.Reduction.correct` from the proof of `Gamma.Reduction.Binary.verified_reduction`.

- [Original graph manuscript](Three-partite-Gamma-MinLA.pdf) · [Typst source](src/Three-partite-Gamma-MinLA.typ)
- [Technical supplement](Height-three-proof.pdf) · [Typst source](src/Height-three-proof.typ) · [Original review](Independent-GPT-review.txt)
- [Compressed examples and checks](../examples/README.md#archived-path-and-cycle-examples) · [Narrated film](../media/Gamma-reduction-walkthrough.mp4) · [Interactive diagrams](../media/README.md#archived-reduction)

## Rebuild

Run these commands from the repository root in order. Tectonic builds the two LaTeX preprints first. Then [build.py](build.py) builds the five Typst PDFs, ending with the map so both preprints are available for embedding.

```sh
tectonic -o papers papers/src/Gamma-Scheduling-Preprint.tex
tectonic -o papers papers/Threshold.tex
python papers/build.py
```

The script uses the Typst 0.15 command if available, otherwise the Python `typst` binding. The published render used Python package `typst` 0.15.2 on Windows. Matching the original typography requires Libertinus Serif, Segoe UI, and Arial. Typst can select fallbacks on other systems. The illustrated sheets embed the repository’s example JSON.

## Attribution for the 2012 excerpts

The seven image crops in [src/excerpts](src/excerpts/) come from H. E. Sargsyan and S. Ye. Markosyan, *Minimum Linear Arrangement of the Transitive Oriented, Bipartite Graphs*, Proceedings of Yerevan State University, Physical and Mathematical Sciences 46(2), 50–54 (2012). The journal distributes the article under [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/). The illustrated sheets crop the published pages, add underlines and present the corrections beside them. These terms also apply to the excerpts in the rendered sheets and PNGs. [Original publication](https://doi.org/10.46991/PYSUA.2012.46.2.050)
