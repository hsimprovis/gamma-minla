# Sources for the graph-family map

The [literature check](literature-check.md) covers directed optimal linear arrangement and the scheduling results. The [family map](MinLA-graph-family-map.pdf) distinguishes unrestricted vertex orders from arrangements that must respect the given arcs. The [MinLA history and graph-family index](../media/MinLA-history.md) gives a broader chronology with sources, including restricted algorithms and historical open questions.

## Γ-oriented graphs

- **Bipartite Γ · 2009.** Levon R. Rafayelyan. [The Minimum Linear Arrangement Problem on Bipartite Γ-oriented Graphs](https://mpcs.sci.am/index.php/mpcs/article/download/356/293/611)
- **Transitive bipartite · 2012.** H. E. Sargsyan and S. Ye. Markosyan. [Published article](https://doi.org/10.46991/PYSUA.2012.46.2.050)
- **Bipartite Γ · 2013 and 2014.** Hovhannes E. Sargsyan. [CSIT algorithm and question](https://csit.am/2013/proceedings/DMCA15.pdf) · [Recursive approach](https://doi.org/10.46991/PYSUA.2014.48.1.048)
- **Further Γ subclasses · 2014.** Hovhannes E. Sargsyan. [Theorems 3.3.2–3.3.4](https://www.alexara.am/council044/H%20Sargsyan%20698kb.pdf#page=12) · [Theorem 3.5.3](https://www.alexara.am/council044/H%20Sargsyan%20698kb.pdf#page=15)
- **Three-partite Γ · 2026 preprint.** Hovhannes Sargsyan. [Theorem 1](Gamma-Scheduling-Preprint.pdf#page=2) answers the 2013 question. The decision problem is NP-complete even at height three with every source pointing to every sink.
- **Size and running time.** For an Independent Set input with r vertices and e edges, the current construction produces [N = Θ((r + e)⁵) vertices](../lean/three-partite/Quintic.lean#L11-L48), hence Θ(r⁵) when e = O(r). The two output matrices together have 2N² entries. [`Gamma.Reduction.Binary.verified_reduction`](../lean/three-partite/VerifiedReduction.lean#L13) bounds the [running time on a binary tree machine](../lean/three-partite/MachineTime.lean#L81) by a polynomial of unspecified degree.

## Single-machine scheduling

- **Questions in the 2018 survey.** Damien Prot and Odile Bellenguez-Morineau ask about minimizing total completion time with equal weights on interval orders and total weighted completion time when 2 < fdim(P) < 3. [Preprint, §4.3](https://arxiv.org/pdf/1510.04833#page=13) · [Journal of Scheduling](https://doi.org/10.1007/s10951-017-0519-z)
- **Height three · 2026 preprint.** Hovhannes Sargsyan. [Theorem 2](Gamma-Scheduling-Preprint.pdf#page=8) proves strong NP-hardness for both objectives, even with unit processing times in the weighted case. The interval orders have dimension three and 7/3 ≤ fdim(P) ≤ 8/3. The [joint Lean theorem](../lean/three-partite/VerifiedReduction.lean#L13) checks both scheduling equivalences with real start times.
- **Arbitrarily close to two · 2026 preprint.** Hovhannes Sargsyan. For every fixed real c > 2, [both problems remain strongly NP-hard](Threshold.pdf#page=1) on interval orders of dimension three with 2 < fdim(P) < c. The height can grow. [`Cap.verified`](../lean/three-partite/CapVerified.lean#L33) starts from Independent Set with a supplied two-page layout. It verifies both decision equivalences, dimension certificates and polynomial bounds on arithmetic steps and integer magnitudes. The [scope statement](Threshold.tex#L442-L448) distinguishes the verified program bounds from the direct operation count, the time to construct the realizer, the binary simulation and the two published source results. These last four items are outside Lean.
- **Hardness of the two-page source.** [Fleischner, Sabidussi and Sarvanov (2010)](https://doi.org/10.1016/j.disc.2010.05.028) prove hardness for cubic Hamiltonian planar graphs. [Bekos, Gronemann and Raftopoulou (2014), Theorem 17](https://doi.org/10.4230/LIPIcs.STACS.2014.137) construct two-page layouts for planar graphs of maximum degree at most four in quadratic time. The [source argument](Threshold.tex#L74-L83) uses both published results outside Lean.

## Other orientation-respecting arrangements

- **General directed acyclic graphs.** Shimon Even and Yossi Shiloach. [Report record](https://cir.nii.ac.jp/crid/1572543024473274624) · [Shiloach’s account](https://doi.org/10.1137/0208002)
- **Rooted tree precedence.** D. Adolphson and T. C. Hu. [Optimal Linear Ordering](https://doi.org/10.1137/0125042)
- **Series–parallel precedence orders.** Eugene L. Lawler. [Lawler, 1978](https://doi.org/10.1016/S0167-5060(08)70323-6)
- **Transitively closed orders of dimension at most two.** Thomas Bier and Imed Zaguia. [Bier & Zaguia, 2018](https://doi.org/10.55016/ojs/cdm.v13i1.62554)

## Undirected hardness

- **Simple graphs.** Michael R. Garey, David S. Johnson and Larry Stockmeyer. [STOC, 1974](https://doi.org/10.1145/800119.803884) · [Some simplified NP-complete graph problems, 1976](https://doi.org/10.1016/0304-3975(76)90059-1)
- **Bipartite graphs.** Shimon Even and Yossi Shiloach. [TR 43 record](https://cir.nii.ac.jp/crid/1572543024473274624) · [Attribution](https://perso.lisn.upsaclay.fr/jcohen/documents/publication/MFCS.pdf#page=1)
- **Interval and permutation graphs.** Johanne Cohen, Fedor V. Fomin, Pinar Heggernes, Dieter Kratsch and Gregory Kucherov. [Optimal Linear Arrangement of Interval Graphs, 2006](https://doi.org/10.1007/11821069_24)
- **Co-bipartite graphs · October 2026 preprint.** Aparna Das and Jonathan Needleman prove NP-completeness for [maximum linear arrangement on bipartite graphs](https://arxiv.org/abs/2610.12613). NP-completeness for minimum linear arrangement on co-bipartite graphs follows by complementation. For any fixed order of n vertices, the costs on a graph and its complement sum to (n³ − n)/6.
- **Cubic bipartite graphs · December 2026 preprint.** Édouard Bonnet. [Corollary 2](https://arxiv.org/pdf/2612.04558#page=1) states that approximating MinLA within any fixed factor greater than one is NP-hard on this class.

## Undirected algorithms

- **Undirected trees.** M. K. Goldberg, I. Klipker, Yossi Shiloach, Fan R. K. Chung, Juan Luis Esteban and Ramon Ferrer-i-Cancho. [Goldberg & Klipker, entries 105–106](https://www.cs.rpi.edu/~goldberg/publications/papers-reversed.html) · [Shiloach](https://doi.org/10.1137/0208002) · [Chung](https://doi.org/10.1016/0898-1221(84)90085-3) · [Correction](https://doi.org/10.1137/15M1046289)
- **Hypercubes.** L. H. Harper. [Optimal assignments of numbers to vertices, 1964](https://doi.org/10.1137/0112012)
- **Two-dimensional rectangular grids.** D. O. Muradyan, T. E. Piliposyan, Peter Fishburn, Prasad Tetali, Peter Winkler, Graeme Mitchison and Richard Durbin. [Muradyan & Piliposyan](https://arar.sci.am/publication/49125) · [Fishburn, Tetali & Winkler](https://doi.org/10.1016/S0012-365X(99)00173-9) · [Mitchison & Durbin](https://doi.org/10.1137/0607063)
- **Two-layer three-dimensional grids.** David H. Muradian. [Linear Orderings of Tridimensional Grids, 2016](https://mpcs.sci.am/index.php/mpcs/article/view/153)
- **Proper / unit interval graphs.** Ilya Safro, Alain Quilliot, Djamal Rebaïne and Hélène Toussaint. [Safro](https://arxiv.org/abs/cs/0608008) · [Quilliot, Rebaïne & Toussaint](https://doi.org/10.1051/ro/2017011)
- **Halin graphs built on recursively balanced trees.** Saber Mirzaei, Assaf Kfoury, S. B. Horton, T. Easton and R. G. Parker. [Mirzaei & Kfoury, Theorem 4.9](https://arxiv.org/abs/1509.08145) · [Horton, Easton & Parker, 2003](https://doi.org/10.1002/net.10093)

## Nearby objectives and structural background

- Peter C. Fishburn. [Fishburn, 1970](https://doi.org/10.1016/0022-2496(70)90062-3)
- Graham Brightwell, Viresh Patel, Christoph Ambühl, Monaldo Mastrolilli, Nikolaus Mutsanas and Ola Svensson. [Brightwell & Patel, 2010](https://doi.org/10.1016/j.disc.2009.10.016) · [Ambühl and coauthors, 2007](https://doi.org/10.1007/978-3-540-72792-7_11)

## Survey

- Josep Díaz, Jordi Petit and Maria Serna. [A survey of graph layout problems, 2002](https://doi.org/10.1145/568522.568523)

## Historical material

- **[Archived construction](README.md#historical-archive).** The [graph manuscript](Three-partite-Gamma-MinLA.pdf) and [height-three supplement](Height-three-proof.pdf) use an [O(n⁵⁷) vertex bound](../lean/three-partite/Size.lean#L166-L167) for n input vertices. The [worked path and cycle examples](../examples/README.md) and [video walkthrough](../media/Gamma-reduction-walkthrough.mp4) illustrate this version, verified by [`Gamma.Reduction.correct`](../lean/three-partite/Complete.lean#L41). The supplement also gives a [counterexample to a proposed restriction for two sources](../lean/three-partite/Refutation.lean#L29). [Lean sources](../lean/three-partite/)
