# Minimum linear arrangement, from graphs to scheduling

In 1974, Garey, Johnson and Stockmeyer proved that deciding whether a graph fits within a given total edge length is NP-complete. Which graph restrictions make the problem tractable? The answer depends both on the graph and on which vertex orders are allowed.

[Undirected hardness](#undirected-hardness) · [Exact algorithms](#exact-algorithms-for-undirected-graphs) · [Directed graphs](#directed-graphs-and-partial-orders) · [The 2013 question](#the-2013-question-on-γ-oriented-graphs) · [The 2018 questions](#the-2018-scheduling-questions)

**How to read the tables.** Minimum linear arrangement (MinLA) assigns distinct positions 1 through *n* to the vertices and minimizes the sum of edge lengths. An undirected graph permits any permutation. A directed acyclic graph (DAG) requires every arc to point forward. The decision version asks whether the total is at most *K*. A proposed order is easy to check, so NP-hardness of the decision problem gives NP-completeness.

These are selected results through December 2026. The dates identify the cited work, including refinements and preprints. The tables do not claim exhaustive coverage or priority. A question described as open in an earlier paper records its status at that time.

## Undirected hardness

| Year | Researchers | Graph class and result |
|---|---|---|
| 1974, 1976 | M. R. Garey, D. S. Johnson and L. Stockmeyer | **General graphs.** NP-complete even with unit edge weights. Their universal vertices also give hardness on connected graphs of diameter at most two. [STOC](https://doi.org/10.1145/800119.803884) · [Journal, Theorem 1.5](https://www.acs.uwinnipeg.ca/ychen2/journalpapers/Garey-Johnson-2maxsat.pdf#page=8) |
| 1975 | S. Even and Y. Shiloach | **Bipartite graphs.** NP-complete. [Technion report 43](https://cir.nii.ac.jp/crid/1572543024473274624) · [Attribution by Cohen et al.](https://perso.lisn.upsaclay.fr/jcohen/documents/publication/MFCS.pdf#page=1) |
| 2003 | C. Arbib, M. Flammini and F. Marinelli | **All degrees odd.** [Lemma 2](https://doi.org/10.1007/978-3-540-39890-5_3) states hardness, but its argument also specifies the first vertex. The 2026 cubic result below independently implies unrestricted hardness on this class. |
| 2006 | J. Cohen, F. V. Fomin, P. Heggernes, D. Kratsch and G. Kucherov | **Interval graphs and permutation graphs.** NP-complete on each class. A factor-two approximation is available on interval graphs. [Theorem 1](https://perso.lisn.upsaclay.fr/jcohen/documents/publication/MFCS.pdf#page=3) · [Lemma 9](https://perso.lisn.upsaclay.fr/jcohen/documents/publication/MFCS.pdf#page=8) |
| October 2026 · preprint | A. Das and J. Needleman | **Co-bipartite graphs.** NP-completeness follows by complementing the graphs in their [maximum arrangement theorem for bipartite graphs](https://arxiv.org/abs/2610.12613). For every order, the two costs sum to (n³ − n)/6. |
| December 2026 · preprint | É. Bonnet | **Cubic bipartite graphs.** Even approximation within any fixed factor greater than one is NP-hard. [Corollary 2](https://arxiv.org/pdf/2612.04558#page=1) |

Hardness passes to larger classes. Interval graphs are chordal, and permutation graphs are both comparability and cocomparability graphs. This gives hardness on all three larger classes and on perfect graphs. Cubic bipartite graphs also give hardness on regular, subcubic, bounded-degree, triangle-free and all-odd-degree graphs. Going in the other direction requires a separate argument. For example, proper interval graphs have a linear-time algorithm.

## Exact algorithms for undirected graphs

The results below find an optimum order or give its exact cost. In the network literature, embedding a graph bijectively into a path and minimizing total wirelength gives the same objective. Embeddings into other hosts have different distance functions.

### Trees, grids and other graph families

| Year | Researchers and sources | What can be solved exactly? |
|---|---|---|
| 1976, 1979, 1984 | [M. K. Goldberg and I. Klipker](https://www.cs.rpi.edu/~goldberg/publications/papers-reversed.html), [Y. Shiloach](https://doi.org/10.1137/0208002), [F. R. K. Chung](https://fanchung.ucsd.edu/mypaps/fanpap/fc45optimal.pdf) | **Trees** admit polynomial algorithms. Chung also gives formulas for complete binary and ternary trees. [J. L. Esteban and R. Ferrer-i-Cancho (2017)](https://doi.org/10.1137/15M1046289) correct Shiloach’s cost formula. |
| 1980, 1986, 2000 | [D. O. Muradyan and T. E. Piliposyan](https://arar.sci.am/publication/49125), [G. Mitchison and R. Durbin](https://doi.org/10.1137/0607063), [P. Fishburn, P. Tetali and P. Winkler](https://doi.org/10.1016/S0012-365X(99)00173-9) | **Full rectangular grids** include ladders and squares. The 1986 paper treats squares. |
| 1980 | [D. O. Muradyan and T. E. Piliposyan, cited in §7.2](https://doi.org/10.1007/s10107-023-02038-z) | **Regular complete multipartite graphs** have equal part sizes. |
| 1992 | [M. Juvan and B. Mohar, cited by Caprara et al.](https://www.lancaster.ac.uk/staff/letchfoa/articles/2011-linear-arrangement.pdf#page=7) | **Complete bipartite graphs** have an exact formula for arbitrary part sizes. |
| 1996, 2015 | [T. Easton, S. B. Horton and R. G. Parker, cited in §5](https://arxiv.org/pdf/1509.08145#page=9), [S. Mirzaei and A. Kfoury, preprint](https://arxiv.org/abs/1509.08145) | **Special Halin graphs** include those built on caterpillars, such as wheels. The 2015 paper gives an O(n log n) algorithm for families satisfying recursive balance conditions. See also [Horton, Easton and Parker (2003)](https://doi.org/10.1002/net.10093). |
| 2006, 2018 | [I. Safro (2006), preprint](https://arxiv.org/abs/cs/0608008) · [A. Quilliot, D. Rebaïne and H. Toussaint (2018)](https://doi.org/10.1051/ro/2017011) | **Proper interval graphs**, equivalently unit interval graphs, admit a linear-time algorithm. |
| 2007 | [T. L. Tacbobo, R. T. Isla and J. A. Uy](https://mathsociety.ph/matimyas/images/vol30/1/TacboboMatimyas.pdf) | **Paths, cycles, complete graphs, stars and fans** have explicit formulas under the name “linear sum.” |
| 2015 | [D. Lokshtanov, preprint](https://arxiv.org/abs/1511.00310) | **Bounded vertex cover number** gives a polynomial algorithm through fixed-parameter tractability. |
| 2016 | [M. Fellows, D. Hermelin, F. Rosamond and H. Shachnai](https://doi.org/10.1145/2898352) | **Maximum leaf number and edge clique cover number** each give an exact fixed-parameter algorithm. The paper’s vertex cover result is an approximation. |
| 2016 | [D. H. Muradian](https://mpcs.sci.am/index.php/mpcs/article/download/153/103/247) | **Two-layer three-dimensional grids** are products of three paths, one with two vertices. |

### Cubes and network graphs

| Year | Researchers and sources | Family and scope |
|---|---|---|
| 1964 | [L. H. Harper](https://doi.org/10.1137/0112012) | **Hypercubes.** Binary order is optimal, a decade before the general NP-completeness result. |
| 1970 | [L. H. Harper, cited in §7.2](https://doi.org/10.1007/s10107-023-02038-z) | **De Bruijn graph of order four.** This result covers a single instance. |
| 2003 | [K. Nakano](https://doi.org/10.1142/S0129054103001637) | **Hamming graphs.** Lexicographic order is optimal on Cartesian powers of a complete graph. |
| 2008, 2013 | [H. Rostami and J. Habibi](https://doi.org/10.1016/j.amc.2008.04.051), [P. Raoufi, H. Rostami and H. Bagherinezhad](https://doi.org/10.1016/j.ins.2013.02.037) | **Full Chord overlay networks** with 2ᵐ identifiers. Bit reversal gives a linear-time algorithm. Chordal graphs form a separate class. |
| 2011 | [I. Rajasingh and M. Arockiaraj](https://doi.org/10.1007/s11786-011-0085-2) | **Folded hypercubes.** Exact linear wirelength. |
| 2015 | [M. Miller, R. Sundara Rajan, N. Parthiban and I. Rajasingh](https://doi.org/10.1093/comjnl/bxu031) | **Incomplete hypercubes** as defined in the paper. |
| 2017, online 2015 | [M. Arockiaraj, J. Abraham, J. Quadras and A. J. Shalini](https://doi.org/10.1080/00207160.2015.1088943) | **Locally twisted cubes.** Optimal linear layouts. |
| 2018 | [X. Jiang, Q. Liu, N. Parthiban and R. Sundara Rajan](https://doi.org/10.1142/S1793830918500234) | **[Bijective connection graphs](https://arxiv.org/abs/1703.01149)** include hypercubes, Möbius cubes, crossed cubes, twisted cubes, locally twisted cubes, spined cubes and Z-cubes. |
| 2019, online 2018 | [M. Arockiaraj, J.-B. Liu and A. J. Shalini](https://doi.org/10.1049/iet-cdt.2018.5100) | **Enhanced hypercubes** with a path as the host graph. |
| 2021 | [J. Abraham and M. Arockiaraj](https://doi.org/10.1142/S0129626421500043) | **Cartesian products with a path** for specified hypercubes, folded hypercubes, complete Josephus cubes and locally twisted cubes, including selected edge faults. |
| 2021 | [R. Stalin Mary, N. Parthiban, I. Rajasingh and P. Manuel](https://doi.org/10.1080/23799927.2021.1963999) | **Recursive circulants** RC(2ⁿ, 4) with even n ≥ 2. |
| 2023 | [R. Sundara Rajan, A. Berin Greeni and P. Leo Joshwa](https://jgaa.info/index.php/jgaa/article/view/paper644) | **Generalized Sierpiński graphs** S(n, m) with n ≥ 2 and m ≥ 3. |
| 2025, online 2024 | [G. Caroline Vincy and M. David Raj](https://doi.org/10.1007/s11227-024-06519-6) | **Cartesian powers of the complement of the 11-cycle.** |
| 2025, 2026 | [P. Leo Joshwa, R. Sundara Rajan, T. M. Rajalaxmi and I. N. Cangul](https://doi.org/10.1051/ro/2025085), [Leo Joshwa, Sundara Rajan and Rajalaxmi](https://doi.org/10.1016/j.dam.2026.01.013) | **Extended Sierpiński networks** S⁺⁺(p, q) with p ≥ 2. The first result treats q = 3, 4 and the second covers q ≥ 3. |
| 2026 | [G. Aishwarya, R. Sundara Rajan, T. M. Rajalaxmi and D. Ahima Emilet](https://doi.org/10.47974/JDMSC-2389) | **Hiked hypercubes** with S = {1, …, j} for 1 ≤ j ≤ n. |

### Three direct consequences

**Forests and disconnected graphs.** Concatenate optimal component orders. Removing gaps in a component can only shorten its edges, so interleaving components cannot improve the total. The tree algorithms therefore solve forests.

**Complete multipartite graphs with unequal parts.** Start with the cost of the complete graph and subtract the total distance within each part. For a part of size *s*, its *i*th vertex from the left contributes its position times 2*i* − *s* − 1 to the quantity subtracted. Sorting all vertices by increasing coefficient maximizes that sum by the rearrangement inequality. The coefficients increase within each part, so this order is feasible. This also covers complete split graphs with all cross edges present.

**Toroidal grids.** For m, n ≥ 3 the optimum on Cₘ □ Cₙ is twice the optimum on Pₘ □ Pₙ. To see why, write the positions in a matrix and let *R* be the sum of all row and column ranges. A cycle travels from its minimum to its maximum and back, so the torus costs at least 2*R*. A rectangle costs at least *R*.

Sort each row. Its range stays the same and the sum of column ranges cannot grow, since every sorted row lies coordinatewise between the sorted vectors of the old column minima and maxima. Sort each column next. The same argument applies and the rows remain sorted because sorting preserves coordinatewise inequalities. The rectangle now costs exactly the new *R*, so the original torus cost at least twice the rectangular optimum. Starting with an optimal rectangle, the sorts preserve optimality. Closing each sorted line into a cycle doubles its cost and attains the bound.

### Limits of earlier algorithms

- **Outerplanar graphs.** The 1988 result of G. N. Frederickson and S. E. Hambrusch imposes a noncrossing layout. [A. Setzer (2014)](https://arxiv.org/abs/1409.1005) showed that removing this constraint can change the optimum.
- **Undirected series–parallel graphs.** [M. Eikel, C. Scheideler and A. Setzer (2014)](https://arxiv.org/pdf/1410.4395#page=3) gave a 14Δ² approximation for maximum degree Δ and described exact complexity as open.
- **General Halin graphs.** [Mirzaei and Kfoury (2015), §5](https://arxiv.org/pdf/1509.08145#page=10) left the unrestricted family open.

For broader context see [Díaz, Petit and Serna’s survey](https://doi.org/10.1145/568522.568523) and the [review of exact cases in §7.2](https://doi.org/10.1007/s10107-023-02038-z).

## Directed graphs and partial orders

For a DAG, a feasible order places the tail of each arc before its head. Adding an implied arc can change the cost without changing feasible orders. For example, 1 → 2 → 3 has cost two. Adding 1 → 3 raises the cost to four. A transitively closed DAG counts every comparable pair in its partial order.

| Year | Researchers and sources | Result for directed MinLA |
|---|---|---|
| 1973 | [D. Adolphson and T. C. Hu](https://doi.org/10.1137/0125042) | **Rooted in-trees** admit an O(n log n) algorithm. Reversing the arcs and the order covers rooted out-trees. Arbitrary tree orientations require a separate argument. |
| 1975 | [S. Even and Y. Shiloach](https://cir.nii.ac.jp/crid/1572543024473274624) · [Shiloach’s account](https://doi.org/10.1137/0208002) | **General DAGs** give an NP-complete decision problem. This differs from the same report’s result on undirected bipartite graphs. |
| 1978 | [E. L. Lawler](https://doi.org/10.1016/S0167-5060(08)70323-6) | **Series–parallel precedence orders** admit a polynomial algorithm by weighted scheduling. |
| 1986 | [J. B. Sidney and G. Steiner](https://doi.org/10.1287/opre.34.4.606) · [R. H. Möhring, Theorems 4.7–4.8](https://page.math.tu-berlin.de/~moehring/adm3-scheduling/paperOrderedSets.pdf#page=52) | **Bounded decomposition width** gives a polynomial algorithm by modular decomposition. Fixed ordinary width also admits dynamic programming over order ideals. |
| 1997, proceedings 1999 | [T. Bier, as cited by Bier and Zaguia](https://cdm.ucalgary.ca/article/download/62554/46818/178774#page=2) | **Transitively closed orders of dimension at most two.** The optimum equals half the sum of squared differences between indegree and outdegree. |
| 2006, journal 2009 | [C. Ambühl and M. Mastrolilli](https://doi.org/10.1007/11841036_6) | **Reachability orders of dimension at most two** admit a polynomial algorithm even when implied arcs are absent. This follows from their scheduling theorem resolving the [Correa–Schulz conjecture](https://doi.org/10.1287/moor.1050.0158). |
| 2018 | [T. Bier and I. Zaguia](https://doi.org/10.55016/ojs/cdm.v13i1.62554) | **Every DAG** satisfies Bier’s lower bound. Equality is attainable exactly for transitively closed orders of dimension at most two. |

**Why scheduling algorithms apply.** Make each vertex *v* of a simple *n*-vertex DAG a unit job with weight *n* + indegree(*v*) − outdegree(*v*). Count degrees in the input graph. In a schedule without idle time, completion times are positions. Each arc adds its head’s position and subtracts its tail’s position. Weighted completion time therefore equals the arrangement cost plus n²(n + 1)/2. A scheduling algorithm solves this special case. Hardness for general weights and processing times alone gives no such conclusion for MinLA.

For transitively closed DAGs, minimizing average distance over comparable pairs gives the same optimal orders whenever there is at least one arc. [G. Brightwell and V. Patel (2010)](https://doi.org/10.1016/j.disc.2009.10.016) study the separate problem of **maximizing** that average.

## The 2013 question on Γ-oriented graphs

A graph is Γ-oriented if its outgoing neighborhoods are nested by inclusion. This condition implies transitivity. On bipartite graphs, requiring nested neighborhoods makes an otherwise hard problem tractable. What changes when the graph can have three parts?

| Year | Researchers | Question and answer |
|---|---|---|
| 2009 | L. R. Rafayelyan | **Do nested neighborhoods help?** Yes. [Bipartite Γ-oriented graphs](https://mpcs.sci.am/index.php/mpcs/article/download/356/293/611) admit a polynomial algorithm. |
| 2012 | H. E. Sargsyan and S. Ye. Markosyan | **Is transitivity alone enough?** The decision problem is NP-complete on [transitively oriented bipartite graphs](https://doi.org/10.46991/PYSUA.2012.46.2.050). The [proof audit](../papers/MinLA-2012-proof-audit.pdf) addresses the printed sign and shift counts. |
| 2013 | H. E. Sargsyan | **Is MinLA NP-complete on the full Γ class?** The [CSIT paper, p. 96](https://csit.am/2013/proceedings/DMCA15.pdf#page=3) proves a labeling algorithm optimal on bipartite Γ graphs and poses the general question. |
| 2014 | H. E. Sargsyan | **How far do polynomial algorithms extend?** A [recursive algorithm](https://doi.org/10.46991/PYSUA.2014.48.1.048) handles bipartite Γ graphs. Further cases include the [Γ⁺ₘᵢₙ-ordered subclass and its ordinal sums](https://www.alexara.am/council044/H%20Sargsyan%20698kb.pdf#page=12) and [ordinal sums of bipartite Γ graphs](https://www.alexara.am/council044/H%20Sargsyan%20698kb.pdf#page=15), even at unbounded height. |
| 2026 · preprint | H. Sargsyan | **The 2013 question is resolved.** [Theorem 1](../papers/Gamma-Scheduling-Preprint.pdf#page=2) proves NP-completeness already on three-partite Γ-oriented graphs of height exactly three, with every source pointing to every sink. The same conclusion follows for MinLA on the full Γ class. |

An ordinal sum adds every arc from each earlier component to each later one. The 2014 results explain why large height alone does not force hardness. The three-partite construction allows middle vertices with different predecessor and successor sets.

## The 2018 scheduling questions

The same Γ-oriented graphs describe [interval orders](https://doi.org/10.1016/0022-2496(70)90062-3) when all comparable pairs are arcs. Interpret the vertices as jobs on one machine and the arcs as precedence constraints. The height counts jobs along a longest chain. Ordinary dimension counts the fewest linear extensions whose intersection is the order. Fractional dimension, written **fdim**, permits weighted extensions.

| Year | Researchers | Question or result |
|---|---|---|
| 2007 | C. Ambühl, M. Mastrolilli, N. Mutsanas and O. Svensson | **General processing times and weights.** Minimizing weighted completion time is [NP-hard on interval orders](https://doi.org/10.1007/978-3-540-72792-7_11). |
| 2018, preprint 2015 | D. Prot and O. Bellenguez-Morineau | **Two questions.** How hard is weighted completion time when 2 < fdim < 3? What if all jobs have equal weights on interval orders? [Survey, §4.3](https://arxiv.org/pdf/1510.04833#page=13) · [Journal article](https://doi.org/10.1007/s10951-017-0519-z) |
| 2026 · preprint | H. Sargsyan | **Both questions admit hardness results.** [Theorem 2](../papers/Gamma-Scheduling-Preprint.pdf#page=7) proves strong NP-hardness for total completion time with arbitrary durations and for weighted completion time with unit durations. The same interval orders have height three, dimension three and 7/3 ≤ fdim ≤ 8/3. |
| 2026 · preprint | H. Sargsyan | **How close to two?** For every fixed real c > 2, [both scheduling problems remain strongly NP-hard](../papers/Threshold.pdf) on interval orders with 2 < fdim < c and ordinary dimension three. The height can grow with the input. |

Choosing c = 3 answers the survey’s range question. Choosing c = 2.01 shows why even a narrow range immediately above two suffices. The theorem concerns each interval as a whole. It does not establish hardness for each exact value, for every subinterval such as (8/3, 3), or for MinLA with the same upper threshold.

[Read the preprints](../papers/README.md) · [Inspect the Lean proofs](../lean/three-partite/README.md) · [Return to the repository overview](../README.md)
