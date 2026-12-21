# Directed linear arrangement and scheduling on interval orders

The [height-three paper](src/Gamma-Scheduling-Preprint.tex) addresses a specific combination of restrictions. It charges every comparable pair in a linear extension of an interval order of height three. Its scheduling consequences use polynomially bounded positive integers, with either unit processing times or unit weights, on orders of dimension three and fractional dimension in $[7/3,8/3]$. The [companion paper](Threshold.tex) brings the fractional dimension arbitrarily close to two from above while allowing height to grow.

I found no earlier result in the sources checked that establishes or contradicts either combination. This is a search finding. It does not establish priority for either paper or imply that every broader question remained open until 2026.

## Which arrangement problem?

[Garey and Johnson (1979), Appendix A1, GT43](https://perso.limos.fr/~palafour/PAPERS/PDF/Garey-Johnson79.pdf#page=106) require $f(u)<f(v)$ on every arc and minimize the sum of the differences $f(v)-f(u)$. They credit Even and Shiloach, [Technical Report 43 (1975)](https://cir.nii.ac.jp/crid/1572543024473274624), for general directed hardness. The report attribution here relies on the catalog. GT42 covers unrestricted undirected arrangement, including [Garey, Johnson and Stockmeyer (1976)](https://doi.org/10.1016/0304-3975(76)90059-1) for general hardness and Even and Shiloach for bipartite hardness. [Chung (1984)](https://fanchung.ucsd.edu/mypaps/fanpap/fc45optimal.pdf) treats undirected trees.

[Sargsyan (2013), pp. 94–96](https://csit.am/2013/proceedings/DMCA15.pdf) asks about GT43 with nested successor sets. This is the strict relation of a finite [interval order](https://doi.org/10.1016/0022-2496(70)90062-3). Switching to cover arcs preserves feasible orders but can change the cost. The [2009 bipartite result](https://mpcs.sci.am/index.php/mpcs/article/download/356/293/611) concerns height at most two. The [2012 paper](https://doi.org/10.46991/PYSUA.2012.46.2.050) allows incomparable successor sets. See the [separate proof audit](MinLA-2012-proof-audit.pdf) for corrections to that argument.

Three nearby results illustrate why matching the objective matters.

* [Brightwell and Patel (2010)](https://doi.org/10.1016/j.disc.2009.10.016) divide the sum by the number of comparable pairs when it is positive. This preserves the minimizing extensions. [Bier and Zaguia (2018), Theorems 2.1–2.2 and Corollary 2.3](https://cdm.ucalgary.ca/article/download/62554/46818/178774) give the lower bound $\tfrac12\sum_v(d^-(v)-d^+(v))^2$. On posets the minimum attains it exactly in dimension at most two. They credit the poset result to Bier, reference 3.
* [Cohen et al. (2006)](https://doi.org/10.1007/11821069_24) consider undirected interval graphs. Their edges record overlap. Comparable pairs of the interval order record strict separation.
* [Bentert et al. (ITCS 2025), definition of Optimal Linear Arrangement](https://drops.dagstuhl.de/storage/00lipics/lipics-vol325-itcs2025/html/LIPIcs.ITCS.2025.15/LIPIcs.ITCS.2025.15.html) charge backward arcs in an unrestricted permutation in their directed version. Every DAG has cost zero under this convention.

## What earlier scheduling results establish

[Prot and Bellenguez-Morineau (2018), §4.3 of the preprint](https://arxiv.org/pdf/1510.04833#page=13) discuss equal weights on interval orders and weighted completion time for general orders with $2<\mathrm{fdim}(P)<3$. The dimension restriction is a promise on inputs. Hardness on a family meeting the promise requires no recognition algorithm.

For arbitrary precedences, see [Lawler (1978)](https://doi.org/10.1016/S0167-5060(08)70323-6), [Lenstra and Rinnooy Kan (1978)](https://doi.org/10.1287/opre.26.1.22) and [Garey and Johnson, SS4](https://perso.limos.fr/~palafour/PAPERS/PDF/Garey-Johnson79.pdf#page=124). SS4 explicitly records strong NP-completeness under either unit restriction separately. [Ambühl et al. (2011), pp. 654–655](https://people.idsia.ch/~monaldo/papers/MOR-schedprec-11.pdf#page=2) also discuss hardness under a fractional dimension **upper bound of three** via indegree two. An inclusive bound allows equality at three.

[Ambühl, Mastrolilli, Mutsanas and Svensson (2011), Theorem 7.1, p. 661](https://people.idsia.ch/~monaldo/papers/MOR-schedprec-11.pdf#page=9) state

> Problem $1|\mathrm{prec}|\sum w_j C_j$ with precedence constraints that form an interval order is NP-hard.

The [Stage 2 table on p. 662](https://people.idsia.ch/~monaldo/papers/MOR-schedprec-11.pdf#page=10) gives $m_i$ processing time $k^{-(n+i)}$ and $e_i$ weight $k^{n+i}$ for $n=|V|$. It also uses zero durations and a zero weight. The ratio between positive durations can already grow exponentially. Clearing denominators and expanding durations into unit jobs, or realizing the displayed large weights directly as degree differences, can require exponentially many vertices. This rules out those literal expansions as polynomial reductions. The theorem alone supports neither strong hardness nor a classification as weakly NP-hard.

Two structural observations follow from that table and the choice of tree in Stage 1. These are deductions from the construction.

* The odd-indexed $e_i$ have disjoint intervals $[n+i,n+i+1]$, hence form a chain of size $\lceil n/2\rceil$.
* Take a perfect binary tree and add a matching among leaves. This connected graph has maximum degree three. Breadth-first search from the root leaves every matching edge outside the tree. Assign the endpoints of any finite interval representation in order to distinct leaves, padding as necessary. At ties place left endpoints first. Match the two leaves for each interval. The corresponding jobs $b_{ij}$ have intervals $[i,j-1/2]$, preserving all strict separations. Thus permitted outputs can contain any finite interval order as an induced suborder. Restricting a fold realizer to a suborder preserves its coverage. By [Trotter and Winkler (1998), Theorem 7.1](https://trotter.math.gatech.edu/papers/105.pdf#page=12), these outputs can have fractional dimension arbitrarily close to four. This argument concerns the full range of outputs and leaves open what a restricted hard subfamily might achieve.

[Sitters (2021), §3](https://doi.org/10.1137/19M126918X) gives a polynomial-time approximation scheme for interval orders. Its running time depends on the requested accuracy. This is compatible with strong hardness of exact optimization.

In the height-three paper the unit-time weighted objective follows by collecting the coefficients of positions and adding the same constant to each coefficient. The unit-weight result follows by [Woeginger's reversal, Proposition 4](https://doi.org/10.1016/S0166-218X(02)00427-4). These are consequences of a single arrangement construction. General weighted scheduling allows independent numerical data, so the identity alone gives no converse for arbitrary weights.

## Search scope

The search covered web-indexed publications and arXiv, targeting 2018–2026 and tracing earlier references from the papers above. Search terms included “directed optimal linear arrangement”, “minimum linear arrangement” with “Γ-oriented” or “interval orders”, “average relational distance” with “posets”, and “single machine” or “precedence constraints” with “fractional dimension”, “interval orders”, “total completion time” and “weighted completion time”. The check distinguishes exact optimization from approximation, full relations from cover graphs, and strict from inclusive dimension bounds. It cannot exclude unindexed papers, other terminology or unpublished arguments.
