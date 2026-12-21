# Responses to the Opus review

This note covers the ten observations and eight questions in the AI review of the preprints. The numbering follows the report. The [revised paper](Gamma-Scheduling-Preprint.pdf), [worked instance](../examples/quintic.md) and [literature check](literature-check.md) give the evidence. The review helped identify issues. The arguments, sources, and executable checks below stand on their own.

## Eight mathematical questions

### 1. Which graphs are Γ-oriented? Does known work settle the result?

They are exactly the full strict relations of finite interval orders. For each vertex $v$ take $l_v$ equal to its indegree and $r_v$ equal to the number of vertices with strictly larger successor sets than its own, ordered by inclusion. If $u\to v$, all vertices counted by $r_u$ and also $u$ point to $v$. Otherwise nesting forces every predecessor of $v$ to have a strictly larger successor set than $u$. Thus $u\to v$ exactly when $r_u<l_v$. Looplessness gives $l_v\le r_v$. The converse follows by comparing right endpoints. See Lemma 1 and [IntervalClass.lean](../lean/three-partite/IntervalClass.lean).

The cost counts every comparable pair. Dropping transitive arcs can change it. The permutation $(2,1,4,3)$ gives two disjoint edges. In any orientation their two tails have distinct singleton successor sets, precluding nesting. This distinction matters when consulting the literature on undirected permutation graphs.

Directed optimal linear arrangement (GT43) is the relevant problem. We found no earlier proof in the [sources checked](literature-check.md) that establishes this height-three result. The search does not establish priority.

### 2. What do Ambühl et al. prove?

[Theorem 7.1 and the numerical data](literature-check.md#what-earlier-scheduling-results-establish) establish NP-hardness with unrestricted processing times and weights. The data can be exponential after integral scaling. The theorem establishes neither strong hardness nor a classification as weakly NP-hard. Height is unbounded across the construction. Its non-tree jobs can induce arbitrary interval orders, hence some outputs have fractional dimension arbitrarily close to four. Section 4.1 gives the leaf-matching argument. This observation does not exclude hardness on a more restricted subfamily.

### 3. Can arbitrary weights be encoded by additional sources and sinks?

The identity on an order of $N$ jobs uses the particular weights $N+d^-(v)-d^+(v)$. Each is between $1$ and $2N-1$, and the sum is $N^2$. Arbitrary weights need not satisfy these equations, even allowing the common shift that is harmless for unit processing times. A vertex added to a simple graph changes one existing vertex’s imbalance by at most one in absolute value. Encoding the exponential **differences** from the 2011 construction literally could require exponentially many vertices. Durations would still need to be handled. New arcs also constrain the extension, and each new vertex contributes to the cost. This rules out the suggested direct counting argument. A different compact encoding remains conceivable.

The large constant in the direct reduction buys an explicit gap between consecutive independent-set scores. The [size analysis](../lean/three-partite/Quintic.lean) concerns asymptotics. Even the revised construction has 744,174,802,974,309,090,184 jobs on a single input vertex. The [one-edge example](../examples/quintic.md) shows how to check the construction without materializing those jobs.

### 4. Is a single special vertex enough? Is the factor 512 necessary?

Use the notation of §3 of the revised paper, with $W=TM$. A single special vertex fails for the universal cut inequality. The revised proof uses $16m$. The upper bound is verified in Lean. The lower-bound example below is a separate paper argument with an [integer regression test](../lean/three-partite/checks/cut_lower.py). It does not establish that the reduction itself fails with fewer specials.

#### A necessary linear lower bound for this inequality

Take an input consisting of the edge $\{0,1\}$ and $w-3$ isolates, for any integer $w\ge3$. Counting both endpoints gives $r=2+(w-3)=w-1$ vertices and $e=1$ edge. Thus $r+e=w$ and $n=5w$. The spaced graph has an edge $(1,4w)$. One copy $v$ of its edge point has coordinates $(q,j)=(128w+17,92)$. The $2W$ copies of $A_1$ have coordinates $(60,94)$.

Start with the canonical all-right order. Sinks appear in decreasing index order, with each ordinary block immediately before sink $j$, so the larger $j$ values appear earlier. Move only $v$ to just before the block $A_1$, when the remaining sinks have indices $1,\ldots,94$. This is feasible because $v$ requires only the first 92 sinks to follow it. The labels are unchanged. Let $H$ count ordinary vertices with $j>94$.

* Each special and each of the $H$ earlier ordinary vertices contributes two more units of pair excess with $v$, since the remaining sink prefix at $v$ increases from 92 to 94.
* The $A_1$ copies are the only vertices with $92<j\le94$, by the coordinate table. Their excess with $v$ drops from $128w-43$ each to zero. Copies at $j=92$ coincide with $v$ and contribute zero. Pairs with later vertices are unchanged.

Canonical cost and excess were equal, so after the move
$$
\text{cut cost}-\sum\delta=2W(128w-43)-2H-2K.
$$
Since $H\le m\le(30w+1)W$, validity for every extension requires $K\ge(98w-44)W$. In particular $K=1$ fails even for $w=3$. This family forces $K=\Omega(m)$ for this argument. The accompanying [exact integer check](../lean/three-partite/checks/cut_lower.py) compares all distinct blocks at five input sizes and checks both sides of the critical value of $K$.

#### A sufficient upper bound for this inequality

Each ordinary coordinate value appears at most $D=2W$ times. In each coordinate the four core offsets are distinct modulo 32 and disjoint from auxiliary offsets. A core value occurs at one site and its group has at most $2W$ copies. The entire auxiliary population has size at most $W$.

For an ordinary vertex $v$ and the defining special $Z$, set $d=\min(\delta(v,Z),a/2)$. The charging interval contains at most $d$ possible integer indices since all ordinary indices are at most $a/2$. At most $2Wd$ pairs are charged to $v$, each by at most $a/2$, so the total is at most $aWd$. Every special $Z'$ contributes at least $d$ to the excess with $v$. On the same side it contributes exactly the original excess. When the two specials straddle $v$, all sources precede $v$ and all sinks follow it, so either excess is at least $a/2$.

It follows that $K\ge aW$ suffices for this inequality. As $n\ge5$, $a=64n+132\le96n$ and $m\ge6nW$, we may take $K=16m$ here. This changes the constant, leaving the quintic exponent unchanged.

The revised binary program and proof use this value throughout. The [coordinate bound](../lean/three-partite/SmallFiber.lean), [cut inequality](../lean/three-partite/Cut.lean) and [joint theorem](../lean/three-partite/VerifiedReduction.lean) connect the new count to all three decisions. No claim of optimality is made for 16.

### 5. Why trust the height-two side?

Lemma 2 gives a direct proof independent of the earlier papers. Place isolates first, then sources in nondecreasing outdegree and sinks in nonincreasing indegree. Each arc costs one plus its number of intervening vertices. A triple with two arcs has a common source or sink and necessarily contributes one. By nesting, every intervening vertex in this ordering creates such a triple. The minimum is therefore $|A|+\sum_v\binom{\deg(v)}{2}$. This elementary argument is given in prose. The separate Lean audit concerns the 2012 reduction.

### 6. Can hard instances at height three approach fractional dimension two?

The question remains unresolved by these constructions. In the height-three family the three specific middle types and four boundary vertices in §5 force a seven-event obstruction, hence a lower bound of $7/3$. The proof uses the existence of these types, not just the height. A three-element chain has height three and dimension one. The [companion construction](Threshold.pdf) proves hardness in every range $2<\mathrm{fdim}(P)<c$ with fixed $c>2$ but allows height to grow. Neither argument proves that growing height is necessary or gives hardness at each individual fractional dimension.

### 7. What is the time exponent, and why is this a polynomial reduction?

[MachineTime.lean](../lean/three-partite/MachineTime.lean) proves the existence of uniform polynomial constants for the full program. The theorem does not give an evaluated degree. Its cost is the first halting time, including binary input and output on a machine with shared immutable subtrees. The quintic exponent concerns **vertex count** on sparse inputs. Two explicit matrices alone require $\Theta(N^2)$ entries.

After $t$ transitions only $O(t+1)$ nodes can have been allocated. A tape implementation can store each node with indices to its children, using $O(\log(t+2))$ bits per index, and scan that table to implement each elementary access. The simulation therefore has polynomial overhead. This argument, input validation and source hardness are outside Lean. The near-two paper has a separate arithmetic program and a separate [scope statement](Threshold.tex#L441-L447).

### 8. What is the reproducible version?

The [Lean snapshot at 3270247](https://github.com/hsimprovis/gamma-minla/tree/327024702eb937b5d464ad16b1e403b12ddc7bdb/lean/three-partite) contains the $16m$ program, the exact size identity, and the companion proof. The [paper directory](./) holds the current preprints. The older identifiers serve different purposes. [7a469bd](https://github.com/hsimprovis/gamma-minla/tree/7a469bd/lean/three-partite) records the previous $512m$ program. [07d98d7](https://github.com/hsimprovis/gamma-minla/blob/07d98d7/papers/Gamma-Scheduling-Preprint.pdf) identifies the prior preprint cited by the companion paper. Most of the subsequent added Lean files implement the separate near-two construction.

For the current combined revision see [GitHub Actions on main](https://github.com/hsimprovis/gamma-minla/actions/workflows/lean.yml?query=branch%3Amain). Check the commit on the run. The [workflow](../.github/workflows/lean.yml) builds both projects, checks dependencies of the main theorem and audits the axioms of named theorems in the three-partite project. [Local commands](../lean/three-partite/README.md) reproduce those checks.

## Disposition of the ten observations

| Observation | Revision or clarification |
| --- | --- |
| 1. Interval orders | §1.2 gives both directions and the permutation example. Lean verifies both statements. |
| 2. Relationship between the theorems | Theorem 1 supplies the arrangement reduction. Theorem 2 applies the degree identity and the known scheduling duality, plus the dimension certificates in §5. The unit-time identity holds up to an additive constant and fixes a special weight vector. |
| 3. Comparison with the 2011 result | §4.1 and question 2 distinguish the exact assumptions, number sizes and order restrictions. |
| 4. Missing sources and search scope | §§1 and 4 cite the earlier arrangement and scheduling literature. The [search note](literature-check.md) describes coverage and limitations through 2026. |
| 5. Recognizing the dimension range | Theorem 2 uses promises. A reduction producing only members of the promised class suffices for hardness. We do not rely on a dimension-recognition algorithm. |
| 6. Lean and version scope | The abstract and §6 identify the machine. Questions 7 and 8 distinguish the runtime, output size and snapshots. |
| 7. Earlier AI report | The [archived review](Independent-GPT-review.txt) concerns the superseded graph construction. It is historical context only. |
| 8. Corrections to the 2012 proof | §1.2 links the [sign and shift corrections](MinLA-2012-proof-audit.pdf). The new proof starts independently from Independent Set. An erratum would be a separate communication with the journal and coauthor. |
| 9. Structure and notation | Six named lemmas isolate the representation, height-two optimum, score gap, multiplicity bound, cut and realization, and boundary counts. §2 defines the labeling problem. The input scale and the extension-agreement bit now have separate symbols. |
| 10. Examples, exposition and strength | The [worked example](../examples/quintic.md) checks an actual compressed instance. §3 bounds each charge by $a/2$ and explains the two positions of specials. Lemma 3 spells out the middle implication. Theorem 1 caps the threshold at $N^3$ for strong NP-completeness. The README focuses on the research. |

Sampling gives useful tests, with limits. For example the reviewer’s numerical script checks $5$ through $2999$ and three larger values. The reviewer’s separate script `cut.py` asserts the bound only when the original sufficient condition holds. The Lean theorem quantifies over all valid inputs.
