# One edge, two targets

Take the edge $\{0,1\}$ on two vertices. Its largest independent set has size one. The quintic reduction produces the **same graph** for both targets. Only the thresholds change.

| Original target $k_0$ | Prepared target $k$ | Arrangement threshold $C$ | Answer |
| ---: | ---: | ---: | --- |
| 1 | 13 | `12704965909671892990586275900378821759194086870080` | YES |
| 2 | 14 | `12704965909671892989318625300150592357697383664704` | NO |

## From one edge to 15 sites

With $r=2$ and $e=1$, [preparation](../lean/three-partite/SpacedSource.lean) uses five bands of width $r+e=3$. It makes the path $0,6,12,1$ and leaves the other 11 vertices isolated. Thus $n=15$, $k=k_0+12$ and $u=\lfloor n/16\rfloor+1=1$. Write the prepared edges in order as $E=((0,6),(1,12),(6,12))$.

The score of a subset $S$ is its size minus twice the sum of spans $j-i$ of edges inside $S$. Removing an endpoint of an internal edge strictly improves the score. The path contributes at most two independent vertices, so the maximum score is **13**, attained by taking every vertex except 1 and 6.

## The compressed graph

The [block formulas](../lean/three-partite/SmallData.lean) give $U=32(n+2)=544$, $A=2(U+2)=1092$, $T=2^{26}(n+1)=2^{30}$ and $M=2^{24}(n+1)^3=2^{36}$. Our $A$ is the paper’s $a=64n+132$, and $M$ is the normalized core mass. Each block $(q,j,z)$ has $z$ copies. Each copy receives arcs from sources 1 through $q$ and sends arcs to sinks 1 through $j$. Every source also points to every sink.

For each site $i=0,\ldots,14$, use $q=32i+1+x$ and $j=32i+65-y$. Read the six columns from left to right.

| | B | D | A | C | Local | Bonus |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $x$ | 2 | 4 | 27 | 30 | 25 | 25 |
| $y$ | 7 | 11 | 3 | 9 | 0 | 2 |
| $z/T$ | $M$ | $2M$ | $2M$ | $M$ | $h_i$ | $g_i$ |
| Site in $S$ | R | L | R | L | R | R |
| Site outside $S$ | L | R | L | R | R | L |

Here $h_0=h_6=208$, $h_1=368$ and all other $h_i=16$. In site order the bonus vector is

$$
g=(33,62,18,18,18,18,47,18,18,18,18,18,10,0,0).
$$

Each edge $(i,j)$ adds a block $(32j+17,32i+60,T)$. Give these three blocks labels L, R, R in the order of $E$. This accounts for 93 ordinary blocks, including two empty bonus blocks. Add one special block $(A,A,K)$.

| Quantity | Formula | Exact value |
| --- | --- | ---: |
| Ordinary middles $m$ | $T(6nM+976+314+3)$ | `6640827867923786760192` |
| Special middles $K$ | $16m$ | `106253245886780588163072` |
| Vertices $N$ | $2A+17m$ | `112894073754704374925448` |
| Arcs | $A^2+\sum (q+j)z$ over all blocks | `235525814772799708958175760` |

## Checking the two decisions

For each inverted pair of ordinary blocks, $(q-q')(j-j')<0$, multiply the normalized masses $z/T$ and $z'/T$. Multiply again by $|j-j'|$ for two L labels, $|q-q'|$ for two R labels and zero for opposite labels. The sum is **943655854808622**.

The [score formula](../lean/three-partite/SmallScore.lean) gives model energy $M(13940-16s)$ at score $s$. The constant is $5\cdot976+2\cdot314+8432$, where each edge of span $d$ contributes $48d(d-1)+10d+14$ to the final term. At score 13 the model energy is 943655854538752. Restoring pairs of auxiliary points adds 269870, giving the full labeling cost above. The three spans are 6, 11 and 6.

The normalized midpoint is $b_k=M(13940-16k+8)$. To recover either threshold $C$, add $T^2 b_k$ to the [baseline plus reserve](../lean/three-partite/SmallComplete.lean) of `12704965909671891901991322954386823223900209253440`.

**YES at 13.** Place sources in increasing order, inserting each L block immediately after source $q$ and breaking ties by increasing $j$. Place all special copies next. Finish with sinks in decreasing order, inserting each R block immediately before sink $j$ and breaking ties by decreasing $q$. The sum of arc lengths is

```text
12704965909671892989957456763465596281181509094464
```

This leaves `628819136913225478012577775616` units of slack. A run of $z$ copies starting at position $p$ has position sum $z(2p+z-1)/2$, so the length can be checked without expanding the graph.

**NO at 14.** By [transfer_bounds](../lean/three-partite/SmallComplete.lean), an accepted arrangement would yield a point labeling of energy at most $b_{14}$. The [lower bound](../lean/three-partite/SmallEstimate.lean) then gives a score whose model energy is at most $b_{14}+544(976+314+3)\cdot3$. Even the best score, 13, has model energy $b_{14}+8M$, and $8M>2110176$. This excludes every arrangement.

For [both scheduling decisions](../lean/three-partite/VerifiedReduction.lean), add $N^2(N+1)/2$ to the arrangement threshold. Both thresholds are below $N^3$ before this addition, so the cap is inactive. With no idle time, the same addition converts the displayed length to the scheduling objective. Use the witness order for unit processing times and its reversal on the dual order for unit weights.

## Reproduce the numbers

From the repository root, run Python 3.10 or newer.

```sh
python lean/three-partite/checks/quintic_example.py
```

The [checker](../lean/three-partite/checks/quintic_example.py) enumerates all $2^{15}$ subsets, reads the blocks and thresholds from [direct.reference](../lean/three-partite/checks/direct.py), checks the labeling and sums the actual arc lengths. It prints the two scheduling thresholds as well. The separate `direct.py` check compares these inputs and other small cases with the executable Lean construction.
