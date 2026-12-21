#set document(title: "Directed minimum linear arrangement at height three")
#let ink = rgb("#152d42")
#let teal = rgb("#006563")
#let muted = rgb("#475e6d")
#set page(paper: "a4", margin: (x: 23mm, top: 25mm, bottom: 23mm),
  header: [#set text(font: "Segoe UI", size: 8pt, fill: muted)
    ARCHIVED GRAPH-ONLY PROOF  /  03 DECEMBER 2026 #h(1fr) #link("https://github.com/hsimprovis/gamma-minla/blob/main/papers/Gamma-Scheduling-Preprint.pdf")[CURRENT QUINTIC PROOF]
    #v(3pt)#line(length: 100%, stroke: .55pt + teal)],
  footer: [#line(length: 100%, stroke: .4pt + muted)
    #set text(font: "Segoe UI", size: 8pt, fill: muted)
    Directed minimum linear arrangement #h(1fr) #context counter(page).display()])
#set text(font: "Libertinus Serif", size: 11.65pt, fill: ink)
#set par(leading: .66em, spacing: .92em, justify: true)
#show math.equation.where(block: true): set block(above: .62em, below: .62em)
#let title(k, t) = [
  #text(font: "Segoe UI", size: 9pt, fill: teal, weight: "bold", k)
  #v(-3pt)
  #text(font: "Segoe UI", weight: "semibold", size: 21pt, t)
  #v(4pt)]
#let sub(t) = block(above: 14pt, below: 6pt, text(font: "Segoe UI", size: 12.5pt, weight: "semibold", fill: teal, t))
#let boxnote(t) = block(width: 100%, fill: rgb("#eaf4f2"), inset: 10pt, stroke: (left: 2pt + teal), t)
#show link: set text(fill: teal)
#set table(stroke: (x: none, y: .45pt + rgb("#b8cdce")), inset: 5pt)

#title("01   /   RESULT AND DEFINITIONS", [Directed minimum linear arrangement \ at height three])
#boxnote[*Theorem.* Given a loopless Γ-oriented graph of height at most three and an integer bound, deciding whether it has a valid arrangement of length at most the bound is NP-complete. Hardness holds even when every source points to every sink.]

This note gives an explicit reduction from Independent Set. The theorem `Gamma.Reduction.correct` proves in Lean that an input graph has an independent set of the requested size if and only if its constructed arrangement instance meets the cost bound.

#sub("Which arrangement problem?")
The out-neighborhoods of a Γ-oriented graph are linearly ordered by inclusion. A valid arrangement is a bijection $f$ onto consecutive integer positions with $f(u)<f(v)$ for every arc $u arrow.r v$. Its cost is
$ cal(L)(f) = sum_(u arrow.r v) (f(v) - f(u)). $
All arcs count, including the transitive ones. Height counts vertices on a longest directed path. The restriction to forward arcs matters throughout the proof. The bipartite case has a polynomial algorithm [1].

#sub("Two steps in the reduction")
First encode an undirected graph by points in the plane. Each point gets a binary label, left or right. Four locations per vertex encode membership in a subset. Additional points make it costly to choose two adjacent vertices. An explicit error bound turns this encoding into an exact decision reduction.

Then turn the points into middle vertices. Many copies of a single additional middle type force a cost penalty when a point is placed away from both its earliest source boundary and its latest sink boundary. Counting the vertices strictly inside each arc gives the link to binary labeling.

#sub("The intermediate problem")
Use an integer multiset of points $(x,y)$. An unordered pair interacts only if one point is strictly larger in both coordinates. Its cost is $abs(Delta y)$ for two left labels, $abs(Delta x)$ for two right labels, and zero for opposite labels. Let $E$ be the sum of these costs. A tie in either coordinate gives no interaction.

*Copies.* A minimum exists in which every group of identical copies has one label. With other labels fixed, copies have identical costs and no internal interactions. Give all copies the cheaper label and repeat for each group. This argument also applies to a specified group within a larger set of copies.

#pagebreak()
#title("02   /   INDEPENDENT SET TO POINTS", "Encoding the vertex choices")
Take any simple graph on $0, dots, n-1$, with $n >= 1$, edge set $F$ and target $0 <= k <= n$. Write each edge as $(i,j)$ with $i<j$. Independent Set is NP-complete by complementation from Clique [2]. Use the following integer parameters.
$ L = 1000(n+1)^4, quad U = (n+2)L, quad
  h_i = L/2 + L sum_((i,j) in F) (j-i), $
$ H = sum_i h_i, quad P = H + abs(F), quad M = 100(U+1)(P+1)^2(n+1). $
In the definition of $h_i$, the first endpoint is fixed at $i$. There are $P$ auxiliary points counting copies. The large multiplicity $M$ makes the vertex choices reliable.

#sub("Four locations per vertex")
Let the center for vertex $i$ be $c_i=(i L,(n-i)L)$. The table gives offsets from this center and the number of copies. All coordinates lie in $[0,U]$.
#table(columns: (1.25fr,1fr,1fr,1fr), align: (left,center,center,center),
  [*Location*], [*$x$ offset*], [*$y$ offset*], [*Copies*],
  [$B_i$], [2], [6], [$M$],
  [$D_i$], [4], [10], [$2M$],
  [$A_i$], [6], [2], [$2M$],
  [$C_i$], [8], [8], [$M$],
  [Local point], [5], [0], [$h_i$])
For each $(i,j) in F$ add one edge point at $(j L+5,(n-i)L+4)$. The local and edge points are auxiliary. Call the other four locations at each center the core.

Core locations from different centers never interact. Within a core the interacting pairs form the path $D_i, B_i, C_i, A_i$ in that order. In an optimum uniform on copies, each path is properly two-colored. Indeed, a monochromatic path edge costs at least $2M^2$. Properly coloring all paths leaves at most
$ 6n M U P + U P^2 < 2M^2 $
in total cost, by counting all pairs with an auxiliary endpoint. The inequality follows from the definition of $M$. Thus $A_i,B_i$ have one label and $C_i,D_i$ the other. Write $r_i=1$ when $A_i,B_i$ are right, and $r_i=0$ otherwise. Each label has $3M$ core copies at every center.

#sub("The local incentive")
Each local point interacts with just $A_i,C_i$ among all cores. Ignoring auxiliary pairs for now, its cheaper label costs $M min(4,3)=3M$ when $r_i=0$ and $M min(8,2)=2M$ when $r_i=1$. Thus all local points contribute $M sum_i h_i (3-r_i)$ after minimization.

#pagebreak()
#title("03   /   INDEPENDENT SET TO POINTS", "The cost of selecting adjacent vertices")
Fix a proper coloring $r$. For an edge $(i,j)$ write $d=j-i$. Its point is strictly above and to the right of $A_i$, of $B_j,D_j$, and of every core point at centers $i<t<j$. These are all its core interactions. This follows by comparing the offsets on page 2 at the two endpoints. At exterior centers one coordinate is larger and the other smaller.

#sub("An auxiliary calculation with bounded error")
Keep the interacting pairs fixed. For edge-to-core interactions only, replace the coordinate differences in their costs by $(j-t)L$ horizontally and $(t-i)L$ vertically at center $t$. Each cost changes by at most 10. Omit auxiliary-to-auxiliary pairs. For every coloring, the absolute error is at most
$ epsilon = 60 M n abs(F) + U P^2 < M L / 4. $
Indeed $abs(F) <= n^2$, $U P^2 < M$ and $60 n^3+1 < L/4$. This is a uniform bound, so it also applies after minimizing over auxiliary labels for any fixed $r$.

In this calculation, each edge point has interior cost $3M L binom(d,2)$ with either label, because there are $3M$ copies of each label at each interior center and both distance sums are $1+ dots +(d-1)$. With label right the endpoint cost is $2 M d L r_i$. With label left it is $M d L(1+r_j)$. The cheaper label therefore costs, at the endpoints,
$ M d L min(2r_i,1+r_j) = M d L r_i (1+r_j). $

#sub("The decision gap")
All auxiliary labels in the calculation can now be optimized separately. Put
$ C_0 = 3M ( H + L sum_((i,j) in F) binom(j-i,2) ). $
The linear terms from the edge points cancel the edge-dependent part of $h_i$. The resulting minimized cost for $r$ is
$ C_0 + M L sum_((i,j) in F) (j-i) r_i r_j - (M L)/2 sum_i r_i. $
If two selected vertices are adjacent, deselecting one removes at least $M L$ in penalties and gives up only $M L/2$ in reward. Hence the minimum of this expression is $C_0 - M L alpha/2$, where $alpha$ is the maximum independent set size. The true optimum is within $epsilon$ of that value, since a uniform proper optimum exists.

#boxnote[Set $b = C_0 - k M L/2 + M L/4$. Then $min E <= b$ if and only if $alpha >= k$. This is an integer threshold since $4$ divides $L$. It is nonnegative since $H >= n L/2$ and $k <= n$.]

#pagebreak()
#title("04   /   POINTS TO DIRECTED ARRANGEMENTS", "Counting the vertices inside each arc")
Put $a = U+2$. Replace each point $(x,y)$ by $(q,j)=(x+1,U+1-y)$. Then $1 <= q,j < a$, and an interacting pair has strictly opposite coordinate orders. Its left-left cost is $abs(Delta j)$ and its right-right cost is $abs(Delta q)$.

#sub("The graph")
For now take any multiset of $m >= 1$ such points. Use sources $S_1, dots, S_a$ and sinks $T_1, dots, T_a$, with every source pointing to every sink. Each point gives one ordinary middle vertex $v$, preceded by $S_1, dots, S_(q_v)$ and followed by $T_1, dots, T_(j_v)$. Add $K=m a$ special middles, each of type $(a,a)$, called $Z$ vertices. These are all the arcs.

The source out-neighborhoods decrease with their index and contain all sinks. Middle out-neighborhoods are sink prefixes and sink out-neighborhoods are empty. This proves the Γ condition. Height is exactly three, since arcs only go forward between layers and a source, a $Z$ and a sink form a path.

#sub("An arrangement-independent baseline")
Each arc contributes one plus the number of vertices strictly between its endpoints. Count triples consisting of the two endpoints and one such vertex, grouped by the number of middles among the three.

*No middles.* All sources precede all sinks. In their induced order the sum of lengths of the $a^2$ source-sink arcs is $a^3$. This class contributes $a^3-a^2$ triples.

*One middle.* Each $Z$ is inside $a^2$ source-sink arcs. On arcs incident to $Z$, the intervening sources and sinks give $2 binom(a,2)$ more triples. For an ordinary middle the number is between $0$ and $5a^2$. It is inside at most $a^2$ source-sink arcs and has at most $2a$ incident arcs, each with at most $2a$ intervening sources or sinks.

*Two middles.* For $v$ earlier than $u$, count predecessors of $u$ before $v$ plus successors of $v$ after $u$. Common predecessors and successors are always included. This gives the lower bound
$ p(v,u)=min(q_v,q_u)+min(j_v,j_u). $
Two special middles attain it. Three middles cannot form a counted triple. With $e$ the number of arcs, the baseline is
$ C=e+a^3-a^2+K(2a^2-a)+sum_({v,u}) p(v,u), $
where the sum is over unordered pairs of distinct middle vertices, including all special vertices. Multiplicities count throughout.

#pagebreak()
#title("05   /   POINTS TO DIRECTED ARRANGEMENTS", "Recovering labels and amplifying the gap")
Let $s_v$ count sources before an ordinary middle $v$, and $t_v$ sinks after it. Feasibility gives $s_v >= q_v$ and $t_v >= j_v$. Call $v$ left if $s_v=q_v$, right if $t_v=j_v$, and free otherwise. A left middle precedes some source, hence all sinks and all $Z$. A right middle follows some sink, hence all sources and all $Z$. The two cases are disjoint.

#sub("A lower bound for every valid arrangement")
For a pair $v,Z$ the excess over $p(v,Z)$ is $s_v-q_v$ when $v$ comes first and $t_v-j_v$ otherwise. Thus a free vertex incurs at least $K$ excess across its special pairs, even if the special vertices appear in separate groups.

For two left middles with $v$ earlier than $u$, necessarily $q_v <= q_u$. The sources before $v$ are exactly its predecessor prefix and all sinks follow $u$. The count is $q_v+j_v$, giving excess $max(0,j_v-j_u)$. This is the left-left cost when $q_v<q_u$ and is nonnegative in a tie.

For two right middles with $v$ earlier, $j_v >= j_u$. The count is $q_u+j_u$, giving excess $max(0,q_u-q_v)$. This is the right-right cost when $j_v>j_u$ and is nonnegative in a tie. For a mixed pair the two relevant outer sets are exactly the earlier predecessor prefix and the later successor prefix, so the count is $p(v,u)$.

Assign free vertices either label. All point costs incident to any one free vertex sum to at most $m a=K$. Its special pairs cover this amount. The arrangement therefore costs at least $C+E$ for the resulting labels.

#sub("An upper bound for every labeling")
Start with sources in increasing index order, then all $Z$, then sinks in decreasing index order. Insert left vertices just after $S_q$, ordered by increasing $j$ for equal $q$. Insert right vertices just before $T_j$, ordered by decreasing $q$ for equal $j$. This is valid and all pair bounds are attained, including ties. Only the one-middle triples for ordinary points remain unaccounted for. Hence
$ C + min E <= "OPT" <= C + min E + 5m a^2. $

#sub("An exact decision threshold")
Before building the graph, replicate each original point $D=5m_0 a^2+1$ times, where $m_0=6n M+P$. Then $m=D m_0$ and the minimum energy scales by $D^2$, by the copies argument on page 1. Compute $C$ with these new multiplicities.
#boxnote[The final bound is $C+D^2 b+5m a^2$. Since $D^2>5m a^2$, an original point optimum of at least $b+1$ exceeds this bound after transfer. An optimum of at most $b$ meets it.]

#pagebreak()
#title("06   /   COMPLEXITY AND CHECKED RESULTS", "What the proof establishes")
#sub("Size and verification")
For the explicit input graph, $L=O(n^4)$, $a=O(n^5)$, $P=O(n^7)$ and $M=O(n^(20))$. Hence $m_0=O(n^(21))$, $D=O(n^(31))$, $m=O(n^(52))$ and $K=O(n^(57))$. The graph has $2a+m+K$ vertices. Even constructing its full adjacency matrix and summing the baseline over all pairs takes polynomial time. The large exponents make this a theoretical reduction.

The two threshold equivalences give NP-hardness. Testing nesting and height, then checking a proposed permutation, its forward arcs and its cost takes polynomial time. Thus the decision problem is NP-complete at height three and in the general Γ class. A polynomial-time exact optimizer for either would imply $"P"="NP"$. The construction uses many sources and leaves the exact complexity with only two sources undecided.

#sub("A separate result with exactly two sources")
Take sources 0 and 1, middles 2 through 10, and sinks 11 through 14. Both sources point to all sinks. Only 0 points to middles 2 through 6. Both point to 7 through 10. Each middle points to a prefix of the sink list. In order of middle ID the prefix sizes are
$ (1,2,2,2,4) quad "and" quad (1,1,1,2). $
An optimal order is $(0,2,6,1,13,14,7,8,9,10,3,4,5,11,12)$, with cost *226*. Only the middles of degrees 1 and 4 go between the sources. Requiring a prefix or suffix in degree order gives minimum *227*, even allowing arbitrary tie breaking and either source order.

Lean proves these minima and refutes the universal conjecture. It checks a table of lower bounds by Bellman inequalities, proves that arc lengths equal the sum of prefix cut sizes, and checks orders attaining both bounds. No trust in the table generator is required.

#sub("Scope of the Lean project")
For every nonempty finite input graph and $0 <= k <= n$, Lean checks both directions of the reduction in `Complete.lean`. The implementation emits the full adjacency matrix and threshold with a degree-114 bound on charged word operations. Lean also bounds the numerical threshold and construction parameters. Certificate verification takes at most $300(n+1)^4$ word operations on an $n$-vertex graph. The NP-completeness conclusion uses the usual bit-level simulation and Independent Set [2].

#sub("References")
#set text(size: 10pt)
[1] H. E. Sargsyan. #link("https://doi.org/10.46991/PYSUA.2014.48.1.048")[On a recursive approach to the solution of MINLA problem]. Proceedings of Yerevan State University, Physical and Mathematical Sciences 48 (2014), 48–50.

[2] R. M. Karp. #link("https://doi.org/10.1007/978-1-4684-2001-2_9")[Reducibility among combinatorial problems]. Complexity of Computer Computations (1972), 85–103.
