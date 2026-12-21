#set document(title: "Minimum linear arrangement of 3-partite Γ-oriented graphs")
#set page(paper: "a4", margin: (x: 26mm, top: 22mm, bottom: 23mm),
  header: context { set text(size: 9pt, style: "italic"); [Archived graph-only proof #h(1fr) #link("https://github.com/hsimprovis/gamma-minla/blob/main/papers/Gamma-Scheduling-Preprint.pdf")[Current quintic proof] #h(12pt) #counter(page).display()] })
#set text(font: "Libertinus Serif", size: 12pt, lang: "en")
#set par(justify: true, leading: .63em, spacing: .82em)
#set math.equation(numbering: "(1)")
#show math.equation.where(block: true): set block(above: .52em, below: .52em)
#let unnum(body) = { set math.equation(numbering: none); body }
#let section(body) = block(above: 1em, below: .45em, sticky: true, text(weight: "bold", size: 13pt, body))
#let small(body) = text(size: 10pt, body)
#let doi(id) = link("https://doi.org/" + id)[doi: #id]
#let gap = h(.35em)

#align(center, text(size: 18pt, weight: "bold")[Minimum linear arrangement of \
3-partite Γ-oriented graphs])
#v(3pt)
#block(inset: (x: 8mm))[
*Abstract.* We prove that minimum linear arrangement is NP-complete on 3-partite Γ-oriented graphs. An arrangement must respect the orientation, and every arc contributes its length. We reduce Independent Set to this problem by representing vertex choices as binary labels on points and then realizing the labels by positions in a three-layer graph. The constructed graphs have height exactly three, and every source points to every sink.

*Keywords.* Minimum linear arrangement, Γ-oriented graph, interval order, NP-completeness.
]

#section[Introduction]
Minimum linear arrangement on transitively oriented bipartite graphs is NP-complete [1]. Rafayelyan [2] gave a polynomial algorithm and optimum cost formula for the bipartite Γ-oriented case. Sargsyan [3] subsequently gave a recursive proof. We prove that allowing a third part already gives NP-completeness. The reduction in [1] encodes an edge by a vertex adjacent to its two endpoints. Such endpoint pairs can be incomparable under inclusion. Here we encode adjacency by a cost on pairs of middle vertices whose out-neighborhoods remain nested.

For a finite loopless oriented graph $G=(V,A)$, write $N^+(v)= {w : (v,w) in A}$. The graph is *Γ-oriented* if its out-neighborhoods are linearly ordered by inclusion. Every arc $u arrow.r v$ then satisfies $N^+(v) subset.eq N^+(u)$, since $v in N^+(u)$ and $v in.not N^+(v)$. Thus the orientation is transitive and acyclic. It defines a strict partial order with nested strict successor sets, also called an interval order [4].

For a poset having at least one comparable pair, dividing the total arc length by the number of comparable pairs gives its average relational distance. Brightwell and Patel [5] give a polynomial algorithm for maximizing that quantity. Bier and Zaguia [6] give a sharp lower bound for acyclic orderings, with equality characterized by posets of dimension at most two. Here we minimize over linear extensions of interval orders.

Height counts vertices on a longest directed path. Transitivity makes every directed path a clique in the underlying graph. Conversely, two vertices at the same longest-path depth are nonadjacent. Hence a Γ-oriented graph is 3-partite precisely when its height is at most three.

*Problem. Independent Set.* \
_Condition._ A simple undirected graph $G_0$ with vertex set ${0,dots,n-1}$, $n>=1$, and an integer $0<=k<=n$. \
_Question._ Is there a set of at least $k$ vertices containing no edge of $G_0$?

*Problem. Minimum linear arrangement on 3-partite Γ-oriented graphs.* \
_Condition._ A 3-partite Γ-oriented graph $G=(V,A)$ and an integer $C$. \
_Question._ Is there a bijection $f:V arrow.r {1,dots,abs(V)}$ such that
$ f(u)<f(v) quad "for every" (u,v) in A, $ <forward-arc>
$ cal(L)(f)=sum_((u,v) in A)(f(v)-f(u)) <= C? $ <cost>

#pagebreak()
#section[Two Γ-oriented completions]
@examples illustrates the neighborhood condition before we construct the reduction. In the chain, transitivity forces the arc $0 arrow.r 2$, and the unique valid arrangement has length $1+1+2=4$. In the square, orient both paths from $0$ to $2$ and add the same arc. The out-neighborhoods are then $nothing subset {2} subset {1,2,3}$, with vertices $1$ and $3$ sharing the middle set. Both valid orders have length $9$. Deleting the added arc leaves an arrangement of the original square of length $6$. The examples show how nesting constrains an orientation. In the reduction below, even a small input graph gives rise to many middle vertices.

#align(center)[#figure(image(bytes("<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"600\" height=\"225\" viewBox=\"0 0 600 225\"><text x=\"167\" y=\"14\" text-anchor=\"middle\" fill=\"#26343b\" font-family=\"Libertinus Serif, Times New Roman, serif\" font-size=\"15\" font-weight=\"bold\">Undirected graph</text><text x=\"444\" y=\"14\" text-anchor=\"middle\" fill=\"#26343b\" font-family=\"Libertinus Serif, Times New Roman, serif\" font-size=\"15\" font-weight=\"bold\">Γ-oriented completion</text><text x=\"22\" y=\"57\" text-anchor=\"middle\" fill=\"#26343b\" font-family=\"Libertinus Serif, Times New Roman, serif\" font-size=\"14\" font-weight=\"normal\">(a)</text><text x=\"22\" y=\"162\" text-anchor=\"middle\" fill=\"#26343b\" font-family=\"Libertinus Serif, Times New Roman, serif\" font-size=\"14\" font-weight=\"normal\">(b)</text><line x1=\"111\" y1=\"53\" x2=\"155\" y2=\"53\" stroke=\"#26343b\" stroke-width=\"1.6\" /><line x1=\"179\" y1=\"53\" x2=\"223\" y2=\"53\" stroke=\"#26343b\" stroke-width=\"1.6\" /><circle cx=\"99\" cy=\"53\" r=\"11\" fill=\"white\" stroke=\"#26343b\" stroke-width=\"1.3\"/><text x=\"99\" y=\"58\" text-anchor=\"middle\" fill=\"#26343b\" font-family=\"Libertinus Serif, Times New Roman, serif\" font-size=\"16\" font-weight=\"normal\">0</text><circle cx=\"167\" cy=\"53\" r=\"11\" fill=\"white\" stroke=\"#26343b\" stroke-width=\"1.3\"/><text x=\"167\" y=\"58\" text-anchor=\"middle\" fill=\"#26343b\" font-family=\"Libertinus Serif, Times New Roman, serif\" font-size=\"16\" font-weight=\"normal\">1</text><circle cx=\"235\" cy=\"53\" r=\"11\" fill=\"white\" stroke=\"#26343b\" stroke-width=\"1.3\"/><text x=\"235\" y=\"58\" text-anchor=\"middle\" fill=\"#26343b\" font-family=\"Libertinus Serif, Times New Roman, serif\" font-size=\"16\" font-weight=\"normal\">2</text><line x1=\"157.28069454148374\" y1=\"123.03811774582212\" x2=\"118.71930545851626\" y2=\"150.96188225417788\" stroke=\"#26343b\" stroke-width=\"1.6\" /><line x1=\"118.71930545851626\" y1=\"165.03811774582212\" x2=\"157.28069454148374\" y2=\"192.96188225417788\" stroke=\"#26343b\" stroke-width=\"1.6\" /><line x1=\"176.71930545851626\" y1=\"123.03811774582212\" x2=\"215.28069454148374\" y2=\"150.96188225417788\" stroke=\"#26343b\" stroke-width=\"1.6\" /><line x1=\"215.28069454148374\" y1=\"165.03811774582212\" x2=\"176.71930545851626\" y2=\"192.96188225417788\" stroke=\"#26343b\" stroke-width=\"1.6\" /><circle cx=\"167\" cy=\"116\" r=\"11\" fill=\"white\" stroke=\"#26343b\" stroke-width=\"1.3\"/><text x=\"167\" y=\"121\" text-anchor=\"middle\" fill=\"#26343b\" font-family=\"Libertinus Serif, Times New Roman, serif\" font-size=\"16\" font-weight=\"normal\">0</text><circle cx=\"109\" cy=\"158\" r=\"11\" fill=\"white\" stroke=\"#26343b\" stroke-width=\"1.3\"/><text x=\"109\" y=\"163\" text-anchor=\"middle\" fill=\"#26343b\" font-family=\"Libertinus Serif, Times New Roman, serif\" font-size=\"16\" font-weight=\"normal\">1</text><circle cx=\"167\" cy=\"200\" r=\"11\" fill=\"white\" stroke=\"#26343b\" stroke-width=\"1.3\"/><text x=\"167\" y=\"205\" text-anchor=\"middle\" fill=\"#26343b\" font-family=\"Libertinus Serif, Times New Roman, serif\" font-size=\"16\" font-weight=\"normal\">2</text><circle cx=\"225\" cy=\"158\" r=\"11\" fill=\"white\" stroke=\"#26343b\" stroke-width=\"1.3\"/><text x=\"225\" y=\"163\" text-anchor=\"middle\" fill=\"#26343b\" font-family=\"Libertinus Serif, Times New Roman, serif\" font-size=\"16\" font-weight=\"normal\">3</text><line x1=\"388\" y1=\"53\" x2=\"432\" y2=\"53\" stroke=\"#26343b\" stroke-width=\"1.6\" /><polygon fill=\"#26343b\" points=\"432,53 424,49.6 424,56.4\"/><line x1=\"456\" y1=\"53\" x2=\"500\" y2=\"53\" stroke=\"#26343b\" stroke-width=\"1.6\" /><polygon fill=\"#26343b\" points=\"500,53 492,49.6 492,56.4\"/><path d=\"M 384,62 C 408,94 476,96 505,63\" fill=\"none\" stroke=\"#12655f\" stroke-width=\"1.6\" stroke-dasharray=\"5 3\"/><polygon fill=\"#12655f\" points=\"505,63 497.165122483441,66.76492952132149 502.2730437929001,71.25370885387652\"/><circle cx=\"376\" cy=\"53\" r=\"11\" fill=\"white\" stroke=\"#26343b\" stroke-width=\"1.3\"/><text x=\"376\" y=\"58\" text-anchor=\"middle\" fill=\"#26343b\" font-family=\"Libertinus Serif, Times New Roman, serif\" font-size=\"16\" font-weight=\"normal\">0</text><circle cx=\"444\" cy=\"53\" r=\"11\" fill=\"white\" stroke=\"#26343b\" stroke-width=\"1.3\"/><text x=\"444\" y=\"58\" text-anchor=\"middle\" fill=\"#26343b\" font-family=\"Libertinus Serif, Times New Roman, serif\" font-size=\"16\" font-weight=\"normal\">1</text><circle cx=\"512\" cy=\"53\" r=\"11\" fill=\"white\" stroke=\"#26343b\" stroke-width=\"1.3\"/><text x=\"512\" y=\"58\" text-anchor=\"middle\" fill=\"#26343b\" font-family=\"Libertinus Serif, Times New Roman, serif\" font-size=\"16\" font-weight=\"normal\">2</text><line x1=\"434.28069454148374\" y1=\"123.03811774582212\" x2=\"395.71930545851626\" y2=\"150.96188225417788\" stroke=\"#26343b\" stroke-width=\"1.6\" /><polygon fill=\"#26343b\" points=\"395.71930545851626,150.96188225417788 404.1929757921767,149.0236069702094 400.2047090695442,143.51600054371687\"/><line x1=\"395.71930545851626\" y1=\"165.03811774582212\" x2=\"434.28069454148374\" y2=\"192.96188225417788\" stroke=\"#26343b\" stroke-width=\"1.6\" /><polygon fill=\"#26343b\" points=\"434.28069454148374,192.96188225417788 429.7952909304558,185.51600054371687 425.8070242078233,191.0236069702094\"/><line x1=\"453.71930545851626\" y1=\"123.03811774582212\" x2=\"492.28069454148374\" y2=\"150.96188225417788\" stroke=\"#26343b\" stroke-width=\"1.6\" /><polygon fill=\"#26343b\" points=\"492.28069454148374,150.96188225417788 487.7952909304558,143.51600054371687 483.8070242078233,149.0236069702094\"/><line x1=\"492.28069454148374\" y1=\"165.03811774582212\" x2=\"453.71930545851626\" y2=\"192.96188225417788\" stroke=\"#26343b\" stroke-width=\"1.6\" /><polygon fill=\"#26343b\" points=\"453.71930545851626,192.96188225417788 462.1929757921767,191.0236069702094 458.2047090695442,185.51600054371687\"/><line x1=\"444\" y1=\"128\" x2=\"444\" y2=\"188\" stroke=\"#12655f\" stroke-width=\"1.6\" stroke-dasharray=\"5 3\"/><polygon fill=\"#12655f\" points=\"444,188 447.4,180 440.6,180\"/><circle cx=\"444\" cy=\"116\" r=\"11\" fill=\"white\" stroke=\"#26343b\" stroke-width=\"1.3\"/><text x=\"444\" y=\"121\" text-anchor=\"middle\" fill=\"#26343b\" font-family=\"Libertinus Serif, Times New Roman, serif\" font-size=\"16\" font-weight=\"normal\">0</text><circle cx=\"386\" cy=\"158\" r=\"11\" fill=\"white\" stroke=\"#26343b\" stroke-width=\"1.3\"/><text x=\"386\" y=\"163\" text-anchor=\"middle\" fill=\"#26343b\" font-family=\"Libertinus Serif, Times New Roman, serif\" font-size=\"16\" font-weight=\"normal\">1</text><circle cx=\"444\" cy=\"200\" r=\"11\" fill=\"white\" stroke=\"#26343b\" stroke-width=\"1.3\"/><text x=\"444\" y=\"205\" text-anchor=\"middle\" fill=\"#26343b\" font-family=\"Libertinus Serif, Times New Roman, serif\" font-size=\"16\" font-weight=\"normal\">2</text><circle cx=\"502\" cy=\"158\" r=\"11\" fill=\"white\" stroke=\"#26343b\" stroke-width=\"1.3\"/><text x=\"502\" y=\"163\" text-anchor=\"middle\" fill=\"#26343b\" font-family=\"Libertinus Serif, Times New Roman, serif\" font-size=\"16\" font-weight=\"normal\">3</text></svg>"), width: 96%, alt: "Chain and four-cycle before and after orientation. Added arcs from 0 to 2 are dashed."), caption: [An undirected chain (a) and four-cycle (b), with their Γ-oriented completions. Solid lines are original edges. Dashed arrows are added transitive arcs.]) <examples>]

#section[The complexity of the arrangement problem]
*Theorem.* _Independent Set reduces in polynomial time to minimum linear arrangement on 3-partite Γ-oriented graphs. The latter decision problem is NP-complete even on graphs of height exactly three in which every source points to every sink._

_Proof._ Let $(G_0,k)$ be an instance of Independent Set and let $F$ be its edge set, writing $(i,j) in F$ with $i<j$. Independent Set is NP-complete by complementation from Clique [7]. We construct a graph $G$ and a bound $C$ and prove both implications.

*Construction of the points.* A point has two integer coordinates and receives a left or right label. An unordered pair interacts when one point is strictly larger than the other in both coordinates. For an interacting pair the cost is $abs(Delta y)$ if both labels are left, $abs(Delta x)$ if both are right, and zero otherwise. All other pairs have cost zero. Denote the sum of pair costs by $E$.

Put
#unnum[$ L=1000(n+1)^4, quad U=(n+2)L, quad
  h_i=L/2+L sum_(j:(i,j) in F)(j-i), $]
#unnum[$ H=sum_i h_i, quad P=H+abs(F), quad M=100(U+1)(P+1)^2(n+1). $]
At the center $c_i=(i L,(n-i)L)$ place the five groups in @sites. For each edge $(i,j)$ add one point at $(j L+5,(n-i)L+4)$. The first four groups at a center are its _core_. The local and edge points give $P$ auxiliary copies. All coordinates belong to $[0,U]$. There are $m_0=6n M+P$ points in total, counting copies.

#figure(
  table(columns: (auto,auto,auto,auto,auto,auto), align: center, inset: (x: 8pt,y: 3pt), stroke: none,
    table.hline(stroke: .6pt),
    [Group], [$B_i$], [$D_i$], [$A_i$], [$C_i$], [Local],
    table.hline(stroke: .35pt),
    [Offset from $c_i$], [$(2,6)$], [$(4,10)$], [$(6,2)$], [$(8,8)$], [$(5,0)$],
    [Copies], [$M$], [$2M$], [$2M$], [$M$], [$h_i$],
    table.hline(stroke: .6pt)),
  caption: [Point groups representing input vertex $i$.]) <sites>

*Construction of the graph and bound.* Set $a=U+2$ and replace each point by the pair $(q,j)=(x+1,U+1-y)$. Thus $1<=q,j<a$. Interactions now occur exactly when the two coordinates have strictly opposite orders. The charges for equal left and equal right labels become $abs(Delta j)$ and $abs(Delta q)$, respectively. Make $D=5m_0 a^2+1$ copies of each point, giving $m=D m_0$ ordinary middle vertices.

Take sources $S_1,dots,S_a$ and sinks $T_1,dots,T_a$. Include every arc $S_i arrow.r T_j$. Each ordinary middle vertex $v$ of type $(q_v,j_v)$ has as predecessors exactly $S_1,dots,S_(q_v)$ and as successors exactly $T_1,dots,T_(j_v)$. Add $K=m a$ special middle vertices of type $(a,a)$, denoted by $Z$. These prescriptions give all arcs. Source out-neighborhoods decrease with the source index and contain every sink. Middle out-neighborhoods are sink prefixes, and sink out-neighborhoods are empty. Hence $G$ is Γ-oriented. The three layers are independent, and the path $S_1 arrow.r Z arrow.r T_1$ proves that the height is exactly three.

For distinct middle vertices put $p(v,u)=min(q_v,q_u)+min(j_v,j_u)$. With $e$ the number of arcs, define
$ B=e+a^3-a^2+K(2a^2-a)+sum_({v,u})p(v,u), $ <baseline>
summing once over each unordered pair of distinct ordinary or special middle vertices. Define the two thresholds by
#unnum[$ C_0=3M (H+L sum_((i,j) in F) binom(j-i,2)), $]
$ b=C_0-k M L/2+M L/4, quad C=B+D^2 b+5m a^2. $ <limits>
Since $4$ divides $L$, $b$ is integral. It is nonnegative since $H>=n L/2$ and $k<=n$.

*Cost of encoding a subset.* Write $E_0$ for the minimum energy before replication. An optimal labeling can be chosen uniform at each group of identical points. With other groups fixed, each copy faces the same two costs, and identical copies do not interact. Giving the whole group its cheaper label cannot increase the energy. Repeating this argument makes every group uniform.

Core points from different centers do not interact. Within one center the interacting pairs form the path $D_i,B_i,C_i,A_i$. In a uniform labeling, a monochromatic edge of this path costs at least $2M^2$. Properly coloring every core path leaves only pairs with an auxiliary endpoint, of total cost at most $6n M U P+U P^2<2M^2$ by the choice of $M$. Hence a uniform minimum properly colors every core. Put $r_i=1$ if $A_i,B_i$ are right, and $r_i=0$ if they are left. Vertices $C_i,D_i$ take the opposite label. Each label occurs on $3M$ core copies at each center.

Fix such a vector $r$. We compute an approximate energy by omitting auxiliary-to-auxiliary pairs. For edge-to-core interactions only, keep the interacting pairs fixed and replace the horizontal and vertical distances from the point for edge $(i,j)$ to center $t$ by $(j-t)L$ and $(t-i)L$. Each changed distance differs by at most $10$. For every labeling the absolute error is bounded by
$ epsilon=60M n abs(F)+U P^2 < M L/4. $ <err>
Indeed there are at most $6n M$ core copies per edge point, $U P^2<M$, and $60n^3+1<L/4$. The bound also holds after minimizing over auxiliary labels for a fixed $r$.

A local point at $i$ interacts only with $A_i,C_i$ among the cores. Its cheaper label costs $M min(4,3)=3M$ for $r_i=0$ and $M min(8,2)=2M$ for $r_i=1$. For an edge $(i,j)$ of span $d=j-i$, comparison of the offsets in @sites shows that its edge point interacts with $A_i$  at the first endpoint, with $B_j,D_j$ at the second, and with all core points at each $i<t<j$. Exterior centers have their two coordinates ordered in opposite directions relative to the edge point. Each interior center supplies $3M$ copies of either label. For either choice of the edge label their combined rounded cost is $3M L binom(d,2)$. At the endpoints the right choice costs $2M d L r_i$ and the left choice costs $M d L(1+r_j)$. The cheaper of these costs equals $M d L r_i (1+r_j)$.

The auxiliary labels can be minimized separately in this calculation. The edge term linear in $r_i$ cancels the edge-dependent part of $h_i$. The minimized approximate energy for $r$ is therefore
$ Q(r)=C_0+M L sum_((i,j) in F)(j-i) r_i r_j - (M L)/2 sum_i r_i. $ <score>
Selecting adjacent vertices incurs at least $M L$ on their edge. Deselecting one removes this penalty at the cost of losing $M L/2$ in reward. Repeating until the selected set is independent strictly decreases $Q$ at each step. On an independent set $I$ the value is $C_0-M L abs(I)/2$. If $alpha$ is the maximum independent set size, uniform proper optimality and @err now give
$ abs(E_0-(C_0-M L alpha/2)) <= epsilon < M L/4. $ <pbound>

*Counting arc lengths.* Every arc contributes one plus the number of vertices strictly between its endpoints. Count the latter contributions as triples and group them according to how many of the three vertices are middles.

With no middle vertices, all sources precede all sinks. In the order induced on these $2a$ vertices the $a^2$ source-to-sink lengths sum to $a^3$, giving $a^3-a^2$ triples. With one special middle $Z$, there are $a^2$ source-to-sink arcs containing $Z$ and $2 binom(a,2)$ triples on arcs incident to $Z$. An ordinary middle lies in at most $a^2$ source-to-sink arcs and has at most $2a$ incident arcs with at most $2a$ boundary vertices inside each. Its one-middle contribution lies between $0$ and $5a^2$.

With two middles $v$ before $u$, the count is the number of source predecessors of $u$ before $v$ plus the number of sink successors of $v$ after $u$. The shared predecessor and successor prefixes always contribute $p(v,u)$. Two special middles give equality. Three middles cannot form a counted triple. Thus @baseline accounts for all unavoidable contributions used below. For each ordinary pair we will also count the energy of its labels.

*Forward implication.* Assume $G_0$ has an independent set of size at least $k$. By @pbound and @limits, $E_0<=b$. Take a labeling realizing $E_0$ and give each of its $D$ copies the same label. Its energy is $D^2 E_0$, since every interacting pair has $D^2$ copies.

Begin with sources in increasing index order, followed by all special middles and then the sinks in decreasing index order. Place each left middle in the gap after $S_(q_v)$, in increasing order of $j_v$ within that gap. Place each right middle in the gap before $T_(j_v)$, in decreasing order of $q_v$ within that gap. All predecessors and successors occur on the required sides.

For two left middles $v$ before $u$, their triple count is $q_v+j_v$, with $q_v<=q_u$. The excess over $p(v,u)$ is $max(0,j_v-j_u)$. For two right middles it is $max(0,q_u-q_v)$, since $j_v>=j_u$ and their count is $q_u+j_u$. The specified tie orders make the excess zero when the sorting coordinate ties. For a left and a right middle only the two shared prefixes contribute. A pair containing a special middle likewise contributes exactly its baseline. Hence every ordinary pair contributes its baseline plus precisely its label energy. The remaining triples with one ordinary middle contribute at most $5m a^2$. Consequently
$ cal(L)(f)<=B+D^2 E_0+5m a^2<=C. $ <upper>

*Reverse implication.* Suppose $f$ is any valid arrangement with $cal(L)(f)<=C$. For each ordinary middle $v$ let $s_v$ count sources before it and $t_v$ sinks after it. Feasibility gives $s_v>=q_v$ and $t_v>=j_v$. Label $v$ left if $s_v=q_v$, and right if $t_v=j_v$. In the first case $v$ precedes some source and therefore all sinks and all special middles. In the second it follows some sink and therefore all sources and all special middles. These two cases are disjoint. Call the remaining ordinary middles _free_.

For two middles labeled by these equalities, the same counts as in the forward direction apply. An arbitrary tie order can only add excess above the label energy. For a mixed pair the count is exactly the sum of the two shared prefixes. A free middle $v$ contributes, with each special $Z$, an excess of $s_v-q_v$ if $v$ precedes $Z$ and $t_v-j_v$ otherwise. Each excess is at least one, giving at least $K$ in total for $v$. Assign each free middle either label. Its incident label costs total at most $(m-1)a<=K$. Counting this allowance at both ends of a free-free pair still covers every label cost. Thus the resulting replicated labeling has energy $E$ satisfying $B+E<=cal(L)(f)$.

The minimum replicated energy is $D^2 E_0$. Indeed, an optimum can be made uniform at every location by the identical-copies argument. Removing the replication then divides its energy by $D^2$, and duplicating a minimum original labeling gives the opposite inequality. Therefore
$ D^2 E_0 <= cal(L)(f)-B <= D^2 b+5m a^2 < D^2(b+1), $ <lower>
where $D^2-5m a^2=D>0$. Integrality gives $E_0<=b$. If $alpha<=k-1$, @pbound would give $E_0>C_0-k M L/2+M L/4=b$. Hence $alpha>=k$, as required.

*Polynomial time and membership in NP.* For an explicit input graph, $L=O(n^4)$, $a=O(n^5)$, $P=O(n^7)$ and $M=O(n^(20))$. Thus $m_0=O(n^(21))$, $D=O(n^(31))$, $m=O(n^(52))$ and $K=O(n^(57))$. The graph has $2a+m+K$ vertices. Its full adjacency matrix and the sum in @baseline can be written in polynomial time. All integers occurring in the construction have polynomial magnitude and use $O(log(n+2))$ bits.

A certificate is the permutation $f$. Bijection, the arc inequalities in (1), and the bound in (2) are polynomial-time checks. The class can also be recognized in polynomial time by testing nesting and computing the longest path in the acyclic graph. Together with @upper and @lower this proves NP-completeness. #h(1fr) $square$

*Consequence for scheduling.* Consider nonpreemptive jobs on one machine, with no release dates. Give each vertex $v$ one unit of processing time and use the full transitive graph for the precedence constraints and degrees. Write $N=abs(V)$ and $w(v)=N+deg^-(v)-deg^+(v)$. The weights lie between $1$ and $2N-1$. For a schedule without idle time the completion times equal the positions $f(v)$. Collecting coefficients of each position in (2) gives
#unnum[$ sum_v w(v) f(v)=cal(L)(f)+N^2(N+1)/2. $]
All weights are positive, so removing idle time can only improve a schedule. Shifting the threshold by this known constant proves strong NP-hardness of minimizing total weighted completion time on height-three interval orders with unit processing times and these prescribed weights. The cost of any arrangement is at most $N^3$, so the original threshold may first be capped at $N^3$. Earlier hardness for interval-order scheduling [8] permits unequal processing times.

*Formal verification.* In the accompanying Lean 4 development, #raw("Gamma.Reduction.correct") proves the decision equivalence for $n>0$ and $k<=n$. The graph-family theorem verifies nesting and the height bound. The implementation has a degree-114 polynomial bound on charged word operations, and certificate verification on an $N$-vertex graph takes at most $300(N+1)^4$ such operations. The bit-complexity conclusion uses the polynomial word sizes above and the conventional NP-completeness of Independent Set.

*Remark on two sources.* The theorem allows the number of sources to grow with the input. A separate example in the Lean development has sources $0,1$, middles $2,dots,10$ and sinks $11,dots,14$. Both sources point to every sink. Only $0$ points to middles $2,dots,6$, and both sources point to $7,dots,10$. In middle-vertex order their sink-prefix sizes are $(1,2,2,2,4,1,1,1,2)$. The order $(0,2,6,1,13,14,7,8,9,10,3,4,5,11,12)$ attains the optimum $226$. Restricting the eligible middles placed between the sources to a prefix or suffix in degree order gives minimum $227$, even allowing ties and either source order. The complexity for exactly two sources remains a separate question.

#section[References]
#set text(size: 10pt)
#let ref(i, body) = block(above: .35em, below: .35em, grid(columns: (1.7em,1fr), [#i.], body))
#ref(1)[H. E. Sargsyan and S. Ye. Markosyan. Minimum linear arrangement of the transitive oriented, bipartite graphs. _Proceedings of the Yerevan State University, Physical and Mathematical Sciences_ *46*(2) (2012), 50–54. #doi("10.46991/PYSUA.2012.46.2.050").]
#ref(2)[L. R. Rafayelyan. #link("https://mpcs.sci.am/index.php/mpcs/article/view/356")[The minimum linear arrangement problem on bipartite Γ-oriented graphs]. _Mathematical Problems of Computer Science_ *32* (2009), 23–26.]
#ref(3)[H. E. Sargsyan. On a recursive approach to the solution of MINLA problem. _Proceedings of the Yerevan State University, Physical and Mathematical Sciences_ *48*(1) (2014), 48–50. #doi("10.46991/PYSUA.2014.48.1.048").]
#ref(4)[P. C. Fishburn. Intransitive indifference with unequal indifference intervals. _Journal of Mathematical Psychology_ *7*(1) (1970), 144–149. #doi("10.1016/0022-2496(70)90062-3").]
#ref(5)[G. Brightwell and V. Patel. Average relational distance in linear extensions of posets. _Discrete Mathematics_ *310* (2010), 1016–1021. #doi("10.1016/j.disc.2009.10.016").]
#ref(6)[T. Bier and I. Zaguia. Some inequalities for orderings of acyclic digraphs. _Contributions to Discrete Mathematics_ *13*(1) (2018). #doi("10.55016/ojs/cdm.v13i1.62554").]
#ref(7)[R. M. Karp. Reducibility among combinatorial problems. In _Complexity of Computer Computations_ (1972), 85–103. #doi("10.1007/978-1-4684-2001-2_9").]
#ref(8)[C. Ambühl, M. Mastrolilli, N. Mutsanas and O. Svensson. Scheduling with precedence constraints of low fractional dimension. _Integer Programming and Combinatorial Optimization_, LNCS *4513* (2007). #doi("10.1007/978-3-540-72792-7_11").]
