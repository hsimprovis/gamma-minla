#set document(title: "Proof audit · Minimum linear arrangement on transitively oriented bipartite graphs")
#let ink = rgb("#182d43")
#let teal = rgb("#156966")
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  footer: context text(size: 9pt, fill: ink)[Sargsyan–Markosyan (2012) · Proof audit #h(1fr) #counter(page).display() / 2])
#set text(font: "Libertinus Serif", size: 12pt, fill: ink, lang: "en")
#set par(leading: .62em, spacing: .78em)
#show math.equation.where(block: true): set block(above: .49em, below: .49em)
#let title(body) = block(below: 6pt, text(size: 22pt, weight: "bold", body))
#let section(body) = block(sticky: true, above: 10pt, below: 3pt, text(size: 14pt, fill: teal, weight: "bold", body))
#let paper = "https://journals.ysu.am/proceedings-phys-math/article/download/vol46_no2_2012_pp050-054/pdf/13581"
#let primary(pg) = link(paper + "#page=" + str(pg - 49))[#text(fill: teal)[Published p. #pg]]

#title[Minimum linear arrangement on transitively oriented bipartite graphs]
*Proof audit of H. E. Sargsyan and S. Ye. Markosyan (2012), pp. 50–54*

The NP-completeness conclusion holds when an arrangement respects each arc and its cost is the sum of the positive arc lengths. Lean verifies both directions with the paper’s construction and exact threshold. Two corrections are needed to read the statement, and the reverse argument needs a counting repair. #link("https://doi.org/10.46991/PYSUA.2012.46.2.050")[#text(fill: teal)[Journal article]]

#section[The published statement]
For an arc $u arrow.r v$, condition (1) requires $f(u)<f(v)$. Condition (2) sums $f(u)-f(v)$. Every summand is negative, so every feasible arrangement meets any nonnegative bound under this convention. The cost calculated from p. 52 onward is $f(v)-f(u)$. The edge-set display also gives the same head twice for an edge vertex $z_(i j)$. The sentence at the bottom of p. 51 specifies its two intended heads, $v_i$ and $v_j$. The Lean model uses these two heads, one private star per vertex, and the undirected objective on p. 50. #primary(51)

*A counterexample with the printed sign.* Let the input be the three-vertex path with bound $C'=1$. Each of its two edges has length at least 1, and the path order attains 2. The output has 243 private vertices, two edge vertices and three original vertices. Put them in these three groups, ordering the private vertices by owner and each group by index. This is a feasible arrangement of all 248 vertices. Its signed cost is $-30385$, which satisfies the published threshold $10215$. Thus a no-instance maps to a yes-instance. Lean verifies this exact witness.

#section[The two circular shifts]
- *First shift.* Take two isolated input vertices with 16 private vertices each. Write the first private group, one vertex of the second group, the first original vertex, the remaining 15 private vertices, then the second original vertex. The moved vertex is next to the first original vertex, so the closed interval contains $q=1$ private vertex of its group. Its arc shortens by 1. The claimed lower bound $q+1$ is 2. The total nevertheless falls from 289 to 272. #primary(52)
- *Second shift.* Take three input vertices with sole edge $\{2,3\}$. Put the edge vertex first, then each group of 81 private vertices followed by its original vertex, in order $1,2,3$. Property $(*)$ of the article holds. Moving the edge vertex to just before vertex 2 lowers the cost from 10373 to 10128. The printed exact decrease is $q=81$ and the actual decrease is 245. #primary(53)

#section[Other corrections when typesetting the proof]
Use $z_(i j)$ for the vertex indexed by the input edge $\{i,j\}$ throughout. In the forward assumption on p. 51, use the two endpoint labels in the absolute difference, as on p. 50. On p. 52, sum the two shared-vertex arc bounds over the $m$ input edges, adding $2m$ per edge, then use $L(pi) <= C'$. On p. 53, the two lengths contributed by a shared vertex use its two different heads, as in the formula on p. 54. The proof on the next page incorporates these corrections.

#pagebreak()
#title[Proof with the original threshold]
Let $n$ be the number of input vertices, $m$ the number of edges, $t=n^4$, and $B=n t(t+1)/2$. Make the original vertices terminals. For each terminal add $t$ private vertices pointing to it. For each input edge add one shared vertex pointing to its two endpoints. The paper’s threshold is
$ C = B + t m + (t+1) C' + 2m^2 . $
Write $L(pi)$ for the original undirected cost of order $pi$ and $A(f)$ for the positive arc cost of a feasible output numbering $f$.

#section[Forward implication]
Use the input order $pi$ to create one block per terminal. Within a block place its private vertices first, then the shared vertices whose earlier endpoint is this terminal, then the terminal itself. All arcs point forward. If the block contains $r$ shared vertices, its private arcs cost $t(t+1)/2+t r$. Summed over blocks this gives $B+t m$. For an input edge of rank difference $d$, its shared vertex is within $m$ positions of the earlier terminal and within $(t+1)d+m$ positions of the later terminal. Consequently
$ A(f) <= B + t m + (t+1)L(pi) + 2m^2 . $
An input order of cost at most $C'$ therefore yields an output numbering of cost at most $C$.

#section[Reverse implication for every feasible numbering]
Read the terminals from left to right in $f$ and call the resulting order $pi$. An arc of length $s$ contributes one unit for the arc itself and one for each of the $s-1$ interior positions. For each terminal, its private arcs count their unit lengths and all pairs of private vertices in their actual left-to-right order. These contributions total $B$ over all terminals.

Fix a shared vertex $z$ whose endpoints have ranks $i<j$ and put $d=j-i$. Its two arc units contribute 2. Its arc to the later terminal contains the $d$ terminals of ranks $i,dots,j-1$. For each of the $t(d+1)$ private vertices $x$ owned by terminals of ranks $i,dots,j$, one more unit can be counted. If $z$ precedes $x$, count $x$ inside the arc from $z$ to the later terminal. If $x$ precedes $z$, count $z$ inside the arc from $x$ to its owner. That owner is at or after the earlier endpoint. These are distinct arc/interior-vertex pairs, also distinct from the private-pair contributions. Summing over edges gives
$ A(f) >= B + t m + (t+1)L(pi) + 2m . $
For a simple graph, $2m^2<t+1$. Hence if $L(pi)>=C'+1$, the lower bound exceeds $C$. This proves the converse for the same graph and threshold as the forward implication.

#section[Complexity and scope of verification]
The output has $n^5+n+m$ vertices and $n^5+2m$ arcs. All arcs end at terminals, so the two vertex classes are independent and transitivity holds vacuously. Explicitly listing the gadget and computing $C$ take polynomial time in the usual explicit graph encoding. A verifier checks a permutation, the direction of every arc, and the sum of its lengths in polynomial time. Together with the known hardness of undirected MinLA this proves NP-completeness. Lean checks the decision equivalence for every finite simple input and integer bound. The classical source-hardness theorem and the machine-level runtime analysis are outside this formalization. #link("https://doi.org/10.1016/0304-3975(76)90059-1")[#text(fill: teal)[Garey, Johnson & Stockmeyer (1976)]]
