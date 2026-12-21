#set document(title: "The 2012 MinLA proof · Annotated excerpts and corrections")
#pdf.attach("/Gamma-path-cycle-instances.json", read("/examples/Gamma-path-cycle-instances.json", encoding:none), mime-type:"application/json", description:"All three reduced graphs, with exact multiplicities, arcs and thresholds")
#let ink = rgb("#1a2f40")
#let mute = rgb("#495e6c")
#let teal = rgb("#126353")
#let rust = rgb("#9e4229")
#let greenbg = rgb("#edf7f3")
#set page(width: 706pt, height: auto, margin: (x: 24pt, y: 19pt))
#set text(font: "Libertinus Serif", size: 14pt, fill: ink, lang: "en")
#set par(leading: .56em, spacing: .62em)
#show math.equation.where(block: true): set block(above: 4pt, below: 4pt)
#let sans = "Arial"
#let tag(s, col) = text(font: sans, size: 10pt, weight: "bold", fill: col, s)
#let heading(s) = block(below: 10pt, text(font: sans, size: 24pt, weight: "bold", s))
#let sub(s) = block(above: 9pt, below: 4pt, text(font: sans, size: 15pt, weight: "bold", s))
#let evidence(p, s) = block(width: 100%, inset: 9pt, stroke: .6pt + rgb("#d4dce0"), radius: 4pt)[
  #tag(p, rust) #v(4pt)
  #s
]
#let fix(s) = block(width: 100%, inset: 9pt, radius: 4pt, fill: greenbg)[
  #s
]
#let cols(a,b) = grid(columns: (1fr,1fr), gutter: 12pt, a,b)
#let eq(s) = text(size: 17pt, fill: teal, s)
#let marked(file, w, y, spans) = box(width: w)[
  #image(file, width: 100%)
  #for (x, extent) in spans {
    place(top + left, dx: w*x, dy: w*y, line(length: w*extent, stroke: 1.2pt + rust))
  }
]
#let paper = "https://journals.ysu.am/proceedings-phys-math/article/download/vol46_no2_2012_pp050-054/pdf/13581"
#let footer(pg) = {
  v(8pt)
  line(length: 100%, stroke: .5pt + rgb("#bdcdd1"))
  v(1pt)
  text(font: sans, size: 9pt, fill: mute)[H. E. Sargsyan & S. Ye. Markosyan (2012) · Cropped and annotated · #link("https://creativecommons.org/licenses/by-nc/4.0/")[CC BY-NC 4.0] #h(1fr) #link(paper + "#page=" + str(pg - 49))[Open the published page ↗]]
}

#heading[Page 51 · Arc lengths and endpoints]
#sub[Condition (2) reverses the arc length]
#cols(
  evidence("PRINTED · CONDITIONS (1) AND (2)", align(center, marked("excerpts/sign.png", 171pt, .336, ((.254,.436),)))),
  fix([#tag("CORRECTED TARGET CONDITION", teal) #v(4pt)
    For every arc $u arrow.r v$, keep $f(u)<f(v)$. #v(4pt)
    #align(center, eq($ sum_((u,v) in E) (f(v)-f(u)) <= C $))
    Positions 2 and 5 give a forward arc of length 3.]))

#sub[The arc list gives the same head twice]
#cols(
  evidence("PRINTED · TWO ARCS FOR ONE INPUT EDGE", align(center, marked("excerpts/heads.png", 204pt, .205, ((.259,.096),(.769,.098))))),
  fix([#tag("CORRECTED ARCS", teal) #v(4pt)
    #align(center, eq($ v_i <- v_(i j) -> v_j $))
    For the input edge $\{v_i,v_j\}$, its new vertex $v_(i j)$ points once to each endpoint.]))

#sub[The source-cost assumption repeats the same vertex]
#cols(
  evidence("PRINTED · FIRST ASSUMPTION ON THE ORDER", align(center, marked("excerpts/source.png", 204pt, .157, ((.543,.179),)))),
  fix([#tag("CORRECTED SOURCE ASSUMPTION", teal) #v(4pt)
    #align(center, eq($ sum_(\{u,v\} in E') abs(f'(u)-f'(v)) <= C' $))
    Each edge contributes the distance between its two endpoints, as defined on page 50.]))
#footer(51)

#pagebreak()
#heading[Pages 52–53 · The circular shifts]
#sub[First shift · How far does the moved arc shorten?]
#evidence("PRINTED · PAGE 52", marked("excerpts/first.png", 417pt, .049, ((.70,.284),)))
#fix([#tag("EXACT COUNT", teal) #v(4pt)
    The moved private vertex travels right by $d=f(v_i)-f(u_(j p))$ positions. Its head stays in place, so its own arc shortens by exactly $d$. Take two isolated input vertices with 16 private leaves each. The moved leaf sits immediately before the other terminal. Only that leaf of its group is in the shift interval, so $d=q=1$. The printed lower bound $q+1=2$ fails. #v(4pt)
    *Whole arrangement* #h(5pt) $289 -> 272$ #h(8pt) (decrease 17).])

#sub[Second shift · How much does the total cost fall?]
#evidence("PRINTED · PAGE 53", marked("excerpts/second.png", 371pt, .06, ((.817,.173),)))
#fix([#tag("COUNT EVERY CROSSED VERTEX", teal) #v(4pt)
    Take three input vertices with sole edge $\{2,3\}$ and 81 leaves per terminal. From the first position, the shared source passes 162 leaves and terminal 1 to reach the position just before terminal 2. It moves 163 places right, shortening each of its two arcs by 163. Taken together, the crossed leaves add 162 units and the crossed terminal saves 81. #v(4pt)
    *Whole arrangement* #h(5pt) $10\,373 -> 10\,128$ #h(8pt) (decrease $2 dot 163 - 162 + 81 = 245$). Here $q=81$ counts the crossed leaves of terminal 2.])

#block(above: 8pt)[*Replacement for the proof.* Read the original vertices in their current order and bound that order’s cost directly. The inequality on the next sheet applies even when the added vertices are interleaved.]
#footer(53)

#pagebreak()
#heading[Pages 52–54 · The replacement argument]
#sub[Forward · Sum once per input edge]
#cols(
  evidence("PRINTED · PAGE 52", image("excerpts/forward.png", width: 100%)),
  fix([#tag("CORRECTED UPPER BOUND", teal) #v(4pt)
    For an input order $pi$, build the output arrangement $f$ in blocks, as in the paper. Each of the $m$ input edges contributes at most $2m$ beyond its scaled span. The total allowance is $2m^2$. Use $L(pi) <= C'$ at the final step.]))
#sub[Reverse · Use both heads, then read off the original order]
#cols(
  evidence("PRINTED · PAGE 53", align(center, marked("excerpts/reverse.png", 278pt, .123, ((.616,.082),)))),
  fix([#tag("CORRECTED TWO-ARC CONTRIBUTION", teal) #v(4pt)
    Write $g=f^(\*\*)$ and $z=v_(i j)$. The contribution of $z$ is
    #align(center, eq($ (g(v_i)-g(z)) + (g(v_j)-g(z)). $))
    The second head is $v_j$, as in the formula on page 54.]))
#sub[The bounds that prove the equivalence]
#block[Let $n$ and $m$ count input vertices and edges, $t=n^4$, and $B=n t(t+1)/2$. Write $A(f)$ for positive arc cost and $L(pi)$ for undirected cost.]
#fix([
  #tag("FORWARD · FROM AN INPUT ORDER WITHIN BUDGET", teal)
  #align(center, eq($ A(f) <= B + t m + (t+1)L(pi) + 2m^2 <= C $))
  #tag("REVERSE · FOR EVERY FEASIBLE ARRANGEMENT", teal)
  #align(center, eq($ A(f) >= B + t m + (t+1)L(pi) + 2m $))
])
#block[In the reverse bound, $pi$ is the left-to-right order of the original vertices in $f$. The paper’s threshold is $C=B+t m+(t+1)C'+2m^2$. Since $2m^2<t+1$, increasing the integer $L(pi)$ to $C'+1$ would force $A(f)>C$. Thus every output arrangement within budget recovers an input order within budget.]
#footer(52)

#pagebreak()
#heading[One square, two Γ-oriented graphs]
A vertex’s out-neighborhood $N^+(v)$ is the set of vertices reached by a single arrow from $v$. A graph is Γ-oriented when, for any two vertices, one out-neighborhood is contained in the other. Equal sets are allowed.

#let graphic(name, w) = align(center, image("/media/diagrams/" + name + ".svg", width: w))
#let parts(s) = text(font: sans, size: 11pt, fill: mute, s)
#let panel(body) = block(width: 100%, inset: 10pt, stroke: .6pt + rgb("#c6d6dc"), radius: 4pt, body)
#cols(panel([
  #tag("BIPARTITE", teal)
  #graphic("square-two", 251pt)
  #parts[Sources {0, 2} · Sinks {1, 3}]
  #v(5pt)
  Both sources point to both sinks. All four arrows go between the two parts.
  $N^+(0)=N^+(2)=\{1,3\}$ #v(4pt)
  $N^+(1)=N^+(3)=nothing$
]), panel([
  #tag("THREE-PARTITE", teal)
  #graphic("square-three", 251pt)
  #parts[Source {0} · Middle {1, 3} · Sink {2}]
  #v(5pt)
  Both directed paths end at 2. The orange arc $0 -> 2$ closes both paths.
  $N^+(0)=\{1,2,3\}$ #v(4pt)
  $N^+(1)=N^+(3)=\{2\}$, $N^+(2)=nothing$
]))
#sub[Why the right-hand graph needs three parts]
Vertices 0, 1 and 2 form a triangle when the arrows are ignored, so they need three different parts. The two middle vertices 1 and 3 can share a part. The Γ condition follows from $nothing subset \{2\} subset \{1,2,3\}$.
#v(5pt)
#text(size: 10pt, fill: mute)[Definition · #link("https://doi.org/10.46991/PYSUA.2014.48.1.048")[H. E. Sargsyan, _On a recursive approach to the solution of MINLA problem_ (2014).]]

#pagebreak()
#heading[Orienting the small paths and the cycle]
The length of a path counts its edges. The three-edge path $P_4$ has four vertices. Each right-hand drawing below satisfies the nested-neighborhood condition.
#let example(name,input,output,w,explain) = [
  #sub[#name]
  #grid(columns:(1fr,33pt,1fr),align:center+horizon,
    [#tag("UNDIRECTED INPUT",mute)#graphic(input,w)],
    text(size:22pt,fill:teal)[→],
    [#tag("Γ-ORIENTED EXAMPLE",teal)#graphic(output,w)])
  #explain
]
#example([Three-edge path · $P_4$], "path4-input", "path4-two", 190pt,
  [Orient the edges $0 -> 1 <- 2 -> 3$. The distinct out-neighborhoods are $nothing subset \{1\} subset \{1,3\}$. All three original edges suffice.])
#example([Four-edge cycle · $C_4$], "square-input", "square-three", 156pt,
  [Orient both paths from 0 to 2 and add $0 -> 2$. The outside square remains an undirected cycle. The orientation has no directed cycle.])
#example([Earlier three-vertex chain · $P_3$], "path3-input", "path3-two", 130pt,
  [Point both edges to 1. The only out-neighborhoods are $nothing$ and $\{1\}$.])
#fix([These small examples illustrate Γ-orientation. The next page reproduces the original graph-only construction. See the #link("https://github.com/hsimprovis/gamma-minla/blob/main/examples/quintic.md")[current quintic example] for the new counts.])

#pagebreak()
#heading[Archived reduction on these inputs]
Use the Independent Set bound $k=2$. Each input vertex supplies five groups of points. Each input edge supplies another point. Replication turns a point of type $(q,j)$ into a group of ordinary middle vertices, all with the same incident arrows.

#sub[Where the middle vertex for edge {0, 1} comes from]
For $P_4$ and $C_4$, one copy $w_(01)$ of the edge point has $q=625006$ and $j=1249997$. Its predecessors are exactly $S_1,dots,S_q$ and its successors are exactly $T_1,dots,T_j$. Every source also points to every sink. The figure shows *all* arcs among five chosen vertices. See where the arrows stop at the two prefix boundaries.
#graphic("edge-middle", 355pt)
#sub[How the three reduced graphs differ]
#table(columns:(.8fr,1.35fr,1.5fr,1.4fr),align:(left,center,center,center),inset:5pt, stroke:.4pt+rgb("#c6d6dc"),
  [*Input*],[*Sources / sinks each*],[*Middle-vertex types*],[*Type of $w_(01)$*],
  [$P_3$],[1,280,002],[18],[(256006, 511997)],
  [$P_4$],[3,750,002],[24],[(625006, 1249997)],
  [$C_4$],[3,750,002],[25],[(625006, 1249997)])
Closing the path with edge $\{0,3\}$ adds the edge type $(1875006,1249997)$ and also changes the group multiplicities. Each full output has three independent layers. Special middle vertices see every source and every sink in their respective directions.

#sub[Reading a witness]
Choose the independent set $\{0,2\}$ in each input. In its constructed arrangement, core groups $A_i,B_i$ go right for selected $i$ and left for unselected $i$. A left middle occupies the gap just after its last required source $S_q$. A right middle occupies the gap just before $T_j$ when sinks are ordered by decreasing index. The groups $C_i,D_i$ take the opposite side. Reading the right-hand $A_i,B_i$ groups in the constructed witness gives $(1,0,1,0)$ for $P_4$ and $C_4$, recovering vertices 0 and 2. The attached JSON gives the full instances and their exact thresholds.
