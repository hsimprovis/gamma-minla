#set document(title: "Minimum linear arrangement and scheduling · A map of graph families")
#let attach-paper(file, description) = pdf.attach("/"+file,
  read("/papers/"+file, encoding: none), mime-type: "application/pdf", description: description)
#attach-paper("Gamma-Scheduling-Preprint.pdf", "Height-three MinLA and scheduling · 2026 preprint")
#attach-paper("Threshold.pdf", "Scheduling near fractional dimension two · 2026 preprint")
#attach-paper("Three-partite-Gamma-MinLA.pdf", "Earlier graph-only construction · worked examples")
#let navy = rgb("#1b3042")
#let teal = rgb("#126a66")
#let green = rgb("#246346")
#let rust = rgb("#a74828")
#let fog = rgb("#e8eef1")
#let rule = rgb("#cad3d5")
#set page(paper: "a4", margin: (x: 41pt, top: 35pt, bottom: 43pt),
  footer: context [#line(length: 100%,stroke: .4pt + rule) #v(1pt)
    #text(font: "Arial",size: 8pt,fill: navy)[Minimum linear arrangement and scheduling #h(1fr) #counter(page).display() / #counter(page).final().first()]])
#set text(font: "Libertinus Serif", size: 12.5pt, fill: navy, lang: "en")
#set par(leading: .64em, spacing: .75em)
#let title(t) = block(below: 13pt, heading(level: 1, outlined: true, text(font:"Arial", size: 22pt, weight: "bold", t)))
#let head(t) = block(above: 13pt,below: 8pt, text(font:"Arial", size: 14pt, weight: "bold", t))
#let src(url, words) = link(url, text(fill:teal, underline(words)))
#let doi(id, words) = src("https://doi.org/" + id, words)
#let repo = "https://github.com/hsimprovis/gamma-minla/blob/main/"
#let paper(file, words) = src(repo + "papers/" + file, words)
#let lean(file, name) = src(repo + "lean/three-partite/" + file + ".lean", text(size: 10.4pt, raw(name)))
#let direct = "Gamma-Scheduling-Preprint.pdf"
#let earlier = "Three-partite-Gamma-MinLA.pdf"
#let textrow(body) = block(width:100%,inset:(top:5pt,bottom:5pt),body)
#let note(body) = block(width:100%, inset:11pt, fill:teal.lighten(94%), radius:4pt, body)
#let more = src(repo + "media/MinLA-history.md", [Timeline and sources])

#let bound(label, state, tint, detail, inner: none) = block(width:100%, radius:5pt, inset:10pt, fill:tint.lighten(94%),stroke: .9pt + tint)[
  #text(font:"Arial",size:12pt,weight:"bold")[#label] #h(1fr) #text(font:"Arial",size:9pt,fill:tint,weight:"bold")[#state]
  #if detail != none [#v(2pt)#text(size:11.2pt)[#detail]]
  #if inner != none [#v(5pt)#inner]
]
#let old = "10.46991/PYSUA.2012.46.2.050"
#let rec = "10.46991/PYSUA.2014.48.1.048"
#let label13 = "https://csit.am/2013/proceedings/DMCA15.pdf"
#let thesis = "https://www.alexara.am/council044/H%20Sargsyan%20698kb.pdf"
#let rafa = "https://mpcs.sci.am/index.php/mpcs/article/download/356/293/611"
#let mfcs = "10.1007/11821069_24"
#let hard = text(fill:rust,weight:"bold")[NP-complete]
#let poly = text(fill:green,weight:"bold")[Polynomial]
#let entry(family, status, body) = [
  #textrow[#strong(family) #h(3pt) #status #h(3pt) #body]
]

#title[Where three-partite Γ-oriented graphs fit]
*Orientation-respecting MinLA.* The input includes the arc directions. A numbering $f$ respects every arc $u -> v$, and its cost is $sum_((u,v) in A)(f(v)-f(u))$. The decision question asks whether some numbering has cost at most $C$.

#bound([Acyclic directed graphs], [NP-COMPLETE], navy, none,
  inner: bound([Transitively oriented graphs], [NP-COMPLETE], navy, [A two-step path $u -> v -> w$ requires the arc $u -> w$.],
  inner: bound([Γ-oriented graphs · interval orders], [NP-COMPLETE¹], teal, [All out-neighborhoods are nested by inclusion.],
  inner: bound([Three-partite Γ · height at most 3], [NP-COMPLETE¹], rust, [The reduction produces instances of height exactly three.],
  inner: bound([Bipartite Γ · height at most 2], [POLYNOMIAL], green, [Rafayelyan (2009) · Sargsyan (2013, 2014).])))))

#head[Why the number of parts measures height]
Height counts vertices on a longest directed path. In a transitive orientation such a path is a clique after erasing the arrows. Conversely, vertices at the same longest-path depth form an independent set. Thus height is exactly the number of parts needed.

#head[Where the 2012 theorem sits]
MinLA with positive arc lengths is NP-complete on *transitively oriented bipartite graphs*. The green box marks the intersection of that family with Γ. The transitive triangle belongs to Γ but needs three parts. #doi(old,[Sargsyan & Markosyan, pp. 50–54.])

#grid(columns:(142pt, 1fr),column-gutter:11pt,align:horizon,
  block(width:142pt,height:67pt,fill:fog.lighten(40%),radius:4pt)[
    #for (i,j) in (1,0,3,2).enumerate() {
      let x = 20pt + 34pt * i
      let t = if i < 2 {teal} else {rust}
      place(top+left,dx:x - 3pt,dy:5pt,text(size:11pt,weight:"bold",fill:t,str(i+1)))
      place(top+left,dx:x - 3pt,dy:54pt,text(size:11pt,weight:"bold",fill:t,str(j+1)))
      place(top+left,line(start:(x,17pt),end:(20pt+34pt*j,49pt),stroke:1.6pt+t))
    }
  ],
  [*A permutation graph outside Γ.* In $2,1,4,3$ only the pairs $(1,2)$ and $(3,4)$ cross. Thus the graph consists of two disjoint edges. In every orientation the tails have distinct singleton successor sets. Neither contains the other. #lean("IntervalClass","permutation_2143")])
#head[The 2013 question]
#text(size:11.5pt)[¹ #src(label13+"#page=3",[Hovhannes Sargsyan (2013), p. 96]) asked whether the decision problem is NP-complete on Γ-oriented graphs. The height-three construction proves hardness for this subclass and hence for the entire family. A proposed order can be checked in polynomial time.]

#note[
  *Three papers are attached to this PDF.* These links open the online copies.
  #v(4pt)
  #paper(direct,[MinLA and scheduling at height three]) · #src(repo+"examples/quintic.md",[One-edge example]) #linebreak()
  #paper("Threshold.pdf",[Scheduling near fractional dimension two]) · Growing height #linebreak()
  #paper(earlier,[Earlier graph-only construction]) · Earlier path and cycle examples
]

#pagebreak()
#title[Results with a given orientation]
#head[The Γ-oriented line of work]
#entry([Bipartite Γ · 2009],poly,[Levon R. Rafayelyan orders the two parts by nested neighborhoods and computes the optimum. #src(rafa,[Bipartite Γ algorithm.])])
#entry([Transitive bipartite · 2012],hard,[H. E. Sargsyan and S. Ye. Markosyan reduce undirected MinLA to this class. The #paper("MinLA-2012-proof-audit.pdf",[audit]) uses positive lengths and proves the reverse direction at the original threshold. #doi(old,[Published article.])])
#entry([Bipartite Γ · 2013 and 2014],poly,[Hovhannes E. Sargsyan proves his #src(label13,[labeling algorithm]) optimal and later gives a recursive proof. #doi(rec,[Recursive approach.])])
#entry([Further Γ subclasses · 2014],poly,[Sargsyan treats the $Gamma_"min"^+$-ordered subclass and its ordinal sums. He also solves ordinal sums of bipartite Γ components, even at unbounded height. Each vertex in an earlier component points to every vertex in a later one. #src(thesis+"#page=12",[Theorems 3.3.2–3.3.4.]) #src(thesis+"#page=15",[Theorem 3.5.3.])])
#entry([Three-partite Γ · 2026 preprint],hard,[In #paper(direct,[Theorem 1]), Hovhannes Sargsyan reduces Independent Set to MinLA. Every source points to every sink. Each middle vertex receives arcs from a prefix of sources and sends arcs to a prefix of sinks. These choices enforce nesting.])

#head[Which construction does each proof use?]
#note[
  *Height-three preprint.* For an input with $n$ vertices and $e$ edges, the #lean("Quintic", "Quintic.lean") bounds give $Theta((n+e)^5)$ output vertices. This is $Theta(n^5)$ for $e=O(n)$ and $Theta(n^10)$ for $e=Theta(n^2)$. The binary machine has a separate polynomial time bound. #lean("VerifiedReduction","Gamma.Reduction.Binary.verified_reduction") links its output to MinLA and both scheduling decisions.
  #parbreak()
  *Earlier construction.* The #paper(earlier,[graph-only manuscript]) gives an $O(n^57)$ vertex bound. Its theorem #lean("Complete","Gamma.Reduction.correct") underlies the #src(repo+"examples/README.md",[path and cycle examples]) and #src(repo+"media/Gamma-reduction-walkthrough.mp4",[narrated walkthrough]).
]

#head[Other precedence structures]
#entry([General directed acyclic graphs],hard,[Shimon Even and Yossi Shiloach prove hardness in Technion TR 43 (1975). #src("https://cir.nii.ac.jp/crid/1572543024473274624",[Report record.]) #doi("10.1137/0208002",[Shiloach’s account.])])
#entry([Rooted tree precedence],poly,[D. Adolphson and T. C. Hu solve in-trees in $O(n log n)$ time (1973). Reversal covers out-trees. #doi("10.1137/0125042",[Optimal Linear Ordering.])])
#entry([Series–parallel precedence orders],poly,[Eugene L. Lawler’s polynomial scheduling algorithm applies with unit processing times and weights $n+deg^-(v)-deg^+(v)$. The weighted completion cost then differs from the arc-length sum by a constant. #doi("10.1016/S0167-5060(08)70323-6",[Lawler, 1978.])])
#entry([Transitively closed orders of dimension at most two],poly,[Thomas Bier and Imed Zaguia characterize equality in a lower bound. On this class the optimum is half the sum of squared indegree–outdegree differences. #doi("10.55016/ojs/cdm.v13i1.62554",[Bier & Zaguia, 2018.])])

#pagebreak()
#title[Ordinary undirected MinLA]
Here the graph has edges $\{u,v\}$, all permutations are allowed, and the cost is $sum_(\{u,v\} in E) abs(f(u)-f(v))$. Each row gives an inclusion from a broad hard family to one or more tractable subfamilies.

#let branch(left, right) = grid(columns:(1.03fr,20pt,1.25fr),align:horizon,gutter:2pt,
  block(width:100%,inset:7pt,fill:rust.lighten(94%),radius:4pt)[#left],align(center)[⊃],
  block(width:100%,inset:7pt,fill:green.lighten(94%),radius:4pt)[#right])
#branch([*All simple graphs* · #hard],[*Paths, cycles and complete graphs* · #poly])
#v(3pt)
#branch([*Bipartite graphs* · #hard],[*Trees, complete bipartite graphs, rectangular grids and hypercubes* · #poly])
#v(3pt)
#branch([*Interval graphs* · #hard],[*Proper interval graphs* (unit interval graphs) · #poly])

#head[Hard graph families]
#entry([Simple graphs],hard,[Michael R. Garey, David S. Johnson and Larry Stockmeyer establish hardness for the unweighted problem. A permutation certifies membership in NP. #doi("10.1145/800119.803884",[STOC 1974.]) #doi("10.1016/0304-3975(76)90059-1",[Some simplified NP-complete graph problems, 1976.])])
#entry([Bipartite graphs],hard,[Even and Shiloach (1975). Cohen and coauthors explicitly attribute the bipartite restriction to their report. #src("https://cir.nii.ac.jp/crid/1572543024473274624",[TR 43 record.]) #src("https://perso.lisn.upsaclay.fr/jcohen/documents/publication/MFCS.pdf#page=1",[Attribution.])])
#entry([Interval and permutation graphs],hard,[Johanne Cohen, Fedor V. Fomin, Pinar Heggernes, Dieter Kratsch and Gregory Kucherov prove both results. Consequently the decision problem is NP-complete on comparability and cocomparability graphs, each of which contains permutation graphs. #doi(mfcs,[Optimal Linear Arrangement of Interval Graphs, 2006.])])

#head[Two hardness results from 2026 preprints]
#entry([Co-bipartite graphs],hard,[Aparna Das and Jonathan Needleman prove that *maximum* linear arrangement is NP-complete on bipartite graphs. For any ordering, the costs of a graph and its complement sum to $D = (n^3-n)/6$. Thus a maximum threshold $K$ on the bipartite graph becomes a minimum threshold $D-K$ on its complement. #src("https://arxiv.org/abs/2610.12613",[October preprint.])])
#entry([Cubic bipartite graphs],hard,[Édouard Bonnet proves that approximating MinLA within any fixed factor greater than one is NP-hard on this class. This implies hardness for exact minimization, and a permutation certifies the decision bound. #src("https://arxiv.org/pdf/2612.04558#page=1",[December preprint, Corollary 2.])])

#head[Exact small families]
An $n$-vertex path costs at least $n-1$, attained in path order. An $n$-cycle costs at least $2(n-1)$ because each nonempty proper prefix cuts at least two edges. Cycle order attains it. For a clique, every ordering has cost $n(n^2-1)/6$.

For a complete bipartite graph $K_(a,b)$, a prefix using $i$ and $j$ vertices from its two parts cuts $i(b-j)+j(a-i)$ edges. Computing the minimum sum of these cut sizes on a grid of prefix counts gives an $O((a+1)(b+1))$ dynamic program. Each grid step increases either $i$ or $j$ by one. Every linear arrangement gives such a path and conversely.

#pagebreak()
#title[Algorithms and linked sources]
#entry([Undirected trees],poly,[M. K. Goldberg and I. Klipker (1976), Yossi Shiloach (1979) and Fan R. K. Chung (1984) give polynomial algorithms. Juan Luis Esteban and Ramon Ferrer-i-Cancho identify and correct a missing term in Shiloach’s algorithm. #src("https://www.cs.rpi.edu/~goldberg/publications/papers-reversed.html",[Goldberg & Klipker, entries 105–106.]) #doi("10.1137/0208002",[Shiloach.]) #doi("10.1016/0898-1221(84)90085-3",[Chung.]) #doi("10.1137/15M1046289",[Correction.])])
#entry([Hypercubes],poly,[L. H. Harper gives an optimal numbering of hypercube vertices. #doi("10.1137/0112012",[Optimal assignments of numbers to vertices, 1964.])])
#entry([Two-dimensional rectangular grids],poly,[D. O. Muradyan and T. E. Piliposyan (1980) and Peter Fishburn, Prasad Tetali and Peter Winkler (2000) treat rectangular arrays. Graeme Mitchison and Richard Durbin (1986) give a separate treatment of square grids. #src("https://arar.sci.am/publication/49125",[Muradyan & Piliposyan.]) #doi("10.1016/S0012-365X(99)00173-9",[Fishburn, Tetali & Winkler.]) #doi("10.1137/0607063",[Mitchison & Durbin.])])
#entry([Two-layer three-dimensional grids],poly,[David H. Muradian gives an optimal ordering for $P_2 square P_m square P_n$, the Cartesian product of three paths with the first having two vertices. #src("https://mpcs.sci.am/index.php/mpcs/article/view/153",[Linear Orderings of Tridimensional Grids, 2016.])])
#entry([Proper / unit interval graphs],poly,[Ilya Safro (2006) proves polynomial solvability for proper interval graphs. Alain Quilliot, Djamal Rebaïne and Hélène Toussaint (2018) also obtain exactness on unit interval graphs. #src("https://arxiv.org/abs/cs/0608008",[Safro.]) #doi("10.1051/ro/2017011",[Quilliot, Rebaïne & Toussaint.])])
#entry([Halin graphs built on recursively balanced trees],poly,[Saber Mirzaei and Assaf Kfoury construct an optimal arrangement for this subclass. For earlier solvable Halin families see the work of T. Easton, S. B. Horton and R. G. Parker. #src("https://arxiv.org/abs/1509.08145",[Mirzaei & Kfoury, Theorem 4.9.]) #doi("10.1002/net.10093",[Horton, Easton & Parker, 2003.])])

#head[How related uses of “interval” fit]
Peter C. Fishburn gives the structural characterization of interval orders used on page 1. In an interval order, comparisons describe one interval lying wholly before another. In an undirected interval graph, an edge describes intersection. The hardness theorems on pages 1 and 3 therefore concern different edge sets and admissible permutations. #doi("10.1016/0022-2496(70)90062-3",[Fishburn, 1970.])

Graham Brightwell and Viresh Patel give a polynomial algorithm for *maximum* average relational distance in a linear extension. Christoph Ambühl, Monaldo Mastrolilli, Nikolaus Mutsanas and Ola Svensson establish hardness for weighted scheduling on interval orders with more general processing times. Page 5 shows how the Γ construction restricts the job data. #doi("10.1016/j.disc.2009.10.016",[Brightwell & Patel, 2010.]) #doi("10.1007/978-3-540-72792-7_11",[Ambühl and coauthors, 2007.])

#head[Scope and further reading]
The map covers selected families for exact, unweighted MinLA and the two related scheduling problems. The wider literature includes approximations, parameterized algorithms and other layout objectives. Josep Díaz, Jordi Petit and Maria Serna survey those connections and their sources. #doi("10.1145/568522.568523",[A survey of graph layout problems, 2002.])

#v(8pt)
#note[*Explore further.* #more lists additional families and restrictions. The #paper("references.md",[linked bibliography]) groups papers by graph class. The #src(repo+"lean/three-partite/README.md",[Lean guide]) explains which statements the formal proofs cover.]

#pagebreak()
#title[Two questions about single-machine scheduling]
In #src("https://arxiv.org/pdf/1510.04833#page=13",[§4.3]) of their #doi("10.1007/s10951-017-0519-z",[2018 survey]), Damien Prot and Odile Bellenguez-Morineau asked how two restrictions affect completion time. Jobs run one at a time without preemption. Each job $j$ has duration $p_j$, weight $w_j$ and completion time $C_j$.

#let question(name, objective, body) = block(width:100%, radius:5pt, inset:11pt, fill:navy.lighten(95%))[
  #text(font:"Arial",size:11pt,weight:"bold",fill:teal)[#name] #h(1fr) #objective
  #v(5pt)
  #body
]
#grid(columns: (1fr,1fr), gutter:10pt,
  question([Weighted jobs], $sum_j w_j C_j$,[What is the complexity when the precedence order $P$ has fractional dimension strictly between 2 and 3?]),
  question([Equal weights], $sum_j C_j$,[What is the complexity on interval orders when the processing times may vary but all jobs have equal weight?]))
#head[One construction answers both questions]
#text(fill:rust,weight:"bold")[Both problems are strongly NP-hard.] In #paper(direct,[Theorem 2 of the height-three preprint]), Hovhannes Sargsyan uses interval orders of height and ordinary dimension three, with $7/3 <= "fdim"(P) <= 8/3$. The weighted problem remains hard with unit processing times. Every minimal element precedes every maximal element.

For $N$ jobs, let $b_j = deg^-(j) - deg^+(j)$ in the transitive closure of $P$. Take a linear extension $f$ and run the jobs without idle time. For the weighted objective set $p_j = 1$ and $w_j = N+b_j$. For equal weights set $w_j = 1$ and $p_j = N-b_j$. Both costs equal
$ frac(N^2(N+1),2) + sum_(u -> v) (f(v)-f(u)). $
For unit durations, an arc contributes its head’s position minus its tail’s position. For equal weights, the duration of job $j$ contributes to $N+1-f(j)$ completion times. The same order works in both cases. #lean("SameOrder","SameOrder.lean")

#head[How close can the hard instances get to two?]
Ordinary dimension is the minimum number of linear extensions whose intersection is $P$. For fractional dimension on a nonchain, list linear extensions with repetitions allowed. Each incomparable pair must occur in each direction at least $k$ times. Take the infimum of the list length divided by $k$ over all such lists and integers $k>=1$.

#note[
  *Height three* #h(1fr) $7/3 <= "fdim"(P) <= 8/3$ #linebreak()
  This range lies strictly inside the interval $(2,3)$ in the survey.
  #v(6pt)
  #line(length:100%,stroke:.5pt+rule)
  #v(4pt)
  *Height can grow* #h(1fr) $2 < "fdim"(P) < c$ for every fixed $c>2$ #linebreak()
  The #paper("Threshold.pdf",[second preprint, Theorem 1]) proves strong NP-hardness for both problems on interval orders of ordinary dimension three.
]
For example, $c=2.01$ gives hardness on the class with $2 < "fdim"(P) < 2.01$. The theorem does not classify each exact fractional dimension or every subinterval of $(2,3)$. It makes no corresponding near-two claim for MinLA.

#head[What the second Lean proof covers]
Starting from Independent Set with a supplied two-page layout, #lean("CapVerified","Cap.verified") checks the scheduling equivalences, dimension certificates and polynomial bounds on arithmetic steps and integer magnitudes. The two published source results, the direct operation count, the time to construct the realizer and the binary simulation are outside Lean.
