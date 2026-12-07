#set document(title: "Minimum Linear Arrangement · A map of graph families")
#pdf.attach("/Three-partite-Gamma-MinLA.pdf", read("/papers/Three-partite-Gamma-MinLA.pdf", encoding:none), mime-type:"application/pdf", description:"Research manuscript on three-partite Γ-oriented MinLA")
#let navy = rgb("#1b3042")
#let teal = rgb("#126a66")
#let green = rgb("#246346")
#let rust = rgb("#a74828")
#let fog = rgb("#e8eef1")
#let rule = rgb("#cad3d5")
#set page(paper: "a4", margin: (x: 41pt, top: 35pt, bottom: 43pt),
  footer: context [#line(length: 100%,stroke: .4pt + rule) #v(1pt)
    #text(font: "Arial",size: 8pt,fill: navy)[Minimum linear arrangement · Graph families #h(1fr) #counter(page).display() / 4]])
#set text(font: "Libertinus Serif", size: 12.5pt, fill: navy, lang: "en")
#set par(leading: .64em, spacing: .75em)
#let title(t) = block(below: 6pt, text(font:"Arial", size: 23pt, weight: "bold", t))
#let head(t) = block(above: 9pt,below: 3pt, text(font:"Arial", size: 14pt, weight: "bold", t))
#let src(url, words) = link(url, text(fill:teal, underline(words)))
#let doi(id, words) = src("https://doi.org/" + id, words)
#let textrow(body) = block(width:100%,inset:(top:3pt,bottom:3pt),body)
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
  inner: bound([Three-partite Γ · height at most 3], [NP-COMPLETE¹], rust, [The hard instances constructed in the manuscript have height exactly 3.],
  inner: bound([Bipartite Γ · height at most 2], [POLYNOMIAL], green, [Rafayelyan (2009) · Sargsyan (2013, 2014).])))))

#head[Why the number of parts measures height]
Height counts vertices on a longest directed path. In a transitive orientation such a path is a clique after erasing the arrows. Conversely, vertices at the same longest-path depth form an independent set. Thus height is exactly the number of parts needed.

#head[Where the 2012 theorem sits]
The class of *all transitively oriented bipartite graphs* is NP-complete for positive arc lengths. Its intersection with Γ is the green inner box. For example, the two disjoint arcs $a -> x$ and $b -> y$ have incomparable out-neighborhoods $\{x\}$ and $\{y\}$. They belong to the 2012 class. The three-vertex transitive triangle in the orange class needs three parts. #doi(old,[Sargsyan & Markosyan, pp. 50–54.])

#text(size:11pt)[¹ Current research manuscript with a Lean-checked reduction from Independent Set. The unrestricted Γ conclusion follows by inclusion and polynomial verification. The question for Γ graphs appears on p. 96 of #src(label13+"#page=3",[Sargsyan’s 2013 paper]). The orange box gives a worst-case classification of a family. #src("https://github.com/hsimprovis/gamma-minla/blob/main/papers/Three-partite-Gamma-MinLA.pdf",[Companion manuscript.]) #src("https://github.com/hsimprovis/gamma-minla/tree/main/lean/three-partite",[Lean development.])]
#v(4pt)
#text(size:10.4pt,fill:teal)[The companion manuscript is also embedded in this PDF.]

#pagebreak()
#title[Results with a given orientation]
#head[The Γ-oriented line of work]
#entry([Bipartite Γ · 2009],poly,[Levon R. Rafayelyan constructs an optimal ordering and gives its cost. The vertices in each part can be sorted using nested neighborhoods. #src(rafa,[The Minimum Linear Arrangement Problem on Bipartite Γ-oriented Graphs.])])
#entry([Transitive bipartite · 2012],hard,[H. E. Sargsyan and S. Ye. Markosyan reduce undirected MinLA to this class. The corrected interpretation uses the positive arc length and one arc from each shared predecessor to each endpoint. The accompanying audit verifies the original threshold with a replacement reverse proof. #doi(old,[Published article.])])
#entry([Bipartite Γ · 2013 and 2014],poly,[Hovhannes E. Sargsyan proves his labeling algorithm optimal on this class in 2013 and develops a recursive proof in 2014. In 2013 he also asks whether general Γ-oriented MinLA is NP-complete. #src(label13,[CSIT algorithm and question.]) #doi(rec,[Recursive approach.])])
#entry([Further Γ subclasses · 2014],poly,[Sargsyan’s dissertation treats the $Gamma_"min"^+$-ordered subclass, as defined in his §3.3, and its closure under ordinal sums. An ordinal sum adds every arc from an earlier component to a later component. His Theorem 3.5.3 also gives optimality on ordinal sums of bipartite Γ components, which can have arbitrarily large height. #src(thesis+"#page=12",[Theorems 3.3.2–3.3.4.]) #src(thesis+"#page=15",[Theorem 3.5.3.])])
#entry([Three-partite Γ · current manuscript],hard,[The reduction constructs a three-layer graph from Independent Set. Sources point to all sinks. Each middle receives arrows from a prefix of sources and points to a prefix of sinks. These prefixes enforce nesting. The decision equivalence is formalized in #raw("Gamma.Reduction.correct"). See the accompanying manuscript and Lean sources.])

#head[Other precedence structures]
#entry([General directed acyclic graphs],hard,[Shimon Even and Yossi Shiloach, _NP-Completeness of Several Arrangement Problems_ (1975), Technion TR 43. The report’s DAG result is also recorded in Shiloach’s 1979 paper. #src("https://cir.nii.ac.jp/crid/1572543024473274624",[Report record.]) #doi("10.1137/0208002",[Shiloach’s account.])])
#entry([Rooted tree precedence],poly,[D. Adolphson and T. C. Hu give an $O(n log n)$ algorithm for the rooted-tree ordering problem (1973). #doi("10.1137/0125042",[Optimal Linear Ordering.])])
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
#entry([Simple graphs],hard,[Michael R. Garey, David S. Johnson and Larry Stockmeyer establish hardness for the unweighted problem. A permutation certifies membership in NP. #doi("10.1016/0304-3975(76)90059-1",[Some simplified NP-complete graph problems, 1976.])])
#entry([Bipartite graphs],hard,[Even and Shiloach (1975). Cohen and coauthors explicitly attribute the bipartite restriction to their report. #src("https://cir.nii.ac.jp/crid/1572543024473274624",[TR 43 record.]) #src("https://perso.lisn.upsaclay.fr/jcohen/documents/publication/MFCS.pdf#page=1",[Attribution.])])
#entry([Interval and permutation graphs],hard,[Johanne Cohen, Fedor V. Fomin, Pinar Heggernes, Dieter Kratsch and Gregory Kucherov prove both results. Consequently the decision problem is NP-complete on comparability and cocomparability graphs, each of which contains permutation graphs. #doi(mfcs,[Optimal Linear Arrangement of Interval Graphs, 2006.])])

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

Graham Brightwell and Viresh Patel give a polynomial algorithm for *maximum* average relational distance in a linear extension. Christoph Ambühl, Monaldo Mastrolilli, Nikolaus Mutsanas and Ola Svensson establish hardness for weighted scheduling on interval orders with more general processing times. The three-partite Γ manuscript concerns *minimum* arc length, with every arc having unit weight. #doi("10.1016/j.disc.2009.10.016",[Brightwell & Patel, 2010.]) #doi("10.1007/978-3-540-72792-7_11",[Ambühl and coauthors, 2007.])

#head[Scope and further reading]
This map covers exact, unweighted MinLA results for the listed families and gives every coauthor of the works cited. The wider literature also covers approximation, implementations, parameterized algorithms and other layout objectives. Josep Díaz, Jordi Petit and Maria Serna survey those connections and their sources. #doi("10.1145/568522.568523",[A survey of graph layout problems, 2002.])
