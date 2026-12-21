"""Generate the README history and its self-contained, keyboard-controlled viewer.

Run with Python 3.10+ and Pillow 10+. Set GAMMA_MEDIA_OUTPUT to choose a
destination, or use --proof for a still contact sheet with every caption.
Pass --video to also export a chaptered MP4 with FFmpeg.
"""
from __future__ import annotations

import base64
from functools import lru_cache
from io import BytesIO
import json
from math import atan2, cos, pi, sin, sqrt
import os
from pathlib import Path
import sys
from PIL import Image, ImageDraw, ImageFont

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(os.environ.get("GAMMA_MEDIA_OUTPUT", ROOT / "media"))
OUT.mkdir(parents=True, exist_ok=True)
W, H = 1200, 756
S = 2
INK = "#102036"
BLUE = "#162D47"
LINE = "#37526B"
TEXT = "#FAF9F2"
PALE = "#C7D9EB"
TEAL = "#6DE1CA"
AMBER = "#FFCB76"
RED = "#FF9B87"
ICE = "#92BBFF"
MUTED = "#9FBAD4"

# Each frame is self-contained. The dates below refer to the cited work.
U, D, T = "Undirected MinLA", "Directed MinLA", "Scheduling"
P, N, NP, OPEN = "Polynomial time", "NP-complete", "NP-hard", "Asked in the survey"
HARD = "Strongly NP-hard"
STORY = [
    ("1974", U, "Garey, Johnson & Stockmeyer",
     "Can we order the vertices\nto keep total edge length\nwithin a given budget?",
     N, "General graphs, even without weights.\nJournal version published in 1976.", "arc", "An arrangement on a line"),
    ("1975", U, "Even & Shiloach",
     "Does splitting the vertices\ninto two independent sets\nmake MinLA easier?",
     N, "The decision problem stays hard\non bipartite graphs.", "bi", "Two parts, no directions"),
    ("1975", D, "Even & Shiloach",
     "What if every arrow must\npoint forward in the order?",
     N, "Even on directed acyclic graphs,\nan optimal ordering is hard to find.", "dag", "An acyclic orientation"),
    ("1976", U, "Goldberg & Klipker",
     "What if the graph is a tree?",
     P, "An optimal arrangement can be found.\nShiloach (1979) and Chung (1984)\ndeveloped further algorithms.", "tree", "An undirected tree"),
    ("1978", T, "Lawler",
     "Can we minimize weighted\ncompletion time with\nseries–parallel precedence?",
     P, "This scheduling algorithm also solves\ndirected MinLA on these orders.", "series", "Series and parallel composition"),
    ("1980", U, "Muradyan & Piliposyan",
     "Can we find an optimal\nnumbering of a rectangular\ngrid?",
     P, "Full rectangles admit an optimal order,\nincluding squares and ladders.", "grid", "A rectangular grid"),
    ("1980", U, "Muradyan & Piliposyan",
     "What if a complete\nmultipartite graph has\nequally sized parts?",
     "Exact solution", "The regular case includes complete\ngraphs and balanced complete\nbipartite graphs.", "multi", "Balanced complete multipartite"),
    ("1986", D, "Sidney & Steiner",
     "Can decomposition simplify\nthe ordering problem?",
     P, "A fixed bound on decomposition width\ngives an exact scheduling algorithm\nthat applies to directed MinLA.", "width", "Fixed decomposition width"),
    ("1992", U, "Juvan & Mohar",
     "Must the two parts of a\ncomplete bipartite graph\nbe equally large?",
     "Exact formula", "Arbitrary part sizes are allowed.\nEvery vertex sees the entire other part.", "complete", "Complete bipartite graphs"),
    ("1996", U, "Easton, Horton & Parker",
     "Which Halin graphs admit\nan exact algorithm?",
     P, "The tree can be a caterpillar.\nWheels are a special case.", "halin", "A wheel"),
    ("1999", D, "Thomas Bier",
     "How short can all comparable\npairs be in a linear order?",
     "Exact formula", "For dimension at most two, half the sum\nof squared degree imbalances is optimal.", "bier", "Orders of dimension ≤ 2"),
    ("2003", U, "Koji Nakano",
     "Can we replace each binary\ncoordinate of a cube by a\nlarger alphabet?",
     "Optimal ordering", "Lexicographic order is optimal on\nHamming graphs, extending Harper’s\nhypercube result (1964).", "cube", "Binary Hamming graph"),
    ("2003", U, "Horton, Easton & Parker",
     "What if we join the leaves\nof a plane tree in a cycle?",
     "Exact solutions", "The authors study recursively built\ngraphs, including special Halin cases.", "halin", "A wheel is a Halin graph"),
    ("2006", U, "Cohen, Fomin, Heggernes, Kratsch & Kucherov",
     "Does representing vertices\nby intervals help?",
     N, "MinLA stays hard on interval graphs\nand on permutation graphs.", "interval", "Overlap gives an edge"),
    ("2006", U, "Cohen, Fomin, Heggernes, Kratsch & Kucherov",
     "What if each edge marks\nan inversion between\ntwo orders?",
     N, "Permutation graphs lie in both the\ncomparability and cocomparability\nclasses. Both inherit hardness.", "perm", "An inversion is a crossing"),
    ("2006", U, "Safro  ·  Preprint",
     "What if no interval strictly\ncontains another?",
     P, "Proper interval graphs admit an\noptimal order. The same class has\na unit-interval representation.", "proper", "Equal-length intervals"),
    ("2006", D, "Ambühl & Mastrolilli",
     "What if two linear orders\ndetermine all precedences?",
     P, "The weighted scheduling result implies\na directed MinLA algorithm when the\nreachability order has dimension ≤ 2.", "dim2", "Two linear orders"),
    ("2007", T, "Ambühl, Mastrolilli, Mutsanas & Svensson",
     "What if intervals impose\nprecedence instead?",
     NP, "Weighted completion time is hard on\ninterval orders when durations and\nweights may both vary.", "jobs", "Separation gives precedence"),
    ("2007", U, "Tacbobo, Isla & Uy",
     "Which familiar families have\nexplicit cost formulas?",
     "Exact formulas", "Paths, cycles, complete graphs, stars\nand fans all have closed forms.", "fan", "Fan graph"),
    ("2008", U, "Rostami & Habibi",
     "How should the vertices\nof a Chord overlay network\nbe numbered?",
     P, "Raoufi, Rostami & Bagherinezhad\ngave a linear-time algorithm in 2013.", "chord", "Full Chord overlay on 2ᵐ IDs"),
    ("2009", D, "Rafayelyan",
     "What if a bipartite graph\nhas nested sets of\nsuccessors?",
     P, "Nesting makes the bipartite\nΓ-oriented case tractable.", "nested", "Each set contains the next"),
    ("2011", U, "Rajasingh & Arockiaraj",
     "What if we connect pairs\nof opposite cube vertices?",
     "Exact solution", "The folded hypercube has an optimal\nlayout on a path.", "fold", "A cube with antipodal edges"),
    ("2012", D, "H. E. Sargsyan & S. Ye. Markosyan",
     "Does transitivity alone\nsuffice in two parts?",
     N, "Transitively oriented bipartite graphs\ncan have incomparable successor sets.", "trans", "Transitive, without nesting"),
    ("2013", D, "Hovhannes Sargsyan",
     "Is MinLA NP-complete\non Γ-oriented graphs\nin general?",
     "Open in 2013", "The labeling algorithm is optimal\nin two parts. The general question\nremained open.", "2013", "Two parts with nested successors"),
    ("2014", U, "Alexander Setzer  ·  Preprint",
     "Did the outerplanar result\nsettle unrestricted MinLA?",
     "A different restriction", "The earlier algorithm also requires\na crossing-free drawing. That extra\ncondition can change the optimum.", "outer", "An outerplanar graph"),
    ("2014", D, "Hovhannes Sargsyan",
     "Can we combine tractable\nΓ-oriented orders?",
     P, "Ordinal sums of bipartite Γ orders\nremain tractable. This allows\narbitrarily large height.", "ord", "Three antichains in order"),
    ("2015", U, "Mirzaei & Kfoury  ·  Preprint",
     "Which other Halin graphs\ncan we solve?",
     P, "The underlying tree may satisfy a\nrecursive balance condition.", "halin2", "Special Halin families"),
    ("2015", U, "Miller, Sundara Rajan, Parthiban & Rajasingh",
     "Can we number an\nincomplete hypercube\noptimally?",
     P, "The paper treats the standard initial\nsegment of binary labels.", "inc", "Seven of the eight cube vertices"),
    ("2015", U, "Daniel Lokshtanov  ·  Preprint",
     "Does a small vertex cover\nhelp?",
     P, "For any fixed bound on the vertex cover\nnumber, an exact algorithm follows\nfrom fixed-parameter tractability.", "cover", "A vertex cover"),
    ("2016", U, "Fellows, Hermelin, Rosamond & Shachnai",
     "What other fixed bounds\nmake MinLA tractable?",
     P, "Bound the maximum leaf number,\nor the edge clique cover number.\nEither bound suffices.", "leaf", "A spanning tree"),
    ("2016", U, "D. H. Muradian",
     "What about a grid with\ntwo layers?",
     "Exact ordering", "The result covers three-dimensional\ngrids of size 2 × m × n.", "two", "Two rectangular layers"),
    ("2017", U, "Arockiaraj, Abraham, Quadras & Shalini",
     "Can a cube with locally\ntwisted connections still\nbe laid out optimally?",
     P, "A linear layout solves the locally twisted\ncube case.", "twist", "Locally twisted cube"),
    ("2018", D, "Bier & Zaguia",
     "When is a degree bound\nfor directed MinLA exact?",
     "Dimension at most two", "Equality characterizes transitively closed\norders of dimension at most two.", "dim", "Two orders on the same elements"),
    ("2018", T, "Prot & Bellenguez-Morineau",
     "How hard is weighted\ncompletion time between\nfractional dimensions 2 and 3?",
     OPEN, "The question covers all precedence\norders with 2 < fdim(P) < 3.", "axis", "Weighted completion time"),
    ("2018", T, "Prot & Bellenguez-Morineau",
     "Could equal weights make\ninterval-order scheduling\npolynomial?",
     OPEN, "Minimize total completion time.\nJob durations may still vary.", "unweighted", "Equal weights on interval orders"),
    ("2018", U, "Jiang, Liu, Parthiban & Sundara Rajan",
     "What if two smaller cubes\nare joined by a matching?",
     P, "Bijective connection networks include\nMöbius, crossed, twisted, locally twisted,\nspined and Z-cubes.", "bij", "Two squares joined by a matching"),
    ("2019", U, "Arockiaraj, Liu & Shalini",
     "Can we solve enhanced\nhypercubes?",
     "Exact solution", "The 2019 article appeared online in 2018.\nEmbedding into a path gives an optimal\nlinear arrangement.", "enhanced", "Enhanced cubes"),
    ("2021", U, "Abraham & Arockiaraj",
     "What happens in products\nof cube networks with paths?",
     "Exact solutions", "The paper treats specific hypercube,\nfolded, complete Josephus and locally\ntwisted cube products.", "product", "A cube × path example"),
    ("2021", U, "Stalin Mary, Parthiban, Rajasingh & Manuel",
     "How short can a layout of\na recursive circulant be?",
     "Exact solution", "The path embedding solves RC(2ⁿ, 4)\nfor even n ≥ 2.", "circ", "Sixteen vertices at offsets 1 and 4"),
    ("2023", U, "Sundara Rajan, Berin Greeni & Leo Joshwa",
     "Can a recursive graph\nstructure give an exact\narrangement?",
     "Exact solution", "The authors give the minimum for\ngeneralized Sierpiński graphs S(n, m)\nwith n ≥ 2 and m ≥ 3.", "sier", "Sierpiński graph S(3, 3)"),
    ("2025", U, "G. Caroline Vincy & M. David Raj",
     "Can we arrange powers of\nthe complement of an\n11-cycle?",
     "Exact solution", "First published online in 2024, the\npaper gives the minimum for these\nCartesian powers.", "eleven", "The complement of an 11-cycle"),
    ("2025", U, "Leo Joshwa, Sundara Rajan, Rajalaxmi & Cangul",
     "Which extended Sierpiński\nnetworks have an exact\nlinear arrangement?",
     "First cases", "For S⁺⁺(p, q) with p ≥ 2, the authors\nobtain the minimum for q = 3 and 4.", "ext34", "Four copies joined in pairs"),
    ("2026", U, "Leo Joshwa, Sundara Rajan & Rajalaxmi",
     "Can we remove the upper\nlimit on q?",
     "General case", "The result now covers S⁺⁺(p, q) for\nevery p ≥ 2 and q ≥ 3.", "ext", "An example with q = 3"),
    ("2026", U, "Aishwarya, Sundara Rajan, Rajalaxmi & Emilet",
     "Which hiked hypercubes\nhave an exact layout?",
     "Exact solution", "The paper treats the initial segments\nS = {1, …, j} for 1 ≤ j ≤ n.", "hike", "Underlying binary cube"),
    ("2026", U, "Das & Needleman  ·  Preprint",
     "What if the graph is the\ncomplement of a bipartite\ngraph?",
     N, "The bipartite maximum result implies\nthis minimum result by complementation.", "co", "Two cliques"),
    ("2026", U, "Édouard Bonnet  ·  Preprint",
     "What if every vertex of a\nbipartite graph has exactly\nthree neighbors?",
     NP, "The preprint proves hardness even\nfor constant-factor approximation.", "cubic", "A cubic bipartite graph"),
    ("2026", D, "Hovhannes Sargsyan  ·  Preprint",
     "What changes when a\nΓ-oriented graph gains\na third part?",
     N, "Height three suffices.\nThis answers the 2013 question.", "gamma", "Every source reaches every sink"),
    ("2026", D, "Hovhannes Sargsyan  ·  Preprint",
     "Where does the complexity\nchange within Γ?",
     "Two parts versus three", "Two parts admit a polynomial algorithm.\nAllowing three makes the decision\nproblem NP-complete.", "layers", "Height equals the number of parts needed"),
    ("2026", T, "Hovhannes Sargsyan  ·  Preprint",
     "What becomes of the two\n2018 scheduling questions?",
     HARD, "Both are hard on height-three interval\norders. The weighted case stays hard\neven with unit processing times.", "band", "Both questions answered"),
    ("2026", T, "Hovhannes Sargsyan  ·  Preprint",
     "How close to two can the\nhard instances get?",
     "Strongly NP-hard", "For every fixed c > 2, both problems\nremain hard with 2 < fdim(P) < c\nand ordinary dimension three.", "cap", "The upper bound approaches 2"),
]


@lru_cache(None)
def font(kind, pt):
    names = {
        "body": ("segoeui.ttf", "DejaVuSans.ttf"),
        "bold": ("segoeuib.ttf", "DejaVuSans-Bold.ttf"),
        "serif": ("cambria.ttc", "DejaVuSerif.ttf"),
        "digits": ("cambriab.ttf", "DejaVuSerif-Bold.ttf"),
        "mono": ("consolab.ttf", "DejaVuSansMono-Bold.ttf"),
    }
    for name in names[kind]:
        try:
            return ImageFont.truetype(name, pt*S)
        except OSError:
            pass
    raise OSError("Install Segoe UI and Cambria, or the DejaVu fonts.")


def label(x, y, t, pt, ink=TEXT, kind="body", anchor="lm", width=0):
    if width:
        while font(kind, pt).getlength(t) > width*S and pt > 15:
            pt -= 1
        assert font(kind, pt).getlength(t) <= width*S, t
    draw.text((x*S, y*S), t, fill=ink, font=font(kind, pt), anchor=anchor)


def stroke(pts, ink=LINE, w=2):
    draw.line([(round(x*S), round(y*S)) for x, y in pts],
              fill=ink, width=round(w*S), joint="curve")


def segment(x, y, a, b, ink=LINE, w=2):
    stroke([(x, y), (a, b)], ink, w)


def dot(x, y, r, ink):
    draw.ellipse(((x-r)*S, (y-r)*S, (x+r)*S, (y+r)*S), fill=ink)


def rect(x, y, a, b, r, ink):
    draw.rounded_rectangle((x*S, y*S, a*S, b*S), r*S, fill=ink)


def ease(x):
    x = max(0, min(1, x))
    return x*x*(3-2*x)


def arrow(x, y, a, b, ink, size=12):
    angle = atan2(b-y, a-x)
    draw.polygon([(round(S*(a-r*cos(angle+t))), round(S*(b-r*sin(angle+t))))
                  for r, t in [(0, 0), (size, .48), (size, -.48)]], fill=ink)


def network(nodes, edges, colors, t, directed=False, radius=10):
    for k, (s, e) in enumerate(edges):
        x, y = nodes[s]
        u, v = nodes[e]
        size = max(1, sqrt((u-x)**2 + (v-y)**2))
        prog = ease(t*1.48-.48*k/max(1,len(edges)-1))
        ink = colors[s] if directed else ICE
        f = (1 - (radius+4)/size) if directed else 1
        a, b = x+(u-x)*f*prog, y+(v-y)*f*prog
        segment(x,y,u,v,LINE,1.5)
        segment(x,y,a,b,ink,2.6)
        if directed and prog > .12:
            arrow(x,y,a,b,ink,13)
    for j, (x,y) in enumerate(nodes):
        r = radius + 2*sin(pi*ease(t*1.8-j/len(nodes)*.8))
        dot(x,y,r+4,INK)
        dot(x,y,r,colors[j])
        dot(x,y,r*.4,BLUE)


def graph(kind, t):
    # The coordinate system for the diagrams is the right-hand panel.
    if kind == "arc":
        arcs = [(0,2),(1,4),(2,5),(0,5),(3,5),(1,2),(2,3)]
        count = 6
        xs = [736+i*320/(count-1) for i in range(count)]
        for j,(l,r) in enumerate(arcs):
            a, b = xs[l], xs[r]
            k = ease(t*1.55-.55*j/len(arcs))
            up = (-1 if j in (0,3,4,6) else 1)
            points = [(a+(b-a)*s/42, 276+up*(b-a)**.75*1.75*sin(pi*s/42)) for s in range(43)]
            stroke(points,LINE,2)
            stroke(points[:2+int(41*k)],TEAL if up<0 else AMBER,3)
        for j,x in enumerate(xs):
            dot(x,276,14,INK);dot(x,276,10,TEXT)
            label(x,413,str(j+1),21,PALE,"mono","mm")
    elif kind in ("bi", "nested", "trans","dag","gamma","ord","cubic","co"):
        if kind in ("gamma","ord","dag"):
            nodes = [(743,169+i*93) for i in range(3)] + [(896,217+i*93) for i in range(2)] + [(1049,177+i*93) for i in range(3)]
            edges = [(i,j) for i in range(3) for j in range(5,8)]
            # Nested neighborhoods. Smaller source index means more successors.
            edges += [(0,3),(0,4),(1,4),(3,5),(3,6),(4,5)]
            if kind=="ord":
                edges += [(i,j) for i in range(3) for j in (3,4) if (i,j) not in edges]
                edges += [(i,j) for i in (3,4) for j in range(5,8) if (i,j) not in edges]
            if kind=="dag":
                edges = [(0,3),(1,3),(1,4),(2,4),(3,5),(3,7),(4,6),(4,7)]
            # Offset the center layer to keep direct arcs clear of the vertices.
            nodes[3], nodes[4] = (896,195), (896,334)
            network(nodes,edges,[TEAL]*3+[AMBER]*2+[ICE]*3,t,True,12)
        else:
            nodes = [(x,148+72*j) for x in (775,1017) for j in range(4)]
            sets = [[0,2],[1,2,3],[0,3],[1,3]] if kind in ("bi","trans","co") else [range(k) for k in (4,3,2,1)]
            if kind=="cubic":
                sets = [[j for j in range(4) if i!=j] for i in range(4)]
            edges = [(i,j+4) for i,row in enumerate(sets) for j in row]
            if kind=="co":
                edges += [(a+i,a+j) for i in range(4) for j in range(i+1,4) for a in (0,4)]
                nodes=[(x+i*105,180+j*164) for x in (729,961) for i in range(2) for j in range(2)]
            network(nodes,edges,[TEAL]*4+[AMBER]*4,t,kind not in ("bi","cubic","co"),13)
    elif kind in ("tree","halin","series","root"):
        nodes = [(896,142),(808,242),(984,242),(738,350),(844,350),(948,350),(1054,350)]
        edges = [((i-1)//2,i) for i in range(1,7)]
        if kind=="halin":
            nodes=[(896,270)]+[(896+122*cos(i*pi/4),270+122*sin(i*pi/4)) for i in range(8)]
            edges=[(0,i) for i in range(1,9)]+[(i,1+i%8) for i in range(1,9)]
        if kind=="series":
            nodes = [(726,264),(840,168),(840,356),(960,168),(960,356),(1066,264)]
            edges = [(0,1),(0,2),(1,3),(2,4),(3,5),(4,5)]
        network(nodes,edges,[AMBER]+[TEAL]*(len(nodes)-1),t,kind in ("series","root"),12)
    elif kind in ("grid","two","cube","inc","twist","fold","enhanced"):
        variant = kind
        if variant not in ("two", "grid"):
            kind = "cube"
        w,h = {"grid":(5,4),"two":(4,3),"cube":(2,2)}[kind]
        z = 1 if kind=="grid" else 2
        space = 73 if w==5 else (83 if w==4 else 176)
        dep = 0 if z==1 else (43 if w==4 else 75)
        pts = [(896+(i-(w-1)/2)*space+dep*(k-.5),265+(j-(h-1)/2)*space-dep*(k-.5))
               for k in range(z) for j in range(h) for i in range(w)]
        edges = [(i,i+1) for i in range(w*h*z) if i%w<w-1]
        edges += [(i,i+w) for i in range(w*h*z) if i//w%h<h-1]
        if z==2:
            edges += [(i,i+w*h) for i in range(w*h)]
        if variant == "inc":
            pts.pop()
            edges = [(i,j) for i,j in edges if max(i,j)<7]
        if variant in ("fold","enhanced"):
            edges += [(i,7-i) for i in range(4)]
        if variant == "twist":
            edges[-4:] = [(0,4),(1,7),(2,6),(3,5)]
        network(pts,edges,[TEAL]*(w*h)+[AMBER]*(w*h),t,False,8 if w>2 else 12)
    elif kind in ("interval","proper","jobs","unweighted","weighted"):
        pairs = [(0,4),(2,8),(3,5),(6,9),(8.5,11)] if kind!="proper" else [(0,3),(1,4),(3.5,6.5),(5,8),(8,11)]
        for i,(a,b) in enumerate(pairs):
            x,y = 742+28*a,161+i*49
            end = 742+28*b
            col = [ICE,TEAL,AMBER,ICE,TEAL][i]
            segment(x,y,end,y,LINE,3)
            end = x+(end-x)*ease(1.5*t-.12*i)
            segment(x,y,end,y,col,8)
            for u in (x,end):
                segment(u,y-11,u,y+11,col,3)
        if kind in ("jobs","weighted","unweighted"):
            x=735
            for j,w in enumerate([1]*5 if kind=="weighted" else [2,5,2,3,4]):
                u=x+w*(64 if kind=="weighted" else 20)
                rect(x,392,x+(u-x-4)*ease(1.55*t-j*.135),421,3,[ICE,TEAL,AMBER,ICE,TEAL][j])
                x=u
    elif kind in ("multi","complete","fan","outer","chord","circ","eleven","ext"):
        if kind in ("multi","complete"):
            n = 3 if kind == "multi" else 4
            pts = [(771,171+92*i) for i in range(3)]+[(1021,263+(i-(n-1)/2)*79) for i in range(n)]
            edges = [(i,j+3) for i in range(3) for j in range(n)]
            network(pts,edges,[TEAL]*3+[AMBER]*n,t)
        elif kind == "ext":
            # S++(2,3) is a K4 with each vertex expanded to a triangle.
            centers = [(896,142),(736,392),(1056,392),(896,290)]
            pts, edges, corners = [], [], {}
            for i,(x,y) in enumerate(centers):
                k = len(pts)
                edges.extend([(k,k+1),(k+1,k+2),(k+2,k)])
                for j,(u,v) in enumerate(centers):
                    if i == j:
                        continue
                    a = atan2(v-y,u-x)
                    corners[i,j] = len(pts)
                    pts.append((x+44*cos(a),y+44*sin(a)))
            edges += [(corners[i,j],corners[j,i]) for i,j in corners if i<j]
            network(pts,edges,[TEAL]*3+[AMBER]*3+[ICE]*3+[RED]*3,t,False,7)
        else:
            n = {"chord":8,"eleven":11,"circ":16}.get(kind,7)
            pts = [(896+140*sin(2*pi*i/n),267-140*cos(2*pi*i/n)) for i in range(n)]
            offsets = {"chord":[1,2,4],"eleven":[2,3,4,5],"circ":[1,4]}.get(kind,[1])
            edges = [(i,(i+d)%n) for i in range(n) for d in offsets if 2*d<n or i<d]
            if kind in ("fan","outer"):
                edges += [(0,i) for i in range(2,n-1)]
            network(pts,edges,[AMBER]+[TEAL]*(n-1),t,False,9)
    elif kind=="dim":
        perm = [2,0,3,1,4]
        nodes=[(748+i*74,y) for y in [172,352] for i in range(5)]
        network(nodes,[(i,5+p) for i,p in enumerate(perm)],[TEAL]*5+[AMBER]*5,t)
        for j,x in enumerate([748+i*74 for i in range(5)]):
            label(x,135,"ABCDE"[j],22,TEXT,"mono","mm")
            label(x,390,"ABCDE"[perm.index(j)],22,TEXT,"mono","mm")
    elif kind=="sier":
        pts=[];edges=[]
        def triangle(x,y,r,depth):
            if depth==0:
                a=len(pts)
                pts.extend([(x,y-r),(x-r*.866,y+r*.5),(x+r*.866,y+r*.5)])
                edges.extend([(a,a+1),(a+1,a+2),(a+2,a)])
                return [a,a+1,a+2]
            a,b,c=[triangle(x+u,y+v,r*.42,depth-1) for u,v in [(0,-r*.58),(-r*.502,r*.29),(r*.502,r*.29)]]
            edges.extend([(a[1],b[0]),(a[2],c[0]),(b[2],c[1])])
            return [a[0],b[1],c[2]]
        triangle(896,305,171,2)
        network(pts,edges,[TEAL]*9+[ICE]*9+[AMBER]*9,t,False,6)
    elif kind in ("axis","band","cap"):
        axis(kind,t)
    else:
        raise ValueError(kind)


def axis(kind,t):
    segment(734,300,1058,300,PALE,2)
    for i in range(13):
        x=734+i*27
        segment(x,292 if i%4==0 else 296,x,309 if i%4==0 else 304,PALE,2)
    for x,word in zip([734,842,950,1058],["2","7/3","8/3","3"]):
        label(x,334,word,24,PALE,"digits","mm")
    a,b={"axis":(734,1058),"band":(842,950),"cap":(734,950)}[kind]
    if kind=="cap":
        b=734+216/(1+7*t)
    else:
        b=a+(b-a)*(.12+.88*ease(t))
    color=AMBER if kind=="axis" else RED
    segment(a,262,b,262,color,9)
    for x in [a,b]:
        dot(x,262,10,color)
        if kind!="band": dot(x,262,6,BLUE)
    label(896,184,{"axis":"2 < fdim(P) < 3","band":"7/3 ≤ fdim(P) ≤ 8/3","cap":"2 < fdim(P) < c"}[kind],31,TEXT,"digits","mm")
    if kind=="cap": label(b,226,"c",25,RED,"serif","mm")
    if kind!="cap":
        label(896,390,"Open interval" if kind=="axis" else "Height three",22,PALE,"body","mm")
    else: label(896,390,"Height can grow",22,PALE,"body","mm")


# Each chain runs from a superclass to a subclass. Blank labels supply
# context only. A statement of hardness propagates outwards, never inwards.
POL = "Polynomial"
ASK = "Open then"
G = ("All graphs", N)
B = ("Bipartite", N)
DAG = ("Acyclic digraphs", N)
TR = ("Transitive digraphs", N)
PER = ("Perfect graphs", N)
INT = ("Interval graphs", N)
HAL = ("Halin graphs", "")
GA = ("Γ-oriented", "")
IO = ("Interval orders", NP)
LAYER = {
    "arc": [G],
    "bi": [G,B],
    "dag": [DAG],
    "tree": [G,B,("Forests",POL),("Trees",POL)],
    "series": [("Precedence orders",""),("Series–parallel",POL)],
    "grid": [G,B,("Rectangular grids",POL)],
    "multi": [G,("Complete multipartite",""),("Equal part sizes",POL)],
    "width": [DAG,("Fixed decomposition width",POL)],
    "complete": [G,B,("Complete bipartite",POL)],
    "halin": [G,HAL,("Caterpillar base",POL),("Wheels",POL)],
    "bier": [DAG,("Transitively closed",""),("Dimension ≤ 2",POL)],
    "cube": [G,("Hamming graphs",POL),("Hypercubes",POL)],
    "interval": [G,PER,("Chordal graphs",N),INT],
    "proper": [G,("Chordal graphs",N),INT,("Proper = unit interval",POL)],
    "dim2": [DAG,("Reachability dimension ≤ 2",POL)],
    "jobs": [("Weighted completion time",NP),IO],
    "fan": [G,("Outerplanar",""),("Fans",POL)],
    "chord": [G,("Circulants",""),("Full Chord, 2ᵐ IDs",POL)],
    "nested": [DAG,GA,("Bipartite Γ",POL)],
    "ord": [DAG,GA,("Ordinal sums of bipartite Γ",POL)],
    "outer": [G,("Planar graphs",""),("Outerplanar","Extra constraint")],
    "halin2": [G,HAL,("Recursively balanced base",POL)],
    "cover": [G,("Bounded vertex cover",POL)],
    "leaf": [G,("Bounded max. leaf number",POL)],
    "two": [G,B,("3D rectangular grids",""),("Two layers",POL)],
    "dim": [DAG,TR,("Dimension ≤ 2",POL)],
    "unweighted": [("Equal weights",""),("Interval orders",ASK)],
    "axis": [("Weighted completion time",NP),("All orders with 2 < fdim < 3",ASK)],
    "product": [G,("Cartesian products",""),("Hypercube × path",POL)],
    "sier": [G,("Sierpiński S(n, m)",POL)],
    "co": [G,PER,("Co-bipartite",N)],
    "cubic": [G,B,("Subcubic bipartite",N),("Cubic bipartite",N)],
    "layers": [DAG,TR,("Γ-oriented",N),("At most three parts",N),("Bipartite Γ",POL)],
    "band": [("Interval orders",HARD),("Height 3, dimension 3",HARD)],
    "cap": [("Interval orders",HARD),("Dimension 3, 2 < fdim < c",HARD)],
    "fold": [G,("Folded hypercubes",POL)],
    "inc": [G,B,("Incomplete hypercubes",POL)],
    "twist": [G,("Locally twisted cubes",POL)],
    "bij": [G,("Bijective connection graphs",POL),("Hypercubes",POL)],
    "enhanced": [G,("Enhanced hypercubes",POL),("Folded hypercubes",POL)],
    "eleven": [G,("Cartesian powers",""),("Powers of K₁₁ − C₁₁",POL)],
    "ext34": [G,("Extended Sierpiński",""),("p ≥ 2, q = 3 or 4",POL)],
    "ext": [G,("Extended Sierpiński",""),("p ≥ 2, q ≥ 3",POL)],
    "circ": [G,("Circulants",""),("RC(2ⁿ, 4), n even",POL)],
    "hike": [G,("Hiked hypercubes",""),("S = {1, …, j}",POL)],
}
ALIASES = {"ext34":"ext","dim2":"dim","bier":"dim","perm":"dim","product":"cube","bij":"cube",
           "hike":"cube","halin2":"halin","leaf":"tree","cover":"tree",
           "width":"series","layers":"nested"}


def tone(value):
    if value in (N,NP,HARD):
        return RED
    if value in (ASK,OPEN,"Open in 2013","Extra constraint","A different restriction"):
        return AMBER
    return TEAL if value else MUTED


def outline(x,y,a,b,ink,fill=None,w=2):
    draw.rounded_rectangle((x*S,y*S,a*S,b*S),16*S,fill=fill,outline=ink,width=w*S)


def row(x,y,a,title,status):
    label(x,y,title,23,TEXT,"bold",width=a-x-(179 if status else 0))
    label(a,y,status,21,tone(status),"bold","rm",168)


def overlap(kind,t):
    perm = kind=="perm"
    current = kind=="gamma"
    outer = PER if perm else TR
    upper = ("Comparability",N) if perm else ("Transitive bipartite",N)
    lower = ("Cocomparability",N) if perm else ("Γ-oriented",N if current else ASK if kind=="2013" else "")
    middle = ("Permutation graphs",N) if perm else ("Bipartite Γ",POL)
    outline(599,76,1158,504,LINE)
    row(619,104,1137,*outer)
    dy = int(22*(1-ease(t)))
    rect(617,132,1140,367,14,BLUE)
    rect(617,227+dy,1140,486,14,BLUE)
    rect(619,229+dy,1138,365,14,"#203D54")
    outline(617,132,1140,367,RED)
    outline(617,227+dy,1140,486,RED if current or perm else AMBER if kind=="2013" else ICE)
    row(638,156,1119,*upper)
    row(638,257+dy,1119,*middle)
    row(638,398,1119,*lower)
    label(638,195,"Orientable transitively" if perm else "No nesting requirement",21,PALE)
    label(638,447,"Complement is a comparability graph" if perm else "Successor sets are nested",21,PALE)
    if not perm:
        # Two disjoint arcs are transitive bipartite but not Γ. The
        # transitive triangle is Γ but cannot be bipartite.
        network([(994,184),(994,208),(1096,184),(1096,208)],
                [(0,2),(1,3)],[TEAL,TEAL,AMBER,AMBER],t,True,6)
        network([(965,466),(1037,425),(1109,466)],[(0,1),(1,2),(0,2)],
                [TEAL,AMBER,ICE],t,True,7)
    label(638,313+dy*.5,"Intersection",21,ICE,"bold")
    if perm:
        nodes=[(824+i*60,y) for y in [293,343] for i in range(5)]
        network(nodes,[(i,5+p) for i,p in enumerate([2,0,3,1,4])],[TEAL]*5+[AMBER]*5,t,False,6)
    else:
        nodes=[(x,295+i*25) for x in [852,1040] for i in range(3)]
        network(nodes,[(i,3+j) for i in range(3) for j in range(3-i)],[TEAL]*3+[AMBER]*3,t,True,6)


def chain_for(kind,year):
    if kind=="halin" and year=="2003":
        return [G,HAL,("Selected constructions",POL)]
    return LAYER[kind]


def panel(canvas,kind,t,caption,year):
    global draw
    if kind in ("perm","trans","gamma","2013"):
        overlap(kind,t)
        return
    chain = chain_for(kind,year)
    for i,(name,status) in enumerate(chain):
        inset = 16*i
        x,y,a,b = 599+inset,76+51*i,1158-inset,504-12*i
        if i==len(chain)-1:
            d = round((1-ease(t))*10)
            outline(x-d,y-d,a+d,b+d,tone(status),BLUE,3)
        else:
            outline(x,y,a,b,LINE)
        row(x+18,y+26,a-18,name,status)
    if kind=="layers":
        nodes=[(x,343+i*28) for x in (776,980) for i in range(3)]
        network(nodes,[(i,3+j) for i in range(3) for j in range(3-i)],[TEAL]*3+[AMBER]*3,t,True,7)
        label(879,427,"Height ≤ 2",23,TEAL,"bold","mm")
        return
    if kind=="cover":
        caption = "A tree with a two-vertex cover"
    if kind=="leaf":
        caption = "A tree with four leaves"
    if kind=="halin2":
        caption = "An example with a star as its tree"
    if kind=="width":
        caption = "A series–parallel example"
    # Render the drawing in local coordinates, then center it inside the
    # smallest family. The class caption remains at full type size.
    saved = draw
    layer = Image.new("RGB",(1110*S,445*S),BLUE)
    draw = ImageDraw.Draw(layer)
    graph(ALIASES.get(kind,kind),t)
    draw = saved
    left,top,right,bottom = (689,98,1103,440)
    if kind in ("axis","band","cap"):
        left,top,right,bottom = (715,155,1077,413)
    elif kind in ("gamma","tree","dag","ord","series","width","leaf","cover","grid","proper","interval"):
        top,bottom=117,398
    box = layer.crop((left*S,top*S,right*S,bottom*S))
    h = b-y-93
    scale = min((a-x-40)*S/box.width,h*S/box.height)
    box = box.resize((round(box.width*scale),round(box.height*scale)),Image.Resampling.LANCZOS)
    canvas.paste(box, (int((a+x)*S/2-box.width/2),int((y+49+h/2)*S-box.height/2)))
    label((a+x)/2,b-25,caption,20,PALE,"body","mm",a-x-28)


def lines(text,y,pt,step,kind,ink):
    parts = text.splitlines()
    while max(font(kind,pt).getlength(line) for line in parts)>530*S:
        pt -= 1
    for i,line in enumerate(parts):
        label(44,y+i*step,line,pt,ink,kind)


YEARS = sorted({int(entry[0]) for entry in STORY})
assert [str(y) for y in YEARS] == list(dict.fromkeys(entry[0] for entry in STORY))
CONTRIBUTIONS = {
    "gamma": "Theorem 1 · MinLA",
    "layers": "Theorem 1 · Two vs. three",
    "band": "Theorem 2 · Scheduling",
    "cap": "Threshold paper · Theorem 1",
}
ASKED = {
    "2013": ("Sargsyan", ("Is MinLA NP-complete on", "Γ-oriented graphs?"),
             "gamma", "NP-complete in three parts"),
    "axis": ("Prot & Bellenguez-Morineau", ("How hard is weighted completion", "time for 2 < fdim(P) < 3?"),
             "band", "Strongly NP-hard"),
    "unweighted": ("Prot & Bellenguez-Morineau", ("How hard is scheduling with", "equal weights on interval orders?"),
                   "band", "Strongly NP-hard"),
}
# Use scene positions so seeking backwards restores the historical state.
MILESTONES = {entry[6]: i for i,entry in enumerate(STORY)
              if entry[6] in ASKED or entry[6] in CONTRIBUTIONS}


def question_state(index):
    result = []
    for key,(author,lines,answer_key,answer) in ASKED.items():
        start = MILESTONES[key]
        end = MILESTONES[answer_key]
        if index >= start:
            result.append(dict(year=STORY[start][0], author=author, question=" ".join(lines),
                               answer=STORY[end][0]+" · "+answer if index>=end else ""))
    return result


def year_x(year):
    # A fixed calendar scale, including gaps between published results.
    return 80 + (year - YEARS[0]) * (W - 160) / (YEARS[-1] - YEARS[0])


def timeline(index,t):
    current = int(STORY[index][0])
    previous = int(STORY[max(0,index-1)][0])
    active = year_x(current)
    cursor = year_x(previous + (current-previous)*ease(t))
    left, right = year_x(YEARS[0]), year_x(YEARS[-1])
    segment(left,539,right,539,LINE)
    segment(left,539,cursor,539,AMBER,3)
    for year in range(YEARS[0], YEARS[-1]+1):
        x = year_x(year)
        color = AMBER if x <= cursor else MUTED
        major = year in (YEARS[0],YEARS[-1]) or (year%5 == 0 and left+80 <= x <= right-80)
        length = 8 if major else 4
        segment(x,539-length,x,539+length,color,1.5)
        if year in YEARS:
            dot(x,539,4,color)
        # Keep the highlighted year legible even on consecutive dates.
        if major and abs(x-active) >= 80:
            label(x,571,str(year),21,PALE if year<current else MUTED,"mono","mm")
    dot(active,539,9,AMBER)
    dot(active,539,4,INK)
    rect(active-39,554,active+39,588,9,AMBER)
    label(active,571,str(current),24,INK,"mono","mm")


GUIDE = (
    ("FAMILY INCLUSION", ICE, "An inner outline marks a subclass.",
     "An overlap shows the intersection."),
    ("POLYNOMIAL TIME", TEAL, "An algorithm for a family also",
     "works on every subclass."),
    ("NP-HARDNESS", RED, "Hardness on a subclass carries",
     "over to every larger family."),
)


def question_strip(index):
    # Replace one reading tip at a time with a question. Once introduced,
    # its text stays fixed and only the answer line changes.
    questions = question_state(index)
    rect(0,605,W,H,0,BLUE)
    for i,(_,lines,_,_) in enumerate(ASKED.values()):
        x = 42+i*379
        if i:
            segment(x-21,624,x-21,735,LINE)
        if i>=len(questions):
            title,color,one,two = GUIDE[i]
            label(x,640,title,20,color,"mono")
            label(x,679,one,21,PALE,width=339)
            label(x,708,two,21,PALE,width=339)
            continue
        item = questions[i]
        label(x,630,item["year"]+" · "+item["author"],19,ICE,"bold",width=339)
        label(x,664,lines[0],22,TEXT,"body",width=339)
        label(x,691,lines[1],22,TEXT,"body",width=339)
        status = item["answer"]
        color = TEAL if status else AMBER
        if status:
            stroke([(x,726),(x+5,731),(x+15,719)],color,3)
        else:
            dot(x+7,726,7,color)
            dot(x+7,726,4,BLUE)
        label(x+25,725,status or "Open question",21,color,"bold",width=315)


def page(index,t):
    global draw
    year,area,author,q,status,detail,kind,caption = STORY[index]
    canvas = Image.new("RGB",(W*S,H*S),INK)
    draw = ImageDraw.Draw(canvas)
    label(44,38,area.upper(),21,ICE,"mono")
    label(599,38,"FAMILY INCLUSION" if area!=T else "SCHEDULING RESTRICTIONS",21,ICE,"mono")
    label(1156,38,f"{index+1:02} / {len(STORY):02}",21,MUTED,"mono","rm")
    segment(44,64,556,64,LINE)
    label(42,119,year,84,AMBER,"digits")
    if kind in CONTRIBUTIONS:
        label(551,105,"THIS REPOSITORY",21,TEAL,"mono","rm")
        label(551,137,CONTRIBUTIONS[kind],21,TEXT,"bold","rm",298)
    label(45,184,author,24,PALE,"bold",width=523)
    lines(q,244+(3-len(q.splitlines()))*21,41,45,"serif",TEXT)
    color = tone(status)
    if kind=="layers":
        color=ICE
    dot(52,397,7,color)
    label(73,396,status,30,color,"bold",width=479)
    lines(detail,440,24,29,"body",PALE)
    panel(canvas,kind,t,caption,year)
    timeline(index,t)
    question_strip(index)
    return canvas.resize((W,H),Image.Resampling.LANCZOS)


def proof():
    tile_h = round(480*H/W)
    sheet = Image.new("RGB",(3*480,((len(STORY)+2)//3)*tile_h),LINE)
    for i in range(len(STORY)):
        card=page(i,1)
        sheet.paste(card.resize((479,tile_h-1)),((i%3)*480,(i//3)*tile_h))
        if STORY[i][6] in ("gamma","layers","cap","proper","arc","2013","axis","unweighted","product","band"):
            card.save(OUT/(STORY[i][6]+".png"))
    sheet.save(OUT/"History-proof.png")


HTML = """<!doctype html>
<html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Minimum Linear Arrangement · 1974–2026</title>
<style>
*{box-sizing:border-box}
body{color:#faf9f2;background:#0b1626;margin:0;font:17px/1.5 system-ui,sans-serif}
main{max-width:min(1240px,max(840px,calc(158vh - 410px)));margin:auto;padding:2vh 1.4vw}
h1{font:normal clamp(22px,3vw,36px) Georgia,serif;margin:0 0 .7em}
img{display:block;border-radius:12px;width:100%;height:auto}
nav,header{display:flex;align-items:center;gap:10px;flex-wrap:wrap}
nav{margin:16px auto 0}
button,select{font:inherit;color:inherit;border:1px solid #415b75;background:#162d47;
padding:8px 14px;border-radius:8px;max-width:100%;cursor:pointer}
button:hover,button:focus,select:focus{border-color:#6de1ca}
button[aria-pressed=true]{background:#6de1ca;color:#102036}
select{flex:1;min-width:min(100%,300px)}
input{width:100%;accent-color:#ffcb76;margin:14px auto}
header{color:#92bbff;margin-bottom:15px;font-size:.94em}
header button{padding:6px 10px}
p{color:#c7d9eb;margin:.8em auto}strong{color:#6de1ca}
@media(max-width:600px){main{padding:10px}button,select{padding:6px 10px;font-size:15px}}
</style>
<main>
<h1>Minimum Linear Arrangement and scheduling</h1>
<header>Jump to <button data-target="nested">Bipartite Γ</button>
<button data-target="2013">2013 question</button><button data-target="axis">2018 weighted</button>
<button data-target="unweighted">2018 equal weights</button>
<button data-target="gamma">MinLA answer</button><button data-target="band">Scheduling answers</button>
<button data-target="cap">Near two</button></header>
<img id="art" width="__WIDTH__" height="__HEIGHT__" alt="">
<nav aria-label="Playback"><button id="prev">← Back</button><button id="play" aria-pressed="false">Play</button>
<button id="next">Next →</button><select id="menu" aria-label="Choose a result"></select></nav>
<input id="scrub" aria-label="Result number" type="range" min="0" step="1" value="0">
<p id="detail" aria-live="polite"></p>
<p>Each tick marks one year. Dots mark years with results or questions shown here.
The slider steps through individual results, including those from the same year.</p>
<p>Read the outlines from outside in. An enclosed family is a subclass. An overlap is an intersection.
A polynomial algorithm applies to every subclass. Hardness passes to larger classes.
Use the arrow keys to move one result at a time, or the space bar to play and pause.</p>
</main>
<script>
const data = __DATA__;
const el = id => document.getElementById(id);
let i=0, timer;
const menu=el('menu'), scrub=el('scrub'), play=el('play');
data.forEach((d,k)=>menu.add(new Option((k+1)+' · '+d.title,k)));
scrub.max=data.length-1;
function show(k){
  i=(k+data.length)%data.length;
  menu.value=scrub.value=i;
  const d=data[i];
  scrub.setAttribute('aria-valuetext',(i+1)+' of '+data.length+', '+d.year);
  el('art').src='data:image/png;base64,'+d.frame;
  const status=d.questions.map(q=>q.year+' · '+q.author+'. '+q.question+' '+(q.answer || 'Open at this point.')).join(' ');
  el('art').alt=d.title+'. '+d.description+' '+d.sets+' '+status;
  el('detail').textContent=d.description;
}
function pause(){
  clearInterval(timer);
  timer=0;
  play.textContent='Play';
  play.setAttribute('aria-pressed','false');
}
function go(k){pause(); show(k)}
function toggle(){
  if(timer){pause();return}
  play.textContent='Pause';
  play.setAttribute('aria-pressed','true');
  timer=setInterval(()=>show(i+1),6500);
}
el('next').onclick=()=>go(i+1);
el('prev').onclick=()=>go(i-1);
play.onclick=toggle;
menu.onchange=()=>go(+menu.value);
scrub.oninput=()=>go(+scrub.value);
document.querySelectorAll('[data-target]').forEach(b=>{
  b.onclick=()=>go(data.findIndex(d=>d.key===b.dataset.target));
});
document.addEventListener('keydown',e=>{
  if(e.target.matches('select,input') || e.altKey || e.metaKey || e.ctrlKey) return;
  if(e.key==='ArrowLeft') go(i-1);
  if(e.key==='ArrowRight') go(i+1);
  if(e.key===' ' && !e.target.matches('button')){e.preventDefault();toggle()}
});
go(0);
</script></html>
"""


def info(i,img):
    year,area,author,q,status,detail,kind,caption = STORY[i]
    buf=BytesIO()
    img.save(buf,format="PNG",optimize=True)
    if kind=="perm":
        sets = "Permutation graphs are exactly the comparability graphs that are also cocomparability graphs."
    elif kind in ("trans","gamma","2013"):
        sets = "The intersection of the Γ and transitive bipartite families is bipartite Γ, in P."
    else:
        sets = " contains ".join(title+(" ("+cost+")" if cost else "")
                               for title,cost in chain_for(kind,year))+"."
    return dict(title=year+" · "+area+" · "+q.replace("\n"," ")+" · "+author,
                key=kind,year=year,questions=question_state(i),
                description=(q+" "+status+". "+detail).replace("\n"," "),sets=sets,
                frame=base64.b64encode(buf.getvalue()).decode("ascii"))


def video(path, chapter_ends):
    import subprocess
    metadata = [";FFMETADATA1",
                f"title=Minimum Linear Arrangement and scheduling · {YEARS[0]}–{YEARS[-1]}",
                "artist=Dr. Hovhannes Sargsyan",
                "comment=https://github.com/hsimprovis/gamma-minla"]
    start = 0
    for entry, end in zip(STORY, chapter_ends, strict=True):
        title = entry[0] + " · " + entry[3].replace("\n"," ")
        metadata.extend(["[CHAPTER]", "TIMEBASE=1/1000", f"START={start}", f"END={end}", "title="+title])
        start = end
    target = OUT/f"MinLA-history-{YEARS[0]}-{YEARS[-1]}.mp4"
    subprocess.run([
        "ffmpeg", "-y", "-loglevel", "error", "-i", str(path), "-f", "ffmetadata", "-i", "pipe:0",
        "-map", "0:v", "-map_metadata", "1", "-map_chapters", "1",
        "-vf", "scale=1600:1008:flags=lanczos:out_color_matrix=bt709,format=yuv420p,fps=25",
        "-colorspace", "bt709", "-c:v", "libx264", "-preset", "veryfast", "-tune", "animation",
        "-crf", "15", "-threads", "6", "-movflags", "+faststart", str(target),
    ], input=("\n".join(metadata)+"\n").encode(), check=True)


def build():
    # Use one palette for every diagram so that static text stays pixel-identical.
    samples=Image.new("RGB",(W,4*H))
    for i,kind in enumerate(("arc","proper","nested","cap")):
        samples.paste(page(next(j for j,s in enumerate(STORY) if s[6]==kind),1),(0,H*i))
    pal=samples.quantize(colors=248)
    frames,durations,entries,chapter_ends=[],[],[],[]
    for i,entry in enumerate(STORY):
        hold = 7000 if entry[6] in MILESTONES else 4800
        for j in range(9):
            frame=page(i,j/8).quantize(palette=pal,dither=Image.Dither.NONE)
            frames.append(frame)
            durations.append(90 if j<8 else hold)
        entries.append(info(i,frame))
        chapter_ends.append(sum(durations))
    path=OUT/"MinLA-history.gif"
    frames[0].save(path,save_all=True,append_images=frames[1:],duration=durations,
                   loop=0,disposal=1,optimize=True,include_color_table=False)
    directory=OUT/"interactive"
    directory.mkdir(exist_ok=True)
    template=HTML.replace("__WIDTH__",str(W)).replace("__HEIGHT__",str(H))
    viewer=template.replace("__DATA__",json.dumps(entries,ensure_ascii=False,separators=(",",":")))
    (directory/"minla-history.html").write_text(viewer,encoding="utf8")
    print(f"{len(entries)} results, {sum(durations)/1000:.1f} s, {path.stat().st_size:,} bytes")
    if "--video" in sys.argv:
        video(path,chapter_ends)


if __name__ == "__main__":
    proof() if "--proof" in sys.argv else build()
