"""Draw arrowheads from the same arc lists used to verify all example neighborhoods."""
from html import escape
from itertools import product
from math import hypot
from pathlib import Path

OUT = Path(__file__).parent
COLORS = {
    "source": ("#e1eff8", "#205779"),
    "middle": ("#fff0d8", "#8c5315"),
    "sink": ("#dcf2e9", "#176247"),
    "input": ("#f0f3f6", "#3b505f"),
}


def draw(name, size, positions, layers, arcs, *, directed=True, extra=(), radius=17, labels=None):
    nodes = list(positions)
    neighbors = {v: {y for x, y in arcs if x == v} for v in nodes}
    if directed:
        assert all(neighbors[u] <= neighbors[v] or neighbors[v] <= neighbors[u]
                   for u, v in product(nodes, repeat=2))
        assert all(layers[x] != layers[y] for x, y in arcs)
        assert all((u, w) in arcs for u, v in arcs for x, w in arcs if x == v)
    width, height = size
    svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" width="{width}" height="{height}">']
    for u, v in arcs:
        x, y = positions[u]
        a, b = positions[v]
        length = hypot(a-x, b-y)
        dx, dy = (a-x)/length, (b-y)/length
        color = "#b46118" if (u,v) in extra else "#395267"
        start = (x+(radius+1)*dx,y+(radius+1)*dy)
        tip = (a-(radius+2)*dx,b-(radius+2)*dy)
        stop = (tip[0]-8*dx,tip[1]-8*dy) if directed else tip
        svg.append(f'<line x1="{start[0]:.2f}" y1="{start[1]:.2f}" x2="{stop[0]:.2f}" y2="{stop[1]:.2f}" stroke="{color}" stroke-width="2.5"/>')
        if directed:
            base = (tip[0]-10*dx,tip[1]-10*dy)
            poly = [tip,(base[0]-4.6*dy,base[1]+4.6*dx),(base[0]+4.6*dy,base[1]-4.6*dx)]
            svg.append('<polygon points="' + ' '.join(f'{i:.2f},{j:.2f}' for i,j in poly) + f'" fill="{color}"/>')
    for v, (x,y) in positions.items():
        fill, edge = COLORS[layers[v]]
        label = (labels or {}).get(v,str(v))
        svg.append(f'<circle cx="{x}" cy="{y}" r="{radius}" fill="{fill}" stroke="{edge}" stroke-width="2"/>')
        head, sub, index = label.partition("_")
        value = escape(head)
        if sub:
            value += f'<tspan dy="4" font-size="12">{escape(index)}</tspan>'
        svg.append(f'<text x="{x}" y="{y+5.8}" font-family="Arial, sans-serif" font-size="17" font-weight="bold" text-anchor="middle" fill="{edge}">{value}</text>')
    svg.append('</svg>')
    (OUT/f'{name}.svg').write_text(''.join(svg), encoding="utf-8")


square = {0:(31,85),1:(145,24),2:(259,85),3:(145,146)}
base = [(0,1),(1,2),(2,3),(3,0)]
two = [(0,1),(0,3),(2,1),(2,3)]
three = [(0,1),(0,3),(1,2),(3,2),(0,2)]
draw("square-input",(290,170),square,dict.fromkeys(square,"input"),base,directed=False)
draw("square-two",(290,170),square,{0:"source",2:"source",1:"sink",3:"sink"},two)
draw("square-three",(290,170),square,{0:"source",1:"middle",3:"middle",2:"sink"},three,extra=[(0,2)])
for path_n in (3,4):
    positions = {i: (24+73*i,30) for i in range(path_n)}
    path = [(i,i+1) for i in range(path_n-1)]
    draw(f"path{path_n}-input",(48+73*(path_n-1),60),positions,dict.fromkeys(positions,"input"),path,directed=False)
    arcs = [(i,i+1) if i%2==0 else (i+1,i) for i in range(path_n-1)]
    layers = {i: "source" if i%2==0 else "sink" for i in positions}
    draw(f"path{path_n}-two",(48+73*(path_n-1),60),positions,layers,arcs)

# Induced five-vertex section for an ordinary edge middle. The indicated
# neighboring boundary indices exist for all three examples under discussion.
src = ["sq","sn"]
snk = ["tj","tn"]
nodes = {"sq":(53,106),"sn":(53,211),"w":(310,33),"tj":(567,106),"tn":(567,211)}
draw("edge-middle",(620,250),nodes,{"sq":"source","sn":"source","w":"middle","tj":"sink","tn":"sink"},
     list(product(src,snk))+[("sq","w"),("w","tj")],radius=26,
     labels={"sq":"S_q","sn":"S_q+1","w":"w_01","tj":"T_j","tn":"T_j+1"})
