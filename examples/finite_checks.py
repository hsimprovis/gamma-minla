"""Independent finite checks for the two parts of the reduction."""

import itertools
import sys
from functools import cache
from math import comb


def bits(mask):
    return mask.bit_count()


def check_points():
    graphs = colorings = thresholds = 0
    for n in range(1, 4):
        edges = list(itertools.combinations(range(n), 2))
        for edge_mask in range(1 << len(edges)):
            graph = [e for j, e in enumerate(edges) if edge_mask >> j & 1]
            L = 1000 * (n + 1) ** 4
            U = (n + 2) * L
            h = [L // 2 + L * sum(j - i for i, j in graph if i == v)
                 for v in range(n)]
            H = sum(h)
            P = H + len(graph)
            M = 100 * (U + 1) * (P + 1) ** 2 * (n + 1)
            points = []
            for i in range(n):
                for x, y, c in [(2, 6, M), (4, 10, 2*M), (6, 2, 2*M),
                                (8, 8, M), (5, 0, h[i])]:
                    points.append((i*L+x, (n-i)*L+y, c))
            points.extend((j*L+5, (n-i)*L+4, 1) for i,j in graph)
            pals = [[] for _ in points]
            value = 0
            for i, (x, y, c) in enumerate(points):
                for j, (xx, yy, cc) in enumerate(points[:i]):
                    if (xx-x)*(yy-y) > 0:
                        left, right = c*cc*abs(yy-y), c*cc*abs(xx-x)
                        pals[i].append((j, left, right))
                        pals[j].append((i, left, right))
                        value += left
            best = value
            labels = [False] * len(points)
            for step in range(1, 1 << len(points)):
                # Successive reflected Gray words flip this one position.
                i = (step & -step).bit_length() - 1
                change = sum(right if labels[j] else -left for j, left, right in pals[i])
                value += -change if labels[i] else change
                labels[i] = not labels[i]
                best = min(best, value)
            alpha = max(bits(r) for r in range(1 << n)
                        if all(not (r >> u & r >> v & 1) for u,v in graph))
            c0 = 3*M*(H+L*sum(comb(j-i,2) for i,j in graph))
            error = 60*M*n*len(graph) + U*P*P
            assert abs(best - (c0-M*L*alpha//2)) <= error < M*L//4
            for k in range(n+1):
                assert (best <= c0 - k*M*L//2 + M*L//4) == (alpha >= k)
                thresholds += 1
            graphs += 1
            colorings += 1 << len(points)
    print(f'Points: {graphs} graphs, {colorings} exhaustive uniform-group colorings, {thresholds} thresholds.')


def check_layout(a, points):
    m = len(points)
    K = m*a
    all_s = (1 << a)-1
    all_o = (1 << m)-1
    pred = [(1<<q)-1 for q,j in points]
    succ = [(1<<j)-1 for q,j in points]
    all_points = list(points) + [(a,a)]*K
    ordinary_arcs = sum(q+j for q,j in points)
    arc_count = a*a + ordinary_arcs + 2*a*K
    C = (arc_count + a**3-a**2 + K*(2*a*a-a) +
         sum(min(q,qq)+min(j,jj) for (q,j),(qq,jj) in itertools.combinations(all_points,2)))

    @cache
    def cut(s,o,z,t):
        # Open arcs after the current prefix.
        base = bits(s)*(a-bits(t))
        return (base + bits(s)*(K-z) + z*(a-bits(t)) +
                sum(bits(s & pred[i]) if not o>>i & 1 else bits(succ[i] & ~t)
                    for i in range(m)))

    @cache
    def single(s,o,i,t):
        return bits(s)*(a-bits(t)) + (bits(succ[i] & ~t) if o>>i & 1 else bits(s & pred[i]))

    def increment(s,o,z,t,kind,i):
        # Subtract the projected single-ordinary arc length costs. Restoring
        # m*a^3+sum(q+j) then subtracts exactly the ordinary one-middle triples.
        raw = cut(s,o,z,t)
        if kind == 0 or kind == 3:
            return raw - sum(single(s,o,h,t) for h in range(m))
        if kind == 1:
            return raw - single(s,o,i,t)
        return raw

    sources = [('s',i) for i in range(a)]
    sinks = [('t',i) for i in range(a)]
    ordinary = [('o',i) for i in range(m)]
    special = [('z',i) for i in range(K)]
    boundary_edges = list(itertools.product(sources,sinks))
    middle_edges = [
        [(s,v) for s in sources[:q]] + [(v,t) for t in sinks[:j]]
        for v,(q,j) in zip(ordinary+special,all_points)
    ]

    for lab in range(1 << m):
        energy = sum((abs(q-qq) if lab>>i&1 else abs(j-jj))
                     for (i,(q,j)),(h,(qq,jj)) in itertools.combinations(enumerate(points),2)
                     if (q-qq)*(j-jj) < 0 and ((lab>>i ^ lab>>h)&1) == 0)
        @cache
        def solve(s,o,z,t):
            if t == all_s:
                assert o == all_o and z == K
                return 0
            options = []
            for i in range(a):
                if not s>>i & 1:
                    options.append((s | 1<<i,o,z,t,0,i))
            for i,(q,j) in enumerate(points):
                if o>>i & 1 or pred[i] & ~s:
                    continue
                if bits(s) == q and lab>>i & 1:
                    continue
                if a-bits(t) == j and not lab>>i & 1:
                    continue
                options.append((s,o | 1<<i,z,t,1,i))
            if s == all_s:
                if z < K:
                    options.append((s,o,z+1,t,2,0))
                else:
                    for i in range(a):
                        if not t>>i & 1 and all(o>>v & 1 or not succ[v]>>i & 1 for v in range(m)):
                            options.append((s,o,z,t | 1<<i,3,i))
            return min((increment(*step)+solve(*step[:4]) for step in options), default=float('inf'))

        adjustment = m*a**3 + ordinary_arcs
        assert solve(0,0,0,0)+adjustment == C+energy, (a,points,lab,energy)
        solve.cache_clear()

        order = []
        for i in range(a):
            order.append(sources[i])
            lefts = [h for h,(q,j) in enumerate(points) if q == i+1 and not lab>>h & 1]
            order.extend(ordinary[h] for h in sorted(lefts,key=lambda h: points[h][1]))
        order.extend(special)
        for i in reversed(range(a)):
            rights = [h for h,(q,j) in enumerate(points) if j == i+1 and lab>>h & 1]
            order.extend(ordinary[h] for h in sorted(rights,key=lambda h: -points[h][0]))
            order.append(sinks[i])
        def direct(order,edges):
            rank = {v:i for i,v in enumerate(order)}
            assert all(rank[u] < rank[v] for u,v in edges)
            return sum(rank[v]-rank[u] for u,v in edges)
        raw = direct(order,boundary_edges + sum(middle_edges,[]))
        single_sum = sum(direct([v for v in order if v[0] in ('s','t') or v == ordinary[i]],
                                boundary_edges+middle_edges[i]) for i in range(m))
        assert raw-single_sum+adjustment == C+energy
        assert C+energy <= raw <= C+energy+5*m*a*a
    return 1 << m


def check_layouts():
    multisets = labelings = 0
    for a,mmax in [(2,4),(3,4),(4,3)]:
        types = list(itertools.product(range(1,a),repeat=2))
        for m in range(1,mmax+1):
            for points in itertools.combinations_with_replacement(types,m):
                labelings += check_layout(a,points)
                multisets += 1
    print(f'Layouts: {multisets} multisets, {labelings} labelings; exact minimum after removing ordinary single-middle triples attained in every case.')


def check_copy_scaling():
    def best(points):
        active = [(i,h,abs(q-qq), abs(j-jj))
                  for (i,(q,j)),(h,(qq,jj)) in itertools.combinations(enumerate(points),2)
                  if (q-qq)*(j-jj) < 0]
        return min(sum(dx if r>>i & 1 else dy for i,h,dx,dy in active
                       if (r>>i ^ r>>h) & 1 == 0) for r in range(1<<len(points)))
    cases = assignments = 0
    for a,mmax in [(3,4),(4,3)]:
        for m in range(1,mmax+1):
            for points in itertools.combinations_with_replacement(itertools.product(range(1,a),repeat=2),m):
                opt = best(points)
                for d in (2,3):
                    assert best(points*d) == opt*d*d
                    cases += 1
                    assignments += 1 << (m*d)
    print(f'Copies: {cases} amplification tests, {assignments} individual replicated point labelings, including all splits.')


if __name__ == '__main__':
    {'points':check_points, 'layouts':check_layouts, 'copies':check_copy_scaling}[sys.argv[1]]()
