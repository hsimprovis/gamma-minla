"""Check Independent Set to dominance energy using exact compressed instances.

Run with python independent_set_check.py. No third-party dependencies.
Enumeration over labels is exponential. It is a test, outside the reduction.
"""
from itertools import combinations, product


def construct(n, edges):
    step = 1000 * (n + 1)**4
    h = [step // 2 + step * sum(j - i for a, j in edges if a == i)
         for i in range(n)]
    p = sum(h) + len(edges)
    bound = (n + 2) * step
    bulk = 100 * (bound + 1) * (p + 1)**2 * (n + 1)
    points = []
    for i in range(n):
        for x, y, copies in [(2, 6, 1), (4, 10, 2), (6, 2, 2), (8, 8, 1)]:
            points.append((step*i + x, step*(n-i) + y, copies*bulk))
    points.extend((step*i + 5, step*(n-i), h[i]) for i in range(n))
    points.extend((step*j + 5, step*(n-i) + 4, 1) for i, j in edges)
    constant = 3 * bulk * (
        sum(h) + step * sum((j-i)*(j-i-1)//2 for i, j in edges)
    )
    assert all(0 <= x <= bound and 0 <= y <= bound for x, y, _ in points)
    return points, constant, step * bulk


def exact_optimizer(points):
    # The search knows only coordinates and multiplicities. The use of just
    # one label per point is exact because costs are affine in its number
    # of L copies, holding every other point's labels fixed.
    count = len(points)
    links = [[] for _ in points]
    for i, j in combinations(range(count), 2):
        x, y, a = points[i]
        u, v, b = points[j]
        if (u-x)*(v-y) > 0:
            links[i].append((j, (a*b*abs(v-y), a*b*abs(u-x))))

    def search(fixed=()):
        # Cost to give each unassigned point one of the labels, from
        # interactions with previously assigned points only.
        payments = [[0, 0] for _ in points]
        best = None

        def visit(index, partial):
            nonlocal best
            optimistic = partial + sum(min(payments[j]) for j in range(index, count))
            if best is not None and optimistic >= best:
                return
            if index == count:
                best = partial
                return
            options = ([fixed[index]] if index < len(fixed) else
                       sorted([0, 1], key=lambda label: payments[index][label]))
            for label in options:
                for j, costs in links[index]:
                    payments[j][label] += costs[label]
                visit(index + 1, partial + payments[index][label])
                for j, costs in links[index]:
                    payments[j][label] -= costs[label]
        visit(0, 0)
        return best
    return search


def check(n, edges):
    points, constant, scale = construct(n, edges)
    optimum = exact_optimizer(points)
    alpha = 0
    for r in product([0, 1], repeat=n):
        conflicts = sum((j - i) for i, j in edges if r[i] and r[j])
        if not conflicts:
            alpha = max(alpha, sum(r))
        fixed = [label for a in r for label in [a, 1-a, a, 1-a]]
        predicted = constant + scale*conflicts - (scale//2)*sum(r)
        assert 4 * abs(optimum(fixed) - predicted) < scale
    # Allow every variable in the geometry to take either label, including
    # improper colorings of the four-point paths.
    independent_optimum = optimum()
    for k in range(n + 2):
        threshold = constant - k*(scale//2) + scale//4
        assert (independent_optimum <= threshold) == (alpha >= k)


def composed_example():
    # Cross-check ReductionExample.lean. Compute the graph baseline by a
    # different route. At each source or sink index with c incident middles,
    # count c arcs and choose(c,2) shared incidences together.
    n, k = 3, 2
    edges = [(0, 1), (0, 2)]
    points, base, scale = construct(n, edges)
    bound = base - k*scale//2 + scale//4
    a = (n+2)*1000*(n+1)**4 + 2
    m0 = sum(c for _, _, c in points)
    copies = 5*m0*a*a + 1
    m = copies*m0
    z = m*a
    blocks = [(x+1, a-1-y, copies*c) for x, y, c in points] + [(a, a, z)]
    constant = a**3 + z*(2*a*a-a)
    for coord in (0, 1):
        last, c = 0, m+z
        for point in sorted(blocks, key=lambda row: row[coord]):
            index = point[coord]
            constant += (index-last)*c*(c+1)//2
            last, c = index, c-point[2]
        assert c == 0 and last == a
    threshold = constant + copies**2*bound + 5*m*a**2
    return a, len(blocks), 2*a+m+z, threshold


def run():
    graphs = patterns = 0
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        for bits in product([0, 1], repeat=len(pairs)):
            check(n, [e for e, bit in zip(pairs, bits) if bit])
            graphs += 1
            patterns += 2**n
    for n in [5, 6]:
        pairs = list(combinations(range(n), 2))
        cycle = [(i, i+1) for i in range(n-1)] + [(0, n-1)]
        for edges in [pairs, cycle, [e for e in pairs if e not in cycle],
                      [(i, j) for i, j in pairs if (i-j) % 2]]:
            check(n, edges)
            graphs += 1
            patterns += 2**n
    print(f"Passed {graphs} exact energy optima and {patterns} fixed gadget patterns.")
    print("Three-vertex star, center 0, target 2 (sources, blocks, size, threshold)")
    print(composed_example())


if __name__ == "__main__":
    run()
