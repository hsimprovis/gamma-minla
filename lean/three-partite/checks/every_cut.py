"""Check every special cut in small prefix orders, fixing only the order of special twins."""
from functools import cache
from itertools import combinations, permutations, product
from math import comb


def check(a, points):
    m, k = len(points), a * len(points)
    ordinary, special = range(m), range(m, m + k)
    sources, sinks = tuple(range(-a, 0)), tuple(range(-2*a, -a))
    types = points + ((a, a),) * k
    arcs = set(product(sources, sinks))
    for v, (q, j) in enumerate(types):
        arcs.update((s, v) for s in sources[:q])
        arcs.update((v, t) for t in sinks[:j])
    common = {(v, u): min(q, Q) + min(j, J)
              for (v, (q, j)), (u, (Q, J)) in combinations(enumerate(types), 2)}
    bound = comb(2*a, 2)
    base = len(arcs) + a**3 - a**2 + k * bound + sum(common.values())

    @cache
    def singles(v, boundary, gap):
        # Count the triples whose only middle is v by inspecting the outer arc.
        order = boundary[:gap] + (v,) + boundary[gap:]
        count = sum((x, z) in arcs for x, y, z in combinations(order, 3)
                    if v in (x, y, z))
        assert 0 <= count <= bound
        return count

    charged_cuts = 0

    def verify(order, wanted=None):
        nonlocal charged_cuts
        pos = {v: i for i, v in enumerate(order)}
        assert all(pos[x] < pos[y] for x, y in arcs)
        length = sum(pos[y] - pos[x] for x, y in arcs)
        boundary = tuple(v for v in order if v < 0)
        assert singles(m, boundary, a) == bound  # all specials share this gap
        before = [{s for s in sources if pos[s] < pos[v]} for v in ordinary]
        after = [{t for t in sinks if pos[v] < pos[t]} for v in ordinary]
        remainder = sum(singles(v, boundary, len(before[v]) + a - len(after[v]))
                        for v in ordinary)
        assert remainder <= m * bound
        exceptional = set()
        special_excess = 0
        for v, (q, j) in enumerate(points):
            charges = [len(before[v]) - q if pos[v] < pos[z] else len(after[v]) - j
                       for z in special]
            assert min(charges) >= 0
            if any(charges):
                assert min(charges) >= 1
                exceptional.add(v)
            special_excess += sum(charges)
        assert special_excess >= k * len(exceptional)

        excess = special_excess
        pairs = []
        for v, u in combinations(sorted(ordinary, key=pos.get), 2):
            q, j = points[v]
            Q, J = points[u]
            count = (len(before[v].intersection(sources[:Q]))
                     + len(after[u].intersection(sinks[:j])))
            delta = count - common[min(v, u), max(v, u)]
            assert delta >= 0
            excess += delta
            interacts = (q - Q) * (j - J) < 0
            pairs.append((v, u, delta, abs(j-J) * interacts, abs(q-Q) * interacts))
        assert length == base + remainder + excess
        for z in special:
            energy = incident = 0
            for v, u, delta, left, right in pairs:
                cost = left if pos[u] < pos[z] else right if pos[z] < pos[v] else 0
                if v in exceptional or u in exceptional:
                    incident += cost
                else:
                    assert cost <= delta
                if wanted is not None:
                    assert cost == delta
                energy += cost
            assert incident <= len(exceptional) * (m-1) * (a-2) <= special_excess
            assert energy <= excess
            charged_cuts += energy > excess - special_excess
            if wanted is not None:
                assert wanted == tuple(pos[v] < pos[z] for v in ordinary)
                assert energy == excess

    # Removing ordinary vertices leaves a source permutation, all specials,
    # then a sink permutation. Reinsert each ordinary in every feasible gap.
    orders = 0
    for src, snk in product(permutations(sources), permutations(sinks)):
        spine = src + tuple(special) + snk
        gaps = [range(1 + max(spine.index(s) for s in sources[:q]),
                      1 + min(spine.index(t) for t in sinks[:j])) for q, j in points]
        for seq in permutations(ordinary):
            for slots in product(*(gaps[v] for v in seq)):
                if slots != tuple(sorted(slots)):
                    continue
                order = list(spine)
                for gap, v in reversed(list(zip(slots, seq))):
                    order.insert(gap, v)
                verify(order)
                orders += 1
    assert orders and charged_cuts
    for left in product((False, True), repeat=m):
        order = []
        for i, s in enumerate(sources, 1):
            order.append(s)
            order.extend(sorted((v for v in ordinary if left[v] and points[v][0] == i),
                                key=lambda v: points[v][1]))
        order.extend(special)
        for i in range(a, 0, -1):
            order.extend(sorted((v for v in ordinary if not left[v] and points[v][1] == i),
                                key=lambda v: -points[v][0]))
            order.append(sinks[i-1])
        verify(order, left)
    print(f"a={a} {points}: {orders} orders, {orders*k} cuts "
          f"({charged_cuts} need special excess), {2**m} realizations")


if __name__ == "__main__":
    check(3, ((1, 2), (1, 1), (2, 1)))  # interacting pair and both kinds of ties
    check(4, ((1, 2), (3, 1)))          # unequal left and right costs


def check_padded(points, a):
    """Test the window charges with K < a*m, including cuts between twins."""
    from collections import Counter
    from random import Random
    rng = Random(512)
    m = len(points)
    d = max(max(Counter(col).values()) for col in zip(*points))
    k = (a//2)*d
    assert k < a*m and all(0 < 2*x <= a for p in points for x in p)
    charged = 0
    for _ in range(400):
        xs, ys = list(range(1, a+1)), list(range(1, a+1))
        rng.shuffle(xs)
        rng.shuffle(ys)
        # Slots count preceding boundary or special vertices.
        pos = [rng.randint(max(xs.index(i) for i in range(1, q+1))+1,
                           a+k+min(ys.index(i) for i in range(1, j+1)))
               for q, j in points]
        x = [set(xs[:min(a, t)]) for t in pos]
        y = [set(ys[max(0, t-a-k):]) for t in pos]
        def delta(v, z):
            q, j = points[v]
            return len(x[v])-q if pos[v] <= a+z else len(y[v])-j
        budget = [sum(delta(v, z) for z in range(k)) for v in range(m)]
        for z in range(k):
            left = [t <= a+z for t in pos]
            charges = [0]*m
            for v, u in combinations(sorted(range(m), key=pos.__getitem__), 2):
                q, j = points[v]
                Q, J = points[u]
                if left[v] != left[u] or (q-Q)*(j-J) >= 0:
                    continue
                excess = (sum(i <= Q for i in x[v]) + sum(i <= j for i in y[u])
                          - min(q, Q) - min(j, J))
                loss = (abs(j-J) if left[v] else abs(q-Q)) - excess
                if loss > 0:
                    if left[v]:
                        assert Q < q <= len(x[u])
                        charges[u] += loss
                    else:
                        assert j < J <= len(y[v])
                        charges[v] += loss
                    charged += 1
            for v in range(m):
                assert charges[v] <= (a//2)*d*min(delta(v, z), a//2) <= budget[v]
    assert charged
    print(f"Padded a={a}, D={d}, K={k}: {400*k} cuts, {charged} positive charges")


if __name__ == "__main__":
    check_padded(((1, 6), (2, 5), (3, 4), (4, 3), (5, 2), (6, 1)), 12)
    check_padded(((1, 4), (1, 5), (2, 3), (3, 1), (4, 1), (5, 2)), 10)
