"""Independently check the two-source example by summing directed cut sizes.

Only the Python standard library is needed. No symmetry reduction is used.
Each recursive call removes one remaining vertex, so no directed cycle of
states is possible. Cut sizes sum to span because each arc remains open for
one cut per unit of length. Memoization merges states with the same remaining
vertices. In restricted mode, test the rule exactly when placing source 1.
"""
from functools import lru_cache

vertices = frozenset(range(15))
eligible = frozenset(range(2, 7))
both = frozenset(range(7, 11))
sinks = frozenset(range(11, 15))
degree = dict(enumerate([1, 2, 2, 2, 4, 1, 1, 1, 2], start=2))
arcs = {(0, x) for x in eligible | both | sinks}
arcs |= {(1, x) for x in both | sinks}
arcs |= {(x, y) for x, d in degree.items() for y in range(11, 11 + d)}
pred = {x: {y for y, z in arcs if z == x} for x in vertices}


def end_set(chosen):
    # Allow any tie order, including splitting a tie block.
    rest = eligible - chosen
    return (all(degree[x] <= degree[y] for x in chosen for y in rest)
            or all(degree[x] >= degree[y] for x in chosen for y in rest))


def optimize(restricted):
    @lru_cache(None)
    def visit(rest):
        if not rest:
            return 0, ()
        cut = sum(u not in rest and v in rest for u, v in arcs)
        candidates = []
        for x in rest:
            if pred[x] & rest:
                continue
            if restricted and x == 1 and not end_set(eligible - rest):
                continue
            tail, order = visit(rest - {x})
            candidates.append((cut + tail, (x,) + order))
        return min(candidates)

    score, order = visit(vertices)
    pos = {x: i for i, x in enumerate(order)}
    assert set(order) == vertices and len(order) == len(vertices)
    assert all(pos[u] < pos[v] for u, v in arcs)
    assert score == sum(pos[v] - pos[u] for u, v in arcs)
    middle = frozenset(x for x in eligible if pos[0] < pos[x] < pos[1])
    assert not restricted or end_set(middle)
    return score, order, sorted(degree[x] for x in middle), visit.cache_info().currsize


if __name__ == "__main__":
    assert all(a <= b or b <= a for a in pred.values() for b in pred.values())
    assert all((a, d) in arcs for a, b in arcs for c, d in arcs if b == c)
    for restricted, expected in [(False, 226), (True, 227)]:
        score, order, selected, states = optimize(restricted)
        print(f"{restricted=}, {score=}, {selected=}, {states=}, {order=}")
        assert score == expected
