"""Check a family of counterexamples to the proposed K=1 cut inequality.

Use exact integer block multiplicities for the quintic construction.
Run with Python 3 without -O. No external dependencies are required.
"""

from itertools import combinations


def check(w):
    # One edge {0,1} and w-3 isolates. Remove one copy of the last edge
    # point from its own block, so we can move it independently.
    n = 5 * w
    M = 2**24 * (n + 1)**3
    T = 2**26 * (n + 1)
    W = T * M
    u = n // 16 + 1
    edges = [(0, 2*w), (2*w, 4*w), (1, 4*w)]
    blocks = []
    for t in range(n):
        h = 16*u + 32*sum(j-i for i, j in edges if i == t)
        g = sum(4*(j-i)+9 if i == t else 5 if j == t else 9 if i < t < j else 0
                for i, j in edges)
        for x, y, count in [(27, 3, 2*M), (2, 7, M), (30, 9, M), (4, 11, 2*M),
                            (25, 0, h), (25, 2, g)]:
            if count:
                blocks.append((32*t+x+1, 32*t+65-y, count*T))
    blocks.extend((32*j+17, 32*i+60, T-int(i == 1)) for i, j in edges)
    blocks.sort(key=lambda p: (-p[1], -p[0]))
    a = 64*n + 132
    moved = (128*w+17, 92, 1)
    m = 1 + sum(c for q, j, c in blocks)
    earlier = sum(c for q, j, c in blocks if j > 94)
    critical = W*(128*w-43) - earlier
    assert critical >= (98*w-44)*W > 1
    for K in [1, critical-1, critical, 16*m, 512*m]:
        # q, j, multiplicity, source prefix before, sink prefix after.
        # Within identical unmoved blocks both contributions are zero.
        order = [(a, a, K, a, a)]
        order.extend((q, j, c, a, j) for q, j, c in blocks if j > 94)
        order.append((*moved, a, 94))
        order.extend((q, j, c, a, j) for q, j, c in blocks if j <= 94)
        assert all(q <= left and j <= right for q, j, c, left, right in order)
        cost = delta = 0
        for first, second in combinations(order, 2):
            q, j, c, left, right = first
            r, k, b, later_left, later_right = second
            assert left <= later_left and later_right <= right
            delta += c*b*(min(left, r) + min(later_right, j) - min(q, r) - min(j, k))
            if q != a and (q-r)*(j-k) < 0:
                cost += c*b*abs(q-r)
        assert cost - delta == 2*(critical-K)
        assert (cost > delta) == (K < critical)
        if K == 1:
            print(f"w={w}, ordinary vertices={m}, cost minus excess at K=1 is {cost-delta}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    for size in (3, 4, 5, 8, 12):
        check(size)
