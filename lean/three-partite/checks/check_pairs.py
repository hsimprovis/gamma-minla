"""Exhaust the special-vertex indicator bound on small prefix graphs."""
from collections import Counter
from itertools import permutations


def boundary_profiles(a):
    """Enumerate both boundary orders and both gaps of v < u.

    Every admissible order has source permutation, Z, sink permutation
    as a subsequence. A gap records the source set before it, the sink
    set after it, and whether it precedes Z. Identical profiles are
    grouped only after enumerating every permutation and gap pair.
    """
    full = (1 << a) - 1
    profiles = Counter()
    for sources in permutations(range(a)):
        for sinks in permutations(range(a)):
            before, after = 0, full
            gaps = [(before, after, True)]
            for s in sources:
                before |= 1 << s
                gaps.append((before, after, True))
            gaps.append((before, after, False))
            for t in sinks:
                after ^= 1 << t
                gaps.append((before, after, False))
            for i, first in enumerate(gaps):
                for second in gaps[i:]:
                    profiles[first, second] += 1
    return profiles


def allowed(a, gap):
    before, after, _ = gap
    for q in range(a + 1):
        for j in range(a + 1):
            src, snk = (1 << q) - 1, (1 << j) - 1
            if src & ~before == 0 and snk & ~after == 0:
                yield q, j, src, snk


def excess(early, late, early_gap, late_gap):
    q, j, _, snk = early
    Q, J, src, _ = late
    # Count intervening triples (source,early,late), (early,late,sink).
    triples = (early_gap[0] & src).bit_count() + (late_gap[1] & snk).bit_count()
    return triples - min(q, Q) - min(j, J)


def check(a):
    full = (1 << a) - 1
    Z, z_gap = (a, a, full, full), (full, full, None)
    profiles = boundary_profiles(a)
    total, ordinary, ties, charged = 0, 0, 0, 0
    for (gv, gu), frequency in profiles.items():
        def with_Z(point, gap):
            if gap[2]:
                return excess(point, Z, gap, z_gap)
            return excess(Z, point, z_gap, gap)

        for v in allowed(a, gv):
            q, j = v[:2]
            for u in allowed(a, gu):
                Q, J = u[:2]
                pair = excess(v, u, gv, gu)
                vz, uz = with_Z(v, gv), with_Z(u, gu)
                cost = 0
                if (q - Q) * (j - J) < 0 and gv[2] == gu[2]:
                    cost = abs(j - J) if gv[2] else abs(q - Q)
                if min(pair, vz, uz) < 0 or cost > pair + a * (min(1, vz) + min(1, uz)):
                    raise AssertionError((a, gv, gu, v, u, pair, vz, uz, cost))
                total += frequency
                if 0 < min(q, Q, j, J) and max(q, Q, j, J) < a:
                    ordinary += frequency
                if q == Q or j == J:
                    ties += frequency
                if cost > pair:
                    charged += frequency
    print(f"a={a} profiles={len(profiles)} orders/types={total} "
          f"strict={ordinary} ties={ties} need_special={charged}", flush=True)
    return total, ordinary, ties, charged


if __name__ == "__main__":
    totals = tuple(map(sum, zip(*(check(a) for a in range(1, 6)))))
    print("PASS (all, strict ordinary, ties, need special):", totals)
