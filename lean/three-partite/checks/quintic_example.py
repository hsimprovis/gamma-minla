"""Check examples/quintic.md without expanding any middle block."""
from itertools import accumulate, combinations, product

from direct import reference


def score(bits):
    edges = [(0, 6), (1, 12), (6, 12)]
    return sum(bits) - 2 * sum(j-i for i, j in edges if bits[i] and bits[j])


def energy(ordinary, labels, scale):
    """Charge inverted pairs on the same side, using normalized masses."""
    assert all(z % scale == 0 for _, _, z in ordinary)
    total = 0
    for ((q, j, z), s), ((u, v, w), t) in combinations(zip(ordinary, labels), 2):
        if s == t and (q-u)*(j-v) < 0:
            gap = abs(j-v) if s == "L" else abs(q-u)
            total += (z//scale) * (w//scale) * gap
    return total


def layout(a, n, special, ordinary, labels):
    """Compute one-based positions for the boundary and runs of identical jobs."""
    assert len(labels) == len(ordinary) and set(labels) == {"L", "R"}
    left = sorted(p for p, s in zip(ordinary, labels) if s == "L")
    right = sorted(((j, q, z) for (q, j, z), s in zip(ordinary, labels) if s == "R"),
                   reverse=True)
    sources, sinks, runs = [], [], []
    pos = 1
    for i in range(1, a+1):
        sources.append(pos)
        pos += 1
        for q, j, z in left:
            if q == i:
                runs.append((pos, q, j, z))
                pos += z
    runs.append((pos, *special))
    pos += special[2]
    for i in range(a, 0, -1):
        for j, q, z in right:
            if j == i:
                runs.append((pos, q, j, z))
                pos += z
        sinks.append(pos)
        pos += 1
    sinks.reverse()
    assert pos == n+1 and sources[-1] < sinks[-1]

    # Sum head position minus tail position over every arc, including shortcuts.
    src = list(accumulate(sources, initial=0))
    snk = list(accumulate(sinks, initial=0))
    length = a * (snk[a] - src[a])
    for start, q, j, z in runs:
        if z:
            assert sources[q-1] < start and start+z-1 < sinks[j-1]
        positions = z * (2*start + z-1) // 2
        length += q*positions - z*src[q] + z*snk[j] - j*positions
    return length


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are active.")
    witness = tuple(i not in (1, 6) for i in range(15))
    best = max(map(score, product((False, True), repeat=15)))
    assert best == score(witness) == 13

    a, n, yes, *flat = reference(2, [(0, 1)], 1)
    a2, n2, no, *flat2 = reference(2, [(0, 1)], 2)
    assert (a, n, flat) == (a2, n2, flat2)
    special, *ordinary = zip(flat[::3], flat[1::3], flat[2::3], strict=True)
    m = sum(z for _, _, z in ordinary)
    arcs = a*a + sum((q+j)*z for q, j, z in [special, *ordinary])
    assert len(ordinary) == 93 and sum(z > 0 for _, _, z in ordinary) == 91
    assert a == 1092 and m == 6640827867923786760192 and special == (a, a, 16*m)
    assert 2*a + 17*m == n == 112894073754704374925448
    assert arcs == 235525814772799708958175760

    labels = "".join("RLRLRR" if b else "LRLRRL" for b in witness) + "LRR"
    scale, core = 2**30, 2**36
    model = core * (13940 - 16*best)
    error = 544 * (976+314+3) * 3
    value = energy(ordinary, labels, scale)
    assert value == 943655854808622 == model + 269870
    assert model - 8*core < model - error <= value <= model + error < model + 8*core
    length = layout(a, n, special, ordinary, labels)
    assert yes == 12704965909671892990586275900378821759194086870080
    assert no == 12704965909671892989318625300150592357697383664704
    assert yes - no == 16*core*scale**2
    assert no < length <= yes < n**3
    offset = n*n*(n+1)//2
    print(f"Best score {best}, m={m}, K={16*m}, N={n}, arcs={arcs}")
    print(f"Energy {value}, witness length {length}, packed schedule cost {length+offset}")
    for k, c in [(1, yes), (2, no)]:
        assert (length <= c) == (best >= k+12)
        print(f"k0={k}, C={c}, b={c+offset}, C-length={c-length}")


if __name__ == "__main__":
    main()
