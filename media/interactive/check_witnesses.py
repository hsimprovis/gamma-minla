"""Reproduce three canonical arrangements without expanding any vertex-copy block."""
import argparse
from collections import defaultdict
from dataclasses import dataclass
import json
from itertools import product
import re
from pathlib import Path
import subprocess


@dataclass
class Site:
    name: str
    x: int | None
    y: int | None
    q: int
    j: int
    mass: int
    copies: int = 0


CORNERS = (("B", 2, 6, 1), ("D", 4, 10, 2),
           ("A", 6, 2, 2), ("C", 8, 8, 1))


def choose2(n):
    return n * (n - 1) // 2


def make_reduction(n, edges, k=2):
    L = 1000 * (n + 1)**4
    U = (n + 2) * L
    a = U + 2
    h = [L // 2 + L * sum(j-i for i, j in edges if i == v) for v in range(n)]
    H = sum(h)
    P = H + len(edges)
    M = 100 * (U + 1) * (P + 1)**2 * (n + 1)

    def ordinary(name, x, y, mass):
        return Site(name, x, y, x+1, U+1-y, mass)

    sites = []
    for i in range(n):
        for name, dx, dy, weight in CORNERS:
            sites.append(ordinary(f"{name}{i}", i*L+dx, (n-i)*L+dy, weight*M))
        sites.append(ordinary(f"local{i}", i*L+5, (n-i)*L, h[i]))
    for i, j in edges:
        sites.append(ordinary(f"E{i}{j}", j*L+5, (n-i)*L+4, 1))
    m0 = sum(s.mass for s in sites)
    D = 5*m0*a*a+1
    m = D*m0
    K = m*a
    for s in sites:
        s.copies = D*s.mass
    sites.insert(0, Site("Z", None, None, a, a, 0, K))

    b = 3*M*(H+L*sum(choose2(j-i) for i, j in edges)) + M*L//4 - k*(M*L//2)
    arcs = a*a + sum((s.q+s.j)*s.copies for s in sites)
    pair_constant = sum(choose2(s.copies)*(s.q+s.j) for s in sites)
    for index, s in enumerate(sites):
        for t in sites[index+1:]:
            pair_constant += s.copies*t.copies*(min(s.q,t.q)+min(s.j,t.j))
    B = arcs + a**3-a*a + K*(2*a*a-a) + pair_constant
    threshold = B + D*D*b + 5*m*a*a
    info = {"n": n, "k": k, "L": L, "U": U, "a": a, "edges": edges,
            "M": str(M), "D": str(D), "m0": str(m0), "m": str(m), "K": str(K),
            "vertexCount": str(2*a+m+K), "arcCount": str(arcs),
            "geometricThreshold": str(b), "threshold": str(threshold)}
    return info, sites


def assign_sides(sites, bits):
    """Use Geo.assign's cheaper core-interaction price, choosing L at a tie."""
    sides = {"Z": "Z"}
    cores = []
    for site in sites:
        if site.name[0] in "ABCD":
            bit = bits[int(site.name[1:])] == "1"
            right = bit if site.name[0] in "AB" else not bit
            sides[site.name] = "R" if right else "L"
            cores.append(site)
    for site in sites:
        if site.name in sides:
            continue
        prices = {"L": 0, "R": 0}
        for core in cores:
            dx, dy = site.x-core.x, site.y-core.y
            if dx*dy > 0:
                side = sides[core.name]
                prices[side] += core.mass * abs(dx if side == "R" else dy)
        sides[site.name] = "R" if prices["R"] < prices["L"] else "L"
    return sides


def canonical_runs(sites, a, sides):
    """Equivalent to Layout.keyTag. Stable sort preserves serial order at a tie."""
    left, right = defaultdict(list), defaultdict(list)
    for site in sites:
        if sides[site.name] == "L":
            left[site.q].append(site)
        if sides[site.name] == "R":
            right[site.j].append(site)
    runs = []

    def middle(site):
        runs.append({"kind": "middle", "name": site.name, "copies": str(site.copies)})

    previous = 0
    for q in sorted(left):
        runs.append({"kind": "source", "first": previous+1, "last": q})
        for site in sorted(left[q], key=lambda s: s.j):
            middle(site)
        previous = q
    runs.append({"kind": "source", "first": previous+1, "last": a})
    middle(sites[0])
    previous = a+1
    for j in sorted(right, reverse=True):
        runs.append({"kind": "sink", "first": previous-1, "last": j+1})
        for site in sorted(right[j], key=lambda s: -s.q):
            middle(site)
        previous = j+1
    runs.append({"kind": "sink", "first": previous-1, "last": 1})
    return runs


def position_sum(first, count):
    return first*count + choose2(count)


def boundary_prefix_positions(run, limit):
    """Sum positions of the source/sink labels at most limit within this run."""
    first, last, pos = run["first"], run["last"], int(run["firstPosition"])
    if run["kind"] == "source":
        count = max(0, min(last, limit)-first+1)
        return position_sum(pos, count)
    largest = min(first, limit)
    count = max(0, largest-last+1)
    return position_sum(pos+first-largest, count)


def verify_order(info, sites, runs):
    a = info["a"]
    by_name = {s.name: s for s in sites}
    source_seen = sink_seen = next_pos = 0
    decoded = {}
    for run in runs:
        run["firstPosition"] = str(next_pos+1)
        kind = run["kind"]
        if kind == "middle":
            s = by_name[run["name"]]
            count = int(run["copies"])
            assert count == s.copies and s.name not in decoded
            sources_before, sinks_after = source_seen, a-sink_seen
            run.update(sourcesBefore=sources_before, sinksAfter=sinks_after)
            assert sources_before >= s.q and sinks_after >= s.j
            if s.name == "Z":
                assert (sources_before, sinks_after) == (a, a)
                decoded[s.name] = "Z"
            else:
                assert (sources_before == s.q) != (sinks_after == s.j)
                decoded[s.name] = "L" if sources_before == s.q else "R"
        else:
            first, last = run["first"], run["last"]
            if kind == "source":
                assert first == source_seen+1 and first <= last and sink_seen == 0
                count = last-first+1
                source_seen += count
            else:
                assert first == a-sink_seen and last <= first and source_seen == a
                count = first-last+1
                sink_seen += count
        next_pos += count
        run["lastPosition"] = str(next_pos)
    assert len(by_name) == len(decoded) and source_seen == sink_seen == a
    assert next_pos == int(info["vertexCount"])
    assert all(decoded[f"A{i}"] == decoded[f"B{i}"] != decoded[f"C{i}"] ==
               decoded[f"D{i}"] for i in range(info["n"]))
    bits = "".join("1" if decoded[f"A{i}"] == "R" else "0" for i in range(info["n"]))

    # Each vertex contributes position * (indegree - outdegree).
    cost = 0
    totals = defaultdict(int)
    for run in runs:
        first = int(run["firstPosition"])
        length = int(run["lastPosition"])-first+1
        positions = position_sum(first, length)
        if run["kind"] == "middle":
            s = by_name[run["name"]]
            cost += (s.q-s.j)*positions
            totals[s.name] = positions
        elif run["kind"] == "source":
            cost -= a*positions + sum(s.copies*boundary_prefix_positions(run,s.q) for s in sites)
        else:
            cost += a*positions + sum(s.copies*boundary_prefix_positions(run,s.j) for s in sites)

    # Independently form the three arc-family length sums from endpoint positions.
    def prefix(kind, limit):
        return sum(boundary_prefix_positions(r,limit) for r in runs if r["kind"] == kind)

    boundary_cost = a*(prefix("sink", a)-prefix("source", a))
    into_middle = sum(s.q*totals[s.name]-s.copies*prefix("source",s.q) for s in sites)
    from_middle = sum(s.copies*prefix("sink",s.j)-s.j*totals[s.name] for s in sites)
    assert cost == boundary_cost + into_middle + from_middle
    slack = int(info["threshold"])-cost
    return decoded, {"decodedBits": bits, "cost": str(cost), "slack": str(slack),
                     "sourceToSinkCost": str(boundary_cost),
                     "sourceToMiddleCost": str(into_middle),
                     "middleToSinkCost": str(from_middle), "runs": runs}


def enumerate_canonical(info, sites):
    """Try every core bit string and both labels on every auxiliary type."""
    aux = [s.name for s in sites if s.name.startswith(("local", "E"))]
    passing = {}
    best = {}
    total = 0
    for bit_tuple in product("01", repeat=info["n"]):
        bits = "".join(bit_tuple)
        sides = assign_sides(sites, bits)
        accepted = 0
        minimum = None
        for choices in product("LR", repeat=len(aux)):
            sides.update(zip(aux, choices))
            runs = canonical_runs(sites, info["a"], sides)
            decoded, order = verify_order(info, sites, runs)
            assert decoded == sides and order["decodedBits"] == bits
            total += 1
            accepted += int(order["slack"]) >= 0
            cost = int(order["cost"])
            minimum = cost if minimum is None else min(minimum, cost)
        passing[bits] = accepted
        best[bits] = str(minimum)
    return {"tested": total, "auxiliaryTypes": aux, "passing": sum(passing.values()),
            "passingByBits": passing, "minimumCostByBits": best}


def build_case(n, edges, witnesses):
    info, sites = make_reduction(n, edges)
    info["types"] = [{"name": s.name, "x": s.x, "y": s.y, "q": s.q, "j": s.j,
                      "copies": str(s.copies), "sides": {}} for s in sites]
    info["witnesses"] = {}
    for bits in witnesses:
        assert all(bits[i] == "0" or bits[j] == "0" for i,j in edges)
        assert bits.count("1") == info["k"]
        sides = assign_sides(sites, bits)
        decoded, witness = verify_order(info, sites, canonical_runs(sites, info["a"], sides))
        assert decoded == sides and witness["decodedBits"] == bits
        assert int(witness["slack"]) > 0
        info["witnesses"][bits] = witness
        for row in info["types"]:
            row["sides"][bits] = sides[row["name"]]
    info["enumeration"] = enumerate_canonical(info, sites)
    return info


def verify_with_lean(cases, folder):
    """Compare against Reduction.reduction and Geo.assign in the supplied Lean project."""
    project = folder.parents[1] / "lean" / "three-partite"
    source = ["import Complete", "namespace Gamma.Reduction.TraceWitness",
              "def p3 : Graph 3 := fun u v => decide (u.val+1=v.val ∨ v.val+1=u.val)",
              "def c4 : Graph 4 := fun u v => decide (u.val%2 ≠ v.val%2)"]
    expected = []
    for name, info in cases.items():
        n, g = info["n"], name.lower()
        source.append(f"#eval let i := reduction {g} 2; [i.A, i.size, i.threshold]")
        expected.append([info["a"], int(info["vertexCount"]), int(info["threshold"])])
        source.append(f"#eval (reduction {g} 2).middles.map fun b => [b.q, b.j, b.count]")
        expected.append([[r["q"], r["j"], int(r["copies"])] for r in info["types"]])
        for bits in info["witnesses"]:
            selected = ", ".join(str(i) for i,x in enumerate(bits) if x == "1")
            source.append(f"#eval (Geo.input {n} (pairs {g})).map fun t => "
                          f"if Geo.assign {n} (fun i => [{selected}].contains i) t then 1 else 0")
            expected.append([int(r["sides"][bits] == "R") for r in info["types"][1:]])
    result = subprocess.run(["lake", "env", "lean", "--stdin"], input="\n".join(source)+"\n",
                            encoding="utf-8", capture_output=True, cwd=project)
    if result.returncode != 0:
        raise RuntimeError(result.stdout+result.stderr)
    response = result.stdout.strip()
    for target in expected:
        value, end = json.JSONDecoder().raw_decode(response)
        assert value == target
        response = response[end:].lstrip()
    assert not response


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-lean", action="store_true",
                        help="Cross-check thresholds, middle blocks and label choices with Lean.")
    parser.add_argument("--update", action="store_true", help="Replace the JSON embedded in the interactive drawing.")
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    cases = {"P3": build_case(3, [(0,1),(1,2)], ["101"]),
             "C4": build_case(4, [(0,1),(0,3),(1,2),(2,3)], ["1010","0101"])}
    if args.check_lean:
        verify_with_lean(cases, folder)
    data = {"cases": cases}
    drawing = folder / "middle-vertex-decoder.html"
    source = drawing.read_text(encoding="utf-8")
    pattern = r'(<script\b[^>]*\bid="gamma-witness-data"[^>]*>)(.*?)(</script>)'
    embedded = re.search(pattern, source, flags=re.DOTALL)
    if embedded is None:
        raise ValueError("The drawing must contain the embedded witness data.")
    model = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
    if args.update:
        drawing.write_text(source[:embedded.start(2)] + model + source[embedded.end(2):],
                           encoding="utf-8")
    elif json.loads(embedded[2]) != json.loads(model):
        raise ValueError("The drawing and the recomputed witness data differ.")
    for case, instance in cases.items():
        for bits, w in instance["witnesses"].items():
            print(f"{case} {bits}: {len(w['runs'])} runs, decoded {w['decodedBits']}, "
                  f"cost {w['cost']}, slack {w['slack']}")
