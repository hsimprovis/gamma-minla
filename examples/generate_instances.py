"""Generate and check the compressed path and cycle instances with exact integers."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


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


CASES = {
    "P3": (3, [(0, 1), (1, 2)]),
    "P4": (4, [(0, 1), (1, 2), (2, 3)]),
    "C4": (4, [(0, 1), (0, 3), (1, 2), (2, 3)]),
}


def export_case(n, edges):
    info, sites = make_reduction(n, edges, k=2)
    h = [s.mass for s in sites if s.name.startswith("local")]
    rows = []
    for site in sites:
        label = site.name
        kind = ("special" if label == "Z" else "edge" if label.startswith("E")
                else "local" if label.startswith("local") else "core")
        row = {"label": label, "kind": kind, "q": site.q, "j": site.j, "copies": str(site.copies)}
        if site.x is not None:
            row.update(x=site.x, y=site.y, geometric_multiplicity=str(site.mass))
        rows.append(row)
    assert len({(s.q, s.j) for s in sites}) == len(sites) == 1+5*n+len(edges)
    assert all(s.copies > 0 and 0 < s.q <= info["a"] and 0 < s.j <= info["a"] for s in sites)
    assert all(tuple(sorted(pair)) != (0, 2) for pair in edges)
    return {
        "input": {"vertices": list(range(n)), "undirected_edges": [list(e) for e in edges],
                  "independent_set_target": 2, "independent_set_witness": [0, 2]},
        "parameters": {"L": info["L"], "U": info["U"], "a": info["a"], "h": h,
                       "H": sum(h), "P": sum(h)+len(edges), "M": info["M"], "D": info["D"],
                       "m0": info["m0"], "m": info["m"], "K": info["K"],
                       "geometric_length_bound": info["geometricThreshold"]},
        "sources": info["a"], "sinks": info["a"], "vertex_count": info["vertexCount"],
        "arc_count": info["arcCount"], "length_bound": info["threshold"],
        "middle_type_count": len(rows), "middle_types": rows,
    }


def check_lean(instances):
    code = ["import Complete", "namespace Gamma.Reduction.PathCycleExport",
            "def path (n : Nat) : Graph n := fun i j => decide "
            "(i.val+1 = j.val ∨ j.val+1 = i.val)",
            "def p3 := path 3", "def p4 := path 4",
            "def c4 : Graph 4 := fun i j => decide (i.val % 2 ≠ j.val % 2)"]
    expected = []
    for name, case in instances.items():
        g = name.lower()
        n = len(case["input"]["vertices"])
        code.extend([
            f"theorem {g}Yes : independentYes {g} 2 := "
            "⟨[0,2], by decide, by decide, by decide +kernel⟩",
            f"theorem {g}Output : decisionYes (reduction {g} 2) := "
            f"(correct {n} 2 {g} (by decide) (by decide)).mp {g}Yes",
            f"#eval (pairs {g}).map fun (u,v) => [u,v]",
            f"#eval let x := reduction {g} 2; [x.A, x.size, x.threshold, "
            "x.A^2 + (x.middles.map (fun b => (b.q+b.j)*b.count)).sum]",
            f"#eval (reduction {g} 2).middles.map fun b => [b.q,b.j,b.count]",
        ])
        expected.extend([case["input"]["undirected_edges"], [
            case["sources"], int(case["vertex_count"]), int(case["length_bound"]), int(case["arc_count"])
        ], [[r["q"], r["j"], int(r["copies"])] for r in case["middle_types"]]])
    code.append("end Gamma.Reduction.PathCycleExport")
    result = subprocess.run(["lake", "env", "lean", "--stdin"],
                            input="\n".join(code)+"\n", encoding="utf-8", capture_output=True,
                            cwd=HERE.parent/"lean/three-partite")
    if result.returncode:
        raise RuntimeError(result.stdout+result.stderr)
    output = result.stdout.strip()
    for want in expected:
        got, end = json.JSONDecoder().raw_decode(output)
        assert got == want
        output = output[end:].lstrip()
    assert not output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare both JSON files without rewriting them.")
    parser.add_argument("--lean", action="store_true", help="Also verify all three instances using the built Lean project.")
    args = parser.parse_args()
    instances = {name: export_case(n, edges) for name, (n, edges) in CASES.items()}
    data = {
        "description": "Independent Set to three-partite Γ-oriented minimum linear arrangement, k = 2.",
        "indexing": "Input vertices start at 0. Sources S_i and sinks T_i are each indexed from 1 to a. Each block has exactly 'copies' distinct middle vertices.",
        "arc_rule": [
            "Include S_i → T_j for every pair of source and sink indices.",
            "For each middle vertex v of a block (q,j), include S_i → v for 1 ≤ i ≤ q, and v → T_r for 1 ≤ r ≤ j.",
            "These are all the arcs."
        ],
        "flat_vertex_ids": "In Lean's zero-based order, list S_1 through S_a, then T_1 through T_a, then all middle copies in listed block order.",
        "objective": "A feasible order puts every tail before its head. Sum position(head) − position(tail) over all arcs and compare with length_bound using ≤.",
        "integer_format": "Large exact integers are decimal strings. Indices, coordinates and small counts are JSON integers.",
        "instances": instances,
    }
    c4 = instances["C4"]
    legacy = {
        "input": {key: val for key, val in c4["input"].items() if key != "independent_set_witness"},
        "indexing": "Input vertices start at 0. Source and sink indices start at 1.",
        "sources": c4["sources"], "sinks": c4["sinks"], "vertex_count": c4["vertex_count"],
        "arc_count": c4["arc_count"], "length_bound": c4["length_bound"],
        "arc_rule": ["Every source points to every sink.",
                     "For each listed middle copy v, S_i points to v exactly when i <= q.",
                     "The copy v points to T_i exactly when i <= j. These are all the arcs."],
        "integer_format": "Large exact integers are decimal strings.",
        "middle_types": [{key: row[key] for key in ("label","q","j","copies","kind")}
                         for row in c4["middle_types"]],
    }
    for filename, obj in (("Gamma-path-cycle-instances.json", data), ("Four-cycle-reduced-graph.json", legacy)):
        path = HERE / filename
        if args.check:
            if json.loads(path.read_text(encoding="utf-8")) != obj:
                raise SystemExit(f"{filename} differs from the generated instances")
        else:
            path.write_text(json.dumps(obj, ensure_ascii=False, indent=2)+"\n", encoding="utf-8")
    if args.lean:
        check_lean(instances)
    print("Checked P3, P4 and C4 at k=2: 18, 24 and 25 middle types.")


if __name__ == "__main__":
    main()
