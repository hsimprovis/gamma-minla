"""Compare the compiled Lean object against direct paper formulas on small graphs."""
from itertools import combinations
from math import comb
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def reference(n, edges, k):
    width = n + len(edges)
    paths = []
    for r, (i, j) in enumerate(edges):
        x, y = 2*width+r, 4*width+r
        paths.extend([(i, x), (x, y), (j, y)])
    n, edges, k = 5*width, sorted(paths), k+4*width
    unit = n//16+1
    assert len(edges) <= n and all(unit <= j-i for i, j in edges)
    L = 32
    U, T = (n+2)*L, (2**26)*(1+n)
    M = T*(2**24)*(1+n)**3
    A = 2*(U+2)
    g = [0]*n
    for i, j in edges:
        g[i] += 4*(j-i)+9
        g[j] += 5
        for v in range(i+1, j):
            g[v] += 9
    h = [16*unit + L*sum(j-i for a, j in edges if a == i) for i in range(n)]
    blocks = []
    for i in range(n):
        for dx, dy, multiplicity in [(2, 7, M), (4, 11, 2*M), (27, 3, 2*M),
                                      (30, 9, M), (25, 0, T*h[i]), (25, 2, T*g[i])]:
            blocks.append((i*L + dx + 1, U + 1 - ((n-i)*L + dy), multiplicity))
    for i, j in edges:
        blocks.append((j*L+17, U+1-((n-i)*L+5), T))
    m = sum(z for _, _, z in blocks)
    K = m*512
    blocks.insert(0, (A, A, K))
    arcs = A*A + sum((q+j)*z for q, j, z in blocks)
    # Count pairs sharing each boundary index by sweeping distinct endpoints.
    common = 0
    for coordinate in (0, 1):
        previous = 0
        for endpoint in sorted({b[coordinate] for b in blocks}):
            count = sum(b[2] for b in blocks if b[coordinate] >= endpoint)
            common += (endpoint-previous)*comb(count, 2)
            previous = endpoint
    B = arcs + A**3 - A**2 + K*(2*A**2 - A) + common
    Q = M*T*(5*sum(h) + 2*sum(g) +
             sum(48*(j-i)*(j-i-1)+10*(j-i)+14 for i, j in edges))
    reserve = 6*M*sum(max(0, 3*A*t-t*t-1024*A) for t in range(0, 32*n, 32))
    C = B + reserve + Q + M*T*unit*(8-16*k)
    assert 8*(C-B) < M*M
    return [A, 2*A+m+K, C, *(x for block in blocks for x in block)]


def main():
    src = Path(__file__).resolve().parents[1]
    expected, program = [], ['import MachineSpace', 'open Gamma Gamma.Reduction',
        'def showCase (n k : Nat) (es : List (Nat × Nat)) : List Nat :=',
        '  let a := (List.range (n*n)).map fun i => es.contains (i/n, i%n)',
        '  let z := Machine.Model.prepare (n,k,a)',
        '  let I := Machine.Model.build z.1 z.2.1 z.2.2',
        '  [I.1, 2*I.1 + Machine.Model.mass I.2.1, I.2.2] ++',
        '    I.2.1.flatMap (fun c => [c.1,c.2.1,c.2.2])']
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            es = [p for bit, p in enumerate(pairs) if mask >> bit & 1]
            for k in range(n+1):
                expected.append(reference(n, es, k))
                program.append(f'#eval IO.println (String.intercalate "," ((showCase {n} {k} {es}).map toString))')
    with TemporaryDirectory(dir=src) as d:
        f = Path(d)/'DirectCheck.lean'
        f.write_text('\n'.join(program)+'\n', encoding='utf8')
        result = subprocess.run(['lake', 'env', 'lean', '-j', '1', str(f)], cwd=src,
                                capture_output=True, text=True, encoding='utf8')
        if result.returncode:
            raise SystemExit(result.stdout[:1400]+result.stderr[:800])
        actual = [list(map(int, row.split(','))) for row in result.stdout.splitlines()]
    if actual != expected:
        raise SystemExit('Direct counts, block order or threshold mismatch')
    print(f'All {len(actual)} graph/target combinations agree on A, N, C and every block.')


if __name__ == '__main__':
    main()
