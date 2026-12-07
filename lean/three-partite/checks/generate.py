"""Write lower-bound tables. Lean checks their contents independently."""
from pathlib import Path
from counterexample import vertices, eligible, end_set, pred, arcs

def values(restricted):
    memo = {}
    def compute(placed):
        m = sum(2**v for v in placed)
        if m not in memo:
            remaining = vertices - placed
            if not remaining:
                return 0
            cut = sum(u in placed and v in remaining for u,v in arcs)
            tails = [compute(placed | {v}) for v in remaining if pred[v] <= placed
                     and (not restricted or v != 1 or end_set(placed & eligible))]
            memo[m] = cut + min(tails)
        return memo[m]
    compute(frozenset())
    return memo

def main():
    a, b = values(False), values(True)
    assert a.keys() == b.keys()
    def tree(keys):
        if len(keys) == 1:
            k = keys[0]
            z = str(a[k]) if a[k] == b[k] else f"(if restricted then {b[k]} else {a[k]})"
            return f"(.entry {k} {z})"
        i = len(keys)//2
        space = "\n  " if len(keys)>=4 else " "
        return f"(.branch {keys[i]} {tree(keys[:i])}{space}{tree(keys[i:])})"
    f=Path(__file__).resolve().parents[1]/'Data.lean'
    f.write_text("import Example\nnamespace Gamma.Example\nset_option maxRecDepth 100000\n"
                 "set_option maxHeartbeats 0\ndef bounds (restricted : Bool) : Table :=\n  "
                 +tree(sorted(a))+"\nend Gamma.Example\n", encoding="utf-8")

if __name__=="__main__":
    main()
