"""Checks triple bounds against explicit arc lengths on deterministic instances."""
from itertools import combinations, combinations_with_replacement, product
from random import Random

def setup(A, points):
    m = len(points)
    K = A*m
    src = set(range(A))
    snk = set(range(A, 2*A))
    pt = dict(enumerate(points+[(A,A)]*K, 2*A))
    reg = list(pt)[:m]
    anchors = list(pt)[m:]
    arcs = set(product(src, snk))
    intervals = {s: (0, 2*(s+1)) for s in src}
    intervals.update({t: (4*A+4-2*(t-A+1), 4*A+4) for t in snk})
    for v, (q,j) in pt.items():
        intervals[v] = (2*q+1, 4*A+3-2*j)
        arcs.update((s,v) for s in range(q))
        arcs.update((v,t) for t in range(A,A+j))
    assert arcs == {(s,t) for s,t in product(intervals, repeat=2)
                    if intervals[s][1] < intervals[t][0]}
    pred = {u: {v for v in intervals if (v,u) in arcs} for u in intervals}
    C = (len(arcs) + A**3 - A**2 + K*(2*A**2-A)
         + sum(min(q,r)+min(j,k) for (q,j),(r,k) in combinations(pt.values(),2)))

    def random_order(rng):
        pending = set(intervals)
        while pending:
            v = rng.choice([u for u in sorted(pending) if not pred[u] & pending])
            yield v
            pending.remove(v)

    def canonical(L):
        for s in sorted(src):
            yield s
            yield from sorted((v for v in L if pt[v][0]==s+1), key=lambda v:pt[v][1])
        yield from anchors
        for t in sorted(snk,reverse=True):
            yield from sorted((v for v in set(reg)-L if pt[v][1]==t-A+1), key=lambda v:-pt[v][0])
            yield t

    def check(order, wanted=None):
        pos = {v:i for i,v in enumerate(order)}
        assert pos.keys()==intervals.keys()
        assert all(pos[v]<pos[u] for v,u in arcs)
        cost = sum(pos[u]-pos[v] for v,u in arcs)
        L = {v for v in reg if sum(pos[s]<pos[v] for s in src)==pt[v][0]}
        R = {v for v in reg if sum(pos[t]>pos[v] for t in snk)==pt[v][1]}
        free = set(reg)-L-R
        assert not L & R
        single = sum(sum(pos[s]<pos[v]<pos[t] for s,t in product(src,snk))
                     + sum(sum(pos[a]<pos[b]<pos[c] for b in src|snk)
                           for a,c in arcs if a==v or c==v) for v in reg)
        assert 0 <= single <= 5*m*A*A
        for X in [L,L|free]:
            energy = 0
            for v,u in combinations(reg,2):
                a,b = pt[v][0]-pt[u][0], pt[v][1]-pt[u][1]
                if a*b < 0:
                    if v in X and u in X: energy += abs(b)
                    if v not in X and u not in X: energy += abs(a)
            assert cost>=C+single+energy
            if wanted is not None:
                assert wanted==X and not free
                assert cost==C+single+energy
        return bool(free)
    def exhaustive(prefix=(),pending=None):
        if pending is None:
            pending=set(intervals)
        if not pending:
            yield prefix
            return
        for u in sorted(pending):
            if pred[u] & pending:
                continue
            # Permuting identical anchors does not affect the objective or classification.
            if u>anchors[0] and u-1 in pending:
                continue
            yield from exhaustive(prefix+(u,),pending-{u})

    return reg,random_order,canonical,check,exhaustive

def main():
    rng=Random(1187)
    total=canonical_count=free_count=0
    for _ in range(200):
        A=rng.randrange(2,7)
        points=[(rng.randrange(1,A),rng.randrange(1,A)) for _ in range(rng.randrange(1,7))]
        reg,random_order,canonical,check,_=setup(A,points)
        for _ in range(16):
            total+=1
            free_count+=check(random_order(rng))
        for flags in product((True,False),repeat=len(reg)):
            L={v for v,f in zip(reg,flags) if f}
            check(canonical(L),L)
            canonical_count+=1
    print(f"{total} random extensions ({free_count} with free middles), "
          f"{canonical_count} canonical extensions verified")
    total=instances=0
    for A in (2,3):
        for m in (1,2):
            for ps in combinations_with_replacement(product(range(1,A),repeat=2),m):
                _,_,_,check,exhaustive=setup(A,list(ps))
                instances+=1
                for seq in exhaustive():
                    check(seq)
                    total+=1
    print(f"{total} extensions in {instances} tiny instances verified exhaustively "
          "up to permutations of anchor twins")

if __name__=="__main__":
    main()
