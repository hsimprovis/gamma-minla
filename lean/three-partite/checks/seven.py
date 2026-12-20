"""Independent finite check of the two objectives and the realizer on seven jobs."""
from itertools import permutations, product
from collections import Counter

# Sources s and b, three middles u,v,w, sinks d and t.
# Left and right prefix lengths in the induced seven-event obstruction.
src, mid, snk = 'sb', 'uvw', 'dt'
jobs = src + mid + snk
q, j = dict(zip(mid, (0,1,2))), dict(zip(mid,(2,1,0)))
edges = set(product(src,snk))
for x in mid:
    edges.update((s,x) for s in src[:q[x]])
    edges.update((x,t) for t in snk[:j[x]])
events = ['us','vu','tv','vb','wv','dw','wu']
incomp = [(x,y) for x,y in permutations(jobs,2) if (x,y) not in edges and (y,x) not in edges]
assert all(tuple(pair) in incomp for pair in events)
n = len(jobs)
load = {x:n+sum(t==x for s,t in edges)-sum(s==x for s,t in edges) for x in jobs}

def objective(seq,duration,weight):
    time = score = 0
    for x in seq:
        time += duration[x]
        score += time*weight[x]
    return score

ones = dict.fromkeys(jobs,1)
orders = set()
counts = Counter()
for seq in permutations(jobs):
    rank = {x:i for i,x in enumerate(seq,1)}
    if any(rank[s] >= rank[t] for s,t in edges):
        continue
    orders.add(''.join(seq))
    val = sum(rank[t]-rank[s] for s,t in edges)
    assert objective(seq,ones,load)==objective(seq[::-1],load,ones)==val+n*n*(n+1)//2
    hits = sum(rank[x]<rank[y] for x,y in events)
    assert hits<=3
    counts[hits]+=1

def mixed(bits):
    left = ''.join(s+''.join(x for x in mid if bits[x] and q[x]==i)
                   for i,s in enumerate(' '+src))
    right = ''.join(''.join(x for x in mid if not bits[x] and j[x]==i)+t
                    for i,t in reversed(list(enumerate(' '+snk))))
    return (left+right).replace(' ','')

L = mixed(dict.fromkeys(mid,True))[:-2]+snk
R = src[::-1]+mixed(dict.fromkeys(mid,False))[2:]
I = src[::-1]+mid[::-1]+snk
cert = [L,R,I,I]*8 + [mixed(dict(zip(mid,b))) for b in product([True,False],repeat=3)]*4
assert set(cert)<=orders
assert all(any(s.index(x)<s.index(y) for s in (L,R,I)) for x,y in incomp)
coverage = min(sum(s.index(x)<s.index(y) for s in cert) for x,y in incomp)
assert 8*coverage>=3*len(cert)
print(f'{len(orders)} feasible orders checked, both objectives agree. Maximum cycle hits {max(counts)}.')
print(f'Least directional coverage {coverage}/{len(cert)}. Job loads {load}.')
