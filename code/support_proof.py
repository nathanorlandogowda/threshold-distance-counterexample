"""Check the 'support decomposition' proof that delta^2(T_n) = 5n-52 (n even) / 5n-53 (n odd) for all n >= 26.
Key facts: a threshold partition with p nonzero entries is a CONNECTED threshold partition of order p padded with zeros,
and its largest entry is p-1."""
import itertools
import numpy as np
def delta2_iter(d):
    """same DP as thr_dp.delta2 but iterative (O(n^2)), for large n"""
    n=len(d); d=np.asarray(d,dtype=np.int64)
    # f[a][c] with a+c = s, process s from n-1 down to 0
    # i = n-1-a-c; base i==0 -> (d[a]-a)^2
    prev=None
    for s in range(n-1,-1,-1):
        a=np.arange(0,s+1); c=s-a; i=n-1-s
        if i==0: cur=(d[a]-a)**2
        else:
            dom=(d[a]-(i+a))**2+prev[a+1]      # f(a+1,c): index a+1 in level s+1
            iso=(d[n-1-c]-a)**2+prev[a]        # f(a,c+1): index a in level s+1
            cur=np.minimum(dom,iso)
        prev=cur
    return int(prev[0])
from threshold import TP
import numpy as np

from functools import lru_cache
@lru_cache(None)
def connected_tps(p):
    """all threshold partitions of order p whose graph has no isolated vertex: last creation step dominating"""
    out=set()
    for bits in itertools.product([0,1], repeat=p-2):
        b=list(bits)+[1]                       # b_1..b_{p-1}, last one dominating
        deg=[0]*p
        after=0
        for i in range(p-1,0,-1):
            bi=b[i-1]; deg[i]=(i if bi else 0)+after; after+=bi
        deg[0]=after
        out.add(tuple(sorted(deg,reverse=True)))
    return out

# 1. structural facts checked on every threshold partition of order <= 16
for n in range(2,15):
    for t in TP(n).tolist():
        p=sum(1 for x in t if x>0)
        assert p==0 or (t[0]==p-1 and tuple(t[:p]) in connected_tps(p)), (n,t)
print('fact checked for all threshold partitions of order <= 14: largest entry = (#nonzero) - 1, nonzero part is connected TP')

# 2. h(p) = min over connected threshold partitions sigma of order p of sum (3 - sigma_j)^2
h={}
for p in range(2,12):
    best=min(connected_tps(p), key=lambda s: sum((3-x)**2 for x in s))
    h[p]=(sum((3-x)**2 for x in best), best)
for p in sorted(h): print(f'p={p:2d}  h(p)={h[p][0]:3d}  h(p)-9p={h[p][0]-9*p:4d}  minimiser {h[p][1]}')
c=min(h[p][0]-9*p for p in h); print('min_{2<=p<=11} h(p)-9p =',c, ' (p=0 gives 0)')
# 3. crude bound for p >= 12: h(p) >= (p-4)^2 so h(p)-9p >= (p-4)^2-9p >= -44
print('min over p in 12..200 of (p-4)^2-9p =', min((p-4)**2-9*p for p in range(12,201)))
# 4. resulting formula vs exact DP
bad=[]
for n in range(26,401):
    k=(n-2)//2
    d=[3]*k+([2] if n%2 else [])+[1]*(k+2)
    formula=5*n-52 if n%2==0 else 5*n-53
    if delta2_iter(d)!=formula: bad.append(n)
print('formula 5n-52 / 5n-53 vs exact DP for n=26..400: mismatches', bad)
