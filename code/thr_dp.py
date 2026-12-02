import sys
from functools import lru_cache
def delta2(d):
    """exact min over threshold partitions tau of sum (d_i - tau_i)^2; d sorted descending, length n.
    Creation steps i=n-1..1 processed from the end; a = #dominating seen, c = #isolated seen.
    Dominating at step i: degree i+a, sorted position a. Isolated at step i: degree a, position n-1-c.
    Vertex 0 has degree a_final and takes the one remaining position (a_final)."""
    n=len(d); INF=float('inf')
    @lru_cache(None)
    def f(a,c):
        i=n-1-a-c
        if i==0: return (d[a]-a)**2       # vertex 0: remaining slot is position a (= n-1-c)
        dom=(d[a]-(i+a))**2+f(a+1,c)
        iso=(d[n-1-c]-a)**2+f(a,c+1)
        return min(dom,iso)
    sys.setrecursionlimit(10000)
    r=f(0,0); f.cache_clear(); return r
if __name__=='__main__':
    import numpy as np
    from threshold import TP, partitions
    bad=0
    for n in range(4,17):
        T=TP(n).astype(np.int16)
        for x in partitions(n-2,n,n-2):
            d=tuple(1+v for v in x)
            if d[0]>n-1: continue
            bf=int(((T-np.array(d,np.int16))**2).sum(1).min())
            if bf!=delta2(d): bad+=1; print('MISMATCH',n,d,bf,delta2(d))
        # also random graphical-ish sequences
        rng=np.random.default_rng(n)
        for _ in range(300):
            d=tuple(sorted(rng.integers(0,n,size=n).tolist(),reverse=True))
            bf=int(((T-np.array(d,np.int16))**2).sum(1).min())
            if bf!=delta2(d): bad+=1; print('MISMATCH',n,d,bf,delta2(d))
    print('mismatches:',bad)
