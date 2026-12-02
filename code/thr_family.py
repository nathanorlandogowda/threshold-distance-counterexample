import numpy as np, sys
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
from thr_dp import delta2
# cross-check iterative vs recursive
import random
for n in range(5,40):
    for _ in range(20):
        d=sorted([random.randint(0,n-1) for _ in range(n)],reverse=True)
        assert delta2_iter(d)==delta2(tuple(d)),(n,d)
print('iterative DP == recursive DP on random tests')
fails=[];formula_ok=True
N=int(sys.argv[1])
for n in range(6,N+1):
    k=(n-2)//2
    d=[3]*k+([2] if n%2 else [])+[1]*(k+2)
    assert sum(d)==2*(n-1)
    v=delta2_iter(d); p=4*(n-5)
    if v>p: fails.append(n)
    if n%2==0 and k>=6 and v!=10*k-42: formula_ok=False; print('formula breaks at',n,v)
print('caterpillar beats path for n in', fails[0],'..',fails[-1],' count',len(fails),' all n in [34,N]?', fails==list(range(34,N+1)))
print('delta^2 = 10k-42 for even n=2k+2, k>=6:',formula_ok)
