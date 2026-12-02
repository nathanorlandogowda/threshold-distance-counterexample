from thr_dp import delta2
from threshold import partitions
import sys
for n in range(6,int(sys.argv[1])+1):
    best=[]
    for x in partitions(n-2,n,n-2):
        d=tuple(1+v for v in x)
        best.append((delta2(d),d))
    best.sort(reverse=True); path=4*(n-5)
    over=[(v,d) for v,d in best if v>path]
    fmt=lambda d: ','.join(f'{k}^{d.count(k)}' for k in sorted(set(d),reverse=True))
    print(n,'path',path,'max',best[0][0],fmt(best[0][1]),'| #seq beating path:',len(over), flush=True)
