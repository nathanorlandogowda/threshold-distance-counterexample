"""Checks for the first-Zagreb-index section.
Claim A: for every degree partition d of max degree D:  M1(d) - c_D <= delta^2(d) <= M1(d),
         c_D = max_{p>=2} (p*D^2 - (p-1-D)^2).
Claim B: for a tree with max degree <= D, M1(T) - M1(P_n) = B(T) = sum_v (d_v-1)(d_v-2).
Claim C: trees with D <= 3 and >= 22 vertices of degree 3 beat the path.
Also: list every tree degree partition with delta^2 >= 4(n-5) for n <= 33 (ties / smallest counterexample)."""
import random, numpy as np
from threshold import partitions
exec(open('support_proof.py').read().split('from threshold import TP')[0])   # brings delta2_iter
def cD(D): return max(p*D*D-(p-1-D)**2 for p in range(2,400))
print('c_2, c_3, c_4 =', cD(2), cD(3), cD(4))
worst={}
ties={}
for n in range(4,31):
    for x in partitions(n-2,n,n-2):
        d=tuple(1+v for v in x); D=d[0]
        M1=sum(v*v for v in d); dl=delta2_iter(d)
        assert dl<=M1, (d,'upper')
        assert M1-dl<=cD(D), (d,'lower',M1-dl,cD(D))
        B=sum((v-1)*(v-2) for v in d); assert M1-(4*n-6)==B
        worst[D]=max(worst.get(D,0),M1-dl)
print('Claims A,B hold for all tree degree partitions n<=30; largest M1-delta^2 seen by max degree:',dict(sorted(worst.items())))
for n in range(6,34):
    path=4*(n-5)
    eq=[ (delta2_iter(tuple(1+v for v in x)), tuple(1+v for v in x)) for x in partitions(n-2,n,n-2)]
    eq=[d for v,d in eq if v>=path and d!=tuple([2]*(n-2)+[1,1])]
    if eq: ties[n]=eq
fmt=lambda d: ','.join(f'{k}^{d.count(k)}' for k in sorted(set(d),reverse=True))
for n,l in ties.items(): print('n=%d: non-path partitions with delta^2 >= 4(n-5):'%n, [fmt(d)+(' (=)' if delta2_iter(d)==4*(n-5) else ' (>)') for d in l])
random.seed(1); bad=0
for _ in range(300):
    t=random.randint(22,60); n2=random.randint(0,60); n=2*t+2+n2
    d=[3]*t+[2]*n2+[1]*(t+2)
    if not delta2_iter(d)>4*(n-5): bad+=1
print('Claim C on 300 random (3^t,2^s,1^(t+2)) with t>=22: failures',bad)
