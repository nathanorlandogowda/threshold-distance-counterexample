import subprocess, random, numpy as np, sys
from threshold import TP, partitions
random.seed(7); bad=0; total=0
for n in range(6,25):
    k=(n-2)//2
    cat=[3]*k+([2] if n%2 else [])+[1]*(k+2)
    path=[2]*(n-2)+[1,1]
    trees=[tuple(1+v for v in x) for x in partitions(n-2,n,n-2)]
    targets=[cat,path]+[list(t) for t in random.sample(trees,min(2,len(trees)))]
    out=subprocess.run(['./brute_threshold.exe',str(n)]+[','.join(map(str,t)) for t in targets],capture_output=True,text=True).stdout
    cvals=[int(l.split('=')[1].split(',')[0]) for l in out.splitlines() if l.startswith('target')]
    T=TP(n).astype(np.int16)
    pvals=[int(((T-np.array(t,np.int16))**2).sum(1).min()) for t in targets]
    total+=len(targets)
    if cvals!=pvals: bad+=1; print('MISMATCH',n,cvals,pvals)
print(f'C enumerator vs independent Python enumeration, n=6..24: {total} comparisons, mismatches: {bad}')
