import numpy as np, itertools, sys
def TP(n):
    N=1<<(n-1); b=((np.arange(N)[:,None]>>np.arange(n-1)[None,:])&1).astype(np.int16)  # b_1..b_{n-1}
    B=np.concatenate([np.zeros((N,1),np.int16),b],1)  # vertex i bit (b_0=0)
    idx=np.arange(n,dtype=np.int16)[None,:]
    later=np.cumsum(B[:,::-1],1)[:,::-1]-B  # number of dominating vertices after i
    deg=B*idx+later
    return -np.sort(-deg,1).astype(np.int8)
def partitions(total,parts,maxv):
    if parts==0:
        if total==0: yield ()
        return
    for v in range(min(total,maxv),-1,-1):
        if v*parts<total: break
        for r in partitions(total-v,parts-1,v): yield (v,)+r
for n in (range(6,int(sys.argv[1])+1) if __name__=="__main__" else []):
    T=TP(n).astype(np.int16); best=[]
    for x in partitions(n-2,n,n-2):
        d=np.array([1+v for v in x],np.int16)
        if d[0]>n-1: continue
        dist=((T-d)**2).sum(1).min(); best.append((int(dist),tuple(int(v) for v in d)))
    best.sort(reverse=True)
    path=4*(n-5)
    print(n,'path',path,'top3',[(a,''.join(map(str,b))) for a,b in best[:3]], 'VIOLATION' if best[0][0]>path or (best[0][0]==path and best[1][0]==path) else '', flush=True)
