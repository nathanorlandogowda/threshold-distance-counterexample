"""Counterexample to the Path maximiser conjecture (P. M. King, MATCH Commun. Math. Comput. Chem. 98 (2027) 149-175, Conjecture 1):
   for every tree T on n>=6 vertices, delta(T)^2 <= 4(n-5), equality iff T = P_n.
delta(G) = Euclidean distance from the degree partition of G to the nearest threshold partition."""
import networkx as nx
from thr_dp import delta2
def caterpillar(k):              # spine of k vertices, every spine vertex of degree 3
    G=nx.path_graph(k); nxt=k
    for v in range(k):
        for _ in range(3-G.degree(v)): G.add_edge(v,nxt); nxt+=1
    return G
for k in (15,16,17,20):
    T=caterpillar(k); n=T.number_of_nodes(); assert nx.is_tree(T)
    d=tuple(sorted((x for _,x in T.degree()),reverse=True))
    print(f"n={n}: caterpillar deg seq 3^{d.count(3)},1^{d.count(1)}  delta^2={delta2(d)}  path 4(n-5)={4*(n-5)}  ->",
          'VIOLATES' if delta2(d)>4*(n-5) else ('TIES (uniqueness fails)' if delta2(d)==4*(n-5) else 'ok'))
print('path check n=34:', delta2(tuple([2]*32+[1,1])), '= 4(34-5) =',4*29)
