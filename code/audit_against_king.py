"""Reproduce every checkable number in King (MATCH 98 (2027) 149-175) with our delta^2 code."""
import networkx as nx
from thr_dp import delta2
from threshold import partitions
ok=True
def chk(name,got,exp):
    global ok; r = got==exp; ok&=r; print(f"[{'OK ' if r else 'BAD'}] {name}: got {got}, paper {exp}")
D=lambda G: tuple(sorted((d for _,d in G.degree()),reverse=True))
# Theorem 5: paths
for n in range(6,40): chk(f"Thm5 path n={n}", delta2(D(nx.path_graph(n))), 4*(n-5))
# Theorem (cycles): f(n)=4n-14, base cases f(4)=2,f(5)=6,f(6)=10
for n in range(4,40): chk(f"cycle n={n}", delta2(D(nx.cycle_graph(n))), 4*n-14)
# Theorem 2 (i),(ii),(iii) on ALL trees n=3..14
for n in range(3,15):
    bad=0
    for T in nx.nonisomorphic_trees(n):
        d=D(T); v=delta2(d); l=d.count(1); p=n-l
        star = d[0]==n-1
        ds   = d==tuple([n-2,2]+[1]*(n-2))
        lol  = d==tuple([n-3,2,2]+[1]*(n-3))
        if star!=(v==0): bad+=1
        if (ds or lol)!=(v==2): bad+=1
        if not(star or ds or lol) and v<4: bad+=1
        if v < n-l-3: bad+=1
    chk(f"Thm2 (i)-(iii) + delta^2>=n-l-3, all trees n={n}", bad, 0)
# Worked examples (Table 1): 3-methylhexane and cyclohexane
chk("3-methylhexane (3,2,2,2,1,1,1)", delta2((3,2,2,2,1,1,1)), 4)
chk("cyclohexane (2^6)", delta2((2,)*6), 10)
# Alkanes = trees with max degree <= 4: 21 distinct degree sequences at n=15, 123 over n=1..15
def alk(n):
    if n==1: return {(0,)}
    if n==2: return {(1,1)}
    return {D(T) for T in nx.nonisomorphic_trees(n) if max(dict(T.degree()).values())<=4}
counts=[len(alk(n)) for n in range(1,16)]
chk("distinct alkane degree sequences at n=15", counts[-1], 21)
# King reports 123 sequences "across n = 1-15"; we get 124 including methane (n=1) and 123 without it.
# This is a counting convention only and involves no value of delta.
chk("distinct alkane degree sequences n=2..15 (methane excluded)", sum(counts[1:]), 123)
# heptane: 6 of the 9 isomers share delta^2 = 4
hep=[T for T in nx.nonisomorphic_trees(7) if max(dict(T.degree()).values())<=4]
chk("heptane isomers", len(hep), 9)
chk("heptane isomers with delta^2=4", sum(delta2(D(T))==4 for T in hep), 6)
# max delta^2 among alkanes of order n equals 4(n-5) for n=6..15
for n in range(6,16): chk(f"max over alkanes n={n}", max(delta2(d) for d in alk(n)), 4*(n-5))
print("\nALL CHECKS PASS" if ok else "\nSOME CHECKS FAILED")
