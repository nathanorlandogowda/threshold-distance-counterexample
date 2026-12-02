"""Independent recomputation of Table 1 (h(p) for 2 <= p <= 11).

Unlike support_proof.py, this does NOT use the degree formula: it builds every threshold graph
explicitly with networkx (add vertex i; if b_i = 1 join it to all earlier vertices), keeps those
with no isolated vertex (the set C(p)), reads the degrees from the graph, and minimises
sum_j (3 - sigma_j)^2 over the sorted degree sequences sigma.
"""
import itertools
import networkx as nx

EXPECTED = {2: 8, 3: 3, 4: 0, 5: 3, 6: 10, 7: 19, 8: 30, 9: 43, 10: 58, 11: 75}  # Table 1 of the paper

total = 0
ok = True
for p in range(2, 12):
    seqs = set()
    for bits in itertools.product([0, 1], repeat=p - 1):
        G = nx.Graph()
        G.add_node(0)
        for i, b in enumerate(bits, start=1):
            G.add_node(i)
            if b:
                G.add_edges_from((i, j) for j in range(i))
        if any(deg == 0 for _, deg in G.degree()):
            continue  # not in C(p): has an isolated vertex
        seqs.add(tuple(sorted((deg for _, deg in G.degree()), reverse=True)))
    total += len(seqs)
    h = min(sum((3 - s) ** 2 for s in sig) for sig in seqs)
    best = [sig for sig in seqs if sum((3 - s) ** 2 for s in sig) == h]
    good = (h == EXPECTED[p]) and (len(seqs) == 2 ** (p - 2))
    ok &= good
    print(f"p={p:2d} |C(p)|={len(seqs):4d} (2^(p-2)={2**(p-2):4d})  h(p)={h:3d}  h(p)-9p={h-9*p:4d}  "
          f"minimisers={sorted(best, reverse=True)[:2]}  {'OK' if good else 'MISMATCH'}")
print("total partitions in C(2..11):", total)
print("TABLE 1 CONFIRMED" if ok and total == 1023 else "TABLE 1 MISMATCH")
