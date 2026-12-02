# A counterexample to the path maximiser conjecture for the threshold distance of trees

**Conjecture (P. M. King, MATCH Commun. Math. Comput. Chem. 98 (2027) 149–175, Conjecture 1).**
For every tree T on n ≥ 6 vertices, δ(T)² ≤ δ(P_n)² = 4(n − 5), with equality only for the path.
Here δ(G) is the Euclidean distance from the degree partition of G to the nearest threshold partition.

**Result: the conjecture is false.**

* The 34-vertex caterpillar with degree partition (3^16, 1^18) has **δ² = 118 > 116 = δ(P₃₄)²**.
  This is verified by exhaustive enumeration of all 2^33 = 8,589,934,592 threshold partitions of order 34
  ([`code/brute_threshold.c`](code/brute_threshold.c), output in [`results/bruteforce_n34.txt`](results/bruteforce_n34.txt)).
* The same caterpillars beat the path for **every n from 34 to 600**, with δ² = 5n − 52 (n even) and 5n − 53 (n odd).
  The excess over the path is n − 32 (n even) or n − 33 (n odd), which grows without bound.
* The "equality only for the path" part also fails at n = 6, 32 and 33 (ties).
* **Formally verified in Lean 4 + Mathlib** ([`lean/TdVerify.lean`](lean/TdVerify.lean)): for every one of the
  2^33 creation sequences of order 34, the threshold partition is at squared distance ≥ 118 from (3^16, 1^18),
  the value 118 is attained, and the path's value is 116. The theorems depend only on Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`); no `sorry`, no `native_decide` ([`lean/axioms.txt`](lean/axioms.txt)).

Author: Nathan Orlando Gowda (Universitas Padjadjaran, Indonesia). Note: [`paper/note.pdf`](paper/note.pdf). Archived at Zenodo: [doi:10.5281/zenodo.24755761](https://doi.org/10.5281/zenodo.24755761).

## Reproduce

Requirements: Python 3 with `numpy` and `networkx`, and a C compiler with OpenMP (e.g. gcc).

```bash
# 1. exhaustive check at n = 34 (about 2-3 minutes on 16 threads)
gcc -O3 -march=native -fopenmp code/brute_threshold.c -o brute_threshold
./brute_threshold 34 $(python -c "print(','.join(['3']*16+['1']*18))") $(python -c "print(','.join(['2']*32+['1']*2))")
#   expected: target 0 (caterpillar) min dist^2 = 118 ; target 1 (path) min dist^2 = 116

# 2. exact dynamic program, checked against brute force, for the caterpillar family n = 6..600
cd code && python thr_family.py 600

# 3. every tree degree partition for n = 6..44
python thr_run.py 44

# 4. the explicit caterpillars
python certify_king.py

# 5. Lean proof: Lean 4.36.0 + Mathlib v4.36.0 (pinned in lean/lean-toolchain and lean/lake-manifest.json)
#    install elan (https://github.com/leanprover/elan), then:
cd ../lean && lake exe cache get && lake env lean TdVerify.lean
```

The Lean file defines threshold partitions through creation sequences exactly as in King's paper
(`degOf`, `degList`, `tp`), proves that the sorted order is "dominating vertices in decreasing order of
creation, then isolated vertices" (Lemma 2 of the note), proves that the dynamic program is a lower bound
for every creation sequence, and evaluates it in the kernel (`decide`). The main statement is
`TdVerify.king_conjecture_fails`. Not formalised: that (3^16, 1^18) is the degree partition of a tree
(the caterpillar is built explicitly in `code/certify_king.py`).

## Files

| file | what it does |
|---|---|
| `code/brute_threshold.c` | enumerates every threshold-graph creation sequence, computes and sorts degrees, returns the minimum squared distance to given targets; uses no structural lemma |
| `code/threshold.py` | Python brute force over all threshold partitions (n ≤ 24) |
| `code/thr_dp.py` | exact O(n²) dynamic program (Section 3 of the note), self-tested against brute force |
| `code/thr_family.py` | iterative DP for large n; checks the caterpillar family and the closed formulas |
| `code/thr_run.py` | δ² for every tree degree partition of order n |
| `code/audit_against_king.py` | reproduces every value of δ published in King's paper (98 checks), confirming we use his exact definition |
| `code/cmp_c_python.py` | compares the C enumerator with the Python enumeration for every n = 6..24 (76 comparisons) |
| `code/support_proof.py` | Table 1 (h(p), p = 2..11) and the support-decomposition proof check for all n >= 26 |
| `code/table_h_networkx.py` | independent recomputation of Table 1 by building every threshold graph explicitly (networkx) |
| `code/zagreb_check.py` | the first-Zagreb-index bounds, ties for n <= 33, and the max-degree-3 criterion |
| `code/prop4_crosscheck.py` | counts the 313,058 tree degree partitions with 6 <= n <= 44 and cross-checks the DP against brute force for all 1,590 with n <= 20 |
| `code/certify_king.py` | builds the caterpillars with networkx and prints δ² vs 4(n − 5) |
| `results/` | outputs of the commands above |

## Use of AI tools

AI tools were used to assist with the computer search, the verification code and the drafting of the note. The author verified all results and takes full responsibility for the content.

## License

Code: MIT. Text and data: CC BY 4.0.
