"""Reproducibility data for Proposition 4.
(1) Count the tree degree partitions of order n, 6 <= n <= 44: d = (1+x_1,...,1+x_n) with (x_1>=...>=x_n>=0)
    a partition of n-2 into at most n parts (so the count is p(n-2), the number of partitions of n-2).
(2) Cross-check the dynamic program against brute-force enumeration of TP(n) for EVERY tree degree partition
    with n <= 20, and confirm the maxima and ties used in Proposition 4 for that range."""
import numpy as np
from threshold import TP, partitions
from thr_dp import delta2

total = 0
counts = {}
for n in range(6, 45):
    c = sum(1 for _ in partitions(n - 2, n, n - 2))
    counts[n] = c; total += c
print('number of tree degree partitions per n:', counts)
print('total for 6 <= n <= 44:', total)

mism = 0; checked = 0
for n in range(6, 21):
    T = TP(n).astype(np.int16)
    best = None
    for x in partitions(n - 2, n, n - 2):
        d = tuple(1 + v for v in x)
        bf = int(((T - np.array(d, np.int16)) ** 2).sum(1).min())
        dp = delta2(d); checked += 1
        if bf != dp: mism += 1; print('MISMATCH', n, d, bf, dp)
        best = max(best or (-1,), (bf,))
    ok = best[0] == 4 * (n - 5)
    print(f'n={n:2d}: brute-force max delta^2 = {best[0]} (4(n-5) = {4*(n-5)}) {"OK" if ok else "!!"}')
print(f'DP vs brute force on all {checked} tree degree partitions with 6 <= n <= 20: mismatches = {mism}')
