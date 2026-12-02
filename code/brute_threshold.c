/* Independent brute-force check (no structural lemma used).
   Enumerates ALL 2^(n-1) threshold-graph creation sequences on n vertices,
   computes the degree sequence directly, sorts it (counting sort), and finds the
   minimum squared Euclidean distance to each target sequence (sorted descending).

   Threshold graph from creation sequence b_1..b_{n-1}: vertex i (i=1..n-1) is added
   either isolated (b_i=0) or dominating (b_i=1, joined to all earlier vertices 0..i-1).
   deg(i) = b_i*i + #{j>i : b_j=1}; deg(0) = #{j>0 : b_j=1}.

   usage: brute_threshold n "t1_0,t1_1,..." "t2_0,..."   (targets sorted descending)
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <omp.h>

#define MAXN 40
static int parse(const char *s, int *out) {
    int k = 0; const char *p = s;
    while (*p) { out[k++] = (int)strtol(p, (char **)&p, 10); if (*p == ',') p++; }
    return k;
}
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage\n"); return 1; }
    int n = atoi(argv[1]);
    int nt = argc - 2, T[4][MAXN];
    for (int t = 0; t < nt; t++) if (parse(argv[2 + t], T[t]) != n) { fprintf(stderr, "target %d length != n\n", t); return 1; }
    uint64_t N = 1ULL << (n - 1);
    long long gbest[4]; uint64_t garg[4]; uint64_t gcount[4];
    for (int t = 0; t < nt; t++) { gbest[t] = 1LL << 60; garg[t] = 0; gcount[t] = 0; }

    #pragma omp parallel
    {
        long long best[4]; uint64_t arg[4], cnt[4];
        for (int t = 0; t < nt; t++) { best[t] = 1LL << 60; arg[t] = 0; cnt[t] = 0; }
        int deg[MAXN], hist[MAXN], sorted[MAXN];
        #pragma omp for schedule(dynamic, 1 << 16)
        for (long long m = 0; m < (long long)N; m++) {
            uint64_t mask = (uint64_t)m;            /* bit (i-1) = b_i for i=1..n-1 */
            int after = 0;
            for (int i = n - 1; i >= 1; i--) {
                int b = (mask >> (i - 1)) & 1;
                deg[i] = (b ? i : 0) + after;
                after += b;
            }
            deg[0] = after;
            memset(hist, 0, sizeof(int) * n);
            for (int i = 0; i < n; i++) hist[deg[i]]++;
            int pos = 0;
            for (int v = n - 1; v >= 0; v--) for (int c = 0; c < hist[v]; c++) sorted[pos++] = v;
            for (int t = 0; t < nt; t++) {
                long long s = 0;
                for (int i = 0; i < n; i++) { int e = sorted[i] - T[t][i]; s += e * e; }
                if (s < best[t]) { best[t] = s; arg[t] = mask; cnt[t] = 1; }
                else if (s == best[t]) cnt[t]++;
            }
        }
        #pragma omp critical
        for (int t = 0; t < nt; t++) {
            if (best[t] < gbest[t]) { gbest[t] = best[t]; garg[t] = arg[t]; gcount[t] = cnt[t]; }
            else if (best[t] == gbest[t]) gcount[t] += cnt[t];
        }
    }
    printf("n=%d, creation sequences checked: %llu\n", n, (unsigned long long)N);
    for (int t = 0; t < nt; t++) {
        printf("target %d: min dist^2 = %lld, attained by %llu sequences, e.g. mask=%llu\n",
               t, gbest[t], (unsigned long long)gcount[t], (unsigned long long)garg[t]);
    }
    return 0;
}
