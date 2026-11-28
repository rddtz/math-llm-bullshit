/* geng PRUNE hook for Problem 1: at the final order compute
   m_G[d_n, 2n-2] = #eigenvalues of Q that are >= d_n
   = n - #negative roots of charpoly(Q - d_n I) (Descartes on p(-x), exact
   for real-rooted polynomials); tally histogram, print graph6 of graphs
   with value TARGET1. */
#include "gtools.h"
#ifndef TARGET1
#define TARGET1 3
#endif
typedef __int128 i128;
void charpoly_berk(int n, const long long *M, i128 *c);
int npos_roots(int n, const i128 *c);
static unsigned long long hist1[40];
int prune_m1(graph *g, int n, int maxn)
{
    long long M[32*32]; i128 c[40]; int i, j, d, dn = n;
    if (n < maxn) return 0;
    for (i = 0; i < n; ++i) { d = POPCOUNT(g[i]); if (d < dn) dn = d; }
    for (i = 0; i < n; ++i) { d = POPCOUNT(g[i]);
        for (j = 0; j < n; ++j) M[i*n+j] = (i == j) ? (d - dn) : ((g[i] & bit[j]) ? 1 : 0); }
    charpoly_berk(n, M, c);
    /* p(-x): coefficient of x^(n-k) gets sign (-1)^k  */
    for (i = 0; i <= n; ++i) if (i & 1) c[i] = -c[i];
    int m1 = n - npos_roots(n, c);
    hist1[m1]++;
    if (m1 == TARGET1) { printf("%s", ntog6(g, 1, n)); fflush(stdout); }
    return 1;
}
void summary_m1(nauty_counter nout, double cpu)
{
    int i; fprintf(stderr, "HIST1");
    for (i = 0; i < 40; ++i) if (hist1[i]) fprintf(stderr, " m=%d:%llu", i, hist1[i]);
    fprintf(stderr, "\n");
}
