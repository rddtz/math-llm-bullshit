/* geng PRUNE hook: at the final order, compute m_G[0,d1] exactly
   (= n - #positive eigenvalues of Q - d1 I, via Berkowitz charpoly in
   __int128 and Descartes' rule, exact for real-rooted polynomials),
   tally a histogram, print graph6 of graphs with m == TARGET to stdout,
   and prune everything so geng itself outputs nothing. */
#include "gtools.h"
#ifndef TARGET
#define TARGET 3
#endif
typedef __int128 i128;
void charpoly_berk(int n, const long long *M, i128 *c);
int npos_roots(int n, const i128 *c);
static unsigned long long hist[40];

int m_0_d1(graph *g, int n)
{
    long long M[32*32];
    i128 c[40];
    int i, j, d, d1 = 0;
    for (i = 0; i < n; ++i) { d = POPCOUNT(g[i]); if (d > d1) d1 = d; }
    for (i = 0; i < n; ++i) {
        d = POPCOUNT(g[i]);
        for (j = 0; j < n; ++j)
            M[i*n+j] = (i == j) ? (d - d1) : ((g[i] & bit[j]) ? 1 : 0);
    }
    charpoly_berk(n, M, c);
    return n - npos_roots(n, c);
}

int prune_count(graph *g, int n, int maxn)
{
    if (n < maxn) return 0;
    int m = m_0_d1(g, n);
    hist[m]++;
    if (m == TARGET) { printf("%s", ntog6(g, 1, n)); fflush(stdout); }
    return 1;
}

void summary_count(nauty_counter nout, double cpu)
{
    int i;
    fprintf(stderr, "HIST");
    for (i = 0; i < 40; ++i) if (hist[i]) fprintf(stderr, " m=%d:%llu", i, hist[i]);
    fprintf(stderr, "\n");
}
