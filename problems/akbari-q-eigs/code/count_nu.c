/* geng PRUNE hook (no pruning below maxn): at the final order compute
   nu(G) = number of nonpositive adjacency eigenvalues exactly and tally
   a histogram; prints graph6 of graphs with nu <= 3. Unpruned
   cross-check of the hereditary bound produced by prune_nonpos.c. */
#include "gtools.h"
int nonpos_adj(graph *g, int n);
static unsigned long long hist[40];
int prune_nu(graph *g, int n, int maxn)
{
    if (n < maxn) return 0;
    int nu = nonpos_adj(g, n);
    hist[nu]++;
    if (nu <= 3) { printf("%s", ntog6(g, 1, n)); fflush(stdout); }
    return 1;
}
void summary_nu(nauty_counter nout, double cpu)
{
    int i; fprintf(stderr, "NUHIST");
    for (i = 0; i < 40; ++i) if (hist[i]) fprintf(stderr, " nu=%d:%llu", i, hist[i]);
    fprintf(stderr, "\n");
}
