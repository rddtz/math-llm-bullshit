/* One-vertex extension for the hereditary class {nu <= KMAX}, connected.
   Reads graph6 lines (connected class members of order n) on stdin; for
   every nonempty subset S of vertices adds a new vertex adjacent to S,
   keeps the result if nu <= KMAX (exact, see prune_nonpos.c), and prints
   its canonical graph6 (nauty densenauty, getcanon). Pipe through sort -u.
   Completeness: every connected graph of order n+1 has a non-cut vertex,
   whose deletion leaves a connected induced subgraph, which lies in the
   class by heredity. */
#include "gtools.h"
#ifndef KMAX
#define KMAX 4
#endif
int nonpos_adj(graph *g, int n);
int main(void)
{
    char *s; int n, m = 1, i, nn;
    graph g[MAXN], h[MAXN], cg[MAXN];
    int lab[MAXN], ptn[MAXN], orbits[MAXN];
    static DEFAULTOPTIONS_GRAPH(options); statsblk stats;
    options.getcanon = TRUE;
    setword workspace[1000];
    while ((s = gtools_getline(stdin)) != NULL) {
        n = graphsize(s); stringtograph(s, g, 1);
        nn = n + 1;
        for (unsigned long S = 1; S < (1UL << n); ++S) {
            for (i = 0; i < n; ++i) h[i] = g[i];
            h[n] = 0;
            for (i = 0; i < n; ++i) if (S & (1UL << i)) { h[i] |= bit[n]; h[n] |= bit[i]; }
            if (nonpos_adj(h, nn) > KMAX) continue;
            densenauty(h, lab, ptn, orbits, &options, &stats, 1, nn, cg);
            writeg6(stdout, cg, 1, nn);
        }
    }
    return 0;
}
