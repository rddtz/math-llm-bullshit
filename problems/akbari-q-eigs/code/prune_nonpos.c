/* geng PRUNE hook: reject graphs whose adjacency matrix has more than
   KMAX (default 3) nonpositive eigenvalues (counted with multiplicity).
   Exact: characteristic polynomial via division-free Berkowitz in
   __int128; number of positive roots of a real-rooted polynomial equals
   the number of sign changes of its coefficient sequence (Descartes).
   The class is hereditary by Cauchy interlacing. */
#include "gtools.h"
#ifndef KMAX
#define KMAX 3
#endif
typedef __int128 i128;

/* c[0..n]: det(xI - M) = sum_k c[k] x^(n-k), c[0] = 1 */
void charpoly_berk(int n, const long long *M, i128 *c)
{
    i128 p[40], q[40], t[40], v[40], w[40];
    int k, i, j, s;
    /* start with trailing 1x1 block: rows/cols n-1 */
    p[0] = 1; p[1] = -(i128)M[(n-1)*n + (n-1)];
    int sz = 1;
    for (k = n - 2; k >= 0; --k) {
        /* block A = M[k..n-1][k..n-1]; a = M[k][k]; R = row k, cols k+1..;
           C = col k rows k+1..; A' = M[k+1..][k+1..] of size sz */
        t[0] = 1; t[1] = -(i128)M[k*n + k];
        for (i = 0; i < sz; ++i) v[i] = M[(k+1+i)*n + k];  /* C */
        for (s = 2; s <= sz + 1; ++s) {
            i128 r = 0;
            for (i = 0; i < sz; ++i) r += (i128)M[k*n + k+1+i] * v[i];
            t[s] = -r;
            for (i = 0; i < sz; ++i) {
                i128 acc = 0;
                for (j = 0; j < sz; ++j) acc += (i128)M[(k+1+i)*n + k+1+j] * v[j];
                w[i] = acc;
            }
            for (i = 0; i < sz; ++i) v[i] = w[i];
        }
        /* q = T p, T is (sz+2)x(sz+1) lower Toeplitz with column t */
        for (i = 0; i <= sz + 1; ++i) {
            i128 acc = 0;
            for (j = 0; j <= sz && j <= i; ++j) acc += t[i-j] * p[j];
            q[i] = acc;
        }
        sz++;
        for (i = 0; i <= sz; ++i) p[i] = q[i];
    }
    for (i = 0; i <= n; ++i) c[i] = p[i];
}

/* number of positive roots (sign changes, zeros skipped) */
int npos_roots(int n, const i128 *c)
{
    int i, ch = 0, last = 0;
    for (i = 0; i <= n; ++i) {
        int sg = (c[i] > 0) - (c[i] < 0);
        if (sg) { if (last && sg != last) ch++; last = sg; }
    }
    return ch;
}

int nonpos_adj(graph *g, int n)
{
    long long M[32*32];
    i128 c[40];
    int i, j;
    for (i = 0; i < n; ++i)
        for (j = 0; j < n; ++j)
            M[i*n+j] = (g[i] & bit[j]) ? 1 : 0;
    charpoly_berk(n, M, c);
    return n - npos_roots(n, c);
}

int prune_nonpos(graph *g, int n, int maxn)
{
    if (n <= KMAX) return 0;
    return nonpos_adj(g, n) > KMAX;
}
