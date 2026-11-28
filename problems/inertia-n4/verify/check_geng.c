/*
 * Independent cross-check: read ALL graphs (graph6) from geng, keep PD ones,
 * compute inertia exactly via integer characteristic polynomial
 * (Faddeev-LeVerrier, exact integer division) + Descartes rule of signs
 * (exact for real-rooted polynomials), and count.
 * Also verifies Sumner's lemma on each PD graph: some vertex v has G-v PD,
 * and specifically: for a min-degree vertex u, either G-u is PD or G-x is PD
 * where x is the larger member of a twin pair of G-u.
 * Output: n PD reduced_by_m[0..8] connected_reduced_by_m sumner_fail
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;

static int parse(const char *s, u64 *adj) {
    int n = s[0] - 63; int b = 0;
    memset(adj, 0, 8 * n);
    const char *p = s + 1; int bitpos = 0; int cur = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++) {
            if (bitpos == 0) { cur = *p++ - 63; bitpos = 6; }
            bitpos--;
            if ((cur >> bitpos) & 1) { adj[i] |= 1ULL << j; adj[j] |= 1ULL << i; }
            b++;
        }
    return n;
}
static int is_pd_minus(const u64 *adj, int n, int w) {
    u64 mask = (w >= 0) ? ~(1ULL << w) : ~0ULL;
    for (int a = 0; a < n; a++) if (a != w)
        for (int b = a + 1; b < n; b++) if (b != w)
            if ((adj[a] & mask) == (adj[b] & mask)) return 0;
    return 1;
}
static void inertia(const u64 *adj, int n, int *pp, int *zz, int *mm) {
    long long A[16][16], M[16][16], T[16][16], c[17];
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) A[i][j] = (adj[i] >> j) & 1;
    memset(M, 0, sizeof M);
    c[n] = 1;
    for (int k = 1; k <= n; k++) {
        /* M_k = A M_{k-1} + c_{n-k+1} I */
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) {
            long long s = 0;
            for (int l = 0; l < n; l++) s += A[i][l] * M[l][j];
            T[i][j] = s + (i == j ? c[n - k + 1] : 0);
        }
        memcpy(M, T, sizeof M);
        long long tr = 0;
        for (int i = 0; i < n; i++) for (int l = 0; l < n; l++) tr += A[i][l] * M[l][i];
        if (tr % k) { fprintf(stderr, "non-exact\n"); exit(1); }
        c[n - k] = -tr / k;
    }
    int z = 0; while (z <= n && c[z] == 0) z++;
    int pos = 0, neg = 0, last = 0, lastn = 0;
    for (int i = z; i <= n; i++) {
        if (c[i] == 0) continue;
        int s = c[i] > 0 ? 1 : -1;
        int sn = (i % 2) ? -s : s;
        if (last && s != last) pos++;
        if (lastn && sn != lastn) neg++;
        last = s; lastn = sn;
    }
    if (pos + neg + z != n) { fprintf(stderr, "descartes mismatch\n"); exit(1); }
    *pp = pos; *zz = z; *mm = neg;
}
static int connected(const u64 *adj, int n) {
    u64 seen = 1, fr = 1, all = (1ULL << n) - 1;
    while (fr) { u64 nf = 0, f = fr; while (f) { int v = __builtin_ctzll(f); f &= f - 1; nf |= adj[v]; } fr = nf & ~seen; seen |= nf; }
    return seen == all;
}
int main(void) {
    char line[256]; u64 adj[64];
    long long pd = 0, red[16] = {0}, conn[16] = {0}, sfail = 0, sfail2 = 0; int maxp[16]; int nn = 0;
    for (int i = 0; i < 16; i++) maxp[i] = -1;
    while (fgets(line, sizeof line, stdin)) {
        if (line[0] == '>') continue;
        line[strcspn(line, "\r\n")] = 0;
        int n = parse(line, adj); nn = n;
        if (!is_pd_minus(adj, n, -1)) continue;
        pd++;
        if (n >= 2) {
            int ok = 0;
            for (int w = 0; w < n && !ok; w++) if (is_pd_minus(adj, n, w)) ok = 1;
            if (!ok) sfail++;
            /* refined statement: u min degree; either G-u PD or G-x PD */
            int u = 0; for (int v = 1; v < n; v++) if (__builtin_popcountll(adj[v]) < __builtin_popcountll(adj[u])) u = v;
            if (!is_pd_minus(adj, n, u)) {
                int found = 0;
                u64 mask = ~(1ULL << u);
                for (int a = 0; a < n && !found; a++) if (a != u)
                    for (int b = 0; b < n; b++) if (b != u && b != a && (adj[a] & mask) == (adj[b] & mask) && ((adj[a] >> u) & 1)) {
                        if (!is_pd_minus(adj, n, a)) sfail2++;
                        found = 1; break;
                    }
                if (!found) sfail2++;
            }
        }
        int iso = 0; for (int v = 0; v < n; v++) if (!adj[v]) iso = 1;
        if (iso) continue;
        int p, z, m; inertia(adj, n, &p, &z, &m);
        red[m]++; if (p > maxp[m]) maxp[m] = p;
        if (connected(adj, n)) conn[m]++;
    }
    printf("n=%d PD=%lld", nn, pd);
    for (int i = 0; i <= 8; i++) printf(" r%d=%lld", i, red[i]);
    for (int i = 0; i <= 8; i++) printf(" P%d=%d", i, maxp[i]);
    for (int i = 0; i <= 8; i++) printf(" c%d=%lld", i, conn[i]);
    printf(" sumner_fail=%lld refined_fail=%lld\n", sfail, sfail2);
    return 0;
}
