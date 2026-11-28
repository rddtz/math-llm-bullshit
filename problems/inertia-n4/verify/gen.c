/*
 * Independent generator of point-determining (PD) graphs with n- <= MAXNEG.
 *
 * Design: level-by-level breadth-first generation with global isomorph
 * rejection through a sharded hash set of canonical forms (nauty densenauty
 * is used only as a black-box canonical labeller).
 *
 * Completeness: every PD graph G on >= 2 vertices has a vertex w with G-w PD
 * (Sumner 1973). Self-contained proof used here:
 *   If G-v is not PD there are a,b != v with N(a) = N(b) + {v} (disjoint).
 *   Lemma: if N(a) = N(b)+{v} and N(c) = N(d)+{a}, then c = v.
 *     (c in N(a). If c in N(b) then b in N(c) so b in N(d), so d in N(b)
 *      subset N(a), so a in N(d): contradiction. Hence c = v.)
 *   Let u have minimum degree and suppose G-u not PD: N(x) = N(b)+{u}.
 *   If also G-x not PD: N(c) = N(d)+{x}; the lemma gives c = u, so
 *   deg(d) = deg(u)-1 < min degree: contradiction. So G-u or G-x is PD.
 *   (Checked by brute force on all PD graphs with n <= 10, check_geng.c.)
 * By Cauchy interlacing n-(G-w) <= n-(G).
 * So level n+1 = { G+x : G in level n, x new vertex, G+x PD, n-(G+x) <= MAXNEG }.
 *
 * Duplicate reduction (not needed for correctness, only speed): a child G+x
 * is kept only if no vertex w of G+x with inv(w) > inv(x) is "deletable"
 * (G+x-w PD). Any graph H of level n+1 is still produced: take a deletable
 * w* of maximal inv; H-w* is PD with n- <= MAXNEG, so it is (iso to) a parent,
 * and extending that parent by w*'s neighbourhood reproduces H with x=w*.
 *
 * Exact inertia: In(child) is computed from In(parent) via the bordered matrix
 *   [[A, s],[s^T, 0]]:
 *   s not in col(A)           -> (p+1, z-1, m+1)
 *   s = A y, Q = s^T A^+ s:   Q>0 -> m+1 ; Q=0 -> z+1 ; Q<0 -> p+1
 * Col(A) and Q are computed exactly with integer (int128) fraction-free
 * elimination. Consistency checks: rank(A) == p+m for every parent, and
 * every duplicate insertion must carry the same inertia.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>
#include <stdatomic.h>
#include <time.h>
#include "nauty/nauty.h"

typedef __int128 i128;
typedef uint64_t u64;

#define MAXV 63
#define NSH (1 << 14)

static int MAXNEG = 4;
static int NTHREADS = 10;
static int MAXLEVEL = 64;

/* ---------------- hash set ---------------- */
typedef struct {
    pthread_mutex_t mu;
    u64 cap, cnt;
    u64 *d;
} shard_t;

typedef struct {
    int n, W;
    shard_t sh[NSH];
} table_t;

static int words_for(int n) { return (n * (n - 1) / 2 + 8 + 63) / 64; }

static table_t *table_new(int n) {
    table_t *t = calloc(1, sizeof(table_t));
    t->n = n; t->W = words_for(n);
    for (int i = 0; i < NSH; i++) {
        pthread_mutex_init(&t->sh[i].mu, NULL);
        t->sh[i].cap = 0; t->sh[i].cnt = 0; t->sh[i].d = NULL;
    }
    return t;
}
static void table_free(table_t *t) {
    for (int i = 0; i < NSH; i++) free(t->sh[i].d);
    free(t);
}
static inline u64 mix64(u64 x) {
    x ^= x >> 31; x *= 0x7fb5d329728ea185ULL;
    x ^= x >> 27; x *= 0x81dadef4bc2dd44dULL;
    x ^= x >> 33; return x;
}
/* key: W words, info stored in top 8 bits of last word; hash excludes info */
static inline u64 key_hash(const u64 *k, int W) {
    u64 h = 0x9e3779b97f4a7c15ULL;
    for (int i = 0; i < W; i++) {
        u64 w = k[i];
        if (i == W - 1) w &= 0x00ffffffffffffffULL;
        h = mix64(h ^ w) + (u64)i;
    }
    return mix64(h);
}
static inline int key_eq(const u64 *a, const u64 *b, int W) {
    for (int i = 0; i < W - 1; i++) if (a[i] != b[i]) return 0;
    return ((a[W-1] ^ b[W-1]) & 0x00ffffffffffffffULL) == 0;
}
static atomic_long g_inertia_conflicts;

static void shard_insert_raw(shard_t *s, const u64 *k, int W, u64 h) {
    u64 mask = s->cap - 1, pos = (h >> 14) & mask;
    for (;;) {
        u64 *e = s->d + pos * W;
        if (e[W-1] == 0 && (W == 1 || 1)) {
            int empty = 1;
            for (int i = 0; i < W; i++) if (e[i]) { empty = 0; break; }
            if (empty) { memcpy(e, k, 8 * W); s->cnt++; return; }
        }
        pos = (pos + 1) & mask;
    }
}
static int entry_empty(const u64 *e, int W) {
    for (int i = 0; i < W; i++) if (e[i]) return 0;
    return 1;
}
/* returns 1 if newly inserted */
static int table_insert(table_t *t, const u64 *k) {
    int W = t->W;
    u64 h = key_hash(k, W);
    shard_t *s = &t->sh[h & (NSH - 1)];
    pthread_mutex_lock(&s->mu);
    if (s->cap == 0) { s->cap = 16; s->d = calloc(s->cap * W, 8); }
    u64 mask = s->cap - 1, pos = (h >> 14) & mask;
    for (;;) {
        u64 *e = s->d + pos * W;
        if (entry_empty(e, W)) break;
        if (key_eq(e, k, W)) {
            if ((e[W-1] >> 56) != (k[W-1] >> 56)) atomic_fetch_add(&g_inertia_conflicts, 1);
            pthread_mutex_unlock(&s->mu);
            return 0;
        }
        pos = (pos + 1) & mask;
    }
    memcpy(s->d + pos * W, k, 8 * W);
    s->cnt++;
    if (s->cnt * 4 > s->cap * 3) {
        u64 oc = s->cap; u64 *od = s->d;
        s->cap = oc * 2; s->d = calloc(s->cap * W, 8); s->cnt = 0;
        if (!s->d) { fprintf(stderr, "out of memory\n"); exit(2); }
        for (u64 i = 0; i < oc; i++) {
            u64 *e = od + i * W;
            if (!entry_empty(e, W)) shard_insert_raw(s, e, W, key_hash(e, W));
        }
        free(od);
    }
    pthread_mutex_unlock(&s->mu);
    return 1;
}
static u64 table_count(table_t *t) {
    u64 c = 0; for (int i = 0; i < NSH; i++) c += t->sh[i].cnt; return c;
}

/* ---------------- graph encode/decode ---------------- */
/* info byte: p (5 bits) | m (3 bits) << 5 */
static void encode(const u64 *adj, int n, int p, int m, u64 *k, int W) {
    memset(k, 0, 8 * W);
    int b = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++, b++)
            if ((adj[i] >> j) & 1) k[b >> 6] |= 1ULL << (b & 63);
    int info;
    if (MAXNEG <= 7) { if (p > 31 || m > 7) { fprintf(stderr, "info overflow p=%d m=%d\n", p, m); exit(3); } info = p | (m << 5); }
    else { if (p > 15 || m > 15) { fprintf(stderr, "info overflow p=%d m=%d\n", p, m); exit(3); } info = p | (m << 4); }
    k[W-1] |= ((u64)info) << 56;
}
static void decode(const u64 *k, int n, u64 *adj, int *p, int *m) {
    memset(adj, 0, 8 * n);
    int b = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++, b++)
            if ((k[b >> 6] >> (b & 63)) & 1) { adj[i] |= 1ULL << j; adj[j] |= 1ULL << i; }
    int W = words_for(n);
    int info = (int)(k[W-1] >> 56);
    if (MAXNEG <= 7) { *p = info & 31; *m = info >> 5; } else { *p = info & 15; *m = info >> 4; }
}
static void graph6(const u64 *adj, int n, char *out) {
    int pos = 0; out[pos++] = (char)(63 + n);
    int b = 0, cur = 0, cb = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++) {
            cur = (cur << 1) | (int)((adj[i] >> j) & 1); cb++; b++;
            if (cb == 6) { out[pos++] = (char)(63 + cur); cur = 0; cb = 0; }
        }
    if (cb) { cur <<= (6 - cb); out[pos++] = (char)(63 + cur); }
    out[pos] = 0;
}

/* ---------------- exact linear algebra ---------------- */
static i128 gcd128(i128 a, i128 b) {
    if (a < 0) a = -a; if (b < 0) b = -b;
    while (b) { i128 t = a % b; a = b; b = t; }
    return a;
}
static const i128 LIM = ((i128)1) << 100;
static void chk(i128 x) { if (x > LIM || x < -LIM) { fprintf(stderr, "int128 overflow risk\n"); exit(4); } }

typedef struct {
    int n, r;
    int I[MAXV], J[MAXV];
    long long d;               /* > 0 */
    long long C[MAXV][MAXV];   /* adj(A_II) * sign, A_II^{-1} = C/d */
    long long B[MAXV][MAXV];   /* B = A_JI C  (rows j in J, cols k in I) */
} basis_t;

/* find maximal set of independent rows (in order), return r */
static int indep_rows(const u64 *adj, int n, int *I) {
    i128 R[MAXV][MAXV]; int pc[MAXV]; int r = 0;
    for (int v = 0; v < n; v++) {
        i128 row[MAXV];
        for (int j = 0; j < n; j++) row[j] = (adj[v] >> j) & 1;
        for (int k = 0; k < r; k++) {
            i128 f = row[pc[k]];
            if (f == 0) continue;
            i128 P = R[k][pc[k]];
            i128 g = 0;
            for (int j = 0; j < n; j++) { row[j] = row[j] * P - f * R[k][j]; chk(row[j]); g = gcd128(g, row[j]); }
            if (g > 1) for (int j = 0; j < n; j++) row[j] /= g;
        }
        int c = -1;
        for (int j = 0; j < n; j++) if (row[j] != 0) { c = j; break; }
        if (c < 0) continue;
        /* make pivot column zero in previous rows is not needed for independence test */
        for (int j = 0; j < n; j++) R[r][j] = row[j];
        /* keep pivots distinct: eliminate new pivot column from earlier rows not needed,
           but later rows reduce against all rows in order, which is sufficient only if
           pivot columns are distinct; ensure by full reduction already done above. */
        pc[r] = c; I[r] = v; r++;
    }
    return r;
}

/* compute basis structures; returns 0 on success */
static int make_basis(const u64 *adj, int n, basis_t *bs) {
    bs->n = n;
    int r = indep_rows(adj, n, bs->I);
    bs->r = r;
    int inI[MAXV] = {0};
    for (int k = 0; k < r; k++) inI[bs->I[k]] = 1;
    int nj = 0; for (int v = 0; v < n; v++) if (!inI[v]) bs->J[nj++] = v;
    if (r == 0) { bs->d = 1; return 0; }
    /* Bareiss Gauss-Jordan on [A_II | Id] */
    static __thread i128 M[MAXV][2 * MAXV];
    for (int a = 0; a < r; a++) {
        for (int b = 0; b < r; b++) M[a][b] = (adj[bs->I[a]] >> bs->I[b]) & 1;
        for (int b = 0; b < r; b++) M[a][r + b] = (a == b);
    }
    i128 prev = 1; int sgn = 1;
    for (int k = 0; k < r; k++) {
        int piv = -1;
        for (int a = k; a < r; a++) if (M[a][k] != 0) { piv = a; break; }
        if (piv < 0) { fprintf(stderr, "singular A_II (should not happen)\n"); exit(5); }
        if (piv != k) { for (int b = 0; b < 2 * r; b++) { i128 t = M[k][b]; M[k][b] = M[piv][b]; M[piv][b] = t; } sgn = -sgn; }
        for (int a = 0; a < r; a++) {
            if (a == k) continue;
            for (int b = 0; b < 2 * r; b++) {
                if (b == k) continue;
                i128 num = M[k][k] * M[a][b] - M[a][k] * M[k][b];
                chk(num);
                if (num % prev != 0) { fprintf(stderr, "Bareiss non-exact division\n"); exit(6); }
                M[a][b] = num / prev;
            }
            M[a][k] = 0;
        }
        /* pivot row k: other entries keep scaling; rows a<k diag must be updated too */
        prev = M[k][k];
    }
    /* now M[a][a] = D for all a (same value), right block = D * inv */
    i128 D = M[0][0];
    for (int a = 0; a < r; a++) if (M[a][a] != D) { fprintf(stderr, "diag mismatch in Bareiss GJ\n"); exit(7); }
    int s = D > 0 ? 1 : -1;
    if (D * s > (i128)4e18) { fprintf(stderr, "det too large\n"); exit(8); }
    bs->d = (long long)(D * s);
    for (int a = 0; a < r; a++) for (int b = 0; b < r; b++) {
        i128 v = M[a][r + b] * s; chk(v);
        if (v > (i128)4e18 || v < -(i128)4e18) { fprintf(stderr, "C too large\n"); exit(8); }
        bs->C[a][b] = (long long)v;
    }
    /* verify A_II C = d I */
    for (int a = 0; a < r; a++) for (int b = 0; b < r; b++) {
        i128 acc = 0;
        for (int c = 0; c < r; c++) if ((adj[bs->I[a]] >> bs->I[c]) & 1) acc += bs->C[c][b];
        if (acc != (a == b ? (i128)bs->d : 0)) { fprintf(stderr, "inverse check failed\n"); exit(9); }
    }
    /* B = A_JI C */
    for (int j = 0; j < nj; j++) for (int b = 0; b < r; b++) {
        i128 acc = 0;
        for (int c = 0; c < r; c++) if ((adj[bs->J[j]] >> bs->I[c]) & 1) acc += bs->C[c][b];
        if (acc > (i128)1e17 || acc < -(i128)1e17) { fprintf(stderr, "B too large\n"); exit(8); }
        bs->B[j][b] = (long long)acc;
    }
    return 0;
}

/* sign of s^T A^+ s for s in col(A) given s_I bits (indices into I order) */
static int qsign(const basis_t *bs, const int *sI) {
    i128 q = 0;
    for (int a = 0; a < bs->r; a++) if (sI[a])
        for (int b = 0; b < bs->r; b++) if (sI[b]) q += bs->C[a][b];
    return q > 0 ? 1 : (q < 0 ? -1 : 0);
}

/* ---------------- per-thread worker ---------------- */
typedef struct {
    u64 produced, kept_filter, inserted, parents;
    u64 rankfail;
} wstats_t;

typedef struct {
    table_t *par, *chi;
    atomic_int next_shard;
    int n;  /* parent order */
} job_t;

typedef struct {
    job_t *job;
    wstats_t st;
    /* scratch */
    basis_t bs;
} worker_t;

static inline u64 vinv(const u64 *adj, int n, int v, const int *deg) {
    u64 sd = 0, sq = 0; u64 nb = adj[v];
    while (nb) { int u = __builtin_ctzll(nb); nb &= nb - 1; sd += deg[u]; sq += (u64)deg[u] * deg[u]; }
    return ((u64)deg[v] << 48) | (sd << 28) | (sq & 0xfffffff);
}
static int deletable(const u64 *adj, int n, int w) {
    u64 mask = ~(1ULL << w);
    u64 nb[MAXV]; int c = 0;
    for (int u = 0; u < n; u++) if (u != w) nb[c++] = adj[u] & mask;
    for (int a = 0; a < c; a++) for (int b = a + 1; b < c; b++) if (nb[a] == nb[b]) return 0;
    return 1;
}

static void handle_child(worker_t *wk, const u64 *padj, int n, u64 S, int p, int m) {
    /* PD check: no old vertex v not in S with N(v) == S */
    for (int v = 0; v < n; v++) if (!((S >> v) & 1) && padj[v] == S) return;
    wk->st.produced++;
    int N = n + 1;
    u64 adj[MAXV];
    for (int v = 0; v < n; v++) adj[v] = padj[v] | (((S >> v) & 1) ? (1ULL << n) : 0);
    adj[n] = S;
    int deg[MAXV];
    for (int v = 0; v < N; v++) deg[v] = __builtin_popcountll(adj[v]);
    u64 ix = vinv(adj, N, n, deg);
    for (int w = 0; w < n; w++) {
        if (vinv(adj, N, w, deg) > ix && deletable(adj, N, w)) return;
    }
    wk->st.kept_filter++;
    /* canonical label */
    graph g[MAXV], cg[MAXV];
    int lab[MAXV], ptn[MAXV], orbits[MAXV];
    DEFAULTOPTIONS_GRAPH(options);
    statsblk stats;
    options.getcanon = TRUE;
    for (int v = 0; v < N; v++) {
        setword row = 0; u64 nb = adj[v];
        while (nb) { int u = __builtin_ctzll(nb); nb &= nb - 1; row |= bit[u]; }
        g[v] = row;
    }
    densenauty(g, lab, ptn, orbits, &options, &stats, 1, N, cg);
    u64 cadj[MAXV];
    for (int v = 0; v < N; v++) {
        u64 row = 0;
        for (int u = 0; u < N; u++) if (cg[v] & bit[u]) row |= 1ULL << u;
        cadj[v] = row;
    }
    u64 key[16];
    encode(cadj, N, p, m, key, wk->job->chi->W);
    if (table_insert(wk->job->chi, key)) wk->st.inserted++;
}

/* DFS over s_I bits with interval pruning on t = B s_I (must be 0 or d) */
static void dfs(worker_t *wk, const u64 *padj, int n, int p, int z, int m,
                int k, long long *t, int *sI,
                long long (*posrem)[MAXV], long long (*negrem)[MAXV]) {
    basis_t *bs = &wk->bs;
    int r = bs->r, nj = n - r; long long d = bs->d;
    for (int j = 0; j < nj; j++) {
        long long lo = t[j] + negrem[k][j], hi = t[j] + posrem[k][j];
        if (!((lo <= 0 && 0 <= hi) || (lo <= d && d <= hi))) return;
    }
    if (k == r) {
        u64 S = 0;
        for (int a = 0; a < r; a++) if (sI[a]) S |= 1ULL << bs->I[a];
        for (int j = 0; j < nj; j++) {
            if (t[j] == d) S |= 1ULL << bs->J[j];
            else if (t[j] != 0) return;
        }
        int q = qsign(bs, sI);
        int np = p, nm = m;
        if (q > 0) nm = m + 1; else if (q < 0) np = p + 1;
        if (nm > MAXNEG) return;
        handle_child(wk, padj, n, S, np, nm);
        return;
    }
    sI[k] = 0;
    dfs(wk, padj, n, p, z, m, k + 1, t, sI, posrem, negrem);
    sI[k] = 1;
    for (int j = 0; j < nj; j++) t[j] += bs->B[j][k];
    dfs(wk, padj, n, p, z, m, k + 1, t, sI, posrem, negrem);
    for (int j = 0; j < nj; j++) t[j] -= bs->B[j][k];
    sI[k] = 0;
}

static void process_parent(worker_t *wk, const u64 *adj, int n, int p, int m) {
    wk->st.parents++;
    basis_t *bs = &wk->bs;
    make_basis(adj, n, bs);
    int r = bs->r, nj = n - r;
    if (r != p + m) { wk->st.rankfail++; return; }
    int z = n - r;
    if (m < MAXNEG) {
        /* all subsets */
        if (n > 26) { fprintf(stderr, "too many subsets n=%d m=%d\n", n, m); exit(10); }
        for (u64 S = 0; S < (1ULL << n); S++) {
            int sI[MAXV];
            for (int a = 0; a < r; a++) sI[a] = (S >> bs->I[a]) & 1;
            int incol = 1;
            for (int j = 0; j < nj && incol; j++) {
                i128 acc = 0;
                for (int a = 0; a < r; a++) if (sI[a]) acc += bs->B[j][a];
                i128 want = ((S >> bs->J[j]) & 1) ? bs->d : 0;
                if (acc != want) incol = 0;
            }
            int np = p, nm = m;
            if (!incol) { np = p + 1; nm = m + 1; }
            else { int q = qsign(bs, sI); if (q > 0) nm = m + 1; else if (q < 0) np = p + 1; }
            if (nm > MAXNEG) continue;
            handle_child(wk, adj, n, S, np, nm);
        }
        (void)z;
        return;
    }
    /* m == MAXNEG: s must lie in col(A) with Q <= 0 */
    static __thread long long posrem[MAXV + 1][MAXV], negrem[MAXV + 1][MAXV];
    for (int j = 0; j < nj; j++) { posrem[r][j] = 0; negrem[r][j] = 0; }
    for (int k = r - 1; k >= 0; k--)
        for (int j = 0; j < nj; j++) {
            long long b = bs->B[j][k];
            posrem[k][j] = posrem[k + 1][j] + (b > 0 ? b : 0);
            negrem[k][j] = negrem[k + 1][j] + (b < 0 ? b : 0);
        }
    long long t[MAXV] = {0}; int sI[MAXV] = {0};
    dfs(wk, adj, n, p, z, m, 0, t, sI, posrem, negrem);
}

static void *worker_main(void *arg) {
    worker_t *wk = arg;
    job_t *job = wk->job;
    int n = job->n, W = job->par->W;
    for (;;) {
        int s = atomic_fetch_add(&job->next_shard, 1);
        if (s >= NSH) break;
        shard_t *sh = &job->par->sh[s];
        for (u64 i = 0; i < sh->cap; i++) {
            u64 *e = sh->d + i * W;
            if (entry_empty(e, W)) continue;
            u64 adj[MAXV]; int p, m;
            decode(e, n, adj, &p, &m);
            process_parent(wk, adj, n, p, m);
        }
    }
    return NULL;
}

/* ---------------- level statistics ---------------- */
static int connected(const u64 *adj, int n) {
    u64 seen = 1, frontier = 1, all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    while (frontier) {
        u64 nf = 0, f = frontier;
        while (f) { int v = __builtin_ctzll(f); f &= f - 1; nf |= adj[v]; }
        frontier = nf & ~seen; seen |= nf;
    }
    return seen == all;
}

static double now(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec + ts.tv_nsec * 1e-9; }

int main(int argc, char **argv) {
    if (argc > 1) MAXNEG = atoi(argv[1]);
    if (argc > 2) MAXLEVEL = atoi(argv[2]);
    if (argc > 3) NTHREADS = atoi(argv[3]);
    const char *extfile = argc > 4 ? argv[4] : NULL;
    int extmin = argc > 5 ? atoi(argv[5]) : 11;
    FILE *ef = extfile ? fopen(extfile, "w") : NULL;
    nauty_check(WORDSIZE, 1, MAXV, NAUTYVERSIONID);
    printf("# MAXNEG=%d MAXLEVEL=%d threads=%d\n", MAXNEG, MAXLEVEL, NTHREADS);
    printf("# n PDtotal reduced_by_m[0..%d] maxp_reduced_by_m conn_reduced_by_m | produced kept inserted secs\n", MAXNEG);
    fflush(stdout);

    /* level 1: K1 */
    table_t *cur = table_new(1);
    /* K1 has an all-zero key, so level 1 is handled explicitly below */
    int n = 1;
    const char *dumpdir = getenv("DUMPDIR");
    const char *resume = getenv("RESUME");
    if (resume) {
        FILE *rf = fopen(resume, "rb");
        if (!rf) { fprintf(stderr, "cannot open resume file\n"); return 1; }
        int hn, hW; u64 hc;
        if (fread(&hn, 4, 1, rf) != 1 || fread(&hW, 4, 1, rf) != 1 || fread(&hc, 8, 1, rf) != 1) return 1;
        table_free(cur); cur = table_new(hn);
        if (cur->W != hW) { fprintf(stderr, "W mismatch\n"); return 1; }
        u64 k[16];
        for (u64 i = 0; i < hc; i++) {
            if (fread(k, 8, hW, rf) != (size_t)hW) { fprintf(stderr, "short resume file\n"); return 1; }
            table_insert(cur, k);
        }
        fclose(rf);
        n = hn;
        printf("# resumed level %d with %llu graphs\n", n, (unsigned long long)hc);
        fflush(stdout);
    }
    u64 grand[16] = {0}; int gmaxp[16]; for (int i = 0; i < 16; i++) gmaxp[i] = -1;
    u64 gconn[16] = {0}; int MM = MAXNEG < 15 ? MAXNEG : 15;
    double t0 = now();
    while (n < MAXLEVEL) {
        double tl = now();
        table_t *nxt = table_new(n + 1);
        wstats_t tot = {0};
        if (n == 1) {
            worker_t wk; memset(&wk, 0, sizeof wk);
            job_t job; job.par = cur; job.chi = nxt; job.n = 1; atomic_init(&job.next_shard, 0);
            wk.job = &job;
            u64 adj[1] = {0};
            process_parent(&wk, adj, 1, 0, 0);
            tot = wk.st;
        } else {
            job_t job; job.par = cur; job.chi = nxt; job.n = n; atomic_init(&job.next_shard, 0);
            pthread_t th[64]; worker_t *wks = calloc(NTHREADS, sizeof(worker_t));
            for (int i = 0; i < NTHREADS; i++) { wks[i].job = &job; pthread_create(&th[i], NULL, worker_main, &wks[i]); }
            for (int i = 0; i < NTHREADS; i++) {
                pthread_join(th[i], NULL);
                tot.produced += wks[i].st.produced; tot.kept_filter += wks[i].st.kept_filter;
                tot.inserted += wks[i].st.inserted; tot.parents += wks[i].st.parents;
                tot.rankfail += wks[i].st.rankfail;
            }
            free(wks);
        }
        if (tot.rankfail) { fprintf(stderr, "RANK/INERTIA INCONSISTENCY at level %d: %llu\n", n, (unsigned long long)tot.rankfail); }
        table_free(cur); cur = nxt; n++;
        /* stats on level n */
        u64 red[16] = {0}, conn[16] = {0}; int maxp[16]; for (int i = 0; i < 16; i++) maxp[i] = -1;
        int W = cur->W; u64 total = 0;
        for (int s = 0; s < NSH; s++) {
            shard_t *sh = &cur->sh[s];
            for (u64 i = 0; i < sh->cap; i++) {
                u64 *e = sh->d + i * W;
                if (entry_empty(e, W)) continue;
                total++;
                u64 adj[MAXV]; int p, m; decode(e, n, adj, &p, &m);
                int iso = 0; for (int v = 0; v < n; v++) if (!adj[v]) { iso = 1; break; }
                if (iso) continue;
                red[m]++; if (p > maxp[m]) maxp[m] = p;
                int c = connected(adj, n); if (c) conn[m]++;
                if (ef && m == MAXNEG && p >= extmin) {
                    char g6[128]; graph6(adj, n, g6);
                    fprintf(ef, "%s n=%d p=%d m=%d conn=%d\n", g6, n, p, m, c);
                }
            }
        }
        if (ef) fflush(ef);
        if (dumpdir) {
            char fn[1024], tmp[1024], old[1024];
            snprintf(fn, sizeof fn, "%s/level_%d.bin", dumpdir, n);
            snprintf(tmp, sizeof tmp, "%s.tmp", fn);
            snprintf(old, sizeof old, "%s/level_%d.bin", dumpdir, n - 1);
            FILE *df = fopen(tmp, "wb");
            if (df) {
                int hW = cur->W; u64 hc = total;
                fwrite(&n, 4, 1, df); fwrite(&hW, 4, 1, df); fwrite(&hc, 8, 1, df);
                for (int s2 = 0; s2 < NSH; s2++) {
                    shard_t *sh = &cur->sh[s2];
                    for (u64 i = 0; i < sh->cap; i++) {
                        u64 *e = sh->d + i * hW;
                        if (!entry_empty(e, hW)) fwrite(e, 8, hW, df);
                    }
                }
                if (fclose(df) == 0) { rename(tmp, fn); remove(old); }
            }
        }
        printf("%d %llu", n, (unsigned long long)total);
        for (int i = 0; i <= MM; i++) printf(" r%d=%llu", i, (unsigned long long)red[i]);
        for (int i = 0; i <= MM; i++) printf(" P%d=%d", i, maxp[i]);
        for (int i = 0; i <= MM; i++) printf(" c%d=%llu", i, (unsigned long long)conn[i]);
        printf(" | %llu %llu %llu %.1f conflicts=%ld\n", (unsigned long long)tot.produced,
               (unsigned long long)tot.kept_filter, (unsigned long long)tot.inserted, now() - tl,
               (long)atomic_load(&g_inertia_conflicts));
        fflush(stdout);
        for (int i = 0; i <= MM; i++) { grand[i] += red[i]; if (maxp[i] > gmaxp[i]) gmaxp[i] = maxp[i]; gconn[i] += conn[i]; }
        if (total == 0) break;
    }
    printf("# TOTAL reduced by m:");
    for (int i = 0; i <= MM; i++) printf(" %llu", (unsigned long long)grand[i]);
    printf("\n# MAX p by m:");
    for (int i = 0; i <= MM; i++) printf(" %d", gmaxp[i]);
    printf("\n# connected reduced by m:");
    for (int i = 0; i <= MM; i++) printf(" %llu", (unsigned long long)gconn[i]);
    printf("\n# inertia conflicts: %ld  total secs %.1f\n", (long)atomic_load(&g_inertia_conflicts), now() - t0);
    if (ef) fclose(ef);
    return 0;
}
