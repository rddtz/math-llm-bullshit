/*
 * pdcan.c -- depth-first canonical augmentation (McKay) of all
 * point-determining (PD) graphs with n-(G) <= K, up to isomorphism.
 * Memory use is O(depth); output counts only (plus selected graphs).
 *
 * Completeness and exactness of the inertia update: see pdgen.c (same
 * extension routine). Isomorph rejection:
 *   For a child G' (new vertex v = n), the eligible vertices are those w
 *   with G' - w PD (then n-(G' - w) <= K by interlacing). Let w* be the
 *   eligible vertex that comes first in the nauty canonical order of G'.
 *   G' is accepted iff v is in the Aut(G')-orbit of w*. Children of one
 *   parent that pass are deduplicated by canonical form in a per-parent
 *   hash set. Then every PD graph with n- <= K is output exactly once:
 *   its canonical deletion G' - w* is PD with n- <= K, hence (induction)
 *   output exactly once, and adding back w* (neighbourhood S = N(w*)) is
 *   among the enumerated extensions.
 *
 * Splitting for parallel runs: graphs at level SPLIT are numbered in DFS
 * order; only those with number % MOD == RES are expanded/counted. Graphs
 * at levels < SPLIT are counted only when RES == 0.
 *
 * Usage: pdcan K NMAX OUTPREFIX SPLIT MOD RES THR
 *   writes OUTPREFIX.stats and OUTPREFIX.g6 (reduced graphs with n- = K
 *   and n+ >= THR). Refuses to overwrite.
 * ASCII only.
 */
#define WORDSIZE 64
#define MAXN WORDSIZE
#include "gtools.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

typedef __int128 i128;
#define NM 64

static uint64_t hash_rows(const setword *g, int n) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < n; i++) {
        h ^= (uint64_t)g[i];
        h *= 1099511628211ULL;
        h ^= h >> 29;
    }
    return h;
}

/* per-depth local hash set with cheap reset */
typedef struct {
    int n;
    size_t cnt, cap, hcap;
    setword *keys;
    int64_t *ht;
    size_t *used;
} lset_t;

static void lset_init(lset_t *L, int n) {
    L->n = n; L->cnt = 0; L->cap = 256; L->hcap = 1024;
    L->keys = malloc(L->cap * n * sizeof(setword));
    L->used = malloc(L->cap * sizeof(size_t));
    L->ht = malloc(L->hcap * sizeof(int64_t));
    memset(L->ht, 0xff, L->hcap * sizeof(int64_t));
}

static void lset_reset(lset_t *L) {
    for (size_t k = 0; k < L->cnt; k++) L->ht[L->used[k]] = -1;
    L->cnt = 0;
}

static void lset_grow(lset_t *L) {
    size_t nh = L->hcap * 2;
    free(L->ht);
    L->ht = malloc(nh * sizeof(int64_t));
    memset(L->ht, 0xff, nh * sizeof(int64_t));
    L->hcap = nh;
    for (size_t k = 0; k < L->cnt; k++) {
        uint64_t h = hash_rows(L->keys + k * L->n, L->n) & (nh - 1);
        while (L->ht[h] >= 0) h = (h + 1) & (nh - 1);
        L->ht[h] = (int64_t)k; L->used[k] = h;
    }
}

static int lset_insert(lset_t *L, const setword *g) {
    int n = L->n;
    if (2 * (L->cnt + 1) > L->hcap) lset_grow(L);
    uint64_t h = hash_rows(g, n) & (L->hcap - 1);
    while (L->ht[h] >= 0) {
        if (memcmp(L->keys + (size_t)L->ht[h] * n, g, n * sizeof(setword)) == 0) return 0;
        h = (h + 1) & (L->hcap - 1);
    }
    if (L->cnt == L->cap) {
        L->cap *= 2;
        L->keys = realloc(L->keys, L->cap * n * sizeof(setword));
        L->used = realloc(L->used, L->cap * sizeof(size_t));
    }
    memcpy(L->keys + L->cnt * n, g, n * sizeof(setword));
    L->ht[h] = (int64_t)L->cnt; L->used[L->cnt] = h; L->cnt++;
    return 1;
}

/* ---------- canonical form ---------- */
__attribute__((unused)) static void canon(const setword *g, int n, setword *cg) {
    int lab[MAXN], ptn[MAXN], orbits[MAXN];
    DEFAULTOPTIONS_GRAPH(options);
    statsblk stats;
    options.getcanon = TRUE;
    graph gg[MAXN];
    memcpy(gg, g, n * sizeof(setword));
    densenauty(gg, lab, ptn, orbits, &options, &stats, 1, n, cg);
}

/* ---------- exact linear algebra ---------- */
static i128 gcd128(i128 a, i128 b) {
    if (a < 0) a = -a; if (b < 0) b = -b;
    while (b) { i128 t = a % b; a = b; b = t; }
    return a;
}

/* greedy row basis; returns rank, fills B[] (sorted ascending) */
static int row_basis(int n, int A[NM][NM], int *B) {
    static i128 basis[NM][NM];
    int pc[NM];
    int r = 0;
    for (int i = 0; i < n; i++) {
        i128 v[NM];
        for (int j = 0; j < n; j++) v[j] = A[i][j];
        for (int k = 0; k < r; k++) {
            i128 f = v[pc[k]];
            if (f == 0) continue;
            i128 p = basis[k][pc[k]];
            i128 g = 0;
            for (int j = 0; j < n; j++) { v[j] = v[j] * p - f * basis[k][j]; g = gcd128(g, v[j]); }
            if (g > 1) for (int j = 0; j < n; j++) v[j] /= g;
        }
        int piv = -1;
        for (int j = 0; j < n; j++) if (v[j] != 0) { piv = j; break; }
        if (piv < 0) continue;
        memcpy(basis[r], v, sizeof(v));
        pc[r] = piv; B[r] = i; r++;
    }
    return r;
}

/* fraction-free Gauss-Jordan: returns d and R with M R = d I. r x r */
static i128 ff_inverse(int r, i128 M[NM][NM], i128 R[NM][NM]) {
    static i128 a[NM][2 * NM];
    for (int i = 0; i < r; i++) {
        for (int j = 0; j < r; j++) { a[i][j] = M[i][j]; a[i][r + j] = (i == j); }
    }
    i128 prev = 1;
    for (int k = 0; k < r; k++) {
        int p = -1;
        for (int i = k; i < r; i++) if (a[i][k] != 0) { p = i; break; }
        if (p < 0) { fprintf(stderr, "FATAL: singular A_BB\n"); exit(4); }
        if (p != k) for (int j = 0; j < 2 * r; j++) { i128 t = a[k][j]; a[k][j] = a[p][j]; a[p][j] = t; }
        for (int i = 0; i < r; i++) {
            if (i == k) continue;
            for (int j = 0; j < 2 * r; j++) {
                if (j == k) continue;
                i128 num = a[k][k] * a[i][j] - a[i][k] * a[k][j];
                if (num % prev != 0) { fprintf(stderr, "FATAL: bareiss div\n"); exit(4); }
                a[i][j] = num / prev;
            }
            a[i][k] = 0;
        }
        prev = a[k][k];
    }
    /* In fraction-free Gauss-Jordan every diagonal entry ends equal to the
       last pivot d; we still rescale defensively and verify M R = d I. */
    i128 d = a[r - 1][r - 1];
    for (int i = 0; i < r; i++) {
        if (a[i][i] != d) {
            /* rescale row i: entries scale by d / a[i][i] */
            i128 di = a[i][i];
            for (int j = 0; j < 2 * r; j++) {
                i128 num = a[i][j] * d;
                if (num % di != 0) { fprintf(stderr, "FATAL: rescale\n"); exit(4); }
                a[i][j] = num / di;
            }
        }
        for (int j = 0; j < r; j++) R[i][j] = a[i][r + j];
    }
    /* verify M R = d I */
    for (int i = 0; i < r; i++) for (int j = 0; j < r; j++) {
        i128 s = 0;
        for (int k = 0; k < r; k++) s += M[i][k] * R[k][j];
        if (s != (i == j ? d : 0)) { fprintf(stderr, "FATAL: inverse check\n"); exit(4); }
    }
    return d;
}

/* ---------- main generation ---------- */
static int K, NMAXG;
static long long n_children_tested;

typedef struct {
    int n, r;
    int B[NM], rest[NM], nrest;
    int64_t R[NM][NM];      /* r x r */
    int64_t W[NM][NM];      /* nrest x r : A[rest,B] R */
    int64_t d;
} prep_t;

static void prepare(const setword *g, int n, prep_t *P) {
    static int A[NM][NM];
    static i128 M[NM][NM], R[NM][NM];
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) A[i][j] = ISELEMENT(&g[i], j) ? 1 : 0;
    P->n = n;
    P->r = row_basis(n, A, P->B);
    int inB[NM] = {0};
    for (int k = 0; k < P->r; k++) inB[P->B[k]] = 1;
    P->nrest = 0;
    for (int i = 0; i < n; i++) if (!inB[i]) P->rest[P->nrest++] = i;
    int r = P->r;
    i128 d = 1;
    if (r > 0) {
        for (int i = 0; i < r; i++) for (int j = 0; j < r; j++) M[i][j] = A[P->B[i]][P->B[j]];
        d = ff_inverse(r, M, R);
    }
    /* entries < 2^48 and r <= 40 keep all int64 accumulations (q sums r^2
       terms) below 2^59 */
    const i128 LIM = ((i128)1) << 48;
    if (d >= LIM || -d >= LIM) { fprintf(stderr, "FATAL: d too big\n"); exit(5); }
    P->d = (int64_t)d;
    for (int i = 0; i < r; i++) for (int j = 0; j < r; j++) {
        if (R[i][j] >= LIM || -R[i][j] >= LIM) { fprintf(stderr, "FATAL: R too big\n"); exit(5); }
        P->R[i][j] = (int64_t)R[i][j];
    }
    for (int t = 0; t < P->nrest; t++) for (int j = 0; j < r; j++) {
        i128 s = 0;
        for (int k = 0; k < r; k++) s += (i128)A[P->rest[t]][P->B[k]] * R[k][j];
        if (s >= LIM || -s >= LIM) { fprintf(stderr, "FATAL: W too big\n"); exit(5); }
        P->W[t][j] = (int64_t)s;
    }
    /* bound check for accumulated sums: r * LIM must fit int64 -> r < 2048 ok */
}


/* ---------- canonical augmentation driver ---------- */
static prep_t *Ps;           /* per depth */
static lset_t Ls[NM + 1];    /* per child order */
static int SPLIT, MOD, RES, THR;
static long long splitcount;
static long long cntPD[NM + 1], cntRed[NM + 1][16], maxnp[NM + 1][16];
static long long cntRedNp[NM + 1][64]; /* reduced with n- = K, by n+ */
static FILE *fg6;

/* is G - w point-determining ? (G on n vertices) */
static int del_pd(const setword *g, int n, int w) {
    setword mask = ~bit[w];
    for (int u = 0; u < n; u++) {
        if (u == w) continue;
        setword nu = g[u] & mask;
        for (int u2 = u + 1; u2 < n; u2++) {
            if (u2 == w) continue;
            if ((g[u2] & mask) == nu) return 0;
        }
    }
    return 1;
}

static void record(const setword *g, int n, int np, int nn) {
    cntPD[n]++;
    int iso = 0;
    for (int i = 0; i < n; i++) if (g[i] == 0) { iso = 1; break; }
    if (iso) return;
    cntRed[n][nn]++;
    if (np > maxnp[n][nn]) maxnp[n][nn] = np;
    if (nn == K) {
        cntRedNp[n][np]++;
        if (np >= THR) {
            char *p = ntog6((graph *)g, 1, n);
            size_t L = strlen(p);
            while (L && (p[L - 1] == 10 || p[L - 1] == 13)) L--;
            fwrite(p, 1, L, fg6);
            fprintf(fg6, " %d %d %d\n", n, np, nn);
            fflush(fg6);
        }
    }
}

static void extend(const setword *g, int n, int np, int nn, void *next, prep_t *P);

/* visit an accepted graph: count (respecting split) and recurse */
static void visit(const setword *g, int n, int np, int nn) {
    if (n == SPLIT) {
        long long c = splitcount++;
        if (c % MOD != RES) return;
    }
    if (n >= SPLIT || RES == 0) record(g, n, np, nn);
    if (n < NMAXG) {
        lset_reset(&Ls[n + 1]);
        extend(g, n, np, nn, NULL, &Ps[n]);
    }
}

static void add_child(const setword *g, int n, setword S, int np, int nn, void *next) {
    (void)next;
    setword h[MAXN], cg[MAXN];
    int lab[MAXN], ptn[MAXN], orbits[MAXN];
    int m = n + 1;
    for (int i = 0; i < n; i++) {
        h[i] = g[i];
        if (ISELEMENT(&S, i)) ADDELEMENT(&h[i], n);
    }
    h[n] = S;
    DEFAULTOPTIONS_GRAPH(options);
    statsblk stats;
    options.getcanon = TRUE;
    graph gg[MAXN];
    memcpy(gg, h, m * sizeof(setword));
    densenauty(gg, lab, ptn, orbits, &options, &stats, 1, m, cg);
    int wstar = -1;
    for (int i = 0; i < m; i++) {
        int w = lab[i];
        if (orbits[w] == orbits[n]) { wstar = w; break; }   /* v itself eligible */
        if (del_pd(h, m, w)) { wstar = w; break; }
    }
    if (orbits[wstar] != orbits[n]) return;
    if (!lset_insert(&Ls[m], cg)) return;
    visit(h, m, np, nn);
}

static int pd_ok(const setword *g, int n, setword S) {
    for (int u = 0; u < n; u++) {
        if (ISELEMENT(&S, u)) continue;
        if (g[u] == S) return 0;
    }
    return 1;
}

/* extend graph g (inertia np,nn) into next level */
static void extend(const setword *g, int n, int np, int nn, void *next, prep_t *P) {
    prepare(g, n, P);
    int r = P->r, nr = P->nrest;
    int64_t d = P->d;
    int64_t Rb[NM], Wb[NM];
    int64_t q = 0;
    for (int i = 0; i < r; i++) Rb[i] = 0;
    for (int t = 0; t < nr; t++) Wb[t] = 0;
    if (nn == K) {
        /* enumerate b_B over 2^r with Gray code */
        uint64_t total = (r == 64) ? 0 : (1ULL << r);
        if (r > 40) { fprintf(stderr, "FATAL: rank too large\n"); exit(6); }
        uint64_t code = 0;
        for (uint64_t it = 0; it < total; it++) {
            if (it > 0) {
                int j = __builtin_ctzll(it);
                code ^= (1ULL << j);
                if (code & (1ULL << j)) {
                    q += 2 * Rb[j] + P->R[j][j];
                    for (int i = 0; i < r; i++) Rb[i] += P->R[i][j];
                    for (int t = 0; t < nr; t++) Wb[t] += P->W[t][j];
                } else {
                    for (int i = 0; i < r; i++) Rb[i] -= P->R[i][j];
                    q -= 2 * Rb[j] + P->R[j][j];
                    for (int t = 0; t < nr; t++) Wb[t] -= P->W[t][j];
                }
            }
            n_children_tested++;
            /* new eigenvalue has sign of -b^T x = -q/d; need b^T x <= 0 to keep n- */
            int sq = (q > 0) - (q < 0);
            int sd = (d > 0) - (d < 0);
            int sv = sq * sd;           /* sign of b^T x */
            if (sv > 0) continue;       /* -b^T x < 0 would raise n- */
            setword S = 0;
            int ok = 1;
            for (int t = 0; t < nr && ok; t++) {
                if (Wb[t] == 0) continue;
                if (Wb[t] == d) ADDELEMENT(&S, P->rest[t]);
                else ok = 0;
            }
            if (!ok) continue;
            for (int k = 0; k < r; k++) if (code & (1ULL << k)) ADDELEMENT(&S, P->B[k]);
            if (!pd_ok(g, n, S)) continue;
            int cnp = np + (sv < 0 ? 1 : 0);
            add_child(g, n, S, cnp, nn, next);
        }
    } else {
        /* all 2^n subsets, Gray code over vertices */
        if (n > 40) { fprintf(stderr, "FATAL: n too large for full enum\n"); exit(6); }
        int posB[NM], posR[NM];
        for (int i = 0; i < n; i++) posB[i] = posR[i] = -1;
        for (int k = 0; k < r; k++) posB[P->B[k]] = k;
        for (int t = 0; t < nr; t++) posR[P->rest[t]] = t;
        uint64_t total = 1ULL << n;
        uint64_t code = 0;
        setword S = 0;
        uint8_t brest[NM];
        memset(brest, 0, sizeof(brest));
        for (uint64_t it = 0; it < total; it++) {
            if (it > 0) {
                int v = __builtin_ctzll(it);
                code ^= (1ULL << v);
                int on = (code >> v) & 1;
                if (on) ADDELEMENT(&S, v); else DELELEMENT(&S, v);
                if (posB[v] >= 0) {
                    int j = posB[v];
                    if (on) {
                        q += 2 * Rb[j] + P->R[j][j];
                        for (int i = 0; i < r; i++) Rb[i] += P->R[i][j];
                        for (int t = 0; t < nr; t++) Wb[t] += P->W[t][j];
                    } else {
                        for (int i = 0; i < r; i++) Rb[i] -= P->R[i][j];
                        q -= 2 * Rb[j] + P->R[j][j];
                        for (int t = 0; t < nr; t++) Wb[t] -= P->W[t][j];
                    }
                } else {
                    brest[posR[v]] = (uint8_t)on;
                }
            }
            n_children_tested++;
            if (!pd_ok(g, n, S)) continue;
            int incol = 1;
            for (int t = 0; t < nr; t++) {
                if (Wb[t] != (brest[t] ? d : 0)) { incol = 0; break; }
            }
            int cnp, cnn;
            if (!incol) { cnp = np + 1; cnn = nn + 1; }
            else {
                int sq = (q > 0) - (q < 0);
                int sd = (d > 0) - (d < 0);
                int sv = sq * sd;
                cnp = np + (sv < 0); cnn = nn + (sv > 0);
            }
            if (cnn > K) continue;
            add_child(g, n, S, cnp, cnn, next);
        }
    }
}

__attribute__((unused)) static void write_g6(FILE *f, const setword *g, int n) {
    char s[4096];
    graph gg[MAXN];
    memcpy(gg, g, n * sizeof(setword));
    char *p = ntog6(gg, 1, n);
    strncpy(s, p, sizeof(s) - 1); s[sizeof(s) - 1] = 0;
    { size_t L = strlen(s); while (L && (s[L-1] == 10 || s[L-1] == 13)) s[--L] = 0; }
    fputs(s, f);
}


int main(int argc, char **argv) {
    if (argc < 8) { fprintf(stderr, "usage: pdcan K NMAX OUTPREFIX SPLIT MOD RES THR\n"); return 1; }
    K = atoi(argv[1]); NMAXG = atoi(argv[2]);
    const char *out = argv[3];
    SPLIT = atoi(argv[4]); MOD = atoi(argv[5]); RES = atoi(argv[6]); THR = atoi(argv[7]);
    if (K < 0 || K > 15 || NMAXG < 1 || NMAXG > 63 || MOD < 1 || RES < 0 || RES >= MOD) {
        fprintf(stderr, "bad args\n"); return 1;
    }
    nauty_check(WORDSIZE, 1, MAXN, NAUTYVERSIONID);
    char path[1024];
    snprintf(path, sizeof(path), "%s.g6", out);
    fg6 = fopen(path, "wx");
    if (!fg6) { fprintf(stderr, "cannot create %s (exists?)\n", path); return 1; }
    snprintf(path, sizeof(path), "%s.stats", out);
    FILE *fs = fopen(path, "wx");
    if (!fs) { fprintf(stderr, "cannot create %s (exists?)\n", path); return 1; }
    Ps = calloc(NM + 1, sizeof(prep_t));
    for (int i = 1; i <= NMAXG + 1 && i <= NM; i++) lset_init(&Ls[i], i);
    for (int i = 0; i <= NM; i++) for (int j = 0; j < 16; j++) maxnp[i][j] = -1;
    clock_t t0 = clock();
    setword g1[1] = {0};
    visit(g1, 1, 0, 0);
    double secs = (double)(clock() - t0) / CLOCKS_PER_SEC;
    fprintf(fs, "# pdcan K=%d NMAX=%d SPLIT=%d MOD=%d RES=%d THR=%d\n", K, NMAXG, SPLIT, MOD, RES, THR);
    fprintf(fs, "# split-level graphs seen: %lld ; children tested: %lld ; cpu secs: %.1f\n",
            splitcount, n_children_tested, secs);
    fprintf(fs, "# n PD reduced_by_n-[0..K] maxn+_by_n-[0..K] | reducedK_by_n+ (n+:count)\n");
    for (int n = 1; n <= NMAXG; n++) {
        if (cntPD[n] == 0) continue;
        fprintf(fs, "%d %lld [", n, cntPD[n]);
        for (int j = 0; j <= K; j++) fprintf(fs, "%s%lld", j ? " " : "", cntRed[n][j]);
        fprintf(fs, "] [");
        for (int j = 0; j <= K; j++) fprintf(fs, "%s%lld", j ? " " : "", maxnp[n][j]);
        fprintf(fs, "] |");
        for (int p = 0; p < 64; p++) if (cntRedNp[n][p]) fprintf(fs, " %d:%lld", p, cntRedNp[n][p]);
        fprintf(fs, "\n");
    }
    fprintf(fs, "# done\n");
    fclose(fs); fclose(fg6);
    return 0;
}
