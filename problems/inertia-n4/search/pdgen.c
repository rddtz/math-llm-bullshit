/*
 * pdgen.c -- exhaustive level-by-level generation of all point-determining
 * (PD) graphs with n-(G) <= K, up to isomorphism.
 *
 * PD: no two vertices with the same open neighbourhood (at most one
 * isolated vertex). Reduced = PD with no isolated vertex.
 *
 * Completeness: Sumner (1973): every PD graph on >= 2 vertices has a vertex
 * whose deletion leaves a PD graph. n- does not increase under vertex
 * deletion (Cauchy interlacing). Hence every PD graph with n- <= K on n+1
 * vertices is obtained from some PD graph with n- <= K on n vertices by
 * adding one vertex. We extend every graph of level n by every admissible
 * neighbourhood S and keep canonical forms (nauty) in a hash set.
 *
 * Exact inertia: let A be the parent adjacency matrix, b the 0/1 indicator
 * of S, M = [[A,b],[b^T,0]].
 *   - if b is not in col(A): In(M) = In(A) + (1,1,0)
 *   - if b = A x: M is congruent to A (+) (-b^T x), so the new eigenvalue
 *     sign is the sign of -b^T x.
 * b^T x is computed exactly: B = a row basis of A (exact elimination),
 * A[B,B] is nonsingular (A symmetric), R = d * A[B,B]^{-1} with integer
 * R and d (fraction-free Gauss-Jordan, verified A[B,B] R = d I).
 * b in col(A) iff d*b_i == (A[i,B] R b_B) for all i not in B, and then
 * b^T x = b_B^T R b_B / d.
 *
 * For a parent with n- = K only b in col(A) with b^T x >= 0 is allowed,
 * and b is determined by b_B, so we enumerate 2^r vectors b_B (r = rank).
 * For a parent with n- < K every S is allowed (n- grows by at most 1),
 * so we enumerate all 2^n subsets.
 *
 * Usage: pdgen K NMAX OUTDIR [dumpall]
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

/* ---------- graph store / hash set per level ---------- */
typedef struct {
    int n;
    size_t cnt, cap;      /* number of graphs, capacity (graphs) */
    setword *rows;        /* cnt * n */
    uint8_t *inp, *inn;   /* inertia n+, n- */
    size_t hcap;          /* hash table size (power of 2) */
    int64_t *ht;          /* -1 empty, else index */
} level_t;

static uint64_t hash_rows(const setword *g, int n) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < n; i++) {
        h ^= (uint64_t)g[i];
        h *= 1099511628211ULL;
        h ^= h >> 29;
    }
    return h;
}

static void level_init(level_t *L, int n) {
    L->n = n; L->cnt = 0; L->cap = 1024;
    L->rows = malloc(L->cap * n * sizeof(setword));
    L->inp = malloc(L->cap); L->inn = malloc(L->cap);
    L->hcap = 4096;
    L->ht = malloc(L->hcap * sizeof(int64_t));
    memset(L->ht, 0xff, L->hcap * sizeof(int64_t));
}

static void level_free(level_t *L) {
    free(L->rows); free(L->inp); free(L->inn); free(L->ht);
}

static void level_rehash(level_t *L) {
    size_t nh = L->hcap * 2;
    int64_t *ht = malloc(nh * sizeof(int64_t));
    memset(ht, 0xff, nh * sizeof(int64_t));
    for (size_t k = 0; k < L->cnt; k++) {
        uint64_t h = hash_rows(L->rows + k * L->n, L->n) & (nh - 1);
        while (ht[h] >= 0) h = (h + 1) & (nh - 1);
        ht[h] = (int64_t)k;
    }
    free(L->ht); L->ht = ht; L->hcap = nh;
}

/* returns 1 if new, 0 if present; aborts on inertia mismatch */
static int level_insert(level_t *L, const setword *g, int np, int nn) {
    int n = L->n;
    if (2 * (L->cnt + 1) > L->hcap) level_rehash(L);
    uint64_t h = hash_rows(g, n) & (L->hcap - 1);
    while (L->ht[h] >= 0) {
        size_t k = (size_t)L->ht[h];
        if (memcmp(L->rows + k * n, g, n * sizeof(setword)) == 0) {
            if (L->inp[k] != np || L->inn[k] != nn) {
                fprintf(stderr, "FATAL: inertia mismatch\n"); exit(2);
            }
            return 0;
        }
        h = (h + 1) & (L->hcap - 1);
    }
    if (L->cnt == L->cap) {
        L->cap *= 2;
        L->rows = realloc(L->rows, L->cap * n * sizeof(setword));
        L->inp = realloc(L->inp, L->cap); L->inn = realloc(L->inn, L->cap);
        if (!L->rows || !L->inp || !L->inn) { fprintf(stderr, "OOM\n"); exit(3); }
    }
    memcpy(L->rows + L->cnt * n, g, n * sizeof(setword));
    L->inp[L->cnt] = (uint8_t)np; L->inn[L->cnt] = (uint8_t)nn;
    L->ht[h] = (int64_t)L->cnt;
    L->cnt++;
    return 1;
}

/* ---------- canonical form ---------- */
static void canon(const setword *g, int n, setword *cg) {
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

static void add_child(const setword *g, int n, setword S, int np, int nn, level_t *next) {
    setword h[MAXN], cg[MAXN];
    for (int i = 0; i < n; i++) {
        h[i] = g[i];
        if (ISELEMENT(&S, i)) ADDELEMENT(&h[i], n);
    }
    h[n] = S;
    canon(h, n + 1, cg);
    level_insert(next, cg, np, nn);
}

static int pd_ok(const setword *g, int n, setword S) {
    for (int u = 0; u < n; u++) {
        if (ISELEMENT(&S, u)) continue;
        if (g[u] == S) return 0;
    }
    return 1;
}

/* extend graph g (inertia np,nn) into next level */
static void extend(const setword *g, int n, int np, int nn, level_t *next, prep_t *P) {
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

static void write_g6(FILE *f, const setword *g, int n) {
    char s[4096];
    graph gg[MAXN];
    memcpy(gg, g, n * sizeof(setword));
    char *p = ntog6(gg, 1, n);
    strncpy(s, p, sizeof(s) - 1); s[sizeof(s) - 1] = 0;
    { size_t L = strlen(s); while (L && (s[L-1] == 10 || s[L-1] == 13)) s[--L] = 0; }
    fputs(s, f);
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: pdgen K NMAX OUTDIR [dumpall]\n"); return 1; }
    K = atoi(argv[1]); NMAXG = atoi(argv[2]);
    if (K < 0 || K > 15) { fprintf(stderr, "K must be in 0..15\n"); return 1; }
    const char *out = argv[3];
    int dumpall = (argc > 4) ? atoi(argv[4]) : 0;
    nauty_check(WORDSIZE, 1, MAXN, NAUTYVERSIONID);
    char path[1024];
    snprintf(path, sizeof(path), "%s/stats.txt", out);
    FILE *fs = fopen(path, "wx");
    if (!fs) { fprintf(stderr, "cannot create %s (exists?)\n", path); return 1; }
    snprintf(path, sizeof(path), "%s/reduced_nminusK.g6", out);
    FILE *fr = fopen(path, "wx");
    if (!fr) { fprintf(stderr, "cannot create %s\n", path); return 1; }
    FILE *fa = NULL;
    if (dumpall) {
        snprintf(path, sizeof(path), "%s/all_pd.txt", out);
        fa = fopen(path, "wx");
    }
    fprintf(fs, "# pdgen K=%d NMAX=%d\n", K, NMAXG);
    fprintf(fs, "# n  PD  reduced  [reduced count by n-: n-=0..K]  maxnplus_by_n-(reduced)  tested  secs\n");

    level_t cur, next;
    level_init(&cur, 1);
    setword g1[1] = {0};
    level_insert(&cur, g1, 0, 0);
    static prep_t P;
    int maxnp_global[16];
    for (int i = 0; i < 16; i++) maxnp_global[i] = -1;
    for (int n = 1; ; n++) {
        clock_t t0 = clock();
        /* stats for level n */
        long long red = 0, redby[16] = {0};
        int maxnp[16];
        for (int i = 0; i < 16; i++) maxnp[i] = -1;
        for (size_t k = 0; k < cur.cnt; k++) {
            const setword *g = cur.rows + k * n;
            int iso = 0;
            for (int i = 0; i < n; i++) if (g[i] == 0) iso = 1;
            if (fa) {
                write_g6(fa, g, n);
                fprintf(fa, " %d %d %d %d\n", n, cur.inp[k], cur.inn[k], !iso);
            }
            if (iso) continue;
            red++;
            int nn = cur.inn[k];
            redby[nn]++;
            if (cur.inp[k] > maxnp[nn]) maxnp[nn] = cur.inp[k];
            if (cur.inp[k] > maxnp_global[nn]) maxnp_global[nn] = cur.inp[k];
            if (nn == K) {
                write_g6(fr, g, n);
                fprintf(fr, " %d %d\n", cur.inp[k], nn);
            }
        }
        if (cur.cnt == 0) { fprintf(fs, "%d 0 0 (empty level: done)\n", n); break; }
        if (n >= NMAXG) {
            fprintf(fs, "%d %zu %lld [", n, cur.cnt, red);
            for (int i = 0; i <= K; i++) fprintf(fs, "%s%lld", i ? " " : "", redby[i]);
            fprintf(fs, "] (NMAX reached, not extended)\n");
            break;
        }
        level_init(&next, n + 1);
        n_children_tested = 0;
        for (size_t k = 0; k < cur.cnt; k++) {
            extend(cur.rows + k * n, n, cur.inp[k], cur.inn[k], &next, &P);
        }
        double secs = (double)(clock() - t0) / CLOCKS_PER_SEC;
        fprintf(fs, "%d %zu %lld [", n, cur.cnt, red);
        for (int i = 0; i <= K; i++) fprintf(fs, "%s%lld", i ? " " : "", redby[i]);
        fprintf(fs, "] [");
        for (int i = 0; i <= K; i++) fprintf(fs, "%s%d", i ? " " : "", maxnp[i]);
        fprintf(fs, "] %lld %.1f\n", n_children_tested, secs);
        fflush(fs); fflush(fr); if (fa) fflush(fa);
        fprintf(stderr, "level %d: %zu PD graphs -> %zu at level %d (%.1fs)\n",
                n, cur.cnt, next.cnt, n + 1, secs);
        level_free(&cur);
        cur = next;
    }
    fprintf(fs, "# global max n+ over reduced graphs by n-: ");
    for (int i = 0; i <= K; i++) fprintf(fs, "%s%d:%d", i ? " " : "", i, maxnp_global[i]);
    fprintf(fs, "\n");
    fclose(fs); fclose(fr); if (fa) fclose(fa);
    return 0;
}
