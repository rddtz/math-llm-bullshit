# Expansion: finiteness, the m_G[0,d_1] = 4 list, Problem 1 assessment

Source problem: Akbari, Darougheh, de Lima, Tracina, arXiv:2605.27405v1
(4 May 2026). Conventions as in notes/solution-2026-11-27.md:
Q = D + A, m_G[a,b] = #eigenvalues of Q in [a,b] (with multiplicity),
nu(G) = #nonpositive eigenvalues of A = n - n_+(A).

Known from the previous note:
(L1) m_G[0,d_1] >= nu(G) (Weyl, since D - d_1 I is NSD);
(L2) nu(H) <= nu(G) for induced H (Cauchy interlacing).

## 1. Finiteness: m_G[0,d_1] > log_4 n for every graph

**Lemma 4.** nu(G) >= max(alpha(G), omega(G) - 1).

Proof. Interlacing for a p x p principal submatrix B of A:
lambda_{n-p+i}(A) <= lambda_i(B), i = 1..p.
- Independent set (p = alpha): B = 0, so lambda_{n-p+1}(A), ..., lambda_n(A)
  are <= 0, i.e. alpha nonpositive eigenvalues.
- Clique (p = omega): B = J - I has spectrum {omega - 1, -1^(omega-1)}, so
  lambda_{n-p+i}(A) <= -1 for i = 2..p: omega - 1 negative eigenvalues. QED

(The same argument applied directly to principal submatrices of Q - d_1 I
gives m_G[0,d_1] >= alpha (the paper's Lemma 2.6) and >= omega - 1.)

**Theorem 5.** If nu(G) <= k (in particular if m_G[0,d_1] <= k), then
n <= R(k+2, k+1) - 1 <= C(2k+1, k) - 1 < 4^k. Hence for every graph
(connected or not) m_G[0,d_1] > log_4 n, so for each k only finitely many
graphs have m_G[0,d_1] <= k, and m_G[0,d_1] -> infinity as n -> infinity.

Proof. Here R(s,t) is the least N such that every graph on N vertices has
a clique of size s or an independent set of size t. If n >= R(k+2, k+1),
then G has K_{k+2} (nu >= k+1 by Lemma 4) or an independent set of size
k+1 (nu >= k+1). Erdos-Szekeres: R(s,t) <= C(s+t-2, s-1) = C(2k+1, k+1)
= C(2k+1, k), and 2 C(2k+1, k) <= 2^(2k+1), so C(2k+1,k) <= 4^k.
With k = m_G[0,d_1] >= nu(G) this gives n < 4^m. QED

Bounds versus truth. For nu <= 3: the chain gives n <= C(7,3) - 1 = 34,
and the exact R(5,4) = 25 gives n <= 24. The true maximum is 9, connected
or not. For nu <= 4: the chain gives n <= C(9,4) - 1 = 125. The true maximum
for connected graphs is 15 (Section 2). The maximum order with
m_G[0,d_1] = 4 is 13.

**Remark (twin route, checked).** If H is
obtained by collapsing classes of open twins (equal open neighbourhoods,
hence pairwise nonadjacent), with class sizes s_i, then A(G) = M^T A(H) M
where M (|H| x n, 0/1 class incidence) has full row rank. Extending M to an
invertible n x n matrix T = [M; N] gives A(G) = T^T diag(A(H), 0) T, so by
Sylvester's law of inertia n_+(G) = n_+(H), n_-(G) = n_-(H) and
nullity(G) = nullity(H) + sum(s_i - 1). Thus
nu(G) = n_-(H) + nullity(H) + sum(s_i - 1). Combined with a finiteness
theorem for twin-free graphs with bounded n_- (Torgasev) this gives another
proof. I did not verify Torgasev's exact statement or the colleague's order
bounds (14 and 30). The Ramsey proof above needs neither.

## 2. Complete list of connected graphs with m_G[0,d_1] = 4

**Theorem 6.** There are exactly 116 connected graphs with
m_G[0,d_1] = 4. By order: n=5:19, 6:17, 7:29, 8:27, 9:14, 10:2, 11:6,
12:1, 13:1 (none for n <= 4 or n >= 14). The list is in Appendix A and in
code/out/2026-11-28/m4_list.g6 (labelg-canonical:
code/out/2026-11-28/m4_list_canon.g6).

Proof. By (L1), every such graph lies in the class C4 of connected graphs
with nu <= 4. C4 is closed under deleting a non-cut vertex (L2), and
every connected graph of order n+1 has a non-cut vertex (for example, a leaf
of a spanning tree). So level n+1 of C4 is obtained from level n by adding a
vertex adjacent to a nonempty subset S, in all 2^n - 1 ways, keeping
nu <= 4 and deduplicating canonically (nauty densenauty). Sizes of C4 for
n = 1..16:

  1, 1, 2, 6, 21, 102, 597, 3775, 10395, 14419, 10808, 4473, 993, 110, 2, 0

Since level 16 is empty, C4 has no member of order >= 16. For n <= 11
these counts agree with nauty geng plus a PRUNE hook (nu <= 4 at every
level). m_G[0,d_1] was computed exactly (python-flint integer charpoly of
Q - d_1 I plus Descartes' rule) for every member of C4. Histogram of m by n:

| n | members of C4 | m histogram |
|---|---------------|-------------|
| 5 | 21 | 2:1 3:1 4:19 |
| 6 | 102 | 3:2 4:17 5:83 |
| 7 | 597 | 3:1 4:29 5:116 6:451 |
| 8 | 3775 | 3:2 4:27 5:225 6:1145 7:2376 |
| 9 | 10395 | 4:14 5:160 6:1294 7:3938 8:4989 |
| 10 | 14419 | 4:2 5:67 6:527 7:2655 8:5687 9:5481 |
| 11 | 10808 | 4:6 5:21 6:88 7:651 8:2305 9:4471 10:3266 |
| 12 | 4473 | 4:1 5:3 6:18 7:130 8:417 9:1101 10:1822 11:981 |
| 13 | 993 | 4:1 7:5 8:36 9:174 10:274 11:343 12:160 |
| 14 | 110 | 8:8 9:16 10:7 11:24 12:40 13:15 |
| 15 | 2 | 9:1 14:1 |

(The m <= 3 entries reproduce the previous theorem exactly.) QED

Cross-check by exhaustive enumeration of all connected graphs
(code/count_m.c): the m = 4 counts for n = 5..11 (19, 17, 29, 27, 14, 2, 6)
agree. The n = 11 run covered all 1,006,700,565 connected graphs, with
histogram m=4:6, 5:2667, 6:634315, 7:17062182, 8:116777057, 9:313106059,
10:559118279.

Notable members: n=10: Petersen graph (IsP@OkWHG, Q-spectrum
6, 4^5, 1^4) and a 4-regular graph I{cAiWtJ_; n=11: circulant C11(1,3)
(Js`@IStU`w?), four more 4-regular graphs and one with degrees 4^9 3^2;
n=12: a 5-regular graph KsaJQkuXApfI; n=13: circulant C13(1,5)
(Ls`?XGRQR@B`Kc), Q char. poly (x-8)(x^3-11x^2+36x-31)^4.

The two members of C4 of order 15 are NsOgq?bDSPoxMRWfidw (m=14) and
NwC[SIOSpRcuQXPiEWW (m=9).

## 3. Problem 1 (m_G[d_n, 2n-2] = 3): assessment

Statement (paper, Section 4): characterize all graphs G of order n with
m_G[d_n, 2n-2] = 3. Since every eigenvalue of Q is <= 2n-2,
m_G[d_n, 2n-2] = #{i : q_i >= d_n}.

The analogue of (L1) holds: Q - d_n I = A + (D - d_n I) with D - d_n I PSD,
so lambda_i(Q - d_n I) >= lambda_i(A) and
m_G[d_n, 2n-2] >= pi(G) := n_+(A) + n_0(A), which is again hereditary. But
the class {pi <= 3} is infinite: K_n has pi = 1, complete multipartite
graphs K_{1,...,1,2} have pi = 2, and joins with cliques keep pi small. So
the nu-type method does not bound n. A proof needs real structural work:
the graphs with lambda_4(A) < 0, in the style of Oboudi's lambda_3 < 0
theorem used in the paper, plus clique blow-up quotient matrices as in the
paper's Lemmas 3.2-3.3.

Exact data for connected graphs (code/count_m1.c), number with
m_G[d_n, 2n-2] = 3:

| n | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|----|----|
| count | 4 | 8 | 11 | 15 | 10 | 12 | 10 | 8 |

The counts do not decay. The list contains joins with dominating vertices
(the complement of ElUg joined with K_1 and K_2 at n = 7, 8; the complement
of GlUilS joined with K_1 and K_2 at n = 9, 10) and
many near-regular graphs, so either the answer is an infinite family or it
needs a different argument. I did not attack it further.
Lists: code/out/2026-11-28/p1_m3_n*.g6.

## Files

- code/extend_nu.c: one-vertex extension for {nu <= KMAX}, connected,
  exact nu, canonical graph6 (compile with -DKMAX=4).
- code/extend_level.sh: parallel driver (split, extend, sort -u).
- code/m_of_list.py: exact m_G[0,d_1] for a graph6 list (python-flint).
- code/count_m1.c: geng hook, exact m_G[d_n, 2n-2] histogram (Problem 1).
- code/out/2026-11-28/nu4/c<n>.g6: class C4 by order; m_c<n>.tsv: m values.
- code/out/2026-11-28/m4_list.g6, m4_list_canon.g6: the 116 graphs.
- code/out/2026-11-28/p1_*: Problem 1 data.
- Earlier: code/prune_nonpos.c (Berkowitz charpoly in int128, Descartes),
  code/count_m.c, code/out/2026-11-27/n11_* (direct n = 11 run).

No randomness used. nauty 2.8.9 built from source; labelg from Homebrew nauty
2.9.3 for the canonical list.

## Independent verification

Both checks were run with independent code, and both agree with the results above.

- **Recompute subagent.** It used its own code: Python plus python-flint charpoly, and a separate C program computing the charpoly mod 2^61-1 by Hessenberg reduction, then lifting symmetrically. Duplicates were removed with labelg.
  - It rebuilt C4 level by level. The class sizes are identical for n = 1..16, and level 16 is empty.
  - Running geng -c with a nu <= 4 filter, then labelg, gives class files identical to C4 for n = 2..10.
  - m was computed for all 45705 members of C4 by both of its methods, which agree. The full histograms are identical to the table above.
  - The 116 m = 4 graphs, labelg-canonical, are identical to code/out/2026-11-28/m4_list_canon.g6 (comm shows no differences).
- **Referee subagent** (a fresh agent that was given this note).
  - **Hand checks, no mathematical flaw:** Lemma 4 (interlacing indices), Theorem 5 (Ramsey orientation, binomial, 4^k bound, tiny cases), the Sylvester argument in the twin Remark, and the completeness argument of Theorem 6 (non-cut vertex, heredity, emptiness propagates). It also confirmed that nu <= 3 forces at most 9 vertices, connected or not.
  - **One typo, now corrected:** the m values of the two order-15 graphs were swapped.
  - **Wording points, now addressed:** the bound lines, and the redundant "no isolated vertices" hypothesis.
  - **Exact checks with its own code:**
    - Both order-15 members have nu = 4.
    - All 2 x 32767 connected one-vertex extensions have nu >= 5, a direct re-check that level 16 is empty.
    - Petersen, C11(1,3) and C13(1,5) have m = 4.
    - All 116 listed graphs are connected, pairwise non-isomorphic and have m = 4.
    - A geng -c brute force for n <= 9 gives the identical m = 4 graphs.
    - Problem 1: m_G[d_n,2n-2] >= pi holds for all connected graphs with n <= 7, the counts for n = 4..9 are confirmed, and the join examples are confirmed.

## Appendix A: the 116 connected graphs with m_G[0,d_1] = 4 (graph6)

n = 5 (19):

    D?{
    D@s
    D@{
    DBw
    DB{
    DD[
    DFw
    DF{
    DJk
    DJ{
    DN{
    DR{
    D^{
    D`[
    D`{
    Dd[
    Dr[
    Dr{
    D~{

n = 6 (17):

    E?lo
    E@hO
    E@lo
    E@ow
    E@po
    EAN_
    ED^_
    EELg
    EGcw
    EKSw
    ETXW
    E_lo
    E`LW
    E`ow
    EiKw
    EoSw
    E{Sw

n = 7 (29):

    F?oz_
    F?ur_
    F@IQO
    F@IQW
    F@MQW
    F@luW
    FCUj_
    FCUrO
    FCdrO
    FElrW
    FGM]_
    FG`Xo
    FGoXg
    FIEho
    FK`Xo
    FKdPW
    FQl~_
    FWEYo
    FYCXW
    F`luW
    Fo@Xo
    FoDPO
    FoDPW
    Fq?gw
    FqOxo
    FqSpW
    FwDXo
    FySxw
    F}hXw

n = 8 (27):

    G?dlb_
    G?qaho
    G?xPcK
    G@Dkv?
    G@GSYW
    G@IYv?
    G@MQ^?
    G@NvUo
    G@`it_
    G@hYdC
    G@hicc
    G@iYbC
    G@lveW
    GCSRHW
    GDhr]o
    GRl~Ms
    G_SsHS
    G`KciW
    G`Mi~_
    G`_gqK
    G`zTzw
    Gi?gxo
    Gs@ipo
    GtP@Ww
    GtPHOk
    G}h_w{
    G}nax{

n = 9 (14):

    H?DP]Qo
    H?KcijG
    HC`PX`H
    HGEKagi
    HI_gpCT
    Ho@Hiow
    HoCOPHA
    HoD@hXW
    HoDPX`H
    H{_yqgj
    H{`Xqgj
    H{`XrOV
    H{dQXgj
    H{drQ{}

n = 10 (2):

    IsP@OkWHG
    I{cAiWtJ_

n = 11 (6):

    J@MaiX_c[T?
    Js_QGsmZBa?
    Js`@IStU`w?
    Js`Ij?jEPg_
    JscaIgjKaW_
    JskIHCRXIi?

n = 12 (1):

    KsaJQkuXApfI

n = 13 (1):

    Ls`?XGRQR@B`Kc
