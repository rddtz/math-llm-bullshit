# Optimal constant c* = inf (mu_1 - lambda_2) = 1 -- 2026-11-27

Notation: G simple, connected, n >= 2. lambda_1 >= lambda_2 >= ... eigenvalues
of A; mu_1 largest eigenvalue of L = D - A; Delta max degree.

## Theorem

(a) For every connected graph G with n >= 2: mu_1 - lambda_2 > 1.
(b) There are connected graphs G(t,m) with mu_1 - lambda_2 -> 1.
Hence c* = inf_G (mu_1 - lambda_2) = 1, and the infimum is not attained.
Rate: min over the family with n = 2t vertices is 1 + O(n^{-1/2}).

## Proof of (a)

Let v have degree Delta.

1. Cauchy interlacing (A(G - v) is a principal submatrix of A(G)):
   lambda_2(G) <= lambda_1(G - v) <= Delta(G - v) <= Delta.
2. mu_1 >= Delta + 1 (Grone-Merris 1994). Test vector x_v = Delta,
   x_u = -1 for u in N(v), 0 elsewhere: ||x||^2 = Delta(Delta + 1) and the
   Delta edges vu alone give sum (x_a - x_b)^2 >= Delta (Delta + 1)^2.
3. Strictness.
   - If Delta = n - 1: complement of G is disconnected, so mu_1 = n, while
     G - v has n - 1 vertices, so lambda_2 <= lambda_1(G - v) <= n - 2.
     Gap >= 2.
   - If Delta < n - 1: equality in step 2 would force x to be an eigenvector.
     At a vertex w at distance 2 from v, (Lx)_w = |N(w) cap N(v)| > 0 but
     x_w = 0, impossible. Connectivity and Delta < n - 1 give such a w.
     So mu_1 > Delta + 1 >= lambda_2 + 1.

## The family G(t,m)  (2 <= m <= t - 2)

H = K_t minus the m edges v u_1, ..., v u_m. G(t,m) = two copies of H with the
two copies of v joined by an edge. n = 2t, connected, Delta = t - 1.

Cells per copy: {v}, U = {u_1..u_m}, W = rest (t - 1 - m vertices).

Lower bound for lambda_2. Let sigma swap the copies. The Perron vector is
sigma-invariant. y = +1 on copy 1, -1 on copy 2 is orthogonal to it, so by
Courant-Fischer
    lambda_2 >= y^T A y / y^T y = (2 e(H) - 1)/t = t - 1 - (2m + 1)/t.

Upper bound for mu_1. L(G) splits into the sigma-symmetric block L(H) and the
antisymmetric block L(H) + 2 E_vv.
- L(H): complement of H is K_{1,m} plus isolated vertices, so spec L(H) =
  {0, t - m - 1, t - 1 (m - 1 times), t (t - m - 1 times)}; max t.
- L(H) + 2 E_vv: vectors on U with sum 0 give t - 1 (m - 1 times), on W with
  sum 0 give t (t - m - 2 times). The remaining 3 eigenvalues are those of the
  quotient
        Q_L = [[t+1-m, 0, -(t-1-m)], [0, t-1-m, -(t-1-m)], [-1, -m, m+1]],
  with (sympy identity, code/sharp_family.py)
        det((t+s) I - Q_L) = t (s^2 + (m-1) s - 2) + s^3 + (m-1) s^2 + 2m + 2.
  Let s_m = (sqrt((m-1)^2 + 8) - (m-1))/2, the positive root of
  s^2 + (m-1)s - 2. For s >= s_m every term is >= 0 and 2m + 2 > 0, so
  det > 0: all eigenvalues of Q_L are < t + s_m.
So mu_1 < t + s_m, and s_m < 2/(m-1).

Conclusion:
    1 < mu_1 - lambda_2 < 1 + s_m + (2m+1)/t < 1 + 2/(m-1) + (2m+1)/t.
With m = floor(sqrt t): gap = 1 + O(t^{-1/2}) -> 1.

Note: m = 1 (K_t - e with the bridge) gives limit 1 + sqrt 2; m = 1 with a
long path in place of the bridge gives limit golden ratio 1.618... (the
K_t - e "gadget" family of the refutation). Gap depends on the defect
structure through s = lambda_max(Ext - L_missing) in the t -> infinity limit;
a vertex missing m edges makes s ~ 2/m.

## Numerics (outputs/sharp_family_2026-11-27.txt)

Dense eigvalsh for t <= 300 agrees with both bounds; quotient computation for
m = floor(sqrt t), e.g. t = 10^4: gap 1.039991 (bound 1.040298); t = 10^7:
gap 1.001265.

## Verification and literature

Independent referee (fresh subagent, statement + proof only): no error.
Hand-checked every step; sympy identity diff = 0; graph atlas (all connected
n <= 7): min gap 2.3877; random G(n,p) n = 8..40 seed 42: min 2.572; G(t,m)
t = 4..400 within both bounds.

Independent recomputation (fresh subagent, own code): scanning all m, the best
m at t = 400 is 21, gap 1.1984; 60-digit quotient computation for t up to 1e8
gives gap - 1 ~ 4/sqrt(t) (best m ~ sqrt t). Exact fixed-m limit (sympy):
1 + (sqrt((m-1)^2+8) - (m-1))/2, matching s_m. m = 1 with a long path in place
of the bridge: the double limit is the golden ratio (numerical only).

Literature (retrieved 2026-11-27; full list in the lead's report):
- mu_1 >= Delta + 1 with equality iff Delta = n - 1: Grone-Merris, SIAM J.
  Discrete Math. 7 (1994); Zhang-Luo (2002); survey arXiv:1111.2897, Thm 3.19.
- Cazenave arXiv:2611.03879, Thm 1: mu_2 >= lambda_2 + 1. The paper itself
  says Conjecture 2 is "asymptotically tight on paths".
- No source found that states inf (mu_1 - lambda_2) = 1 or gives a family
  approaching it. Lin-Hong-Shu, Graphs Combin. 31 (2015) is paywalled and was
  not checked.
- trureturing #26790: open, status "unresolved", no settlement.
Status: part (a) follows directly from known results. Part (b) (the family,
hence c* = 1) was not found in the literature searched.
