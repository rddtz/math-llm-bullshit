"""Family G(t,m) showing c* = inf (mu_1 - lambda_2) = 1 over connected graphs.

G(t,m): two copies of H = K_t minus the m edges v-u_1..v-u_m, with the two
copies of v joined by one edge. n = 2t, 1 <= m <= t-2.

Checks, for each (t,m):
  (1) dense float64 eigvalsh of A and L (small t);
  (2) the proven bounds
        lambda_2 >= t - 1 - (2m+1)/t           (Rayleigh, antisym test vector)
        mu_1     <  t + s_m, s_m = (sqrt((m-1)^2+8) - (m-1))/2
      and the resulting gap bound 1 + s_m + (2m+1)/t;
  (3) symbolic: det(xI - Q_L) at x = t + s equals
        t (s^2 + (m-1) s - 2) + s^3 + (m-1) s^2 + 2m + 2.
Deterministic (no randomness). Usage: python sharp_family.py OUTFILE
"""
import sys
import math
import numpy as np
import networkx as nx
import sympy as sp


def build(t, m):
    H = nx.complete_graph(t)
    H.remove_edges_from([(0, i) for i in range(1, m + 1)])
    G = nx.disjoint_union(H, H)
    G.add_edge(0, t)
    return G


def spectra(G):
    A = nx.to_numpy_array(G)
    L = np.diag(A.sum(1)) - A
    la = np.linalg.eigvalsh(A)
    mu = np.linalg.eigvalsh(L)
    return la[-2], mu[-1]


def s_m(m):
    return (math.sqrt((m - 1) ** 2 + 8) - (m - 1)) / 2


def quotient_mu1(t, m):
    # antisymmetric Laplacian block L(H) + 2 E_vv, cells {v}, U, W
    Q = np.array([[t + 1 - m, 0, -(t - 1 - m)],
                  [0, t - 1 - m, -(t - 1 - m)],
                  [-1, -m, m + 1]], dtype=float)
    return max(t, max(np.linalg.eigvals(Q).real))


def quotient_lam_antisym(t, m):
    Q = np.array([[-1, 0, t - 1 - m],
                  [0, m - 1, t - 1 - m],
                  [1, m, t - 2 - m]], dtype=float)
    return max(np.linalg.eigvals(Q).real)


def symbolic_check():
    t, m, x, s = sp.symbols('t m x s')
    QL = sp.Matrix([[t + 1 - m, 0, -(t - 1 - m)], [0, t - 1 - m, -(t - 1 - m)],
                    [-1, -m, m + 1]])
    p = sp.expand((x * sp.eye(3) - QL).det().subs(x, t + s))
    target = t * (s**2 + (m - 1) * s - 2) + s**3 + (m - 1) * s**2 + 2 * m + 2
    return sp.simplify(p - sp.expand(target)) == 0


def main():
    out = sys.argv[1]
    lines = ["symbolic identity det(xI-Q_L)|_{x=t+s}: %s" % symbolic_check()]
    lines.append("dense check: t m n lambda2 mu1 gap | lb_lambda2 ub_mu1 ub_gap ok")
    for t in [10, 20, 40, 80, 160, 300]:
        for m in sorted({1, 2, int(math.isqrt(t)), t // 4}):
            G = build(t, m)
            assert nx.is_connected(G)
            l2, m1 = spectra(G)
            lb = t - 1 - (2 * m + 1) / t
            ub = t + s_m(m)
            ok = (l2 >= lb - 1e-9) and (m1 <= ub + 1e-9)
            lines.append("%d %d %d %.9f %.9f %.9f | %.6f %.6f %.6f %s" % (
                t, m, 2 * t, l2, m1, m1 - l2, lb, ub, ub - lb, ok))
    lines.append("quotient (m = floor(sqrt t)): t m mu1 lam_antisym gap ub_gap")
    for k in range(1, 8):
        t = 10 ** k
        m = math.isqrt(t)
        m1 = quotient_mu1(t, m)
        la = quotient_lam_antisym(t, m)
        ub = 1 + s_m(m) + (2 * m + 1) / t
        lines.append("%d %d %.10f %.10f %.10f %.10f" % (t, m, m1, la, m1 - la, ub))
    with open(out, "w") as f:
        f.write("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
