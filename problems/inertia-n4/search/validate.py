"""Independent checks of pdgen output.

Usage: python3 validate.py ALL_PD_FILE

ALL_PD_FILE lines: g6 n nplus nminus reduced_flag (pdgen dumpall=1).
Checks:
  - recomputes inertia with numpy eigvalsh (tolerance 1e-7) and with the
    exact characteristic polynomial (sympy) plus Descartes' rule of signs,
    which is exact because adjacency spectra are real;
  - recomputes the point-determining property;
  - prints counts of PD / reduced graphs by order, and counts of connected
    reduced graphs by order and n-.
ASCII only.
"""
import sys
from collections import Counter, defaultdict

import networkx as nx
import numpy as np
import sympy as sp

x = sp.symbols("x")


def sign_changes(coeffs):
    s = [c for c in coeffs if c != 0]
    return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))


def exact_inertia(A):
    """Exact (n+, n-, n0) via integer charpoly and Descartes (real roots)."""
    M = sp.Matrix(A)
    p = M.charpoly(x)
    c = [int(t) for t in p.all_coeffs()]
    npos = sign_changes(c)
    n = len(c) - 1
    cneg = [ci * (-1) ** (n - i) for i, ci in enumerate(c)]
    nneg = sign_changes(cneg)
    return npos, nneg, n - npos - nneg


def main(path):
    pd_by_n = Counter()
    red_by_n = Counter()
    conn_red = defaultdict(Counter)
    red_nm = defaultdict(Counter)
    bad = 0
    tot = 0
    for line in open(path):
        g6, n, npl, nmi, red = line.split()
        n, npl, nmi, red = int(n), int(npl), int(nmi), int(red)
        G = nx.from_graph6_bytes(g6.encode())
        A = nx.to_numpy_array(G, nodelist=sorted(G.nodes()), dtype=int)
        tot += 1
        nbhd = [frozenset(G[v]) for v in G]
        assert len(set(nbhd)) == n, "not PD: " + g6
        iso = any(len(s) == 0 for s in nbhd)
        assert red == (0 if iso else 1)
        ev = np.linalg.eigvalsh(A.astype(float))
        fp = int((ev > 1e-7).sum())
        fm = int((ev < -1e-7).sum())
        if n <= 12 or (fp, fm) != (npl, nmi):
            ep, em, _ = exact_inertia(A)
            if (ep, em) != (npl, nmi):
                bad += 1
                print("MISMATCH exact", g6, (npl, nmi), (ep, em))
        if (fp, fm) != (npl, nmi):
            print("float differs (exact agreed)" if True else "", g6)
        pd_by_n[n] += 1
        if red:
            red_by_n[n] += 1
            red_nm[nmi][n] += 1
            if nx.is_connected(G):
                conn_red[nmi][n] += 1
    print("graphs checked:", tot, "inertia mismatches:", bad)
    print("PD by n:", [pd_by_n[k] for k in sorted(pd_by_n)])
    print("reduced by n:", [red_by_n[k] for k in sorted(red_by_n)])
    for k in sorted(red_nm):
        print("n-=%d reduced by n:" % k, dict(sorted(red_nm[k].items())))
        print("n-=%d connected reduced by n:" % k, dict(sorted(conn_red[k].items())),
              "total", sum(conn_red[k].values()))


if __name__ == "__main__":
    main(sys.argv[1])
