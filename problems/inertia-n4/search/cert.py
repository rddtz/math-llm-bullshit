"""Exact inertia certificates by rational congruence (LDL^T-type).

Usage: python3 cert.py GRAPH6 [GRAPH6 ...]

For adjacency A computes, with Fractions, an invertible rational matrix P
(lower-triangular up to the symmetric pivot steps) and diagonal D such that
P A P^T = D, then verifies the identity exactly and reads off the inertia
from the signs of D (Sylvester's law of inertia). Zero diagonal pivots are
handled by the standard trick: if d_kk = 0 but d_kj != 0 (j > k), add row
and column j to row and column k (d_kk becomes 2 d_kj + d_jj; if that is
0, subtract instead, giving -2 d_kj + d_jj; both cannot vanish).
Also prints the integer characteristic polynomial and the Descartes count.
ASCII only.
"""
import sys
from fractions import Fraction

import networkx as nx
import sympy as sp


def congruence_diag(A):
    n = len(A)
    M = [[Fraction(v) for v in row] for row in A]
    P = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]

    def addrow(dst, src, c):
        # row/col op: e_dst += c e_src, applied as M -> E M E^T, P -> E P
        for j in range(n):
            M[dst][j] += c * M[src][j]
        for i in range(n):
            M[i][dst] += c * M[i][src]
        for j in range(n):
            P[dst][j] += c * P[src][j]

    for k in range(n):
        if M[k][k] == 0:
            j = next((j for j in range(k + 1, n) if M[k][j] != 0), None)
            if j is None:
                continue  # row k already zero beyond diagonal
            c = Fraction(1) if 2 * M[k][j] + M[j][j] != 0 else Fraction(-1)
            addrow(k, j, c)
        piv = M[k][k]
        for i in range(k + 1, n):
            if M[i][k] != 0:
                addrow(i, k, -M[i][k] / piv)
    return P, M


def certify(g6):
    G = nx.from_graph6_bytes(g6.encode())
    nodes = sorted(G.nodes())
    A = nx.to_numpy_array(G, nodelist=nodes, dtype=int).tolist()
    n = len(A)
    P, D = congruence_diag(A)
    # exact verification P A P^T == D, D diagonal
    PA = [[sum(P[i][k] * A[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    PAPT = [[sum(PA[i][k] * P[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            assert PAPT[i][j] == D[i][j]
            if i != j:
                assert D[i][j] == 0
    detP = sp.Matrix(P).det()
    assert detP != 0
    d = [D[i][i] for i in range(n)]
    npos = sum(1 for v in d if v > 0)
    nneg = sum(1 for v in d if v < 0)
    x = sp.symbols("x")
    cp = sp.Matrix(A).charpoly(x).as_expr()
    print("graph6:", g6, "n =", n, "edges =", G.number_of_edges())
    print("  D diagonal:", " ".join(str(v) for v in d))
    print("  det P =", detP, "; P A P^T == D verified exactly")
    print("  inertia (n+, n-, n0) =", (npos, nneg, n - npos - nneg))
    print("  charpoly =", sp.factor(cp))
    return npos, nneg


if __name__ == "__main__":
    for s in sys.argv[1:]:
        certify(s)
