"""Exact certificate that G11 violates lambda_2(A) <= mu_1(L) - 2.

G11: two copies of the diamond (K4 minus an edge) whose degree-2 vertices
u, u' are joined by a path u - p1 - p2 - p3 - u'. n = 11, m = 14.

Certificate with c = 263/100 (exact rational arithmetic, no floats):
  (1) A - c I has at least 2 positive eigenvalues  => lambda_2(A) > c
  (2) (c + 2) I - L is positive definite            => mu_1(L) < c + 2
Hence lambda_2(A) > c > mu_1(L) - 2.
Inertia is computed by symmetric Gaussian elimination (LDL^T, Sylvester's law
of inertia) over Fractions; a zero pivot aborts (not expected here).
Also prints exact characteristic polynomials (sympy) for the record.
"""
from fractions import Fraction
import sympy as sp

# vertices: diamond 1: a0,a1 (deg2 in diamond), a2,a3 (deg3); a1 = u
# diamond 2: b0..b3 with b1 = u'; path p1,p2,p3
names = ["a0", "a1", "a2", "a3", "b0", "b1", "b2", "b3", "p1", "p2", "p3"]
idx = {v: i for i, v in enumerate(names)}
edges = [("a0", "a2"), ("a0", "a3"), ("a1", "a2"), ("a1", "a3"), ("a2", "a3"),
         ("b0", "b2"), ("b0", "b3"), ("b1", "b2"), ("b1", "b3"), ("b2", "b3"),
         ("a1", "p1"), ("p1", "p2"), ("p2", "p3"), ("p3", "b1")]
n = len(names)
A = [[Fraction(0)] * n for _ in range(n)]
for x, y in edges:
    i, j = idx[x], idx[y]
    A[i][j] = A[j][i] = Fraction(1)
deg = [sum(r) for r in A]
L = [[(deg[i] if i == j else 0) - A[i][j] for j in range(n)] for i in range(n)]


def inertia(M):
    M = [row[:] for row in M]
    k = len(M)
    pos = neg = 0
    for p in range(k):
        piv = M[p][p]
        if piv == 0:
            raise RuntimeError("zero pivot at %d" % p)
        if piv > 0:
            pos += 1
        else:
            neg += 1
        for i in range(p + 1, k):
            f = M[i][p] / piv
            for j in range(p, k):
                M[i][j] -= f * M[p][j]
    return pos, neg


c = Fraction(263, 100)
M1 = [[A[i][j] - (c if i == j else 0) for j in range(n)] for i in range(n)]
M2 = [[((c + 2) if i == j else 0) - L[i][j] for j in range(n)] for i in range(n)]
p1, n1 = inertia(M1)
p2, n2 = inertia(M2)
print("n =", n, "m =", len(edges), "degrees =", deg)
print("A - cI inertia (pos, neg) =", (p1, n1), "-> lambda_2 > c:", p1 >= 2)
print("(c+2)I - L inertia (pos, neg) =", (p2, n2), "-> mu_1 < c+2:", p2 == n)
print("CERTIFIED VIOLATION:", p1 >= 2 and p2 == n)

x = sp.symbols("x")
As = sp.Matrix(n, n, lambda i, j: int(A[i][j]))
Ls = sp.Matrix(n, n, lambda i, j: int(L[i][j]))
pa = sp.factor(As.charpoly(x).as_expr())
pl = sp.factor(Ls.charpoly(x).as_expr())
print("charpoly A =", pa)
print("charpoly L =", pl)
ra = sp.Poly(As.charpoly(x).as_expr(), x).real_roots()
rl = sp.Poly(Ls.charpoly(x).as_expr(), x).real_roots()
ea = sorted(ra, key=lambda r: sp.N(r, 50), reverse=True)
el = sorted(rl, key=lambda r: sp.N(r, 50), reverse=True)
print("lambda_2 =", ea[1], "=", sp.N(ea[1], 30))
print("mu_1 =", el[0], "=", sp.N(el[0], 30))
print("mu_1 - 2 - lambda_2 =", sp.N(el[0] - 2 - ea[1], 30))
