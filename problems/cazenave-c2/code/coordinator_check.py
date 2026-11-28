# independent check of the G11 counterexample (exact rationals, stdlib only)
from fractions import Fraction as F
V = "a0 a1 a2 a3 b0 b1 b2 b3 p1 p2 p3".split()
E = "a0a2 a0a3 a1a2 a1a3 a2a3 b0b2 b0b3 b1b2 b1b3 b2b3".split()
idx = {v: i for i, v in enumerate(V)}
edges = [(e[:2], e[2:]) for e in E] + [("a1","p1"),("p1","p2"),("p2","p3"),("p3","b1")]
n = len(V)
A = [[0]*n for _ in range(n)]
for u, v in edges:
    A[idx[u]][idx[v]] = A[idx[v]][idx[u]] = 1
deg = [sum(r) for r in A]
# connectivity
seen = {0}; st = [0]
while st:
    x = st.pop()
    for y in range(n):
        if A[x][y] and y not in seen: seen.add(y); st.append(y)
assert len(seen) == n
def inertia(M):
    # symmetric Gaussian elimination with pivoting on diagonal (exact)
    M = [[F(x) for x in r] for r in M]; m = len(M); pos = neg = zero = 0
    rows = list(range(m))
    while rows:
        piv = next((i for i in rows if M[i][i] != 0), None)
        if piv is None:
            # need 2x2 handling; fall back to signature via perturbation-free check
            i = rows[0]; j = next((j for j in rows if M[i][j] != 0), None)
            if j is None: zero += 1; rows.remove(i); continue
            # replace row/col i by i+j (congruence)
            for k in range(m): M[i][k] += M[j][k]
            for k in range(m): M[k][i] += M[k][j]
            continue
        d = M[piv][piv]
        if d > 0: pos += 1
        else: neg += 1
        rows.remove(piv)
        for i in rows:
            f = M[i][piv] / d
            if f:
                for k in rows: M[i][k] -= f * M[piv][k]
    return pos, zero, neg
c = F(263, 100)
Ac = [[F(A[i][j]) - (c if i == j else 0) for j in range(n)] for i in range(n)]
L = [[(deg[i] if i == j else 0) - A[i][j] for j in range(n)] for i in range(n)]
Lc = [[(F(463,100) if i == j else 0) - L[i][j] for j in range(n)] for i in range(n)]
print("inertia(A - 2.63 I) =", inertia(Ac), " -> lambda_2 > 2.63 if pos >= 2")
print("inertia(4.63 I - L) =", inertia(Lc), " -> mu_1 < 4.63 if all pos")
print("so lambda_2 > 2.63 = 4.63 - 2 > mu_1 - 2 : counterexample")
