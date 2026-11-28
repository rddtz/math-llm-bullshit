"""Build W5 and R, compute exact inertia (Fraction-based symmetric
congruence reduction), check reduced, print graph6 for comparison."""
from fractions import Fraction
from itertools import combinations, permutations
import sys


def inertia(A):
    """Exact inertia of a symmetric rational matrix by congruence
    (symmetric Gaussian elimination with 2x2 handling)."""
    M = [[Fraction(x) for x in row] for row in A]
    n = len(M)
    idx = list(range(n))
    p = z = m = 0
    while idx:
        # diagonal pivot
        k = next((i for i in idx if M[i][i] != 0), None)
        if k is not None:
            d = M[k][k]
            if d > 0: p += 1
            else: m += 1
            rest = [i for i in idx if i != k]
            for i in rest:
                f = M[i][k] / d
                if f:
                    for j in rest:
                        M[i][j] -= f * M[k][j]
            idx = rest
            continue
        # all diagonal zero: find off-diagonal nonzero
        pair = next(((i, j) for i in idx for j in idx if i < j and M[i][j] != 0), None)
        if pair is None:
            z += len(idx)
            break
        i, j = pair
        # replace row/col i by i+j : congruence, makes diagonal 2*M[i][j] != 0
        for t in range(n):
            M[i][t] += M[j][t]
        for t in range(n):
            M[t][i] += M[t][j]
    return p, z, m


def graph6(adj):
    n = len(adj)
    bits = [adj[i][j] for j in range(1, n) for i in range(j)]
    while len(bits) % 6:
        bits.append(0)
    s = chr(63 + n)
    for k in range(0, len(bits), 6):
        v = 0
        for b in bits[k:k + 6]:
            v = 2 * v + b
        s += chr(63 + v)
    return s


def reduced(adj):
    rows = [tuple(r) for r in adj]
    return len(set(rows)) == len(rows) and all(any(r) for r in rows)


def build(vertices, edge):
    n = len(vertices)
    return [[1 if i != j and edge(vertices[i], vertices[j]) else 0
             for j in range(n)] for i in range(n)]


def W5():
    a = [('a', i) for i in range(1, 6)]
    S = [('S', frozenset(c)) for c in combinations(range(1, 6), 2)]

    def e(u, v):
        if u[0] == 'a' and v[0] == 'a':
            return True
        if u[0] == 'S' and v[0] == 'S':
            return not (u[1] & v[1])
        x, y = (u, v) if u[0] == 'a' else (v, u)
        return x[1] in y[1]
    return build(a + S, e)


def R():
    cells = [('c', (i, j)) for i in range(3) for j in range(3)]
    perms = [('p', q) for q in permutations(range(3))]

    def e(u, v):
        if u[0] == 'c' and v[0] == 'c':
            (i, j), (k, l) = u[1], v[1]
            return (i == k) != (j == l)
        if u[0] == 'p' and v[0] == 'p':
            return all(x != y for x, y in zip(u[1], v[1]))
        c, q = (u, v) if u[0] == 'c' else (v, u)
        i, j = c[1]
        return q[1][i] == j
    return build(cells + perms, e)


if __name__ == '__main__':
    for name, A in (('W5', W5()), ('R', R())):
        print(name, 'n=%d' % len(A), 'inertia(p,z,m)=', inertia(A),
              'reduced=', reduced(A), 'g6=', graph6(A))
    # sanity on known spectra: K5 -> (1,0,4), Petersen -> (6? ) 3^1,1^5,(-2)^4 -> (6,0,4)
    K5 = [[int(i != j) for j in range(5)] for i in range(5)]
    print('K5', inertia(K5))
