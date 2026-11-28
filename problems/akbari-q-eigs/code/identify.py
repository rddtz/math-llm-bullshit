"""Exact description of the connected graphs with m_G[0,d1] = 3.
Input: graph6 list from count_m.c runs (n=2..10). Exact arithmetic (sympy).
Run: ../.venv/bin/python identify.py"""
import networkx as nx
import sympy as sp

G6 = ["CF", "CU", "CV", "C]", "C^", "C~", "DQo", "EEh_", "EUZO",
      "FEhv?", "GCR`r_", "GCrb`o"]
x = sp.symbols("x")


def info(s):
    G = nx.from_graph6_bytes(s.encode())
    n = G.number_of_nodes()
    A = sp.Matrix(nx.to_numpy_array(G, dtype=int).tolist())
    D = sp.diag(*[G.degree(v) for v in range(n)])
    Q = D + A
    d1 = max(dict(G.degree()).values())
    p = sp.factor((x * sp.eye(n) - Q).det())
    M = Q - d1 * sp.eye(n)
    cp = sp.Poly((x * sp.eye(n) - M).det(), x)
    coeffs = [c for c in cp.all_coeffs() if c != 0]
    npos = sum(1 for a, b in zip(coeffs, coeffs[1:]) if a * b < 0)
    m = n - npos
    npA = sp.Poly((x * sp.eye(n) - A).charpoly(x).as_expr(), x) if False else None
    degs = sorted((G.degree(v) for v in range(n)), reverse=True)
    return n, G.number_of_edges(), degs, d1, m, p, sorted(G.edges())


for s in G6:
    n, e, degs, d1, m, p, E = info(s)
    print(f"{s}\tn={n} e={e} degs={degs} d1={d1} m={m}")
    print(f"   Q-charpoly = {p}")
    print(f"   edges = {E}")
