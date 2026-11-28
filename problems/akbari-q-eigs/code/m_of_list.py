"""Exact m_G[0,d1] for graph6 lines on stdin (python-flint charpoly of
Q - d1 I + Descartes; exact since real-rooted). Prints 'm<TAB>graph6'.
Run: ../.venv/bin/python m_of_list.py < file.g6"""
import sys
import networkx as nx
from flint import fmpz_mat


def m_val(G):
    n = G.number_of_nodes()
    deg = [G.degree(v) for v in range(n)]
    d1 = max(deg) if n else 0
    M = [[(deg[i] - d1) if i == j else (1 if G.has_edge(i, j) else 0)
          for j in range(n)] for i in range(n)]
    c = [int(x) for x in fmpz_mat(M).charpoly().coeffs()]
    c = [x for x in c if x != 0]
    ch = sum(1 for a, b in zip(c, c[1:]) if (a > 0) != (b > 0))
    return n - ch


for line in sys.stdin:
    s = line.strip()
    if s:
        print(f"{m_val(nx.from_graph6_bytes(s.encode()))}\t{s}")
