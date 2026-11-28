"""Describe graphs given as graph6 lines (first token per line).

Usage: python3 describe.py FILE

For each graph: order, size, degree sequence, connectivity, diameter,
clique number, independence number, exact inertia (cert.congruence_diag
verified), reducedness, and isomorphism with W5 and W5 - a1 (Chen-Li).
Also reports which graphs are induced subgraphs of others in the list.
ASCII only.
"""
import itertools
import sys

import networkx as nx
from networkx.algorithms import isomorphism

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from cert import certify  # noqa: E402


def wk(k):
    G = nx.Graph()
    A = [("a", i) for i in range(k)]
    Bs = [("b", S) for S in itertools.combinations(range(k), 2)]
    G.add_nodes_from(A + Bs)
    G.add_edges_from(itertools.combinations(A, 2))
    for (_, S), (_, T) in itertools.combinations(Bs, 2):
        if not set(S) & set(T):
            G.add_edge(("b", S), ("b", T))
    for i in range(k):
        for S in itertools.combinations(range(k), 2):
            if i in S:
                G.add_edge(("a", i), ("b", S))
    return G


def reduced(G):
    nb = [frozenset(G[v]) for v in G]
    return all(len(s) > 0 for s in nb) and len(set(nb)) == len(nb)


def main(path):
    gs = [ln.split()[0] for ln in open(path) if ln.strip()]
    W5 = wk(5)
    W5a = W5.copy()
    W5a.remove_node(("a", 0))
    graphs = [nx.from_graph6_bytes(s.encode()) for s in gs]
    for s, G in zip(gs, graphs):
        print("=" * 60)
        certify(s)
        degs = sorted((d for _, d in G.degree()), reverse=True)
        print("  degrees:", degs)
        print("  connected:", nx.is_connected(G), "reduced:", reduced(G))
        if nx.is_connected(G):
            print("  diameter:", nx.diameter(G))
        print("  clique number:", max(len(c) for c in nx.find_cliques(G)))
        print("  independence number:",
              max(len(c) for c in nx.find_cliques(nx.complement(G))))
        print("  iso W5:", nx.is_isomorphic(G, W5), " iso W5-a1:", nx.is_isomorphic(G, W5a))
    for i, G in enumerate(graphs):
        for j, H in enumerate(graphs):
            if i != j and H.number_of_nodes() < G.number_of_nodes():
                gm = isomorphism.GraphMatcher(G, H)
                if gm.subgraph_is_isomorphic():
                    print("graph %d contains graph %d as induced subgraph" % (i, j))


if __name__ == "__main__":
    main(sys.argv[1])
