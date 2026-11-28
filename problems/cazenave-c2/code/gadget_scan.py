"""Scan gadgets: two copies of a connected graph H (order k), each attached
at vertex r to the ends of a path with P internal vertices.
Computes slack mu_1 - 2 - lambda_2. Deterministic.
Usage: geng -cq k | python gadget_scan.py k P outfile
"""
import sys
import numpy as np
import networkx as nx


def build(H, r, P):
    G = nx.disjoint_union(H, H)
    k = H.number_of_nodes()
    prev = r
    nodes = list(range(2 * k, 2 * k + P))
    G.add_nodes_from(nodes)
    chain = [r] + nodes + [k + r]
    for a, b in zip(chain, chain[1:]):
        G.add_edge(a, b)
    return G


def slack(G):
    A = nx.to_numpy_array(G)
    L = np.diag(A.sum(1)) - A
    la = np.linalg.eigvalsh(A)
    mu = np.linalg.eigvalsh(L)
    return mu[-1] - 2 - la[-2], la[-2], mu[-1]


def main():
    k = int(sys.argv[1]); P = int(sys.argv[2]); out = sys.argv[3]
    res = []
    for line in sys.stdin:
        s = line.strip()
        if not s:
            continue
        H = nx.from_graph6_bytes(s.encode())
        for r in H.nodes():
            sl, l2, m1 = slack(build(H, r, P))
            res.append((sl, s, r, l2, m1))
    res.sort()
    with open(out, "w") as f:
        for sl, s, r, l2, m1 in res[:40]:
            f.write("%s r=%d slack=%.9f lambda2=%.9f mu1=%.9f\n" % (s, r, sl, l2, m1))
    print(open(out).read())


if __name__ == "__main__":
    main()
