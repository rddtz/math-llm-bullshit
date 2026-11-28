"""Aggregate pdcan part*.stats files of a split run.

Usage: python3 aggregate.py RUNDIR K [K3_ALL_PD_FILE]

Sums counts over parts, checks every part finished ('# done'), prints
per order: PD count, reduced counts by n-, max n+ by n-, and for n- = K
the distribution of n+. If K = 4 and the all_pd file of a complete K = 3
pdgen run is given, also splits reduced n- = 4 counts into connected and
disconnected (a disconnected reduced graph is a disjoint union of
connected reduced graphs with n- >= 1 each, n- adds over components).
ASCII only.
"""
import glob
import re
import sys
from collections import Counter, defaultdict
from itertools import combinations_with_replacement

import networkx as nx


def parse(rundir, K):
    pd = Counter()
    red = defaultdict(Counter)
    mx = defaultdict(lambda: defaultdict(lambda: -1))
    npd = defaultdict(Counter)
    tested = 0
    secs = 0.0
    parts = sorted(glob.glob(rundir + "/part*.stats"))
    for f in parts:
        lines = open(f).read().splitlines()
        assert lines[-1] == "# done", "unfinished part: " + f
        m = re.search(r"children tested: (\d+) ; cpu secs: ([\d.]+)", lines[1])
        tested += int(m.group(1))
        secs += float(m.group(2))
        for ln in lines[3:-1]:
            left, right = ln.split("|")
            nums = re.findall(r"-?\d+", left)
            n, c = int(nums[0]), int(nums[1])
            rb = list(map(int, nums[2:3 + K]))
            mb = list(map(int, nums[3 + K:4 + 2 * K]))
            pd[n] += c
            for j in range(K + 1):
                red[n][j] += rb[j]
                mx[n][j] = max(mx[n][j], mb[j])
            for tok in right.split():
                p, cc = tok.split(":")
                npd[n][int(p)] += int(cc)
    return parts, pd, red, mx, npd, tested, secs


def connected_counts_small(path):
    """connected reduced graphs by (n-, order) from a K=3 all_pd file."""
    conn = defaultdict(Counter)
    for line in open(path):
        g6, n, npl, nmi, r = line.split()
        if r != "1":
            continue
        G = nx.from_graph6_bytes(g6.encode())
        if nx.is_connected(G):
            conn[int(nmi)][int(n)] += 1
    return conn


def multiset_count(cnt_by_order, k):
    """number of multisets of k items drawn from a class counted by order,
    returned as Counter over total order (generating-function product)."""
    items = [(o, c) for o, c in cnt_by_order.items()]
    res = Counter()
    # expand class into labelled list then choose with replacement
    lst = []
    for o, c in items:
        lst += [o] * c
    for combo in combinations_with_replacement(range(len(lst)), k):
        res[sum(lst[i] for i in combo)] += 1
    return res


def disconnected_k4(conn):
    c1, c2, c3 = conn[1], conn[2], conn[3]
    total = Counter()
    # 3 + 1
    for o3, a in c3.items():
        for o1, b in c1.items():
            total[o3 + o1] += a * b
    # 2 + 2 (multiset of size 2 from C(2))
    total.update(multiset_count(c2, 2))
    # 2 + 1 + 1
    m11 = multiset_count(c1, 2)
    for o2, a in c2.items():
        for o, b in m11.items():
            total[o2 + o] += a * b
    # 1 + 1 + 1 + 1
    total.update(multiset_count(c1, 4))
    return total


def main():
    rundir, K = sys.argv[1], int(sys.argv[2])
    parts, pd, red, mx, npd, tested, secs = parse(rundir, K)
    print("parts:", len(parts), "children tested:", tested, "cpu secs: %.0f" % secs)
    disc = None
    if K == 4 and len(sys.argv) > 3:
        conn = connected_counts_small(sys.argv[3])
        disc = disconnected_k4(conn)
    print("n  PD  reduced_by_n-  maxn+_by_n-  [n-=K: n+ distribution]" +
          ("  connected/disconnected(n-=K)" if disc is not None else ""))
    tot = Counter()
    for n in sorted(pd):
        rb = [red[n][j] for j in range(K + 1)]
        mb = [mx[n][j] for j in range(K + 1)]
        dist = " ".join("%d:%d" % (p, c) for p, c in sorted(npd[n].items()))
        extra = ""
        if disc is not None:
            extra = "  %d/%d" % (rb[K] - disc[n], disc[n])
            tot["conn"] += rb[K] - disc[n]
            tot["disc"] += disc[n]
        tot["red"] += rb[K]
        print(n, pd[n], rb, mb, "[" + dist + "]" + extra)
    print("total reduced with n- = %d:" % K, tot["red"], dict(tot))
    gm = max(mx[n][K] for n in pd)
    print("max n+ over reduced graphs with n- = %d: %d" % (K, gm))


if __name__ == "__main__":
    main()
