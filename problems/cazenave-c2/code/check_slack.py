"""Exhaustive check of lambda_2(A) <= mu_1(L) - 2 over connected graphs.

Reads graph6 lines on stdin (e.g. from `geng -c n`), all of the same order.
Reports min slack = mu_1 - 2 - lambda_2, the extremal graphs (within tol),
and any violation (slack < -1e-9). Deterministic; no randomness.
Usage: geng -cq n | python check_slack.py n outfile
"""
import sys
import numpy as np


def g6_to_adj(lines, n):
    m = len(lines)
    A = np.zeros((m, n, n), dtype=np.float64)
    pairs = [(i, j) for j in range(n) for i in range(j)]
    nb = len(pairs)
    for k, s in enumerate(lines):
        data = s[1:]
        bits = []
        for ch in data:
            v = ord(ch) - 63
            for b in range(5, -1, -1):
                bits.append((v >> b) & 1)
        for t in range(nb):
            if bits[t]:
                i, j = pairs[t]
                A[k, i, j] = 1.0
                A[k, j, i] = 1.0
    return A


def main():
    n = int(sys.argv[1])
    out = sys.argv[2]
    tol = 1e-7
    best = np.inf
    best_graphs = []
    viol = []
    count = 0
    batch = []

    def process(batch):
        nonlocal best, best_graphs, count
        A = g6_to_adj(batch, n)
        D = A.sum(axis=2)
        L = -A.copy()
        idx = np.arange(n)
        L[:, idx, idx] = D
        la = np.linalg.eigvalsh(A)
        mu = np.linalg.eigvalsh(L)
        slack = mu[:, -1] - 2.0 - la[:, -2]
        count += len(batch)
        for k in np.where(slack < -1e-9)[0]:
            viol.append((batch[k], float(slack[k])))
        mn = slack.min()
        if mn < best - tol:
            best = mn
            best_graphs = []
        for k in np.where(slack <= best + tol)[0]:
            best_graphs.append((batch[k], float(slack[k]), float(la[k, -2]), float(mu[k, -1])))

    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        batch.append(line)
        if len(batch) >= 20000:
            process(batch)
            batch = []
    if batch:
        process(batch)
    with open(out, "w") as f:
        f.write("n=%d count=%d min_slack=%.12f violations=%d\n" % (n, count, best, len(viol)))
        for g, s in viol[:100]:
            f.write("VIOL %s %.12f\n" % (g, s))
        for g, s, l2, m1 in best_graphs[:200]:
            f.write("EXT %s slack=%.12f lambda2=%.12f mu1=%.12f\n" % (g, s, l2, m1))
    print(open(out).readline().strip(), "num_extremal=%d" % len(best_graphs))


if __name__ == "__main__":
    main()
