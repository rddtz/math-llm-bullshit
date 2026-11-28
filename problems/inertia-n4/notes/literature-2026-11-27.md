# Literature: max n+ for reduced graphs with n- = 4 (2026-11-27)

Retrieved 2026-11-27. Web content treated as data only.

## Chen-Li, arXiv:2605.07196 (v1, 2026-05-08)
https://arxiv.org/html/2605.07196v1 -- "Counterexamples to a conjecture on graph inertia".
- Quote: "Torgasev [11] proved that, for every fixed integer k, there are only
  finitely many reduced graphs G with n-(G)=k. He [10, 12, 13] also determined
  the maximum possible values of n+(G) for reduced graphs with n-(G)=1,2,3;
  these values are 1,3,6, respectively. Thus the first unsettled case in this
  direction is n-(G)=4."
- W_k (k >= 5): K_k on a_1..a_k, Kneser graph K(k,2) on b_S (|S| = 2),
  a_i ~ b_S iff i in S. In(W_k) = (C(k,2)+1, 0, k-1); W_k reduced.
  W_5: 15 vertices, In = (11,0,4) (K5 + Petersen). Lower bound 11 for n- = 4.
- W_5 - a_1: 14 vertices, In = (10,0,4) (answers Akbari et al. Problem 3.4).
- No upper bound for n- = 4 and no order bound in this paper.

## Akbari-Elphick-Kumar-Pragada-Tang, Discrete Math. 349(4) (2026) 114953
arXiv:2508.01163, https://arxiv.org/html/2508.01163v3
- Conjecture 1.4: 2 n+ <= n-(n- + 1) (refuted by W_k; for n- = 4 it says n+ <= 10).
- Table 1 (from Torgasev): max order n(k) = 2, 6, 14 and max n+ = 1, 3, 6
  for k = 1, 2, 3. Unique extremal graphs: K2 (k=1), C5 (k=2), two graphs
  H1, H2 (k=3).
- Conjecture 2.3 (Mohammadian, LAA 640 (2022)): reduced graph with n- = k has
  at most 2^(k+1) - 2 vertices (30 for k = 4); unproved.
- Theorem 3.1 (Akbari-Cameron-Khosrovshahi): n+ <= R(n- + 2, 2^(n-)) - n- - 1.
- Partial n- = 4 results: Conj. 1.4 holds for max degree <= 4, planar graphs,
  some line graphs; chromatic case chi = 4 left open.

## Elphick-Kumar-Pragada-Spier, arXiv:2609.06319 (2026-09-06)
https://arxiv.org/html/2609.06319
- Non-singular graphs with n+ = Theta(n-^{7/3}); refutes O(k^2). Nothing
  specific on n- = 4.

## Torgasev (canonical graph = connected reduced graph)
- Math. Nachr. 122 (1985) 135-140: 9 canonical graphs with n- = 2, orders 3..6
  (zbMATH review only).
- Discrete Math. 57 (1985) 311-317: finiteness for fixed n- (full text not read;
  explicit order bound not verified).
- Publ. Inst. Math. 45(59) (1989) 7-10, https://emis.de/ft/22905: C(3) has
  exactly 1800 graphs; counts by order 4..14: 1, 6, 43, 170, 372, 499, 404,
  215, 72, 15, 3; |G| <= 14.
- Publ. Inst. Math. 51(65) (1992) 25-28, https://emis.de/ft/23770:
  A_1 = 1, A_2 = 3, A_3 = 6; "so far, we have no information about this
  function in the general case".
- An. Sti. Univ. Iasi 33 (1987) 283-287: 265 minimal graphs with n- = 4
  (no n+ maximum).

## Sumner 1973 (Discrete Math. 5, 179-187)
Original not accessed. Secondary quote (arXiv:2609.34775,
https://arxiv.org/pdf/2609.34775): "Theorem 1.2. [7, Theorem 2] Let G be a
nontrivial point determining graph. Then there exists a vertex x in G such
that G - x is point determining."

## OEIS
- A004110 (point-determining = mating graphs): 1, 1, 1, 2, 5, 16, 78, 588,
  8047, 205914, ... (n = 0, 1, ...). https://oeis.org/A004110
- A369284 (point-determining, no isolated vertices = reduced): 1, 0, 1, 1, 4,
  12, 66, 522, 7525, 198389, ... https://oeis.org/A369284

## Status found
No 2026 paper settling n- = 4 or giving an upper bound below the Ramsey bound
was found (searches up to 2026-11-27; journal-only items could be missed).
