# Cazenave Conjecture 2 (#20829): REFUTED -- 2026-11-27

## Statement (exact, from source)

Source: T. Cazenave, "Lemmas and Conjectures in Spectral Graph Theory",
arXiv:2611.03879v1 (submitted 2026-11-02), Section 1 and Section 7, p. 10.
Retrieved 2026-11-27.

- Graphs: simple, undirected, connected, n >= 2.
- A adjacency, eigenvalues lambda_1 >= ... >= lambda_n (with multiplicity).
- L = D - A, eigenvalues mu_1 >= ... >= mu_n = 0.
- Conjecture 2: lambda_2 <= mu_1 - 2.
- Source testing (p. 10): all connected graphs with at most 9 vertices,
  structured families up to n = 2000, closed-form families up to 1e15.

## Prior status (Step 0)

- arXiv lists only v1; no comments field.
- the-omega-institute/trureturing issue #26790 (read-only): terminal status
  "unresolved" (operational timeout), no proof, no counterexample.
- Web search: no settlement found.

## Counterexample G11 (n = 11, m = 14)

Two diamonds (K4 minus an edge) joined, at a degree-2 vertex of each, by a
path with 3 internal vertices:

    a0-a2, a0-a3, a1-a2, a1-a3, a2-a3
    b0-b2, b0-b3, b1-b2, b1-b3, b2-b3
    a1-p1, p1-p2, p2-p3, p3-b1

graph6: `Jz?GWKO?GA_` (canonical form from geng: `J?`CQGoiAg?`).
Degrees: 2,3,3,3 | 2,3,3,3 | 2,2,2.

Exact characteristic polynomials (sympy):

    det(xI - A) = x (x+1)^2 (x+2) (x^3 - 3x^2 - x + 5) (x^4 - x^3 - 5x^2 + x + 2)
    det(xI - L) = x (x-4)^2 (x^2 - 7x + 11) (x^2 - 4x + 2) (x^4 - 9x^3 + 25x^2 - 22x + 2)

- lambda_2 = largest root of x^4 - x^3 - 5x^2 + x + 2 = 2.641186476193...
  (lambda_1 is the largest root of the cubic, the symmetric part.)
- mu_1 = (7 + sqrt 5)/2 = 4.618033988749...
- mu_1 - 2 - lambda_2 = -0.023152487443... < 0.

Rational certificate (exact Fractions, Sylvester inertia via LDL^T), c = 263/100:
- A - cI has inertia (2 pos, 9 neg)  => lambda_2 > 2.63;
- (c+2)I - L has inertia (11 pos, 0) => mu_1 < 4.63;
- so lambda_2 > 2.63 > mu_1 - 2.

Script: `code/certify_counterexample.py`; output:
`outputs/certificate_G11_2026-11-27.txt`.

## Exhaustive computation (float64 eigvalsh, nauty geng 2.9.3)

Script `code/check_slack.py`, outputs `outputs/slack_n*_2026-11-27.txt`.

| n | connected graphs | min slack mu_1 - 2 - lambda_2 | extremal |
|---|---|---|---|
| 4 | 6 | 0.796180 | P4 |
| 5 | 21 | 0.618034 | P5 |
| 6 | 112 | 0.485071 | P6 |
| 7 | 853 | 0.387724 | P7 |
| 8 | 11117 | 0.228016 | two triangles + path (3 edges) |
| 9 | 261080 | 0.132689 | two triangles + path (4 edges) |
| 10 | 11716571 | 0.037408 (no violation) | two diamonds + path (2 internal vertices) |
| 11 (Delta <= 3 only) | 5524 | -0.023152 | G11, the unique violator |

## Infinite family

Script `code/gadget_scan.py`: two copies of a gadget H attached at vertex r to
the ends of a path with P internal vertices (outputs
`outputs/gadget_k*_P30_2026-11-27.txt`). With P = 30:

- H = triangle: slack -> 0+ (lambda_2 -> sqrt 5, mu_1 -> 2 + sqrt 5).
- H = K4: slack ~ 0 (1e-10).
- H = K4 - e (diamond), r of degree 2: slack -> -0.0774 (violation for P >= 3).
- H = K5 - e: slack -> -0.1324 (violation for P >= 2, n >= 12).
- H = K6 - e: slack -> -0.1690 (violation for P >= 1, n >= 13).

Diamond family, P = 3..200 (n = 11..208): every member violates (max slack
-0.023152 at P = 3; float64, `outputs/diamond_family_P3to200_2026-11-27.txt`).
Only G11 is certified exactly; the rest is numerical evidence.

## Partial positive results checked (not needed now, kept for the record)

- Interlacing: lambda_2(G) <= lambda_1(G - v) <= Delta(G - v) <= d_(2).
- With mu_1 >= Delta + 1 this settles Delta > d_(2).
- If Delta = n - 1 then mu_1 = n and lambda_1(G - v) <= n - 2, settling it.
- The family above shows the case Delta = d_(2) < n - 1 cannot be closed.

## Independent verification (fresh subagent, 2026-11-27)

Given only the statement and the edge list; wrote its own code (scratchpad,
not in repo). Results: simple, connected, n = 11, m = 14; same factored
characteristic polynomials; exact root isolation puts lambda_2 in
[2.64118647619329, 2.64118647619350] (simple root of the quartic) and mu_1 in
[4.6180339887496, 4.6180339887505] (root of x^2 - 7x + 11); same LDL^T
inertia certificate at c = 263/100. Hand check: by the reflection swapping the
diamonds, lambda_2 is the top eigenvalue of the antisymmetric block (diamond
plus pendant p1, p2 = 0), char. poly (x+1)(x^4 - x^3 - 5x^2 + x + 2).
Test vectors x = (3,4,4,4, 3,4,4,4, 2,1,2), y = (-3,-4,-4,-4, 3,4,4,4, -1,0,1)
(order a0..a3, b0..b3, p1..p3) are orthogonal with x^T A y = 0, R(x) = 8/3,
R(y) = 76/29, so lambda_2 >= 76/29 by Courant-Fischer. No problem found.

## Minimality

No violation among all 11,716,571 connected graphs on 10 vertices (min slack
0.0374 > 0, so float64 error is irrelevant). Hence 11 is the minimum order of
a counterexample, and G11 is the only one with max degree <= 3 at n = 11.
