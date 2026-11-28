# Lab: Lean 4 + Mathlib formalizations

Lean `v4.36.0`, Mathlib `v4.36.0`. No `sorry`, no `native_decide`.
Concrete matrix identities are checked by `decide +kernel` over exact
rationals (the kernel evaluates them; no compiled code is trusted).
`#print axioms` for every main theorem gives only
`[propext, Classical.choice, Quot.sound]`.

Mathlib has no Courant-Fischer theorem, no Sylvester law of inertia, no Weyl
inequality and no Cauchy interlacing for `Matrix.IsHermitian.eigenvalues`.
`CazenaveC2.lean` (namespace `Lab.Spectral`) proves the counting forms that
are needed, from the spectral theorem:

- `card_gt_ge` / `card_lt_ge`: if the form of A - cI is positive (negative)
  definite on the column space of an n x m matrix V, then at least m
  eigenvalues are > c (< c);
- `count_gt_of_cert` / `count_lt_of_cert`: the same from a rational
  congruence P (M - cI) P^T = diag(d);
- `card_mono` (Weyl-type monotonicity), `card_gt_submatrix` (Cauchy
  interlacing, counting form).

`InertiaN4.lean` and `AkbariQ.lean` import `CazenaveC2.lean`.

## CazenaveC2.lean (Cazenave Conjecture 2 is false; c* lower bound)

- `G11`: the 11-vertex graph (two diamonds joined by a path with 3 internal
  vertices), given by an explicit adjacency matrix; `G11_connected`.
- `lap_eig_lt`: every eigenvalue of L(G11) is < 463/100 (LDL^T certificate
  `certL`, all pivots negative for L - 463/100 I).
- `adj_two_gt`: at least two eigenvalues of A(G11) are > 263/100 (two integer
  vectors with diagonal positive Gram matrix for A - 263/100 I, `certA`).
- `cazenave_conj2_counterexample : G11.Connected /\ mu1 - 2 < lambda2`, where
  `mu1`, `lambda2` are entries 0 and 1 of Mathlib's sorted (antitone)
  eigenvalue lists `eigenvalues0` (subscript zero in Mathlib) of `G11.lapMatrix R` and `G11.adjMatrix R` (R = reals).
- `cazenave_conj2_false`: the universally quantified conjecture is false.
- `Lab.Cstar.cstar_lower`, `cstar_lower_sorted`: for every connected graph
  with at least 2 vertices, lambda_2(A) + 1 < mu_1(L).

Not formalized: the exhaustive n <= 10 computations, the infinite diamond
family (numerical only), and part (b) of the c* theorem (the family G(t, m)
whose gap tends to 1).

## InertiaN4.lean (reduced graphs with n- = 4)

- `IsReduced`: no isolated vertex, no two distinct vertices with the same
  neighbourhood; `GW5_reduced`, `GR_reduced`.
- `certW5`, `certR`: P A P^T = D exactly, with the D of search/cert.py
  (11 positive, 4 negative entries); `det_PW5`, `det_PR`: det P = 1 (via an
  exact P = L U factorisation, L, U unit triangular).
- `W5_inertia`, `R_inertia`: (#pos, #zero, #neg) eigenvalues of the adjacency
  matrix = (11, 0, 4).

Not formalized: the exhaustive search over 174,353,773 reduced graphs that
shows max n+ = 11 and that W5, R are the only extremal graphs; Sumner's
theorem used by that search.

## AkbariQ.lean (signless Laplacian, m_G[0, d_1] = 3)

- `signless_eig_nonneg`: Q = D + A is positive semidefinite.
- `lemma1 : nu G <= mG G 0 G.maxDegree` for every finite simple graph
  (Lemma 1, m_G[0, d_1] >= nu(G)).
- `nu_submatrix`, `nu_induced`: nu(H) <= nu(G) for induced subgraphs
  (hereditary lemma).
- `Wag_mG`, `WagS_mG`: m_G[0, d_1] = 3 for the Wagner graph V8 and for V8
  minus a spoke (exact certificates; no eigenvalue equals d_1 = 3).

Not formalized: Lemma 3 (all 12,005,168 graphs of order 10 have nu >= 4),
the enumeration of connected graphs of order <= 9, the other 10 graphs of the
list, and therefore the classification theorem itself.

## Build

Add to the `lakefile.toml` of a project that requires Mathlib `v4.36.0`
(see `lakefile-snippet.toml`), put the files in `Lab/`, then
`lake build Lab.CazenaveC2 Lab.InertiaN4 Lab.AkbariQ`.
