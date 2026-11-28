/-
Lab/AkbariQ.lean

Akbari-Darougheh-de Lima-Tracina, Problem 2 (arXiv:2605.27405): connected
graphs with m_G[0, d_1] = 3, where Q = D + A is the signless Laplacian,
d_1 the maximum degree and m_G[a, b] the number of eigenvalues of Q in [a, b]
(with multiplicity).

Proved here (no sorry, no native_decide):
* `signless_form_nonneg`: Q is positive semidefinite (all eigenvalues >= 0);
* Lemma 1 (`lemma1`): m_G[0, d_1] >= nu(G), nu(G) = number of nonpositive
  adjacency eigenvalues, for every finite simple graph. Mathlib has no Weyl
  inequality; we use the counting min-max lemma `card_mono` from
  Lab/CazenaveC2.lean, which plays the role of Weyl here;
* Lemma 2, hereditary (`nu_submatrix`, `nu_induced`): nu(H) <= nu(G) for an
  induced subgraph H, via the counting form of Cauchy interlacing
  (`card_gt_submatrix` in Lab/CazenaveC2.lean);
* exact certificates for the Wagner graph V8 (graph6 GCrb`o) and for V8 minus
  a spoke (graph6 GCR`r_): m_G[0, d_1] = 3. The certificates are rational
  congruences P (Q - d_1 I) P^T = D (5 positive and 3 negative pivots) plus a
  positive definite congruence for Q; together they show that exactly 3
  eigenvalues of Q lie in [0, d_1] and none equals d_1.

NOT formalized: Lemma 3 (every graph of order 10 has nu >= 4, a computer
enumeration of 12,005,168 graphs), the enumeration of all connected graphs of
order <= 9, and hence the classification theorem itself. Only 2 of the 12
graphs of the list are certified.
-/
import Lab.CazenaveC2

open Matrix Lab.Spectral

namespace Lab.AkbariQ

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Signless Laplacian Q = D + A. -/
abbrev signlessLap (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  G.degMatrix ℝ + G.adjMatrix ℝ

theorem isHermitian_signlessLap (G : SimpleGraph V) [DecidableRel G.Adj] :
    (signlessLap G).IsHermitian :=
  (G.isHermitian_degMatrix ℝ).add (G.isHermitian_adjMatrix ℝ)

/-- m_G[a, b]: number of eigenvalues of Q in [a, b], with multiplicity. -/
noncomputable def mG (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℝ) : ℕ :=
  Fintype.card {i // a ≤ (isHermitian_signlessLap G).eigenvalues i ∧
    (isHermitian_signlessLap G).eigenvalues i ≤ b}

/-- nu(G): number of nonpositive adjacency eigenvalues, with multiplicity. -/
noncomputable def nu (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Fintype.card {i // (G.isHermitian_adjMatrix ℝ).eigenvalues i ≤ 0}

/-- x^T Q x = (1/2) sum_{i,j adjacent} (x_i + x_j)^2 >= 0. -/
theorem signless_form_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (signlessLap G *ᵥ x) := by
  let a : V → V → ℝ := fun i j => if G.Adj i j then 1 else 0
  have hsym : ∀ i j, a i j = a j i := fun i j => by simp only [a, G.adj_comm]
  have ha : ∀ i j, 0 ≤ a i j := fun i j => by simp only [a]; split_ifs <;> norm_num
  have h1 : x ⬝ᵥ (G.degMatrix ℝ *ᵥ x) = ∑ i, ∑ j, a i j * x i ^ 2 := by
    rw [SimpleGraph.dotProduct_mulVec_degMatrix]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SimpleGraph.degree_eq_sum_if_adj, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [a]; ring
  have h2 : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ i, ∑ j, a i j * (x i * x j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [a, SimpleGraph.adjMatrix_apply]; ring
  have h3 : ∑ i, ∑ j, a i j * x i ^ 2 = ∑ i, ∑ j, a i j * x j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym]
  have h4 : 2 * (x ⬝ᵥ (signlessLap G *ᵥ x)) = ∑ i, ∑ j, a i j * (x i + x j) ^ 2 := by
    rw [signlessLap, add_mulVec, dotProduct_add, h1, h2]
    have e : ∑ i, ∑ j, a i j * (x i + x j) ^ 2 = ∑ i, ∑ j, a i j * x i ^ 2 +
        ∑ i, ∑ j, a i j * x j ^ 2 + 2 * ∑ i, ∑ j, a i j * (x i * x j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e, ← h3]; ring
  have h5 : 0 ≤ ∑ i, ∑ j, a i j * (x i + x j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (ha i j) (sq_nonneg _)
  linarith

theorem signless_eig_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    0 ≤ (isHermitian_signlessLap G).eigenvalues i := by
  have hPSD : (signlessLap G).PosSemidef :=
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_signlessLap G, fun x => by rw [star_trivial]; exact signless_form_nonneg G x⟩
  exact hPSD.eigenvalues_nonneg i

/-- **Lemma 1.** m_G[0, d_1] >= nu(G). -/
theorem lemma1 (G : SimpleGraph V) [DecidableRel G.Adj] : nu G ≤ mG G 0 G.maxDegree := by
  set hQ := isHermitian_signlessLap G
  set hA := G.isHermitian_adjMatrix ℝ
  set d : ℝ := (G.maxDegree : ℝ) with hd
  have hmono : Fintype.card {i // d < hQ.eigenvalues i} ≤
      Fintype.card {i // (0 : ℝ) < hA.eigenvalues i} := by
    refine card_mono hA hQ d 0 (fun x => ?_)
    have hsplit : signlessLap G - d • (1 : Matrix V V ℝ) =
        (G.adjMatrix ℝ - (0 : ℝ) • (1 : Matrix V V ℝ)) +
          (G.degMatrix ℝ - d • (1 : Matrix V V ℝ)) := by
      rw [zero_smul, sub_zero, signlessLap]; abel
    have hc : x ⬝ᵥ ((d • (1 : Matrix V V ℝ)) *ᵥ x) = d * (x ⬝ᵥ x) := by
      simp [smul_mulVec]
    have hD : x ⬝ᵥ ((G.degMatrix ℝ - d • (1 : Matrix V V ℝ)) *ᵥ x) ≤ 0 := by
      rw [sub_mulVec, dotProduct_sub, hc, SimpleGraph.dotProduct_mulVec_degMatrix, dotProduct,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_nonpos
      intro i _
      have hdi : (G.degree i : ℝ) ≤ d := by rw [hd]; exact_mod_cast G.degree_le_maxDegree i
      nlinarith [mul_self_nonneg (x i)]
    rw [hsplit, add_mulVec, dotProduct_add]
    linarith
  have e : Fintype.card {i // 0 ≤ hQ.eigenvalues i ∧ hQ.eigenvalues i ≤ d} =
      Fintype.card {i // hQ.eigenvalues i ≤ d} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨fun h => h.2, fun h => ⟨signless_eig_nonneg G i, h⟩⟩)
  have c1 := card_le_add_card_gt hQ.eigenvalues d
  have c2 := card_le_add_card_gt hA.eigenvalues 0
  unfold mG nu
  rw [e]
  omega

/-- **Lemma 2 (hereditary), matrix form.** Passing to a principal submatrix
does not increase the number of nonpositive eigenvalues. -/
theorem nu_submatrix {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (p : n → Prop) [DecidablePred p]
    (hT : (A.submatrix (Subtype.val : {i // p i} → n) Subtype.val).IsHermitian) :
    Fintype.card {t // hT.eigenvalues t ≤ 0} ≤ Fintype.card {i // hA.eigenvalues i ≤ 0} := by
  have h := card_gt_submatrix hA p hT 0
  have c1 := card_le_add_card_gt hA.eigenvalues 0
  have c2 := card_le_add_card_gt hT.eigenvalues 0
  have c3 := Fintype.card_subtype_compl p
  have c4 := Fintype.card_subtype_le p
  omega

theorem card_eig_congr {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) (q : ℝ → Prop) [DecidablePred q] :
    Fintype.card {i // q (hA.eigenvalues i)} = Fintype.card {i // q (hB.eigenvalues i)} := by
  subst h; rfl

/-- **Lemma 2 (hereditary), graph form.** If H is the subgraph of G induced on
the vertices satisfying p, then nu(H) <= nu(G). -/
theorem nu_induced (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Prop) [DecidablePred p]
    (H : SimpleGraph {v // p v}) [DecidableRel H.Adj]
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u.val v.val) : nu H ≤ nu G := by
  have hM : H.adjMatrix ℝ = (G.adjMatrix ℝ).submatrix Subtype.val Subtype.val := by
    ext u v
    simp only [SimpleGraph.adjMatrix_apply, submatrix_apply]
    exact if_congr (hH u v) rfl rfl
  have hT : ((G.adjMatrix ℝ).submatrix (Subtype.val : {v // p v} → V) Subtype.val).IsHermitian :=
    hM ▸ H.isHermitian_adjMatrix ℝ
  unfold nu
  rw [card_eig_congr hM (H.isHermitian_adjMatrix ℝ) hT (fun t => t ≤ 0)]
  exact nu_submatrix (G.isHermitian_adjMatrix ℝ) p hT

/-- The rows of P selected by f. -/
def rowsOf {n m m' : Type*} (P : Matrix m n ℚ) (f : m' → m) : Matrix m' n ℚ :=
  Matrix.of fun i k => P (f i) k


/-- Signless Laplacian of a graph given by a rational adjacency matrix. -/
theorem signlessLap_toGraph {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℚ}
    (h : A.IsAdjMatrix) :
    signlessLap h.toGraph = (diagonal (fun i => ∑ j, A i j) + A).map (Rat.cast : ℚ → ℝ) := by
  rw [signlessLap, degMatrix_toGraph, adjMatrix_toGraph, Matrix.map_add _ (fun a b => by simp)]

/-- Generic conclusion for a concrete 8-vertex graph with maximum degree 3. -/
theorem mG_eq_three {A : Matrix (Fin 8) (Fin 8) ℚ} (h : A.IsAdjMatrix)
    (hdeg : h.toGraph.maxDegree = 3)
    (P : Matrix (Fin 8) (Fin 8) ℚ) (d : Fin 8 → ℚ) (fp : Fin 5 → Fin 8) (fn : Fin 3 → Fin 8)
    (cp : rowsOf P fp * ((diagonal (fun i => ∑ j, A i j) + A) -
      (3 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ)) * (rowsOf P fp)ᵀ = diagonal (d ∘ fp))
    (hdp : ∀ j, 0 < d (fp j))
    (cn : rowsOf P fn * ((diagonal (fun i => ∑ j, A i j) + A) -
      (3 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ)) * (rowsOf P fn)ᵀ = diagonal (d ∘ fn))
    (hdn : ∀ j, d (fn j) < 0) :
    mG h.toGraph 0 h.toGraph.maxDegree = 3 := by
  set hQ := isHermitian_signlessLap h.toGraph
  have hp := count_gt_of_cert hQ _ (signlessLap_toGraph h) 3 _ _ cp hdp
  have hn := count_lt_of_cert hQ _ (signlessLap_toGraph h) 3 _ _ cn hdn
  simp only [Fintype.card_fin, Rat.cast_ofNat] at hp hn
  unfold mG
  rw [hdeg, Nat.cast_ofNat]
  have e : Fintype.card {i // 0 ≤ hQ.eigenvalues i ∧ hQ.eigenvalues i ≤ 3} =
      Fintype.card {i // hQ.eigenvalues i ≤ 3} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨fun h => h.2, fun h => ⟨signless_eig_nonneg _ i, h⟩⟩)
  rw [e]
  have c1 := card_le_add_card_gt hQ.eigenvalues 3
  have c2 := Fintype.card_subtype_mono (fun i => hQ.eigenvalues i < 3)
    (fun i => hQ.eigenvalues i ≤ 3) (fun i hi => le_of_lt hi)
  simp only [Fintype.card_fin] at c1
  omega

theorem maxDegree_toGraph {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℚ}
    (h : A.IsAdjMatrix) (k : ℕ) (hle : ∀ i, ∑ j, A i j ≤ k) (v : n) (hv : ∑ j, A v j = k) :
    h.toGraph.maxDegree = k := by
  apply le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro i
    have := degree_toGraph h i
    have h2 := hle i
    rw [← this] at h2
    exact_mod_cast h2
  · have := degree_toGraph h v
    rw [hv] at this
    have e : h.toGraph.degree v = k := by exact_mod_cast this
    rw [← e]
    exact SimpleGraph.degree_le_maxDegree _ v

/-! ## Wag -/

/-- Adjacency matrix of the Wagner graph V8 (Moebius ladder, circulant C8(1,4)), graph6 GCrb`o. -/
def AWag : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 0, 0, 1, 1, 1, 0, 0;
    0, 0, 0, 0, 1, 1, 1, 0;
    0, 0, 0, 0, 0, 1, 1, 1;
    1, 0, 0, 0, 0, 0, 1, 1;
    1, 1, 0, 0, 0, 0, 0, 1;
    1, 1, 1, 0, 0, 0, 0, 0;
    0, 1, 1, 1, 0, 0, 0, 0;
    0, 0, 1, 1, 1, 0, 0, 0]

/-- Congruence matrix for Q - 3 I. -/
def PWag : Matrix (Fin 8) (Fin 8) ℚ :=
  !![1, 0, 0, 1, 0, 0, 0, 0;
    (-1/2), 1, 0, (-1/2), 1, 0, 0, 0;
    (-1/3), (-1/3), 1, (-1/3), (-1/3), 1, 0, 0;
    (-3/4), (1/4), (1/4), (1/4), (1/4), (1/4), 0, 0;
    0, (-2/3), (1/3), (-2/3), (1/3), (1/3), 0, 0;
    0, 0, (-1/2), 0, (-1/2), (1/2), 0, 0;
    -1, 1, 0, 1, 0, -1, 1, 0;
    (-1/2), (-1/2), 1, (-1/2), 1, (-1/2), (-1/2), 1]

/-- Pivots: 5 positive, 3 negative. -/
def DWag : Fin 8 → ℚ :=
  ![(2/1), (3/2), (4/3), (-3/4), (-2/3), (-1/2), (2/1), (3/2)]

theorem AWag_01 : ∀ i j : Fin 8, AWag i j = 0 ∨ AWag i j = 1 := by
  have h : ∀ i j : Fin 8, (AWag i j = 0 ∨ AWag i j = 1 : Bool) := by decide +kernel
  exact fun i j => of_decide_eq_true (h i j)
theorem AWag_symm : AWagᵀ = AWag := by decide +kernel
theorem AWag_diag : ∀ i : Fin 8, AWag i i = 0 := by decide +kernel

theorem AWag_isAdj : AWag.IsAdjMatrix where
  zero_or_one := AWag_01
  symm := AWag_symm
  apply_diag := AWag_diag

abbrev GWag : SimpleGraph (Fin 8) := AWag_isAdj.toGraph

theorem GWag_maxDegree : GWag.maxDegree = 3 :=
  maxDegree_toGraph AWag_isAdj 3 (by decide +kernel) 1 (by decide +kernel)

/-- Rows of PWag with positive pivot. -/
def posWag : Fin 5 → Fin 8 := ![0, 1, 2, 6, 7]

/-- Rows of PWag with negative pivot. -/
def negWag : Fin 3 → Fin 8 := ![3, 4, 5]

/-- Congruence certificate for Q - 3 I. -/
theorem certWag : PWag * ((diagonal (fun i => ∑ j, AWag i j) + AWag) -
    (3 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ)) * PWagᵀ = diagonal DWag := by decide +kernel

/-- **m_G[0, d_1] = 3 for Wag.** -/
theorem Wag_mG : mG GWag 0 GWag.maxDegree = 3 :=
  mG_eq_three AWag_isAdj GWag_maxDegree PWag DWag posWag negWag
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## WagS -/

/-- Adjacency matrix of the Wagner graph minus a spoke, graph6 GCR`r_. -/
def AWagS : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 0, 0, 1, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 1, 0, 1;
    0, 0, 0, 0, 0, 1, 1, 1;
    1, 0, 0, 0, 0, 0, 1, 1;
    0, 1, 0, 0, 0, 0, 1, 0;
    1, 1, 1, 0, 0, 0, 0, 0;
    0, 0, 1, 1, 1, 0, 0, 0;
    0, 1, 1, 1, 0, 0, 0, 0]

/-- Congruence matrix for Q - 3 I. -/
def PWagS : Matrix (Fin 8) (Fin 8) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 1, 0, 0, 0;
    1, -1, 1, 0, -1, 1, 0, 0;
    (1/2), (1/2), (-1/2), 1, (1/2), (-1/2), 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, -1, 0, -1, -1, 1, 0, 0;
    -1, 0, 1, 0, 1, -1, 1, 0;
    (-1/2), 0, (1/2), 0, (-1/2), (-1/2), (-1/2), 1]

/-- Pivots: 5 positive, 3 negative. -/
def DWagS : Fin 8 → ℚ :=
  ![(-1/1), (1/1), (2/1), (1/2), (-1/1), (-1/1), (2/1), (1/2)]

theorem AWagS_01 : ∀ i j : Fin 8, AWagS i j = 0 ∨ AWagS i j = 1 := by
  have h : ∀ i j : Fin 8, (AWagS i j = 0 ∨ AWagS i j = 1 : Bool) := by decide +kernel
  exact fun i j => of_decide_eq_true (h i j)
theorem AWagS_symm : AWagSᵀ = AWagS := by decide +kernel
theorem AWagS_diag : ∀ i : Fin 8, AWagS i i = 0 := by decide +kernel

theorem AWagS_isAdj : AWagS.IsAdjMatrix where
  zero_or_one := AWagS_01
  symm := AWagS_symm
  apply_diag := AWagS_diag

abbrev GWagS : SimpleGraph (Fin 8) := AWagS_isAdj.toGraph

theorem GWagS_maxDegree : GWagS.maxDegree = 3 :=
  maxDegree_toGraph AWagS_isAdj 3 (by decide +kernel) 1 (by decide +kernel)

/-- Rows of PWagS with positive pivot. -/
def posWagS : Fin 5 → Fin 8 := ![1, 2, 3, 6, 7]

/-- Rows of PWagS with negative pivot. -/
def negWagS : Fin 3 → Fin 8 := ![0, 4, 5]

/-- Congruence certificate for Q - 3 I. -/
theorem certWagS : PWagS * ((diagonal (fun i => ∑ j, AWagS i j) + AWagS) -
    (3 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ)) * PWagSᵀ = diagonal DWagS := by decide +kernel

/-- **m_G[0, d_1] = 3 for WagS.** -/
theorem WagS_mG : mG GWagS 0 GWagS.maxDegree = 3 :=
  mG_eq_three AWagS_isAdj GWagS_maxDegree PWagS DWagS posWagS negWagS
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Lab.AkbariQ
