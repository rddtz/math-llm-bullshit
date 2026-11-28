/-
Lab/CazenaveC2.lean

Refutation of Cazenave's Conjecture 2 (arXiv:2611.03879, Sec. 7):
"lambda_2(A) <= mu_1(L) - 2 for every connected graph".

Counterexample G11 (n = 11, m = 14): two diamonds (K4 minus an edge) joined,
at a degree-2 vertex of each, by a path with 3 internal vertices.
Vertex order: a0 a1 a2 a3 b0 b1 b2 b3 p1 p2 p3 (indices 0..10).

What is proved here (no sorry, no native_decide):
* (a) every eigenvalue of L(G11) is < 463/100, from an exact rational LDL^T
      certificate PL * (L - 463/100 I) * PL^T = DL with all DL < 0
      (checked by `decide +kernel` over Q);
* (b) at least two eigenvalues (with multiplicity) of A(G11) are > 263/100,
      from two explicit integer vectors x, y with a diagonal positive 2x2 Gram
      matrix of A - 263/100 I;
* the bridge from (a), (b) to the spectrum is a self-contained min-max
      argument (Mathlib has no Courant-Fischer theorem): see `Lab.Spectral`.
* final statement in terms of Mathlib's sorted eigenvalues
      `IsHermitian.eigenvalues0` [subscript zero in Mathlib] (antitone,
      index 0 = largest):
      mu_1(L) - 2 < lambda_2(A), and G11 is connected.

Lower bound of the c* theorem (namespace Lab.Cstar, `cstar_lower`,
`cstar_lower_sorted`): for every connected graph on n >= 2 vertices,
mu_1(L) - lambda_2(A) > 1. Proof: v of maximum degree D; all adjacency
eigenvalues are <= D; the Grone-Merris test vector gives mu_1 > D + 1 when a
vertex at distance 2 from v exists; otherwise v is adjacent to all other
vertices, mu_1 >= D + 1 = n and interlacing with G - v gives lambda_2 <= n - 2.
NOT formalized: part (b) of the c* theorem (the family G(t, m) approaching 1).

The file also contains generic spectral lemmas (namespace Lab.Spectral)
reused by Lab/InertiaN4.lean and Lab/AkbariQ.lean.
-/
import Mathlib

open Matrix

namespace Lab.Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Generic spectral lemmas (real symmetric matrices) -/

/-- The orthogonal matrix whose columns are Mathlib's chosen eigenvectors. -/
noncomputable abbrev U {A : Matrix n n ℝ} (hA : A.IsHermitian) : Matrix n n ℝ :=
  (hA.eigenvectorUnitary : Matrix n n ℝ)

theorem U_mul_transpose {A : Matrix n n ℝ} (hA : A.IsHermitian) : U hA * (U hA)ᵀ = 1 := by
  have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

theorem transpose_mul_U {A : Matrix n n ℝ} (hA : A.IsHermitian) : (U hA)ᵀ * U hA = 1 := by
  have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

/-- Real spectral theorem: A = U diag(lambda) U^T. -/
theorem spec_real {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A = U hA * diagonal hA.eigenvalues * (U hA)ᵀ := by
  conv_lhs => rw [hA.spectral_theorem]
  simp [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

/-- Quadratic form in eigen-coordinates:
z^T (A - c I) z = sum_i (lambda_i - c) w_i^2 with w = U^T z. -/
theorem quad_eq {A : Matrix n n ℝ} (hA : A.IsHermitian) (c : ℝ) (z : n → ℝ) :
    z ⬝ᵥ ((A - c • (1 : Matrix n n ℝ)) *ᵥ z) =
      ∑ i, (hA.eigenvalues i - c) * ((U hA)ᵀ *ᵥ z) i ^ 2 := by
  set w := (U hA)ᵀ *ᵥ z with hw
  have h1 : z ⬝ᵥ (A *ᵥ z) = ∑ i, hA.eigenvalues i * w i ^ 2 := by
    conv_lhs => rw [spec_real hA]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← hw]
    simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]
  have h2 : z ⬝ᵥ z = ∑ i, w i ^ 2 := by
    calc z ⬝ᵥ z = z ⬝ᵥ ((U hA * (U hA)ᵀ) *ᵥ z) := by rw [U_mul_transpose, one_mulVec]
    _ = w ⬝ᵥ w := by rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    _ = ∑ i, w i ^ 2 := by simp [dotProduct, sq]
  have h3 : z ⬝ᵥ ((c • (1 : Matrix n n ℝ)) *ᵥ z) = c * (z ⬝ᵥ z) := by
    simp [smul_mulVec]
  rw [sub_mulVec, dotProduct_sub, h3, h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1; ext i; ring

theorem exists_ne_zero_mulVec_eq_zero {m k : Type*} [Fintype m] [Fintype k]
    (B : Matrix k m ℝ) (h : Fintype.card k < Fintype.card m) :
    ∃ y : m → ℝ, y ≠ 0 ∧ B *ᵥ y = 0 := by
  have := LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.mulVecLin B) (by simpa using h)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  exact ⟨y, hy0, by simpa using hy⟩

/-- Min-max, counting form: if the form of A - cI is positive definite on the
column space of V (n x m), then at least m eigenvalues of A are > c. -/
theorem card_gt_ge {m : Type*} [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHermitian) (c : ℝ)
    (V : Matrix n m ℝ)
    (hV : ∀ y : m → ℝ, y ≠ 0 → 0 < (V *ᵥ y) ⬝ᵥ ((A - c • (1 : Matrix n n ℝ)) *ᵥ (V *ᵥ y))) :
    Fintype.card m ≤ Fintype.card {i // c < hA.eigenvalues i} := by
  by_contra hlt
  push Not at hlt
  obtain ⟨y, hy0, hy⟩ := exists_ne_zero_mulVec_eq_zero
    (((U hA)ᵀ * V).submatrix (Subtype.val : {i // c < hA.eigenvalues i} → n) id) hlt
  have hpos := hV y hy0
  rw [quad_eq hA c] at hpos
  have hle : ∑ i, (hA.eigenvalues i - c) * ((U hA)ᵀ *ᵥ (V *ᵥ y)) i ^ 2 ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : c < hA.eigenvalues i
    · have h' : (((U hA)ᵀ * V) *ᵥ y) i = 0 := congrFun hy ⟨i, hi⟩
      rw [← mulVec_mulVec] at h'
      simp [h']
    · push Not at hi
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Min-max, counting form, negative side. -/
theorem card_lt_ge {m : Type*} [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHermitian) (c : ℝ)
    (V : Matrix n m ℝ)
    (hV : ∀ y : m → ℝ, y ≠ 0 → (V *ᵥ y) ⬝ᵥ ((A - c • (1 : Matrix n n ℝ)) *ᵥ (V *ᵥ y)) < 0) :
    Fintype.card m ≤ Fintype.card {i // hA.eigenvalues i < c} := by
  by_contra hlt
  push Not at hlt
  obtain ⟨y, hy0, hy⟩ := exists_ne_zero_mulVec_eq_zero
    (((U hA)ᵀ * V).submatrix (Subtype.val : {i // hA.eigenvalues i < c} → n) id) hlt
  have hneg := hV y hy0
  rw [quad_eq hA c] at hneg
  have hge : 0 ≤ ∑ i, (hA.eigenvalues i - c) * ((U hA)ᵀ *ᵥ (V *ᵥ y)) i ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : hA.eigenvalues i < c
    · have h' : (((U hA)ᵀ * V) *ᵥ y) i = 0 := congrFun hy ⟨i, hi⟩
      rw [← mulVec_mulVec] at h'
      simp [h']
    · push Not at hi
      exact mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- If every eigenvalue index is in a set of full cardinality, it holds everywhere. -/
theorem forall_of_card_ge (p : n → Prop) [DecidablePred p]
    (h : Fintype.card n ≤ Fintype.card {i // p i}) : ∀ i, p i := by
  intro i
  by_contra hi
  have := Fintype.card_subtype_lt (p := p) hi
  omega

theorem card_le_add_card_gt (f : n → ℝ) (c : ℝ) :
    Fintype.card {i // f i ≤ c} + Fintype.card {i // c < f i} = Fintype.card n := by
  rw [← Fintype.card_sum]
  exact Fintype.card_congr ((Equiv.sumCongr (Equiv.refl _)
    (Equiv.subtypeEquivRight fun i => not_le.symm)).trans (Equiv.sumCompl _))

/-! ### Embedding of a subtype and the top eigenspace -/

/-- The 0/1 matrix embedding coordinates indexed by a subtype into all coordinates. -/
def emb (p : n → Prop) [DecidablePred p] : Matrix n {i // p i} ℝ :=
  Matrix.of fun i s => if i = s.val then 1 else 0

theorem emb_mulVec_val (p : n → Prop) [DecidablePred p] (y : {i // p i} → ℝ)
    (s : {i // p i}) : (emb p *ᵥ y) s.val = y s := by
  simp only [emb, mulVec, dotProduct, of_apply]
  rw [Finset.sum_eq_single s (fun t _ ht => by
    rw [if_neg (fun h => ht (Subtype.ext h).symm)]; ring) (by simp)]
  simp

theorem emb_mulVec_of_not (p : n → Prop) [DecidablePred p] (y : {i // p i} → ℝ)
    (i : n) (hi : ¬ p i) : (emb p *ᵥ y) i = 0 := by
  simp only [emb, mulVec, dotProduct, of_apply]
  apply Finset.sum_eq_zero
  intro t _
  rw [if_neg (fun h : i = t.val => hi (h ▸ t.2))]; ring

/-- The form of B - cI is positive definite on the span of the eigenvectors
of B with eigenvalue > c. -/
theorem form_pos_top {B : Matrix n n ℝ} (hB : B.IsHermitian) (c : ℝ)
    (y : {i // c < hB.eigenvalues i} → ℝ) (hy : y ≠ 0) :
    0 < ((U hB * emb (fun i => c < hB.eigenvalues i)) *ᵥ y) ⬝ᵥ
      ((B - c • (1 : Matrix n n ℝ)) *ᵥ ((U hB * emb (fun i => c < hB.eigenvalues i)) *ᵥ y)) := by
  rw [quad_eq hB c]
  have hw : (U hB)ᵀ *ᵥ ((U hB * emb (fun i => c < hB.eigenvalues i)) *ᵥ y) =
      emb (fun i => c < hB.eigenvalues i) *ᵥ y := by
    rw [← mulVec_mulVec, mulVec_mulVec, transpose_mul_U, one_mulVec]
  rw [hw]
  obtain ⟨s, hs⟩ : ∃ s, y s ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (funext h)
  have hnn : ∀ i ∈ (Finset.univ : Finset n), 0 ≤ (hB.eigenvalues i - c) *
      (emb (fun i => c < hB.eigenvalues i) *ᵥ y) i ^ 2 := by
    intro i _
    by_cases hi : c < hB.eigenvalues i
    · exact mul_nonneg (by linarith) (sq_nonneg _)
    · rw [emb_mulVec_of_not (fun i => c < hB.eigenvalues i) y i hi]; simp
  have hs2 : c < hB.eigenvalues s.val := s.2
  have hpos : 0 < (hB.eigenvalues s.val - c) *
      (emb (fun i => c < hB.eigenvalues i) *ᵥ y) s.val ^ 2 := by
    rw [emb_mulVec_val]
    exact mul_pos (by linarith) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs)))
  exact Finset.sum_pos' hnn ⟨s.val, Finset.mem_univ _, hpos⟩

/-- Monotonicity (a consequence of Weyl / min-max): if the form of B - cI is
pointwise <= the form of A - c'I, then #{lambda(B) > c} <= #{lambda(A) > c'}. -/
theorem card_mono {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (c c' : ℝ)
    (h : ∀ x : n → ℝ, x ⬝ᵥ ((B - c • (1 : Matrix n n ℝ)) *ᵥ x) ≤
      x ⬝ᵥ ((A - c' • (1 : Matrix n n ℝ)) *ᵥ x)) :
    Fintype.card {i // c < hB.eigenvalues i} ≤ Fintype.card {i // c' < hA.eigenvalues i} :=
  card_gt_ge hA c' _ (fun y hy => lt_of_lt_of_le (form_pos_top hB c y hy) (h _))

/-- Restriction of a quadratic form to the coordinates in a subtype. -/
theorem form_restrict (M : Matrix n n ℝ) (p : n → Prop) [DecidablePred p] (x : n → ℝ)
    (hx : ∀ i, ¬ p i → x i = 0) :
    x ⬝ᵥ (M *ᵥ x) = (fun t : {i // p i} => x t) ⬝ᵥ
      (M.submatrix Subtype.val Subtype.val *ᵥ fun t : {i // p i} => x t) := by
  have hsum : ∀ f : n → ℝ, (∀ i, ¬ p i → f i = 0) → ∑ i, f i = ∑ t : {i // p i}, f t := by
    intro f hf
    rw [← Fintype.sum_subtype_add_sum_subtype p f]
    have h0 : ∑ i : {i // ¬ p i}, f i = 0 := Finset.sum_eq_zero (fun i _ => hf i.val i.2)
    rw [h0, add_zero]
  simp only [dotProduct, mulVec, submatrix_apply]
  rw [hsum]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [hsum]
    intro i hi; simp [hx i hi]
  · intro i hi; simp [hx i hi]

theorem submatrix_sub_smul_one (M : Matrix n n ℝ) (p : n → Prop) [DecidablePred p] (c : ℝ) :
    (M - c • (1 : Matrix n n ℝ)).submatrix (Subtype.val : {i // p i} → n) Subtype.val =
      M.submatrix Subtype.val Subtype.val - c • (1 : Matrix {i // p i} {i // p i} ℝ) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · have h' : (i : n) ≠ j := fun e => h (Subtype.ext e)
    simp [one_apply, h, h']

/-- Cauchy interlacing, counting form: deleting the coordinates outside p
loses at most #(not p) eigenvalues above c. -/
theorem card_gt_submatrix {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : n → Prop) [DecidablePred p]
    (hT : (A.submatrix (Subtype.val : {i // p i} → n) Subtype.val).IsHermitian) (c : ℝ) :
    Fintype.card {i // c < hA.eigenvalues i} ≤
      Fintype.card {t // c < hT.eigenvalues t} + Fintype.card {i // ¬ p i} := by
  by_contra hlt
  push Not at hlt
  obtain ⟨V, hV⟩ : ∃ V : Matrix n {i // c < hA.eigenvalues i} ℝ,
      V = U hA * emb (fun i => c < hA.eigenvalues i) := ⟨_, rfl⟩
  let B : Matrix ({i // ¬ p i} ⊕ {t // c < hT.eigenvalues t}) {i // c < hA.eigenvalues i} ℝ :=
    Matrix.of fun r s => match r with
      | Sum.inl i => V i.val s
      | Sum.inr t => ((U hT)ᵀ * V.submatrix (Subtype.val : {i // p i} → n)
          (id : {i // c < hA.eigenvalues i} → {i // c < hA.eigenvalues i})) t.val s
  obtain ⟨y, hy0, hy⟩ := exists_ne_zero_mulVec_eq_zero B (by rw [Fintype.card_sum]; omega)
  have hx0 : ∀ i, ¬ p i → (V *ᵥ y) i = 0 := fun i hi => congrFun hy (Sum.inl ⟨i, hi⟩)
  have hz : ∀ t : {t // c < hT.eigenvalues t},
      ((U hT)ᵀ *ᵥ (fun s : {i // p i} => (V *ᵥ y) s.val)) t.val = 0 := by
    intro t
    have e : (U hT)ᵀ *ᵥ (fun s : {i // p i} => (V *ᵥ y) s.val) =
        ((U hT)ᵀ * V.submatrix (Subtype.val : {i // p i} → n)
          (id : {i // c < hA.eigenvalues i} → {i // c < hA.eigenvalues i})) *ᵥ y := by
      rw [← mulVec_mulVec] <;> rfl
    rw [e]
    exact congrFun hy (Sum.inr t)
  have hpos := form_pos_top hA c y hy0
  rw [← hV, form_restrict _ p _ hx0, submatrix_sub_smul_one, quad_eq hT c] at hpos
  have hle : ∑ t, (hT.eigenvalues t - c) *
      ((U hT)ᵀ *ᵥ (fun s : {i // p i} => (V *ᵥ y) s.val)) t ^ 2 ≤ 0 := by
    apply Finset.sum_nonpos
    intro t _
    by_cases ht : c < hT.eigenvalues t
    · rw [hz ⟨t, ht⟩]; simp
    · push Not at ht
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith

/-! ### Exact rational certificates -/

theorem sum_pos_of_ne_zero {m : Type*} [Fintype m] (d : m → ℝ) (hd : ∀ j, 0 < d j)
    (y : m → ℝ) (hy : y ≠ 0) : 0 < ∑ j, d j * y j ^ 2 := by
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (funext h)
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hd i).le (sq_nonneg _))
    ⟨j, Finset.mem_univ _, mul_pos (hd j) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj)))⟩

theorem sum_neg_of_ne_zero {m : Type*} [Fintype m] (d : m → ℝ) (hd : ∀ j, d j < 0)
    (y : m → ℝ) (hy : y ≠ 0) : ∑ j, d j * y j ^ 2 < 0 := by
  have := sum_pos_of_ne_zero (fun j => - d j) (fun j => by linarith [hd j]) y hy
  have e : ∑ j, (-d j) * y j ^ 2 = - ∑ j, d j * y j ^ 2 := by
    rw [← Finset.sum_neg_distrib]; congr 1; ext j; ring
  linarith

/-- A rational congruence P M P^T = D gives the real identity
(P^T y)^T M (P^T y) = sum_j D_j y_j^2. -/
theorem form_of_cert {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix n n ℚ)
    (P : Matrix m n ℚ) (d : m → ℚ) (h : P * M * Pᵀ = diagonal d) (y : m → ℝ) :
    ((P.map (Rat.cast : ℚ → ℝ))ᵀ *ᵥ y) ⬝ᵥ (M.map (Rat.cast : ℚ → ℝ) *ᵥ
      ((P.map (Rat.cast : ℚ → ℝ))ᵀ *ᵥ y)) = ∑ j, (d j : ℝ) * y j ^ 2 := by
  have h' : P.map (Rat.cast : ℚ → ℝ) * M.map (Rat.cast : ℚ → ℝ) *
      (P.map (Rat.cast : ℚ → ℝ))ᵀ = diagonal (fun j => (d j : ℝ)) := by
    have := congrArg (fun X : Matrix m m ℚ => X.map (Rat.castHom ℝ)) h
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
      Matrix.diagonal_map (map_zero _)] at this
    simpa only [Rat.coe_castHom] using this
  set V := (P.map (Rat.cast : ℚ → ℝ))ᵀ
  set R := M.map (Rat.cast : ℚ → ℝ)
  have e : (V *ᵥ y) ⬝ᵥ (R *ᵥ (V *ᵥ y)) = y ⬝ᵥ ((Vᵀ * R * V) *ᵥ y) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y, vecMul_transpose]
  rw [e, transpose_transpose, h']
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem map_sub_smul_one (M : Matrix n n ℚ) (c : ℚ) :
    (M - c • (1 : Matrix n n ℚ)).map (Rat.cast : ℚ → ℝ) =
      M.map (Rat.cast : ℚ → ℝ) - (c : ℝ) • (1 : Matrix n n ℝ) := by
  ext i j
  by_cases h : i = j <;> simp [one_apply, h]

/-- Certificate => at least m eigenvalues > c. -/
theorem count_gt_of_cert {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (M : Matrix n n ℚ) (hAM : A = M.map (Rat.cast : ℚ → ℝ)) (c : ℚ)
    (P : Matrix m n ℚ) (d : m → ℚ) (h : P * (M - c • (1 : Matrix n n ℚ)) * Pᵀ = diagonal d)
    (hd : ∀ j, 0 < d j) :
    Fintype.card m ≤ Fintype.card {i // (c : ℝ) < hA.eigenvalues i} := by
  subst hAM
  apply card_gt_ge hA (c : ℝ) (P.map (Rat.cast : ℚ → ℝ))ᵀ
  intro y hy
  rw [← map_sub_smul_one, form_of_cert _ P d h y]
  exact sum_pos_of_ne_zero _ (fun j => by exact_mod_cast hd j) y hy

/-- Certificate => at least m eigenvalues < c. -/
theorem count_lt_of_cert {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (M : Matrix n n ℚ) (hAM : A = M.map (Rat.cast : ℚ → ℝ)) (c : ℚ)
    (P : Matrix m n ℚ) (d : m → ℚ) (h : P * (M - c • (1 : Matrix n n ℚ)) * Pᵀ = diagonal d)
    (hd : ∀ j, d j < 0) :
    Fintype.card m ≤ Fintype.card {i // hA.eigenvalues i < (c : ℝ)} := by
  subst hAM
  apply card_lt_ge hA (c : ℝ) (P.map (Rat.cast : ℚ → ℝ))ᵀ
  intro y hy
  rw [← map_sub_smul_one, form_of_cert _ P d h y]
  exact sum_neg_of_ne_zero _ (fun j => by exact_mod_cast hd j) y hy

/-! ### Sorted eigenvalues -/

theorem card_eig_eq {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : ℝ → Prop) [DecidablePred p] :
    Fintype.card {i // p (hA.eigenvalues i)} =
      Fintype.card {k : Fin (Fintype.card n) // p (hA.eigenvalues₀ k)} :=
  Fintype.card_congr (Equiv.subtypeEquiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun _ => Iff.rfl))

theorem eig0_of_forall {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : ℝ → Prop)
    (h : ∀ i, p (hA.eigenvalues i)) (k : Fin (Fintype.card n)) : p (hA.eigenvalues₀ k) := by
  have := h ((Fintype.equivOfCardEq (Fintype.card_fin _)) k)
  simpa [Matrix.IsHermitian.eigenvalues] using this

/-- If at least two sorted eigenvalues exceed c then the second largest does. -/
theorem second_gt {N : ℕ} (f : Fin N → ℝ) (hf : Antitone f) (c : ℝ) (h1 : 1 < N)
    (h : 2 ≤ Fintype.card {k // c < f k}) : c < f ⟨1, h1⟩ := by
  by_contra hc
  push Not at hc
  have key : ∀ a : {k // c < f k}, a.1.val = 0 := by
    intro a
    by_contra ha
    have hle : (⟨1, h1⟩ : Fin N) ≤ a.1 := by
      show 1 ≤ a.1.val; omega
    have := hf hle
    have := a.2
    linarith
  have : Fintype.card {k // c < f k} ≤ 1 := by
    rw [Fintype.card_le_one_iff]
    intro a b
    exact Subtype.ext (Fin.ext (by rw [key a, key b]))
  omega

/-! ### Graphs given by an explicit rational 0/1 matrix -/

theorem adjMatrix_toGraph {A : Matrix n n ℚ} (h : A.IsAdjMatrix) :
    h.toGraph.adjMatrix ℝ = A.map (Rat.cast : ℚ → ℝ) := by
  ext i j
  rcases h.zero_or_one i j with e | e <;> simp [SimpleGraph.adjMatrix_apply, e]

theorem degree_toGraph {A : Matrix n n ℚ} (h : A.IsAdjMatrix) (i : n) :
    ((h.toGraph.degree i : ℕ) : ℚ) = ∑ j, A i j := by
  rw [SimpleGraph.degree_eq_sum_if_adj]
  congr 1; ext j
  rcases h.zero_or_one i j with e | e <;> simp [e]

theorem degMatrix_toGraph {A : Matrix n n ℚ} (h : A.IsAdjMatrix) :
    h.toGraph.degMatrix ℝ = (diagonal fun i => ∑ j, A i j).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have := degree_toGraph h i
    simp only [SimpleGraph.degMatrix, diagonal_apply_eq, map_apply]
    rw [← this, Rat.cast_natCast]
  · simp [SimpleGraph.degMatrix, diagonal_apply_ne _ hij]

theorem lapMatrix_toGraph {A : Matrix n n ℚ} (h : A.IsAdjMatrix) :
    h.toGraph.lapMatrix ℝ = (diagonal (fun i => ∑ j, A i j) - A).map (Rat.cast : ℚ → ℝ) := by
  rw [SimpleGraph.lapMatrix, degMatrix_toGraph, adjMatrix_toGraph,
    Matrix.map_sub _ (fun a b => by simp)]

end Lab.Spectral

/-! ## The counterexample G11 -/

namespace Lab.CazenaveC2

open Lab.Spectral

/-- Adjacency matrix of G11 (order a0 a1 a2 a3 b0 b1 b2 b3 p1 p2 p3). -/
def A11 : Matrix (Fin 11) (Fin 11) ℚ :=
  !![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0;
    1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1;
    0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0]

/-- Laplacian matrix of G11. -/
def L11 : Matrix (Fin 11) (Fin 11) ℚ :=
  !![2, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 3, -1, -1, 0, 0, 0, 0, -1, 0, 0;
    -1, -1, 3, -1, 0, 0, 0, 0, 0, 0, 0;
    -1, -1, -1, 3, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 2, 0, -1, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 3, -1, -1, 0, 0, -1;
    0, 0, 0, 0, -1, -1, 3, -1, 0, 0, 0;
    0, 0, 0, 0, -1, -1, -1, 3, 0, 0, 0;
    0, -1, 0, 0, 0, 0, 0, 0, 2, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1;
    0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 2]

theorem L11_eq : L11 = diagonal (fun i => ∑ j, A11 i j) - A11 := by decide +kernel

theorem A11_01 : ∀ i j : Fin 11, A11 i j = 0 ∨ A11 i j = 1 := by
  have h : ∀ i j : Fin 11, (A11 i j = 0 ∨ A11 i j = 1 : Bool) := by decide +kernel
  exact fun i j => of_decide_eq_true (h i j)
theorem A11_symm : A11ᵀ = A11 := by decide +kernel
theorem A11_diag : ∀ i : Fin 11, A11 i i = 0 := by decide +kernel

theorem A11_isAdj : A11.IsAdjMatrix where
  zero_or_one := A11_01
  symm := A11_symm
  apply_diag := A11_diag

/-- The graph G11. -/
abbrev G11 : SimpleGraph (Fin 11) := A11_isAdj.toGraph

theorem G11_adj (i j : Fin 11) (h : A11 i j = 1) : G11.Adj i j := h

theorem G11_connected : G11.Connected := by
  have e : ∀ i j : Fin 11, A11 i j = 1 → G11.Reachable i j :=
    fun i j h => (G11_adj i j h).reachable
  have r2 := e 0 2 (by decide +kernel)
  have r3 := e 0 3 (by decide +kernel)
  have r1 := r2.trans (e 2 1 (by decide +kernel))
  have r8 := r1.trans (e 1 8 (by decide +kernel))
  have r9 := r8.trans (e 8 9 (by decide +kernel))
  have r10 := r9.trans (e 9 10 (by decide +kernel))
  have r5 := r10.trans (e 10 5 (by decide +kernel))
  have r6 := r5.trans (e 5 6 (by decide +kernel))
  have r7 := r5.trans (e 5 7 (by decide +kernel))
  have r4 := r6.trans (e 6 4 (by decide +kernel))
  have r : ∀ i : Fin 11, G11.Reachable 0 i := by
    intro i
    fin_cases i
    exacts [SimpleGraph.Reachable.refl _, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]
  exact ⟨fun u v => (r u).symm.trans (r v)⟩

theorem G11_adjMatrix : G11.adjMatrix ℝ = A11.map (Rat.cast : ℚ → ℝ) :=
  adjMatrix_toGraph A11_isAdj

theorem G11_lapMatrix : G11.lapMatrix ℝ = L11.map (Rat.cast : ℚ → ℝ) := by
  rw [L11_eq]; exact lapMatrix_toGraph A11_isAdj

/-- Hermitian proofs (from Mathlib) used to name the spectra. -/
theorem hA : (G11.adjMatrix ℝ).IsHermitian := G11.isHermitian_adjMatrix ℝ
theorem hL : (G11.lapMatrix ℝ).IsHermitian := G11.isHermitian_lapMatrix ℝ

/-! ### (a) LDL^T certificate: L - 463/100 I is negative definite -/

/-- Unit lower-triangular P with PL * (L11 - 463/100 I) * PL^T = diagonal DL. -/
def PL : Matrix (Fin 11) (Fin 11) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-100/263), (-100/163), 1, 0, 0, 0, 0, 0, 0, 0, 0;
    (-1026900/2727647), (-1656900/2727647), (-26900/2727647), 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, (-100/263), (-100/163), 1, 0, 0, 0, 0;
    0, 0, 0, 0, (-1026900/2727647), (-1656900/2727647), (-26900/2727647), 1, 0, 0, 0;
    (-2000000/2754547), (-4916900/2754547), (2630000/2754547), (2630000/2754547), 0, 0, 0, 0, 1, 0, 0;
    (200000000/232755861), (491690000/232755861), (-263000000/232755861), (-263000000/232755861), 0, 0, 0, 0, (-275454700/232755861), 1, 0;
    (-20000000000/33669321443), (-49169000000/33669321443), (26300000000/33669321443), (26300000000/33669321443), (-2000000/2754547), (-4916900/2754547), (2630000/2754547), (2630000/2754547), (27545470000/33669321443), (-23275586100/33669321443), 1]

/-- The LDL^T pivots, all negative. -/
def DL : Fin 11 → ℚ :=
  ![(-263/100), (-163/100), (-2727647/4286900), (-173536461/272764700), (-263/100), (-163/100), (-2727647/4286900), (-173536461/272764700), (-232755861/275454700), (-33669321443/23275586100), (-1425362315251557423/9274372837285132100)]

theorem certL : PL * (L11 - (463 / 100 : ℚ) • (1 : Matrix (Fin 11) (Fin 11) ℚ)) * PLᵀ =
    diagonal DL := by decide +kernel

theorem DL_neg : ∀ j, DL j < 0 := by decide +kernel

/-- (a) Every Laplacian eigenvalue of G11 is < 463/100 (so mu_1 < 4.63). -/
theorem lap_eig_lt (i : Fin 11) : hL.eigenvalues i < 463 / 100 := by
  have h := count_lt_of_cert hL L11 G11_lapMatrix (463 / 100) PL DL certL DL_neg
  have h' := forall_of_card_ge (fun i => hL.eigenvalues i < ((463 / 100 : ℚ) : ℝ)) h i
  have e : ((463 / 100 : ℚ) : ℝ) = 463 / 100 := by norm_num
  rwa [e] at h'

/-! ### (b) A 2-dimensional subspace where A - 263/100 I is positive definite -/

/-- Rows: x (reflection-symmetric) and y (antisymmetric), integer vectors
approximating the top two eigenvectors of A(G11). -/
def PA : Matrix (Fin 2) (Fin 11) ℚ :=
  !![27, 34, 37, 37, 27, 34, 37, 37, 18, 13, 18;
    -29, -34, -38, -38, 29, 34, 38, 38, -13, 0, 13]

/-- Gram matrix of the form of A - 263/100 I on x, y: diagonal and positive. -/
def DA : Fin 2 → ℚ := ![45031 / 100, 11196 / 100]

theorem certA : PA * (A11 - (263 / 100 : ℚ) • (1 : Matrix (Fin 11) (Fin 11) ℚ)) * PAᵀ =
    diagonal DA := by decide +kernel

theorem DA_pos : ∀ j, 0 < DA j := by decide +kernel

/-- (b) At least two adjacency eigenvalues of G11 (with multiplicity) are > 263/100. -/
theorem adj_two_gt : 2 ≤ Fintype.card {i // (263 / 100 : ℝ) < hA.eigenvalues i} := by
  have h := count_gt_of_cert hA A11 G11_adjMatrix (263 / 100) PA DA certA DA_pos
  have e : ((263 / 100 : ℚ) : ℝ) = 263 / 100 := by norm_num
  rw [e] at h
  simpa using h

/-! ### Main theorem -/

/-- mu_1(L) = largest Laplacian eigenvalue (Mathlib's sorted list, index 0). -/
noncomputable def mu1 : ℝ := hL.eigenvalues₀ ⟨0, by simp⟩

/-- lambda_2(A) = second largest adjacency eigenvalue (sorted list, index 1). -/
noncomputable def lambda2 : ℝ := hA.eigenvalues₀ ⟨1, by simp⟩

theorem mu1_lt : mu1 < 463 / 100 :=
  eig0_of_forall hL (fun t => t < 463 / 100) lap_eig_lt _

theorem lambda2_gt : 263 / 100 < lambda2 := by
  have h := adj_two_gt
  rw [card_eig_eq hA (fun t => (263 / 100 : ℝ) < t)] at h
  exact second_gt _ hA.eigenvalues₀_antitone _ _ h

/-- **Cazenave's Conjecture 2 fails for G11**: G11 is connected and
lambda_2(A) > mu_1(L) - 2. -/
theorem cazenave_conj2_counterexample : G11.Connected ∧ mu1 - 2 < lambda2 := by
  refine ⟨G11_connected, ?_⟩
  have := mu1_lt
  have := lambda2_gt
  linarith

/-- The conjecture, as a statement about all connected finite simple graphs on
`Fin n` (with lambda_2 / mu_1 read from Mathlib's sorted eigenvalues), is false. -/
theorem cazenave_conj2_false :
    ¬ ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (h1 : 1 < Fintype.card (Fin N))
      (h0 : 0 < Fintype.card (Fin N)), G.Connected →
      (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, h1⟩ ≤
        (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, h0⟩ - 2 := by
  intro H
  have := H 11 G11 (by simp) (by simp) G11_connected
  have h := cazenave_conj2_counterexample.2
  unfold mu1 lambda2 at h
  linarith

end Lab.CazenaveC2

/-! ## The lower bound of the c* theorem: mu_1 - lambda_2 > 1 -/

namespace Lab.Cstar

open Lab.Spectral

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A symmetric nonnegative matrix with row sums <= r has x^T M x <= r x^T x. -/
theorem form_le_rowsum (M : Matrix V V ℝ) (hsym : ∀ i j, M i j = M j i)
    (hnn : ∀ i j, 0 ≤ M i j) (r : ℝ) (hr : ∀ i, ∑ j, M i j ≤ r) (x : V → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ r * (x ⬝ᵥ x) := by
  have h1 : x ⬝ᵥ (M *ᵥ x) = ∑ i, ∑ j, M i j * (x i * x j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hA : 2 * ∑ i, ∑ j, M i j * (x i * x j) ≤
      ∑ i, ∑ j, (M i j * x i ^ 2 + M i j * x j ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [mul_nonneg (hnn i j) (sq_nonneg (x i - x j))]
  have h3 : ∑ i, ∑ j, M i j * x j ^ 2 = ∑ i, ∑ j, M i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym]
  have hB : ∑ i, ∑ j, (M i j * x i ^ 2 + M i j * x j ^ 2) =
      2 * ∑ i, (∑ j, M i j) * x i ^ 2 := by
    simp only [Finset.sum_add_distrib]
    rw [h3]
    simp only [Finset.sum_mul]
    ring
  have hC : ∑ i, (∑ j, M i j) * x i ^ 2 ≤ ∑ i, r * x i ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  have hD : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  rw [h1, hD, Finset.mul_sum]
  linarith

theorem smul_one_form (c : ℝ) (z : V → ℝ) :
    z ⬝ᵥ ((c • (1 : Matrix V V ℝ)) *ᵥ z) = c * (z ⬝ᵥ z) := by
  simp [smul_mulVec]

/-- If x^T A x <= c x^T x for all x then every eigenvalue is <= c. -/
theorem eig_le_of_form {A : Matrix V V ℝ} (hA : A.IsHermitian) (c : ℝ)
    (h : ∀ x : V → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ c * (x ⬝ᵥ x)) (i : V) : hA.eigenvalues i ≤ c := by
  by_contra hi
  push Not at hi
  have hy : (fun s : {j // c < hA.eigenvalues j} => if s = ⟨i, hi⟩ then (1 : ℝ) else 0) ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨i, hi⟩
    simp at this
  have hpos := form_pos_top hA c _ hy
  set z := (U hA * emb (fun j => c < hA.eigenvalues j)) *ᵥ
    (fun s : {j // c < hA.eigenvalues j} => if s = ⟨i, hi⟩ then (1 : ℝ) else 0)
  have hz := h z
  rw [sub_mulVec, dotProduct_sub, smul_one_form] at hpos
  linarith

/-- A positive value of the form of A - cI forces an eigenvalue > c. -/
theorem exists_eig_gt {A : Matrix V V ℝ} (hA : A.IsHermitian) (c : ℝ) (x : V → ℝ)
    (hx : 0 < x ⬝ᵥ ((A - c • (1 : Matrix V V ℝ)) *ᵥ x)) : ∃ i, c < hA.eigenvalues i := by
  by_contra h
  push Not at h
  rw [quad_eq hA c] at hx
  have : ∑ i, (hA.eigenvalues i - c) * ((U hA)ᵀ *ᵥ x) i ^ 2 ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (by linarith [h i]) (sq_nonneg _)
  linarith

/-- A nonnegative value of the form of A - cI at x /= 0 forces an eigenvalue >= c. -/
theorem exists_eig_ge {A : Matrix V V ℝ} (hA : A.IsHermitian) (c : ℝ) (x : V → ℝ)
    (hx0 : x ≠ 0) (hx : 0 ≤ x ⬝ᵥ ((A - c • (1 : Matrix V V ℝ)) *ᵥ x)) :
    ∃ i, c ≤ hA.eigenvalues i := by
  by_contra h
  push Not at h
  rw [quad_eq hA c] at hx
  have hw : (U hA)ᵀ *ᵥ x ≠ 0 := by
    intro h0
    apply hx0
    calc x = (U hA * (U hA)ᵀ) *ᵥ x := by rw [U_mul_transpose, one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec, h0, mulVec_zero]
  obtain ⟨j, hj⟩ : ∃ j, ((U hA)ᵀ *ᵥ x) j ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hw (funext hh)
  have : 0 < ∑ i, (c - hA.eigenvalues i) * ((U hA)ᵀ *ᵥ x) i ^ 2 :=
    Finset.sum_pos' (fun i _ => mul_nonneg (by linarith [h i]) (sq_nonneg _))
      ⟨j, Finset.mem_univ _, mul_pos (by linarith [h j])
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj)))⟩
  have e : ∑ i, (c - hA.eigenvalues i) * ((U hA)ᵀ *ᵥ x) i ^ 2 =
      - ∑ i, (hA.eigenvalues i - c) * ((U hA)ᵀ *ᵥ x) i ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- Grone-Merris test vector at v: x_v = deg v, x_u = -1 on N(v), 0 elsewhere. -/
noncomputable def tv (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : V → ℝ :=
  fun j => if j = v then (G.degree v : ℝ) else if G.Adj v j then -1 else 0

theorem tv_dot (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    tv G v ⬝ᵥ tv G v = (G.degree v : ℝ) ^ 2 + G.degree v := by
  have hpt : ∀ j, tv G v j * tv G v j =
      (if j = v then (G.degree v : ℝ) ^ 2 else 0) + (if G.Adj v j then 1 else 0) := by
    intro j
    by_cases hj : j = v
    · subst hj; simp [tv, sq]
    · by_cases ha : G.Adj v j <;> simp [tv, hj, ha]
  simp only [dotProduct, hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  rw [G.degree_eq_sum_if_adj (R := ℝ) v]

/-- Key inequality: x^T (L - (deg v + 1) I) x >= f/2 where f >= 0 is the
contribution of an extra pair (u, w) with u, w /= v. -/
theorem tv_lap (G : SimpleGraph V) [DecidableRel G.Adj] (v u w : V) (hu : u ≠ v) (hw : w ≠ v) :
    (if G.Adj u w then (tv G v u - tv G v w) ^ 2 else 0) / 2 ≤
      tv G v ⬝ᵥ ((G.lapMatrix ℝ - ((G.degree v : ℝ) + 1) • (1 : Matrix V V ℝ)) *ᵥ tv G v) := by
  set x := tv G v with hxdef
  set D : ℝ := (G.degree v : ℝ) with hD
  let f : V → V → ℝ := fun i j => if G.Adj i j then (x i - x j) ^ 2 else 0
  have fnn : ∀ i j, 0 ≤ f i j := fun i j => by
    simp only [f]; split_ifs <;> positivity
  have hL : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = (∑ i, ∑ j, f i j) / 2 := by
    rw [← Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂']
  have hrow : ∑ j, f v j = D * (D + 1) ^ 2 := by
    have : ∀ j, f v j = (D + 1) ^ 2 * (if G.Adj v j then 1 else 0) := by
      intro j
      by_cases ha : G.Adj v j
      · have hjv : j ≠ v := fun e => G.loopless.irrefl v (e ▸ ha)
        simp [f, ha, hxdef, tv, hjv, hD]
      · simp [f, ha]
    rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.mul_sum,
      ← G.degree_eq_sum_if_adj (R := ℝ) v]
    ring
  have hcol : ∑ i, f i v = D * (D + 1) ^ 2 := by
    rw [← hrow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, G.adj_comm i v]
    split_ifs <;> ring
  have hcol' : ∑ i ∈ Finset.univ.erase v, f i v = D * (D + 1) ^ 2 := by
    rw [← hcol, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    simp [f]
  have hi : ∀ i ∈ Finset.univ.erase v,
      f i v + (if i = u then f u w else 0) ≤ ∑ j, f i j := by
    intro i hi
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    apply add_le_add le_rfl
    split_ifs with hiu
    · subst hiu
      exact Finset.single_le_sum (fun j _ => fnn i j) (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩)
    · exact Finset.sum_nonneg fun j _ => fnn i j
  have hsum : D * (D + 1) ^ 2 + (D * (D + 1) ^ 2 + f u w) ≤ ∑ i, ∑ j, f i j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hrow]
    apply add_le_add le_rfl
    calc D * (D + 1) ^ 2 + f u w
        = ∑ i ∈ Finset.univ.erase v, (f i v + (if i = u then f u w else 0)) := by
          rw [Finset.sum_add_distrib, hcol', Finset.sum_ite_eq']
          simp [hu]
      _ ≤ _ := Finset.sum_le_sum hi
  have hdot := tv_dot G v
  rw [← hxdef] at hdot
  rw [sub_mulVec, dotProduct_sub, smul_one_form, hL, hdot]
  show f u w / 2 ≤ _
  nlinarith

/-- **Lower bound of the c* theorem.** For a connected graph on at least two
vertices there is a threshold c such that at most one adjacency eigenvalue
exceeds c while some Laplacian eigenvalue exceeds c + 1; i.e.
lambda_2(A) <= c < mu_1(L) - 1. -/
theorem cstar_lower (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    ∃ c : ℝ, Fintype.card {i // c < (G.isHermitian_adjMatrix ℝ).eigenvalues i} ≤ 1 ∧
      ∃ k, c + 1 < (G.isHermitian_lapMatrix ℝ).eigenvalues k := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  set hA := G.isHermitian_adjMatrix ℝ
  set hL := G.isHermitian_lapMatrix ℝ
  set D : ℝ := (G.degree v : ℝ) with hD
  -- every adjacency eigenvalue is <= D
  have hAeig : ∀ i, hA.eigenvalues i ≤ D := by
    apply eig_le_of_form hA D
    apply form_le_rowsum
    · intro i j; simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
    · intro i j; simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
    · intro i
      have e : ∑ j, G.adjMatrix ℝ i j = (G.degree i : ℝ) := by
        rw [G.degree_eq_sum_if_adj (R := ℝ) i]; simp [SimpleGraph.adjMatrix_apply]
      rw [e, hD]
      exact_mod_cast hv ▸ G.degree_le_maxDegree i
  by_cases hpair : ∃ u w, G.Adj v u ∧ G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w
  · -- a vertex at distance 2 from v: mu_1 > D + 1 >= lambda_1 + 1
    obtain ⟨u, w, hvu, huw, hwv, hnvw⟩ := hpair
    have huv : u ≠ v := fun e => G.loopless.irrefl v (e ▸ hvu)
    refine ⟨D, ?_, ?_⟩
    · have : Fintype.card {i // D < hA.eigenvalues i} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨i, hi⟩ => absurd (hAeig i) (not_le.mpr hi)⟩
      omega
    · have h := tv_lap G v u w huv hwv
      have hf : (if G.Adj u w then (tv G v u - tv G v w) ^ 2 else 0) = 1 := by
        simp [huw, tv, huv, hvu, hwv, hnvw]
      rw [hf] at h
      exact exists_eig_gt hL _ _ (by linarith)
  · -- otherwise v is adjacent to every other vertex
    push Not at hpair
    have hall : ∀ w, w ≠ v → G.Adj v w := by
      intro w hw
      by_contra hvw
      obtain ⟨p⟩ := hconn.preconnected v w
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {z | z = v ∨ G.Adj v z}
        (Or.inl rfl) (by simp [hw, hvw])
      simp only [Set.mem_setOf_eq, not_or] at hd1 hd2
      rcases hd1 with h1 | h1
      · exact hd2.2 (h1 ▸ d.adj)
      · exact hd2.2 (hpair _ _ h1 d.adj hd2.1)
    have hdeg : G.degree v + 1 = Fintype.card V := by
      have : G.neighborFinset v = Finset.univ.erase v := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => fun e => G.loopless.irrefl v (e ▸ h), hall w⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, this, Finset.card_erase_of_mem
        (Finset.mem_univ v), Finset.card_univ]
      omega
    refine ⟨D - 1, ?_, ?_⟩
    · -- interlacing with the deletion of v
      have hT := hA.submatrix (Subtype.val : {i // i ≠ v} → V)
      have hint := card_gt_submatrix hA (fun i => i ≠ v) hT (D - 1)
      have hTeig : ∀ t, hT.eigenvalues t ≤ D - 1 := by
        apply eig_le_of_form hT (D - 1)
        apply form_le_rowsum
        · intro i j; simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
        · intro i j; simp only [submatrix_apply, SimpleGraph.adjMatrix_apply]
          split_ifs <;> norm_num
        · intro t
          have hle : ∀ s : {i // i ≠ v}, (G.adjMatrix ℝ).submatrix Subtype.val Subtype.val t s ≤
              1 - (if s = t then 1 else 0) := by
            intro s
            by_cases hst : s = t
            · subst hst; simp [SimpleGraph.adjMatrix_apply]
            · simp only [submatrix_apply, SimpleGraph.adjMatrix_apply, hst, if_false]
              split_ifs <;> norm_num
          refine (Finset.sum_le_sum fun s _ => hle s).trans ?_
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          have hc : Fintype.card {i // i ≠ v} = Fintype.card V - 1 := by
            rw [Fintype.card_subtype_compl]; simp
          have hc' : (Fintype.card {i // i ≠ v} : ℝ) = D := by
            rw [hc, hD]
            have : Fintype.card V - 1 = G.degree v := by omega
            rw [this]
          rw [hc']
      have h0 : Fintype.card {t // D - 1 < hT.eigenvalues t} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨t, ht⟩ => absurd (hTeig t) (not_le.mpr ht)⟩
      have h1 : Fintype.card {i // ¬ i ≠ v} = 1 := by
        have e : Fintype.card {i // ¬ i ≠ v} = Fintype.card {i // i = v} :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun i => not_not)
        rw [e]; simp
      omega
    · -- mu_1 >= D + 1 from the test vector
      have hDpos : 1 ≤ G.degree v := by
        have : G.degree v + 1 = Fintype.card V := hdeg
        omega
      have hx0 : tv G v ≠ 0 := by
        intro h0
        have h1 := congrFun h0 v
        simp [tv] at h1
        omega
      obtain ⟨u, hu⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
      have h := tv_lap G v u u hu hu
      simp only [SimpleGraph.irrefl, if_false, zero_div] at h
      obtain ⟨k, hk⟩ := exists_eig_ge hL _ _ hx0 h
      exact ⟨k, by linarith⟩

/-- Sorted form: mu_1(L) - lambda_2(A) > 1, with mu_1 = eigenvalues0 index 0
of L and lambda_2 = eigenvalues0 index 1 of A (Mathlib's antitone ordering). -/
theorem cstar_lower_sorted (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, hn⟩ + 1 <
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩ := by
  obtain ⟨c, hc1, k, hk⟩ := cstar_lower G hconn hn
  set hA := G.isHermitian_adjMatrix ℝ
  set hL := G.isHermitian_lapMatrix ℝ
  have hl2 : hA.eigenvalues₀ ⟨1, hn⟩ ≤ c := by
    by_contra h
    push Not at h
    have h0 : c < hA.eigenvalues₀ ⟨0, by omega⟩ :=
      lt_of_lt_of_le h (hA.eigenvalues₀_antitone (show 0 ≤ 1 from Nat.zero_le 1))
    rw [card_eig_eq hA (fun t => c < t)] at hc1
    have h2 : 1 < Fintype.card {k : Fin (Fintype.card V) // c < hA.eigenvalues₀ k} :=
      Fintype.one_lt_card_iff.mpr ⟨⟨⟨0, by omega⟩, h0⟩, ⟨⟨1, hn⟩, h⟩, fun e => by
        have := congrArg (fun z => z.1.val) e
        simp at this⟩
    omega
  have hm : hL.eigenvalues k ≤ hL.eigenvalues₀ ⟨0, by omega⟩ := by
    show hL.eigenvalues₀ _ ≤ _
    exact hL.eigenvalues₀_antitone (show 0 ≤ _ from Nat.zero_le _)
  linarith

end Lab.Cstar
