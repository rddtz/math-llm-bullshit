/-
Lab/InertiaN4.lean

Max n+ over reduced graphs with n- = 4 is 11 (inertia-n4 project).
This file certifies the two extremal 15-vertex graphs W5 and R:

* `IsReduced`: no isolated vertex and no two distinct vertices with the same
  open neighbourhood; both graphs are reduced (checked by `decide +kernel`
  on the adjacency matrix, transferred to the SimpleGraph);
* the rational congruence P A P^T = D (exact, `decide +kernel` over Q), with
  the diagonal D from search/cert.py (11 positive, 4 negative entries);
* det P = 1, via an exact factorisation P = L U with L unit lower triangular
  and U unit upper triangular;
* the inertia (n+, n0, n-) = (11, 0, 4) of the adjacency matrix, i.e. the
  number of positive / zero / negative eigenvalues (with multiplicity) of
  Mathlib's `IsHermitian.eigenvalues`. Mathlib has no Sylvester law of
  inertia; the required counting statement is proved in Lab/CazenaveC2.lean
  (`count_gt_of_cert`, `count_lt_of_cert`, a min-max argument).

NOT formalized: the exhaustive search (174,353,773 reduced graphs with n- = 4,
canonical augmentation with nauty) showing that 11 is the maximum and that
W5 and R are the only extremal graphs; nor Sumner's theorem used there.
-/
import Lab.CazenaveC2

open Matrix Lab.Spectral

namespace Lab.InertiaN4

/-- A graph is reduced if it has no isolated vertex and no two distinct
vertices with the same open neighbourhood. -/
def IsReduced {V : Type*} (G : SimpleGraph V) : Prop :=
  (∀ v, ∃ w, G.Adj v w) ∧ ∀ v w, v ≠ w → G.neighborSet v ≠ G.neighborSet w

theorem isReduced_of_mat {n : Type*} {A : Matrix n n ℚ} (h : A.IsAdjMatrix)
    (h1 : ∀ i, ∃ j, A i j = 1) (h2 : ∀ i j, i ≠ j → ∃ k, A i k ≠ A j k) :
    IsReduced h.toGraph := by
  refine ⟨fun v => h1 v, fun v w hvw heq => ?_⟩
  obtain ⟨k, hk⟩ := h2 v w hvw
  have hk' : (h.toGraph.Adj v k ↔ h.toGraph.Adj w k) := by
    rw [← SimpleGraph.mem_neighborSet, ← SimpleGraph.mem_neighborSet, heq]
  simp only [Matrix.IsAdjMatrix.toGraph_adj] at hk'
  rcases h.zero_or_one v k with e1 | e1 <;> rcases h.zero_or_one w k with e2 | e2 <;> simp_all

/-- Counting form of Sylvester's law of inertia: if at least p eigenvalues are
positive, at least q negative and p + q = n, the inertia is exactly (p, 0, q). -/
theorem inertia_of_counts {n : Type*} [Fintype n] (f : n → ℝ) (p q : ℕ)
    (hp : p ≤ Fintype.card {i // 0 < f i}) (hq : q ≤ Fintype.card {i // f i < 0})
    (hn : p + q = Fintype.card n) :
    Fintype.card {i // 0 < f i} = p ∧ Fintype.card {i // f i = 0} = 0 ∧
      Fintype.card {i // f i < 0} = q := by
  have hinj : Function.Injective
      (Sum.elim (Subtype.val : {i // 0 < f i} → n) (Subtype.val : {i // f i < 0} → n)) := by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (Subtype.ext hab)
    · exfalso
      have h1 : 0 < f a.val := a.2
      have h2 : f b.val < 0 := b.2
      have e : a.val = b.val := hab
      rw [e] at h1; linarith
    · exfalso
      have h1 : f a.val < 0 := a.2
      have h2 : 0 < f b.val := b.2
      have e : a.val = b.val := hab
      rw [e] at h1; linarith
    · exact congrArg Sum.inr (Subtype.ext hab)
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_sum] at hle
  have hpe : Fintype.card {i // 0 < f i} = p := by omega
  have hqe : Fintype.card {i // f i < 0} = q := by omega
  refine ⟨hpe, ?_, hqe⟩
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨i, hi⟩ => ?_⟩
  have hbij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [Fintype.card_sum]; omega⟩
  obtain ⟨x, hx⟩ := hbij.2 i
  rcases x with a | a
  · have h1 : 0 < f a.val := a.2
    have e : a.val = i := hx
    rw [e, hi] at h1; exact lt_irrefl _ h1
  · have h1 : f a.val < 0 := a.2
    have e : a.val = i := hx
    rw [e, hi] at h1; exact lt_irrefl _ h1

/-- The rows of P selected by f. -/
def rowsOf {n m m' : Type*} (P : Matrix m n ℚ) (f : m' → m) : Matrix m' n ℚ :=
  Matrix.of fun i k => P (f i) k


/-- From a full congruence certificate with 11 positive and 4 negative
pivots to the inertia (11, 0, 4). -/
theorem inertia_of_cert {A : Matrix (Fin 15) (Fin 15) ℝ} (hA : A.IsHermitian)
    (M : Matrix (Fin 15) (Fin 15) ℚ) (hAM : A = M.map (Rat.cast : ℚ → ℝ))
    (P : Matrix (Fin 15) (Fin 15) ℚ) (d : Fin 15 → ℚ)
    (fp : Fin 11 → Fin 15) (fn : Fin 4 → Fin 15)
    (cp : rowsOf P fp * (M - (0 : ℚ) • (1 : Matrix (Fin 15) (Fin 15) ℚ)) * (rowsOf P fp)ᵀ =
      diagonal (d ∘ fp)) (hdp : ∀ j, 0 < d (fp j))
    (cn : rowsOf P fn * (M - (0 : ℚ) • (1 : Matrix (Fin 15) (Fin 15) ℚ)) * (rowsOf P fn)ᵀ =
      diagonal (d ∘ fn)) (hdn : ∀ j, d (fn j) < 0) :
    Fintype.card {i // 0 < hA.eigenvalues i} = 11 ∧
      Fintype.card {i // hA.eigenvalues i = 0} = 0 ∧
      Fintype.card {i // hA.eigenvalues i < 0} = 4 := by
  have hp := count_gt_of_cert hA M hAM 0 _ _ cp hdp
  have hn := count_lt_of_cert hA M hAM 0 _ _ cn hdn
  simp only [Rat.cast_zero, Fintype.card_fin] at hp hn
  exact inertia_of_counts _ 11 4 hp hn (by simp)

theorem det_of_LU {N : ℕ} (P L U : Matrix (Fin N) (Fin N) ℚ) (h : P = L * U)
    (hL : ∀ i j, i < j → L i j = 0) (hU : ∀ i j, j < i → U i j = 0)
    (hLd : ∏ i, L i i = 1) (hUd : ∏ i, U i i = 1) : P.det = 1 := by
  have hLt : Lᵀ.IsUpperTriangular := fun i j hij => by
    rw [transpose_apply]; exact hL j i hij
  have hUt : U.IsUpperTriangular := fun i j hij => hU i j hij
  have h1 : L.det = 1 := by
    rw [← det_transpose, det_of_isUpperTriangular hLt]
    simpa [transpose_apply] using hLd
  have h2 : U.det = 1 := by
    rw [det_of_isUpperTriangular hUt]
    exact hUd
  rw [h, det_mul, h1, h2, one_mul]

/-- Adjacency matrix of W5 (Chen-Li): K5 on a_1..a_5, Petersen graph on the b_S, a_i ~ b_S iff i in S (graph6 N~~@WyQWXgPBQIS`SGW, vertex order as decoded). -/
def AW5 : Matrix (Fin 15) (Fin 15) ℚ :=
  !![0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1;
    1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0;
    1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1;
    1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0;
    1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0;
    1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1;
    1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0;
    0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0;
    0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0;
    1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0;
    0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1;
    0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1;
    1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0]

/-- Congruence matrix P (from search/cert.py). -/
def PW5 : Matrix (Fin 15) (Fin 15) ℚ :=
  !![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-1/2), (1/2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-1/2), (-1/2), (-1/2), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-1/3), (-1/3), (-1/3), (-1/3), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (1/2), (1/2), (-1/2), (-1/2), (-1/2), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-1/2), (-1/2), (1/2), (-1/2), (1/2), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    (-1/2), (-1/2), (-1/2), (1/2), (1/2), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    (1/2), (-1/2), (-1/2), (1/2), (-1/2), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    (-1/2), (1/2), (1/2), (-1/2), (-1/2), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    (-1/2), (-1/2), (1/2), (1/2), (-1/2), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    (1/2), (-1/2), (-1/2), (-1/2), (1/2), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    (-1/2), (1/2), (-1/2), (-1/2), (1/2), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    (-1/2), (1/2), (-1/2), (1/2), (-1/2), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    (1/2), (-1/2), (1/2), (-1/2), (-1/2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Diagonal D with P A P^T = D. -/
def DW5 : Fin 15 → ℚ :=
  ![2, (-1/2), -2, (-3/2), (-4/3), 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- Unit lower-triangular factor of P. -/
def LW5 : Matrix (Fin 15) (Fin 15) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-1/2), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-1/2), 0, (-1/2), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-1/3), 0, (-1/3), (-1/3), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (1/2), 0, (-1/2), (-1/2), (-1/2), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-1/2), 0, (1/2), (-1/2), (1/2), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    (-1/2), 0, (-1/2), (1/2), (1/2), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    (1/2), -1, (-1/2), (1/2), (-1/2), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    (-1/2), 1, (1/2), (-1/2), (-1/2), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    (-1/2), 0, (1/2), (1/2), (-1/2), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    (1/2), -1, (-1/2), (-1/2), (1/2), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    (-1/2), 1, (-1/2), (-1/2), (1/2), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    (-1/2), 1, (-1/2), (1/2), (-1/2), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    (1/2), -1, (1/2), (-1/2), (-1/2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Unit upper-triangular factor of P. -/
def UW5 : Matrix (Fin 15) (Fin 15) ℚ :=
  !![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Indices of the positive entries of D. -/
def posW5 : Fin 11 → Fin 15 := ![0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

/-- Indices of the negative entries of D. -/
def negW5 : Fin 4 → Fin 15 := ![1, 2, 3, 4]

/-! ## Graph W5 -/

theorem AW5_01 : ∀ i j : Fin 15, AW5 i j = 0 ∨ AW5 i j = 1 := by
  have h : ∀ i j : Fin 15, (AW5 i j = 0 ∨ AW5 i j = 1 : Bool) := by decide +kernel
  exact fun i j => of_decide_eq_true (h i j)
theorem AW5_symm : AW5ᵀ = AW5 := by decide +kernel
theorem AW5_diag : ∀ i : Fin 15, AW5 i i = 0 := by decide +kernel

theorem AW5_isAdj : AW5.IsAdjMatrix where
  zero_or_one := AW5_01
  symm := AW5_symm
  apply_diag := AW5_diag

/-- The graph W5 as a SimpleGraph on Fin 15. -/
abbrev GW5 : SimpleGraph (Fin 15) := AW5_isAdj.toGraph

theorem GW5_reduced : IsReduced GW5 :=
  isReduced_of_mat AW5_isAdj
    (fun i => of_decide_eq_true ((by decide +kernel : ∀ i : Fin 15, (∃ j, AW5 i j = 1 : Bool)) i))
    (fun i j hij => of_decide_eq_true ((by decide +kernel :
      ∀ i j : Fin 15, (i ≠ j → ∃ k, AW5 i k ≠ AW5 j k : Bool)) i j) hij)

/-- The congruence certificate P A P^T = D, checked exactly over Q. -/
theorem certW5 : PW5 * AW5 * PW5ᵀ = diagonal DW5 := by decide +kernel

theorem PW5_eq_LU : PW5 = LW5 * UW5 := by decide +kernel

theorem det_PW5 : PW5.det = 1 :=
  det_of_LU PW5 LW5 UW5 PW5_eq_LU
    (fun i j hij => of_decide_eq_true ((by decide +kernel :
      ∀ i j : Fin 15, (i < j → LW5 i j = 0 : Bool)) i j) hij)
    (fun i j hij => of_decide_eq_true ((by decide +kernel :
      ∀ i j : Fin 15, (j < i → UW5 i j = 0 : Bool)) i j) hij)
    (by decide +kernel) (by decide +kernel)

/-- D has 11 positive and 4 negative entries. -/
theorem DW5_signs : (∀ j, 0 < DW5 (posW5 j)) ∧ (∀ j, DW5 (negW5 j) < 0) ∧
    Function.Injective posW5 ∧ Function.Injective negW5 := by
  exact ⟨by decide +kernel, by decide +kernel,
    (fun a b hab => of_decide_eq_true ((by decide +kernel : ∀ a b : Fin 11, (posW5 a = posW5 b → a = b : Bool)) a b) hab),
    (fun a b hab => of_decide_eq_true ((by decide +kernel : ∀ a b : Fin 4, (negW5 a = negW5 b → a = b : Bool)) a b) hab)⟩

/-- **Inertia of W5 is (n+, n0, n-) = (11, 0, 4).** -/
theorem W5_inertia :
    Fintype.card {i // 0 < (GW5.isHermitian_adjMatrix ℝ).eigenvalues i} = 11 ∧
      Fintype.card {i // (GW5.isHermitian_adjMatrix ℝ).eigenvalues i = 0} = 0 ∧
      Fintype.card {i // (GW5.isHermitian_adjMatrix ℝ).eigenvalues i < 0} = 4 :=
  inertia_of_cert _ AW5 (adjMatrix_toGraph AW5_isAdj) PW5 DW5 posW5 negW5
    (by decide +kernel) DW5_signs.1 (by decide +kernel) DW5_signs.2.1

/-- Adjacency matrix of R: rook graph K3 x K3 on 9 cells plus the 6 permutations of S3 (graph6 N{L[aKeaXUIFQ_`AeGW, vertex order as decoded). -/
def AR : Matrix (Fin 15) (Fin 15) ℚ :=
  !![0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0;
    1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0;
    1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1;
    1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1;
    0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0;
    0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0;
    1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0;
    0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1;
    0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0;
    1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0;
    0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0;
    0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0;
    0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1;
    1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1;
    0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0]

/-- Congruence matrix P (from search/cert.py). -/
def PR : Matrix (Fin 15) (Fin 15) ℚ :=
  !![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-1/2), (1/2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (1/2), (-1/2), (-1/2), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -2, 1, 2, -4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    (-1/2), (3/4), (-1/2), 0, (-1/4), 1, (-1/4), 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 3, -2, 0, -2, 4, -1, -1, 0, 0, 0, 0, 0, 0, 0;
    (1/4), (1/4), (-1/2), 0, (-1/2), 0, (1/4), (1/4), 0, 0, 0, 0, 0, 0, 0;
    (-1/2), (-1/2), (1/2), (-1/2), 0, 0, (1/2), 0, 1, 0, 0, 0, 0, 0, 0;
    (1/4), (-1/4), (-1/4), (-1/4), (1/2), (-1/2), (-1/4), (1/2), (-1/2), 1, 0, 0, 0, 0, 0;
    (-2/3), (-1/3), (2/3), (-1/3), (2/3), (-2/3), (2/3), (2/3), (-2/3), (-2/3), 1, 0, 0, 0, 0;
    (-1/4), (3/8), (-1/4), (3/8), (-1/4), (-1/4), (-1/4), (-1/4), (-1/4), (-1/4), (3/8), 1, 0, 0, 0;
    (-3/10), (1/5), (-3/10), (-3/10), (1/5), (-3/10), (1/5), (-3/10), (1/5), (1/5), (-3/10), (1/5), 1, 0, 0;
    (1/4), (-1/3), (-1/4), (-1/4), (-1/3), (1/4), (-1/3), (-1/4), (1/6), (1/6), (1/4), (1/6), (-1/6), 1, 0;
    (-2/7), (-2/7), (2/7), (2/7), (-2/7), (-2/7), (-2/7), (2/7), (1/7), (1/7), (-2/7), (1/7), (-1/7), (-1/7), 1]

/-- Diagonal D with P A P^T = D. -/
def DR : Fin 15 → ℚ :=
  ![2, (-1/2), -2, (1/2), -8, (1/2), -8, (1/2), 1, (3/4), (8/3), (5/8), (3/5), (7/12), (4/7)]

/-- Unit lower-triangular factor of P. -/
def LR : Matrix (Fin 15) (Fin 15) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-1/2), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (1/2), -1, (-1/2), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -2, 3, 2, -4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-1/2), (5/4), (-1/2), 0, (-1/4), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 4, -2, 0, -2, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    (1/4), 0, (-1/2), 0, (-1/2), 0, (3/4), 1, 0, 0, 0, 0, 0, 0, 0;
    (-1/2), 0, (1/2), (-1/2), 0, 0, (1/2), (1/2), 1, 0, 0, 0, 0, 0, 0;
    (1/4), (-1/2), (-1/4), (-1/4), (1/2), (-1/2), (-3/4), (-1/4), (-1/2), 1, 0, 0, 0, 0, 0;
    (-2/3), (1/3), (2/3), (-1/3), (2/3), (-2/3), 0, (2/3), (-2/3), (-2/3), 1, 0, 0, 0, 0;
    (-1/4), (5/8), (-1/4), (3/8), (-1/4), (-1/4), 0, (-1/4), (-1/4), (-1/4), (3/8), 1, 0, 0, 0;
    (-3/10), (1/2), (-3/10), (-3/10), (1/5), (-3/10), 0, (-3/10), (1/5), (1/5), (-3/10), (1/5), 1, 0, 0;
    (1/4), (-7/12), (-1/4), (-1/4), (-1/3), (1/4), 0, (-1/4), (1/6), (1/6), (1/4), (1/6), (-1/6), 1, 0;
    (-2/7), 0, (2/7), (2/7), (-2/7), (-2/7), 0, (2/7), (1/7), (1/7), (-2/7), (1/7), (-1/7), (-1/7), 1]

/-- Unit upper-triangular factor of P. -/
def UR : Matrix (Fin 15) (Fin 15) ℚ :=
  !![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Indices of the positive entries of D. -/
def posR : Fin 11 → Fin 15 := ![0, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14]

/-- Indices of the negative entries of D. -/
def negR : Fin 4 → Fin 15 := ![1, 2, 4, 6]

/-! ## Graph R -/

theorem AR_01 : ∀ i j : Fin 15, AR i j = 0 ∨ AR i j = 1 := by
  have h : ∀ i j : Fin 15, (AR i j = 0 ∨ AR i j = 1 : Bool) := by decide +kernel
  exact fun i j => of_decide_eq_true (h i j)
theorem AR_symm : ARᵀ = AR := by decide +kernel
theorem AR_diag : ∀ i : Fin 15, AR i i = 0 := by decide +kernel

theorem AR_isAdj : AR.IsAdjMatrix where
  zero_or_one := AR_01
  symm := AR_symm
  apply_diag := AR_diag

/-- The graph R as a SimpleGraph on Fin 15. -/
abbrev GR : SimpleGraph (Fin 15) := AR_isAdj.toGraph

theorem GR_reduced : IsReduced GR :=
  isReduced_of_mat AR_isAdj
    (fun i => of_decide_eq_true ((by decide +kernel : ∀ i : Fin 15, (∃ j, AR i j = 1 : Bool)) i))
    (fun i j hij => of_decide_eq_true ((by decide +kernel :
      ∀ i j : Fin 15, (i ≠ j → ∃ k, AR i k ≠ AR j k : Bool)) i j) hij)

/-- The congruence certificate P A P^T = D, checked exactly over Q. -/
theorem certR : PR * AR * PRᵀ = diagonal DR := by decide +kernel

theorem PR_eq_LU : PR = LR * UR := by decide +kernel

theorem det_PR : PR.det = 1 :=
  det_of_LU PR LR UR PR_eq_LU
    (fun i j hij => of_decide_eq_true ((by decide +kernel :
      ∀ i j : Fin 15, (i < j → LR i j = 0 : Bool)) i j) hij)
    (fun i j hij => of_decide_eq_true ((by decide +kernel :
      ∀ i j : Fin 15, (j < i → UR i j = 0 : Bool)) i j) hij)
    (by decide +kernel) (by decide +kernel)

/-- D has 11 positive and 4 negative entries. -/
theorem DR_signs : (∀ j, 0 < DR (posR j)) ∧ (∀ j, DR (negR j) < 0) ∧
    Function.Injective posR ∧ Function.Injective negR := by
  exact ⟨by decide +kernel, by decide +kernel,
    (fun a b hab => of_decide_eq_true ((by decide +kernel : ∀ a b : Fin 11, (posR a = posR b → a = b : Bool)) a b) hab),
    (fun a b hab => of_decide_eq_true ((by decide +kernel : ∀ a b : Fin 4, (negR a = negR b → a = b : Bool)) a b) hab)⟩

/-- **Inertia of R is (n+, n0, n-) = (11, 0, 4).** -/
theorem R_inertia :
    Fintype.card {i // 0 < (GR.isHermitian_adjMatrix ℝ).eigenvalues i} = 11 ∧
      Fintype.card {i // (GR.isHermitian_adjMatrix ℝ).eigenvalues i = 0} = 0 ∧
      Fintype.card {i // (GR.isHermitian_adjMatrix ℝ).eigenvalues i < 0} = 4 :=
  inertia_of_cert _ AR (adjMatrix_toGraph AR_isAdj) PR DR posR negR
    (by decide +kernel) DR_signs.1 (by decide +kernel) DR_signs.2.1

end Lab.InertiaN4
