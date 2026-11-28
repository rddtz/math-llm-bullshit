import Erdos458.Basic

/-!
# Erdos 458: gaps with two prime-power bases

For consecutive primes `p < p'`, `Ineq p p'` is equivalent to `prod gapBases < p`
(`ineq_iff`). Here we treat the case of exactly two bases `q1 != q2` with gap powers
`q1 ^ a1, q2 ^ a2` in `(p, p')`:

* `ineq_of_two_bases`: if not both exponents equal `2`, then `Ineq p p'`.
* `two_bases_iff`: `Ineq p p'` iff not both exponents equal `2`.
* `ineq_of_sum_inv_exp`: general criterion
  `(sum_{q in gapBases} 1 / a_q) * log (2 p) < log p -> Ineq p p'`,
  where `a_q = Nat.log q (p' - 1)` is the exponent of the gap power of `q`.
-/

namespace Erdos458

/-! ## Arithmetic core -/

/-- If `q1 ^ a1 < 2 p` and `q2 ^ a2 < 2 p` with `a1 >= 3`, `a2 >= 2` and `p >= 32`, then
`q1 * q2 < p`. Proof: `(q1 q2)^6 = (q1^3)^2 (q2^2)^3 < (2p)^5 = 32 p^5 <= p^6`. -/
lemma two_bases_core {p q1 q2 a1 a2 : ℕ} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (ha1 : 3 ≤ a1) (ha2 : 2 ≤ a2) (h1 : q1 ^ a1 < 2 * p) (h2 : q2 ^ a2 < 2 * p)
    (hp : 32 ≤ p) : q1 * q2 < p := by
  have e1 : q1 ^ 3 < 2 * p := lt_of_le_of_lt (Nat.pow_le_pow_right hq1 ha1) h1
  have e2 : q2 ^ 2 < 2 * p := lt_of_le_of_lt (Nat.pow_le_pow_right hq2 ha2) h2
  have f1 : (q1 ^ 3) ^ 2 < (2 * p) ^ 2 := Nat.pow_lt_pow_left e1 (by norm_num)
  have f2 : (q2 ^ 2) ^ 3 < (2 * p) ^ 3 := Nat.pow_lt_pow_left e2 (by norm_num)
  have hpow : (q1 * q2) ^ 6 < p ^ 6 := by
    calc (q1 * q2) ^ 6 = (q1 ^ 3) ^ 2 * (q2 ^ 2) ^ 3 := by ring
      _ < (2 * p) ^ 2 * (2 * p) ^ 3 := mul_lt_mul'' f1 f2 (Nat.zero_le _) (Nat.zero_le _)
      _ = 32 * p ^ 5 := by ring
      _ ≤ p * p ^ 5 := Nat.mul_le_mul_right _ hp
      _ = p ^ 6 := by ring
  exact (Nat.pow_lt_pow_iff_left (by norm_num)).1 hpow

/-! ## Small primes -/

/-- Finite check: the inequality holds at every pair of consecutive primes with `p < 32`
(checked by kernel reduction, `decide +kernel`; no `native_decide`). -/
lemma small_check : ∀ p ∈ Finset.range 32, ∀ p' ∈ Finset.range 64,
    (p.Prime ∧ p'.Prime ∧ p < p' ∧ ∀ m ∈ Finset.Ioo p p', ¬ m.Prime) →
    ∏ q ∈ gapBases p p', q < p := by
  decide +kernel

/-- `Ineq p p'` holds for consecutive primes with `p < 32`. -/
theorem ineq_of_lt_32 {p p' : ℕ} (h : Consec p p') (hp : p < 32) : Ineq p p' := by
  rw [ineq_iff h]
  have h2p := h.le_two_mul
  obtain ⟨hpp, hpp', hlt, hno⟩ := h
  exact small_check p (Finset.mem_range.2 hp) p' (Finset.mem_range.2 (by omega))
    ⟨hpp, hpp', hlt, fun m hm => hno m (Finset.mem_Ioo.1 hm).1 (Finset.mem_Ioo.1 hm).2⟩

/-! ## Two bases -/

/-- **Two bases, `p >= 32`.** If `gapBases p p' = {q1, q2}` with `q1 != q2`, gap powers
`q1 ^ a1, q2 ^ a2` (`a_i >= 2`) and not both exponents equal to `2`, then `Ineq p p'`. -/
theorem ineq_of_two_bases_of_ge {p p' q1 q2 a1 a2 : ℕ} (h : Consec p p')
    (hG : gapBases p p' = {q1, q2}) (hne : q1 ≠ q2)
    (ha1 : 2 ≤ a1) (h1l : p < q1 ^ a1) (h1r : q1 ^ a1 < p')
    (ha2 : 2 ≤ a2) (h2l : p < q2 ^ a2) (h2r : q2 ^ a2 < p')
    (hnot : ¬ (a1 = 2 ∧ a2 = 2)) (hp : 32 ≤ p) : Ineq p p' := by
  rw [ineq_iff h, hG, Finset.prod_pair hne]
  have h2p := h.le_two_mul
  have hq1 : q1.Prime := gapBases_prime (by rw [hG]; simp : q1 ∈ gapBases p p')
  have hq2 : q2.Prime := gapBases_prime (by rw [hG]; simp : q2 ∈ gapBases p p')
  rcases (by omega : 3 ≤ a1 ∨ 3 ≤ a2) with h3 | h3
  · exact two_bases_core hq1.pos hq2.pos h3 ha2 (by omega) (by omega) hp
  · rw [mul_comm]
    exact two_bases_core hq2.pos hq1.pos h3 ha1 (by omega) (by omega) hp

/-- **Two bases, all `p`.** Same as `ineq_of_two_bases_of_ge` without `p >= 32`
(the case `p < 32` is `ineq_of_lt_32`). -/
theorem ineq_of_two_bases {p p' q1 q2 a1 a2 : ℕ} (h : Consec p p')
    (hG : gapBases p p' = {q1, q2}) (hne : q1 ≠ q2)
    (ha1 : 2 ≤ a1) (h1l : p < q1 ^ a1) (h1r : q1 ^ a1 < p')
    (ha2 : 2 ≤ a2) (h2l : p < q2 ^ a2) (h2r : q2 ^ a2 < p')
    (hnot : ¬ (a1 = 2 ∧ a2 = 2)) : Ineq p p' := by
  rcases Nat.lt_or_ge p 32 with hp | hp
  · exact ineq_of_lt_32 h hp
  · exact ineq_of_two_bases_of_ge h hG hne ha1 h1l h1r ha2 h2l h2r hnot hp

/-- **Characterization for two bases.** `Ineq p p'` holds iff not both exponents are `2`. -/
theorem two_bases_iff {p p' q1 q2 a1 a2 : ℕ} (h : Consec p p')
    (hG : gapBases p p' = {q1, q2}) (hne : q1 ≠ q2)
    (ha1 : 2 ≤ a1) (h1l : p < q1 ^ a1) (h1r : q1 ^ a1 < p')
    (ha2 : 2 ≤ a2) (h2l : p < q2 ^ a2) (h2r : q2 ^ a2 < p') :
    Ineq p p' ↔ ¬ (a1 = 2 ∧ a2 = 2) := by
  constructor
  · rintro hI ⟨rfl, rfl⟩
    have hq1 : q1.Prime := gapBases_prime (by rw [hG]; simp : q1 ∈ gapBases p p')
    have hq2 : q2.Prime := gapBases_prime (by rw [hG]; simp : q2 ∈ gapBases p p')
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact two_squares_not_ineq h hq1 hq2 hlt h1l h2r hI
    · exact two_squares_not_ineq h hq2 hq1 hlt h2l h1r hI
  · exact ineq_of_two_bases h hG hne ha1 h1l h1r ha2 h2l h2r

/-! ## General criterion -/

/-- The exponent of the gap power of `q` is `Nat.log q (p' - 1)`. -/
lemma gap_exp_eq_log {p p' q a : ℕ} (h : Consec p p') (hq : 2 ≤ q)
    (h1 : p < q ^ a) (h2 : q ^ a < p') : Nat.log q (p' - 1) = a := by
  have h2p := h.le_two_mul
  rw [Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)]
  have hmul : q ^ (a + 1) = q ^ a * q := pow_succ q a
  have hmul2 : q ^ a * 2 ≤ q ^ a * q := Nat.mul_le_mul_left _ hq
  omega

/-- **General criterion.** With `a_q = Nat.log q (p' - 1)` the exponent of the gap power of
`q`, if `(sum_{q in gapBases p p'} 1 / a_q) * log (2 p) < log p` then `Ineq p p'`. -/
theorem ineq_of_sum_inv_exp {p p' : ℕ} (h : Consec p p')
    (hS : (∑ q ∈ gapBases p p', (1 : ℝ) / (Nat.log q (p' - 1) : ℝ)) * Real.log (2 * p)
      < Real.log p) : Ineq p p' := by
  rw [ineq_iff h]
  have h2p := h.le_two_mul
  have hpos : ∀ q ∈ gapBases p p', 0 < q := fun q hq => (gapBases_prime hq).pos
  have hP : 0 < ∏ q ∈ gapBases p p', q := Finset.prod_pos hpos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast h.1.pos
  have key : ∀ q ∈ gapBases p p',
      Real.log q ≤ 1 / (Nat.log q (p' - 1) : ℝ) * Real.log (2 * p) := by
    intro q hq
    obtain ⟨hqp, a, ha2, ha3, ha4⟩ := mem_gapBases.1 hq
    rw [gap_exp_eq_log h hqp.two_le ha3 ha4]
    have hle : q ^ a ≤ 2 * p := by omega
    have hle' : ((q : ℝ)) ^ a ≤ 2 * (p : ℝ) := by exact_mod_cast hle
    have hqr : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    have hlog : (a : ℝ) * Real.log q ≤ Real.log (2 * p) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hle'
    have ha : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ ha]
    linarith
  have hsum : Real.log ((∏ q ∈ gapBases p p', q : ℕ) : ℝ) ≤
      (∑ q ∈ gapBases p p', (1 : ℝ) / (Nat.log q (p' - 1) : ℝ)) * Real.log (2 * p) := by
    rw [Nat.cast_prod, Real.log_prod (fun q hq => Nat.cast_ne_zero.2 (hpos q hq).ne'),
      Finset.sum_mul]
    exact Finset.sum_le_sum key
  have hlt := (Real.log_lt_log_iff (by exact_mod_cast hP) hp0).1 (lt_of_le_of_lt hsum hS)
  exact_mod_cast hlt

end Erdos458
