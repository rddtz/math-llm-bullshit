import Erdos458.Basic
import Erdos458.TwoBases
import Erdos458.GapBound

/-!
# Erdos 458: the case `S < 1`

Notation: for consecutive primes `p < p'` and `q in gapBases p p'`, `a_q = Nat.log q (p' - 1)`
is the exponent of the gap power of `q` (`gap_exp_eq_log`),
`S = sum_{q in gapBases p p'} 1 / a_q` and `L = lcm_{q in gapBases p p'} a_q`.

Main results:
* `one_sub_sum_inv_ge_inv_lcm` (no hypotheses): for positive naturals `a_i` with
  `S = sum 1 / a_i < 1`, `1 / L <= 1 - S`, where `L = lcm a_i`.
* `sqrt_lt_mul_lcm_of_not_ineq`: under `GapBound c`, if `p > 3`, `S < 1` and the inequality
  fails (`p <= prod gapBases`), then `sqrt p < c * L`.
* `ineq_of_mul_lcm_le_sqrt`: under `GapBound c`, if `p > 3`, `S < 1` and `c * L <= sqrt p`,
  then `Ineq p p'`.
-/

namespace Erdos458

/-! ## Arithmetic lemma -/

/-- The lcm of a finset of positive naturals is positive. -/
lemma lcm_pos_of_pos {ι : Type*} (s : Finset ι) (a : ι → ℕ) (ha : ∀ i ∈ s, 0 < a i) :
    0 < s.lcm a := by
  rw [Nat.pos_iff_ne_zero, Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨i, hi, h0⟩
  exact (ha i hi).ne' h0

/-- **Arithmetic lemma.** For positive naturals `a_i` with `S = sum 1 / a_i < 1`,
`1 - S >= 1 / L` where `L = lcm a_i`. Reason: `S * L` is an integer `N < L`. -/
theorem one_sub_sum_inv_ge_inv_lcm {ι : Type*} (s : Finset ι) (a : ι → ℕ)
    (ha : ∀ i ∈ s, 0 < a i) (hS : ∑ i ∈ s, (1 : ℝ) / (a i : ℝ) < 1) :
    1 / ((s.lcm a : ℕ) : ℝ) ≤ 1 - ∑ i ∈ s, (1 : ℝ) / (a i : ℝ) := by
  have hLpos : (0 : ℝ) < ((s.lcm a : ℕ) : ℝ) := by exact_mod_cast lcm_pos_of_pos s a ha
  have hN : (∑ i ∈ s, (1 : ℝ) / (a i : ℝ)) * ((s.lcm a : ℕ) : ℝ) =
      ((∑ i ∈ s, s.lcm a / a i : ℕ) : ℝ) := by
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Nat.cast_div (Finset.dvd_lcm hi) (by exact_mod_cast (ha i hi).ne')]
    ring
  have hNL : (∑ i ∈ s, s.lcm a / a i) < s.lcm a := by
    have h1 : (∑ i ∈ s, (1 : ℝ) / (a i : ℝ)) * ((s.lcm a : ℕ) : ℝ) <
        1 * ((s.lcm a : ℕ) : ℝ) := mul_lt_mul_of_pos_right hS hLpos
    rw [hN, one_mul] at h1
    exact_mod_cast h1
  have hNL' : ((∑ i ∈ s, s.lcm a / a i : ℕ) : ℝ) + 1 ≤ ((s.lcm a : ℕ) : ℝ) := by
    exact_mod_cast hNL
  rw [div_le_iff₀ hLpos, sub_mul, hN]
  linarith

/-! ## Main theorem -/

/-- **Main theorem (`S < 1`).** Under `GapBound c`, for consecutive primes `p < p'` with
`p > 3` and `S = sum_{q in gapBases} 1 / a_q < 1`, failure of the inequality
(`p <= prod gapBases`) forces `sqrt p < c * L`, where `L = lcm_{q in gapBases} a_q`. -/
theorem sqrt_lt_mul_lcm_of_not_ineq {c : ℝ} (H : GapBound c) {p p' : ℕ} (h : Consec p p')
    (hp3 : 3 < p)
    (hS : ∑ q ∈ gapBases p p', (1 : ℝ) / (Nat.log q (p' - 1) : ℝ) < 1)
    (hfail : p ≤ ∏ q ∈ gapBases p p', q) :
    Real.sqrt p < c * (((gapBases p p').lcm (fun q => Nat.log q (p' - 1)) : ℕ) : ℝ) := by
  have hlt : p < p' := h.2.2.1
  have hpos : ∀ q ∈ gapBases p p', 0 < q := fun q hq => (gapBases_prime hq).pos
  have hexp : ∀ q ∈ gapBases p p', 2 ≤ Nat.log q (p' - 1) ∧ q ^ Nat.log q (p' - 1) < p' := by
    intro q hq
    obtain ⟨hqp, a, ha2, ha3, ha4⟩ := mem_gapBases.1 hq
    rw [gap_exp_eq_log h hqp.two_le ha3 ha4]
    exact ⟨ha2, ha4⟩
  -- an empty set of bases gives `prod = 1 < p`, so failure forces a nonempty set
  have hne : (gapBases p p').Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.prod_empty] at hfail
    omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp'0 : (0 : ℝ) < p' := by exact_mod_cast (by omega : 0 < p')
  -- each base: `q ^ a_q < p'`, so `log q < (1 / a_q) * log p'`
  have key : ∀ q ∈ gapBases p p',
      Real.log q < 1 / (Nat.log q (p' - 1) : ℝ) * Real.log p' := by
    intro q hq
    obtain ⟨ha2, hqa⟩ := hexp q hq
    have hqr : (0 : ℝ) < q := by exact_mod_cast hpos q hq
    have hqa' : (q : ℝ) ^ Nat.log q (p' - 1) < p' := by exact_mod_cast hqa
    have hlog : (Nat.log q (p' - 1) : ℝ) * Real.log q < Real.log p' := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by positivity) hqa'
    have ha : (0 : ℝ) < (Nat.log q (p' - 1) : ℝ) := by exact_mod_cast (by omega : 0 < Nat.log q (p' - 1))
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ ha]
    linarith
  -- product to sum of logs: `log (prod q) < S * log p'`
  have hsum : Real.log ((∏ q ∈ gapBases p p', q : ℕ) : ℝ) <
      (∑ q ∈ gapBases p p', (1 : ℝ) / (Nat.log q (p' - 1) : ℝ)) * Real.log p' := by
    rw [Nat.cast_prod, Real.log_prod (fun q hq => Nat.cast_ne_zero.2 (hpos q hq).ne'),
      Finset.sum_mul]
    exact Finset.sum_lt_sum_of_nonempty hne key
  set S := ∑ q ∈ gapBases p p', (1 : ℝ) / (Nat.log q (p' - 1) : ℝ) with hSdef
  have hP : (p : ℝ) ≤ ((∏ q ∈ gapBases p p', q : ℕ) : ℝ) := by exact_mod_cast hfail
  have h1 : Real.log p < S * Real.log p' := lt_of_le_of_lt (Real.log_le_log hp0 hP) hsum
  -- `p * log (p' / p) <= p' - p`
  have hlogdiff : (p : ℝ) * (Real.log p' - Real.log p) ≤ (p' : ℝ) - p := by
    have hl := Real.log_le_sub_one_of_pos (div_pos hp'0 hp0)
    rw [Real.log_div hp'0.ne' hp0.ne'] at hl
    have e : (p : ℝ) * ((p' : ℝ) / p - 1) = (p' : ℝ) - p := by field_simp
    calc (p : ℝ) * (Real.log p' - Real.log p) ≤ (p : ℝ) * ((p' : ℝ) / p - 1) :=
          mul_le_mul_of_nonneg_left hl hp0.le
      _ = (p' : ℝ) - p := e
  have hgap := H p p' h hp3
  have hsp0 : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  have hss : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
  have hlp : 0 < Real.log p :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < p) : (1 : ℝ) < p)
  -- `sqrt p * log (p' / p) <= c * log p`
  have h2 : Real.sqrt p * (Real.log p' - Real.log p) ≤ c * Real.log p := by
    have h3 : Real.sqrt p * (Real.sqrt p * (Real.log p' - Real.log p)) ≤
        Real.sqrt p * (c * Real.log p) := by
      rw [← mul_assoc, hss]
      calc (p : ℝ) * (Real.log p' - Real.log p) ≤ (p' : ℝ) - p := hlogdiff
        _ ≤ c * Real.sqrt p * Real.log p := hgap
        _ = Real.sqrt p * (c * Real.log p) := by ring
    exact le_of_mul_le_mul_left h3 hsp0
  have hdiff0 : 0 ≤ Real.log p' - Real.log p :=
    sub_nonneg.2 (Real.log_le_log hp0 (by exact_mod_cast hlt.le))
  -- `(1 - S) * log p < S * log (p' / p) <= log (p' / p)`
  have h4 : (1 - S) * Real.log p < Real.log p' - Real.log p := by
    have h5 : S * (Real.log p' - Real.log p) ≤ 1 * (Real.log p' - Real.log p) :=
      mul_le_mul_of_nonneg_right hS.le hdiff0
    linarith
  -- arithmetic lemma: `1 <= (1 - S) * L`
  set L := (gapBases p p').lcm (fun q => Nat.log q (p' - 1)) with hLdef
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast lcm_pos_of_pos (gapBases p p') (fun q => Nat.log q (p' - 1))
      (fun q hq => by have := (hexp q hq).1; omega)
  have hL : 1 / (L : ℝ) ≤ 1 - S :=
    one_sub_sum_inv_ge_inv_lcm (gapBases p p') (fun q => Nat.log q (p' - 1))
      (fun q hq => by have := (hexp q hq).1; omega) hS
  rw [div_le_iff₀ hLpos] at hL
  -- `sqrt p * (1 - S) < c`
  have h6 : Real.sqrt p * (1 - S) < c := by
    have h7 : Real.sqrt p * (1 - S) * Real.log p < c * Real.log p := by
      calc Real.sqrt p * (1 - S) * Real.log p = Real.sqrt p * ((1 - S) * Real.log p) := by ring
        _ < Real.sqrt p * (Real.log p' - Real.log p) := mul_lt_mul_of_pos_left h4 hsp0
        _ ≤ c * Real.log p := h2
    exact lt_of_mul_lt_mul_right h7 hlp.le
  calc Real.sqrt p ≤ Real.sqrt p * ((1 - S) * L) := le_mul_of_one_le_right hsp0.le hL
    _ = Real.sqrt p * (1 - S) * L := by ring
    _ < c * L := mul_lt_mul_of_pos_right h6 hLpos

/-! ## Corollary -/

/-- **Corollary.** Under `GapBound c`, for consecutive primes `p < p'` with `p > 3` and
`S < 1`, if `c * L <= sqrt p` then `Ineq p p'`. -/
theorem ineq_of_mul_lcm_le_sqrt {c : ℝ} (H : GapBound c) {p p' : ℕ} (h : Consec p p')
    (hp3 : 3 < p)
    (hS : ∑ q ∈ gapBases p p', (1 : ℝ) / (Nat.log q (p' - 1) : ℝ) < 1)
    (hcL : c * (((gapBases p p').lcm (fun q => Nat.log q (p' - 1)) : ℕ) : ℝ) ≤ Real.sqrt p) :
    Ineq p p' := by
  rw [ineq_iff h]
  by_contra hc
  rw [not_lt] at hc
  exact absurd hcL (not_le.2 (sqrt_lt_mul_lcm_of_not_ineq H h hp3 hS hc))

end Erdos458
