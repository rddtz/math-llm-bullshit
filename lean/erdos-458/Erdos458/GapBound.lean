import Erdos458.Basic

/-!
# Consequences of a prime-gap bound

`GapBound c` says `p' - p <= c * sqrt p * log p` for consecutive primes `p < p'`, `p > 3`.
Under RH this holds with `c = 0.88` (Carneiro-Milinovich-Soundararajan 2019); here it is
only a hypothesis, never an axiom.

Main results:
* `gap_gt_of_two_powers` (no hypothesis): two `l`-th powers `u^l < v^l` strictly inside
  `(p, p')` force `l * u^(l-1) < p' - p`.
* `cube_gap_gt_of_two_powers` (no hypothesis): for `l >= 3` this gives
  `27 * p^2 < (p' - p)^3`, i.e. `p' - p > 3 * p^(2/3)`.
* `log_cube_le_sqrt`: `(log x)^3 <= 27 * sqrt x` for `x >= 1`.
* `no_two_powers_of_gapBound`: under `GapBound c` with `0 <= c < 1`, no gap between
  consecutive primes contains two distinct `l`-th powers with `l >= 3`.
* `no_two_powers_of_gapBound_088`: the case `c = 0.88`.
-/

namespace Erdos458

/-- Prime-gap bound with constant `c`, taken as a hypothesis. -/
def GapBound (c : ℝ) : Prop :=
  ∀ p p', Consec p p' → 3 < p → ((p' : ℝ) - p) ≤ c * Real.sqrt p * Real.log p

/-! ## Elementary part -/

/-- `(u+1)^(n+1) >= u^(n+1) + (n+1) * u^n`. -/
lemma pow_succ_add_ge (u n : ℕ) : u ^ (n + 1) + (n + 1) * u ^ n ≤ (u + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : u ^ (n + 1 + 1) = u ^ n * u * u := by ring
    have e2 : u ^ (n + 1) = u ^ n * u := by ring
    have e3 : (u + 1) ^ (n + 1 + 1) = (u + 1) ^ (n + 1) * (u + 1) := by ring
    rw [e2] at ih
    rw [e1, e3, e2]
    have h := Nat.mul_le_mul_right (u + 1) ih
    have h0 : 0 ≤ (n + 1) * u ^ n := Nat.zero_le _
    nlinarith [h, h0]

/-- `v^(n+1) - u^(n+1) >= (n+1) * u^n` for `u < v`. -/
lemma pow_sub_pow_ge {u v : ℕ} (huv : u < v) (n : ℕ) :
    u ^ (n + 1) + (n + 1) * u ^ n ≤ v ^ (n + 1) :=
  le_trans (pow_succ_add_ge u n) (Nat.pow_le_pow_left huv (n + 1))

/-- **Theorem 1 (general).** Two `l`-th powers `u^l < v^l` strictly inside `(p, p')`
force `l * u^(l-1) < p' - p`. -/
theorem gap_gt_of_two_powers {p p' u v l : ℕ} (hl : 1 ≤ l) (huv : u < v)
    (h1 : p < u ^ l) (h2 : v ^ l < p') : l * u ^ (l - 1) < p' - p := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have := pow_sub_pow_ge huv n
  omega

/-- **Theorem 1 (cube form).** For `l >= 3`, two `l`-th powers strictly inside `(p, p')`
give `27 * p^2 < (p' - p)^3`, i.e. `p' - p > 3 * p^(2/3)`. -/
theorem cube_gap_gt_of_two_powers {p p' u v l : ℕ} (hl : 3 ≤ l) (huv : u < v)
    (h1 : p < u ^ l) (h2 : v ^ l < p') : 27 * p ^ 2 < (p' - p) ^ 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 3 := ⟨l - 3, by omega⟩
  have hd := gap_gt_of_two_powers (by omega) huv h1 h2
  rw [show k + 3 - 1 = k + 2 by omega] at hd
  have hu : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · rw [h0, zero_pow (by omega)] at h1; omega
    · exact h0
  have h27 : 27 ≤ (k + 3) ^ 3 := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ (k + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hk : 1 ≤ u ^ k := Nat.one_le_iff_ne_zero.2 (pow_pos hu k).ne'
  have A : 27 * (u ^ (k + 3)) ^ 2 ≤ ((k + 3) * u ^ (k + 2)) ^ 3 := by
    have e1 : ((k + 3) * u ^ (k + 2)) ^ 3 = (k + 3) ^ 3 * ((u ^ (k + 3)) ^ 2 * u ^ k) := by
      ring
    rw [e1]
    calc 27 * (u ^ (k + 3)) ^ 2 = 27 * ((u ^ (k + 3)) ^ 2 * 1) := by ring
      _ ≤ (k + 3) ^ 3 * ((u ^ (k + 3)) ^ 2 * u ^ k) :=
        Nat.mul_le_mul h27 (Nat.mul_le_mul_left _ hk)
  have B : p ^ 2 < (u ^ (k + 3)) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
  have C : ((k + 3) * u ^ (k + 2)) ^ 3 < (p' - p) ^ 3 := Nat.pow_lt_pow_left hd (by norm_num)
  omega

/-! ## Real analysis: `(log x)^3 <= 27 sqrt x` -/

/-- `(log x)^3 <= 27 * sqrt x` for `x >= 1`. Proof: with `t = log x`,
`exp (t/6) >= e * (t/6) >= 2 * (t/6)`, so `sqrt x = exp (t/2) = exp (t/6)^3 >= t^3 / 27`. -/
theorem log_cube_le_sqrt {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 3 ≤ 27 * Real.sqrt x := by
  set t := Real.log x with ht_def
  have ht : 0 ≤ t := Real.log_nonneg hx
  have hx' : 0 < x := by linarith
  have he : Real.exp t = x := Real.exp_log hx'
  have hs : Real.sqrt x = Real.exp (t / 2) := by
    have h2 : Real.exp (t / 2) ^ 2 = x := by
      rw [sq, ← Real.exp_add, add_halves, he]
    rw [← h2, Real.sqrt_sq (Real.exp_pos _).le]
  have hy : 2 * (t / 6) ≤ Real.exp (t / 6) := by
    have h1 : t / 6 - 1 + 1 ≤ Real.exp (t / 6 - 1) := Real.add_one_le_exp _
    have h2 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
    have h3 : Real.exp (t / 6) = Real.exp (t / 6 - 1) * Real.exp 1 := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3]
    have hm : 2 * (t / 6) ≤ (t / 6) * Real.exp 1 := by
      nlinarith [mul_le_mul_of_nonneg_left h2 ht]
    calc 2 * (t / 6) ≤ (t / 6) * Real.exp 1 := hm
      _ ≤ Real.exp (t / 6 - 1) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos 1).le
  have h3 : Real.exp (t / 2) = Real.exp (t / 6) ^ 3 := by
    rw [show t / 2 = t / 6 + t / 6 + t / 6 by ring, Real.exp_add, Real.exp_add]; ring
  have h4 : (2 * (t / 6)) ^ 3 ≤ Real.exp (t / 6) ^ 3 := pow_le_pow_left₀ (by linarith) hy 3
  have h5 : (2 * (t / 6)) ^ 3 = t ^ 3 / 27 := by ring
  rw [hs, h3]
  linarith

/-! ## Consequence of the gap bound -/

/-- **Theorem 2.** Under `GapBound c` with `0 <= c < 1`, no gap between consecutive primes
contains two distinct `l`-th powers with `l >= 3`. -/
theorem no_two_powers_of_gapBound {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (H : GapBound c)
    {p p' u v l : ℕ} (h : Consec p p') (hl : 3 ≤ l) (huv : u < v)
    (h1 : p < u ^ l) (h2 : v ^ l < p') : False := by
  have hlt : p < p' := h.2.2.1
  by_cases hp : p ≤ 3
  · have h2p := h.le_two_mul
    have hu : u ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at h1
      omega
    have hv3 : 8 ≤ v ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ v ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hvl : v ^ 3 ≤ v ^ l := Nat.pow_le_pow_right (by omega) hl
    omega
  · push Not at hp
    have hcube := cube_gap_gt_of_two_powers hl huv h1 h2
    have hd : (27 : ℝ) * (p : ℝ) ^ 2 < ((p' : ℝ) - p) ^ 3 := by
      rw [← Nat.cast_sub hlt.le]
      exact_mod_cast hcube
    have hG := H p p' h hp
    have hpx : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    have hL := log_cube_le_sqrt hpx
    have hlog0 : 0 ≤ Real.log p := Real.log_nonneg hpx
    have hs0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
    have hss : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by positivity)
    have hd0 : (0 : ℝ) ≤ (p' : ℝ) - p := sub_nonneg.2 (by exact_mod_cast hlt.le)
    have h3 : ((p' : ℝ) - p) ^ 3 ≤ (c * Real.sqrt p * Real.log p) ^ 3 :=
      pow_le_pow_left₀ hd0 hG 3
    have h4 : (c * Real.sqrt p * Real.log p) ^ 3 ≤
        c ^ 3 * (Real.sqrt p ^ 3 * (27 * Real.sqrt p)) := by
      rw [mul_pow, mul_pow, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc0 3)
      exact mul_le_mul_of_nonneg_left hL (by positivity)
    have h5 : Real.sqrt p ^ 3 * (27 * Real.sqrt p) = 27 * (p : ℝ) ^ 2 := by
      have : Real.sqrt p ^ 3 * (27 * Real.sqrt p) = 27 * (Real.sqrt p ^ 2) ^ 2 := by ring
      rw [this, hss]
    rw [h5] at h4
    have hc3 : c ^ 3 < 1 := pow_lt_one₀ hc0 hc1 (by norm_num)
    have hp2 : (0 : ℝ) < 27 * (p : ℝ) ^ 2 :=
      mul_pos (by norm_num) (pow_pos (by linarith) 2)
    have h6 := mul_lt_mul_of_pos_right hc3 hp2
    linarith

/-- **Theorem 2 (RH constant).** Under `GapBound 0.88` (which holds under RH by
Carneiro-Milinovich-Soundararajan), no gap between consecutive primes contains two distinct
`l`-th powers with `l >= 3`. -/
theorem no_two_powers_of_gapBound_088 (H : GapBound 0.88) {p p' : ℕ} (h : Consec p p') :
    ¬ ∃ u v l, 3 ≤ l ∧ u < v ∧ p < u ^ l ∧ v ^ l < p' := by
  rintro ⟨u, v, l, hl, huv, h1, h2⟩
  exact no_two_powers_of_gapBound (by norm_num) (by norm_num) H h hl huv h1 h2

end Erdos458
