import Mathlib

/-!
# Partial results on Erdos Problem 458

Notation: `p_k = Nat.nth Prime k` (0-indexed, so `p_0 = 2`), `L n = lcm(1..n)`.
Erdos 458 asks whether `L(p_{k+1} - 1) < p_k * L(p_k)` for all `k`.

Target statement: google-deepmind/formal-conjectures,
`FormalConjectures/ErdosProblems/458.lean` (`Erdos458.erdos_458`).
The definitions `lcm_upto` and `Erdos458Statement` below copy it verbatim.
-/

namespace Erdos458

/-- Verbatim copy of `Erdos458.lcm_upto` from formal-conjectures. -/
def lcm_upto (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm id

/-- Verbatim copy of the statement of `Erdos458.erdos_458` from formal-conjectures.
Here `Prime` is `_root_.Prime` (no `open Nat`), exactly as in the source file. -/
def Erdos458Statement : Prop :=
  ∀ k : ℕ, lcm_upto ((k + 1).nth Prime - 1)
     < k.nth Prime * lcm_upto (k.nth Prime)

/-- The inequality of Erdos 458 at a pair `p < p'`. -/
def Ineq (p p' : ℕ) : Prop := lcm_upto (p' - 1) < p * lcm_upto p

/-- `p < p'` are consecutive primes. -/
def Consec (p p' : ℕ) : Prop :=
  p.Prime ∧ p'.Prime ∧ p < p' ∧ ∀ m, p < m → m < p' → ¬ m.Prime

/-- Prime bases `q` having some power `q ^ a`, `a >= 2`, strictly inside `(p, p')`.
(The bound `a < p'` is automatic since `a < q ^ a < p'`; it only makes the filter decidable.) -/
def gapBases (p p' : ℕ) : Finset ℕ :=
  (Finset.range p').filter (fun q => q.Prime ∧ ∃ a < p', 2 ≤ a ∧ p < q ^ a ∧ q ^ a < p')

/-! ## Basic facts -/

lemma lcm_upto_eq (n : ℕ) : lcm_upto n = Nat.lcmUpto n := rfl

lemma lcm_upto_pos (n : ℕ) : 0 < lcm_upto n := Nat.lcmUpto_pos n

lemma factorization_lcm_upto (n : ℕ) {r : ℕ} (hr : r.Prime) :
    (lcm_upto n).factorization r = Nat.log r n :=
  Nat.factorization_lcmUpto n hr

lemma prime_pred_eq : (fun n : ℕ => Prime n) = Nat.Prime :=
  funext fun _ => propext Nat.prime_iff.symm

lemma nth_Prime_eq : Nat.nth (Prime : ℕ → Prop) = Nat.nth Nat.Prime := by
  rw [show (Prime : ℕ → Prop) = Nat.Prime from prime_pred_eq]

lemma primes_infinite : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime

/-- Bertrand's postulate gives `p' <= 2 p` for consecutive primes. -/
lemma Consec.le_two_mul {p p' : ℕ} (h : Consec p p') : p' ≤ 2 * p := by
  obtain ⟨hp, hp', hlt, hno⟩ := h
  obtain ⟨q, hq, hpq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  by_contra hc
  exact hno q hpq (by omega) hq

/-- Consecutive primes in the `Nat.nth` enumeration. -/
lemma consec_nth (k : ℕ) : Consec (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k + 1)) := by
  refine ⟨Nat.nth_mem_of_infinite primes_infinite k,
    Nat.nth_mem_of_infinite primes_infinite (k + 1),
    (Nat.nth_lt_nth primes_infinite).2 (Nat.lt_succ_self k), ?_⟩
  intro m h1 h2 hm
  rw [← Nat.nth_count hm] at h1 h2
  rw [Nat.nth_lt_nth primes_infinite] at h1 h2
  omega

/-- Every pair of consecutive primes is `(p_k, p_{k+1})` for some `k`. -/
lemma Consec.exists_nth {p p' : ℕ} (h : Consec p p') :
    ∃ k, Nat.nth Nat.Prime k = p ∧ Nat.nth Nat.Prime (k + 1) = p' := by
  obtain ⟨hp, hp', hlt, hno⟩ := h
  refine ⟨Nat.count Nat.Prime p, Nat.nth_count hp, ?_⟩
  set k := Nat.count Nat.Prime p
  have hk : Nat.nth Nat.Prime k = p := Nat.nth_count hp
  have hj : Nat.nth Nat.Prime (Nat.count Nat.Prime p') = p' := Nat.nth_count hp'
  have hkj : k < Nat.count Nat.Prime p' := by
    rw [← Nat.nth_lt_nth primes_infinite, hk, hj]; exact hlt
  have hle : Nat.nth Nat.Prime (k + 1) ≤ p' := by
    rw [← hj]; exact (Nat.nth_strictMono primes_infinite).monotone hkj
  have hgt : p < Nat.nth Nat.Prime (k + 1) := by
    rw [← hk]; exact (Nat.nth_lt_nth primes_infinite).2 (Nat.lt_succ_self k)
  rcases lt_or_eq_of_le hle with h' | h'
  · exact absurd (Nat.nth_mem_of_infinite primes_infinite (k + 1)) (hno _ hgt h')
  · exact h'

/-! ## Statement 1: the reduction lemma -/

/-- Each base has at most one power in the gap `(p, p')` (uses Bertrand). -/
theorem gap_power_unique {p p' r a b : ℕ} (h : Consec p p') (hr : 2 ≤ r)
    (ha1 : p < r ^ a) (ha2 : r ^ a < p') (hb1 : p < r ^ b) (hb2 : r ^ b < p') : a = b := by
  have h2 := h.le_two_mul
  have key : ∀ a b, a < b → p < r ^ a → r ^ b < p' → False := by
    intro a b hab h1 h2'
    have : r ^ (a + 1) ≤ r ^ b := Nat.pow_le_pow_right (by omega) hab
    have : r ^ (a + 1) = r ^ a * r := pow_succ r a
    have : r ^ a * 2 ≤ r ^ a * r := Nat.mul_le_mul_left _ hr
    omega
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (key a b hab ha1 hb2).elim
  · exact hab
  · exact (key b a hab hb1 ha2).elim

lemma mem_gapBases {p p' q : ℕ} :
    q ∈ gapBases p p' ↔ q.Prime ∧ ∃ a, 2 ≤ a ∧ p < q ^ a ∧ q ^ a < p' := by
  unfold gapBases
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, hq, a, -, ha⟩; exact ⟨hq, a, ha⟩
  · rintro ⟨hq, a, ha2, ha3, ha4⟩
    have h1 : a < q ^ a := Nat.lt_pow_self hq.one_lt
    have h2 : q ≤ q ^ a := Nat.le_self_pow (by omega) q
    exact ⟨by omega, hq, a, by omega, ha2, ha3, ha4⟩

/-- Valuation step: `v_r(L(p'-1)) = v_r(L(p)) + [r in gapBases]`. -/
lemma log_step {p p' r : ℕ} (h : Consec p p') (hr : r.Prime) :
    Nat.log r (p' - 1) = Nat.log r p + if r ∈ gapBases p p' then 1 else 0 := by
  have h2 := h.le_two_mul
  obtain ⟨hp, hp', hlt, hno⟩ := h
  have hr1 := hr.one_lt
  have hp0 : p ≠ 0 := hp.ne_zero
  set a := Nat.log r p with ha
  have hlo : r ^ a ≤ p := Nat.pow_log_le_self r hp0
  have hhi : p < r ^ (a + 1) := Nat.lt_pow_succ_log_self hr1 p
  have hmul : r ^ (a + 1 + 1) = r ^ (a + 1) * r := pow_succ r (a + 1)
  have hmul2 : r ^ (a + 1) * 2 ≤ r ^ (a + 1) * r := Nat.mul_le_mul_left _ hr.two_le
  split_ifs with hS
  · rw [Nat.log_eq_iff (Or.inl (by omega))]
    obtain ⟨-, b, hb2, hb3, hb4⟩ := mem_gapBases.1 hS
    have hab : a + 1 ≤ b := by
      by_contra hc
      have : r ^ b ≤ r ^ a := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have : r ^ (a + 1) ≤ r ^ b := Nat.pow_le_pow_right (by omega) hab
    refine ⟨by omega, by omega⟩
  · rw [add_zero, Nat.log_eq_iff (Or.inr ⟨hr1, by omega⟩)]
    refine ⟨by omega, ?_⟩
    by_contra hc
    rw [not_lt] at hc
    have hc' : r ^ (a + 1) < p' := by omega
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, zero_add, pow_one] at hc' hhi
      exact hno r hhi hc' hr
    · exact hS (mem_gapBases.2 ⟨hr, a + 1, by omega, hhi, hc'⟩)

lemma gapBases_prime {p p' q : ℕ} (hq : q ∈ gapBases p p') : q.Prime :=
  (mem_gapBases.1 hq).1

lemma factorization_prod_gapBases (p p' r : ℕ) :
    (∏ q ∈ gapBases p p', q).factorization r = if r ∈ gapBases p p' then 1 else 0 := by
  rw [Nat.factorization_prod (fun q hq => (gapBases_prime hq).ne_zero)]
  rw [Finset.sum_apply']
  rw [Finset.sum_congr rfl (fun q hq => by rw [(gapBases_prime hq).factorization])]
  simp [Finsupp.single_apply]

/-- **Statement 1 (reduction).** For consecutive primes `p < p'`,
`L(p'-1) = L(p) * prod_{q in gapBases p p'} q`. -/
theorem lcm_upto_reduction {p p' : ℕ} (h : Consec p p') :
    lcm_upto (p' - 1) = lcm_upto p * ∏ q ∈ gapBases p p', q := by
  have hP : (∏ q ∈ gapBases p p', q) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun q hq => (gapBases_prime hq).ne_zero)
  apply Nat.eq_of_factorization_eq (lcm_upto_pos _).ne'
    (Nat.mul_ne_zero (lcm_upto_pos _).ne' hP)
  intro r
  by_cases hr : r.Prime
  · rw [Nat.factorization_mul (lcm_upto_pos _).ne' hP, Finsupp.add_apply,
      factorization_lcm_upto _ hr, factorization_lcm_upto _ hr, factorization_prod_gapBases,
      log_step h hr]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hr]

/-- The inequality at consecutive primes is equivalent to `prod gapBases < p`. -/
theorem ineq_iff {p p' : ℕ} (h : Consec p p') :
    Ineq p p' ↔ ∏ q ∈ gapBases p p', q < p := by
  unfold Ineq
  rw [lcm_upto_reduction h, mul_comm p]
  exact Nat.mul_lt_mul_left (lcm_upto_pos p)

/-! ## Statement 2: two prime squares in a gap break the inequality -/

/-- The weaker form of statement 1 used below: two prime squares in the gap give
`L(p'-1) >= p * L(p)`. -/
theorem two_squares_ge {p p' q1 q2 : ℕ} (h : Consec p p') (hq1 : q1.Prime) (hq2 : q2.Prime)
    (h12 : q1 < q2) (h1 : p < q1 ^ 2) (h2 : q2 ^ 2 < p') :
    p * lcm_upto p ≤ lcm_upto (p' - 1) := by
  have h1' : q1 ∈ gapBases p p' :=
    mem_gapBases.2 ⟨hq1, 2, le_rfl, h1, lt_of_le_of_lt
      (Nat.pow_le_pow_left h12.le 2) h2⟩
  have h2' : q2 ∈ gapBases p p' :=
    mem_gapBases.2 ⟨hq2, 2, le_rfl, lt_of_lt_of_le h1 (Nat.pow_le_pow_left h12.le 2), h2⟩
  have hsub : ({q1, q2} : Finset ℕ) ⊆ gapBases p p' := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hprod : q1 * q2 ≤ ∏ q ∈ gapBases p p', q := by
    have := Finset.prod_le_prod_of_subset_of_one_le hsub
      (f := id) (fun q hq _ => (gapBases_prime hq).one_lt.le)
    simpa [Finset.prod_pair h12.ne] using this
  have hq : p < q1 * q2 := by
    have : q1 * q1 < q1 * q2 := Nat.mul_lt_mul_of_pos_left h12 hq1.pos
    nlinarith
  rw [lcm_upto_reduction h, mul_comm p]
  exact Nat.mul_le_mul_left _ (by omega)

/-- **Statement 2.** Two prime squares strictly between consecutive primes `p < p'`
make the Erdos 458 inequality fail at `p`. -/
theorem two_squares_not_ineq {p p' q1 q2 : ℕ} (h : Consec p p') (hq1 : q1.Prime)
    (hq2 : q2.Prime) (h12 : q1 < q2) (h1 : p < q1 ^ 2) (h2 : q2 ^ 2 < p') :
    ¬ Ineq p p' :=
  not_lt.2 (two_squares_ge h hq1 hq2 h12 h1 h2)

/-! ## Statement 3: equivalence with gaps between consecutive prime squares -/

/-- **Statement 3.** Some gap between consecutive primes contains two prime squares iff some
interval `(p_n^2, p_{n+1}^2)` contains no prime. -/
theorem two_squares_iff_no_prime_between_squares :
    (∃ p p' q1 q2, Consec p p' ∧ q1.Prime ∧ q2.Prime ∧ q1 < q2 ∧ p < q1 ^ 2 ∧ q2 ^ 2 < p') ↔
    (∃ n, ∀ m, Nat.nth Nat.Prime n ^ 2 < m → m < Nat.nth Nat.Prime (n + 1) ^ 2 → ¬ m.Prime) := by
  constructor
  · rintro ⟨p, p', q1, q2, hc, hq1, hq2, h12, h1, h2⟩
    refine ⟨Nat.count Nat.Prime q1, ?_⟩
    rw [Nat.nth_count hq1]
    have hn : Nat.nth Nat.Prime (Nat.count Nat.Prime q1 + 1) ≤ q2 := by
      have hlt : Nat.count Nat.Prime q1 < Nat.count Nat.Prime q2 := by
        rw [← Nat.nth_lt_nth primes_infinite, Nat.nth_count hq1, Nat.nth_count hq2]; exact h12
      rw [← Nat.nth_count hq2]
      exact (Nat.nth_strictMono primes_infinite).monotone hlt
    intro m hm1 hm2 hm
    have : Nat.nth Nat.Prime (Nat.count Nat.Prime q1 + 1) ^ 2 ≤ q2 ^ 2 :=
      Nat.pow_le_pow_left hn 2
    exact hc.2.2.2 m (by omega) (by omega) hm
  · rintro ⟨n, hn⟩
    set q1 := Nat.nth Nat.Prime n
    set q2 := Nat.nth Nat.Prime (n + 1)
    have hq1 : q1.Prime := Nat.nth_mem_of_infinite primes_infinite n
    have hq2 : q2.Prime := Nat.nth_mem_of_infinite primes_infinite (n + 1)
    have h12 : q1 < q2 := (Nat.nth_lt_nth primes_infinite).2 (Nat.lt_succ_self n)
    set c := Nat.count Nat.Prime (q1 ^ 2)
    have hsq1 : 2 ≤ q1 := hq1.two_le
    have hsq : 4 ≤ q1 ^ 2 := by nlinarith
    have hc : 0 < c := by
      rw [Nat.lt_nth_iff_count_lt primes_infinite, Nat.nth_prime_zero_eq_two]; omega
    have hk1 : c - 1 + 1 = c := by omega
    have hcons := consec_nth (c - 1)
    rw [hk1] at hcons
    refine ⟨Nat.nth Nat.Prime (c - 1), Nat.nth Nat.Prime c, q1, q2, hcons, hq1, hq2, h12,
      Nat.nth_lt_of_lt_count (by omega), ?_⟩
    have hpc : (Nat.nth Nat.Prime c).Prime := Nat.nth_mem_of_infinite primes_infinite c
    have hle : q1 ^ 2 ≤ Nat.nth Nat.Prime c := Nat.le_nth_count primes_infinite (q1 ^ 2)
    have hne1 : Nat.nth Nat.Prime c ≠ q1 ^ 2 := fun he =>
      Nat.Prime.not_prime_pow le_rfl (he ▸ hpc)
    by_contra hcon
    rw [not_lt] at hcon
    have hne2 : Nat.nth Nat.Prime c ≠ q2 ^ 2 := fun he =>
      Nat.Prime.not_prime_pow le_rfl (he ▸ hpc)
    exact hn _ (by omega) (by omega) hpc

/-- **Corollary.** The Erdos 458 statement implies that there is a prime strictly between
every pair of consecutive prime squares `p_n^2` and `p_{n+1}^2`. -/
theorem prime_between_squares_of_erdos458 (H : Erdos458Statement) (n : ℕ) :
    ∃ m, Nat.nth Nat.Prime n ^ 2 < m ∧ m < Nat.nth Nat.Prime (n + 1) ^ 2 ∧ m.Prime := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p, p', q1, q2, hc, hq1, hq2, h12, h1, h2⟩ :=
    two_squares_iff_no_prime_between_squares.2 ⟨n, fun m h1 h2 hm => (hcon m h1 h2) hm⟩
  obtain ⟨k, rfl, rfl⟩ := hc.exists_nth
  have := H k
  rw [nth_Prime_eq] at this
  exact two_squares_not_ineq hc hq1 hq2 h12 h1 h2 this

/-! ## Statement 4: one prime base in the gap -/

/-- **Statement 4.** If every prime power `r ^ a` (`a >= 2`) strictly between consecutive
primes `p < p'` has the same base `q`, then the Erdos 458 inequality holds at `p`. -/
theorem ineq_of_single_base {p p' q : ℕ} (h : Consec p p')
    (hq : ∀ r a, r.Prime → 2 ≤ a → p < r ^ a → r ^ a < p' → r = q) : Ineq p p' := by
  rw [ineq_iff h]
  have hp2 := h.1.two_le
  have h2p := h.le_two_mul
  have hsub : gapBases p p' ⊆ {q} := by
    intro r hr
    obtain ⟨hr, a, ha⟩ := mem_gapBases.1 hr
    simp [hq r a hr ha.1 ha.2.1 ha.2.2]
  rcases Finset.subset_singleton_iff.1 hsub with he | he
  · rw [he, Finset.prod_empty]; omega
  · rw [he, Finset.prod_singleton]
    have hm : q ∈ gapBases p p' := by rw [he]; exact Finset.mem_singleton_self q
    obtain ⟨hqp, a, ha2, ha3, ha4⟩ := mem_gapBases.1 hm
    have : q ^ 2 ≤ q ^ a := Nat.pow_le_pow_right hqp.pos ha2
    by_contra hc
    rw [not_lt] at hc
    have : p * q ≤ q * q := Nat.mul_le_mul_right q hc
    nlinarith

/-- Equivalent form: at most one base in the gap. -/
theorem ineq_of_card_le_one {p p' : ℕ} (h : Consec p p') (hcard : (gapBases p p').card ≤ 1) :
    Ineq p p' := by
  rcases Finset.card_le_one_iff_subset_singleton.1 hcard with ⟨q, hq⟩
  exact ineq_of_single_base h fun r a hr ha h1 h2 =>
    Finset.mem_singleton.1 (hq (mem_gapBases.2 ⟨hr, a, ha, h1, h2⟩))

/-- Connection to `erdos_458`: the statement is equivalent to the inequality at every pair
of consecutive primes. -/
theorem erdos458_iff_consec : Erdos458Statement ↔ ∀ p p', Consec p p' → Ineq p p' := by
  unfold Erdos458Statement
  rw [nth_Prime_eq]
  constructor
  · intro H p p' hc
    obtain ⟨k, rfl, rfl⟩ := hc.exists_nth
    exact H k
  · intro H k
    exact H _ _ (consec_nth k)

end Erdos458
