/-
Global bound for DDD sets on a Hamilton cycle labelled by ZMod n.

Theorem A: if S is DDD (for an abstract D satisfying (L) and (U)),
S is nonempty, S is not everything and S is not a cyclic arc, then
3 * |S| <= n.

Proof (charging). For u in S let e(u) be the forward run extent and
e'(u) the backward run extent. Put F(u) = u + (2 e(u) + 1) and
B(u) = u - (2 e'(u) + 1). Using gap_abstract one shows that F and B map
S injectively into the complement of S, with disjoint images.
-/
import Lab.DetourGap

namespace DetourGap

open Finset

section Global

variable {n : ℕ} [NeZero n]

/-- S is a cyclic arc {p, p+1, ..., p+r-1}. -/
def IsArc (S : Set (ZMod n)) : Prop :=
  ∃ p : ZMod n, ∃ r : ℕ, S = {x | ∃ j : ℕ, j < r ∧ x = p + j}

/-- First forward hit of a predicate that holds somewhere. -/
lemma fwd_hit (Q : ZMod n → Prop) (hQ : ∃ y, Q y) (x : ZMod n) :
    ∃ k : ℕ, (∀ i : ℕ, 1 ≤ i → i ≤ k → ¬ Q (x + i)) ∧ Q (x + (k + 1)) := by
  classical
  obtain ⟨y, hy⟩ := hQ
  set m : ℕ := (y - x).val with hm
  have hex : ∃ k : ℕ, Q (x + (k + 1)) := by
    refine ⟨m + n - 1, ?_⟩
    have h1 : ((m + n - 1 : ℕ) : ZMod n) + 1 = (m : ZMod n) := by
      rw [Nat.cast_sub (by have := NeZero.pos n; omega)]
      push_cast; rw [ZMod.natCast_self]; ring
    rw [h1, hm, ZMod.natCast_zmod_val]
    convert hy using 1; ring
  refine ⟨Nat.find hex, fun i hi1 hi2 hq => ?_, Nat.find_spec hex⟩
  have h2 : Nat.find hex ≤ i - 1 := Nat.find_min' hex (by
    convert hq using 2
    rw [Nat.cast_sub hi1]; push_cast; ring)
  omega

/-- First backward hit of a predicate that holds somewhere. -/
lemma bwd_hit (Q : ZMod n → Prop) (hQ : ∃ y, Q y) (x : ZMod n) :
    ∃ k : ℕ, (∀ i : ℕ, 1 ≤ i → i ≤ k → ¬ Q (x - i)) ∧ Q (x - (k + 1)) := by
  obtain ⟨y, hy⟩ := hQ
  obtain ⟨k, h1, h2⟩ := fwd_hit (fun z => Q (-z)) ⟨-y, by simpa using hy⟩ (-x)
  refine ⟨k, fun i hi1 hi2 => ?_, ?_⟩
  · have := h1 i hi1 hi2
    rwa [show -(-x + (i : ZMod n)) = x - i by ring] at this
  · rwa [show -(-x + ((k : ZMod n) + 1)) = x - (k + 1) by ring] at h2

omit [NeZero n] in
lemma isArc_of_neg {S : Set (ZMod n)} (h : IsArc {x | -x ∈ S}) : IsArc S := by
  obtain ⟨p, r, hr⟩ := h
  have key : ∀ x, x ∈ S ↔ ∃ j : ℕ, j < r ∧ -x = p + j := by
    intro x
    have := congrArg (fun T : Set (ZMod n) => -x ∈ T) hr
    simp only [Set.mem_ofPred_eq, neg_neg, eq_iff_iff] at this
    exact this
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · refine ⟨0, 0, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Nat.not_lt_zero, false_and, exists_false, iff_false]
    intro hx
    obtain ⟨j, hj, -⟩ := (key x).1 hx
    omega
  · refine ⟨-p - ((r - 1 : ℕ) : ZMod n), r, ?_⟩
    ext x
    rw [key x]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj, hx⟩
      obtain ⟨q, rfl⟩ : ∃ q, r = j + q + 1 := ⟨r - j - 1, by omega⟩
      refine ⟨q, by omega, ?_⟩
      rw [show j + q + 1 - 1 = j + q by omega]
      push_cast
      linear_combination -hx
    · rintro ⟨j, hj, hx⟩
      obtain ⟨q, rfl⟩ : ∃ q, r = j + q + 1 := ⟨r - j - 1, by omega⟩
      refine ⟨q, by omega, ?_⟩
      rw [show j + q + 1 - 1 = j + q by omega] at hx
      push_cast at hx
      linear_combination -hx

section Core

variable (D : ZMod n → ZMod n → ℕ)
    (hL : ∀ w : ZMod n, ∀ k : ℕ, 0 < k → k < n →
      n - k ≤ D w (w + k) ∧ n - k ≤ D w (w - k))
    (hU : ∀ w u, D w u ≤ n - 1)
    (S : Set (ZMod n)) (hS : ∀ w, w ∉ S → Set.InjOn (D w) S)
    (hna : ¬ IsArc S)
include hL hU hS hna

/-- Core estimate: a run of length a+e+1 ending at u+e, followed by a gap of
length g and at least r2 further elements of S, forces a+e+1+r2 <= g.
The non-arc hypothesis guarantees that everything fits in the cycle. -/
theorem core (u : ZMod n) (a e g r2 : ℕ) (hu0 : u ∈ S)
    (he : ∀ i : ℕ, 1 ≤ i → i ≤ e → u + i ∈ S)
    (ha : ∀ i : ℕ, 1 ≤ i → i ≤ a → u - i ∈ S) (ha' : u - (a + 1) ∉ S)
    (hg : 1 ≤ g) (hX : ∀ i : ℕ, 1 ≤ i → i ≤ g → u + e + i ∉ S)
    (h2 : 1 ≤ r2) (hB : ∀ k : ℕ, 1 ≤ k → k ≤ r2 → u + e + g + k ∈ S) :
    a + e + 1 + r2 ≤ g := by
  have hn := NeZero.pos n
  set s0 : ZMod n := u - a with hs0
  have P1 : ∀ k : ℕ, k < a + e + 1 → s0 + k ∈ S := by
    intro k hk
    rcases Nat.lt_or_ge k a with h | h
    · have := ha (a - k) (by omega) (by omega)
      convert this using 1
      rw [hs0, Nat.cast_sub h.le]; ring
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · convert hu0 using 1; rw [hs0, ← h']; ring
      · have := he (k - a) (by omega) (by omega)
        convert this using 1; rw [hs0, Nat.cast_sub h]; ring
  have P2 : ∀ i : ℕ, i < g → s0 + ((a + e + 1 + i : ℕ) : ZMod n) ∉ S := by
    intro i hi
    have := hX (i + 1) (by omega) (by omega)
    convert this using 2; rw [hs0]; push_cast; ring
  have P3 : ∀ k : ℕ, k < r2 → s0 + ((a + e + 1 + g + k : ℕ) : ZMod n) ∈ S := by
    intro k hk
    have := hB (k + 1) (by omega) (by omega)
    convert this using 1; rw [hs0]; push_cast; ring
  have P4 : s0 + ((n - 1 : ℕ) : ZMod n) ∉ S := by
    convert ha' using 2
    rw [hs0, Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring
  have P5 : s0 + ((n : ℕ) : ZMod n) ∈ S := by
    rw [ZMod.natCast_self, add_zero]; simpa using P1 0 (by omega)
  have hR : a + e + 1 ≤ n - 1 := by
    by_contra h; exact P4 (P1 (n - 1) (by omega))
  have hRg : a + e + 1 + g ≤ n := by
    by_contra h
    have := P2 (n - (a + e + 1)) (by omega)
    rw [show a + e + 1 + (n - (a + e + 1)) = n by omega] at this
    exact this P5
  have hne : a + e + 1 + g ≠ n := by
    intro heq
    apply hna
    refine ⟨s0, a + e + 1, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨(x - s0).val, ?_, by rw [ZMod.natCast_zmod_val]; ring⟩
      by_contra hc
      have hv := ZMod.val_lt (x - s0)
      have := P2 ((x - s0).val - (a + e + 1)) (by omega)
      rw [show a + e + 1 + ((x - s0).val - (a + e + 1)) = (x - s0).val by omega,
        ZMod.natCast_zmod_val] at this
      exact this (by convert hx using 1; ring)
    · rintro ⟨j, hj, rfl⟩; exact P1 j hj
  have hall : a + e + 1 + g + r2 ≤ n := by
    by_contra h
    have := P3 (n - 1 - (a + e + 1 + g)) (by omega)
    rw [show a + e + 1 + g + (n - 1 - (a + e + 1 + g)) = n - 1 by omega] at this
    exact P4 this
  have := gap_abstract n hn D hL hU S hS (u + e) (a + e + 1) g r2 (by omega) hg h2 hall
    (fun j hj => by
      have := P1 (a + e - j) (by omega)
      convert this using 1; rw [hs0, Nat.cast_sub (by omega)]; push_cast; ring)
    hX hB
  omega

/-- The gap after the run of u is long: at least (run length) + 1. -/
theorem gap_after (u : ZMod n) (hu0 : u ∈ S) (e : ℕ)
    (he : ∀ i : ℕ, 1 ≤ i → i ≤ e → u + i ∈ S) (he' : u + (e + 1) ∉ S) :
    ∃ a g : ℕ, (∀ i : ℕ, 1 ≤ i → i ≤ a → u - i ∈ S) ∧ u - (a + 1) ∉ S ∧
      a + e + 2 ≤ g ∧ (∀ i : ℕ, 1 ≤ i → i ≤ g → u + e + i ∉ S) ∧
      u + e + (g + 1) ∈ S := by
  obtain ⟨a, ha1, ha2⟩ := bwd_hit (fun y => y ∉ S) ⟨_, he'⟩ u
  obtain ⟨g, hg1, hg2⟩ := fwd_hit (fun y => y ∈ S) ⟨u, hu0⟩ (u + e)
  have ha1' : ∀ i : ℕ, 1 ≤ i → i ≤ a → u - i ∈ S := fun i h1 h2 => not_not.1 (ha1 i h1 h2)
  have ha2' : u - (a + 1) ∉ S := ha2
  have hg1' : ∀ i : ℕ, 1 ≤ i → i ≤ g → u + e + i ∉ S := hg1
  have hg2' : u + e + (g + 1) ∈ S := hg2
  have hg0 : 1 ≤ g := by
    by_contra h
    have : g = 0 := by omega
    subst this
    exact he' (by convert hg2' using 1; push_cast; ring)
  have hc := core D hL hU S hS hna u a e g 1 hu0 he ha1' ha2' hg0 hg1' le_rfl
    (fun k hk1 hk2 => by
      have : k = 1 := by omega
      subst this; convert hg2' using 1; push_cast; ring)
  exact ⟨a, g, ha1', ha2', by omega, hg1', hg2'⟩

/-- Claim (1) for F, plus the backward distance from F(u) to S. -/
theorem fwd_image (u : ZMod n) (hu0 : u ∈ S) (e : ℕ)
    (he : ∀ i : ℕ, 1 ≤ i → i ≤ e → u + i ∈ S) (he' : u + (e + 1) ∉ S) :
    u + (2 * e + 1) ∉ S ∧ (∀ i : ℕ, 1 ≤ i → i ≤ e → u + (2 * e + 1) - i ∉ S) ∧
      u + (2 * e + 1) - (e + 1) ∈ S := by
  obtain ⟨a, g, -, -, hg, hX, -⟩ := gap_after D hL hU S hS hna u hu0 e he he'
  refine ⟨?_, ?_, ?_⟩
  · have := hX (e + 1) (by omega) (by omega)
    convert this using 2; push_cast; ring
  · intro i h1 h2
    have := hX (e + 1 - i) (by omega) (by omega)
    convert this using 2; rw [Nat.cast_sub (by omega)]; push_cast; ring
  · rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0; convert hu0 using 1; push_cast; ring
    · convert he e hpos le_rfl using 1; ring

/-- Claim (1) for B, plus the forward distance from B(v) to S (by reflection). -/
theorem bwd_image (v : ZMod n) (hv0 : v ∈ S) (c : ℕ)
    (hc : ∀ i : ℕ, 1 ≤ i → i ≤ c → v - i ∈ S) (hc' : v - (c + 1) ∉ S) :
    v - (2 * c + 1) ∉ S ∧ (∀ i : ℕ, 1 ≤ i → i ≤ c → v - (2 * c + 1) + i ∉ S) ∧
      v - (2 * c + 1) + (c + 1) ∈ S := by
  have hL' : ∀ w : ZMod n, ∀ k : ℕ, 0 < k → k < n →
      n - k ≤ D (-w) (-(w + k)) ∧ n - k ≤ D (-w) (-(w - k)) := by
    intro w k h1 h2
    obtain ⟨h3, h4⟩ := hL (-w) k h1 h2
    constructor
    · rw [show -(w + (k : ZMod n)) = -w - k by ring]; exact h4
    · rw [show -(w - (k : ZMod n)) = -w + k by ring]; exact h3
  have hS' : ∀ w, w ∉ {x : ZMod n | -x ∈ S} →
      Set.InjOn (fun u => D (-w) (-u)) {x : ZMod n | -x ∈ S} := by
    intro w hw x hx y hy hxy
    exact neg_inj.1 (hS (-w) hw hx hy hxy)
  have hna' : ¬ IsArc {x : ZMod n | -x ∈ S} := fun h => hna (isArc_of_neg h)
  obtain ⟨h1, h2, h3⟩ := fwd_image (fun w u => D (-w) (-u)) hL' (fun w u => hU _ _)
    {x : ZMod n | -x ∈ S} hS' hna' (-v) (show -(-v) ∈ S by simpa using hv0) c
    (fun i hi1 hi2 => by
      show -(-v + (i : ZMod n)) ∈ S
      rw [show -(-v + (i : ZMod n)) = v - i by ring]; exact hc i hi1 hi2)
    (by
      show -(-v + ((c : ZMod n) + 1)) ∉ S
      rw [show -(-v + ((c : ZMod n) + 1)) = v - (c + 1) by ring]; exact hc')
  refine ⟨?_, ?_, ?_⟩
  · have : -(-v + (2 * (c : ZMod n) + 1)) ∉ S := h1
    rwa [show -(-v + (2 * (c : ZMod n) + 1)) = v - (2 * c + 1) by ring] at this
  · intro i hi1 hi2
    have : -(-v + (2 * (c : ZMod n) + 1) - i) ∉ S := h2 i hi1 hi2
    rwa [show -(-v + (2 * (c : ZMod n) + 1) - i) = v - (2 * c + 1) + i by ring] at this
  · have : -(-v + (2 * (c : ZMod n) + 1) - (c + 1)) ∈ S := h3
    rwa [show -(-v + (2 * (c : ZMod n) + 1) - (c + 1)) = v - (2 * c + 1) + (c + 1) by ring]
      at this

/-- Claim (3): F(u) differs from B(v). -/
theorem fwd_ne_bwd (u : ZMod n) (hu0 : u ∈ S) (e : ℕ)
    (he : ∀ i : ℕ, 1 ≤ i → i ≤ e → u + i ∈ S) (he' : u + (e + 1) ∉ S)
    (v : ZMod n) (hv0 : v ∈ S) (c : ℕ)
    (hc : ∀ i : ℕ, 1 ≤ i → i ≤ c → v - i ∈ S) (hc' : v - (c + 1) ∉ S) :
    u + (2 * e + 1) ≠ v - (2 * c + 1) := by
  intro hx
  obtain ⟨-, hB2, hB3⟩ := bwd_image D hL hU S hS hna v hv0 c hc hc'
  rw [← hx] at hB2 hB3
  obtain ⟨a, g, ha1, ha2, hg, hX, hG⟩ := gap_after D hL hU S hS hna u hu0 e he he'
  have hc1 : g - e ≤ c + 1 := by
    by_contra h
    apply hX (e + 1 + (c + 1)) (by omega) (by omega)
    convert hB3 using 1; push_cast; ring
  have hc2 : c + 1 ≤ g - e := by
    by_contra h
    apply hB2 (g - e) (by omega) (by omega)
    convert hG using 1; rw [Nat.cast_sub (by omega)]; ring
  have hv : v = u + (2 * e + 1) + (2 * c + 1) := by rw [hx]; ring
  have hgv : (g : ZMod n) = c + e + 1 := by
    rw [show g = c + e + 1 by omega]; push_cast; ring
  have hcore := core D hL hU S hS hna u a e g (c + 1) hu0 he ha1 ha2 (by omega) hX (by omega)
    (fun k hk1 hk2 => by
      rcases Nat.eq_or_lt_of_le hk2 with hk | hk
      · convert hv0 using 1; rw [hv, hgv, hk]; push_cast; ring
      · have := hc (c + 1 - k) (by omega) (by omega)
        convert this using 1; rw [hv, hgv, Nat.cast_sub (by omega)]; push_cast; ring)
  omega

end Core

omit [NeZero n] in
lemma dist_unique (S : Set (ZMod n)) (x : ZMod n) (e1 e2 : ℕ)
    (A1 : ∀ i : ℕ, 1 ≤ i → i ≤ e1 → x - i ∉ S) (A2 : x - (e1 + 1) ∈ S)
    (B1 : ∀ i : ℕ, 1 ≤ i → i ≤ e2 → x - i ∉ S) (B2 : x - (e2 + 1) ∈ S) : e1 = e2 := by
  rcases lt_trichotomy e1 e2 with h | h | h
  · exact absurd (by push_cast; exact A2) (B1 (e1 + 1) (by omega) (by omega))
  · exact h
  · exact absurd (by push_cast; exact B2) (A1 (e2 + 1) (by omega) (by omega))

omit [NeZero n] in
lemma dist_unique' (S : Set (ZMod n)) (x : ZMod n) (e1 e2 : ℕ)
    (A1 : ∀ i : ℕ, 1 ≤ i → i ≤ e1 → x + i ∉ S) (A2 : x + (e1 + 1) ∈ S)
    (B1 : ∀ i : ℕ, 1 ≤ i → i ≤ e2 → x + i ∉ S) (B2 : x + (e2 + 1) ∈ S) : e1 = e2 := by
  rcases lt_trichotomy e1 e2 with h | h | h
  · exact absurd (by push_cast; exact A2) (B1 (e1 + 1) (by omega) (by omega))
  · exact h
  · exact absurd (by push_cast; exact B2) (A1 (e2 + 1) (by omega) (by omega))

end Global

/-- Theorem A (abstract distance). -/
theorem three_card_le (n : ℕ) [NeZero n] (D : ZMod n → ZMod n → ℕ)
    (hL : ∀ w : ZMod n, ∀ k : ℕ, 0 < k → k < n →
      n - k ≤ D w (w + k) ∧ n - k ≤ D w (w - k))
    (hU : ∀ w u, D w u ≤ n - 1)
    (S : Finset (ZMod n)) (hS : ∀ w, w ∉ S → Set.InjOn (D w) S)
    (_hne : S.Nonempty) (huniv : S ≠ Finset.univ)
    (hna : ¬ ∃ p : ZMod n, ∃ r : ℕ, S = (Finset.range r).image (fun j : ℕ => p + j)) :
    3 * S.card ≤ n := by
  classical
  have hnaT : ¬ IsArc (S : Set (ZMod n)) := by
    rintro ⟨p, r, h⟩
    apply hna
    refine ⟨p, r, ?_⟩
    ext x
    have hx := congrArg (fun T : Set (ZMod n) => x ∈ T) h
    simp only [Finset.mem_coe, Set.mem_ofPred_eq, eq_iff_iff] at hx
    rw [hx, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, Finset.mem_range.2 hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, Finset.mem_range.1 hj, rfl⟩
  have hout : ∃ y, y ∉ (S : Set (ZMod n)) := by
    by_contra h
    push Not at h
    exact huniv (Finset.eq_univ_iff_forall.2 h)
  choose eF heF1 heF2 using fun u => fwd_hit (fun y => y ∉ (S : Set (ZMod n))) hout u
  choose eB heB1 heB2 using fun u => bwd_hit (fun y => y ∉ (S : Set (ZMod n))) hout u
  have hF1 : ∀ u, ∀ i : ℕ, 1 ≤ i → i ≤ eF u → u + i ∈ (S : Set (ZMod n)) :=
    fun u i h1 h2 => not_not.1 (heF1 u i h1 h2)
  have hF2 : ∀ u, u + (eF u + 1) ∉ (S : Set (ZMod n)) := heF2
  have hB1 : ∀ u, ∀ i : ℕ, 1 ≤ i → i ≤ eB u → u - i ∈ (S : Set (ZMod n)) :=
    fun u i h1 h2 => not_not.1 (heB1 u i h1 h2)
  have hB2 : ∀ u, u - (eB u + 1) ∉ (S : Set (ZMod n)) := heB2
  set F : ZMod n → ZMod n := fun u => u + (2 * eF u + 1) with hFdef
  set B : ZMod n → ZMod n := fun u => u - (2 * eB u + 1) with hBdef
  have fwdI := fun u (hu : u ∈ S) =>
    fwd_image D hL hU (S : Set (ZMod n)) hS hnaT u hu (eF u) (hF1 u) (hF2 u)
  have bwdI := fun v (hv : v ∈ S) =>
    bwd_image D hL hU (S : Set (ZMod n)) hS hnaT v hv (eB v) (hB1 v) (hB2 v)
  have hFinj : Set.InjOn F S := by
    intro u1 h1 u2 h2 hxy
    obtain ⟨-, A1, A2⟩ := fwdI u1 h1
    obtain ⟨-, C1, C2⟩ := fwdI u2 h2
    simp only [hFdef] at hxy
    rw [hxy] at A1 A2
    have := dist_unique _ _ _ _ A1 A2 C1 C2
    rw [this] at hxy
    exact add_right_cancel hxy
  have hBinj : Set.InjOn B S := by
    intro u1 h1 u2 h2 hxy
    obtain ⟨-, A1, A2⟩ := bwdI u1 h1
    obtain ⟨-, C1, C2⟩ := bwdI u2 h2
    simp only [hBdef] at hxy
    rw [hxy] at A1 A2
    have := dist_unique' _ _ _ _ A1 A2 C1 C2
    rw [this] at hxy
    exact sub_left_injective hxy
  have hdisj : Disjoint (S.image F) (S.image B) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx1
    obtain ⟨v, hv, hv'⟩ := Finset.mem_image.1 hx2
    exact fwd_ne_bwd D hL hU (S : Set (ZMod n)) hS hnaT u hu (eF u) (hF1 u) (hF2 u)
      v hv (eB v) (hB1 v) (hB2 v) hv'.symm
  have hsub : S.image F ∪ S.image B ⊆ Sᶜ := by
    intro x hx
    rw [Finset.mem_compl]
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      exact (fwdI u hu).1
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      exact (bwdI u hu).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hFinj,
    Finset.card_image_of_injOn hBinj, Finset.card_compl, ZMod.card] at hc
  omega

/-- Theorem A for the detour distance of a graph on ZMod n containing the
Hamilton cycle 0 - 1 - ... - (n-1) - 0. -/
theorem three_card_le_graph (n : ℕ) [NeZero n] (G : SimpleGraph (ZMod n))
    (hcyc : ∀ i, G.Adj i (i + 1))
    (S : Finset (ZMod n)) (hS : ∀ w, w ∉ S → Set.InjOn (detour G w) S)
    (_hne : S.Nonempty) (huniv : S ≠ Finset.univ)
    (hna : ¬ ∃ p : ZMod n, ∃ r : ℕ, S = (Finset.range r).image (fun j : ℕ => p + j)) :
    3 * S.card ≤ n :=
  three_card_le n (detour G) (detour_lower G hcyc) (detour_le G) S hS _hne huniv hna

end DetourGap

#print axioms DetourGap.three_card_le
#print axioms DetourGap.three_card_le_graph
