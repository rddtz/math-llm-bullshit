/-
Local gap lemma for DDD sets on a Hamilton cycle labelled by ZMod n.

D(u,v) is a detour distance (length of a longest u-v path).
S is DDD if for every w not in S, u |-> D(w,u) is injective on S.

Stage 1: gap_abstract (abstract D satisfying facts (L) and (U)).
Stage 2: detour G, proofs of (L) and (U) for it, and gap_graph.
-/
import Mathlib

namespace DetourGap

open Finset

lemma cast_inj_lt {n x y : ℕ} (hx : x < n) (hy : y < n)
    (h : ((x : ℕ) : ZMod n) = (y : ZMod n)) : x = y := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

lemma shift_sub {n : ℕ} (b : ZMod n) {x c : ℕ} (h : x ≤ c) :
    b + (x : ZMod n) = (b + c) - ((c - x : ℕ) : ZMod n) := by
  rw [Nat.cast_sub h]; ring

lemma shift_add {n : ℕ} (b : ZMod n) {x c : ℕ} (h : c ≤ x) :
    b + (x : ZMod n) = (b + c) + ((x - c : ℕ) : ZMod n) := by
  rw [Nat.cast_sub h]; ring

/-- Stage 1: local gap lemma for an abstract distance D satisfying (L) and (U). -/
theorem gap_abstract (n : ℕ) (hn : 0 < n) (D : ZMod n → ZMod n → ℕ)
    (hL : ∀ w : ZMod n, ∀ k : ℕ, 0 < k → k < n →
      n - k ≤ D w (w + k) ∧ n - k ≤ D w (w - k))
    (hU : ∀ w u, D w u ≤ n - 1)
    (S : Set (ZMod n)) (hS : ∀ w, w ∉ S → Set.InjOn (D w) S)
    (p : ZMod n) (r1 g r2 : ℕ) (h1 : 1 ≤ r1) (hg : 1 ≤ g) (h2 : 1 ≤ r2)
    (hsum : r1 + g + r2 ≤ n)
    (hA : ∀ j < r1, p - j ∈ S)
    (hX : ∀ i, 1 ≤ i → i ≤ g → p + i ∉ S)
    (hB : ∀ k, 1 ≤ k → k ≤ r2 → p + g + k ∈ S) :
    r1 + r2 ≤ g := by
  by_contra hcon
  push Not at hcon
  -- positions: t x = b + x, with b = p - (r1 - 1)
  set b : ZMod n := p - ((r1 - 1 : ℕ) : ZMod n) with hb
  have tinj : ∀ x y : ℕ, x < n → y < n →
      b + (x : ZMod n) = b + (y : ZMod n) → x = y := by
    intro x y hx hy h
    exact cast_inj_lt hx hy (add_left_cancel h)
  have tA : ∀ x, x < r1 → b + (x : ZMod n) ∈ S := by
    intro x hx
    obtain ⟨j, hj⟩ : ∃ j, r1 - 1 = x + j := ⟨r1 - 1 - x, by omega⟩
    have := hA j (by omega)
    convert this using 1
    rw [hb, hj]; push_cast; ring
  have tB : ∀ x, r1 + g ≤ x → x < r1 + g + r2 → b + (x : ZMod n) ∈ S := by
    intro x hx1 hx2
    obtain ⟨k, hk, hk1, hk2⟩ : ∃ k, x = (r1 - 1) + g + k ∧ 1 ≤ k ∧ k ≤ r2 :=
      ⟨x - (r1 - 1) - g, by omega, by omega, by omega⟩
    have := hB k hk1 hk2
    convert this using 1
    rw [hb, hk]; push_cast; ring
  -- the witness w = b + c with c = max r1 g
  set c : ℕ := max r1 g with hc
  have hc1 : r1 ≤ c := le_max_left _ _
  have hc2 : g ≤ c := le_max_right _ _
  have hc3 : c < r1 + g := by omega
  have hwS : b + (c : ZMod n) ∉ S := by
    obtain ⟨i, hi, hi1, hi2⟩ : ∃ i, c = (r1 - 1) + i ∧ 1 ≤ i ∧ i ≤ g :=
      ⟨c - (r1 - 1), by omega, by omega, by omega⟩
    have := hX i hi1 hi2
    convert this using 2
    rw [hb, hi]; push_cast; ring
  set X : Finset ℕ := range r1 ∪ Ico (r1 + g) (r1 + g + r2) with hXdef
  have hXcard : X.card = r1 + r2 := by
    rw [hXdef, card_union_of_disjoint]
    · simp only [card_range, Nat.card_Ico]; omega
    · exact Finset.disjoint_left.2 (fun a ha hb' => by simp at ha hb'; omega)
  have hXmem : ∀ x ∈ X, x < r1 + g + r2 ∧ b + (x : ZMod n) ∈ S := by
    intro x hx
    rw [hXdef, mem_union, mem_range, mem_Ico] at hx
    rcases hx with hx | hx
    · exact ⟨by omega, tA x hx⟩
    · exact ⟨by omega, tB x hx.1 hx.2⟩
  let f : ℕ → ℕ := fun x => D (b + c) (b + (x : ZMod n))
  have hmaps : Set.MapsTo f X (Icc (n - (r1 + r2 - 1)) (n - 1)) := by
    intro x hx
    have hx' := hXmem x hx
    rw [mem_coe] at hx
    rw [hXdef, mem_union, mem_range, mem_Ico] at hx
    rw [mem_coe, mem_Icc]
    refine ⟨?_, hU _ _⟩
    rcases hx with hx | hx
    · have hxc : x ≤ c := by omega
      have := (hL (b + c) (c - x) (by omega) (by omega)).2
      simp only [f]
      rw [shift_sub b hxc]
      omega
    · have hxc : c ≤ x := by omega
      have := (hL (b + c) (x - c) (by omega) (by omega)).1
      simp only [f]
      rw [shift_add b hxc]
      omega
  have hinj : Set.InjOn f X := by
    intro x hx y hy hxy
    have hx' := hXmem x hx
    have hy' := hXmem y hy
    have := hS _ hwS hx'.2 hy'.2 hxy
    exact tinj x y (by omega) (by omega) this
  have := card_le_card_of_injOn f hmaps hinj
  rw [hXcard, Nat.card_Icc] at this
  omega

/-! Stage 2: graph bridge. -/

/-- Detour distance: supremum (in Nat) of the lengths of u-v paths.
For finite vertex types this set is bounded, so the sSup is a maximum
when the set is nonempty (and is 0 when no u-v path exists). -/
noncomputable def detour {V : Type*} (G : SimpleGraph V) (u v : V) : ℕ :=
  sSup {k | ∃ q : G.Walk u v, q.IsPath ∧ q.length = k}

section Graph

variable {n : ℕ}

lemma detour_bdd [NeZero n] (G : SimpleGraph (ZMod n)) (u v : ZMod n) :
    BddAbove {k | ∃ q : G.Walk u v, q.IsPath ∧ q.length = k} := by
  refine ⟨n - 1, ?_⟩
  rintro k ⟨q, hq, rfl⟩
  have := hq.length_lt
  rw [ZMod.card] at this
  omega

/-- Fact (U). -/
theorem detour_le [NeZero n] (G : SimpleGraph (ZMod n)) (u v : ZMod n) :
    detour G u v ≤ n - 1 := by
  apply csSup_le'
  rintro k ⟨q, hq, rfl⟩
  have := hq.length_lt
  rw [ZMod.card] at this
  omega

theorem le_detour [NeZero n] (G : SimpleGraph (ZMod n)) {u v : ZMod n}
    (q : G.Walk u v) (hq : q.IsPath) : q.length ≤ detour G u v :=
  le_csSup (detour_bdd G u v) ⟨q, hq, rfl⟩

/-- The walk a, a+1, ..., a+m along the cycle. -/
def upWalk (G : SimpleGraph (ZMod n)) (hcyc : ∀ i, G.Adj i (i + 1)) :
    (m : ℕ) → (a : ZMod n) → G.Walk a (a + m)
  | 0, a => SimpleGraph.Walk.nil.copy rfl (by simp)
  | m + 1, a => SimpleGraph.Walk.cons (hcyc a)
      ((upWalk G hcyc m (a + 1)).copy rfl (by push_cast; ring))

lemma upWalk_length (G : SimpleGraph (ZMod n)) (hcyc : ∀ i, G.Adj i (i + 1))
    (m : ℕ) (a : ZMod n) : (upWalk G hcyc m a).length = m := by
  induction m generalizing a with
  | zero => simp [upWalk]
  | succ m ih => simp [upWalk, ih]

lemma upWalk_support (G : SimpleGraph (ZMod n)) (hcyc : ∀ i, G.Adj i (i + 1))
    (m : ℕ) (a : ZMod n) :
    (upWalk G hcyc m a).support = (List.range (m + 1)).map (fun i : ℕ => a + i) := by
  induction m generalizing a with
  | zero => simp [upWalk]
  | succ m ih =>
    rw [List.range_succ_eq_map]
    simp only [upWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy, ih,
      List.map_cons, List.map_map]
    congr 1
    · simp
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      push_cast; ring

lemma upWalk_isPath (G : SimpleGraph (ZMod n)) (hcyc : ∀ i, G.Adj i (i + 1))
    (m : ℕ) (hm : m < n) (a : ZMod n) : (upWalk G hcyc m a).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, upWalk_support]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro x hx y hy hxy
  rw [List.mem_range] at hx hy
  exact cast_inj_lt (by omega) (by omega) (add_left_cancel hxy)

/-- Fact (L). -/
theorem detour_lower [NeZero n] (G : SimpleGraph (ZMod n)) (hcyc : ∀ i, G.Adj i (i + 1))
    (w : ZMod n) (k : ℕ) (hk0 : 0 < k) (hkn : k < n) :
    n - k ≤ detour G w (w + k) ∧ n - k ≤ detour G w (w - k) := by
  constructor
  · have e : w + (k : ZMod n) + ((n - k : ℕ) : ZMod n) = w := by
      rw [Nat.cast_sub hkn.le, ZMod.natCast_self]; ring
    let q := ((upWalk G hcyc (n - k) (w + k)).copy rfl e).reverse
    have hq : q.IsPath := by
      apply SimpleGraph.Walk.IsPath.reverse
      rw [SimpleGraph.Walk.isPath_copy]
      exact upWalk_isPath G hcyc _ (by omega) _
    have hl : q.length = n - k := by
      simp [q, upWalk_length]
    exact hl ▸ le_detour G q hq
  · have e : w + ((n - k : ℕ) : ZMod n) = w - k := by
      rw [Nat.cast_sub hkn.le, ZMod.natCast_self]; ring
    let q := (upWalk G hcyc (n - k) w).copy rfl e
    have hq : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_copy]
      exact upWalk_isPath G hcyc _ (by omega) _
    have hl : q.length = n - k := by
      simp [q, upWalk_length]
    exact hl ▸ le_detour G q hq

/-- Stage 2: local gap lemma for the detour distance of a graph on ZMod n
containing the Hamilton cycle 0 - 1 - ... - (n-1) - 0. -/
theorem gap_graph (n : ℕ) (G : SimpleGraph (ZMod n)) (hcyc : ∀ i, G.Adj i (i + 1))
    (S : Set (ZMod n)) (hS : ∀ w, w ∉ S → Set.InjOn (detour G w) S)
    (p : ZMod n) (r1 g r2 : ℕ) (h1 : 1 ≤ r1) (hg : 1 ≤ g) (h2 : 1 ≤ r2)
    (hsum : r1 + g + r2 ≤ n)
    (hA : ∀ j < r1, p - j ∈ S)
    (hX : ∀ i, 1 ≤ i → i ≤ g → p + i ∉ S)
    (hB : ∀ k, 1 ≤ k → k ≤ r2 → p + g + k ∈ S) :
    r1 + r2 ≤ g := by
  have : NeZero n := ⟨by omega⟩
  exact gap_abstract n (by omega) (detour G) (detour_lower G hcyc) (detour_le G)
    S hS p r1 g r2 h1 hg h2 hsum hA hX hB

end Graph

end DetourGap

#print axioms DetourGap.gap_abstract
#print axioms DetourGap.detour_le
#print axioms DetourGap.detour_lower
#print axioms DetourGap.gap_graph
