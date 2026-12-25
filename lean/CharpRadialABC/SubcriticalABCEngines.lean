module

public import CharpRadialABC.LowerTriangularDigitEntropy
public import CharpSumProduct.Mann
public import CharpSumProduct.Kneser
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Subcritical ABC Engines (Theorem 1.7(b)–(c))

This module formalizes the three subcritical ABC engines and their core additive-combinatorial
foundations:

1. **Section 1 — Prefix Density Shift, Functional Continuous Dyson–Mann, and Prime Circle Sumset**:
   - `prefix_density_global_minimizer_shift`
   - `functional_continuous_dyson_mann` (Theorem 1.7(b), wired to `CharpSumProduct.Mann.dyson_mann_finite_scale`)
   - `prime_circle_sumset_bound` (Cauchy–Davenport on `ZMod p_T`, wired to `CharpSumProduct.Kneser.kneser_addition_theorem`)

2. **Section 2 — Macroscopic–Toric Engine `(U1)`**:
   - `subcritical_abc_macro_toric_engine`

3. **Section 3 — Fourier-Uniform Engine `(U2)`**:
   - `subcritical_abc_fourier_uniform_engine`

4. **Section 4 — `F_p`-Subspace-Avoiding Engine `(U3)`**:
   - `subcritical_abc_subspace_avoiding_engine`
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace CharpRadialABC.SubcriticalABCEngines

/-! ## Section 1: Prefix Minimizer Shift, Functional Dyson–Mann, and Prime Circle Sumset -/

section PrefixAndDysonMann

/-- **Global Minimizer Prefix-Density Shift**:
If a sequence `u : ℕ → ℝ` satisfies the approximate prefix density lower bound
`∑_{x < k} u x ≥ β * k - E * N` for all `1 ≤ k ≤ N`, then shifting to a global minimizer
`aStar ≤ N` of `x ↦ (∑_{i < x} u i) - (β - δ) * x` gives `aStar ≤ (E / δ) * N` together with
the exact zero-error shifted prefix density `∑_{x < k} u (aStar + x) ≥ (β - δ) * k`. -/
theorem prefix_density_global_minimizer_shift
    {N : ℕ} (_hN : 0 < N) {u : ℕ → ℝ} (_hu0 : ∀ x < N, 0 ≤ u x)
    {β δ E : ℝ} (hδ : 0 < δ) (hE : 0 ≤ E)
    (hpref : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      β * (k : ℝ) - E * (N : ℝ) ≤ ∑ x ∈ Finset.range k, u x) :
    ∃ aStar : ℕ, aStar ≤ N ∧
      (aStar : ℝ) ≤ (E / δ) * (N : ℝ) ∧
      ∀ k : ℕ, 1 ≤ k → aStar + k ≤ N →
        (β - δ) * (k : ℝ) ≤ ∑ x ∈ Finset.range k, u (aStar + x) := by
  let g : ℕ → ℝ := fun x => (∑ i ∈ Finset.range x, u i) - (β - δ) * (x : ℝ)
  have hS_ne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  obtain ⟨aStar, haStar_mem, haStar_min⟩ := Finset.exists_min_image (Finset.range (N + 1)) g hS_ne
  have haStar_le : aStar ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp haStar_mem)
  refine ⟨aStar, haStar_le, ?_, ?_⟩
  · by_cases ha0 : aStar = 0
    · rw [ha0, Nat.cast_zero]
      exact mul_nonneg (div_nonneg hE hδ.le) (Nat.cast_nonneg N)
    · have ha1 : 1 ≤ aStar := Nat.one_le_iff_ne_zero.mpr ha0
      have h0mem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
      have hmin0 : g aStar ≤ g 0 := haStar_min 0 h0mem
      have hg0 : g 0 = 0 := by simp [g]
      have hpr := hpref aStar ha1 haStar_le
      have hmul : δ * (aStar : ℝ) ≤ E * (N : ℝ) := by
        rw [hg0] at hmin0
        dsimp only [g] at hmin0
        nlinarith only [hmin0, hpr]
      have hdiv : (aStar : ℝ) ≤ (E * (N : ℝ)) / δ := (le_div_iff₀ hδ).mpr (by linarith only [hmul])
      have hEq : (E * (N : ℝ)) / δ = (E / δ) * (N : ℝ) := by ring
      linarith only [hdiv, hEq]
  · intro k _ hle
    have hmem : aStar + k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    have hmink : g aStar ≤ g (aStar + k) := haStar_min (aStar + k) hmem
    have hsplit : ∑ i ∈ Finset.range (aStar + k), u i =
        (∑ i ∈ Finset.range aStar, u i) + ∑ x ∈ Finset.range k, u (aStar + x) :=
      Finset.sum_range_add u aStar k
    have hcast : ((aStar + k : ℕ) : ℝ) = (aStar : ℝ) + (k : ℝ) := Nat.cast_add aStar k
    dsimp only [g] at hmink
    rw [hsplit, hcast] at hmink
    nlinarith only [hmink]

private lemma card_block_biUnion_Icc {N Q : ℕ} (hQ : 0 < Q) (a : ℕ → ℕ)
    (ha : ∀ x < N, a x ≤ Q) (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N * Q) :
    let S := insert 0 ((Finset.range N).biUnion (fun x => Finset.Icc (x * Q + 1) (x * Q + a x)))
    let q := (k - 1) / Q
    let r := (k - 1) % Q + 1
    (S ∩ Finset.Icc 1 k).card = (∑ x ∈ Finset.range q, a x) + min r (a q) := by
  intro S q r
  have hkq : k = q * Q + r := by
    have hdm : q * Q + (k - 1) % Q = k - 1 := by
      rw [mul_comm]
      exact Nat.div_add_mod (k - 1) Q
    omega
  have hr1 : 1 ≤ r := by omega
  have hrQ : r ≤ Q := by
    have hlt := Nat.mod_lt (k - 1) hQ
    omega
  have hqN : q < N := by
    by_contra hge
    have hqge : N ≤ q := Nat.le_of_not_lt hge
    have hmul : N * Q ≤ q * Q := Nat.mul_le_mul_right Q hqge
    omega
  -- Express S ∩ [1, k] as disjoint union over x ∈ range (q + 1)
  have heq : S ∩ Finset.Icc 1 k =
      (Finset.range (q + 1)).biUnion (fun x =>
        if x < q then Finset.Icc (x * Q + 1) (x * Q + a x)
        else Finset.Icc (q * Q + 1) (q * Q + min r (a q))) := by
    ext t
    simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_Icc]
    constructor
    · rintro ⟨ht0 | ⟨x, hxN, htx1, htx2⟩, ht1, htk⟩
      · omega
      · have hax : a x ≤ Q := ha x hxN
        by_cases hxq : x < q
        · refine ⟨x, by omega, ?_⟩
          simp only [hxq, ↓reduceIte, Finset.mem_Icc]
          exact ⟨htx1, htx2⟩
        · have hxq_eq : x = q := by
            by_contra hne
            have hqlt : q + 1 ≤ x := by omega
            have hmul : (q + 1) * Q ≤ x * Q := Nat.mul_le_mul_right Q hqlt
            have : (q + 1) * Q = q * Q + Q := by ring
            omega
          subst hxq_eq
          refine ⟨q, Nat.lt_succ_self q, ?_⟩
          simp only [lt_irrefl, ↓reduceIte, Finset.mem_Icc]
          exact ⟨htx1, by omega⟩
    · rintro ⟨x, hxlt, htx⟩
      by_cases hxq : x < q
      · simp only [hxq, ↓reduceIte, Finset.mem_Icc] at htx
        have hax : a x ≤ Q := ha x (by omega)
        have hmul : (x + 1) * Q ≤ q * Q := Nat.mul_le_mul_right Q (by omega)
        have : (x + 1) * Q = x * Q + Q := by ring
        refine ⟨Or.inr ⟨x, by omega, htx.1, htx.2⟩, by omega, by omega⟩
      · have hxq_eq : x = q := by omega
        subst hxq_eq
        simp only [lt_irrefl, ↓reduceIte, Finset.mem_Icc] at htx
        refine ⟨Or.inr ⟨q, hqN, htx.1, by omega⟩, by omega, by omega⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (q + 1) : Set ℕ)
      (fun x => if x < q then Finset.Icc (x * Q + 1) (x * Q + a x)
        else Finset.Icc (q * Q + 1) (q * Q + min r (a q))) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_range] at hx hy
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t htx hty
    have hbx : x * Q + 1 ≤ t ∧ t ≤ x * Q + Q := by
      by_cases hxq : x < q
      · simp only [hxq, ↓reduceIte, Finset.mem_Icc] at htx
        have hax : a x ≤ Q := ha x (by omega)
        exact ⟨htx.1, by omega⟩
      · have hx_eq : x = q := by omega
        subst hx_eq
        simp only [lt_irrefl, ↓reduceIte, Finset.mem_Icc] at htx
        exact ⟨htx.1, by omega⟩
    have hby : y * Q + 1 ≤ t ∧ t ≤ y * Q + Q := by
      by_cases hyq : y < q
      · simp only [hyq, ↓reduceIte, Finset.mem_Icc] at hty
        have hay : a y ≤ Q := ha y (by omega)
        exact ⟨hty.1, by omega⟩
      · have hy_eq : y = q := by omega
        subst hy_eq
        simp only [lt_irrefl, ↓reduceIte, Finset.mem_Icc] at hty
        exact ⟨hty.1, by omega⟩
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hmul : (x + 1) * Q ≤ y * Q := Nat.mul_le_mul_right Q hlt
      have : (x + 1) * Q = x * Q + Q := by ring
      omega
    · have hmul : (y + 1) * Q ≤ x * Q := Nat.mul_le_mul_right Q hgt
      have : (y + 1) * Q = y * Q + Q := by ring
      omega
  rw [heq, Finset.card_biUnion hdisj, Finset.sum_range_succ]
  have hlast : (if q < q then Finset.Icc (q * Q + 1) (q * Q + a q)
      else Finset.Icc (q * Q + 1) (q * Q + min r (a q))).card = min r (a q) := by
    simp only [lt_irrefl, ↓reduceIte, Nat.card_Icc]
    omega
  rw [hlast]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxq : x < q := Finset.mem_range.mp hx
  simp only [hxq, ↓reduceIte, Nat.card_Icc]
  omega

private lemma prefix_density_1D_quantized {N Q : ℕ} (hN : 0 < N) (hQ : 0 < Q)
    {β : ℝ} (hβ : 0 < β) {u : ℕ → ℝ}
    (hu : ∀ x < N, 0 ≤ u x ∧ u x ≤ 1)
    (hpref : ∀ k : ℕ, 1 ≤ k → k ≤ N → β * (k : ℝ) ≤ ∑ x ∈ Finset.range k, u x) :
    let a : ℕ → ℕ := fun x => Nat.floor ((Q : ℝ) * u x)
    let S : Finset ℕ :=
      insert 0 ((Finset.range N).biUnion (fun x => Finset.Icc (x * Q + 1) (x * Q + a x)))
    ∀ k : ℕ, 1 ≤ k → k ≤ N * Q →
      (β - 2 / ((Q : ℝ) * β)) * (k : ℝ) ≤ ((S ∩ Finset.Icc 1 k).card : ℝ) := by
  intro a S k hk1 hkN
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hQβ_pos : (0 : ℝ) < (Q : ℝ) * β := mul_pos hQ_pos hβ
  have hβ1 : β ≤ 1 := by
    have h1 := hpref 1 le_rfl hN
    simp only [Nat.cast_one, mul_one, Finset.range_one, Finset.sum_singleton] at h1
    linarith only [h1, (hu 0 hN).2]
  have ha_le : ∀ x < N, a x ≤ Q := fun x hx =>
    Nat.floor_le_of_le (by nlinarith only [(hu x hx).2, hQ_pos])
  have ha_gt : ∀ x < N, (Q : ℝ) * u x - 1 < (a x : ℝ) := fun x _ => by
    have hlt := Nat.lt_floor_add_one ((Q : ℝ) * u x)
    linarith only [hlt]
  have hcard := card_block_biUnion_Icc hQ a ha_le k hk1 hkN
  set q := (k - 1) / Q
  set r := (k - 1) % Q + 1
  have hkq : k = q * Q + r := by
    have hdm : q * Q + (k - 1) % Q = k - 1 := by
      rw [mul_comm]
      exact Nat.div_add_mod (k - 1) Q
    omega
  have hr1 : 1 ≤ r := by omega
  have hrQ : r ≤ Q := by
    have hlt := Nat.mod_lt (k - 1) hQ
    omega
  have hqN : q < N := by
    by_contra hge
    have hqge : N ≤ q := Nat.le_of_not_lt hge
    have hmul : N * Q ≤ q * Q := Nat.mul_le_mul_right Q hqge
    omega
  have hsum_lb : ∀ m : ℕ, m ≤ N →
      (Q : ℝ) * (β * (m : ℝ)) - (m : ℝ) ≤ ((∑ x ∈ Finset.range m, a x : ℕ) : ℝ) := by
    intro m hmN
    by_cases hm0 : m = 0
    · simp [hm0]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hpr := hpref m hm1 hmN
      have h1 : (∑ x ∈ Finset.range m, ((Q : ℝ) * u x - 1)) ≤
          ∑ x ∈ Finset.range m, (a x : ℝ) := by
        refine Finset.sum_le_sum fun x hx => ?_
        exact (ha_gt x (lt_of_lt_of_le (Finset.mem_range.mp hx) hmN)).le
      have h2 : ∑ x ∈ Finset.range m, ((Q : ℝ) * u x - 1) =
          (Q : ℝ) * (∑ x ∈ Finset.range m, u x) - (m : ℝ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one]
      rw [Nat.cast_sum]
      nlinarith only [h1, h2, hpr, hQ_pos]
  rw [hcard, Nat.cast_add]
  have hk_cast : (k : ℝ) = (q : ℝ) * (Q : ℝ) + (r : ℝ) := by exact_mod_cast hkq
  by_cases hq0 : q = 0
  · have hkr : k = r := by
      rw [hq0, zero_mul, zero_add] at hkq
      exact hkq
    have hsum0 : (∑ x ∈ Finset.range q, a x) = 0 := by simp [hq0]
    rw [hsum0, Nat.cast_zero, zero_add, hq0]
    by_cases hka : k ≤ a 0
    · have hmin : min r (a 0) = k := by omega
      rw [hmin]
      have h1 : β * (k : ℝ) ≤ (k : ℝ) := by nlinarith only [hβ1, Nat.cast_nonneg (α := ℝ) k]
      have h2 : 0 ≤ 2 / ((Q : ℝ) * β) * (k : ℝ) :=
        mul_nonneg (div_nonneg (by norm_num) hQβ_pos.le) (Nat.cast_nonneg k)
      nlinarith only [h1, h2]
    · have hmin : min r (a 0) = a 0 := by omega
      rw [hmin]
      have ha0_lt : (a 0 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : a 0 + 1 ≤ k)
      have ha0_gt : (Q : ℝ) * u 0 - 1 < (a 0 : ℝ) := ha_gt 0 hN
      have hu0_ge : β ≤ u 0 := by
        have h1 := hpref 1 le_rfl hN
        simp only [Nat.cast_one, mul_one, Finset.range_one, Finset.sum_singleton] at h1
        exact h1
      have hQβ_le_k : (Q : ℝ) * β ≤ (k : ℝ) := by nlinarith only [ha0_lt, ha0_gt, hu0_ge, hQ_pos]
      have h1_le : (1 : ℝ) ≤ (2 / ((Q : ℝ) * β)) * (k : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hQβ_pos]
        nlinarith only [hQβ_le_k, hQβ_pos]
      have hk_le_Q : (k : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : k ≤ Q)
      nlinarith only [ha0_gt, hu0_ge, hQ_pos, h1_le, hk_le_Q, hβ]
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    have hq_err : (q : ℝ) + 1 ≤ (2 / ((Q : ℝ) * β)) * (k : ℝ) := by
      have hq2 : (q : ℝ) + 1 ≤ 2 * (q : ℝ) := by
        have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        linarith only [this]
      have hqQ_le_k : (q : ℝ) * (Q : ℝ) ≤ (k : ℝ) := by
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        linarith only [hk_cast, hr0]
      rw [div_mul_eq_mul_div, le_div_iff₀ hQβ_pos]
      nlinarith only [hq2, hqQ_le_k, hβ1, hQ_pos, hβ]
    by_cases hra : r ≤ a q
    · have hmin : min r (a q) = r := min_eq_left hra
      rw [hmin]
      have hlb := hsum_lb q (by omega)
      have hr_ge : β * (r : ℝ) ≤ (r : ℝ) := by nlinarith only [hβ1, Nat.cast_nonneg (α := ℝ) r]
      have hβk : β * (k : ℝ) = (Q : ℝ) * (β * (q : ℝ)) + β * (r : ℝ) := by rw [hk_cast]; ring
      linarith only [hlb, hr_ge, hβk, hq_err]
    · have hmin : min r (a q) = a q := min_eq_right (Nat.le_of_not_le hra)
      rw [hmin]
      have hlb := hsum_lb (q + 1) (by omega)
      have hsplit : (∑ x ∈ Finset.range (q + 1), a x) = (∑ x ∈ Finset.range q, a x) + a q :=
        Finset.sum_range_succ a q
      rw [hsplit] at hlb
      push_cast at hlb
      have hr_le_Q : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hrQ
      have hβk : β * (k : ℝ) ≤ (Q : ℝ) * (β * ((q : ℝ) + 1)) := by
        rw [hk_cast]; nlinarith only [hr_le_Q, hβ]
      rw [Nat.cast_sum]
      linarith only [hlb, hβk, hq_err]

/-- **Functional Continuous Dyson–Mann Theorem (Theorem 1.7(b))**:
Given prefix-dense density functions `u, v : ℕ → ℝ` on `Finset.range N` with densities `β, γ > 0`
and any nonnegative `w : ℕ → ℝ` dominating `min 1 (u x + v y)` whenever `u x > 0`, `v y > 0`, and
`z ∈ {x + y, x + y + 1}`, we have `min 1 (β + γ) * N ≤ ∑ z ∈ range N, w z`.
Proved by `Q`-ary 1D encoding wired directly to `CharpSumProduct.Mann.dyson_mann_finite_scale`. -/
theorem functional_continuous_dyson_mann
    {N : ℕ} (hN : 0 < N) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {u v w : ℕ → ℝ}
    (hu : ∀ x < N, 0 ≤ u x ∧ u x ≤ 1)
    (hv : ∀ y < N, 0 ≤ v y ∧ v y ≤ 1)
    (hw0 : ∀ z < N, 0 ≤ w z)
    (hpref_u : ∀ k : ℕ, 1 ≤ k → k ≤ N → β * (k : ℝ) ≤ ∑ x ∈ Finset.range k, u x)
    (hpref_v : ∀ k : ℕ, 1 ≤ k → k ≤ N → γ * (k : ℝ) ≤ ∑ y ∈ Finset.range k, v y)
    (hw_dom : ∀ x < N, ∀ y < N, ∀ z < N, 0 < u x → 0 < v y →
      (x + y = z ∨ x + y + 1 = z) → min 1 (u x + v y) ≤ w z) :
    min 1 (β + γ) * (N : ℝ) ≤ ∑ z ∈ Finset.range N, w z := by
  have hu0_pos : 0 < u 0 := by
    have h1 := hpref_u 1 le_rfl hN
    simp only [Nat.cast_one, mul_one, Finset.range_one, Finset.sum_singleton] at h1
    linarith only [h1, hβ]
  have hv0_pos : 0 < v 0 := by
    have h1 := hpref_v 1 le_rfl hN
    simp only [Nat.cast_one, mul_one, Finset.range_one, Finset.sum_singleton] at h1
    linarith only [h1, hγ]
  -- For every Q ≥ 1, prove the Q-quantized bound via dyson_mann_finite_scale
  have hQ_bound : ∀ Q : ℕ, 0 < Q →
      (min 1 (β + γ) - (2 / ((Q : ℝ) * β) + 2 / ((Q : ℝ) * γ))) * (N : ℝ) ≤
        ∑ z ∈ Finset.range N, w z := by
    intro Q hQ
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    let a : ℕ → ℕ := fun x => Nat.floor ((Q : ℝ) * u x)
    let b : ℕ → ℕ := fun y => Nat.floor ((Q : ℝ) * v y)
    let A1D : Finset ℕ :=
      insert 0 ((Finset.range N).biUnion (fun x => Finset.Icc (x * Q + 1) (x * Q + a x)))
    let B1D : Finset ℕ :=
      insert 0 ((Finset.range N).biUnion (fun y => Finset.Icc (y * Q + 1) (y * Q + b y)))
    have ha_le : ∀ x < N, a x ≤ Q := fun x hx =>
      Nat.floor_le_of_le (by nlinarith only [(hu x hx).2, hQ_pos])
    have hb_le : ∀ y < N, b y ≤ Q := fun y hy =>
      Nat.floor_le_of_le (by nlinarith only [(hv y hy).2, hQ_pos])
    have h0A : 0 ∈ A1D := Finset.mem_insert_self 0 _
    have h0B : 0 ∈ B1D := Finset.mem_insert_self 0 _
    let γEff : ℝ := min 1 (β + γ) - (2 / ((Q : ℝ) * β) + 2 / ((Q : ℝ) * γ))
    have hγEff1 : γEff ≤ 1 := by
      have hmin1 : min 1 (β + γ) ≤ 1 := min_le_left 1 (β + γ)
      have hε0 : 0 ≤ 2 / ((Q : ℝ) * β) + 2 / ((Q : ℝ) * γ) :=
        add_nonneg (div_nonneg (by norm_num) (mul_pos hQ_pos hβ).le)
          (div_nonneg (by norm_num) (mul_pos hQ_pos hγ).le)
      linarith only [hmin1, hε0]
    have hAB : ∀ k : ℕ, 1 ≤ k → k ≤ N * Q →
        γEff * (k : ℝ) ≤
          ((A1D ∩ Finset.Icc 1 k).card : ℝ) + ((B1D ∩ Finset.Icc 1 k).card : ℝ) := by
      intro k hk1 hkN
      have hA := prefix_density_1D_quantized hN hQ hβ hu hpref_u k hk1 hkN
      have hB := prefix_density_1D_quantized hN hQ hγ hv hpref_v k hk1 hkN
      have hmin2 : min 1 (β + γ) ≤ β + γ := min_le_right 1 (β + γ)
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      dsimp only [γEff]
      nlinarith only [hA, hB, hmin2, hk0]
    have hDM := CharpSumProduct.Mann.dyson_mann_finite_scale (N * Q) γEff hγEff1 A1D B1D h0A h0B
      hAB (N * Q) (Nat.mul_pos hN hQ) le_rfl
    -- Upper bound |(A1D + B1D) ∩ [1, N*Q]| by Q * ∑_{z < N} w z
    have hcover : (A1D + B1D) ∩ Finset.Icc 1 (N * Q) ⊆
        (Finset.range N).biUnion (fun z =>
          Finset.Icc (z * Q + 1) (z * Q + Nat.floor ((Q : ℝ) * w z))) := by
      intro c hc
      rcases Finset.mem_inter.mp hc with ⟨hcAB, hcIcc⟩
      rcases Finset.mem_Icc.mp hcIcc with ⟨hc1, hcNQ⟩
      rcases Finset.mem_add.mp hcAB with ⟨p, hpA, q, hqB, rfl⟩
      set z := (p + q - 1) / Q
      set t := (p + q - 1) % Q + 1
      have hzt : p + q = z * Q + t := by
        have hdm : z * Q + (p + q - 1) % Q = p + q - 1 := by
          rw [mul_comm]
          exact Nat.div_add_mod (p + q - 1) Q
        omega
      have ht1 : 1 ≤ t := by omega
      have htQ : t ≤ Q := by
        have hlt := Nat.mod_lt (p + q - 1) hQ
        omega
      have hzN : z < N := by
        by_contra hge
        have hzge : N ≤ z := Nat.le_of_not_lt hge
        have hmul : N * Q ≤ z * Q := Nat.mul_le_mul_right Q hzge
        omega
      have ht_le_Qw : (t : ℝ) ≤ (Q : ℝ) * w z := by
        have hp_cases : p = 0 ∨ ∃ x < N, x * Q + 1 ≤ p ∧ p ≤ x * Q + a x := by
          simpa only [A1D, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
            Finset.mem_Icc] using hpA
        have hq_cases : q = 0 ∨ ∃ y < N, y * Q + 1 ≤ q ∧ q ≤ y * Q + b y := by
          simpa only [B1D, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
            Finset.mem_Icc] using hqB
        rcases hp_cases with rfl | ⟨x, hxN, hpx1, hpx2⟩
        · rcases hq_cases with rfl | ⟨y, hyN, hqy1, hqy2⟩
          · omega
          · have hby : b y ≤ Q := hb_le y hyN
            have hyz : y = z := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hmul : (y + 1) * Q ≤ z * Q := Nat.mul_le_mul_right Q hlt
                have : (y + 1) * Q = y * Q + Q := by ring
                omega
              · have hmul : (z + 1) * Q ≤ y * Q := Nat.mul_le_mul_right Q hgt
                have : (z + 1) * Q = z * Q + Q := by ring
                omega
            subst hyz
            have htb : t ≤ b z := by omega
            have hby_pos : 1 ≤ b z := by omega
            have hvy_pos : 0 < v z := by
              have hle : (b z : ℝ) ≤ (Q : ℝ) * v z :=
                Nat.floor_le (mul_nonneg hQ_pos.le (hv z hzN).1)
              have h1 : (1 : ℝ) ≤ (b z : ℝ) := by exact_mod_cast hby_pos
              nlinarith only [hle, h1, hQ_pos]
            have hdom := hw_dom 0 hN z hzN z hzN hu0_pos hvy_pos (Or.inl (zero_add z))
            have ht_le_Qv : (t : ℝ) ≤ (Q : ℝ) * v z := by
              have h1 : (t : ℝ) ≤ (b z : ℝ) := by exact_mod_cast htb
              have h2 : (b z : ℝ) ≤ (Q : ℝ) * v z :=
                Nat.floor_le (mul_nonneg hQ_pos.le (hv z hzN).1)
              linarith only [h1, h2]
            have ht_le_Q : (t : ℝ) ≤ (Q : ℝ) := by exact_mod_cast htQ
            have hmin_le : (t : ℝ) ≤ (Q : ℝ) * min 1 (u 0 + v z) := by
              rw [mul_min_of_nonneg _ _ hQ_pos.le]
              exact le_min (by linarith only [ht_le_Q])
                (by nlinarith only [ht_le_Qv, hu0_pos, hQ_pos])
            nlinarith only [hmin_le, hdom, hQ_pos]
        · rcases hq_cases with rfl | ⟨y, hyN, hqy1, hqy2⟩
          · have hax : a x ≤ Q := ha_le x hxN
            have hxz : x = z := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hmul : (x + 1) * Q ≤ z * Q := Nat.mul_le_mul_right Q hlt
                have : (x + 1) * Q = x * Q + Q := by ring
                omega
              · have hmul : (z + 1) * Q ≤ x * Q := Nat.mul_le_mul_right Q hgt
                have : (z + 1) * Q = z * Q + Q := by ring
                omega
            subst hxz
            have hta : t ≤ a z := by omega
            have hax_pos : 1 ≤ a z := by omega
            have hux_pos : 0 < u z := by
              have hle : (a z : ℝ) ≤ (Q : ℝ) * u z :=
                Nat.floor_le (mul_nonneg hQ_pos.le (hu z hzN).1)
              have h1 : (1 : ℝ) ≤ (a z : ℝ) := by exact_mod_cast hax_pos
              nlinarith only [hle, h1, hQ_pos]
            have hdom := hw_dom z hzN 0 hN z hzN hux_pos hv0_pos (Or.inl (add_zero z))
            have ht_le_Qu : (t : ℝ) ≤ (Q : ℝ) * u z := by
              have h1 : (t : ℝ) ≤ (a z : ℝ) := by exact_mod_cast hta
              have h2 : (a z : ℝ) ≤ (Q : ℝ) * u z :=
                Nat.floor_le (mul_nonneg hQ_pos.le (hu z hzN).1)
              linarith only [h1, h2]
            have ht_le_Q : (t : ℝ) ≤ (Q : ℝ) := by exact_mod_cast htQ
            have hmin_le : (t : ℝ) ≤ (Q : ℝ) * min 1 (u z + v 0) := by
              rw [mul_min_of_nonneg _ _ hQ_pos.le]
              exact le_min (by linarith only [ht_le_Q])
                (by nlinarith only [ht_le_Qu, hv0_pos, hQ_pos])
            nlinarith only [hmin_le, hdom, hQ_pos]
          · have hax : a x ≤ Q := ha_le x hxN
            have hby : b y ≤ Q := hb_le y hyN
            set rx := p - x * Q
            set sy := q - y * Q
            have hrx : 1 ≤ rx ∧ rx ≤ a x := by omega
            have hsy : 1 ≤ sy ∧ sy ≤ b y := by omega
            have hux_pos : 0 < u x := by
              have hle : (a x : ℝ) ≤ (Q : ℝ) * u x :=
                Nat.floor_le (mul_nonneg hQ_pos.le (hu x hxN).1)
              have h1 : (1 : ℝ) ≤ (a x : ℝ) := by exact_mod_cast (by omega : 1 ≤ a x)
              nlinarith only [hle, h1, hQ_pos]
            have hvy_pos : 0 < v y := by
              have hle : (b y : ℝ) ≤ (Q : ℝ) * v y :=
                Nat.floor_le (mul_nonneg hQ_pos.le (hv y hyN).1)
              have h1 : (1 : ℝ) ≤ (b y : ℝ) := by exact_mod_cast (by omega : 1 ≤ b y)
              nlinarith only [hle, h1, hQ_pos]
            have hsum_eq : z * Q + t = (x + y) * Q + (rx + sy) := by
              have : (x + y) * Q = x * Q + y * Q := by ring
              omega
            have ha_real : (a x : ℝ) ≤ (Q : ℝ) * u x :=
              Nat.floor_le (mul_nonneg hQ_pos.le (hu x hxN).1)
            have hb_real : (b y : ℝ) ≤ (Q : ℝ) * v y :=
              Nat.floor_le (mul_nonneg hQ_pos.le (hv y hyN).1)
            by_cases hrsQ : rx + sy ≤ Q
            · have hxyz : x + y = z := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have hmul : (x + y + 1) * Q ≤ z * Q := Nat.mul_le_mul_right Q hlt
                  have : (x + y + 1) * Q = (x + y) * Q + Q := by ring
                  omega
                · have hmul : (z + 1) * Q ≤ (x + y) * Q := Nat.mul_le_mul_right Q hgt
                  have : (z + 1) * Q = z * Q + Q := by ring
                  omega
              have ht_le_ab : t ≤ a x + b y := by
                rw [hxyz] at hsum_eq
                omega
              have ht_le_Q : (t : ℝ) ≤ (Q : ℝ) := by exact_mod_cast htQ
              have ht_le_Quv : (t : ℝ) ≤ (Q : ℝ) * (u x + v y) := by
                have h1 : (t : ℝ) ≤ (a x : ℝ) + (b y : ℝ) := by exact_mod_cast ht_le_ab
                nlinarith only [h1, ha_real, hb_real]
              have hdom := hw_dom x hxN y hyN z hzN hux_pos hvy_pos (Or.inl hxyz)
              have hmin_le : (t : ℝ) ≤ (Q : ℝ) * min 1 (u x + v y) := by
                rw [mul_min_of_nonneg _ _ hQ_pos.le]
                exact le_min (by linarith only [ht_le_Q]) ht_le_Quv
              nlinarith only [hmin_le, hdom, hQ_pos]
            · have hxyz1 : x + y + 1 = z := by
                have hadd : (x + y + 1) * Q = (x + y) * Q + Q := by ring
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have hmul : (x + y + 2) * Q ≤ z * Q := Nat.mul_le_mul_right Q hlt
                  have : (x + y + 2) * Q = (x + y) * Q + 2 * Q := by ring
                  omega
                · have hmul : (z + 1) * Q ≤ (x + y + 1) * Q := Nat.mul_le_mul_right Q hgt
                  have : (z + 1) * Q = z * Q + Q := by ring
                  omega
              have hQ_lt_ab : Q < a x + b y := by omega
              have h1_lt_uv : (1 : ℝ) ≤ u x + v y := by
                have h1 : (Q : ℝ) < (a x : ℝ) + (b y : ℝ) := by exact_mod_cast hQ_lt_ab
                nlinarith only [h1, ha_real, hb_real, hQ_pos]
              have hdom := hw_dom x hxN y hyN z hzN hux_pos hvy_pos (Or.inr hxyz1)
              have h1_le_w : (1 : ℝ) ≤ w z := by
                have hmin_eq : min 1 (u x + v y) = 1 := min_eq_left h1_lt_uv
                linarith only [hdom, hmin_eq]
              have ht_le_Q : (t : ℝ) ≤ (Q : ℝ) := by exact_mod_cast htQ
              nlinarith only [ht_le_Q, h1_le_w, hQ_pos]
      refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_range.mpr hzN, Finset.mem_Icc.mpr ⟨by omega, ?_⟩⟩
      have ht_fl : t ≤ Nat.floor ((Q : ℝ) * w z) := Nat.le_floor ht_le_Qw
      omega
    have hcard_ub : (((A1D + B1D) ∩ Finset.Icc 1 (N * Q)).card : ℝ) ≤
        (Q : ℝ) * ∑ z ∈ Finset.range N, w z := by
      have h1 : ((A1D + B1D) ∩ Finset.Icc 1 (N * Q)).card ≤
          ∑ z ∈ Finset.range N, (Finset.Icc (z * Q + 1) (z * Q + Nat.floor ((Q : ℝ) * w z))).card :=
        (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      have h2 : ∑ z ∈ Finset.range N,
          (Finset.Icc (z * Q + 1) (z * Q + Nat.floor ((Q : ℝ) * w z))).card =
          ∑ z ∈ Finset.range N, Nat.floor ((Q : ℝ) * w z) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Nat.card_Icc]
        omega
      rw [h2] at h1
      have h3 : (((A1D + B1D) ∩ Finset.Icc 1 (N * Q)).card : ℝ) ≤
          ∑ z ∈ Finset.range N, (Nat.floor ((Q : ℝ) * w z) : ℝ) := by
        exact_mod_cast h1
      have h4 : ∑ z ∈ Finset.range N, (Nat.floor ((Q : ℝ) * w z) : ℝ) ≤
          ∑ z ∈ Finset.range N, (Q : ℝ) * w z :=
        Finset.sum_le_sum fun z hz =>
          Nat.floor_le (mul_nonneg hQ_pos.le (hw0 z (Finset.mem_range.mp hz)))
      rw [← Finset.mul_sum] at h4
      linarith only [h3, h4]
    have hmul_eq : γEff * ((N * Q : ℕ) : ℝ) = (Q : ℝ) * (γEff * (N : ℝ)) := by
      push_cast; ring
    have hQ_le : (Q : ℝ) * (γEff * (N : ℝ)) ≤ (Q : ℝ) * ∑ z ∈ Finset.range N, w z := by
      linarith only [hDM, hcard_ub, hmul_eq]
    exact le_of_mul_le_mul_left hQ_le hQ_pos
  -- Take Q → ∞ via le_of_forall_pos_le_add
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set C : ℝ := (2 / β + 2 / γ) * (N : ℝ)
  have hC_pos : 0 < C := mul_pos (add_pos (div_pos (by norm_num) hβ) (div_pos (by norm_num) hγ))
    (Nat.cast_pos.mpr hN)
  obtain ⟨Q, hQ_ge⟩ := exists_nat_gt (C / ε)
  have hQ_pos_real : (0 : ℝ) < (Q : ℝ) := lt_trans (div_pos hC_pos hε) hQ_ge
  have hQ : 0 < Q := Nat.cast_pos.mp hQ_pos_real
  have hQb := hQ_bound Q hQ
  have herr_eq : (2 / ((Q : ℝ) * β) + 2 / ((Q : ℝ) * γ)) * (N : ℝ) = C / (Q : ℝ) := by
    dsimp only [C]
    field_simp
  have hCQ : C / (Q : ℝ) ≤ ε := by
    rw [div_le_iff₀ hQ_pos_real]
    have h1 : C < (Q : ℝ) * ε := (div_lt_iff₀ hε).mp hQ_ge
    linarith only [h1]
  nlinarith only [hQb, herr_eq, hCQ]

end PrefixAndDysonMann

section PrimeCircleSumset

/-- **Cauchy–Davenport on `ZMod pT` (`prime_circle_sumset_bound`)**:
For any prime `pT` and any nonempty `U, V : Finset (ZMod pT)`,
`min pT (U.card + V.card - 1) ≤ (U + V).card`.
Wired directly to `CharpSumProduct.Kneser.kneser_addition_theorem`. -/
theorem prime_circle_sumset_bound {pT : ℕ} [Fact pT.Prime]
    (U V : Finset (ZMod pT)) (hU : U.Nonempty) (hV : V.Nonempty) :
    min pT (U.card + V.card - 1) ≤ (U + V).card := by
  have hp : pT.Prime := Fact.out
  have : NeZero pT := ⟨hp.ne_zero⟩
  obtain ⟨H, Hfin, hHstab, hHfin, hKneser⟩ :=
    CharpSumProduct.Kneser.kneser_addition_theorem U V hU hV
  have h0H : 0 ∈ Hfin := (hHfin 0).mpr H.zero_mem
  have huniv_add : (Finset.univ : Finset (ZMod pT)) + Hfin = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x =>
      Finset.mem_add.mpr ⟨x, Finset.mem_univ x, 0, h0H, add_zero x⟩
  have hdiv : Hfin.card ∣ pT := by
    have hd := CharpSumProduct.Kneser.card_subgroupFinset_dvd_card_add hHfin
      (Finset.univ : Finset (ZMod pT))
    rwa [huniv_add, Finset.card_univ, ZMod.card] at hd
  rcases (Nat.dvd_prime hp).mp hdiv with h1 | hpT
  · have hU_le : U.card ≤ (U + Hfin).card :=
      Finset.card_le_card (CharpSumProduct.Kneser.subset_add_subgroupFinset U hHfin)
    have hV_le : V.card ≤ (V + Hfin).card :=
      Finset.card_le_card (CharpSumProduct.Kneser.subset_add_subgroupFinset V hHfin)
    have hge : U.card + V.card - 1 ≤ (U + V).card := by omega
    exact le_trans (min_le_right pT _) hge
  · rcases hU with ⟨u₀, hu₀⟩
    rcases hV with ⟨v₀, hv₀⟩
    have huv : u₀ + v₀ ∈ U + V := Finset.mem_add.mpr ⟨u₀, hu₀, v₀, hv₀, rfl⟩
    have hsub : Hfin.image (fun h => h + (u₀ + v₀)) ⊆ U + V := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨h, hh, rfl⟩
      exact ((hHstab h).mp ((hHfin h).mp hh) (u₀ + v₀)).mp huv
    have hcard_eq : (Hfin.image (fun h => h + (u₀ + v₀))).card = Hfin.card :=
      Finset.card_image_of_injective Hfin (add_left_injective (u₀ + v₀))
    have hpT_le : pT ≤ (U + V).card := by
      calc
        pT = Hfin.card := hpT.symm
        _ = (Hfin.image (fun h => h + (u₀ + v₀))).card := hcard_eq.symm
        _ ≤ (U + V).card := Finset.card_le_card hsub
    exact le_trans (min_le_left pT _) hpT_le

/-- Uniform version of `prime_circle_sumset_bound` covering both `pT = 1` (degenerate torus) and
prime `pT`. -/
theorem prime_or_one_circle_sumset_bound {pT : ℕ} [NeZero pT] (hpT : pT = 1 ∨ pT.Prime)
    (U V : Finset (ZMod pT)) (hU : U.Nonempty) (hV : V.Nonempty) :
    min pT (U.card + V.card - 1) ≤ (U + V).card := by
  rcases hpT with rfl | hp
  · have hne : (U + V).Nonempty := hU.add hV
    exact le_trans (min_le_left 1 _) (Finset.one_le_card.mpr hne)
  · have : Fact pT.Prime := ⟨hp⟩
    exact prime_circle_sumset_bound U V hU hV

end PrimeCircleSumset

/-! ## Section 2: Macroscopic–Toric Engine `(U1)` and Basis-Rotation Bridge -/

section MacroToricEngine

open MeasureTheory ProbabilityTheory CharpSumProduct CharpProjections
open scoped ProbabilityTheory

/-- **Bridge from `lower_triangular_digit_entropy_basis_rotation` to the `L^1` bad-pair bound**:
Given a high-entropy coordinate set `I ⊆ [0, m)` (where `digitEntropy Y μ i ≥ cDig * log |F|`)
and a rotated-basis set `J ⊆ [0, m)` (where `∑ k, H[π_H(t^j u_k Y)] ≤ εRot * m * log |F|`),
letting `S = (fullSliceSet H).image Fin.val`, we obtain
`∑ j ∈ J, |{i ∈ I : i + j < m ∧ i + j ∉ S}| ≤ (εRot / cDig) * m^2`. -/
lemma bad_pair_sum_le_of_basis_rotation
    {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f m : ℕ} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (hF : 1 < Fintype.card F)
    (H : AddSubgroup (TruncPoly F m))
    {Y : Ω → TruncPoly F m} (hY : Measurable Y)
    {I J : Finset ℕ} (_hI : I ⊆ Finset.range m) (hJ : J ⊆ Finset.range m)
    {cDig εRot : ℝ} (hcDig : 0 < cDig) (hεRot : 0 ≤ εRot)
    (hI_dig : ∀ i ∈ I, ∀ hi : i < m,
      cDig * Real.log (Fintype.card F : ℝ) ≤
        LowerTriangularDigitEntropy.digitEntropy Y μ ⟨i, hi⟩)
    (hJ_rot : ∀ j ∈ J, ∀ hj : j < m,
      ∃ u : Fin f → (TruncPoly F m)ˣ,
        Submodule.span (ZMod p)
          (Set.range (fun k : Fin f => (u k).val.coeff ⟨0, by omega⟩)) = ⊤ ∧
        ∑ k : Fin f,
          H[(QuotientAddGroup.mk' H) ∘ (fun y => tPow j * (u k).val * y) ∘ Y ; μ] ≤
            εRot * (m : ℝ) * Real.log (Fintype.card F : ℝ)) :
    let S : Finset ℕ := (LowerTriangularDigitEntropy.fullSliceSet H).image Fin.val
    ∑ j ∈ J, ((I.filter (fun i => i + j < m ∧ i + j ∉ S)).card : ℝ) ≤
      (εRot / cDig) * (m : ℝ) ^ 2 := by
  intro S
  have hlogF_pos : 0 < Real.log (Fintype.card F : ℝ) :=
    Real.log_pos (by exact_mod_cast hF)
  have hper_j : ∀ j ∈ J,
      ((I.filter (fun i => i + j < m ∧ i + j ∉ S)).card : ℝ) ≤ (εRot / cDig) * (m : ℝ) := by
    intro j hjJ
    have hj : j < m := Finset.mem_range.mp (hJ hjJ)
    obtain ⟨u, hspan, hent⟩ := hJ_rot j hjJ hj
    have hlt := LowerTriangularDigitEntropy.lower_triangular_digit_entropy_basis_rotation
      (μ := μ) hj u hspan H hY
    set T : Finset (Fin (m - j)) :=
      (Finset.univ : Finset (Fin (m - j))).filter
        (fun i => (⟨j + i.1, by omega⟩ : Fin m) ∉ LowerTriangularDigitEntropy.fullSliceSet H)
    set B : Finset ℕ := I.filter (fun i => i + j < m ∧ i + j ∉ S)
    let Tsub : Finset (Fin (m - j)) := T.filter (fun i => i.1 ∈ B)
    have hcard_eq : B.card = Tsub.card := by
      refine Finset.card_bij (fun i hi => (⟨i, by
        have h := (Finset.mem_filter.mp hi).2.1; omega⟩ : Fin (m - j))) ?_ ?_ ?_
      · intro i hi
        have hhi := Finset.mem_filter.mp hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
        intro hmem
        apply hhi.2.2
        refine Finset.mem_image.mpr ⟨⟨j + i, by omega⟩, hmem, by dsimp; omega⟩
      · intro i₁ _ i₂ _ h
        exact congrArg Fin.val h
      · intro i hi
        have hiB : i.1 ∈ B := (Finset.mem_filter.mp hi).2
        exact ⟨i.1, hiB, Fin.ext rfl⟩
    have hsum_ge : (B.card : ℝ) * (cDig * Real.log (Fintype.card F : ℝ)) ≤
        ∑ i ∈ T, LowerTriangularDigitEntropy.digitEntropy Y μ ⟨i.1, by omega⟩ := by
      have h1 : (Tsub.card : ℝ) * (cDig * Real.log (Fintype.card F : ℝ)) ≤
          ∑ i ∈ Tsub, LowerTriangularDigitEntropy.digitEntropy Y μ ⟨i.1, by omega⟩ := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i hi => ?_
        have hiI : i.1 ∈ I := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).1
        exact hI_dig i.1 hiI (by omega)
      have h2 : ∑ i ∈ Tsub, LowerTriangularDigitEntropy.digitEntropy Y μ ⟨i.1, by omega⟩ ≤
          ∑ i ∈ T, LowerTriangularDigitEntropy.digitEntropy Y μ ⟨i.1, by omega⟩ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ T) fun i _ _ => ?_
        rw [LowerTriangularDigitEntropy.digitEntropy_eq_condEntropy hY]
        exact condEntropy_nonneg _ _ _
      rw [hcard_eq]
      linarith only [h1, h2]
    have hmul_le : (B.card : ℝ) * (cDig * Real.log (Fintype.card F : ℝ)) ≤
        εRot * (m : ℝ) * Real.log (Fintype.card F : ℝ) :=
      hsum_ge.trans (hlt.trans hent)
    have hdiv_log : (B.card : ℝ) * cDig ≤ εRot * (m : ℝ) := by
      have h1 : ((B.card : ℝ) * cDig) * Real.log (Fintype.card F : ℝ) ≤
          (εRot * (m : ℝ)) * Real.log (Fintype.card F : ℝ) := by
        linarith only [hmul_le]
      exact le_of_mul_le_mul_right h1 hlogF_pos
    have hdiv_c : (B.card : ℝ) ≤ (εRot * (m : ℝ)) / cDig := (le_div_iff₀ hcDig).mpr hdiv_log
    have hEq : (εRot * (m : ℝ)) / cDig = (εRot / cDig) * (m : ℝ) := by ring
    linarith only [hdiv_c, hEq]
  have hsum_le : ∑ j ∈ J, ((I.filter (fun i => i + j < m ∧ i + j ∉ S)).card : ℝ) ≤
      (J.card : ℝ) * ((εRot / cDig) * (m : ℝ)) := by
    calc
      ∑ j ∈ J, ((I.filter (fun i => i + j < m ∧ i + j ∉ S)).card : ℝ)
        ≤ ∑ _j ∈ J, (εRot / cDig) * (m : ℝ) := Finset.sum_le_sum hper_j
      _ = (J.card : ℝ) * ((εRot / cDig) * (m : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hJ_le : (J.card : ℝ) ≤ (m : ℝ) := by
    have hcard : J.card ≤ m := by
      simpa [Finset.card_range] using Finset.card_le_card hJ
    exact_mod_cast hcard
  have hnonneg : 0 ≤ (εRot / cDig) * (m : ℝ) :=
    mul_nonneg (div_nonneg hεRot hcDig.le) (Nat.cast_nonneg m)
  have hmul : (J.card : ℝ) * ((εRot / cDig) * (m : ℝ)) ≤ (m : ℝ) * ((εRot / cDig) * (m : ℝ)) :=
    mul_le_mul_of_nonneg_right hJ_le hnonneg
  have hsq : (m : ℝ) * ((εRot / cDig) * (m : ℝ)) = (εRot / cDig) * (m : ℝ) ^ 2 := by ring
  linarith only [hsum_le, hmul, hsq]

private lemma swap_bad_pair_sum (I J S : Finset ℕ) (m : ℕ) :
    ∑ i ∈ I, ((J.filter (fun j => i + j < m ∧ i + j ∉ S)).card : ℝ) =
      ∑ j ∈ J, ((I.filter (fun i => i + j < m ∧ i + j ∉ S)).card : ℝ) := by
  have hnat :
      ∑ i ∈ I, (J.filter (fun j => i + j < m ∧ i + j ∉ S)).card =
        ∑ j ∈ J, (I.filter (fun i => i + j < m ∧ i + j ∉ S)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  exact_mod_cast hnat

/-- **Macroscopic–Toric Subcritical ABC Engine (`subcritical_abc_macro_toric_engine`, Theorem 1.7(c)(U1))**:
On `I, J, S ⊆ Finset.range m` equipped with a disjoint `(N × pT)`-cell partition
`cell : ℕ → ZMod pT → Finset ℕ` (`pT = 1 ∨ pT.Prime`) of uniform cell sizes within
`(1 ± ηCell) * m / (N * pT)`, given:
- the `L^1` bad-pair bound `∑ j ∈ J, |{i ∈ I : i + j < m ∧ i + j ∉ S}| ≤ δ₁ * m^2`,
- Markov pruning `Igood := I.filter (fun i => |{j ∈ J : i + j < m ∧ i + j ∉ S}| ≤ τBad)` with
  `τBad ≤ εCov * (m / (N * pT))`,
- approximate prefix densities on active torus bins `U x = {r | (Igood ∩ cell x r).Nonempty}`
  and `V y : Finset (ZMod pT)` with fixed Stage A-ter parameters `δ = Δ / 32` and
  `Eu, Ev ≤ Δ^2 / 1024`,
- `(3 × 2)`-interior cell covering: for every `x, y, Z < N` (`Z + 1 < N`) with
  `x + y = Z ∨ x + y + 1 = Z`, `r ∈ U x`, `s ∈ V y`, there exists `i ∈ Igood ∩ cell x r`
  such that `cell (Z + 1) (r + s + 1) \ badSet ⊆ i + J`, with per-cell boundary defect
  `|badSet ∩ cell z q| ≤ εBd * (m / (N * pT))`,
- scale parameters `32 / Δ ≤ N`, `(if pT = 1 then 0 else 1 / pT) ≤ Δ / 64`,
  `ηCell + εBd + εCov ≤ Δ / 32`,
we conclude:
  `(min 1 (β' + γ) - (7 / 32) * Δ) * m ≤ S.card`.
Wired directly to `prefix_density_global_minimizer_shift`, `prime_or_one_circle_sumset_bound`,
and `functional_continuous_dyson_mann`. -/
theorem subcritical_abc_macro_toric_engine
    {m N pT : ℕ} (hm : 0 < m) (hN : 0 < N) [NeZero pT] (hpT : pT = 1 ∨ pT.Prime)
    {I J S E_omit : Finset ℕ}
    (cell : ℕ → ZMod pT → Finset ℕ)
    (hcell_sub : ∀ x < N, ∀ r : ZMod pT, cell x r ⊆ Finset.range m)
    (hcell_disj : ∀ x₁ < N, ∀ r₁ : ZMod pT, ∀ x₂ < N, ∀ r₂ : ZMod pT,
      (x₁, r₁) ≠ (x₂, r₂) → Disjoint (cell x₁ r₁) (cell x₂ r₂))
    {β' γ Δ ηCell εBd εCov τBad εPref Ev δ₁ : ℝ}
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hβ' : Δ / 32 < β') (hγ : Δ / 32 < γ)
    (hη0 : 0 ≤ ηCell) (hεBd0 : 0 ≤ εBd) (hεCov0 : 0 ≤ εCov)
    (hεPref0 : 0 ≤ εPref) (hδ₁0 : 0 ≤ δ₁)
    (hloss : ηCell + εBd + εCov ≤ Δ / 32)
    (hN_large : 32 / Δ ≤ (N : ℝ))
    (hpT_large : (if pT = 1 then (0 : ℝ) else 1 / (pT : ℝ)) ≤ Δ / 64)
    (hτBad_pos : 0 < τBad)
    (hτBad : τBad ≤ εCov * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))))
    (hEu_budget : ηCell + εPref + δ₁ * (m : ℝ) / τBad ≤ Δ ^ 2 / 1024)
    (hEv0 : 0 ≤ Ev) (hEv : Ev ≤ Δ ^ 2 / 1024)
    (hcell_lb : ∀ x < N, ∀ r : ZMod pT,
      (1 - ηCell) * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))) ≤ ((cell x r).card : ℝ))
    (hcell_ub : ∀ x < N, ∀ r : ZMod pT,
      ((cell x r).card : ℝ) ≤ (1 + ηCell) * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))))
    (hE_omit : (E_omit.card : ℝ) ≤ εBd * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))))
    (hbad_sum : ∑ j ∈ J, ((I.filter (fun i => i + j < m ∧ i + j ∉ S)).card : ℝ) ≤
      δ₁ * (m : ℝ) ^ 2)
    (V : ℕ → Finset (ZMod pT))
    (hI_prefix : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      β' * (k : ℝ) * ((m : ℝ) / (N : ℝ)) - εPref * (m : ℝ) ≤
        ((I ∩ (Finset.range k).biUnion (fun x =>
          (Finset.univ : Finset (ZMod pT)).biUnion (fun r => cell x r))).card : ℝ))
    (hpref_v : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      γ * (k : ℝ) - Ev * (N : ℝ) ≤
        ∑ y ∈ Finset.range k, (((V y).card : ℝ) / (pT : ℝ)))
    (hcover : ∀ x < N, ∀ y < N, ∀ Z < N, Z + 1 < N →
      (x + y = Z ∨ x + y + 1 = Z) →
      ∀ r : ZMod pT, ∀ s ∈ V y, ∀ i ∈ cell x r,
        ∀ t ∈ cell (Z + 1) (r + s + 1), ∃ j ∈ J ∪ E_omit, i + j = t) :
    (min 1 (β' + γ) - (7 / 32) * Δ) * (m : ℝ) ≤ (S.card : ℝ) := by
  let Igood : Finset ℕ :=
    I.filter (fun i => ((J.filter (fun j => i + j < m ∧ i + j ∉ S)).card : ℝ) ≤ τBad)
  let Ibad : Finset ℕ :=
    I.filter (fun i => ¬(((J.filter (fun j => i + j < m ∧ i + j ∉ S)).card : ℝ) ≤ τBad))
  let U : ℕ → Finset (ZMod pT) :=
    fun x => Finset.univ.filter (fun r : ZMod pT => (Igood ∩ cell x r).Nonempty)
  let u : ℕ → ℝ := fun x => ((U x).card : ℝ) / (pT : ℝ)
  let v : ℕ → ℝ := fun y => ((V y).card : ℝ) / (pT : ℝ)
  have hpT_pos : (0 : ℝ) < (pT : ℝ) := Nat.cast_pos.mpr (NeZero.pos pT)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hδ_pos : (0 : ℝ) < Δ / 32 := by linarith only [hΔ]
  -- Step 0 (Genuine Markov extraction from raw I to Igood and cell-density prefix bound for u)
  have hIbad_card : (Ibad.card : ℝ) ≤ δ₁ * (m : ℝ) ^ 2 / τBad := by
    have hswap := swap_bad_pair_sum I J S m
    have hsum_I : ∑ i ∈ I, ((J.filter (fun j => i + j < m ∧ i + j ∉ S)).card : ℝ) ≤
        δ₁ * (m : ℝ) ^ 2 := by
      rw [hswap]; exact hbad_sum
    have hmarkov : (Ibad.card : ℝ) * τBad ≤
        ∑ i ∈ I, ((J.filter (fun j => i + j < m ∧ i + j ∉ S)).card : ℝ) := by
      calc
        (Ibad.card : ℝ) * τBad
          = ∑ _i ∈ Ibad, τBad := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Ibad, ((J.filter (fun j => i + j < m ∧ i + j ∉ S)).card : ℝ) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hnot := (Finset.mem_filter.mp hi).2
              exact (not_le.mp hnot).le
        _ ≤ ∑ i ∈ I, ((J.filter (fun j => i + j < m ∧ i + j ∉ S)).card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ I) fun _ _ _ =>
                Nat.cast_nonneg _
    exact (le_div_iff₀ hτBad_pos).mpr (hmarkov.trans hsum_I)
  set Eu : ℝ := ηCell + εPref + δ₁ * (m : ℝ) / τBad
  have hEu0 : 0 ≤ Eu := by
    dsimp only [Eu]
    have hdiv_nn : 0 ≤ δ₁ * (m : ℝ) / τBad := by positivity
    linarith only [hη0, hεPref0, hdiv_nn]
  have hEu : Eu ≤ Δ ^ 2 / 1024 := hEu_budget
  have hpref_u : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      β' * (k : ℝ) - Eu * (N : ℝ) ≤ ∑ x ∈ Finset.range k, u x := by
    intro k hk1 hkN
    let prefCell : Finset ℕ := (Finset.range k).biUnion (fun x =>
      (Finset.univ : Finset (ZMod pT)).biUnion (fun r => cell x r))
    have hsub_split : I ∩ prefCell ⊆ (Igood ∩ prefCell) ∪ Ibad := by
      intro i hi
      rcases Finset.mem_inter.mp hi with ⟨hiI, hiP⟩
      by_cases hg : ((J.filter (fun j => i + j < m ∧ i + j ∉ S)).card : ℝ) ≤ τBad
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hiI, hg⟩, hiP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiI, hg⟩)
    have hcard_split : ((I ∩ prefCell).card : ℝ) ≤
        ((Igood ∩ prefCell).card : ℝ) + (Ibad.card : ℝ) := by
      have h1 : (I ∩ prefCell).card ≤ (Igood ∩ prefCell).card + Ibad.card :=
        (Finset.card_le_card hsub_split).trans (Finset.card_union_le _ _)
      exact_mod_cast h1
    have hgood_cover : Igood ∩ prefCell ⊆
        (Finset.range k).biUnion (fun x => (U x).biUnion (fun r => cell x r)) := by
      intro i hi
      rcases Finset.mem_inter.mp hi with ⟨hiG, hiP⟩
      rcases Finset.mem_biUnion.mp hiP with ⟨x, hx, hiX⟩
      rcases Finset.mem_biUnion.mp hiX with ⟨r, _, hiC⟩
      have hrU : r ∈ U x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, ⟨i, Finset.mem_inter.mpr ⟨hiG, hiC⟩⟩⟩
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr ⟨r, hrU, hiC⟩⟩
    have hgood_ub : ((Igood ∩ prefCell).card : ℝ) ≤
        (∑ x ∈ Finset.range k, u x) * ((1 + ηCell) * ((m : ℝ) / (N : ℝ))) := by
      have h1 : ((Igood ∩ prefCell).card : ℝ) ≤
          ∑ x ∈ Finset.range k, ∑ r ∈ U x, ((cell x r).card : ℝ) := by
        have hnat : (Igood ∩ prefCell).card ≤
            ∑ x ∈ Finset.range k, ∑ r ∈ U x, (cell x r).card := by
          calc
            (Igood ∩ prefCell).card
              ≤ ((Finset.range k).biUnion (fun x => (U x).biUnion (fun r => cell x r))).card :=
                  Finset.card_le_card hgood_cover
            _ ≤ ∑ x ∈ Finset.range k, ((U x).biUnion (fun r => cell x r)).card :=
                  Finset.card_biUnion_le
            _ ≤ ∑ x ∈ Finset.range k, ∑ r ∈ U x, (cell x r).card :=
                  Finset.sum_le_sum fun x _ => Finset.card_biUnion_le
        exact_mod_cast hnat
      have h2 : ∑ x ∈ Finset.range k, ∑ r ∈ U x, ((cell x r).card : ℝ) ≤
          ∑ x ∈ Finset.range k, u x * ((1 + ηCell) * ((m : ℝ) / (N : ℝ))) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hxN : x < N := lt_of_lt_of_le (Finset.mem_range.mp hx) hkN
        calc
          ∑ r ∈ U x, ((cell x r).card : ℝ)
            ≤ ∑ _r ∈ U x, (1 + ηCell) * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))) :=
                Finset.sum_le_sum fun r _ => hcell_ub x hxN r
          _ = ((U x).card : ℝ) * ((1 + ηCell) * ((m : ℝ) / ((N : ℝ) * (pT : ℝ)))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = u x * ((1 + ηCell) * ((m : ℝ) / (N : ℝ))) := by
                dsimp only [u]; field_simp [hpT_pos.ne', hN_pos.ne']
      rw [← Finset.sum_mul] at h2
      exact h1.trans h2
    have hIp := hI_prefix k hk1 hkN
    have hmul_eq : δ₁ * (m : ℝ) ^ 2 / τBad = (δ₁ * (m : ℝ) / τBad) * (m : ℝ) := by ring
    have hIgood_lb : (β' * (k : ℝ) - (εPref + δ₁ * (m : ℝ) / τBad) * (N : ℝ)) *
        ((m : ℝ) / (N : ℝ)) ≤ ((Igood ∩ prefCell).card : ℝ) := by
      have hEq : (β' * (k : ℝ) - (εPref + δ₁ * (m : ℝ) / τBad) * (N : ℝ)) * ((m : ℝ) / (N : ℝ)) =
          β' * (k : ℝ) * ((m : ℝ) / (N : ℝ)) - εPref * (m : ℝ) -
            (δ₁ * (m : ℝ) / τBad) * (m : ℝ) := by
        field_simp [hN_pos.ne']
        ring
      linarith only [hIp, hcard_split, hIbad_card, hmul_eq, hEq]
    have hdiv_step : β' * (k : ℝ) - (εPref + δ₁ * (m : ℝ) / τBad) * (N : ℝ) ≤
        (∑ x ∈ Finset.range k, u x) * (1 + ηCell) := by
      have hmN_pos : 0 < (m : ℝ) / (N : ℝ) := div_pos hm_pos hN_pos
      have hcomb := hIgood_lb.trans hgood_ub
      have hR : (∑ x ∈ Finset.range k, u x) * ((1 + ηCell) * ((m : ℝ) / (N : ℝ))) =
          ((∑ x ∈ Finset.range k, u x) * (1 + ηCell)) * ((m : ℝ) / (N : ℝ)) := by ring
      rw [hR] at hcomb
      exact le_of_mul_le_mul_right hcomb hmN_pos
    have hsum_u_le : ∑ x ∈ Finset.range k, u x ≤ (N : ℝ) := by
      have h1 : ∑ x ∈ Finset.range k, u x ≤ ∑ _x ∈ Finset.range k, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        dsimp only [u]
        rw [div_le_one hpT_pos]
        have hle : (U x).card ≤ pT := by
          simpa [Finset.card_univ, ZMod.card] using Finset.card_le_univ (U x)
        exact_mod_cast hle
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
      have hkN_r : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
      linarith only [h1, hkN_r]
    have hη_mul : (∑ x ∈ Finset.range k, u x) * ηCell ≤ ηCell * (N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hsum_u_le hη0
      linarith only [h1]
    dsimp only [Eu]
    linarith only [hdiv_step, hη_mul]
  have hu_bounds : ∀ x < N, 0 ≤ u x ∧ u x ≤ 1 := fun x _ => by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpT_pos.le, ?_⟩
    rw [div_le_one hpT_pos]
    have hle : (U x).card ≤ pT := by
      simpa [Finset.card_univ, ZMod.card] using Finset.card_le_univ (U x)
    exact_mod_cast hle
  have hv_bounds : ∀ y < N, 0 ≤ v y ∧ v y ≤ 1 := fun y _ => by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpT_pos.le, ?_⟩
    rw [div_le_one hpT_pos]
    have hle : (V y).card ≤ pT := by
      simpa [Finset.card_univ, ZMod.card] using Finset.card_le_univ (V y)
    exact_mod_cast hle
  -- Step 1: Apply prefix_density_global_minimizer_shift to u and v with δ = Δ / 32
  obtain ⟨aStar, haStar_le, haStar_ub, haStar_pref⟩ :=
    prefix_density_global_minimizer_shift hN (fun x hx => (hu_bounds x hx).1) hδ_pos hEu0 hpref_u
  obtain ⟨bStar, hbStar_le, hbStar_ub, hbStar_pref⟩ :=
    prefix_density_global_minimizer_shift hN (fun y hy => (hv_bounds y hy).1) hδ_pos hEv0 hpref_v
  have haStar_Δ : (aStar : ℝ) ≤ (Δ / 32) * (N : ℝ) := by
    have hdiv : Eu / (Δ / 32) ≤ Δ / 32 := by
      rw [div_le_iff₀ hδ_pos]
      nlinarith only [hEu]
    nlinarith only [haStar_ub, hdiv, hN_pos]
  have hbStar_Δ : (bStar : ℝ) ≤ (Δ / 32) * (N : ℝ) := by
    have hdiv : Ev / (Δ / 32) ≤ Δ / 32 := by
      rw [div_le_iff₀ hδ_pos]
      nlinarith only [hEv]
    nlinarith only [hbStar_ub, hdiv, hN_pos]
  have h1_le_ΔN : (1 : ℝ) ≤ (Δ / 32) * (N : ℝ) := by
    have h1 : 32 ≤ (N : ℝ) * Δ := (div_le_iff₀ hΔ).mp hN_large
    linarith only [h1]
  have hshift_le : (aStar : ℝ) + (bStar : ℝ) + 1 ≤ (3 / 32) * Δ * (N : ℝ) := by
    linarith only [haStar_Δ, hbStar_Δ, h1_le_ΔN]
  have hshift_lt_N : aStar + bStar + 1 < N := by
    have hlt : ((aStar + bStar + 1 : ℕ) : ℝ) < (N : ℝ) := by
      push_cast
      nlinarith only [hshift_le, hΔ, hΔ1, hN_pos]
    exact_mod_cast hlt
  set N' : ℕ := N - (aStar + bStar + 1)
  have hN'_pos : 0 < N' := by omega
  have hN'_real : (1 - (3 / 32) * Δ) * (N : ℝ) ≤ (N' : ℝ) := by
    have hcast : (N' : ℝ) + ((aStar : ℝ) + (bStar : ℝ) + 1) = (N : ℝ) := by
      have hnat : N' + (aStar + bStar + 1) = N := by omega
      exact_mod_cast hnat
    linarith only [hcast, hshift_le]
  -- Step 2: Set up shifted densities u', v', w' on Finset.range N'
  set εLoss : ℝ := ηCell + εBd + εCov
  have hεLoss_nonneg : 0 ≤ εLoss := by linarith only [hη0, hεBd0, hεCov0]
  have h1_sub_loss_pos : 0 < 1 - εLoss := by linarith only [hloss, hΔ1]
  set torusErr : ℝ := if pT = 1 then (0 : ℝ) else 1 / (pT : ℝ)
  have htorusErr_nonneg : 0 ≤ torusErr := by
    dsimp only [torusErr]
    split_ifs
    · exact le_rfl
    · exact div_nonneg zero_le_one hpT_pos.le
  let blockS (z : ℕ) : Finset ℕ :=
    S ∩ (Finset.univ : Finset (ZMod pT)).biUnion (fun q => cell z q)
  let u' : ℕ → ℝ := fun x => u (aStar + x)
  let v' : ℕ → ℝ := fun y => v (bStar + y)
  let denom : ℝ := (1 - εLoss) * ((m : ℝ) / (N : ℝ))
  have hdenom_pos : 0 < denom := mul_pos h1_sub_loss_pos (div_pos hm_pos hN_pos)
  let w' : ℕ → ℝ := fun z =>
    ((blockS (aStar + bStar + z + 1)).card : ℝ) / denom + torusErr
  -- Verify domination min 1 (u' x + v' y) ≤ w' z via prime_or_one_circle_sumset_bound
  have hw'_dom : ∀ x < N', ∀ y < N', ∀ z < N', 0 < u' x → 0 < v' y →
      (x + y = z ∨ x + y + 1 = z) → min 1 (u' x + v' y) ≤ w' z := by
    intro x hx y hy z hz hux hvy hxyz
    set x₀ := aStar + x
    set y₀ := bStar + y
    set Z := aStar + bStar + z
    have hx₀N : x₀ < N := by omega
    have hy₀N : y₀ < N := by omega
    have hZN : Z < N := by omega
    have hZ1N : Z + 1 < N := by omega
    have hxyZ : x₀ + y₀ = Z ∨ x₀ + y₀ + 1 = Z := by omega
    have hUx_ne : (U x₀).Nonempty := by
      have hpos : (0 : ℝ) < ((U x₀).card : ℝ) := by
        dsimp only [u', u] at hux
        exact (div_pos_iff_of_pos_right hpT_pos).mp hux
      exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    have hVy_ne : (V y₀).Nonempty := by
      have hpos : (0 : ℝ) < ((V y₀).card : ℝ) := by
        dsimp only [v', v] at hvy
        exact (div_pos_iff_of_pos_right hpT_pos).mp hvy
      exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    -- Per-cell lower bound for every q ∈ U x₀ + V y₀ with exact i-dependent (i + E_omit)
    have hcell_S_lb : ∀ q ∈ U x₀ + V y₀,
        (1 - εLoss) * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))) ≤
          ((S ∩ cell (Z + 1) (q + 1)).card : ℝ) := by
      intro q hq
      rcases Finset.mem_add.mp hq with ⟨r, hrU, s, hsV, rfl⟩
      have hr_ne : (Igood ∩ cell x₀ r).Nonempty := (Finset.mem_filter.mp hrU).2
      obtain ⟨i, hi_mem⟩ := hr_ne
      have hi_good : i ∈ Igood := (Finset.mem_inter.mp hi_mem).1
      have hi_cell : i ∈ cell x₀ r := (Finset.mem_inter.mp hi_mem).2
      have hi_bad_le : ((J.filter (fun j => i + j < m ∧ i + j ∉ S)).card : ℝ) ≤ τBad :=
        (Finset.mem_filter.mp hi_good).2
      have hi_cov := hcover x₀ hx₀N y₀ hy₀N Z hZN hZ1N hxyZ r s hsV i hi_cell
      -- Every t ∈ cell (Z + 1) (r + s + 1) is in S, i + E_omit, or i + J_bad(i)
      set Jbad_i : Finset ℕ := J.filter (fun j => i + j < m ∧ i + j ∉ S)
      have hsub_union : cell (Z + 1) (r + s + 1) ⊆
          (S ∩ cell (Z + 1) (r + s + 1)) ∪
            (E_omit.image (fun j => i + j)) ∪
            (Jbad_i.image (fun j => i + j)) := by
        intro t ht
        by_cases htS : t ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨htS, ht⟩))
        · obtain ⟨j, hjJE, hijt⟩ := hi_cov t ht
          rcases Finset.mem_union.mp hjJE with hjJ | hjE
          · have htm : t < m := Finset.mem_range.mp (hcell_sub (Z + 1) hZ1N (r + s + 1) ht)
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, ?_, hijt⟩)
            exact Finset.mem_filter.mpr ⟨hjJ, by omega, by rwa [hijt]⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨j, hjE, hijt⟩))
      have hcard_nat : (cell (Z + 1) (r + s + 1)).card ≤
          (S ∩ cell (Z + 1) (r + s + 1)).card + E_omit.card + Jbad_i.card := by
        have h1 := Finset.card_le_card hsub_union
        have h2 := Finset.card_union_le
          ((S ∩ cell (Z + 1) (r + s + 1)) ∪ E_omit.image (fun j => i + j))
          (Jbad_i.image (fun j => i + j))
        have h3 := Finset.card_union_le
          (S ∩ cell (Z + 1) (r + s + 1)) (E_omit.image (fun j => i + j))
        have h4 := Finset.card_image_le (f := fun j => i + j) (s := E_omit)
        have h5 := Finset.card_image_le (f := fun j => i + j) (s := Jbad_i)
        omega
      have hcard_real : ((cell (Z + 1) (r + s + 1)).card : ℝ) ≤
          ((S ∩ cell (Z + 1) (r + s + 1)).card : ℝ) + (E_omit.card : ℝ) + (Jbad_i.card : ℝ) := by
        exact_mod_cast hcard_nat
      have hclb := hcell_lb (Z + 1) hZ1N (r + s + 1)
      have hJbad_ub : (Jbad_i.card : ℝ) ≤ εCov * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))) :=
        le_trans hi_bad_le hτBad
      have hEq : (1 - εLoss) * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))) =
          (1 - ηCell) * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))) -
            εBd * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))) -
            εCov * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))) := by
        dsimp only [εLoss]; ring
      linarith only [hcard_real, hclb, hE_omit, hJbad_ub, hEq]
    -- Sum over disjoint cells q ∈ U x₀ + V y₀
    let UV : Finset (ZMod pT) := U x₀ + V y₀
    have hdisj_q : Set.PairwiseDisjoint (UV : Set (ZMod pT))
        (fun q => S ∩ cell (Z + 1) (q + 1)) := by
      intro q₁ _ q₂ _ hne
      change Disjoint _ _
      refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right ?_
      refine hcell_disj (Z + 1) hZ1N (q₁ + 1) (Z + 1) hZ1N (q₂ + 1) ?_
      intro hpair
      apply hne
      have h1 : q₁ + 1 = q₂ + 1 := congrArg Prod.snd hpair
      exact add_right_cancel h1
    have hsub_block : (UV.biUnion (fun q => S ∩ cell (Z + 1) (q + 1))) ⊆
        blockS (Z + 1) := by
      intro t ht
      rcases Finset.mem_biUnion.mp ht with ⟨q, _, htq⟩
      rcases Finset.mem_inter.mp htq with ⟨htS, htc⟩
      exact Finset.mem_inter.mpr ⟨htS, Finset.mem_biUnion.mpr ⟨q + 1, Finset.mem_univ _, htc⟩⟩
    have hblock_lb : ((U x₀ + V y₀).card : ℝ) * ((1 - εLoss) * ((m : ℝ) / ((N : ℝ) * (pT : ℝ)))) ≤
        ((blockS (Z + 1)).card : ℝ) := by
      have h1 : (UV.biUnion (fun q => S ∩ cell (Z + 1) (q + 1))).card ≤
          (blockS (Z + 1)).card := Finset.card_le_card hsub_block
      rw [Finset.card_biUnion hdisj_q] at h1
      have h1r : (∑ q ∈ U x₀ + V y₀, ((S ∩ cell (Z + 1) (q + 1)).card : ℝ)) ≤
          ((blockS (Z + 1)).card : ℝ) := by exact_mod_cast h1
      have h2 : ∑ q ∈ U x₀ + V y₀, (1 - εLoss) * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))) ≤
          ∑ q ∈ U x₀ + V y₀, ((S ∩ cell (Z + 1) (q + 1)).card : ℝ) :=
        Finset.sum_le_sum hcell_S_lb
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      linarith only [h1r, h2]
    have hdiv_block : ((U x₀ + V y₀).card : ℝ) / (pT : ℝ) ≤
        ((blockS (Z + 1)).card : ℝ) / denom := by
      rw [div_le_div_iff₀ hpT_pos hdenom_pos]
      have hEq : ((U x₀ + V y₀).card : ℝ) * denom =
          (pT : ℝ) * (((U x₀ + V y₀).card : ℝ) * ((1 - εLoss) * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))))) := by
        dsimp only [denom]
        field_simp
      nlinarith only [hblock_lb, hEq, hpT_pos]
    -- Apply Cauchy–Davenport (prime_or_one_circle_sumset_bound)
    have hcd := prime_or_one_circle_sumset_bound hpT (U x₀) (V y₀) hUx_ne hVy_ne
    have hcd_real : min 1 (u' x + v' y) - torusErr ≤ ((U x₀ + V y₀).card : ℝ) / (pT : ℝ) := by
      dsimp only [torusErr, u', v', u, v]
      split_ifs with hp1
      · have h1 : (1 : ℕ) ≤ (U x₀ + V y₀).card := Finset.one_le_card.mpr (hUx_ne.add hVy_ne)
        have h1r : (1 : ℝ) ≤ ((U x₀ + V y₀).card : ℝ) := by exact_mod_cast h1
        have hp1r : (pT : ℝ) = 1 := by exact_mod_cast hp1
        simp only [hp1r, div_one, sub_zero]
        exact le_trans (min_le_left 1 _) h1r
      · have h1r : ((min pT ((U x₀).card + (V y₀).card - 1) : ℕ) : ℝ) ≤
            ((U x₀ + V y₀).card : ℝ) := Nat.cast_le.mpr hcd
        have hUV_pos : 1 ≤ (U x₀).card + (V y₀).card := by
          have h1 := Finset.one_le_card.mpr hUx_ne
          omega
        have hcast_sub : (((U x₀).card + (V y₀).card - 1 : ℕ) : ℝ) =
            ((U x₀).card : ℝ) + ((V y₀).card : ℝ) - 1 := by
          rw [Nat.cast_sub hUV_pos, Nat.cast_add, Nat.cast_one]
        rw [Nat.cast_min, hcast_sub] at h1r
        rw [le_div_iff₀ hpT_pos]
        refine le_trans ?_ h1r
        refine le_min ?_ ?_
        · have h1 := min_le_left 1 (((U x₀).card : ℝ) / (pT : ℝ) + ((V y₀).card : ℝ) / (pT : ℝ))
          have hEq : (1 - 1 / (pT : ℝ)) * (pT : ℝ) = (pT : ℝ) - 1 := by field_simp [hpT_pos.ne']
          nlinarith only [h1, hEq, hpT_pos]
        · have h1 := min_le_right 1 (((U x₀).card : ℝ) / (pT : ℝ) + ((V y₀).card : ℝ) / (pT : ℝ))
          have hEq : (((U x₀).card : ℝ) / (pT : ℝ) + ((V y₀).card : ℝ) / (pT : ℝ) - 1 / (pT : ℝ)) *
              (pT : ℝ) = ((U x₀).card : ℝ) + ((V y₀).card : ℝ) - 1 := by
            field_simp [hpT_pos.ne']
          nlinarith only [h1, hEq, hpT_pos]
    dsimp only [w']
    linarith only [hcd_real, hdiv_block]
  -- Step 3: Apply functional_continuous_dyson_mann on Finset.range N'
  have hDM := functional_continuous_dyson_mann hN'_pos
    (by linarith only [hβ'] : 0 < β' - Δ / 32)
    (by linarith only [hγ] : 0 < γ - Δ / 32)
    (fun x hx => hu_bounds (aStar + x) (by omega))
    (fun y hy => hv_bounds (bStar + y) (by omega))
    (fun z _ => add_nonneg (div_nonneg (Nat.cast_nonneg _) hdenom_pos.le) htorusErr_nonneg)
    (fun k hk1 hkN' => haStar_pref k hk1 (by omega))
    (fun k hk1 hkN' => hbStar_pref k hk1 (by omega))
    hw'_dom
  -- Step 4: Bound ∑_{z < N'} |blockS (aStar + bStar + z + 1)| ≤ S.card by disjointness
  have hdisj_z : Set.PairwiseDisjoint (Finset.range N' : Set ℕ)
      (fun z => blockS (aStar + bStar + z + 1)) := by
    intro z₁ hz₁ z₂ hz₂ hne
    simp only [Finset.mem_coe, Finset.mem_range] at hz₁ hz₂
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp ht₁).2 with ⟨q₁, _, htc₁⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp ht₂).2 with ⟨q₂, _, htc₂⟩
    have hd := hcell_disj (aStar + bStar + z₁ + 1) (by omega) q₁
      (aStar + bStar + z₂ + 1) (by omega) q₂ (by
        intro hpair
        have h1 : aStar + bStar + z₁ + 1 = aStar + bStar + z₂ + 1 := congrArg Prod.fst hpair
        omega)
    exact Finset.disjoint_left.mp hd htc₁ htc₂
  have hsum_block_le_S :
      ∑ z ∈ Finset.range N', ((blockS (aStar + bStar + z + 1)).card : ℝ) ≤ (S.card : ℝ) := by
    have hsub : (Finset.range N').biUnion (fun z => blockS (aStar + bStar + z + 1)) ⊆ S := by
      intro t ht
      rcases Finset.mem_biUnion.mp ht with ⟨z, _, htz⟩
      exact (Finset.mem_inter.mp htz).1
    have hcard : ((Finset.range N').biUnion (fun z => blockS (aStar + bStar + z + 1))).card ≤
        S.card := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj_z] at hcard
    exact_mod_cast hcard
  have hsum_w' : ∑ z ∈ Finset.range N', w' z ≤ (S.card : ℝ) / denom + (N' : ℝ) * torusErr := by
    have h1 : ∑ z ∈ Finset.range N', w' z =
        (∑ z ∈ Finset.range N', ((blockS (aStar + bStar + z + 1)).card : ℝ)) / denom +
          (N' : ℝ) * torusErr := by
      dsimp only [w']
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [h1]
    have hdiv := div_le_div_of_nonneg_right hsum_block_le_S hdenom_pos.le
    linarith only [hdiv]
  -- Step 5: Combine all error budgets into (7 / 32) * Δ
  set M : ℝ := min 1 (β' + γ)
  have hM_le1 : M ≤ 1 := min_le_left 1 (β' + γ)
  set A₁ : ℝ := min 1 (β' - Δ / 32 + (γ - Δ / 32)) - torusErr
  have hA₁_le1 : A₁ ≤ 1 := by
    have h1 : min 1 (β' - Δ / 32 + (γ - Δ / 32)) ≤ 1 := min_le_left 1 _
    linarith only [h1, htorusErr_nonneg]
  have hA₁_lb : M - (5 / 64) * Δ ≤ A₁ := by
    have hmin_ge : M - Δ / 16 ≤ min 1 (β' - Δ / 32 + (γ - Δ / 32)) := by
      refine le_min ?_ ?_
      · linarith only [hM_le1, hΔ]
      · have h2 : M ≤ β' + γ := min_le_right 1 (β' + γ)
        linarith only [h2]
    dsimp only [A₁]
    linarith only [hmin_ge, hpT_large]
  have hS_div_denom : A₁ * (N' : ℝ) ≤ (S.card : ℝ) / denom := by
    dsimp only [A₁]
    nlinarith only [hDM, hsum_w']
  have hS_ge_prod : (1 - εLoss) * (A₁ * ((N' : ℝ) / (N : ℝ))) * (m : ℝ) ≤ (S.card : ℝ) := by
    have hmul := (le_div_iff₀ hdenom_pos).mp hS_div_denom
    have hEq : A₁ * (N' : ℝ) * denom =
        (1 - εLoss) * (A₁ * ((N' : ℝ) / (N : ℝ))) * (m : ℝ) := by
      dsimp only [denom]
      field_simp
    linarith only [hmul, hEq]
  have hN'_le_N : (N' : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN_pos]
    exact_mod_cast (by omega : N' ≤ N)
  have hN'_ge : 1 - (3 / 32) * Δ ≤ (N' : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos]
    exact hN'_real
  have hN'_nonneg : 0 ≤ (N' : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg N') hN_pos.le
  set A₂ : ℝ := A₁ * ((N' : ℝ) / (N : ℝ))
  have hA₂_le1 : A₂ ≤ 1 := by
    have h1 : A₁ * ((N' : ℝ) / (N : ℝ)) ≤ 1 * ((N' : ℝ) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hA₁_le1 hN'_nonneg
    linarith only [h1, hN'_le_N]
  have hA₂_lb : M - (11 / 64) * Δ ≤ A₂ := by
    have hdiff : 0 ≤ (1 - A₁) * (1 - (N' : ℝ) / (N : ℝ)) :=
      mul_nonneg (by linarith only [hA₁_le1]) (by linarith only [hN'_le_N])
    dsimp only [A₂]
    nlinarith only [hdiff, hA₁_lb, hN'_ge]
  have hA₃_lb : M - (7 / 32) * Δ ≤ (1 - εLoss) * A₂ := by
    have hdiff : 0 ≤ (1 - A₂) * εLoss :=
      mul_nonneg (by linarith only [hA₂_le1]) hεLoss_nonneg
    nlinarith only [hdiff, hA₂_lb, hloss, hΔ]
  have hfinal : (M - (7 / 32) * Δ) * (m : ℝ) ≤ (1 - εLoss) * A₂ * (m : ℝ) :=
    mul_le_mul_of_nonneg_right hA₃_lb hm_pos.le
  linarith only [hfinal, hS_ge_prod]

/-- **End-to-End Wrapper Wiring `LowerTriangularDigitEntropy` to `(U1)` Contradiction**:
Starts from raw Frostman prefix digit entropy of `Y` (with explicit error `εF ≥ 0`), extracts the
high-entropy coordinate set `I = {i < m | digitEntropy Y μ i ≥ (Δ / 4) * log |F|}`, proves its
prefix bound on cells, invokes `lower_triangular_digit_entropy_basis_rotation` (via
`bad_pair_sum_le_of_basis_rotation`), executes genuine Markov pruning inside
`subcritical_abc_macro_toric_engine` with exact `i`-dependent omitted set `i + E_omit`, and derives
`False` whenever `log |H| ≤ (α + Δ / 8) * m * log |F|` and `(3 / 4) * Δ ≤ min 1 ((β - Δ / 4) + γ) - α`
(matching `Δ := β + γ - α` verbatim with zero rescaling).
Zero dead hypotheses and zero pre-filtered `I_good` assumptions. -/
theorem subcritical_abc_macro_toric_engine_of_basis_rotation
    {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f m N pT L' : ℕ} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (hF : 1 < Fintype.card F) (hm : 0 < m) (hN : 0 < N) [NeZero pT] (hpT : pT = 1 ∨ pT.Prime)
    (H : AddSubgroup (TruncPoly F m))
    {Y : Ω → TruncPoly F m} (hY : Measurable Y)
    {J E_omit : Finset ℕ} (hJ : J ⊆ Finset.range m)
    (cell : ℕ → ZMod pT → Finset ℕ)
    (hcell_sub : ∀ x < N, ∀ r : ZMod pT, cell x r ⊆ Finset.range m)
    (hcell_disj : ∀ x₁ < N, ∀ r₁ : ZMod pT, ∀ x₂ < N, ∀ r₂ : ZMod pT,
      (x₁, r₁) ≠ (x₂, r₂) → Disjoint (cell x₁ r₁) (cell x₂ r₂))
    {α β γ Δ ηCell εBd εCov τBad εF Ev εRot : ℝ}
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hgap : (3 / 4) * Δ ≤ min 1 ((β - Δ / 4) + γ) - α)
    (hβ' : Δ / 32 < β - Δ / 4) (hβ_le1 : β ≤ 1) (hγ : Δ / 32 < γ)
    (hη0 : 0 ≤ ηCell) (hεBd0 : 0 ≤ εBd) (hεCov0 : 0 ≤ εCov)
    (hεF0 : 0 ≤ εF) (hεRot : 0 ≤ εRot)
    (hloss : ηCell + εBd + εCov ≤ Δ / 32)
    (hN_large : 32 / Δ ≤ (N : ℝ))
    (hpT_large : (if pT = 1 then (0 : ℝ) else 1 / (pT : ℝ)) ≤ Δ / 64)
    (hτBad_pos : 0 < τBad)
    (hτBad : τBad ≤ εCov * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))))
    (hEu_budget :
      2 * ηCell + εF + (εRot / (Δ / 4)) * (m : ℝ) / τBad ≤ Δ ^ 2 / 1024)
    (hEv0 : 0 ≤ Ev) (hEv : Ev ≤ Δ ^ 2 / 1024)
    (hL'_mul : N * L' ≤ m)
    (hL'_lb : (1 - ηCell) * ((m : ℝ) / (N : ℝ)) ≤ (L' : ℝ))
    (hcell_cover_prefix : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      Finset.range (k * L') ⊆ (Finset.range k).biUnion (fun x =>
        (Finset.univ : Finset (ZMod pT)).biUnion (fun r => cell x r)))
    (hcell_lb : ∀ x < N, ∀ r : ZMod pT,
      (1 - ηCell) * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))) ≤ ((cell x r).card : ℝ))
    (hcell_ub : ∀ x < N, ∀ r : ZMod pT,
      ((cell x r).card : ℝ) ≤ (1 + ηCell) * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))))
    (hE_omit : (E_omit.card : ℝ) ≤ εBd * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))))
    (hH_ub : Real.log (Nat.card H : ℝ) ≤ (α + Δ / 8) * (m : ℝ) * Real.log (Fintype.card F : ℝ))
    (hY_pref : ∀ k : ℕ, k ≤ m →
      (β * (k : ℝ) - εF * (m : ℝ)) * Real.log (Fintype.card F : ℝ) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 < k),
          LowerTriangularDigitEntropy.digitEntropy Y μ i)
    (hJ_rot : ∀ j ∈ J, ∀ hj : j < m,
      ∃ u : Fin f → (TruncPoly F m)ˣ,
        Submodule.span (ZMod p)
          (Set.range (fun k : Fin f => (u k).val.coeff ⟨0, by omega⟩)) = ⊤ ∧
        ∑ k : Fin f,
          H[(QuotientAddGroup.mk' H) ∘ (fun y => tPow j * (u k).val * y) ∘ Y ; μ] ≤
            εRot * (m : ℝ) * Real.log (Fintype.card F : ℝ))
    (V : ℕ → Finset (ZMod pT))
    (hpref_v : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      γ * (k : ℝ) - Ev * (N : ℝ) ≤
        ∑ y ∈ Finset.range k, (((V y).card : ℝ) / (pT : ℝ)))
    (hcover : ∀ x < N, ∀ y < N, ∀ Z < N, Z + 1 < N →
      (x + y = Z ∨ x + y + 1 = Z) →
      ∀ r : ZMod pT, ∀ s ∈ V y, ∀ i ∈ cell x r,
        ∀ t ∈ cell (Z + 1) (r + s + 1), ∃ j ∈ J ∪ E_omit, i + j = t) :
    False := by
  classical
  have hlogF_pos : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos (by exact_mod_cast hF)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let S : Finset ℕ := (LowerTriangularDigitEntropy.fullSliceSet H).image Fin.val
  -- Extract high-entropy coordinate set I at threshold θ₀ = Δ / 4
  let I : Finset ℕ := (Finset.range m).filter (fun i =>
    ∃ hi : i < m, (Δ / 4) * Real.log (Fintype.card F : ℝ) ≤
      LowerTriangularDigitEntropy.digitEntropy Y μ ⟨i, hi⟩)
  have hI_sub : I ⊆ Finset.range m := Finset.filter_subset _ _
  have hI_dig : ∀ i ∈ I, ∀ hi : i < m,
      (Δ / 4) * Real.log (Fintype.card F : ℝ) ≤
        LowerTriangularDigitEntropy.digitEntropy Y μ ⟨i, hi⟩ := by
    intro i hiI hi
    rcases (Finset.mem_filter.mp hiI).2 with ⟨_, hge⟩
    exact hge
  -- Prove prefix lower bound on raw I inside the cells of blocks 0..k-1
  have hI_prefix : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      (β - Δ / 4) * (k : ℝ) * ((m : ℝ) / (N : ℝ)) - (ηCell + εF) * (m : ℝ) ≤
        ((I ∩ (Finset.range k).biUnion (fun x =>
          (Finset.univ : Finset (ZMod pT)).biUnion (fun r => cell x r))).card : ℝ) := by
    intro k hk1 hkN
    set K : ℕ := k * L'
    have hKm : K ≤ m := le_trans (Nat.mul_le_mul_right L' hkN) hL'_mul
    set Ak : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun i => i.1 < K)
    have hAk_card : Ak.card = K := by
      have hbij : Ak.card = (Finset.range K).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro j hj
          have hjK : j < K := Finset.mem_range.mp hj
          exact ⟨⟨j, lt_of_lt_of_le hjK hKm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjK⟩, rfl⟩
      rw [hbij, Finset.card_range]
    set AkHi : Finset (Fin m) := Ak.filter (fun i => i.1 ∈ I)
    have hAkHi_card : AkHi.card = (I ∩ Finset.range K).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_filter.mp hi
        exact Finset.mem_inter.mpr ⟨h1.2, Finset.mem_range.mpr (Finset.mem_filter.mp h1.1).2⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro j hj
        rcases Finset.mem_inter.mp hj with ⟨hjI, hjK⟩
        have hjK' : j < K := Finset.mem_range.mp hjK
        exact ⟨⟨j, lt_of_lt_of_le hjK' hKm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjK'⟩, hjI⟩, rfl⟩
    have hsum_ub :
        ∑ i ∈ Ak, LowerTriangularDigitEntropy.digitEntropy Y μ i ≤
          (AkHi.card : ℝ) * Real.log (Fintype.card F : ℝ) +
            (K : ℝ) * ((Δ / 4) * Real.log (Fintype.card F : ℝ)) := by
      have hterm : ∀ i ∈ Ak,
          LowerTriangularDigitEntropy.digitEntropy Y μ i ≤
            (if i.1 ∈ I then Real.log (Fintype.card F : ℝ) else 0) +
              (Δ / 4) * Real.log (Fintype.card F : ℝ) := by
        intro i _
        by_cases hiI : i.1 ∈ I
        · simp only [hiI, ↓reduceIte]
          have h1 : LowerTriangularDigitEntropy.digitEntropy Y μ i ≤
              Real.log (Fintype.card F : ℝ) := by
            rw [LowerTriangularDigitEntropy.digitEntropy_eq_condEntropy (μ := μ) hY i]
            exact condEntropy_le_log_card _ _ μ
          have h2 : 0 ≤ (Δ / 4) * Real.log (Fintype.card F : ℝ) := by positivity
          linarith only [h1, h2]
        · simp only [hiI, ↓reduceIte, zero_add]
          by_contra hgt
          have hge : (Δ / 4) * Real.log (Fintype.card F : ℝ) ≤
              LowerTriangularDigitEntropy.digitEntropy Y μ i := (not_le.mp hgt).le
          exact hiI (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, i.2, hge⟩)
      calc
        ∑ i ∈ Ak, LowerTriangularDigitEntropy.digitEntropy Y μ i
          ≤ ∑ i ∈ Ak, ((if i.1 ∈ I then Real.log (Fintype.card F : ℝ) else 0) +
              (Δ / 4) * Real.log (Fintype.card F : ℝ)) := Finset.sum_le_sum hterm
        _ = (∑ i ∈ AkHi, Real.log (Fintype.card F : ℝ)) +
              ∑ _i ∈ Ak, (Δ / 4) * Real.log (Fintype.card F : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        _ = (AkHi.card : ℝ) * Real.log (Fintype.card F : ℝ) +
              (K : ℝ) * ((Δ / 4) * Real.log (Fintype.card F : ℝ)) := by
              rw [Finset.sum_const, Finset.sum_const, hAk_card, nsmul_eq_mul, nsmul_eq_mul]
    have hpref_K := hY_pref K hKm
    rw [hAkHi_card] at hsum_ub
    have hI_rangeK : (β - Δ / 4) * (K : ℝ) - εF * (m : ℝ) ≤ ((I ∩ Finset.range K).card : ℝ) := by
      have hmul : ((β - Δ / 4) * (K : ℝ) - εF * (m : ℝ)) * Real.log (Fintype.card F : ℝ) ≤
          ((I ∩ Finset.range K).card : ℝ) * Real.log (Fintype.card F : ℝ) := by
        linarith only [hpref_K, hsum_ub]
      exact le_of_mul_le_mul_right hmul hlogF_pos
    have hsub_card : ((I ∩ Finset.range K).card : ℝ) ≤
        ((I ∩ (Finset.range k).biUnion (fun x =>
          (Finset.univ : Finset (ZMod pT)).biUnion (fun r => cell x r))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (Finset.inter_subset_inter_left (hcell_cover_prefix k hk1 hkN))
    have hK_ge : (1 - ηCell) * ((k : ℝ) * ((m : ℝ) / (N : ℝ))) ≤ (K : ℝ) := by
      have hcast : (K : ℝ) = (k : ℝ) * (L' : ℝ) := by dsimp only [K]; push_cast; rfl
      rw [hcast]
      have h1 := mul_le_mul_of_nonneg_left hL'_lb (Nat.cast_nonneg k)
      linarith only [h1]
    have hβ'_pos : 0 ≤ β - Δ / 4 := by linarith only [hβ', hΔ]
    have hβ'_le1 : β - Δ / 4 ≤ 1 := by linarith only [hβ_le1, hΔ]
    have hkN_r : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
    have hkmN_le : (k : ℝ) * ((m : ℝ) / (N : ℝ)) ≤ (m : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hkN_r (div_nonneg hm_pos.le hN_pos.le)
      have hEq : (N : ℝ) * ((m : ℝ) / (N : ℝ)) = (m : ℝ) := by field_simp [hN_pos.ne']
      linarith only [h1, hEq]
    have hprod_lb : (β - Δ / 4) * (k : ℝ) * ((m : ℝ) / (N : ℝ)) - ηCell * (m : ℝ) ≤
        (β - Δ / 4) * (K : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hK_ge hβ'_pos
      have h2 : (β - Δ / 4) * (ηCell * ((k : ℝ) * ((m : ℝ) / (N : ℝ)))) ≤ ηCell * (m : ℝ) := by
        have ha : ηCell * ((k : ℝ) * ((m : ℝ) / (N : ℝ))) ≤ ηCell * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hkmN_le hη0
        have hb : (β - Δ / 4) * (ηCell * ((k : ℝ) * ((m : ℝ) / (N : ℝ)))) ≤
            1 * (ηCell * ((k : ℝ) * ((m : ℝ) / (N : ℝ)))) :=
          mul_le_mul_of_nonneg_right hβ'_le1
            (mul_nonneg hη0 (mul_nonneg (Nat.cast_nonneg k) (div_nonneg hm_pos.le hN_pos.le)))
        linarith only [ha, hb]
      linarith only [h1, h2]
    linarith only [hprod_lb, hI_rangeK, hsub_card]
  have hbad := bad_pair_sum_le_of_basis_rotation hF H hY hI_sub hJ
    (by linarith only [hΔ] : 0 < Δ / 4) hεRot hI_dig hJ_rot
  have hS_lb := subcritical_abc_macro_toric_engine hm hN hpT cell hcell_sub hcell_disj
    hΔ hΔ1 hβ' hγ
    hη0 hεBd0 hεCov0 (add_nonneg hη0 hεF0) (div_nonneg hεRot (by linarith only [hΔ]))
    hloss hN_large hpT_large hτBad_pos hτBad
    (by linarith only [hEu_budget] :
      ηCell + (ηCell + εF) + (εRot / (Δ / 4)) * (m : ℝ) / τBad ≤ Δ ^ 2 / 1024)
    hEv0 hEv hcell_lb hcell_ub hE_omit hbad V hI_prefix hpref_v hcover
  have hS_card : S.card = (LowerTriangularDigitEntropy.fullSliceSet H).card :=
    Finset.card_image_of_injective _ Fin.val_injective
  have hfull_le := LowerTriangularDigitEntropy.card_fullSliceSet_le H
  have hS_ub : (S.card : ℝ) ≤ (α + Δ / 8) * (m : ℝ) := by
    rw [hS_card]
    have hmul : ((LowerTriangularDigitEntropy.fullSliceSet H).card : ℝ) *
        Real.log (Fintype.card F : ℝ) ≤
        ((α + Δ / 8) * (m : ℝ)) * Real.log (Fintype.card F : ℝ) :=
      hfull_le.trans hH_ub
    exact le_of_mul_le_mul_right hmul hlogF_pos
  have hcontra : (min 1 ((β - Δ / 4) + γ) - (7 / 32) * Δ) * (m : ℝ) ≤ (α + Δ / 8) * (m : ℝ) :=
    hS_lb.trans hS_ub
  have hcontra' : min 1 ((β - Δ / 4) + γ) - (7 / 32) * Δ ≤ α + Δ / 8 :=
    le_of_mul_le_mul_right hcontra hm_pos
  linarith only [hcontra', hgap, hΔ]

end MacroToricEngine

/-! ## Section 3: Fourier-Uniform Engine `(U2)` (Decoupled Centered 1D Plancherel on `ZMod (2 * m)`) -/

section FourierUniformEngine

open MeasureTheory ProbabilityTheory CharpSumProduct CharpProjections
open scoped ProbabilityTheory

/-- Standard additive character `x ↦ exp(-2πi x / (2m))` on `ZMod (2 * m)`. -/
noncomputable def addChar2m (m : ℕ) (x : ZMod (2 * m)) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * (x.val : ℂ) / ((2 * m : ℕ) : ℂ)))

/-- Exact 1D discrete Fourier transform on `ZMod (2 * m)`:
`dft2m m f ξ = ∑ x : ZMod (2 * m), f x * exp(-2πi x.val * ξ.val / (2 * m))`. -/
noncomputable def dft2m (m : ℕ) [NeZero (2 * m)] (f : ZMod (2 * m) → ℂ) (ξ : ZMod (2 * m)) : ℂ :=
  ∑ x : ZMod (2 * m), f x *
    Complex.exp (-(2 * Real.pi * Complex.I * (x.val : ℂ) * (ξ.val : ℂ) / ((2 * m : ℕ) : ℂ)))

private lemma cexp_mod_2m {m : ℕ} (hm : 0 < m) (n : ℕ) :
    Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) / ((2 * m : ℕ) : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((n % (2 * m) : ℕ) : ℂ) / ((2 * m : ℕ) : ℂ))) := by
  have h2m_ne : (((2 * m : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set q : ℕ := n / (2 * m)
  set r : ℕ := n % (2 * m)
  have hdiv : (n : ℂ) = (q : ℂ) * ((2 * m : ℕ) : ℂ) + (r : ℂ) := by
    have hnat : n = q * (2 * m) + r := by
      have h := Nat.div_add_mod n (2 * m)
      rw [mul_comm] at h
      exact h.symm
    exact_mod_cast hnat
  have harg :
      -(2 * Real.pi * Complex.I * (n : ℂ) / ((2 * m : ℕ) : ℂ)) =
        -(2 * Real.pi * Complex.I * (r : ℂ) / ((2 * m : ℕ) : ℂ)) +
          ((-(q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdiv, Int.cast_neg, Int.cast_natCast]
    field_simp [h2m_ne]
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma addChar2m_zero {m : ℕ} (hm : 0 < m) : addChar2m m 0 = 1 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  simp [addChar2m]

private lemma addChar2m_mul_eq {m : ℕ} (hm : 0 < m) (x ξ : ZMod (2 * m)) :
    Complex.exp (-(2 * Real.pi * Complex.I * (x.val : ℂ) * (ξ.val : ℂ) / ((2 * m : ℕ) : ℂ))) =
      addChar2m m (x * ξ) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have h1 : (x.val : ℂ) * (ξ.val : ℂ) = ((x.val * ξ.val : ℕ) : ℂ) := by push_cast; rfl
  have harg : -(2 * Real.pi * Complex.I * (x.val : ℂ) * (ξ.val : ℂ) / ((2 * m : ℕ) : ℂ)) =
      -(2 * Real.pi * Complex.I * ((x.val * ξ.val : ℕ) : ℂ) / ((2 * m : ℕ) : ℂ)) := by
    rw [mul_assoc (2 * Real.pi * Complex.I), h1]
  rw [harg, cexp_mod_2m hm (x.val * ξ.val)]
  simp [addChar2m, ZMod.val_mul]

private lemma addChar2m_add {m : ℕ} (hm : 0 < m) (x y : ZMod (2 * m)) :
    addChar2m m (x + y) = addChar2m m x * addChar2m m y := by
  have : NeZero (2 * m) := ⟨by omega⟩
  unfold addChar2m
  rw [ZMod.val_add, ← cexp_mod_2m hm (x.val + y.val), ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma star_addChar2m {m : ℕ} (hm : 0 < m) (x : ZMod (2 * m)) :
    starRingEnd ℂ (addChar2m m x) = addChar2m m (-x) := by
  have h1 : starRingEnd ℂ (addChar2m m x) * addChar2m m x = 1 := by
    unfold addChar2m
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hconj :
        starRingEnd ℂ (-(2 * Real.pi * Complex.I * (x.val : ℂ) / ((2 * m : ℕ) : ℂ))) =
          2 * Real.pi * Complex.I * (x.val : ℂ) / ((2 * m : ℕ) : ℂ) := by
      simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring
    rw [hconj, add_neg_cancel, Complex.exp_zero]
  have h2 : addChar2m m (-x) * addChar2m m x = 1 := by
    rw [← addChar2m_add hm, neg_add_cancel, addChar2m_zero hm]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2.symm)

private lemma addChar2m_pow_val {m : ℕ} (hm : 0 < m) (y ξ : ZMod (2 * m)) :
    addChar2m m (y * ξ) = (addChar2m m y) ^ ξ.val := by
  rw [← addChar2m_mul_eq hm y ξ]
  unfold addChar2m
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma sum_addChar2m_mul {m : ℕ} (hm : 0 < m) [NeZero (2 * m)] (y : ZMod (2 * m)) :
    ∑ ξ : ZMod (2 * m), addChar2m m (y * ξ) = if y = 0 then ((2 * m : ℕ) : ℂ) else 0 := by
  simp_rw [addChar2m_pow_val hm y]
  have hreindex : ∑ ξ : ZMod (2 * m), (addChar2m m y) ^ ξ.val =
      ∑ k ∈ Finset.range (2 * m), (addChar2m m y) ^ k := by
    refine Finset.sum_bij (fun (ξ : ZMod (2 * m)) _ => ξ.val) ?_ ?_ ?_ ?_
    · intro ξ _; exact Finset.mem_range.mpr (ZMod.val_lt ξ)
    · intro ξ₁ _ ξ₂ _ h; exact ZMod.val_injective (2 * m) h
    · intro k hk
      have hklt : k < 2 * m := Finset.mem_range.mp hk
      exact ⟨(k : ZMod (2 * m)), Finset.mem_univ _, ZMod.val_natCast_of_lt hklt⟩
    · intro _ _; rfl
  rw [hreindex]
  by_cases hy0 : y = 0
  · subst hy0
    simp [addChar2m_zero hm]
  · simp only [hy0, ↓reduceIte]
    have hyval_pos : 0 < y.val := Nat.pos_of_ne_zero fun h => hy0 ((ZMod.val_eq_zero y).mp h)
    have hyval_lt : y.val < 2 * m := ZMod.val_lt y
    have hne1 : addChar2m m y ≠ 1 := by
      intro h1
      rw [addChar2m, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2m_ne : (((2 * m : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul : -((y.val : ℂ)) = (n : ℂ) * ((2 * m : ℕ) : ℂ) := by
        have h1' : (-(y.val : ℂ) / ((2 * m : ℕ) : ℂ)) * (2 * Real.pi * Complex.I) =
            (n : ℂ) * (2 * Real.pi * Complex.I) := by
          have : -(2 * Real.pi * Complex.I * (y.val : ℂ) / ((2 * m : ℕ) : ℂ)) =
              (-(y.val : ℂ) / ((2 * m : ℕ) : ℂ)) * (2 * Real.pi * Complex.I) := by ring
          rw [← this]
          exact hn
        have hdiv := mul_right_cancel₀ h2pi_ne h1'
        exact (div_eq_iff h2m_ne).mp hdiv
      have hint : (-(y.val : ℤ)) = n * (2 * m : ℤ) := by
        have hre := congrArg Complex.re hmul
        simp only [Complex.neg_re, Complex.natCast_re, Complex.mul_re, Complex.intCast_re,
          Complex.intCast_im, Complex.natCast_im, mul_zero, sub_zero] at hre
        have hre' : ((-(y.val : ℤ) : ℤ) : ℝ) = ((n * (2 * m : ℤ) : ℤ) : ℝ) := by
          push_cast at hre ⊢
          exact hre
        exact Int.cast_injective hre'
      have hdvd : (2 * m : ℤ) ∣ (y.val : ℤ) := ⟨-n, by linarith only [hint]⟩
      have hdvd_nat : 2 * m ∣ y.val := Int.natCast_dvd_natCast.mp hdvd
      have hle := Nat.le_of_dvd hyval_pos hdvd_nat
      omega
    have hpow : (addChar2m m y) ^ (2 * m) = 1 := by
      unfold addChar2m
      rw [← Complex.exp_nat_mul]
      have h2m_ne : (((2 * m : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have harg : ((2 * m : ℕ) : ℂ) *
          (-(2 * Real.pi * Complex.I * (y.val : ℂ) / ((2 * m : ℕ) : ℂ))) =
          ((-(y.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [h2m_ne, hm_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hne1, hpow, sub_self, zero_div]

/-- **Exact 1D Parseval Identity on `ZMod (2 * m)`**:
`∑ ξ : ZMod (2 * m), ‖dft2m m f ξ‖^2 = (2 * m) * ∑ x : ZMod (2 * m), ‖f x‖^2`. -/
theorem dft2m_parseval {m : ℕ} (hm : 0 < m) [NeZero (2 * m)] (f : ZMod (2 * m) → ℂ) :
    ∑ ξ : ZMod (2 * m), ‖dft2m m f ξ‖ ^ 2 =
      ((2 * m : ℕ) : ℝ) * ∑ x : ZMod (2 * m), ‖f x‖ ^ 2 := by
  have hC : ((∑ ξ : ZMod (2 * m), ‖dft2m m f ξ‖ ^ 2 : ℝ) : ℂ) =
      (((2 * m : ℕ) : ℝ) * ∑ x : ZMod (2 * m), ‖f x‖ ^ 2 : ℝ) := by
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hdft_eq : ∀ ξ : ZMod (2 * m),
        dft2m m f ξ = ∑ x : ZMod (2 * m), f x * addChar2m m (x * ξ) := fun ξ => by
      unfold dft2m
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [addChar2m_mul_eq hm x ξ]
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum, Complex.ofReal_natCast]
    simp_rw [hnorm_sq, hdft_eq, map_sum, map_mul, star_addChar2m hm]
    calc
      ∑ ξ : ZMod (2 * m),
          (∑ x : ZMod (2 * m), f x * addChar2m m (x * ξ)) *
            ∑ y : ZMod (2 * m), starRingEnd ℂ (f y) * addChar2m m (-(y * ξ))
        = ∑ ξ : ZMod (2 * m), ∑ x : ZMod (2 * m), ∑ y : ZMod (2 * m),
            f x * starRingEnd ℂ (f y) * addChar2m m ((x - y) * ξ) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hadd : addChar2m m (x * ξ) * addChar2m m (-(y * ξ)) =
                addChar2m m ((x - y) * ξ) := by
              rw [← addChar2m_add hm]
              congr 1
              ring
            calc
              (f x * addChar2m m (x * ξ)) * (starRingEnd ℂ (f y) * addChar2m m (-(y * ξ)))
                = f x * starRingEnd ℂ (f y) * (addChar2m m (x * ξ) * addChar2m m (-(y * ξ))) := by
                  ring
              _ = f x * starRingEnd ℂ (f y) * addChar2m m ((x - y) * ξ) := by rw [hadd]
      _ = ∑ x : ZMod (2 * m), ∑ y : ZMod (2 * m),
            f x * starRingEnd ℂ (f y) * ∑ ξ : ZMod (2 * m), addChar2m m ((x - y) * ξ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.mul_sum]
      _ = ∑ x : ZMod (2 * m), f x * starRingEnd ℂ (f x) * ((2 * m : ℕ) : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp_rw [sum_addChar2m_mul hm]
            rw [Finset.sum_eq_single x]
            · simp only [sub_self, ↓reduceIte]
            · intro y _ hne
              have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne.symm
              simp only [hsub, ↓reduceIte, mul_zero]
            · intro hnot; exact absurd (Finset.mem_univ x) hnot
      _ = ((2 * m : ℕ) : ℂ) * ∑ x : ZMod (2 * m), f x * starRingEnd ℂ (f x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
  exact Complex.ofReal_injective hC

/-- **Exact 1D Convolution Identity on `ZMod (2 * m)`**:
For real-valued `a, b, c : ZMod (2 * m) → ℝ`:
`∑ x, ∑ y, a x * b y * c (x + y) = (2 * m)⁻¹ * ∑ ξ, dft2m a ξ * dft2m b ξ * conj (dft2m c ξ)`. -/
theorem dft2m_conv_real {m : ℕ} (hm : 0 < m) [NeZero (2 * m)] (a b c : ZMod (2 * m) → ℝ) :
    ((∑ x : ZMod (2 * m), ∑ y : ZMod (2 * m), a x * b y * c (x + y) : ℝ) : ℂ) =
      (((2 * m : ℕ) : ℂ))⁻¹ *
        ∑ ξ : ZMod (2 * m),
          dft2m m (fun x => (a x : ℂ)) ξ *
            dft2m m (fun y => (b y : ℂ)) ξ *
            starRingEnd ℂ (dft2m m (fun z => (c z : ℂ)) ξ) := by
  have h2m_ne : (((2 * m : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdft_eq : ∀ (f : ZMod (2 * m) → ℂ) (ξ : ZMod (2 * m)),
      dft2m m f ξ = ∑ x : ZMod (2 * m), f x * addChar2m m (x * ξ) := fun f ξ => by
    unfold dft2m
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [addChar2m_mul_eq hm x ξ]
  have hsum_eq :
      ∑ ξ : ZMod (2 * m),
          dft2m m (fun x => (a x : ℂ)) ξ *
            dft2m m (fun y => (b y : ℂ)) ξ *
            starRingEnd ℂ (dft2m m (fun z => (c z : ℂ)) ξ) =
        ((2 * m : ℕ) : ℂ) *
          ∑ x : ZMod (2 * m), ∑ y : ZMod (2 * m), (a x : ℂ) * (b y : ℂ) * (c (x + y) : ℂ) := by
    simp_rw [hdft_eq, map_sum, map_mul, Complex.conj_ofReal, star_addChar2m hm]
    calc
      ∑ ξ : ZMod (2 * m),
          (∑ x : ZMod (2 * m), (a x : ℂ) * addChar2m m (x * ξ)) *
            (∑ y : ZMod (2 * m), (b y : ℂ) * addChar2m m (y * ξ)) *
            (∑ z : ZMod (2 * m), (c z : ℂ) * addChar2m m (-(z * ξ)))
        = ∑ ξ : ZMod (2 * m), ∑ x : ZMod (2 * m), ∑ y : ZMod (2 * m), ∑ z : ZMod (2 * m),
            (a x : ℂ) * (b y : ℂ) * (c z : ℂ) * addChar2m m ((x + y - z) * ξ) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            trans ∑ y : ZMod (2 * m),
                ((a x : ℂ) * addChar2m m (x * ξ) * ((b y : ℂ) * addChar2m m (y * ξ))) *
                  ∑ z : ZMod (2 * m), (c z : ℂ) * addChar2m m (-(z * ξ))
            · rw [← Finset.sum_mul, ← Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            have hadd : addChar2m m (x * ξ) * addChar2m m (y * ξ) * addChar2m m (-(z * ξ)) =
                addChar2m m ((x + y - z) * ξ) := by
              rw [← addChar2m_add hm, ← addChar2m_add hm]
              congr 1
              ring
            calc
              (a x : ℂ) * addChar2m m (x * ξ) * ((b y : ℂ) * addChar2m m (y * ξ)) *
                  ((c z : ℂ) * addChar2m m (-(z * ξ)))
                = (a x : ℂ) * (b y : ℂ) * (c z : ℂ) *
                    (addChar2m m (x * ξ) * addChar2m m (y * ξ) * addChar2m m (-(z * ξ))) := by
                  ring
              _ = (a x : ℂ) * (b y : ℂ) * (c z : ℂ) * addChar2m m ((x + y - z) * ξ) := by
                  rw [hadd]
      _ = ∑ x : ZMod (2 * m), ∑ y : ZMod (2 * m), ∑ z : ZMod (2 * m),
            (a x : ℂ) * (b y : ℂ) * (c z : ℂ) *
              ∑ ξ : ZMod (2 * m), addChar2m m ((x + y - z) * ξ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [← Finset.mul_sum]
      _ = ∑ x : ZMod (2 * m), ∑ y : ZMod (2 * m),
            (a x : ℂ) * (b y : ℂ) * (c (x + y) : ℂ) * ((2 * m : ℕ) : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            simp_rw [sum_addChar2m_mul hm]
            rw [Finset.sum_eq_single (x + y)]
            · simp only [sub_self, ↓reduceIte]
            · intro z _ hne
              have hsub : x + y - z ≠ 0 := sub_ne_zero.mpr hne.symm
              simp only [hsub, ↓reduceIte, mul_zero]
            · intro hnot; exact absurd (Finset.mem_univ (x + y)) hnot
      _ = ((2 * m : ℕ) : ℂ) *
            ∑ x : ZMod (2 * m), ∑ y : ZMod (2 * m), (a x : ℂ) * (b y : ℂ) * (c (x + y) : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
  rw [hsum_eq, inv_mul_cancel_left₀ h2m_ne]
  push_cast
  rfl

private lemma dft2m_conv_error_le {m : ℕ} (hm : 0 < m) [NeZero (2 * m)]
    {I S : Finset ℕ} (hI : I ⊆ Finset.range m) (_hS : S ⊆ Finset.range m)
    (fJ : ℕ → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hUnif : ∀ ξ : ZMod (2 * m),
      ‖dft2m m (fun y => if y.val < m then (fJ y.val : ℂ) else 0) ξ‖ ≤ M) :
    |∑ i ∈ I, ∑ j ∈ Finset.range m,
        fJ j * (if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0)| ≤
      M * Real.sqrt (I.card : ℝ) * Real.sqrt ((Finset.range m \ S).card : ℝ) := by
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : ZMod (2 * m) → ℝ := fun x => if x.val ∈ I then 1 else 0
  let b : ZMod (2 * m) → ℝ := fun y => if y.val < m then fJ y.val else 0
  let c : ZMod (2 * m) → ℝ := fun z => if z.val < m ∧ z.val ∉ S then 1 else 0
  -- Identify the ZMod (2 * m) convolution sum with the ℕ sum (zero wraparound!)
  have hsum_eq :
      ∑ x : ZMod (2 * m), ∑ y : ZMod (2 * m), a x * b y * c (x + y) =
        ∑ i ∈ I, ∑ j ∈ Finset.range m,
          fJ j * (if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0) := by
    have hx_filt :
        ∑ x : ZMod (2 * m), ∑ y : ZMod (2 * m), a x * b y * c (x + y) =
          ∑ x ∈ (Finset.univ : Finset (ZMod (2 * m))).filter (fun x => x.val ∈ I),
            ∑ y ∈ (Finset.univ : Finset (ZMod (2 * m))).filter (fun y => y.val < m),
              fJ y.val * (if x.val + y.val < m ∧ x.val + y.val ∉ S then (1 : ℝ) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxI : x.val ∈ I
      · simp only [hxI, ↓reduceIte, a, one_mul]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hym : y.val < m
        · have hxm : x.val < m := Finset.mem_range.mp (hI hxI)
          have hadd_val : (x + y).val = x.val + y.val := by
            rw [ZMod.val_add]
            exact Nat.mod_eq_of_lt (by omega)
          simp [b, c, hym, hadd_val]
        · simp [b, hym]
      · simp [a, hxI]
    rw [hx_filt]
    refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h; exact ZMod.val_injective (2 * m) h
    · intro i hi
      have him : i < 2 * m := lt_trans (Finset.mem_range.mp (hI hi)) (by omega)
      refine ⟨(i : ZMod (2 * m)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        ZMod.val_natCast_of_lt him⟩
      rwa [ZMod.val_natCast_of_lt him]
    · intro x _
      refine Finset.sum_bij (fun y _ => y.val) ?_ ?_ ?_ ?_
      · intro y hy; exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
      · intro y₁ _ y₂ _ h; exact ZMod.val_injective (2 * m) h
      · intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        have hj2m : j < 2 * m := by omega
        refine ⟨(j : ZMod (2 * m)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          ZMod.val_natCast_of_lt hj2m⟩
        rwa [ZMod.val_natCast_of_lt hj2m]
      · intro _ _; rfl
  rw [← hsum_eq]
  have hconv := dft2m_conv_real hm a b c
  have habs_eq :
      |∑ x : ZMod (2 * m), ∑ y : ZMod (2 * m), a x * b y * c (x + y)| =
        ‖((∑ x : ZMod (2 * m), ∑ y : ZMod (2 * m), a x * b y * c (x + y) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs_eq, hconv, norm_mul, norm_inv, Complex.norm_natCast]
  have hb_cast : (fun y : ZMod (2 * m) => (b y : ℂ)) =
      (fun y => if y.val < m then (fJ y.val : ℂ) else 0) := by
    funext y
    dsimp only [b]
    split_ifs <;> simp
  have htri :
      ‖∑ ξ : ZMod (2 * m),
          dft2m m (fun x => (a x : ℂ)) ξ *
            dft2m m (fun y => (b y : ℂ)) ξ *
            starRingEnd ℂ (dft2m m (fun z => (c z : ℂ)) ξ)‖ ≤
        M * ∑ ξ : ZMod (2 * m),
          ‖dft2m m (fun x => (a x : ℂ)) ξ‖ * ‖dft2m m (fun z => (c z : ℂ)) ξ‖ := by
    calc
      ‖∑ ξ : ZMod (2 * m),
          dft2m m (fun x => (a x : ℂ)) ξ *
            dft2m m (fun y => (b y : ℂ)) ξ *
            starRingEnd ℂ (dft2m m (fun z => (c z : ℂ)) ξ)‖
        ≤ ∑ ξ : ZMod (2 * m),
            ‖dft2m m (fun x => (a x : ℂ)) ξ *
              dft2m m (fun y => (b y : ℂ)) ξ *
              starRingEnd ℂ (dft2m m (fun z => (c z : ℂ)) ξ)‖ := norm_sum_le _ _
      _ ≤ ∑ ξ : ZMod (2 * m),
            M * (‖dft2m m (fun x => (a x : ℂ)) ξ‖ * ‖dft2m m (fun z => (c z : ℂ)) ξ‖) := by
            refine Finset.sum_le_sum fun ξ _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_conj]
            have hMξ : ‖dft2m m (fun y => (b y : ℂ)) ξ‖ ≤ M := by
              rw [hb_cast]; exact hUnif ξ
            have hnn : 0 ≤ ‖dft2m m (fun x => (a x : ℂ)) ξ‖ *
                ‖dft2m m (fun z => (c z : ℂ)) ξ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
            calc
              ‖dft2m m (fun x => (a x : ℂ)) ξ‖ * ‖dft2m m (fun y => (b y : ℂ)) ξ‖ *
                  ‖dft2m m (fun z => (c z : ℂ)) ξ‖
                = ‖dft2m m (fun y => (b y : ℂ)) ξ‖ *
                    (‖dft2m m (fun x => (a x : ℂ)) ξ‖ * ‖dft2m m (fun z => (c z : ℂ)) ξ‖) := by
                  ring
              _ ≤ M * (‖dft2m m (fun x => (a x : ℂ)) ξ‖ * ‖dft2m m (fun z => (c z : ℂ)) ξ‖) :=
                  mul_le_mul_of_nonneg_right hMξ hnn
      _ = M * ∑ ξ : ZMod (2 * m),
            ‖dft2m m (fun x => (a x : ℂ)) ξ‖ * ‖dft2m m (fun z => (c z : ℂ)) ξ‖ := by
            rw [Finset.mul_sum]
  -- Cauchy–Schwarz + Parseval on a and c
  have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (2 * m)))
    (fun ξ => ‖dft2m m (fun x => (a x : ℂ)) ξ‖)
    (fun ξ => ‖dft2m m (fun z => (c z : ℂ)) ξ‖)
  have hPa := dft2m_parseval hm (fun x => (a x : ℂ))
  have hPc := dft2m_parseval hm (fun z => (c z : ℂ))
  have ha_l2 : ∑ x : ZMod (2 * m), ‖(a x : ℂ)‖ ^ 2 = (I.card : ℝ) := by
    have hterm : ∀ x : ZMod (2 * m), ‖(a x : ℂ)‖ ^ 2 = if x.val ∈ I then (1 : ℝ) else 0 := fun x => by
      dsimp only [a]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h; exact ZMod.val_injective (2 * m) h
    · intro i hi
      have him : i < 2 * m := lt_trans (Finset.mem_range.mp (hI hi)) (by omega)
      refine ⟨(i : ZMod (2 * m)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        ZMod.val_natCast_of_lt him⟩
      rwa [ZMod.val_natCast_of_lt him]
  have hc_l2 : ∑ z : ZMod (2 * m), ‖(c z : ℂ)‖ ^ 2 = ((Finset.range m \ S).card : ℝ) := by
    have hterm : ∀ z : ZMod (2 * m),
        ‖(c z : ℂ)‖ ^ 2 = if z.val < m ∧ z.val ∉ S then (1 : ℝ) else 0 := fun z => by
      dsimp only [c]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
    · intro z hz
      rcases (Finset.mem_filter.mp hz).2 with ⟨hzm, hzS⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hzm, hzS⟩
    · intro z₁ _ z₂ _ h; exact ZMod.val_injective (2 * m) h
    · intro s hs
      rcases Finset.mem_sdiff.mp hs with ⟨hsm, hsS⟩
      have hsm' : s < m := Finset.mem_range.mp hsm
      have hs2m : s < 2 * m := by omega
      refine ⟨(s : ZMod (2 * m)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        ZMod.val_natCast_of_lt hs2m⟩
      rw [ZMod.val_natCast_of_lt hs2m]
      exact ⟨hsm', hsS⟩
  rw [ha_l2] at hPa
  rw [hc_l2] at hPc
  rw [hPa, hPc] at hcs_sq
  have hcs :
      ∑ ξ : ZMod (2 * m),
          ‖dft2m m (fun x => (a x : ℂ)) ξ‖ * ‖dft2m m (fun z => (c z : ℂ)) ξ‖ ≤
        ((2 * m : ℕ) : ℝ) * Real.sqrt (I.card : ℝ) *
          Real.sqrt ((Finset.range m \ S).card : ℝ) := by
    have hrhs_sq :
        (((2 * m : ℕ) : ℝ) * Real.sqrt (I.card : ℝ) *
          Real.sqrt ((Finset.range m \ S).card : ℝ)) ^ 2 =
        (((2 * m : ℕ) : ℝ) * (I.card : ℝ)) *
          (((2 * m : ℕ) : ℝ) * ((Finset.range m \ S).card : ℝ)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    have hrhs_nn : 0 ≤ ((2 * m : ℕ) : ℝ) * Real.sqrt (I.card : ℝ) *
        Real.sqrt ((Finset.range m \ S).card : ℝ) := by positivity
    rw [← hrhs_sq] at hcs_sq
    exact le_of_sq_le_sq hcs_sq hrhs_nn
  have hcomb :
      (((2 * m : ℕ) : ℝ))⁻¹ *
        ‖∑ ξ : ZMod (2 * m),
            dft2m m (fun x => (a x : ℂ)) ξ *
              dft2m m (fun y => (b y : ℂ)) ξ *
              starRingEnd ℂ (dft2m m (fun z => (c z : ℂ)) ξ)‖ ≤
        (((2 * m : ℕ) : ℝ))⁻¹ *
          (M * (((2 * m : ℕ) : ℝ) * Real.sqrt (I.card : ℝ) *
            Real.sqrt ((Finset.range m \ S).card : ℝ))) :=
    mul_le_mul_of_nonneg_left (htri.trans (mul_le_mul_of_nonneg_left hcs hM0))
      (inv_nonneg.mpr h2m_pos.le)
  have hcancel :
      (((2 * m : ℕ) : ℝ))⁻¹ *
          (M * (((2 * m : ℕ) : ℝ) * Real.sqrt (I.card : ℝ) *
            Real.sqrt ((Finset.range m \ S).card : ℝ))) =
        M * Real.sqrt (I.card : ℝ) * Real.sqrt ((Finset.range m \ S).card : ℝ) := by
    field_simp [h2m_pos.ne']
  linarith only [hcomb, hcancel]

/-- **Fourier-Uniform Subcritical ABC Engine (`subcritical_abc_fourier_uniform_engine`,
Theorem 1.7(c)(U2))**:
Decoupled centered 1D Plancherel on `ZMod (2 * m)` for ALL `α ∈ (0, 1)` and `β, γ > 0`
(including `β + γ ≤ α`). Given:
- `I, J, S ⊆ Finset.range m`, `|J| ≥ γ * m`, `|[0, m) \ S| ≥ (3 / 4) * (1 - α) * m`,
- prefix density `|I ∩ [0, k)| ≥ β * k` for all `k ≤ m`,
- centered Fourier uniformity `‖dft2m fJ ξ‖ ≤ M` for all `ξ : ZMod (2 * m)`,
- bad-pair bound `∑ j ∈ J, |{i ∈ I : i + j < m ∧ i + j ∉ S}| ≤ δ₁ * m^2`,
we obtain:
  `(9 / 64) * γ * β * (1 - α)^2 * m^2 - M * m ≤ δ₁ * m^2`. -/
theorem subcritical_abc_fourier_uniform_engine
    {m : ℕ} (hm : 0 < m) [NeZero (2 * m)]
    {I J S : Finset ℕ}
    (hI : I ⊆ Finset.range m) (hJ : J ⊆ Finset.range m) (hS : S ⊆ Finset.range m)
    {α β γ M δ₁ εI : ℝ}
    (_hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hγ : 0 < γ) (hM0 : 0 ≤ M)
    (hJ_card : γ * (m : ℝ) ≤ (J.card : ℝ))
    (hSc_card : (3 / 4) * (1 - α) * (m : ℝ) ≤ ((Finset.range m \ S).card : ℝ))
    (hI_pref : ∀ k : ℕ, k ≤ m → β * (k : ℝ) - εI * (m : ℝ) ≤ ((I ∩ Finset.range k).card : ℝ))
    (hUnif : ∀ ξ : ZMod (2 * m),
      ‖dft2m m (fun y =>
        if y.val < m then
          (((if y.val ∈ J then (1 : ℝ) else 0) - (J.card : ℝ) / (m : ℝ)) : ℂ)
        else 0) ξ‖ ≤ M)
    (hbad : ∑ j ∈ J, ((I.filter (fun i => i + j < m ∧ i + j ∉ S)).card : ℝ) ≤
      δ₁ * (m : ℝ) ^ 2) :
    (9 / 64) * γ * β * (1 - α) ^ 2 * (m : ℝ) ^ 2 -
      (3 / 8) * γ * (1 - α) * εI * (m : ℝ) ^ 2 - M * (m : ℝ) ≤ δ₁ * (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let fJ : ℕ → ℝ := fun j => (if j ∈ J then (1 : ℝ) else 0) - (J.card : ℝ) / (m : ℝ)
  -- Step 1: Centering decomposition of the bad-pair sum
  have hdecomp :
      ∑ j ∈ J, ((I.filter (fun i => i + j < m ∧ i + j ∉ S)).card : ℝ) =
        ((J.card : ℝ) / (m : ℝ)) *
          (∑ i ∈ I, ∑ j ∈ Finset.range m, if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0) +
        (∑ i ∈ I, ∑ j ∈ Finset.range m,
          fJ j * (if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0)) := by
    rw [← swap_bad_pair_sum I J S m]
    have hlhs :
        ∑ i ∈ I, ((J.filter (fun j => i + j < m ∧ i + j ∉ S)).card : ℝ) =
          ∑ i ∈ I, ∑ j ∈ Finset.range m,
            (if j ∈ J then (1 : ℝ) else 0) * (if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_filter, Nat.cast_sum]
      have hcast_ite :
          ∑ x ∈ J, ((if i + x < m ∧ i + x ∉ S then (1 : ℕ) else 0 : ℕ) : ℝ) =
            ∑ j ∈ J, (if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [hcast_ite]
      have hsub :
          ∑ j ∈ J, (if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0) =
            ∑ j ∈ Finset.range m,
              if j ∈ J then (if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0) else 0 := by
        symm
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun hj => ⟨hJ hj, hj⟩⟩
      rw [hsub]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hlhs]
    have hsplit :
        ∑ i ∈ I, ∑ j ∈ Finset.range m,
            fJ j * (if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0) =
          (∑ i ∈ I, ∑ j ∈ Finset.range m,
            (if j ∈ J then (1 : ℝ) else 0) * (if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0)) -
          ((J.card : ℝ) / (m : ℝ)) *
            (∑ i ∈ I, ∑ j ∈ Finset.range m, if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0) := by
      dsimp only [fJ]
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith only [hsplit]
  -- Step 2: Error bound ≤ M * m via 1D Plancherel
  have herr_raw := dft2m_conv_error_le hm hI hS fJ hM0 (fun ξ => by simpa [fJ] using hUnif ξ)
  have hI_card_le : (I.card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (by simpa [Finset.card_range] using Finset.card_le_card hI : I.card ≤ m)
  have hSc_card_le : ((Finset.range m \ S).card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (by simpa [Finset.card_range] using
      Finset.card_le_card (Finset.sdiff_subset : Finset.range m \ S ⊆ Finset.range m) :
      (Finset.range m \ S).card ≤ m)
  have hsqrt_le : Real.sqrt (I.card : ℝ) * Real.sqrt ((Finset.range m \ S).card : ℝ) ≤ (m : ℝ) := by
    calc
      Real.sqrt (I.card : ℝ) * Real.sqrt ((Finset.range m \ S).card : ℝ)
        ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
          mul_le_mul (Real.sqrt_le_sqrt hI_card_le) (Real.sqrt_le_sqrt hSc_card_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
  have herr :
      -M * (m : ℝ) ≤
        ∑ i ∈ I, ∑ j ∈ Finset.range m,
          fJ j * (if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0) := by
    have h1 := (abs_le.mp herr_raw).1
    have h2 : M * Real.sqrt (I.card : ℝ) * Real.sqrt ((Finset.range m \ S).card : ℝ) ≤
        M * (m : ℝ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsqrt_le hM0
    linarith only [h1, h2]
  -- Step 3: Decoupled main term ≥ (9 / 64) * γ * β * (1 - α)^2 * m^2 (zero floor loss!)
  set k : ℕ := Nat.floor ((3 / 8) * (1 - α) * (m : ℝ))
  have hk_le : (k : ℝ) ≤ (3 / 8) * (1 - α) * (m : ℝ) :=
    Nat.floor_le (by nlinarith only [hα1, hm_pos])
  have hk1_ge : (3 / 8) * (1 - α) * (m : ℝ) ≤ (k : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le
  have hk1_le_m : k + 1 ≤ m := by
    have hk_lt_m : (k : ℝ) < (m : ℝ) := by nlinarith only [hk_le, _hα0, hα1, hm_pos]
    have hk_lt_m' : k < m := Nat.cast_lt.mp hk_lt_m
    omega
  set Sc : Finset ℕ := Finset.range m \ S
  set ScHi : Finset ℕ := Sc.filter (fun s => k ≤ s)
  have hScHi_card : (3 / 8) * (1 - α) * (m : ℝ) ≤ (ScHi.card : ℝ) := by
    have hpart : ScHi.card + (Sc.filter (fun s => ¬k ≤ s)).card = Sc.card :=
      Finset.card_filter_add_card_filter_not (fun s => k ≤ s)
    have hlo_sub : Sc.filter (fun s => ¬k ≤ s) ⊆ Finset.range k := by
      intro s hs
      have hnot := (Finset.mem_filter.mp hs).2
      exact Finset.mem_range.mpr (by omega)
    have hlo_le : (Sc.filter (fun s => ¬k ≤ s)).card ≤ k := by
      simpa [Finset.card_range] using Finset.card_le_card hlo_sub
    have hpart_r : (Sc.card : ℝ) ≤ (ScHi.card : ℝ) + (k : ℝ) := by exact_mod_cast (by omega : Sc.card ≤ ScHi.card + k)
    linarith only [hSc_card, hpart_r, hk_le]
  have hI_lo_card : β * ((3 / 8) * (1 - α) * (m : ℝ)) - εI * (m : ℝ) ≤
      ((I ∩ Finset.range (k + 1)).card : ℝ) := by
    have hpr := hI_pref (k + 1) hk1_le_m
    push_cast at hpr
    nlinarith only [hpr, hk1_ge, hβ]
  -- Every (i, s) ∈ (I ∩ range (k + 1)) × ScHi contributes j = s - i < m with i + j = s ∈ Sc
  have hpair_lb :
      ((I ∩ Finset.range (k + 1)).card : ℝ) * (ScHi.card : ℝ) ≤
        ∑ i ∈ I, ∑ j ∈ Finset.range m, if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0 := by
    have hinner : ∀ i ∈ I ∩ Finset.range (k + 1),
        (ScHi.card : ℝ) ≤
          ∑ j ∈ Finset.range m, if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0 := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_inter.mp hi).2)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_le : ScHi.card ≤
          ((Finset.range m).filter (fun j => i + j < m ∧ i + j ∉ S)).card := by
        refine Finset.card_le_card_of_injOn (fun s => s - i) ?_ ?_
        · intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hsSc, hks⟩
          rcases Finset.mem_sdiff.mp hsSc with ⟨hsm, hsS⟩
          have hsm' : s < m := Finset.mem_range.mp hsm
          have hsum_eq : i + (s - i) = s := by omega
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (show s - i < m by omega),
             show i + (s - i) < m by omega,
             by simpa [hsum_eq] using hsS⟩
        · intro s₁ hs₁ s₂ hs₂ hsub
          dsimp only at hsub
          have hk1 := (Finset.mem_filter.mp hs₁).2
          have hk2 := (Finset.mem_filter.mp hs₂).2
          omega
      exact_mod_cast hcard_le
    calc
      ((I ∩ Finset.range (k + 1)).card : ℝ) * (ScHi.card : ℝ)
        = ∑ _i ∈ I ∩ Finset.range (k + 1), (ScHi.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ I ∩ Finset.range (k + 1),
            ∑ j ∈ Finset.range m, if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0 :=
            Finset.sum_le_sum hinner
      _ ≤ ∑ i ∈ I, ∑ j ∈ Finset.range m, if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hmain_inner :
      (9 / 64) * β * (1 - α) ^ 2 * (m : ℝ) ^ 2 - (3 / 8) * (1 - α) * εI * (m : ℝ) ^ 2 ≤
        ∑ i ∈ I, ∑ j ∈ Finset.range m, if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0 := by
    have hprod1 :
        (β * ((3 / 8) * (1 - α) * (m : ℝ)) - εI * (m : ℝ)) * ((3 / 8) * (1 - α) * (m : ℝ)) ≤
          ((I ∩ Finset.range (k + 1)).card : ℝ) * ((3 / 8) * (1 - α) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hI_lo_card (by nlinarith only [hα1, hm_pos])
    have hprod2 :
        ((I ∩ Finset.range (k + 1)).card : ℝ) * ((3 / 8) * (1 - α) * (m : ℝ)) ≤
          ((I ∩ Finset.range (k + 1)).card : ℝ) * (ScHi.card : ℝ) :=
      mul_le_mul_of_nonneg_left hScHi_card (Nat.cast_nonneg _)
    have hEq :
        (β * ((3 / 8) * (1 - α) * (m : ℝ)) - εI * (m : ℝ)) * ((3 / 8) * (1 - α) * (m : ℝ)) =
          (9 / 64) * β * (1 - α) ^ 2 * (m : ℝ) ^ 2 - (3 / 8) * (1 - α) * εI * (m : ℝ) ^ 2 := by
      ring
    linarith only [hprod1, hprod2, hEq, hpair_lb]
  have hJ_div : γ ≤ (J.card : ℝ) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr hJ_card
  have hsum_nn :
      0 ≤ ∑ i ∈ I, ∑ j ∈ Finset.range m, if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hmain :
      (9 / 64) * γ * β * (1 - α) ^ 2 * (m : ℝ) ^ 2 -
        (3 / 8) * γ * (1 - α) * εI * (m : ℝ) ^ 2 ≤
        ((J.card : ℝ) / (m : ℝ)) *
          (∑ i ∈ I, ∑ j ∈ Finset.range m, if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0) := by
    have h1 : γ * ((9 / 64) * β * (1 - α) ^ 2 * (m : ℝ) ^ 2 -
        (3 / 8) * (1 - α) * εI * (m : ℝ) ^ 2) ≤
        γ * (∑ i ∈ I, ∑ j ∈ Finset.range m, if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0) :=
      mul_le_mul_of_nonneg_left hmain_inner hγ.le
    have h2 : γ * (∑ i ∈ I, ∑ j ∈ Finset.range m, if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0) ≤
        ((J.card : ℝ) / (m : ℝ)) *
          (∑ i ∈ I, ∑ j ∈ Finset.range m, if i + j < m ∧ i + j ∉ S then (1 : ℝ) else 0) :=
      mul_le_mul_of_nonneg_right hJ_div hsum_nn
    have hEq : γ * ((9 / 64) * β * (1 - α) ^ 2 * (m : ℝ) ^ 2 -
        (3 / 8) * (1 - α) * εI * (m : ℝ) ^ 2) =
        (9 / 64) * γ * β * (1 - α) ^ 2 * (m : ℝ) ^ 2 -
          (3 / 8) * γ * (1 - α) * εI * (m : ℝ) ^ 2 := by ring
    linarith only [h1, h2, hEq]
  linarith only [hbad, hdecomp, hmain, herr]

private lemma digitEntropy_le_log_card {Ω F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {m : ℕ} {Y : Ω → TruncPoly F m} (hY : Measurable Y) (i : Fin m) :
    LowerTriangularDigitEntropy.digitEntropy Y μ i ≤ Real.log (Fintype.card F : ℝ) := by
  rw [LowerTriangularDigitEntropy.digitEntropy_eq_condEntropy (μ := μ) hY i]
  exact condEntropy_le_log_card _ _ μ

/-- **Companion Wrapper Wiring `LowerTriangularDigitEntropy` to `(U2)` Contradiction**:
Uses `θ₀ = β / 2` to extract the high-entropy coordinate set
`I = {i < m | digitEntropy Y μ i ≥ (β / 2) * log |F|}` from prefix entropy `≥ β * k * log |F|`,
uses `card_fullSliceSet_le` to bound `|S^c| ≥ (3 / 4) * (1 - α) * m` from
`log |H| ≤ (α + (1 - α) / 4) * m * log |F|`, wires `lower_triangular_digit_entropy_basis_rotation`
(via `bad_pair_sum_le_of_basis_rotation`), and applies `subcritical_abc_fourier_uniform_engine`
to derive `False`. -/
theorem subcritical_abc_fourier_uniform_engine_of_basis_rotation
    {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f m : ℕ} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (hF : 1 < Fintype.card F) (hm : 0 < m) [NeZero (2 * m)]
    (H : AddSubgroup (TruncPoly F m))
    {Y : Ω → TruncPoly F m} (hY : Measurable Y)
    {J : Finset ℕ} (hJ : J ⊆ Finset.range m)
    {α β γ M εRot εF : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hγ_sub : 0 < γ - εF)
    (hM0 : 0 ≤ M) (hεRot : 0 ≤ εRot)
    (hJ_card : (γ - εF) * (m : ℝ) ≤ (J.card : ℝ))
    (hH_ub : Real.log (Nat.card H : ℝ) ≤
      (α + (1 - α) / 4) * (m : ℝ) * Real.log (Fintype.card F : ℝ))
    (hY_pref : ∀ k : ℕ, k ≤ m →
      (β * (k : ℝ) - εF * (m : ℝ)) * Real.log (Fintype.card F : ℝ) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 < k),
          LowerTriangularDigitEntropy.digitEntropy Y μ i)
    (hJ_rot : ∀ j ∈ J, ∀ hj : j < m,
      ∃ u : Fin f → (TruncPoly F m)ˣ,
        Submodule.span (ZMod p)
          (Set.range (fun k : Fin f => (u k).val.coeff ⟨0, by omega⟩)) = ⊤ ∧
        ∑ k : Fin f,
          H[(QuotientAddGroup.mk' H) ∘ (fun y => tPow j * (u k).val * y) ∘ Y ; μ] ≤
            εRot * (m : ℝ) * Real.log (Fintype.card F : ℝ))
    (hUnif : ∀ ξ : ZMod (2 * m),
      ‖dft2m m (fun y =>
        if y.val < m then
          (((if y.val ∈ J then (1 : ℝ) else 0) - (J.card : ℝ) / (m : ℝ)) : ℂ)
        else 0) ξ‖ ≤ M)
    (hcontra_budget :
      (εRot / (β / 2)) * (m : ℝ) ^ 2 + M * (m : ℝ) +
        (3 / 8) * (γ - εF) * (1 - α) * εF * (m : ℝ) ^ 2 <
        (9 / 64) * (γ - εF) * (β / 2) * (1 - α) ^ 2 * (m : ℝ) ^ 2) :
    False := by
  classical
  have hlogF_pos : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos (by exact_mod_cast hF)
  let S : Finset ℕ := (LowerTriangularDigitEntropy.fullSliceSet H).image Fin.val
  have hS_sub : S ⊆ Finset.range m := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr i.2
  have hS_card_ub : (S.card : ℝ) ≤ (α + (1 - α) / 4) * (m : ℝ) := by
    have hcard_eq : S.card = (LowerTriangularDigitEntropy.fullSliceSet H).card :=
      Finset.card_image_of_injective _ Fin.val_injective
    rw [hcard_eq]
    have hmul : ((LowerTriangularDigitEntropy.fullSliceSet H).card : ℝ) *
        Real.log (Fintype.card F : ℝ) ≤
        ((α + (1 - α) / 4) * (m : ℝ)) * Real.log (Fintype.card F : ℝ) :=
      (LowerTriangularDigitEntropy.card_fullSliceSet_le H).trans hH_ub
    exact le_of_mul_le_mul_right hmul hlogF_pos
  have hSc_card : (3 / 4) * (1 - α) * (m : ℝ) ≤ ((Finset.range m \ S).card : ℝ) := by
    have hnat : (Finset.range m \ S).card + S.card = m := by
      rw [Finset.card_sdiff_add_card_eq_card hS_sub, Finset.card_range]
    have hreal : ((Finset.range m \ S).card : ℝ) + (S.card : ℝ) = (m : ℝ) := by
      exact_mod_cast hnat
    linarith only [hreal, hS_card_ub]
  -- Extract high-entropy coordinate set I at threshold θ₀ = β / 2
  let I : Finset ℕ := (Finset.range m).filter (fun i =>
    ∃ hi : i < m, (β / 2) * Real.log (Fintype.card F : ℝ) ≤
      LowerTriangularDigitEntropy.digitEntropy Y μ ⟨i, hi⟩)
  have hI_sub : I ⊆ Finset.range m := Finset.filter_subset _ _
  have hI_dig : ∀ i ∈ I, ∀ hi : i < m,
      (β / 2) * Real.log (Fintype.card F : ℝ) ≤
        LowerTriangularDigitEntropy.digitEntropy Y μ ⟨i, hi⟩ := by
    intro i hiI hi
    rcases (Finset.mem_filter.mp hiI).2 with ⟨_, hge⟩
    exact hge
  -- Prefix density of I at density β / 2 with explicit Frostman error εF * m
  have hI_pref : ∀ k : ℕ, k ≤ m →
      (β / 2) * (k : ℝ) - εF * (m : ℝ) ≤ ((I ∩ Finset.range k).card : ℝ) := by
    intro k hk
    set Ak : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun i => i.1 < k)
    have hAk_card : Ak.card = k := by
      have hbij : Ak.card = (Finset.range k).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro j hj
          have hjk : j < k := Finset.mem_range.mp hj
          exact ⟨⟨j, lt_of_lt_of_le hjk hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
      rw [hbij, Finset.card_range]
    set AkHi : Finset (Fin m) := Ak.filter (fun i => i.1 ∈ I)
    have hAkHi_card : AkHi.card = (I ∩ Finset.range k).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_filter.mp hi
        exact Finset.mem_inter.mpr ⟨h1.2, Finset.mem_range.mpr (Finset.mem_filter.mp h1.1).2⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro j hj
        rcases Finset.mem_inter.mp hj with ⟨hjI, hjk⟩
        have hjk' : j < k := Finset.mem_range.mp hjk
        exact ⟨⟨j, lt_of_lt_of_le hjk' hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk'⟩, hjI⟩, rfl⟩
    have hsum_ub :
        ∑ i ∈ Ak, LowerTriangularDigitEntropy.digitEntropy Y μ i ≤
          (AkHi.card : ℝ) * Real.log (Fintype.card F : ℝ) +
            (k : ℝ) * ((β / 2) * Real.log (Fintype.card F : ℝ)) := by
      have hterm : ∀ i ∈ Ak,
          LowerTriangularDigitEntropy.digitEntropy Y μ i ≤
            (if i.1 ∈ I then Real.log (Fintype.card F : ℝ) else 0) +
              (β / 2) * Real.log (Fintype.card F : ℝ) := by
        intro i _
        by_cases hiI : i.1 ∈ I
        · simp only [hiI, ↓reduceIte]
          have h1 := digitEntropy_le_log_card (μ := μ) hY i
          have h2 : 0 ≤ (β / 2) * Real.log (Fintype.card F : ℝ) := by positivity
          linarith only [h1, h2]
        · simp only [hiI, ↓reduceIte, zero_add]
          by_contra hgt
          have hge : (β / 2) * Real.log (Fintype.card F : ℝ) ≤
              LowerTriangularDigitEntropy.digitEntropy Y μ i := (not_le.mp hgt).le
          exact hiI (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, i.2, hge⟩)
      calc
        ∑ i ∈ Ak, LowerTriangularDigitEntropy.digitEntropy Y μ i
          ≤ ∑ i ∈ Ak, ((if i.1 ∈ I then Real.log (Fintype.card F : ℝ) else 0) +
              (β / 2) * Real.log (Fintype.card F : ℝ)) := Finset.sum_le_sum hterm
        _ = (∑ i ∈ AkHi, Real.log (Fintype.card F : ℝ)) +
              ∑ _i ∈ Ak, (β / 2) * Real.log (Fintype.card F : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        _ = (AkHi.card : ℝ) * Real.log (Fintype.card F : ℝ) +
              (k : ℝ) * ((β / 2) * Real.log (Fintype.card F : ℝ)) := by
              rw [Finset.sum_const, Finset.sum_const, hAk_card, nsmul_eq_mul, nsmul_eq_mul]
    have hpref_k := hY_pref k hk
    rw [hAkHi_card] at hsum_ub
    have hmul : ((β / 2) * (k : ℝ) - εF * (m : ℝ)) * Real.log (Fintype.card F : ℝ) ≤
        ((I ∩ Finset.range k).card : ℝ) * Real.log (Fintype.card F : ℝ) := by
      linarith only [hpref_k, hsum_ub]
    exact le_of_mul_le_mul_right hmul hlogF_pos
  have hbad := bad_pair_sum_le_of_basis_rotation (μ := μ) hF H hY hI_sub hJ
    (by linarith only [hβ] : 0 < β / 2) hεRot hI_dig hJ_rot
  have hfour := subcritical_abc_fourier_uniform_engine hm hI_sub hJ hS_sub
    hα0 hα1 (by linarith only [hβ] : 0 < β / 2) hγ_sub hM0 hJ_card hSc_card hI_pref hUnif hbad
  linarith only [hfour, hcontra_budget]

end FourierUniformEngine

/-! ## Section 4: `F_p`-Subspace-Avoiding Engine `(U3)` (Jensen/Fubini + Madiman Greedy) -/

section SubspaceAvoidingEngine

open MeasureTheory ProbabilityTheory CharpSumProduct CharpProjections
open scoped ProbabilityTheory

/-- Discrete measurable space on any quotient `A ⧸ K` of a discrete abelian group `A`. -/
local instance instDiscreteMeasurableSpaceQuotientSubspace {A : Type*} [AddCommGroup A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (K : AddSubgroup A) :
    DiscreteMeasurableSpace (A ⧸ K) :=
  ⟨fun _ => measurableSet_quotient.mpr .of_discrete⟩

/-- The annihilator pullback additive subgroup `V_d = {x : TruncPoly F m | x * d ∈ H}`. -/
def mulPullbackSubgroup {F : Type*} [CommRing F] {m : ℕ}
    (H : AddSubgroup (TruncPoly F m)) (d : TruncPoly F m) : AddSubgroup (TruncPoly F m) where
  carrier := {x : TruncPoly F m | x * d ∈ H}
  zero_mem' := by change (0 : TruncPoly F m) * d ∈ H; simp
  add_mem' {a b} ha hb := by
    change (a + b) * d ∈ H
    rw [add_mul]
    exact H.add_mem ha hb
  neg_mem' {a} ha := by
    change (-a) * d ∈ H
    rw [neg_mul]
    exact H.neg_mem ha

@[simp] lemma mem_mulPullbackSubgroup {F : Type*} [CommRing F] {m : ℕ}
    {H : AddSubgroup (TruncPoly F m)} {d x : TruncPoly F m} :
    x ∈ mulPullbackSubgroup H d ↔ x * d ∈ H := Iff.rfl

/-- **Exact Annihilator-Kernel Size Bound**:
If `polyVal d ≤ r₀` (`r₀ ≤ m`), then the kernel `{x | x * d = 0}` has cardinality at most
`|F|^{r₀}`, so `Nat.card (mulPullbackSubgroup H d) ≤ |F|^{r₀} * Nat.card H`. -/
theorem nat_card_mulPullbackSubgroup_le {F : Type*} [Field F] [Fintype F] {m r₀ : ℕ}
    (hr₀ : r₀ ≤ m) (H : AddSubgroup (TruncPoly F m)) {d : TruncPoly F m}
    (hd : polyVal d ≤ r₀) :
    Nat.card (mulPullbackSubgroup H d) ≤ (Fintype.card F) ^ r₀ * Nat.card H := by
  let ψ : mulPullbackSubgroup H d →+ H :=
    { toFun := fun x => ⟨x.1 * d, x.2⟩
      map_zero' := Subtype.ext (zero_mul d)
      map_add' := fun a b => Subtype.ext (add_mul a.1 b.1 d) }
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ψ.ker
  have hquot_eq : Nat.card ((mulPullbackSubgroup H d) ⧸ ψ.ker) = Nat.card ψ.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv
  have hrange_le : Nat.card ψ.range ≤ Nat.card H :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  -- Map ψ.ker injectively into Fin r₀ → F via the top r₀ coefficients
  let topCoeff : ψ.ker → (Fin r₀ → F) :=
    fun x j => x.1.1.coeff ⟨m - r₀ + j.1, by omega⟩
  have htop_inj : Function.Injective topCoeff := by
    intro x₁ x₂ hEq
    have hmul0 : (x₁.1.1 - x₂.1.1) * d = 0 := by
      have h1 : x₁.1.1 * d = 0 := congrArg Subtype.val x₁.2
      have h2 : x₂.1.1 * d = 0 := congrArg Subtype.val x₂.2
      rw [sub_mul, h1, h2, sub_self]
    have hval_ge : m - r₀ ≤ polyVal (x₁.1.1 - x₂.1.1) := by
      by_contra hlt
      have hlt' : polyVal (x₁.1.1 - x₂.1.1) < m - r₀ := Nat.lt_of_not_le hlt
      have hsum_lt : polyVal (x₁.1.1 - x₂.1.1) + polyVal d < m := by omega
      have hval_mul := polyVal_mul_eq_add hsum_lt
      rw [hmul0, polyVal_zero] at hval_mul
      omega
    have heq_poly : x₁.1.1 = x₂.1.1 := by
      ext k
      by_cases hk : k.1 < m - r₀
      · have h0 : (x₁.1.1 - x₂.1.1).coeff k = 0 :=
          coeff_eq_zero_of_lt_polyVal (lt_of_lt_of_le hk hval_ge)
        exact sub_eq_zero.mp h0
      · let j : Fin r₀ := ⟨k.1 - (m - r₀), by omega⟩
        have hjk : (⟨m - r₀ + j.1, by omega⟩ : Fin m) = k := Fin.ext (by dsimp [j]; omega)
        have hcj := congrFun hEq j
        dsimp only [topCoeff] at hcj
        rwa [hjk] at hcj
    exact Subtype.ext (Subtype.ext heq_poly)
  have hker_le : Nat.card ψ.ker ≤ (Fintype.card F) ^ r₀ := by
    have h1 := Nat.card_le_card_of_injective topCoeff htop_inj
    have h2 : Nat.card (Fin r₀ → F) = (Fintype.card F) ^ r₀ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    exact h1.trans_eq h2
  rw [hlag, hquot_eq, mul_comm]
  exact Nat.mul_le_mul hker_le hrange_le

/-- **Collision-Probability Jensen Inequality**:
For any discrete finite-valued random variable `Z : Ω → α` on a probability space `(Ω, μ)`:
`exp (-H[Z ; μ]) ≤ ∑ z : α, ((μ.map Z).real {z})^2`. -/
lemma exp_neg_entropy_le_sum_sq {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {Z : Ω → α} (hZ : Measurable Z) :
    Real.exp (-H[Z ; μ]) ≤ ∑ z : α, ((μ.map Z).real {z}) ^ 2 := by
  let p : α → ℝ := fun z => (μ.map Z).real {z}
  have hp_nn : ∀ z : α, 0 ≤ p z := fun _ => measureReal_nonneg
  have hp_sum : ∑ z : α, p z = 1 := by
    have huniv : (Set.univ : Set α) = ⋃ z : α, {z} := by ext z; simp
    have hdisj : Pairwise (Function.onFun Disjoint fun z : α => ({z} : Set α)) :=
      fun z₁ z₂ hne => Set.disjoint_singleton.mpr hne
    have hmeas : (μ.map Z) Set.univ = ∑ z : α, (μ.map Z) {z} := by
      rw [huniv, measure_iUnion hdisj (fun _ => .of_discrete), tsum_fintype]
    have hfin : ∀ z : α, (μ.map Z) {z} ≠ ⊤ := fun z => by
      rw [Measure.map_apply hZ .of_discrete]
      exact measure_ne_top μ _
    have hreal : (μ.map Z).real Set.univ = ∑ z : α, (μ.map Z).real {z} := by
      rw [measureReal_def, hmeas, ENNReal.toReal_sum (fun z _ => hfin z)]
      rfl
    have hprob : (μ.map Z).real Set.univ = 1 := by
      rw [map_measureReal_apply hZ .univ, Set.preimage_univ, measureReal_def, measure_univ,
        ENNReal.toReal_one]
    exact hreal.symm.trans hprob
  set S : ℝ := ∑ z : α, (p z) ^ 2
  have hS_pos : 0 < S := by
    have hex : ∃ z : α, 0 < p z := by
      by_contra hno
      push Not at hno
      have h0 : ∑ z : α, p z = 0 := Finset.sum_eq_zero fun z _ => le_antisymm (hno z) (hp_nn z)
      linarith only [hp_sum, h0]
    rcases hex with ⟨z₀, hz₀⟩
    have hsq : 0 < (p z₀) ^ 2 := sq_pos_of_pos hz₀
    have hle : (p z₀) ^ 2 ≤ S :=
      Finset.single_le_sum (fun z _ => sq_nonneg (p z)) (Finset.mem_univ z₀)
    linarith only [hsq, hle]
  have hH_eq : H[Z ; μ] = ∑ z : α, Real.negMulLog (p z) := by
    rw [entropy_eq_sum, tsum_fintype]
  -- Pointwise log-sum inequality: -negMulLog (p z) - p z * log S ≤ p z * (p z / S - 1)
  have hpt : ∀ z : α, -Real.negMulLog (p z) - p z * Real.log S ≤ p z * (p z / S - 1) := by
    intro z
    rcases eq_or_lt_of_le (hp_nn z) with hz0 | hzpos
    · simp [← hz0, Real.negMulLog]
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hzpos hS_pos)
      rw [Real.log_div hzpos.ne' hS_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hzpos.le
      have hEq : -Real.negMulLog (p z) - p z * Real.log S =
          p z * (Real.log (p z) - Real.log S) := by
        simp only [Real.negMulLog]; ring
      linarith only [hmul, hEq]
  have hsum_le : -H[Z ; μ] - Real.log S ≤ 0 := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset α)) fun z _ => hpt z
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← hH_eq, ← Finset.sum_mul, hp_sum,
      one_mul] at h1
    have hrhs : ∑ z : α, p z * (p z / S - 1) = 0 := by
      have hterm : ∀ z : α, p z * (p z / S - 1) = (p z) ^ 2 / S - p z := fun z => by ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, hp_sum]
      change S / S - 1 = 0
      rw [div_self hS_pos.ne', sub_self]
    linarith only [h1, hrhs]
  have hnegH_le : -H[Z ; μ] ≤ Real.log S := by linarith only [hsum_le]
  calc
    Real.exp (-H[Z ; μ]) ≤ Real.exp (Real.log S) := Real.exp_le_exp.mpr hnegH_le
    _ = S := Real.exp_log hS_pos

open Classical in
/-- Collision probability of `π_H(c * Y)` for uniform `Y` on `B` equals the `B × B` average of
`1_{c ∈ V_{b₁ - b₂}}`. -/
private lemma uniform_quotient_collision_eq_avg {Ω F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Field F] [Fintype F] {m : ℕ}
    (H : AddSubgroup (TruncPoly F m)) (B : Finset (TruncPoly F m)) (hB : B.Nonempty)
    {Y : Ω → TruncPoly F m} (hY : Measurable Y)
    (hY_unif : IsUniform (B : Set (TruncPoly F m)) Y μ) (c : TruncPoly F m) :
    ∑ z : TruncPoly F m ⧸ H,
        ((μ.map ((QuotientAddGroup.mk' H) ∘ (fun y => c * y) ∘ Y)).real {z}) ^ 2 =
      ((B.card : ℝ) ^ 2)⁻¹ *
        ∑ b₁ ∈ B, ∑ b₂ ∈ B, if c ∈ mulPullbackSubgroup H (b₁ - b₂) then (1 : ℝ) else 0 := by
  let q := QuotientAddGroup.mk' H
  let Z : Ω → TruncPoly F m ⧸ H := q ∘ (fun y => c * y) ∘ Y
  have hZ : Measurable Z := Measurable.of_discrete.comp (Measurable.of_discrete.comp hY)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  -- Express (μ.map Z).real {z} as fiber cardinality divided by |B|
  have hfiber_prob : ∀ z : TruncPoly F m ⧸ H,
      (μ.map Z).real {z} = ((B.filter (fun b => q (c * b) = z)).card : ℝ) / (B.card : ℝ) := by
    intro z
    have hpre : Z ⁻¹' {z} = ⋃ b : TruncPoly F m,
        if q (c * b) = z then Y ⁻¹' {b} else ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Z, Function.comp_apply]
      constructor
      · intro hω
        refine ⟨Y ω, ?_⟩
        simp [hω]
      · rintro ⟨b, hb⟩
        by_cases hcb : q (c * b) = z
        · simp only [hcb, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff] at hb
          rwa [hb]
        · simp [hcb] at hb
    have hdisj : Pairwise (Function.onFun Disjoint
        fun b : TruncPoly F m => if q (c * b) = z then Y ⁻¹' {b} else ∅) := by
      intro b₁ b₂ hne
      refine Set.disjoint_left.mpr fun ω h₁ h₂ => hne ?_
      dsimp only at h₁ h₂
      split_ifs at h₁ h₂
      · exact h₁.symm.trans h₂
      all_goals exact False.elim (by assumption)
    have hmeas_z : μ (Z ⁻¹' {z}) =
        ∑ b : TruncPoly F m, μ (if q (c * b) = z then Y ⁻¹' {b} else ∅) := by
      rw [hpre, measure_iUnion hdisj (fun b => by split_ifs; exact hY (.singleton b); exact .empty),
        tsum_fintype]
    have hreal_z : (μ.map Z).real {z} =
        ∑ b : TruncPoly F m, if q (c * b) = z then μ.real (Y ⁻¹' {b}) else 0 := by
      rw [map_measureReal_apply hZ (.singleton z), measureReal_def, hmeas_z,
        ENNReal.toReal_sum (fun _ _ => by finiteness)]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp [measureReal_def]
    rw [hreal_z, ← Finset.sum_subset (Finset.subset_univ B)]
    · have hsum_B :
          ∑ b ∈ B, (if q (c * b) = z then μ.real (Y ⁻¹' {b}) else 0) =
            ∑ b ∈ B.filter (fun b => q (c * b) = z), ((B.card : ℝ))⁻¹ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b hb => ?_
        split_ifs
        · rw [hY_unif.measureReal_preimage_of_mem hY hb, one_div]
        · rfl
      rw [hsum_B, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    · intro b _ hbB
      have hnot : b ∉ (B : Set (TruncPoly F m)) := by simpa using hbB
      split_ifs
      · exact hY_unif.measureReal_preimage_of_nmem hnot
      · rfl
  change ∑ z : TruncPoly F m ⧸ H, ((μ.map Z).real {z}) ^ 2 = _
  simp_rw [hfiber_prob, div_pow]
  rw [← Finset.sum_div, div_eq_inv_mul]
  congr 1
  -- Combinatorial identity: ∑ z, |{b ∈ B : q(c*b) = z}|^2 = ∑ b₁ ∈ B, ∑ b₂ ∈ B, 1_{c*(b₁ - b₂) ∈ H}
  have hnat :
      ∑ z : TruncPoly F m ⧸ H, (B.filter (fun b => q (c * b) = z)).card ^ 2 =
        ∑ b₁ ∈ B, ∑ b₂ ∈ B, if c ∈ mulPullbackSubgroup H (b₁ - b₂) then 1 else 0 := by
    have hsq : ∀ z : TruncPoly F m ⧸ H,
        (B.filter (fun b => q (c * b) = z)).card ^ 2 =
          ∑ b₁ ∈ B, ∑ b₂ ∈ B, if q (c * b₁) = z ∧ q (c * b₂) = z then 1 else 0 := by
      intro z
      rw [sq, Finset.card_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      by_cases h1 : q (c * b₁) = z <;> by_cases h2 : q (c * b₂) = z <;> simp [h1, h2]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    have hiff : q (c * b₁) = q (c * b₂) ↔ c ∈ mulPullbackSubgroup H (b₁ - b₂) := by
      simp only [q, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq, mem_mulPullbackSubgroup]
      have hsub : -(c * b₁) + c * b₂ = -(c * (b₁ - b₂)) := by ring
      rw [hsub, H.neg_mem_iff]
    by_cases heq : q (c * b₁) = q (c * b₂)
    · have hc : c ∈ mulPullbackSubgroup H (b₁ - b₂) := hiff.mp heq
      simp only [hc, ↓reduceIte]
      rw [Finset.sum_eq_single (q (c * b₁))]
      · simp [heq]
      · intro z _ hne
        have : ¬(q (c * b₁) = z ∧ q (c * b₂) = z) := fun h => hne h.1.symm
        simp [this]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · have hc : c ∉ mulPullbackSubgroup H (b₁ - b₂) := fun h => heq (hiff.mpr h)
      simp only [hc, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      have : ¬(q (c * b₁) = z ∧ q (c * b₂) = z) := fun h => heq (h.1.trans h.2.symm)
      simp [this]
  exact_mod_cast hnat

open Classical in
/-- **`F_p`-Subspace-Avoiding Subcritical ABC Engine (`subcritical_abc_subspace_avoiding_engine`,
Theorem 1.7(c)(U3))**:
Given a `(β, C_B)`-Frostman set `B : Finset (TruncPoly F m)` (uniform random variable `Y`),
`C' : Finset (TruncPoly F m)`, and `H : AddSubgroup (TruncPoly F m)` with
`H[π_H(c * Y)] ≤ ε' * m * log |F|` for all `c ∈ C'`, collision-probability Jensen + Fubini
averaging + `polyVal (Y - Y') ≤ r₀` tail pruning yields `d ∈ B - B` (`polyVal d ≤ r₀`) whose
annihilator pullback subgroup `V_d = mulPullbackSubgroup H d` satisfies BOTH:
1. `(Nat.card V_d : ℝ) ≤ (Fintype.card F : ℝ) ^ r₀ * (Nat.card H : ℝ)`, and
2. `(1 / 2) * (Fintype.card F : ℝ) ^ (-ε' * m) * C'.card ≤ (C'.filter (· ∈ V_d)).card`. -/
theorem subcritical_abc_subspace_avoiding_engine
    {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Field F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {m r₀ : ℕ} (hr₀ : r₀ ≤ m)
    (B C' : Finset (TruncPoly F m)) (hB : B.Nonempty) (hC' : C'.Nonempty)
    {Y : Ω → TruncPoly F m} (hY : Measurable Y)
    (hY_unif : IsUniform (B : Set (TruncPoly F m)) Y μ)
    (H : AddSubgroup (TruncPoly F m))
    {β C_B ε' : ℝ}
    (hB_frost : ∀ b₀ ∈ B,
      ((B.filter (fun b => r₀ < polyVal (b - b₀))).card : ℝ) ≤
        C_B * (Fintype.card F : ℝ) ^ (-β * (r₀ : ℝ)) * (B.card : ℝ))
    (hTail : C_B * (Fintype.card F : ℝ) ^ (-β * (r₀ : ℝ)) ≤
      (1 / 2) * (Fintype.card F : ℝ) ^ (-ε' * (m : ℝ)))
    (hH_ent : ∀ c ∈ C',
      H[(QuotientAddGroup.mk' H) ∘ (fun y => c * y) ∘ Y ; μ] ≤
        ε' * (m : ℝ) * Real.log (Fintype.card F : ℝ)) :
    ∃ d ∈ B - B,
      polyVal d ≤ r₀ ∧
      (Nat.card (mulPullbackSubgroup H d) : ℝ) ≤
        (Fintype.card F : ℝ) ^ r₀ * (Nat.card H : ℝ) ∧
      (1 / 2) * (Fintype.card F : ℝ) ^ (-ε' * (m : ℝ)) * (C'.card : ℝ) ≤
        ((C'.filter (fun c => c ∈ mulPullbackSubgroup H d)).card : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  have hC'_pos : (0 : ℝ) < (C'.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hC')
  have hq_pow_eq : Real.exp (-(ε' * (m : ℝ) * Real.log q)) = q ^ (-ε' * (m : ℝ)) := by
    rw [Real.rpow_def_of_pos hq_pos]
    congr 1
    ring
  -- Step 1: Collision-probability Jensen for each c ∈ C'
  have hper_c : ∀ c ∈ C',
      q ^ (-ε' * (m : ℝ)) * (B.card : ℝ) ^ 2 ≤
        ∑ b₁ ∈ B, ∑ b₂ ∈ B, if c ∈ mulPullbackSubgroup H (b₁ - b₂) then (1 : ℝ) else 0 := by
    intro c hc
    have hjen := exp_neg_entropy_le_sum_sq (μ := μ)
      (Measurable.of_discrete.comp (Measurable.of_discrete.comp hY) :
        Measurable ((QuotientAddGroup.mk' H) ∘ (fun y => c * y) ∘ Y))
    have hcoll := uniform_quotient_collision_eq_avg H B hB hY hY_unif c
    have hexp_le : q ^ (-ε' * (m : ℝ)) ≤
        Real.exp (-H[(QuotientAddGroup.mk' H) ∘ (fun y => c * y) ∘ Y ; μ]) := by
      rw [← hq_pow_eq]
      exact Real.exp_le_exp.mpr (neg_le_neg (hH_ent c hc))
    have hinv_le : q ^ (-ε' * (m : ℝ)) ≤
        ((B.card : ℝ) ^ 2)⁻¹ *
          ∑ b₁ ∈ B, ∑ b₂ ∈ B, if c ∈ mulPullbackSubgroup H (b₁ - b₂) then (1 : ℝ) else 0 :=
      hexp_le.trans (hjen.trans_eq hcoll)
    have hmul := mul_le_mul_of_nonneg_left hinv_le (sq_nonneg (B.card : ℝ))
    rw [mul_inv_cancel_left₀ (pow_ne_zero 2 hB_pos.ne')] at hmul
    linarith only [hmul]
  -- Step 2: Sum over c ∈ C' and swap sums (Fubini)
  have hfubini :
      q ^ (-ε' * (m : ℝ)) * (C'.card : ℝ) * (B.card : ℝ) ^ 2 ≤
        ∑ p ∈ B ×ˢ B, ((C'.filter (fun c => c ∈ mulPullbackSubgroup H (p.1 - p.2))).card : ℝ) := by
    have hsum1 :
        (C'.card : ℝ) * (q ^ (-ε' * (m : ℝ)) * (B.card : ℝ) ^ 2) ≤
          ∑ c ∈ C', ∑ b₁ ∈ B, ∑ b₂ ∈ B,
            if c ∈ mulPullbackSubgroup H (b₁ - b₂) then (1 : ℝ) else 0 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hper_c
    have hswap :
        ∑ c ∈ C', ∑ b₁ ∈ B, ∑ b₂ ∈ B,
            (if c ∈ mulPullbackSubgroup H (b₁ - b₂) then (1 : ℝ) else 0) =
          ∑ p ∈ B ×ˢ B,
            ((C'.filter (fun c => c ∈ mulPullbackSubgroup H (p.1 - p.2))).card : ℝ) := by
      rw [Finset.sum_comm]
      trans ∑ b₁ ∈ B, ∑ b₂ ∈ B,
          ∑ c ∈ C', (if c ∈ mulPullbackSubgroup H (b₁ - b₂) then (1 : ℝ) else 0)
      · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
      · rw [← Finset.sum_product']
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith only [hsum1, hswap]
  -- Step 3: Split B ×ˢ B into tail (r₀ < polyVal) and good (polyVal ≤ r₀) pairs
  set Good : Finset (TruncPoly F m × TruncPoly F m) :=
    (B ×ˢ B).filter (fun p => polyVal (p.1 - p.2) ≤ r₀)
  set Tail : Finset (TruncPoly F m × TruncPoly F m) :=
    (B ×ˢ B).filter (fun p => ¬polyVal (p.1 - p.2) ≤ r₀)
  have hsplit :
      ∑ p ∈ B ×ˢ B, ((C'.filter (fun c => c ∈ mulPullbackSubgroup H (p.1 - p.2))).card : ℝ) =
        (∑ p ∈ Good, ((C'.filter (fun c => c ∈ mulPullbackSubgroup H (p.1 - p.2))).card : ℝ)) +
        (∑ p ∈ Tail, ((C'.filter (fun c => c ∈ mulPullbackSubgroup H (p.1 - p.2))).card : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not (B ×ˢ B)
      (fun p => polyVal (p.1 - p.2) ≤ r₀) _).symm
  have htail_card : (Tail.card : ℝ) ≤ (1 / 2) * q ^ (-ε' * (m : ℝ)) * (B.card : ℝ) ^ 2 := by
    have htail_eq : Tail.card =
        ∑ b₂ ∈ B, (B.filter (fun b₁ => r₀ < polyVal (b₁ - b₂))).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      simp [not_le]
    have htail_r : (Tail.card : ℝ) =
        ∑ b₂ ∈ B, ((B.filter (fun b₁ => r₀ < polyVal (b₁ - b₂))).card : ℝ) := by
      exact_mod_cast htail_eq
    rw [htail_r]
    calc
      ∑ b₂ ∈ B, ((B.filter (fun b₁ => r₀ < polyVal (b₁ - b₂))).card : ℝ)
        ≤ ∑ _b₂ ∈ B, C_B * q ^ (-β * (r₀ : ℝ)) * (B.card : ℝ) :=
            Finset.sum_le_sum fun b₂ hb₂ => hB_frost b₂ hb₂
      _ = (B.card : ℝ) * (C_B * q ^ (-β * (r₀ : ℝ)) * (B.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (B.card : ℝ) * ((1 / 2) * q ^ (-ε' * (m : ℝ)) * (B.card : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hB_pos.le
            exact mul_le_mul_of_nonneg_right hTail hB_pos.le
      _ = (1 / 2) * q ^ (-ε' * (m : ℝ)) * (B.card : ℝ) ^ 2 := by ring
  have htail_sum :
      ∑ p ∈ Tail, ((C'.filter (fun c => c ∈ mulPullbackSubgroup H (p.1 - p.2))).card : ℝ) ≤
        (1 / 2) * q ^ (-ε' * (m : ℝ)) * (C'.card : ℝ) * (B.card : ℝ) ^ 2 := by
    calc
      ∑ p ∈ Tail, ((C'.filter (fun c => c ∈ mulPullbackSubgroup H (p.1 - p.2))).card : ℝ)
        ≤ ∑ _p ∈ Tail, (C'.card : ℝ) :=
            Finset.sum_le_sum fun p _ => by exact_mod_cast Finset.card_filter_le _ _
      _ = (Tail.card : ℝ) * (C'.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((1 / 2) * q ^ (-ε' * (m : ℝ)) * (B.card : ℝ) ^ 2) * (C'.card : ℝ) :=
            mul_le_mul_of_nonneg_right htail_card hC'_pos.le
      _ = (1 / 2) * q ^ (-ε' * (m : ℝ)) * (C'.card : ℝ) * (B.card : ℝ) ^ 2 := by ring
  have hgood_sum :
      (1 / 2) * q ^ (-ε' * (m : ℝ)) * (C'.card : ℝ) * (B.card : ℝ) ^ 2 ≤
        ∑ p ∈ Good, ((C'.filter (fun c => c ∈ mulPullbackSubgroup H (p.1 - p.2))).card : ℝ) := by
    linarith only [hfubini, hsplit, htail_sum]
  -- Step 4: Pigeonhole on Good yields p = (b₁, b₂) with d = b₁ - b₂ ∈ B - B
  have hgood_ne : Good.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hgood_sum
    have hpos : 0 < (1 / 2) * q ^ (-ε' * (m : ℝ)) * (C'.card : ℝ) * (B.card : ℝ) ^ 2 := by
      have hrp : 0 < q ^ (-ε' * (m : ℝ)) := Real.rpow_pos_of_pos hq_pos _
      positivity
    linarith only [hgood_sum, hpos]
  obtain ⟨p, hpGood, hpMax⟩ :=
    Finset.exists_max_image Good
      (fun p => ((C'.filter (fun c => c ∈ mulPullbackSubgroup H (p.1 - p.2))).card : ℝ)) hgood_ne
  have hGood_le : (Good.card : ℝ) ≤ (B.card : ℝ) ^ 2 := by
    have hnat : Good.card ≤ B.card * B.card := by
      simpa [Finset.card_product] using Finset.card_filter_le (B ×ˢ B) _
    have hr : (Good.card : ℝ) ≤ (B.card : ℝ) * (B.card : ℝ) := by exact_mod_cast hnat
    linarith only [hr, sq (B.card : ℝ)]
  have hmax_ge :
      (1 / 2) * q ^ (-ε' * (m : ℝ)) * (C'.card : ℝ) ≤
        ((C'.filter (fun c => c ∈ mulPullbackSubgroup H (p.1 - p.2))).card : ℝ) := by
    have hsum_le_max :
        ∑ p' ∈ Good, ((C'.filter (fun c => c ∈ mulPullbackSubgroup H (p'.1 - p'.2))).card : ℝ) ≤
          (Good.card : ℝ) *
            ((C'.filter (fun c => c ∈ mulPullbackSubgroup H (p.1 - p.2))).card : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hpMax
    have hle_B2 :
        (Good.card : ℝ) *
            ((C'.filter (fun c => c ∈ mulPullbackSubgroup H (p.1 - p.2))).card : ℝ) ≤
          (B.card : ℝ) ^ 2 *
            ((C'.filter (fun c => c ∈ mulPullbackSubgroup H (p.1 - p.2))).card : ℝ) :=
      mul_le_mul_of_nonneg_right hGood_le (Nat.cast_nonneg _)
    have hmul : (B.card : ℝ) ^ 2 * ((1 / 2) * q ^ (-ε' * (m : ℝ)) * (C'.card : ℝ)) ≤
        (B.card : ℝ) ^ 2 *
          ((C'.filter (fun c => c ∈ mulPullbackSubgroup H (p.1 - p.2))).card : ℝ) := by
      linarith only [hgood_sum, hsum_le_max, hle_B2]
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hB_pos)
  rcases Finset.mem_filter.mp hpGood with ⟨hpBB, hpVal⟩
  rcases Finset.mem_product.mp hpBB with ⟨hp1, hp2⟩
  refine ⟨p.1 - p.2, Finset.mem_sub.mpr ⟨p.1, hp1, p.2, hp2, rfl⟩, hpVal, ?_, hmax_ge⟩
  dsimp only [q]
  exact_mod_cast nat_card_mulPullbackSubgroup_le hr₀ H hpVal

open Classical in
/-- **Companion Wrapper Wiring `LowerTriangularDigitEntropy.madiman_greedy_subgroup_sum`
directly to `(U3)` Subspace Avoidance**:
Given independent `X, Y : Ω → TruncPoly F m` (`Y` uniform on `(β, C_B)`-Frostman `B`) over a
characteristic-`p` field `F` (`2 ≤ p`) and small doubling
`H[X + c * Y] - H[X] ≤ η * 2^(-⌈2 / η⌉) * log |TruncPoly F m|` for all `c ∈ C'`,
invokes `madiman_greedy_subgroup_sum` and `subcritical_abc_subspace_avoiding_engine` to extract
a subgroup `H ≤ TruncPoly F m` and `d ∈ B - B` (`polyVal d ≤ r₀`) whose pullback `V_d` has small
size and large intersection with `C'`. -/
theorem subcritical_abc_subspace_avoiding_engine_of_madiman
    {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p m r₀ : ℕ} [Field F] [Fintype F] [CharP F p]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (hp : 2 ≤ p) (hr₀ : r₀ ≤ m)
    (B C' : Finset (TruncPoly F m)) (hB : B.Nonempty) (hC' : C'.Nonempty)
    {X Y : Ω → TruncPoly F m} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y μ) (hY_unif : IsUniform (B : Set (TruncPoly F m)) Y μ)
    {β C_B η τ : ℝ} (hη0 : 0 < η) (hτ0 : 0 < τ)
    (hadd : ∀ c ∈ C',
      H[X + (fun y => c * y) ∘ Y ; μ] - H[X ; μ] ≤
        η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ)) *
          Real.log (Nat.card (TruncPoly F m) : ℝ))
    (hB_frost : ∀ b₀ ∈ B,
      ((B.filter (fun b => r₀ < polyVal (b - b₀))).card : ℝ) ≤
        C_B * (Fintype.card F : ℝ) ^ (-β * (r₀ : ℝ)) * (B.card : ℝ))
    (hTail : C_B * (Fintype.card F : ℝ) ^ (-β * (r₀ : ℝ)) ≤
      (1 / 2) * (Fintype.card F : ℝ) ^ (-(2 * (64 * (p : ℝ) ^ 3) * η + τ) * (m : ℝ))) :
    ∃ (H : AddSubgroup (TruncPoly F m)) (d : TruncPoly F m),
      d ∈ B - B ∧
      polyVal d ≤ r₀ ∧
      Real.log (Nat.card H : ℝ) ≤
        H[X ; μ] + (Nat.floor (1 / τ) : ℝ) * (1 + 2 * (64 * (p : ℝ) ^ 3)) * η *
          ((m : ℝ) * Real.log (Fintype.card F : ℝ)) ∧
      (Nat.card (mulPullbackSubgroup H d) : ℝ) ≤
        (Fintype.card F : ℝ) ^ r₀ * (Nat.card H : ℝ) ∧
      (1 / 2) * (Fintype.card F : ℝ) ^ (-(2 * (64 * (p : ℝ) ^ 3) * η + τ) * (m : ℝ)) *
          (C'.card : ℝ) ≤
        ((C'.filter (fun c => c ∈ mulPullbackSubgroup H d)).card : ℝ) := by
  have htorsion : ∀ x : TruncPoly F m, p • x = 0 := fun x => by
    ext k
    change p • x.coeff k = 0
    rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  let φ : TruncPoly F m → (TruncPoly F m →+ TruncPoly F m) := AddMonoidHom.mulLeft
  have hadd' : ∀ c ∈ C',
      H[X + (φ c) ∘ Y ; μ] - H[X ; μ] ≤
        η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ)) *
          Real.log (Nat.card (TruncPoly F m) : ℝ) := hadd
  obtain ⟨H, jStar, _, _, _, _, _, _, _, hjStar, _, hH_log, hH_quot⟩ :=
    LowerTriangularDigitEntropy.madiman_greedy_subgroup_sum
      (μ := μ) hp htorsion hX hY hind C' φ hη0 hτ0 hadd'
  have hlogG : Real.log (Nat.card (TruncPoly F m) : ℝ) =
      (m : ℝ) * Real.log (Fintype.card F : ℝ) := by
    rw [Nat.card_eq_fintype_card, TruncPoly.card_truncPoly, Nat.cast_pow, Real.log_pow]
  have hH_ent : ∀ c ∈ C',
      H[(QuotientAddGroup.mk' H) ∘ (fun y => c * y) ∘ Y ; μ] ≤
        (2 * (64 * (p : ℝ) ^ 3) * η + τ) * (m : ℝ) * Real.log (Fintype.card F : ℝ) := by
    intro c hc
    have hq := hH_quot c hc
    rw [hlogG] at hq
    change H[(QuotientAddGroup.mk' H) ∘ (fun y => c * y) ∘ Y ; μ] ≤ _ at hq
    have hEq : (2 * (64 * (p : ℝ) ^ 3) * η + τ) * ((m : ℝ) * Real.log (Fintype.card F : ℝ)) =
        (2 * (64 * (p : ℝ) ^ 3) * η + τ) * (m : ℝ) * Real.log (Fintype.card F : ℝ) := by ring
    linarith only [hq, hEq]
  obtain ⟨d, hdB, hdVal, hVd_card, hVd_hit⟩ :=
    subcritical_abc_subspace_avoiding_engine hr₀ B C' hB hC' hY hY_unif H hB_frost hTail hH_ent
  refine ⟨H, d, hdB, hdVal, ?_, hVd_card, hVd_hit⟩
  rw [hlogG] at hH_log
  have hjStar_r : (jStar : ℝ) ≤ (Nat.floor (1 / τ) : ℝ) := Nat.cast_le.mpr hjStar
  have hlogF_nn : 0 ≤ Real.log (Fintype.card F : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hcoeff_nn : 0 ≤ (1 + 2 * (64 * (p : ℝ) ^ 3)) * η *
      ((m : ℝ) * Real.log (Fintype.card F : ℝ)) := by positivity
  have hmul : (jStar : ℝ) * ((1 + 2 * (64 * (p : ℝ) ^ 3)) * η *
        ((m : ℝ) * Real.log (Fintype.card F : ℝ))) ≤
      (Nat.floor (1 / τ) : ℝ) * ((1 + 2 * (64 * (p : ℝ) ^ 3)) * η *
        ((m : ℝ) * Real.log (Fintype.card F : ℝ))) :=
    mul_le_mul_of_nonneg_right hjStar_r hcoeff_nn
  linarith only [hH_log, hmul]

/-- Helper transferring uniform quotient-entropy bounds `H[π_H(c * Y)] ≤ ε' * m * log |F|` on `C'`
to `f`-tuple basis-rotation entropy sums `∑ k : Fin f, H[π_H(t^j * u_k * Y)] ≤ 2 * f * ε' * m * log |F|`
for every `j ∈ J` whose `f` spanning differences `c₁ k - c₂ k = t^j * u_k` lie in `C'`. -/
private lemma jfull_rot_entropy_le_of_quotient_entropy
    {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f m : ℕ} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (H : AddSubgroup (TruncPoly F m))
    {Y : Ω → TruncPoly F m} (hY : Measurable Y)
    {C' : Finset (TruncPoly F m)} {J : Finset ℕ} {ε' : ℝ}
    (hH_ent : ∀ c ∈ C',
      H[(QuotientAddGroup.mk' H) ∘ (fun y => c * y) ∘ Y ; μ] ≤
        ε' * (m : ℝ) * Real.log (Fintype.card F : ℝ))
    (hJ_full : ∀ j ∈ J, ∀ hj : j < m,
      ∃ (c₁ c₂ : Fin f → TruncPoly F m) (u : Fin f → (TruncPoly F m)ˣ),
        (∀ k : Fin f, c₁ k ∈ C' ∧ c₂ k ∈ C' ∧ c₁ k - c₂ k = tPow j * (u k).val) ∧
        Submodule.span (ZMod p)
          (Set.range (fun k : Fin f => (u k).val.coeff ⟨0, by omega⟩)) = ⊤) :
    ∀ j ∈ J, ∀ hj : j < m,
      ∃ u : Fin f → (TruncPoly F m)ˣ,
        Submodule.span (ZMod p)
          (Set.range (fun k : Fin f => (u k).val.coeff ⟨0, by omega⟩)) = ⊤ ∧
        ∑ k : Fin f,
          H[(QuotientAddGroup.mk' H) ∘ (fun y => tPow j * (u k).val * y) ∘ Y ; μ] ≤
            (2 * (f : ℝ) * ε') * (m : ℝ) * Real.log (Fintype.card F : ℝ) := by
  classical
  intro j hj hj_lt
  obtain ⟨c₁, c₂, u, hc_spec, hspan⟩ := hJ_full j hj hj_lt
  refine ⟨u, hspan, ?_⟩
  have hterm : ∀ k : Fin f,
      H[(QuotientAddGroup.mk' H) ∘ (fun y => tPow j * (u k).val * y) ∘ Y ; μ] ≤
        2 * (ε' * (m : ℝ) * Real.log (Fintype.card F : ℝ)) := by
    intro k
    rcases hc_spec k with ⟨hc1, hc2, hdiff⟩
    let Z₁ : Ω → TruncPoly F m ⧸ H := (QuotientAddGroup.mk' H) ∘ (fun y => c₁ k * y) ∘ Y
    let Z₂ : Ω → TruncPoly F m ⧸ H := (QuotientAddGroup.mk' H) ∘ (fun y => c₂ k * y) ∘ Y
    have hZ₁ : Measurable Z₁ := measurable_of_countable _ |>.comp ((measurable_of_countable _).comp hY)
    have hZ₂ : Measurable Z₂ := measurable_of_countable _ |>.comp ((measurable_of_countable _).comp hY)
    have hcomp :
        (QuotientAddGroup.mk' H) ∘ (fun y => tPow j * (u k).val * y) ∘ Y =
          (fun p : (TruncPoly F m ⧸ H) × (TruncPoly F m ⧸ H) => p.1 - p.2) ∘
            (fun ω => (Z₁ ω, Z₂ ω)) := by
      funext ω
      simp only [Function.comp_apply, Z₁, Z₂, ← hdiff, sub_mul, map_sub]
    rw [hcomp]
    have h1 := entropy_comp_le μ (hZ₁.prodMk hZ₂)
      (fun p : (TruncPoly F m ⧸ H) × (TruncPoly F m ⧸ H) => p.1 - p.2)
    have h2 := entropy_pair_le_add hZ₁ hZ₂ μ
    have hc1_ub := hH_ent (c₁ k) hc1
    have hc2_ub := hH_ent (c₂ k) hc2
    linarith only [h1, h2, hc1_ub, hc2_ub]
  calc
    ∑ k : Fin f, H[(QuotientAddGroup.mk' H) ∘ (fun y => tPow j * (u k).val * y) ∘ Y ; μ]
      ≤ ∑ _k : Fin f, (2 * (ε' * (m : ℝ) * Real.log (Fintype.card F : ℝ))) :=
          Finset.sum_le_sum fun k _ => hterm k
    _ = (f : ℝ) * (2 * (ε' * (m : ℝ) * Real.log (Fintype.card F : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (2 * (f : ℝ) * ε') * (m : ℝ) * Real.log (Fintype.card F : ℝ) := by ring

open Classical in
/-- **End-to-End Wrapper Wiring `madiman_greedy_subgroup_sum` directly to `(U1)` Macro-Toric Engine**:
Starts directly from independent `X, Y : Ω → TruncPoly F m`, small additive doubling
`H[X + c * Y] - H[X] ≤ η * 2^(-⌈2 / η⌉) * log |TruncPoly F m|` for all `c ∈ C'`,
full-residue-spanning differences `J ⊆ J_full(C')`, raw prefix digit entropy `hY_pref`, and
macro-toric cell covering `hcover`; invokes `madiman_greedy_subgroup_sum`, transfers quotient
entropies to `f`-tuple basis-rotation bounds (`εRot = 2 * f * (2 * 64 p^3 η + τ)`), and calls
`subcritical_abc_macro_toric_engine_of_basis_rotation` to derive `False`. -/
theorem subcritical_abc_macro_toric_engine_of_madiman
    {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f m N pT L' : ℕ} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (hp : 2 ≤ p) (hF : 1 < Fintype.card F) (hm : 0 < m) (hN : 0 < N)
    [NeZero pT] (hpT : pT = 1 ∨ pT.Prime)
    {X Y : Ω → TruncPoly F m} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y μ)
    (C' : Finset (TruncPoly F m)) {J E_omit : Finset ℕ} (hJ : J ⊆ Finset.range m)
    (cell : ℕ → ZMod pT → Finset ℕ)
    (hcell_sub : ∀ x < N, ∀ r : ZMod pT, cell x r ⊆ Finset.range m)
    (hcell_disj : ∀ x₁ < N, ∀ r₁ : ZMod pT, ∀ x₂ < N, ∀ r₂ : ZMod pT,
      (x₁, r₁) ≠ (x₂, r₂) → Disjoint (cell x₁ r₁) (cell x₂ r₂))
    {α β γ Δ η τ ηCell εBd εCov τBad εF Ev : ℝ}
    (hη0 : 0 < η) (hτ0 : 0 < τ)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hgap : (3 / 4) * Δ ≤ min 1 ((β - Δ / 4) + γ) - α)
    (hβ' : Δ / 32 < β - Δ / 4) (hβ_le1 : β ≤ 1) (hγ : Δ / 32 < γ)
    (hηCell0 : 0 ≤ ηCell) (hεBd0 : 0 ≤ εBd) (hεCov0 : 0 ≤ εCov) (hεF0 : 0 ≤ εF)
    (hloss : ηCell + εBd + εCov ≤ Δ / 32)
    (hN_large : 32 / Δ ≤ (N : ℝ))
    (hpT_large : (if pT = 1 then (0 : ℝ) else 1 / (pT : ℝ)) ≤ Δ / 64)
    (hτBad_pos : 0 < τBad)
    (hτBad : τBad ≤ εCov * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))))
    (hEu_budget :
      2 * ηCell + εF +
        ((2 * (f : ℝ) * (2 * (64 * (p : ℝ) ^ 3) * η + τ)) / (Δ / 4)) * (m : ℝ) / τBad ≤
        Δ ^ 2 / 1024)
    (hEv0 : 0 ≤ Ev) (hEv : Ev ≤ Δ ^ 2 / 1024)
    (hL'_mul : N * L' ≤ m)
    (hL'_lb : (1 - ηCell) * ((m : ℝ) / (N : ℝ)) ≤ (L' : ℝ))
    (hcell_cover_prefix : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      Finset.range (k * L') ⊆ (Finset.range k).biUnion (fun x =>
        (Finset.univ : Finset (ZMod pT)).biUnion (fun r => cell x r)))
    (hcell_lb : ∀ x < N, ∀ r : ZMod pT,
      (1 - ηCell) * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))) ≤ ((cell x r).card : ℝ))
    (hcell_ub : ∀ x < N, ∀ r : ZMod pT,
      ((cell x r).card : ℝ) ≤ (1 + ηCell) * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))))
    (hE_omit : (E_omit.card : ℝ) ≤ εBd * ((m : ℝ) / ((N : ℝ) * (pT : ℝ))))
    (hX_ub : H[X ; μ] + (Nat.floor (1 / τ) : ℝ) * (1 + 2 * (64 * (p : ℝ) ^ 3)) * η *
        ((m : ℝ) * Real.log (Fintype.card F : ℝ)) ≤
      (α + Δ / 8) * (m : ℝ) * Real.log (Fintype.card F : ℝ))
    (hadd : ∀ c ∈ C',
      H[X + (fun y => c * y) ∘ Y ; μ] - H[X ; μ] ≤
        η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ)) *
          Real.log (Nat.card (TruncPoly F m) : ℝ))
    (hY_pref : ∀ k : ℕ, k ≤ m →
      (β * (k : ℝ) - εF * (m : ℝ)) * Real.log (Fintype.card F : ℝ) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 < k),
          LowerTriangularDigitEntropy.digitEntropy Y μ i)
    (hJ_full : ∀ j ∈ J, ∀ hj : j < m,
      ∃ (c₁ c₂ : Fin f → TruncPoly F m) (u : Fin f → (TruncPoly F m)ˣ),
        (∀ k : Fin f, c₁ k ∈ C' ∧ c₂ k ∈ C' ∧ c₁ k - c₂ k = tPow j * (u k).val) ∧
        Submodule.span (ZMod p)
          (Set.range (fun k : Fin f => (u k).val.coeff ⟨0, by omega⟩)) = ⊤)
    (V : ℕ → Finset (ZMod pT))
    (hpref_v : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      γ * (k : ℝ) - Ev * (N : ℝ) ≤
        ∑ y ∈ Finset.range k, (((V y).card : ℝ) / (pT : ℝ)))
    (hcover : ∀ x < N, ∀ y < N, ∀ Z < N, Z + 1 < N →
      (x + y = Z ∨ x + y + 1 = Z) →
      ∀ r : ZMod pT, ∀ s ∈ V y, ∀ i ∈ cell x r,
        ∀ t ∈ cell (Z + 1) (r + s + 1), ∃ j ∈ J ∪ E_omit, i + j = t) :
    False := by
  have htorsion : ∀ x : TruncPoly F m, p • x = 0 := fun x => by
    ext k
    change p • x.coeff k = 0
    rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  let φ : TruncPoly F m → (TruncPoly F m →+ TruncPoly F m) := AddMonoidHom.mulLeft
  obtain ⟨H, jStar, _, _, _, _, _, _, _, hjStar, _, hH_log, hH_quot⟩ :=
    LowerTriangularDigitEntropy.madiman_greedy_subgroup_sum
      (μ := μ) hp htorsion hX hY hind C' φ hη0 hτ0 hadd
  have hlogG : Real.log (Nat.card (TruncPoly F m) : ℝ) =
      (m : ℝ) * Real.log (Fintype.card F : ℝ) := by
    rw [Nat.card_eq_fintype_card, TruncPoly.card_truncPoly, Nat.cast_pow, Real.log_pow]
  have hH_ub : Real.log (Nat.card H : ℝ) ≤
      (α + Δ / 8) * (m : ℝ) * Real.log (Fintype.card F : ℝ) := by
    rw [hlogG] at hH_log
    have hjStar_r : (jStar : ℝ) ≤ (Nat.floor (1 / τ) : ℝ) := Nat.cast_le.mpr hjStar
    have hlogF_nn : 0 ≤ Real.log (Fintype.card F : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hcoeff_nn : 0 ≤ (1 + 2 * (64 * (p : ℝ) ^ 3)) * η *
        ((m : ℝ) * Real.log (Fintype.card F : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hjStar_r hcoeff_nn
    linarith only [hH_log, hmul, hX_ub]
  have hH_ent : ∀ c ∈ C',
      H[(QuotientAddGroup.mk' H) ∘ (fun y => c * y) ∘ Y ; μ] ≤
        (2 * (64 * (p : ℝ) ^ 3) * η + τ) * (m : ℝ) * Real.log (Fintype.card F : ℝ) := by
    intro c hc
    have hq := hH_quot c hc
    rw [hlogG] at hq
    change H[(QuotientAddGroup.mk' H) ∘ (fun y => c * y) ∘ Y ; μ] ≤ _ at hq
    have hEq : (2 * (64 * (p : ℝ) ^ 3) * η + τ) * ((m : ℝ) * Real.log (Fintype.card F : ℝ)) =
        (2 * (64 * (p : ℝ) ^ 3) * η + τ) * (m : ℝ) * Real.log (Fintype.card F : ℝ) := by ring
    linarith only [hq, hEq]
  have hJ_rot := jfull_rot_entropy_le_of_quotient_entropy H hY hH_ent hJ_full
  have hεRot_nn : 0 ≤ 2 * (f : ℝ) * (2 * (64 * (p : ℝ) ^ 3) * η + τ) := by positivity
  exact subcritical_abc_macro_toric_engine_of_basis_rotation hF hm hN hpT H hY hJ cell
    hcell_sub hcell_disj hΔ hΔ1 hgap hβ' hβ_le1 hγ hηCell0 hεBd0 hεCov0 hεF0 hεRot_nn
    hloss hN_large hpT_large hτBad_pos hτBad hEu_budget hEv0 hEv hL'_mul hL'_lb
    hcell_cover_prefix hcell_lb hcell_ub hE_omit hH_ub hY_pref hJ_rot V hpref_v hcover

open Classical in
/-- **End-to-End Wrapper Wiring `madiman_greedy_subgroup_sum` directly to `(U2)` Fourier-Uniform Engine**:
Starts directly from independent `X, Y : Ω → TruncPoly F m`, small additive doubling on `C'`,
full-residue-spanning differences `J ⊆ J_full(C')`, raw Frostman prefix entropy `hY_pref`, and
1D centered DFT uniformity `hUnif`; invokes `madiman_greedy_subgroup_sum` and
`subcritical_abc_fourier_uniform_engine_of_basis_rotation` to derive `False`. -/
theorem subcritical_abc_fourier_uniform_engine_of_madiman
    {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f m : ℕ} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (hp : 2 ≤ p) (hF : 1 < Fintype.card F) (hm : 0 < m) [NeZero (2 * m)]
    {X Y : Ω → TruncPoly F m} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y μ)
    (C' : Finset (TruncPoly F m)) {J : Finset ℕ} (hJ : J ⊆ Finset.range m)
    {α β γ M η τ εF : ℝ}
    (hη0 : 0 < η) (hτ0 : 0 < τ)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hγ_sub : 0 < γ - εF) (hM0 : 0 ≤ M)
    (hJ_card : (γ - εF) * (m : ℝ) ≤ (J.card : ℝ))
    (hX_ub : H[X ; μ] + (Nat.floor (1 / τ) : ℝ) * (1 + 2 * (64 * (p : ℝ) ^ 3)) * η *
        ((m : ℝ) * Real.log (Fintype.card F : ℝ)) ≤
      (α + (1 - α) / 4) * (m : ℝ) * Real.log (Fintype.card F : ℝ))
    (hadd : ∀ c ∈ C',
      H[X + (fun y => c * y) ∘ Y ; μ] - H[X ; μ] ≤
        η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ)) *
          Real.log (Nat.card (TruncPoly F m) : ℝ))
    (hY_pref : ∀ k : ℕ, k ≤ m →
      (β * (k : ℝ) - εF * (m : ℝ)) * Real.log (Fintype.card F : ℝ) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.1 < k),
          LowerTriangularDigitEntropy.digitEntropy Y μ i)
    (hJ_full : ∀ j ∈ J, ∀ hj : j < m,
      ∃ (c₁ c₂ : Fin f → TruncPoly F m) (u : Fin f → (TruncPoly F m)ˣ),
        (∀ k : Fin f, c₁ k ∈ C' ∧ c₂ k ∈ C' ∧ c₁ k - c₂ k = tPow j * (u k).val) ∧
        Submodule.span (ZMod p)
          (Set.range (fun k : Fin f => (u k).val.coeff ⟨0, by omega⟩)) = ⊤)
    (hUnif : ∀ ξ : ZMod (2 * m),
      ‖dft2m m (fun y =>
        if y.val < m then
          (((if y.val ∈ J then (1 : ℝ) else 0) - (J.card : ℝ) / (m : ℝ)) : ℂ)
        else 0) ξ‖ ≤ M)
    (hcontra_budget :
      ((2 * (f : ℝ) * (2 * (64 * (p : ℝ) ^ 3) * η + τ)) / (β / 2)) * (m : ℝ) ^ 2 +
        M * (m : ℝ) + (3 / 8) * (γ - εF) * (1 - α) * εF * (m : ℝ) ^ 2 <
        (9 / 64) * (γ - εF) * (β / 2) * (1 - α) ^ 2 * (m : ℝ) ^ 2) :
    False := by
  have htorsion : ∀ x : TruncPoly F m, p • x = 0 := fun x => by
    ext k
    change p • x.coeff k = 0
    rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  let φ : TruncPoly F m → (TruncPoly F m →+ TruncPoly F m) := AddMonoidHom.mulLeft
  obtain ⟨H, jStar, _, _, _, _, _, _, _, hjStar, _, hH_log, hH_quot⟩ :=
    LowerTriangularDigitEntropy.madiman_greedy_subgroup_sum
      (μ := μ) hp htorsion hX hY hind C' φ hη0 hτ0 hadd
  have hlogG : Real.log (Nat.card (TruncPoly F m) : ℝ) =
      (m : ℝ) * Real.log (Fintype.card F : ℝ) := by
    rw [Nat.card_eq_fintype_card, TruncPoly.card_truncPoly, Nat.cast_pow, Real.log_pow]
  have hH_ub : Real.log (Nat.card H : ℝ) ≤
      (α + (1 - α) / 4) * (m : ℝ) * Real.log (Fintype.card F : ℝ) := by
    rw [hlogG] at hH_log
    have hjStar_r : (jStar : ℝ) ≤ (Nat.floor (1 / τ) : ℝ) := Nat.cast_le.mpr hjStar
    have hlogF_nn : 0 ≤ Real.log (Fintype.card F : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hcoeff_nn : 0 ≤ (1 + 2 * (64 * (p : ℝ) ^ 3)) * η *
        ((m : ℝ) * Real.log (Fintype.card F : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hjStar_r hcoeff_nn
    linarith only [hH_log, hmul, hX_ub]
  have hH_ent : ∀ c ∈ C',
      H[(QuotientAddGroup.mk' H) ∘ (fun y => c * y) ∘ Y ; μ] ≤
        (2 * (64 * (p : ℝ) ^ 3) * η + τ) * (m : ℝ) * Real.log (Fintype.card F : ℝ) := by
    intro c hc
    have hq := hH_quot c hc
    rw [hlogG] at hq
    change H[(QuotientAddGroup.mk' H) ∘ (fun y => c * y) ∘ Y ; μ] ≤ _ at hq
    have hEq : (2 * (64 * (p : ℝ) ^ 3) * η + τ) * ((m : ℝ) * Real.log (Fintype.card F : ℝ)) =
        (2 * (64 * (p : ℝ) ^ 3) * η + τ) * (m : ℝ) * Real.log (Fintype.card F : ℝ) := by ring
    linarith only [hq, hEq]
  have hJ_rot := jfull_rot_entropy_le_of_quotient_entropy H hY hH_ent hJ_full
  have hεRot_nn : 0 ≤ 2 * (f : ℝ) * (2 * (64 * (p : ℝ) ^ 3) * η + τ) := by positivity
  exact subcritical_abc_fourier_uniform_engine_of_basis_rotation hF hm H hY hJ
    hα0 hα1 hβ hγ_sub hM0 hεRot_nn hJ_card hH_ub hY_pref hJ_rot hUnif hcontra_budget

end SubspaceAvoidingEngine

end CharpRadialABC.SubcriticalABCEngines
