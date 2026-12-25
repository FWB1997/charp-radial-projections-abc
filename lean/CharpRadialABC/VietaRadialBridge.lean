module

public import CharpProjections.BourgainProjection
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Multiplicative Graph BSG, Vieta Symmetric-Polynomial Bridge, and Radial Bourgain Core

This module formalizes the core radial-projection reduction engine over `TruncPoly F m`:
1. **Four-Tuple Fubini Extraction (`four_tuple_fubini_extraction`)**:
   4th-moment Hölder inequality + reverse Markov extracting a non-bad triple `(x₁, x₂, x₃)`
   and a dense subset `A'_bad ⊆ A_bad` with uniform quadruple-intersection density.
2. **Multiplicative Graph BSG + Plünnecke–Ruzsa Product Bound
   (`multiplicative_graph_bsg_pluennecke_product_bound`)**:
   Wires `CharpProjections.graph_bsg_dense_sumset` (on `Additive G`) with Plünnecke–Ruzsa to turn
   a dense bipartite graph `E ⊆ U ×ˢ V` with small restricted quotient set `S_E` into a dense
   subset `U' ⊆ U` with an explicit unrestricted product-set upper bound `|U' * U'|`.
3. **Vieta Symmetric-Polynomial Bridge (`vietaMap`, `vieta_projDir_identity`,
   `vieta_quad_root_dichotomy`, `vieta_fiber_card_le`, `vieta_image_frostman2D`)**:
   Exact projection identity `projDir a (vietaMap u₁ u₂) = (u₁ - a) * (u₂ - a) - a^2`,
   all-characteristic quadratic root dichotomy, fiber bound, and 2D Frostman preservation with
   the exact fixed `4 * κ_B + 1` small-scale exponent.
4. **Quotient Twisted-Tree Depth Lift (`tree_covering_depth_lift`)**:
   Exact `q ^ (L - L'')` covering bound lifting depth-`L''` quotient twisted trees to depth `L`.
5. **Vieta Radial Bourgain Core Contradiction (`vieta_radial_bourgain_core_contradiction`)**:
   End-to-end Tier 1 contradiction wiring `CharpProjections.discretized_bourgain_projection_compact_box`
   with the multiplicative BSG + Plünnecke–Ruzsa + Vieta pipeline.
6. **Deterministic Sub-Half Families (`cantor_parabola_radial_eq_add`,
   `cantor_parabola_tube_nonconcentration`, `cantor_parabola_proj_tree_avoidance`,
   `cantor_product_slice_proj_tree_avoidance`)**:
   Cantor parabola radial factorization, quadratic tube non-concentration, and projective
   cross-ratio tree avoidance for both the Cantor parabola and product slices.
-/

@[expose] public section

open scoped BigOperators Pointwise
open Finset CharpSumProduct CharpProjections

namespace CharpRadialABC.VietaRadialBridge

/-! ## Section 1: Four-Tuple Fubini Extraction -/

section FourTupleFubini

/-- Elementary 4th-moment Hölder inequality on a finset:
`(∑ x ∈ s, f x) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ x ∈ s, (f x) ^ 4` for `f ≥ 0`. -/
private lemma sum_pow_four_le {β : Type*} (s : Finset β) (f : β → ℝ)
    (hf : ∀ y ∈ s, 0 ≤ f y) :
    (∑ y ∈ s, f y) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ y ∈ s, (f y) ^ 4 := by
  have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun y => (f y) ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs1 hcs2
  have hS1_nn : 0 ≤ ∑ y ∈ s, f y := Finset.sum_nonneg hf
  have hS2_nn : 0 ≤ ∑ y ∈ s, (f y) ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg (f y)
  have hstep1 : (∑ y ∈ s, f y) ^ 4 ≤ ((s.card : ℝ) * ∑ y ∈ s, (f y) ^ 2) ^ 2 := by
    have hpow := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    simpa [← pow_mul] using hpow
  have hstep2 : ∑ y ∈ s, ((f y) ^ 2) ^ 2 = ∑ y ∈ s, (f y) ^ 4 :=
    Finset.sum_congr rfl fun y _ => by ring
  rw [hstep2] at hcs2
  calc
    (∑ y ∈ s, f y) ^ 4 ≤ ((s.card : ℝ) * ∑ y ∈ s, (f y) ^ 2) ^ 2 := hstep1
    _ = (s.card : ℝ) ^ 2 * (∑ y ∈ s, (f y) ^ 2) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ y ∈ s, (f y) ^ 4) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    _ = (s.card : ℝ) ^ 3 * ∑ y ∈ s, (f y) ^ 4 := by ring

/-- **Four-Tuple Fubini Extraction**:
Given nonempty finite sets `A_bad` and `B`, a family `B_of x ⊆ B` with `|B_of x| ≥ δ_B |B|`
for every `x ∈ A_bad`, and a bad-triple set `bad3 ⊆ A_bad × A_bad × A_bad` satisfying
`|bad3| ≤ (1 / 2) * δ_B ^ 4 * |A_bad| ^ 3`, there exist a non-bad triple `(x₁, x₂, x₃)`
and a dense subset `A'_bad ⊆ A_bad` with `|A'_bad| ≥ (1 / 4) * δ_B ^ 4 * |A_bad|` such that
`|B_of x₁ ∩ B_of x₂ ∩ B_of x₃ ∩ B_of x| ≥ (1 / 4) * δ_B ^ 4 * |B|` for every `x ∈ A'_bad`. -/
theorem four_tuple_fubini_extraction
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A_bad : Finset α} {B : Finset β}
    (hA : A_bad.Nonempty) (hB : B.Nonempty)
    (B_of : α → Finset β) {δ_B : ℝ} (hδ_pos : 0 < δ_B)
    (hB_of : ∀ x ∈ A_bad, B_of x ⊆ B ∧ δ_B * (B.card : ℝ) ≤ ((B_of x).card : ℝ))
    (bad3 : Finset (α × α × α))
    (hbad3_card : (bad3.card : ℝ) ≤ (1 / 2) * δ_B ^ 4 * (A_bad.card : ℝ) ^ 3) :
    ∃ (x₁ x₂ x₃ : α) (A'_bad : Finset α),
      x₁ ∈ A_bad ∧ x₂ ∈ A_bad ∧ x₃ ∈ A_bad ∧ (x₁, x₂, x₃) ∉ bad3 ∧
      A'_bad ⊆ A_bad ∧
      (1 / 4) * δ_B ^ 4 * (A_bad.card : ℝ) ≤ (A'_bad.card : ℝ) ∧
      ∀ x ∈ A'_bad,
        (1 / 4) * δ_B ^ 4 * (B.card : ℝ) ≤
          ((((B_of x₁ ∩ B_of x₂) ∩ B_of x₃) ∩ B_of x).card : ℝ) := by
  classical
  have hA_pos : (0 : ℝ) < (A_bad.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  let deg : β → ℝ := fun y => ((A_bad.filter (fun x => y ∈ B_of x)).card : ℝ)
  have hsum1 : δ_B * (A_bad.card : ℝ) * (B.card : ℝ) ≤ ∑ y ∈ B, deg y := by
    have hswap : ∑ y ∈ B, (A_bad.filter (fun x => y ∈ B_of x)).card =
        ∑ x ∈ A_bad, (B_of x).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hEq : B.filter (fun y => y ∈ B_of x) = B_of x := by
        ext y
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hy => (hB_of x hx).1 hy
      rw [← Finset.card_filter, hEq]
    have hswap_r : ∑ y ∈ B, ((A_bad.filter (fun x => y ∈ B_of x)).card : ℝ) =
        ∑ x ∈ A_bad, ((B_of x).card : ℝ) := by
      exact_mod_cast hswap
    have hdeg_r : ∑ y ∈ B, deg y = ∑ x ∈ A_bad, ((B_of x).card : ℝ) := by
      simpa [deg] using hswap_r
    rw [hdeg_r]
    calc
      δ_B * (A_bad.card : ℝ) * (B.card : ℝ)
          = ∑ _x ∈ A_bad, δ_B * (B.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ A_bad, ((B_of x).card : ℝ) :=
            Finset.sum_le_sum fun x hx => (hB_of x hx).2
  have hsum4 : δ_B ^ 4 * (A_bad.card : ℝ) ^ 4 * (B.card : ℝ) ≤ ∑ y ∈ B, (deg y) ^ 4 := by
    have hholder := sum_pow_four_le B deg (fun _ _ => Nat.cast_nonneg _)
    have hpow := pow_le_pow_left₀ (by positivity) hsum1 4
    have hcomb : (B.card : ℝ) ^ 3 * (δ_B ^ 4 * (A_bad.card : ℝ) ^ 4 * (B.card : ℝ)) ≤
        (B.card : ℝ) ^ 3 * ∑ y ∈ B, (deg y) ^ 4 := by
      have hrew : (B.card : ℝ) ^ 3 * (δ_B ^ 4 * (A_bad.card : ℝ) ^ 4 * (B.card : ℝ)) =
          (δ_B * (A_bad.card : ℝ) * (B.card : ℝ)) ^ 4 := by ring
      linarith only [hholder, hpow, hrew]
    exact le_of_mul_le_mul_left hcomb (pow_pos hB_pos 3)
  let W : α × α × α → ℝ := fun t =>
    ∑ x ∈ A_bad, ((((B_of t.1 ∩ B_of t.2.1) ∩ B_of t.2.2) ∩ B_of x).card : ℝ)
  set triples : Finset (α × α × α) := A_bad ×ˢ (A_bad ×ˢ A_bad)
  have hquad_eq : ∑ y ∈ B, (deg y) ^ 4 = ∑ t ∈ triples, W t := by
    have hnat : ∑ y ∈ B, (A_bad.filter (fun x => y ∈ B_of x)).card ^ 4 =
        ∑ t ∈ triples, ∑ x ∈ A_bad,
          (((B_of t.1 ∩ B_of t.2.1) ∩ B_of t.2.2) ∩ B_of x).card := by
      have hpoint : ∀ y ∈ B, (A_bad.filter (fun x => y ∈ B_of x)).card ^ 4 =
          ∑ t ∈ triples, ∑ x ∈ A_bad,
            if y ∈ ((B_of t.1 ∩ B_of t.2.1) ∩ B_of t.2.2) ∩ B_of x then 1 else 0 := by
        intro y _
        set c := (A_bad.filter (fun x => y ∈ B_of x)).card
        have hc : ∑ x ∈ A_bad, (if y ∈ B_of x then 1 else 0) = c := by
          rw [← Finset.card_filter]
        calc
          c ^ 4 = c * (c * (c * c)) := by ring
          _ = (∑ x₁ ∈ A_bad, if y ∈ B_of x₁ then 1 else 0) *
                ((∑ x₂ ∈ A_bad, if y ∈ B_of x₂ then 1 else 0) *
                  ((∑ x₃ ∈ A_bad, if y ∈ B_of x₃ then 1 else 0) *
                    (∑ x ∈ A_bad, if y ∈ B_of x then 1 else 0))) := by rw [hc]
          _ = ∑ x₁ ∈ A_bad, ∑ x₂ ∈ A_bad, ∑ x₃ ∈ A_bad, ∑ x ∈ A_bad,
                if y ∈ ((B_of x₁ ∩ B_of x₂) ∩ B_of x₃) ∩ B_of x then 1 else 0 := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
                Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x _ => ?_
              by_cases h1 : y ∈ B_of x₁ <;> by_cases h2 : y ∈ B_of x₂ <;>
                by_cases h3 : y ∈ B_of x₃ <;> by_cases h4 : y ∈ B_of x <;>
                simp [h1, h2, h3, h4]
          _ = ∑ t ∈ triples, ∑ x ∈ A_bad,
                if y ∈ ((B_of t.1 ∩ B_of t.2.1) ∩ B_of t.2.2) ∩ B_of x then 1 else 0 := by
              simp only [triples, Finset.sum_product]
      rw [Finset.sum_congr rfl hpoint, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have ht1 : t.1 ∈ A_bad := (Finset.mem_product.mp ht).1
      have hsub : ((B_of t.1 ∩ B_of t.2.1) ∩ B_of t.2.2) ∩ B_of x ⊆ B := fun y hy =>
        (hB_of t.1 ht1).1 (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).1).1
      have hEq : B.filter (fun y => y ∈ ((B_of t.1 ∩ B_of t.2.1) ∩ B_of t.2.2) ∩ B_of x) =
          ((B_of t.1 ∩ B_of t.2.1) ∩ B_of t.2.2) ∩ B_of x := by
        ext y
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hy => hsub hy
      rw [← Finset.card_filter, hEq]
    have hreal : (∑ y ∈ B, ((A_bad.filter (fun x => y ∈ B_of x)).card : ℝ) ^ 4) =
        ∑ t ∈ triples, ∑ x ∈ A_bad,
          ((((B_of t.1 ∩ B_of t.2.1) ∩ B_of t.2.2) ∩ B_of x).card : ℝ) := by
      exact_mod_cast hnat
    simpa [deg, W] using hreal
  have hW_le : ∀ t ∈ triples, W t ≤ (A_bad.card : ℝ) * (B.card : ℝ) := by
    intro t ht
    have ht1 : t.1 ∈ A_bad := (Finset.mem_product.mp ht).1
    calc
      W t ≤ ∑ _x ∈ A_bad, (B.card : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hsub : ((B_of t.1 ∩ B_of t.2.1) ∩ B_of t.2.2) ∩ B_of x ⊆ B := fun y hy =>
              (hB_of t.1 ht1).1
                (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).1).1
            exact Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ = (A_bad.card : ℝ) * (B.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  set good3 : Finset (α × α × α) := triples \ bad3
  have hsplit : ∑ t ∈ triples, W t =
      ∑ t ∈ good3, W t + ∑ t ∈ triples ∩ bad3, W t := by
    have hdisj : Disjoint good3 (triples ∩ bad3) :=
      Finset.disjoint_left.mpr fun t ht1 ht2 =>
        (Finset.mem_sdiff.mp ht1).2 (Finset.mem_inter.mp ht2).2
    have hunion : good3 ∪ (triples ∩ bad3) = triples := by
      ext t; simp only [good3, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [← Finset.sum_union hdisj, hunion]
  have hbad_sum : ∑ t ∈ triples ∩ bad3, W t ≤
      (1 / 2) * δ_B ^ 4 * (A_bad.card : ℝ) ^ 4 * (B.card : ℝ) := by
    have hcard_le : ((triples ∩ bad3).card : ℝ) ≤ (bad3.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
    calc
      ∑ t ∈ triples ∩ bad3, W t
          ≤ ∑ _t ∈ triples ∩ bad3, (A_bad.card : ℝ) * (B.card : ℝ) :=
            Finset.sum_le_sum fun t ht => hW_le t (Finset.mem_inter.mp ht).1
      _ = ((triples ∩ bad3).card : ℝ) * ((A_bad.card : ℝ) * (B.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (bad3.card : ℝ) * ((A_bad.card : ℝ) * (B.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ ((1 / 2) * δ_B ^ 4 * (A_bad.card : ℝ) ^ 3) * ((A_bad.card : ℝ) * (B.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hbad3_card (by positivity)
      _ = (1 / 2) * δ_B ^ 4 * (A_bad.card : ℝ) ^ 4 * (B.card : ℝ) := by ring
  have hgood_sum : (1 / 2) * δ_B ^ 4 * (A_bad.card : ℝ) ^ 4 * (B.card : ℝ) ≤
      ∑ t ∈ good3, W t := by
    linarith only [hsum4, hquad_eq, hsplit, hbad_sum]
  have hgood_ne : good3.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hgood_sum
    have hpos : (0 : ℝ) < (1 / 2) * δ_B ^ 4 * (A_bad.card : ℝ) ^ 4 * (B.card : ℝ) := by
      positivity
    linarith only [hgood_sum, hpos]
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := Finset.exists_max_image good3 W hgood_ne
  have hgood_card_le : (good3.card : ℝ) ≤ (A_bad.card : ℝ) ^ 3 := by
    have h1 : good3.card ≤ triples.card := Finset.card_le_card Finset.sdiff_subset
    have h2 : triples.card = A_bad.card ^ 3 := by
      simp only [triples, Finset.card_product]; ring
    rw [h2] at h1
    exact_mod_cast h1
  have hWt₀_nn : 0 ≤ W t₀ := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hWt₀_ge : (1 / 2) * δ_B ^ 4 * (A_bad.card : ℝ) * (B.card : ℝ) ≤ W t₀ := by
    have hsum_le : ∑ t ∈ good3, W t ≤ (A_bad.card : ℝ) ^ 3 * W t₀ := by
      calc
        ∑ t ∈ good3, W t ≤ ∑ _t ∈ good3, W t₀ := Finset.sum_le_sum fun t ht => ht₀_max t ht
        _ = (good3.card : ℝ) * W t₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A_bad.card : ℝ) ^ 3 * W t₀ := mul_le_mul_of_nonneg_right hgood_card_le hWt₀_nn
    have hmul : (A_bad.card : ℝ) ^ 3 * ((1 / 2) * δ_B ^ 4 * (A_bad.card : ℝ) * (B.card : ℝ)) ≤
        (A_bad.card : ℝ) ^ 3 * W t₀ := by
      have hrew : (A_bad.card : ℝ) ^ 3 * ((1 / 2) * δ_B ^ 4 * (A_bad.card : ℝ) * (B.card : ℝ)) =
          (1 / 2) * δ_B ^ 4 * (A_bad.card : ℝ) ^ 4 * (B.card : ℝ) := by ring
      linarith only [hgood_sum, hsum_le, hrew]
    exact le_of_mul_le_mul_left hmul (pow_pos hA_pos 3)
  rcases Finset.mem_sdiff.mp ht₀_mem with ⟨ht₀_trip, ht₀_not_bad⟩
  rcases Finset.mem_product.mp ht₀_trip with ⟨hx₁, hx23⟩
  rcases Finset.mem_product.mp hx23 with ⟨hx₂, hx₃⟩
  let A'_bad : Finset α := A_bad.filter (fun x =>
    (1 / 4) * δ_B ^ 4 * (B.card : ℝ) ≤
      ((((B_of t₀.1 ∩ B_of t₀.2.1) ∩ B_of t₀.2.2) ∩ B_of x).card : ℝ))
  have hA'_sub : A'_bad ⊆ A_bad := Finset.filter_subset _ _
  have hA'_ge : (1 / 4) * δ_B ^ 4 * (A_bad.card : ℝ) ≤ (A'_bad.card : ℝ) := by
    let f : α → ℝ := fun x =>
      ((((B_of t₀.1 ∩ B_of t₀.2.1) ∩ B_of t₀.2.2) ∩ B_of x).card : ℝ)
    have hsplitA : W t₀ = ∑ x ∈ A'_bad, f x + ∑ x ∈ A_bad \ A'_bad, f x := by
      dsimp only [W, f]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA'_sub]
    have hhi : ∑ x ∈ A'_bad, f x ≤ (A'_bad.card : ℝ) * (B.card : ℝ) := by
      calc
        ∑ x ∈ A'_bad, f x ≤ ∑ _x ∈ A'_bad, (B.card : ℝ) := by
              refine Finset.sum_le_sum fun x _ => ?_
              have hsub : ((B_of t₀.1 ∩ B_of t₀.2.1) ∩ B_of t₀.2.2) ∩ B_of x ⊆ B := fun y hy =>
                (hB_of t₀.1 hx₁).1
                  (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).1).1
              exact Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ = (A'_bad.card : ℝ) * (B.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlo : ∑ x ∈ A_bad \ A'_bad, f x ≤
        (1 / 4) * δ_B ^ 4 * (A_bad.card : ℝ) * (B.card : ℝ) := by
      calc
        ∑ x ∈ A_bad \ A'_bad, f x
            ≤ ∑ _x ∈ A_bad \ A'_bad, (1 / 4) * δ_B ^ 4 * (B.card : ℝ) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hxA : x ∈ A_bad := (Finset.mem_sdiff.mp hx).1
              have hxnot : x ∉ A'_bad := (Finset.mem_sdiff.mp hx).2
              have hnot : ¬ (1 / 4) * δ_B ^ 4 * (B.card : ℝ) ≤ f x := fun hle =>
                hxnot (Finset.mem_filter.mpr ⟨hxA, hle⟩)
              exact (lt_of_not_ge hnot).le
        _ = ((A_bad \ A'_bad).card : ℝ) * ((1 / 4) * δ_B ^ 4 * (B.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A_bad.card : ℝ) * ((1 / 4) * δ_B ^ 4 * (B.card : ℝ)) := by
              have hs : ((A_bad \ A'_bad).card : ℝ) ≤ (A_bad.card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
              exact mul_le_mul_of_nonneg_right hs (by positivity)
        _ = (1 / 4) * δ_B ^ 4 * (A_bad.card : ℝ) * (B.card : ℝ) := by ring
    have hmul : ((1 / 4) * δ_B ^ 4 * (A_bad.card : ℝ)) * (B.card : ℝ) ≤
        (A'_bad.card : ℝ) * (B.card : ℝ) := by
      linarith only [hWt₀_ge, hsplitA, hhi, hlo]
    exact le_of_mul_le_mul_right hmul hB_pos
  exact ⟨t₀.1, t₀.2.1, t₀.2.2, A'_bad, hx₁, hx₂, hx₃, ht₀_not_bad, hA'_sub, hA'_ge,
    fun x hx => (Finset.mem_filter.mp hx).2⟩

end FourTupleFubini

/-! ## Section 2: Multiplicative Graph BSG + Plünnecke–Ruzsa Product Bound -/

section MultiplicativeGraphBSG

/-- **Multiplicative Graph BSG + Plünnecke–Ruzsa Product Bound**:
In any commutative group `G` (in particular `(TruncPoly F m)ˣ`), given nonempty finite sets
`U, V : Finset G` and a dense bipartite graph `E ⊆ U ×ˢ V` (`|E| ≥ δ |U| |V|`, `0 < δ ≤ 1`)
with restricted quotient set `S_E := E.image (fun p => p.2 * p.1⁻¹)`, there exists a nonempty
dense subset `U' ⊆ U` with `|U'| ≥ (3 * δ / 16) * |U|` and unrestricted product-set bound
`|U' * U'| ≤ (2^30 / δ^11) * (|S_E| / |U|)^6 * (|U| / |V|)^3 * |U|`. -/
theorem multiplicative_graph_bsg_pluennecke_product_bound
    {G : Type*} [CommGroup G] [DecidableEq G]
    {U V : Finset G} {E : Finset (G × G)}
    (hE_sub : E ⊆ U ×ˢ V)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hU : U.Nonempty) (hV : V.Nonempty)
    (hE : δ * (U.card : ℝ) * (V.card : ℝ) ≤ (E.card : ℝ)) :
    let S_E : Finset G := E.image (fun p => p.2 * p.1⁻¹)
    ∃ U' : Finset G,
      U' ⊆ U ∧ U'.Nonempty ∧
      (3 * δ / 16) * (U.card : ℝ) ≤ (U'.card : ℝ) ∧
      ((U' * U').card : ℝ) ≤
        ((2 : ℝ) ^ 30 / δ ^ 11) *
          ((S_E.card : ℝ) / (U.card : ℝ)) ^ 6 *
          ((U.card : ℝ) / (V.card : ℝ)) ^ 3 * (U.card : ℝ) := by
  classical
  intro S_E
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
  let fU : G → Additive G := fun u => Additive.ofMul u⁻¹
  let fV : G → Additive G := fun v => Additive.ofMul v
  have hfU_inj : Function.Injective fU := fun a b h =>
    inv_injective (Additive.ofMul.injective h)
  have hfV_inj : Function.Injective fV := Additive.ofMul.injective
  set A₁ : Finset (Additive G) := U.image fU
  set B₁ : Finset (Additive G) := V.image fV
  set H : Finset (Additive G × Additive G) := E.image (fun p => (fU p.1, fV p.2))
  have hA₁_card : A₁.card = U.card := Finset.card_image_of_injective U hfU_inj
  have hB₁_card : B₁.card = V.card := Finset.card_image_of_injective V hfV_inj
  have hH_inj : Function.Injective (fun p : G × G => (fU p.1, fV p.2)) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hfU_inj h.1) (hfV_inj h.2)
  have hH_card : H.card = E.card := Finset.card_image_of_injective E hH_inj
  have hH_sub : H ⊆ A₁ ×ˢ B₁ := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨u, v⟩, huv, rfl⟩
    rcases Finset.mem_product.mp (hE_sub huv) with ⟨hu, hv⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem fU hu, Finset.mem_image_of_mem fV hv⟩
  have hA₁_ne : A₁.Nonempty := hU.image fU
  have hB₁_ne : B₁.Nonempty := hV.image fV
  have hH_dense : δ * (A₁.card : ℝ) * (B₁.card : ℝ) ≤ (H.card : ℝ) := by
    simpa [hA₁_card, hB₁_card, hH_card] using hE
  obtain ⟨A', B', hA'_sub, hB'_sub, hA'_ne, hB'_ne, hA'_ge, hB'_ge, _, hsum_bd⟩ :=
    CharpProjections.graph_bsg_dense_sumset hH_sub hδ_pos hδ_le hA₁_ne hB₁_ne hH_dense
  have hSH_eq : H.image (fun p => p.1 + p.2) = S_E.image Additive.ofMul := by
    ext z
    simp only [H, S_E, Finset.mem_image]
    constructor
    · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨p.2 * p.1⁻¹, ⟨p, hp, rfl⟩, ?_⟩
      change Additive.ofMul (p.2 * p.1⁻¹) = Additive.ofMul p.1⁻¹ + Additive.ofMul p.2
      rw [← ofMul_mul, mul_comm]
    · rintro ⟨s, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨(fU p.1, fV p.2), ⟨p, hp, rfl⟩, ?_⟩
      change Additive.ofMul p.1⁻¹ + Additive.ofMul p.2 = Additive.ofMul (p.2 * p.1⁻¹)
      rw [← ofMul_mul, mul_comm]
  have hSH_card : (H.image (fun p => p.1 + p.2)).card = S_E.card := by
    rw [hSH_eq, Finset.card_image_of_injective S_E Additive.ofMul.injective]
  -- Pull `A'` back to `U' ⊆ U` via `a ↦ (Additive.toMul a)⁻¹`.
  let gU : Additive G → G := fun a => (Additive.toMul a)⁻¹
  have hgU_inj : Function.Injective gU := fun a b h =>
    Additive.toMul.injective (inv_injective h)
  set U' : Finset G := A'.image gU
  have hU'_sub : U' ⊆ U := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (hA'_sub ha) with ⟨u₀, hu₀, rfl⟩
    simpa [gU, fU] using hu₀
  have hU'_ne : U'.Nonempty := hA'_ne.image gU
  have hU'_card : U'.card = A'.card := Finset.card_image_of_injective A' hgU_inj
  have hU'_ge : (3 * δ / 16) * (U.card : ℝ) ≤ (U'.card : ℝ) := by
    simpa [hU'_card, hA₁_card] using hA'_ge
  -- Relate `|(U' * U')|` to `|(A' + A')|` and apply Plünnecke–Ruzsa in `Additive G`.
  have hmul_eq_add : (U' * U').card = (A' + A').card := by
    have himg : (A' + A').image gU = U' * U' := by
      ext z
      simp only [Finset.mem_image, Finset.mem_add, Finset.mem_mul, U']
      constructor
      · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        refine ⟨gU a, ⟨a, ha, rfl⟩, gU b, ⟨b, hb, rfl⟩, ?_⟩
        dsimp only [gU]
        rw [toMul_add, mul_inv, mul_comm]
      · rintro ⟨u₁, ⟨a, ha, rfl⟩, u₂, ⟨b, hb, rfl⟩, rfl⟩
        refine ⟨a + b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
        dsimp only [gU]
        rw [toMul_add, mul_inv, mul_comm]
    rw [← himg, Finset.card_image_of_injective (A' + A') hgU_inj]
  -- Plünnecke–Ruzsa (`k = 2`): `|A' + A'| * |B'| ≤ |A' + B'|^2`.
  have hPR : ((A' + A').card : ℝ) * (B'.card : ℝ) ≤ ((A' + B').card : ℝ) ^ 2 := by
    have hnat := Finset.ruzsa_triangle_inequality_add_add_add A' B' A'
    rw [add_comm B' A'] at hnat
    have hreal : ((A' + A').card : ℝ) * (B'.card : ℝ) ≤
        ((A' + B').card : ℝ) * ((A' + B').card : ℝ) := by exact_mod_cast hnat
    simpa [sq] using hreal
  have hsum_bd' : (δ ^ 5 / 2 ^ 14) * (U.card : ℝ) * (V.card : ℝ) * ((A' + B').card : ℝ) ≤
      (S_E.card : ℝ) ^ 3 := by
    simpa [hA₁_card, hB₁_card, hSH_card] using hsum_bd
  have hB'_ge' : (δ / 4) * (V.card : ℝ) ≤ (B'.card : ℝ) := by
    simpa [hB₁_card] using hB'_ge
  have hsum_le : ((A' + B').card : ℝ) ≤
      ((2 : ℝ) ^ 14 / δ ^ 5) * ((S_E.card : ℝ) ^ 3 / ((U.card : ℝ) * (V.card : ℝ))) := by
    have hpos_coeff : (0 : ℝ) < (δ ^ 5 / 2 ^ 14) * (U.card : ℝ) * (V.card : ℝ) := by positivity
    rw [← mul_le_mul_iff_right₀ hpos_coeff]
    have hrew : ((2 : ℝ) ^ 14 / δ ^ 5) *
        ((S_E.card : ℝ) ^ 3 / ((U.card : ℝ) * (V.card : ℝ))) *
        ((δ ^ 5 / 2 ^ 14) * (U.card : ℝ) * (V.card : ℝ)) = (S_E.card : ℝ) ^ 3 := by
      field_simp [hδ_pos.ne', hU_pos.ne', hV_pos.ne']
    linarith only [hsum_bd', hrew]
  have hprod_le : ((U' * U').card : ℝ) ≤
      ((2 : ℝ) ^ 30 / δ ^ 11) *
        ((S_E.card : ℝ) / (U.card : ℝ)) ^ 6 *
        ((U.card : ℝ) / (V.card : ℝ)) ^ 3 * (U.card : ℝ) := by
    rw [hmul_eq_add]
    have hB'_pos : (0 : ℝ) < (B'.card : ℝ) := lt_of_lt_of_le (by positivity) hB'_ge'
    have h1 : ((A' + A').card : ℝ) * ((δ / 4) * (V.card : ℝ)) ≤ ((A' + B').card : ℝ) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hB'_ge' (Nat.cast_nonneg _)) hPR
    have h2 : ((A' + B').card : ℝ) ^ 2 ≤
        (((2 : ℝ) ^ 14 / δ ^ 5) *
          ((S_E.card : ℝ) ^ 3 / ((U.card : ℝ) * (V.card : ℝ)))) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hsum_le 2
    have h3 : ((A' + A').card : ℝ) * ((δ / 4) * (V.card : ℝ)) ≤
        (((2 : ℝ) ^ 30 / δ ^ 11) *
          ((S_E.card : ℝ) / (U.card : ℝ)) ^ 6 *
          ((U.card : ℝ) / (V.card : ℝ)) ^ 3 * (U.card : ℝ)) * ((δ / 4) * (V.card : ℝ)) := by
      have hrew : (((2 : ℝ) ^ 30 / δ ^ 11) *
            ((S_E.card : ℝ) / (U.card : ℝ)) ^ 6 *
            ((U.card : ℝ) / (V.card : ℝ)) ^ 3 * (U.card : ℝ)) * ((δ / 4) * (V.card : ℝ)) =
          (((2 : ℝ) ^ 14 / δ ^ 5) *
            ((S_E.card : ℝ) ^ 3 / ((U.card : ℝ) * (V.card : ℝ)))) ^ 2 := by
        field_simp [hδ_pos.ne', hU_pos.ne', hV_pos.ne']
        ring
      linarith only [h1, h2, hrew]
    exact le_of_mul_le_mul_right h3 (by positivity)
  exact ⟨U', hU'_sub, hU'_ne, hU'_ge, hprod_le⟩

end MultiplicativeGraphBSG

/-! ## Section 3: Vieta Symmetric-Polynomial Bridge & 2D Frostman Preservation -/

section VietaBridge

/-- Vieta symmetric-polynomial map `(u₁, u₂) ↦ (u₁ * u₂, -(u₁ + u₂))` on `TruncPoly F m`. -/
def vietaMap {F : Type*} [CommRing F] {m : ℕ}
    (u₁ u₂ : TruncPoly F m) : TruncPoly F m × TruncPoly F m :=
  (u₁ * u₂, -(u₁ + u₂))

/-- Diagonal-separated product `{(u₁, u₂) ∈ U₀ × U₀ | polyVal (u₁ - u₂) ≤ r₀}`. -/
noncomputable def diagSep {F : Type*} [CommRing F] [DecidableEq F] {m : ℕ}
    (U₀ : Finset (TruncPoly F m)) (r₀ : ℕ) : Finset (TruncPoly F m × TruncPoly F m) :=
  (U₀ ×ˢ U₀).filter (fun p => polyVal (p.1 - p.2) ≤ r₀)

/-- **Exact Vieta–Projection Identity** (valid in every characteristic `p ≥ 2`):
`projDir a (vietaMap u₁ u₂) = (u₁ - a) * (u₂ - a) - a ^ 2`. -/
theorem vieta_projDir_identity {F : Type*} [CommRing F] {m : ℕ}
    (a u₁ u₂ : TruncPoly F m) :
    projDir a (vietaMap u₁ u₂) = (u₁ - a) * (u₂ - a) - a ^ 2 := by
  simp only [projDir, vietaMap]
  ring

/-- **All-Characteristic Quadratic Root Dichotomy**:
If `vietaMap u₁' u₂'` and `vietaMap u₁ u₂` agree modulo `t^k` (`k ≤ m`) and
`polyVal (u₁ - u₂) ≤ r₀`, then `(u₁', u₂')` agrees modulo `t^{k - r₀}` with either `(u₁, u₂)`
or `(u₂, u₁)`. Valid in every characteristic `p ≥ 2` without dividing by `2`. -/
theorem vieta_quad_root_dichotomy {F : Type*} [Field F] {m k r₀ : ℕ}
    (hk : k ≤ m) (_h2r : 2 * r₀ < k)
    {u₁ u₂ u₁' u₂' : TruncPoly F m}
    (h1 : truncMap hk (vietaMap u₁' u₂').1 = truncMap hk (vietaMap u₁ u₂).1)
    (h2 : truncMap hk (vietaMap u₁' u₂').2 = truncMap hk (vietaMap u₁ u₂).2)
    (hsep : polyVal (u₁ - u₂) ≤ r₀) :
    (k - r₀ ≤ polyVal (u₁' - u₁) ∧ k - r₀ ≤ polyVal (u₂' - u₂)) ∨
    (k - r₀ ≤ polyVal (u₁' - u₂) ∧ k - r₀ ≤ polyVal (u₂' - u₁)) := by
  have hp : k ≤ polyVal (u₁' * u₂' - u₁ * u₂) :=
    (truncMap_eq_iff_le_polyVal hk _ _).mp h1
  have hs_neg : k ≤ polyVal (-(u₁' + u₂') - -(u₁ + u₂)) :=
    (truncMap_eq_iff_le_polyVal hk _ _).mp h2
  have hs : k ≤ polyVal ((u₁' + u₂') - (u₁ + u₂)) := by
    have hrew : -(u₁' + u₂') - -(u₁ + u₂) = -((u₁' + u₂') - (u₁ + u₂)) := by ring
    rwa [hrew, polyVal_neg] at hs_neg
  have hquad_id : (u₁' - u₁) * (u₁' - u₂) =
      u₁' * ((u₁' + u₂') - (u₁ + u₂)) - (u₁' * u₂' - u₁ * u₂) := by ring
  have hmul_s : k ≤ polyVal (u₁' * ((u₁' + u₂') - (u₁ + u₂))) := by
    have hle := le_polyVal_mul (x := u₁') (y := (u₁' + u₂') - (u₁ + u₂)) (Nat.zero_le _) hs
    have hmin : min m (0 + k) = k := by omega
    rwa [hmin] at hle
  have hprod_ge : k ≤ polyVal ((u₁' - u₁) * (u₁' - u₂)) := by
    rw [hquad_id]
    exact le_trans (le_min hmul_s hp) (min_le_polyVal_sub _ _)
  have hsum_ge : k ≤ polyVal (u₁' - u₁) + polyVal (u₁' - u₂) := by
    by_contra hlt
    have hlt' : polyVal (u₁' - u₁) + polyVal (u₁' - u₂) < k := not_le.mp hlt
    have hlt_m : polyVal (u₁' - u₁) + polyVal (u₁' - u₂) < m := lt_of_lt_of_le hlt' hk
    have heq := polyVal_mul_eq_add hlt_m
    omega
  have hmin_le : min (polyVal (u₁' - u₁)) (polyVal (u₁' - u₂)) ≤ r₀ := by
    have hdiff : u₁ - u₂ = (u₁' - u₂) - (u₁' - u₁) := by ring
    have h1' : min (polyVal (u₁' - u₂)) (polyVal (u₁' - u₁)) ≤ polyVal (u₁ - u₂) := by
      rw [hdiff]
      exact min_le_polyVal_sub _ _
    rw [min_comm] at h1'
    exact le_trans h1' hsep
  rcases le_or_gt (polyVal (u₁' - u₂)) r₀ with hle2 | hgt2
  · left
    have hv1 : k - r₀ ≤ polyVal (u₁' - u₁) := by omega
    have hv2 : k - r₀ ≤ polyVal (u₂' - u₂) := by
      have hid : u₂' - u₂ = ((u₁' + u₂') - (u₁ + u₂)) - (u₁' - u₁) := by ring
      rw [hid]
      exact le_trans (le_min (le_trans (Nat.sub_le k r₀) hs) hv1) (min_le_polyVal_sub _ _)
    exact ⟨hv1, hv2⟩
  · right
    have hle1 : polyVal (u₁' - u₁) ≤ r₀ := by omega
    have hv1 : k - r₀ ≤ polyVal (u₁' - u₂) := by omega
    have hv2 : k - r₀ ≤ polyVal (u₂' - u₁) := by
      have hid : u₂' - u₁ = ((u₁' + u₂') - (u₁ + u₂)) - (u₁' - u₂) := by ring
      rw [hid]
      exact le_trans (le_min (le_trans (Nat.sub_le k r₀) hs) hv1) (min_le_polyVal_sub _ _)
    exact ⟨hv1, hv2⟩

/-- Unconditional version of `vieta_quad_root_dichotomy` without requiring `2 * r₀ < k`. -/
private lemma vieta_quad_root_dichotomy_any {F : Type*} [Field F] {m k r₀ : ℕ}
    (hk : k ≤ m)
    {u₁ u₂ u₁' u₂' : TruncPoly F m}
    (h1 : truncMap hk (vietaMap u₁' u₂').1 = truncMap hk (vietaMap u₁ u₂).1)
    (h2 : truncMap hk (vietaMap u₁' u₂').2 = truncMap hk (vietaMap u₁ u₂).2)
    (hsep : polyVal (u₁ - u₂) ≤ r₀) :
    (k - r₀ ≤ polyVal (u₁' - u₁) ∧ k - r₀ ≤ polyVal (u₂' - u₂)) ∨
    (k - r₀ ≤ polyVal (u₁' - u₂) ∧ k - r₀ ≤ polyVal (u₂' - u₁)) := by
  by_cases h2r : 2 * r₀ < k
  · exact vieta_quad_root_dichotomy hk h2r h1 h2 hsep
  · by_cases hkr : k ≤ r₀
    · left
      have h0 : k - r₀ = 0 := Nat.sub_eq_zero_of_le hkr
      rw [h0]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · have hp : k ≤ polyVal (u₁' * u₂' - u₁ * u₂) :=
        (truncMap_eq_iff_le_polyVal hk _ _).mp h1
      have hs_neg : k ≤ polyVal (-(u₁' + u₂') - -(u₁ + u₂)) :=
        (truncMap_eq_iff_le_polyVal hk _ _).mp h2
      have hs : k ≤ polyVal ((u₁' + u₂') - (u₁ + u₂)) := by
        have hrew : -(u₁' + u₂') - -(u₁ + u₂) = -((u₁' + u₂') - (u₁ + u₂)) := by ring
        rwa [hrew, polyVal_neg] at hs_neg
      have hquad_id : (u₁' - u₁) * (u₁' - u₂) =
          u₁' * ((u₁' + u₂') - (u₁ + u₂)) - (u₁' * u₂' - u₁ * u₂) := by ring
      have hmul_s : k ≤ polyVal (u₁' * ((u₁' + u₂') - (u₁ + u₂))) := by
        have hle := le_polyVal_mul (x := u₁') (y := (u₁' + u₂') - (u₁ + u₂)) (Nat.zero_le _) hs
        have hmin : min m (0 + k) = k := by omega
        rwa [hmin] at hle
      have hprod_ge : k ≤ polyVal ((u₁' - u₁) * (u₁' - u₂)) := by
        rw [hquad_id]
        exact le_trans (le_min hmul_s hp) (min_le_polyVal_sub _ _)
      have hsum_ge : k ≤ polyVal (u₁' - u₁) + polyVal (u₁' - u₂) := by
        by_contra hlt
        have hlt' : polyVal (u₁' - u₁) + polyVal (u₁' - u₂) < k := not_le.mp hlt
        have heq := polyVal_mul_eq_add (lt_of_lt_of_le hlt' hk)
        omega
      have hmin_le : min (polyVal (u₁' - u₁)) (polyVal (u₁' - u₂)) ≤ r₀ := by
        have hdiff : u₁ - u₂ = (u₁' - u₂) - (u₁' - u₁) := by ring
        have h1' : min (polyVal (u₁' - u₂)) (polyVal (u₁' - u₁)) ≤ polyVal (u₁ - u₂) := by
          rw [hdiff]; exact min_le_polyVal_sub _ _
        rw [min_comm] at h1'
        exact le_trans h1' hsep
      rcases le_or_gt (polyVal (u₁' - u₂)) r₀ with hle2 | hgt2
      · left
        have hv1 : k - r₀ ≤ polyVal (u₁' - u₁) := by omega
        have hv2 : k - r₀ ≤ polyVal (u₂' - u₂) := by
          have hid : u₂' - u₂ = ((u₁' + u₂') - (u₁ + u₂)) - (u₁' - u₁) := by ring
          rw [hid]
          exact le_trans (le_min (le_trans (Nat.sub_le k r₀) hs) hv1) (min_le_polyVal_sub _ _)
        exact ⟨hv1, hv2⟩
      · right
        have hle1 : polyVal (u₁' - u₁) ≤ r₀ := by omega
        have hv1 : k - r₀ ≤ polyVal (u₁' - u₂) := by omega
        have hv2 : k - r₀ ≤ polyVal (u₂' - u₁) := by
          have hid : u₂' - u₁ = ((u₁' + u₂') - (u₁ + u₂)) - (u₁' - u₂) := by ring
          rw [hid]
          exact le_trans (le_min (le_trans (Nat.sub_le k r₀) hs) hv1) (min_le_polyVal_sub _ _)
        exact ⟨hv1, hv2⟩

/-- Cardinality of a mod-`t^{m - r}` ball in `TruncPoly F m` is at most `(Fintype.card F) ^ r`. -/
private lemma card_trunc_ball_le {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m r : ℕ} (u : TruncPoly F m) :
    (Finset.univ.filter (fun x : TruncPoly F m => m - r ≤ polyVal (x - u))).card ≤
      (Fintype.card F) ^ r := by
  let S := Finset.univ.filter (fun x : TruncPoly F m => m - r ≤ polyVal (x - u))
  let tail : TruncPoly F m → (Fin (m - (m - r)) → F) := fun x i =>
    x.coeff ⟨(m - r) + i.1, by omega⟩
  have hinj : Set.InjOn tail (S : Set (TruncPoly F m)) := by
    intro x hx y hy hEq
    have hx' : m - r ≤ polyVal (x - u) := (Finset.mem_filter.mp hx).2
    have hy' : m - r ≤ polyVal (y - u) := (Finset.mem_filter.mp hy).2
    ext j
    by_cases hj : j.1 < m - r
    · have h1 := coeff_eq_zero_of_lt_polyVal (lt_of_lt_of_le hj hx')
      have h2 := coeff_eq_zero_of_lt_polyVal (lt_of_lt_of_le hj hy')
      have hx_eq : x.coeff j = u.coeff j := sub_eq_zero.mp h1
      have hy_eq : y.coeff j = u.coeff j := sub_eq_zero.mp h2
      exact hx_eq.trans hy_eq.symm
    · have hi : j.1 - (m - r) < m - (m - r) := by omega
      have htail := congrFun hEq ⟨j.1 - (m - r), hi⟩
      have hidx : (⟨(m - r) + (j.1 - (m - r)), by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
      simpa [tail, hidx] using htail
  have h1 : S.card ≤ Fintype.card (Fin (m - (m - r)) → F) := by
    calc
      S.card = (S.image tail).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (Fin (m - (m - r)) → F) := Finset.card_univ
  rw [Fintype.card_fun, Fintype.card_fin] at h1
  have hpow : (Fintype.card F) ^ (m - (m - r)) ≤ (Fintype.card F) ^ r :=
    Nat.pow_le_pow_right Fintype.card_pos (by omega)
  exact h1.trans hpow

/-- **Vieta Fiber Cardinality Bound**:
On `diagSep U₀ r₀`, every fiber of `vietaMap` has cardinality at most `2 * (Fintype.card F) ^ r₀`. -/
theorem vieta_fiber_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m r₀ : ℕ} (U₀ : Finset (TruncPoly F m)) (z : TruncPoly F m × TruncPoly F m) :
    ((diagSep U₀ r₀).filter (fun p => vietaMap p.1 p.2 = z)).card ≤
      2 * (Fintype.card F) ^ r₀ := by
  set Fz := (diagSep U₀ r₀).filter (fun p => vietaMap p.1 p.2 = z)
  by_cases hne : Fz.Nonempty
  · obtain ⟨⟨u₁, u₂⟩, hu_mem⟩ := hne
    rcases Finset.mem_filter.mp hu_mem with ⟨hu_diag, hu_eq⟩
    have hsep : polyVal (u₁ - u₂) ≤ r₀ := (Finset.mem_filter.mp hu_diag).2
    let B1 : Finset (TruncPoly F m) :=
      Finset.univ.filter (fun x => m - r₀ ≤ polyVal (x - u₁))
    let B2 : Finset (TruncPoly F m) :=
      Finset.univ.filter (fun x => m - r₀ ≤ polyVal (x - u₂))
    have hinj : Set.InjOn Prod.fst (Fz : Set (TruncPoly F m × TruncPoly F m)) := by
      intro p hp q hq hfst
      have hpz : vietaMap p.1 p.2 = z := (Finset.mem_filter.mp hp).2
      have hqz : vietaMap q.1 q.2 = z := (Finset.mem_filter.mp hq).2
      have hsum : -(p.1 + p.2) = -(q.1 + q.2) := congrArg Prod.snd (hpz.trans hqz.symm)
      have hsum' : p.1 + p.2 = q.1 + q.2 := neg_injective hsum
      have hsnd : p.2 = q.2 := by
        rw [← hfst] at hsum'
        exact add_left_cancel hsum'
      exact Prod.ext hfst hsnd
    have hsub : Fz.image Prod.fst ⊆ B1 ∪ B2 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨u₁', u₂'⟩, hp, rfl⟩
      have hpz : vietaMap u₁' u₂' = vietaMap u₁ u₂ :=
        ((Finset.mem_filter.mp hp).2).trans hu_eq.symm
      have h1 : truncMap le_rfl (vietaMap u₁' u₂').1 = truncMap le_rfl (vietaMap u₁ u₂).1 := by
        rw [hpz]
      have h2 : truncMap le_rfl (vietaMap u₁' u₂').2 = truncMap le_rfl (vietaMap u₁ u₂).2 := by
        rw [hpz]
      rcases vieta_quad_root_dichotomy_any le_rfl h1 h2 hsep with ⟨hv, _⟩ | ⟨hv, _⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    calc
      Fz.card = (Fz.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (B1 ∪ B2).card := Finset.card_le_card hsub
      _ ≤ B1.card + B2.card := Finset.card_union_le B1 B2
      _ ≤ (Fintype.card F) ^ r₀ + (Fintype.card F) ^ r₀ :=
            Nat.add_le_add (card_trunc_ball_le u₁) (card_trunc_ball_le u₂)
      _ = 2 * (Fintype.card F) ^ r₀ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Counting bound from `vieta_fiber_card_le`:
`|(diagSep U₀ r₀)| ≤ 2 * q ^ r₀ * |vietaMap (diagSep U₀ r₀)|`. -/
private lemma vieta_diagSep_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m r₀ : ℕ} (U₀ : Finset (TruncPoly F m)) :
    (diagSep U₀ r₀).card ≤
      2 * (Fintype.card F) ^ r₀ * ((diagSep U₀ r₀).image (fun p => vietaMap p.1 p.2)).card := by
  have hsum : (diagSep U₀ r₀).card =
      ∑ z ∈ (diagSep U₀ r₀).image (fun p => vietaMap p.1 p.2),
        ((diagSep U₀ r₀).filter (fun p => vietaMap p.1 p.2 = z)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      (diagSep U₀ r₀).card = ∑ _p ∈ diagSep U₀ r₀, 1 := by simp
      _ = ∑ p ∈ diagSep U₀ r₀,
            ∑ z ∈ (diagSep U₀ r₀).image (fun p => vietaMap p.1 p.2),
              if vietaMap p.1 p.2 = z then 1 else 0 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.sum_ite_eq]
          simp [Finset.mem_image_of_mem _ hp]
  rw [hsum]
  calc
    ∑ z ∈ (diagSep U₀ r₀).image (fun p => vietaMap p.1 p.2),
        ((diagSep U₀ r₀).filter (fun p => vietaMap p.1 p.2 = z)).card
        ≤ ∑ _z ∈ (diagSep U₀ r₀).image (fun p => vietaMap p.1 p.2),
            (2 * (Fintype.card F) ^ r₀) :=
          Finset.sum_le_sum fun z _ => vieta_fiber_card_le U₀ z
    _ = ((diagSep U₀ r₀).image (fun p => vietaMap p.1 p.2)).card *
          (2 * (Fintype.card F) ^ r₀) := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 * (Fintype.card F) ^ r₀ *
          ((diagSep U₀ r₀).image (fun p => vietaMap p.1 p.2)).card := by ring

/-- Large-scale (`2 * r₀ < k`) ball cardinality bound for the Vieta image of `diagSep U₀ r₀`. -/
private lemma vieta_large_scale_ball_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k r₀ : ℕ} (hk : k ≤ m) (h2r : 2 * r₀ < k)
    {U₀ : Finset (TruncPoly F m)} {y : TruncPoly F k × TruncPoly F k}
    {u₁ u₂ : TruncPoly F m}
    (hsep : polyVal (u₁ - u₂) ≤ r₀)
    (hy : truncMap2D hk (vietaMap u₁ u₂) = y) :
    let P := (diagSep U₀ r₀).image (fun p => vietaMap p.1 p.2)
    let hkr : k - r₀ ≤ m := by omega
    (P.filter (fun z => truncMap2D hk z = y)).card ≤
      2 * ((U₀.filter (fun u => truncMap hkr u = truncMap hkr u₁)).card *
           (U₀.filter (fun u => truncMap hkr u = truncMap hkr u₂)).card) := by
  intro P hkr
  let B1 := U₀.filter (fun u => truncMap hkr u = truncMap hkr u₁)
  let B2 := U₀.filter (fun u => truncMap hkr u = truncMap hkr u₂)
  have hsub : P.filter (fun z => truncMap2D hk z = y) ⊆
      ((B1 ×ˢ B2) ∪ (B2 ×ˢ B1)).image (fun p => vietaMap p.1 p.2) := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzP, hzy⟩
    rcases Finset.mem_image.mp hzP with ⟨⟨u₁', u₂'⟩, hpD, rfl⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hpD).1 with ⟨hu₁', hu₂'⟩
    have hEq : truncMap2D hk (vietaMap u₁' u₂') = truncMap2D hk (vietaMap u₁ u₂) :=
      hzy.trans hy.symm
    have h1 : truncMap hk (vietaMap u₁' u₂').1 = truncMap hk (vietaMap u₁ u₂).1 :=
      congrArg Prod.fst hEq
    have h2 : truncMap hk (vietaMap u₁' u₂').2 = truncMap hk (vietaMap u₁ u₂).2 :=
      congrArg Prod.snd hEq
    refine Finset.mem_image.mpr ⟨(u₁', u₂'), ?_, rfl⟩
    rcases vieta_quad_root_dichotomy hk h2r h1 h2 hsep with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hu₁', (truncMap_eq_iff_le_polyVal hkr _ _).mpr hv1⟩,
         Finset.mem_filter.mpr ⟨hu₂', (truncMap_eq_iff_le_polyVal hkr _ _).mpr hv2⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hu₁', (truncMap_eq_iff_le_polyVal hkr _ _).mpr hv1⟩,
         Finset.mem_filter.mpr ⟨hu₂', (truncMap_eq_iff_le_polyVal hkr _ _).mpr hv2⟩⟩)
  calc
    (P.filter (fun z => truncMap2D hk z = y)).card
        ≤ (((B1 ×ˢ B2) ∪ (B2 ×ˢ B1)).image (fun p => vietaMap p.1 p.2)).card :=
          Finset.card_le_card hsub
    _ ≤ ((B1 ×ˢ B2) ∪ (B2 ×ˢ B1)).card := Finset.card_image_le
    _ ≤ (B1 ×ˢ B2).card + (B2 ×ˢ B1).card := Finset.card_union_le _ _
    _ = 2 * (B1.card * B2.card) := by rw [Finset.card_product, Finset.card_product]; ring

/-- **Vieta Image 2D Frostman Preservation**:
If `U₀ ⊆ TruncPoly F m` is `(κ_B, C_U)`-Frostman (`0 ≤ κ_B`) and
`|(diagSep U₀ r₀)| ≥ (1 / 2) * |U₀| ^ 2`, then for every `s₀` with `0 ≤ s₀ ≤ 2 * κ_B`
(in particular `s₀ = 2 * κ_B` or `s₀ = min κ_B (β / 2)`), the Vieta image
`P := (diagSep U₀ r₀).image (fun p => vietaMap p.1 p.2)` satisfies
`IsFrostmanFinset2D s₀ (8 * C_U ^ 2 * q ^ ((4 * κ_B + 1) * r₀)) P` at EVERY scale `0 ≤ k ≤ m`. -/
theorem vieta_image_frostman2D {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m r₀ : ℕ} {U₀ : Finset (TruncPoly F m)} {κ_B C_U s₀ : ℝ}
    (hκ : 0 ≤ κ_B) (_hs₀_nn : 0 ≤ s₀) (hs₀_le : s₀ ≤ 2 * κ_B)
    (hU_frost : IsFrostmanFinset κ_B C_U U₀)
    (hdiag : (1 / 2 : ℝ) * (U₀.card : ℝ) ^ 2 ≤ ((diagSep U₀ r₀).card : ℝ)) :
    IsFrostmanFinset2D s₀
      (8 * C_U ^ 2 * (Fintype.card F : ℝ) ^ ((4 * κ_B + 1) * (r₀ : ℝ)))
      ((diagSep U₀ r₀).image (fun p => vietaMap p.1 p.2)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_gt1 : (1 : ℝ) < q := by
    dsimp only [q]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq_pos : 0 < q := by linarith only [hq_gt1]
  have hC_ge1 : 1 ≤ C_U := isFrostmanFinset_C_ge_one hU_frost
  have hU_pos : (0 : ℝ) < (U₀.card : ℝ) := Nat.cast_pos.mpr hU_frost.1.card_pos
  set P : Finset (TruncPoly F m × TruncPoly F m) :=
    (diagSep U₀ r₀).image (fun p => vietaMap p.1 p.2)
  have hD_le_P : ((diagSep U₀ r₀).card : ℝ) ≤ (2 * q ^ (r₀ : ℝ)) * (P.card : ℝ) := by
    have hnat := vieta_diagSep_card_le (r₀ := r₀) U₀
    have hreal : ((diagSep U₀ r₀).card : ℝ) ≤
        ((2 * (Fintype.card F) ^ r₀ : ℕ) : ℝ) * (P.card : ℝ) := by exact_mod_cast hnat
    have hcast : ((2 * (Fintype.card F) ^ r₀ : ℕ) : ℝ) = 2 * q ^ (r₀ : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Real.rpow_natCast]
    rwa [hcast] at hreal
  have hU2_le_P : (U₀.card : ℝ) ^ 2 ≤ 4 * q ^ (r₀ : ℝ) * (P.card : ℝ) := by
    linarith only [hdiag, hD_le_P]
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
    by_contra hle
    have h0 : (P.card : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hU2_le_P
    nlinarith only [hU_pos, hU2_le_P]
  refine ⟨Finset.card_pos.mp (Nat.cast_pos.mp hP_pos), fun k hk y => ?_⟩
  set Py := P.filter (fun z => truncMap2D hk z = y)
  by_cases hPy_ne : Py.Nonempty
  · obtain ⟨z₀, hz₀_mem⟩ := hPy_ne
    rcases Finset.mem_filter.mp hz₀_mem with ⟨hz₀_P, hz₀_y⟩
    rcases Finset.mem_image.mp hz₀_P with ⟨⟨u₁, u₂⟩, hu_D, rfl⟩
    have hsep : polyVal (u₁ - u₂) ≤ r₀ := (Finset.mem_filter.mp hu_D).2
    by_cases hsmall : k ≤ 2 * r₀
    · have hPy_le_P : (Py.card : ℝ) ≤ (P.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      have hexp : (0 : ℝ) ≤ (4 * κ_B + 1) * (r₀ : ℝ) + (-s₀ * (k : ℝ)) := by
        have hk_r : (k : ℝ) ≤ 2 * (r₀ : ℝ) := by exact_mod_cast hsmall
        have hr_nn : (0 : ℝ) ≤ (r₀ : ℝ) := Nat.cast_nonneg r₀
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith only [hκ, hs₀_le, hk_r, hr_nn, hk_nn]
      have hq_ge1 : (1 : ℝ) ≤ q ^ ((4 * κ_B + 1) * (r₀ : ℝ)) * q ^ (-s₀ * (k : ℝ)) := by
        rw [← Real.rpow_add hq_pos]
        exact Real.one_le_rpow hq_gt1.le hexp
      have h8C : (1 : ℝ) ≤ 8 * C_U ^ 2 := by nlinarith only [hC_ge1]
      have hcoeff :
          (1 : ℝ) ≤ 8 * C_U ^ 2 * q ^ ((4 * κ_B + 1) * (r₀ : ℝ)) * q ^ (-s₀ * (k : ℝ)) := by
        have hmul := mul_le_mul h8C hq_ge1 zero_le_one (by positivity)
        linarith only [hmul, mul_assoc (8 * C_U ^ 2)
          (q ^ ((4 * κ_B + 1) * (r₀ : ℝ))) (q ^ (-s₀ * (k : ℝ)))]
      calc
        (Py.card : ℝ) ≤ 1 * (P.card : ℝ) := by simpa using hPy_le_P
        _ ≤ (8 * C_U ^ 2 * q ^ ((4 * κ_B + 1) * (r₀ : ℝ)) * q ^ (-s₀ * (k : ℝ))) * (P.card : ℝ) :=
              mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
    · have h2r : 2 * r₀ < k := Nat.lt_of_not_ge hsmall
      have hkr_le : k - r₀ ≤ m := by omega
      have hPy_r : (Py.card : ℝ) ≤
          2 * (((U₀.filter (fun u => truncMap hkr_le u = truncMap hkr_le u₁)).card : ℝ) *
               ((U₀.filter (fun u => truncMap hkr_le u = truncMap hkr_le u₂)).card : ℝ)) := by
        exact_mod_cast vieta_large_scale_ball_card_le hk h2r hsep hz₀_y
      have hB1 := hU_frost.2 (k - r₀) hkr_le (truncMap hkr_le u₁)
      have hB2 := hU_frost.2 (k - r₀) hkr_le (truncMap hkr_le u₂)
      have hkr_cast : ((k - r₀ : ℕ) : ℝ) = (k : ℝ) - (r₀ : ℝ) := Nat.cast_sub (by omega)
      have hB_prod :
          ((U₀.filter (fun u => truncMap hkr_le u = truncMap hkr_le u₁)).card : ℝ) *
          ((U₀.filter (fun u => truncMap hkr_le u = truncMap hkr_le u₂)).card : ℝ) ≤
          C_U ^ 2 * q ^ (-2 * κ_B * ((k : ℝ) - (r₀ : ℝ))) * (U₀.card : ℝ) ^ 2 := by
        have h1 := mul_le_mul hB1 hB2 (Nat.cast_nonneg _) (by positivity)
        have hpow : q ^ (-κ_B * ((k - r₀ : ℕ) : ℝ)) * q ^ (-κ_B * ((k - r₀ : ℕ) : ℝ)) =
            q ^ (-2 * κ_B * ((k : ℝ) - (r₀ : ℝ))) := by
          rw [← Real.rpow_add hq_pos, hkr_cast]
          congr 1; ring
        have hrew : (C_U * q ^ (-κ_B * ((k - r₀ : ℕ) : ℝ)) * (U₀.card : ℝ)) *
            (C_U * q ^ (-κ_B * ((k - r₀ : ℕ) : ℝ)) * (U₀.card : ℝ)) =
            C_U ^ 2 * (q ^ (-κ_B * ((k - r₀ : ℕ) : ℝ)) * q ^ (-κ_B * ((k - r₀ : ℕ) : ℝ))) *
              (U₀.card : ℝ) ^ 2 := by ring
        rw [hrew, hpow] at h1
        exact h1
      have hexp_le : -2 * κ_B * ((k : ℝ) - (r₀ : ℝ)) + (r₀ : ℝ) ≤
          (4 * κ_B + 1) * (r₀ : ℝ) + (-s₀ * (k : ℝ)) := by
        have hr_nn : (0 : ℝ) ≤ (r₀ : ℝ) := Nat.cast_nonneg r₀
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith only [hκ, hs₀_le, hr_nn, hk_nn]
      have hq_step : q ^ (-2 * κ_B * ((k : ℝ) - (r₀ : ℝ))) * q ^ (r₀ : ℝ) ≤
          q ^ ((4 * κ_B + 1) * (r₀ : ℝ)) * q ^ (-s₀ * (k : ℝ)) := by
        rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
        exact Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp_le
      calc
        (Py.card : ℝ) ≤ 2 * (C_U ^ 2 * q ^ (-2 * κ_B * ((k : ℝ) - (r₀ : ℝ))) * (U₀.card : ℝ) ^ 2) :=
              hPy_r.trans (mul_le_mul_of_nonneg_left hB_prod (by norm_num))
        _ ≤ 2 * (C_U ^ 2 * q ^ (-2 * κ_B * ((k : ℝ) - (r₀ : ℝ))) *
              (4 * q ^ (r₀ : ℝ) * (P.card : ℝ))) := by
              have hnn : 0 ≤ C_U ^ 2 * q ^ (-2 * κ_B * ((k : ℝ) - (r₀ : ℝ))) := by positivity
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU2_le_P hnn) (by norm_num)
        _ = 8 * C_U ^ 2 * (q ^ (-2 * κ_B * ((k : ℝ) - (r₀ : ℝ))) * q ^ (r₀ : ℝ)) * (P.card : ℝ) := by
              ring
        _ ≤ 8 * C_U ^ 2 * (q ^ ((4 * κ_B + 1) * (r₀ : ℝ)) * q ^ (-s₀ * (k : ℝ))) * (P.card : ℝ) := by
              have hnn1 : 0 ≤ 8 * C_U ^ 2 := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_step hnn1)
                (Nat.cast_nonneg _)
        _ = 8 * C_U ^ 2 * q ^ ((4 * κ_B + 1) * (r₀ : ℝ)) * q ^ (-s₀ * (k : ℝ)) * (P.card : ℝ) := by
              ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hPy_ne, Finset.card_empty, Nat.cast_zero]
    positivity

end VietaBridge

/-! ## Section 4: Quotient Twisted-Tree Depth Lift (`q ^ (L - L'')` Covering Lemma) -/

section TreeCoveringLift

/-- **Exact `q ^ (L - L'')` Tree Covering Depth Lift**:
Given `L'' ≤ L ≤ m'' ≤ m` and a subset `S ⊆ (TruncPoly F m)ˣ` whose truncation modulo `t^{m''}`
satisfies `isQuotientTwistedTree d E γ L''`, there exist a unit `u : (TruncPoly F m)ˣ` and a
cover `cover` of `S` by at most `(Fintype.card F) ^ (L - L'')` subsets `T ⊆ S` (obtained by
partitioning `S` according to the `(L - L'')` digits of `u * s` in `[L'', L)`), each satisfying
both `isTwistedValuationTree d E γ L (T.image (fun s => (u * s).val))` and
`isUnitInvariantTwistedTree d E γ L (T.image Units.val)`. -/
theorem tree_covering_depth_lift
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m m'' L'' L : ℕ} (hL'' : L'' ≤ L) (hLm'' : L ≤ m'') (hm'' : m'' ≤ m)
    {d : ℕ} {E : Subfield F} {γ : Fˣ}
    (S : Finset (TruncPoly F m)ˣ)
    (hQ : isQuotientTwistedTree d E γ L'' (S.image (truncUnitHom hm''))) :
    ∃ (u : (TruncPoly F m)ˣ) (cover : Finset (Finset (TruncPoly F m)ˣ)),
      cover.card ≤ (Fintype.card F) ^ (L - L'') ∧
      S ⊆ cover.biUnion id ∧
      ∀ T ∈ cover, T ⊆ S ∧
        isTwistedValuationTree d E γ L (T.image (fun s => (u * s : (TruncPoly F m)ˣ).val)) ∧
        isUnitInvariantTwistedTree d E γ L (T.image Units.val) := by
  classical
  by_cases hSne : S.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hSne
    set u : (TruncPoly F m)ˣ := s₀⁻¹
    -- First show `u * S` is a depth-`L''` twisted valuation tree in `TruncPoly F m`.
    have hbase : isTwistedValuationTree d E γ L''
        (S.image (fun s => (u * s : (TruncPoly F m)ˣ).val)) := by
      intro x hx y hy v hv hzero hne
      rcases Finset.mem_image.mp hx with ⟨s₁, hs₁, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨s₂, hs₂, rfl⟩
      set s₁' : (TruncPoly F m'')ˣ := truncUnitHom hm'' s₁
      set s₂' : (TruncPoly F m'')ˣ := truncUnitHom hm'' s₂
      set s₀' : (TruncPoly F m'')ˣ := truncUnitHom hm'' s₀
      have hq1 : ((s₁' * s₀'⁻¹ : (TruncPoly F m'')ˣ) : TruncPoly F m'') ∈
          unitQuotientFinset (S.image (truncUnitHom hm'')) :=
        Finset.mem_image.mpr ⟨(s₁', s₀'),
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hs₁, Finset.mem_image_of_mem _ hs₀⟩, rfl⟩
      have hq2 : ((s₂' * s₀'⁻¹ : (TruncPoly F m'')ˣ) : TruncPoly F m'') ∈
          unitQuotientFinset (S.image (truncUnitHom hm'')) :=
        Finset.mem_image.mpr ⟨(s₂', s₀'),
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hs₂, Finset.mem_image_of_mem _ hs₀⟩, rfl⟩
      have htr1 : ((s₁' * s₀'⁻¹ : (TruncPoly F m'')ˣ) : TruncPoly F m'') =
          truncMap hm'' ((u * s₁ : (TruncPoly F m)ˣ).val) := by
        have hmul : s₁' * s₀'⁻¹ = truncUnitHom hm'' (u * s₁) := by
          dsimp only [s₁', s₀', u]
          rw [map_mul, map_inv, mul_comm]
        rw [hmul]; rfl
      have htr2 : ((s₂' * s₀'⁻¹ : (TruncPoly F m'')ˣ) : TruncPoly F m'') =
          truncMap hm'' ((u * s₂ : (TruncPoly F m)ˣ).val) := by
        have hmul : s₂' * s₀'⁻¹ = truncUnitHom hm'' (u * s₂) := by
          dsimp only [s₂', s₀', u]
          rw [map_mul, map_inv, mul_comm]
        rw [hmul]; rfl
      let v' : Fin m'' := ⟨v.1, by omega⟩
      have hzero' : ∀ j : Fin m'', j.1 < v'.1 →
          (((s₁' * s₀'⁻¹ : (TruncPoly F m'')ˣ) : TruncPoly F m'') -
            ((s₂' * s₀'⁻¹ : (TruncPoly F m'')ˣ) : TruncPoly F m'')).coeff j = 0 := by
        intro j hj
        rw [htr1, htr2, TruncPoly.sub_coeff, truncMap_coeff, truncMap_coeff]
        exact hzero ⟨j.1, lt_of_lt_of_le j.2 hm''⟩ hj
      have hne' : (((s₁' * s₀'⁻¹ : (TruncPoly F m'')ˣ) : TruncPoly F m'') -
          ((s₂' * s₀'⁻¹ : (TruncPoly F m'')ˣ) : TruncPoly F m'')).coeff v' ≠ 0 := by
        rw [htr1, htr2, TruncPoly.sub_coeff, truncMap_coeff, truncMap_coeff]
        have hv_eq : (⟨v'.1, lt_of_lt_of_le v'.2 hm''⟩ : Fin m) = v := Fin.ext rfl
        rw [hv_eq]
        exact hne
      have hres := hQ _ hq1 _ hq2 v' hv hzero' hne'
      rw [htr1, htr2, TruncPoly.sub_coeff, truncMap_coeff, truncMap_coeff] at hres
      have hv_eq : (⟨v'.1, lt_of_lt_of_le v'.2 hm''⟩ : Fin m) = v := Fin.ext rfl
      simpa [hv_eq, v'] using hres
    -- Partition `S` by the `(L - L'')` digits of `(u * s).val` in `[L'', L)`.
    let digits : (TruncPoly F m)ˣ → (Fin (L - L'') → F) := fun s i =>
      ((u * s : (TruncPoly F m)ˣ).val).coeff ⟨L'' + i.1, by omega⟩
    let piece : (Fin (L - L'') → F) → Finset (TruncPoly F m)ˣ := fun c =>
      S.filter (fun s => digits s = c)
    set cover : Finset (Finset (TruncPoly F m)ˣ) := Finset.univ.image piece
    refine ⟨u, cover, ?_, ?_, ?_⟩
    · calc
        cover.card ≤ (Finset.univ : Finset (Fin (L - L'') → F)).card := Finset.card_image_le
        _ = Fintype.card (Fin (L - L'') → F) := Finset.card_univ
        _ = (Fintype.card F) ^ (L - L'') := by rw [Fintype.card_fun, Fintype.card_fin]
    · intro s hs
      exact Finset.mem_biUnion.mpr ⟨piece (digits s),
        Finset.mem_image_of_mem piece (Finset.mem_univ _),
        Finset.mem_filter.mpr ⟨hs, rfl⟩⟩
    · intro T hT
      rcases Finset.mem_image.mp hT with ⟨c, _, rfl⟩
      have hT_sub : piece c ⊆ S := Finset.filter_subset _ _
      have htree : isTwistedValuationTree d E γ L
          ((piece c).image (fun s => (u * s : (TruncPoly F m)ˣ).val)) := by
        intro x hx y hy v hv hzero hne
        rcases Finset.mem_image.mp hx with ⟨s₁, hs₁, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨s₂, hs₂, rfl⟩
        have hs₁S : s₁ ∈ S := (Finset.mem_filter.mp hs₁).1
        have hs₂S : s₂ ∈ S := (Finset.mem_filter.mp hs₂).1
        have hd₁ : digits s₁ = c := (Finset.mem_filter.mp hs₁).2
        have hd₂ : digits s₂ = c := (Finset.mem_filter.mp hs₂).2
        have hv_lt : v.1 < L'' := by
          by_contra hge
          have hge' : L'' ≤ v.1 := not_lt.mp hge
          let i : Fin (L - L'') := ⟨v.1 - L'', by omega⟩
          have hdi : digits s₁ i = digits s₂ i := by rw [hd₁, hd₂]
          have hidx : (⟨L'' + i.1, by omega⟩ : Fin m) = v := Fin.ext (by dsimp only [i]; omega)
          dsimp only [digits] at hdi
          rw [hidx] at hdi
          exact hne (sub_eq_zero.mpr hdi)
        exact hbase _ (Finset.mem_image_of_mem _ hs₁S) _ (Finset.mem_image_of_mem _ hs₂S)
          v hv_lt hzero hne
      have hunit : isUnitInvariantTwistedTree d E γ L ((piece c).image Units.val) := by
        refine ⟨u, ?_⟩
        have hEq : ((piece c).image Units.val).image (fun x => (u : TruncPoly F m) * x) =
            (piece c).image (fun s => (u * s : (TruncPoly F m)ˣ).val) := by
          ext z
          simp only [Finset.mem_image, Units.val_mul]
          constructor
          · rintro ⟨x, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩
          · rintro ⟨s, hs, rfl⟩; exact ⟨s.val, ⟨s, hs, rfl⟩, rfl⟩
        rw [hEq]
        exact htree
      exact ⟨hT_sub, htree, hunit⟩
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    subst hSe
    refine ⟨1, ∅, Nat.zero_le _, by simp, fun T hT => by simp at hT⟩

end TreeCoveringLift

/-! ## Section 5: Vieta Radial Bourgain Core Contradiction -/

section VietaRadialBourgainCore

/-- Elementary exponential threshold: for `q > 1`, `C > 0`, `γ > 0`, there exists `m₀` such that
`C < q ^ (γ * m)` for all `m ≥ m₀`. -/
private lemma exists_m_const_lt_rpow {q C γ : ℝ} (hq : 1 < q) (hC : 0 < C) (hγ : 0 < γ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → C < q ^ (γ * (m : ℝ)) := by
  have hq_pos : 0 < q := by linarith only [hq]
  have hlogq : 0 < Real.log q := Real.log_pos hq
  refine ⟨Nat.floor (max 0 (Real.log C / (γ * Real.log q))) + 1, fun m hm => ?_⟩
  have hm_gt : max 0 (Real.log C / (γ * Real.log q)) < (m : ℝ) := by
    have h1 := Nat.lt_floor_add_one (max 0 (Real.log C / (γ * Real.log q)))
    have h2 : ((Nat.floor (max 0 (Real.log C / (γ * Real.log q))) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hm
    push_cast at h2
    linarith only [h1, h2]
  have hlt : Real.log C / (γ * Real.log q) < (m : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hm_gt
  have hlog_lt : Real.log C < γ * (m : ℝ) * Real.log q := by
    have hmul := (div_lt_iff₀ (mul_pos hγ hlogq)).mp hlt
    linarith only [hmul]
  have hexp := Real.exp_lt_exp.mpr hlog_lt
  rw [Real.exp_log hC] at hexp
  have hrpow : q ^ (γ * (m : ℝ)) = Real.exp (γ * (m : ℝ) * Real.log q) := by
    rw [Real.rpow_def_of_pos hq_pos, mul_comm]
  rwa [hrpow]

/-- Fiber bound for the shifted monomial map `u ↦ a + t^{w₁} * u` on `(TruncPoly F m)ˣ`:
`|U| ≤ (Fintype.card F) ^ w₁ * |U.image (fun u => a + tPow w₁ * u.val)|`. -/
private lemma card_tPow_shift_image_ge {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m w₁ : ℕ} (a : TruncPoly F m) (U : Finset (TruncPoly F m)ˣ) :
    U.card ≤ (Fintype.card F) ^ w₁ * (U.image (fun u => a + tPow w₁ * u.val)).card := by
  let f : (TruncPoly F m)ˣ → TruncPoly F m := fun u => a + tPow w₁ * u.val
  have hfib : ∀ y ∈ U.image f, (U.filter (fun u => f u = y)).card ≤ (Fintype.card F) ^ w₁ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u₀, _, rfl⟩
    set Fy := U.filter (fun u => f u = f u₀)
    have hsub : Fy.image Units.val ⊆
        Finset.univ.filter (fun x : TruncPoly F m => m - w₁ ≤ polyVal (x - u₀.val)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      have heq : a + tPow w₁ * u.val = a + tPow w₁ * u₀.val := (Finset.mem_filter.mp hu).2
      have hmul : tPow w₁ * u.val = tPow w₁ * u₀.val := add_left_cancel heq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (le_polyVal_iff (Nat.sub_le m w₁)).mpr ?_⟩
      intro j hj
      let k : Fin m := ⟨w₁ + j.1, by omega⟩
      have hck := congrArg (fun p : TruncPoly F m => p.coeff k) hmul
      rw [tPow_mul_coeff, tPow_mul_coeff] at hck
      have hwk : w₁ ≤ k.1 := by dsimp only [k]; omega
      simp only [hwk, ↓reduceDIte] at hck
      have hidx : (⟨k.1 - w₁, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only [k]; omega)
      rw [hidx] at hck
      exact sub_eq_zero.mpr hck
    calc
      Fy.card = (Fy.image Units.val).card :=
        (Finset.card_image_of_injective Fy Units.val_injective).symm
      _ ≤ (Finset.univ.filter (fun x : TruncPoly F m => m - w₁ ≤ polyVal (x - u₀.val))).card :=
        Finset.card_le_card hsub
      _ ≤ (Fintype.card F) ^ w₁ := card_trunc_ball_le u₀.val
  have hsum : U.card = ∑ y ∈ U.image f, (U.filter (fun u => f u = y)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      U.card = ∑ _u ∈ U, 1 := by simp
      _ = ∑ u ∈ U, ∑ y ∈ U.image f, if f u = y then 1 else 0 := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [Finset.sum_ite_eq]
            simp [Finset.mem_image_of_mem f hu]
  rw [hsum]
  calc
    ∑ y ∈ U.image f, (U.filter (fun u => f u = y)).card
        ≤ ∑ _y ∈ U.image f, (Fintype.card F) ^ w₁ := Finset.sum_le_sum hfib
    _ = (U.image f).card * (Fintype.card F) ^ w₁ := by rw [Finset.sum_const, smul_eq_mul]
    _ = (Fintype.card F) ^ w₁ * (U.image f).card := mul_comm _ _

/-- Diagonal separation cardinality lower bound for any subset `W ⊆ U₀` when `U₀` is
`(κ_B, C_U)`-Frostman at scale `r₀ ≤ m`. -/
private lemma diagSep_subset_card_ge {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m r₀ : ℕ} (hr₀ : r₀ ≤ m) {U₀ W : Finset (TruncPoly F m)} {κ_B C_U : ℝ}
    (hW_sub : W ⊆ U₀) (hU_frost : IsFrostmanFinset κ_B C_U U₀)
    (hsep : C_U * (Fintype.card F : ℝ) ^ (-κ_B * (r₀ : ℝ)) * (U₀.card : ℝ) ≤
      (1 / 2 : ℝ) * (W.card : ℝ)) :
    (1 / 2 : ℝ) * (W.card : ℝ) ^ 2 ≤ ((diagSep W r₀).card : ℝ) := by
  set badPairs := (W ×ˢ W).filter (fun p => r₀ < polyVal (p.1 - p.2))
  have hsplit : (W ×ˢ W).card = (diagSep W r₀).card + badPairs.card := by
    have hdisj : Disjoint (diagSep W r₀) badPairs :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        have hp1 := (Finset.mem_filter.mp h1).2
        have hp2 := (Finset.mem_filter.mp h2).2
        omega
    have hunion : diagSep W r₀ ∪ badPairs = W ×ˢ W := by
      ext p
      simp only [diagSep, badPairs, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hle : polyVal (p.1 - p.2) ≤ r₀
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, Nat.lt_of_not_ge hle⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hbad_sum : (badPairs.card : ℝ) ≤ (W.card : ℝ) * ((1 / 2 : ℝ) * (W.card : ℝ)) := by
    have hnat : badPairs.card = ∑ u₁ ∈ W, (W.filter (fun u₂ => r₀ < polyVal (u₁ - u₂))).card := by
      simp only [badPairs, Finset.card_filter, Finset.sum_product]
    have hreal : (badPairs.card : ℝ) =
        ∑ u₁ ∈ W, ((W.filter (fun u₂ => r₀ < polyVal (u₁ - u₂))).card : ℝ) := by
      exact_mod_cast hnat
    rw [hreal]
    calc
      ∑ u₁ ∈ W, ((W.filter (fun u₂ => r₀ < polyVal (u₁ - u₂))).card : ℝ)
          ≤ ∑ _u₁ ∈ W, ((1 / 2 : ℝ) * (W.card : ℝ)) := by
            refine Finset.sum_le_sum fun u₁ _ => ?_
            have hsub : W.filter (fun u₂ => r₀ < polyVal (u₁ - u₂)) ⊆
                U₀.filter (fun u₂ => truncMap hr₀ u₂ = truncMap hr₀ u₁) := by
              intro u₂ hu₂
              rcases Finset.mem_filter.mp hu₂ with ⟨hu₂W, hgt⟩
              refine Finset.mem_filter.mpr ⟨hW_sub hu₂W, ?_⟩
              rw [truncMap_eq_iff_le_polyVal hr₀, polyVal_sub_comm]
              exact Nat.le_of_lt hgt
            calc
              ((W.filter (fun u₂ => r₀ < polyVal (u₁ - u₂))).card : ℝ)
                  ≤ ((U₀.filter (fun u₂ => truncMap hr₀ u₂ = truncMap hr₀ u₁)).card : ℝ) :=
                    Nat.cast_le.mpr (Finset.card_le_card hsub)
              _ ≤ C_U * (Fintype.card F : ℝ) ^ (-κ_B * (r₀ : ℝ)) * (U₀.card : ℝ) :=
                    hU_frost.2 r₀ hr₀ (truncMap hr₀ u₁)
              _ ≤ (1 / 2 : ℝ) * (W.card : ℝ) := hsep
      _ = (W.card : ℝ) * ((1 / 2 : ℝ) * (W.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hprod_r : ((W ×ˢ W).card : ℝ) = (W.card : ℝ) ^ 2 := by
    rw [Finset.card_product]; push_cast; ring
  have hsplit_r : ((W ×ˢ W).card : ℝ) = ((diagSep W r₀).card : ℝ) + (badPairs.card : ℝ) := by
    exact_mod_cast hsplit
  linarith only [hprod_r, hsplit_r, hbad_sum]

/-- **Vieta Projection Upper Bound via Shifted Product Set**:
If `W'' = U''.image (fun u => a + t^{w₁} * u.val)` and `P' ⊆ (W'' ×ˢ W'').image vietaMap`,
then `|(P'.image (projDir a))| ≤ |(U'' * U'')|`. -/
private lemma vieta_projDir_image_card_le_prod {F : Type*} [CommRing F] [DecidableEq F]
    {m w₁ : ℕ} (a : TruncPoly F m) (U'' : Finset (TruncPoly F m)ˣ)
    {P' : Finset (TruncPoly F m × TruncPoly F m)}
    (hP'_sub : P' ⊆ ((U''.image (fun u => a + tPow w₁ * u.val)) ×ˢ
                     (U''.image (fun u => a + tPow w₁ * u.val))).image
                       (fun p => vietaMap p.1 p.2)) :
    (P'.image (projDir a)).card ≤ (U'' * U'').card := by
  let ψ : (TruncPoly F m)ˣ → TruncPoly F m :=
    fun g => (tPow w₁ * tPow w₁) * g.val - a ^ 2
  have hsub : P'.image (projDir a) ⊆ (U'' * U'').image ψ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hzP', rfl⟩
    rcases Finset.mem_image.mp (hP'_sub hzP') with ⟨⟨x₁, x₂⟩, hx12, rfl⟩
    rcases Finset.mem_product.mp hx12 with ⟨hx₁, hx₂⟩
    rcases Finset.mem_image.mp hx₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨u₂, hu₂, rfl⟩
    refine Finset.mem_image.mpr ⟨u₁ * u₂, Finset.mul_mem_mul hu₁ hu₂, ?_⟩
    rw [vieta_projDir_identity]
    dsimp only [ψ]
    rw [Units.val_mul]
    ring
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Per-scale contradiction core for `vieta_radial_bourgain_core_contradiction` once Bourgain's
projection theorem has been instantiated at scale `m`. -/
private lemma vieta_radial_core_at_scale
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m r₀ w₁ : ℕ} (hr₀ : r₀ ≤ m)
    {β κ_B ε c c_B ε_B c_r w_rate : ℝ}
    (hε_pos : 0 < ε)
    (hr₀_le : (r₀ : ℝ) ≤ c_r * (m : ℝ))
    (hw₁_le : (w₁ : ℝ) ≤ w_rate * (m : ℝ))
    (h_diag : (32 / 3 : ℝ) * (Fintype.card F : ℝ) ^ ((3 * ε + w_rate) * (m : ℝ)) ≤
      (Fintype.card F : ℝ) ^ (κ_B * (r₀ : ℝ)))
    (h_P'card : (1024 / 9 : ℝ) * (Fintype.card F : ℝ) ^ ((4 * ε + 2 * w_rate + c_r) * (m : ℝ)) ≤
      (Fintype.card F : ℝ) ^ (ε_B * (m : ℝ)))
    (h_contra : (2 : ℝ) ^ 30 * (Fintype.card F : ℝ) ^ ((6 * c + 18 * ε) * (m : ℝ)) <
      (Fintype.card F : ℝ) ^ (c_B * (m : ℝ)))
    {U₀ : Finset (TruncPoly F m)}
    (hU_frost : IsFrostmanFinset κ_B ((Fintype.card F : ℝ) ^ (ε * (m : ℝ))) U₀)
    (hU_card : (Fintype.card F : ℝ) ^ ((β / 2 - ε) * (m : ℝ)) ≤ (U₀.card : ℝ))
    (a : TruncPoly F m)
    (hBourgain_a : ∀ P' : Finset (TruncPoly F m × TruncPoly F m),
      P' ⊆ (diagSep U₀ r₀).image (fun p => vietaMap p.1 p.2) →
      (Fintype.card F : ℝ) ^ (-ε_B * (m : ℝ)) *
          (((diagSep U₀ r₀).image (fun p => vietaMap p.1 p.2)).card : ℝ) ≤ (P'.card : ℝ) →
      (Fintype.card F : ℝ) ^ ((β / 2 + c_B) * (m : ℝ)) ≤ ((P'.image (projDir a)).card : ℝ))
    {U'_a V'_a : Finset (TruncPoly F m)ˣ} {E_a : Finset ((TruncPoly F m)ˣ × (TruncPoly F m)ˣ)}
    (hU'a_img : ∀ u ∈ U'_a, a + tPow w₁ * u.val ∈ U₀)
    (hE_sub : E_a ⊆ U'_a ×ˢ V'_a)
    (hE_dense : (Fintype.card F : ℝ) ^ (-ε * (m : ℝ)) * (U'_a.card : ℝ) * (V'_a.card : ℝ) ≤
      (E_a.card : ℝ))
    (hU'a_ge : (Fintype.card F : ℝ) ^ (-ε * (m : ℝ)) * (U₀.card : ℝ) ≤ (U'_a.card : ℝ))
    (hV'a_ge : (Fintype.card F : ℝ) ^ ((β / 2 - ε) * (m : ℝ)) ≤ (V'_a.card : ℝ))
    (hSE_lt : ((E_a.image (fun p => p.2 * p.1⁻¹)).card : ℝ) <
      (Fintype.card F : ℝ) ^ ((β / 2 + c) * (m : ℝ))) :
    False := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_gt1 : (1 : ℝ) < q := by
    dsimp only [q]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq_pos : 0 < q := by linarith only [hq_gt1]
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hU_pos : (0 : ℝ) < (U₀.card : ℝ) := Nat.cast_pos.mpr hU_frost.1.card_pos
  have hU'a_pos : (0 : ℝ) < (U'_a.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hq_pos _) hU_pos) hU'a_ge
  have hV'a_pos : (0 : ℝ) < (V'_a.card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hV'a_ge
  have hU'a_ne : U'_a.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hU'a_pos)
  have hV'a_ne : V'_a.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hV'a_pos)
  set P : Finset (TruncPoly F m × TruncPoly F m) :=
    (diagSep U₀ r₀).image (fun p => vietaMap p.1 p.2)
  -- Step 1: Multiplicative Graph BSG + Plünnecke–Ruzsa at `a`.
  set δ : ℝ := q ^ (-ε * (m : ℝ))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hq_pos _
  have hδ_le1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq_gt1.le (by nlinarith only [hε_pos, hm_nn])
  obtain ⟨U'', hU''_sub, _, hU''_ge, hprod_bd⟩ :=
    multiplicative_graph_bsg_pluennecke_product_bound hE_sub hδ_pos hδ_le1 hU'a_ne hV'a_ne hE_dense
  -- Step 3: Build dense `P' ⊆ P` from `W'' := a + t^{w₁} * U''`.
  set W'' : Finset (TruncPoly F m) := U''.image (fun u => a + tPow w₁ * u.val)
  have hW''_sub : W'' ⊆ U₀ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    exact hU'a_img u (hU''_sub hu)
  have hW''_ge : (3 / 16 : ℝ) * q ^ ((-2 * ε - w_rate) * (m : ℝ)) * (U₀.card : ℝ) ≤
      (W''.card : ℝ) := by
    have hfib : (U''.card : ℝ) ≤ q ^ (w₁ : ℝ) * (W''.card : ℝ) := by
      have hnat := card_tPow_shift_image_ge (w₁ := w₁) a U''
      have hreal : (U''.card : ℝ) ≤ (((Fintype.card F) ^ w₁ : ℕ) : ℝ) * (W''.card : ℝ) := by
        exact_mod_cast hnat
      have hcast : (((Fintype.card F) ^ w₁ : ℕ) : ℝ) = q ^ (w₁ : ℝ) := by
        rw [Nat.cast_pow, Real.rpow_natCast]
      rwa [hcast] at hreal
    have hU''_U₀ : (3 / 16 : ℝ) * q ^ (-2 * ε * (m : ℝ)) * (U₀.card : ℝ) ≤ (U''.card : ℝ) := by
      calc
        (3 / 16 : ℝ) * q ^ (-2 * ε * (m : ℝ)) * (U₀.card : ℝ)
            = (3 * δ / 16) * (q ^ (-ε * (m : ℝ)) * (U₀.card : ℝ)) := by
              dsimp only [δ]
              have hadd : q ^ (-ε * (m : ℝ)) * q ^ (-ε * (m : ℝ)) = q ^ (-2 * ε * (m : ℝ)) := by
                rw [← Real.rpow_add hq_pos]; congr 1; ring
              rw [← hadd]; ring
        _ ≤ (3 * δ / 16) * (U'_a.card : ℝ) :=
              mul_le_mul_of_nonneg_left hU'a_ge (by positivity)
        _ ≤ (U''.card : ℝ) := hU''_ge
    have hmul : q ^ (w_rate * (m : ℝ)) *
        ((3 / 16 : ℝ) * q ^ ((-2 * ε - w_rate) * (m : ℝ)) * (U₀.card : ℝ)) ≤
        q ^ (w_rate * (m : ℝ)) * (W''.card : ℝ) := by
      have hL : q ^ (w_rate * (m : ℝ)) *
          ((3 / 16 : ℝ) * q ^ ((-2 * ε - w_rate) * (m : ℝ)) * (U₀.card : ℝ)) =
          (3 / 16 : ℝ) * q ^ (-2 * ε * (m : ℝ)) * (U₀.card : ℝ) := by
        have hadd : q ^ (w_rate * (m : ℝ)) * q ^ ((-2 * ε - w_rate) * (m : ℝ)) =
            q ^ (-2 * ε * (m : ℝ)) := by
          rw [← Real.rpow_add hq_pos]; congr 1; ring
        calc
          q ^ (w_rate * (m : ℝ)) *
              ((3 / 16 : ℝ) * q ^ ((-2 * ε - w_rate) * (m : ℝ)) * (U₀.card : ℝ))
              = (3 / 16 : ℝ) *
                  (q ^ (w_rate * (m : ℝ)) * q ^ ((-2 * ε - w_rate) * (m : ℝ))) * (U₀.card : ℝ) := by
                ring
          _ = (3 / 16 : ℝ) * q ^ (-2 * ε * (m : ℝ)) * (U₀.card : ℝ) := by rw [hadd]
      have hR : q ^ (w₁ : ℝ) * (W''.card : ℝ) ≤ q ^ (w_rate * (m : ℝ)) * (W''.card : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq_gt1.le hw₁_le)
          (Nat.cast_nonneg _)
      linarith only [hL, hU''_U₀, hfib, hR]
    exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hq_pos _)
  have hdiag_W'' : (1 / 2 : ℝ) * (W''.card : ℝ) ^ 2 ≤ ((diagSep W'' r₀).card : ℝ) := by
    refine diagSep_subset_card_ge hr₀ hW''_sub hU_frost ?_
    have hcoeff : q ^ (ε * (m : ℝ)) * q ^ (-κ_B * (r₀ : ℝ)) ≤
        (3 / 32 : ℝ) * q ^ ((-2 * ε - w_rate) * (m : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right h_diag
        (Real.rpow_nonneg hq_pos.le ((-κ_B * (r₀ : ℝ)) + (-2 * ε - w_rate) * (m : ℝ)))
      have hL : (32 / 3 : ℝ) * q ^ ((3 * ε + w_rate) * (m : ℝ)) *
          q ^ (-κ_B * (r₀ : ℝ) + (-2 * ε - w_rate) * (m : ℝ)) =
          (32 / 3 : ℝ) * (q ^ (ε * (m : ℝ)) * q ^ (-κ_B * (r₀ : ℝ))) := by
        rw [mul_assoc, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; congr 2; ring
      have hR : q ^ (κ_B * (r₀ : ℝ)) *
          q ^ (-κ_B * (r₀ : ℝ) + (-2 * ε - w_rate) * (m : ℝ)) =
          q ^ ((-2 * ε - w_rate) * (m : ℝ)) := by
        rw [← Real.rpow_add hq_pos]; congr 1; ring
      linarith only [hmul, hL, hR]
    calc
      q ^ (ε * (m : ℝ)) * q ^ (-κ_B * (r₀ : ℝ)) * (U₀.card : ℝ)
          ≤ ((3 / 32 : ℝ) * q ^ ((-2 * ε - w_rate) * (m : ℝ))) * (U₀.card : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
      _ = (1 / 2 : ℝ) * ((3 / 16 : ℝ) * q ^ ((-2 * ε - w_rate) * (m : ℝ)) * (U₀.card : ℝ)) := by
            ring
      _ ≤ (1 / 2 : ℝ) * (W''.card : ℝ) := mul_le_mul_of_nonneg_left hW''_ge (by norm_num)
  set P' : Finset (TruncPoly F m × TruncPoly F m) :=
    (diagSep W'' r₀).image (fun p => vietaMap p.1 p.2)
  have hP'_sub_P : P' ⊆ P := by
    refine Finset.image_subset_image fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hpW, hsep⟩
    rcases Finset.mem_product.mp hpW with ⟨hp1, hp2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hW''_sub hp1, hW''_sub hp2⟩, hsep⟩
  have hP'_dense : q ^ (-ε_B * (m : ℝ)) * (P.card : ℝ) ≤ (P'.card : ℝ) := by
    have hD'_le : ((diagSep W'' r₀).card : ℝ) ≤ (2 * q ^ (r₀ : ℝ)) * (P'.card : ℝ) := by
      have hnat := vieta_diagSep_card_le (r₀ := r₀) W''
      have hreal : ((diagSep W'' r₀).card : ℝ) ≤
          ((2 * (Fintype.card F) ^ r₀ : ℕ) : ℝ) * (P'.card : ℝ) := by exact_mod_cast hnat
      have hcast : ((2 * (Fintype.card F) ^ r₀ : ℕ) : ℝ) = 2 * q ^ (r₀ : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Real.rpow_natCast]
      rwa [hcast] at hreal
    have hP_le_U2 : (P.card : ℝ) ≤ (U₀.card : ℝ) ^ 2 := by
      have hnat : P.card ≤ (U₀ ×ˢ U₀).card :=
        Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))
      rw [Finset.card_product] at hnat
      have hreal : (P.card : ℝ) ≤ (U₀.card : ℝ) * (U₀.card : ℝ) := by exact_mod_cast hnat
      linarith only [hreal, sq (U₀.card : ℝ)]
    have hW2_ge : (9 / 256 : ℝ) * q ^ ((-4 * ε - 2 * w_rate) * (m : ℝ)) * (U₀.card : ℝ) ^ 2 ≤
        (W''.card : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hW''_ge 2
      have hpow : (q ^ ((-2 * ε - w_rate) * (m : ℝ))) ^ 2 =
          q ^ ((-4 * ε - 2 * w_rate) * (m : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; push_cast; ring
      calc
        (9 / 256 : ℝ) * q ^ ((-4 * ε - 2 * w_rate) * (m : ℝ)) * (U₀.card : ℝ) ^ 2
            = ((3 / 16 : ℝ) * q ^ ((-2 * ε - w_rate) * (m : ℝ)) * (U₀.card : ℝ)) ^ 2 := by
              rw [mul_pow, mul_pow, hpow]; ring
        _ ≤ (W''.card : ℝ) ^ 2 := hsq
    have hP'_ge_U2 : (9 / 1024 : ℝ) * q ^ ((-4 * ε - 2 * w_rate - c_r) * (m : ℝ)) *
        (U₀.card : ℝ) ^ 2 ≤ (P'.card : ℝ) := by
      have hmul : (4 * q ^ (c_r * (m : ℝ))) *
          ((9 / 1024 : ℝ) * q ^ ((-4 * ε - 2 * w_rate - c_r) * (m : ℝ)) * (U₀.card : ℝ) ^ 2) ≤
          (4 * q ^ (c_r * (m : ℝ))) * (P'.card : ℝ) := by
        have hL : (4 * q ^ (c_r * (m : ℝ))) *
            ((9 / 1024 : ℝ) * q ^ ((-4 * ε - 2 * w_rate - c_r) * (m : ℝ)) * (U₀.card : ℝ) ^ 2) =
            (9 / 256 : ℝ) * q ^ ((-4 * ε - 2 * w_rate) * (m : ℝ)) * (U₀.card : ℝ) ^ 2 := by
          have hadd : q ^ (c_r * (m : ℝ)) * q ^ ((-4 * ε - 2 * w_rate - c_r) * (m : ℝ)) =
              q ^ ((-4 * ε - 2 * w_rate) * (m : ℝ)) := by
            rw [← Real.rpow_add hq_pos]; congr 1; ring
          calc
            (4 * q ^ (c_r * (m : ℝ))) *
                ((9 / 1024 : ℝ) * q ^ ((-4 * ε - 2 * w_rate - c_r) * (m : ℝ)) *
                  (U₀.card : ℝ) ^ 2)
                = (9 / 256 : ℝ) *
                    (q ^ (c_r * (m : ℝ)) * q ^ ((-4 * ε - 2 * w_rate - c_r) * (m : ℝ))) *
                    (U₀.card : ℝ) ^ 2 := by ring
            _ = (9 / 256 : ℝ) * q ^ ((-4 * ε - 2 * w_rate) * (m : ℝ)) * (U₀.card : ℝ) ^ 2 := by
                  rw [hadd]
        have hR : 4 * q ^ (r₀ : ℝ) * (P'.card : ℝ) ≤ 4 * q ^ (c_r * (m : ℝ)) * (P'.card : ℝ) := by
          have hq_r : q ^ (r₀ : ℝ) ≤ q ^ (c_r * (m : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hq_gt1.le hr₀_le
          gcongr
        linarith only [hL, hW2_ge, hdiag_W'', hD'_le, hR]
      exact le_of_mul_le_mul_left hmul (by positivity)
    have hcoeff : q ^ (-ε_B * (m : ℝ)) ≤
        (9 / 1024 : ℝ) * q ^ ((-4 * ε - 2 * w_rate - c_r) * (m : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right h_P'card
        (Real.rpow_nonneg hq_pos.le ((-ε_B - 4 * ε - 2 * w_rate - c_r) * (m : ℝ)))
      have hL : (1024 / 9 : ℝ) * q ^ ((4 * ε + 2 * w_rate + c_r) * (m : ℝ)) *
          q ^ ((-ε_B - 4 * ε - 2 * w_rate - c_r) * (m : ℝ)) =
          (1024 / 9 : ℝ) * q ^ (-ε_B * (m : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add hq_pos]; congr 2; ring
      have hR : q ^ (ε_B * (m : ℝ)) *
          q ^ ((-ε_B - 4 * ε - 2 * w_rate - c_r) * (m : ℝ)) =
          q ^ ((-4 * ε - 2 * w_rate - c_r) * (m : ℝ)) := by
        rw [← Real.rpow_add hq_pos]; congr 1; ring
      linarith only [hmul, hL, hR]
    calc
      q ^ (-ε_B * (m : ℝ)) * (P.card : ℝ)
          ≤ ((9 / 1024 : ℝ) * q ^ ((-4 * ε - 2 * w_rate - c_r) * (m : ℝ))) * (U₀.card : ℝ) ^ 2 :=
            mul_le_mul hcoeff hP_le_U2 (Nat.cast_nonneg _) (by positivity)
      _ ≤ (P'.card : ℝ) := hP'_ge_U2
  -- Step 4: Combine Bourgain lower bound with Vieta + BSG-Plünnecke upper bound.
  have hlow := hBourgain_a P' hP'_sub_P hP'_dense
  have hproj_le_prod : ((P'.image (projDir a)).card : ℝ) ≤ ((U'' * U'').card : ℝ) := by
    refine Nat.cast_le.mpr (vieta_projDir_image_card_le_prod (w₁ := w₁) a U'' ?_)
    exact Finset.image_subset_image (Finset.filter_subset _ _)
  have hU'a_low : q ^ ((β / 2 - 2 * ε) * (m : ℝ)) ≤ (U'_a.card : ℝ) := by
    calc
      q ^ ((β / 2 - 2 * ε) * (m : ℝ))
          = q ^ (-ε * (m : ℝ)) * q ^ ((β / 2 - ε) * (m : ℝ)) := by
            rw [← Real.rpow_add hq_pos]; congr 1; ring
      _ ≤ q ^ (-ε * (m : ℝ)) * (U₀.card : ℝ) :=
            mul_le_mul_of_nonneg_left hU_card (Real.rpow_nonneg hq_pos.le _)
      _ ≤ (U'_a.card : ℝ) := hU'a_ge
  have hprod_upper : ((U'' * U'').card : ℝ) < q ^ ((β / 2 + c_B) * (m : ℝ)) := by
    set S_E := E_a.image (fun p => p.2 * p.1⁻¹)
    have hrew : ((2 : ℝ) ^ 30 / δ ^ 11) *
        ((S_E.card : ℝ) / (U'_a.card : ℝ)) ^ 6 *
        ((U'_a.card : ℝ) / (V'_a.card : ℝ)) ^ 3 * (U'_a.card : ℝ) =
        (2 : ℝ) ^ 30 * (δ ^ 11)⁻¹ * (S_E.card : ℝ) ^ 6 *
          (((U'_a.card : ℝ) ^ 2)⁻¹ * ((V'_a.card : ℝ) ^ 3)⁻¹) := by
      field_simp [hδ_pos.ne', hU'a_pos.ne', hV'a_pos.ne']
    have hδ11 : (δ ^ 11)⁻¹ = q ^ (11 * ε * (m : ℝ)) := by
      dsimp only [δ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, ← Real.rpow_neg hq_pos.le]
      congr 1; push_cast; ring
    have hSE6 : (S_E.card : ℝ) ^ 6 ≤ q ^ ((3 * β + 6 * c) * (m : ℝ)) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hSE_lt.le 6
      have hpow : (q ^ ((β / 2 + c) * (m : ℝ))) ^ 6 = q ^ ((3 * β + 6 * c) * (m : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; push_cast; ring
      rwa [hpow] at h1
    have hU2inv : ((U'_a.card : ℝ) ^ 2)⁻¹ ≤ q ^ ((-β + 4 * ε) * (m : ℝ)) := by
      have h1 : q ^ ((β - 4 * ε) * (m : ℝ)) ≤ (U'_a.card : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hq_pos.le _) hU'a_low 2
        have hpow : (q ^ ((β / 2 - 2 * ε) * (m : ℝ))) ^ 2 = q ^ ((β - 4 * ε) * (m : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; push_cast; ring
        rwa [hpow] at hsq
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos hq_pos _) h1
      rw [← Real.rpow_neg hq_pos.le] at hinv
      have hexp : -((β - 4 * ε) * (m : ℝ)) = (-β + 4 * ε) * (m : ℝ) := by ring
      rwa [hexp] at hinv
    have hV3inv : ((V'_a.card : ℝ) ^ 3)⁻¹ ≤ q ^ ((-3 * β / 2 + 3 * ε) * (m : ℝ)) := by
      have h1 : q ^ ((3 * β / 2 - 3 * ε) * (m : ℝ)) ≤ (V'_a.card : ℝ) ^ 3 := by
        have hcu := pow_le_pow_left₀ (Real.rpow_nonneg hq_pos.le _) hV'a_ge 3
        have hpow : (q ^ ((β / 2 - ε) * (m : ℝ))) ^ 3 = q ^ ((3 * β / 2 - 3 * ε) * (m : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; push_cast; ring
        rwa [hpow] at hcu
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos hq_pos _) h1
      rw [← Real.rpow_neg hq_pos.le] at hinv
      have hexp : -((3 * β / 2 - 3 * ε) * (m : ℝ)) = (-3 * β / 2 + 3 * ε) * (m : ℝ) := by ring
      rwa [hexp] at hinv
    have hcomb : ((U'' * U'').card : ℝ) ≤
        (2 : ℝ) ^ 30 * q ^ ((6 * c + 18 * ε) * (m : ℝ)) * q ^ ((β / 2) * (m : ℝ)) := by
      calc
        ((U'' * U'').card : ℝ)
            ≤ (2 : ℝ) ^ 30 * (δ ^ 11)⁻¹ * (S_E.card : ℝ) ^ 6 *
                (((U'_a.card : ℝ) ^ 2)⁻¹ * ((V'_a.card : ℝ) ^ 3)⁻¹) := by
              rw [← hrew]; exact hprod_bd
        _ ≤ (2 : ℝ) ^ 30 * q ^ (11 * ε * (m : ℝ)) * q ^ ((3 * β + 6 * c) * (m : ℝ)) *
              (q ^ ((-β + 4 * ε) * (m : ℝ)) * q ^ ((-3 * β / 2 + 3 * ε) * (m : ℝ))) := by
              rw [hδ11]
              have h1 : (2 : ℝ) ^ 30 * q ^ (11 * ε * (m : ℝ)) * (S_E.card : ℝ) ^ 6 ≤
                  (2 : ℝ) ^ 30 * q ^ (11 * ε * (m : ℝ)) * q ^ ((3 * β + 6 * c) * (m : ℝ)) :=
                mul_le_mul_of_nonneg_left hSE6 (by positivity)
              have h2 : ((U'_a.card : ℝ) ^ 2)⁻¹ * ((V'_a.card : ℝ) ^ 3)⁻¹ ≤
                  q ^ ((-β + 4 * ε) * (m : ℝ)) * q ^ ((-3 * β / 2 + 3 * ε) * (m : ℝ)) :=
                mul_le_mul hU2inv hV3inv (by positivity) (by positivity)
              exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (2 : ℝ) ^ 30 * q ^ ((6 * c + 18 * ε) * (m : ℝ)) * q ^ ((β / 2) * (m : ℝ)) := by
              rw [mul_assoc ((2 : ℝ) ^ 30), mul_assoc ((2 : ℝ) ^ 30),
                ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos,
                mul_assoc ((2 : ℝ) ^ 30), ← Real.rpow_add hq_pos]
              congr 2; ring
    have hlt := mul_lt_mul_of_pos_right h_contra (Real.rpow_pos_of_pos hq_pos ((β / 2) * (m : ℝ)))
    have hR : q ^ (c_B * (m : ℝ)) * q ^ ((β / 2) * (m : ℝ)) = q ^ ((β / 2 + c_B) * (m : ℝ)) := by
      rw [← Real.rpow_add hq_pos]; congr 1; ring
    linarith only [hcomb, hlt, hR]
  linarith only [hlow, hproj_le_prod, hprod_upper]

/-- **Vieta Radial Bourgain Core Contradiction (Crowning Tier 1 Theorem of Part I)**:
Uniform over every compact parameter box `β ≤ β_max < 2`, `κ_A_min ≤ κ_A ≤ 1`,
`κ_B_min ≤ κ_B ≤ 1`, `ε_T_min ≤ ε_T`: produces explicit positive constants
`(c, ε, δ_P, c_star, w_rate, m₀)` such that at every post-frame scale `m ≥ m₀`, if:
1. `U₀ ⊆ TruncPoly F m` is `(κ_B, q^{ε m})`-Frostman with `|U₀| ≥ q^{(β/2 - ε) m}`;
2. `X₀ ⊆ TruncPoly F m` is `(κ_A, q^{ε m})`-Frostman and avoids depth-`⌈δ_P m⌉` projective
   cross-ratio trees (with shell cutoff `r_* ≤ c_star m`) up to `q^{-ε_T m} |X₀|`;
3. For every `a ∈ X₀`, there exist a shift `w₁ ≤ w_rate * m`, unit sets `U'_a, V'_a ⊆ (TruncPoly F m)ˣ`
   with `a + t^{w₁} * U'_a ⊆ U₀`, and a dense graph `E_a ⊆ U'_a ×ˢ V'_a` (`|E_a| ≥ q^{-ε m} |U'_a| |V'_a|`,
   `|U'_a| ≥ q^{-ε m} |U₀|`, `|V'_a| ≥ q^{(β/2 - ε) m}`) whose restricted quotient set `S_{E_a}`
   has cardinality `< q^{(β/2 + c) m}`;
then `False` (contradiction via `discretized_bourgain_projection_compact_box` +
`multiplicative_graph_bsg_pluennecke_product_bound` + `vieta_projDir_identity` +
`vieta_image_frostman2D`). -/
theorem vieta_radial_bourgain_core_contradiction
    (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
    [CharP F p] [Algebra (ZMod p) F]
    (β_max κ_A_min : ℝ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < 2)
    (hκA_pos : 0 < κ_A_min) (hκA_le : κ_A_min ≤ 1) :
    ∃ δ_P : ℝ,
      0 < δ_P ∧
      ∀ (κ_B_min ε_T_min : ℝ),
        0 < κ_B_min → 0 < ε_T_min →
        ∃ (c ε c_star w_rate : ℝ) (m₀ : ℕ),
          0 < c ∧ 0 < ε ∧ 0 < c_star ∧ c_star ≤ δ_P / 16 ∧ c_star < 1 / 2 ∧ 0 < w_rate ∧
          ∀ (β κ_A κ_B ε_T : ℝ),
            β ≤ β_max → κ_A_min ≤ κ_A → κ_A ≤ 1 → κ_B_min ≤ κ_B → κ_B ≤ 1 → ε_T_min ≤ ε_T →
            ∀ (m : ℕ), m₀ ≤ m →
              ∀ (U₀ X₀ : Finset (TruncPoly F m)),
                IsFrostmanFinset κ_B ((Fintype.card F : ℝ) ^ (ε * (m : ℝ))) U₀ →
                (Fintype.card F : ℝ) ^ ((β / 2 - ε) * (m : ℝ)) ≤ (U₀.card : ℝ) →
                IsFrostmanFinset κ_A ((Fintype.card F : ℝ) ^ (ε * (m : ℝ))) X₀ →
                (∀ (r_star : ℕ) (hr : r_star < m), (r_star : ℝ) ≤ c_star * (m : ℝ) →
                  ∀ (x₁ x₂ : TruncPoly F m), polyVal (x₂ - x₁) ≤ r_star →
                  ∀ (d : ℕ) (E : Subfield F) (γ : Fˣ), isAdmissibleTreeParam d E →
                  ∀ (S_T : Finset (TruncPoly F m)), S_T ⊆ X₀ →
                    isProjCrossRatioTree d E γ (Nat.ceil (δ_P * (m : ℝ))) r_star hr x₁ x₂ S_T →
                    (S_T.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (-ε_T * (m : ℝ)) * (X₀.card : ℝ)) →
                (∀ a ∈ X₀, ∃ (w₁ : ℕ) (U'_a V'_a : Finset (TruncPoly F m)ˣ)
                  (E_a : Finset ((TruncPoly F m)ˣ × (TruncPoly F m)ˣ)),
                  (w₁ : ℝ) ≤ w_rate * (m : ℝ) ∧
                  (∀ u ∈ U'_a, a + tPow w₁ * u.val ∈ U₀) ∧
                  E_a ⊆ U'_a ×ˢ V'_a ∧
                  (Fintype.card F : ℝ) ^ (-ε * (m : ℝ)) * (U'_a.card : ℝ) * (V'_a.card : ℝ) ≤
                    (E_a.card : ℝ) ∧
                  (Fintype.card F : ℝ) ^ (-ε * (m : ℝ)) * (U₀.card : ℝ) ≤ (U'_a.card : ℝ) ∧
                  (Fintype.card F : ℝ) ^ ((β / 2 - ε) * (m : ℝ)) ≤ (V'_a.card : ℝ) ∧
                  ((E_a.image (fun p => p.2 * p.1⁻¹)).card : ℝ) <
                    (Fintype.card F : ℝ) ^ ((β / 2 + c) * (m : ℝ))) →
                False := by
  let δ_P : ℝ := CharpProjections.bourgainTreeDepth p F β_max κ_A_min
  have hδP_pos : 0 < δ_P := by
    obtain ⟨_, _, _, _, _, _, hδP, _, _, _, _⟩ :=
      CharpProjections.discretized_bourgain_projection_explicit_deltaP p F
        (β_max / 2) β_max κ_A_min 1
        (by linarith only [hβ_pos]) (by linarith only [hβ_pos]) hβ_lt hκA_pos hκA_le zero_lt_one
    exact hδP
  refine ⟨δ_P, hδP_pos, fun κ_B_min ε_T_min hκB_pos hεT_pos => ?_⟩
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_gt1 : (1 : ℝ) < q := by
    dsimp only [q]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq_pos : 0 < q := by linarith only [hq_gt1]
  set s_min : ℝ := min κ_B_min (β_max / 2)
  have hs_min_pos : 0 < s_min := lt_min hκB_pos (by linarith only [hβ_pos])
  have hs_min_le_β : s_min ≤ β_max :=
    le_trans (min_le_right _ _) (by linarith only [hβ_pos])
  obtain ⟨c_B, ε_B, c_star, m_B, hcB_pos, hεB_pos, _, hc_star_pos, hc_star_δP, hc_star_lt, hBourgain⟩ :=
    CharpProjections.discretized_bourgain_projection_explicit_deltaP p F
      s_min β_max κ_A_min ε_T_min hs_min_pos hs_min_le_β hβ_lt hκA_pos hκA_le hεT_pos
  set c_r : ℝ := min (1 / 4) (ε_B / 40)
  have hc_r_pos : 0 < c_r := lt_min (by norm_num) (by positivity)
  have hc_r_le_quarter : c_r ≤ 1 / 4 := min_le_left _ _
  have hc_r_le_eB : c_r ≤ ε_B / 40 := min_le_right _ _
  set w_rate : ℝ := min (ε_B / 40) (κ_B_min * c_r / 8)
  have hw_rate_pos : 0 < w_rate := lt_min (by positivity) (by positivity)
  have hw_rate_le_eB : w_rate ≤ ε_B / 40 := min_le_left _ _
  have hw_rate_le_kB : w_rate ≤ κ_B_min * c_r / 8 := min_le_right _ _
  set ε : ℝ := min (ε_B / 40) (min (κ_B_min * c_r / 24) (c_B / 72))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε_le_eB : ε ≤ ε_B / 40 := min_le_left _ _
  have hε_le_kB : ε ≤ κ_B_min * c_r / 24 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_cB : ε ≤ c_B / 72 := (min_le_right _ _).trans (min_le_right _ _)
  set c : ℝ := c_B / 24
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  obtain ⟨m₁, hm₁⟩ := exists_m_const_lt_rpow hq_gt1 (C := (32 / 3 : ℝ) * q)
    (γ := κ_B_min * c_r / 2) (by positivity) (by positivity)
  obtain ⟨m₂, hm₂⟩ := exists_m_const_lt_rpow hq_gt1 (C := 8)
    (γ := ε_B / 4) (by norm_num) (by positivity)
  obtain ⟨m₃, hm₃⟩ := exists_m_const_lt_rpow hq_gt1 (C := 4)
    (γ := ε_B / 4) (by norm_num) (by positivity)
  obtain ⟨m₄, hm₄⟩ := exists_m_const_lt_rpow hq_gt1 (C := (1024 / 9 : ℝ))
    (γ := ε_B / 4) (by norm_num) (by positivity)
  obtain ⟨m₅, hm₅⟩ := exists_m_const_lt_rpow hq_gt1 (C := (2 : ℝ) ^ 30)
    (γ := c_B / 2) (by positivity) (by positivity)
  set m₀ : ℕ := max (max m_B 1) (max (max m₁ m₂) (max m₃ (max m₄ m₅)))
  refine ⟨c, ε, c_star, w_rate, m₀, hc_pos, hε_pos, hc_star_pos, hc_star_δP, hc_star_lt,
    hw_rate_pos, ?_⟩
  intro β κ_A κ_B ε_T hβ_le hκA_ge hκA_le1 hκB_ge hκB_le1 hεT_ge m hm U₀ X₀
    hU_frost hU_card hX_frost hX_tree hrad
  have hm_B : m_B ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm_1 : 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm_m1 : m₁ ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hm)
  have hm_m2 : m₂ ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hm)
  have hm_m3 : m₃ ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hm)
  have hm_m4 : m₄ ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))
  have hm_m5 : m₅ ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set r₀ : ℕ := Nat.floor (c_r * (m : ℝ))
  have hr₀_le : (r₀ : ℝ) ≤ c_r * (m : ℝ) := Nat.floor_le (by positivity)
  have hr₀_gt : c_r * (m : ℝ) - 1 < (r₀ : ℝ) := by
    have := Nat.lt_floor_add_one (c_r * (m : ℝ)); linarith only [this]
  have hr₀_m : r₀ ≤ m := by
    have : (r₀ : ℝ) ≤ (m : ℝ) := by nlinarith only [hr₀_le, hc_r_le_quarter, hm_pos]
    exact_mod_cast this
  -- Upgrade `X₀` Frostman constant from `q^{ε m}` to `q^{ε_B m}`.
  have hX_frost_B : IsFrostmanFinset κ_A (q ^ (ε_B * (m : ℝ))) X₀ := by
    refine ⟨hX_frost.1, fun k hk y => ?_⟩
    have hq_e : q ^ (ε * (m : ℝ)) ≤ q ^ (ε_B * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by nlinarith only [hε_le_eB, hεB_pos, hm_pos])
    exact (hX_frost.2 k hk y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq_e (Real.rpow_nonneg hq_pos.le _))
        (Nat.cast_nonneg _))
  -- Verify the 5 exponential threshold inequalities for `vieta_radial_core_at_scale`.
  have h_diag : (32 / 3 : ℝ) * q ^ ((3 * ε + w_rate) * (m : ℝ)) ≤ q ^ (κ_B * (r₀ : ℝ)) := by
    have h1 := (hm₁ m hm_m1).le
    have hq_kB : q ^ κ_B ≤ q :=
      (Real.rpow_le_rpow_of_exponent_le hq_gt1.le hκB_le1).trans (Real.rpow_one q).le
    have h2 : (32 / 3 : ℝ) * q ^ κ_B ≤ q ^ (κ_B_min * c_r / 2 * (m : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_left hq_kB (by norm_num)) h1
    have h3 : (32 / 3 : ℝ) ≤ q ^ (κ_B_min * c_r / 2 * (m : ℝ) - κ_B) := by
      rw [Real.rpow_sub hq_pos, le_div_iff₀ (Real.rpow_pos_of_pos hq_pos _)]
      exact h2
    have h4 := mul_le_mul_of_nonneg_right h3
      (Real.rpow_nonneg hq_pos.le ((3 * ε + w_rate) * (m : ℝ)))
    have hexp : (κ_B_min * c_r / 2 * (m : ℝ) - κ_B) + (3 * ε + w_rate) * (m : ℝ) ≤
        κ_B * (r₀ : ℝ) := by
      have hκ_pos : 0 < κ_B := lt_of_lt_of_le hκB_pos hκB_ge
      have hcr_m : κ_B_min * c_r * (m : ℝ) ≤ κ_B * (c_r * (m : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right hκB_ge (mul_nonneg hc_r_pos.le hm_pos.le)
        linarith only [h1, mul_assoc κ_B_min c_r (m : ℝ)]
      nlinarith only [hε_le_kB, hw_rate_le_kB, hr₀_gt, hcr_m, hκ_pos, hm_pos]
    calc
      (32 / 3 : ℝ) * q ^ ((3 * ε + w_rate) * (m : ℝ))
          ≤ q ^ (κ_B_min * c_r / 2 * (m : ℝ) - κ_B) * q ^ ((3 * ε + w_rate) * (m : ℝ)) := h4
      _ = q ^ ((κ_B_min * c_r / 2 * (m : ℝ) - κ_B) + (3 * ε + w_rate) * (m : ℝ)) :=
            (Real.rpow_add hq_pos _ _).symm
      _ ≤ q ^ (κ_B * (r₀ : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp
  have h_frost : 8 * q ^ ((2 * ε + 5 * c_r) * (m : ℝ)) ≤ q ^ (ε_B * (m : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right (hm₂ m hm_m2).le
      (Real.rpow_nonneg hq_pos.le ((2 * ε + 5 * c_r) * (m : ℝ)))
    rw [← Real.rpow_add hq_pos] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hq_gt1.le
      (by nlinarith only [hε_le_eB, hc_r_le_eB, hεB_pos, hm_pos]))
  have h_Pcard : 4 * q ^ ((2 * ε + c_r) * (m : ℝ)) ≤ q ^ (ε_B * (m : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right (hm₃ m hm_m3).le
      (Real.rpow_nonneg hq_pos.le ((2 * ε + c_r) * (m : ℝ)))
    rw [← Real.rpow_add hq_pos] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hq_gt1.le
      (by nlinarith only [hε_le_eB, hc_r_le_eB, hεB_pos, hm_pos]))
  have h_P'card : (1024 / 9 : ℝ) * q ^ ((4 * ε + 2 * w_rate + c_r) * (m : ℝ)) ≤
      q ^ (ε_B * (m : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right (hm₄ m hm_m4).le
      (Real.rpow_nonneg hq_pos.le ((4 * ε + 2 * w_rate + c_r) * (m : ℝ)))
    rw [← Real.rpow_add hq_pos] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hq_gt1.le
      (by nlinarith only [hε_le_eB, hw_rate_le_eB, hc_r_le_eB, hεB_pos, hm_pos]))
  have h_contra : (2 : ℝ) ^ 30 * q ^ ((6 * c + 18 * ε) * (m : ℝ)) < q ^ (c_B * (m : ℝ)) := by
    have h1 := mul_lt_mul_of_pos_right (hm₅ m hm_m5)
      (Real.rpow_pos_of_pos hq_pos ((6 * c + 18 * ε) * (m : ℝ)))
    rw [← Real.rpow_add hq_pos] at h1
    exact lt_of_lt_of_le h1 (Real.rpow_le_rpow_of_exponent_le hq_gt1.le
      (by dsimp only [c]; nlinarith only [hε_le_cB, hcB_pos, hm_pos]))
  -- Build `P` and extract a good direction `a ∈ Y ⊆ X₀` from Bourgain's projection theorem.
  have hκ_nn : 0 ≤ κ_B := le_trans hκB_pos.le hκB_ge
  have hs_le : s_min ≤ 2 * κ_B := by
    have h1 : s_min ≤ κ_B_min := min_le_left _ _
    linarith only [h1, hκB_ge, hκB_pos]
  -- Check `P` satisfies Bourgain's hypotheses and apply `hBourgain` to get nonempty `Y ⊆ X₀`.
  have hdiag_U₀ : (1 / 2 : ℝ) * (U₀.card : ℝ) ^ 2 ≤ ((diagSep U₀ r₀).card : ℝ) := by
    refine diagSep_subset_card_ge hr₀_m Subset.rfl hU_frost ?_
    have hq_le : 2 * q ^ (ε * (m : ℝ)) ≤ q ^ (κ_B * (r₀ : ℝ)) := by
      have h1 : q ^ (ε * (m : ℝ)) ≤ q ^ ((3 * ε + w_rate) * (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by nlinarith only [hε_pos, hw_rate_pos, hm_pos])
      linarith only [h1, h_diag, Real.rpow_pos_of_pos hq_pos (ε * (m : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right hq_le (Real.rpow_nonneg hq_pos.le (-κ_B * (r₀ : ℝ)))
    have hR : q ^ (κ_B * (r₀ : ℝ)) * q ^ (-κ_B * (r₀ : ℝ)) = 1 := by
      rw [← Real.rpow_add hq_pos]; simp
    rw [hR] at hmul
    exact mul_le_mul_of_nonneg_right (by linarith only [hmul]) (Nat.cast_nonneg _)
  set P : Finset (TruncPoly F m × TruncPoly F m) :=
    (diagSep U₀ r₀).image (fun p => vietaMap p.1 p.2)
  have hP_frost_raw := vieta_image_frostman2D hκ_nn hs_min_pos.le hs_le hU_frost hdiag_U₀
  have hP_frost : IsFrostmanFinset2D s_min (q ^ (ε_B * (m : ℝ))) P := by
    refine ⟨hP_frost_raw.1, fun k hk y => ?_⟩
    have hsq : (q ^ (ε * (m : ℝ))) ^ 2 = q ^ (2 * ε * (m : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; push_cast; ring
    have h5 : q ^ ((4 * κ_B + 1) * (r₀ : ℝ)) ≤ q ^ (5 * c_r * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hq_gt1.le
        (by nlinarith only [hκB_le1, hr₀_le, Nat.cast_nonneg (α := ℝ) r₀])
    have hconst : 8 * (q ^ (ε * (m : ℝ))) ^ 2 * q ^ ((4 * κ_B + 1) * (r₀ : ℝ)) ≤
        q ^ (ε_B * (m : ℝ)) := by
      calc
        8 * (q ^ (ε * (m : ℝ))) ^ 2 * q ^ ((4 * κ_B + 1) * (r₀ : ℝ))
            ≤ 8 * q ^ (2 * ε * (m : ℝ)) * q ^ (5 * c_r * (m : ℝ)) := by rw [hsq]; gcongr
        _ = 8 * (q ^ (2 * ε * (m : ℝ)) * q ^ (5 * c_r * (m : ℝ))) := by ring
        _ = 8 * q ^ ((2 * ε + 5 * c_r) * (m : ℝ)) := by
              rw [← Real.rpow_add hq_pos]; congr 2; ring
        _ ≤ q ^ (ε_B * (m : ℝ)) := h_frost
    exact (hP_frost_raw.2 k hk y).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hq_pos.le _)) (Nat.cast_nonneg _))
  have hP_card : q ^ ((β - ε_B) * (m : ℝ)) ≤ (P.card : ℝ) := by
    have hD_le : ((diagSep U₀ r₀).card : ℝ) ≤ (2 * q ^ (r₀ : ℝ)) * (P.card : ℝ) := by
      have hnat := vieta_diagSep_card_le (r₀ := r₀) U₀
      have hreal : ((diagSep U₀ r₀).card : ℝ) ≤
          ((2 * (Fintype.card F) ^ r₀ : ℕ) : ℝ) * (P.card : ℝ) := by exact_mod_cast hnat
      have hcast : ((2 * (Fintype.card F) ^ r₀ : ℕ) : ℝ) = 2 * q ^ (r₀ : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Real.rpow_natCast]
      rwa [hcast] at hreal
    have hU2_le : (U₀.card : ℝ) ^ 2 ≤ 4 * q ^ (r₀ : ℝ) * (P.card : ℝ) := by
      linarith only [hdiag_U₀, hD_le]
    have hU2_ge : q ^ ((β - 2 * ε) * (m : ℝ)) ≤ (U₀.card : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hq_pos.le _) hU_card 2
      have hpow : (q ^ ((β / 2 - ε) * (m : ℝ))) ^ 2 = q ^ ((β - 2 * ε) * (m : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; push_cast; ring
      rwa [hpow] at hsq
    have hmul : (4 * q ^ (c_r * (m : ℝ))) * q ^ ((β - ε_B) * (m : ℝ)) ≤
        (4 * q ^ (c_r * (m : ℝ))) * (P.card : ℝ) := by
      have hL : 4 * q ^ (c_r * (m : ℝ)) * q ^ ((β - ε_B) * (m : ℝ)) ≤
          q ^ ((β - 2 * ε) * (m : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right h_Pcard
          (Real.rpow_nonneg hq_pos.le ((β - ε_B - 2 * ε) * (m : ℝ)))
        have hL' : 4 * q ^ ((2 * ε + c_r) * (m : ℝ)) * q ^ ((β - ε_B - 2 * ε) * (m : ℝ)) =
            4 * q ^ (c_r * (m : ℝ)) * q ^ ((β - ε_B) * (m : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hq_pos, mul_assoc, ← Real.rpow_add hq_pos]
          congr 2; ring
        have hR' : q ^ (ε_B * (m : ℝ)) * q ^ ((β - ε_B - 2 * ε) * (m : ℝ)) =
            q ^ ((β - 2 * ε) * (m : ℝ)) := by
          rw [← Real.rpow_add hq_pos]; congr 1; ring
        linarith only [h1, hL', hR']
      have hR : 4 * q ^ (r₀ : ℝ) * (P.card : ℝ) ≤ 4 * q ^ (c_r * (m : ℝ)) * (P.card : ℝ) := by
        have hq_r : q ^ (r₀ : ℝ) ≤ q ^ (c_r * (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq_gt1.le hr₀_le
        gcongr
      linarith only [hL, hU2_ge, hU2_le, hR]
    exact le_of_mul_le_mul_left hmul (by positivity)
  obtain ⟨Y, hY_sub, hY_card, hY_proj⟩ :=
    hBourgain s_min β κ_A ε_T le_rfl hβ_le hκA_ge hκA_le1 hεT_ge m hm_B
      P X₀ hP_frost hP_card hX_frost_B hX_tree
  have hY_pos : (0 : ℝ) < (Y.card : ℝ) := by
    have hX_pos : (0 : ℝ) < (X₀.card : ℝ) := Nat.cast_pos.mpr hX_frost.1.card_pos
    have hq_lt1 : q ^ (-ε_B * (m : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 (by nlinarith only [hεB_pos, hm_pos])
    have h1 : 0 < (1 - q ^ (-ε_B * (m : ℝ))) * (X₀.card : ℝ) :=
      mul_pos (by linarith only [hq_lt1]) hX_pos
    linarith only [h1, hY_card]
  obtain ⟨a, haY⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hY_pos)
  obtain ⟨w₁, U'_a, V'_a, E_a, hw₁_le, hU'a_img, hE_sub, hE_dense, hU'a_ge, hV'a_ge, hSE_lt⟩ :=
    hrad a (hY_sub haY)
  exact vieta_radial_core_at_scale hr₀_m hε_pos
    hr₀_le hw₁_le h_diag h_P'card h_contra
    hU_frost hU_card a (hY_proj a haY) hU'a_img hE_sub hE_dense hU'a_ge hV'a_ge hSE_lt

end VietaRadialBourgainCore

/-! ## Section 6: Deterministic Sub-Half Families (Cantor Parabola & Product Slices) -/

section DeterministicSubHalfFamilies

/-- **Cantor Parabola Radial Factorization** (valid in every characteristic `p ≥ 2`):
`x ^ 2 - a ^ 2 = (x - a) * (x + a)`, and whenever `x - a` is a unit `u`, the exact radial slope
satisfies `(x ^ 2 - a ^ 2) * u⁻¹ = x + a`. -/
theorem cantor_parabola_radial_eq_add {F : Type*} [CommRing F] {m : ℕ}
    (x a : TruncPoly F m) :
    x ^ 2 - a ^ 2 = (x - a) * (x + a) ∧
    ∀ (u : (TruncPoly F m)ˣ), (u : TruncPoly F m) = x - a →
      (x ^ 2 - a ^ 2) * ((u⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) = x + a := by
  refine ⟨by ring, fun u hu => ?_⟩
  rw [show x ^ 2 - a ^ 2 = (x - a) * (x + a) by ring, ← hu]
  calc
    (u : TruncPoly F m) * (x + a) * ((u⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m)
        = (x + a) * ((u : TruncPoly F m) * ((u⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m)) := by ring
    _ = (x + a) * 1 := by rw [Units.mul_inv]
    _ = x + a := mul_one _

/-- Cardinality of a mod-`t^r` ball inside `cantorFinset D m` is at most `D.card ^ (m - r)`. -/
private lemma cantorFinset_ball_card_le {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m r : ℕ} (hr : r ≤ m) (D : Finset F) (x₀ : TruncPoly F m) :
    ((cantorFinset D m).filter (fun x => r ≤ polyVal (x - x₀))).card ≤ D.card ^ (m - r) := by
  set B := (cantorFinset D m).filter (fun x => r ≤ polyVal (x - x₀))
  let tail : TruncPoly F m → (Fin (m - r) → F) := fun x i => x.coeff ⟨r + i.1, by omega⟩
  have hinj : Set.InjOn tail (B : Set (TruncPoly F m)) := by
    intro x hx y hy hEq
    have hx' : r ≤ polyVal (x - x₀) := (Finset.mem_filter.mp hx).2
    have hy' : r ≤ polyVal (y - x₀) := (Finset.mem_filter.mp hy).2
    ext j
    by_cases hj : j.1 < r
    · have h1 : x.coeff j = x₀.coeff j :=
        sub_eq_zero.mp (coeff_eq_zero_of_lt_polyVal (lt_of_lt_of_le hj hx'))
      have h2 : y.coeff j = x₀.coeff j :=
        sub_eq_zero.mp (coeff_eq_zero_of_lt_polyVal (lt_of_lt_of_le hj hy'))
      exact h1.trans h2.symm
    · have hi : j.1 - r < m - r := by omega
      have ht := congrFun hEq ⟨j.1 - r, hi⟩
      have hidx : (⟨r + (j.1 - r), by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
      simpa [tail, hidx] using ht
  have hsub : B.image tail ⊆ Finset.univ.filter (fun f : Fin (m - r) → F => ∀ i, f i ∈ D) := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨x, hx, rfl⟩
    have hxC : x ∈ cantorFinset D m := (Finset.mem_filter.mp hx).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
      (Finset.mem_filter.mp hxC).2 ⟨r + i.1, by omega⟩⟩
  have htarget_card :
      (Finset.univ.filter (fun f : Fin (m - r) → F => ∀ i, f i ∈ D)).card = D.card ^ (m - r) := by
    let e : {f : Fin (m - r) → F // f ∈ Finset.univ.filter (fun f : Fin (m - r) → F => ∀ i, f i ∈ D)} ≃
        (Fin (m - r) → {d : F // d ∈ D}) :=
      { toFun := fun ⟨f, hf⟩ i => ⟨f i, (Finset.mem_filter.mp hf).2 i⟩
        invFun := fun g => ⟨fun i => (g i).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (g i).2⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin]
  calc
    B.card = (B.image tail).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ.filter (fun f : Fin (m - r) → F => ∀ i, f i ∈ D)).card :=
          Finset.card_le_card hsub
    _ = D.card ^ (m - r) := htarget_card

/-- All-characteristic quadratic root clustering mod `t^k`: if `x₀, x₁` both solve
`k ≤ polyVal (x^2 + α * x + β)` with `r₁ := polyVal (x₁ - x₀) < (k + 1) / 2`, then EVERY
solution `x` satisfies `(k + 1) / 2 ≤ polyVal (x - x₀)` or `(k + 1) / 2 ≤ polyVal (x - x₁)`. -/
private lemma quad_congruence_two_balls {F : Type*} [Field F] {m k : ℕ} (hk : k ≤ m)
    {α β x₀ x₁ x : TruncPoly F m}
    (hx₀ : k ≤ polyVal (x₀ ^ 2 + α * x₀ + β))
    (hx₁ : k ≤ polyVal (x₁ ^ 2 + α * x₁ + β))
    (hx : k ≤ polyVal (x ^ 2 + α * x + β))
    (hsep : polyVal (x₁ - x₀) < (k + 1) / 2) :
    (k + 1) / 2 ≤ polyVal (x - x₀) ∨ (k + 1) / 2 ≤ polyVal (x - x₁) := by
  set r₁ := polyVal (x₁ - x₀)
  have h2r₁ : 2 * r₁ < k := by omega
  have hsum_val : k - r₁ ≤ polyVal (x₁ + x₀ + α) := by
    have hdiff : (x₁ - x₀) * (x₁ + x₀ + α) =
        (x₁ ^ 2 + α * x₁ + β) - (x₀ ^ 2 + α * x₀ + β) := by ring
    have hprod_ge : k ≤ polyVal ((x₁ - x₀) * (x₁ + x₀ + α)) := by
      rw [hdiff]
      exact le_trans (le_min hx₁ hx₀) (min_le_polyVal_sub _ _)
    by_contra hlt
    have hlt' : polyVal (x₁ + x₀ + α) < k - r₁ := not_le.mp hlt
    have hlt_m : r₁ + polyVal (x₁ + x₀ + α) < m := by omega
    have heq := polyVal_mul_eq_add (x := x₁ - x₀) (y := x₁ + x₀ + α) hlt_m
    omega
  have hid0 : (x - x₀) * (x - x₁) =
      ((x ^ 2 + α * x + β) - (x₀ ^ 2 + α * x₀ + β)) - (x - x₀) * (x₁ + x₀ + α) := by ring
  have hid1 : (x - x₁) * (x - x₀) =
      ((x ^ 2 + α * x + β) - (x₁ ^ 2 + α * x₁ + β)) - (x - x₁) * (x₁ + x₀ + α) := by ring
  by_cases hv0 : r₁ < polyVal (x - x₀)
  · left
    have hterm1 : k ≤ polyVal ((x ^ 2 + α * x + β) - (x₀ ^ 2 + α * x₀ + β)) :=
      le_trans (le_min hx hx₀) (min_le_polyVal_sub _ _)
    have hterm2 : k ≤ polyVal ((x - x₀) * (x₁ + x₀ + α)) := by
      have hle := le_polyVal_mul (le_of_lt hv0) hsum_val
      have hmin : min m (r₁ + (k - r₁)) = k := by omega
      rwa [hmin] at hle
    have hprod : k ≤ polyVal ((x - x₀) * (x - x₁)) := by
      rw [hid0]
      exact le_trans (le_min hterm1 hterm2) (min_le_polyVal_sub _ _)
    have hv1_eq : polyVal (x - x₁) = r₁ := by
      have hsplit : x - x₁ = -(x₁ - x₀) + (x - x₀) := by ring
      rw [hsplit]
      have hlt : polyVal (-(x₁ - x₀)) < polyVal (x - x₀) := by rwa [polyVal_neg]
      rw [polyVal_add_eq_left_of_lt hlt, polyVal_neg]
    have hge : k - r₁ ≤ polyVal (x - x₀) := by
      by_contra hlt
      have hlt' : polyVal (x - x₀) < k - r₁ := not_le.mp hlt
      have heq := polyVal_mul_eq_add (x := x - x₀) (y := x - x₁) (by omega)
      omega
    omega
  · by_cases hv1 : r₁ < polyVal (x - x₁)
    · right
      have hterm1 : k ≤ polyVal ((x ^ 2 + α * x + β) - (x₁ ^ 2 + α * x₁ + β)) :=
        le_trans (le_min hx hx₁) (min_le_polyVal_sub _ _)
      have hterm2 : k ≤ polyVal ((x - x₁) * (x₁ + x₀ + α)) := by
        have hle := le_polyVal_mul (le_of_lt hv1) hsum_val
        have hmin : min m (r₁ + (k - r₁)) = k := by omega
        rwa [hmin] at hle
      have hprod : k ≤ polyVal ((x - x₁) * (x - x₀)) := by
        rw [hid1]
        exact le_trans (le_min hterm1 hterm2) (min_le_polyVal_sub _ _)
      have hv0_eq : polyVal (x - x₀) = r₁ := by
        have hsplit : x - x₀ = (x₁ - x₀) + (x - x₁) := by ring
        rw [hsplit]
        exact polyVal_add_eq_left_of_lt hv1
      have hge : k - r₁ ≤ polyVal (x - x₁) := by
        by_contra hlt
        have hlt' : polyVal (x - x₁) < k - r₁ := not_le.mp hlt
        have heq := polyVal_mul_eq_add (x := x - x₁) (y := x - x₀) (by omega)
        omega
      omega
    · exfalso
      have hv0_le : polyVal (x - x₀) ≤ r₁ := not_lt.mp hv0
      have hv1_le : polyVal (x - x₁) ≤ r₁ := not_lt.mp hv1
      have hmul_eq : polyVal ((x - x₀) * (x - x₁)) = polyVal (x - x₀) + polyVal (x - x₁) :=
        polyVal_mul_eq_add (by omega)
      have hterm1 : k ≤ polyVal ((x ^ 2 + α * x + β) - (x₀ ^ 2 + α * x₀ + β)) :=
        le_trans (le_min hx hx₀) (min_le_polyVal_sub _ _)
      have hterm2 : min m (polyVal (x - x₀) + (k - r₁)) ≤
          polyVal ((x - x₀) * (x₁ + x₀ + α)) :=
        le_polyVal_mul le_rfl hsum_val
      have hrhs : min k (min m (polyVal (x - x₀) + (k - r₁))) ≤
          polyVal ((x - x₀) * (x - x₁)) := by
        rw [hid0]
        exact le_trans (min_le_min hterm1 hterm2) (min_le_polyVal_sub _ _)
      omega

/-- **Cantor Parabola Tube Non-Concentration** (Theorem 1.5(b), exact `κ_A = s / 2` bound in ALL
characteristics `p ≥ 2`):
For any digit set `D ⊆ F`, any scale `k ≤ m`, and any `q^{-k}`-tube defined by a primitive linear
functional `c₁ * y + c₂ * x + c₃` (`polyVal c₁ = 0 ∨ polyVal c₂ = 0`), the intersection with the
Cantor parabola `{(x, x^2) : x ∈ cantorFinset D m}` has cardinality at most
`2 * D.card ^ (m - ⌈k / 2⌉)`. -/
theorem cantor_parabola_tube_nonconcentration
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ} (hk : k ≤ m) (D : Finset F)
    (c₁ c₂ c₃ : TruncPoly F m) (hprim : polyVal c₁ = 0 ∨ polyVal c₂ = 0) :
    ((cantorFinset D m).filter (fun x => k ≤ polyVal (c₁ * x ^ 2 + c₂ * x + c₃))).card ≤
      2 * D.card ^ (m - (k + 1) / 2) := by
  set S := (cantorFinset D m).filter (fun x => k ≤ polyVal (c₁ * x ^ 2 + c₂ * x + c₃))
  set r : ℕ := (k + 1) / 2
  have hr_le : r ≤ m := by dsimp only [r]; omega
  by_cases hSne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hSne
    have hx₀_v : k ≤ polyVal (c₁ * x₀ ^ 2 + c₂ * x₀ + c₃) := (Finset.mem_filter.mp hx₀).2
    by_cases hc1 : polyVal c₁ = 0
    · -- Case 1: `c₁` is a unit (`c₁.coeff 0 ≠ 0`); normalize to monic `x^2 + α * x + β`.
      by_cases hm0 : m = 0
      · subst hm0
        have hk0 : k = 0 := by omega
        subst hk0
        have hS_le : S.card ≤ (cantorFinset D 0).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [cantorFinset_card] at hS_le
        simp only [Nat.zero_sub, pow_zero] at hS_le ⊢
        omega
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        let u₁ : (TruncPoly F m)ˣ :=
          polyUnit hm_pos c₁ (by rw [hc1]; omega)
        have hu₁_val : (u₁ : TruncPoly F m) = c₁ := by
          ext j
          simp only [u₁, polyUnit_val, shiftDiv_coeff, hc1, zero_add]
        set α : TruncPoly F m := ((u₁⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) * c₂
        set β : TruncPoly F m := ((u₁⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) * c₃
        have hnorm : ∀ x : TruncPoly F m,
            k ≤ polyVal (c₁ * x ^ 2 + c₂ * x + c₃) →
            k ≤ polyVal (x ^ 2 + α * x + β) := by
          intro x hx
          have heq : x ^ 2 + α * x + β =
              ((u₁⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) * (c₁ * x ^ 2 + c₂ * x + c₃) := by
            dsimp only [α, β]
            rw [← hu₁_val]
            calc
              x ^ 2 + ((u₁⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) * c₂ * x +
                  ((u₁⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) * c₃
                  = (((u₁⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) * (u₁ : TruncPoly F m)) * x ^ 2 +
                      ((u₁⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) * c₂ * x +
                      ((u₁⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) * c₃ := by
                    rw [Units.inv_mul, one_mul]
              _ = ((u₁⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) *
                    ((u₁ : TruncPoly F m) * x ^ 2 + c₂ * x + c₃) := by ring
          rw [heq]
          have hle := le_polyVal_mul (x := ((u₁⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m))
            (Nat.zero_le _) hx
          have hmin : min m (0 + k) = k := by omega
          rwa [hmin] at hle
        by_cases hex : ∃ x₁ ∈ S, polyVal (x₁ - x₀) < r
        · obtain ⟨x₁, hx₁, hsep⟩ := hex
          have hsub : S ⊆
              (cantorFinset D m).filter (fun x => r ≤ polyVal (x - x₀)) ∪
              (cantorFinset D m).filter (fun x => r ≤ polyVal (x - x₁)) := by
            intro x hx
            have hxC : x ∈ cantorFinset D m := (Finset.mem_filter.mp hx).1
            have hq := quad_congruence_two_balls hk (hnorm x₀ hx₀_v)
              (hnorm x₁ (Finset.mem_filter.mp hx₁).2) (hnorm x (Finset.mem_filter.mp hx).2) hsep
            rcases hq with h0 | h1
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxC, h0⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxC, h1⟩)
          calc
            S.card ≤ ((cantorFinset D m).filter (fun x => r ≤ polyVal (x - x₀)) ∪
                (cantorFinset D m).filter (fun x => r ≤ polyVal (x - x₁))).card :=
              Finset.card_le_card hsub
            _ ≤ ((cantorFinset D m).filter (fun x => r ≤ polyVal (x - x₀))).card +
                ((cantorFinset D m).filter (fun x => r ≤ polyVal (x - x₁))).card :=
              Finset.card_union_le _ _
            _ ≤ D.card ^ (m - r) + D.card ^ (m - r) :=
              Nat.add_le_add (cantorFinset_ball_card_le hr_le D x₀)
                (cantorFinset_ball_card_le hr_le D x₁)
            _ = 2 * D.card ^ (m - r) := by ring
        · push Not at hex
          have hsub : S ⊆ (cantorFinset D m).filter (fun x => r ≤ polyVal (x - x₀)) :=
            fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hex x hx⟩
          calc
            S.card ≤ ((cantorFinset D m).filter (fun x => r ≤ polyVal (x - x₀))).card :=
              Finset.card_le_card hsub
            _ ≤ D.card ^ (m - r) := cantorFinset_ball_card_le hr_le D x₀
            _ ≤ 2 * D.card ^ (m - r) := by omega
    · -- Case 2: `polyVal c₁ ≥ 1` and `polyVal c₂ = 0`; linear term dominates so `S` lies in 1 ball.
      have hc2 : polyVal c₂ = 0 := hprim.resolve_left hc1
      have hc1_pos : 1 ≤ polyVal c₁ := Nat.pos_of_ne_zero hc1
      have hsub : S ⊆ (cantorFinset D m).filter (fun x => r ≤ polyVal (x - x₀)) := by
        intro x hx
        have hxC : x ∈ cantorFinset D m := (Finset.mem_filter.mp hx).1
        have hx_v : k ≤ polyVal (c₁ * x ^ 2 + c₂ * x + c₃) := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨hxC, ?_⟩
        have hdiff : (x - x₀) * (c₁ * (x + x₀) + c₂) =
            (c₁ * x ^ 2 + c₂ * x + c₃) - (c₁ * x₀ ^ 2 + c₂ * x₀ + c₃) := by ring
        have hprod_ge : k ≤ polyVal ((x - x₀) * (c₁ * (x + x₀) + c₂)) := by
          rw [hdiff]
          exact le_trans (le_min hx_v hx₀_v) (min_le_polyVal_sub _ _)
        by_cases hk0 : k = 0
        · subst hk0; exact Nat.zero_le _
        · have hlin_val : polyVal (c₁ * (x + x₀) + c₂) = 0 := by
            have hc1_mul : min m (1 + 0) ≤ polyVal (c₁ * (x + x₀)) :=
              le_polyVal_mul hc1_pos (Nat.zero_le _)
            have hlt : polyVal c₂ < polyVal (c₁ * (x + x₀)) := by
              rw [hc2]; omega
            rw [polyVal_add_eq_right_of_lt hlt, hc2]
          have hge_k : k ≤ polyVal (x - x₀) := by
            by_contra hlt
            have hlt' : polyVal (x - x₀) < k := not_le.mp hlt
            have heq := polyVal_mul_eq_add (x := x - x₀) (y := c₁ * (x + x₀) + c₂)
              (by rw [hlin_val]; omega)
            rw [hlin_val] at heq
            omega
          dsimp only [r]
          omega
      calc
        S.card ≤ ((cantorFinset D m).filter (fun x => r ≤ polyVal (x - x₀))).card :=
          Finset.card_le_card hsub
        _ ≤ D.card ^ (m - r) := cantorFinset_ball_card_le hr_le D x₀
        _ ≤ 2 * D.card ^ (m - r) := by omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]
    exact Nat.zero_le _

/-- Affine images `d ↦ c₀ * d + b` (`c₀ : Fˣ`) preserve `notInProperAffineSubfield`. -/
lemma notInProperAffineSubfield_affine_image {F : Type*} [Field F] [DecidableEq F]
    {D : Finset F} (hD : notInProperAffineSubfield D) (c₀ : Fˣ) (b : F) :
    notInProperAffineSubfield (D.image (fun d => (c₀ : F) * d + b)) := by
  intro E hE a c hmem
  refine hD E hE (((c₀⁻¹ : Fˣ) : F) * (a - b)) (c * c₀) fun d hd => ?_
  have h1 := hmem ((c₀ : F) * d + b) (Finset.mem_image_of_mem _ hd)
  have heq : ((c * c₀ : Fˣ) : F) * (d - ((c₀⁻¹ : Fˣ) : F) * (a - b)) =
      (c : F) * ((c₀ : F) * d + b - a) := by
    rw [Units.val_mul]
    calc
      (c : F) * (c₀ : F) * (d - ((c₀⁻¹ : Fˣ) : F) * (a - b))
          = (c : F) * ((c₀ : F) * d - ((c₀ : F) * ((c₀⁻¹ : Fˣ) : F)) * (a - b)) := by ring
      _ = (c : F) * ((c₀ : F) * d - 1 * (a - b)) := by rw [Units.mul_inv]
      _ = (c : F) * ((c₀ : F) * d + b - a) := by ring
  rwa [heq]

/-- Translation invariance of `isProjCrossRatioTree`: shifting `S`, `x₁`, `x₂` by `-a`
preserves `isProjCrossRatioTree d E γ L r_star`. -/
private lemma isProjCrossRatioTree_sub_const {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d L r_star : ℕ} {hr : r_star < m} {E : Subfield F} {γ : Fˣ}
    {x₁ x₂ a : TruncPoly F m} {S : Finset (TruncPoly F m)}
    (hT : isProjCrossRatioTree d E γ L r_star hr x₁ x₂ S) :
    isProjCrossRatioTree d E γ L r_star hr (x₁ - a) (x₂ - a) (S.image (fun y => y - a)) := by
  have hsub1 : ∀ y : TruncPoly F m, (y - a) - (x₁ - a) = y - x₁ := fun y => by ring
  have hsub2 : ∀ y : TruncPoly F m, (x₂ - a) - (y - a) = x₂ - y := fun y => by ring
  have hsep : ∀ y : TruncPoly F m,
      y - a ∈ sepDomain (x₁ - a) (x₂ - a) r_star ↔ y ∈ sepDomain x₁ x₂ r_star := by
    intro y; simp only [sepDomain, Set.mem_ofPred_eq, hsub1, hsub2]
  have hmob : ∀ y ∈ S,
      mobiusUnit r_star hr (x₁ - a) (x₂ - a) (y - a) = mobiusUnit r_star hr x₁ x₂ y := by
    intro y hy
    have hy_sep : y ∈ sepDomain x₁ x₂ r_star := hT.1 y hy
    have hya_sep : y - a ∈ sepDomain (x₁ - a) (x₂ - a) r_star := (hsep y).mpr hy_sep
    rw [mobiusUnit_of_mem hr hya_sep, mobiusUnit_of_mem hr hy_sep]
    simp only [hsub1, hsub2]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact (hsep y).mpr (hT.1 y hy)
  · intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y₂, hy₂, rfl⟩
    simpa only [hsub1, hsub2] using hT.2.1 y₁ hy₁ y₂ hy₂
  · have himg : (S.image (fun y => y - a)).image (mobiusUnit r_star hr (x₁ - a) (x₂ - a)) =
        S.image (mobiusUnit r_star hr x₁ x₂) := by
      ext u
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, (hmob y hy).symm⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y - a, ⟨y, hy, rfl⟩, hmob y hy⟩
    rw [himg]
    exact hT.2.2

/-- **Cantor Parabola Projective Cross-Ratio Tree Avoidance** (Theorem 1.5(b)):
For any basepoint shift `a : TruncPoly F m` (corresponding to the exact radial slope `x + a`
from `(a, a^2)` on the Cantor parabola), the translated Cantor set
`X_a := (cantorFinset D m).image (fun x => x + a)` satisfies the full strong projective
cross-ratio tree avoidance bound of `CharpProjections.cantor_digit_set_strong_proj_tree_avoidance`. -/
theorem cantor_parabola_proj_tree_avoidance
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (D : Finset F) (hD_card : 2 ≤ D.card) (hD_affine : notInProperAffineSubfield D)
    (a : TruncPoly F m)
    {d : ℕ} {E : Subfield F} (hadm : isAdmissibleTreeParam d E) (γ : Fˣ)
    {L r_star : ℕ} (hLm : L + 2 * r_star ≤ m) (hLr : 6 * r_star + 6 ≤ L)
    {x₁ x₂ : TruncPoly F m} (hx12 : polyVal (x₂ - x₁) ≤ r_star)
    {S : Finset (TruncPoly F m)}
    (hS_sub : S ⊆ (cantorFinset D m).image (fun x => x + a))
    (hS_tree : isProjCrossRatioTree d E γ L r_star (by omega : r_star < m) x₁ x₂ S) :
    let r₁ := localSimilitudeRadius L r_star
    let W := L - r₁ - 2 * r_star
    (S.card : ℝ) / (((cantorFinset D m).image (fun x => x + a)).card : ℝ) ≤
      ((D.card - 1 : ℝ) / (D.card : ℝ)) ^ ((W - 1) / 2) := by
  intro r₁ W
  set S_shift : Finset (TruncPoly F m) := S.image (fun y => y - a)
  have hinj_add : Function.Injective (fun x : TruncPoly F m => x + a) := fun x y h =>
    add_right_cancel h
  have hinj_sub : Function.Injective (fun y : TruncPoly F m => y - a) := fun x y h =>
    sub_left_inj.mp h
  have hS_card : S_shift.card = S.card := Finset.card_image_of_injective S hinj_sub
  have hX_card : ((cantorFinset D m).image (fun x => x + a)).card = (cantorFinset D m).card :=
    Finset.card_image_of_injective (cantorFinset D m) hinj_add
  have hS_shift_sub : S_shift ⊆ cantorFinset D m := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp (hS_sub hy) with ⟨x₀, hx₀, rfl⟩
    simpa using hx₀
  have hx12' : polyVal ((x₂ - a) - (x₁ - a)) ≤ r_star := by
    simpa [show (x₂ - a) - (x₁ - a) = x₂ - x₁ by ring] using hx12
  have htree' := isProjCrossRatioTree_sub_const (a := a) hS_tree
  rw [← hS_card, hX_card]
  exact CharpProjections.cantor_digit_set_strong_proj_tree_avoidance
    D hD_card hD_affine hadm γ hLm hLr hx12' hS_shift_sub htree'

/-- **Cantor Product Horizontal-Slice Projective Cross-Ratio Tree Avoidance** (Theorem 1.5(b)):
For `C_D × C_D = cantorFinset D m ×ˢ cantorFinset D m`, any subset `S ⊆ C_D × C_D` whose every
horizontal slice `S_y := (S.filter (fun p => p.2 = y)).image Prod.fst` lies in an admissible
depth-`L` projective cross-ratio tree (with shell cutoff `r_*`, possibly depending on `y`) obeys
the exact product mass bound
`|S| / |C_D × C_D| ≤ ((|D| - 1) / |D|) ^ ((W - 1) / 2)`. -/
theorem cantor_product_slice_proj_tree_avoidance
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (D : Finset F) (hD_card : 2 ≤ D.card) (hD_affine : notInProperAffineSubfield D)
    {L r_star : ℕ} (hLm : L + 2 * r_star ≤ m) (hLr : 6 * r_star + 6 ≤ L)
    {S : Finset (TruncPoly F m × TruncPoly F m)}
    (hS_sub : S ⊆ cantorFinset D m ×ˢ cantorFinset D m)
    (hSlice : ∀ y ∈ cantorFinset D m,
      ∃ (d : ℕ) (E : Subfield F) (γ : Fˣ) (x₁ x₂ : TruncPoly F m),
        isAdmissibleTreeParam d E ∧
        polyVal (x₂ - x₁) ≤ r_star ∧
        isProjCrossRatioTree d E γ L r_star (by omega : r_star < m) x₁ x₂
          ((S.filter (fun p => p.2 = y)).image Prod.fst)) :
    let r₁ := localSimilitudeRadius L r_star
    let W := L - r₁ - 2 * r_star
    (S.card : ℝ) / ((cantorFinset D m ×ˢ cantorFinset D m).card : ℝ) ≤
      ((D.card - 1 : ℝ) / (D.card : ℝ)) ^ ((W - 1) / 2) := by
  intro r₁ W
  set C := cantorFinset D m
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := by
    rw [cantorFinset_card]
    exact_mod_cast pow_pos (by omega : 0 < D.card) m
  have hprod_pos : (0 : ℝ) < ((C ×ˢ C).card : ℝ) := by
    rw [Finset.card_product, Nat.cast_mul]
    exact mul_pos hC_pos hC_pos
  have hslice_sum : S.card = ∑ y ∈ C, ((S.filter (fun p => p.2 = y)).image Prod.fst).card := by
    have h1 : S.card = ∑ y ∈ C, (S.filter (fun p => p.2 = y)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      calc
        S.card = ∑ _p ∈ S, 1 := by simp
        _ = ∑ p ∈ S, ∑ y ∈ C, if p.2 = y then 1 else 0 := by
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [Finset.sum_ite_eq]
              simp [(Finset.mem_product.mp (hS_sub hp)).2]
    rw [h1]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine (Finset.card_image_of_injOn ?_).symm
    intro p₁ hp₁ p₂ hp₂ hfst
    have hy1 : p₁.2 = y := (Finset.mem_filter.mp hp₁).2
    have hy2 : p₂.2 = y := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext hfst (hy1.trans hy2.symm)
  have hS_real : (S.card : ℝ) =
      ∑ y ∈ C, (((S.filter (fun p => p.2 = y)).image Prod.fst).card : ℝ) := by
    exact_mod_cast hslice_sum
  rw [div_le_iff₀ hprod_pos, hS_real, Finset.card_product, Nat.cast_mul]
  calc
    ∑ y ∈ C, (((S.filter (fun p => p.2 = y)).image Prod.fst).card : ℝ)
        ≤ ∑ _y ∈ C, ((D.card - 1 : ℝ) / (D.card : ℝ)) ^ ((W - 1) / 2) * (C.card : ℝ) := by
          refine Finset.sum_le_sum fun y hy => ?_
          obtain ⟨d, E, γ, x₁, x₂, hadm, hx12, htree⟩ := hSlice y hy
          have hsub_y : (S.filter (fun p => p.2 = y)).image Prod.fst ⊆ C := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
            exact (Finset.mem_product.mp (hS_sub (Finset.mem_filter.mp hp).1)).1
          have hbound := CharpProjections.cantor_digit_set_strong_proj_tree_avoidance
            D hD_card hD_affine hadm γ hLm hLr hx12 hsub_y htree
          exact (div_le_iff₀ hC_pos).mp hbound
    _ = (C.card : ℝ) * (((D.card - 1 : ℝ) / (D.card : ℝ)) ^ ((W - 1) / 2) * (C.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((D.card - 1 : ℝ) / (D.card : ℝ)) ^ ((W - 1) / 2) * ((C.card : ℝ) * (C.card : ℝ)) := by
          ring

end DeterministicSubHalfFamilies

end CharpRadialABC.VietaRadialBridge
