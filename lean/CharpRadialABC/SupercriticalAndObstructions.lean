module

public import CharpSumProduct.SupercriticalParseval
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Supercritical 1D Parseval ABC Baseline, Subcritical ABC Obstruction Atlas,
and Multiscale `R_2 → R_3` Switching Self-Destruction

This module formalizes three core components of the characteristic-`p` ABC sum-product
theory over `TruncPoly F m ≅ 𝔽_q[t]/(t^m)`:

1. **Baseline Remark 1.2 (Supercritical 5-Line 1D Parseval ABC Baseline)**:
   * `additiveEnergy`, `abc_additive_energy_parseval`: exact Parseval identity expressing
     the `C`-averaged additive energy `∑ c ∈ C, E_+(A, c · B)` on `TruncPoly F m` via
     `CharpSumProduct.residueChar` and `CharpSumProduct.parseval_truncPoly_ring`.
   * `supercritical_abc_parseval_expansion`: unconditional single-scale expansion bound
     `|A + c · B| ≥ q^{min(1, α + β + γ - 1) m} / (1 + m C_A C_B C_C)` with zero
     algebraic avoidance hypotheses.

2. **Proposition 1.6 (Complete Subcritical ABC Obstruction Atlas Inside `R_ABC`)**:
   * `truncMod`, `truncModule_abc_invariant`, `m2_m1_m2_subcritical_invariant`
   * `polyDegLt`, `polyDeg_abc_boundary_invariant`
   * `unramifiedSubring`, `unramified_subring_abc_invariant`

3. **Theorem 1.8(a) (Multiscale `R_2 → R_3` Switching Self-Destruction vs Nested `R_4 → R_2`)**:
   * `switchSet`, `multiscale_r2_r3_switching_expansion`
   * `nestedSwitchSet`, `nested_r4_r2_trapped_in_r2`
-/

@[expose] public section

open scoped BigOperators Pointwise
open Finset

namespace CharpRadialABC.SupercriticalAndObstructions

open CharpSumProduct
open CharpSumProduct.FiniteRingHarmonic (IsNondegenerateChar ringDFT addConv unitMulPush
  l2NormSq parseval_finite_ring dft_addConv dft_mulPush)

/-! ## Section 1: Baseline Remark 1.2 — Supercritical 5-Line 1D Parseval ABC Baseline -/

section SupercriticalABCBaseline

/-- Additive energy `E_+(A, B) = |{(a₁, b₁, a₂, b₂) ∈ A × B × A × B : a₁ + b₁ = a₂ + b₂}|`. -/
def additiveEnergy {R : Type*} [Add R] [DecidableEq R] (A B : Finset R) : ℕ :=
  (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2)).card

/-- Real-valued indicator function of a `Finset`. -/
def indReal {R : Type*} [DecidableEq R] (A : Finset R) (x : R) : ℝ :=
  if x ∈ A then 1 else 0

/-- Complex-valued indicator function of a `Finset`. -/
def indComplex {R : Type*} [DecidableEq R] (A : Finset R) (x : R) : ℂ :=
  if x ∈ A then 1 else 0

/-- Real-valued indicator function of a `Finset` of units. -/
def indUnitReal {R : Type*} [Monoid R] [DecidableEq Rˣ] (C : Finset Rˣ) (c : Rˣ) : ℝ :=
  if c ∈ C then 1 else 0

private lemma indReal_nonneg {R : Type*} [DecidableEq R] (A : Finset R) (x : R) :
    0 ≤ indReal A x := by
  unfold indReal
  split_ifs <;> norm_num

private lemma sum_indReal {R : Type*} [Fintype R] [DecidableEq R] (A : Finset R) :
    ∑ x : R, indReal A x = (A.card : ℝ) := by
  unfold indReal
  simp

private lemma indComplex_eq_ofReal {R : Type*} [DecidableEq R] (A : Finset R) (x : R) :
    indComplex A x = (indReal A x : ℂ) := by
  unfold indComplex indReal
  split_ifs <;> simp

private lemma addConv_indReal_eq_repCount {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    (A B : Finset R) (z : R) :
    addConv (indReal A) (indReal B) z =
      (((A ×ˢ B).filter (fun p => p.1 + p.2 = z)).card : ℝ) := by
  unfold addConv indReal
  have h1 :
      (∑ y : R, (if y ∈ A then (1 : ℝ) else 0) * (if z - y ∈ B then (1 : ℝ) else 0)) =
        ((Finset.univ.filter (fun y : R => y ∈ A ∧ z - y ∈ B)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ A <;> by_cases hzy : z - y ∈ B <;> simp [hy, hzy]
  rw [h1]
  congr 1
  refine Finset.card_bij (fun y _ => (y, z - y)) ?_ ?_ ?_
  · intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨hyA, hzyB⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyA, hzyB⟩, add_sub_cancel y z⟩
  · intro y₁ _ y₂ _ h
    exact congrArg Prod.fst h
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpAB, hsum⟩
    rcases Finset.mem_product.mp hpAB with ⟨hp1, hp2⟩
    have hp2_eq : z - p.1 = p.2 := (eq_sub_of_add_eq' hsum).symm
    refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, hp2_eq.symm ▸ hp2⟩, ?_⟩
    exact Prod.ext rfl hp2_eq

private lemma l2NormSq_addConv_indReal_eq_additiveEnergy
    {R : Type*} [Fintype R] [CommRing R] [DecidableEq R] (A B : Finset R) :
    l2NormSq (addConv (indReal A) (indReal B)) = (additiveEnergy A B : ℝ) := by
  unfold l2NormSq additiveEnergy
  simp_rw [addConv_indReal_eq_repCount]
  have hnat :
      ∑ z : R, ((A ×ˢ B).filter (fun p => p.1 + p.2 = z)).card ^ 2 =
        (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2)).card := by
    have hfiber :
        (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2)).card =
          ∑ z : R,
            ((((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2)).filter
              (fun p => p.1.1 + p.1.2 = z)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp
      · intro z₁ _ z₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        exact hne (h1.symm.trans h2)
    rw [hfiber]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [sq, ← Finset.card_product]
    congr 1
    ext ⟨p1, p2⟩
    simp only [Finset.mem_product, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, hz1⟩, ⟨h2, hz2⟩⟩
      exact ⟨⟨⟨h1, h2⟩, hz1.trans hz2.symm⟩, hz1⟩
    · rintro ⟨⟨⟨h1, h2⟩, heq⟩, hz1⟩
      exact ⟨⟨h1, hz1⟩, ⟨h2, heq.symm.trans hz1⟩⟩
  rw [← hnat]
  push_cast
  rfl

private lemma cauchy_schwarz_sumset_additiveEnergy
    {R : Type*} [Fintype R] [CommRing R] [DecidableEq R] (A B : Finset R) :
    ((A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2) ≤
      ((A + B).card : ℝ) * (additiveEnergy A B : ℝ) := by
  have hsum :
      ∑ z ∈ A + B, addConv (indReal A) (indReal B) z = (A.card : ℝ) * (B.card : ℝ) := by
    simp_rw [addConv_indReal_eq_repCount]
    have hnat :
        ∑ z ∈ A + B, ((A ×ˢ B).filter (fun p => p.1 + p.2 = z)).card = (A ×ˢ B).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨_, _, hp, _⟩; exact hp
        · intro hp
          exact ⟨p.1 + p.2, Finset.add_mem_add hp.1 hp.2, hp, rfl⟩
      · intro z₁ _ z₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    have hcast :
        (∑ z ∈ A + B, (((A ×ˢ B).filter (fun p => p.1 + p.2 = z)).card : ℝ)) =
          ((A ×ˢ B).card : ℝ) := by
      exact_mod_cast hnat
    rw [hcast, Finset.card_product, Nat.cast_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (A + B)
    (fun _ => (1 : ℝ)) (fun z => addConv (indReal A) (indReal B) z)
  have hsub :
      ∑ z ∈ A + B, (addConv (indReal A) (indReal B) z) ^ 2 ≤
        l2NormSq (addConv (indReal A) (indReal B)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (A + B))
      (fun _ _ _ => sq_nonneg _)
  rw [l2NormSq_addConv_indReal_eq_additiveEnergy] at hsub
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hsum, mul_pow] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))

private lemma indReal_image_unit_mul {R : Type*} [CommRing R] [DecidableEq R]
    (c : Rˣ) (B : Finset R) :
    indReal (B.image (fun b => c.val * b)) = unitMulPush c (indReal B) := by
  funext x
  unfold indReal unitMulPush
  have hiff : x ∈ B.image (fun b => c.val * b) ↔ (c⁻¹ : Rˣ).val * x ∈ B := by
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      rw [← mul_assoc, Units.inv_mul, one_mul]
      exact hb
    · intro hx
      refine Finset.mem_image.mpr ⟨(c⁻¹ : Rˣ).val * x, hx, ?_⟩
      rw [← mul_assoc, Units.mul_inv, one_mul]
  simp [hiff]

/-- **Baseline Remark 1.2 (Exact Parseval Identity for ABC Additive Energy)**:
On `TruncPoly F m` (`0 < m`), the `C`-summed additive energy `∑ c ∈ C, E_+(A, c · B)`
equals `q^{-m} ∑ ξ, ‖1̂_A(ξ)‖² ∑ c ∈ C, ‖1̂_B(c · ξ)‖²`, wired directly to
`CharpSumProduct.parseval_truncPoly_ring`. -/
theorem abc_additive_energy_parseval
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m : ℕ} (hm : 0 < m)
    (A B : Finset (TruncPoly F m)) (C : Finset (TruncPoly F m)ˣ) :
    ∑ c ∈ C, (additiveEnergy A (B.image (fun b => c.val * b)) : ℝ) =
      ((Fintype.card F : ℝ) ^ m)⁻¹ *
        ∑ ξ : TruncPoly F m,
          ‖ringDFT (residueChar F m hm) (indComplex A) ξ‖ ^ 2 *
            ∑ c ∈ C, ‖ringDFT (residueChar F m hm) (indComplex B) (c.val * ξ)‖ ^ 2 := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqm_pos : (0 : ℝ) < q ^ m := pow_pos hq_pos m
  have hc_eq (c : (TruncPoly F m)ˣ) :
      q ^ m * (additiveEnergy A (B.image (fun b => c.val * b)) : ℝ) =
        ∑ ξ : TruncPoly F m,
          ‖ringDFT (residueChar F m hm) (indComplex A) ξ‖ ^ 2 *
            ‖ringDFT (residueChar F m hm) (indComplex B) (c.val * ξ)‖ ^ 2 := by
    rw [← l2NormSq_addConv_indReal_eq_additiveEnergy, indReal_image_unit_mul c B]
    let f : TruncPoly F m → ℂ :=
      fun x => ((addConv (indReal A) (unitMulPush c (indReal B)) x : ℝ) : ℂ)
    have hpars := parseval_truncPoly_ring F m hm f
    have hnorm : ∑ x : TruncPoly F m, ‖f x‖ ^ 2 =
        l2NormSq (addConv (indReal A) (unitMulPush c (indReal B))) := by
      unfold l2NormSq
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [f, Complex.norm_real, sq_abs]
    have hfun : f = addConv (indComplex A) (unitMulPush c (indComplex B)) := by
      funext x
      simp only [f, addConv, unitMulPush, indComplex_eq_ofReal, Complex.ofReal_sum,
        Complex.ofReal_mul]
    rw [hnorm, Nat.cast_pow] at hpars
    rw [← hpars, hfun]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [dft_addConv, dft_mulPush, norm_mul, mul_pow]
  have hmul :
      q ^ m * ∑ c ∈ C, (additiveEnergy A (B.image (fun b => c.val * b)) : ℝ) =
        ∑ ξ : TruncPoly F m,
          ‖ringDFT (residueChar F m hm) (indComplex A) ξ‖ ^ 2 *
            ∑ c ∈ C, ‖ringDFT (residueChar F m hm) (indComplex B) (c.val * ξ)‖ ^ 2 := by
    rw [Finset.mul_sum]
    simp_rw [hc_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
  calc
    ∑ c ∈ C, (additiveEnergy A (B.image (fun b => c.val * b)) : ℝ)
        = (q ^ m)⁻¹ * (q ^ m * ∑ c ∈ C, (additiveEnergy A (B.image (fun b => c.val * b)) : ℝ)) := by
          rw [inv_mul_cancel_left₀ hqm_pos.ne']
    _ = (q ^ m)⁻¹ *
          ∑ ξ : TruncPoly F m,
            ‖ringDFT (residueChar F m hm) (indComplex A) ξ‖ ^ 2 *
              ∑ c ∈ C, ‖ringDFT (residueChar F m hm) (indComplex B) (c.val * ξ)‖ ^ 2 := by
          rw [hmul]

private lemma pushProj_indReal_eq_card_filter
    {F : Type*} [Fintype F] [DecidableEq F] {m k : ℕ} (hkm : k ≤ m)
    (A : Finset (TruncPoly F m)) (y : TruncPoly F k) :
    pushProj hkm (indReal A) y = ((A.filter (fun a => truncMap hkm a = y)).card : ℝ) := by
  unfold pushProj indReal
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext x
  simp [and_comm]

private lemma pushProjUnit_indUnitReal_eq_card_filter
    {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m k : ℕ} (hkm : k ≤ m)
    (C : Finset (TruncPoly F m)ˣ) (w : (TruncPoly F k)ˣ) :
    pushProjUnit hkm (indUnitReal C) w =
      ((C.filter (fun c => truncUnitHom hkm c = w)).card : ℝ) := by
  unfold pushProjUnit indUnitReal
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext x
  simp [and_comm]

private lemma l2NormSq_pushProj_indReal_le
    {F : Type*} [Fintype F] [DecidableEq F] {m k : ℕ} (hkm : k ≤ m)
    (A : Finset (TruncPoly F m)) {M : ℝ}
    (hM : ∀ y : TruncPoly F k, ((A.filter (fun a => truncMap hkm a = y)).card : ℝ) ≤ M) :
    l2NormSq (pushProj hkm (indReal A)) ≤ M * (A.card : ℝ) := by
  calc
    l2NormSq (pushProj hkm (indReal A))
        = ∑ y : TruncPoly F k, pushProj hkm (indReal A) y * pushProj hkm (indReal A) y := by
          unfold l2NormSq
          refine Finset.sum_congr rfl fun _ _ => sq _
    _ ≤ ∑ y : TruncPoly F k, M * pushProj hkm (indReal A) y := by
          refine Finset.sum_le_sum fun y _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (pushProj_nonneg hkm (indReal_nonneg A) y)
          rw [pushProj_indReal_eq_card_filter]
          exact hM y
    _ = M * ∑ y : TruncPoly F k, pushProj hkm (indReal A) y := (Finset.mul_sum _ _ _).symm
    _ = M * ∑ x : TruncPoly F m, indReal A x := by rw [sum_pushProj]
    _ = M * (A.card : ℝ) := by rw [sum_indReal]

private lemma shell_dft_A_bound
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m r k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hrk : r + k = m) (hkm : k ≤ m)
    (A : Finset (TruncPoly F m)) (α C_A : ℝ)
    (hA_frost : ∀ y : TruncPoly F k,
      ((A.filter (fun a => truncMap hkm a = y)).card : ℝ) ≤
        C_A * (A.card : ℝ) * (Fintype.card F : ℝ) ^ (-α * (k : ℝ))) :
    ∑ u : (TruncPoly F k)ˣ,
        ‖ringDFT (residueChar F m hm) (indComplex A) (mulShift r hrk u.val)‖ ^ 2 ≤
      C_A * (A.card : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ ((1 - α) * (k : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  let νk : TruncPoly F k → ℝ := pushProj hkm (indReal A)
  have hdft (u : (TruncPoly F k)ˣ) :
      ringDFT (residueChar F m hm) (indComplex A) (mulShift r hrk u.val) =
        ringDFT (residueChar F k hk) (fun y => (νk y : ℂ)) u.val := by
    have hfun : indComplex A = fun x => (indReal A x : ℂ) := funext (indComplex_eq_ofReal A)
    rw [hfun]
    exact ringDFT_mulShift_eq_pushProj F hm hk hrk hkm (indReal A) u.val
  simp_rw [hdft]
  let emb : (TruncPoly F k)ˣ ↪ TruncPoly F k := ⟨Units.val, fun _ _ h => Units.ext h⟩
  have hsub :
      (∑ u : (TruncPoly F k)ˣ, ‖ringDFT (residueChar F k hk) (fun y => (νk y : ℂ)) u.val‖ ^ 2) ≤
        ∑ ζ : TruncPoly F k, ‖ringDFT (residueChar F k hk) (fun y => (νk y : ℂ)) ζ‖ ^ 2 := by
    calc
      ∑ u : (TruncPoly F k)ˣ, ‖ringDFT (residueChar F k hk) (fun y => (νk y : ℂ)) u.val‖ ^ 2
          = ∑ ζ ∈ Finset.univ.map emb,
              ‖ringDFT (residueChar F k hk) (fun y => (νk y : ℂ)) ζ‖ ^ 2 :=
            (Finset.sum_map Finset.univ emb
              (fun ζ => ‖ringDFT (residueChar F k hk) (fun y => (νk y : ℂ)) ζ‖ ^ 2)).symm
      _ ≤ ∑ ζ : TruncPoly F k, ‖ringDFT (residueChar F k hk) (fun y => (νk y : ℂ)) ζ‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => sq_nonneg _)
  have hpars :
      ∑ ζ : TruncPoly F k, ‖ringDFT (residueChar F k hk) (fun y => (νk y : ℂ)) ζ‖ ^ 2 =
        q ^ (k : ℝ) * l2NormSq νk := by
    have hp := parseval_truncPoly_ring F k hk (fun y => (νk y : ℂ))
    have hnorm : ∑ y : TruncPoly F k, ‖(νk y : ℂ)‖ ^ 2 = l2NormSq νk := by
      unfold l2NormSq
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm, Nat.cast_pow, ← Real.rpow_natCast] at hp
    exact hp
  have hl2 : l2NormSq νk ≤ C_A * (A.card : ℝ) * q ^ (-α * (k : ℝ)) * (A.card : ℝ) :=
    l2NormSq_pushProj_indReal_le hkm A hA_frost
  calc
    ∑ u : (TruncPoly F k)ˣ, ‖ringDFT (residueChar F k hk) (fun y => (νk y : ℂ)) u.val‖ ^ 2
        ≤ q ^ (k : ℝ) * l2NormSq νk := hsub.trans_eq hpars
    _ ≤ q ^ (k : ℝ) * (C_A * (A.card : ℝ) * q ^ (-α * (k : ℝ)) * (A.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hl2 (Real.rpow_nonneg hq_pos.le _)
    _ = C_A * (A.card : ℝ) ^ 2 * (q ^ (k : ℝ) * q ^ (-α * (k : ℝ))) := by ring
    _ = C_A * (A.card : ℝ) ^ 2 * q ^ ((1 - α) * (k : ℝ)) := by
          rw [← Real.rpow_add hq_pos]
          congr 2; ring

private lemma shell_dft_BC_pointwise_bound
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m r k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hrk : r + k = m) (hkm : k ≤ m)
    (B : Finset (TruncPoly F m)) (C : Finset (TruncPoly F m)ˣ)
    (β γ C_B C_C : ℝ) (hCC : 0 ≤ C_C)
    (hB_frost : ∀ y : TruncPoly F k,
      ((B.filter (fun b => truncMap hkm b = y)).card : ℝ) ≤
        C_B * (B.card : ℝ) * (Fintype.card F : ℝ) ^ (-β * (k : ℝ)))
    (hC_frost : ∀ w : (TruncPoly F k)ˣ,
      ((C.filter (fun c => truncUnitHom hkm c = w)).card : ℝ) ≤
        C_C * (C.card : ℝ) * (Fintype.card F : ℝ) ^ (-γ * (k : ℝ)))
    (u : (TruncPoly F k)ˣ) :
    ∑ c ∈ C, ‖ringDFT (residueChar F m hm) (indComplex B) (c.val * mulShift r hrk u.val)‖ ^ 2 ≤
      C_B * C_C * (B.card : ℝ) ^ 2 * (C.card : ℝ) *
        (Fintype.card F : ℝ) ^ ((1 - β - γ) * (k : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  let νk : TruncPoly F k → ℝ := pushProj hkm (indReal B)
  let σ : (TruncPoly F m)ˣ → ℝ := indUnitReal C
  let ψk := residueChar F k hk
  have hdft (c : (TruncPoly F m)ˣ) :
      ringDFT (residueChar F m hm) (indComplex B) (c.val * mulShift r hrk u.val) =
        ringDFT ψk (fun y => (νk y : ℂ)) ((truncUnitHom hkm c * u).val) := by
    have hfun : indComplex B = fun x => (indReal B x : ℂ) := funext (indComplex_eq_ofReal B)
    rw [hfun, mul_mulShift hrk hkm c.val u.val]
    exact ringDFT_mulShift_eq_pushProj F hm hk hrk hkm (indReal B) ((truncUnitHom hkm c * u).val)
  have hgroup :
      (∑ c ∈ C,
          ‖ringDFT (residueChar F m hm) (indComplex B) (c.val * mulShift r hrk u.val)‖ ^ 2) =
        ∑ w : (TruncPoly F k)ˣ,
          pushProjUnit hkm σ w * ‖ringDFT ψk (fun y => (νk y : ℂ)) (w * u).val‖ ^ 2 := by
    have hsumC :
        (∑ c ∈ C,
            ‖ringDFT (residueChar F m hm) (indComplex B) (c.val * mulShift r hrk u.val)‖ ^ 2) =
          ∑ c : (TruncPoly F m)ˣ,
            σ c * ‖ringDFT (residueChar F m hm) (indComplex B)
              (c.val * mulShift r hrk u.val)‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ C)]
      · refine Finset.sum_congr rfl fun c hc => ?_
        simp [σ, indUnitReal, hc]
      · intro c _ hc
        simp [σ, indUnitReal, hc]
    rw [hsumC]
    simp_rw [hdft]
    rw [← Finset.sum_fiberwise Finset.univ (truncUnitHom hkm)
      (fun c => σ c * ‖ringDFT ψk (fun y => (νk y : ℂ)) ((truncUnitHom hkm c * u).val)‖ ^ 2)]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hfib :
        (∑ c ∈ Finset.univ.filter (fun c : (TruncPoly F m)ˣ => truncUnitHom hkm c = w),
            σ c * ‖ringDFT ψk (fun y => (νk y : ℂ)) ((truncUnitHom hkm c * u).val)‖ ^ 2) =
          ∑ c ∈ Finset.univ.filter (fun c : (TruncPoly F m)ˣ => truncUnitHom hkm c = w),
            σ c * ‖ringDFT ψk (fun y => (νk y : ℂ)) (w * u).val‖ ^ 2 := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [(Finset.mem_filter.mp hc).2]
    rw [hfib, ← Finset.sum_mul, pushProjUnit]
  have hsum_units :
      (∑ w : (TruncPoly F k)ˣ, ‖ringDFT ψk (fun y => (νk y : ℂ)) (w * u).val‖ ^ 2) ≤
        ∑ ζ : TruncPoly F k, ‖ringDFT ψk (fun y => (νk y : ℂ)) ζ‖ ^ 2 := by
    have hshift :
        (∑ w : (TruncPoly F k)ˣ, ‖ringDFT ψk (fun y => (νk y : ℂ)) (w * u).val‖ ^ 2) =
          ∑ z : (TruncPoly F k)ˣ, ‖ringDFT ψk (fun y => (νk y : ℂ)) z.val‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.mulRight u) _ _ fun _ => rfl
    rw [hshift]
    let emb : (TruncPoly F k)ˣ ↪ TruncPoly F k := ⟨Units.val, fun _ _ h => Units.ext h⟩
    calc
      ∑ z : (TruncPoly F k)ˣ, ‖ringDFT ψk (fun y => (νk y : ℂ)) z.val‖ ^ 2
          = ∑ ζ ∈ Finset.univ.map emb, ‖ringDFT ψk (fun y => (νk y : ℂ)) ζ‖ ^ 2 :=
            (Finset.sum_map Finset.univ emb
              (fun ζ => ‖ringDFT ψk (fun y => (νk y : ℂ)) ζ‖ ^ 2)).symm
      _ ≤ ∑ ζ : TruncPoly F k, ‖ringDFT ψk (fun y => (νk y : ℂ)) ζ‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => sq_nonneg _)
  have hpars :
      ∑ ζ : TruncPoly F k, ‖ringDFT ψk (fun y => (νk y : ℂ)) ζ‖ ^ 2 =
        q ^ (k : ℝ) * l2NormSq νk := by
    have hp := parseval_truncPoly_ring F k hk (fun y => (νk y : ℂ))
    have hnorm : ∑ y : TruncPoly F k, ‖(νk y : ℂ)‖ ^ 2 = l2NormSq νk := by
      unfold l2NormSq
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm, Nat.cast_pow, ← Real.rpow_natCast] at hp
    exact hp
  have hMC0 : 0 ≤ C_C * (C.card : ℝ) * q ^ (-γ * (k : ℝ)) :=
    mul_nonneg (mul_nonneg hCC (Nat.cast_nonneg _)) (Real.rpow_nonneg hq_pos.le _)
  have hl2B : l2NormSq νk ≤ C_B * (B.card : ℝ) * q ^ (-β * (k : ℝ)) * (B.card : ℝ) :=
    l2NormSq_pushProj_indReal_le hkm B hB_frost
  calc
    ∑ c ∈ C, ‖ringDFT (residueChar F m hm) (indComplex B) (c.val * mulShift r hrk u.val)‖ ^ 2
        = ∑ w : (TruncPoly F k)ˣ,
            pushProjUnit hkm σ w * ‖ringDFT ψk (fun y => (νk y : ℂ)) (w * u).val‖ ^ 2 := hgroup
    _ ≤ ∑ w : (TruncPoly F k)ˣ,
            (C_C * (C.card : ℝ) * q ^ (-γ * (k : ℝ))) *
              ‖ringDFT ψk (fun y => (νk y : ℂ)) (w * u).val‖ ^ 2 := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [pushProjUnit_indUnitReal_eq_card_filter]
          exact hC_frost w
    _ = (C_C * (C.card : ℝ) * q ^ (-γ * (k : ℝ))) *
          ∑ w : (TruncPoly F k)ˣ, ‖ringDFT ψk (fun y => (νk y : ℂ)) (w * u).val‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (C_C * (C.card : ℝ) * q ^ (-γ * (k : ℝ))) * (q ^ (k : ℝ) * l2NormSq νk) :=
          mul_le_mul_of_nonneg_left (hsum_units.trans_eq hpars) hMC0
    _ ≤ (C_C * (C.card : ℝ) * q ^ (-γ * (k : ℝ))) *
          (q ^ (k : ℝ) * (C_B * (B.card : ℝ) * q ^ (-β * (k : ℝ)) * (B.card : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hl2B (Real.rpow_nonneg hq_pos.le _)) hMC0
    _ = C_B * C_C * (B.card : ℝ) ^ 2 * (C.card : ℝ) *
          (q ^ (-γ * (k : ℝ)) * q ^ (k : ℝ) * q ^ (-β * (k : ℝ))) := by ring
    _ = C_B * C_C * (B.card : ℝ) ^ 2 * (C.card : ℝ) * q ^ ((1 - β - γ) * (k : ℝ)) := by
          rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
          congr 2; ring

private lemma ringDFT_indComplex_zero
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m : ℕ} (hm : 0 < m) (A : Finset (TruncPoly F m)) :
    ‖ringDFT (residueChar F m hm) (indComplex A) 0‖ ^ 2 = (A.card : ℝ) ^ 2 := by
  unfold ringDFT indComplex
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Complex.norm_natCast]

private lemma sum_nonzero_truncPoly_shells
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (g : TruncPoly F m → ℝ) :
    ∑ ξ ∈ (Finset.univ : Finset (TruncPoly F m)).erase 0, g ξ =
      ∑ r : Fin m,
        ∑ u : (TruncPoly F (m - r.1))ˣ,
          g (mulShift r.1 (Nat.add_sub_of_le (Nat.le_of_lt r.2)) u.val) := by
  let shell (r : Fin m) : Finset (TruncPoly F m) :=
    Finset.univ.filter fun ξ : TruncPoly F m =>
      (∀ i : Fin m, i.1 < r.1 → ξ.coeff i = 0) ∧ ξ.coeff r ≠ 0
  have hpart : (Finset.univ : Finset (TruncPoly F m)).erase 0 = Finset.univ.biUnion shell := by
    ext ξ
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, shell,
      Finset.mem_filter, true_and]
    constructor
    · intro hξ0
      have hex : ∃ n : ℕ, ∃ hn : n < m, ξ.coeff ⟨n, hn⟩ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hξ0
        ext i
        exact hall i.1 i.2
      let r : ℕ := Nat.find hex
      rcases Nat.find_spec hex with ⟨hr_lt, hcoeff_ne⟩
      refine ⟨⟨r, hr_lt⟩, fun i hi => ?_, hcoeff_ne⟩
      have hmin := Nat.find_min hex hi
      push Not at hmin
      exact hmin i.2
    · rintro ⟨r, _, hr_ne⟩ h0
      rw [h0] at hr_ne
      exact hr_ne rfl
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) shell := by
    intro r₁ _ r₂ _ hne
    change Disjoint (shell r₁) (shell r₂)
    rw [Finset.disjoint_left]
    intro ξ h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨hz1, hne1⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨hz2, hne2⟩
    rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
    · exact hne1 (hz2 r₁ hlt)
    · exact hne (Fin.ext heq)
    · exact hne2 (hz1 r₂ hgt)
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hrk : r.1 + (m - r.1) = m := Nat.add_sub_of_le (Nat.le_of_lt r.2)
  have hk : 0 < m - r.1 := Nat.sub_pos_of_lt r.2
  refine (Finset.sum_bij
    (fun (u : (TruncPoly F (m - r.1))ˣ) _ => mulShift r.1 hrk u.val) ?_ ?_ ?_ ?_).symm
  · intro u _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => mulShift_coeff_of_lt hrk u.val hi, ?_⟩
    have hcoeff : (mulShift r.1 hrk u.val).coeff r = u.val.coeff ⟨0, hk⟩ := by
      have hle : r.1 ≤ r.1 := le_rfl
      rw [mulShift_coeff_of_le hrk u.val hle]
      congr 1; ext; simp
    rw [hcoeff]
    intro h0
    have h1 : (u.val * (u⁻¹ : (TruncPoly F (m - r.1))ˣ).val).coeff ⟨0, hk⟩ = 1 := by
      rw [Units.mul_inv]; simp
    have hz : (u.val * (u⁻¹ : (TruncPoly F (m - r.1))ˣ).val).coeff ⟨0, hk⟩ = 0 := by
      rw [TruncPoly.mul_coeff]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hsum
      · have hsum0 : i.1 + j.1 = 0 := hsum
        have hi0 : i = ⟨0, hk⟩ := Fin.ext (by omega)
        rw [hi0, h0, zero_mul]
      · rfl
    exact zero_ne_one (hz.symm.trans h1)
  · intro u₁ _ u₂ _ h
    apply Units.ext
    ext j
    have hcoeff := congrArg (fun x : TruncPoly F m => x.coeff ⟨r.1 + j.1, by omega⟩) h
    simpa [mulShift_coeff_add hrk] using hcoeff
  · intro ξ hξ
    rcases (Finset.mem_filter.mp hξ).2 with ⟨hz, hne⟩
    let u₀ : TruncPoly F (m - r.1) := ⟨fun j => ξ.coeff ⟨r.1 + j.1, by omega⟩⟩
    have hu₀_ne : u₀.coeff ⟨0, hk⟩ ≠ 0 := by simpa [u₀] using hne
    obtain ⟨u, hu⟩ := isUnit_of_coeff_zero_ne_zero hk hu₀_ne
    refine ⟨u, Finset.mem_univ _, ?_⟩
    ext i
    by_cases hi : r.1 ≤ i.1
    · rw [mulShift_coeff_of_le hrk _ hi, hu]
      dsimp [u₀]
      congr 1; ext; dsimp; omega
    · rw [mulShift_coeff_of_lt hrk _ (not_le.mp hi)]
      exact (hz i (not_le.mp hi)).symm
  · intro _ _; rfl

/-- **Baseline Remark 1.2 (Unconditional Supercritical 1D Parseval ABC Expansion)**:
For nonempty `A, B ⊆ TruncPoly F m` (`0 < m`) and nonempty `C ⊆ (TruncPoly F m)ˣ` satisfying
scale-uniform Frostman fiber bounds with exponents `α, β, γ` and constants `C_A, C_B, C_C ≥ 0`,
there exists `c ∈ C` such that **unconditionally** (with ZERO algebraic avoidance hypotheses):
`|A + c · B| ≥ q^{min(1, α + β + γ - 1) m} / (1 + m · C_A · C_B · C_C)`.
In the supercritical regime `β + γ > 1` with `α < 1`, the exponent `min(1, α + β + γ - 1)`
strictly exceeds `α`. -/
theorem supercritical_abc_parseval_expansion
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m : ℕ} (hm : 0 < m)
    (A B : Finset (TruncPoly F m)) (C : Finset (TruncPoly F m)ˣ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (α β γ C_A C_B C_C : ℝ) (hCA : 0 ≤ C_A) (hCB : 0 ≤ C_B) (hCC : 0 ≤ C_C)
    (hA_frost : ∀ (k : ℕ), 1 ≤ k → ∀ (hkm : k ≤ m) (y : TruncPoly F k),
      ((A.filter (fun a => truncMap hkm a = y)).card : ℝ) ≤
        C_A * (A.card : ℝ) * (Fintype.card F : ℝ) ^ (-α * (k : ℝ)))
    (hB_frost : ∀ (k : ℕ), 1 ≤ k → ∀ (hkm : k ≤ m) (y : TruncPoly F k),
      ((B.filter (fun b => truncMap hkm b = y)).card : ℝ) ≤
        C_B * (B.card : ℝ) * (Fintype.card F : ℝ) ^ (-β * (k : ℝ)))
    (hC_frost : ∀ (k : ℕ), 1 ≤ k → ∀ (hkm : k ≤ m) (w : (TruncPoly F k)ˣ),
      ((C.filter (fun c => truncUnitHom hkm c = w)).card : ℝ) ≤
        C_C * (C.card : ℝ) * (Fintype.card F : ℝ) ^ (-γ * (k : ℝ))) :
    ∃ c ∈ C,
      (Fintype.card F : ℝ) ^ (min 1 (α + β + γ - 1) * (m : ℝ)) /
          (1 + (m : ℝ) * C_A * C_B * C_C) ≤
        ((A + B.image (fun b => c.val * b)).card : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_ge_one : (1 : ℝ) ≤ q := by
    show (1 : ℝ) ≤ (Fintype.card F : ℝ)
    exact_mod_cast (Fintype.one_lt_card (α := F)).le
  have hq_pos : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq_ge_one
  set s : ℝ := min 1 (α + β + γ - 1)
  have hAB_pos : (0 : ℝ) < (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 := by
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
    positivity
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
  have hdenom_pos : (0 : ℝ) < 1 + (m : ℝ) * C_A * C_B * C_C := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hprod : 0 ≤ (m : ℝ) * C_A * C_B * C_C := by positivity
    linarith
  let f : TruncPoly F m → ℝ := fun ξ =>
    ‖ringDFT (residueChar F m hm) (indComplex A) ξ‖ ^ 2 *
      ∑ c ∈ C, ‖ringDFT (residueChar F m hm) (indComplex B) (c.val * ξ)‖ ^ 2
  have hzero_term : f 0 = (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 * (C.card : ℝ) := by
    dsimp [f]
    rw [ringDFT_indComplex_zero F hm A]
    have hB0 : ∑ c ∈ C, ‖ringDFT (residueChar F m hm) (indComplex B) (c.val * 0)‖ ^ 2 =
        (B.card : ℝ) ^ 2 * (C.card : ℝ) := by
      simp_rw [mul_zero, ringDFT_indComplex_zero F hm B]
      simp [mul_comm]
    rw [hB0]; ring
  have hshell_bound (r : Fin m) :
      (∑ u : (TruncPoly F (m - r.1))ˣ,
          f (mulShift r.1 (Nat.add_sub_of_le (Nat.le_of_lt r.2)) u.val)) ≤
        C_A * C_B * C_C * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 * (C.card : ℝ) *
          q ^ ((1 - s) * (m : ℝ)) := by
    let k : ℕ := m - r.1
    have hk : 0 < k := Nat.sub_pos_of_lt r.2
    have hkm : k ≤ m := Nat.sub_le m r.1
    have hrk : r.1 + k = m := Nat.add_sub_of_le (Nat.le_of_lt r.2)
    have hBC (u : (TruncPoly F k)ˣ) :
        ∑ c ∈ C, ‖ringDFT (residueChar F m hm) (indComplex B)
            (c.val * mulShift r.1 hrk u.val)‖ ^ 2 ≤
          C_B * C_C * (B.card : ℝ) ^ 2 * (C.card : ℝ) * q ^ ((1 - β - γ) * (k : ℝ)) :=
      shell_dft_BC_pointwise_bound F hm hk hrk hkm B C β γ C_B C_C hCC
        (hB_frost k hk hkm) (hC_frost k hk hkm) u
    have hA_shell := shell_dft_A_bound F hm hk hrk hkm A α C_A (hA_frost k hk hkm)
    have hBC_nn : 0 ≤ C_B * C_C * (B.card : ℝ) ^ 2 * (C.card : ℝ) * q ^ ((1 - β - γ) * (k : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCB hCC) (sq_nonneg _)) hC_pos.le)
        (Real.rpow_nonneg hq_pos.le _)
    have hexp : (1 - α) * (k : ℝ) + (1 - β - γ) * (k : ℝ) ≤ (1 - s) * (m : ℝ) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hkm_r : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
      have hs1 : s ≤ 1 := min_le_left _ _
      have hs2 : s ≤ α + β + γ - 1 := min_le_right _ _
      have hsum_eq : (1 - α) * (k : ℝ) + (1 - β - γ) * (k : ℝ) = (2 - α - β - γ) * (k : ℝ) := by
        ring
      rw [hsum_eq]
      by_cases hsign : 0 ≤ 2 - α - β - γ
      · have h1 : (2 - α - β - γ) * (k : ℝ) ≤ (2 - α - β - γ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hkm_r hsign
        have h2 : (2 - α - β - γ) * (m : ℝ) ≤ (1 - s) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
        exact h1.trans h2
      · have h1 : (2 - α - β - γ) * (k : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign) hk0
        have h2 : 0 ≤ (1 - s) * (m : ℝ) :=
          mul_nonneg (by linarith) (Nat.cast_nonneg m)
        exact h1.trans h2
    calc
      ∑ u : (TruncPoly F k)ˣ, f (mulShift r.1 hrk u.val)
          ≤ ∑ u : (TruncPoly F k)ˣ,
              ‖ringDFT (residueChar F m hm) (indComplex A) (mulShift r.1 hrk u.val)‖ ^ 2 *
                (C_B * C_C * (B.card : ℝ) ^ 2 * (C.card : ℝ) * q ^ ((1 - β - γ) * (k : ℝ))) :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hBC u) (sq_nonneg _)
      _ = (∑ u : (TruncPoly F k)ˣ,
              ‖ringDFT (residueChar F m hm) (indComplex A) (mulShift r.1 hrk u.val)‖ ^ 2) *
            (C_B * C_C * (B.card : ℝ) ^ 2 * (C.card : ℝ) * q ^ ((1 - β - γ) * (k : ℝ))) :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ (C_A * (A.card : ℝ) ^ 2 * q ^ ((1 - α) * (k : ℝ))) *
            (C_B * C_C * (B.card : ℝ) ^ 2 * (C.card : ℝ) * q ^ ((1 - β - γ) * (k : ℝ))) :=
            mul_le_mul_of_nonneg_right hA_shell hBC_nn
      _ = C_A * C_B * C_C * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 * (C.card : ℝ) *
            (q ^ ((1 - α) * (k : ℝ)) * q ^ ((1 - β - γ) * (k : ℝ))) := by ring
      _ = C_A * C_B * C_C * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 * (C.card : ℝ) *
            q ^ ((1 - α) * (k : ℝ) + (1 - β - γ) * (k : ℝ)) := by
            rw [← Real.rpow_add hq_pos]
      _ ≤ C_A * C_B * C_C * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 * (C.card : ℝ) *
            q ^ ((1 - s) * (m : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq_ge_one hexp) ?_
            have h1 : 0 ≤ C_A * C_B * C_C := mul_nonneg (mul_nonneg hCA hCB) hCC
            positivity
  have hsum_all :
      ∑ ξ : TruncPoly F m, f ξ ≤
        (1 + (m : ℝ) * C_A * C_B * C_C) * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 * (C.card : ℝ) *
          q ^ ((1 - s) * (m : ℝ)) := by
    have hsplit : ∑ ξ : TruncPoly F m, f ξ =
        f 0 + ∑ ξ ∈ (Finset.univ : Finset (TruncPoly F m)).erase 0, f ξ :=
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)).symm
    rw [hsplit, hzero_term, sum_nonzero_truncPoly_shells F f]
    have h1_le : (1 : ℝ) ≤ q ^ ((1 - s) * (m : ℝ)) := by
      have hexp0 : 0 ≤ (1 - s) * (m : ℝ) :=
        mul_nonneg (by have : s ≤ 1 := min_le_left _ _; linarith) (Nat.cast_nonneg m)
      simpa using Real.rpow_le_rpow_of_exponent_le hq_ge_one hexp0
    have hzero_le :
        (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 * (C.card : ℝ) ≤
          (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 * (C.card : ℝ) * q ^ ((1 - s) * (m : ℝ)) :=
      le_mul_of_one_le_right (mul_nonneg hAB_pos.le hC_pos.le) h1_le
    have hshells_le :
        (∑ r : Fin m, ∑ u : (TruncPoly F (m - r.1))ˣ,
            f (mulShift r.1 (Nat.add_sub_of_le (Nat.le_of_lt r.2)) u.val)) ≤
          (m : ℝ) * (C_A * C_B * C_C * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 * (C.card : ℝ) *
            q ^ ((1 - s) * (m : ℝ))) := by
      calc
        (∑ r : Fin m, ∑ u : (TruncPoly F (m - r.1))ˣ,
            f (mulShift r.1 (Nat.add_sub_of_le (Nat.le_of_lt r.2)) u.val))
            ≤ ∑ _r : Fin m,
                (C_A * C_B * C_C * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 * (C.card : ℝ) *
                  q ^ ((1 - s) * (m : ℝ))) := Finset.sum_le_sum fun r _ => hshell_bound r
        _ = (m : ℝ) * (C_A * C_B * C_C * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 * (C.card : ℝ) *
              q ^ ((1 - s) * (m : ℝ))) := by simp
    linarith only [hzero_le, hshells_le]
  have henergy_sum :
      ∑ c ∈ C, (additiveEnergy A (B.image (fun b => c.val * b)) : ℝ) ≤
        (C.card : ℝ) *
          ((1 + (m : ℝ) * C_A * C_B * C_C) * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 *
            q ^ (-(s * (m : ℝ)))) := by
    rw [abc_additive_energy_parseval F hm A B C]
    have hqm_inv_nn : 0 ≤ (q ^ m)⁻¹ := inv_nonneg.mpr (pow_nonneg hq_pos.le m)
    have hq_exp : (q ^ m)⁻¹ * q ^ ((1 - s) * (m : ℝ)) = q ^ (-(s * (m : ℝ))) := by
      rw [← Real.rpow_natCast q m, ← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos]
      congr 1; ring
    calc
      (q ^ m)⁻¹ * ∑ ξ : TruncPoly F m, f ξ
          ≤ (q ^ m)⁻¹ *
              ((1 + (m : ℝ) * C_A * C_B * C_C) * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 *
                (C.card : ℝ) * q ^ ((1 - s) * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_all hqm_inv_nn
      _ = (C.card : ℝ) *
            ((1 + (m : ℝ) * C_A * C_B * C_C) * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 *
              ((q ^ m)⁻¹ * q ^ ((1 - s) * (m : ℝ)))) := by ring
      _ = (C.card : ℝ) *
            ((1 + (m : ℝ) * C_A * C_B * C_C) * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 *
              q ^ (-(s * (m : ℝ)))) := by rw [hq_exp]
  -- Pigeonhole over `c ∈ C`
  have hex_c : ∃ c ∈ C,
      (additiveEnergy A (B.image (fun b => c.val * b)) : ℝ) ≤
        (1 + (m : ℝ) * C_A * C_B * C_C) * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 *
          q ^ (-(s * (m : ℝ))) := by
    by_contra hnone
    push Not at hnone
    have hgt :
        (C.card : ℝ) *
            ((1 + (m : ℝ) * C_A * C_B * C_C) * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 *
              q ^ (-(s * (m : ℝ)))) <
          ∑ c ∈ C, (additiveEnergy A (B.image (fun b => c.val * b)) : ℝ) := by
      calc
        (C.card : ℝ) *
            ((1 + (m : ℝ) * C_A * C_B * C_C) * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 *
              q ^ (-(s * (m : ℝ))))
            = ∑ _c ∈ C,
                ((1 + (m : ℝ) * C_A * C_B * C_C) * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 *
                  q ^ (-(s * (m : ℝ)))) := by simp
        _ < ∑ c ∈ C, (additiveEnergy A (B.image (fun b => c.val * b)) : ℝ) :=
              Finset.sum_lt_sum_of_nonempty hC hnone
    linarith only [hgt, henergy_sum]
  rcases hex_c with ⟨c, hcC, hcE⟩
  refine ⟨c, hcC, ?_⟩
  have hBcard : (B.image (fun b => c.val * b)).card = B.card := by
    refine Finset.card_image_of_injective B ?_
    intro b₁ b₂ h
    have := congrArg (fun x => (c⁻¹ : (TruncPoly F m)ˣ).val * x) h
    simpa [← mul_assoc] using this
  have hcs := cauchy_schwarz_sumset_additiveEnergy A (B.image (fun b => c.val * b))
  rw [hBcard] at hcs
  have hcard_nn : (0 : ℝ) ≤ ((A + B.image (fun b => c.val * b)).card : ℝ) := Nat.cast_nonneg _
  have hstep :
      (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 ≤
        ((A + B.image (fun b => c.val * b)).card : ℝ) *
          ((1 + (m : ℝ) * C_A * C_B * C_C) * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 *
            q ^ (-(s * (m : ℝ)))) :=
    hcs.trans (mul_le_mul_of_nonneg_left hcE hcard_nn)
  have hcancel :
      (1 : ℝ) ≤ ((A + B.image (fun b => c.val * b)).card : ℝ) *
        ((1 + (m : ℝ) * C_A * C_B * C_C) * q ^ (-(s * (m : ℝ)))) := by
    have hrew :
        ((A + B.image (fun b => c.val * b)).card : ℝ) *
            ((1 + (m : ℝ) * C_A * C_B * C_C) * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 *
              q ^ (-(s * (m : ℝ)))) =
          ((A + B.image (fun b => c.val * b)).card : ℝ) *
            ((1 + (m : ℝ) * C_A * C_B * C_C) * q ^ (-(s * (m : ℝ)))) *
            ((A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2) := by ring
    rw [hrew] at hstep
    exact le_of_mul_le_mul_right (by simpa [one_mul] using hstep) hAB_pos
  have hqsm_pos : (0 : ℝ) < q ^ (s * (m : ℝ)) := Real.rpow_pos_of_pos hq_pos _
  rw [div_le_iff₀ hdenom_pos]
  calc
    q ^ (s * (m : ℝ))
        = 1 * q ^ (s * (m : ℝ)) := (one_mul _).symm
    _ ≤ (((A + B.image (fun b => c.val * b)).card : ℝ) *
          ((1 + (m : ℝ) * C_A * C_B * C_C) * q ^ (-(s * (m : ℝ))))) * q ^ (s * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hcancel hqsm_pos.le
    _ = ((A + B.image (fun b => c.val * b)).card : ℝ) * (1 + (m : ℝ) * C_A * C_B * C_C) *
          (q ^ (-(s * (m : ℝ))) * q ^ (s * (m : ℝ))) := by ring
    _ = ((A + B.image (fun b => c.val * b)).card : ℝ) * (1 + (m : ℝ) * C_A * C_B * C_C) := by
          rw [← Real.rpow_add hq_pos, neg_add_cancel, Real.rpow_zero, mul_one]

end SupercriticalABCBaseline

/-! ## Section 2: Proposition 1.6 — Complete Subcritical ABC Obstruction Atlas Inside `R_ABC` -/

section SubcriticalABCObstructions

/-- Coordinate-residue additive subgroup `truncMod F m d r` of `TruncPoly F m`:
elements whose `i`-th coefficient vanishes whenever `r ≤ i % d`. -/
def truncMod (F : Type*) [CommRing F] (m d r : ℕ) : AddSubgroup (TruncPoly F m) where
  carrier := {x : TruncPoly F m | ∀ i : Fin m, r ≤ i.1 % d → x.coeff i = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  neg_mem' ha i hi := by simp [ha i hi]

/-- Finite set of elements of `truncMod F m d r`. -/
def truncModFinset (F : Type*) [Zero F] [Fintype F] [DecidableEq F] (m d r : ℕ) :
    Finset (TruncPoly F m) :=
  Finset.univ.filter fun x => ∀ i : Fin m, r ≤ i.1 % d → x.coeff i = 0

lemma mem_truncModFinset_iff {F : Type*} [Zero F] [Fintype F] [DecidableEq F]
    {m d r : ℕ} {x : TruncPoly F m} :
    x ∈ truncModFinset F m d r ↔ ∀ i : Fin m, r ≤ i.1 % d → x.coeff i = 0 := by
  simp [truncModFinset]

/-- Cardinality of a coordinate-support finset `{x | ∀ i ∉ S, x.coeff i = 0}` is `|F| ^ S.card`. -/
private lemma card_coordSupport_finset (F : Type*) [Zero F] [Fintype F] [DecidableEq F]
    {m : ℕ} (S : Finset (Fin m)) :
    (Finset.univ.filter (fun x : TruncPoly F m => ∀ i : Fin m, i ∉ S → x.coeff i = 0)).card =
      Fintype.card F ^ S.card := by
  let e : {x : TruncPoly F m // ∀ i : Fin m, i ∉ S → x.coeff i = 0} ≃ (↥S → F) :=
    { toFun := fun x i => x.1.coeff i.1
      invFun := fun f =>
        ⟨⟨fun i => if hi : i ∈ S then f ⟨i, hi⟩ else 0⟩, fun i hi => by simp [hi]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        ext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, (hx i hi).symm]
      right_inv := fun f => by
        funext ⟨i, hi⟩
        simp [hi] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe]

/-- Exact cardinality of `{i : Fin m | i.1 % d < r}` when `0 < d`, `r ≤ d`, and `d ∣ m`. -/
private lemma card_fin_mod_lt {m d r : ℕ} (hd : 0 < d) (hr : r ≤ d) (hdm : d ∣ m) :
    (Finset.univ.filter (fun i : Fin m => i.1 % d < r)).card = r * (m / d) := by
  have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
  let e : {i : Fin m // i.1 % d < r} ≃ Fin r × Fin (m / d) :=
    { toFun := fun i =>
        (⟨i.1.1 % d, i.2⟩,
         ⟨i.1.1 / d, (Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm, hmul]; exact i.1.2)⟩)
      invFun := fun p =>
        ⟨⟨d * p.2.1 + p.1.1, by
          have h1 : d * p.2.1 + p.1.1 < d * p.2.1 + d := Nat.add_lt_add_left (lt_of_lt_of_le p.1.2 hr) _
          have h2 : d * p.2.1 + d = d * (p.2.1 + 1) := by ring
          have h3 : d * (p.2.1 + 1) ≤ d * (m / d) := Nat.mul_le_mul_left d p.2.2
          omega⟩, by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le p.1.2 hr)]
          exact p.1.2⟩
      left_inv := fun ⟨⟨i, hi⟩, hmod⟩ => by
        apply Subtype.ext
        ext
        exact Nat.div_add_mod i d
      right_inv := fun ⟨⟨rem, hrem⟩, ⟨q, hq⟩⟩ => by
        ext
        · dsimp
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le hrem hr)]
        · dsimp
          rw [Nat.mul_add_div hd, Nat.div_eq_of_lt (lt_of_lt_of_le hrem hr), add_zero] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- Exact cardinality of `truncModFinset F m d r` when `0 < d`, `r ≤ d`, and `d ∣ m`. -/
lemma truncModFinset_card (F : Type*) [Zero F] [Fintype F] [DecidableEq F]
    {m d r : ℕ} (hd : 0 < d) (hr : r ≤ d) (hdm : d ∣ m) :
    (truncModFinset F m d r).card = Fintype.card F ^ (r * (m / d)) := by
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.1 % d < r
  have heq : truncModFinset F m d r =
      Finset.univ.filter (fun x : TruncPoly F m => ∀ i : Fin m, i ∉ S → x.coeff i = 0) := by
    ext x
    simp only [truncModFinset, S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [heq, card_coordSupport_finset, card_fin_mod_lt hd hr hdm]

/-- **Proposition 1.6(i) (General Modular ABC Invariance)**:
For `2 ≤ d`, `1 ≤ a`, `1 ≤ b`, `a + b - 1 ≤ d`, let `A = truncMod F m d (a + b - 1)`,
`B = truncMod F m d a`, and `c ∈ truncMod F m d b`. Then:
1. `c * y ∈ A` for every `y ∈ B`,
2. `A + c · B = A` identically as finite sets,
3. Whenever `d ∣ m`, `|A| = q^{(a + b - 1)(m/d)}`, `|B| = q^{a(m/d)}`,
   `|truncMod F m d b| = q^{b(m/d)}`. -/
theorem truncModule_abc_invariant
    (F : Type*) [CommRing F] [Fintype F] [DecidableEq F]
    {m d a b : ℕ} (hd : 2 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b - 1 ≤ d)
    (c : TruncPoly F m) (hc : c ∈ truncMod F m d b) :
    (∀ y ∈ truncMod F m d a, c * y ∈ truncMod F m d (a + b - 1)) ∧
    (truncModFinset F m d (a + b - 1) +
        (truncModFinset F m d a).image (fun y => c * y) =
      truncModFinset F m d (a + b - 1)) ∧
    (d ∣ m →
      (truncModFinset F m d (a + b - 1)).card = Fintype.card F ^ ((a + b - 1) * (m / d)) ∧
      (truncModFinset F m d a).card = Fintype.card F ^ (a * (m / d)) ∧
      (truncModFinset F m d b).card = Fintype.card F ^ (b * (m / d))) := by
  have hmul : ∀ y ∈ truncMod F m d a, c * y ∈ truncMod F m d (a + b - 1) := by
    intro y hy k hk
    rw [TruncPoly.mul_coeff]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hsum
    · by_cases hi : b ≤ i.1 % d
      · rw [hc i hi, zero_mul]
      · by_cases hj : a ≤ j.1 % d
        · rw [hy j hj, mul_zero]
        · exfalso
          have hi_lt : i.1 % d < b := lt_of_not_ge hi
          have hj_lt : j.1 % d < a := lt_of_not_ge hj
          have hsum_mod_lt : i.1 % d + j.1 % d < d := by omega
          have hk_mod : k.1 % d = i.1 % d + j.1 % d := by
            rw [← hsum, Nat.add_mod, Nat.mod_eq_of_lt hsum_mod_lt]
          omega
    · rfl
  have hsum_eq :
      truncModFinset F m d (a + b - 1) + (truncModFinset F m d a).image (fun y => c * y) =
        truncModFinset F m d (a + b - 1) := by
    apply Finset.Subset.antisymm
    · intro z hz
      rcases Finset.mem_add.mp hz with ⟨x, hx, w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      rw [mem_truncModFinset_iff] at hx hy ⊢
      exact (truncMod F m d (a + b - 1)).add_mem hx (hmul y hy)
    · intro x hx
      have h0 : (0 : TruncPoly F m) ∈ truncModFinset F m d a := by
        rw [mem_truncModFinset_iff]
        intro _ _; rfl
      have h0im : (0 : TruncPoly F m) ∈ (truncModFinset F m d a).image (fun y => c * y) :=
        Finset.mem_image.mpr ⟨0, h0, mul_zero c⟩
      simpa using Finset.add_mem_add hx h0im
  refine ⟨hmul, hsum_eq, fun hdm => ?_⟩
  have hd0 : 0 < d := by omega
  exact ⟨truncModFinset_card F hd0 hab hdm,
    truncModFinset_card F hd0 (by omega) hdm,
    truncModFinset_card F hd0 (by omega) hdm⟩

/-- **Proposition 1.6(i) (Explicit `(M_2, M_1, M_2)` Witness Over `R_3` at `α = 2/3, β = 1/3, γ = 2/3`)**:
At `d = 3, a = 1, b = 2, m = 3 * n` (`1 ≤ n`), `A = M_2`, `B = M_1`, and
`C = {c ∈ M_2 | c.coeff 0 ≠ 0}` satisfy `|A| = q^{2n}`, `|B| = q^n`,
`|C| = (q - 1) q^{2n - 1}`, every `c ∈ C` is a unit, and `A + c · B = A` identically. -/
theorem m2_m1_m2_subcritical_invariant
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) :
    let m : ℕ := 3 * n
    let hm : 0 < m := by omega
    let A : Finset (TruncPoly F m) := truncModFinset F m 3 2
    let B : Finset (TruncPoly F m) := truncModFinset F m 3 1
    let C : Finset (TruncPoly F m) := A.filter fun c => c.coeff ⟨0, hm⟩ ≠ 0
    A.card = Fintype.card F ^ (2 * n) ∧
    B.card = Fintype.card F ^ n ∧
    C.card = (Fintype.card F - 1) * Fintype.card F ^ (2 * n - 1) ∧
    (∀ c ∈ C, IsUnit c ∧ A + B.image (fun y => c * y) = A) := by
  intro m hm A B C
  have hdm : 3 ∣ m := ⟨n, rfl⟩
  have hdiv : m / 3 = n := Nat.mul_div_cancel_left n (by norm_num)
  have hAcard : A.card = Fintype.card F ^ (2 * n) := by
    simpa [A, hdiv] using truncModFinset_card F (m := m) (d := 3) (r := 2) (by norm_num) (by norm_num) hdm
  have hBcard : B.card = Fintype.card F ^ n := by
    simpa [B, hdiv] using truncModFinset_card F (m := m) (d := 3) (r := 1) (by norm_num) (by norm_num) hdm
  have hCcard : C.card = (Fintype.card F - 1) * Fintype.card F ^ (2 * n - 1) := by
    let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.1 % 3 < 2
    let z0 : Fin m := ⟨0, hm⟩
    have hz0 : z0 ∈ S := by
      simp [S, z0]
    have hScard : S.card = 2 * n := by
      simpa [S, hdiv] using card_fin_mod_lt (m := m) (d := 3) (r := 2) (by norm_num) (by norm_num) hdm
    have hSerase : (S.erase z0).card = 2 * n - 1 := by
      rw [Finset.card_erase_of_mem hz0, hScard]
    let e : {c : TruncPoly F m // c ∈ C} ≃ ({u : F // u ≠ 0} × (↥(S.erase z0) → F)) :=
      { toFun := fun c =>
          (⟨c.1.coeff z0, (Finset.mem_filter.mp c.2).2⟩, fun i => c.1.coeff i.1)
        invFun := fun p =>
          ⟨⟨fun i =>
              if hi0 : i = z0 then p.1.1
              else if hiS : i ∈ S.erase z0 then p.2 ⟨i, hiS⟩ else 0⟩, by
            refine Finset.mem_filter.mpr ⟨?_, by simp [z0, p.1.2]⟩
            rw [mem_truncModFinset_iff]
            intro i hi
            have hi_ne0 : i ≠ z0 := by
              intro h
              subst h
              simp [z0] at hi
            have hi_notS : i ∉ S.erase z0 := by
              simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and,
                not_and, not_lt]
              intro _
              exact hi
            simp [hi_ne0, hi_notS]⟩
        left_inv := fun ⟨c, hc⟩ => by
          apply Subtype.ext
          ext i
          rcases Finset.mem_filter.mp hc with ⟨hcA, _⟩
          rw [mem_truncModFinset_iff] at hcA
          by_cases hi0 : i = z0
          · simp [hi0]
          · by_cases hiS : i ∈ S.erase z0
            · simp [hi0, hiS]
            · simp only [hi0, ↓reduceDIte, hiS]
              have hge : 2 ≤ i.1 % 3 := by
                by_contra hlt
                push Not at hlt
                exact hiS (Finset.mem_erase.mpr ⟨hi0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)
              exact (hcA i hge).symm
        right_inv := fun ⟨⟨u, hu⟩, f⟩ => by
          apply Prod.ext
          · apply Subtype.ext; simp
          · funext ⟨i, hi⟩
            have hi0 : i ≠ z0 := (Finset.mem_erase.mp hi).1
            simp [hi0, hi] }
    have hne0_card : Fintype.card {u : F // u ≠ 0} = Fintype.card F - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod, hne0_card,
      Fintype.card_fun, Fintype.card_coe, hSerase]
  refine ⟨hAcard, hBcard, hCcard, fun c hc => ?_⟩
  rcases Finset.mem_filter.mp hc with ⟨hcA, hc0⟩
  rw [mem_truncModFinset_iff] at hcA
  have hinv := truncModule_abc_invariant F (m := m) (d := 3) (a := 1) (b := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) c hcA
  exact ⟨isUnit_of_coeff_zero_ne_zero hm hc0, hinv.2.1⟩

/-- Polynomial degree-bounded finset `{x : TruncPoly F m | ∀ i ≥ d, x.coeff i = 0}` (size `q^d`). -/
def polyDegLt (F : Type*) [Zero F] [Fintype F] [DecidableEq F] (m d : ℕ) :
    Finset (TruncPoly F m) :=
  Finset.univ.filter fun x => ∀ i : Fin m, d ≤ i.1 → x.coeff i = 0

/-- Monic shift-unit finset `{c : TruncPoly F m | c.coeff 0 = 1 ∧ ∀ i > d_C, c.coeff i = 0}`
representing `1 + t · polyDegLt F m d_C` (size `q^{d_C}` when `d_C < m`). -/
def polyUnitShift (F : Type*) [Zero F] [One F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 0 < m) (d_C : ℕ) : Finset (TruncPoly F m) :=
  Finset.univ.filter fun c =>
    c.coeff ⟨0, hm⟩ = 1 ∧ ∀ i : Fin m, d_C < i.1 → c.coeff i = 0

lemma polyDegLt_card (F : Type*) [Zero F] [Fintype F] [DecidableEq F]
    {m d : ℕ} (hd : d ≤ m) :
    (polyDegLt F m d).card = Fintype.card F ^ d := by
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.1 < d
  have hScard : S.card = d := by
    let e : {i : Fin m // i.1 < d} ≃ Fin d :=
      { toFun := fun i => ⟨i.1.1, i.2⟩
        invFun := fun j => ⟨⟨j.1, lt_of_lt_of_le j.2 hd⟩, j.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
  have heq : polyDegLt F m d =
      Finset.univ.filter (fun x : TruncPoly F m => ∀ i : Fin m, i ∉ S → x.coeff i = 0) := by
    ext x
    simp only [polyDegLt, S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [heq, card_coordSupport_finset, hScard]

lemma polyUnitShift_card (F : Type*) [Zero F] [One F] [Fintype F] [DecidableEq F]
    {m d_C : ℕ} (hm : 0 < m) (hdC : d_C < m) :
    (polyUnitShift F hm d_C).card = Fintype.card F ^ d_C := by
  let e : {c : TruncPoly F m // c ∈ polyUnitShift F hm d_C} ≃ (Fin d_C → F) :=
    { toFun := fun c j => c.1.coeff ⟨j.1 + 1, by omega⟩
      invFun := fun f =>
        ⟨⟨fun i =>
            if hi0 : i.1 = 0 then 1
            else if hiC : i.1 ≤ d_C then f ⟨i.1 - 1, by omega⟩ else 0⟩, by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, fun i hi => ?_⟩
          have hi0 : i.1 ≠ 0 := by omega
          have hiC : ¬ i.1 ≤ d_C := not_le.mpr hi
          simp [hi0, hiC]⟩
      left_inv := fun ⟨c, hc⟩ => by
        apply Subtype.ext
        ext i
        rcases (Finset.mem_filter.mp hc).2 with ⟨hc0, hcgt⟩
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = ⟨0, hm⟩ := Fin.ext hi0
          simp [hi_eq, hc0]
        · by_cases hiC : i.1 ≤ d_C
          · simp only [hi0, ↓reduceDIte, hiC]
            congr 1; ext; dsimp; omega
          · simp only [hi0, ↓reduceDIte, hiC]
            exact (hcgt i (lt_of_not_ge hiC)).symm
      right_inv := fun f => by
        funext j
        have h2 : j.1 + 1 ≤ d_C := by omega
        simp [h2] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

/-- **Proposition 1.6(ii) (Exact Polynomial-Degree Boundary `β + γ = α` vs Strict Expansion)**:
1. For `d_B + d_C ≤ d_A`, `polyDegLt F m d_A + c · polyDegLt F m d_B = polyDegLt F m d_A`
   for EVERY `c ∈ polyUnitShift F hm d_C`.
2. At the exact threshold `d_B + d_C = d_A + 1` (`1 ≤ d_B`, `1 ≤ d_C`, `d_A < m`), there exists
   `c ∈ polyUnitShift F hm d_C` (explicitly `1 + t^{d_C}`) achieving strict expansion
   `|A + c · B| ≥ |F| · |A| = |F|^{d_A + 1} > |A|`. -/
theorem polyDeg_abc_boundary_invariant
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m d_A d_B d_C : ℕ} (hm : 0 < m) :
    (d_B + d_C ≤ d_A →
      ∀ c ∈ polyUnitShift F hm d_C,
        polyDegLt F m d_A + (polyDegLt F m d_B).image (fun b => c * b) = polyDegLt F m d_A) ∧
    (1 ≤ d_B → 1 ≤ d_C → d_B + d_C = d_A + 1 → d_A < m →
      ∃ c ∈ polyUnitShift F hm d_C,
        Fintype.card F * (polyDegLt F m d_A).card ≤
          (polyDegLt F m d_A + (polyDegLt F m d_B).image (fun b => c * b)).card ∧
        (polyDegLt F m d_A).card <
          (polyDegLt F m d_A + (polyDegLt F m d_B).image (fun b => c * b)).card) := by
  constructor
  · intro hle c hc
    rcases (Finset.mem_filter.mp hc).2 with ⟨_, hcgt⟩
    apply Finset.Subset.antisymm
    · intro z hz
      rcases Finset.mem_add.mp hz with ⟨a, ha, w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => ?_⟩
      rw [TruncPoly.add_coeff, ha' k hk, zero_add, TruncPoly.mul_coeff]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hsum
      · by_cases hi : d_C < i.1
        · rw [hcgt i hi, zero_mul]
        · have hj : d_B ≤ j.1 := by omega
          rw [hb' j hj, mul_zero]
      · rfl
    · intro a ha
      have h0B : (0 : TruncPoly F m) ∈ polyDegLt F m d_B :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
      have h0im : (0 : TruncPoly F m) ∈ (polyDegLt F m d_B).image (fun b => c * b) :=
        Finset.mem_image.mpr ⟨0, h0B, mul_zero c⟩
      simpa using Finset.add_mem_add ha h0im
  · intro hdB hdC hsum hdAm
    let c : TruncPoly F m := ⟨fun i => if i.1 = 0 ∨ i.1 = d_C then 1 else 0⟩
    have hc_mem : c ∈ polyUnitShift F hm d_C := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [c], fun i hi => ?_⟩
      have hne : ¬ (i.1 = 0 ∨ i.1 = d_C) := by omega
      simp [c, hne]
    let bMon (u : F) : TruncPoly F m := ⟨fun j => if j.1 = d_B - 1 then u else 0⟩
    have hb_mem (u : F) : bMon u ∈ polyDegLt F m d_B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
      have hne : j.1 ≠ d_B - 1 := by omega
      simp [bMon, hne]
    have hcb_top (u : F) : (c * bMon u).coeff ⟨d_A, hdAm⟩ = u := by
      rw [TruncPoly.mul_coeff]
      let i0 : Fin m := ⟨d_C, by omega⟩
      let j0 : Fin m := ⟨d_B - 1, by omega⟩
      rw [Finset.sum_eq_single i0]
      · rw [Finset.sum_eq_single j0]
        · have hij : i0.1 + j0.1 = d_A := by dsimp [i0, j0]; omega
          simp [i0, j0, c, bMon, hij]
        · intro j _ hjne
          have hjval : j.1 ≠ d_B - 1 := fun h => hjne (Fin.ext h)
          simp [bMon, hjval]
        · intro h; exact absurd (Finset.mem_univ j0) h
      · intro i _ hine
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hsum_ij
        · by_cases hj : j.1 = d_B - 1
          · have hsum_ij' : i.1 + j.1 = d_A := hsum_ij
            have hival : i.1 = d_C := by omega
            exact absurd (Fin.ext hival) hine
          · simp [bMon, hj]
        · rfl
      · intro h; exact absurd (Finset.mem_univ i0) h
    let f : TruncPoly F m × F → TruncPoly F m := fun p => p.1 + c * bMon p.2
    let dom : Finset (TruncPoly F m × F) := polyDegLt F m d_A ×ˢ Finset.univ
    have hf_maps : dom.image f ⊆ polyDegLt F m d_A + (polyDegLt F m d_B).image (fun b => c * b) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨a, u⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨ha, _⟩
      exact Finset.add_mem_add ha (Finset.mem_image.mpr ⟨bMon u, hb_mem u, rfl⟩)
    have hf_inj : Set.InjOn f dom := by
      rintro ⟨a₁, u₁⟩ h1 ⟨a₂, u₂⟩ h2 heq
      have ha1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
      have ha2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
      have htop := congrArg (fun x : TruncPoly F m => x.coeff ⟨d_A, hdAm⟩) heq
      dsimp only [f] at htop
      rw [TruncPoly.add_coeff, TruncPoly.add_coeff, ha1 ⟨d_A, hdAm⟩ le_rfl,
        ha2 ⟨d_A, hdAm⟩ le_rfl, zero_add, zero_add, hcb_top u₁, hcb_top u₂] at htop
      subst htop
      have ha_eq : a₁ = a₂ := add_right_cancel heq
      exact Prod.ext ha_eq rfl
    have hcard_ge :
        Fintype.card F * (polyDegLt F m d_A).card ≤
          (polyDegLt F m d_A + (polyDegLt F m d_B).image (fun b => c * b)).card := by
      have h1 : (dom.image f).card = Fintype.card F * (polyDegLt F m d_A).card := by
        rw [Finset.card_image_of_injOn hf_inj, Finset.card_product, Finset.card_univ, mul_comm]
      rw [← h1]
      exact Finset.card_le_card hf_maps
    have hA_pos : 0 < (polyDegLt F m d_A).card := by
      rw [polyDegLt_card F (Nat.le_of_lt hdAm)]
      exact pow_pos Fintype.card_pos d_A
    have hlt : (polyDegLt F m d_A).card <
        (polyDegLt F m d_A + (polyDegLt F m d_B).image (fun b => c * b)).card := by
      have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
      calc
        (polyDegLt F m d_A).card = 1 * (polyDegLt F m d_A).card := (one_mul _).symm
        _ < Fintype.card F * (polyDegLt F m d_A).card := Nat.mul_lt_mul_of_pos_right hq_gt hA_pos
        _ ≤ (polyDegLt F m d_A + (polyDegLt F m d_B).image (fun b => c * b)).card := hcard_ge
    exact ⟨c, hc_mem, hcard_ge, hlt⟩

/-- Unramified subring finset `S_E = {x : TruncPoly F m | ∀ i, x.coeff i ∈ E}` for `E : Subfield F`. -/
noncomputable def unramifiedSubring (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (E : Subfield F) : Finset (TruncPoly F m) :=
  letI : DecidablePred (· ∈ E) := Classical.decPred _
  Finset.univ.filter fun x => ∀ i : Fin m, x.coeff i ∈ E

/-- Unit subset `C_E = {c ∈ S_E | c.coeff 0 ≠ 0}` of the unramified subring `S_E`. -/
noncomputable def unramifiedUnits (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 0 < m) (E : Subfield F) : Finset (TruncPoly F m) :=
  (unramifiedSubring F m E).filter fun c => c.coeff ⟨0, hm⟩ ≠ 0

/-- **Proposition 1.6(iii) (Unramified Subring Obstruction: Zero Valuation Gaps Yet `J_full = ∅`)**:
For any proper subfield `E : Subfield F` (`E ≠ ⊤`), `m ≥ 2`, `S_E = unramifiedSubring F m E`,
and `C_E = unramifiedUnits F hm E`:
1. `S_E + c · S_E = S_E` identically for every `c ∈ C_E`,
2. For EVERY `j : Fin m` with `1 ≤ j.1`, there exist `c₁, c₂ ∈ C_E` such that `c₁ - c₂`
   has exact `t`-adic valuation `j` (zero valuation gaps in `{1, ..., m - 1}`),
3. Yet for EVERY `j : Fin m`, the `ZMod p`-span of the leading differences
   `{(c₁ - c₂).coeff j | c₁, c₂ ∈ C_E}` is a proper subspace of `F` (contained in `E ≠ ⊤`),
   hence `J_full(C_E) = ∅`. -/
theorem unramified_subring_abc_invariant
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m : ℕ} (hm : 2 ≤ m)
    (E : Subfield F) (hE_ne_top : E ≠ ⊤) :
    let hm0 : 0 < m := by omega
    let S_E := unramifiedSubring F m E
    let C_E := unramifiedUnits F hm0 E
    (∀ c ∈ C_E, S_E + S_E.image (fun y => c * y) = S_E) ∧
    (∀ j : Fin m, 1 ≤ j.1 →
      ∃ c₁ ∈ C_E, ∃ c₂ ∈ C_E,
        (∀ i : Fin m, i.1 < j.1 → (c₁ - c₂).coeff i = 0) ∧ (c₁ - c₂).coeff j ≠ 0) ∧
    (∀ j : Fin m,
      Submodule.span (ZMod p) {x : F | ∃ c₁ ∈ C_E, ∃ c₂ ∈ C_E, x = (c₁ - c₂).coeff j} ≠ ⊤) := by
  classical
  intro hm0 S_E C_E
  have hmem_S (x : TruncPoly F m) : x ∈ S_E ↔ ∀ i : Fin m, x.coeff i ∈ E := by
    simp [S_E, unramifiedSubring]
  have hmul_S {a b : TruncPoly F m} (ha : a ∈ S_E) (hb : b ∈ S_E) : a * b ∈ S_E := by
    rw [hmem_S] at ha hb ⊢
    intro k
    rw [TruncPoly.mul_coeff]
    refine sum_mem fun i _ => sum_mem fun j _ => ?_
    split_ifs
    · exact E.mul_mem (ha i) (hb j)
    · exact E.zero_mem
  have hpart1 : ∀ c ∈ C_E, S_E + S_E.image (fun y => c * y) = S_E := by
    intro c hc
    have hcS : c ∈ S_E := (Finset.mem_filter.mp hc).1
    apply Finset.Subset.antisymm
    · intro z hz
      rcases Finset.mem_add.mp hz with ⟨a, ha, w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
      rw [hmem_S] at ha ⊢
      have hcb := (hmem_S (c * b)).mp (hmul_S hcS hb)
      intro i
      exact E.add_mem (ha i) (hcb i)
    · intro a ha
      have h0S : (0 : TruncPoly F m) ∈ S_E := (hmem_S 0).mpr fun _ => E.zero_mem
      have h0im : (0 : TruncPoly F m) ∈ S_E.image (fun y => c * y) :=
        Finset.mem_image.mpr ⟨0, h0S, mul_zero c⟩
      simpa using Finset.add_mem_add ha h0im
  have hpart2 : ∀ j : Fin m, 1 ≤ j.1 →
      ∃ c₁ ∈ C_E, ∃ c₂ ∈ C_E,
        (∀ i : Fin m, i.1 < j.1 → (c₁ - c₂).coeff i = 0) ∧ (c₁ - c₂).coeff j ≠ 0 := by
    intro j hj
    let c₁ : TruncPoly F m := ⟨fun i => if i.1 = 0 ∨ i = j then 1 else 0⟩
    let c₂ : TruncPoly F m := 1
    have hc₁ : c₁ ∈ C_E := by
      refine Finset.mem_filter.mpr ⟨(hmem_S c₁).mpr fun i => ?_, by simp [c₁]⟩
      dsimp [c₁]
      split_ifs
      · exact E.one_mem
      · exact E.zero_mem
    have hc₂ : c₂ ∈ C_E := by
      refine Finset.mem_filter.mpr ⟨(hmem_S c₂).mpr fun i => ?_, by simp [c₂]⟩
      simp only [c₂, TruncPoly.one_coeff]
      split_ifs
      · exact E.one_mem
      · exact E.zero_mem
    refine ⟨c₁, hc₁, c₂, hc₂, ?_, ?_⟩
    · intro i hi
      have hij : i ≠ j := fun h => by omega
      by_cases hi0 : i.1 = 0
      · simp [c₁, c₂, hi0, hij]
      · simp [c₁, c₂, hi0, hij]
    · have hj0 : j.1 ≠ 0 := by omega
      simp [c₁, c₂, hj0]
  have hpart3 : ∀ j : Fin m,
      Submodule.span (ZMod p) {x : F | ∃ c₁ ∈ C_E, ∃ c₂ ∈ C_E, x = (c₁ - c₂).coeff j} ≠ ⊤ := by
    intro j htop
    let Emod : Submodule (ZMod p) F :=
      { carrier := (E : Set F)
        zero_mem' := E.zero_mem
        add_mem' := E.add_mem
        smul_mem' := fun z x hx => by
          have hz_eq : algebraMap (ZMod p) F z = (z.val : F) := by
            calc
              algebraMap (ZMod p) F z = algebraMap (ZMod p) F (z.val : ZMod p) := by
                rw [ZMod.natCast_zmod_val]
              _ = (z.val : F) := map_natCast _ _
          rw [Algebra.smul_def, hz_eq]
          exact E.mul_mem (natCast_mem E z.val) hx }
    have hle : Submodule.span (ZMod p)
        {x : F | ∃ c₁ ∈ C_E, ∃ c₂ ∈ C_E, x = (c₁ - c₂).coeff j} ≤ Emod := by
      rw [Submodule.span_le]
      rintro x ⟨c₁, hc₁, c₂, hc₂, rfl⟩
      have h1 := (hmem_S c₁).mp (Finset.mem_filter.mp hc₁).1 j
      have h2 := (hmem_S c₂).mp (Finset.mem_filter.mp hc₂).1 j
      exact E.sub_mem h1 h2
    rw [htop] at hle
    apply hE_ne_top
    ext x
    simp only [Subfield.mem_top, iff_true]
    exact hle Submodule.mem_top
  exact ⟨hpart1, hpart2, hpart3⟩

end SubcriticalABCObstructions

/-! ## Section 3: Theorem 1.8(a) — Multiscale `R_2 → R_3` Switching Self-Destruction vs Nested `R_4 → R_2` -/

section MultiscaleSwitching

/-- Non-nested multiscale switching set `R_2 → R_3`:
supported on even coordinates `< N₁` and on `i ≡ N₁ (mod 3)` for `N₁ ≤ i < N₂`,
and vanishing at all coordinates `≥ N₂`. -/
def switchSet (F : Type*) [Zero F] [Fintype F] [DecidableEq F] (m N₁ N₂ : ℕ) :
    Finset (TruncPoly F m) :=
  Finset.univ.filter fun x =>
    ∀ i : Fin m,
      (i.1 < N₁ → i.1 % 2 ≠ 0 → x.coeff i = 0) ∧
      (N₁ ≤ i.1 → i.1 < N₂ → (i.1 - N₁) % 3 ≠ 0 → x.coeff i = 0) ∧
      (N₂ ≤ i.1 → x.coeff i = 0)

/-- **Theorem 1.8(a) (Multiscale `R_2 → R_3` Switching Self-Destruction)**:
For `6 ≤ N₁`, `N₁ + 6 ≤ N₂`, `N₂ ≤ m`, let `S := switchSet F m N₁ N₂`.
For EVERY `c : TruncPoly F m` with `c.coeff 2 ≠ 0` (in particular, every unit in `S`
with nonzero `t^2` term), the map `(a, v) ↦ a + c · ∑_{k < (N₂ - N₁)/3} v_k t^{N₁ + 3k}`
is triangularly injective on `S × F^{(N₂ - N₁)/3}` into `S + c · S`, yielding:
`q ^ ((N₂ - N₁) / 3) * |S| ≤ |S + c · S|`.
Moreover, `S` explicitly contains a unit `c` with `c.coeff 0 ≠ 0`, `c.coeff 2 ≠ 0`,
and `c.coeff 4 ≠ 0` achieving this exponential expansion. -/
theorem multiscale_r2_r3_switching_expansion
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m N₁ N₂ : ℕ} (hN₁ : 6 ≤ N₁) (hN₁₂ : N₁ + 6 ≤ N₂) (hN₂m : N₂ ≤ m) :
    let S := switchSet F m N₁ N₂
    (∀ c : TruncPoly F m, c.coeff ⟨2, by omega⟩ ≠ 0 →
      Fintype.card F ^ ((N₂ - N₁) / 3) * S.card ≤
        (S + S.image (fun b => c * b)).card) ∧
    (∃ c ∈ S,
      c.coeff ⟨0, by omega⟩ ≠ 0 ∧
      c.coeff ⟨2, by omega⟩ ≠ 0 ∧
      c.coeff ⟨4, by omega⟩ ≠ 0 ∧
      IsUnit c ∧
      Fintype.card F ^ ((N₂ - N₁) / 3) * S.card ≤
        (S + S.image (fun b => c * b)).card) := by
  intro S
  set K : ℕ := (N₂ - N₁) / 3
  have hexp_main : ∀ c : TruncPoly F m, c.coeff ⟨2, by omega⟩ ≠ 0 →
      Fintype.card F ^ K * S.card ≤ (S + S.image (fun b => c * b)).card := by
    intro c hc2
    let bOf (v : Fin K → F) : TruncPoly F m :=
      ⟨fun j =>
        if h : N₁ ≤ j.1 ∧ (j.1 - N₁) % 3 = 0 ∧ (j.1 - N₁) / 3 < K then
          v ⟨(j.1 - N₁) / 3, h.2.2⟩
        else 0⟩
    have hbOf_mem (v : Fin K → F) : bOf v ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ⟨?_, ?_, ?_⟩⟩
      · intro hi _
        have hnot : ¬ (N₁ ≤ i.1 ∧ (i.1 - N₁) % 3 = 0 ∧ (i.1 - N₁) / 3 < K) := by omega
        simp [bOf, hnot]
      · intro _ _ hmod
        have hnot : ¬ (N₁ ≤ i.1 ∧ (i.1 - N₁) % 3 = 0 ∧ (i.1 - N₁) / 3 < K) := fun h => hmod h.2.1
        simp [bOf, hnot]
      · intro hi
        have hge : K ≤ (i.1 - N₁) / 3 := Nat.div_le_div_right (by omega)
        have hnot : ¬ (N₁ ≤ i.1 ∧ (i.1 - N₁) % 3 = 0 ∧ (i.1 - N₁) / 3 < K) := fun h =>
          not_lt_of_ge hge h.2.2
        simp [bOf, hnot]
    have hbOf_coeff_step (v : Fin K → F) (r : Fin K) :
        (bOf v).coeff ⟨N₁ + 3 * r.1, by omega⟩ = v r := by
      have hcond : N₁ ≤ N₁ + 3 * r.1 ∧ ((N₁ + 3 * r.1) - N₁) % 3 = 0 ∧
          ((N₁ + 3 * r.1) - N₁) / 3 < K := by
        refine ⟨Nat.le_add_right _ _, ?_, ?_⟩
        · rw [Nat.add_sub_cancel_left, Nat.mul_mod_right]
        · rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by norm_num)]
          exact r.2
      dsimp only [bOf]
      rw [dite_eq_left hcond]
      congr 1
      ext
      dsimp
      rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by norm_num)]
    let f : TruncPoly F m × (Fin K → F) → TruncPoly F m := fun p => p.1 + c * bOf p.2
    let dom : Finset (TruncPoly F m × (Fin K → F)) := S ×ˢ Finset.univ
    have hf_maps : dom.image f ⊆ S + S.image (fun b => c * b) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨a, v⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨ha, _⟩
      exact Finset.add_mem_add ha (Finset.mem_image.mpr ⟨bOf v, hbOf_mem v, rfl⟩)
    have hf_inj : Set.InjOn f dom := by
      rintro ⟨a₁, v₁⟩ h1 ⟨a₂, v₂⟩ h2 heq
      have ha1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
      have ha2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
      have hv_eq : v₁ = v₂ := by
        funext k
        revert k
        have hind : ∀ n : ℕ, ∀ hn : n < K, v₁ ⟨n, hn⟩ = v₂ ⟨n, hn⟩ := by
          intro n
          induction n using Nat.strong_induction_on with
          | ind k ih =>
            intro hk
            have hidx_lt : N₁ + 3 * k + 2 < N₂ := by
              have h3 : 3 * (k + 1) ≤ N₂ - N₁ := by
                have hk1 : k + 1 ≤ K := hk
                have hmul : 3 * (k + 1) ≤ 3 * K := Nat.mul_le_mul_left 3 hk1
                exact hmul.trans (Nat.mul_div_le (N₂ - N₁) 3)
              omega
            let idx : Fin m := ⟨N₁ + 3 * k + 2, lt_of_lt_of_le hidx_lt hN₂m⟩
            have hmod_ne : (idx.1 - N₁) % 3 ≠ 0 := by
              dsimp [idx]; omega
            have ha1_zero : a₁.coeff idx = 0 := (ha1 idx).2.1 (by dsimp [idx]; omega) hidx_lt hmod_ne
            have ha2_zero : a₂.coeff idx = 0 := (ha2 idx).2.1 (by dsimp [idx]; omega) hidx_lt hmod_ne
            have hcoeff_eq : (c * bOf v₁).coeff idx = (c * bOf v₂).coeff idx := by
              have h := congrArg (fun x : TruncPoly F m => x.coeff idx) heq
              dsimp only [f] at h
              rwa [TruncPoly.add_coeff, TruncPoly.add_coeff, ha1_zero, ha2_zero,
                zero_add, zero_add] at h
            have hdiff_zero : (c * (bOf v₁ - bOf v₂)).coeff idx = 0 := by
              rw [mul_sub, TruncPoly.sub_coeff, hcoeff_eq, sub_self]
            have hsingle :
                (c * (bOf v₁ - bOf v₂)).coeff idx =
                  c.coeff ⟨2, by omega⟩ * (v₁ ⟨k, hk⟩ - v₂ ⟨k, hk⟩) := by
              rw [TruncPoly.mul_coeff]
              let i0 : Fin m := ⟨2, by omega⟩
              let j0 : Fin m := ⟨N₁ + 3 * k, by omega⟩
              rw [Finset.sum_eq_single i0]
              · rw [Finset.sum_eq_single j0]
                · have hij : i0.1 + j0.1 = idx.1 := by dsimp [i0, j0, idx]; omega
                  simp only [hij, ↓reduceIte, TruncPoly.sub_coeff]
                  rw [hbOf_coeff_step v₁ ⟨k, hk⟩, hbOf_coeff_step v₂ ⟨k, hk⟩]
                · intro j _ hjne
                  split_ifs with hsum_ij
                  · exfalso
                    have hsum' : 2 + j.1 = N₁ + 3 * k + 2 := hsum_ij
                    exact hjne (Fin.ext (by dsimp [j0]; omega))
                  · rfl
                · intro h; exact absurd (Finset.mem_univ j0) h
              · intro i _ hine
                refine Finset.sum_eq_zero fun j _ => ?_
                split_ifs with hsum_ij
                · by_cases hcond : N₁ ≤ j.1 ∧ (j.1 - N₁) % 3 = 0 ∧ (j.1 - N₁) / 3 < K
                  · have hsum' : i.1 + j.1 = N₁ + 3 * k + 2 := hsum_ij
                    set r : ℕ := (j.1 - N₁) / 3
                    have hj_eq : j.1 = N₁ + 3 * r := by omega
                    have hr_le : r ≤ k := by omega
                    have hr_ne : r ≠ k := by
                      intro hrk
                      apply hine
                      exact Fin.ext (by dsimp [i0]; omega)
                    have hr_lt : r < k := lt_of_le_of_ne hr_le hr_ne
                    have hvr : v₁ ⟨r, hcond.2.2⟩ = v₂ ⟨r, hcond.2.2⟩ := ih r hr_lt hcond.2.2
                    simp [TruncPoly.sub_coeff, bOf, hcond, r, hvr]
                  · simp [TruncPoly.sub_coeff, bOf, hcond]
                · rfl
              · intro h; exact absurd (Finset.mem_univ i0) h
            rw [hsingle] at hdiff_zero
            rcases mul_eq_zero.mp hdiff_zero with hc0 | hsub0
            · exact absurd hc0 hc2
            · exact sub_eq_zero.mp hsub0
        intro k
        exact hind k.1 k.2
      subst hv_eq
      exact Prod.ext (add_right_cancel heq) rfl
    have hcard_eq : (dom.image f).card = Fintype.card F ^ K * S.card := by
      rw [Finset.card_image_of_injOn hf_inj, Finset.card_product, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, mul_comm]
    rw [← hcard_eq]
    exact Finset.card_le_card hf_maps
  refine ⟨hexp_main, ?_⟩
  let c0 : TruncPoly F m := ⟨fun i => if i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 4 then 1 else 0⟩
  have hc0_mem : c0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ⟨?_, ?_, ?_⟩⟩
    · intro _ hodd
      have hne : ¬ (i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 4) := by omega
      simp [c0, hne]
    · intro hi _ _
      have hne : ¬ (i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 4) := by omega
      simp [c0, hne]
    · intro hi
      have hne : ¬ (i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 4) := by omega
      simp [c0, hne]
  have hc0_0 : c0.coeff ⟨0, by omega⟩ ≠ 0 := by simp [c0]
  have hc0_2 : c0.coeff ⟨2, by omega⟩ ≠ 0 := by simp [c0]
  have hc0_4 : c0.coeff ⟨4, by omega⟩ ≠ 0 := by simp [c0]
  exact ⟨c0, hc0_mem, hc0_0, hc0_2, hc0_4, isUnit_of_coeff_zero_ne_zero (by omega) hc0_0,
    hexp_main c0 hc0_2⟩

/-- Nested multiscale switching set `R_4 → R_2`:
supported on `4 ∣ i` for `i < N₁`, on `2 ∣ i` for `N₁ ≤ i < N₂`, and vanishing for `i ≥ N₂`. -/
def nestedSwitchSet (F : Type*) [Zero F] [Fintype F] [DecidableEq F] (m N₁ N₂ : ℕ) :
    Finset (TruncPoly F m) :=
  Finset.univ.filter fun x =>
    ∀ i : Fin m,
      (i.1 < N₁ → i.1 % 4 ≠ 0 → x.coeff i = 0) ∧
      (N₁ ≤ i.1 → i.1 < N₂ → i.1 % 2 ≠ 0 → x.coeff i = 0) ∧
      (N₂ ≤ i.1 → x.coeff i = 0)

/-- **Theorem 1.8(a) (Nested `R_4 → R_2` Containment Inside Global Subring `R_2`)**:
The nested switching set `S_{4→2}` is contained inside the global subring `R_2 = truncMod F m 2 1`,
and consequently `S_{4→2} + c · S_{4→2} ⊆ truncMod F m 2 1` for EVERY `c ∈ S_{4→2}`. -/
theorem nested_r4_r2_trapped_in_r2
    (F : Type*) [CommRing F] [Fintype F] [DecidableEq F]
    (m N₁ N₂ : ℕ) :
    nestedSwitchSet F m N₁ N₂ ⊆ truncModFinset F m 2 1 ∧
    (∀ c ∈ nestedSwitchSet F m N₁ N₂,
      nestedSwitchSet F m N₁ N₂ + (nestedSwitchSet F m N₁ N₂).image (fun b => c * b) ⊆
        truncModFinset F m 2 1) := by
  have hsub : nestedSwitchSet F m N₁ N₂ ⊆ truncModFinset F m 2 1 := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    rw [mem_truncModFinset_iff]
    intro i hi
    have hodd : i.1 % 2 ≠ 0 := by omega
    by_cases h1 : i.1 < N₁
    · exact (hx' i).1 h1 (by omega)
    · by_cases h2 : i.1 < N₂
      · exact (hx' i).2.1 (not_lt.mp h1) h2 hodd
      · exact (hx' i).2.2 (not_lt.mp h2)
  refine ⟨hsub, fun c hc => ?_⟩
  have hc_r2 : c ∈ truncMod F m 2 1 := (mem_truncModFinset_iff.mp (hsub hc))
  have hinv := (truncModule_abc_invariant F (m := m) (d := 2) (a := 1) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) c hc_r2).2.1
  calc
    nestedSwitchSet F m N₁ N₂ + (nestedSwitchSet F m N₁ N₂).image (fun b => c * b)
        ⊆ truncModFinset F m 2 1 + (truncModFinset F m 2 1).image (fun b => c * b) :=
          Finset.add_subset_add hsub (Finset.image_subset_image hsub)
    _ = truncModFinset F m 2 1 := hinv

end MultiscaleSwitching

end CharpRadialABC.SupercriticalAndObstructions
