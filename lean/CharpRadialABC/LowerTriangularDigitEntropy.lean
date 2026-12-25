module

public import CharpEntropyInverse.AsymmetricPFRInverse
public import CharpEntropyInverse.GradedFiltrationAndKL
public import CharpSumProduct.TruncPolyRing
public import CharpProjections.LocalSimilitudePruning

/-!
# Lower-Triangular Digit-Entropy Inequality, Madiman Greedy Summation, and `J_full` Bounds

This module formalizes Theorem 1.7(a) of the paper:

1. **Section 1 — Ruzsa–Madiman Greedy Subgroup Summation**:
   - `madiman_greedy_subgroup_sum`: wires `CharpEntropyInverse.theorem1_1_asymmetric_entropic_pfr_all_primes`
     and `CharpEntropyInverse.subgroupKLDeficit_sup_le` into a greedy subgroup-summation loop of
     at most `⌊1 / τ⌋` steps.

2. **Section 2 — Exact Constant-1 Lower-Triangular Digit-Entropy Inequality (General `q = p^f`)**:
   - `leadSlice`, `fullSliceSet`, `card_fullSliceSet_le`, `digitEntropy`,
   - `lower_triangular_digit_entropy_single_unit`,
   - `lower_triangular_digit_entropy_basis_rotation`.

3. **Section 3 — Universal Prefix Branching & Branching-Loss Bounds (`J_full(C')`)**:
   - `jFullSet`, `branchingSubspace`,
   - `prime_frostman_prefix_jfull_bound`,
   - `branching_subspace_jfull_loss_bound`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Pointwise ProbabilityTheory

namespace CharpRadialABC.LowerTriangularDigitEntropy

/-! ## Section 1: Ruzsa–Madiman Greedy Subgroup Summation -/

section MadimanGreedy

universe uΩ uG

variable {Ω : Type uΩ} {G : Type uG} [MeasurableSpace Ω] [AddCommGroup G] [Finite G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Discrete measurable space on any quotient `G ⧸ K` of a discrete group `G`. -/
local instance instDiscreteMeasurableSpaceQuotient (K : AddSubgroup G) :
    DiscreteMeasurableSpace (G ⧸ K) :=
  ⟨fun _ => measurableSet_quotient.mpr .of_discrete⟩

omit [Finite G] [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- Product-formula cardinality identity for two subgroups:
`|H ⊔ K| * |H ⊓ K| = |H| * |K|`. -/
lemma nat_card_sup_mul_inf (H K : AddSubgroup G) :
    Nat.card (H ⊔ K : AddSubgroup G) * Nat.card (H ⊓ K : AddSubgroup G) =
      Nat.card H * Nat.card K := by
  let ψ : H × K →+ G :=
    { toFun := fun p => p.1.1 + p.2.1
      map_zero' := by simp
      map_add' := fun p q => by
        change (p.1.1 + q.1.1) + (p.2.1 + q.2.1) = (p.1.1 + p.2.1) + (q.1.1 + q.2.1)
        abel }
  have hrange : ψ.range = H ⊔ K := by
    ext x
    simp only [AddMonoidHom.mem_range, AddSubgroup.mem_sup, ψ]
    constructor
    · rintro ⟨⟨⟨h, hh⟩, ⟨k, hk⟩⟩, rfl⟩
      exact ⟨h, hh, k, hk, rfl⟩
    · rintro ⟨h, hh, k, hk, rfl⟩
      exact ⟨⟨⟨h, hh⟩, ⟨k, hk⟩⟩, rfl⟩
  let eKer : (H ⊓ K : AddSubgroup G) ≃ ψ.ker :=
    { toFun := fun x => ⟨(⟨x.1, x.2.1⟩, ⟨-x.1, K.neg_mem x.2.2⟩), by
        change x.1 + (-x.1) = 0
        exact add_neg_cancel x.1⟩
      invFun := fun y => ⟨y.1.1.1, y.1.1.2, by
        have hsum : y.1.1.1 + y.1.2.1 = 0 := y.2
        have heq : y.1.1.1 = -y.1.2.1 := eq_neg_of_add_eq_zero_left hsum
        rw [heq]
        exact K.neg_mem y.1.2.2⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun y => by
        ext
        · rfl
        · have hsum : y.1.1.1 + y.1.2.1 = 0 := y.2
          exact (eq_neg_of_add_eq_zero_right hsum).symm }
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ψ.ker
  have hquot : Nat.card ((H × K) ⧸ ψ.ker) = Nat.card (H ⊔ K : AddSubgroup G) :=
    Nat.card_congr
      ((QuotientAddGroup.quotientKerEquivRange ψ).trans (AddEquiv.addSubgroupCongr hrange)).toEquiv
  have hker : Nat.card ψ.ker = Nat.card (H ⊓ K : AddSubgroup G) :=
    (Nat.card_congr eKer).symm
  rw [hquot, hker, Nat.card_prod] at hlag
  exact hlag.symm

/-- Quotient entropy comparison between two subgroups `H, K ≤ G`:
`H[π_H(Z)] ≤ H[π_K(Z)] + (log |H ⊔ K| - log |H|)`. -/
lemma entropy_quotient_le_add_log_sup_sub {μ : Measure Ω} [IsProbabilityMeasure μ]
    (H K : AddSubgroup G) {Z : Ω → G} (hZ : Measurable Z) :
    H[(QuotientAddGroup.mk' H) ∘ Z ; μ] ≤
      H[(QuotientAddGroup.mk' K) ∘ Z ; μ] +
        (Real.log (Nat.card (H ⊔ K : AddSubgroup G) : ℝ) - Real.log (Nat.card H : ℝ)) := by
  let qHK : G →+ G ⧸ (H ⊓ K : AddSubgroup G) := QuotientAddGroup.mk' (H ⊓ K)
  let qH : G →+ G ⧸ H := QuotientAddGroup.mk' H
  let qK : G →+ G ⧸ K := QuotientAddGroup.mk' K
  let pH : (G ⧸ (H ⊓ K : AddSubgroup G)) →+ (G ⧸ H) :=
    QuotientAddGroup.map (H ⊓ K) H (AddMonoidHom.id G) (by simp)
  let pK : (G ⧸ (H ⊓ K : AddSubgroup G)) →+ (G ⧸ K) :=
    QuotientAddGroup.map (H ⊓ K) K (AddMonoidHom.id G) (by simp)
  have hpH_comp : pH ∘ (qHK ∘ Z) = qH ∘ Z := by funext ω; rfl
  have hpK_comp : pK ∘ (qHK ∘ Z) = qK ∘ Z := by funext ω; rfl
  have hqHK_meas : Measurable (qHK ∘ Z) := Measurable.of_discrete.comp hZ
  have hqK_meas : Measurable (qK ∘ Z) := Measurable.of_discrete.comp hZ
  -- Step 1: H[π_H(Z)] ≤ H[π_{H ⊓ K}(Z)]
  have h1 : H[qH ∘ Z ; μ] ≤ H[qHK ∘ Z ; μ] := by
    rw [← hpH_comp]
    exact entropy_comp_le μ hqHK_meas pH
  -- Step 2: H[π_{H ⊓ K}(Z)] = H[π_K(Z)] + H[π_{H ⊓ K}(Z) | π_K(Z)]
  have h2 : H[qHK ∘ Z ; μ] = H[qK ∘ Z ; μ] + H[qHK ∘ Z | qK ∘ Z ; μ] := by
    have hcs := condEntropy_comp_self (μ := μ) hqHK_meas (Measurable.of_discrete (f := pK))
    rw [hpK_comp] at hcs
    linarith [hcs]
  -- Step 3: Fiber bound on pK gives H[π_{H ⊓ K}(Z) | π_K(Z)] ≤ log |ker pK|
  have hker_card : Nat.card pK.ker * Nat.card (H ⊓ K : AddSubgroup G) = Nat.card K := by
    let φ : K →+ G ⧸ (H ⊓ K : AddSubgroup G) := qHK.comp K.subtype
    have hφ_ker : φ.ker = (H ⊓ K : AddSubgroup G).addSubgroupOf K := by
      ext ⟨x, hx⟩
      change QuotientAddGroup.mk' (H ⊓ K) x = 0 ↔ x ∈ H ⊓ K
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    have hφ_range : φ.range = pK.ker := by
      ext y
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (H ⊓ K) y
      change (∃ k : K, QuotientAddGroup.mk' (H ⊓ K) k.1 = QuotientAddGroup.mk' (H ⊓ K) x) ↔
        QuotientAddGroup.mk' K x = 0
      have hrhs : QuotientAddGroup.mk' K x = 0 ↔ x ∈ K := by
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      rw [hrhs]
      constructor
      · rintro ⟨⟨k, hk⟩, hkx⟩
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hkx
        have h1 : -k + x ∈ K := hkx.2
        have h2 : x = k + (-k + x) := by abel
        rw [h2]
        exact K.add_mem hk h1
      · intro hxK
        exact ⟨⟨x, hxK⟩, rfl⟩
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
    have hq_card : Nat.card (K ⧸ φ.ker) = Nat.card pK.ker :=
      Nat.card_congr
        ((QuotientAddGroup.quotientKerEquivRange φ).trans (AddEquiv.addSubgroupCongr hφ_range)).toEquiv
    have hk_card : Nat.card φ.ker = Nat.card (H ⊓ K : AddSubgroup G) := by
      rw [hφ_ker]
      exact Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (inf_le_right : H ⊓ K ≤ K)).toEquiv
    rw [hq_card, hk_card] at hlag
    exact hlag.symm
  have hker_sup : Nat.card pK.ker * Nat.card H = Nat.card (H ⊔ K : AddSubgroup G) := by
    have hprod := nat_card_sup_mul_inf H K
    have hpos : 0 < Nat.card (H ⊓ K : AddSubgroup G) := Nat.card_pos
    have hmul : (Nat.card pK.ker * Nat.card H) * Nat.card (H ⊓ K : AddSubgroup G) =
        Nat.card (H ⊔ K : AddSubgroup G) * Nat.card (H ⊓ K : AddSubgroup G) := by
      calc
        (Nat.card pK.ker * Nat.card H) * Nat.card (H ⊓ K : AddSubgroup G)
            = Nat.card H * (Nat.card pK.ker * Nat.card (H ⊓ K : AddSubgroup G)) := by ring
        _ = Nat.card H * Nat.card K := by rw [hker_card]
        _ = Nat.card (H ⊔ K : AddSubgroup G) * Nat.card (H ⊓ K : AddSubgroup G) := hprod.symm
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  have hcond_le : H[qHK ∘ Z | qK ∘ Z ; μ] ≤ Real.log (Nat.card pK.ker : ℝ) := by
    refine CharpEntropyInverse.condEntropy_le_log_card_of_fiber_card hqHK_meas hqK_meas ?_
    intro c hc
    have hne : ((qK ∘ Z) ⁻¹' {c}).Nonempty := MeasureTheory.nonempty_of_measure_ne_zero hc
    obtain ⟨ω₀, hω₀⟩ := hne
    let z₀ : G ⧸ (H ⊓ K : AddSubgroup G) := qHK (Z ω₀)
    let A : Set (G ⧸ (H ⊓ K : AddSubgroup G)) := (fun u => z₀ + u) '' (pK.ker : Set _)
    have hA_card : Nat.card A = Nat.card pK.ker := by
      let e : pK.ker ≃ A :=
        { toFun := fun u => ⟨z₀ + u.1, ⟨u.1, u.2, rfl⟩⟩
          invFun := fun a => ⟨a.1 - z₀, by
            rcases a.2 with ⟨u, hu, hEq⟩
            simpa [← hEq] using hu⟩
          left_inv := fun u => by ext; simp
          right_inv := fun a => by ext; simp }
      exact (Nat.card_congr e).symm
    refine ⟨A, hA_card.le, ?_⟩
    have hae_c : ∀ᵐ ω ∂(μ[|(qK ∘ Z) ← c]), qK (Z ω) = c := by
      rw [ae_iff, cond_apply (hqK_meas (.singleton c))]
      have hset : {ω | ¬qK (Z ω) = c} = ((qK ∘ Z) ⁻¹' {c})ᶜ := by ext ω; simp
      rw [hset, Set.inter_compl_self, measure_empty, mul_zero]
    filter_upwards [hae_c] with ω hω
    have hEq_c : pK (qHK (Z ω)) = pK z₀ := by
      change qK (Z ω) = qK (Z ω₀)
      exact hω.trans hω₀.symm
    refine ⟨qHK (Z ω) - z₀, ?_, add_sub_cancel _ _⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, hEq_c, sub_self]
  have hlog_ker :
      Real.log (Nat.card pK.ker : ℝ) =
        Real.log (Nat.card (H ⊔ K : AddSubgroup G) : ℝ) - Real.log (Nat.card H : ℝ) := by
    have h1' : (Nat.card pK.ker : ℝ) * (Nat.card H : ℝ) =
        (Nat.card (H ⊔ K : AddSubgroup G) : ℝ) := by exact_mod_cast hker_sup
    have hlog := congrArg Real.log h1'
    rw [Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at hlog
    linarith [hlog]
  linarith [h1, h2, hcond_le, hlog_ker]

/-- Core greedy subgroup-summation loop: given a finite family of subgroups `{K_i}_{i ∈ s}` with
`subgroupKLDeficit X (K_i) μ ≤ B`, greedily adjoin subgroups increasing `log |H|` by strictly
more than `τ * log |G|` until termination. -/
private lemma greedy_subgroup_loop {ι : Type*} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → G} (hX : Measurable X)
    (s : Finset ι) (K : ι → AddSubgroup G)
    {B τ : ℝ} (hτ : 0 < τ)
    (hK_def : ∀ i ∈ s, CharpEntropyInverse.subgroupKLDeficit X (K i) μ ≤ B) :
    ∃ (H : AddSubgroup G) (jStar : ℕ),
      jStar ≤ Nat.floor (1 / τ) ∧
      CharpEntropyInverse.subgroupKLDeficit X H μ ≤ (jStar : ℝ) * B ∧
      ∀ i ∈ s,
        Real.log (Nat.card (H ⊔ K i : AddSubgroup G) : ℝ) - Real.log (Nat.card H : ℝ) ≤
          τ * Real.log (Nat.card G : ℝ) := by
  have hstep :
      ∀ (n : ℕ) (H : AddSubgroup G) (t : ℕ),
        Nat.card G - Nat.card H ≤ n →
        CharpEntropyInverse.subgroupKLDeficit X H μ ≤ (t : ℝ) * B →
        (t : ℝ) * (τ * Real.log (Nat.card G : ℝ)) ≤ Real.log (Nat.card H : ℝ) →
        (t = 0 ∨ (t : ℝ) ≤ 1 / τ) →
        ∃ (H' : AddSubgroup G) (jStar : ℕ),
          jStar ≤ Nat.floor (1 / τ) ∧
          CharpEntropyInverse.subgroupKLDeficit X H' μ ≤ (jStar : ℝ) * B ∧
          ∀ i ∈ s,
            Real.log (Nat.card (H' ⊔ K i : AddSubgroup G) : ℝ) - Real.log (Nat.card H' : ℝ) ≤
              τ * Real.log (Nat.card G : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro H t hgap hdef _ ht_le
      have hcard_le : Nat.card H ≤ Nat.card G := by
        simpa using (Nat.card_mono (Set.toFinite (Set.univ : Set G)) (Set.subset_univ (H : Set G)))
      have hcard_eq : Nat.card H = Nat.card G := by omega
      have hj : t ≤ Nat.floor (1 / τ) := by
        rcases ht_le with rfl | hle
        · exact Nat.zero_le _
        · exact Nat.le_floor hle
      refine ⟨H, t, hj, hdef, fun i _ => ?_⟩
      have hsup_le : Nat.card (H ⊔ K i : AddSubgroup G) ≤ Nat.card G := by
        simpa using (Nat.card_mono (Set.toFinite (Set.univ : Set G))
          (Set.subset_univ ((H ⊔ K i : AddSubgroup G) : Set G)))
      have hlog_le : Real.log (Nat.card (H ⊔ K i : AddSubgroup G) : ℝ) ≤
          Real.log (Nat.card H : ℝ) := by
        rw [hcard_eq]
        exact Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr hsup_le)
      have hlogG_nonneg : 0 ≤ Real.log (Nat.card G : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne')
      have hτlog : 0 ≤ τ * Real.log (Nat.card G : ℝ) := mul_nonneg hτ.le hlogG_nonneg
      linarith [hlog_le, hτlog]
    | succ n ih =>
      intro H t hgap hdef hlog_lb ht_le
      by_cases hdone : ∀ i ∈ s,
          Real.log (Nat.card (H ⊔ K i : AddSubgroup G) : ℝ) - Real.log (Nat.card H : ℝ) ≤
            τ * Real.log (Nat.card G : ℝ)
      · have hj : t ≤ Nat.floor (1 / τ) := by
          rcases ht_le with rfl | hle
          · exact Nat.zero_le _
          · exact Nat.le_floor hle
        exact ⟨H, t, hj, hdef, hdone⟩
      · push Not at hdone
        obtain ⟨i, hi, hgain⟩ := hdone
        have hlogG_nonneg : 0 ≤ Real.log (Nat.card G : ℝ) :=
          Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne')
        have hτlog_nonneg : 0 ≤ τ * Real.log (Nat.card G : ℝ) := mul_nonneg hτ.le hlogG_nonneg
        have hlog_lt : Real.log (Nat.card H : ℝ) <
            Real.log (Nat.card (H ⊔ K i : AddSubgroup G) : ℝ) := by linarith [hgain, hτlog_nonneg]
        have hcard_lt : Nat.card H < Nat.card (H ⊔ K i : AddSubgroup G) := by
          by_contra hnot
          have hle := Nat.le_of_not_lt hnot
          have hlog_le := Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr hle)
          linarith [hlog_lt, hlog_le]
        have hsup_le_G : Nat.card (H ⊔ K i : AddSubgroup G) ≤ Nat.card G := by
          simpa using (Nat.card_mono (Set.toFinite (Set.univ : Set G))
            (Set.subset_univ ((H ⊔ K i : AddSubgroup G) : Set G)))
        have hG_ge_2 : 2 ≤ Nat.card G := by
          have hH_pos : 1 ≤ Nat.card H := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
          omega
        have hlogG_pos : 0 < Real.log (Nat.card G : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.card G))
        have hgap' : Nat.card G - Nat.card (H ⊔ K i : AddSubgroup G) ≤ n := by omega
        have hdef' : CharpEntropyInverse.subgroupKLDeficit X (H ⊔ K i) μ ≤
            ((t + 1 : ℕ) : ℝ) * B := by
          have hsup_def := CharpEntropyInverse.subgroupKLDeficit_sup_le (μ := μ) H (K i) hX
          have hKi := hK_def i hi
          have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
          rw [hcast, add_mul, one_mul]
          linarith [hsup_def, hdef, hKi]
        have hlog_lb' : ((t + 1 : ℕ) : ℝ) * (τ * Real.log (Nat.card G : ℝ)) ≤
            Real.log (Nat.card (H ⊔ K i : AddSubgroup G) : ℝ) := by
          have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
          rw [hcast, add_mul, one_mul]
          linarith [hlog_lb, hgain]
        have hlog_sup_le_G : Real.log (Nat.card (H ⊔ K i : AddSubgroup G) : ℝ) ≤
            Real.log (Nat.card G : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr hsup_le_G)
        have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ 1 / τ := by
          have hmul : ((t + 1 : ℕ) : ℝ) * τ * Real.log (Nat.card G : ℝ) ≤
              1 * Real.log (Nat.card G : ℝ) := by
            linarith [hlog_lb', hlog_sup_le_G]
          have hmul_τ : ((t + 1 : ℕ) : ℝ) * τ ≤ 1 := le_of_mul_le_mul_right hmul hlogG_pos
          exact (le_div_iff₀ hτ).mpr hmul_τ
        exact ih (H ⊔ K i) (t + 1) hgap' hdef' hlog_lb' (Or.inr ht1_le)
  have hbot_def : CharpEntropyInverse.subgroupKLDeficit X (⊥ : AddSubgroup G) μ ≤ (0 : ℕ) * B := by
    simp only [CharpEntropyInverse.subgroupKLDeficit, Nat.card_unique, Nat.cast_one, Real.log_one,
      Nat.cast_zero, zero_mul, zero_sub]
    have hnonneg : 0 ≤ H[X | (QuotientAddGroup.mk' (⊥ : AddSubgroup G)) ∘ X ; μ] :=
      condEntropy_nonneg _ _ _
    linarith [hnonneg]
  have hbot_log : ((0 : ℕ) : ℝ) * (τ * Real.log (Nat.card G : ℝ)) ≤
      Real.log (Nat.card (⊥ : AddSubgroup G) : ℝ) := by
    simp
  exact hstep (Nat.card G - Nat.card (⊥ : AddSubgroup G)) ⊥ 0 le_rfl hbot_def hbot_log (Or.inl rfl)

/-- **Ruzsa–Madiman Greedy Subgroup Summation (`madiman_greedy_subgroup_sum`)**:
In any finite `p`-torsion abelian group `G` (`2 ≤ p`, `∀ x : G, p • x = 0`), given independent
`X, Y : Ω → G` and a finite family of additive endomorphisms `φ : ι → (G →+ G)` indexed by
`s : Finset ι` such that
`H[X + (φ i) ∘ Y ; μ] - H[X ; μ] ≤ η * 2^(-⌈2 / η⌉) * log |G|` for every `i ∈ s`,
there exist a single subgroup `H ≤ G`, an independent uniform random variable `U` on `H`, and a
step count `jStar ≤ ⌊1 / τ⌋` such that:
1. `H[X ∘ Prod.fst + U ∘ Prod.snd ; μ.prod μU] - H[X ; μ] ≤ jStar * (1 + 2 C_p) * η * log |G|`,
2. `log |H| ≤ H[X ; μ] + jStar * (1 + 2 C_p) * η * log |G|`, and
3. `∀ i ∈ s, H[π_H((φ i) ∘ Y) ; μ] ≤ (2 C_p * η + τ) * log |G|`,
where `C_p = 64 * p^3`. -/
theorem madiman_greedy_subgroup_sum {ι : Type*}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} (hp : 2 ≤ p) (htorsion : ∀ x : G, p • x = 0)
    {X Y : Ω → G} (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    (s : Finset ι) (φ : ι → (G →+ G))
    {η τ : ℝ} (hη0 : 0 < η) (hτ0 : 0 < τ)
    (hadd : ∀ i ∈ s,
      H[X + (φ i) ∘ Y ; μ] - H[X ; μ] ≤
        η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ)) * Real.log (Nat.card G : ℝ)) :
    ∃ (H : AddSubgroup G) (jStar : ℕ) (ΩU : Type uG) (_ : MeasurableSpace ΩU)
      (μU : Measure ΩU) (U : ΩU → G),
      IsProbabilityMeasure μU ∧ Measurable U ∧ IsUniform (H : Set G) U μU ∧
      jStar ≤ Nat.floor (1 / τ) ∧
      H[X ∘ Prod.fst + U ∘ Prod.snd ; μ.prod μU] - H[X ; μ] ≤
        (jStar : ℝ) * (1 + 2 * (64 * (p : ℝ) ^ 3)) * η * Real.log (Nat.card G : ℝ) ∧
      Real.log (Nat.card H : ℝ) ≤
        H[X ; μ] + (jStar : ℝ) * (1 + 2 * (64 * (p : ℝ) ^ 3)) * η * Real.log (Nat.card G : ℝ) ∧
      ∀ i ∈ s,
        H[(QuotientAddGroup.mk' H) ∘ (φ i) ∘ Y ; μ] ≤
          (2 * (64 * (p : ℝ) ^ 3) * η + τ) * Real.log (Nat.card G : ℝ) := by
  classical
  have hper : ∀ i : ι, i ∈ s →
      ∃ K : AddSubgroup G,
        H[(QuotientAddGroup.mk' K) ∘ (φ i) ∘ Y ; μ] ≤
          2 * (64 * (p : ℝ) ^ 3) * η * Real.log (Nat.card G : ℝ) ∧
        CharpEntropyInverse.subgroupKLDeficit X K μ ≤
          (1 + 2 * (64 * (p : ℝ) ^ 3)) * η * Real.log (Nat.card G : ℝ) := by
    intro i hi
    have hφY : Measurable ((φ i) ∘ Y) := Measurable.of_discrete.comp hY
    have hind_i : IndepFun X ((φ i) ∘ Y) μ := hind.comp measurable_id .of_discrete
    obtain ⟨K, _, _, _, _, _, _, _, hquot, hkl_le, hkl_eq, _, _, _⟩ :=
      CharpEntropyInverse.theorem1_1_asymmetric_entropic_pfr_all_primes
        hp htorsion hX hφY hind_i hη0 (hadd i hi)
    refine ⟨K, hquot, ?_⟩
    change Real.log (Nat.card K : ℝ) - H[X | (QuotientAddGroup.mk' K) ∘ X ; μ] ≤ _
    linarith [hkl_le, hkl_eq]
  let K : ι → AddSubgroup G := fun i =>
    if hi : i ∈ s then Classical.choose (hper i hi) else ⊥
  have hK_quot : ∀ i ∈ s,
      H[(QuotientAddGroup.mk' (K i)) ∘ (φ i) ∘ Y ; μ] ≤
        2 * (64 * (p : ℝ) ^ 3) * η * Real.log (Nat.card G : ℝ) := by
    intro i hi
    have hKi_eq : K i = Classical.choose (hper i hi) := dite_eq_left hi
    rw [hKi_eq]
    exact (Classical.choose_spec (hper i hi)).1
  have hK_def : ∀ i ∈ s,
      CharpEntropyInverse.subgroupKLDeficit X (K i) μ ≤
        (1 + 2 * (64 * (p : ℝ) ^ 3)) * η * Real.log (Nat.card G : ℝ) := by
    intro i hi
    have hKi_eq : K i = Classical.choose (hper i hi) := dite_eq_left hi
    rw [hKi_eq]
    exact (Classical.choose_spec (hper i hi)).2
  obtain ⟨H, jStar, hjStar, hH_def, hH_stop⟩ :=
    greedy_subgroup_loop hX s K hτ0 hK_def
  -- Construct an independent uniform random variable U on H
  have hH_fin : (H : Set G).Finite := Set.toFinite _
  have hH_ne : hH_fin.toFinset.Nonempty := ⟨0, hH_fin.mem_toFinset.mpr H.zero_mem⟩
  obtain ⟨ΩU, mΩU, U, μU, hμU, hU_meas, hU_unif_fin, _, _⟩ :=
    exists_isUniform hH_fin.toFinset hH_ne
  have hU_unif : IsUniform (H : Set G) U μU := by simpa using hU_unif_fin
  have hX_fst_meas : Measurable (X ∘ (Prod.fst : Ω × ΩU → Ω)) := hX.comp measurable_fst
  have hU_snd_meas : Measurable (U ∘ (Prod.snd : Ω × ΩU → ΩU)) := hU_meas.comp measurable_snd
  have hInd_XU : IndepFun (X ∘ Prod.fst) (U ∘ Prod.snd) (μ.prod μU) :=
    CharpEntropyInverse.indepFun_comp_fst_snd
  have hId_X : IdentDistrib (X ∘ (Prod.fst : Ω × ΩU → Ω)) X (μ.prod μU) μ :=
    CharpEntropyInverse.identDistrib_comp_fst hX
  have hId_U : IdentDistrib (U ∘ (Prod.snd : Ω × ΩU → ΩU)) U (μ.prod μU) μU :=
    CharpEntropyInverse.identDistrib_comp_snd hU_meas
  have hUnif_snd : IsUniform (H : Set G) (U ∘ (Prod.snd : Ω × ΩU → ΩU)) (μ.prod μU) :=
    hU_unif.of_identDistrib hId_U.symm .of_discrete
  have hdiff_eq :
      H[X ∘ Prod.fst + U ∘ Prod.snd ; μ.prod μU] - H[X ; μ] =
        CharpEntropyInverse.subgroupKLDeficit X H μ := by
    have h1 := CharpEntropyInverse.entropy_add_uniform_subgroup_sub_eq
      H hX_fst_meas hU_snd_meas hInd_XU hUnif_snd
    rw [hId_X.entropy_congr,
      CharpEntropyInverse.subgroupKLDeficit_eq_of_identDistrib hX_fst_meas hX hId_X H] at h1
    exact h1
  have hbound1 :
      H[X ∘ Prod.fst + U ∘ Prod.snd ; μ.prod μU] - H[X ; μ] ≤
        (jStar : ℝ) * (1 + 2 * (64 * (p : ℝ) ^ 3)) * η * Real.log (Nat.card G : ℝ) := by
    rw [hdiff_eq]
    have hmul_assoc : (jStar : ℝ) * ((1 + 2 * (64 * (p : ℝ) ^ 3)) * η * Real.log (Nat.card G : ℝ)) =
        (jStar : ℝ) * (1 + 2 * (64 * (p : ℝ) ^ 3)) * η * Real.log (Nat.card G : ℝ) := by ring
    linarith [hH_def, hmul_assoc]
  have hbound2 :
      Real.log (Nat.card H : ℝ) ≤
        H[X ; μ] + (jStar : ℝ) * (1 + 2 * (64 * (p : ℝ) ^ 3)) * η * Real.log (Nat.card G : ℝ) := by
    have hcs := condEntropy_comp_self (μ := μ) hX (Measurable.of_discrete (f := QuotientAddGroup.mk' H))
    have hnonneg : 0 ≤ H[(QuotientAddGroup.mk' H) ∘ X ; μ] := entropy_nonneg _ _
    have hdef_expand :
        CharpEntropyInverse.subgroupKLDeficit X H μ =
          Real.log (Nat.card H : ℝ) - H[X | (QuotientAddGroup.mk' H) ∘ X ; μ] := rfl
    linarith [hbound1, hdiff_eq, hdef_expand, hcs, hnonneg]
  have hbound3 : ∀ i ∈ s,
      H[(QuotientAddGroup.mk' H) ∘ (φ i) ∘ Y ; μ] ≤
        (2 * (64 * (p : ℝ) ^ 3) * η + τ) * Real.log (Nat.card G : ℝ) := by
    intro i hi
    have hcmp := entropy_quotient_le_add_log_sup_sub (μ := μ) H (K i)
      (Measurable.of_discrete.comp hY : Measurable ((φ i) ∘ Y))
    have hKi := hK_quot i hi
    have hstop := hH_stop i hi
    linarith [hcmp, hKi, hstop]
  exact ⟨H, jStar, ΩU, mΩU, μU, U, hμU, hU_meas, hU_unif, hjStar, hbound1, hbound2, hbound3⟩

end MadimanGreedy

/-! ## Section 2: Exact Constant-1 Lower-Triangular Digit-Entropy Inequality -/

section LowerTriangularDigitEntropy

open CharpSumProduct CharpProjections

/-- Discrete measurable space on `TruncPoly F r` for every `r : ℕ`. -/
instance instMeasurableSpaceTruncPoly {F : Type*} {r : ℕ} :
    MeasurableSpace (TruncPoly F r) := ⊤

/-- `TruncPoly F r` carries the discrete measurable space. -/
instance instDiscreteMeasurableSpaceTruncPoly {F : Type*} {r : ℕ} :
    DiscreteMeasurableSpace (TruncPoly F r) := ⟨fun _ => trivial⟩

/-- Discrete measurable space on any quotient `A ⧸ K` of a discrete abelian group `A`. -/
local instance instDiscreteMeasurableSpaceQuotientGen {A : Type*} [AddCommGroup A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (K : AddSubgroup A) :
    DiscreteMeasurableSpace (A ⧸ K) :=
  ⟨fun _ => measurableSet_quotient.mpr .of_discrete⟩

/-- The `r`-th `t`-adic filtration subgroup `t^r R_m ≤ TruncPoly F m`. -/
def tFilt {F : Type*} [CommRing F] {m : ℕ} (r : Fin (m + 1)) :
    AddSubgroup (TruncPoly F m) where
  carrier := {x : TruncPoly F m | ∀ k : Fin m, k.1 < r.1 → x.coeff k = 0}
  add_mem' {a b} ha hb k hk := by simp [ha k hk, hb k hk]
  zero_mem' _ _ := rfl
  neg_mem' {a} ha k hk := by simp [ha k hk]

lemma tFilt_zero {F : Type*} [CommRing F] {m : ℕ} :
    tFilt (F := F) (m := m) 0 = ⊤ := by
  ext x
  simp [tFilt]

lemma tFilt_last {F : Type*} [CommRing F] {m : ℕ} :
    tFilt (F := F) (m := m) (Fin.last m) = ⊥ := by
  ext x
  simp only [tFilt, AddSubgroup.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Fin.val_last, AddSubgroup.mem_bot]
  constructor
  · intro hx
    ext k
    exact hx k k.2
  · rintro rfl _ _
    rfl

lemma tFilt_antitone {F : Type*} [CommRing F] {m : ℕ} :
    Antitone (tFilt (F := F) (m := m)) := by
  intro r₁ r₂ hr x hx k hk
  exact hx k (lt_of_lt_of_le hk hr)

/-- The `r`-th leading-coefficient slice `leadSlice H r : AddSubgroup F` of an additive subgroup
`H ≤ TruncPoly F m`: the set of `r`-th coefficients of elements of `H` vanishing below `r`. -/
def leadSlice {F : Type*} [CommRing F] {m : ℕ}
    (H : AddSubgroup (TruncPoly F m)) (r : Fin m) : AddSubgroup F where
  carrier := {a : F | ∃ h ∈ H, (∀ k : Fin m, k.1 < r.1 → h.coeff k = 0) ∧ h.coeff r = a}
  add_mem' := by
    rintro a b ⟨ha, haH, ha0, rfl⟩ ⟨hb, hbH, hb0, rfl⟩
    refine ⟨ha + hb, H.add_mem haH hbH, fun k hk => ?_, rfl⟩
    simp [ha0 k hk, hb0 k hk]
  zero_mem' := ⟨0, H.zero_mem, fun _ _ => rfl, rfl⟩
  neg_mem' := by
    rintro a ⟨h, hH, h0, rfl⟩
    refine ⟨-h, H.neg_mem hH, fun k hk => ?_, rfl⟩
    simp [h0 k hk]

@[simp] lemma mem_leadSlice {F : Type*} [CommRing F] {m : ℕ}
    {H : AddSubgroup (TruncPoly F m)} {r : Fin m} {a : F} :
    a ∈ leadSlice H r ↔
      ∃ h ∈ H, (∀ k : Fin m, k.1 < r.1 → h.coeff k = 0) ∧ h.coeff r = a := Iff.rfl

/-- Exact slice-cardinality identity matching `CharpEntropyInverse.gradedSlice tFilt H r`
with `leadSlice H r`. -/
lemma nat_card_gradedSlice_eq_leadSlice {F : Type*} [CommRing F] {m : ℕ}
    (H : AddSubgroup (TruncPoly F m)) (r : Fin m) :
    Nat.card (CharpEntropyInverse.gradedSlice tFilt H r) = Nat.card (leadSlice H r) := by
  rw [CharpEntropyInverse.gradedSlice_card_eq_stepQuot_card]
  let φ : CharpEntropyInverse.filtInter tFilt H r.castSucc →+ F :=
    { toFun := fun h => h.1.coeff r
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hker : φ.ker = (CharpEntropyInverse.filtInter tFilt H r.succ).addSubgroupOf
      (CharpEntropyInverse.filtInter tFilt H r.castSucc) := by
    ext ⟨x, hx⟩
    change x.coeff r = 0 ↔ x ∈ H ⊓ tFilt r.succ
    constructor
    · intro hxr
      refine ⟨hx.1, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · exact hx.2 k hlt
      · have hkr : k = r := Fin.ext heq
        rw [hkr]
        exact hxr
    · intro hx'
      exact hx'.2 r (Nat.lt_succ_self r.1)
  have hrange : φ.range = leadSlice H r := by
    ext a
    simp only [AddMonoidHom.mem_range, mem_leadSlice, φ]
    constructor
    · rintro ⟨⟨h, hhH, hh0⟩, rfl⟩
      exact ⟨h, hhH, hh0, rfl⟩
    · rintro ⟨h, hhH, hh0, rfl⟩
      exact ⟨⟨h, hhH, hh0⟩, rfl⟩
  have hq : Nat.card (CharpEntropyInverse.filtStepQuot tFilt H r) =
      Nat.card ((CharpEntropyInverse.filtInter tFilt H r.castSucc) ⧸ φ.ker) := by
    rw [hker]
  rw [hq, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, hrange]

/-- Exact cardinality factorization `|H| = ∏ r, |leadSlice H r|` for any additive subgroup `H`. -/
lemma nat_card_eq_prod_leadSlice {F : Type*} [CommRing F] [Fintype F] {m : ℕ}
    (H : AddSubgroup (TruncPoly F m)) :
    Nat.card H = ∏ r : Fin m, Nat.card (leadSlice H r) := by
  rw [(CharpEntropyInverse.filtration_card_prod tFilt tFilt_zero tFilt_last tFilt_antitone H).2]
  refine Finset.prod_congr rfl fun r _ => ?_
  exact nat_card_gradedSlice_eq_leadSlice H r

/-- Exact logarithmic factorization `log |H| = ∑ r, log |leadSlice H r|`. -/
lemma log_card_eq_sum_leadSlice {F : Type*} [CommRing F] [Fintype F] {m : ℕ}
    (H : AddSubgroup (TruncPoly F m)) :
    Real.log (Nat.card H : ℝ) = ∑ r : Fin m, Real.log (Nat.card (leadSlice H r) : ℝ) := by
  rw [CharpEntropyInverse.filtration_log_card_eq_sum tFilt tFilt_zero tFilt_last tFilt_antitone H]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [nat_card_gradedSlice_eq_leadSlice H r]

/-- The set `I_full(H)` of coordinates `r : Fin m` where `leadSlice H r = F`. -/
noncomputable def fullSliceSet {F : Type*} [CommRing F] {m : ℕ}
    (H : AddSubgroup (TruncPoly F m)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun r : Fin m => (leadSlice H r : Set F) = Set.univ)

@[simp] lemma mem_fullSliceSet {F : Type*} [CommRing F] {m : ℕ}
    {H : AddSubgroup (TruncPoly F m)} {r : Fin m} :
    r ∈ fullSliceSet H ↔ (leadSlice H r : Set F) = Set.univ := by
  classical
  simp [fullSliceSet]

/-- Exact slice-count upper bound: `|I_full(H)| * log |F| ≤ log |H|`. -/
theorem card_fullSliceSet_le {F : Type*} [CommRing F] [Fintype F] {m : ℕ}
    (H : AddSubgroup (TruncPoly F m)) :
    ((fullSliceSet H).card : ℝ) * Real.log (Fintype.card F : ℝ) ≤
      Real.log (Nat.card H : ℝ) := by
  rw [log_card_eq_sum_leadSlice H]
  have hsum_full :
      ((fullSliceSet H).card : ℝ) * Real.log (Fintype.card F : ℝ) =
        ∑ r ∈ fullSliceSet H, Real.log (Nat.card (leadSlice H r) : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun r hr => ?_
    have huniv : (leadSlice H r : Set F) = Set.univ := mem_fullSliceSet.mp hr
    have hcard : Nat.card (leadSlice H r) = Fintype.card F := by
      have e : (leadSlice H r) ≃ F :=
        { toFun := fun x => x.1
          invFun := fun a => ⟨a, by
            have ha : a ∈ (leadSlice H r : Set F) := by rw [huniv]; trivial
            exact ha⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    rw [hcard]
  rw [hsum_full]
  refine Finset.sum_le_univ_sum_of_nonneg fun r => ?_
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne')

/-- The `i`-th digit conditional entropy `H[truncMap (i+1) ∘ Y] - H[truncMap i ∘ Y]`. -/
noncomputable def digitEntropy {Ω F : Type*} [MeasurableSpace Ω] {m : ℕ}
    (Y : Ω → TruncPoly F m) (μ : Measure Ω) (i : Fin m) : ℝ :=
  H[(truncMap (Nat.succ_le_of_lt i.2)) ∘ Y ; μ] -
    H[(truncMap (Nat.le_of_lt i.2)) ∘ Y ; μ]

/-- Exact identification of `digitEntropy Y μ i` with the conditional entropy of the `i`-th
coefficient `Y_i` given the length-`i` prefix `truncMap i ∘ Y`. -/
lemma digitEntropy_eq_condEntropy {Ω F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {m : ℕ} {Y : Ω → TruncPoly F m} (hY : Measurable Y) (i : Fin m) :
    digitEntropy Y μ i =
      H[(fun y : TruncPoly F m => y.coeff i) ∘ Y |
        (truncMap (Nat.le_of_lt i.2)) ∘ Y ; μ] := by
  let e : TruncPoly F (i.1 + 1) ≃ F × TruncPoly F i.1 :=
    { toFun := fun x =>
        (x.coeff ⟨i.1, Nat.lt_succ_self i.1⟩, truncMap (Nat.le_succ i.1) x)
      invFun := fun p =>
        ⟨fun k => if hk : k.1 < i.1 then p.2.coeff ⟨k.1, hk⟩ else p.1⟩
      left_inv := fun x => by
        ext k
        by_cases hk : k.1 < i.1
        · simp [hk]
        · have hklt : k.1 < i.1 + 1 := k.2
          have heq : k = ⟨i.1, Nat.lt_succ_self i.1⟩ := Fin.ext (show k.1 = i.1 by omega)
          simp [heq]
      right_inv := fun p => by
        refine Prod.ext ?_ ?_
        · simp
        · ext k
          simp [k.2] }
  have hcomp :
      e ∘ ((truncMap (Nat.succ_le_of_lt i.2)) ∘ Y) =
        ⟨(fun y : TruncPoly F m => y.coeff i) ∘ Y, (truncMap (Nat.le_of_lt i.2)) ∘ Y⟩ := by
    funext ω
    refine Prod.ext rfl ?_
    ext k
    rfl
  have hH_eq :
      H[(truncMap (Nat.succ_le_of_lt i.2)) ∘ Y ; μ] =
        H[⟨(fun y : TruncPoly F m => y.coeff i) ∘ Y,
          (truncMap (Nat.le_of_lt i.2)) ∘ Y⟩ ; μ] := by
    rw [← hcomp]
    exact (entropy_comp_of_injective μ (Measurable.of_discrete.comp hY) e e.injective).symm
  have hcr := chain_rule'' μ
    (Measurable.of_discrete.comp hY : Measurable ((fun y : TruncPoly F m => y.coeff i) ∘ Y))
    (Measurable.of_discrete.comp hY : Measurable ((truncMap (Nat.le_of_lt i.2)) ∘ Y))
  unfold digitEntropy
  linarith [hH_eq, hcr]

/-- The constant term of any unit `u : (TruncPoly F m)ˣ` is nonzero (when `0 < m`). -/
lemma unit_coeff_zero_ne_zero {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    (u : (TruncPoly F m)ˣ) : u.val.coeff ⟨0, hm⟩ ≠ 0 := by
  have h1 : (u.val * u.inv).coeff ⟨0, hm⟩ = 1 := by
    rw [u.val_inv]
    simp
  have hmul : (u.val * u.inv).coeff ⟨0, hm⟩ = u.val.coeff ⟨0, hm⟩ * u.inv.coeff ⟨0, hm⟩ := by
    rw [TruncPoly.mul_coeff]
    rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
      · simp
      · intro b _ hb
        have hb0 : b.1 ≠ 0 := fun h => hb (Fin.ext h)
        simp [hb0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hsum
      · exfalso
        have ha0 : a.1 ≠ 0 := fun h => ha (Fin.ext h)
        dsimp only at hsum
        omega
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  intro h0
  rw [h0, zero_mul] at hmul
  rw [hmul] at h1
  exact zero_ne_one h1

/-- Data processing inequality conditioned on `B`:
`H[ψ ∘ ⟨A, B⟩ | B ; μ] ≤ H[A | B ; μ]`. -/
lemma condEntropy_comp_pair_le {Ω α β γ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Finite β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    [Finite γ] [MeasurableSpace γ] [DiscreteMeasurableSpace γ]
    {A : Ω → α} {B : Ω → β} (hA : Measurable A) (hB : Measurable B)
    (ψ : α × β → γ) :
    H[ψ ∘ ⟨A, B⟩ | B ; μ] ≤ H[A | B ; μ] := by
  have h1 := chain_rule'' μ (Measurable.of_discrete.comp (hA.prodMk hB) : Measurable (ψ ∘ ⟨A, B⟩)) hB
  have h2 := chain_rule'' μ hA hB
  have hpair : ⟨ψ ∘ ⟨A, B⟩, B⟩ = (fun p : α × β => (ψ p, p.2)) ∘ ⟨A, B⟩ := rfl
  have hcomp : H[⟨ψ ∘ ⟨A, B⟩, B⟩ ; μ] ≤ H[⟨A, B⟩ ; μ] := by
    rw [hpair]
    exact entropy_comp_le μ (hA.prodMk hB) (fun p : α × β => (ψ p, p.2))
  linarith [h1, h2, hcomp]

/-- Conditional subadditivity over a `Fin f`-tuple of random variables:
`H[(fun ω k => W k ω) | U ; μ] ≤ ∑ k : Fin f, H[W k | U ; μ]`. -/
lemma condEntropy_fin_pi_le {Ω α β : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Finite β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {f : ℕ} {W : Fin f → Ω → α} {U : Ω → β}
    (hW : ∀ k, Measurable (W k)) (hU : Measurable U) :
    H[(fun ω (k : Fin f) => W k ω) | U ; μ] ≤ ∑ k : Fin f, H[W k | U ; μ] := by
  induction f with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hconst : (fun ω (k : Fin 0) => W k ω) = fun _ => Fin.elim0 := by
      funext ω k
      exact Fin.elim0 k
    rw [hconst, condEntropy_def]
    simp [entropy_const]
  | succ f ih =>
    let e : (Fin (f + 1) → α) ≃ (Fin f → α) × α :=
      { toFun := fun g => (fun k => g k.castSucc, g (Fin.last f))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun g => by
          funext k
          rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
          · simp
          · simp
        right_inv := fun p => by
          refine Prod.ext ?_ ?_
          · funext k; simp
          · simp }
    have hpi_meas : Measurable (fun ω (k : Fin (f + 1)) => W k ω) :=
      measurable_pi_iff.mpr hW
    have hinit_meas : Measurable (fun ω (k : Fin f) => W k.castSucc ω) :=
      measurable_pi_iff.mpr (fun k => hW k.castSucc)
    have hlast_meas : Measurable (W (Fin.last f)) := hW (Fin.last f)
    have hcomp : e ∘ (fun ω (k : Fin (f + 1)) => W k ω) =
        ⟨fun ω (k : Fin f) => W k.castSucc ω, W (Fin.last f)⟩ := rfl
    have hEq : H[(fun ω (k : Fin (f + 1)) => W k ω) | U ; μ] =
        H[⟨fun ω (k : Fin f) => W k.castSucc ω, W (Fin.last f)⟩ | U ; μ] := by
      rw [← hcomp]
      exact (condEntropy_comp_of_injective μ hpi_meas e e.injective).symm
    have hcr := cond_chain_rule μ hinit_meas hlast_meas hU
    have hdrop : H[(fun ω (k : Fin f) => W k.castSucc ω) | ⟨W (Fin.last f), U⟩ ; μ] ≤
        H[(fun ω (k : Fin f) => W k.castSucc ω) | U ; μ] := by
      have hproj : Prod.snd ∘ ⟨W (Fin.last f), U⟩ = U := rfl
      rw [← hproj]
      exact condEntropy_comp_ge μ (hlast_meas.prodMk hU) hinit_meas Prod.snd
    have hih := ih (W := fun k => W k.castSucc) (fun k => hW k.castSucc)
    rw [Fin.sum_univ_castSucc]
    linarith [hEq, hcr, hdrop, hih]

/-- Exact telescoping of quotient entropy along the descending chain `Q_r = H ⊔ tFilt r`:
`∑ r : Fin m, H[π_{Q_{r+1}}(Z) | π_{Q_r}(Z) ; μ] = H[π_H(Z) ; μ]`. -/
lemma sum_step_quot_condEntropy_eq {Ω F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [CommRing F] [Fintype F]
    {m : ℕ} (H : AddSubgroup (TruncPoly F m))
    {Z : Ω → TruncPoly F m} (hZ : Measurable Z) :
    ∑ r : Fin m,
      H[(QuotientAddGroup.mk' (H ⊔ tFilt r.succ)) ∘ Z |
        (QuotientAddGroup.mk' (H ⊔ tFilt r.castSucc)) ∘ Z ; μ] =
      H[(QuotientAddGroup.mk' H) ∘ Z ; μ] := by
  set Q : Fin (m + 1) → AddSubgroup (TruncPoly F m) := fun r => H ⊔ tFilt r
  have hstep : ∀ r : Fin m,
      H[(QuotientAddGroup.mk' (Q r.succ)) ∘ Z | (QuotientAddGroup.mk' (Q r.castSucc)) ∘ Z ; μ] =
        H[(QuotientAddGroup.mk' (Q r.succ)) ∘ Z ; μ] -
          H[(QuotientAddGroup.mk' (Q r.castSucc)) ∘ Z ; μ] := by
    intro r
    have hle : Q r.succ ≤ Q r.castSucc :=
      sup_le_sup_left (tFilt_antitone (Fin.castSucc_le_succ r)) H
    let proj : (TruncPoly F m ⧸ Q r.succ) →+ (TruncPoly F m ⧸ Q r.castSucc) :=
      QuotientAddGroup.map (Q r.succ) (Q r.castSucc) (AddMonoidHom.id _) (by simpa using hle)
    have hproj_comp : proj ∘ ((QuotientAddGroup.mk' (Q r.succ)) ∘ Z) =
        (QuotientAddGroup.mk' (Q r.castSucc)) ∘ Z := by funext ω; rfl
    have hcs := condEntropy_comp_self (μ := μ)
      (Measurable.of_discrete.comp hZ : Measurable ((QuotientAddGroup.mk' (Q r.succ)) ∘ Z))
      (Measurable.of_discrete (f := proj))
    rw [hproj_comp] at hcs
    linarith [hcs]
  refine (Finset.sum_congr rfl fun r _ => hstep r).trans ?_
  let g : Fin (m + 1) → ℝ := fun r => H[(QuotientAddGroup.mk' (Q r)) ∘ Z ; μ]
  have htelesc : ∀ k : ℕ, (hk : k ≤ m) →
      ∑ r : Fin k,
        (g ⟨r.1 + 1, lt_of_lt_of_le (Nat.succ_lt_succ r.2) (Nat.succ_le_succ hk)⟩ -
          g ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_succ_of_le hk)⟩) =
        g ⟨k, Nat.lt_succ_of_le hk⟩ - g ⟨0, Nat.zero_lt_succ m⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      ring
  have hN := htelesc m le_rfl
  change ∑ r : Fin m, (g r.succ - g r.castSucc) = g (Fin.last m) - g 0 at hN
  have hQ0 : Q 0 = ⊤ := by dsimp only [Q]; rw [tFilt_zero, sup_top_eq]
  have hQm : Q (Fin.last m) = H := by dsimp only [Q]; rw [tFilt_last, sup_bot_eq]
  have hg0 : g 0 = 0 := by
    have hconst : (QuotientAddGroup.mk' (Q 0)) ∘ Z = fun _ => (0 : TruncPoly F m ⧸ Q 0) := by
      funext ω
      simp only [Function.comp_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
        hQ0, AddSubgroup.mem_top]
    change H[(QuotientAddGroup.mk' (Q 0)) ∘ Z ; μ] = 0
    rw [hconst]
    exact entropy_const (0 : TruncPoly F m ⧸ Q 0)
  have hgm : g (Fin.last m) = H[(QuotientAddGroup.mk' H) ∘ Z ; μ] := by
    change H[(QuotientAddGroup.mk' (Q (Fin.last m))) ∘ Z ; μ] = _
    let e : (TruncPoly F m ⧸ Q (Fin.last m)) ≃+ (TruncPoly F m ⧸ H) :=
      QuotientAddGroup.quotientAddEquivOfEq hQm
    have hcomp : e ∘ ((QuotientAddGroup.mk' (Q (Fin.last m))) ∘ Z) =
        (QuotientAddGroup.mk' H) ∘ Z := by
      funext ω
      rfl
    rw [← hcomp]
    exact (entropy_comp_of_injective μ (Measurable.of_discrete.comp hZ) e e.injective).symm
  change ∑ r : Fin m, (g r.succ - g r.castSucc) = H[(QuotientAddGroup.mk' H) ∘ Z ; μ]
  rw [hN, hgm, hg0, sub_zero]

/-- Algebraic prefix-vanishing and leading-coefficient transfer for multiplication by `t^j * u`. -/
private lemma tPow_unit_mul_diff_coeff {F : Type*} [CommRing F] {m j : ℕ} (hj : j < m)
    (u : (TruncPoly F m)ˣ) (i : Fin (m - j)) {y₁ y₂ : TruncPoly F m}
    (hpref : truncMap (by omega : i.1 ≤ m) y₁ = truncMap (by omega : i.1 ≤ m) y₂) :
    (∀ k : Fin m, k.1 < j + i.1 → ((tPow j * u.val) * (y₂ - y₁)).coeff k = 0) ∧
      ((tPow j * u.val) * (y₂ - y₁)).coeff ⟨j + i.1, by omega⟩ =
        u.val.coeff ⟨0, by omega⟩ * (y₂.coeff ⟨i.1, by omega⟩ - y₁.coeff ⟨i.1, by omega⟩) := by
  have hb_zero : ∀ k : Fin m, k.1 < j → (tPow j * u.val).coeff k = 0 := by
    intro k hk
    rw [tPow_mul_coeff]
    have hnot : ¬ j ≤ k.1 := by omega
    simp [hnot]
  have hb_lead : (tPow j * u.val).coeff ⟨j, hj⟩ = u.val.coeff ⟨0, by omega⟩ := by
    rw [tPow_mul_coeff]
    simp
  have hd0 : ∀ l : Fin m, l.1 < i.1 → (y₂ - y₁).coeff l = 0 := by
    intro l hl
    have hc := congrArg (fun p : TruncPoly F i.1 => p.coeff ⟨l.1, hl⟩) hpref
    simp only [truncMap_coeff] at hc
    have hfin : (⟨l.1, lt_of_lt_of_le hl (by omega : i.1 ≤ m)⟩ : Fin m) = l := Fin.ext rfl
    rw [hfin] at hc
    simp [TruncPoly.sub_coeff, hc]
  refine ⟨fun k hk => coeff_mul_eq_zero_of_lower_zero hb_zero hd0 k hk, ?_⟩
  have hlt : (⟨j, hj⟩ : Fin m).1 + (⟨i.1, by omega⟩ : Fin m).1 < m := by dsimp; omega
  have hlead := coeff_mul_lead_of_lower_zero (s := ⟨j, hj⟩) (k := ⟨i.1, by omega⟩) hb_zero hd0 hlt
  rw [hb_lead] at hlead
  exact hlead

/-- **Core Lower-Triangular Step Lemma**:
For any `j < m`, any unit `u : (TruncPoly F m)ˣ`, any `H : AddSubgroup (TruncPoly F m)`,
and any `i : Fin (m - j)`, setting `r := ⟨j + i.1, _⟩` and `Z := (t^j u) * Y`:
`H[π_{leadSlice H r}(u_0 * Y_i) | truncMap i ∘ Y] ≤ H[π_{H ⊔ tFilt (r+1)}(Z) | π_{H ⊔ tFilt r}(Z)]`. -/
lemma condEntropy_leadSlice_quot_le_step {Ω F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Field F] [Fintype F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {m j : ℕ} (hj : j < m) (u : (TruncPoly F m)ˣ)
    (H : AddSubgroup (TruncPoly F m))
    {Y : Ω → TruncPoly F m} (hY : Measurable Y)
    (i : Fin (m - j)) :
    H[(fun y : TruncPoly F m =>
        QuotientAddGroup.mk' (leadSlice H ⟨j + i.1, by omega⟩)
          (u.val.coeff ⟨0, by omega⟩ * y.coeff ⟨i.1, by omega⟩)) ∘ Y |
        (truncMap (by omega : i.1 ≤ m)) ∘ Y ; μ] ≤
      H[(QuotientAddGroup.mk' (H ⊔ tFilt (⟨j + i.1, by omega⟩ : Fin m).succ)) ∘
          (fun y => tPow j * u.val * y) ∘ Y |
        (QuotientAddGroup.mk' (H ⊔ tFilt (⟨j + i.1, by omega⟩ : Fin m).castSucc)) ∘
          (fun y => tPow j * u.val * y) ∘ Y ; μ] := by
  classical
  set r : Fin m := ⟨j + i.1, by omega⟩
  set i' : Fin m := ⟨i.1, by omega⟩
  set hm : 0 < m := by omega
  set f : TruncPoly F m → TruncPoly F m := fun y => tPow j * u.val * y
  set Qr : AddSubgroup (TruncPoly F m) := H ⊔ tFilt r.castSucc
  set Qr1 : AddSubgroup (TruncPoly F m) := H ⊔ tFilt r.succ
  have hf_sub : ∀ a b : TruncPoly F m, -(f a) + f b = f (b - a) := fun a b => by
    dsimp only [f]; ring
  -- Step 1: π_{Qr}(f y) is a deterministic function g of truncMap i y
  let g : TruncPoly F i.1 → TruncPoly F m ⧸ Qr := fun p =>
    if h : ∃ y : TruncPoly F m, truncMap (by omega : i.1 ≤ m) y = p then
      QuotientAddGroup.mk' Qr (f (Classical.choose h))
    else 0
  have hg_comp : g ∘ ((truncMap (by omega : i.1 ≤ m)) ∘ Y) =
      (QuotientAddGroup.mk' Qr) ∘ f ∘ Y := by
    funext ω
    simp only [Function.comp_apply, g]
    have hex : ∃ y : TruncPoly F m,
        truncMap (by omega : i.1 ≤ m) y = truncMap (by omega : i.1 ≤ m) (Y ω) := ⟨Y ω, rfl⟩
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq, hf_sub]
    exact AddSubgroup.mem_sup_right (tPow_unit_mul_diff_coeff hj u i hspec).1
  -- Step 2: π_{leadSlice H r}(u_0 * y.coeff i') is a deterministic function ψ of (π_{Qr1}(f y), truncMap i y)
  let ψ : (TruncPoly F m ⧸ Qr1) × TruncPoly F i.1 → F ⧸ leadSlice H r := fun q =>
    if h : ∃ y : TruncPoly F m,
        QuotientAddGroup.mk' Qr1 (f y) = q.1 ∧ truncMap (by omega : i.1 ≤ m) y = q.2 then
      QuotientAddGroup.mk' (leadSlice H r) (u.val.coeff ⟨0, hm⟩ * (Classical.choose h).coeff i')
    else 0
  have hψ_comp :
      ψ ∘ ⟨(QuotientAddGroup.mk' Qr1) ∘ f ∘ Y, (truncMap (by omega : i.1 ≤ m)) ∘ Y⟩ =
        (fun y : TruncPoly F m =>
          QuotientAddGroup.mk' (leadSlice H r) (u.val.coeff ⟨0, hm⟩ * y.coeff i')) ∘ Y := by
    funext ω
    simp only [Function.comp_apply, ψ]
    have hex : ∃ y : TruncPoly F m,
        QuotientAddGroup.mk' Qr1 (f y) = QuotientAddGroup.mk' Qr1 (f (Y ω)) ∧
        truncMap (by omega : i.1 ≤ m) y = truncMap (by omega : i.1 ≤ m) (Y ω) := ⟨Y ω, rfl, rfl⟩
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    set y₁ := Classical.choose hex
    have hq : QuotientAddGroup.mk' Qr1 (f y₁) = QuotientAddGroup.mk' Qr1 (f (Y ω)) := hspec.1
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq, hf_sub] at hq
    obtain ⟨h, hhH, v, hv, hhv⟩ := AddSubgroup.mem_sup.mp hq
    have hdiff := tPow_unit_mul_diff_coeff hj u i hspec.2
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
    refine ⟨h, hhH, ?_, ?_⟩
    · intro k hk
      have hfk : (f (Y ω - y₁)).coeff k = 0 := hdiff.1 k hk
      have hvk : v.coeff k = 0 := hv k (Nat.lt_succ_of_lt hk)
      have hadd : h.coeff k + v.coeff k = (f (Y ω - y₁)).coeff k :=
        congrArg (fun p : TruncPoly F m => p.coeff k) hhv
      rw [hvk, hfk, add_zero] at hadd
      exact hadd
    · have hvr : v.coeff r = 0 := hv r (Nat.lt_succ_self r.1)
      have hadd : h.coeff r + v.coeff r = (f (Y ω - y₁)).coeff r :=
        congrArg (fun p : TruncPoly F m => p.coeff r) hhv
      rw [hvr, add_zero, hdiff.2] at hadd
      rw [hadd]
      ring
  have hP_meas : Measurable ((truncMap (by omega : i.1 ≤ m)) ∘ Y) :=
    Measurable.of_discrete.comp hY
  have hQ1_meas : Measurable ((QuotientAddGroup.mk' Qr1) ∘ f ∘ Y) :=
    Measurable.of_discrete.comp (Measurable.of_discrete.comp hY)
  have hle1 :
      H[(fun y : TruncPoly F m =>
          QuotientAddGroup.mk' (leadSlice H r) (u.val.coeff ⟨0, hm⟩ * y.coeff i')) ∘ Y |
          (truncMap (by omega : i.1 ≤ m)) ∘ Y ; μ] ≤
        H[(QuotientAddGroup.mk' Qr1) ∘ f ∘ Y | (truncMap (by omega : i.1 ≤ m)) ∘ Y ; μ] := by
    rw [← hψ_comp]
    exact condEntropy_comp_pair_le hQ1_meas hP_meas ψ
  have hle2 :
      H[(QuotientAddGroup.mk' Qr1) ∘ f ∘ Y | (truncMap (by omega : i.1 ≤ m)) ∘ Y ; μ] ≤
        H[(QuotientAddGroup.mk' Qr1) ∘ f ∘ Y | (QuotientAddGroup.mk' Qr) ∘ f ∘ Y ; μ] := by
    rw [← hg_comp]
    exact condEntropy_comp_ge μ hP_meas hQ1_meas g
  exact hle1.trans hle2

/-- **Exact Constant-1 Lower-Triangular Digit-Entropy Inequality (Single Unit)**:
For any `j < m`, any unit `u : (TruncPoly F m)ˣ`, any `H : AddSubgroup (TruncPoly F m)`,
and any measurable `Y : Ω → TruncPoly F m`:
`∑ i : Fin (m - j), max 0 (digitEntropy Y μ i - log |leadSlice H (j + i)|) ≤ H[π_H(t^j u Y)]`. -/
theorem lower_triangular_digit_entropy_single_unit {Ω F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Field F] [Fintype F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {m j : ℕ} (hj : j < m) (u : (TruncPoly F m)ˣ)
    (H : AddSubgroup (TruncPoly F m))
    {Y : Ω → TruncPoly F m} (hY : Measurable Y) :
    ∑ i : Fin (m - j),
      max 0 (digitEntropy Y μ ⟨i.1, by omega⟩ -
        Real.log (Nat.card (leadSlice H ⟨j + i.1, by omega⟩) : ℝ)) ≤
      H[(QuotientAddGroup.mk' H) ∘ (fun y => tPow j * u.val * y) ∘ Y ; μ] := by
  let Z : Ω → TruncPoly F m := (fun y => tPow j * u.val * y) ∘ Y
  have hZ : Measurable Z := Measurable.of_discrete.comp hY
  have hm : 0 < m := by omega
  have hu0 : u.val.coeff ⟨0, hm⟩ ≠ 0 := unit_coeff_zero_ne_zero hm u
  -- Step 1: Bound each summand by the corresponding filtration step conditional entropy
  have hterm : ∀ i : Fin (m - j),
      max 0 (digitEntropy Y μ ⟨i.1, by omega⟩ -
        Real.log (Nat.card (leadSlice H ⟨j + i.1, by omega⟩) : ℝ)) ≤
      H[(QuotientAddGroup.mk' (H ⊔ tFilt (⟨j + i.1, by omega⟩ : Fin m).succ)) ∘ Z |
        (QuotientAddGroup.mk' (H ⊔ tFilt (⟨j + i.1, by omega⟩ : Fin m).castSucc)) ∘ Z ; μ] := by
    intro i
    let r : Fin m := ⟨j + i.1, by omega⟩
    let i' : Fin m := ⟨i.1, by omega⟩
    let L : AddSubgroup F := leadSlice H r
    refine max_le (condEntropy_nonneg _ _ _) ?_
    have hstep := condEntropy_leadSlice_quot_le_step (μ := μ) hj u H hY i
    have hdigit := digitEntropy_eq_condEntropy (μ := μ) hY i'
    -- Multiplication by u_0 ≠ 0 is injective on F
    let mulU : F → F := fun a => u.val.coeff ⟨0, hm⟩ * a
    have hmulU_inj : Function.Injective mulU := mul_right_injective₀ hu0
    have hYi_meas : Measurable ((fun y : TruncPoly F m => y.coeff i') ∘ Y) :=
      Measurable.of_discrete.comp hY
    have hmul_eq :
        H[(fun y : TruncPoly F m => mulU (y.coeff i')) ∘ Y |
            (truncMap (by omega : i.1 ≤ m)) ∘ Y ; μ] =
          H[(fun y : TruncPoly F m => y.coeff i') ∘ Y |
            (truncMap (by omega : i.1 ≤ m)) ∘ Y ; μ] :=
      condEntropy_comp_of_injective μ hYi_meas mulU hmulU_inj
    -- Chain rule on (mulU Y_i, π_L (mulU Y_i)) conditioned on truncMap i Y
    let qL : F →+ F ⧸ L := QuotientAddGroup.mk' L
    have hW_meas : Measurable ((fun y : TruncPoly F m => mulU (y.coeff i')) ∘ Y) :=
      Measurable.of_discrete.comp hY
    have hqW_meas : Measurable ((fun y : TruncPoly F m => qL (mulU (y.coeff i'))) ∘ Y) :=
      Measurable.of_discrete.comp hY
    have hP_meas : Measurable ((truncMap (by omega : i.1 ≤ m)) ∘ Y) :=
      Measurable.of_discrete.comp hY
    have hpair_eq :
        H[⟨(fun y : TruncPoly F m => mulU (y.coeff i')) ∘ Y,
            (fun y : TruncPoly F m => qL (mulU (y.coeff i'))) ∘ Y⟩ |
          (truncMap (by omega : i.1 ≤ m)) ∘ Y ; μ] =
          H[(fun y : TruncPoly F m => mulU (y.coeff i')) ∘ Y |
            (truncMap (by omega : i.1 ≤ m)) ∘ Y ; μ] :=
      condEntropy_comp_of_injective μ hW_meas (fun a => (a, qL a)) (fun _ _ h => (Prod.mk.inj h).1)
    have hcr := cond_chain_rule μ hW_meas hqW_meas hP_meas
    -- Bound H[mulU Y_i | (π_L (mulU Y_i), truncMap i Y)] ≤ log |L|
    have hfiber :
        H[(fun y : TruncPoly F m => mulU (y.coeff i')) ∘ Y |
          ⟨(fun y : TruncPoly F m => qL (mulU (y.coeff i'))) ∘ Y,
            (truncMap (by omega : i.1 ≤ m)) ∘ Y⟩ ; μ] ≤ Real.log (Nat.card L : ℝ) := by
      refine CharpEntropyInverse.condEntropy_le_log_card_of_fiber_card hW_meas
        (hqW_meas.prodMk hP_meas) ?_
      intro yp hyp
      refine ⟨(qL : F → F ⧸ L) ⁻¹' {yp.1},
        (CharpEntropyInverse.nat_card_quotient_preimage L yp.1).le, ?_⟩
      have hae : ∀ᵐ ω ∂(μ[|⟨(fun y : TruncPoly F m => qL (mulU (y.coeff i'))) ∘ Y,
          (truncMap (by omega : i.1 ≤ m)) ∘ Y⟩ ← yp]),
          (qL (mulU ((Y ω).coeff i')), truncMap (by omega : i.1 ≤ m) (Y ω)) = yp := by
        rw [ae_iff, cond_apply ((hqW_meas.prodMk hP_meas) (.singleton yp))]
        have hset :
            {ω | ¬(qL (mulU ((Y ω).coeff i')), truncMap (by omega : i.1 ≤ m) (Y ω)) = yp} =
              ((⟨(fun y : TruncPoly F m => qL (mulU (y.coeff i'))) ∘ Y,
                (truncMap (by omega : i.1 ≤ m)) ∘ Y⟩) ⁻¹' {yp})ᶜ := by ext ω; simp
        rw [hset, Set.inter_compl_self, measure_empty, mul_zero]
      filter_upwards [hae] with ω hω
      exact congrArg Prod.fst hω
    linarith [hstep, hdigit, hmul_eq, hpair_eq, hcr, hfiber]
  -- Step 2: Sum over i : Fin (m - j) and embed into ∑ r : Fin m
  calc
    ∑ i : Fin (m - j),
        max 0 (digitEntropy Y μ ⟨i.1, by omega⟩ -
          Real.log (Nat.card (leadSlice H ⟨j + i.1, by omega⟩) : ℝ))
      ≤ ∑ i : Fin (m - j),
          H[(QuotientAddGroup.mk' (H ⊔ tFilt (⟨j + i.1, by omega⟩ : Fin m).succ)) ∘ Z |
            (QuotientAddGroup.mk' (H ⊔ tFilt (⟨j + i.1, by omega⟩ : Fin m).castSucc)) ∘ Z ; μ] :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ r ∈ Finset.univ.filter (fun r : Fin m => j ≤ r.1),
          H[(QuotientAddGroup.mk' (H ⊔ tFilt r.succ)) ∘ Z |
            (QuotientAddGroup.mk' (H ⊔ tFilt r.castSucc)) ∘ Z ; μ] := by
        refine Finset.sum_bij (fun (i : Fin (m - j)) _ => (⟨j + i.1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro i₁ _ i₂ _ h
          have hv : j + i₁.1 = j + i₂.1 := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro r hr
          have hjr : j ≤ r.1 := (Finset.mem_filter.mp hr).2
          exact ⟨⟨r.1 - j, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro _ _; rfl
    _ ≤ ∑ r : Fin m,
          H[(QuotientAddGroup.mk' (H ⊔ tFilt r.succ)) ∘ Z |
            (QuotientAddGroup.mk' (H ⊔ tFilt r.castSucc)) ∘ Z ; μ] :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => condEntropy_nonneg _ _ _
    _ = H[(QuotientAddGroup.mk' H) ∘ Z ; μ] := sum_step_quot_condEntropy_eq H hZ

/-- If `α : Fin f → F` spans `F` over `ZMod p` and `L : AddSubgroup F` is a proper additive
subgroup (`(L : Set F) ≠ Set.univ`), then the rotated quotient map
`w ↦ (fun k => QuotientAddGroup.mk' L (α k * w))` is injective on `F`. -/
lemma rotated_quotient_injective_of_span_top {p f : ℕ} {F : Type*}
    [Field F] [CharP F p] [Algebra (ZMod p) F]
    {α : Fin f → F} (hspan : Submodule.span (ZMod p) (Set.range α) = ⊤)
    {L : AddSubgroup F} (hL : (L : Set F) ≠ Set.univ) :
    Function.Injective (fun w : F => fun k : Fin f => QuotientAddGroup.mk' L (α k * w)) := by
  have hker : ∀ w : F, (∀ k : Fin f, α k * w ∈ L) → w = 0 := by
    intro w hw
    by_contra hw0
    -- Define the ZMod p-submodule M = {a : F | a * w ∈ L}
    let M : Submodule (ZMod p) F :=
      { carrier := {a : F | a * w ∈ L}
        add_mem' := fun {a b} ha hb => by
          change (a + b) * w ∈ L
          rw [add_mul]
          exact L.add_mem ha hb
        zero_mem' := by
          change (0 : F) * w ∈ L
          rw [zero_mul]
          exact L.zero_mem
        smul_mem' := fun c {a} ha => by
          change (c • a) * w ∈ L
          rw [smul_mul_assoc]
          by_cases hp : p = 0
          · subst hp
            let z : ℤ := c
            have hcast : c • (a * w) = z • (a * w) := by
              rw [Algebra.smul_def, zsmul_eq_mul]
              congr 1
              exact map_intCast (algebraMap (ZMod 0) F) z
            rw [hcast]
            exact L.zsmul_mem ha z
          · have : NeZero p := ⟨hp⟩
            have hcast : c • (a * w) = c.val • (a * w) := by
              rw [Algebra.smul_def, nsmul_eq_mul]
              congr 1
              conv_lhs => rw [← ZMod.natCast_zmod_val c]
              exact map_natCast (algebraMap (ZMod p) F) c.val
            rw [hcast]
            exact L.nsmul_mem ha c.val }
    have hrange_le : Set.range α ⊆ (M : Set F) := by
      rintro _ ⟨k, rfl⟩
      exact hw k
    have hM_top : M = ⊤ :=
      top_le_iff.mp (hspan.symm.le.trans (Submodule.span_le.mpr hrange_le))
    apply hL
    ext x
    simp only [SetLike.mem_coe, Set.mem_univ, iff_true]
    have hmem : x * w⁻¹ ∈ M := by rw [hM_top]; trivial
    have hxw : (x * w⁻¹) * w ∈ L := hmem
    rwa [mul_assoc, inv_mul_cancel₀ hw0, mul_one] at hxw
  intro w₁ w₂ hEq
  have hdiff : ∀ k : Fin f, α k * (w₂ - w₁) ∈ L := by
    intro k
    have hk : QuotientAddGroup.mk' L (α k * w₁) = QuotientAddGroup.mk' L (α k * w₂) :=
      congrFun hEq k
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hk
    have hlin : -(α k * w₁) + α k * w₂ = α k * (w₂ - w₁) := by ring
    rwa [← hlin]
  have hz : w₂ - w₁ = 0 := hker (w₂ - w₁) hdiff
  exact (sub_eq_zero.mp hz).symm

/-- **Exact Constant-1 Lower-Triangular Digit-Entropy Inequality (General `q = p^f`, Basis Rotation)**:
For any `j < m`, any `f`-tuple of units `u : Fin f → (TruncPoly F m)ˣ` whose constant terms span
`F` over `ZMod p`, any `H : AddSubgroup (TruncPoly F m)`, and any measurable `Y : Ω → TruncPoly F m`:
`∑ i ∈ filter (j + i ∉ fullSliceSet H), digitEntropy Y μ i ≤ ∑ k : Fin f, H[π_H(t^j u_k Y)]`. -/
theorem lower_triangular_digit_entropy_basis_rotation {Ω F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p f m j : ℕ}
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (hj : j < m) (u : Fin f → (TruncPoly F m)ˣ)
    (hspan : Submodule.span (ZMod p)
      (Set.range (fun k : Fin f => (u k).val.coeff ⟨0, by omega⟩)) = ⊤)
    (H : AddSubgroup (TruncPoly F m))
    {Y : Ω → TruncPoly F m} (hY : Measurable Y) :
    ∑ i ∈ (Finset.univ : Finset (Fin (m - j))).filter
        (fun i => (⟨j + i.1, by omega⟩ : Fin m) ∉ fullSliceSet H),
        digitEntropy Y μ ⟨i.1, by omega⟩ ≤
      ∑ k : Fin f,
        H[(QuotientAddGroup.mk' H) ∘ (fun y => tPow j * (u k).val * y) ∘ Y ; μ] := by
  let S : Finset (Fin (m - j)) :=
    Finset.univ.filter (fun i => (⟨j + i.1, by omega⟩ : Fin m) ∉ fullSliceSet H)
  let Z : Fin f → Ω → TruncPoly F m := fun k => (fun y => tPow j * (u k).val * y) ∘ Y
  have hZ : ∀ k, Measurable (Z k) := fun _ => Measurable.of_discrete.comp hY
  -- Step 1: For every i ∈ S, digitEntropy Y μ i ≤ ∑ k, H[π_{Q_{r+1}}(Z k) | π_{Q_r}(Z k)]
  have hterm : ∀ i ∈ S,
      digitEntropy Y μ ⟨i.1, by omega⟩ ≤
        ∑ k : Fin f,
          H[(QuotientAddGroup.mk' (H ⊔ tFilt (⟨j + i.1, by omega⟩ : Fin m).succ)) ∘ Z k |
            (QuotientAddGroup.mk' (H ⊔ tFilt (⟨j + i.1, by omega⟩ : Fin m).castSucc)) ∘ Z k ; μ] := by
    intro i hi
    let r : Fin m := ⟨j + i.1, by omega⟩
    let i' : Fin m := ⟨i.1, by omega⟩
    let L : AddSubgroup F := leadSlice H r
    have hL : (L : Set F) ≠ Set.univ := by
      have hnot : r ∉ fullSliceSet H := (Finset.mem_filter.mp hi).2
      rwa [mem_fullSliceSet] at hnot
    let Φ : F → (Fin f → F ⧸ L) :=
      fun w k => QuotientAddGroup.mk' L ((u k).val.coeff ⟨0, by omega⟩ * w)
    have hΦ_inj : Function.Injective Φ :=
      rotated_quotient_injective_of_span_top hspan hL
    have hdigit := digitEntropy_eq_condEntropy (μ := μ) hY i'
    have hYi_meas : Measurable ((fun y : TruncPoly F m => y.coeff i') ∘ Y) :=
      Measurable.of_discrete.comp hY
    have hinj_eq :
        H[(fun y : TruncPoly F m => y.coeff i') ∘ Y | (truncMap (by omega : i.1 ≤ m)) ∘ Y ; μ] =
          H[Φ ∘ ((fun y : TruncPoly F m => y.coeff i') ∘ Y) |
            (truncMap (by omega : i.1 ≤ m)) ∘ Y ; μ] :=
      (condEntropy_comp_of_injective μ hYi_meas Φ hΦ_inj).symm
    have hsubadd :
        H[Φ ∘ ((fun y : TruncPoly F m => y.coeff i') ∘ Y) |
            (truncMap (by omega : i.1 ≤ m)) ∘ Y ; μ] ≤
          ∑ k : Fin f,
            H[(fun y : TruncPoly F m =>
                QuotientAddGroup.mk' L ((u k).val.coeff ⟨0, by omega⟩ * y.coeff i')) ∘ Y |
              (truncMap (by omega : i.1 ≤ m)) ∘ Y ; μ] :=
      condEntropy_fin_pi_le
        (W := fun k => (fun y : TruncPoly F m =>
          QuotientAddGroup.mk' L ((u k).val.coeff ⟨0, by omega⟩ * y.coeff i')) ∘ Y)
        (fun _ => Measurable.of_discrete.comp hY) (Measurable.of_discrete.comp hY)
    have hle_sum :
        ∑ k : Fin f,
          H[(fun y : TruncPoly F m =>
              QuotientAddGroup.mk' L ((u k).val.coeff ⟨0, by omega⟩ * y.coeff i')) ∘ Y |
            (truncMap (by omega : i.1 ≤ m)) ∘ Y ; μ] ≤
          ∑ k : Fin f,
            H[(QuotientAddGroup.mk' (H ⊔ tFilt r.succ)) ∘ Z k |
              (QuotientAddGroup.mk' (H ⊔ tFilt r.castSucc)) ∘ Z k ; μ] :=
      Finset.sum_le_sum fun k _ => condEntropy_leadSlice_quot_le_step hj (u k) H hY i
    linarith [hdigit, hinj_eq, hsubadd, hle_sum]
  -- Step 2: Sum over i ∈ S, swap sums, and telescope each k : Fin f
  calc
    ∑ i ∈ S, digitEntropy Y μ ⟨i.1, by omega⟩
      ≤ ∑ i ∈ S, ∑ k : Fin f,
          H[(QuotientAddGroup.mk' (H ⊔ tFilt (⟨j + i.1, by omega⟩ : Fin m).succ)) ∘ Z k |
            (QuotientAddGroup.mk' (H ⊔ tFilt (⟨j + i.1, by omega⟩ : Fin m).castSucc)) ∘ Z k ; μ] :=
        Finset.sum_le_sum hterm
    _ = ∑ k : Fin f, ∑ i ∈ S,
          H[(QuotientAddGroup.mk' (H ⊔ tFilt (⟨j + i.1, by omega⟩ : Fin m).succ)) ∘ Z k |
            (QuotientAddGroup.mk' (H ⊔ tFilt (⟨j + i.1, by omega⟩ : Fin m).castSucc)) ∘ Z k ; μ] :=
        Finset.sum_comm
    _ ≤ ∑ k : Fin f, H[(QuotientAddGroup.mk' H) ∘ Z k ; μ] := by
        refine Finset.sum_le_sum fun k _ => ?_
        calc
          ∑ i ∈ S,
              H[(QuotientAddGroup.mk' (H ⊔ tFilt (⟨j + i.1, by omega⟩ : Fin m).succ)) ∘ Z k |
                (QuotientAddGroup.mk' (H ⊔ tFilt (⟨j + i.1, by omega⟩ : Fin m).castSucc)) ∘ Z k ; μ]
            ≤ ∑ i : Fin (m - j),
                H[(QuotientAddGroup.mk' (H ⊔ tFilt (⟨j + i.1, by omega⟩ : Fin m).succ)) ∘ Z k |
                  (QuotientAddGroup.mk' (H ⊔ tFilt (⟨j + i.1, by omega⟩ : Fin m).castSucc)) ∘ Z k ; μ] :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => condEntropy_nonneg _ _ _
          _ = ∑ r ∈ Finset.univ.filter (fun r : Fin m => j ≤ r.1),
                H[(QuotientAddGroup.mk' (H ⊔ tFilt r.succ)) ∘ Z k |
                  (QuotientAddGroup.mk' (H ⊔ tFilt r.castSucc)) ∘ Z k ; μ] := by
              refine Finset.sum_bij (fun (i : Fin (m - j)) _ => (⟨j + i.1, by omega⟩ : Fin m))
                ?_ ?_ ?_ ?_
              · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
              · intro i₁ _ i₂ _ h
                have hv : j + i₁.1 = j + i₂.1 := congrArg Fin.val h
                exact Fin.ext (by omega)
              · intro r hr
                have hjr : j ≤ r.1 := (Finset.mem_filter.mp hr).2
                exact ⟨⟨r.1 - j, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
              · intro _ _; rfl
          _ ≤ ∑ r : Fin m,
                H[(QuotientAddGroup.mk' (H ⊔ tFilt r.succ)) ∘ Z k |
                  (QuotientAddGroup.mk' (H ⊔ tFilt r.castSucc)) ∘ Z k ; μ] :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => condEntropy_nonneg _ _ _
          _ = H[(QuotientAddGroup.mk' H) ∘ Z k ; μ] := sum_step_quot_condEntropy_eq H (hZ k)

end LowerTriangularDigitEntropy

/-! ## Section 3: Universal Prefix Branching & Branching-Loss Bounds (`J_full(C')`) -/

section JFullBranching

open CharpSumProduct CharpProjections

/-- The set `J_full(C')` of coordinates `j : Fin m` at which the leading differences
`(c₁ - c₂).coeff j` of pairs `c₁, c₂ ∈ C'` with `polyVal (c₁ - c₂) = j` span `F` over `ZMod p`. -/
noncomputable def jFullSet {p m : ℕ} {F : Type*} [Field F] [Algebra (ZMod p) F]
    (C' : Finset (TruncPoly F m)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun j : Fin m =>
    Submodule.span (ZMod p)
      {a : F | ∃ c₁ ∈ C', ∃ c₂ ∈ C',
        polyVal (c₁ - c₂) = j.1 ∧ (c₁ - c₂).coeff j = a} = ⊤)

@[simp] lemma mem_jFullSet {p m : ℕ} {F : Type*} [Field F] [Algebra (ZMod p) F]
    {C' : Finset (TruncPoly F m)} {j : Fin m} :
    j ∈ jFullSet (p := p) C' ↔
      Submodule.span (ZMod p)
        {a : F | ∃ c₁ ∈ C', ∃ c₂ ∈ C',
          polyVal (c₁ - c₂) = j.1 ∧ (c₁ - c₂).coeff j = a} = ⊤ := by
  classical
  simp [jFullSet]

/-- Exact equality between the `ZMod p`-span of valuation-`j` leading differences and
`CharpSumProduct.leadDiffSpan (K := ZMod p) C' j` (which differs only by possibly including `0`). -/
lemma span_valLeadDiff_eq_leadDiffSpan {p m : ℕ} [Fact (Nat.Prime p)]
    {F : Type*} [Field F] [Algebra (ZMod p) F] [DecidableEq F]
    (C' : Finset (TruncPoly F m)) (j : Fin m) :
    Submodule.span (ZMod p)
      {a : F | ∃ c₁ ∈ C', ∃ c₂ ∈ C',
        polyVal (c₁ - c₂) = j.1 ∧ (c₁ - c₂).coeff j = a} =
      leadDiffSpan (K := ZMod p) C' j := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro a ⟨c₁, hc₁, c₂, hc₂, hval, rfl⟩
    apply Submodule.subset_span
    rw [Finset.mem_coe, leadDiffSet, Finset.mem_image]
    refine ⟨(c₁, c₂), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hc₁, hc₂⟩, fun l hl => ?_⟩
    have h0 : (c₁ - c₂).coeff l = 0 :=
      coeff_eq_zero_of_lt_polyVal (by omega : l.1 < polyVal (c₁ - c₂))
    exact sub_eq_zero.mp h0
  · rw [leadDiffSpan, Submodule.span_le]
    rintro a ha
    rw [Finset.mem_coe, leadDiffSet, Finset.mem_image] at ha
    obtain ⟨⟨c₁, c₂⟩, hmem, rfl⟩ := ha
    rw [Finset.mem_filter, Finset.mem_product] at hmem
    rcases hmem with ⟨⟨hc₁, hc₂⟩, hbelow⟩
    by_cases ha0 : c₁.coeff j - c₂.coeff j = 0
    · rw [ha0]
      exact Submodule.zero_mem _
    · apply Submodule.subset_span
      refine ⟨c₁, hc₁, c₂, hc₂, ?_, rfl⟩
      rw [polyVal_eq_iff j.2]
      refine ⟨fun l hl => ?_, ha0⟩
      rw [TruncPoly.sub_coeff]
      exact sub_eq_zero.mpr (hbelow l hl)

lemma mem_jFullSet_iff_leadDiffSpan_eq_top {p m : ℕ} [Fact (Nat.Prime p)]
    {F : Type*} [Field F] [Algebra (ZMod p) F] [DecidableEq F]
    {C' : Finset (TruncPoly F m)} {j : Fin m} :
    j ∈ jFullSet (p := p) C' ↔ leadDiffSpan (K := ZMod p) C' j = ⊤ := by
  rw [mem_jFullSet, span_valLeadDiff_eq_leadDiffSpan]

/-- **Universal Prime-Field Prefix Branching Bound (`prime_frostman_prefix_jfull_bound`)**:
When `|F| = p` (prime field, `f = 1`), for ANY `C' : Finset (TruncPoly F m)` and ANY `k ≤ m`:
`|(C'.image (truncMap hk))| ≤ |F| ^ |(jFullSet C').filter (· < k)|`. -/
theorem prime_frostman_prefix_jfull_bound {p m : ℕ} [Fact (Nat.Prime p)]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] [DecidableEq F]
    (hcardF : Fintype.card F = p)
    (C' : Finset (TruncPoly F m)) (k : ℕ) (hk : k ≤ m) :
    (C'.image (truncMap hk)).card ≤
      (Fintype.card F) ^ ((jFullSet (p := p) C').filter (fun j : Fin m => j.1 < k)).card := by
  have hp_gt : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hfinrankF : Module.finrank (ZMod p) F = 1 := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rw [hcardF, ZMod.card] at hcard
    have hpow : p ^ 1 = p ^ Module.finrank (ZMod p) F := by simpa using hcard
    exact (Nat.pow_right_injective hp_gt hpow).symm
  have hfr_eq : ∀ j : Fin m,
      Module.finrank (ZMod p) (leadDiffSpan (K := ZMod p) C' j) =
        if j ∈ jFullSet (p := p) C' then 1 else 0 := by
    intro j
    by_cases hj : j ∈ jFullSet (p := p) C'
    · simp only [hj, ↓reduceIte]
      rw [mem_jFullSet_iff_leadDiffSpan_eq_top.mp hj, finrank_top, hfinrankF]
    · simp only [hj, ↓reduceIte]
      have hne : leadDiffSpan (K := ZMod p) C' j ≠ ⊤ :=
        fun htop => hj (mem_jFullSet_iff_leadDiffSpan_eq_top.mpr htop)
      have hlt : Module.finrank (ZMod p) (leadDiffSpan (K := ZMod p) C' j) <
          Module.finrank (ZMod p) F := by
        simpa [finrank_top] using
          Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
      omega
  have hsum_eq :
      ∑ j : Fin k, Module.finrank (ZMod p)
        (leadDiffSpan (K := ZMod p) C' ⟨j.1, lt_of_lt_of_le j.2 hk⟩) =
        ((jFullSet (p := p) C').filter (fun j : Fin m => j.1 < k)).card := by
    simp_rw [hfr_eq]
    have hbij :
        ∑ j : Fin k,
          (if (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin m) ∈ jFullSet (p := p) C' then 1 else 0) =
        ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j : Fin m => j.1 < k),
          (if j ∈ jFullSet (p := p) C' then 1 else 0) := by
      refine Finset.sum_bij (fun (j : Fin k) _ => (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin m))
        ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j hj
        have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.1, hjk⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [hbij, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext j
    simp [and_comm]
  have hbound := tree_branching_card_bound_truncMap (K := ZMod p) C' k hk
  rw [hsum_eq, ZMod.card] at hbound
  exact hbound.trans_eq (by rw [hcardF])

/-- The branching affine subspace `C_S` of polynomials in `TruncPoly F m` with constant term `1`
and zero coefficients outside `S ∪ {0}`. -/
def branchingSubspace {F : Type*} [Zero F] [One F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m)) : Finset (TruncPoly F m) :=
  Finset.univ.filter (fun c : TruncPoly F m =>
    c.coeff ⟨0, hm⟩ = 1 ∧ ∀ j : Fin m, j.1 ≠ 0 → j ∉ S → c.coeff j = 0)

lemma branchingSubspace_card {F : Type*} [Zero F] [One F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m)) (h0S : (⟨0, hm⟩ : Fin m) ∉ S) :
    (branchingSubspace (F := F) hm S).card = (Fintype.card F) ^ S.card := by
  let e : {c : TruncPoly F m // c ∈ branchingSubspace (F := F) hm S} ≃ (S → F) :=
    { toFun := fun c j => c.1.coeff j.1
      invFun := fun g =>
        ⟨⟨fun j => if h0 : j.1 = 0 then 1 else if hj : j ∈ S then g ⟨j, hj⟩ else 0⟩, by
          simp only [branchingSubspace, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by simp, fun j hj0 hjS => ?_⟩
          simp [hj0, hjS]⟩
      left_inv := fun ⟨c, hc⟩ => by
        ext j
        simp only [branchingSubspace, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        by_cases h0 : j.1 = 0
        · have hj0 : j = ⟨0, hm⟩ := Fin.ext h0
          rw [hj0]
          simp [hc.1]
        · by_cases hjS : j ∈ S
          · simp [h0, hjS]
          · simp [h0, hjS, hc.2 j h0 hjS]
      right_inv := fun g => by
        funext ⟨j, hjS⟩
        have h0 : j.1 ≠ 0 := fun h => h0S (by
          have hjeq : j = ⟨0, hm⟩ := Fin.ext h
          rwa [← hjeq])
        simp [h0, hjS] }
  have hcard : (branchingSubspace (F := F) hm S).card =
      Fintype.card {c // c ∈ branchingSubspace (F := F) hm S} :=
    (Fintype.card_coe (branchingSubspace (F := F) hm S)).symm
  rw [hcard, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe]

/-- **Branching-Subspace `J_full` Loss Bound (`branching_subspace_jfull_loss_bound`)**:
For general `q = p^f`, any support `S : Finset (Fin m)` with `⟨0, hm⟩ ∉ S`, and EVERY
`C' ⊆ branchingSubspace hm S`:
`(C'.card : ℝ) ≤ ((branchingSubspace hm S).card : ℝ) * (p : ℝ) ^ (-((S \ jFullSet C').card : ℝ))`. -/
theorem branching_subspace_jfull_loss_bound {p m : ℕ} [Fact (Nat.Prime p)]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] [DecidableEq F]
    (hm : 0 < m) (S : Finset (Fin m)) (h0S : (⟨0, hm⟩ : Fin m) ∉ S)
    (C' : Finset (TruncPoly F m)) (hC' : C' ⊆ branchingSubspace (F := F) hm S) :
    (C'.card : ℝ) ≤
      ((branchingSubspace (F := F) hm S).card : ℝ) *
        (p : ℝ) ^ (-((S \ jFullSet (p := p) C').card : ℝ)) := by
  set f : ℕ := Module.finrank (ZMod p) F
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have hf_pos : 1 ≤ f :=
    Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos (R := ZMod p) (M := F)).ne'
  have hcardF : Fintype.card F = p ^ f := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rwa [ZMod.card] at hcard
  have hcardBS : (branchingSubspace (F := F) hm S).card = p ^ (f * S.card) := by
    rw [branchingSubspace_card hm S h0S, hcardF, ← pow_mul]
  -- Coordinatewise finrank bounds for leadDiffSpan C' j
  have hfr_zero : ∀ j : Fin m, j ∉ S →
      Module.finrank (ZMod p) (leadDiffSpan (K := ZMod p) C' j) = 0 := by
    intro j hjS
    have hbot : leadDiffSpan (K := ZMod p) C' j = ⊥ := by
      rw [leadDiffSpan, Submodule.span_eq_bot]
      intro a ha
      rw [Finset.mem_coe, leadDiffSet, Finset.mem_image] at ha
      obtain ⟨⟨c₁, c₂⟩, hmem, rfl⟩ := ha
      rw [Finset.mem_filter, Finset.mem_product] at hmem
      have hc₁ := hC' hmem.1.1
      have hc₂ := hC' hmem.1.2
      simp only [branchingSubspace, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      by_cases hj0 : j.1 = 0
      · have hjeq : j = ⟨0, hm⟩ := Fin.ext hj0
        rw [hjeq, hc₁.1, hc₂.1, sub_self]
      · rw [hc₁.2 j hj0 hjS, hc₂.2 j hj0 hjS, sub_self]
    rw [hbot, finrank_bot]
  have hfr_S : ∀ j ∈ S,
      Module.finrank (ZMod p) (leadDiffSpan (K := ZMod p) C' j) ≤
        if j ∈ jFullSet (p := p) C' then f else f - 1 := by
    intro j _
    by_cases hj : j ∈ jFullSet (p := p) C'
    · simp only [hj, ↓reduceIte]
      exact Submodule.finrank_le _
    · simp only [hj, ↓reduceIte]
      have hne : leadDiffSpan (K := ZMod p) C' j ≠ ⊤ :=
        fun htop => hj (mem_jFullSet_iff_leadDiffSpan_eq_top.mpr htop)
      have hlt : Module.finrank (ZMod p) (leadDiffSpan (K := ZMod p) C' j) < f := by
        simpa [f, finrank_top] using
          Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
      omega
  -- Sum of finranks + |S \ J_full(C')| ≤ f * |S|
  have hsum_le :
      (∑ j : Fin m, Module.finrank (ZMod p) (leadDiffSpan (K := ZMod p) C' j)) +
        (S \ jFullSet (p := p) C').card ≤ f * S.card := by
    have hsum_S :
        ∑ j : Fin m, Module.finrank (ZMod p) (leadDiffSpan (K := ZMod p) C' j) =
          ∑ j ∈ S, Module.finrank (ZMod p) (leadDiffSpan (K := ZMod p) C' j) := by
      symm
      exact Finset.sum_subset (Finset.subset_univ S) (fun j _ hjS => hfr_zero j hjS)
    have hloss_sum :
        (S \ jFullSet (p := p) C').card =
          ∑ j ∈ S, (if j ∈ jFullSet (p := p) C' then 0 else 1) := by
      rw [Finset.sdiff_eq_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ jFullSet (p := p) C' <;> simp [hj]
    rw [hsum_S, hloss_sum]
    calc
      (∑ j ∈ S, Module.finrank (ZMod p) (leadDiffSpan (K := ZMod p) C' j)) +
          ∑ j ∈ S, (if j ∈ jFullSet (p := p) C' then 0 else 1)
        ≤ (∑ j ∈ S, (if j ∈ jFullSet (p := p) C' then f else f - 1)) +
            ∑ j ∈ S, (if j ∈ jFullSet (p := p) C' then 0 else 1) :=
          Nat.add_le_add_right (Finset.sum_le_sum hfr_S) _
      _ = ∑ j ∈ S, ((if j ∈ jFullSet (p := p) C' then f else f - 1) +
            (if j ∈ jFullSet (p := p) C' then 0 else 1)) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ _j ∈ S, f := by
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> omega
      _ = f * S.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Apply tree_branching_card_bound_truncMap at full length m
  have htrunc_id : (truncMap (le_rfl : m ≤ m) : TruncPoly F m → TruncPoly F m) = id := by
    funext x
    ext k
    rfl
  have htree := tree_branching_card_bound_truncMap (K := ZMod p) C' m le_rfl
  rw [htrunc_id, Finset.image_id, ZMod.card] at htree
  simp only [Fin.eta] at htree
  have hnat_mul :
      C'.card * p ^ (S \ jFullSet (p := p) C').card ≤
        (branchingSubspace (F := F) hm S).card := by
    calc
      C'.card * p ^ (S \ jFullSet (p := p) C').card
        ≤ p ^ (∑ j : Fin m, Module.finrank (ZMod p) (leadDiffSpan (K := ZMod p) C' j)) *
            p ^ (S \ jFullSet (p := p) C').card :=
          Nat.mul_le_mul_right _ htree
      _ = p ^ ((∑ j : Fin m, Module.finrank (ZMod p) (leadDiffSpan (K := ZMod p) C' j)) +
            (S \ jFullSet (p := p) C').card) := (pow_add p _ _).symm
      _ ≤ p ^ (f * S.card) :=
          Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hsum_le
      _ = (branchingSubspace (F := F) hm S).card := hcardBS.symm
  have hreal_mul :
      (C'.card : ℝ) * (p : ℝ) ^ (S \ jFullSet (p := p) C').card ≤
        ((branchingSubspace (F := F) hm S).card : ℝ) := by
    exact_mod_cast hnat_mul
  rw [Real.rpow_neg hp_pos.le, Real.rpow_natCast]
  exact (le_mul_inv_iff₀ (pow_pos hp_pos _)).mpr hreal_mul

end JFullBranching

end CharpRadialABC.LowerTriangularDigitEntropy
