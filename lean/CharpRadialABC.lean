module

public import CharpRadialABC.RadialObstructions
public import CharpRadialABC.VietaRadialBridge
public import CharpRadialABC.SupercriticalAndObstructions
public import CharpRadialABC.LowerTriangularDigitEntropy
public import CharpRadialABC.SubcriticalABCEngines

/-!
# Projective Radial Projection Dichotomies and Subcritical (`β + γ ≤ 1`) ABC Sum-Product Theorems over `𝔽_q((t))`

Root umbrella module importing all five thematic Lean 4.36.0 modules and executing
`#print axioms` across every exported flagship theorem to verify exclusive reliance
on standard foundational axioms `{propext, Classical.choice, Quot.sound}` with zero
`sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.
-/

-- Module 1: RadialObstructions.lean (Prop. 1.3 finite, Thm. 1.4(i), (iii))
#print axioms CharpRadialABC.RadialObstructions.projDir1Sep
#print axioms CharpRadialABC.RadialObstructions.radialProj1Sep
#print axioms CharpRadialABC.RadialObstructions.sl3TransT
#print axioms CharpRadialABC.RadialObstructions.sl3TransT_bijective
#print axioms CharpRadialABC.RadialObstructions.sl3TransT_radial_equivariant
#print axioms CharpRadialABC.RadialObstructions.projSubfieldPlane_card
#print axioms CharpRadialABC.RadialObstructions.projSubfieldPlane_radial_card_even
#print axioms CharpRadialABC.RadialObstructions.projSubfieldPlane_noncollinear_witness
#print axioms CharpRadialABC.RadialObstructions.outside_point_radial_injective
#print axioms CharpRadialABC.RadialObstructions.subspace_grassmann_fullness
#print axioms CharpRadialABC.RadialObstructions.module_m2m1_vs_m2m2_bounds

-- Module 2: VietaRadialBridge.lean (Thm. 1.5(a) post-frame core & Thm. 1.5(b))
#print axioms CharpRadialABC.VietaRadialBridge.four_tuple_fubini_extraction
#print axioms CharpRadialABC.VietaRadialBridge.multiplicative_graph_bsg_pluennecke_product_bound
#print axioms CharpRadialABC.VietaRadialBridge.vieta_projDir_identity
#print axioms CharpRadialABC.VietaRadialBridge.vieta_quad_root_dichotomy
#print axioms CharpRadialABC.VietaRadialBridge.vieta_fiber_card_le
#print axioms CharpRadialABC.VietaRadialBridge.vieta_image_frostman2D
#print axioms CharpRadialABC.VietaRadialBridge.tree_covering_depth_lift
#print axioms CharpRadialABC.VietaRadialBridge.vieta_radial_bourgain_core_contradiction
#print axioms CharpRadialABC.VietaRadialBridge.cantor_parabola_radial_eq_add
#print axioms CharpRadialABC.VietaRadialBridge.cantor_parabola_tube_nonconcentration
#print axioms CharpRadialABC.VietaRadialBridge.cantor_parabola_proj_tree_avoidance
#print axioms CharpRadialABC.VietaRadialBridge.cantor_product_slice_proj_tree_avoidance

-- Module 3: SupercriticalAndObstructions.lean (Rem. 1.2, Prop. 1.6, Prop. 1.8)
#print axioms CharpRadialABC.SupercriticalAndObstructions.abc_additive_energy_parseval
#print axioms CharpRadialABC.SupercriticalAndObstructions.supercritical_abc_parseval_expansion
#print axioms CharpRadialABC.SupercriticalAndObstructions.truncModule_abc_invariant
#print axioms CharpRadialABC.SupercriticalAndObstructions.m2_m1_m2_subcritical_invariant
#print axioms CharpRadialABC.SupercriticalAndObstructions.polyDeg_abc_boundary_invariant
#print axioms CharpRadialABC.SupercriticalAndObstructions.unramified_subring_abc_invariant
#print axioms CharpRadialABC.SupercriticalAndObstructions.multiscale_r2_r3_switching_expansion
#print axioms CharpRadialABC.SupercriticalAndObstructions.nested_r4_r2_trapped_in_r2

-- Module 4: LowerTriangularDigitEntropy.lean (Thm. 1.7(a))
#print axioms CharpRadialABC.LowerTriangularDigitEntropy.madiman_greedy_subgroup_sum
#print axioms CharpRadialABC.LowerTriangularDigitEntropy.card_fullSliceSet_le
#print axioms CharpRadialABC.LowerTriangularDigitEntropy.lower_triangular_digit_entropy_single_unit
#print axioms CharpRadialABC.LowerTriangularDigitEntropy.lower_triangular_digit_entropy_basis_rotation
#print axioms CharpRadialABC.LowerTriangularDigitEntropy.prime_frostman_prefix_jfull_bound
#print axioms CharpRadialABC.LowerTriangularDigitEntropy.branching_subspace_jfull_loss_bound

-- Module 5: SubcriticalABCEngines.lean (Thm. 1.7(b) & Thm. 1.7(c)(U1)-(U3))
#print axioms CharpRadialABC.SubcriticalABCEngines.prefix_density_global_minimizer_shift
#print axioms CharpRadialABC.SubcriticalABCEngines.functional_continuous_dyson_mann
#print axioms CharpRadialABC.SubcriticalABCEngines.prime_circle_sumset_bound
#print axioms CharpRadialABC.SubcriticalABCEngines.prime_or_one_circle_sumset_bound
#print axioms CharpRadialABC.SubcriticalABCEngines.bad_pair_sum_le_of_basis_rotation
#print axioms CharpRadialABC.SubcriticalABCEngines.subcritical_abc_macro_toric_engine
#print axioms CharpRadialABC.SubcriticalABCEngines.subcritical_abc_macro_toric_engine_of_basis_rotation
#print axioms CharpRadialABC.SubcriticalABCEngines.subcritical_abc_macro_toric_engine_of_madiman
#print axioms CharpRadialABC.SubcriticalABCEngines.dft2m_parseval
#print axioms CharpRadialABC.SubcriticalABCEngines.dft2m_conv_real
#print axioms CharpRadialABC.SubcriticalABCEngines.subcritical_abc_fourier_uniform_engine
#print axioms CharpRadialABC.SubcriticalABCEngines.subcritical_abc_fourier_uniform_engine_of_basis_rotation
#print axioms CharpRadialABC.SubcriticalABCEngines.subcritical_abc_fourier_uniform_engine_of_madiman
#print axioms CharpRadialABC.SubcriticalABCEngines.nat_card_mulPullbackSubgroup_le
#print axioms CharpRadialABC.SubcriticalABCEngines.exp_neg_entropy_le_sum_sq
#print axioms CharpRadialABC.SubcriticalABCEngines.subcritical_abc_subspace_avoiding_engine
#print axioms CharpRadialABC.SubcriticalABCEngines.subcritical_abc_subspace_avoiding_engine_of_madiman
