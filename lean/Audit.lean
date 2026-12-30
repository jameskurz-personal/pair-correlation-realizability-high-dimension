module

public import RealizabilityUniformAndFPS
public import HammingBallAndCayley

/-!
# Complete 100% Axiom and Signature Audit

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT

Verifies exact type signatures and axiom footprints for 100% of all public theorem declarations
across `RealizabilityUniformAndFPS` (35 theorems) and `HammingBallAndCayley` (26 theorems)
for a total of 61 public theorems (zero omitted helpers). Every declaration must depend strictly
on `[propext, Classical.choice, Quot.sound]` with zero `sorry`, zero `admit`, zero `native_decide`,
zero `unsafe`, and zero warnings.
-/

-- ============================================================================
-- Module 1: PhysicsRealizability.UniformAndFPS (35/35 public theorems audited)
-- ============================================================================

#check @PhysicsRealizability.UniformAndFPS.sqrt_seven_bounds
#print axioms PhysicsRealizability.UniformAndFPS.sqrt_seven_bounds
#check @PhysicsRealizability.UniformAndFPS.mu_bounds
#print axioms PhysicsRealizability.UniformAndFPS.mu_bounds
#check @PhysicsRealizability.UniformAndFPS.mu_pos
#print axioms PhysicsRealizability.UniformAndFPS.mu_pos
#check @PhysicsRealizability.UniformAndFPS.tStar_mem_Ioo
#print axioms PhysicsRealizability.UniformAndFPS.tStar_mem_Ioo
#check @PhysicsRealizability.UniformAndFPS.mu_sub_phi_eq
#print axioms PhysicsRealizability.UniformAndFPS.mu_sub_phi_eq
#check @PhysicsRealizability.UniformAndFPS.phi_at_tStar
#print axioms PhysicsRealizability.UniformAndFPS.phi_at_tStar
#check @PhysicsRealizability.UniformAndFPS.phi_le_mu
#print axioms PhysicsRealizability.UniformAndFPS.phi_le_mu
#check @PhysicsRealizability.UniformAndFPS.phi_lt_mu_of_ne
#print axioms PhysicsRealizability.UniformAndFPS.phi_lt_mu_of_ne
#check @PhysicsRealizability.UniformAndFPS.c1_pos
#print axioms PhysicsRealizability.UniformAndFPS.c1_pos
#check @PhysicsRealizability.UniformAndFPS.c1_quadratic_root
#print axioms PhysicsRealizability.UniformAndFPS.c1_quadratic_root
#check @PhysicsRealizability.UniformAndFPS.quadratic_pos_of_lt_c1
#print axioms PhysicsRealizability.UniformAndFPS.quadratic_pos_of_lt_c1
#check @PhysicsRealizability.UniformAndFPS.coupled_leading_margin_pos
#print axioms PhysicsRealizability.UniformAndFPS.coupled_leading_margin_pos
#check @PhysicsRealizability.UniformAndFPS.c1_exact_bracket
#print axioms PhysicsRealizability.UniformAndFPS.c1_exact_bracket
#check @PhysicsRealizability.UniformAndFPS.c1_mul_exp_one_gt
#print axioms PhysicsRealizability.UniformAndFPS.c1_mul_exp_one_gt
#check @PhysicsRealizability.UniformAndFPS.c1_gt_inv_exp_one
#print axioms PhysicsRealizability.UniformAndFPS.c1_gt_inv_exp_one
#check @PhysicsRealizability.UniformAndFPS.A_d_pos
#print axioms PhysicsRealizability.UniformAndFPS.A_d_pos
#check @PhysicsRealizability.UniformAndFPS.A_d_ratio_strict_anti
#print axioms PhysicsRealizability.UniformAndFPS.A_d_ratio_strict_anti
#check @PhysicsRealizability.UniformAndFPS.eps_d_strict_anti
#print axioms PhysicsRealizability.UniformAndFPS.eps_d_strict_anti
#check @PhysicsRealizability.UniformAndFPS.g2_d_strict_mono
#print axioms PhysicsRealizability.UniformAndFPS.g2_d_strict_mono
#check @PhysicsRealizability.UniformAndFPS.g2_d_mono_le
#print axioms PhysicsRealizability.UniformAndFPS.g2_d_mono_le
#check @PhysicsRealizability.UniformAndFPS.A_5_pi_div_3
#print axioms PhysicsRealizability.UniformAndFPS.A_5_pi_div_3
#check @PhysicsRealizability.UniformAndFPS.A_5_pi_div_2
#print axioms PhysicsRealizability.UniformAndFPS.A_5_pi_div_2
#check @PhysicsRealizability.UniformAndFPS.g2_5_exact
#print axioms PhysicsRealizability.UniformAndFPS.g2_5_exact
#check @PhysicsRealizability.UniformAndFPS.g2_d_ge_for_d_ge_5
#print axioms PhysicsRealizability.UniformAndFPS.g2_d_ge_for_d_ge_5
#check @PhysicsRealizability.UniformAndFPS.fps_d_ge_5_ratio_lower
#print axioms PhysicsRealizability.UniformAndFPS.fps_d_ge_5_ratio_lower
#check @PhysicsRealizability.UniformAndFPS.fps_d_ge_5_ub_lt_c1
#print axioms PhysicsRealizability.UniformAndFPS.fps_d_ge_5_ub_lt_c1
#check @PhysicsRealizability.UniformAndFPS.fps_d_ge_5_beats_c1
#print axioms PhysicsRealizability.UniformAndFPS.fps_d_ge_5_beats_c1
#check @PhysicsRealizability.UniformAndFPS.A_4_pi_div_3
#print axioms PhysicsRealizability.UniformAndFPS.A_4_pi_div_3
#check @PhysicsRealizability.UniformAndFPS.A_4_pi_div_2
#print axioms PhysicsRealizability.UniformAndFPS.A_4_pi_div_2
#check @PhysicsRealizability.UniformAndFPS.g2_4_exact
#print axioms PhysicsRealizability.UniformAndFPS.g2_4_exact
#check @PhysicsRealizability.UniformAndFPS.g2_4_gt_62_100
#print axioms PhysicsRealizability.UniformAndFPS.g2_4_gt_62_100
#check @PhysicsRealizability.UniformAndFPS.g3_inclusion_exclusion_lb
#print axioms PhysicsRealizability.UniformAndFPS.g3_inclusion_exclusion_lb
#check @PhysicsRealizability.UniformAndFPS.g3_bonferroni_quad_lb
#print axioms PhysicsRealizability.UniformAndFPS.g3_bonferroni_quad_lb
#check @PhysicsRealizability.UniformAndFPS.fps_d_4_ratio_gt
#print axioms PhysicsRealizability.UniformAndFPS.fps_d_4_ratio_gt
#check @PhysicsRealizability.UniformAndFPS.fps_d_4_beats_c1
#print axioms PhysicsRealizability.UniformAndFPS.fps_d_4_beats_c1

-- ============================================================================
-- Module 2: PhysicsRealizability.HammingAndCayley (26/26 public theorems audited)
-- ============================================================================

#check @PhysicsRealizability.HammingAndCayley.overlapCount_eq_filter_card
#print axioms PhysicsRealizability.HammingAndCayley.overlapCount_eq_filter_card
#check @PhysicsRealizability.HammingAndCayley.card_weight_eq_choose
#print axioms PhysicsRealizability.HammingAndCayley.card_weight_eq_choose
#check @PhysicsRealizability.HammingAndCayley.ballVol_eq_sum_choose
#print axioms PhysicsRealizability.HammingAndCayley.ballVol_eq_sum_choose
#check @PhysicsRealizability.HammingAndCayley.ballVol_pos
#print axioms PhysicsRealizability.HammingAndCayley.ballVol_pos
#check @PhysicsRealizability.HammingAndCayley.sum_p_pow_hammingWeight
#print axioms PhysicsRealizability.HammingAndCayley.sum_p_pow_hammingWeight
#check @PhysicsRealizability.HammingAndCayley.binomial_mode_lower_bound
#print axioms PhysicsRealizability.HammingAndCayley.binomial_mode_lower_bound
#check @PhysicsRealizability.HammingAndCayley.sum_sqrt_tilted_factorization
#print axioms PhysicsRealizability.HammingAndCayley.sum_sqrt_tilted_factorization
#check @PhysicsRealizability.HammingAndCayley.alpha_tilting_identity
#print axioms PhysicsRealizability.HammingAndCayley.alpha_tilting_identity
#check @PhysicsRealizability.HammingAndCayley.sum_intersection_tilted_le
#print axioms PhysicsRealizability.HammingAndCayley.sum_intersection_tilted_le
#check @PhysicsRealizability.HammingAndCayley.hammingOverlap_le
#print axioms PhysicsRealizability.HammingAndCayley.hammingOverlap_le
#check @PhysicsRealizability.HammingAndCayley.hamming_eta_ext_le
#print axioms PhysicsRealizability.HammingAndCayley.hamming_eta_ext_le
#check @PhysicsRealizability.HammingAndCayley.hamming_eta_core_le
#print axioms PhysicsRealizability.HammingAndCayley.hamming_eta_core_le
#check @PhysicsRealizability.HammingAndCayley.gamma0_pos
#print axioms PhysicsRealizability.HammingAndCayley.gamma0_pos
#check @PhysicsRealizability.HammingAndCayley.alpha_rho_pow_lt_base
#print axioms PhysicsRealizability.HammingAndCayley.alpha_rho_pow_lt_base
#check @PhysicsRealizability.HammingAndCayley.fracCliqueDecomp_total_weight
#print axioms PhysicsRealizability.HammingAndCayley.fracCliqueDecomp_total_weight
#check @PhysicsRealizability.HammingAndCayley.spectral_upper_bound_prop_1_1a
#print axioms PhysicsRealizability.HammingAndCayley.spectral_upper_bound_prop_1_1a
#check @PhysicsRealizability.HammingAndCayley.disconnected_forbidden_spectral_le_U
#print axioms PhysicsRealizability.HammingAndCayley.disconnected_forbidden_spectral_le_U
#check @PhysicsRealizability.HammingAndCayley.c5Forbidden_card
#print axioms PhysicsRealizability.HammingAndCayley.c5Forbidden_card
#check @PhysicsRealizability.HammingAndCayley.c5Forbidden_symm_and_zero
#print axioms PhysicsRealizability.HammingAndCayley.c5Forbidden_symm_and_zero
#check @PhysicsRealizability.HammingAndCayley.c5OverlapCount_cases
#print axioms PhysicsRealizability.HammingAndCayley.c5OverlapCount_cases
#check @PhysicsRealizability.HammingAndCayley.c5_eta_core_exact
#print axioms PhysicsRealizability.HammingAndCayley.c5_eta_core_exact
#check @PhysicsRealizability.HammingAndCayley.c5_eta_ext_exact
#print axioms PhysicsRealizability.HammingAndCayley.c5_eta_ext_exact
#check @PhysicsRealizability.HammingAndCayley.int_quad_two_three_nonneg
#print axioms PhysicsRealizability.HammingAndCayley.int_quad_two_three_nonneg
#check @PhysicsRealizability.HammingAndCayley.c5_expectation_obstruction
#print axioms PhysicsRealizability.HammingAndCayley.c5_expectation_obstruction
#check @PhysicsRealizability.HammingAndCayley.c5_obstruction_at_one
#print axioms PhysicsRealizability.HammingAndCayley.c5_obstruction_at_one
#check @PhysicsRealizability.HammingAndCayley.c5_obstruction_interval
#print axioms PhysicsRealizability.HammingAndCayley.c5_obstruction_interval
