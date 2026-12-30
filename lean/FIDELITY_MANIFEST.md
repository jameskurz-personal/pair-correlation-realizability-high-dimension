# Lean 4.37.0 Companion: Statement-Fidelity and Axiom Audit Manifest

- **Toolchain:** `leanprover/lean4:v4.37.0`
- **Verification Verdict:** ALL 4 GATES PASSED (`SHA256SUMS.txt`, `lake build --wfail`, `lake env leanchecker --fresh -v Audit`, and strict axiom/banned-token audit: 0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `unsafe`, 0 custom axioms).
- **Complete Inventory:** **61 / 61** public theorem declarations audited (**100% coverage**, 0 omitted helpers): **35** in `RealizabilityUniformAndFPS.lean` + **26** in `HammingBallAndCayley.lean` (38 substantive theorems, 23 helper/structural lemmas).

## Explicit Paper-Only Boundaries (Zero Overclaims)

This Lean 4.37.0 companion library formalizes the exact algebraic, integral, finite-group, and coordinatewise-tilting results itemized below. It does **NOT** formalize the following paper-only proofs:

- **Theorem 1 (Exponential High-Dimensional Unit-Step Realizability, $d \ge 10^6$):** The Euclidean ghost RSA construction, polynomial filter norm bounds, finite iterative correction, volume-free Poisson martingale clipping, Poisson covariance interpolation, isolated-edge matching repair, and high-dimensional Euclidean cap/energy integrals remain paper-only.
- **Theorem 2 (Abelian Cayley-Graph Fractional $K_n$-Decompositions from Small Overlaps):** The general finite-group probabilistic construction (conditioning, pairwise-independent block flags, quadratic size tilt, and uniform subsampling) remains paper-only.
- **Proposition 1.1(b):** The probabilistic random-subset construction in $\mathbb{F}_2^k \times \mathbb{Z}_J$ establishing the $\Omega(L^2)$ relative-loss lower bound remains paper-only.
- **Corollary 2.1 (Code-Existence Step):** The Lean library formalizes the complete coordinatewise-tilting overlap proof on $\mathbb{F}_2^m$ (exact ball volume, tilting sum, mode lower bound, intersection coordinate factorization, pointwise overlap bound, $\eta_{\mathrm{ext}}$ and $\eta_{\mathrm{core}}$ bounds, strict positivity of $\gamma_0(\rho)$, and strict weighted AM-GM comparison). Invoking Theorem 2 to obtain the code distribution for sufficiently large $m$ remains paper-only.
- **Lemma 9.1 / Theorem 3 (Coupled-Step Induction and Continuum/Lattice Transfer):** The Lean library formalizes the exact constants $\mu, t_*, c_1$, cubic optimality of $t_*$, leading-order margin positivity, six-digit rational bracket, KLS comparison, and the complete zero-MC analytic FPS beat for all $d \ge 4$. Invoking the Lean-formalized Theorem 3.3 of the companion graph-decomposition paper (`fractional-clique-decompositions-graphs`) over the $O(x)$ remainder terms and the deterministic torus-to-continuum/lattice transfer (Section 9.2) remain paper-only here, as does the geometric derivation of $\varepsilon_d = 3 A_d(\pi/3)/(2 A_d(\pi/2))$ from Euclidean unit-ball lens intersections.

## Fidelity Breakdown

| Fidelity Category | Count |
|---|---:|
| `exact paper statement` | 18 |
| `finite core` | 20 |
| `algebraic sub-step` | 23 |
| **Total audited public theorems** | **61** |

## Per-Theorem Fidelity and Axiom Inventory (61/61 Public Theorems)

### Module 1: `RealizabilityUniformAndFPS.lean` (35/35)

| # | Declaration | Fidelity | Helper? | Axioms | Scope Note |
|---:|---|---|---:|---|---|
| 1 | `sqrt_seven_bounds` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Six-digit rational bracket `2.645751 < sqrt 7 < 2.645752`. |
| 2 | `mu_bounds` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Six-digit rational bracket `0.315565 < mu < 0.315566`. |
| 3 | `mu_pos` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Strict positivity `mu > 0`. |
| 4 | `tStar_mem_Ioo` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Interior placement `0 < t_* < 1` for `t_* = (sqrt 7 - 1) / 3`. |
| 5 | `mu_sub_phi_eq` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Exact cubic factorization `mu - phi(t) = (t - t_*)^2 * (t/2 + (2 sqrt 7 + 1)/6)`. |
| 6 | `phi_at_tStar` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Attainment `phi(t_*) = mu` from Lemma 9.1. |
| 7 | `phi_le_mu` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Global upper bound `phi(t) <= mu` on `[0, 1]` from Lemma 9.1. |
| 8 | `phi_lt_mu_of_ne` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Strict uniqueness of maximizer `t_*` on `[0, 1]`. |
| 9 | `c1_pos` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Strict positivity `c_1 > 0`. |
| 10 | `c1_quadratic_root` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Exact quadratic identity `mu * c_1^2 + 2 * c_1 - 1 = 0`. |
| 11 | `quadratic_pos_of_lt_c1` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Margin positivity `eta = 1 - 2c - mu c^2 > 0` for all `0 <= c < c_1`. |
| 12 | `coupled_leading_margin_pos` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Leading-order Lemma 9.1 step (3) margin `1 - 2c - theta c^2 phi(t) >= eta > 0`. |
| 13 | `c1_exact_bracket` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Six-digit rational bracket `0.465770 < c_1 < 0.465771`. |
| 14 | `c1_mul_exp_one_gt` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Strict KLS ratio `c_1 * e > 1.266` (> 26.6% improvement over `1/e`). |
| 15 | `c1_gt_inv_exp_one` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Strict uniform improvement `c_1 > 1/e`. |
| 16 | `A_d_pos` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Positivity of `A_d(t) = int_0^t sin^d(s) ds` for `0 < t <= pi/2`. |
| 17 | `A_d_ratio_strict_anti` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Strict anti-monotonicity of `A_d(pi/3)/A_d(pi/2)` in `d` via `sin s` reweighting. |
| 18 | `eps_d_strict_anti` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Strict decrease of `eps_d = (3/2) A_d(pi/3)/A_d(pi/2)` with `d`. |
| 19 | `g2_d_strict_mono` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Strict increase of `g_2(d) = 1 - eps_d` with `d`. |
| 20 | `g2_d_mono_le` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Non-strict monotonicity `d_1 <= d_2 -> g_2(d_1) <= g_2(d_2)`. |
| 21 | `A_5_pi_div_3` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Exact FTC evaluation `A_5(pi/3) = 53/480`. |
| 22 | `A_5_pi_div_2` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Exact FTC evaluation `A_5(pi/2) = 8/15`. |
| 23 | `g2_5_exact` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Exact value `g_2(5) = 353/512`. |
| 24 | `g2_d_ge_for_d_ge_5` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Uniform lower bound `g_2(d) >= 353/512` for all `d >= 5`. |
| 25 | `fps_d_ge_5_ratio_lower` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Exact AM-GM lower bound `1 + 1/u + g_2(d) u / 2 >= 1 + sqrt(353/256)` for all `d >= 5, u > 0`. |
| 26 | `fps_d_ge_5_ub_lt_c1` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Strict chain `(1 + sqrt(353/256))^{-1} < 0.460 < c_1`. |
| 27 | `fps_d_ge_5_beats_c1` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Analytic FPS beat `u / Xi <= (1 + sqrt(353/256))^{-1} < 0.460 < c_1` for all `d >= 5, u > 0`. |
| 28 | `A_4_pi_div_3` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Exact FTC evaluation `A_4(pi/3) = pi/8 - 9 sqrt 3 / 64`. |
| 29 | `A_4_pi_div_2` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Exact FTC evaluation `A_4(pi/2) = 3 pi / 16`. |
| 30 | `g2_4_exact` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Exact value `g_2(4) = 9 sqrt 3 / (8 pi)`. |
| 31 | `g2_4_gt_62_100` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Strict bounds `g_2(4) > 0.62` and `eps_4 < 0.38`. |
| 32 | `g3_inclusion_exclusion_lb` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Inclusion-exclusion step `1 - 3 eps + 3 p - t >= 1 - 3 eps + 2 eps^2` given `p >= eps^2, t <= p`. |
| 33 | `g3_bonferroni_quad_lb` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Strict bound `1 - 3 eps + 2 eps^2 > 0.1488` for `eps < 0.38`. |
| 34 | `fps_d_4_ratio_gt` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Exact tangent + completing-the-square inequality `1 + 1/u + 0.31 u + 0.0248 u^2 > 2.184` for all `u > 0`. |
| 35 | `fps_d_4_beats_c1` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Analytic FPS beat `u / Xi < 0.458 < c_1` at `d = 4` for all `u > 0`. |

### Module 2: `HammingBallAndCayley.lean` (26/26)

| # | Declaration | Fidelity | Helper? | Axioms | Scope Note |
|---:|---|---|---:|---|---|
| 1 | `overlapCount_eq_filter_card` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Equivalence of shifted ball intersection with filter `{y : |y| <= R /\ |y + x| <= R}`. |
| 2 | `card_weight_eq_choose` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Exact weight shell count `|{y in F_2^m : |y| = k}| = C(m, k)`. |
| 3 | `ballVol_eq_sum_choose` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Exact Hamming ball volume `D = sum_{j=0}^R C(m, j)`. |
| 4 | `ballVol_pos` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Positivity `|B_m(R)| > 0`. |
| 5 | `sum_p_pow_hammingWeight` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Exact coordinatewise tilting sum `sum_{y in F_2^m} p^{|y|} = (1 + p)^m`. |
| 6 | `binomial_mode_lower_bound` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Exact binomial mode lower bound `D p^R >= (1 + p)^m / (m + 1)`. |
| 7 | `sum_sqrt_tilted_factorization` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Exact coordinate factorization `sum_{y in F_2^m} (sqrt p)^{|y| + |y + x|} = (1 + p)^{m - |x|} (2 sqrt p)^{|x|}`. |
| 8 | `alpha_tilting_identity` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Algebraic rewrite `(1 + p)^{m - w} (2 sqrt p)^w = (1 + p)^m alpha^w`. |
| 9 | `sum_intersection_tilted_le` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Exact intersection tilting bound `p^R |B_m(R) cap (B_m(R) + x)| <= (1 + p)^{m - |x|} (2 sqrt p)^{|x|}`. |
| 10 | `hammingOverlap_le` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Pointwise overlap bound `I(x) <= (m + 1) alpha^{|x|}` from Section 7.4. |
| 11 | `hamming_eta_ext_le` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Exterior overlap bound `I(x) <= (m + 1) alpha^{R + 1}` for all `x notin B_m(R)`. |
| 12 | `hamming_eta_core_le` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Core overlap average bound `eta_core <= (m + 1)^2 (1 - theta(1 - alpha))^m`. |
| 13 | `gamma0_pos` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Strict positivity `gamma_0(rho) = -log(1 - rho(1 - alpha_rho)) > 0` for `rho in (0, 1/2)`. |
| 14 | `alpha_rho_pow_lt_base` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Strict weighted AM-GM `alpha_rho^rho < 1 - rho(1 - alpha_rho)` for `rho in (0, 1/2)`. |
| 15 | `fracCliqueDecomp_total_weight` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Exact double-counting total weight `n(n - 1) sum_S w(S) = |Gamma|(|Gamma| - |B|)`. |
| 16 | `spectral_upper_bound_prop_1_1a` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Exact Proposition 1.1(a): `n <= 1 + (U - 1) / B_hat(chi)` on any finite abelian group `Gamma`. |
| 17 | `disconnected_forbidden_spectral_le_U` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Second clause of Proposition 1.1(a): `n <= U` when a nontrivial character equals `1` on `B`. |
| 18 | `c5Forbidden_card` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Exact size `D = 2m + 1` of the `C_5` blow-up forbidden set in `Z_m x Z_5`. |
| 19 | `c5Forbidden_symm_and_zero` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Symmetry `B = -B` and `(0, 0) in B` for the `C_5` blow-up forbidden set. |
| 20 | `c5OverlapCount_cases` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Exact overlap counts (`2m+1`, `2m`, `2`, `m`) across all offsets in `Z_m x Z_5`. |
| 21 | `c5_eta_core_exact` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Exact core overlap `eta_core = (6m + 1) / (2m + 1)^2` for `C_5` blow-ups. |
| 22 | `c5_eta_ext_exact` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Exact exterior overlap `eta_ext = 2m / (2m + 1)` attained at `(1, 0)` for `m >= 2`. |
| 23 | `int_quad_two_three_nonneg` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Integer inequality `(Z - 2)(Z - 3) >= 0` for all `Z in Z`. |
| 24 | `c5_expectation_obstruction` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Expectation obstruction `E[Z(Z - 1)] - 4 E[Z] + 6 >= 0` for integer occupancy `Z`. |
| 25 | `c5_obstruction_at_one` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Exact value `(15/4) * 1^2 - 10 * 1 + 6 = -1/4` at `c = 1`. |
| 26 | `c5_obstruction_interval` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Exact failure interval `(15/4) c^2 - 10 c + 6 < 0` on `((20 - 2 sqrt 10)/15, 1]`. |
