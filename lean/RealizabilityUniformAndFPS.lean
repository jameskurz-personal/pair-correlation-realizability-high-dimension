module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-!
# Uniform All-Dimension Realizability Constant `c_1` and Analytic FPS Comparison (`d >= 4`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT

Kernel-verified exact algebraic, variational, and integral results accompanying:
"Exact Unit-Step Pair Correlations in High Dimension and Fractional Clique Decompositions
from Small Overlaps" (Sections 1.3, 9.1, and 9.3).

1. **Lemma 9.1 / Theorem 3 constants and optimization:**
   - Exact definitions `mu = (7 * sqrt 7 - 10) / 27`, `tStar = (sqrt 7 - 1) / 3`,
     `c1 = (sqrt (1 + mu) - 1) / mu`, and `phi t = (1 - t) * (t + t^2 / 2)`.
   - Exact cubic factorization proving `tStar` is the unique global maximizer of `phi` on `[0, 1]`
     with maximum value `mu`.
   - Exact quadratic root `mu * c1^2 + 2 * c1 - 1 = 0`, leading-order coupled-scheme margin
     `1 - 2 * c - theta * c^2 * phi t >= 1 - 2 * c - mu * c^2 > 0` for `0 <= c < c1`,
     `theta in [0, 1]`, `t in [0, 1]`.
   - Exact six-digit bracket `0.465770 < c1 < 0.465771` and strict improvement over the
     Kuna-Lebowitz-Speer bound `1 / e` (`c1 > (Real.exp 1)⁻¹` and `c1 * Real.exp 1 > 1.266`).

2. **Section 9.3 zero-MC analytic comparison with Fernandez-Procacci-Scoppola (`d >= 4`):**
   - Integral definition `A_d d t = ∫ s in 0..t, sin(s)^d`, `eps_d d = (3/2) * A_d d (pi/3) / A_d d (pi/2)`,
     and `g2_d d = 1 - eps_d d`.
   - Strict monotonicity of `A_d d (pi/3) / A_d d (pi/2)` in `d` (reweighting by strictly
     increasing `sin s`), yielding strict monotonicity of `g2_d d` for all `d`.
   - Exact evaluation `A_d 5 (pi/3) = 53/480`, `A_d 5 (pi/2) = 8/15`, `g2_d 5 = 353/512`, and
     the all-`d >= 5` analytic bound `u / xi <= (1 + sqrt(353/256))⁻¹ < 0.460 < c1`.
   - Exact evaluation `A_d 4 (pi/3) = pi/8 - 9 * sqrt 3 / 64`, `A_d 4 (pi/2) = 3 * pi / 16`,
     `g2_d 4 = 9 * sqrt 3 / (8 * pi) > 0.62`, inclusion-exclusion lower bound
     `g3 >= 1 - 3 * eps + 2 * eps^2 > 0.1488`, and exact completing-the-square inequality
     `1 + 1/u + 0.31 * u + 0.0248 * u^2 > 2.184` for all `u > 0`, proving `c_FPS(4) < 0.458 < c1`.

**Scope boundary:** The full coupled step-transfer induction (invoking Theorem 3.3 of the companion
graph-decomposition paper), the deterministic torus-to-continuum construction of Theorem 3, and
the geometric derivation of `eps_d = 3 A_d(pi/3)/(2 A_d(pi/2))` from Euclidean unit-ball lens
volumes remain in the paper.
-/

@[expose] public section

namespace PhysicsRealizability.UniformAndFPS

open Real intervalIntegral

/-! ## 1. Lemma 9.1 / Theorem 3 Constants, Optimization, and KLS Comparison -/

/-- The cubic maximum `mu = (7 * sqrt 7 - 10) / 27` from Lemma 9.1 and Theorem 3. -/
noncomputable def mu : ℝ := (7 * Real.sqrt 7 - 10) / 27

/-- The unique maximizer `t_* = (sqrt 7 - 1) / 3` of `phi(t) = (1 - t)(t + t^2 / 2)` on `[0, 1]`. -/
noncomputable def tStar : ℝ := (Real.sqrt 7 - 1) / 3

/-- The uniform all-dimension realizability constant `c_1 = (sqrt(1 + mu) - 1) / mu` of Theorem 3. -/
noncomputable def c1 : ℝ := (Real.sqrt (1 + mu) - 1) / mu

/-- The cubic profile `phi(t) = (1 - t)(t + t^2 / 2)` entering Lemma 9.1 step (3). -/
noncomputable def phi (t : ℝ) : ℝ := (1 - t) * (t + t ^ 2 / 2)

/-- Six-digit rational bracket for `sqrt 7`. -/
theorem sqrt_seven_bounds :
    (2645751 : ℝ) / 1000000 < Real.sqrt 7 ∧ Real.sqrt 7 < (2645752 : ℝ) / 1000000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Six-digit rational bracket for `mu = (7 * sqrt 7 - 10) / 27`. -/
theorem mu_bounds :
    (315565 : ℝ) / 1000000 < mu ∧ mu < (315566 : ℝ) / 1000000 := by
  have ⟨hlo, hhi⟩ := sqrt_seven_bounds
  unfold mu
  constructor <;> linarith

/-- Strict positivity `mu > 0`. -/
theorem mu_pos : 0 < mu := by
  linarith [mu_bounds.1]

/-- The maximizer `t_* = (sqrt 7 - 1) / 3` lies strictly inside `(0, 1)`. -/
theorem tStar_mem_Ioo : 0 < tStar ∧ tStar < 1 := by
  have ⟨hlo, hhi⟩ := sqrt_seven_bounds
  unfold tStar
  constructor <;> linarith

/-- Exact cubic factorization around `t_*`: `mu - phi t = (t - t_*)^2 * (t/2 + (2*sqrt 7 + 1)/6)`. -/
theorem mu_sub_phi_eq (t : ℝ) :
    mu - phi t = (t - tStar) ^ 2 * (t / 2 + (2 * Real.sqrt 7 + 1) / 6) := by
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h73 : Real.sqrt 7 ^ 3 = 7 * Real.sqrt 7 := by rw [pow_succ, h7]
  unfold mu phi tStar
  ring_nf
  rw [h73, h7]
  ring

/-- `phi` attains `mu` at `t_* = (sqrt 7 - 1) / 3`. -/
theorem phi_at_tStar : phi tStar = mu := by
  have h := mu_sub_phi_eq tStar
  linarith

/-- Global upper bound `phi t <= mu` on `[0, 1]`. -/
theorem phi_le_mu {t : ℝ} (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) : phi t ≤ mu := by
  have hfac := mu_sub_phi_eq t
  have hpos : 0 ≤ t / 2 + (2 * Real.sqrt 7 + 1) / 6 := by
    have : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg 7
    linarith
  have hsq : 0 ≤ (t - tStar) ^ 2 := sq_nonneg _
  nlinarith

/-- Strict uniqueness of the maximizer `t_*` on `[0, 1]`: `phi t < mu` whenever `t != t_*`. -/
theorem phi_lt_mu_of_ne {t : ℝ} (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) (hne : t ≠ tStar) : phi t < mu := by
  have hfac := mu_sub_phi_eq t
  have hpos : 0 < t / 2 + (2 * Real.sqrt 7 + 1) / 6 := by
    have : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg 7
    linarith
  have hsq : 0 < (t - tStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  nlinarith

/-- Strict positivity `c_1 > 0`. -/
theorem c1_pos : 0 < c1 := by
  have hmu : 0 < mu := mu_pos
  unfold c1
  apply div_pos _ hmu
  have h1 : (1 : ℝ) < Real.sqrt (1 + mu) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  linarith

/-- `c_1` is the positive root of `mu * c^2 + 2 * c - 1 = 0`. -/
theorem c1_quadratic_root : mu * c1 ^ 2 + 2 * c1 - 1 = 0 := by
  have hmu : mu ≠ 0 := ne_of_gt mu_pos
  have h1mu : 0 ≤ 1 + mu := by linarith [mu_pos]
  have hmc : mu * c1 + 1 = Real.sqrt (1 + mu) := by
    unfold c1
    field_simp [hmu]
    ring
  have hsq : (mu * c1 + 1) ^ 2 = 1 + mu := by
    rw [hmc, Real.sq_sqrt h1mu]
  have hmul : mu * (mu * c1 ^ 2 + 2 * c1 - 1) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hmu

/-- Positivity of the Lemma 9.1 margin `eta = 1 - 2 * c - mu * c^2 > 0` for all `0 <= c < c_1`. -/
theorem quadratic_pos_of_lt_c1 {c : ℝ} (hc0 : 0 ≤ c) (hc : c < c1) :
    0 < 1 - 2 * c - mu * c ^ 2 := by
  have hroot := c1_quadratic_root
  have hfac : 1 - 2 * c - mu * c ^ 2 = (c1 - c) * (2 + mu * (c1 + c)) := by
    linear_combination -hroot
  rw [hfac]
  have hpos1 : 0 < c1 - c := sub_pos.mpr hc
  have hpos2 : 0 < 2 + mu * (c1 + c) := by
    have : 0 < c1 := c1_pos
    have : 0 < mu := mu_pos
    nlinarith
  exact mul_pos hpos1 hpos2

/-- Leading-order positivity in Lemma 9.1 step (3): for `0 <= c < c_1`, `theta in [0, 1]`,
    and `t in [0, 1]`, `1 - 2*c - theta * c^2 * phi(t) >= 1 - 2*c - mu * c^2 > 0`. -/
theorem coupled_leading_margin_pos {c θ t : ℝ} (hc0 : 0 ≤ c) (hc : c < c1)
    (_hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < 1 - 2 * c - mu * c ^ 2 ∧
      1 - 2 * c - mu * c ^ 2 ≤ 1 - 2 * c - θ * c ^ 2 * phi t := by
  refine ⟨quadratic_pos_of_lt_c1 hc0 hc, ?_⟩
  have hphi_nn : 0 ≤ phi t := by
    unfold phi
    nlinarith
  have hphi_le : phi t ≤ mu := phi_le_mu ht0 ht1
  have hθphi : θ * phi t ≤ mu := by nlinarith
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  nlinarith

/-- Exact six-digit rational bracket `0.465770 < c_1 < 0.465771`. -/
theorem c1_exact_bracket :
    (465770 : ℝ) / 1000000 < c1 ∧ c1 < (465771 : ℝ) / 1000000 := by
  have ⟨hmlo, hmhi⟩ := mu_bounds
  have hroot := c1_quadratic_root
  have hc1pos := c1_pos
  have hfac : ∀ c : ℝ, 1 - 2 * c - mu * c ^ 2 = (c1 - c) * (2 + mu * (c1 + c)) := by
    intro c
    linear_combination -hroot
  constructor
  · have hval : 0 < 1 - 2 * ((465770 : ℝ) / 1000000) - mu * ((465770 : ℝ) / 1000000) ^ 2 := by
      nlinarith
    rw [hfac] at hval
    have hpos : 0 < 2 + mu * (c1 + (465770 : ℝ) / 1000000) := by nlinarith
    nlinarith
  · have hval : 1 - 2 * ((465771 : ℝ) / 1000000) - mu * ((465771 : ℝ) / 1000000) ^ 2 < 0 := by
      nlinarith
    rw [hfac] at hval
    have hpos : 0 < 2 + mu * (c1 + (465771 : ℝ) / 1000000) := by nlinarith
    nlinarith

/-- Strict quantitative improvement over Kuna-Lebowitz-Speer (`1 / e`): `c_1 * e > 1.266` (> +26.6%). -/
theorem c1_mul_exp_one_gt : (1266 : ℝ) / 1000 < c1 * Real.exp 1 := by
  have hc1 : (465770 : ℝ) / 1000000 < c1 := c1_exact_bracket.1
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  nlinarith

/-- Strict improvement `c_1 > 1 / e`. -/
theorem c1_gt_inv_exp_one : (Real.exp 1)⁻¹ < c1 := by
  have hprod : 1 < c1 * Real.exp 1 := by linarith [c1_mul_exp_one_gt]
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [inv_lt_iff_one_lt_mul₀ hepos]
  linarith

/-! ## 2. Section 9.3 Analytic Zero-MC FPS Comparison for ALL `d >= 4` -/

/-- The sine-power integral `A_d(t) = ∫_0^t sin^d(s) ds` from Section 9.3. -/
noncomputable def A_d (d : ℕ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (Real.sin s) ^ d

/-- The analytic core overlap probability `eps_d = (3 / 2) * A_d(pi/3) / A_d(pi/2)`. -/
noncomputable def eps_d (d : ℕ) : ℝ :=
  (3 / 2 : ℝ) * A_d d (Real.pi / 3) / A_d d (Real.pi / 2)

/-- The pair non-collision probability `g_2(d) = 1 - eps_d`. -/
noncomputable def g2_d (d : ℕ) : ℝ := 1 - eps_d d

/-- Positivity of `A_d(t)` for every `d` and `0 < t <= pi / 2`. -/
theorem A_d_pos (d : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ Real.pi / 2) : 0 < A_d d t := by
  unfold A_d
  apply intervalIntegral.integral_pos ht0
  · exact (Real.continuous_sin.pow d).continuousOn
  · intro x hx
    exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, Real.pi_pos])) d
  · refine ⟨t, ⟨ht0.le, le_rfl⟩, ?_⟩
    exact pow_pos (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])) d

/-- Strict anti-monotonicity of `A_d(pi/3) / A_d(pi/2)` in `d`, via `sin s` reweighting across `pi/3`. -/
theorem A_d_ratio_strict_anti (d : ℕ) :
    A_d (d + 1) (Real.pi / 3) / A_d (d + 1) (Real.pi / 2) <
      A_d d (Real.pi / 3) / A_d d (Real.pi / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h0_3 : (0 : ℝ) < Real.pi / 3 := by linarith
  have h3_2 : Real.pi / 3 < Real.pi / 2 := by linarith
  have h0_2 : (0 : ℝ) < Real.pi / 2 := by linarith
  set I1 := fun k : ℕ => ∫ s in (0 : ℝ)..(Real.pi / 3), (Real.sin s) ^ k
  set I2 := fun k : ℕ => ∫ s in (Real.pi / 3)..(Real.pi / 2), (Real.sin s) ^ k
  have hsplit : ∀ k : ℕ, A_d k (Real.pi / 2) = I1 k + I2 k := fun k => by
    unfold A_d
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((Real.continuous_sin.pow k).intervalIntegrable _ _)
      ((Real.continuous_sin.pow k).intervalIntegrable _ _)).symm
  have hI1_pos : ∀ k : ℕ, 0 < I1 k := fun k => A_d_pos k h0_3 (by linarith)
  have hI2_pos : ∀ k : ℕ, 0 < I2 k := fun k => by
    apply intervalIntegral.integral_pos h3_2
    · exact (Real.continuous_sin.pow k).continuousOn
    · intro x hx
      exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2])) k
    · refine ⟨Real.pi / 2, ⟨h3_2.le, le_rfl⟩, ?_⟩
      rw [Real.sin_pi_div_two]
      positivity
  set c : ℝ := Real.sin (Real.pi / 3)
  have hc_pos : 0 < c := by
    rw [show c = Real.sqrt 3 / 2 from Real.sin_pi_div_three]
    positivity
  -- On [0, pi/3], sin(s)^(d+1) <= c * sin(s)^d with strict inequality at pi/6.
  have hI1_lt : I1 (d + 1) < c * I1 d := by
    have hrhs : c * I1 d = ∫ s in (0 : ℝ)..(Real.pi / 3), c * (Real.sin s) ^ d := by
      rw [intervalIntegral.integral_const_mul]
    rw [hrhs]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h0_3
    · exact (Real.continuous_sin.pow (d + 1)).continuousOn
    · exact (continuous_const.mul (Real.continuous_sin.pow d)).continuousOn
    · intro s hs
      have hsin_nn : 0 ≤ Real.sin s :=
        Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (by linarith [hs.2])
      have hsin_le : Real.sin s ≤ c :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
          ⟨by linarith, by linarith⟩
          hs.2
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hsin_le (pow_nonneg hsin_nn d)
    · refine ⟨Real.pi / 6, ⟨by linarith, by linarith⟩, ?_⟩
      have hsin_pos : 0 < Real.sin (Real.pi / 6) := by
        rw [Real.sin_pi_div_six]; norm_num
      have hsin_lt : Real.sin (Real.pi / 6) < c :=
        Real.strictMonoOn_sin
          ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩
          (by linarith)
      rw [pow_succ']
      exact mul_lt_mul_of_pos_right hsin_lt (pow_pos hsin_pos d)
  -- On [pi/3, pi/2], c * sin(s)^d <= sin(s)^(d+1) with strict inequality at pi/2.
  have hI2_gt : c * I2 d < I2 (d + 1) := by
    have hlhs : c * I2 d = ∫ s in (Real.pi / 3)..(Real.pi / 2), c * (Real.sin s) ^ d := by
      rw [intervalIntegral.integral_const_mul]
    rw [hlhs]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h3_2
    · exact (continuous_const.mul (Real.continuous_sin.pow d)).continuousOn
    · exact (Real.continuous_sin.pow (d + 1)).continuousOn
    · intro s hs
      have hsin_nn : 0 ≤ Real.sin s :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.1]) (by linarith [hs.2])
      have hsin_ge : c ≤ Real.sin s :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith, by linarith⟩
          ⟨by linarith [hs.1], hs.2⟩
          hs.1.le
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hsin_ge (pow_nonneg hsin_nn d)
    · refine ⟨Real.pi / 2, ⟨h3_2.le, le_rfl⟩, ?_⟩
      have hsin_pos : 0 < Real.sin (Real.pi / 2) := by
        rw [Real.sin_pi_div_two]; norm_num
      have hsin_gt : c < Real.sin (Real.pi / 2) :=
        Real.strictMonoOn_sin
          ⟨by linarith, by linarith⟩
          ⟨by linarith, le_rfl⟩
          h3_2
      rw [pow_succ']
      exact mul_lt_mul_of_pos_right hsin_gt (pow_pos hsin_pos d)
  -- Combine into I1(d+1) * I2(d) < I1(d) * I2(d+1).
  have hcross : I1 (d + 1) * I2 d < I1 d * I2 (d + 1) := by
    have h1 : I1 (d + 1) * I2 d < (c * I1 d) * I2 d :=
      mul_lt_mul_of_pos_right hI1_lt (hI2_pos d)
    have h2 : (c * I1 d) * I2 d = I1 d * (c * I2 d) := by ring
    have h3 : I1 d * (c * I2 d) < I1 d * I2 (d + 1) :=
      mul_lt_mul_of_pos_left hI2_gt (hI1_pos d)
    linarith
  have hden1 : 0 < A_d (d + 1) (Real.pi / 2) := A_d_pos (d + 1) h0_2 le_rfl
  have hden0 : 0 < A_d d (Real.pi / 2) := A_d_pos d h0_2 le_rfl
  rw [div_lt_div_iff₀ hden1 hden0, hsplit d, hsplit (d + 1)]
  change I1 (d + 1) * (I1 d + I2 d) < I1 d * (I1 (d + 1) + I2 (d + 1))
  linarith

/-- Strict anti-monotonicity of `eps_d` in `d`. -/
theorem eps_d_strict_anti (d : ℕ) : eps_d (d + 1) < eps_d d := by
  unfold eps_d
  have h := A_d_ratio_strict_anti d
  have hrewrite : ∀ k : ℕ, (3 / 2 : ℝ) * A_d k (Real.pi / 3) / A_d k (Real.pi / 2) =
      (3 / 2 : ℝ) * (A_d k (Real.pi / 3) / A_d k (Real.pi / 2)) := fun k => mul_div_assoc _ _ _
  rw [hrewrite (d + 1), hrewrite d]
  linarith

/-- Strict monotonicity of `g_2(d) = 1 - eps_d` in `d`. -/
theorem g2_d_strict_mono (d : ℕ) : g2_d d < g2_d (d + 1) := by
  unfold g2_d
  linarith [eps_d_strict_anti d]

/-- Monotonicity of `g_2(d)` for all `d_1 <= d_2`. -/
theorem g2_d_mono_le {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : g2_d d₁ ≤ g2_d d₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (le_of_lt (g2_d_strict_mono _))

/-- Exact antiderivative evaluation for `A_5(t) = ∫_0^t sin^5(s) ds`. -/
private theorem A_5_eval (t : ℝ) :
    A_d 5 t = (8 / 15 : ℝ) - Real.cos t + (2 / 3 : ℝ) * Real.cos t ^ 3 -
      (1 / 5 : ℝ) * Real.cos t ^ 5 := by
  unfold A_d
  let F : ℝ → ℝ := fun s =>
    -Real.cos s + (2 / 3 : ℝ) * Real.cos s ^ 3 - (1 / 5 : ℝ) * Real.cos s ^ 5
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F ((Real.sin s) ^ 5) s := by
    intro s _
    have h1 : HasDerivAt (fun x => -Real.cos x) (Real.sin s) s := by
      have hc := (Real.hasDerivAt_cos s).const_mul (-1 : ℝ)
      convert hc using 1
      · funext x; ring
      · ring
    have h2 : HasDerivAt (fun x => (2 / 3 : ℝ) * Real.cos x ^ 3)
        (-2 * Real.cos s ^ 2 * Real.sin s) s := by
      have hc := ((Real.hasDerivAt_cos s).pow 3).const_mul (2 / 3 : ℝ)
      convert hc using 1
      ring
    have h3 : HasDerivAt (fun x => (1 / 5 : ℝ) * Real.cos x ^ 5)
        (-Real.cos s ^ 4 * Real.sin s) s := by
      have hc := ((Real.hasDerivAt_cos s).pow 5).const_mul (1 / 5 : ℝ)
      convert hc using 1
      ring
    have hF := (h1.add h2).sub h3
    convert hF using 1
    have hsc : 1 - Real.cos s ^ 2 = Real.sin s ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq s]
    calc Real.sin s ^ 5
        = Real.sin s * (Real.sin s ^ 2) ^ 2 := by ring
      _ = Real.sin s * (1 - Real.cos s ^ 2) ^ 2 := by rw [← hsc]
      _ = Real.sin s + -2 * Real.cos s ^ 2 * Real.sin s - -Real.cos s ^ 4 * Real.sin s := by ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.pow 5).intervalIntegrable _ _)]
  simp only [F, Real.cos_zero]
  ring

/-- Exact value `A_5(pi/3) = 53 / 480`. -/
theorem A_5_pi_div_3 : A_d 5 (Real.pi / 3) = 53 / 480 := by
  rw [A_5_eval, Real.cos_pi_div_three]
  norm_num

/-- Exact value `A_5(pi/2) = 8 / 15`. -/
theorem A_5_pi_div_2 : A_d 5 (Real.pi / 2) = 8 / 15 := by
  rw [A_5_eval, Real.cos_pi_div_two]
  norm_num

/-- Exact value `g_2(5) = 353 / 512`. -/
theorem g2_5_exact : g2_d 5 = 353 / 512 := by
  unfold g2_d eps_d
  rw [A_5_pi_div_3, A_5_pi_div_2]
  norm_num

/-- For every dimension `d >= 5`, `g_2(d) >= 353 / 512`. -/
theorem g2_d_ge_for_d_ge_5 {d : ℕ} (hd : 5 ≤ d) : (353 : ℝ) / 512 ≤ g2_d d := by
  rw [← g2_5_exact]
  exact g2_d_mono_le hd

/-- Analytic lower bound on `Xi_d(u) / u` for all `d >= 5` and all `u > 0`:
    `1 + 1/u + g_2(d) * u / 2 >= 1 + sqrt(353 / 256)`. -/
theorem fps_d_ge_5_ratio_lower {d : ℕ} (hd : 5 ≤ d) {u : ℝ} (hu : 0 < u) :
    1 + Real.sqrt (353 / 256) ≤ 1 + 1 / u + g2_d d * u / 2 := by
  have hg2 : (353 : ℝ) / 512 ≤ g2_d d := g2_d_ge_for_d_ge_5 hd
  have h1 : 1 + 1 / u + (353 / 512 : ℝ) * u / 2 ≤ 1 + 1 / u + g2_d d * u / 2 := by
    nlinarith
  have hsq : 0 ≤ (1 / Real.sqrt u - Real.sqrt (353 / 1024) * Real.sqrt u) ^ 2 := sq_nonneg _
  have hsu : Real.sqrt u ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu)
  have hsu2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have hc2 : Real.sqrt (353 / 1024) ^ 2 = 353 / 1024 := Real.sq_sqrt (by norm_num)
  have h2c : 2 * Real.sqrt (353 / 1024) = Real.sqrt (353 / 256) := by
    have : (353 / 256 : ℝ) = 4 * (353 / 1024) := by norm_num
    rw [this, Real.sqrt_mul (by norm_num)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
  have hamgm : 2 * Real.sqrt (353 / 1024) ≤ 1 / u + (353 / 1024 : ℝ) * u := by
    have hexp : (1 / Real.sqrt u - Real.sqrt (353 / 1024) * Real.sqrt u) ^ 2 =
        1 / u + (353 / 1024 : ℝ) * u - 2 * Real.sqrt (353 / 1024) := by
      rw [sub_sq, div_pow, one_pow, hsu2, mul_pow, hc2, hsu2]
      have hmul : 2 * (1 / Real.sqrt u) * (Real.sqrt (353 / 1024) * Real.sqrt u) =
          2 * Real.sqrt (353 / 1024) := by
        field_simp [hsu]
      linarith
    linarith
  linarith

/-- Strict inequality `(1 + sqrt(353 / 256))⁻¹ < 0.460 < c_1`. -/
theorem fps_d_ge_5_ub_lt_c1 :
    (1 + Real.sqrt (353 / 256))⁻¹ < (460 : ℝ) / 1000 ∧ (460 : ℝ) / 1000 < c1 := by
  have hsqrt : (1174 : ℝ) / 1000 < Real.sqrt (353 / 256) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hden_pos : 0 < 1 + Real.sqrt (353 / 256) := by positivity
  constructor
  · rw [inv_lt_iff_one_lt_mul₀ hden_pos]
    linarith
  · linarith [c1_exact_bracket.1]

/-- Complete analytic FPS beat for ALL dimensions `d >= 5` and ALL `u > 0`:
    any `xi >= 1 + u + g_2(d) * u^2 / 2` satisfies `u / xi < 0.460 < c_1`. -/
theorem fps_d_ge_5_beats_c1 {d : ℕ} (hd : 5 ≤ d) {u xi : ℝ} (hu : 0 < u)
    (hxi : 1 + u + g2_d d * u ^ 2 / 2 ≤ xi) :
    u / xi < (460 : ℝ) / 1000 ∧ u / xi < c1 := by
  have hrat : 1 + Real.sqrt (353 / 256) ≤ xi / u := by
    have h1 := fps_d_ge_5_ratio_lower hd hu
    have h2 : 1 + 1 / u + g2_d d * u / 2 = (1 + u + g2_d d * u ^ 2 / 2) / u := by
      field_simp [ne_of_gt hu]
      ring
    have h3 : (1 + u + g2_d d * u ^ 2 / 2) / u ≤ xi / u := div_le_div_of_nonneg_right hxi hu.le
    linarith
  have hden_pos : 0 < 1 + Real.sqrt (353 / 256) := by positivity
  have hxi_pos : 0 < xi := by
    have : 0 < xi / u := lt_of_lt_of_le hden_pos hrat
    exact (div_pos_iff_of_pos_right hu).mp this
  have hinv : u / xi ≤ (1 + Real.sqrt (353 / 256))⁻¹ := by
    rw [div_le_iff₀ hxi_pos]
    have hmul : (1 + Real.sqrt (353 / 256)) * u ≤ xi := (le_div_iff₀ hu).mp hrat
    rw [inv_mul_eq_div, le_div_iff₀ hden_pos]
    linarith
  have ⟨h1, h2⟩ := fps_d_ge_5_ub_lt_c1
  exact ⟨lt_of_le_of_lt hinv h1, lt_of_le_of_lt hinv (lt_trans h1 h2)⟩

/-- Exact antiderivative evaluation for `A_4(t) = ∫_0^t sin^4(s) ds`. -/
private theorem A_4_eval (t : ℝ) :
    A_d 4 t = (3 / 8 : ℝ) * t - (1 / 4 : ℝ) * Real.sin (2 * t) + (1 / 32 : ℝ) * Real.sin (4 * t) := by
  unfold A_d
  let F : ℝ → ℝ := fun s =>
    (3 / 8 : ℝ) * s - (1 / 4 : ℝ) * Real.sin (2 * s) + (1 / 32 : ℝ) * Real.sin (4 * s)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F ((Real.sin s) ^ 4) s := by
    intro s _
    have h1 : HasDerivAt (fun x => (3 / 8 : ℝ) * x) (3 / 8 : ℝ) s := by
      simpa using (hasDerivAt_id s).const_mul (3 / 8 : ℝ)
    have h2 : HasDerivAt (fun x => (1 / 4 : ℝ) * Real.sin (2 * x))
        ((1 / 2 : ℝ) * Real.cos (2 * s)) s := by
      have hlin : HasDerivAt (fun x => 2 * x) 2 s := by
        simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      have hcomp : HasDerivAt (fun x => Real.sin (2 * x)) (Real.cos (2 * s) * 2) s :=
        (Real.hasDerivAt_sin (2 * s)).comp s hlin
      have hcm := hcomp.const_mul (1 / 4 : ℝ)
      convert hcm using 1
      ring
    have h3 : HasDerivAt (fun x => (1 / 32 : ℝ) * Real.sin (4 * x))
        ((1 / 8 : ℝ) * Real.cos (4 * s)) s := by
      have hlin : HasDerivAt (fun x => 4 * x) 4 s := by
        simpa using (hasDerivAt_id s).const_mul (4 : ℝ)
      have hcomp : HasDerivAt (fun x => Real.sin (4 * x)) (Real.cos (4 * s) * 4) s :=
        (Real.hasDerivAt_sin (4 * s)).comp s hlin
      have hcm := hcomp.const_mul (1 / 32 : ℝ)
      convert hcm using 1
      ring
    have hF := (h1.sub h2).add h3
    convert hF using 1
    have hc2 : Real.cos (2 * s) = 1 - 2 * Real.sin s ^ 2 := by
      linarith [Real.cos_two_mul' s, Real.sin_sq_add_cos_sq s]
    have hc4 : Real.cos (4 * s) = 2 * Real.cos (2 * s) ^ 2 - 1 := by
      rw [show 4 * s = 2 * (2 * s) by ring, Real.cos_two_mul]
    rw [hc4, hc2]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.pow 4).intervalIntegrable _ _)]
  simp only [F, mul_zero, Real.sin_zero]
  ring

/-- Exact value `A_4(pi/3) = pi/8 - 9 * sqrt 3 / 64`. -/
theorem A_4_pi_div_3 : A_d 4 (Real.pi / 3) = Real.pi / 8 - 9 * Real.sqrt 3 / 64 := by
  rw [A_4_eval]
  have h2 : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have h4 : Real.sin (4 * (Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  rw [h2, h4]
  ring

/-- Exact value `A_4(pi/2) = 3 * pi / 16`. -/
theorem A_4_pi_div_2 : A_d 4 (Real.pi / 2) = 3 * Real.pi / 16 := by
  rw [A_4_eval]
  have h2 : Real.sin (2 * (Real.pi / 2)) = 0 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  have h4 : Real.sin (4 * (Real.pi / 2)) = 0 := by
    rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.sin_two_pi]
  rw [h2, h4]
  ring

/-- Exact value `g_2(4) = 9 * sqrt 3 / (8 * pi)`. -/
theorem g2_4_exact : g2_d 4 = 9 * Real.sqrt 3 / (8 * Real.pi) := by
  unfold g2_d eps_d
  rw [A_4_pi_div_3, A_4_pi_div_2]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  ring

/-- Strict lower bound `g_2(4) > 0.62` (and hence `eps_4 < 0.38`). -/
theorem g2_4_gt_62_100 : (62 : ℝ) / 100 < g2_d 4 ∧ eps_d 4 < (38 : ℝ) / 100 := by
  have hs3 : (173205 : ℝ) / 100000 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hg2 : (62 : ℝ) / 100 < g2_d 4 := by
    rw [g2_4_exact, lt_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨hg2, ?_⟩
  unfold g2_d at hg2
  linarith

/-- Inclusion-exclusion lower bound for `g_3(d)` (Section 9.3): if pairwise-collision intersection
    `p` satisfies `eps^2 <= p` (Cauchy-Schwarz) and triple intersection `t <= p`, then
    `1 - 3 * eps + 3 * p - t >= 1 - 3 * eps + 2 * eps^2`, which exceeds `0.1488` for `eps < 0.38`. -/
theorem g3_inclusion_exclusion_lb {ε p t : ℝ} (hp : ε ^ 2 ≤ p) (ht : t ≤ p) :
    1 - 3 * ε + 2 * ε ^ 2 ≤ 1 - 3 * ε + 3 * p - t := by
  linarith

/-- Strict lower bound `1 - 3 * eps + 2 * eps^2 > 0.1488` whenever `eps < 0.38`. -/
theorem g3_bonferroni_quad_lb {ε : ℝ} (hε : ε < (38 : ℝ) / 100) :
    (1488 : ℝ) / 10000 < 1 - 3 * ε + 2 * ε ^ 2 := by
  have hfac : 1 - 3 * ε + 2 * ε ^ 2 - (1488 : ℝ) / 10000 =
      ((38 : ℝ) / 100 - ε) * ((224 : ℝ) / 100 - 2 * ε) := by ring
  nlinarith

/-- Exact tangent + completing-the-square inequality for `d = 4` (Section 9.3):
    for every `u > 0`, `1 + 1/u + 0.31 * u + 0.0248 * u^2 > 2.184`. -/
theorem fps_d_4_ratio_gt {u : ℝ} (hu : 0 < u) :
    (2184 : ℝ) / 1000 < 1 + 1 / u + (31 / 100 : ℝ) * u + (248 / 10000 : ℝ) * u ^ 2 := by
  -- Tangent bound 1/u >= 5/4 - 25*u/64 from (5*u - 8)^2 >= 0.
  have htan : (5 / 4 : ℝ) - (25 / 64 : ℝ) * u ≤ 1 / u := by
    rw [le_div_iff₀ hu]
    nlinarith [sq_nonneg (5 * u - 8)]
  -- Completing the square on 9/4 - (129/1600)*u + (31/1250)*u^2 > 2.184.
  have hquad : (2184 : ℝ) / 1000 <
      (9 / 4 : ℝ) - (25 / 64 : ℝ) * u + (31 / 100 : ℝ) * u + (248 / 10000 : ℝ) * u ^ 2 := by
    have hsq : 0 ≤ (31 / 1250 : ℝ) * (u - 16125 / 9920) ^ 2 := by positivity
    nlinarith
  linarith

/-- Complete analytic FPS beat for `d = 4` and ALL `u > 0`:
    any `xi >= 1 + u + g_2(4) * u^2 / 2 + g_3 * u^3 / 6` with `g_3 >= 1 - 3*eps_4 + 2*eps_4^2`
    satisfies `u / xi < 0.458 < c_1`. -/
theorem fps_d_4_beats_c1 {u xi g3 : ℝ} (hu : 0 < u)
    (hg3 : 1 - 3 * eps_d 4 + 2 * eps_d 4 ^ 2 ≤ g3)
    (hxi : 1 + u + g2_d 4 * u ^ 2 / 2 + g3 * u ^ 3 / 6 ≤ xi) :
    u / xi < (458 : ℝ) / 1000 ∧ u / xi < c1 := by
  have ⟨hg2, heps⟩ := g2_4_gt_62_100
  have hg3_gt : (1488 : ℝ) / 10000 < g3 := lt_of_lt_of_le (g3_bonferroni_quad_lb heps) hg3
  have h1 : 1 + 1 / u + (31 / 100 : ℝ) * u + (248 / 10000 : ℝ) * u ^ 2 ≤ xi / u := by
    have h2 : 1 + 1 / u + (31 / 100 : ℝ) * u + (248 / 10000 : ℝ) * u ^ 2 ≤
        (1 + u + g2_d 4 * u ^ 2 / 2 + g3 * u ^ 3 / 6) / u := by
      have hrw : (1 + u + g2_d 4 * u ^ 2 / 2 + g3 * u ^ 3 / 6) / u =
          1 + 1 / u + (g2_d 4 / 2) * u + (g3 / 6) * u ^ 2 := by
        field_simp [ne_of_gt hu]
        ring
      rw [hrw]
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
      nlinarith
    have h3 : (1 + u + g2_d 4 * u ^ 2 / 2 + g3 * u ^ 3 / 6) / u ≤ xi / u :=
      div_le_div_of_nonneg_right hxi hu.le
    linarith
  have hgt : (2184 : ℝ) / 1000 < xi / u := lt_of_lt_of_le (fps_d_4_ratio_gt hu) h1
  have hxi_pos : 0 < xi := by
    have : 0 < xi / u := by linarith
    exact (div_pos_iff_of_pos_right hu).mp this
  have hlt_458 : u / xi < (458 : ℝ) / 1000 := by
    rw [div_lt_iff₀ hxi_pos]
    have hmul : (2184 : ℝ) / 1000 * u < xi := (lt_div_iff₀ hu).mp hgt
    nlinarith
  exact ⟨hlt_458, lt_trans hlt_458 (by linarith [c1_exact_bracket.1])⟩

end PhysicsRealizability.UniformAndFPS
