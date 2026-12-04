module

public import TauCeti.Probability.Distributions.Gaussian.Smooth

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Gaussian Tail Function, Mills' Ratio, and Classical Tail Inequalities

This module defines the standard Gaussian upper tail function `ProbabilityTheory.gaussianQ` and
Mills' ratio `ProbabilityTheory.millsRatio` on top of Mathlib's `ProbabilityTheory.gaussianPDFReal`,
`ProbabilityTheory.gaussianReal`, and `ProbabilityTheory.cdf`, together with `TauCeti`'s Gaussian
CDF and error-function theories, and establishes their classical analytic properties and sharp
two-sided rational-radical-exponential inequalities.

## Main declarations

- `ProbabilityTheory.gaussianQ`, `ProbabilityTheory.gaussianQ_def`,
  `ProbabilityTheory.millsRatio`, `ProbabilityTheory.millsRatio_def`,
  `ProbabilityTheory.millsRatio_eq_exp_mul_integral`: the standard Gaussian upper tail function
  $Q(x) = (2\pi)^{-1/2} \int_x^\infty e^{-u^2/2}\,du$, Mills' ratio $R(x) = Q(x) / \phi(x)$,
  and the scaled integral formula $R(x) = e^{x^2/2} \int_x^\infty e^{-u^2/2}\,du$.
- `ProbabilityTheory.gaussianQ_eq_integral_gaussianPDFReal`,
  `ProbabilityTheory.gaussianQ_eq_cdf_neg`, `ProbabilityTheory.gaussianQ_eq_one_sub_cdf`,
  `ProbabilityTheory.gaussianQ_eq_measureReal_Ioi`, `ProbabilityTheory.gaussianQ_eq_erfc_div_two`,
  `ProbabilityTheory.gaussianQ_eq_half_sub_intervalIntegral`, `ProbabilityTheory.gaussianQ_zero`,
  `ProbabilityTheory.gaussianQ_neg`, `ProbabilityTheory.hasStrictDerivAt_gaussianQ`,
  `ProbabilityTheory.strictAnti_gaussianQ`, `ProbabilityTheory.tendsto_gaussianQ_atTop`,
  `ProbabilityTheory.tendsto_gaussianQ_atBot`, `ProbabilityTheory.gaussianPDFReal_zero_one_zero`,
  `ProbabilityTheory.gaussianPDFReal_zero_div_gaussianQ_zero`, `ProbabilityTheory.millsRatio_zero`,
  `ProbabilityTheory.hasDerivAt_millsRatio`: representations, reflection symmetry, regularity,
  derivatives, monotonicity, and limits.
- `ProbabilityTheory.mul_gaussianQ_lt_gaussianPDFReal`, `ProbabilityTheory.mul_millsRatio_lt_one`,
  `ProbabilityTheory.millsRatio_lt_inv`, `ProbabilityTheory.strictAnti_millsRatio`,
  `ProbabilityTheory.birnbaum_eq_two_div`, `ProbabilityTheory.birnbaum_lt_millsRatio`,
  `ProbabilityTheory.two_div_sqrt_add_lt_millsRatio`,
  `ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ`,
  `ProbabilityTheory.div_add_one_lt_millsRatio`, `ProbabilityTheory.tendsto_mul_millsRatio_atTop`,
  `ProbabilityTheory.sampford_strict_inequality`, `ProbabilityTheory.sampford_inequality`,
  `ProbabilityTheory.gaussianPDFReal_mul_gaussianQ_mul_sub_sq_lt_zero`: Gordon, Birnbaum, and
  Sampford polynomial inequalities, strict decrease of Mills' ratio, and asymptotic limit
  $x R(x) \to 1$.
- `ProbabilityTheory.gaussianQ_zero_eq_mitrinovic_zero`,
  `ProbabilityTheory.millsRatio_zero_eq_mitrinovic_zero`,
  `ProbabilityTheory.gaussianQ_le_mitrinovic`, `ProbabilityTheory.millsRatio_le_mitrinovic`,
  `ProbabilityTheory.gaussianQ_lt_mitrinovic`, `ProbabilityTheory.millsRatio_lt_mitrinovic`,
  `ProbabilityTheory.not_gaussianQ_le_mitrinovic_neg_one`,
  `ProbabilityTheory.mitrinovic_lt_gaussianQ_neg_two`,
  `ProbabilityTheory.not_gaussianQ_le_mitrinovic_neg_two`,
  `ProbabilityTheory.mitrinovic_lt_millsRatio_neg_two`,
  `ProbabilityTheory.not_millsRatio_le_mitrinovic_neg_two`: Komatsu–Mitrinović–Borjesson–Sundberg
  upper bounds on $[0, \infty)$, equality at $0$, strictness on $(0, \infty)$, and negative-axis
  reversal witnesses for both $Q$ and $R$.
- `ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two`,
  `ProbabilityTheory.gaussianQ_lt_half_mul_exp_neg_sq_div_two`,
  `ProbabilityTheory.half_lt_gaussianQ_of_neg`,
  `ProbabilityTheory.half_mul_exp_neg_sq_div_two_le_half`,
  `ProbabilityTheory.half_mul_exp_neg_sq_div_two_lt_gaussianQ_of_neg`,
  `ProbabilityTheory.not_gaussianQ_le_half_mul_exp_neg_sq_div_two_of_neg`: Chernoff upper bound on
  $[0, \infty)$ with strictness on $(0, \infty)$ and two-link negative-half-line reversal
  $Q(x) > 1/2 \ge \frac{1}{2} e^{-x^2/2}$ for $x < 0$.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology NNReal

namespace ProbabilityTheory

/-! ### Definitions -/

/-- The standard Gaussian upper tail (complementary cumulative distribution) function
$Q(x) = (2\pi)^{-1/2} \int_x^\infty e^{-u^2/2}\,du$. -/
def gaussianQ (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in Set.Ioi x, Real.exp (-u ^ 2 / 2)

/-- Defining improper-integral formula for `ProbabilityTheory.gaussianQ`. -/
theorem gaussianQ_def (x : ℝ) :
    gaussianQ x = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in Set.Ioi x, Real.exp (-u ^ 2 / 2) := by
  rfl

/-- Mills' ratio $R(x) = Q(x) / \phi(x)$ of the standard Gaussian distribution, where $Q$ is
`ProbabilityTheory.gaussianQ` and $\phi$ is `ProbabilityTheory.gaussianPDFReal 0 1`. -/
def millsRatio (x : ℝ) : ℝ :=
  gaussianQ x / gaussianPDFReal 0 1 x

/-- Defining ratio formula for `ProbabilityTheory.millsRatio`. -/
theorem millsRatio_def (x : ℝ) :
    millsRatio x = gaussianQ x / gaussianPDFReal 0 1 x := by
  rfl

/-! ### Representations, evaluations, calculus, and limits -/

private lemma gaussianPDFReal_zero_one_eq (u : ℝ) :
    gaussianPDFReal 0 1 u = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(u ^ 2 / 2) = -u ^ 2 / 2 by ring]

/-- The standard Gaussian tail function equals the improper integral of the standard Gaussian
density over $(x, \infty)$. -/
theorem gaussianQ_eq_integral_gaussianPDFReal (x : ℝ) :
    gaussianQ x = ∫ u in Set.Ioi x, gaussianPDFReal 0 1 u := by
  have hfun : (fun u : ℝ ↦ gaussianPDFReal 0 1 u) =
      fun u : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) :=
    funext gaussianPDFReal_zero_one_eq
  rw [gaussianQ_def, hfun, integral_const_mul]


/-- Integral representation $R(x) = e^{x^2 / 2} \int_x^\infty e^{-u^2 / 2}\,\mathrm{d}u$ of Mills'
ratio on $\mathbb{R}$. -/
theorem millsRatio_eq_exp_mul_integral (x : ℝ) :
    millsRatio x = Real.exp (x ^ 2 / 2) * ∫ u in Set.Ioi x, Real.exp (-u ^ 2 / 2) := by
  have hexp : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring, Real.exp_zero]
  have hφ : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  rw [millsRatio_def, div_eq_iff hφ, gaussianQ_def, gaussianPDFReal_zero_one_eq]
  linear_combination ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in Set.Ioi x, Real.exp (-u ^ 2 / 2)) *
    hexp.symm

/-- The standard Gaussian tail at $x$ equals the standard Gaussian cumulative distribution function
at $-x$. -/
theorem gaussianQ_eq_cdf_neg (x : ℝ) :
    gaussianQ x = cdf (gaussianReal 0 1) (-x) := by
  rw [gaussianQ_eq_integral_gaussianPDFReal,
    TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero x]
  simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one]

/-- The standard Gaussian tail function is one minus the standard Gaussian cumulative distribution
function. -/
theorem gaussianQ_eq_one_sub_cdf (x : ℝ) :
    gaussianQ x = 1 - cdf (gaussianReal 0 1) x := by
  rw [gaussianQ_eq_cdf_neg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

/-- The standard Gaussian tail function at $x$ equals the real measure assigned to $(x, \infty)$ by
the standard Gaussian law `gaussianReal 0 1`. -/
theorem gaussianQ_eq_measureReal_Ioi (x : ℝ) :
    gaussianQ x = (gaussianReal 0 1).real (Set.Ioi x) := by
  rw [gaussianQ_eq_cdf_neg,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero x]
  simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one]

/-- Representation of the standard Gaussian tail function in terms of the complementary error
function: $Q(x) = \frac{1}{2}\,\mathrm{erfc}(x / \sqrt{2})$. -/
theorem gaussianQ_eq_erfc_div_two (x : ℝ) :
    gaussianQ x = TauCeti.Real.erfc (x / Real.sqrt 2) / 2 := by
  rw [gaussianQ_eq_measureReal_Ioi,
    TauCeti.Probability.measureReal_Ioi_gaussianReal 0 one_ne_zero x]
  simp only [sub_zero, NNReal.coe_one, mul_one]

/-- Interval-integral representation of the standard Gaussian tail function around the origin:
$Q(x) = \frac{1}{2} - (2\pi)^{-1/2} \int_0^x e^{-u^2/2}\,du$. -/
theorem gaussianQ_eq_half_sub_intervalIntegral (x : ℝ) :
    gaussianQ x =
      1 / 2 - (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) := by
  have hint : (∫ u in (0 : ℝ)..x, gaussianPDFReal 0 1 u) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) := by
    rw [funext gaussianPDFReal_zero_one_eq, intervalIntegral.integral_const_mul]
  have herf := TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := 1) 0 x
  simp only [sub_zero, NNReal.coe_one, mul_one, zero_div, TauCeti.Real.erf_zero] at herf
  rw [hint] at herf
  rw [gaussianQ_eq_erfc_div_two, TauCeti.Real.erfc_def]
  linarith

/-- At the origin, the standard Gaussian tail function takes the value $1 / 2$. -/
@[simp, grind =]
theorem gaussianQ_zero : gaussianQ 0 = 1 / 2 := by
  rw [gaussianQ_eq_erfc_div_two, zero_div, TauCeti.Real.erfc_zero]

/-- Reflection identity for the standard Gaussian tail function: $Q(-x) = 1 - Q(x)$. -/
theorem gaussianQ_neg (x : ℝ) : gaussianQ (-x) = 1 - gaussianQ x := by
  rw [gaussianQ_eq_erfc_div_two, gaussianQ_eq_erfc_div_two, neg_div, TauCeti.Real.erfc_neg]
  ring

/-- Complementary reflection sum for the standard Gaussian tail function: $Q(x) + Q(-x) = 1$. -/
theorem gaussianQ_add_gaussianQ_neg (x : ℝ) : gaussianQ x + gaussianQ (-x) = 1 := by
  rw [gaussianQ_neg]
  ring

/-- The standard Gaussian tail function is strictly positive at every real point. -/
theorem gaussianQ_pos (x : ℝ) : 0 < gaussianQ x := by
  rw [gaussianQ_eq_erfc_div_two]
  exact div_pos (TauCeti.Real.erfc_pos (x / Real.sqrt 2)) two_pos

/-- The standard Gaussian tail function is nonnegative at every real point. -/
theorem gaussianQ_nonneg (x : ℝ) : 0 ≤ gaussianQ x :=
  (gaussianQ_pos x).le

/-- The standard Gaussian tail function is nowhere zero on $\mathbb{R}$. -/
theorem gaussianQ_ne_zero (x : ℝ) : gaussianQ x ≠ 0 :=
  (gaussianQ_pos x).ne'

/-- The standard Gaussian tail function is strictly less than $1$ at every real point. -/
theorem gaussianQ_lt_one (x : ℝ) : gaussianQ x < 1 := by
  rw [gaussianQ_eq_erfc_div_two]
  linarith [TauCeti.Real.erfc_lt_two (x / Real.sqrt 2)]

/-- `ProbabilityTheory.gaussianQ` is strictly differentiable at every $x \in \mathbb{R}$ with
derivative $-\phi(x)$. -/
theorem hasStrictDerivAt_gaussianQ (x : ℝ) :
    HasStrictDerivAt gaussianQ (-gaussianPDFReal 0 1 x) x := by
  rw [funext gaussianQ_eq_half_sub_intervalIntegral, gaussianPDFReal_zero_one_eq]
  exact (((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)).integral_hasStrictDerivAt
    0 x).const_mul (Real.sqrt (2 * Real.pi))⁻¹).const_sub (1 / 2)

/-- `ProbabilityTheory.gaussianQ` has derivative $-\phi(x)$ at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_gaussianQ (x : ℝ) :
    HasDerivAt gaussianQ (-gaussianPDFReal 0 1 x) x :=
  (hasStrictDerivAt_gaussianQ x).hasDerivAt

/-- Pointwise `deriv` formula for `ProbabilityTheory.gaussianQ`. -/
@[simp]
theorem deriv_gaussianQ (x : ℝ) :
    deriv gaussianQ x = -gaussianPDFReal 0 1 x :=
  (hasDerivAt_gaussianQ x).deriv

/-- `ProbabilityTheory.gaussianQ` is differentiable on $\mathbb{R}$. -/
theorem differentiable_gaussianQ : Differentiable ℝ gaussianQ :=
  fun x ↦ (hasDerivAt_gaussianQ x).differentiableAt

/-- `ProbabilityTheory.gaussianQ` is smooth ($C^n$ for every $n \in \mathbb{N}_\infty$, in
particular $C^1$ and $C^\infty$) on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_gaussianQ {n : ℕ∞} : ContDiff ℝ n gaussianQ := by
  rw [funext gaussianQ_eq_one_sub_cdf]
  exact contDiff_const.sub (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero)

/-- `ProbabilityTheory.gaussianQ` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_gaussianQ : Continuous gaussianQ :=
  differentiable_gaussianQ.continuous

/-- The standard Gaussian tail function is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_gaussianQ : StrictAnti gaussianQ := fun x y hxy ↦ by
  rw [gaussianQ_eq_one_sub_cdf, gaussianQ_eq_one_sub_cdf]
  linarith [TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hxy]

/-- The standard Gaussian tail function is antitone on $\mathbb{R}$. -/
theorem antitone_gaussianQ : Antitone gaussianQ :=
  strictAnti_gaussianQ.antitone

/-- The standard Gaussian tail function tends to $0$ as $x \to +\infty$. -/
theorem tendsto_gaussianQ_atTop : Filter.Tendsto gaussianQ Filter.atTop (nhds 0) := by
  have h : Tendsto (fun x ↦ 1 - cdf (gaussianReal 0 1) x) atTop (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub (tendsto_cdf_atTop (gaussianReal 0 1))
  rw [sub_self] at h
  exact h.congr fun x ↦ (gaussianQ_eq_one_sub_cdf x).symm

/-- The standard Gaussian tail function tends to $1$ as $x \to -\infty$. -/
theorem tendsto_gaussianQ_atBot : Filter.Tendsto gaussianQ Filter.atBot (nhds 1) := by
  have h : Tendsto (fun x ↦ 1 - cdf (gaussianReal 0 1) x) atBot (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_cdf_atBot (gaussianReal 0 1))
  rw [sub_zero] at h
  exact h.congr fun x ↦ (gaussianQ_eq_one_sub_cdf x).symm

/-- Value of the standard Gaussian density at the origin: $\phi(0) = (2\pi)^{-1/2}$. -/
@[simp]
theorem gaussianPDFReal_zero_one_zero :
    gaussianPDFReal 0 1 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  simp

/-- Factorization $Q(x) = R(x)\,\phi(x)$ relating the Gaussian tail function, Mills' ratio, and the
standard Gaussian density. -/
theorem gaussianQ_eq_millsRatio_mul_gaussianPDFReal (x : ℝ) :
    gaussianQ x = millsRatio x * gaussianPDFReal 0 1 x := by
  rw [millsRatio_def, div_mul_cancel₀ _ (gaussianPDFReal_pos 0 1 x one_ne_zero).ne']

/-- Mills' ratio is strictly positive at every real point. -/
theorem millsRatio_pos (x : ℝ) : 0 < millsRatio x := by
  rw [millsRatio_def]
  exact div_pos (gaussianQ_pos x) (gaussianPDFReal_pos 0 1 x one_ne_zero)

/-- Mills' ratio is nonnegative at every real point. -/
theorem millsRatio_nonneg (x : ℝ) : 0 ≤ millsRatio x :=
  (millsRatio_pos x).le

/-- Mills' ratio is nowhere zero on $\mathbb{R}$. -/
theorem millsRatio_ne_zero (x : ℝ) : millsRatio x ≠ 0 :=
  (millsRatio_pos x).ne'

/-- Value of Mills' ratio at the origin: $R(0) = \sqrt{\pi / 2}$. -/
@[simp, grind =]
theorem millsRatio_zero : millsRatio 0 = Real.sqrt (Real.pi / 2) := by
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [millsRatio_def, gaussianQ_zero, gaussianPDFReal_zero_one_zero,
    Real.sqrt_mul zero_le_two, Real.sqrt_div Real.pi_pos.le,
    div_inv_eq_mul, eq_div_iff hs2_ne]
  linear_combination (1 / 2) * Real.sqrt Real.pi * Real.sq_sqrt zero_le_two

/-- Ratio of the standard Gaussian density to the Gaussian tail at the origin:
$\phi(0) / Q(0) = \sqrt{2 / \pi}$. -/
theorem gaussianPDFReal_zero_div_gaussianQ_zero :
    gaussianPDFReal 0 1 0 / gaussianQ 0 = Real.sqrt (2 / Real.pi) := by
  rw [← inv_div, ← millsRatio_def, millsRatio_zero, ← Real.sqrt_inv, inv_div]

/-- Differential equation for Mills' ratio: $R'(x) = x\,R(x) - 1$ for every $x \in \mathbb{R}$. -/
theorem hasDerivAt_millsRatio (x : ℝ) :
    HasDerivAt millsRatio (x * millsRatio x - 1) x := by
  have hφ : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  rw [funext millsRatio_def]
  refine ((hasDerivAt_gaussianQ x).fun_div
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x) hφ).congr_deriv ?_
  simp only [sub_zero, NNReal.coe_one, div_one]
  rw [div_eq_iff (pow_ne_zero 2 hφ),
    show (x * (gaussianQ x / gaussianPDFReal 0 1 x) - 1) * gaussianPDFReal 0 1 x ^ 2 =
      x * (gaussianQ x / gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 x) *
        gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 x ^ 2 by ring,
    div_mul_cancel₀ _ hφ]
  ring

/-- Pointwise `deriv` formula for `ProbabilityTheory.millsRatio`. -/
@[simp]
theorem deriv_millsRatio (x : ℝ) :
    deriv millsRatio x = x * millsRatio x - 1 :=
  (hasDerivAt_millsRatio x).deriv

/-- `ProbabilityTheory.millsRatio` is differentiable on $\mathbb{R}$. -/
theorem differentiable_millsRatio : Differentiable ℝ millsRatio :=
  fun x ↦ (hasDerivAt_millsRatio x).differentiableAt

/-- `ProbabilityTheory.millsRatio` is smooth ($C^n$ for every $n \in \mathbb{N}_\infty$, in
particular $C^1$ and $C^\infty$) on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_millsRatio {n : ℕ∞} : ContDiff ℝ n millsRatio := by
  rw [funext millsRatio_def]
  exact contDiff_gaussianQ.div (TauCeti.Probability.contDiff_gaussianPDFReal 0 1)
    fun x ↦ (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'

/-- `ProbabilityTheory.millsRatio` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_millsRatio : Continuous millsRatio :=
  differentiable_millsRatio.continuous

/-! ### Gordon, Birnbaum, and Sampford inequalities -/

private lemma sqrt_two_pi_mul_sqrt_eight_div_pi :
    Real.sqrt (2 * Real.pi) * Real.sqrt (8 / Real.pi) = 4 := by
  rw [← Real.sqrt_mul (by positivity),
    show 2 * Real.pi * (8 / Real.pi) = (4 : ℝ) ^ 2 by
      field_simp [Real.pi_pos.ne']
      ring,
    Real.sqrt_sq (by norm_num)]

private lemma komatsu_diff_eq {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (2 / c) * (Real.sqrt (t ^ 2 + c) - t) * gaussianPDFReal 0 1 t - gaussianQ t =
      2 * gaussianPDFReal 0 1 t / (t + Real.sqrt (t ^ 2 + c)) - gaussianQ t := by
  have hts : 0 < t + Real.sqrt (t ^ 2 + c) :=
    neg_lt_iff_pos_add'.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
  have hrat : (2 / c) * (Real.sqrt (t ^ 2 + c) - t) = 2 / (t + Real.sqrt (t ^ 2 + c)) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff hc.ne' hts.ne']
    linear_combination 2 * Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + c)
  rw [hrat, div_mul_eq_mul_div]

private lemma hasDerivAt_komatsu_diff {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt
      (fun u ↦ (2 / c) * (Real.sqrt (u ^ 2 + c) - u) * gaussianPDFReal 0 1 u - gaussianQ u)
      ((t ^ 2 + c - 2 - t * Real.sqrt (t ^ 2 + c)) /
        (Real.sqrt (t ^ 2 + c) * (t + Real.sqrt (t ^ 2 + c))) *
        gaussianPDFReal 0 1 t) t := by
  set s : ℝ := Real.sqrt (t ^ 2 + c)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hts_pos : 0 < t + s :=
    neg_lt_iff_pos_add'.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
  have hs_sq : s ^ 2 = t ^ 2 + c := Real.sq_sqrt (by positivity)
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 + c) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const c
  have hs_d : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 + c)) (t / s) t :=
    (h1.sqrt (by positivity)).congr_deriv
      (by rw [div_eq_div_iff (mul_ne_zero two_ne_zero hs_pos.ne') hs_pos.ne']; ring)
  have hrad_d : HasDerivAt (fun u : ℝ ↦ (2 / c) * (Real.sqrt (u ^ 2 + c) - u))
      ((2 / c) * (t / s - 1)) t :=
    (hs_d.fun_sub (hasDerivAt_id' t)).const_mul (2 / c)
  refine ((hrad_d.fun_mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t)).fun_sub
    (hasDerivAt_gaussianQ t)).congr_deriv ?_
  simp only [sub_zero, NNReal.coe_one, div_one]
  set φ : ℝ := gaussianPDFReal 0 1 t
  have hdiff1 : (t - s) * (t + s) = -c := by linear_combination -hs_sq
  have hdiff2 : (s - t) * (t + s) = c := by linear_combination hs_sq
  have hst : s * (t + s) = t * s + t ^ 2 + c := by linear_combination hs_sq
  change (2 / c) * (t / s - 1) * φ + (2 / c) * (s - t) * (-t * φ) - -φ =
      (t ^ 2 + c - 2 - t * s) / (s * (t + s)) * φ
  rw [show (2 / c) * (t / s - 1) * φ + (2 / c) * (s - t) * (-t * φ) - -φ =
      ((2 / c) * (t / s - 1) - (2 / c) * (s - t) * t + 1) * φ by ring]
  congr 1
  rw [eq_div_iff (mul_ne_zero hs_pos.ne' hts_pos.ne'),
    show ((2 / c) * (t / s - 1) - (2 / c) * (s - t) * t + 1) * (s * (t + s)) =
      (2 / c) * ((t / s * s - s) * (t + s) - (s - t) * (t + s) * t * s) +
        s * (t + s) by ring,
    div_mul_cancel₀ t hs_pos.ne', hdiff1, hdiff2, hst,
    show (2 / c) * (-c - c * t * s) = (2 / c * c) * (-1 - t * s) by ring,
    div_mul_cancel₀ 2 hc.ne']
  ring

private lemma tendsto_komatsu_diff_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun t ↦ (2 / c) * (Real.sqrt (t ^ 2 + c) - t) * gaussianPDFReal 0 1 t - gaussianQ t)
      atTop (𝓝 0) := by
  have hden : Tendsto (fun t : ℝ ↦ t + Real.sqrt (t ^ 2 + c)) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ le_add_of_nonneg_right (Real.sqrt_nonneg (t ^ 2 + c))) tendsto_id
  have hmaj : Tendsto (fun t : ℝ ↦ 2 * (Real.sqrt (2 * Real.pi))⁻¹ /
      (t + Real.sqrt (t ^ 2 + c))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hterm1 : Tendsto (fun t : ℝ ↦ 2 * gaussianPDFReal 0 1 t / (t + Real.sqrt (t ^ 2 + c)))
      atTop (𝓝 0) := by
    have hts (t : ℝ) : 0 < t + Real.sqrt (t ^ 2 + c) :=
      neg_lt_iff_pos_add'.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
    refine squeeze_zero (fun t ↦ ?_) (fun t ↦ ?_) hmaj
    · exact div_nonneg (mul_nonneg zero_le_two (gaussianPDFReal_nonneg 0 1 t)) (hts t).le
    · refine div_le_div_of_nonneg_right ?_ (hts t).le
      rw [gaussianPDFReal_zero_one_eq]
      have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      have hsp : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
      nlinarith
  have hsub := hterm1.sub tendsto_gaussianQ_atTop
  rw [sub_zero] at hsub
  exact hsub.congr fun t ↦ (komatsu_diff_eq hc t).symm


/-- At the origin $x = 0$, the Komatsu–Mitrinović–Borjesson–Sundberg upper bound for
`ProbabilityTheory.gaussianQ` holds with equality. -/
theorem gaussianQ_zero_eq_mitrinovic_zero :
    gaussianQ 0 = 2 * gaussianPDFReal 0 1 0 / (0 + Real.sqrt ((0 : ℝ) ^ 2 + 8 / Real.pi)) := by
  symm
  rw [zero_pow two_ne_zero, zero_add, zero_add, gaussianPDFReal_zero_one_zero, gaussianQ_zero]
  have hc_pos : (0 : ℝ) < 8 / Real.pi := by positivity
  have hs8 : Real.sqrt (8 / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
  have hs2p : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [div_eq_div_iff hs8 two_ne_zero,
    show 2 * (Real.sqrt (2 * Real.pi))⁻¹ * 2 = 4 * (Real.sqrt (2 * Real.pi))⁻¹ by ring,
    ← sqrt_two_pi_mul_sqrt_eight_div_pi,
    show Real.sqrt (2 * Real.pi) * Real.sqrt (8 / Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹ =
      (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) * Real.sqrt (8 / Real.pi) by ring,
    mul_inv_cancel₀ hs2p]

/-- At the origin $x = 0$, the Komatsu–Mitrinović–Borjesson–Sundberg upper bound for
`ProbabilityTheory.millsRatio` holds with equality. -/
theorem millsRatio_zero_eq_mitrinovic_zero :
    millsRatio 0 = 2 / (0 + Real.sqrt ((0 : ℝ) ^ 2 + 8 / Real.pi)) := by
  have hφ : gaussianPDFReal 0 1 0 ≠ 0 := (gaussianPDFReal_pos 0 1 0 one_ne_zero).ne'
  rw [millsRatio_def, div_eq_iff hφ, div_mul_eq_mul_div]
  exact gaussianQ_zero_eq_mitrinovic_zero

private lemma gaussianQ_lt_mitrinovic_aux {x : ℝ} (hx : 0 < x) :
    gaussianQ x < 2 * gaussianPDFReal 0 1 x / (x + Real.sqrt (x ^ 2 + 8 / Real.pi)) := by
  set c : ℝ := 8 / Real.pi
  have hc_pos : 0 < c := by positivity
  have hc_gt2 : 2 < c := (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have hc_lt4 : c < 4 := (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  set x₀ : ℝ := (c - 2) / Real.sqrt (4 - c)
  have hx₀_pos : 0 < x₀ :=
    div_pos (sub_pos.mpr hc_gt2) (Real.sqrt_pos.mpr (sub_pos.mpr hc_lt4))
  let M : ℝ → ℝ := fun t ↦
    (2 / c) * (Real.sqrt (t ^ 2 + c) - t) * gaussianPDFReal 0 1 t - gaussianQ t
  have hM_eq : ∀ t : ℝ,
      M t = 2 * gaussianPDFReal 0 1 t / (t + Real.sqrt (t ^ 2 + c)) - gaussianQ t :=
    komatsu_diff_eq hc_pos
  have hM0 : M 0 = 0 := by
    rw [hM_eq 0, ← gaussianQ_zero_eq_mitrinovic_zero, sub_self]
  have hM_deriv := hasDerivAt_komatsu_diff hc_pos
  have hsq_diff : ∀ t : ℝ,
      (t ^ 2 + c - 2) ^ 2 - (t * Real.sqrt (t ^ 2 + c)) ^ 2 = (4 - c) * (x₀ ^ 2 - t ^ 2) := by
    intro t
    have h4c : 0 < 4 - c := sub_pos.mpr hc_lt4
    dsimp only [x₀]
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt h4c.le,
      show (4 - c) * ((c - 2) ^ 2 / (4 - c) - t ^ 2) =
        ((c - 2) ^ 2 / (4 - c) * (4 - c)) - (4 - c) * t ^ 2 by ring,
      div_mul_cancel₀ _ h4c.ne']
    ring
  have hM_cont : Continuous M := Differentiable.continuous fun t ↦ (hM_deriv t).differentiableAt
  have hmono_left : StrictMonoOn M (Set.Icc 0 x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x₀) hM_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at ht
    rw [(hM_deriv t).deriv]
    have hs_pos : 0 < Real.sqrt (t ^ 2 + c) := Real.sqrt_pos.mpr (by positivity)
    have hts_pos : 0 < t + Real.sqrt (t ^ 2 + c) :=
      neg_lt_iff_pos_add'.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
    have hφ_pos : 0 < gaussianPDFReal 0 1 t := gaussianPDFReal_pos 0 1 t one_ne_zero
    have ht2 : t ^ 2 < x₀ ^ 2 := by nlinarith [ht.1, ht.2, hx₀_pos]
    have h1 : (t * Real.sqrt (t ^ 2 + c)) ^ 2 < (t ^ 2 + c - 2) ^ 2 := by
      nlinarith [hsq_diff t, sub_pos.mpr hc_lt4, sub_pos.mpr ht2]
    have hnum_pos : 0 < t ^ 2 + c - 2 - t * Real.sqrt (t ^ 2 + c) := by
      nlinarith [mul_nonneg ht.1.le hs_pos.le, (by linarith [sq_nonneg t] : 0 < t ^ 2 + c - 2)]
    positivity
  have hanti_right : StrictMonoOn (fun t ↦ -M t) (Set.Ici x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x₀) hM_cont.neg.continuousOn fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [((hM_deriv t).fun_neg).deriv]
    have hs_pos : 0 < Real.sqrt (t ^ 2 + c) := Real.sqrt_pos.mpr (by positivity)
    have hts_pos : 0 < t + Real.sqrt (t ^ 2 + c) :=
      neg_lt_iff_pos_add'.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
    have hφ_pos : 0 < gaussianPDFReal 0 1 t := gaussianPDFReal_pos 0 1 t one_ne_zero
    have ht2 : x₀ ^ 2 < t ^ 2 := by nlinarith [ht, hx₀_pos]
    have h1 : (t ^ 2 + c - 2) ^ 2 < (t * Real.sqrt (t ^ 2 + c)) ^ 2 := by
      nlinarith [hsq_diff t, sub_pos.mpr hc_lt4, sub_pos.mpr ht2]
    have hnum_neg : t ^ 2 + c - 2 - t * Real.sqrt (t ^ 2 + c) < 0 := by
      nlinarith [mul_nonneg (hx₀_pos.trans ht).le hs_pos.le,
        (by linarith [sq_nonneg t] : 0 < t ^ 2 + c - 2)]
    have hquot_neg : (t ^ 2 + c - 2 - t * Real.sqrt (t ^ 2 + c)) /
        (Real.sqrt (t ^ 2 + c) * (t + Real.sqrt (t ^ 2 + c))) *
        gaussianPDFReal 0 1 t < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum_neg (by positivity)) hφ_pos
    exact neg_pos.mpr hquot_neg
  have hMx_pos : 0 < M x := by
    rcases le_total x x₀ with hxx₀ | hx₀x
    · rw [← hM0]
      exact hmono_left ⟨le_rfl, hx₀_pos.le⟩ ⟨hx.le, hxx₀⟩ hx
    · have hx1_mem : x + 1 ∈ Set.Ici x₀ := hx₀x.trans (lt_add_one x).le
      have hlt := hanti_right hx₀x hx1_mem (lt_add_one x)
      have hneg_tendsto : Tendsto (fun t ↦ -M t) atTop (𝓝 0) := by
        simpa only [neg_zero] using (tendsto_komatsu_diff_atTop hc_pos).neg
      have hle_zero : -M (x + 1) ≤ 0 :=
        ge_of_tendsto hneg_tendsto (eventually_atTop.mpr ⟨x + 1, fun y hy ↦
          hanti_right.monotoneOn hx1_mem (hx1_mem.trans hy) hy⟩)
      linarith
  rw [hM_eq x] at hMx_pos
  exact sub_pos.mp hMx_pos

private lemma gaussianQ_le_mitrinovic_aux {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x ≤ 2 * gaussianPDFReal 0 1 x / (x + Real.sqrt (x ^ 2 + 8 / Real.pi)) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact gaussianQ_zero_eq_mitrinovic_zero.le
  · exact (gaussianQ_lt_mitrinovic_aux hx_pos).le


/-- Rationalization identity $(\sqrt{x^2 + 4} - x) / 2 = 2 / (\sqrt{x^2 + 4} + x)$ for Birnbaum's
lower bound across all $x \in \mathbb{R}$. -/
theorem birnbaum_eq_two_div (x : ℝ) :
    (Real.sqrt (x ^ 2 + 4) - x) / 2 = 2 / (Real.sqrt (x ^ 2 + 4) + x) := by
  have hpos : 0 < Real.sqrt (x ^ 2 + 4) + x :=
    neg_lt_iff_pos_add.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
  rw [div_eq_div_iff two_ne_zero hpos.ne']
  linear_combination Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + 4)

private lemma two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ_aux (x : ℝ) :
    2 * gaussianPDFReal 0 1 x / (Real.sqrt (x ^ 2 + 4) + x) < gaussianQ x := by
  let B : ℝ → ℝ := fun t ↦
    (2 / 4) * (Real.sqrt (t ^ 2 + 4) - t) * gaussianPDFReal 0 1 t - gaussianQ t
  have hc4 : (0 : ℝ) < 4 := by norm_num
  have hderiv := hasDerivAt_komatsu_diff hc4
  have hmono : StrictMono B := by
    refine strictMono_of_hasDerivAt_pos hderiv fun t ↦ ?_
    have hs_pos : 0 < Real.sqrt (t ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have hts_pos : 0 < t + Real.sqrt (t ^ 2 + 4) :=
      neg_lt_iff_pos_add'.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
    have hφ_pos : 0 < gaussianPDFReal 0 1 t := gaussianPDFReal_pos 0 1 t one_ne_zero
    have hsq : (t * Real.sqrt (t ^ 2 + 4)) ^ 2 < (t ^ 2 + 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    have hnum_pos : 0 < t ^ 2 + 4 - 2 - t * Real.sqrt (t ^ 2 + 4) := by
      have habs : |t * Real.sqrt (t ^ 2 + 4)| < |t ^ 2 + 2| := sq_lt_sq.mp hsq
      rw [abs_of_pos (by positivity : 0 < t ^ 2 + 2)] at habs
      linarith [le_abs_self (t * Real.sqrt (t ^ 2 + 4))]
    positivity
  have hle_zero : B (x + 1) ≤ 0 :=
    ge_of_tendsto (tendsto_komatsu_diff_atTop hc4)
      (eventually_atTop.mpr ⟨x + 1, fun y hy ↦ hmono.monotone hy⟩)
  have hBx : B x < 0 := (hmono (lt_add_one x)).trans_le hle_zero
  dsimp only [B] at hBx
  rw [komatsu_diff_eq hc4 x, add_comm x (Real.sqrt (x ^ 2 + 4))] at hBx
  exact sub_neg.mp hBx

/-- **Gordon's upper bound (tail-density form)**: for every $x \in \mathbb{R}$,
$x\,Q(x) < \phi(x)$. -/
theorem mul_gaussianQ_lt_gaussianPDFReal (x : ℝ) :
    x * gaussianQ x < gaussianPDFReal 0 1 x := by
  rcases le_or_gt x 0 with hx | hx
  · exact (mul_nonpos_of_nonpos_of_nonneg hx (gaussianQ_nonneg x)).trans_lt
      (gaussianPDFReal_pos 0 1 x one_ne_zero)
  · set s : ℝ := Real.sqrt (x ^ 2 + 8 / Real.pi)
    have hxs : x < s := by
      dsimp only [s]
      rw [Real.lt_sqrt hx.le]
      linarith [div_pos (by norm_num : (0 : ℝ) < 8) Real.pi_pos]
    have hden : 0 < x + s := by linarith
    have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
    calc
      x * gaussianQ x ≤ x * (2 * gaussianPDFReal 0 1 x / (x + s)) :=
        mul_le_mul_of_nonneg_left (gaussianQ_le_mitrinovic_aux hx.le) hx.le
      _ = 2 * x * gaussianPDFReal 0 1 x / (x + s) := by ring
      _ < gaussianPDFReal 0 1 x := (div_lt_iff₀ hden).mpr (by nlinarith)

/-- **Gordon's upper bound (product form)**: for every $x \in \mathbb{R}$, $x\,R(x) < 1$. -/
theorem mul_millsRatio_lt_one (x : ℝ) : x * millsRatio x < 1 := by
  have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  rw [millsRatio_def, ← mul_div_assoc, div_lt_iff₀ hφ, one_mul]
  exact mul_gaussianQ_lt_gaussianPDFReal x

/-- **Gordon's upper bound for Mills' ratio**: for every $x > 0$, $R(x) < x^{-1}$. -/
theorem millsRatio_lt_inv {x : ℝ} (hx : 0 < x) : millsRatio x < x⁻¹ := by
  rw [← one_div, lt_div_iff₀ hx, mul_comm]
  exact mul_millsRatio_lt_one x

/-- Mills' ratio is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_millsRatio : StrictAnti millsRatio := by
  have hmono : StrictMono (fun x ↦ -millsRatio x) :=
    strictMono_of_hasDerivAt_pos (fun x ↦ (hasDerivAt_millsRatio x).fun_neg) fun x ↦
      neg_pos.mpr (sub_neg.mpr (mul_millsRatio_lt_one x))
  intro x y hxy
  exact neg_lt_neg_iff.mp (hmono hxy)

/-- Mills' ratio is antitone on $\mathbb{R}$. -/
theorem antitone_millsRatio : Antitone millsRatio :=
  strictAnti_millsRatio.antitone

/-- **Birnbaum's strict lower bound for Mills' ratio**: for every $x \in \mathbb{R}$,
$(\sqrt{x^2 + 4} - x) / 2 < R(x)$. -/
theorem birnbaum_lt_millsRatio (x : ℝ) :
    (Real.sqrt (x ^ 2 + 4) - x) / 2 < millsRatio x := by
  have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  rw [birnbaum_eq_two_div, millsRatio_def, lt_div_iff₀ hφ, div_mul_eq_mul_div]
  exact two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ_aux x

/-- **Birnbaum's rationalized lower bound for Mills' ratio**: for every $x \in \mathbb{R}$,
$2 / (\sqrt{x^2 + 4} + x) < R(x)$. -/
theorem two_div_sqrt_add_lt_millsRatio (x : ℝ) :
    2 / (Real.sqrt (x ^ 2 + 4) + x) < millsRatio x := by
  rw [← birnbaum_eq_two_div]
  exact birnbaum_lt_millsRatio x

/-- **Birnbaum–Komatsu strict lower bound for the Gaussian tail**: for every $x \in \mathbb{R}$,
$2\phi(x) / (\sqrt{x^2 + 4} + x) < Q(x)$. -/
theorem two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (x : ℝ) :
    2 * gaussianPDFReal 0 1 x / (Real.sqrt (x ^ 2 + 4) + x) < gaussianQ x :=
  two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ_aux x

/-- **Gordon's rational lower bound for Mills' ratio**: for every $x \in \mathbb{R}$,
$x / (x^2 + 1) < R(x)$. -/
theorem div_add_one_lt_millsRatio (x : ℝ) :
    x / (x ^ 2 + 1) < millsRatio x := by
  have hden : 0 < Real.sqrt (x ^ 2 + 4) + x :=
    neg_lt_iff_pos_add.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
  have hsq : (x ^ 2 + 2) ^ 2 - (x * Real.sqrt (x ^ 2 + 4)) ^ 2 = 4 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hmul : x * Real.sqrt (x ^ 2 + 4) ≤ x ^ 2 + 2 := by
    nlinarith [(by positivity : 0 ≤ x ^ 2 + 2)]
  have hle : x / (x ^ 2 + 1) ≤ 2 / (Real.sqrt (x ^ 2 + 4) + x) :=
    (div_le_div_iff₀ (by positivity) hden).mpr (by linarith)
  exact hle.trans_lt (two_div_sqrt_add_lt_millsRatio x)

/-- Asymptotic equivalence $x\,R(x) \to 1$ as $x \to +\infty$. -/
theorem tendsto_mul_millsRatio_atTop :
    Filter.Tendsto (fun x ↦ x * millsRatio x) Filter.atTop (nhds 1) := by
  have hden : Tendsto (fun x : ℝ ↦ x ^ 2 + 1) atTop atTop :=
    tendsto_atTop_mono (fun x ↦ by dsimp only [id]; nlinarith [sq_nonneg (x - 1 / 2)]) tendsto_id
  have hmaj : Tendsto (fun x : ℝ ↦ 1 / (x ^ 2 + 1)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
  have hdiff : Tendsto (fun x ↦ 1 - x * millsRatio x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hlt1 : 0 < 1 - x * millsRatio x := sub_pos.mpr (mul_millsRatio_lt_one x)
    have hlb : x ^ 2 / (x ^ 2 + 1) ≤ x * millsRatio x := by
      have h := mul_le_mul_of_nonneg_left (div_add_one_lt_millsRatio x).le hx
      rwa [← mul_div_assoc, ← sq] at h
    have hone : 1 - x ^ 2 / (x ^ 2 + 1) = 1 / (x ^ 2 + 1) := by
      have hx1 : x ^ 2 + 1 ≠ 0 := by positivity
      rw [eq_div_iff hx1, sub_mul, one_mul, div_mul_cancel₀ _ hx1]
      ring
    rw [Real.norm_of_nonneg hlt1.le]
    linarith
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff
  rw [sub_zero] at h
  exact h.congr fun x ↦ sub_sub_cancel 1 (x * millsRatio x)

/-- **Sampford's strict quadratic inequality**: for every $x \in \mathbb{R}$,
$0 < Q(x)^2 + x\,Q(x)\,\phi(x) - \phi(x)^2$. -/
theorem sampford_strict_inequality (x : ℝ) :
    0 < gaussianQ x ^ 2 + gaussianQ x * gaussianPDFReal 0 1 x * x -
      gaussianPDFReal 0 1 x ^ 2 := by
  have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hb : (Real.sqrt (x ^ 2 + 4) - x) / 2 * gaussianPDFReal 0 1 x < gaussianQ x := by
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
    exact mul_lt_mul_of_pos_right (birnbaum_lt_millsRatio x) hφ
  set A : ℝ := Real.sqrt (x ^ 2 + 4) / 2 * gaussianPDFReal 0 1 x
  set B : ℝ := gaussianQ x + x / 2 * gaussianPDFReal 0 1 x
  have hA_pos : 0 < A := by positivity
  have hAB : A < B := by dsimp only [A, B]; linarith
  have hsq_lt : 0 < B ^ 2 - A ^ 2 := by
    rw [show B ^ 2 - A ^ 2 = (B - A) * (B + A) by ring]
    exact mul_pos (sub_pos.mpr hAB) (by linarith)
  have hident : B ^ 2 - A ^ 2 =
      gaussianQ x ^ 2 + gaussianQ x * gaussianPDFReal 0 1 x * x -
        gaussianPDFReal 0 1 x ^ 2 := by
    dsimp only [A, B]
    linear_combination -(1 / 4) * gaussianPDFReal 0 1 x ^ 2 *
      Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + 4)
  rwa [hident] at hsq_lt

/-- **Sampford's quadratic inequality**: for every $x \in \mathbb{R}$,
$0 \le Q(x)^2 + x\,Q(x)\,\phi(x) - \phi(x)^2$. -/
theorem sampford_inequality (x : ℝ) :
    0 ≤ gaussianQ x ^ 2 + gaussianQ x * gaussianPDFReal 0 1 x * x -
      gaussianPDFReal 0 1 x ^ 2 :=
  (sampford_strict_inequality x).le

/-- Strict negativity $\phi(x)\,Q(x)\,x - \phi(x)^2 < 0$ for every $x \in \mathbb{R}$. -/
theorem gaussianPDFReal_mul_gaussianQ_mul_sub_sq_lt_zero (x : ℝ) :
    gaussianPDFReal 0 1 x * gaussianQ x * x - gaussianPDFReal 0 1 x ^ 2 < 0 := by
  have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hg := mul_gaussianQ_lt_gaussianPDFReal x
  rw [show gaussianPDFReal 0 1 x * gaussianQ x * x - gaussianPDFReal 0 1 x ^ 2 =
    gaussianPDFReal 0 1 x * (x * gaussianQ x - gaussianPDFReal 0 1 x) by ring]
  exact mul_neg_of_pos_of_neg hφ (sub_neg.mpr hg)

/-! ### Komatsu–Mitrinović–Borjesson–Sundberg upper bounds -/

/-- **Komatsu–Mitrinović–Borjesson–Sundberg upper bound for the Gaussian tail**: for every
$x \ge 0$, $Q(x) \le 2\phi(x) / (x + \sqrt{x^2 + 8 / \pi})$. -/
theorem gaussianQ_le_mitrinovic {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x ≤ 2 * gaussianPDFReal 0 1 x / (x + Real.sqrt (x ^ 2 + 8 / Real.pi)) :=
  gaussianQ_le_mitrinovic_aux hx

/-- **Komatsu–Mitrinović–Borjesson–Sundberg upper bound for Mills' ratio**: for every $x \ge 0$,
$R(x) \le 2 / (x + \sqrt{x^2 + 8 / \pi})$. -/
theorem millsRatio_le_mitrinovic {x : ℝ} (hx : 0 ≤ x) :
    millsRatio x ≤ 2 / (x + Real.sqrt (x ^ 2 + 8 / Real.pi)) := by
  have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  rw [millsRatio_def, div_le_iff₀ hφ, div_mul_eq_mul_div]
  exact gaussianQ_le_mitrinovic hx

/-- **Strict Komatsu–Mitrinović–Borjesson–Sundberg upper bound for the Gaussian tail**: for every
$x > 0$, $Q(x) < 2\phi(x) / (x + \sqrt{x^2 + 8 / \pi})$. -/
theorem gaussianQ_lt_mitrinovic {x : ℝ} (hx : 0 < x) :
    gaussianQ x < 2 * gaussianPDFReal 0 1 x / (x + Real.sqrt (x ^ 2 + 8 / Real.pi)) :=
  gaussianQ_lt_mitrinovic_aux hx

/-- **Strict Komatsu–Mitrinović–Borjesson–Sundberg upper bound for Mills' ratio**: for every
$x > 0$, $R(x) < 2 / (x + \sqrt{x^2 + 8 / \pi})$. -/
theorem millsRatio_lt_mitrinovic {x : ℝ} (hx : 0 < x) :
    millsRatio x < 2 / (x + Real.sqrt (x ^ 2 + 8 / Real.pi)) := by
  have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  rw [millsRatio_def, div_lt_iff₀ hφ, div_mul_eq_mul_div]
  exact gaussianQ_lt_mitrinovic hx

/-! ### Chernoff upper bound and negative-axis sharpness -/

/-- **Chernoff's strict upper bound for the Gaussian tail**: for every $x > 0$,
$Q(x) < \frac{1}{2}\,e^{-x^2/2}$. -/
theorem gaussianQ_lt_half_mul_exp_neg_sq_div_two {x : ℝ} (hx : 0 < x) :
    gaussianQ x < (1 / 2) * Real.exp (-x ^ 2 / 2) := by
  have hden : 0 < x + Real.sqrt (x ^ 2 + 8 / Real.pi) :=
    neg_lt_iff_pos_add'.mp <| Real.lt_sqrt_of_sq_lt <| by
      rw [neg_sq, lt_add_iff_pos_right]; positivity
  have hrad_le : Real.sqrt (8 / Real.pi) ≤ Real.sqrt (x ^ 2 + 8 / Real.pi) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
  have hlt_four : 4 < Real.sqrt (2 * Real.pi) * (x + Real.sqrt (x ^ 2 + 8 / Real.pi)) := by
    have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    calc
      (4 : ℝ) = Real.sqrt (2 * Real.pi) * Real.sqrt (8 / Real.pi) :=
        sqrt_two_pi_mul_sqrt_eight_div_pi.symm
      _ < Real.sqrt (2 * Real.pi) * (x + Real.sqrt (x ^ 2 + 8 / Real.pi)) :=
        mul_lt_mul_of_pos_left (by linarith) hsp
  have hsp_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hinv_lt : 2 * (Real.sqrt (2 * Real.pi))⁻¹ <
      (1 / 2) * (x + Real.sqrt (x ^ 2 + 8 / Real.pi)) := by
    have hmul : 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi) = 2 := by
      rw [mul_assoc, inv_mul_cancel₀ hsp_pos.ne', mul_one]
    nlinarith
  refine (gaussianQ_le_mitrinovic hx.le).trans_lt ((div_lt_iff₀ hden).mpr ?_)
  rw [gaussianPDFReal_zero_one_eq]
  have hexp_pos : 0 < Real.exp (-x ^ 2 / 2) := Real.exp_pos _
  nlinarith

/-- **Chernoff's upper bound for the Gaussian tail**: for every $x \ge 0$,
$Q(x) \le \frac{1}{2}\,e^{-x^2/2}$. -/
theorem gaussianQ_le_half_mul_exp_neg_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x ≤ (1 / 2) * Real.exp (-x ^ 2 / 2) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · exact (gaussianQ_lt_half_mul_exp_neg_sq_div_two hx_pos).le

/-- Domain sharpness of the Mitrinović upper bound at $x = -1$: the inequality
$Q(x) \le 2\phi(x) / (x + \sqrt{x^2 + 8/\pi})$ fails at $x = -1$. -/
theorem not_gaussianQ_le_mitrinovic_neg_one :
    ¬ gaussianQ (-1) ≤
      2 * gaussianPDFReal 0 1 (-1) / (-1 + Real.sqrt ((-1 : ℝ) ^ 2 + 8 / Real.pi)) := by
  rw [not_le]
  have hexp_half : Real.exp (-1 / 2 : ℝ) ≤ 8 / 13 := by
    have hpos : (13 : ℝ) / 8 ≤ Real.exp (1 / 2 : ℝ) := by
      have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add, show (1 / 2 : ℝ) + (-1 / 2) = 0 by ring, Real.exp_zero]
    have he_nn : 0 < Real.exp (-1 / 2 : ℝ) := Real.exp_pos _
    nlinarith
  have hq1 : gaussianQ 1 ≤ 4 / 13 := by
    have hc := gaussianQ_le_half_mul_exp_neg_sq_div_two (x := 1) zero_le_one
    rw [one_pow] at hc
    linarith
  have hqm1 : 9 / 13 ≤ gaussianQ (-1) := by
    rw [gaussianQ_neg]
    linarith
  have hsp_lb : (5 : ℝ) / 2 < Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_d2])
  have hsp_inv : (Real.sqrt (2 * Real.pi))⁻¹ < 2 / 5 := by
    have hpos : 0 < Real.sqrt (2 * Real.pi) := by positivity
    have hmul : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi) = 1 :=
      inv_mul_cancel₀ hpos.ne'
    have hinv_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := inv_pos.mpr hpos
    nlinarith
  have hrad_lb : (15 : ℝ) / 8 < Real.sqrt ((-1 : ℝ) ^ 2 + 8 / Real.pi) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15 / 8)]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    have hpi : Real.pi < 63 / 20 := by linarith [Real.pi_lt_d2]
    have hdiv : (160 : ℝ) / 63 < 8 / Real.pi :=
      (lt_div_iff₀ Real.pi_pos).mpr (by linarith)
    linarith
  have hden_lb : (7 : ℝ) / 8 < -1 + Real.sqrt ((-1 : ℝ) ^ 2 + 8 / Real.pi) := by linarith
  have hpdf_ub : gaussianPDFReal 0 1 (-1) < 16 / 65 := by
    rw [gaussianPDFReal_zero_one_eq, show -(-1 : ℝ) ^ 2 / 2 = -1 / 2 by norm_num]
    have he_pos : 0 < Real.exp (-1 / 2 : ℝ) := Real.exp_pos _
    nlinarith
  have hrhs_ub :
      2 * gaussianPDFReal 0 1 (-1) / (-1 + Real.sqrt ((-1 : ℝ) ^ 2 + 8 / Real.pi)) <
        256 / 455 := by
    refine (div_lt_iff₀ (by linarith)).mpr ?_
    nlinarith
  linarith


/-- Strict reversal of the Mitrinović Gaussian tail bound at $x = -2 < 0$:
$2\phi(-2) / (-2 + \sqrt{(-2)^2 + 8/\pi}) < Q(-2)$. -/
theorem mitrinovic_lt_gaussianQ_neg_two :
    2 * gaussianPDFReal 0 1 (-2) / (-2 + Real.sqrt ((-2 : ℝ) ^ 2 + 8 / Real.pi)) <
      gaussianQ (-2) := by
  have hqm2 : 1 / 2 < gaussianQ (-2) := by
    rw [← gaussianQ_zero]
    exact strictAnti_gaussianQ (by norm_num)
  have hexp_two : Real.exp (-2 : ℝ) ≤ 1 / 5 := by
    have hpos : (5 : ℝ) ≤ Real.exp 2 := by
      have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hprod : Real.exp 2 * Real.exp (-2 : ℝ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he_pos : 0 < Real.exp (-2 : ℝ) := Real.exp_pos _
    nlinarith
  have hsp_inv : (Real.sqrt (2 * Real.pi))⁻¹ < 1 / 2 := by
    have hsp_lb : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
      rw [Real.lt_sqrt zero_le_two]
      linarith [Real.pi_gt_three]
    have hpos : 0 < Real.sqrt (2 * Real.pi) := by positivity
    have hmul : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi) = 1 :=
      inv_mul_cancel₀ hpos.ne'
    have hinv_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := inv_pos.mpr hpos
    nlinarith
  have hden_lb : (2 : ℝ) / 5 < -2 + Real.sqrt ((-2 : ℝ) ^ 2 + 8 / Real.pi) := by
    have hrad : (12 : ℝ) / 5 < Real.sqrt ((-2 : ℝ) ^ 2 + 8 / Real.pi) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12 / 5)]
      refine Real.sqrt_lt_sqrt (by norm_num) ?_
      have hdiv : (2 : ℝ) < 8 / Real.pi :=
        (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
      linarith
    linarith
  have hpdf_ub : gaussianPDFReal 0 1 (-2) < 1 / 10 := by
    rw [gaussianPDFReal_zero_one_eq, show -(-2 : ℝ) ^ 2 / 2 = -2 by norm_num]
    have he_pos : 0 < Real.exp (-2 : ℝ) := Real.exp_pos _
    nlinarith
  have hrhs_ub :
      2 * gaussianPDFReal 0 1 (-2) / (-2 + Real.sqrt ((-2 : ℝ) ^ 2 + 8 / Real.pi)) < 1 / 2 := by
    refine (div_lt_iff₀ (by linarith)).mpr ?_
    nlinarith
  exact hrhs_ub.trans hqm2

/-- Domain sharpness of the Mitrinović Gaussian tail bound at $x = -2$: the inequality
$Q(x) \le 2\phi(x) / (x + \sqrt{x^2 + 8/\pi})$ fails at $x = -2$. -/
theorem not_gaussianQ_le_mitrinovic_neg_two :
    ¬ gaussianQ (-2) ≤
      2 * gaussianPDFReal 0 1 (-2) / (-2 + Real.sqrt ((-2 : ℝ) ^ 2 + 8 / Real.pi)) :=
  not_le.mpr mitrinovic_lt_gaussianQ_neg_two

/-- Strict reversal of the Mitrinović Mills' ratio bound at $x = -2 < 0$:
$2 / (-2 + \sqrt{(-2)^2 + 8/\pi}) < R(-2)$. -/
theorem mitrinovic_lt_millsRatio_neg_two :
    2 / (-2 + Real.sqrt ((-2 : ℝ) ^ 2 + 8 / Real.pi)) < millsRatio (-2) := by
  have hφ : 0 < gaussianPDFReal 0 1 (-2) := gaussianPDFReal_pos 0 1 (-2) one_ne_zero
  rw [millsRatio_def, lt_div_iff₀ hφ, div_mul_eq_mul_div]
  exact mitrinovic_lt_gaussianQ_neg_two

/-- Domain sharpness of the Mitrinović Mills' ratio bound at $x = -2$: the inequality
$R(x) \le 2 / (x + \sqrt{x^2 + 8/\pi})$ fails at $x = -2$. -/
theorem not_millsRatio_le_mitrinovic_neg_two :
    ¬ millsRatio (-2) ≤ 2 / (-2 + Real.sqrt ((-2 : ℝ) ^ 2 + 8 / Real.pi)) :=
  not_le.mpr mitrinovic_lt_millsRatio_neg_two

/-- For every negative real argument $x < 0$, the Gaussian tail probability exceeds $1 / 2$. -/
theorem half_lt_gaussianQ_of_neg {x : ℝ} (hx : x < 0) : 1 / 2 < gaussianQ x := by
  rw [← gaussianQ_zero]
  exact strictAnti_gaussianQ hx

/-- For every real argument $x \in \mathbb{R}$, the Chernoff exponential expression satisfies
$\frac{1}{2}\,e^{-x^2/2} \le \frac{1}{2}$. -/
theorem half_mul_exp_neg_sq_div_two_le_half (x : ℝ) :
    (1 / 2) * Real.exp (-x ^ 2 / 2) ≤ 1 / 2 := by
  have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  linarith

/-- Strict reversal of Chernoff's Gaussian tail bound on $(-\infty, 0)$: for every $x < 0$,
$\frac{1}{2}\,e^{-x^2/2} < Q(x)$. -/
theorem half_mul_exp_neg_sq_div_two_lt_gaussianQ_of_neg {x : ℝ} (hx : x < 0) :
    (1 / 2) * Real.exp (-x ^ 2 / 2) < gaussianQ x :=
  (half_mul_exp_neg_sq_div_two_le_half x).trans_lt (half_lt_gaussianQ_of_neg hx)

/-- Domain sharpness of Chernoff's Gaussian tail bound: for every $x < 0$, the inequality
$Q(x) \le \frac{1}{2}\,e^{-x^2/2}$ fails. -/
theorem not_gaussianQ_le_half_mul_exp_neg_sq_div_two_of_neg {x : ℝ} (hx : x < 0) :
    ¬ gaussianQ x ≤ (1 / 2) * Real.exp (-x ^ 2 / 2) :=
  not_le.mpr (half_mul_exp_neg_sq_div_two_lt_gaussianQ_of_neg hx)

end ProbabilityTheory

end
