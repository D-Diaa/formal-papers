module

public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Analysis.Convex.Deriv

/-!
# Strict Log-Concavity and Global Quadratic-Exponential Bounds for the Gaussian Tail

This module develops the logarithmic calculus and strict log-concavity of the standard Gaussian
upper tail function `ProbabilityTheory.gaussianQ`, deduces the global Côté–Psaromiligkos–Gross
quadratic-exponential lower bound $\frac{1}{2} e^{-1/\pi} e^{-x^2} \le Q(x)$ on $\mathbb{R}$, and
proves sharpness of the quadratic exponent via the asymptotic vanishing of $R(x)$ and
$e^{x^2/2} Q(x)$ as $x \to +\infty$.

## Main declarations

- `ProbabilityTheory.logGaussianQ`, `ProbabilityTheory.logGaussianQDeriv`,
  `ProbabilityTheory.logGaussianQSecondDeriv`: the logarithmic Gaussian tail $\log Q(x)$ and its
  first two derivatives $(\log Q)'(x) = -\phi(x) / Q(x)$ and
  $(\log Q)''(x) = (\phi(x) Q(x) x - \phi(x)^2) / Q(x)^2$, with `HasDerivAt`, `deriv`, continuity,
  and origin evaluation lemmas.
- `ProbabilityTheory.neg_one_lt_logGaussianQSecondDeriv_iff`,
  `ProbabilityTheory.neg_one_le_logGaussianQSecondDeriv_iff`,
  `ProbabilityTheory.logGaussianQSecondDeriv_lt_zero_iff`,
  `ProbabilityTheory.neg_one_lt_logGaussianQSecondDeriv`,
  `ProbabilityTheory.neg_one_le_logGaussianQSecondDeriv`,
  `ProbabilityTheory.logGaussianQSecondDeriv_neg`,
  `ProbabilityTheory.strictConcaveOn_logGaussianQ`: algebraic equivalences with Sampford's and
  Gordon's inequalities, the global second-derivative enclosure $-1 < (\log Q)''(x) < 0$, and strict
  concavity of $\log Q$ on $\mathbb{R}$.
- `ProbabilityTheory.half_mul_exp_neg_inv_pi_mul_exp_neg_sq_le_gaussianQ`,
  `ProbabilityTheory.exists_pos_chernoff_lower_bound`: global quadratic-exponential lower bound
  $\frac{1}{2} e^{-1/\pi} e^{-x^2} \le Q(x)$ for all $x \in \mathbb{R}$.
- `ProbabilityTheory.tendsto_millsRatio_atTop`,
  `ProbabilityTheory.exp_mul_gaussianQ_eq_inv_sqrt_two_pi_mul_millsRatio`,
  `ProbabilityTheory.tendsto_exp_mul_gaussianQ_atTop`,
  `ProbabilityTheory.not_exists_pos_mul_exp_neg_sq_div_two_le_gaussianQ_of_nonneg`,
  `ProbabilityTheory.not_exists_pos_mul_exp_neg_sq_div_two_le_gaussianQ`: vanishing of $R(x)$ and
  $e^{x^2/2} Q(x)$ as $x \to +\infty$, and impossibility of any positive constant-prefactor lower
  bound $\alpha e^{-x^2/2} \le Q(x)$ on $[0, \infty)$ or $\mathbb{R}$.
-/

public section

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace ProbabilityTheory

/-! ### Logarithmic Gaussian tail and its first two derivatives -/

/-- Natural logarithm $\log Q(x)$ of the standard Gaussian upper tail function
`ProbabilityTheory.gaussianQ`. -/
def logGaussianQ (x : ℝ) : ℝ :=
  Real.log (gaussianQ x)

/-- Defining formula for `ProbabilityTheory.logGaussianQ`. -/
theorem logGaussianQ_def (x : ℝ) : logGaussianQ x = Real.log (gaussianQ x) := by
  rfl

/-- At the origin, `ProbabilityTheory.logGaussianQ` evaluates to $-\log 2$. -/
@[simp, grind =]
theorem logGaussianQ_zero : logGaussianQ 0 = -Real.log 2 := by
  rw [logGaussianQ_def, gaussianQ_zero, one_div, Real.log_inv]

/-- Exponentiating `ProbabilityTheory.logGaussianQ x` recovers `ProbabilityTheory.gaussianQ x` for
every $x \in \mathbb{R}$. -/
@[simp]
theorem exp_logGaussianQ (x : ℝ) : Real.exp (logGaussianQ x) = gaussianQ x := by
  rw [logGaussianQ_def, Real.exp_log (gaussianQ_pos x)]

/-- First derivative $(\log Q)'(x) = -\phi(x) / Q(x)$ of `ProbabilityTheory.logGaussianQ`, where
$\phi = \mathrm{gaussianPDFReal}\ 0\ 1$ is the standard Gaussian density. -/
def logGaussianQDeriv (x : ℝ) : ℝ :=
  -gaussianPDFReal 0 1 x / gaussianQ x

/-- Defining ratio formula for `ProbabilityTheory.logGaussianQDeriv`. -/
theorem logGaussianQDeriv_def (x : ℝ) :
    logGaussianQDeriv x = -gaussianPDFReal 0 1 x / gaussianQ x := by
  rfl

/-- At the origin, `ProbabilityTheory.logGaussianQDeriv` evaluates to $-\sqrt{2 / \pi}$. -/
@[simp, grind =]
theorem logGaussianQDeriv_zero : logGaussianQDeriv 0 = -Real.sqrt (2 / Real.pi) := by
  rw [logGaussianQDeriv_def, neg_div, gaussianPDFReal_zero_div_gaussianQ_zero]

/-- Reciprocal relation `logGaussianQDeriv x = -(millsRatio x)⁻¹` between the logarithmic Gaussian
tail derivative and Mills' ratio on $\mathbb{R}$. -/
theorem logGaussianQDeriv_eq_neg_inv_millsRatio (x : ℝ) :
    logGaussianQDeriv x = -(millsRatio x)⁻¹ := by
  rw [logGaussianQDeriv_def, millsRatio_def, inv_div, neg_div]

/-- `ProbabilityTheory.logGaussianQDeriv` is strictly negative at every $x \in \mathbb{R}$. -/
theorem logGaussianQDeriv_neg (x : ℝ) : logGaussianQDeriv x < 0 := by
  rw [logGaussianQDeriv_eq_neg_inv_millsRatio, neg_lt_zero, inv_pos]
  exact millsRatio_pos x

/-- `ProbabilityTheory.logGaussianQ` has derivative `ProbabilityTheory.logGaussianQDeriv x` at every
$x \in \mathbb{R}$. -/
theorem hasDerivAt_logGaussianQ (x : ℝ) :
    HasDerivAt logGaussianQ (logGaussianQDeriv x) x := by
  rw [funext logGaussianQ_def, logGaussianQDeriv_def]
  exact (hasDerivAt_gaussianQ x).log (gaussianQ_ne_zero x)

/-- Pointwise `deriv` formula for `ProbabilityTheory.logGaussianQ`. -/
@[simp]
theorem deriv_logGaussianQ (x : ℝ) : deriv logGaussianQ x = logGaussianQDeriv x :=
  (hasDerivAt_logGaussianQ x).deriv

/-- `ProbabilityTheory.logGaussianQ` is differentiable on $\mathbb{R}$. -/
theorem differentiable_logGaussianQ : Differentiable ℝ logGaussianQ :=
  fun x ↦ (hasDerivAt_logGaussianQ x).differentiableAt

/-- `ProbabilityTheory.logGaussianQ` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_logGaussianQ : Continuous logGaussianQ :=
  differentiable_logGaussianQ.continuous

/-- Second derivative $(\log Q)''(x) = (\phi(x) Q(x) x - \phi(x)^2) / Q(x)^2$ of
`ProbabilityTheory.logGaussianQ`. -/
def logGaussianQSecondDeriv (x : ℝ) : ℝ :=
  (gaussianPDFReal 0 1 x * gaussianQ x * x - gaussianPDFReal 0 1 x ^ 2) / gaussianQ x ^ 2

/-- Defining quotient formula for `ProbabilityTheory.logGaussianQSecondDeriv`. -/
theorem logGaussianQSecondDeriv_def (x : ℝ) :
    logGaussianQSecondDeriv x =
      (gaussianPDFReal 0 1 x * gaussianQ x * x - gaussianPDFReal 0 1 x ^ 2) / gaussianQ x ^ 2 := by
  rfl

/-- At the origin, `ProbabilityTheory.logGaussianQSecondDeriv` evaluates to $-(2 / \pi)$. -/
@[simp, grind =]
theorem logGaussianQSecondDeriv_zero : logGaussianQSecondDeriv 0 = -(2 / Real.pi) := by
  rw [logGaussianQSecondDeriv_def, mul_zero, zero_sub, neg_div, ← div_pow,
    gaussianPDFReal_zero_div_gaussianQ_zero, Real.sq_sqrt (by positivity)]

/-- `ProbabilityTheory.logGaussianQDeriv` has derivative
`ProbabilityTheory.logGaussianQSecondDeriv x` at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_logGaussianQDeriv (x : ℝ) :
    HasDerivAt logGaussianQDeriv (logGaussianQSecondDeriv x) x := by
  rw [funext logGaussianQDeriv_def, logGaussianQSecondDeriv_def]
  refine ((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).fun_neg.fun_div
    (hasDerivAt_gaussianQ x) (gaussianQ_ne_zero x)).congr_deriv ?_
  simp only [sub_zero, NNReal.coe_one, div_one]
  ring

/-- Pointwise `deriv` formula for `ProbabilityTheory.logGaussianQDeriv`. -/
@[simp]
theorem deriv_logGaussianQDeriv (x : ℝ) :
    deriv logGaussianQDeriv x = logGaussianQSecondDeriv x :=
  (hasDerivAt_logGaussianQDeriv x).deriv

/-- Iterated second-derivative formula `deriv^[2] logGaussianQ x = logGaussianQSecondDeriv x` for
all $x \in \mathbb{R}$. -/
@[simp]
theorem deriv_sq_logGaussianQ (x : ℝ) :
    deriv^[2] logGaussianQ x = logGaussianQSecondDeriv x := by
  rw [Function.iterate_succ_apply', Function.iterate_one, funext deriv_logGaussianQ,
    deriv_logGaussianQDeriv]

/-- `ProbabilityTheory.logGaussianQDeriv` is differentiable on $\mathbb{R}$. -/
theorem differentiable_logGaussianQDeriv : Differentiable ℝ logGaussianQDeriv :=
  fun x ↦ (hasDerivAt_logGaussianQDeriv x).differentiableAt

/-- `ProbabilityTheory.logGaussianQDeriv` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_logGaussianQDeriv : Continuous logGaussianQDeriv :=
  differentiable_logGaussianQDeriv.continuous

/-- `ProbabilityTheory.logGaussianQSecondDeriv` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_logGaussianQSecondDeriv : Continuous logGaussianQSecondDeriv := by
  have hφ : Continuous (gaussianPDFReal 0 1) :=
    Differentiable.continuous fun x ↦
      (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).differentiableAt
  rw [funext logGaussianQSecondDeriv_def]
  exact (((hφ.mul continuous_gaussianQ).mul continuous_id).sub (hφ.pow 2)).div
    (continuous_gaussianQ.pow 2) fun x ↦ pow_ne_zero 2 (gaussianQ_ne_zero x)

/-! ### Sampford second-derivative bounds and strict log-concavity -/

/-- Algebraic equivalence between the strict second-derivative lower bound $(\log Q)''(x) > -1$ and
Sampford's strict quadratic inequality $Q(x)^2 + Q(x)\phi(x)x - \phi(x)^2 > 0$ for any
$x \in \mathbb{R}$. -/
theorem neg_one_lt_logGaussianQSecondDeriv_iff (x : ℝ) :
    -1 < logGaussianQSecondDeriv x ↔
      0 < gaussianQ x ^ 2 + gaussianQ x * gaussianPDFReal 0 1 x * x -
        gaussianPDFReal 0 1 x ^ 2 := by
  have hq2 : 0 < gaussianQ x ^ 2 := sq_pos_of_pos (gaussianQ_pos x)
  rw [logGaussianQSecondDeriv_def, lt_div_iff₀ hq2]
  constructor <;> intro h <;> linarith

/-- Algebraic equivalence between the second-derivative lower bound $(\log Q)''(x) \ge -1$ and
Sampford's quadratic inequality $Q(x)^2 + Q(x)\phi(x)x - \phi(x)^2 \ge 0$ for any
$x \in \mathbb{R}$. -/
theorem neg_one_le_logGaussianQSecondDeriv_iff (x : ℝ) :
    -1 ≤ logGaussianQSecondDeriv x ↔
      0 ≤ gaussianQ x ^ 2 + gaussianQ x * gaussianPDFReal 0 1 x * x -
        gaussianPDFReal 0 1 x ^ 2 := by
  have hq2 : 0 < gaussianQ x ^ 2 := sq_pos_of_pos (gaussianQ_pos x)
  rw [logGaussianQSecondDeriv_def, le_div_iff₀ hq2]
  constructor <;> intro h <;> linarith

/-- Algebraic equivalence between strict negativity $(\log Q)''(x) < 0$ of the second logarithmic
derivative and $\phi(x) Q(x) x - \phi(x)^2 < 0$ for any $x \in \mathbb{R}$. -/
theorem logGaussianQSecondDeriv_lt_zero_iff (x : ℝ) :
    logGaussianQSecondDeriv x < 0 ↔
      gaussianPDFReal 0 1 x * gaussianQ x * x - gaussianPDFReal 0 1 x ^ 2 < 0 := by
  have hq2 : 0 < gaussianQ x ^ 2 := sq_pos_of_pos (gaussianQ_pos x)
  rw [logGaussianQSecondDeriv_def, div_lt_iff₀ hq2, zero_mul]

/-- Strict lower bound $-1 < (\log Q)''(x)$ on the second derivative of $\log Q$ for every
$x \in \mathbb{R}$. -/
theorem neg_one_lt_logGaussianQSecondDeriv (x : ℝ) : -1 < logGaussianQSecondDeriv x :=
  (neg_one_lt_logGaussianQSecondDeriv_iff x).mpr (sampford_strict_inequality x)

/-- Non-strict lower bound $-1 \le (\log Q)''(x)$ on the second derivative of $\log Q$ for every
$x \in \mathbb{R}$. -/
theorem neg_one_le_logGaussianQSecondDeriv (x : ℝ) : -1 ≤ logGaussianQSecondDeriv x :=
  (neg_one_lt_logGaussianQSecondDeriv x).le

/-- Strict negativity $(\log Q)''(x) < 0$ of the second derivative of $\log Q$ for every
$x \in \mathbb{R}$. -/
theorem logGaussianQSecondDeriv_neg (x : ℝ) : logGaussianQSecondDeriv x < 0 :=
  (logGaussianQSecondDeriv_lt_zero_iff x).mpr (gaussianPDFReal_mul_gaussianQ_mul_sub_sq_lt_zero x)

/-- The logarithmic Gaussian tail function $\log Q$ is strictly concave on $\mathbb{R}$. -/
theorem strictConcaveOn_logGaussianQ : StrictConcaveOn ℝ Set.univ logGaussianQ :=
  strictConcaveOn_univ_of_deriv2_neg continuous_logGaussianQ fun x ↦ by
    rw [deriv_sq_logGaussianQ]
    exact logGaussianQSecondDeriv_neg x

/-! ### Global quadratic-exponential lower bound and exponent sharpness -/

private lemma gaussianPDFReal_le_add_mul_gaussianQ {x : ℝ} (hx : 0 ≤ x) :
    gaussianPDFReal 0 1 x ≤ (x + Real.sqrt (2 / Real.pi)) * gaussianQ x := by
  have hmono : StrictMono (fun t ↦ t - gaussianPDFReal 0 1 t / gaussianQ t) := by
    refine strictMono_of_hasDerivAt_pos (fun t ↦ ?_) fun t ↦
      div_pos (sampford_strict_inequality t) (sq_pos_of_pos (gaussianQ_pos t))
    have hq_ne : gaussianQ t ≠ 0 := gaussianQ_ne_zero t
    have hq2_ne : gaussianQ t ^ 2 ≠ 0 := pow_ne_zero 2 hq_ne
    refine ((hasDerivAt_id' t).fun_sub
      ((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t).fun_div
        (hasDerivAt_gaussianQ t) hq_ne)).congr_deriv ?_
    simp only [sub_zero, NNReal.coe_one, div_one]
    rw [eq_div_iff hq2_ne, sub_mul, one_mul, div_mul_cancel₀ _ hq2_ne]
    ring
  have h0x := hmono.monotone hx
  rw [zero_sub, gaussianPDFReal_zero_div_gaussianQ_zero] at h0x
  have hdiv : gaussianPDFReal 0 1 x / gaussianQ x ≤ x + Real.sqrt (2 / Real.pi) := by linarith
  exact (div_le_iff₀ (gaussianQ_pos x)).mp hdiv

/-- **Côté–Psaromiligkos–Gross global quadratic-exponential lower bound**: for every
$x \in \mathbb{R}$, $\frac{1}{2}\,e^{-1/\pi}\,e^{-x^2} \le Q(x)$. -/
theorem half_mul_exp_neg_inv_pi_mul_exp_neg_sq_le_gaussianQ (x : ℝ) :
    (1 / 2) * Real.exp (-(1 / Real.pi)) * Real.exp (-x ^ 2) ≤ gaussianQ x := by
  rcases le_total x 0 with hx | hx
  · have hq : 1 / 2 ≤ gaussianQ x := by
      rw [← gaussianQ_zero]
      exact antitone_gaussianQ hx
    have hexp : Real.exp (-(1 / Real.pi) + -x ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpi : 0 ≤ 1 / Real.pi := by positivity
      nlinarith [sq_nonneg x]
    rw [mul_assoc, ← Real.exp_add]
    linarith
  · set c : ℝ := Real.sqrt (2 / Real.pi)
    let K : ℝ → ℝ := fun t ↦ gaussianQ t * Real.exp (t ^ 2 / 2 + c * t)
    have hK_deriv : ∀ t : ℝ, HasDerivAt K
        (((t + c) * gaussianQ t - gaussianPDFReal 0 1 t) *
          Real.exp (t ^ 2 / 2 + c * t)) t := fun t ↦ by
      have hpoly : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 + c * u) (t + c) t :=
        (((hasDerivAt_pow 2 t).div_const 2).fun_add
          ((hasDerivAt_id' t).const_mul c)).congr_deriv (by ring)
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (u ^ 2 / 2 + c * u))
          ((t + c) * Real.exp (t ^ 2 / 2 + c * t)) t :=
        hpoly.exp.congr_deriv (by ring)
      exact ((hasDerivAt_gaussianQ t).fun_mul hexp).congr_deriv (by ring)
    have hK_diff : Differentiable ℝ K := fun t ↦ (hK_deriv t).differentiableAt
    have hK_mono : MonotoneOn K (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hK_diff.continuous.continuousOn
        hK_diff.differentiableOn fun t ht ↦ ?_
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hK_deriv t).deriv]
      exact mul_nonneg (sub_nonneg.mpr (gaussianPDFReal_le_add_mul_gaussianQ ht.le))
        (Real.exp_nonneg _)
    have hK0 : K 0 = 1 / 2 := by simp [K]
    have hKx : 1 / 2 ≤ K x := by
      rw [← hK0]
      exact hK_mono (Set.mem_Ici.mpr le_rfl) hx hx
    have hstep1 : (1 / 2) * Real.exp (-(x ^ 2 / 2 + c * x)) ≤ gaussianQ x := by
      have hmul := mul_le_mul_of_nonneg_right hKx (Real.exp_nonneg (-(x ^ 2 / 2 + c * x)))
      dsimp only [K] at hmul
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    have hexp_le : -(1 / Real.pi) + -x ^ 2 ≤ -(x ^ 2 / 2 + c * x) := by
      have hsq : 0 ≤ (1 / 2) * (x - c) ^ 2 := by positivity
      have hc2 : c ^ 2 = 2 / Real.pi := Real.sq_sqrt (by positivity)
      rw [sub_sq, hc2, show (2 : ℝ) / Real.pi = 2 * (1 / Real.pi) by ring] at hsq
      linarith
    have hstep0 : (1 / 2) * Real.exp (-(1 / Real.pi)) * Real.exp (-x ^ 2) ≤
        (1 / 2) * Real.exp (-(x ^ 2 / 2 + c * x)) := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
    exact hstep0.trans hstep1

/-- Existence of a global positive Chernoff-type quadratic-exponential lower bound
$\alpha\,e^{-\beta x^2} \le Q(x)$ valid for all $x \in \mathbb{R}$. -/
theorem exists_pos_chernoff_lower_bound :
    ∃ α > 0, ∃ β > 0, ∀ x : ℝ, α * Real.exp (-β * x ^ 2) ≤ gaussianQ x := by
  refine ⟨(1 / 2) * Real.exp (-(1 / Real.pi)), by positivity, 1, one_pos, fun x ↦ ?_⟩
  rw [show -(1 : ℝ) * x ^ 2 = -x ^ 2 by ring]
  exact half_mul_exp_neg_inv_pi_mul_exp_neg_sq_le_gaussianQ x

/-- Mills' ratio tends to $0$ as $x \to +\infty$. -/
theorem tendsto_millsRatio_atTop : Filter.Tendsto millsRatio Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_of_nonneg (millsRatio_nonneg x), one_div]
  exact (millsRatio_lt_inv (zero_lt_one.trans_le hx)).le

/-- Rescaled tail identity $e^{x^2 / 2} Q(x) = (2\pi)^{-1/2} R(x)$ for every $x \in \mathbb{R}$. -/
theorem exp_mul_gaussianQ_eq_inv_sqrt_two_pi_mul_millsRatio (x : ℝ) :
    Real.exp (x ^ 2 / 2) * gaussianQ x = (Real.sqrt (2 * Real.pi))⁻¹ * millsRatio x := by
  rw [millsRatio_eq_exp_mul_integral, gaussianQ_def]
  ring

/-- The rescaled Gaussian tail $e^{x^2 / 2} Q(x)$ tends to $0$ as $x \to +\infty$. -/
theorem tendsto_exp_mul_gaussianQ_atTop :
    Filter.Tendsto (fun x ↦ Real.exp (x ^ 2 / 2) * gaussianQ x) Filter.atTop (nhds 0) := by
  have h : Tendsto (fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * millsRatio x) atTop
      (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹ * 0)) :=
    tendsto_const_nhds.mul tendsto_millsRatio_atTop
  rw [mul_zero] at h
  exact h.congr fun x ↦ (exp_mul_gaussianQ_eq_inv_sqrt_two_pi_mul_millsRatio x).symm

/-- No positive constant multiple $\alpha\,e^{-x^2 / 2}$ ($\alpha > 0$) bounds $Q(x)$ from below
across $[0, \infty)$. -/
theorem not_exists_pos_mul_exp_neg_sq_div_two_le_gaussianQ_of_nonneg :
    ¬ ∃ α > 0, ∀ x : ℝ, 0 ≤ x → α * Real.exp (-x ^ 2 / 2) ≤ gaussianQ x := by
  rintro ⟨α, hα, hbound⟩
  have hle : α ≤ 0 := by
    refine ge_of_tendsto tendsto_exp_mul_gaussianQ_atTop ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hmul := mul_le_mul_of_nonneg_left (hbound x hx) (Real.exp_nonneg (x ^ 2 / 2))
    have hexp : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring, Real.exp_zero]
    rwa [show Real.exp (x ^ 2 / 2) * (α * Real.exp (-x ^ 2 / 2)) =
      α * (Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) by ring, hexp, mul_one] at hmul
  linarith

/-- No positive constant multiple $\alpha\,e^{-x^2 / 2}$ ($\alpha > 0$) bounds $Q(x)$ from below
across $\mathbb{R}$. -/
theorem not_exists_pos_mul_exp_neg_sq_div_two_le_gaussianQ :
    ¬ ∃ α > 0, ∀ x : ℝ, α * Real.exp (-x ^ 2 / 2) ≤ gaussianQ x := by
  rintro ⟨α, hα, hbound⟩
  exact not_exists_pos_mul_exp_neg_sq_div_two_le_gaussianQ_of_nonneg
    ⟨α, hα, fun x ↦ Function.const (0 ≤ x) (hbound x)⟩

end ProbabilityTheory

end
