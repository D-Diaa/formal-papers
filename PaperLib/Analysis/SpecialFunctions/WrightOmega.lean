module

public import PaperLib.Analysis.SpecialFunctions.LambertW

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Real Wright Omega Function

This module defines the real Wright omega function `Real.wrightOmega` ($\omega$) via the principal
real branch of the Lambert $W$ function, $\omega(x) = W_0(e^x)$, and establishes its positivity,
defining transcendental equations $\omega(x) e^{\omega(x)} = e^x$ and
$\omega(x) + \ln \omega(x) = x$, inverse law $\omega(w + \ln w) = w$ for $w > 0$, special values
and order characterizations, strict monotonicity and limits at $\pm\infty$, global strict
differentiability and ODE $\omega'(x) = \omega(x) / (1 + \omega(x))$, elementary upper bounds, and
asymptotics at $+\infty$ and $-\infty$.

## Main declarations

* `Real.wrightOmega`, `Real.wrightOmega_def`: the real Wright omega function $\omega(x) = W_0(e^x)$.
* `Real.wrightOmega_pos`, `Real.wrightOmega_ne_zero`, `Real.wrightOmega_nonneg`,
  `Real.wrightOmega_mul_exp`, `Real.wrightOmega_add_log`, `Real.log_wrightOmega`,
  `Real.wrightOmega_add_log_self`, `Real.wrightOmega_eq_iff`, `Real.exp_wrightOmega`,
  `Real.wrightOmega_one`, `Real.wrightOmega_zero_pos`, `Real.wrightOmega_zero_lt_one`,
  `Real.wrightOmega_lt_one_of_lt_one`: positivity, defining functional equations, and special
  values.
* `Real.strictMono_wrightOmega`, `Real.mono_wrightOmega`, `Real.wrightOmega_lt_wrightOmega`,
  `Real.wrightOmega_le_wrightOmega`, `Real.wrightOmega_eq_wrightOmega`,
  `Real.wrightOmega_lt_iff`, `Real.wrightOmega_le_iff`, `Real.lt_wrightOmega_iff`,
  `Real.le_wrightOmega_iff`, `Real.wrightOmega_lt_one_iff`, `Real.wrightOmega_le_one_iff`,
  `Real.one_lt_wrightOmega_iff`, `Real.one_le_wrightOmega_iff`,
  `Real.tendsto_wrightOmega_atTop`, `Real.tendsto_wrightOmega_atBot`: monotonicity, order
  equivalences, and limits at $\pm\infty$.
* `Real.one_add_wrightOmega_pos`, `Real.hasStrictDerivAt_wrightOmega`,
  `Real.hasDerivAt_wrightOmega`, `Real.differentiableAt_wrightOmega`,
  `Real.differentiable_wrightOmega`, `Real.deriv_wrightOmega`, `Real.continuous_wrightOmega`,
  `Real.hasDerivAt_add_log_id`: global strict differentiability, continuity, and ODE.
* `Real.wrightOmega_lt_exp`, `Real.wrightOmega_le_self_of_one_le`,
  `Real.wrightOmega_lt_self_of_one_lt`, `Real.tendsto_wrightOmega_div_atTop`,
  `Real.tendsto_wrightOmega_sub_add_log_atTop`, `Real.tendsto_wrightOmega_div_exp_atBot`:
  elementary bounds and asymptotic expansions at $+\infty$ and $-\infty$.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Real

private lemma neg_exp_neg_one_le_exp (x : ℝ) : -exp (-1) ≤ exp x :=
  le_trans (neg_nonpos.mpr (exp_pos (-1)).le) (exp_pos x).le

private lemma neg_exp_neg_one_lt_zero' : -exp (-1) < 0 :=
  neg_lt_zero.mpr (exp_pos (-1))

/-! ### Definition, positivity, and defining equations -/

/-- The real Wright omega function $\omega \colon \mathbb{R} \to (0, \infty)$, defined via the
principal real branch of the Lambert $W$ function by $\omega(x) = W_0(e^x)$. -/
def wrightOmega (x : ℝ) : ℝ :=
  lambertW (exp x)

/-- Definitional unfolding of `Real.wrightOmega`. -/
theorem wrightOmega_def (x : ℝ) : wrightOmega x = lambertW (exp x) := by
  rfl

/-- Strict positivity of the real Wright omega function: $\omega(x) > 0$ for all $x \in \mathbb{R}$.
-/
theorem wrightOmega_pos (x : ℝ) : 0 < wrightOmega x :=
  lambertW_pos (exp_pos x)

/-- Nonvanishing of the real Wright omega function: $\omega(x) \ne 0$ for all $x \in \mathbb{R}$.
-/
theorem wrightOmega_ne_zero (x : ℝ) : wrightOmega x ≠ 0 :=
  (wrightOmega_pos x).ne'

/-- Nonnegativity of the real Wright omega function: $0 \le \omega(x)$ for all $x \in \mathbb{R}$.
-/
theorem wrightOmega_nonneg (x : ℝ) : 0 ≤ wrightOmega x :=
  (wrightOmega_pos x).le

/-- Exponential defining equation of the real Wright omega function:
$\omega(x) e^{\omega(x)} = e^x$ for all $x \in \mathbb{R}$. -/
@[simp, grind =]
theorem wrightOmega_mul_exp (x : ℝ) : wrightOmega x * exp (wrightOmega x) = exp x :=
  lambertW_mul_exp (neg_exp_neg_one_le_exp x)

/-- Logarithmic defining equation of the real Wright omega function:
$\omega(x) + \ln \omega(x) = x$ for all $x \in \mathbb{R}$. -/
@[simp, grind =]
theorem wrightOmega_add_log (x : ℝ) : wrightOmega x + log (wrightOmega x) = x := by
  have h := lambertW_add_log_eq_log (exp_pos x)
  rwa [log_exp] at h

/-- Logarithmic expression for the real Wright omega function:
$\ln \omega(x) = x - \omega(x)$ for all $x \in \mathbb{R}$. -/
theorem log_wrightOmega (x : ℝ) : log (wrightOmega x) = x - wrightOmega x := by
  linarith [wrightOmega_add_log x]

/-- Left inverse property of the real Wright omega function: for every $w > 0$,
$\omega(w + \ln w) = w$. -/
@[simp, grind =]
theorem wrightOmega_add_log_self {w : ℝ} (hw : 0 < w) : wrightOmega (w + log w) = w := by
  rw [wrightOmega_def, exp_add, exp_log hw, mul_comm]
  exact lambertW_mul_exp_self (by linarith)

/-- Exact characterization of the real Wright omega function: for every $x \in \mathbb{R}$ and
$w > 0$, $\omega(x) = w$ if and only if $w + \ln w = x$. -/
theorem wrightOmega_eq_iff {x w : ℝ} (hw : 0 < w) : wrightOmega x = w ↔ w + log w = x := by
  constructor
  · rintro rfl
    exact wrightOmega_add_log x
  · rintro rfl
    exact wrightOmega_add_log_self hw

/-- Exponential representation of `Real.wrightOmega`:
$e^{\omega(x)} = e^x / \omega(x)$ for all $x \in \mathbb{R}$. -/
theorem exp_wrightOmega (x : ℝ) : exp (wrightOmega x) = exp x / wrightOmega x :=
  exp_lambertW (neg_exp_neg_one_le_exp x) (wrightOmega_ne_zero x)

/-- Special value at $1$: $\omega(1) = 1$. -/
@[simp, grind =]
theorem wrightOmega_one : wrightOmega 1 = 1 := by
  rw [wrightOmega_def, lambertW_exp_one]

/-- Positivity at the origin: $\omega(0) > 0$. -/
theorem wrightOmega_zero_pos : 0 < wrightOmega 0 :=
  wrightOmega_pos 0

/-! ### Monotonicity, order characterizations, and limits -/

/-- The real Wright omega function is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_wrightOmega : StrictMono wrightOmega := by
  intro x y hxy
  exact lambertW_strictMonoOn (neg_exp_neg_one_le_exp x) (neg_exp_neg_one_le_exp y)
    (exp_lt_exp.mpr hxy)

/-- The real Wright omega function is monotone on $\mathbb{R}$. -/
theorem mono_wrightOmega : Monotone wrightOmega :=
  strictMono_wrightOmega.monotone

/-- Order equivalence for `Real.wrightOmega` under strict inequality. -/
@[simp, grind =]
theorem wrightOmega_lt_wrightOmega {x y : ℝ} : wrightOmega x < wrightOmega y ↔ x < y :=
  strictMono_wrightOmega.lt_iff_lt

/-- Order equivalence for `Real.wrightOmega` under non-strict inequality. -/
@[simp, grind =]
theorem wrightOmega_le_wrightOmega {x y : ℝ} : wrightOmega x ≤ wrightOmega y ↔ x ≤ y :=
  strictMono_wrightOmega.le_iff_le

/-- Injectivity equivalence for `Real.wrightOmega`. -/
@[simp, grind =]
theorem wrightOmega_eq_wrightOmega {x y : ℝ} : wrightOmega x = wrightOmega y ↔ x = y :=
  strictMono_wrightOmega.injective.eq_iff

/-- Strict upper comparison for `Real.wrightOmega`: for $w > 0$, $\omega(x) < w$ if and only if
$x < w + \ln w$. -/
theorem wrightOmega_lt_iff {x w : ℝ} (hw : 0 < w) : wrightOmega x < w ↔ x < w + log w := by
  conv_lhs => rw [← wrightOmega_add_log_self hw]
  exact wrightOmega_lt_wrightOmega

/-- Non-strict upper comparison for `Real.wrightOmega`: for $w > 0$, $\omega(x) \le w$ if and only
if $x \le w + \ln w$. -/
theorem wrightOmega_le_iff {x w : ℝ} (hw : 0 < w) : wrightOmega x ≤ w ↔ x ≤ w + log w := by
  conv_lhs => rw [← wrightOmega_add_log_self hw]
  exact wrightOmega_le_wrightOmega

/-- Strict lower comparison for `Real.wrightOmega`: for $w > 0$, $w < \omega(x)$ if and only if
$w + \ln w < x$. -/
theorem lt_wrightOmega_iff {x w : ℝ} (hw : 0 < w) : w < wrightOmega x ↔ w + log w < x := by
  conv_lhs => rw [← wrightOmega_add_log_self hw]
  exact wrightOmega_lt_wrightOmega

/-- Non-strict lower comparison for `Real.wrightOmega`: for $w > 0$, $w \le \omega(x)$ if and only
if $w + \ln w \le x$. -/
theorem le_wrightOmega_iff {x w : ℝ} (hw : 0 < w) : w ≤ wrightOmega x ↔ w + log w ≤ x := by
  conv_lhs => rw [← wrightOmega_add_log_self hw]
  exact wrightOmega_le_wrightOmega

/-- Characterization of $\omega(x) < 1$: $\omega(x) < 1$ if and only if $x < 1$. -/
theorem wrightOmega_lt_one_iff {x : ℝ} : wrightOmega x < 1 ↔ x < 1 := by
  simpa [log_one] using wrightOmega_lt_iff zero_lt_one

/-- Characterization of $\omega(x) \le 1$: $\omega(x) \le 1$ if and only if $x \le 1$. -/
theorem wrightOmega_le_one_iff {x : ℝ} : wrightOmega x ≤ 1 ↔ x ≤ 1 := by
  simpa [log_one] using wrightOmega_le_iff zero_lt_one

/-- Characterization of $1 < \omega(x)$: $1 < \omega(x)$ if and only if $1 < x$. -/
theorem one_lt_wrightOmega_iff {x : ℝ} : 1 < wrightOmega x ↔ 1 < x := by
  simpa [log_one] using lt_wrightOmega_iff zero_lt_one

/-- Characterization of $1 \le \omega(x)$: $1 \le \omega(x)$ if and only if $1 \le x$. -/
theorem one_le_wrightOmega_iff {x : ℝ} : 1 ≤ wrightOmega x ↔ 1 ≤ x := by
  simpa [log_one] using le_wrightOmega_iff zero_lt_one

/-- For every $x < 1$, $\omega(x) < 1$. -/
theorem wrightOmega_lt_one_of_lt_one {x : ℝ} (hx : x < 1) : wrightOmega x < 1 :=
  wrightOmega_lt_one_iff.mpr hx

/-- Upper bound at the origin: $\omega(0) < 1$. -/
theorem wrightOmega_zero_lt_one : wrightOmega 0 < 1 :=
  wrightOmega_lt_one_of_lt_one zero_lt_one

/-- Unbounded growth: $\omega(x) \to +\infty$ as $x \to +\infty$. -/
theorem tendsto_wrightOmega_atTop : Tendsto wrightOmega atTop atTop :=
  tendsto_lambertW_atTop.comp tendsto_exp_atTop

/-- Vanishing limit at $-\infty$: $\omega(x) \to 0$ as $x \to -\infty$. -/
theorem tendsto_wrightOmega_atBot : Tendsto wrightOmega atBot (𝓝 0) := by
  have hcont : ContinuousAt lambertW 0 := continuousAt_lambertW neg_exp_neg_one_lt_zero'
  have h : Tendsto (fun x : ℝ ↦ lambertW (exp x)) atBot (𝓝 0) := by
    simpa [Function.comp_def, lambertW_zero] using hcont.tendsto.comp tendsto_exp_atBot
  exact h.congr fun x ↦ (wrightOmega_def x).symm

/-! ### Global differentiability and differential equation -/

/-- Positivity of $1 + \omega(x)$ for all $x \in \mathbb{R}$. -/
theorem one_add_wrightOmega_pos (x : ℝ) : 0 < 1 + wrightOmega x := by
  linarith [wrightOmega_pos x]

/-- Global strict differentiability of `Real.wrightOmega` and its ODE:
$\omega'(x) = \frac{\omega(x)}{1 + \omega(x)}$ for every $x \in \mathbb{R}$. -/
theorem hasStrictDerivAt_wrightOmega (x : ℝ) :
    HasStrictDerivAt wrightOmega (wrightOmega x / (1 + wrightOmega x)) x := by
  have hexp : -exp (-1) < exp x := lt_trans neg_exp_neg_one_lt_zero' (exp_pos x)
  have hcomp : HasStrictDerivAt (fun t : ℝ ↦ lambertW (exp t))
      ((exp (-wrightOmega x) / (1 + wrightOmega x)) * exp x) x :=
    HasStrictDerivAt.comp x (hasStrictDerivAt_lambertW hexp) (hasStrictDerivAt_exp x)
  have hfun : (fun t : ℝ ↦ lambertW (exp t)) = wrightOmega := (funext wrightOmega_def).symm
  rw [hfun] at hcomp
  convert hcomp using 1
  have hmul : wrightOmega x * exp (wrightOmega x) = exp x := wrightOmega_mul_exp x
  have h1 : 1 + wrightOmega x ≠ 0 := (one_add_wrightOmega_pos x).ne'
  rw [exp_neg]
  field_simp [h1, exp_ne_zero]
  linarith [hmul]

/-- Global differentiability of `Real.wrightOmega` and its ODE:
$\omega'(x) = \frac{\omega(x)}{1 + \omega(x)}$ for every $x \in \mathbb{R}$. -/
theorem hasDerivAt_wrightOmega (x : ℝ) :
    HasDerivAt wrightOmega (wrightOmega x / (1 + wrightOmega x)) x :=
  (hasStrictDerivAt_wrightOmega x).hasDerivAt

/-- Pointwise differentiability of `Real.wrightOmega` at every $x \in \mathbb{R}$. -/
theorem differentiableAt_wrightOmega (x : ℝ) : DifferentiableAt ℝ wrightOmega x :=
  (hasDerivAt_wrightOmega x).differentiableAt

/-- Global differentiability of `Real.wrightOmega` on $\mathbb{R}$. -/
theorem differentiable_wrightOmega : Differentiable ℝ wrightOmega :=
  differentiableAt_wrightOmega

/-- Derivative formula for `Real.wrightOmega`:
$\omega'(x) = \frac{\omega(x)}{1 + \omega(x)}$ for every $x \in \mathbb{R}$. -/
theorem deriv_wrightOmega (x : ℝ) :
    deriv wrightOmega x = wrightOmega x / (1 + wrightOmega x) :=
  (hasDerivAt_wrightOmega x).deriv

/-- Global continuity of `Real.wrightOmega` on $\mathbb{R}$. -/
theorem continuous_wrightOmega : Continuous wrightOmega :=
  differentiable_wrightOmega.continuous

/-- Derivative of the inverse map $t \mapsto t + \ln t$ for $w > 0$:
$\frac{\mathrm{d}}{\mathrm{d}t}(t + \ln t)\big|_{t = w} = \frac{1 + w}{w}$. -/
theorem hasDerivAt_add_log_id {w : ℝ} (hw : 0 < w) :
    HasDerivAt (fun t : ℝ ↦ t + log t) ((1 + w) / w) w := by
  have h : HasDerivAt (fun t : ℝ ↦ t + log t) (1 + w⁻¹) w :=
    HasDerivAt.add (hasDerivAt_id' w) (hasDerivAt_log hw.ne')
  convert h using 1
  rw [add_div, div_self hw.ne', one_div, add_comm]

/-! ### Elementary bounds and asymptotics -/

/-- Strict exponential upper bound: $\omega(x) < e^x$ for all $x \in \mathbb{R}$. -/
theorem wrightOmega_lt_exp (x : ℝ) : wrightOmega x < exp x :=
  lambertW_lt_self (exp_pos x)

/-- Linear upper bound on $[1, \infty)$: $\omega(x) \le x$ for all $x \ge 1$. -/
theorem wrightOmega_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : wrightOmega x ≤ x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  exact (wrightOmega_le_iff hx0).mpr (by linarith [log_nonneg hx])

/-- Strict linear upper bound on $(1, \infty)$: $\omega(x) < x$ for all $x > 1$. -/
theorem wrightOmega_lt_self_of_one_lt {x : ℝ} (hx : 1 < x) : wrightOmega x < x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  exact (wrightOmega_lt_iff hx0).mpr (by linarith [log_pos hx])

/-- First-order asymptotic at $+\infty$: $\omega(x) / x \to 1$ as $x \to +\infty$. -/
theorem tendsto_wrightOmega_div_atTop :
    Tendsto (fun x : ℝ ↦ wrightOmega x / x) atTop (𝓝 1) := by
  simpa [Function.comp_def, wrightOmega_def, log_exp] using
    tendsto_lambertW_div_log_atTop.comp tendsto_exp_atTop

/-- Two-term asymptotic expansion at $+\infty$:
$\omega(x) - x + \ln x \to 0$ as $x \to +\infty$. -/
theorem tendsto_wrightOmega_sub_add_log_atTop :
    Tendsto (fun x : ℝ ↦ wrightOmega x - x + log x) atTop (𝓝 0) := by
  have h := tendsto_lambertW_sub_log_add_log_log_atTop.comp tendsto_exp_atTop
  refine h.congr fun x ↦ ?_
  simp only [Function.comp_def, wrightOmega_def, log_exp]
  ring

/-- Small-argument exponential asymptotic at $-\infty$:
$\omega(x) / e^x \to 1$ as $x \to -\infty$. -/
theorem tendsto_wrightOmega_div_exp_atBot :
    Tendsto (fun x : ℝ ↦ wrightOmega x / exp x) atBot (𝓝 1) := by
  have hexp : Tendsto (fun x : ℝ ↦ exp (-wrightOmega x)) atBot (𝓝 1) := by
    have h := (continuous_exp.continuousAt.tendsto).comp tendsto_wrightOmega_atBot.neg
    simpa [Function.comp_def] using h
  refine hexp.congr fun x ↦ ?_
  have hmul : wrightOmega x * exp (wrightOmega x) = exp x := wrightOmega_mul_exp x
  have hne : wrightOmega x ≠ 0 := wrightOmega_ne_zero x
  rw [exp_neg, ← hmul]
  field_simp [hne, exp_ne_zero]

end Real
