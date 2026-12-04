/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Distributions.LogNormal.Basic

import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.LogNormal.Scaling

/-!
# Log-Normal Threshold Tail Probabilities, Bounded-Support Expectations, and Two-Regime Mixtures

This module develops reusable probability theory under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for log-normal threshold tail probabilities, expectations of
threshold-supported `[0, 1]`-valued error functions, and two-regime Bernoulli mixtures on top of
`TauCeti.Probability.Distributions.LogNormal.Basic` and
`TauCeti.Probability.Distributions.LogNormal.Scaling`.

For a threshold $\gamma_0 \in \mathbb{R}$, log-mean $\mu \in \mathbb{R}$, and
log-standard-deviation $\sigma \in \mathbb{R}$, we define the closed-form log-normal threshold
cumulative distribution function
$$
  \Phi_{\mathrm{LN}}(\gamma_0; \mu, \sigma)
  \coloneqq \frac{1}{2}\left(
    1 + \mathrm{erf}\!\left(\frac{\log \gamma_0 - \mu}{\sigma \sqrt{2}}\right)
  \right).
$$
When $\gamma_0 > 0$ and $X \sim \mathrm{Lognormal}(\mu, v)$ with nonzero log-variance $v \ne 0$,
atomlessness (`NullSingletonClass`) of `TauCeti.Probability.logNormalMeasure mu v` identifies the
strict threshold probability $P(X < \gamma_0)$ with
$\Phi_{\mathrm{LN}}(\gamma_0; \mu, \sqrt{v})$. Any measurable error function $q \colon \mathbb{R}
\to [0, 1]$ vanishing on $[\gamma_0, \infty)$ is dominated pointwise by
$\mathbf{1}_{(-\infty, \gamma_0)}$, yielding $P$-integrability of $q(X)$ and the sharp
expectation enclosure
$$
  0 \le \mathbb{E}[q(X)] \le \Phi_{\mathrm{LN}}(\gamma_0; \mu, \sqrt{v}).
$$
Convex combinations with weight $\rho \in [0, 1]$ across two nondegenerate log-normal regimes
$(\mu_1, v_1)$ and $(\mu_2, v_2)$ inherit the two-regime mixture bound in $[0, 1]$.

## Main definitions

* `PaperLib.ProbabilityTheory.logNormalCDFReal`: closed-form log-normal threshold cumulative
  distribution function $\Phi_{\mathrm{LN}}(\gamma_0; \mu, \sigma)$.

## Main results

* `PaperLib.ProbabilityTheory.logNormalCDFReal_def`,
  `PaperLib.ProbabilityTheory.logNormalCDFReal_exp`,
  `PaperLib.ProbabilityTheory.logNormalCDFReal_one_zero`: defining formula and median
  normalization at $e^\mu$ and $(1, 0)$.
* `PaperLib.ProbabilityTheory.logNormalCDFReal_nonneg`,
  `PaperLib.ProbabilityTheory.logNormalCDFReal_le_one`,
  `PaperLib.ProbabilityTheory.logNormalCDFReal_eq_cdf_gaussianReal`,
  `PaperLib.ProbabilityTheory.logNormalCDFReal_pos`,
  `PaperLib.ProbabilityTheory.logNormalCDFReal_lt_one`,
  `PaperLib.ProbabilityTheory.logNormalCDFReal_strictAnti_mu`,
  `PaperLib.ProbabilityTheory.logNormalCDFReal_antitone_mu`,
  `PaperLib.ProbabilityTheory.logNormalCDFReal_strictMono_gamma0`,
  `PaperLib.ProbabilityTheory.logNormalCDFReal_mono_gamma0`,
  `PaperLib.ProbabilityTheory.logNormalCDFReal_log_mul`: unit-interval range, Gaussian CDF bridge
  and strict interior bounds for $\sigma > 0$, monotonicity in $\mu$ and $\gamma_0 > 0$, and
  multiplicative threshold scaling identity.
* `PaperLib.ProbabilityTheory.nullSingletonClass_logNormalMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_Iio_logNormalMeasure`,
  `PaperLib.ProbabilityTheory.prob_lt_eq_logNormalCDFReal`,
  `PaperLib.ProbabilityTheory.hasLaw_const_mul_logNormalMeasure_zero`,
  `PaperLib.ProbabilityTheory.prob_const_mul_lt_eq_logNormalCDFReal`: atomlessness of
  positive-variance log-normal laws, strict threshold tail probabilities for random variables
  with `HasLaw`, and positive multiplicative scaling from zero log-mean.
* `PaperLib.ProbabilityTheory.integral_le_logNormalCDFReal_of_nonneg_of_le_one`,
  `PaperLib.ProbabilityTheory.twoRegimeMixture_le_logNormalCDFReal`: $L^1$-integrability and
  expectation upper bounds for `[0, 1]`-valued threshold-supported error functions under
  single-regime and two-regime Bernoulli-mixture log-normal laws.

## References

* N. L. Johnson, S. Kotz, and N. Balakrishnan, *Continuous Univariate Distributions*, Vol. 1,
  2nd ed., John Wiley & Sons, Inc., New York, 1994, Ch. 14, ISBN 0-471-58495-9.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed.,
  Probability Theory and Stochastic Modelling 99, Springer Nature Switzerland, Ch. 1 & Ch. 3,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  Vol. I, Ch. 2 & Ch. 3, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.

## Tags

log-normal distribution, threshold tail probability, cumulative distribution function,
expectation bound, two-regime mixture
-/

public section

noncomputable section

open MeasureTheory Real Set TauCeti
open _root_.ProbabilityTheory
open scoped NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Closed-form log-normal threshold CDF -/

/-- Closed-form log-normal cumulative distribution function evaluated at threshold `gamma0`,
log-mean `mu`, and log-standard-deviation `sigma`:
$$\frac{1}{2}\left(
  1 + \mathrm{erf}\!\left(\frac{\log \gamma_0 - \mu}{\sigma \sqrt{2}}\right)
\right).$$
For `0 < gamma0` and `0 < sigma`, this equals $P(X < \gamma_0)$ when
$\log X \sim \mathcal{N}(\mu, \sigma^2)$. -/
def logNormalCDFReal (gamma0 mu sigma : ℝ) : ℝ :=
  (1 + Real.erf ((Real.log gamma0 - mu) / (sigma * Real.sqrt 2))) / 2

/-- Defining formula for `PaperLib.ProbabilityTheory.logNormalCDFReal`. -/
theorem logNormalCDFReal_def (gamma0 mu sigma : ℝ) :
    logNormalCDFReal gamma0 mu sigma =
      (1 + Real.erf ((Real.log gamma0 - mu) / (sigma * Real.sqrt 2))) / 2 := by
  rfl

/-- At the median threshold `gamma0 = Real.exp mu`, `PaperLib.ProbabilityTheory.logNormalCDFReal`
equals `1 / 2`. -/
@[simp, grind =]
theorem logNormalCDFReal_exp (mu sigma : ℝ) :
    logNormalCDFReal (Real.exp mu) mu sigma = 1 / 2 := by
  simp [logNormalCDFReal_def]

/-- At unit threshold `gamma0 = 1` and zero log-mean `mu = 0`,
`PaperLib.ProbabilityTheory.logNormalCDFReal` equals `1 / 2`. -/
@[simp, grind =]
theorem logNormalCDFReal_one_zero (sigma : ℝ) :
    logNormalCDFReal 1 0 sigma = 1 / 2 := by
  simp [logNormalCDFReal_def]

/-- `PaperLib.ProbabilityTheory.logNormalCDFReal` is everywhere nonnegative. -/
theorem logNormalCDFReal_nonneg (gamma0 mu sigma : ℝ) :
    0 ≤ logNormalCDFReal gamma0 mu sigma := by
  rw [logNormalCDFReal_def]
  linarith [Real.neg_one_lt_erf ((Real.log gamma0 - mu) / (sigma * Real.sqrt 2))]

/-- `PaperLib.ProbabilityTheory.logNormalCDFReal` is everywhere bounded above by `1`. -/
theorem logNormalCDFReal_le_one (gamma0 mu sigma : ℝ) :
    logNormalCDFReal gamma0 mu sigma ≤ 1 := by
  rw [logNormalCDFReal_def]
  linarith [Real.erf_lt_one ((Real.log gamma0 - mu) / (sigma * Real.sqrt 2))]

/-- For positive log-standard-deviation `0 < sigma`, `PaperLib.ProbabilityTheory.logNormalCDFReal`
equals the Gaussian cumulative distribution function `cdf (gaussianReal mu ⟨sigma ^ 2, _⟩)`
evaluated at `Real.log gamma0`. -/
theorem logNormalCDFReal_eq_cdf_gaussianReal (gamma0 mu : ℝ) {sigma : ℝ} (hsigma : 0 < sigma) :
    logNormalCDFReal gamma0 mu sigma =
      cdf (gaussianReal mu ⟨sigma ^ 2, sq_nonneg sigma⟩) (Real.log gamma0) := by
  let v : ℝ≥0 := ⟨sigma ^ 2, sq_nonneg sigma⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hsigma).ne'
  rw [TauCeti.Probability.cdf_gaussianReal_eq mu hv (Real.log gamma0), logNormalCDFReal_def]
  have hsqrt : √(2 * (v : ℝ)) = sigma * √2 := by
    change √(2 * sigma ^ 2) = sigma * √2
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hsigma.le, mul_comm]
  rw [hsqrt]

/-- For positive log-standard-deviation `0 < sigma`, `PaperLib.ProbabilityTheory.logNormalCDFReal`
is strictly positive. -/
theorem logNormalCDFReal_pos {gamma0 mu sigma : ℝ} (hsigma : 0 < sigma) :
    0 < logNormalCDFReal gamma0 mu sigma := by
  have hv : (⟨sigma ^ 2, sq_nonneg sigma⟩ : ℝ≥0) ≠ 0 :=
    NNReal.coe_ne_zero.mp (sq_pos_of_pos hsigma).ne'
  rw [logNormalCDFReal_eq_cdf_gaussianReal gamma0 mu hsigma]
  exact TauCeti.Probability.cdf_gaussianReal_pos mu hv (Real.log gamma0)

/-- For positive log-standard-deviation `0 < sigma`, `PaperLib.ProbabilityTheory.logNormalCDFReal`
is strictly less than `1`. -/
theorem logNormalCDFReal_lt_one {gamma0 mu sigma : ℝ} (hsigma : 0 < sigma) :
    logNormalCDFReal gamma0 mu sigma < 1 := by
  have hv : (⟨sigma ^ 2, sq_nonneg sigma⟩ : ℝ≥0) ≠ 0 :=
    NNReal.coe_ne_zero.mp (sq_pos_of_pos hsigma).ne'
  rw [logNormalCDFReal_eq_cdf_gaussianReal gamma0 mu hsigma]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one mu hv (Real.log gamma0)

/-- For positive log-standard-deviation `0 < sigma`, `PaperLib.ProbabilityTheory.logNormalCDFReal`
is strictly antitone in the log-mean `mu`. -/
theorem logNormalCDFReal_strictAnti_mu {gamma0 sigma : ℝ} (hsigma : 0 < sigma) :
    StrictAnti (fun mu ↦ logNormalCDFReal gamma0 mu sigma) := by
  intro mu₁ mu₂ hmu
  have hden : 0 < sigma * Real.sqrt 2 := mul_pos hsigma (Real.sqrt_pos.mpr zero_lt_two)
  have harg : (Real.log gamma0 - mu₂) / (sigma * Real.sqrt 2) <
      (Real.log gamma0 - mu₁) / (sigma * Real.sqrt 2) :=
    div_lt_div_of_pos_right (sub_lt_sub_left hmu (Real.log gamma0)) hden
  dsimp only
  rw [logNormalCDFReal_def, logNormalCDFReal_def]
  linarith [Real.strictMono_erf harg]

/-- For positive log-standard-deviation `0 < sigma`, `PaperLib.ProbabilityTheory.logNormalCDFReal`
is antitone in the log-mean `mu`. -/
theorem logNormalCDFReal_antitone_mu {gamma0 sigma : ℝ} (hsigma : 0 < sigma) :
    Antitone (fun mu ↦ logNormalCDFReal gamma0 mu sigma) :=
  (logNormalCDFReal_strictAnti_mu hsigma).antitone

/-- For positive log-standard-deviation `0 < sigma`, `PaperLib.ProbabilityTheory.logNormalCDFReal`
is strictly monotone in the threshold `gamma0` on `(0, ∞)`. -/
theorem logNormalCDFReal_strictMono_gamma0 {mu sigma : ℝ} (hsigma : 0 < sigma) :
    StrictMonoOn (fun gamma0 ↦ logNormalCDFReal gamma0 mu sigma) (Set.Ioi 0) := by
  intro g₁ hg₁ g₂ _ hg
  have hden : 0 < sigma * Real.sqrt 2 := mul_pos hsigma (Real.sqrt_pos.mpr zero_lt_two)
  have harg : (Real.log g₁ - mu) / (sigma * Real.sqrt 2) <
      (Real.log g₂ - mu) / (sigma * Real.sqrt 2) :=
    div_lt_div_of_pos_right (sub_lt_sub_right (Real.log_lt_log hg₁ hg) mu) hden
  dsimp only
  rw [logNormalCDFReal_def, logNormalCDFReal_def]
  linarith [Real.strictMono_erf harg]

/-- For positive log-standard-deviation `0 < sigma`, `PaperLib.ProbabilityTheory.logNormalCDFReal`
is monotone in the threshold `gamma0` on `(0, ∞)`. -/
theorem logNormalCDFReal_mono_gamma0 {mu sigma : ℝ} (hsigma : 0 < sigma) :
    MonotoneOn (fun gamma0 ↦ logNormalCDFReal gamma0 mu sigma) (Set.Ioi 0) :=
  (logNormalCDFReal_strictMono_gamma0 hsigma).monotoneOn

/-- Multiplicative threshold scaling identity: for `0 < gamma0` and `0 < c`, evaluating
`PaperLib.ProbabilityTheory.logNormalCDFReal` at threshold `gamma0` and log-mean `Real.log c`
equals evaluating at threshold `gamma0 / c` and log-mean `0`. -/
theorem logNormalCDFReal_log_mul {gamma0 c : ℝ} (hgamma0 : 0 < gamma0) (hc : 0 < c)
    (sigma : ℝ) :
    logNormalCDFReal gamma0 (Real.log c) sigma = logNormalCDFReal (gamma0 / c) 0 sigma := by
  rw [logNormalCDFReal_def, logNormalCDFReal_def, Real.log_div hgamma0.ne' hc.ne', sub_zero]

/-! ### Threshold event probability and scaling for log-normal random variables -/

/-- A log-normal distribution with nonzero log-variance `v ≠ 0` has no atoms
(`NullSingletonClass`). -/
theorem nullSingletonClass_logNormalMeasure (mu : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    NullSingletonClass (TauCeti.Probability.logNormalMeasure mu v) := by
  rw [TauCeti.Probability.logNormalMeasure_eq_withDensity mu hv]
  infer_instance

/-- For nonzero log-variance `v ≠ 0` and positive threshold `0 < gamma0`, the open lower-tail
probability `(TauCeti.Probability.logNormalMeasure mu v).real (Set.Iio gamma0)` equals
`PaperLib.ProbabilityTheory.logNormalCDFReal gamma0 mu (Real.sqrt v)`. -/
theorem measureReal_Iio_logNormalMeasure (mu : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {gamma0 : ℝ} (hgamma0 : 0 < gamma0) :
    (TauCeti.Probability.logNormalMeasure mu v).real (Set.Iio gamma0) =
      logNormalCDFReal gamma0 mu (Real.sqrt v) := by
  let _ : NullSingletonClass (TauCeti.Probability.logNormalMeasure mu v) :=
    nullSingletonClass_logNormalMeasure mu hv
  rw [measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real,
    TauCeti.Probability.cdf_logNormalMeasure_eq mu hv gamma0, ite_eq_right hgamma0.not_ge,
    logNormalCDFReal_def, Real.sqrt_mul (by positivity), mul_comm (Real.sqrt 2)]

/-- If `X` has law `TauCeti.Probability.logNormalMeasure mu v` (`v ≠ 0`) under `P`, then for every
`0 < gamma0`, `P.real {ω | X ω < gamma0} = logNormalCDFReal gamma0 mu (Real.sqrt v)`. -/
theorem prob_lt_eq_logNormalCDFReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {mu : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hX : HasLaw X (TauCeti.Probability.logNormalMeasure mu v) P)
    {gamma0 : ℝ} (hgamma0 : 0 < gamma0) :
    P.real {ω | X ω < gamma0} = logNormalCDFReal gamma0 mu (Real.sqrt v) := by
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ y < gamma0) measurableSet_Iio]
  exact measureReal_Iio_logNormalMeasure mu hv hgamma0

/-- Multiplying a zero-log-mean log-normal random variable by `c > 0` yields a log-normal random
variable with log-mean `Real.log c` and the same log-variance `v`. -/
theorem hasLaw_const_mul_logNormalMeasure_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (TauCeti.Probability.logNormalMeasure 0 v) P)
    {c : ℝ} (hc : 0 < c) :
    HasLaw (fun ω ↦ c * X ω) (TauCeti.Probability.logNormalMeasure (Real.log c) v) P := by
  simpa only [zero_add] using hX.const_mul_logNormalMeasure hc

/-- For a zero-log-mean log-normal random variable `X` (`v ≠ 0`) and positive constants
`c, gamma0`, `P.real {ω | c * X ω < gamma0} = logNormalCDFReal (gamma0 / c) 0 (Real.sqrt v)`. -/
theorem prob_const_mul_lt_eq_logNormalCDFReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hX : HasLaw X (TauCeti.Probability.logNormalMeasure 0 v) P)
    {c gamma0 : ℝ} (hc : 0 < c) (hgamma0 : 0 < gamma0) :
    P.real {ω | c * X ω < gamma0} =
      logNormalCDFReal (gamma0 / c) 0 (Real.sqrt v) := by
  rw [prob_lt_eq_logNormalCDFReal hv (hasLaw_const_mul_logNormalMeasure_zero hX hc) hgamma0,
    logNormalCDFReal_log_mul hgamma0 hc]

/-! ### Expectation upper bound for threshold-supported `[0, 1]`-bounded error functions -/

/-- If `X` has log-normal law `TauCeti.Probability.logNormalMeasure mu v` (`v ≠ 0`) on a
probability space `(Ω, P)` and `q : ℝ → ℝ` is measurable, everywhere nonnegative, bounded above
by `1` on `(-∞, gamma0)`, and identically `0` on `[gamma0, ∞)` (`gamma0 > 0`), then `q ∘ X` is
`P`-integrable and satisfies
`0 ≤ ∫ ω, q (X ω) ∂P ≤ logNormalCDFReal gamma0 mu (Real.sqrt v)`. -/
theorem integral_le_logNormalCDFReal_of_nonneg_of_le_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {mu : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hX : HasLaw X (TauCeti.Probability.logNormalMeasure mu v) P)
    {gamma0 : ℝ} (hgamma0 : 0 < gamma0) {q : ℝ → ℝ}
    (hq_meas : Measurable q) (hq_nonneg : ∀ x, 0 ≤ q x)
    (hq_le_one : ∀ x < gamma0, q x ≤ 1) (hq_zero : ∀ x, gamma0 ≤ x → q x = 0) :
    Integrable (fun ω ↦ q (X ω)) P ∧
      0 ≤ ∫ ω, q (X ω) ∂P ∧
      ∫ ω, q (X ω) ∂P ≤ logNormalCDFReal gamma0 mu (Real.sqrt v) := by
  let g : ℝ → ℝ := (Set.Iio gamma0).indicator (fun _ ↦ (1 : ℝ))
  have hq_le_g : ∀ x : ℝ, q x ≤ g x := fun x ↦ by
    rcases lt_or_ge x gamma0 with hx | hx
    · simp [g, hx, hq_le_one x hx]
    · simp [g, not_lt.mpr hx, hq_zero x hx]
  have hq_le_one_all : ∀ x : ℝ, q x ≤ 1 := fun x ↦ by
    rcases lt_or_ge x gamma0 with hx | hx
    · exact hq_le_one x hx
    · rw [hq_zero x hx]
      exact zero_le_one
  have hq_int : Integrable (fun ω ↦ q (X ω)) P := by
    refine (integrable_const (1 : ℝ)).mono'
      (hq_meas.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hq_nonneg (X ω))]
    exact hq_le_one_all (X ω)
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Iio
  have hg_int : Integrable (fun ω ↦ g (X ω)) P := by
    refine (integrable_const (1 : ℝ)).mono'
      (hg_meas.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) (X ω)
  have hg_integral : ∫ ω, g (X ω) ∂P = logNormalCDFReal gamma0 mu (Real.sqrt v) := by
    change P[g ∘ X] = _
    rw [hX.integral_comp hg_meas.aestronglyMeasurable]
    simp only [g, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one]
    exact measureReal_Iio_logNormalMeasure mu hv hgamma0
  refine ⟨hq_int, integral_nonneg fun ω ↦ hq_nonneg (X ω), ?_⟩
  calc
    ∫ ω, q (X ω) ∂P ≤ ∫ ω, g (X ω) ∂P :=
      integral_mono hq_int hg_int fun ω ↦ hq_le_g (X ω)
    _ = logNormalCDFReal gamma0 mu (Real.sqrt v) := hg_integral

/-! ### Two-regime Bernoulli mixture expectation bound -/

/-- For a mixing weight `rho ∈ Set.Icc (0 : ℝ) 1`, two nondegenerate log-normal regimes
`(mu₁, v₁)` (`v₁ ≠ 0`) and `(mu₂, v₂)` (`v₂ ≠ 0`), and a measurable threshold-supported error
function `q : ℝ → ℝ` with `0 ≤ q ≤ 1` below `gamma0 > 0` and `q = 0` on `[gamma0, ∞)`, the
Bernoulli-mixture expectation satisfies
`0 ≤ rho * E[q(X₁)] + (1 - rho) * E[q(X₂)] ≤ rho * Φ₁ + (1 - rho) * Φ₂ ≤ 1`. -/
theorem twoRegimeMixture_le_logNormalCDFReal
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ}
    {mu₁ mu₂ : ℝ} {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hX₁ : HasLaw X₁ (TauCeti.Probability.logNormalMeasure mu₁ v₁) P₁)
    (hX₂ : HasLaw X₂ (TauCeti.Probability.logNormalMeasure mu₂ v₂) P₂)
    {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1)
    {gamma0 : ℝ} (hgamma0 : 0 < gamma0) {q : ℝ → ℝ}
    (hq_meas : Measurable q) (hq_nonneg : ∀ x, 0 ≤ q x)
    (hq_le_one : ∀ x < gamma0, q x ≤ 1) (hq_zero : ∀ x, gamma0 ≤ x → q x = 0) :
    0 ≤ rho * (∫ ω, q (X₁ ω) ∂P₁) + (1 - rho) * (∫ ω, q (X₂ ω) ∂P₂) ∧
      rho * (∫ ω, q (X₁ ω) ∂P₁) + (1 - rho) * (∫ ω, q (X₂ ω) ∂P₂) ≤
        rho * logNormalCDFReal gamma0 mu₁ (Real.sqrt v₁) +
          (1 - rho) * logNormalCDFReal gamma0 mu₂ (Real.sqrt v₂) ∧
      rho * logNormalCDFReal gamma0 mu₁ (Real.sqrt v₁) +
        (1 - rho) * logNormalCDFReal gamma0 mu₂ (Real.sqrt v₂) ≤ 1 := by
  have hrho0 : 0 ≤ rho := hrho.1
  have hrho1 : 0 ≤ 1 - rho := sub_nonneg.mpr hrho.2
  obtain ⟨_, h₁_nonneg, h₁_le⟩ := integral_le_logNormalCDFReal_of_nonneg_of_le_one
    hv₁ hX₁ hgamma0 hq_meas hq_nonneg hq_le_one hq_zero
  obtain ⟨_, h₂_nonneg, h₂_le⟩ := integral_le_logNormalCDFReal_of_nonneg_of_le_one
    hv₂ hX₂ hgamma0 hq_meas hq_nonneg hq_le_one hq_zero
  refine ⟨add_nonneg (mul_nonneg hrho0 h₁_nonneg) (mul_nonneg hrho1 h₂_nonneg),
    add_le_add (mul_le_mul_of_nonneg_left h₁_le hrho0)
      (mul_le_mul_of_nonneg_left h₂_le hrho1), ?_⟩
  calc
    rho * logNormalCDFReal gamma0 mu₁ (Real.sqrt v₁) +
        (1 - rho) * logNormalCDFReal gamma0 mu₂ (Real.sqrt v₂)
      ≤ rho * 1 + (1 - rho) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (logNormalCDFReal_le_one _ _ _) hrho0)
          (mul_le_mul_of_nonneg_left (logNormalCDFReal_le_one _ _ _) hrho1)
    _ = 1 := by ring

/-! ### Non-vacuity and sharpness examples -/

section Examples

-- Non-vacuity and equality attainment check for
-- `PaperLib.ProbabilityTheory.integral_le_logNormalCDFReal_of_nonneg_of_le_one` at
-- `P = TauCeti.Probability.logNormalMeasure 0 1`, `X = id`, `gamma0 = 1`, and
-- `q = (Set.Iio 1).indicator (fun _ ↦ 1)`.
example :
    let P : Measure ℝ := TauCeti.Probability.logNormalMeasure 0 1
    let X : ℝ → ℝ := id
    let q : ℝ → ℝ := (Set.Iio (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
    HasLaw X (TauCeti.Probability.logNormalMeasure 0 1) P ∧
      Measurable q ∧
      (∀ x, 0 ≤ q x) ∧
      (∀ x < (1 : ℝ), q x ≤ 1) ∧
      (∀ x, (1 : ℝ) ≤ x → q x = 0) ∧
      ∫ x, q x ∂P = logNormalCDFReal 1 0 1 ∧
      logNormalCDFReal 1 0 1 = 1 / 2 := by
  intro P X q
  have hX : HasLaw X (TauCeti.Probability.logNormalMeasure 0 1) P := HasLaw.id
  have hq_meas : Measurable q := measurable_const.indicator measurableSet_Iio
  have hq_nonneg : ∀ x, 0 ≤ q x := Set.indicator_nonneg fun _ _ ↦ zero_le_one
  have hq_le_one : ∀ x < (1 : ℝ), q x ≤ 1 := fun x hx ↦ by
    simp [q, hx]
  have hq_zero : ∀ x, (1 : ℝ) ≤ x → q x = 0 := fun x hx ↦
    Set.indicator_of_notMem (not_lt.mpr hx) _
  have hint : ∫ x, q x ∂P = logNormalCDFReal 1 0 1 := by
    simp only [P, q, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul,
      mul_one]
    simpa using measureReal_Iio_logNormalMeasure 0 one_ne_zero zero_lt_one
  exact ⟨hX, hq_meas, hq_nonneg, hq_le_one, hq_zero, hint, logNormalCDFReal_one_zero 1⟩

-- Sharpness check showing that the vanishing assumption `∀ x, gamma0 ≤ x → q x = 0` in
-- `PaperLib.ProbabilityTheory.integral_le_logNormalCDFReal_of_nonneg_of_le_one` cannot be
-- omitted: under `P = TauCeti.Probability.logNormalMeasure 0 1`, `X = id`, and `gamma0 = 1`,
-- `q = fun _ ↦ 1` satisfies measurability, nonnegativity, and `∀ x < 1, q x ≤ 1`, yet strictly
-- exceeds `logNormalCDFReal 1 0 (Real.sqrt ((1 : ℝ≥0) : ℝ)) = 1 / 2`.
example :
    ∃ q : ℝ → ℝ,
      Measurable q ∧
      (∀ x, 0 ≤ q x) ∧
      (∀ x < (1 : ℝ), q x ≤ 1) ∧
      ¬ (∀ x, (1 : ℝ) ≤ x → q x = 0) ∧
      logNormalCDFReal 1 0 (Real.sqrt ((1 : ℝ≥0) : ℝ)) <
        ∫ x, q x ∂(TauCeti.Probability.logNormalMeasure 0 1) := by
  refine ⟨fun _ ↦ (1 : ℝ), measurable_const, fun _ ↦ zero_le_one, fun _ _ ↦ le_rfl,
    fun h ↦ one_ne_zero (h 1 le_rfl), ?_⟩
  simp only [NNReal.coe_one, Real.sqrt_one, logNormalCDFReal_one_zero, integral_const,
    probReal_univ, smul_eq_mul, mul_one]
  norm_num

-- Non-vacuity check for `PaperLib.ProbabilityTheory.twoRegimeMixture_le_logNormalCDFReal` on two
-- nondegenerate log-normal regimes `(0, 1)` and `(Real.log 2, 1)` with mixing weight `rho = 1 / 2`
-- and threshold `gamma0 = 1`.
example :
    let P₁ : Measure ℝ := TauCeti.Probability.logNormalMeasure 0 1
    let P₂ : Measure ℝ := TauCeti.Probability.logNormalMeasure (Real.log 2) 1
    let q : ℝ → ℝ := (Set.Iio (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
    0 ≤ (1 / 2 : ℝ) * (∫ x, q x ∂P₁) + (1 - (1 / 2 : ℝ)) * (∫ x, q x ∂P₂) ∧
      (1 / 2 : ℝ) * (∫ x, q x ∂P₁) + (1 - (1 / 2 : ℝ)) * (∫ x, q x ∂P₂) ≤
        (1 / 2 : ℝ) * logNormalCDFReal 1 0 (Real.sqrt ((1 : ℝ≥0) : ℝ)) +
          (1 - (1 / 2 : ℝ)) * logNormalCDFReal 1 (Real.log 2) (Real.sqrt ((1 : ℝ≥0) : ℝ)) ∧
      (1 / 2 : ℝ) * logNormalCDFReal 1 0 (Real.sqrt ((1 : ℝ≥0) : ℝ)) +
        (1 - (1 / 2 : ℝ)) * logNormalCDFReal 1 (Real.log 2) (Real.sqrt ((1 : ℝ≥0) : ℝ)) ≤ 1 := by
  intro P₁ P₂ q
  exact twoRegimeMixture_le_logNormalCDFReal (v₁ := 1) (v₂ := 1) one_ne_zero one_ne_zero
    HasLaw.id HasLaw.id (rho := 1 / 2) ⟨by norm_num, by norm_num⟩ zero_lt_one
    (measurable_const.indicator measurableSet_Iio)
    (Set.indicator_nonneg fun _ _ ↦ zero_le_one)
    (fun x hx ↦ by simp [q, hx])
    (fun x hx ↦ Set.indicator_of_notMem (not_lt.mpr hx) _)

end Examples

end PaperLib.ProbabilityTheory

end
