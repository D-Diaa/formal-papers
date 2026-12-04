module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Exponential Expectations of the Gaussian Tail Function

This module establishes closed-form expectations, integrability, linear-combination rules,
monotonicity, high-SNR asymptotic limits, and sharpness witnesses for the composite Gaussian tail
function $\gamma \mapsto Q(\sqrt{2 c \gamma})$ under an exponential law
$\mathrm{Exp}(r)$ on $(0, \infty)$.

The central identity (the Rayleigh-fading error-probability integral) evaluates, for any rate
$r > 0$ and scale $c \ge 0$,
$$
  \int_0^\infty r e^{-r \gamma}\,Q(\sqrt{2 c \gamma})\,\mathrm{d}\gamma
  = \frac{1}{2}\left(1 - \sqrt{\frac{c}{r + c}}\right).
$$
Equivalently, in terms of the mean parameter $\sigma^2 = r^{-1} > 0$,
$\mathbb{E}[Q(\sqrt{2 c \Gamma})] = \frac{1}{2}\bigl(1 - \sqrt{c\sigma^2 / (1 + c\sigma^2)}\bigr)$
for $\Gamma \sim \mathrm{Exp}(\sigma^{-2})$. All results are proved unconditionally under
standard Lean axioms by differentiating an explicit elementary antiderivative and applying the
improper Fundamental Theorem of Calculus on $(0, \infty)$.

## Main declarations

- `ProbabilityTheory.hasDerivAt_gaussianQ_sqrt_mul`,
  `ProbabilityTheory.hasDerivAt_exp_neg_mul_gaussianQ_sqrt_antideriv`: chain-rule derivative of
  $\gamma \mapsto Q(\sqrt{2 c \gamma})$ and cancellation formula for the explicit antiderivative
  of $\gamma \mapsto e^{-r \gamma} Q(\sqrt{2 c \gamma})$.
- `ProbabilityTheory.integrableOn_exp_mul_gaussianQ_sqrt`,
  `ProbabilityTheory.integrable_gaussianQ_sqrt_expMeasure`,
  `ProbabilityTheory.integral_Ioi_exp_mul_gaussianQ_sqrt`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_two_mul_expMeasure`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_inv`,
  `ProbabilityTheory.HasLaw.integrable_gaussianQ_sqrt_expMeasure`,
  `ProbabilityTheory.HasLaw.integral_gaussianQ_sqrt_expMeasure`,
  `ProbabilityTheory.HasLaw.integral_gaussianQ_sqrt_expMeasure_inv`: improper-integral and
  `expMeasure` / `HasLaw` integrability and closed-form expectation identities.
- `ProbabilityTheory.integral_sum_gaussianQ_sqrt_expMeasure`,
  `ProbabilityTheory.HasLaw.integral_sum_gaussianQ_sqrt_expMeasure`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_zero_scale`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_pos`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_le_half`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_lt_half`: finite linear combinations,
  zero-scale boundary, and positivity/upper bounds.
- `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_mono_rate`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_strictMono_rate`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_inv_anti`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_inv_strictAnti`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_anti_scale`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_strictAnti_scale`: monotonicity in the
  rate $r$, mean parameter $\sigma^2 = r^{-1}$, and scale $c$.
- `ProbabilityTheory.tendsto_integral_gaussianQ_sqrt_expMeasure_nhdsGT_zero`,
  `ProbabilityTheory.tendsto_integral_gaussianQ_sqrt_expMeasure_inv_atTop`: high-SNR asymptotic
  vanishing limits as $r \to 0^+$ and $\sigma^2 \to +\infty$.
- `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_one_one`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_three_one`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_nonpos`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_nonpos_ne_half`: exact non-vacuity
  evaluations and nonpositive-rate boundary witnesses.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Derivatives and Antiderivative Cancellation -/

/-- Derivative of the composite Gaussian tail function $\gamma \mapsto Q(\sqrt{2 c \gamma})$ at
every $\gamma > 0$ when $c > 0$. -/
theorem hasDerivAt_gaussianQ_sqrt_mul {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    HasDerivAt (fun x : ℝ ↦ gaussianQ (Real.sqrt (2 * c * x)))
      (-(Real.sqrt c / (2 * Real.sqrt (Real.pi * γ))) * Real.exp (-(c * γ))) γ := by
  have harg : 0 < 2 * c * γ := by positivity
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (2 * c * x))
      ((2 * c) / (2 * Real.sqrt (2 * c * γ))) γ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * c * x) (2 * c) γ := by
      simpa using (hasDerivAt_id γ).const_mul (2 * c)
    exact hlin.sqrt harg.ne'
  have hcomp : HasDerivAt (fun x : ℝ ↦ gaussianQ (Real.sqrt (2 * c * x)))
      ((-gaussianPDFReal 0 1 (Real.sqrt (2 * c * γ))) *
        ((2 * c) / (2 * Real.sqrt (2 * c * γ)))) γ :=
    (hasDerivAt_gaussianQ (Real.sqrt (2 * c * γ))).comp γ hsqrt
  refine hcomp.congr_deriv ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, Real.sq_sqrt harg.le]
  have hsqrt_split : Real.sqrt (2 * c * γ) =
      Real.sqrt 2 * Real.sqrt c * Real.sqrt γ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hsqrt_pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  have hsqrt_piγ : Real.sqrt (Real.pi * γ) = Real.sqrt Real.pi * Real.sqrt γ :=
    Real.sqrt_mul Real.pi_pos.le γ
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsγ : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have hsπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  rw [show -((2 * c * γ) / 2) = -(c * γ) by ring, hsqrt_split, hsqrt_pi, hsqrt_piγ]
  field_simp [hs2, hsc, hsγ, hsπ]
  rw [hs2_sq, hsc_sq]
  ring

/-- Explicit elementary antiderivative identity for
$\gamma \mapsto e^{-r \gamma} Q(\sqrt{2 c \gamma})$ on $(0, \infty)$ for every rate $r > 0$
and scale $c \ge 0$. -/
theorem hasDerivAt_exp_neg_mul_gaussianQ_sqrt_antideriv {r c γ : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (hγ : 0 < γ) :
    HasDerivAt
      (fun x : ℝ ↦
        -(r⁻¹) * Real.exp (-(r * x)) * gaussianQ (Real.sqrt (2 * c * x)) +
          r⁻¹ * Real.sqrt (c / (r + c)) * gaussianQ (Real.sqrt (2 * (r + c) * x)))
      (Real.exp (-(r * γ)) * gaussianQ (Real.sqrt (2 * c * γ))) γ := by
  have hexp : HasDerivAt (fun x : ℝ ↦ -(r⁻¹) * Real.exp (-(r * x)))
      (Real.exp (-(r * γ))) γ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(r * x))) (-r * Real.exp (-(r * γ))) γ := by
      have hneg : HasDerivAt (fun x : ℝ ↦ -(r * x)) (-r) γ := by
        simpa [neg_mul, id_eq] using (hasDerivAt_id γ).const_mul (-r)
      exact hneg.exp.congr_deriv (by ring)
    refine (h1.const_mul (-(r⁻¹))).congr_deriv ?_
    have hr0 : r ≠ 0 := hr.ne'
    field_simp [hr0]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · refine (hexp.mul_const (1 / 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
    · simp [gaussianQ_zero]
    · simp
  · have hrc : 0 < r + c := by linarith
    have hq1 := hasDerivAt_gaussianQ_sqrt_mul hc_pos hγ
    have hterm1 := hexp.mul hq1
    have hq2 := hasDerivAt_gaussianQ_sqrt_mul hrc hγ
    have hterm2 := hq2.const_mul (r⁻¹ * Real.sqrt (c / (r + c)))
    refine (hterm1.add hterm2).congr_deriv ?_
    have hsqrt_prod : Real.sqrt (c / (r + c)) * Real.sqrt (r + c) = Real.sqrt c := by
      rw [Real.sqrt_div hc_pos.le, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hrc).ne']
    have hexp_add : Real.exp (-(r * γ)) * Real.exp (-(c * γ)) = Real.exp (-((r + c) * γ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hcancel :
        -(r⁻¹) * Real.exp (-(r * γ)) *
            (-(Real.sqrt c / (2 * Real.sqrt (Real.pi * γ))) * Real.exp (-(c * γ))) +
          r⁻¹ * Real.sqrt (c / (r + c)) *
            (-(Real.sqrt (r + c) / (2 * Real.sqrt (Real.pi * γ))) *
              Real.exp (-((r + c) * γ))) = 0 := by
      calc
        -(r⁻¹) * Real.exp (-(r * γ)) *
              (-(Real.sqrt c / (2 * Real.sqrt (Real.pi * γ))) * Real.exp (-(c * γ))) +
            r⁻¹ * Real.sqrt (c / (r + c)) *
              (-(Real.sqrt (r + c) / (2 * Real.sqrt (Real.pi * γ))) *
                Real.exp (-((r + c) * γ)))
            = r⁻¹ * (Real.exp (-(r * γ)) * Real.exp (-(c * γ))) *
                (Real.sqrt c / (2 * Real.sqrt (Real.pi * γ))) -
              r⁻¹ * Real.exp (-((r + c) * γ)) *
                ((Real.sqrt (c / (r + c)) * Real.sqrt (r + c)) /
                  (2 * Real.sqrt (Real.pi * γ))) := by ring
        _ = 0 := by rw [hexp_add, hsqrt_prod]; ring
    linarith

/-! ### Integrability and Closed-Form Exponential Expectations -/

private def expQAntideriv (r c x : ℝ) : ℝ :=
  -(r⁻¹) * Real.exp (-(r * x)) * gaussianQ (Real.sqrt (2 * c * x)) +
    r⁻¹ * Real.sqrt (c / (r + c)) * gaussianQ (Real.sqrt (2 * (r + c) * x))

private lemma continuous_expQAntideriv (r c : ℝ) : Continuous (expQAntideriv r c) := by
  unfold expQAntideriv
  fun_prop

private lemma expQAntideriv_zero (r c : ℝ) :
    expQAntideriv r c 0 = -(r⁻¹) * ((1 - Real.sqrt (c / (r + c))) / 2) := by
  unfold expQAntideriv
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, Real.sqrt_zero, gaussianQ_zero]
  ring

private lemma tendsto_expQAntideriv_atTop {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    Tendsto (expQAntideriv r c) atTop (𝓝 0) := by
  unfold expQAntideriv
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(r * x))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun x : ℝ ↦ -(r * x)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hr)
    exact Real.tendsto_exp_atBot.comp hneg
  have hterm1 : Tendsto (fun x : ℝ ↦ -(r⁻¹) * Real.exp (-(r * x)) *
      gaussianQ (Real.sqrt (2 * c * x))) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun x : ℝ ↦ ‖-(r⁻¹) * Real.exp (-(r * x)) *
        gaussianQ (Real.sqrt (2 * c * x))‖) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hexp.const_mul (r⁻¹)) (fun x ↦ norm_nonneg _) (fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_inv,
        abs_of_pos hr, abs_of_pos (Real.exp_pos _), abs_of_pos (gaussianQ_pos _)]
      exact mul_le_of_le_one_right (mul_nonneg (inv_nonneg.mpr hr.le) (Real.exp_nonneg _))
        (gaussianQ_lt_one _).le
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hterm2 : Tendsto (fun x : ℝ ↦ r⁻¹ * Real.sqrt (c / (r + c)) *
      gaussianQ (Real.sqrt (2 * (r + c) * x))) atTop (𝓝 0) := by
    have h2rc : 0 < 2 * (r + c) := by linarith
    have harg : Tendsto (fun x : ℝ ↦ Real.sqrt (2 * (r + c) * x)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop h2rc)
    have hq := tendsto_gaussianQ_atTop.comp harg
    simpa using hq.const_mul (r⁻¹ * Real.sqrt (c / (r + c)))
  simpa using hterm1.add hterm2

/-- The Rayleigh-fading Gaussian-tail integrand
$\gamma \mapsto r e^{-r \gamma} Q(\sqrt{2 c \gamma})$ is Lebesgue integrable on $(0, \infty)$ for
every $r > 0$ and $c \ge 0$. -/
theorem integrableOn_exp_mul_gaussianQ_sqrt {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    IntegrableOn (fun γ ↦ r * Real.exp (-(r * γ)) * gaussianQ (Real.sqrt (2 * c * γ)))
      (Set.Ioi 0) := by
  have hbase : IntegrableOn (fun γ ↦ Real.exp (-(r * γ)) * gaussianQ (Real.sqrt (2 * c * γ)))
      (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg (continuous_expQAntideriv r c).continuousWithinAt
      (fun γ hγ ↦ hasDerivAt_exp_neg_mul_gaussianQ_sqrt_antideriv hr hc hγ)
      (fun γ _ ↦ mul_nonneg (Real.exp_nonneg _) (gaussianQ_nonneg _))
      (tendsto_expQAntideriv_atTop hr hc)
  have hfun : (fun γ ↦ r * Real.exp (-(r * γ)) * gaussianQ (Real.sqrt (2 * c * γ))) =
      fun γ ↦ r * (Real.exp (-(r * γ)) * gaussianQ (Real.sqrt (2 * c * γ))) := by
    funext γ
    ring
  rw [hfun]
  exact hbase.const_mul r

/-- The composite Gaussian tail function $\gamma \mapsto Q(\sqrt{2 c \gamma})$ is integrable under
`expMeasure r` for every $r > 0$ and $c \ge 0$. -/
theorem integrable_gaussianQ_sqrt_expMeasure {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    Integrable (fun γ ↦ gaussianQ (Real.sqrt (2 * c * γ))) (expMeasure r) := by
  rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr]
  have hfun : (fun x ↦ (r * Real.exp (-(r * x))) • gaussianQ (Real.sqrt (2 * c * x))) =
      fun γ ↦ r * Real.exp (-(r * γ)) * gaussianQ (Real.sqrt (2 * c * γ)) := by
    funext γ
    simp [smul_eq_mul]
  rw [hfun]
  exact integrableOn_exp_mul_gaussianQ_sqrt hr hc

/-- Closed-form improper integral of $\gamma \mapsto r e^{-r \gamma} Q(\sqrt{2 c \gamma})$ over
$(0, \infty)$ for $r > 0$ and $c \ge 0$. -/
theorem integral_Ioi_exp_mul_gaussianQ_sqrt {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    ∫ γ in Set.Ioi (0 : ℝ), r * Real.exp (-(r * γ)) * gaussianQ (Real.sqrt (2 * c * γ)) =
      (1 - Real.sqrt (c / (r + c))) / 2 := by
  have hbase :
      ∫ γ in Set.Ioi (0 : ℝ), Real.exp (-(r * γ)) * gaussianQ (Real.sqrt (2 * c * γ)) =
        0 - expQAntideriv r c 0 :=
    integral_Ioi_of_hasDerivAt_of_nonneg (continuous_expQAntideriv r c).continuousWithinAt
      (fun γ hγ ↦ hasDerivAt_exp_neg_mul_gaussianQ_sqrt_antideriv hr hc hγ)
      (fun γ _ ↦ mul_nonneg (Real.exp_nonneg _) (gaussianQ_nonneg _))
      (tendsto_expQAntideriv_atTop hr hc)
  have hmul :
      (∫ γ in Set.Ioi (0 : ℝ), r * Real.exp (-(r * γ)) * gaussianQ (Real.sqrt (2 * c * γ))) =
        r * ∫ γ in Set.Ioi (0 : ℝ), Real.exp (-(r * γ)) * gaussianQ (Real.sqrt (2 * c * γ)) := by
    simp_rw [mul_assoc]
    exact MeasureTheory.integral_const_mul r _
  rw [hmul, hbase, expQAntideriv_zero]
  have hr0 : r ≠ 0 := hr.ne'
  field_simp [hr0]
  ring

/-- Closed-form expectation of $\gamma \mapsto Q(\sqrt{2 c \gamma})$ under `expMeasure r` for
$r > 0$ and $c \ge 0$. -/
theorem integral_gaussianQ_sqrt_two_mul_expMeasure {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r = (1 - Real.sqrt (c / (r + c))) / 2 := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  have hfun : (fun x ↦ (r * Real.exp (-(r * x))) • gaussianQ (Real.sqrt (2 * c * x))) =
      fun γ ↦ r * Real.exp (-(r * γ)) * gaussianQ (Real.sqrt (2 * c * γ)) := by
    funext γ
    simp [smul_eq_mul]
  rw [hfun]
  exact integral_Ioi_exp_mul_gaussianQ_sqrt hr hc

/-- Mean-parametrized form of `ProbabilityTheory.integral_gaussianQ_sqrt_two_mul_expMeasure`:
for mean $\sigma^2 > 0$ ($r = \sigma^{-2}$) and $c \ge 0$, the expectation equals
$\frac{1}{2}(1 - \sqrt{c \sigma^2 / (1 + c \sigma^2)})$. -/
theorem integral_gaussianQ_sqrt_expMeasure_inv {σSq c : ℝ} (hσ : 0 < σSq) (hc : 0 ≤ c) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure σSq⁻¹ =
      (1 - Real.sqrt (c * σSq / (1 + c * σSq))) / 2 := by
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure (inv_pos.mpr hσ) hc]
  have hσ0 : σSq ≠ 0 := hσ.ne'
  have hfrac : c / (σSq⁻¹ + c) = c * σSq / (1 + c * σSq) := by
    field_simp [hσ0]
  rw [hfrac]

/-- A random variable $\Gamma$ with law `expMeasure r` ($r > 0$) composes with
$\gamma \mapsto Q(\sqrt{2 c \gamma})$ ($c \ge 0$) to an integrable random variable. -/
theorem HasLaw.integrable_gaussianQ_sqrt_expMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Γ : Ω → ℝ} {r c : ℝ} (hΓ : HasLaw Γ (expMeasure r) P)
    (hr : 0 < r) (hc : 0 ≤ c) :
    Integrable (fun ω ↦ gaussianQ (Real.sqrt (2 * c * Γ ω))) P :=
  hΓ.integrable_fun_comp (_root_.ProbabilityTheory.integrable_gaussianQ_sqrt_expMeasure hr hc)

/-- Closed-form expectation of $\omega \mapsto Q(\sqrt{2 c \Gamma(\omega)})$ for any random
variable $\Gamma$ having exponential law `expMeasure r` ($r > 0$, $c \ge 0$). -/
theorem HasLaw.integral_gaussianQ_sqrt_expMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Γ : Ω → ℝ} {r c : ℝ} (hΓ : HasLaw Γ (expMeasure r) P)
    (hr : 0 < r) (hc : 0 ≤ c) :
    ∫ ω, gaussianQ (Real.sqrt (2 * c * Γ ω)) ∂P = (1 - Real.sqrt (c / (r + c))) / 2 := by
  have hcont : Continuous (fun γ : ℝ ↦ gaussianQ (Real.sqrt (2 * c * γ))) := by fun_prop
  calc
    ∫ ω, gaussianQ (Real.sqrt (2 * c * Γ ω)) ∂P
        = ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r := by
      simpa [Function.comp_def] using hΓ.integral_comp hcont.aestronglyMeasurable
    _ = (1 - Real.sqrt (c / (r + c))) / 2 :=
      _root_.ProbabilityTheory.integral_gaussianQ_sqrt_two_mul_expMeasure hr hc

/-- Mean-parametrized `HasLaw` form: if $\Gamma$ has law `expMeasure σSq⁻¹` with $\sigma^2 > 0$,
then $\mathbb{E}[Q(\sqrt{2 c \Gamma})] = \frac{1}{2}(1 - \sqrt{c \sigma^2 / (1 + c \sigma^2)})$.
-/
theorem HasLaw.integral_gaussianQ_sqrt_expMeasure_inv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Γ : Ω → ℝ} {σSq c : ℝ} (hΓ : HasLaw Γ (expMeasure σSq⁻¹) P)
    (hσ : 0 < σSq) (hc : 0 ≤ c) :
    ∫ ω, gaussianQ (Real.sqrt (2 * c * Γ ω)) ∂P =
      (1 - Real.sqrt (c * σSq / (1 + c * σSq))) / 2 := by
  rw [hΓ.integral_gaussianQ_sqrt_expMeasure (inv_pos.mpr hσ) hc]
  have hσ0 : σSq ≠ 0 := hσ.ne'
  have hfrac : c / (σSq⁻¹ + c) = c * σSq / (1 + c * σSq) := by
    field_simp [hσ0]
  rw [hfrac]

/-! ### Finite Linear Combinations, Boundaries, and Uniform Bounds -/

/-- Closed-form exponential expectation of a finite weighted sum of scaled Gaussian tail functions
$\gamma \mapsto \sum_{q \in s} w_q\,Q(\sqrt{2 c_q \gamma})$ under `expMeasure r`. -/
theorem integral_sum_gaussianQ_sqrt_expMeasure {ι : Type*} (s : Finset ι) (w c : ι → ℝ)
    {r : ℝ} (hr : 0 < r) (hc : ∀ q ∈ s, 0 ≤ c q) :
    ∫ γ, (∑ q ∈ s, w q * gaussianQ (Real.sqrt (2 * c q * γ))) ∂expMeasure r =
      ∑ q ∈ s, w q * ((1 - Real.sqrt (c q / (r + c q))) / 2) := by
  have hint : ∀ q ∈ s, Integrable (fun γ ↦ w q * gaussianQ (Real.sqrt (2 * c q * γ)))
      (expMeasure r) :=
    fun q hq ↦ (integrable_gaussianQ_sqrt_expMeasure hr (hc q hq)).const_mul (w q)
  rw [MeasureTheory.integral_finsetSum s hint]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [MeasureTheory.integral_const_mul,
    integral_gaussianQ_sqrt_two_mul_expMeasure hr (hc q hq)]

/-- `HasLaw` counterpart of `ProbabilityTheory.integral_sum_gaussianQ_sqrt_expMeasure`. -/
theorem HasLaw.integral_sum_gaussianQ_sqrt_expMeasure {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Γ : Ω → ℝ} {r : ℝ} (s : Finset ι) (w c : ι → ℝ)
    (hΓ : HasLaw Γ (expMeasure r) P) (hr : 0 < r) (hc : ∀ q ∈ s, 0 ≤ c q) :
    ∫ ω, (∑ q ∈ s, w q * gaussianQ (Real.sqrt (2 * c q * Γ ω))) ∂P =
      ∑ q ∈ s, w q * ((1 - Real.sqrt (c q / (r + c q))) / 2) := by
  have hint : ∀ q ∈ s, Integrable (fun ω ↦ w q * gaussianQ (Real.sqrt (2 * c q * Γ ω))) P :=
    fun q hq ↦ (hΓ.integrable_gaussianQ_sqrt_expMeasure hr (hc q hq)).const_mul (w q)
  rw [MeasureTheory.integral_finsetSum s hint]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [MeasureTheory.integral_const_mul, hΓ.integral_gaussianQ_sqrt_expMeasure hr (hc q hq)]

/-- Boundary case $c = 0$: the exponential expectation equals $1 / 2$ for every rate $r > 0$. -/
theorem integral_gaussianQ_sqrt_expMeasure_zero_scale {r : ℝ} (hr : 0 < r) :
    ∫ γ, gaussianQ (Real.sqrt (2 * 0 * γ)) ∂expMeasure r = 1 / 2 := by
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure hr le_rfl]
  simp

/-- Positivity of the Rayleigh-fading Gaussian-tail expectation for every $r > 0$ and $c \ge 0$. -/
theorem integral_gaussianQ_sqrt_expMeasure_pos {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    0 < ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r := by
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure hr hc]
  have hlt : c / (r + c) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hsqrt_lt : Real.sqrt (c / (r + c)) < 1 := by
    simpa using Real.sqrt_lt_sqrt (div_nonneg hc (by linarith)) hlt
  linarith

/-- Non-strict upper bound $1 / 2$ for the exponential expectation when $r > 0$ and $c \ge 0$. -/
theorem integral_gaussianQ_sqrt_expMeasure_le_half {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r ≤ 1 / 2 := by
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure hr hc]
  linarith [Real.sqrt_nonneg (c / (r + c))]

/-- Strict upper bound $< 1 / 2$ for the exponential expectation when $r > 0$ and $c > 0$. -/
theorem integral_gaussianQ_sqrt_expMeasure_lt_half {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r < 1 / 2 := by
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure hr hc.le]
  have hpos : 0 < Real.sqrt (c / (r + c)) := Real.sqrt_pos.mpr (div_pos hc (by linarith))
  linarith

/-! ### Monotonicity and High-SNR Asymptotic Limits -/

/-- Increasing the exponential rate $r$ (equivalently, decreasing the mean SNR) increases the
Rayleigh-fading Gaussian-tail expectation. -/
theorem integral_gaussianQ_sqrt_expMeasure_mono_rate {r₁ r₂ c : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hc : 0 ≤ c) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r₁ ≤
      ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r₂ := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure hr₁ hc,
    integral_gaussianQ_sqrt_two_mul_expMeasure hr₂ hc]
  have hdiv : c / (r₂ + c) ≤ c / (r₁ + c) :=
    div_le_div_of_nonneg_left hc (by linarith) (by linarith)
  have hsqrt : Real.sqrt (c / (r₂ + c)) ≤ Real.sqrt (c / (r₁ + c)) :=
    Real.sqrt_le_sqrt hdiv
  linarith

/-- Strict rate monotonicity when $c > 0$ and $r_1 < r_2$. -/
theorem integral_gaussianQ_sqrt_expMeasure_strictMono_rate {r₁ r₂ c : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hc : 0 < c) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r₁ <
      ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r₂ := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure hr₁ hc.le,
    integral_gaussianQ_sqrt_two_mul_expMeasure hr₂ hc.le]
  have hdiv : c / (r₂ + c) < c / (r₁ + c) :=
    div_lt_div_of_pos_left hc (by linarith) (by linarith)
  have hsqrt : Real.sqrt (c / (r₂ + c)) < Real.sqrt (c / (r₁ + c)) :=
    Real.sqrt_lt_sqrt (div_nonneg hc.le (by linarith)) hdiv
  linarith

/-- Mean-parametrized antitonicity: increasing the mean $\sigma^2 > 0$ decreases the
Rayleigh-fading Gaussian-tail expectation. -/
theorem integral_gaussianQ_sqrt_expMeasure_inv_anti {σ₁ σ₂ c : ℝ}
    (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂) (hc : 0 ≤ c) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure σ₂⁻¹ ≤
      ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure σ₁⁻¹ :=
  integral_gaussianQ_sqrt_expMeasure_mono_rate (inv_pos.mpr (lt_of_lt_of_le hσ₁ hσ))
    (inv_anti₀ hσ₁ hσ) hc

/-- Strict mean-parametrized antitonicity when $c > 0$ and $0 < \sigma_1 < \sigma_2$. -/
theorem integral_gaussianQ_sqrt_expMeasure_inv_strictAnti {σ₁ σ₂ c : ℝ}
    (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂) (hc : 0 < c) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure σ₂⁻¹ <
      ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure σ₁⁻¹ :=
  integral_gaussianQ_sqrt_expMeasure_strictMono_rate (inv_pos.mpr (hσ₁.trans hσ))
    (inv_strictAnti₀ hσ₁ hσ) hc

/-- Increasing the scale $c \ge 0$ decreases the Rayleigh-fading Gaussian-tail expectation. -/
theorem integral_gaussianQ_sqrt_expMeasure_anti_scale {r c₁ c₂ : ℝ}
    (hr : 0 < r) (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c₂ * γ)) ∂expMeasure r ≤
      ∫ γ, gaussianQ (Real.sqrt (2 * c₁ * γ)) ∂expMeasure r := by
  have hc₂ : 0 ≤ c₂ := hc₁.trans hc
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure hr hc₁,
    integral_gaussianQ_sqrt_two_mul_expMeasure hr hc₂]
  have hdiv : c₁ / (r + c₁) ≤ c₂ / (r + c₂) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hsqrt : Real.sqrt (c₁ / (r + c₁)) ≤ Real.sqrt (c₂ / (r + c₂)) :=
    Real.sqrt_le_sqrt hdiv
  linarith

/-- Strict scale antitonicity when $r > 0$ and $0 \le c_1 < c_2$. -/
theorem integral_gaussianQ_sqrt_expMeasure_strictAnti_scale {r c₁ c₂ : ℝ}
    (hr : 0 < r) (hc₁ : 0 ≤ c₁) (hc : c₁ < c₂) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c₂ * γ)) ∂expMeasure r <
      ∫ γ, gaussianQ (Real.sqrt (2 * c₁ * γ)) ∂expMeasure r := by
  have hc₂ : 0 ≤ c₂ := hc₁.trans hc.le
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure hr hc₁,
    integral_gaussianQ_sqrt_two_mul_expMeasure hr hc₂]
  have hdiv : c₁ / (r + c₁) < c₂ / (r + c₂) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hsqrt : Real.sqrt (c₁ / (r + c₁)) < Real.sqrt (c₂ / (r + c₂)) :=
    Real.sqrt_lt_sqrt (div_nonneg hc₁ (by linarith)) hdiv
  linarith

/-- High-SNR asymptotic limit: for $c > 0$, as $r \to 0^+$, the exponential expectation of
$Q(\sqrt{2 c \gamma})$ vanishes. -/
theorem tendsto_integral_gaussianQ_sqrt_expMeasure_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r ↦ ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hclosed : Tendsto (fun r : ℝ ↦ (1 - Real.sqrt (c / (r + c))) / 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hadd : Tendsto (fun r : ℝ ↦ r + c) (𝓝[>] (0 : ℝ)) (𝓝 (0 + c)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).add tendsto_const_nhds
    rw [zero_add] at hadd
    have hdiv : Tendsto (fun r : ℝ ↦ c / (r + c)) (𝓝[>] (0 : ℝ)) (𝓝 (c / c)) :=
      tendsto_const_nhds.div hadd hc.ne'
    rw [div_self hc.ne'] at hdiv
    have hsqrt : Tendsto (fun r : ℝ ↦ Real.sqrt (c / (r + c))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hdiv
    have hlim : Tendsto (fun r : ℝ ↦ (1 - Real.sqrt (c / (r + c))) / 2)
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 - 1) / 2)) :=
      (tendsto_const_nhds.sub hsqrt).div_const 2
    simpa using hlim
  refine hclosed.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (integral_gaussianQ_sqrt_two_mul_expMeasure hr hc.le).symm

/-- Mean-parametrized high-SNR asymptotic limit: for $c > 0$, as $\sigma^2 \to +\infty$, the
exponential expectation under `expMeasure σSq⁻¹` tends to $0$. -/
theorem tendsto_integral_gaussianQ_sqrt_expMeasure_inv_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σSq : ℝ ↦ ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure σSq⁻¹)
      atTop (𝓝 0) :=
  (tendsto_integral_gaussianQ_sqrt_expMeasure_nhdsGT_zero hc).comp tendsto_inv_atTop_nhdsGT_zero

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity evaluation at unit rate and unit scale ($r = 1$, $c = 1$). -/
theorem integral_gaussianQ_sqrt_expMeasure_one_one :
    ∫ γ, gaussianQ (Real.sqrt (2 * 1 * γ)) ∂expMeasure 1 = (1 - Real.sqrt (1 / 2)) / 2 := by
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure one_pos zero_le_one]
  norm_num

/-- Exact rational evaluation at $r = 3$, $c = 1$, giving $1 / 4$. -/
theorem integral_gaussianQ_sqrt_expMeasure_three_one :
    ∫ γ, gaussianQ (Real.sqrt (2 * 1 * γ)) ∂expMeasure 3 = 1 / 4 := by
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure (by norm_num) zero_le_one]
  have hsq : Real.sqrt ((1 : ℝ) / (3 + 1)) = 1 / 2 := by
    rw [show (1 : ℝ) / (3 + 1) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

/-- Boundary sharpness at nonpositive rate $r \le 0$: `expMeasure r = 0`, so the integral
vanishes identically. -/
theorem integral_gaussianQ_sqrt_expMeasure_nonpos {r : ℝ} (hr : r ≤ 0) (c : ℝ) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r = 0 := by
  rw [expMeasure_of_nonpos hr, integral_zero_measure]

/-- Separation witness showing that the boundary limit $1 / 2$ at $c = 0$ fails when $r \le 0$. -/
theorem integral_gaussianQ_sqrt_expMeasure_nonpos_ne_half {r : ℝ} (hr : r ≤ 0) (c : ℝ) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r ≠ 1 / 2 := by
  rw [integral_gaussianQ_sqrt_expMeasure_nonpos hr c]
  norm_num

end ProbabilityTheory

end
