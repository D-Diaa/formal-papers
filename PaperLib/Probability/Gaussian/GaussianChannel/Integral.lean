module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Quadratic-Exponential Integrals, Two-Gaussian Convolutions, and Gaussian Product Calculus

This module provides reusable analytic and probabilistic formulas for one-dimensional Gaussian
channels: integrability and cocompact tail decay of polynomial-weighted quadratic exponentials,
exact closed-form interval, half-line, and full-line integrals of `exp (-a * x ^ 2 + b * x + c)`
and `x * exp (-a * x ^ 2 + b * x + c)`, closed-form two-Gaussian convolution-product integrals,
and the derivative and integrability calculus of finite products of polynomial-composed standard
Gaussian PDFs and CDFs.

## Main declarations

- **Quadratic-exponential integrability and tail decay**:
  `PaperLib.ProbabilityTheory.integrable_eval_mul_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integrable_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integrable_mul_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integrable_sq_mul_exp_quadratic`,
  `PaperLib.ProbabilityTheory.tendsto_eval_mul_exp_quadratic_cocompact`,
  `PaperLib.ProbabilityTheory.tendsto_eval_mul_exp_quadratic_atTop`,
  `PaperLib.ProbabilityTheory.tendsto_eval_mul_exp_quadratic_atBot`,
  `PaperLib.ProbabilityTheory.integrable_eval_mul_gaussianPDFReal`.
- **Closed-form quadratic-exponential integrals (`I₁`, `I₂`)**:
  `PaperLib.ProbabilityTheory.intervalIntegral_exp_quadratic`,
  `PaperLib.ProbabilityTheory.intervalIntegral_mul_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integral_Ioc_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integral_Ico_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integral_Ioo_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integral_Icc_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integral_Ioc_mul_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integral_Ico_mul_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integral_Ioo_mul_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integral_Icc_mul_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integral_Ioi_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integral_Ici_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integral_Iic_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integral_Iio_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integral_Ioi_mul_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integral_Ici_mul_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integral_Iic_mul_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integral_Iio_mul_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integral_exp_quadratic`,
  `PaperLib.ProbabilityTheory.integral_mul_exp_quadratic`.
- **Two-Gaussian convolution-product integrals and reflection compatibility**:
  `PaperLib.ProbabilityTheory.cdf_gaussianReal_zero_one_sub_cdf`,
  `PaperLib.ProbabilityTheory.gaussianPDFReal_comm`,
  `PaperLib.ProbabilityTheory.gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integrable_eval_mul_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integrable_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integrable_mul_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.intervalIntegral_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.intervalIntegral_mul_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_Ioc_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_Ico_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_Ioo_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_Icc_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_Ioc_mul_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_Ico_mul_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_Ioo_mul_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_Icc_mul_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_Ioi_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_Ici_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_Iic_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_Iio_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_Ioi_mul_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_Ici_mul_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_Iic_mul_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_Iio_mul_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_gaussianPDFReal_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_mul_gaussianPDFReal_mul_gaussianPDFReal`.
- **Products of polynomial-composed Gaussian PDFs and CDFs**:
  `PaperLib.ProbabilityTheory.prodGaussianDerivPoly`,
  `PaperLib.ProbabilityTheory.prodGaussianDerivPoly_def`,
  `PaperLib.ProbabilityTheory.prodGaussianDerivPoly_inl`,
  `PaperLib.ProbabilityTheory.prodGaussianDerivPoly_inr`,
  `PaperLib.ProbabilityTheory.prodGaussianDerivPdfExp`,
  `PaperLib.ProbabilityTheory.prodGaussianDerivPdfExp_def`,
  `PaperLib.ProbabilityTheory.prodGaussianDerivPdfExp_inl`,
  `PaperLib.ProbabilityTheory.prodGaussianDerivPdfExp_inr`,
  `PaperLib.ProbabilityTheory.prodGaussianDerivCdfExp`,
  `PaperLib.ProbabilityTheory.prodGaussianDerivCdfExp_def`,
  `PaperLib.ProbabilityTheory.prodGaussianDerivCdfExp_inl`,
  `PaperLib.ProbabilityTheory.prodGaussianDerivCdfExp_inr`,
  `PaperLib.ProbabilityTheory.hasDerivAt_prod_gaussianPDFReal_mul_cdf_poly`,
  `PaperLib.ProbabilityTheory.exists_hasDerivAt_prod_gaussianPDFReal_mul_cdf_poly`,
  `PaperLib.ProbabilityTheory.integrable_eval_mul_prod_gaussianPDFReal_mul_cdf`,
  `PaperLib.ProbabilityTheory.integrable_eval_mul_prodGaussianDeriv_summand`,
  `PaperLib.ProbabilityTheory.integrable_deriv_prod_gaussianPDFReal_mul_cdf_poly`,
  `PaperLib.ProbabilityTheory.integrable_eval_mul_deriv_prod_gaussianPDFReal_mul_cdf`.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Integrability and tail decay of quadratic exponentials -/

section QuadraticExpIntegrability

private lemma exp_quadratic_complete_sq {a : ℝ} (ha : 0 < a) (b c x : ℝ) :
    Real.exp (-a * x ^ 2 + b * x + c) =
      Real.exp (c + b ^ 2 / (4 * a)) * Real.exp (-a * (x - b / (2 * a)) ^ 2) := by
  rw [← Real.exp_add]
  congr 1
  field_simp [ha.ne']
  ring

/-- A real polynomial multiplied by a negative-leading quadratic exponential
`x ↦ p.eval x * exp (-a * x ^ 2 + b * x + c)` with `0 < a` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_eval_mul_exp_quadratic (p : Polynomial ℝ) {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Integrable (fun x : ℝ ↦ p.eval x * Real.exp (-a * x ^ 2 + b * x + c)) volume := by
  let w : ℝ≥0 := ⟨(2 * a)⁻¹, by positivity⟩
  have hw : w ≠ 0 := NNReal.coe_ne_zero.mp (inv_pos.mpr (by positivity)).ne'
  have hbase := (TauCeti.integrable_eval_mul_gaussianEnvelope (b / (2 * a)) p hw).const_mul
    (Real.exp (c + b ^ 2 / (4 * a)))
  refine hbase.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [exp_quadratic_complete_sq ha b c x]
  have hexp : -(x - b / (2 * a)) ^ 2 / (2 * (w : ℝ)) = -a * (x - b / (2 * a)) ^ 2 := by
    change -(x - b / (2 * a)) ^ 2 / (2 * (2 * a)⁻¹) = -a * (x - b / (2 * a)) ^ 2
    field_simp [ha.ne']
  rw [hexp]
  ring

/-- A negative-leading quadratic exponential `x ↦ exp (-a * x ^ 2 + b * x + c)` with `0 < a` is
Lebesgue-integrable on `ℝ`. -/
theorem integrable_exp_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2 + b * x + c)) volume := by
  simpa using integrable_eval_mul_exp_quadratic 1 ha b c

/-- The first moment integrand `x ↦ x * exp (-a * x ^ 2 + b * x + c)` with `0 < a` is
Lebesgue-integrable on `ℝ`. -/
theorem integrable_mul_exp_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Integrable (fun x : ℝ ↦ x * Real.exp (-a * x ^ 2 + b * x + c)) volume := by
  simpa using integrable_eval_mul_exp_quadratic Polynomial.X ha b c

/-- The second moment integrand `x ↦ x ^ 2 * exp (-a * x ^ 2 + b * x + c)` with `0 < a` is
Lebesgue-integrable on `ℝ`. -/
theorem integrable_sq_mul_exp_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2 + b * x + c)) volume := by
  refine (integrable_eval_mul_exp_quadratic (Polynomial.X ^ 2) ha b c).congr
    (ae_of_all _ fun x ↦ ?_)
  simp

private lemma abs_eval_le_sum_mul_one_add_pow (p : Polynomial ℝ) (x : ℝ) :
    |p.eval x| ≤ (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|) * (1 + |x| ^ p.natDegree) := by
  rw [p.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [abs_mul, abs_pow]
  have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : |x| ^ i ≤ 1 + |x| ^ p.natDegree := by
    rcases le_or_gt |x| 1 with hx | hx
    · linarith [pow_le_one₀ (abs_nonneg x) hx (n := i), pow_nonneg (abs_nonneg x) p.natDegree]
    · linarith [pow_le_pow_right₀ hx.le hi_le]
  exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)

/-- Any polynomial multiplied by a negative-leading quadratic exponential with `0 < a` tends to
`0` along `cocompact ℝ`. -/
theorem tendsto_eval_mul_exp_quadratic_cocompact (p : Polynomial ℝ) {a : ℝ} (ha : 0 < a)
    (b c : ℝ) :
    Tendsto (fun x : ℝ ↦ p.eval x * Real.exp (-a * x ^ 2 + b * x + c)) (cocompact ℝ) (𝓝 0) := by
  set C : ℝ := (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|) *
    Real.exp (c + b ^ 2 / (2 * a))
  have h0 : Tendsto (fun x : ℝ ↦ |x| ^ (0 : ℝ) * Real.exp (-(a / 2) * x ^ 2))
      (cocompact ℝ) (𝓝 0) :=
    tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (half_pos ha) 0
  have hd : Tendsto (fun x : ℝ ↦ |x| ^ (p.natDegree : ℝ) * Real.exp (-(a / 2) * x ^ 2))
      (cocompact ℝ) (𝓝 0) :=
    tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (half_pos ha) (p.natDegree : ℝ)
  have hmaj : Tendsto
      (fun x : ℝ ↦ C * ((1 + |x| ^ p.natDegree) * Real.exp (-(a / 2) * x ^ 2)))
      (cocompact ℝ) (𝓝 0) := by
    have hsum : Tendsto (fun x : ℝ ↦
        |x| ^ (0 : ℝ) * Real.exp (-(a / 2) * x ^ 2) +
          |x| ^ (p.natDegree : ℝ) * Real.exp (-(a / 2) * x ^ 2)) (cocompact ℝ) (𝓝 0) := by
      simpa only [add_zero] using h0.add hd
    have hmul := hsum.const_mul C
    rw [mul_zero] at hmul
    exact hmul.congr fun x ↦ by
      simp only [Real.rpow_zero, Real.rpow_natCast]
      ring
  refine squeeze_zero_norm (fun x ↦ ?_) hmaj
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hquad : -a * x ^ 2 + b * x + c ≤ -(a / 2) * x ^ 2 + (c + b ^ 2 / (2 * a)) := by
    have hsq : 0 ≤ (a * x - b) ^ 2 / (2 * a) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : -(a / 2) * x ^ 2 + (c + b ^ 2 / (2 * a)) - (-a * x ^ 2 + b * x + c) =
        (a * x - b) ^ 2 / (2 * a) := by
      field_simp [ha.ne']
      ring
    linarith
  have hexp : Real.exp (-a * x ^ 2 + b * x + c) ≤
      Real.exp (c + b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * x ^ 2) := by
    calc Real.exp (-a * x ^ 2 + b * x + c)
        ≤ Real.exp (-(a / 2) * x ^ 2 + (c + b ^ 2 / (2 * a))) := Real.exp_le_exp.mpr hquad
      _ = Real.exp (c + b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * x ^ 2) := by
          rw [add_comm, Real.exp_add]
  calc |p.eval x| * Real.exp (-a * x ^ 2 + b * x + c)
      ≤ ((∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|) * (1 + |x| ^ p.natDegree)) *
          (Real.exp (c + b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * x ^ 2)) :=
        mul_le_mul (abs_eval_le_sum_mul_one_add_pow p x) hexp (Real.exp_pos _).le (by positivity)
    _ = C * ((1 + |x| ^ p.natDegree) * Real.exp (-(a / 2) * x ^ 2)) := by
        dsimp only [C]
        ring

/-- Any polynomial multiplied by a negative-leading quadratic exponential with `0 < a` tends to
`0` as `x → +∞`. -/
theorem tendsto_eval_mul_exp_quadratic_atTop (p : Polynomial ℝ) {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Tendsto (fun x : ℝ ↦ p.eval x * Real.exp (-a * x ^ 2 + b * x + c)) atTop (𝓝 0) :=
  (tendsto_eval_mul_exp_quadratic_cocompact p ha b c).mono_left atTop_le_cocompact

/-- Any polynomial multiplied by a negative-leading quadratic exponential with `0 < a` tends to
`0` as `x → -∞`. -/
theorem tendsto_eval_mul_exp_quadratic_atBot (p : Polynomial ℝ) {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Tendsto (fun x : ℝ ↦ p.eval x * Real.exp (-a * x ^ 2 + b * x + c)) atBot (𝓝 0) :=
  (tendsto_eval_mul_exp_quadratic_cocompact p ha b c).mono_left atBot_le_cocompact

/-- A real polynomial weighted by a nondegenerate Gaussian density `gaussianPDFReal m v` (`v ≠ 0`)
is Lebesgue-integrable on `ℝ`. -/
theorem integrable_eval_mul_gaussianPDFReal (p : Polynomial ℝ) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x : ℝ ↦ p.eval x * gaussianPDFReal m v x) volume := by
  have h := (TauCeti.integrable_eval_mul_gaussianEnvelope m p hv).const_mul
    (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [gaussianPDFReal_def]
  ring

end QuadraticExpIntegrability

/-! ### Closed-form quadratic-exponential integrals -/

section QuadraticExpClosedForms

private lemma hasDerivAt_exp_quadratic_antideriv {a : ℝ} (ha : 0 < a) (b c x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ Real.sqrt (Real.pi / a) * Real.exp (c + b ^ 2 / (4 * a)) *
        cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (t - b / (2 * a))))
      (Real.exp (-a * x ^ 2 + b * x + c)) x := by
  have hc : HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * a) * (t - b / (2 * a)))
      (Real.sqrt (2 * a)) x := by
    simpa using ((hasDerivAt_id' x).sub_const (b / (2 * a))).const_mul (Real.sqrt (2 * a))
  have hcdf := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    (Real.sqrt (2 * a) * (x - b / (2 * a)))).comp x hc
  refine (hcdf.const_mul (Real.sqrt (Real.pi / a) * Real.exp (c + b ^ 2 / (4 * a)))).congr_deriv
    ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, exp_quadratic_complete_sq ha b c x]
  have hsq : -(Real.sqrt (2 * a) * (x - b / (2 * a))) ^ 2 / 2 =
      -a * (x - b / (2 * a)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hconst : Real.sqrt (Real.pi / a) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * a) = 1 := by
    have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
    field_simp [hsp, (Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [show -((Real.sqrt (2 * a) * (x - b / (2 * a))) ^ 2 / 2) =
      -(Real.sqrt (2 * a) * (x - b / (2 * a))) ^ 2 / 2 by ring, hsq]
  calc Real.sqrt (Real.pi / a) * Real.exp (c + b ^ 2 / (4 * a)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-a * (x - b / (2 * a)) ^ 2) *
          Real.sqrt (2 * a))
      = (Real.sqrt (Real.pi / a) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * a)) *
          (Real.exp (c + b ^ 2 / (4 * a)) * Real.exp (-a * (x - b / (2 * a)) ^ 2)) := by ring
    _ = Real.exp (c + b ^ 2 / (4 * a)) * Real.exp (-a * (x - b / (2 * a)) ^ 2) := by
        rw [hconst, one_mul]

/-- Closed-form interval integral `I₁` of a negative-leading quadratic exponential (`0 < a`) over
`A..B`, expressed in terms of the standard Gaussian CDF. -/
theorem intervalIntegral_exp_quadratic {a : ℝ} (ha : 0 < a) (b c A B : ℝ) :
    ∫ x in A..B, Real.exp (-a * x ^ 2 + b * x + c) =
      Real.sqrt (Real.pi / a) * Real.exp (c + b ^ 2 / (4 * a)) *
        (cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (B - b / (2 * a))) -
          cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (A - b / (2 * a)))) := by
  have hint := (integrable_exp_quadratic ha b c).intervalIntegrable (a := A) (b := B)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_exp_quadratic_antideriv ha b c x) hint]
  ring

/-- Closed-form interval integral `I₂` of `x * exp (-a * x ^ 2 + b * x + c)` (`0 < a`) over
`A..B`, relating the first moment to `I₁` and the boundary exponential terms. -/
theorem intervalIntegral_mul_exp_quadratic {a : ℝ} (ha : 0 < a) (b c A B : ℝ) :
    ∫ x in A..B, x * Real.exp (-a * x ^ 2 + b * x + c) =
      (1 / (2 * a)) * (b * (∫ x in A..B, Real.exp (-a * x ^ 2 + b * x + c)) -
        (Real.exp (-a * B ^ 2 + b * B + c) - Real.exp (-a * A ^ 2 + b * A + c))) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t ^ 2 + b * t + c))
      ((-2 * a * x + b) * Real.exp (-a * x ^ 2 + b * x + c)) x := fun x ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ -a * t ^ 2 + b * t + c) (-2 * a * x + b) x := by
      simpa [mul_assoc] using
        ((((hasDerivAt_pow 2 x).const_mul (-a)).add ((hasDerivAt_id' x).const_mul b)).add_const
          c).congr_deriv (by ring)
    exact harg.exp.congr_deriv (by ring)
  have h1 : IntervalIntegrable (fun x : ℝ ↦ -2 * a * (x * Real.exp (-a * x ^ 2 + b * x + c)))
      volume A B :=
    ((integrable_mul_exp_quadratic ha b c).const_mul (-2 * a)).intervalIntegrable
  have h2 : IntervalIntegrable (fun x : ℝ ↦ b * Real.exp (-a * x ^ 2 + b * x + c)) volume A B :=
    ((integrable_exp_quadratic ha b c).const_mul b).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := A) (b := B)
    (fun x _ ↦ hderiv x) (by simpa only [add_mul, mul_assoc] using h1.add h2)
  have hlin : (∫ x in A..B, (-2 * a * x + b) * Real.exp (-a * x ^ 2 + b * x + c)) =
      -2 * a * (∫ x in A..B, x * Real.exp (-a * x ^ 2 + b * x + c)) +
        b * (∫ x in A..B, Real.exp (-a * x ^ 2 + b * x + c)) := by
    simp_rw [add_mul,
      show ∀ x : ℝ, -2 * a * x * Real.exp (-a * x ^ 2 + b * x + c) =
        -2 * a * (x * Real.exp (-a * x ^ 2 + b * x + c)) by intro x; ring]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hlin] at hftc
  have ha_ne : (2 * a : ℝ) ≠ 0 := by positivity
  rw [one_div_mul_eq_div, eq_div_iff ha_ne]
  linear_combination -hftc

/-- Closed-form set integral of `exp (-a * x ^ 2 + b * x + c)` (`0 < a`) over `Set.Ioc A B`
when `A ≤ B`. -/
theorem integral_Ioc_exp_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) {A B : ℝ} (hAB : A ≤ B) :
    ∫ x in Set.Ioc A B, Real.exp (-a * x ^ 2 + b * x + c) =
      Real.sqrt (Real.pi / a) * Real.exp (c + b ^ 2 / (4 * a)) *
        (cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (B - b / (2 * a))) -
          cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (A - b / (2 * a)))) := by
  rw [← intervalIntegral.integral_of_le hAB]
  exact intervalIntegral_exp_quadratic ha b c A B

/-- Closed-form set integral of `exp (-a * x ^ 2 + b * x + c)` (`0 < a`) over `Set.Ico A B`
when `A ≤ B`. -/
theorem integral_Ico_exp_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) {A B : ℝ} (hAB : A ≤ B) :
    ∫ x in Set.Ico A B, Real.exp (-a * x ^ 2 + b * x + c) =
      Real.sqrt (Real.pi / a) * Real.exp (c + b ^ 2 / (4 * a)) *
        (cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (B - b / (2 * a))) -
          cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (A - b / (2 * a)))) := by
  rw [integral_Ico_eq_integral_Ioc]
  exact integral_Ioc_exp_quadratic ha b c hAB

/-- Closed-form set integral of `exp (-a * x ^ 2 + b * x + c)` (`0 < a`) over `Set.Ioo A B`
when `A ≤ B`. -/
theorem integral_Ioo_exp_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) {A B : ℝ} (hAB : A ≤ B) :
    ∫ x in Set.Ioo A B, Real.exp (-a * x ^ 2 + b * x + c) =
      Real.sqrt (Real.pi / a) * Real.exp (c + b ^ 2 / (4 * a)) *
        (cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (B - b / (2 * a))) -
          cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (A - b / (2 * a)))) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact integral_Ioc_exp_quadratic ha b c hAB

/-- Closed-form set integral of `exp (-a * x ^ 2 + b * x + c)` (`0 < a`) over `Set.Icc A B`
when `A ≤ B`. -/
theorem integral_Icc_exp_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) {A B : ℝ} (hAB : A ≤ B) :
    ∫ x in Set.Icc A B, Real.exp (-a * x ^ 2 + b * x + c) =
      Real.sqrt (Real.pi / a) * Real.exp (c + b ^ 2 / (4 * a)) *
        (cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (B - b / (2 * a))) -
          cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (A - b / (2 * a)))) := by
  rw [integral_Icc_eq_integral_Ioc]
  exact integral_Ioc_exp_quadratic ha b c hAB

/-- Closed-form set integral of `x * exp (-a * x ^ 2 + b * x + c)` (`0 < a`) over `Set.Ioc A B`
when `A ≤ B`. -/
theorem integral_Ioc_mul_exp_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) {A B : ℝ} (hAB : A ≤ B) :
    ∫ x in Set.Ioc A B, x * Real.exp (-a * x ^ 2 + b * x + c) =
      (1 / (2 * a)) * (b * (∫ x in Set.Ioc A B, Real.exp (-a * x ^ 2 + b * x + c)) -
        (Real.exp (-a * B ^ 2 + b * B + c) - Real.exp (-a * A ^ 2 + b * A + c))) := by
  rw [← intervalIntegral.integral_of_le hAB, ← intervalIntegral.integral_of_le hAB]
  exact intervalIntegral_mul_exp_quadratic ha b c A B

/-- Closed-form set integral of `x * exp (-a * x ^ 2 + b * x + c)` (`0 < a`) over `Set.Ico A B`
when `A ≤ B`. -/
theorem integral_Ico_mul_exp_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) {A B : ℝ} (hAB : A ≤ B) :
    ∫ x in Set.Ico A B, x * Real.exp (-a * x ^ 2 + b * x + c) =
      (1 / (2 * a)) * (b * (∫ x in Set.Ico A B, Real.exp (-a * x ^ 2 + b * x + c)) -
        (Real.exp (-a * B ^ 2 + b * B + c) - Real.exp (-a * A ^ 2 + b * A + c))) := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc]
  exact integral_Ioc_mul_exp_quadratic ha b c hAB

/-- Closed-form set integral of `x * exp (-a * x ^ 2 + b * x + c)` (`0 < a`) over `Set.Ioo A B`
when `A ≤ B`. -/
theorem integral_Ioo_mul_exp_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) {A B : ℝ} (hAB : A ≤ B) :
    ∫ x in Set.Ioo A B, x * Real.exp (-a * x ^ 2 + b * x + c) =
      (1 / (2 * a)) * (b * (∫ x in Set.Ioo A B, Real.exp (-a * x ^ 2 + b * x + c)) -
        (Real.exp (-a * B ^ 2 + b * B + c) - Real.exp (-a * A ^ 2 + b * A + c))) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact integral_Ioc_mul_exp_quadratic ha b c hAB

/-- Closed-form set integral of `x * exp (-a * x ^ 2 + b * x + c)` (`0 < a`) over `Set.Icc A B`
when `A ≤ B`. -/
theorem integral_Icc_mul_exp_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) {A B : ℝ} (hAB : A ≤ B) :
    ∫ x in Set.Icc A B, x * Real.exp (-a * x ^ 2 + b * x + c) =
      (1 / (2 * a)) * (b * (∫ x in Set.Icc A B, Real.exp (-a * x ^ 2 + b * x + c)) -
        (Real.exp (-a * B ^ 2 + b * B + c) - Real.exp (-a * A ^ 2 + b * A + c))) := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  exact integral_Ioc_mul_exp_quadratic ha b c hAB

private lemma tendsto_sqrt_mul_sub_atTop {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.sqrt (2 * a) * (x - s)) atTop atTop :=
  Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by positivity))
    (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-s) tendsto_id)

private lemma tendsto_sqrt_mul_sub_atBot {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.sqrt (2 * a) * (x - s)) atBot atBot :=
  Tendsto.const_mul_atBot (Real.sqrt_pos.mpr (by positivity))
    (by simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-s) tendsto_id)

/-- Improper integral of `exp (-a * x ^ 2 + b * x + c)` (`0 < a`) over `(A, ∞)`. -/
theorem integral_Ioi_exp_quadratic {a : ℝ} (ha : 0 < a) (b c A : ℝ) :
    ∫ x in Set.Ioi A, Real.exp (-a * x ^ 2 + b * x + c) =
      Real.sqrt (Real.pi / a) * Real.exp (c + b ^ 2 / (4 * a)) *
        (1 - cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (A - b / (2 * a)))) := by
  have hlim := intervalIntegral_tendsto_integral_Ioi A
    (integrable_exp_quadratic ha b c).integrableOn tendsto_id
  have hcdf : Tendsto (fun B : ℝ ↦ cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (B - b / (2 * a))))
      atTop (𝓝 1) :=
    (tendsto_cdf_atTop (gaussianReal 0 1)).comp (tendsto_sqrt_mul_sub_atTop ha (b / (2 * a)))
  have hlim' := (hcdf.sub_const
    (cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (A - b / (2 * a))))).const_mul
    (Real.sqrt (Real.pi / a) * Real.exp (c + b ^ 2 / (4 * a)))
  exact tendsto_nhds_unique hlim
    (hlim'.congr fun B ↦ (intervalIntegral_exp_quadratic ha b c A B).symm)

/-- Improper integral of `exp (-a * x ^ 2 + b * x + c)` (`0 < a`) over `[A, ∞)`. -/
theorem integral_Ici_exp_quadratic {a : ℝ} (ha : 0 < a) (b c A : ℝ) :
    ∫ x in Set.Ici A, Real.exp (-a * x ^ 2 + b * x + c) =
      Real.sqrt (Real.pi / a) * Real.exp (c + b ^ 2 / (4 * a)) *
        (1 - cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (A - b / (2 * a)))) := by
  rw [integral_Ici_eq_integral_Ioi]
  exact integral_Ioi_exp_quadratic ha b c A

/-- Improper integral of `exp (-a * x ^ 2 + b * x + c)` (`0 < a`) over `(-∞, B]`. -/
theorem integral_Iic_exp_quadratic {a : ℝ} (ha : 0 < a) (b c B : ℝ) :
    ∫ x in Set.Iic B, Real.exp (-a * x ^ 2 + b * x + c) =
      Real.sqrt (Real.pi / a) * Real.exp (c + b ^ 2 / (4 * a)) *
        cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (B - b / (2 * a))) := by
  have hlim := intervalIntegral_tendsto_integral_Iic B
    (integrable_exp_quadratic ha b c).integrableOn tendsto_id
  have hcdf : Tendsto (fun A : ℝ ↦ cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (A - b / (2 * a))))
      atBot (𝓝 0) :=
    (tendsto_cdf_atBot (gaussianReal 0 1)).comp (tendsto_sqrt_mul_sub_atBot ha (b / (2 * a)))
  have hlim' := (hcdf.const_sub
    (cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (B - b / (2 * a))))).const_mul
    (Real.sqrt (Real.pi / a) * Real.exp (c + b ^ 2 / (4 * a)))
  rw [sub_zero] at hlim'
  exact tendsto_nhds_unique hlim
    (hlim'.congr fun A ↦ (intervalIntegral_exp_quadratic ha b c A B).symm)

/-- Improper integral of `exp (-a * x ^ 2 + b * x + c)` (`0 < a`) over `(-∞, B)`. -/
theorem integral_Iio_exp_quadratic {a : ℝ} (ha : 0 < a) (b c B : ℝ) :
    ∫ x in Set.Iio B, Real.exp (-a * x ^ 2 + b * x + c) =
      Real.sqrt (Real.pi / a) * Real.exp (c + b ^ 2 / (4 * a)) *
        cdf (gaussianReal 0 1) (Real.sqrt (2 * a) * (B - b / (2 * a))) := by
  rw [← integral_Iic_eq_integral_Iio]
  exact integral_Iic_exp_quadratic ha b c B

/-- Improper integral of `x * exp (-a * x ^ 2 + b * x + c)` (`0 < a`) over `(A, ∞)`. -/
theorem integral_Ioi_mul_exp_quadratic {a : ℝ} (ha : 0 < a) (b c A : ℝ) :
    ∫ x in Set.Ioi A, x * Real.exp (-a * x ^ 2 + b * x + c) =
      (1 / (2 * a)) * (b * (∫ x in Set.Ioi A, Real.exp (-a * x ^ 2 + b * x + c)) +
        Real.exp (-a * A ^ 2 + b * A + c)) := by
  have hlim := intervalIntegral_tendsto_integral_Ioi A
    (integrable_mul_exp_quadratic ha b c).integrableOn tendsto_id
  have h1 : Tendsto (fun B : ℝ ↦ ∫ x in A..B, Real.exp (-a * x ^ 2 + b * x + c)) atTop
      (𝓝 (∫ x in Set.Ioi A, Real.exp (-a * x ^ 2 + b * x + c))) :=
    intervalIntegral_tendsto_integral_Ioi A (integrable_exp_quadratic ha b c).integrableOn
      tendsto_id
  have h2 : Tendsto (fun B : ℝ ↦ Real.exp (-a * B ^ 2 + b * B + c)) atTop (𝓝 0) := by
    simpa using tendsto_eval_mul_exp_quadratic_atTop 1 ha b c
  have hlim' := ((h1.const_mul b).sub
    (h2.sub_const (Real.exp (-a * A ^ 2 + b * A + c)))).const_mul (1 / (2 * a))
  rw [zero_sub, sub_neg_eq_add] at hlim'
  exact tendsto_nhds_unique hlim
    (hlim'.congr fun B ↦ (intervalIntegral_mul_exp_quadratic ha b c A B).symm)

/-- Improper integral of `x * exp (-a * x ^ 2 + b * x + c)` (`0 < a`) over `[A, ∞)`. -/
theorem integral_Ici_mul_exp_quadratic {a : ℝ} (ha : 0 < a) (b c A : ℝ) :
    ∫ x in Set.Ici A, x * Real.exp (-a * x ^ 2 + b * x + c) =
      (1 / (2 * a)) * (b * (∫ x in Set.Ici A, Real.exp (-a * x ^ 2 + b * x + c)) +
        Real.exp (-a * A ^ 2 + b * A + c)) := by
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  exact integral_Ioi_mul_exp_quadratic ha b c A

/-- Improper integral of `x * exp (-a * x ^ 2 + b * x + c)` (`0 < a`) over `(-∞, B]`. -/
theorem integral_Iic_mul_exp_quadratic {a : ℝ} (ha : 0 < a) (b c B : ℝ) :
    ∫ x in Set.Iic B, x * Real.exp (-a * x ^ 2 + b * x + c) =
      (1 / (2 * a)) * (b * (∫ x in Set.Iic B, Real.exp (-a * x ^ 2 + b * x + c)) -
        Real.exp (-a * B ^ 2 + b * B + c)) := by
  have hlim := intervalIntegral_tendsto_integral_Iic B
    (integrable_mul_exp_quadratic ha b c).integrableOn tendsto_id
  have h1 : Tendsto (fun A : ℝ ↦ ∫ x in A..B, Real.exp (-a * x ^ 2 + b * x + c)) atBot
      (𝓝 (∫ x in Set.Iic B, Real.exp (-a * x ^ 2 + b * x + c))) :=
    intervalIntegral_tendsto_integral_Iic B (integrable_exp_quadratic ha b c).integrableOn
      tendsto_id
  have h2 : Tendsto (fun A : ℝ ↦ Real.exp (-a * A ^ 2 + b * A + c)) atBot (𝓝 0) := by
    simpa using tendsto_eval_mul_exp_quadratic_atBot 1 ha b c
  have hlim' := ((h1.const_mul b).sub
    ((tendsto_const_nhds (x := Real.exp (-a * B ^ 2 + b * B + c))).sub h2)).const_mul
    (1 / (2 * a))
  rw [sub_zero] at hlim'
  exact tendsto_nhds_unique hlim
    (hlim'.congr fun A ↦ (intervalIntegral_mul_exp_quadratic ha b c A B).symm)

/-- Improper integral of `x * exp (-a * x ^ 2 + b * x + c)` (`0 < a`) over `(-∞, B)`. -/
theorem integral_Iio_mul_exp_quadratic {a : ℝ} (ha : 0 < a) (b c B : ℝ) :
    ∫ x in Set.Iio B, x * Real.exp (-a * x ^ 2 + b * x + c) =
      (1 / (2 * a)) * (b * (∫ x in Set.Iio B, Real.exp (-a * x ^ 2 + b * x + c)) -
        Real.exp (-a * B ^ 2 + b * B + c)) := by
  rw [← integral_Iic_eq_integral_Iio, ← integral_Iic_eq_integral_Iio]
  exact integral_Iic_mul_exp_quadratic ha b c B

/-- Full-line integral of `exp (-a * x ^ 2 + b * x + c)` for `0 < a`. -/
theorem integral_exp_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∫ x : ℝ, Real.exp (-a * x ^ 2 + b * x + c) =
      Real.sqrt (Real.pi / a) * Real.exp (c + b ^ 2 / (4 * a)) := by
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrable_exp_quadratic ha b c).integrableOn
      (integrable_exp_quadratic ha b c).integrableOn,
    integral_Iic_exp_quadratic ha b c 0, integral_Ioi_exp_quadratic ha b c 0]
  ring

/-- Full-line integral of `x * exp (-a * x ^ 2 + b * x + c)` for `0 < a`. -/
theorem integral_mul_exp_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∫ x : ℝ, x * Real.exp (-a * x ^ 2 + b * x + c) =
      (b / (2 * a)) * (Real.sqrt (Real.pi / a) * Real.exp (c + b ^ 2 / (4 * a))) := by
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrable_mul_exp_quadratic ha b c).integrableOn
      (integrable_mul_exp_quadratic ha b c).integrableOn,
    integral_Iic_mul_exp_quadratic ha b c 0, integral_Ioi_mul_exp_quadratic ha b c 0,
    integral_Iic_exp_quadratic ha b c 0, integral_Ioi_exp_quadratic ha b c 0]
  ring

end QuadraticExpClosedForms

/-! ### Two-Gaussian convolution-product integrals and reflection compatibility -/

section TwoGaussianConvolution

/-- Reflection identity for differences of standard Gaussian CDF values:
`Φ(u) - Φ(v) = Φ(-v) - Φ(-u)`. -/
theorem cdf_gaussianReal_zero_one_sub_cdf (u v : ℝ) :
    cdf (gaussianReal 0 1) u - cdf (gaussianReal 0 1) v =
      cdf (gaussianReal 0 1) (-v) - cdf (gaussianReal 0 1) (-u) := by
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg v,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg u]
  ring

/-- Symmetry of the real Gaussian density in its mean and evaluation point. -/
theorem gaussianPDFReal_comm (x y : ℝ) (v : ℝ≥0) :
    gaussianPDFReal x v y = gaussianPDFReal y v x := by
  simp only [gaussianPDFReal]
  rw [show -(y - x) ^ 2 = -(x - y) ^ 2 by ring]

/-- Bayes posterior factorization for the product of two real Gaussian densities (holding for all
`Q N : ℝ≥0`, with both sides vanishing when `Q = 0` or `N = 0`):
`N(m₁, Q)(x) * N(x, N)(y) = N(m₁, Q + N)(y) * N((m₁ N + y Q) / (Q + N), Q N / (Q + N))(x)`. -/
theorem gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) (Q N : ℝ≥0) (x : ℝ) :
    gaussianPDFReal m₁ Q x * gaussianPDFReal x N y =
      gaussianPDFReal m₁ (Q + N) y *
        gaussianPDFReal ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N))
          ⟨(Q : ℝ) * N / ((Q : ℝ) + N), by positivity⟩ x := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · have h0 : (⟨((0 : ℝ≥0) : ℝ) * (N : ℝ) / (((0 : ℝ≥0) : ℝ) + (N : ℝ)),
        by positivity⟩ : ℝ≥0) = (0 : ℝ≥0) := NNReal.coe_injective (by simp; rfl)
    rw [gaussianPDFReal_zero_var, Pi.zero_apply, zero_mul, h0, gaussianPDFReal_zero_var,
      Pi.zero_apply, mul_zero]
  rcases eq_or_ne N 0 with rfl | hN
  · have h0 : (⟨(Q : ℝ) * ((0 : ℝ≥0) : ℝ) / ((Q : ℝ) + ((0 : ℝ≥0) : ℝ)),
        by positivity⟩ : ℝ≥0) = (0 : ℝ≥0) := NNReal.coe_injective (by simp; rfl)
    rw [gaussianPDFReal_zero_var, Pi.zero_apply, mul_zero, h0, gaussianPDFReal_zero_var,
      Pi.zero_apply, mul_zero]
  have hQ' : 0 < (Q : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hQ)
  have hN' : 0 < (N : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hN)
  have hQN' : 0 < (Q : ℝ) + N := by positivity
  simp only [gaussianPDFReal_def, NNReal.coe_add]
  have hsqrt : (Real.sqrt (2 * Real.pi * (Q : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (N : ℝ)))⁻¹ =
      (Real.sqrt (2 * Real.pi * ((Q : ℝ) + N)))⁻¹ *
        (Real.sqrt (2 * Real.pi * ((Q : ℝ) * N / ((Q : ℝ) + N))))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp [hQ'.ne', hN'.ne', hQN'.ne']
  have hexp : -(x - m₁) ^ 2 / (2 * (Q : ℝ)) + -(y - x) ^ 2 / (2 * (N : ℝ)) =
      -(y - m₁) ^ 2 / (2 * ((Q : ℝ) + N)) +
        -(x - (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)) ^ 2 /
          (2 * ((Q : ℝ) * N / ((Q : ℝ) + N))) := by
    field_simp [hQ'.ne', hN'.ne', hQN'.ne']
    ring
  calc ((Real.sqrt (2 * Real.pi * (Q : ℝ)))⁻¹ * Real.exp (-(x - m₁) ^ 2 / (2 * (Q : ℝ)))) *
        ((Real.sqrt (2 * Real.pi * (N : ℝ)))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * (N : ℝ))))
      = ((Real.sqrt (2 * Real.pi * (Q : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (N : ℝ)))⁻¹) *
          Real.exp (-(x - m₁) ^ 2 / (2 * (Q : ℝ)) + -(y - x) ^ 2 / (2 * (N : ℝ))) := by
        rw [Real.exp_add]
        ring
    _ = ((Real.sqrt (2 * Real.pi * ((Q : ℝ) + N)))⁻¹ *
          (Real.sqrt (2 * Real.pi * ((Q : ℝ) * N / ((Q : ℝ) + N))))⁻¹) *
          Real.exp (-(y - m₁) ^ 2 / (2 * ((Q : ℝ) + N)) +
            -(x - (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)) ^ 2 /
              (2 * ((Q : ℝ) * N / ((Q : ℝ) + N)))) := by
        rw [hsqrt, hexp]
    _ = ((Real.sqrt (2 * Real.pi * ((Q : ℝ) + N)))⁻¹ *
          Real.exp (-(y - m₁) ^ 2 / (2 * ((Q : ℝ) + N)))) *
          ((Real.sqrt (2 * Real.pi * ((Q : ℝ) * N / ((Q : ℝ) + N))))⁻¹ *
            Real.exp (-(x - (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)) ^ 2 /
              (2 * ((Q : ℝ) * N / ((Q : ℝ) + N))))) := by
        rw [Real.exp_add]
        ring

private lemma gaussianPDFReal_mul_gaussianPDFReal_eq_exp (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) (x : ℝ) :
    gaussianPDFReal m₁ Q x * gaussianPDFReal x N y =
      (2 * Real.pi * Real.sqrt ((Q : ℝ) * N))⁻¹ *
        Real.exp (-(((Q : ℝ) + N) / (2 * ((Q : ℝ) * N))) * x ^ 2 +
          ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) * N)) * x +
          (-(m₁ ^ 2 * (N : ℝ) + y ^ 2 * (Q : ℝ)) / (2 * ((Q : ℝ) * N)))) := by
  have hQ' : (0 : ℝ) < Q := hQ
  have hN' : (0 : ℝ) < N := hN
  simp only [gaussianPDFReal_def]
  have hsqrt : (Real.sqrt (2 * Real.pi * (Q : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (N : ℝ)))⁻¹ =
      (2 * Real.pi * Real.sqrt ((Q : ℝ) * N))⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [show 2 * Real.pi * (Q : ℝ) * (2 * Real.pi * (N : ℝ)) =
        (2 * Real.pi) ^ 2 * ((Q : ℝ) * N) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hexp : -(x - m₁) ^ 2 / (2 * (Q : ℝ)) + -(y - x) ^ 2 / (2 * (N : ℝ)) =
      -(((Q : ℝ) + N) / (2 * ((Q : ℝ) * N))) * x ^ 2 +
        ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) * N)) * x +
        (-(m₁ ^ 2 * (N : ℝ) + y ^ 2 * (Q : ℝ)) / (2 * ((Q : ℝ) * N))) := by
    field_simp [hQ'.ne', hN'.ne']
    ring
  rw [← hexp, Real.exp_add, ← hsqrt]
  ring

private lemma twoGaussian_prefactor_eq (m₁ y : ℝ) {Q N : ℝ≥0} (hQ : 0 < Q) (hN : 0 < N) :
    (2 * Real.pi * Real.sqrt ((Q : ℝ) * N))⁻¹ *
        (Real.sqrt (Real.pi / (((Q : ℝ) + N) / (2 * ((Q : ℝ) * N)))) *
          Real.exp (-(m₁ ^ 2 * (N : ℝ) + y ^ 2 * (Q : ℝ)) / (2 * ((Q : ℝ) * N)) +
            ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) * N)) ^ 2 /
              (4 * (((Q : ℝ) + N) / (2 * ((Q : ℝ) * N)))))) =
      gaussianPDFReal m₁ (Q + N) y := by
  have hQ' : (0 : ℝ) < Q := hQ
  have hN' : (0 : ℝ) < N := hN
  have hQN' : (0 : ℝ) < (Q : ℝ) + N := by positivity
  rw [gaussianPDFReal_def, NNReal.coe_add]
  have hsqrt : (2 * Real.pi * Real.sqrt ((Q : ℝ) * N))⁻¹ *
      Real.sqrt (Real.pi / (((Q : ℝ) + N) / (2 * ((Q : ℝ) * N)))) =
      (Real.sqrt (2 * Real.pi * ((Q : ℝ) + N)))⁻¹ := by
    have hdiv : Real.pi / (((Q : ℝ) + N) / (2 * ((Q : ℝ) * N))) =
        2 * Real.pi * ((Q : ℝ) * N) / ((Q : ℝ) + N) := by
      field_simp [hQ'.ne', hN'.ne', hQN'.ne']
    rw [hdiv, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hp1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hp2 : Real.sqrt ((Q : ℝ) * N) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hp3 : Real.sqrt ((Q : ℝ) + N) ≠ 0 := (Real.sqrt_pos.mpr hQN').ne'
    have h2pi : (Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    rw [inv_mul_eq_iff_eq_mul₀ (by positivity)]
    field_simp [hp1, hp2, hp3]
    rw [h2pi]
  have hexp : -(m₁ ^ 2 * (N : ℝ) + y ^ 2 * (Q : ℝ)) / (2 * ((Q : ℝ) * N)) +
      ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) * N)) ^ 2 /
        (4 * (((Q : ℝ) + N) / (2 * ((Q : ℝ) * N)))) =
      -(y - m₁) ^ 2 / (2 * ((Q : ℝ) + N)) := by
    field_simp [hQ'.ne', hN'.ne', hQN'.ne']
    ring
  rw [← mul_assoc, hsqrt, hexp]

private lemma twoGaussian_sqrt_two_mul_a {Q N : ℝ≥0} (hQ : 0 < Q) (hN : 0 < N) :
    Real.sqrt (2 * (((Q : ℝ) + N) / (2 * ((Q : ℝ) * N)))) =
      Real.sqrt (((Q : ℝ) + N) / ((Q : ℝ) * N)) := by
  have hQ' : (0 : ℝ) < Q := hQ
  have hN' : (0 : ℝ) < N := hN
  congr 1
  field_simp [hQ'.ne', hN'.ne']

private lemma twoGaussian_postMean (m₁ y : ℝ) {Q N : ℝ≥0} (hQ : 0 < Q) (hN : 0 < N) :
    ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) * N)) /
        (2 * (((Q : ℝ) + N) / (2 * ((Q : ℝ) * N)))) =
      (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N) := by
  have hQ' : (0 : ℝ) < Q := hQ
  have hN' : (0 : ℝ) < N := hN
  have hQN' : (0 : ℝ) < (Q : ℝ) + N := by positivity
  field_simp [hQ'.ne', hN'.ne', hQN'.ne']

private lemma twoGaussian_postVar {Q N : ℝ≥0} (hQ : 0 < Q) (hN : 0 < N) :
    1 / (2 * (((Q : ℝ) + N) / (2 * ((Q : ℝ) * N)))) =
      (Q : ℝ) * N / ((Q : ℝ) + N) := by
  have hQ' : (0 : ℝ) < Q := hQ
  have hN' : (0 : ℝ) < N := hN
  have hQN' : (0 : ℝ) < (Q : ℝ) + N := by positivity
  field_simp [hQ'.ne', hN'.ne', hQN'.ne']

/-- Integrability of a polynomial times the two-Gaussian convolution product
`x ↦ p.eval x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y)` for `0 < Q` and `0 < N`. -/
theorem integrable_eval_mul_gaussianPDFReal_mul_gaussianPDFReal (p : Polynomial ℝ) (m₁ y : ℝ)
    {Q N : ℝ≥0} (hQ : 0 < Q) (hN : 0 < N) :
    Integrable (fun x : ℝ ↦ p.eval x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y))
      volume := by
  have ha : 0 < ((Q : ℝ) + N) / (2 * ((Q : ℝ) * N)) := by positivity
  have h := (integrable_eval_mul_exp_quadratic p ha
    ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) * N))
    (-(m₁ ^ 2 * (N : ℝ) + y ^ 2 * (Q : ℝ)) / (2 * ((Q : ℝ) * N)))).const_mul
    (2 * Real.pi * Real.sqrt ((Q : ℝ) * N))⁻¹
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [gaussianPDFReal_mul_gaussianPDFReal_eq_exp m₁ y hQ hN x]
  ring

/-- Integrability of the two-Gaussian convolution product
`x ↦ gaussianPDFReal m₁ Q x * gaussianPDFReal x N y` for `0 < Q` and `0 < N`. -/
theorem integrable_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) volume := by
  simpa using integrable_eval_mul_gaussianPDFReal_mul_gaussianPDFReal 1 m₁ y hQ hN

/-- Integrability of `x ↦ x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y)` for `0 < Q`
and `0 < N`. -/
theorem integrable_mul_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) :
    Integrable (fun x : ℝ ↦ x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y)) volume := by
  simpa using integrable_eval_mul_gaussianPDFReal_mul_gaussianPDFReal Polynomial.X m₁ y hQ hN

/-- Closed-form interval integral of `gaussianPDFReal m₁ Q x * gaussianPDFReal x N y` over
`A..B` for `0 < Q` and `0 < N`. -/
theorem intervalIntegral_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) (A B : ℝ) :
    ∫ x in A..B, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y =
      gaussianPDFReal m₁ (Q + N) y *
        (cdf (gaussianReal 0 1)
            (Real.sqrt (((Q : ℝ) + N) / ((Q : ℝ) * N)) *
              (B - (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N))) -
          cdf (gaussianReal 0 1)
            (Real.sqrt (((Q : ℝ) + N) / ((Q : ℝ) * N)) *
              (A - (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)))) := by
  have ha : 0 < ((Q : ℝ) + N) / (2 * ((Q : ℝ) * N)) := by positivity
  simp_rw [gaussianPDFReal_mul_gaussianPDFReal_eq_exp m₁ y hQ hN]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_quadratic ha,
    ← mul_assoc, twoGaussian_prefactor_eq m₁ y hQ hN, twoGaussian_sqrt_two_mul_a hQ hN,
    twoGaussian_postMean m₁ y hQ hN]

/-- Closed-form interval integral of `x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y)`
over `A..B` for `0 < Q` and `0 < N`. -/
theorem intervalIntegral_mul_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) (A B : ℝ) :
    ∫ x in A..B, x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) =
      ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)) *
          (∫ x in A..B, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) -
        ((Q : ℝ) * N / ((Q : ℝ) + N)) *
          (gaussianPDFReal m₁ Q B * gaussianPDFReal B N y -
            gaussianPDFReal m₁ Q A * gaussianPDFReal A N y) := by
  set c₀ := (2 * Real.pi * Real.sqrt ((Q : ℝ) * N))⁻¹
  set a := ((Q : ℝ) + N) / (2 * ((Q : ℝ) * N))
  set b := (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) * N)
  set d := -(m₁ ^ 2 * (N : ℝ) + y ^ 2 * (Q : ℝ)) / (2 * ((Q : ℝ) * N))
  have ha : 0 < a := by dsimp [a]; positivity
  have hfn : ∀ x : ℝ, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y =
      c₀ * Real.exp (-a * x ^ 2 + b * x + d) :=
    fun x ↦ gaussianPDFReal_mul_gaussianPDFReal_eq_exp m₁ y hQ hN x
  have hfnx : (fun x : ℝ ↦ x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y)) =
      fun x : ℝ ↦ c₀ * (x * Real.exp (-a * x ^ 2 + b * x + d)) := by
    funext x
    rw [hfn x]
    ring
  rw [hfnx, intervalIntegral.integral_const_mul, intervalIntegral_mul_exp_quadratic ha]
  simp_rw [hfn, intervalIntegral.integral_const_mul]
  rw [twoGaussian_postVar hQ hN]
  have hQ' : (0 : ℝ) < Q := hQ
  have hN' : (0 : ℝ) < N := hN
  have hQN' : (0 : ℝ) < (Q : ℝ) + N := by positivity
  have hmean : ((Q : ℝ) * N / ((Q : ℝ) + N)) * b =
      (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N) := by
    dsimp [b]
    field_simp [hQ'.ne', hN'.ne', hQN'.ne']
  set I₁ := ∫ x in A..B, Real.exp (-a * x ^ 2 + b * x + d)
  rw [← hmean]
  ring

/-- Closed-form set integral of `gaussianPDFReal m₁ Q x * gaussianPDFReal x N y` over
`Set.Ioc A B` when `A ≤ B`, for `0 < Q` and `0 < N`. -/
theorem integral_Ioc_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) {A B : ℝ} (hAB : A ≤ B) :
    ∫ x in Set.Ioc A B, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y =
      gaussianPDFReal m₁ (Q + N) y *
        (cdf (gaussianReal 0 1)
            (Real.sqrt (((Q : ℝ) + N) / ((Q : ℝ) * N)) *
              (B - (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N))) -
          cdf (gaussianReal 0 1)
            (Real.sqrt (((Q : ℝ) + N) / ((Q : ℝ) * N)) *
              (A - (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)))) := by
  rw [← intervalIntegral.integral_of_le hAB]
  exact intervalIntegral_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN A B

/-- Closed-form set integral of `gaussianPDFReal m₁ Q x * gaussianPDFReal x N y` over
`Set.Ico A B` when `A ≤ B`, for `0 < Q` and `0 < N`. -/
theorem integral_Ico_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) {A B : ℝ} (hAB : A ≤ B) :
    ∫ x in Set.Ico A B, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y =
      gaussianPDFReal m₁ (Q + N) y *
        (cdf (gaussianReal 0 1)
            (Real.sqrt (((Q : ℝ) + N) / ((Q : ℝ) * N)) *
              (B - (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N))) -
          cdf (gaussianReal 0 1)
            (Real.sqrt (((Q : ℝ) + N) / ((Q : ℝ) * N)) *
              (A - (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)))) := by
  rw [integral_Ico_eq_integral_Ioc]
  exact integral_Ioc_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN hAB

/-- Closed-form set integral of `gaussianPDFReal m₁ Q x * gaussianPDFReal x N y` over
`Set.Ioo A B` when `A ≤ B`, for `0 < Q` and `0 < N`. -/
theorem integral_Ioo_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) {A B : ℝ} (hAB : A ≤ B) :
    ∫ x in Set.Ioo A B, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y =
      gaussianPDFReal m₁ (Q + N) y *
        (cdf (gaussianReal 0 1)
            (Real.sqrt (((Q : ℝ) + N) / ((Q : ℝ) * N)) *
              (B - (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N))) -
          cdf (gaussianReal 0 1)
            (Real.sqrt (((Q : ℝ) + N) / ((Q : ℝ) * N)) *
              (A - (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)))) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact integral_Ioc_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN hAB

/-- Closed-form set integral of `gaussianPDFReal m₁ Q x * gaussianPDFReal x N y` over
`Set.Icc A B` when `A ≤ B`, for `0 < Q` and `0 < N`. -/
theorem integral_Icc_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) {A B : ℝ} (hAB : A ≤ B) :
    ∫ x in Set.Icc A B, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y =
      gaussianPDFReal m₁ (Q + N) y *
        (cdf (gaussianReal 0 1)
            (Real.sqrt (((Q : ℝ) + N) / ((Q : ℝ) * N)) *
              (B - (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N))) -
          cdf (gaussianReal 0 1)
            (Real.sqrt (((Q : ℝ) + N) / ((Q : ℝ) * N)) *
              (A - (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)))) := by
  rw [integral_Icc_eq_integral_Ioc]
  exact integral_Ioc_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN hAB

/-- Closed-form set integral of `x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y)` over
`Set.Ioc A B` when `A ≤ B`, for `0 < Q` and `0 < N`. -/
theorem integral_Ioc_mul_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) {A B : ℝ} (hAB : A ≤ B) :
    ∫ x in Set.Ioc A B, x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) =
      ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)) *
          (∫ x in Set.Ioc A B, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) -
        ((Q : ℝ) * N / ((Q : ℝ) + N)) *
          (gaussianPDFReal m₁ Q B * gaussianPDFReal B N y -
            gaussianPDFReal m₁ Q A * gaussianPDFReal A N y) := by
  rw [← intervalIntegral.integral_of_le hAB, ← intervalIntegral.integral_of_le hAB]
  exact intervalIntegral_mul_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN A B

/-- Closed-form set integral of `x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y)` over
`Set.Ico A B` when `A ≤ B`, for `0 < Q` and `0 < N`. -/
theorem integral_Ico_mul_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) {A B : ℝ} (hAB : A ≤ B) :
    ∫ x in Set.Ico A B, x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) =
      ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)) *
          (∫ x in Set.Ico A B, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) -
        ((Q : ℝ) * N / ((Q : ℝ) + N)) *
          (gaussianPDFReal m₁ Q B * gaussianPDFReal B N y -
            gaussianPDFReal m₁ Q A * gaussianPDFReal A N y) := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc]
  exact integral_Ioc_mul_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN hAB

/-- Closed-form set integral of `x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y)` over
`Set.Ioo A B` when `A ≤ B`, for `0 < Q` and `0 < N`. -/
theorem integral_Ioo_mul_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) {A B : ℝ} (hAB : A ≤ B) :
    ∫ x in Set.Ioo A B, x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) =
      ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)) *
          (∫ x in Set.Ioo A B, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) -
        ((Q : ℝ) * N / ((Q : ℝ) + N)) *
          (gaussianPDFReal m₁ Q B * gaussianPDFReal B N y -
            gaussianPDFReal m₁ Q A * gaussianPDFReal A N y) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact integral_Ioc_mul_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN hAB

/-- Closed-form set integral of `x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y)` over
`Set.Icc A B` when `A ≤ B`, for `0 < Q` and `0 < N`. -/
theorem integral_Icc_mul_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) {A B : ℝ} (hAB : A ≤ B) :
    ∫ x in Set.Icc A B, x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) =
      ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)) *
          (∫ x in Set.Icc A B, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) -
        ((Q : ℝ) * N / ((Q : ℝ) + N)) *
          (gaussianPDFReal m₁ Q B * gaussianPDFReal B N y -
            gaussianPDFReal m₁ Q A * gaussianPDFReal A N y) := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  exact integral_Ioc_mul_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN hAB

/-- Half-line integral of `gaussianPDFReal m₁ Q x * gaussianPDFReal x N y` over `(A, ∞)` for
`0 < Q` and `0 < N`. -/
theorem integral_Ioi_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) (A : ℝ) :
    ∫ x in Set.Ioi A, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y =
      gaussianPDFReal m₁ (Q + N) y *
        (1 - cdf (gaussianReal 0 1)
          (Real.sqrt (((Q : ℝ) + N) / ((Q : ℝ) * N)) *
            (A - (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)))) := by
  have ha : 0 < ((Q : ℝ) + N) / (2 * ((Q : ℝ) * N)) := by positivity
  simp_rw [gaussianPDFReal_mul_gaussianPDFReal_eq_exp m₁ y hQ hN]
  rw [integral_const_mul, integral_Ioi_exp_quadratic ha,
    ← mul_assoc, twoGaussian_prefactor_eq m₁ y hQ hN, twoGaussian_sqrt_two_mul_a hQ hN,
    twoGaussian_postMean m₁ y hQ hN]

/-- Half-line integral of `gaussianPDFReal m₁ Q x * gaussianPDFReal x N y` over `[A, ∞)` for
`0 < Q` and `0 < N`. -/
theorem integral_Ici_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) (A : ℝ) :
    ∫ x in Set.Ici A, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y =
      gaussianPDFReal m₁ (Q + N) y *
        (1 - cdf (gaussianReal 0 1)
          (Real.sqrt (((Q : ℝ) + N) / ((Q : ℝ) * N)) *
            (A - (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)))) := by
  rw [integral_Ici_eq_integral_Ioi]
  exact integral_Ioi_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN A

/-- Half-line integral of `gaussianPDFReal m₁ Q x * gaussianPDFReal x N y` over `(-∞, B]` for
`0 < Q` and `0 < N`. -/
theorem integral_Iic_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) (B : ℝ) :
    ∫ x in Set.Iic B, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y =
      gaussianPDFReal m₁ (Q + N) y *
        cdf (gaussianReal 0 1)
          (Real.sqrt (((Q : ℝ) + N) / ((Q : ℝ) * N)) *
            (B - (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N))) := by
  have ha : 0 < ((Q : ℝ) + N) / (2 * ((Q : ℝ) * N)) := by positivity
  simp_rw [gaussianPDFReal_mul_gaussianPDFReal_eq_exp m₁ y hQ hN]
  rw [integral_const_mul, integral_Iic_exp_quadratic ha,
    ← mul_assoc, twoGaussian_prefactor_eq m₁ y hQ hN, twoGaussian_sqrt_two_mul_a hQ hN,
    twoGaussian_postMean m₁ y hQ hN]

/-- Half-line integral of `gaussianPDFReal m₁ Q x * gaussianPDFReal x N y` over `(-∞, B)` for
`0 < Q` and `0 < N`. -/
theorem integral_Iio_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) (B : ℝ) :
    ∫ x in Set.Iio B, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y =
      gaussianPDFReal m₁ (Q + N) y *
        cdf (gaussianReal 0 1)
          (Real.sqrt (((Q : ℝ) + N) / ((Q : ℝ) * N)) *
            (B - (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N))) := by
  rw [← integral_Iic_eq_integral_Iio]
  exact integral_Iic_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN B

/-- Half-line first-moment integral of `x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y)`
over `(A, ∞)` for `0 < Q` and `0 < N`. -/
theorem integral_Ioi_mul_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) (A : ℝ) :
    ∫ x in Set.Ioi A, x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) =
      ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)) *
          (∫ x in Set.Ioi A, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) +
        ((Q : ℝ) * N / ((Q : ℝ) + N)) *
          (gaussianPDFReal m₁ Q A * gaussianPDFReal A N y) := by
  have hlim := intervalIntegral_tendsto_integral_Ioi A
    (integrable_mul_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN).integrableOn tendsto_id
  have h1 : Tendsto (fun B : ℝ ↦ ∫ x in A..B, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) atTop
      (𝓝 (∫ x in Set.Ioi A, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y)) :=
    intervalIntegral_tendsto_integral_Ioi A
      (integrable_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN).integrableOn tendsto_id
  have h2 : Tendsto (fun B : ℝ ↦ gaussianPDFReal m₁ Q B * gaussianPDFReal B N y) atTop (𝓝 0) := by
    have ha : 0 < ((Q : ℝ) + N) / (2 * ((Q : ℝ) * N)) := by positivity
    have ht := (tendsto_eval_mul_exp_quadratic_atTop 1 ha
      ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) * N))
      (-(m₁ ^ 2 * (N : ℝ) + y ^ 2 * (Q : ℝ)) / (2 * ((Q : ℝ) * N)))).const_mul
      (2 * Real.pi * Real.sqrt ((Q : ℝ) * N))⁻¹
    rw [mul_zero] at ht
    refine ht.congr fun B ↦ ?_
    rw [gaussianPDFReal_mul_gaussianPDFReal_eq_exp m₁ y hQ hN B]
    simp
  have hlim' := (h1.const_mul ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N))).sub
    ((h2.sub_const (gaussianPDFReal m₁ Q A * gaussianPDFReal A N y)).const_mul
      ((Q : ℝ) * N / ((Q : ℝ) + N)))
  rw [zero_sub, mul_neg, sub_neg_eq_add] at hlim'
  exact tendsto_nhds_unique hlim
    (hlim'.congr fun B ↦
      (intervalIntegral_mul_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN A B).symm)

/-- Half-line first-moment integral of `x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y)`
over `[A, ∞)` for `0 < Q` and `0 < N`. -/
theorem integral_Ici_mul_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) (A : ℝ) :
    ∫ x in Set.Ici A, x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) =
      ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)) *
          (∫ x in Set.Ici A, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) +
        ((Q : ℝ) * N / ((Q : ℝ) + N)) *
          (gaussianPDFReal m₁ Q A * gaussianPDFReal A N y) := by
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  exact integral_Ioi_mul_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN A

/-- Half-line first-moment integral of `x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y)`
over `(-∞, B]` for `0 < Q` and `0 < N`. -/
theorem integral_Iic_mul_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) (B : ℝ) :
    ∫ x in Set.Iic B, x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) =
      ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)) *
          (∫ x in Set.Iic B, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) -
        ((Q : ℝ) * N / ((Q : ℝ) + N)) *
          (gaussianPDFReal m₁ Q B * gaussianPDFReal B N y) := by
  have hlim := intervalIntegral_tendsto_integral_Iic B
    (integrable_mul_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN).integrableOn tendsto_id
  have h1 : Tendsto (fun A : ℝ ↦ ∫ x in A..B, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) atBot
      (𝓝 (∫ x in Set.Iic B, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y)) :=
    intervalIntegral_tendsto_integral_Iic B
      (integrable_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN).integrableOn tendsto_id
  have h2 : Tendsto (fun A : ℝ ↦ gaussianPDFReal m₁ Q A * gaussianPDFReal A N y) atBot (𝓝 0) := by
    have ha : 0 < ((Q : ℝ) + N) / (2 * ((Q : ℝ) * N)) := by positivity
    have ht := (tendsto_eval_mul_exp_quadratic_atBot 1 ha
      ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) * N))
      (-(m₁ ^ 2 * (N : ℝ) + y ^ 2 * (Q : ℝ)) / (2 * ((Q : ℝ) * N)))).const_mul
      (2 * Real.pi * Real.sqrt ((Q : ℝ) * N))⁻¹
    rw [mul_zero] at ht
    refine ht.congr fun A ↦ ?_
    rw [gaussianPDFReal_mul_gaussianPDFReal_eq_exp m₁ y hQ hN A]
    simp
  have hlim' := (h1.const_mul ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N))).sub
    (((tendsto_const_nhds (x := gaussianPDFReal m₁ Q B * gaussianPDFReal B N y)).sub h2).const_mul
      ((Q : ℝ) * N / ((Q : ℝ) + N)))
  rw [sub_zero] at hlim'
  exact tendsto_nhds_unique hlim
    (hlim'.congr fun A ↦
      (intervalIntegral_mul_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN A B).symm)

/-- Half-line first-moment integral of `x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y)`
over `(-∞, B)` for `0 < Q` and `0 < N`. -/
theorem integral_Iio_mul_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) (B : ℝ) :
    ∫ x in Set.Iio B, x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) =
      ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)) *
          (∫ x in Set.Iio B, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) -
        ((Q : ℝ) * N / ((Q : ℝ) + N)) *
          (gaussianPDFReal m₁ Q B * gaussianPDFReal B N y) := by
  rw [← integral_Iic_eq_integral_Iio, ← integral_Iic_eq_integral_Iio]
  exact integral_Iic_mul_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN B

/-- Full-line convolution of two nondegenerate Gaussian densities:
`∫ x, N(m₁, Q)(x) * N(x, N)(y) = N(m₁, Q + N)(y)`. -/
theorem integral_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) :
    ∫ x : ℝ, gaussianPDFReal m₁ Q x * gaussianPDFReal x N y = gaussianPDFReal m₁ (Q + N) y := by
  have ha : 0 < ((Q : ℝ) + N) / (2 * ((Q : ℝ) * N)) := by positivity
  simp_rw [gaussianPDFReal_mul_gaussianPDFReal_eq_exp m₁ y hQ hN]
  rw [integral_const_mul, integral_exp_quadratic ha, twoGaussian_prefactor_eq m₁ y hQ hN]

/-- Full-line first-moment integral of `x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y)` for
`0 < Q` and `0 < N`. -/
theorem integral_mul_gaussianPDFReal_mul_gaussianPDFReal (m₁ y : ℝ) {Q N : ℝ≥0}
    (hQ : 0 < Q) (hN : 0 < N) :
    ∫ x : ℝ, x * (gaussianPDFReal m₁ Q x * gaussianPDFReal x N y) =
      ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)) * gaussianPDFReal m₁ (Q + N) y := by
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrable_mul_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN).integrableOn
      (integrable_mul_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN).integrableOn,
    integral_Iic_mul_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN 0,
    integral_Ioi_mul_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN 0,
    integral_Iic_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN 0,
    integral_Ioi_gaussianPDFReal_mul_gaussianPDFReal m₁ y hQ hN 0]
  ring

end TwoGaussianConvolution

/-! ### Derivative and integrability of finite products of Gaussian PDFs and CDFs -/

section ProductPdfCdfCalculus

/-- Polynomial coefficients appearing in the derivative of
`∏ i, φ(g i x) ^ α i * Φ(g i x) ^ β i`, indexed by `Fin n ⊕ Fin n`: `Sum.inl j` differentiates
`φ(g j x) ^ α j` and `Sum.inr j` differentiates `Φ(g j x) ^ β j`. -/
@[expose] def prodGaussianDerivPoly {n : ℕ} (g : Fin n → Polynomial ℝ) (α β : Fin n → ℕ) :
    Fin n ⊕ Fin n → Polynomial ℝ :=
  Sum.elim
    (fun j ↦ -Polynomial.C (α j : ℝ) * (g j).derivative * g j)
    (fun j ↦ Polynomial.C (β j : ℝ) * (g j).derivative)

/-- Unfolding formula for `prodGaussianDerivPoly`. -/
theorem prodGaussianDerivPoly_def {n : ℕ} (g : Fin n → Polynomial ℝ) (α β : Fin n → ℕ) :
    prodGaussianDerivPoly g α β =
      Sum.elim
        (fun j ↦ -Polynomial.C (α j : ℝ) * (g j).derivative * g j)
        (fun j ↦ Polynomial.C (β j : ℝ) * (g j).derivative) :=
  rfl

@[simp, grind =]
theorem prodGaussianDerivPoly_inl {n : ℕ} (g : Fin n → Polynomial ℝ) (α β : Fin n → ℕ)
    (j : Fin n) :
    prodGaussianDerivPoly g α β (Sum.inl j) =
      -Polynomial.C (α j : ℝ) * (g j).derivative * g j :=
  rfl

@[simp, grind =]
theorem prodGaussianDerivPoly_inr {n : ℕ} (g : Fin n → Polynomial ℝ) (α β : Fin n → ℕ)
    (j : Fin n) :
    prodGaussianDerivPoly g α β (Sum.inr j) = Polynomial.C (β j : ℝ) * (g j).derivative :=
  rfl

/-- Standard Gaussian PDF exponents in each summand of the derivative of
`∏ i, φ(g i x) ^ α i * Φ(g i x) ^ β i`. -/
@[expose] def prodGaussianDerivPdfExp {n : ℕ} (α : Fin n → ℕ) : Fin n ⊕ Fin n → Fin n → ℕ :=
  Sum.elim (fun _ i ↦ α i) (fun j i ↦ if i = j then α i + 1 else α i)

/-- Unfolding formula for `prodGaussianDerivPdfExp`. -/
theorem prodGaussianDerivPdfExp_def {n : ℕ} (α : Fin n → ℕ) :
    prodGaussianDerivPdfExp α =
      Sum.elim (fun _ i ↦ α i) (fun j i ↦ if i = j then α i + 1 else α i) :=
  rfl

@[simp, grind =]
theorem prodGaussianDerivPdfExp_inl {n : ℕ} (α : Fin n → ℕ) (j i : Fin n) :
    prodGaussianDerivPdfExp α (Sum.inl j) i = α i :=
  rfl

@[simp, grind =]
theorem prodGaussianDerivPdfExp_inr {n : ℕ} (α : Fin n → ℕ) (j i : Fin n) :
    prodGaussianDerivPdfExp α (Sum.inr j) i = if i = j then α i + 1 else α i :=
  rfl

/-- Standard Gaussian CDF exponents in each summand of the derivative of
`∏ i, φ(g i x) ^ α i * Φ(g i x) ^ β i`. -/
@[expose] def prodGaussianDerivCdfExp {n : ℕ} (β : Fin n → ℕ) : Fin n ⊕ Fin n → Fin n → ℕ :=
  Sum.elim (fun _ i ↦ β i) (fun j i ↦ if i = j then β i - 1 else β i)

/-- Unfolding formula for `prodGaussianDerivCdfExp`. -/
theorem prodGaussianDerivCdfExp_def {n : ℕ} (β : Fin n → ℕ) :
    prodGaussianDerivCdfExp β =
      Sum.elim (fun _ i ↦ β i) (fun j i ↦ if i = j then β i - 1 else β i) :=
  rfl

@[simp, grind =]
theorem prodGaussianDerivCdfExp_inl {n : ℕ} (β : Fin n → ℕ) (j i : Fin n) :
    prodGaussianDerivCdfExp β (Sum.inl j) i = β i :=
  rfl

@[simp, grind =]
theorem prodGaussianDerivCdfExp_inr {n : ℕ} (β : Fin n → ℕ) (j i : Fin n) :
    prodGaussianDerivCdfExp β (Sum.inr j) i = if i = j then β i - 1 else β i :=
  rfl

private lemma hasDerivAt_gaussianPDFReal_pow_comp (g : Polynomial ℝ) (a : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ gaussianPDFReal 0 1 (g.eval t) ^ a)
      (-(a : ℝ) * g.derivative.eval x * g.eval x * gaussianPDFReal 0 1 (g.eval x) ^ a) x := by
  have hφ : HasDerivAt (fun t ↦ gaussianPDFReal 0 1 (g.eval t))
      (-g.eval x * gaussianPDFReal 0 1 (g.eval x) * g.derivative.eval x) x := by
    have h1 := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (g.eval x)
    simp only [sub_zero, NNReal.coe_one, div_one] at h1
    exact HasDerivAt.comp (h₂ := gaussianPDFReal 0 1) x h1 (g.hasDerivAt x)
  rcases a with _ | m
  · simpa using hasDerivAt_const x (1 : ℝ)
  · refine (hφ.pow (m + 1)).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, pow_succ]
    ring

private lemma hasDerivAt_cdf_pow_comp (g : Polynomial ℝ) (b : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ cdf (gaussianReal 0 1) (g.eval t) ^ b)
      ((b : ℝ) * g.derivative.eval x * gaussianPDFReal 0 1 (g.eval x) *
        cdf (gaussianReal 0 1) (g.eval x) ^ (b - 1)) x := by
  have hΦ : HasDerivAt (fun t ↦ cdf (gaussianReal 0 1) (g.eval t))
      (gaussianPDFReal 0 1 (g.eval x) * g.derivative.eval x) x :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (g.eval x)).comp x
      (g.hasDerivAt x)
  rcases b with _ | m
  · simpa using hasDerivAt_const x (1 : ℝ)
  · refine (hΦ.pow (m + 1)).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
    ring

private lemma hasDerivAt_factor_gaussianPDFReal_mul_cdf (g : Polynomial ℝ) (a b : ℕ) (x : ℝ) :
    HasDerivAt
      (fun t ↦ gaussianPDFReal 0 1 (g.eval t) ^ a * cdf (gaussianReal 0 1) (g.eval t) ^ b)
      ((-(a : ℝ) * g.derivative.eval x * g.eval x) *
          (gaussianPDFReal 0 1 (g.eval x) ^ a * cdf (gaussianReal 0 1) (g.eval x) ^ b) +
        ((b : ℝ) * g.derivative.eval x) *
          (gaussianPDFReal 0 1 (g.eval x) ^ (a + 1) *
            cdf (gaussianReal 0 1) (g.eval x) ^ (b - 1))) x := by
  refine ((hasDerivAt_gaussianPDFReal_pow_comp g a x).mul
    (hasDerivAt_cdf_pow_comp g b x)).congr_deriv ?_
  rw [pow_succ]
  ring

/-- Derivative of a finite product of polynomial-composed standard Gaussian PDFs and CDFs:
each factor contributes a PDF-differentiation summand (`Sum.inl j`) and a CDF-differentiation
summand (`Sum.inr j`), preserving the product-of-powers-of-`φ(g i x)`-and-`Φ(g i x)` form
with polynomial weights. -/
theorem hasDerivAt_prod_gaussianPDFReal_mul_cdf_poly {n : ℕ} (g : Fin n → Polynomial ℝ)
    (α β : Fin n → ℕ) (x : ℝ) :
    HasDerivAt
      (fun t ↦ ∏ i : Fin n,
        gaussianPDFReal 0 1 ((g i).eval t) ^ α i * cdf (gaussianReal 0 1) ((g i).eval t) ^ β i)
      (∑ k : Fin n ⊕ Fin n, (prodGaussianDerivPoly g α β k).eval x *
        ∏ i : Fin n,
          gaussianPDFReal 0 1 ((g i).eval x) ^ prodGaussianDerivPdfExp α k i *
            cdf (gaussianReal 0 1) ((g i).eval x) ^ prodGaussianDerivCdfExp β k i) x := by
  let F : Fin n → ℝ → ℝ := fun i t ↦
    gaussianPDFReal 0 1 ((g i).eval t) ^ α i * cdf (gaussianReal 0 1) ((g i).eval t) ^ β i
  have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n))) (f := F)
    (fun i _ ↦ hasDerivAt_factor_gaussianPDFReal_mul_cdf (g i) (α i) (β i) x)
  refine hprod.congr_deriv ?_
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfull : (∏ i ∈ Finset.univ.erase j, F i x) * F j x = ∏ i : Fin n, F i x :=
    Finset.prod_erase_mul Finset.univ (fun i ↦ F i x) (Finset.mem_univ j)
  have herase_inr : (∏ i ∈ Finset.univ.erase j, F i x) *
      (gaussianPDFReal 0 1 ((g j).eval x) ^ (α j + 1) *
        cdf (gaussianReal 0 1) ((g j).eval x) ^ (β j - 1)) =
      ∏ i : Fin n,
        gaussianPDFReal 0 1 ((g i).eval x) ^ (if i = j then α i + 1 else α i) *
          cdf (gaussianReal 0 1) ((g i).eval x) ^ (if i = j then β i - 1 else β i) := by
    have hmatch : (∏ i ∈ Finset.univ.erase j, F i x) =
        ∏ i ∈ Finset.univ.erase j,
          gaussianPDFReal 0 1 ((g i).eval x) ^ (if i = j then α i + 1 else α i) *
            cdf (gaussianReal 0 1) ((g i).eval x) ^ (if i = j then β i - 1 else β i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [F, hij]
    rw [hmatch]
    simpa only [↓reduceIte] using Finset.prod_erase_mul (Finset.univ : Finset (Fin n))
      (fun i ↦
        gaussianPDFReal 0 1 ((g i).eval x) ^ (if i = j then α i + 1 else α i) *
          cdf (gaussianReal 0 1) ((g i).eval x) ^ (if i = j then β i - 1 else β i))
      (Finset.mem_univ j)
  simp only [smul_eq_mul, mul_add, prodGaussianDerivPoly_inl, prodGaussianDerivPoly_inr,
    prodGaussianDerivPdfExp_inl, prodGaussianDerivPdfExp_inr, prodGaussianDerivCdfExp_inl,
    prodGaussianDerivCdfExp_inr, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C]
  rw [show (∏ i ∈ Finset.univ.erase j, F i x) *
      ((-(α j : ℝ) * (g j).derivative.eval x * (g j).eval x) * F j x) =
      (-(α j : ℝ) * (g j).derivative.eval x * (g j).eval x) *
        ((∏ i ∈ Finset.univ.erase j, F i x) * F j x) by ring, hfull,
    show (∏ i ∈ Finset.univ.erase j, F i x) *
      ((β j : ℝ) * (g j).derivative.eval x *
        (gaussianPDFReal 0 1 ((g j).eval x) ^ (α j + 1) *
          cdf (gaussianReal 0 1) ((g j).eval x) ^ (β j - 1))) =
      ((β j : ℝ) * (g j).derivative.eval x) *
        ((∏ i ∈ Finset.univ.erase j, F i x) *
          (gaussianPDFReal 0 1 ((g j).eval x) ^ (α j + 1) *
            cdf (gaussianReal 0 1) ((g j).eval x) ^ (β j - 1))) by ring, herase_inr]

/-- Existential packaging of `hasDerivAt_prod_gaussianPDFReal_mul_cdf_poly`, recording that every
summand either has zero polynomial coefficient or retains a positive standard Gaussian PDF
exponent `1 ≤ α' k i`. -/
theorem exists_hasDerivAt_prod_gaussianPDFReal_mul_cdf_poly {n : ℕ} (g : Fin n → Polynomial ℝ)
    (α β : Fin n → ℕ) :
    ∃ (p : Fin n ⊕ Fin n → Polynomial ℝ) (α' β' : Fin n ⊕ Fin n → Fin n → ℕ),
      (∀ k, p k = 0 ∨ ∃ i, 1 ≤ α' k i) ∧
      ∀ x : ℝ, HasDerivAt
        (fun t ↦ ∏ i : Fin n,
          gaussianPDFReal 0 1 ((g i).eval t) ^ α i * cdf (gaussianReal 0 1) ((g i).eval t) ^ β i)
        (∑ k : Fin n ⊕ Fin n, (p k).eval x *
          ∏ i : Fin n,
            gaussianPDFReal 0 1 ((g i).eval x) ^ α' k i *
              cdf (gaussianReal 0 1) ((g i).eval x) ^ β' k i) x := by
  refine ⟨prodGaussianDerivPoly g α β, prodGaussianDerivPdfExp α, prodGaussianDerivCdfExp β,
    fun k ↦ ?_, hasDerivAt_prod_gaussianPDFReal_mul_cdf_poly g α β⟩
  cases k with
  | inl j =>
    rcases Nat.eq_zero_or_pos (α j) with hj | hj
    · left
      simp [hj]
    · right
      exact ⟨j, Nat.succ_le_of_lt hj⟩
  | inr j =>
    right
    exact ⟨j, by simp⟩

private lemma inv_sqrt_two_pi_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
  refine inv_le_one_of_one_le₀ ?_
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])

private lemma gaussianPDFReal_zero_one_le_one (u : ℝ) : gaussianPDFReal 0 1 u ≤ 1 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp : Real.exp (-(u ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  nlinarith [inv_sqrt_two_pi_le_one, Real.exp_pos (-(u ^ 2 / 2))]

private lemma prod_gaussianPDFReal_mul_cdf_le_gaussianPDFReal {n : ℕ}
    (g : Fin n → Polynomial ℝ) (α β : Fin n → ℕ) {i₀ : Fin n} (hα : 1 ≤ α i₀) (x : ℝ) :
    ∏ i : Fin n,
      gaussianPDFReal 0 1 ((g i).eval x) ^ α i * cdf (gaussianReal 0 1) ((g i).eval x) ^ β i ≤
      gaussianPDFReal 0 1 ((g i₀).eval x) := by
  let F : Fin n → ℝ := fun i ↦
    gaussianPDFReal 0 1 ((g i).eval x) ^ α i * cdf (gaussianReal 0 1) ((g i).eval x) ^ β i
  have hFnn : ∀ i, 0 ≤ F i := fun i ↦
    mul_nonneg (pow_nonneg (gaussianPDFReal_nonneg 0 1 _) _) (pow_nonneg (cdf_nonneg _ _) _)
  have hFle : ∀ i, F i ≤ 1 := fun i ↦
    (mul_le_of_le_one_left (pow_nonneg (cdf_nonneg _ _) _)
      (pow_le_one₀ (gaussianPDFReal_nonneg 0 1 _) (gaussianPDFReal_zero_one_le_one _))).trans
      (pow_le_one₀ (cdf_nonneg _ _) (cdf_le_one _ _))
  have hi₀ : F i₀ ≤ gaussianPDFReal 0 1 ((g i₀).eval x) := by
    have hφ : gaussianPDFReal 0 1 ((g i₀).eval x) ^ α i₀ ≤ gaussianPDFReal 0 1 ((g i₀).eval x) := by
      simpa using pow_le_pow_of_le_one (gaussianPDFReal_nonneg 0 1 _)
        (gaussianPDFReal_zero_one_le_one _) hα
    exact (mul_le_of_le_one_right (pow_nonneg (gaussianPDFReal_nonneg 0 1 _) _)
      (pow_le_one₀ (cdf_nonneg _ _) (cdf_le_one _ _))).trans hφ
  rw [← Finset.prod_erase_mul Finset.univ F (Finset.mem_univ i₀)]
  exact (mul_le_mul (Finset.prod_le_one₀ (fun i _ ↦ hFnn i) fun i _ ↦ hFle i) hi₀ (hFnn i₀)
    zero_le_one).trans_eq (one_mul _)

private lemma abs_le_abs_eval_of_natDegree_pos {q : Polynomial ℝ} (hq : 1 ≤ q.natDegree) {x : ℝ}
    (hx : max 1 (2 * (∑ r ∈ Finset.range q.natDegree, |q.coeff r|) / |q.leadingCoeff|) ≤ |x|) :
    (|q.leadingCoeff| / 2) * |x| ≤ |q.eval x| := by
  have hx1 : 1 ≤ |x| := le_trans (le_max_left _ _) hx
  have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq
  have hcd_pos : 0 < |q.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq0)
  have hsum : ∑ r ∈ Finset.range q.natDegree, |q.coeff r| ≤ (|q.leadingCoeff| / 2) * |x| := by
    have h2 := le_trans (le_max_right 1 _) hx
    rw [div_le_iff₀ hcd_pos] at h2; linarith
  have heval : q.eval x =
      (∑ r ∈ Finset.range q.natDegree, q.coeff r * x ^ r) + q.leadingCoeff * x ^ q.natDegree := by
    rw [q.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
  have hlow : |∑ r ∈ Finset.range q.natDegree, q.coeff r * x ^ r| ≤
      (|q.leadingCoeff| / 2) * |x| ^ q.natDegree := calc
    _ ≤ ∑ r ∈ Finset.range q.natDegree, |q.coeff r * x ^ r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range q.natDegree, |q.coeff r| * |x| ^ (q.natDegree - 1) :=
        Finset.sum_le_sum fun r hr ↦ by
          rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hx1 (by have := Finset.mem_range.mp hr; omega)) (abs_nonneg _)
    _ = (∑ r ∈ Finset.range q.natDegree, |q.coeff r|) * |x| ^ (q.natDegree - 1) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ ((|q.leadingCoeff| / 2) * |x|) * |x| ^ (q.natDegree - 1) :=
        mul_le_mul_of_nonneg_right hsum (pow_nonneg (abs_nonneg x) _)
    _ = (|q.leadingCoeff| / 2) * |x| ^ q.natDegree := by
        rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hq]
  have htri : |q.leadingCoeff| * |x| ^ q.natDegree ≤
      |q.eval x| + |∑ r ∈ Finset.range q.natDegree, q.coeff r * x ^ r| := calc
    _ = |q.eval x - ∑ r ∈ Finset.range q.natDegree, q.coeff r * x ^ r| := by
        rw [heval, add_sub_cancel_left, abs_mul, abs_pow]
    _ ≤ _ := abs_sub _ _
  exact (mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hx1 hq)
    (by positivity)).trans (by linarith)

/-- Integrability on `ℝ` of a polynomial times a finite product of polynomial-composed standard
Gaussian PDFs and CDFs whenever at least one factor has positive PDF exponent `1 ≤ α i₀` and
positive degree `1 ≤ (g i₀).natDegree`. -/
theorem integrable_eval_mul_prod_gaussianPDFReal_mul_cdf {n : ℕ} (p : Polynomial ℝ)
    (g : Fin n → Polynomial ℝ) (α β : Fin n → ℕ)
    (hdeg : ∃ i₀ : Fin n, 1 ≤ α i₀ ∧ 1 ≤ (g i₀).natDegree) :
    Integrable
      (fun x : ℝ ↦ p.eval x * ∏ i : Fin n,
        gaussianPDFReal 0 1 ((g i).eval x) ^ α i * cdf (gaussianReal 0 1) ((g i).eval x) ^ β i)
      volume := by
  obtain ⟨i₀, hα, hd⟩ := hdeg
  let R₀ : ℝ := max 1 (2 * (∑ r ∈ Finset.range (g i₀).natDegree, |(g i₀).coeff r|) /
    |(g i₀).leadingCoeff|)
  let a₀ : ℝ := (g i₀).leadingCoeff ^ 2 / 8
  have hgi0 : g i₀ ≠ 0 := fun h ↦ by simp [h] at hd
  have ha₀ : 0 < a₀ := div_pos (sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hgi0))
    (by positivity)
  let C : ℝ := ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|
  let q : Polynomial ℝ :=
    Polynomial.C (2 * C * Real.exp (a₀ * R₀ ^ 2)) * (1 + Polynomial.X ^ (2 * p.natDegree))
  have hdom : Integrable (fun x : ℝ ↦ q.eval x * Real.exp (-a₀ * x ^ 2 + 0 * x + 0)) volume :=
    integrable_eval_mul_exp_quadratic q ha₀ 0 0
  have hmeas : Measurable (fun x : ℝ ↦ p.eval x * ∏ i : Fin n,
      gaussianPDFReal 0 1 ((g i).eval x) ^ α i * cdf (gaussianReal 0 1) ((g i).eval x) ^ β i) :=
    p.continuous.measurable.mul (Finset.measurable_prod _ fun i _ ↦
      ((measurable_gaussianPDFReal 0 1).comp (g i).continuous.measurable).pow_const _ |>.mul
        (((monotone_cdf (gaussianReal 0 1)).measurable.comp
          (g i).continuous.measurable).pow_const _))
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hprod_nn : 0 ≤ ∏ i : Fin n,
      gaussianPDFReal 0 1 ((g i).eval x) ^ α i * cdf (gaussianReal 0 1) ((g i).eval x) ^ β i :=
    Finset.prod_nonneg fun i _ ↦
      mul_nonneg (pow_nonneg (gaussianPDFReal_nonneg 0 1 _) _) (pow_nonneg (cdf_nonneg _ _) _)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx2_nn : 0 ≤ x ^ (2 * p.natDegree) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) _
  have hp_le : |p.eval x| ≤ 2 * C * (1 + x ^ (2 * p.natDegree)) := by
    have hpow : |x| ^ p.natDegree ≤ 1 + x ^ (2 * p.natDegree) := by
      rcases le_or_gt |x| 1 with hx | hx
      · linarith [pow_le_one₀ (abs_nonneg x) hx (n := p.natDegree),
          pow_nonneg (sq_nonneg x) p.natDegree,
          show x ^ (2 * p.natDegree) = (x ^ 2) ^ p.natDegree by rw [pow_mul]]
      · have hle := pow_le_pow_right₀ hx.le (by omega : p.natDegree ≤ 2 * p.natDegree)
        rw [pow_mul, sq_abs, ← pow_mul] at hle; linarith
    calc |p.eval x| ≤ C * (1 + |x| ^ p.natDegree) := abs_eval_le_sum_mul_one_add_pow p x
      _ ≤ C * (2 * (1 + x ^ (2 * p.natDegree))) :=
          mul_le_mul_of_nonneg_left (by linarith) hC_nn
      _ = _ := by ring
  have hprod_le : ∏ i : Fin n,
      gaussianPDFReal 0 1 ((g i).eval x) ^ α i * cdf (gaussianReal 0 1) ((g i).eval x) ^ β i ≤
      Real.exp (a₀ * R₀ ^ 2) * Real.exp (-a₀ * x ^ 2) := by
    have hle_φ := prod_gaussianPDFReal_mul_cdf_le_gaussianPDFReal g α β hα x
    rcases le_or_gt R₀ |x| with hx | hx
    · have hsq : ((|(g i₀).leadingCoeff| / 2) * |x|) ^ 2 ≤ |(g i₀).eval x| ^ 2 :=
        pow_le_pow_left₀ (by positivity) (abs_le_abs_eval_of_natDegree_pos hd hx) 2
      rw [mul_pow, div_pow, sq_abs, sq_abs, sq_abs] at hsq
      have hφ_exp : gaussianPDFReal 0 1 ((g i₀).eval x) ≤ Real.exp (-a₀ * x ^ 2) := by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one]
        exact (mul_le_mul inv_sqrt_two_pi_le_one
          (Real.exp_le_exp.mpr (by dsimp [a₀]; linarith))
          (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
      exact hle_φ.trans (hφ_exp.trans (le_mul_of_one_le_left (Real.exp_pos _).le
        (Real.one_le_exp (mul_nonneg ha₀.le (sq_nonneg _)))))
    · have hxsq : x ^ 2 ≤ R₀ ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx.le 2
      have hexp1 : 1 ≤ Real.exp (a₀ * R₀ ^ 2 + (-a₀ * x ^ 2)) :=
        Real.one_le_exp (by nlinarith [ha₀.le])
      rw [Real.exp_add] at hexp1
      exact (hle_φ.trans (gaussianPDFReal_zero_one_le_one _)).trans hexp1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hprod_nn]
  simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, zero_mul, add_zero]
  calc |p.eval x| * _
      ≤ (2 * C * (1 + x ^ (2 * p.natDegree))) *
          (Real.exp (a₀ * R₀ ^ 2) * Real.exp (-a₀ * x ^ 2)) :=
        mul_le_mul hp_le hprod_le hprod_nn (by positivity)
    _ = 2 * C * Real.exp (a₀ * R₀ ^ 2) * (1 + x ^ (2 * p.natDegree)) * Real.exp (-a₀ * x ^ 2) := by
        ring

/-- Integrability on `ℝ` of each polynomial-weighted summand in the derivative of a finite product
of polynomial-composed standard Gaussian PDFs and CDFs, for arbitrary polynomials `p` and `g`. -/
theorem integrable_eval_mul_prodGaussianDeriv_summand {n : ℕ} (p : Polynomial ℝ)
    (g : Fin n → Polynomial ℝ) (α β : Fin n → ℕ) (k : Fin n ⊕ Fin n) :
    Integrable (fun x : ℝ ↦
      p.eval x * (prodGaussianDerivPoly g α β k).eval x *
        ∏ i : Fin n,
          gaussianPDFReal 0 1 ((g i).eval x) ^ prodGaussianDerivPdfExp α k i *
            cdf (gaussianReal 0 1) ((g i).eval x) ^ prodGaussianDerivCdfExp β k i) volume := by
  simp_rw [← Polynomial.eval_mul (p := p) (q := prodGaussianDerivPoly g α β k)]
  cases k with
  | inl j =>
    rcases Nat.eq_zero_or_pos (α j) with hjα | hjα
    · simp [hjα]
    · rcases Nat.eq_zero_or_pos (g j).natDegree with hjd | hjd
      · have hder : (g j).derivative = 0 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hjd, Polynomial.derivative_C]
        simp [hder]
      · exact integrable_eval_mul_prod_gaussianPDFReal_mul_cdf _ g _ _ ⟨j, hjα, hjd⟩
  | inr j =>
    rcases Nat.eq_zero_or_pos (g j).natDegree with hjd | hjd
    · have hder : (g j).derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hjd, Polynomial.derivative_C]
      simp [hder]
    · exact integrable_eval_mul_prod_gaussianPDFReal_mul_cdf _ g _ _ ⟨j, by simp, hjd⟩

/-- Integrability on `ℝ` of a polynomial `p` times the `2n`-term derivative expansion of a finite
product of polynomial-composed standard Gaussian PDFs and CDFs, for arbitrary polynomials `g`. -/
theorem integrable_deriv_prod_gaussianPDFReal_mul_cdf_poly {n : ℕ} (p : Polynomial ℝ)
    (g : Fin n → Polynomial ℝ) (α β : Fin n → ℕ) :
    Integrable (fun x : ℝ ↦ p.eval x *
      ∑ k : Fin n ⊕ Fin n, (prodGaussianDerivPoly g α β k).eval x *
        ∏ i : Fin n,
          gaussianPDFReal 0 1 ((g i).eval x) ^ prodGaussianDerivPdfExp α k i *
            cdf (gaussianReal 0 1) ((g i).eval x) ^ prodGaussianDerivCdfExp β k i) volume := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    integrable_eval_mul_prodGaussianDeriv_summand p g α β k

/-- Integrability on `ℝ` of `x ↦ p.eval x * deriv (fun t ↦ ∏ i, φ(g i t)^α i * Φ(g i t)^β i) x`
for arbitrary polynomials `p` and `g`. -/
theorem integrable_eval_mul_deriv_prod_gaussianPDFReal_mul_cdf {n : ℕ} (p : Polynomial ℝ)
    (g : Fin n → Polynomial ℝ) (α β : Fin n → ℕ) :
    Integrable (fun x : ℝ ↦ p.eval x *
      deriv (fun t : ℝ ↦ ∏ i : Fin n,
        gaussianPDFReal 0 1 ((g i).eval t) ^ α i * cdf (gaussianReal 0 1) ((g i).eval t) ^ β i) x)
      volume :=
  (integrable_deriv_prod_gaussianPDFReal_mul_cdf_poly p g α β).congr
    (ae_of_all _ fun x ↦ by
      dsimp only
      rw [(hasDerivAt_prod_gaussianPDFReal_mul_cdf_poly g α β x).deriv])

end ProductPdfCdfCalculus

end PaperLib.ProbabilityTheory

end
