/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.HermiteCovariance
public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# The Standard Bivariate Normal Density and Truncated Moment Identities

This module defines the classical standard bivariate normal probability density function
`PaperLib.ProbabilityTheory.bivariateStdNormalPDFReal` and its `ℝ≥0∞`-valued companion
`PaperLib.ProbabilityTheory.bivariateStdNormalPDF`, proves their conditional-marginal factorization
and symmetries, identifies `ProbabilityTheory.bivariateStdGaussian ρ` for `|ρ| < 1` with Lebesgue
measure on `ℝ × ℝ` weighted by `bivariateStdNormalPDF ρ` (together with its Bochner and scalar
expectation formulas and singular boundary contrast at `|ρ| = 1`), and establishes the exact
univariate and bivariate truncated Gaussian moment identities and Rice–Cramér–Leadbetter peak-height
tail derivative, all proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.bivariateStdNormalPDFReal`: real-valued standard bivariate normal
  density $P_\rho(x, y) = (2\pi\sqrt{1 - \rho^2})^{-1}
  \exp(-(x^2 - 2\rho xy + y^2)/(2(1-\rho^2)))$.
- `PaperLib.ProbabilityTheory.bivariateStdNormalPDF`: `ℝ≥0∞`-valued lift of
  `bivariateStdNormalPDFReal`.
- `PaperLib.ProbabilityTheory.bivariatePeakTail`: Rice–Cramér–Leadbetter peak-height tail function
  $F_\rho(u) = Q(u / \sqrt{1 - \rho^2}) - \sqrt{2\pi}\,\rho\,\phi(u)\,
  \Phi(-\rho u / \sqrt{1 - \rho^2})$.

## Main results

- **Density properties & conditional factorization**: positivity, vanishing for `1 ≤ |ρ|`,
  uncorrelated product factorization (`bivariateStdNormalPDFReal_zero`), coordinate/sign/correlation
  symmetries, measurability, continuity, `bivariateStdNormalPDFReal_eq_mul_cond_std`, and
  `bivariateStdNormalPDFReal_eq_mul_gaussianPDFReal`.
- **Measure & expectation identification and singular contrast**:
  `PaperLib.ProbabilityTheory.bivariateStdGaussian_eq_withDensity_normalPDF`,
  `PaperLib.ProbabilityTheory.integrable_bivariateStdGaussian_iff`,
  `PaperLib.ProbabilityTheory.integrable_bivariateStdNormalPDFReal`,
  `PaperLib.ProbabilityTheory.integral_bivariateStdGaussian_eq`,
  `PaperLib.ProbabilityTheory.integral_real_bivariateStdGaussian_eq`,
  `PaperLib.ProbabilityTheory.integral_bivariateStdNormalPDFReal`,
  `PaperLib.ProbabilityTheory.mutuallySingular_bivariateStdGaussian_volume_of_abs_eq_one`, and
  `PaperLib.ProbabilityTheory.bivariateStdGaussian_ne_withDensity_of_abs_eq_one`.
- **Univariate & bivariate truncated Gaussian moment identities**:
  `PaperLib.ProbabilityTheory.integral_Iic_zero_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_Iio_zero_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_indicator_Iio_zero_id_gaussianReal`,
  `PaperLib.ProbabilityTheory.intervalIntegral_zero_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.intervalIntegral_zero_sq_mul_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.integral_Iio_zero_shifted_gaussianPDFReal`,
  `PaperLib.ProbabilityTheory.hasDerivAt_bivariatePeakTail`,
  `PaperLib.ProbabilityTheory.tendsto_bivariatePeakTail_atTop`,
  `PaperLib.ProbabilityTheory.tendsto_bivariatePeakTail_atBot`, and
  `PaperLib.ProbabilityTheory.integral_indicator_Ioi_mul_indicator_Iio_bivariateStdGaussian`.

## References

- Y. L. Tong, *The Multivariate Normal Distribution*, Springer, New York, 1990,
  doi:10.1007/978-1-4613-9655-0.
- S. Kotz, N. Balakrishnan, and N. L. Johnson, *Continuous Multivariate Distributions, Vol. 1:
  Models and Applications*, 2nd ed., Wiley, New York, 2000, doi:10.1002/0471722065.
- R. L. Plackett, *A reduction formula for normal multivariate integrals*, Biometrika **41**
  (1954), no. 3–4, 351–360, doi:10.1093/biomet/41.3-4.351.
- G. M. Tallis, *The moment generating function of the truncated multi-normal distribution*,
  J. R. Stat. Soc. Ser. B **23** (1961), no. 1, 223–229, doi:10.1111/j.2517-6161.1961.tb00408.x.

## Tags

bivariate normal, Gaussian density, truncated moments, Rice-Cramer-Leadbetter, singular boundary
-/

public section

noncomputable section

open Filter MeasureTheory Set _root_.ProbabilityTheory
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. The Standard Bivariate Normal Density and Conditional Factorization -/

/-- The real-valued standard bivariate normal probability density function with correlation
parameter `ρ` at `p = (x, y) ∈ ℝ × ℝ`:
`P_ρ(x, y) = (2π √(1 - ρ²))⁻¹ exp(-(x² - 2ρxy + y²) / (2(1 - ρ²)))`. -/
@[expose] def bivariateStdNormalPDFReal (ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ *
    Real.exp (-(p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2) / (2 * (1 - ρ ^ 2)))

/-- Curried defining equation for `PaperLib.ProbabilityTheory.bivariateStdNormalPDFReal`. -/
theorem bivariateStdNormalPDFReal_def (ρ : ℝ) :
    bivariateStdNormalPDFReal ρ = fun p : ℝ × ℝ ↦
      (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ *
        Real.exp (-(p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2) / (2 * (1 - ρ ^ 2))) := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.bivariateStdNormalPDFReal`. -/
@[grind =]
theorem bivariateStdNormalPDFReal_apply (ρ : ℝ) (p : ℝ × ℝ) :
    bivariateStdNormalPDFReal ρ p =
      (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ *
        Real.exp (-(p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2) / (2 * (1 - ρ ^ 2))) := rfl

/-- The `ℝ≥0∞`-valued standard bivariate normal probability density function with correlation
parameter `ρ`, defined as `ENNReal.ofReal (bivariateStdNormalPDFReal ρ p)`. -/
@[expose] def bivariateStdNormalPDF (ρ : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (bivariateStdNormalPDFReal ρ p)

/-- Curried defining equation for `PaperLib.ProbabilityTheory.bivariateStdNormalPDF`. -/
theorem bivariateStdNormalPDF_def (ρ : ℝ) :
    bivariateStdNormalPDF ρ = fun p : ℝ × ℝ ↦
      ENNReal.ofReal (bivariateStdNormalPDFReal ρ p) := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.bivariateStdNormalPDF`. -/
@[grind =]
theorem bivariateStdNormalPDF_apply (ρ : ℝ) (p : ℝ × ℝ) :
    bivariateStdNormalPDF ρ p = ENNReal.ofReal (bivariateStdNormalPDFReal ρ p) := rfl

private lemma one_sub_sq_pos_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)

private lemma one_sub_sq_nonpos_of_one_le_abs {ρ : ℝ} (hρ : 1 ≤ |ρ|) : 1 - ρ ^ 2 ≤ 0 :=
  sub_nonpos.mpr ((one_le_sq_iff_one_le_abs ρ).mpr hρ)

/-- `bivariateStdNormalPDFReal ρ p` is nonnegative for all `ρ : ℝ` and `p : ℝ × ℝ`. -/
theorem bivariateStdNormalPDFReal_nonneg (ρ : ℝ) (p : ℝ × ℝ) :
    0 ≤ bivariateStdNormalPDFReal ρ p := by
  rw [bivariateStdNormalPDFReal_apply]
  positivity

/-- For `|ρ| < 1`, `bivariateStdNormalPDFReal ρ p` is strictly positive everywhere on `ℝ × ℝ`. -/
theorem bivariateStdNormalPDFReal_pos {ρ : ℝ} (hρ : |ρ| < 1) (p : ℝ × ℝ) :
    0 < bivariateStdNormalPDFReal ρ p := by
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  rw [bivariateStdNormalPDFReal_apply]
  positivity

/-- When `1 ≤ |ρ|`, `bivariateStdNormalPDFReal ρ p` vanishes by `Real.sqrt` of a nonpositive
real. -/
theorem bivariateStdNormalPDFReal_eq_zero_of_one_le_abs {ρ : ℝ} (hρ : 1 ≤ |ρ|) (p : ℝ × ℝ) :
    bivariateStdNormalPDFReal ρ p = 0 := by
  rw [bivariateStdNormalPDFReal_apply,
    Real.sqrt_eq_zero_of_nonpos (one_sub_sq_nonpos_of_one_le_abs hρ)]
  simp

/-- For `|ρ| < 1`, the `ℝ≥0∞`-valued bivariate normal density is strictly positive everywhere. -/
theorem bivariateStdNormalPDF_pos {ρ : ℝ} (hρ : |ρ| < 1) (p : ℝ × ℝ) :
    0 < bivariateStdNormalPDF ρ p :=
  ENNReal.ofReal_pos.mpr (bivariateStdNormalPDFReal_pos hρ p)

/-- The `ℝ≥0∞`-valued standard bivariate normal density is everywhere finite. -/
@[simp]
theorem bivariateStdNormalPDF_ne_top (ρ : ℝ) (p : ℝ × ℝ) :
    bivariateStdNormalPDF ρ p ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- The `ℝ≥0∞`-valued standard bivariate normal density is strictly less than `⊤`. -/
theorem bivariateStdNormalPDF_lt_top (ρ : ℝ) (p : ℝ × ℝ) :
    bivariateStdNormalPDF ρ p < ⊤ :=
  ENNReal.ofReal_lt_top

/-- Converting `bivariateStdNormalPDF ρ p` to `ℝ` recovers `bivariateStdNormalPDFReal ρ p`. -/
@[simp]
theorem toReal_bivariateStdNormalPDF (ρ : ℝ) (p : ℝ × ℝ) :
    (bivariateStdNormalPDF ρ p).toReal = bivariateStdNormalPDFReal ρ p := by
  rw [bivariateStdNormalPDF_apply, ENNReal.toReal_ofReal (bivariateStdNormalPDFReal_nonneg ρ p)]

/-- At zero correlation, the bivariate standard normal density factors into the product of two
univariate standard normal densities. -/
@[simp]
theorem bivariateStdNormalPDFReal_zero (p : ℝ × ℝ) :
    bivariateStdNormalPDFReal 0 p = gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2 := by
  have h2pi : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [bivariateStdNormalPDFReal_apply, TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one,
    mul_one]
  rw [show (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(p.1 ^ 2 / 2)) *
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(p.2 ^ 2 / 2))) =
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
        (Real.exp (-(p.1 ^ 2 / 2)) * Real.exp (-(p.2 ^ 2 / 2))) by ring,
    h2pi, ← Real.exp_add]
  congr 2
  ring

/-- Coordinate-swap symmetry `P_ρ(y, x) = P_ρ(x, y)` of the standard bivariate normal density. -/
theorem bivariateStdNormalPDFReal_swap (ρ : ℝ) (p : ℝ × ℝ) :
    bivariateStdNormalPDFReal ρ p.swap = bivariateStdNormalPDFReal ρ p := by
  simp only [bivariateStdNormalPDFReal_apply, Prod.fst_swap, Prod.snd_swap]
  congr 2
  ring

/-- Simultaneous sign symmetry `P_ρ(-x, -y) = P_ρ(x, y)` of the standard bivariate normal
density. -/
theorem bivariateStdNormalPDFReal_neg_neg (ρ x y : ℝ) :
    bivariateStdNormalPDFReal ρ (-x, -y) = bivariateStdNormalPDFReal ρ (x, y) := by
  simp only [bivariateStdNormalPDFReal_apply]
  congr 2
  ring

/-- Correlation-and-second-coordinate sign symmetry `P_{-ρ}(x, -y) = P_ρ(x, y)`. -/
theorem bivariateStdNormalPDFReal_neg_corr_snd_neg (ρ x y : ℝ) :
    bivariateStdNormalPDFReal (-ρ) (x, -y) = bivariateStdNormalPDFReal ρ (x, y) := by
  simp only [bivariateStdNormalPDFReal_apply, neg_sq]
  congr 2
  ring

/-- Correlation-and-first-coordinate sign symmetry `P_{-ρ}(-x, y) = P_ρ(x, y)`. -/
theorem bivariateStdNormalPDFReal_neg_corr_fst_neg (ρ x y : ℝ) :
    bivariateStdNormalPDFReal (-ρ) (-x, y) = bivariateStdNormalPDFReal ρ (x, y) := by
  simp only [bivariateStdNormalPDFReal_apply, neg_sq]
  congr 2
  ring

/-- The real-valued standard bivariate normal density is Borel measurable for every `ρ : ℝ`. -/
@[fun_prop]
theorem measurable_bivariateStdNormalPDFReal (ρ : ℝ) :
    Measurable (bivariateStdNormalPDFReal ρ) := by
  rw [bivariateStdNormalPDFReal_def]
  fun_prop

/-- The `ℝ≥0∞`-valued standard bivariate normal density is Borel measurable for every `ρ : ℝ`. -/
@[fun_prop]
theorem measurable_bivariateStdNormalPDF (ρ : ℝ) :
    Measurable (bivariateStdNormalPDF ρ) :=
  (measurable_bivariateStdNormalPDFReal ρ).ennreal_ofReal

/-- `bivariateStdNormalPDFReal ρ` is continuous on `ℝ × ℝ` for every `ρ : ℝ`. -/
@[fun_prop]
theorem continuous_bivariateStdNormalPDFReal (ρ : ℝ) :
    Continuous (bivariateStdNormalPDFReal ρ) := by
  rw [bivariateStdNormalPDFReal_def]
  fun_prop

/-- **Conditional-marginal factorization (standardized form)**: for `|ρ| < 1`,
`P_ρ(x, y) = φ(x) * ((√(1 - ρ²))⁻¹ * φ((y - ρ x) / √(1 - ρ²)))`. -/
theorem bivariateStdNormalPDFReal_eq_mul_cond_std {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    bivariateStdNormalPDFReal ρ (x, y) =
      gaussianPDFReal 0 1 x *
        ((Real.sqrt (1 - ρ ^ 2))⁻¹ *
          gaussianPDFReal 0 1 ((y - ρ * x) / Real.sqrt (1 - ρ ^ 2))) := by
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h1
  have hσ2 : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1.le
  have h2pi : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [bivariateStdNormalPDFReal_apply, TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  change (2 * Real.pi * σ)⁻¹ * Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) =
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) *
      (σ⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((y - ρ * x) / σ) ^ 2 / 2))))
  have hpre : (Real.sqrt (2 * Real.pi))⁻¹ * (σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) =
      (2 * Real.pi * σ)⁻¹ := by
    calc (Real.sqrt (2 * Real.pi))⁻¹ * (σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) * σ⁻¹ := by ring
      _ = (2 * Real.pi)⁻¹ * σ⁻¹ := by rw [h2pi]
      _ = (2 * Real.pi * σ)⁻¹ := by field_simp [Real.pi_pos.ne', hσ_pos.ne']
  have hexp : -(x ^ 2 / 2) + -(((y - ρ * x) / σ) ^ 2 / 2) =
      -(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)) := by
    rw [div_pow, hσ2]
    field_simp [h1.ne']
    ring
  calc (2 * Real.pi * σ)⁻¹ * Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))
      = ((Real.sqrt (2 * Real.pi))⁻¹ * (σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)) *
          Real.exp (-(x ^ 2 / 2) + -(((y - ρ * x) / σ) ^ 2 / 2)) := by rw [hpre, hexp]
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) *
          (σ⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((y - ρ * x) / σ) ^ 2 / 2)))) := by
        rw [Real.exp_add]
        ring

/-- **Conditional-marginal factorization (Gaussian kernel form)**: for `|ρ| < 1`,
`P_ρ(x, y) = gaussianPDFReal 0 1 x * gaussianPDFReal (ρ * x) (1 - ρ ^ 2).toNNReal y`. -/
theorem bivariateStdNormalPDFReal_eq_mul_gaussianPDFReal {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    bivariateStdNormalPDFReal ρ (x, y) =
      gaussianPDFReal 0 1 x * gaussianPDFReal (ρ * x) (1 - ρ ^ 2).toNNReal y := by
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  have hcond := TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one
    (ρ * x) (1 - ρ ^ 2).toNNReal y
  rw [Real.coe_toNNReal _ h1.le, div_eq_inv_mul] at hcond
  rw [bivariateStdNormalPDFReal_eq_mul_cond_std hρ, hcond]

/-! ### 2. Measure and Expectation Identification and Singular Boundary Contrast -/

/-- **Lebesgue density presentation of `bivariateStdGaussian ρ`**: for `|ρ| < 1`,
`bivariateStdGaussian ρ = volume.withDensity (bivariateStdNormalPDF ρ)`. -/
theorem bivariateStdGaussian_eq_withDensity_normalPDF {ρ : ℝ} (hρ : |ρ| < 1) :
    bivariateStdGaussian ρ = (volume : Measure (ℝ × ℝ)).withDensity (bivariateStdNormalPDF ρ) := by
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  set v : ℝ≥0 := (1 - ρ ^ 2).toNNReal
  have hv_ne : v ≠ 0 := (Real.toNNReal_pos.mpr h1).ne'
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ_sq : NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1 = v := by
    ext
    simp only [mul_one, NNReal.coe_mk, v]
    rw [Real.sq_sqrt h1.le, Real.coe_toNNReal _ h1.le]
  -- Step 1: disintegrate the pushforward of `N(0,1) ⊗ N(0,1)` along the Cholesky map
  ext s hs
  rw [bivariateStdGaussian_def, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply (hs.preimage (by fun_prop))]
  -- Step 2: identify each conditional inner fiber as `N(ρ x, 1 - ρ²)` with its Lebesgue density
  have hinner : ∀ x : ℝ,
      gaussianReal 0 1 (Prod.mk x ⁻¹'
          ((fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + σ * p.2)) ⁻¹' s)) =
        ∫⁻ y, s.indicator (fun p : ℝ × ℝ ↦ gaussianPDF (ρ * p.1) v p.2) (x, y) := fun x ↦ by
    have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ ρ * x + σ * z) = gaussianReal (ρ * x) v := by
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero, hσ_sq]
    have hset : Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + σ * p.2)) ⁻¹' s) =
        (fun z : ℝ ↦ ρ * x + σ * z) ⁻¹' (Prod.mk x ⁻¹' s) := rfl
    have hsx : MeasurableSet (Prod.mk x ⁻¹' s) := hs.preimage (by fun_prop)
    rw [hset, ← Measure.map_apply (by fun_prop) hsx, hmap,
      gaussianReal_apply (ρ * x) hv_ne (Prod.mk x ⁻¹' s), ← lintegral_indicator hsx]
    refine lintegral_congr fun y ↦ ?_
    by_cases hxy : (x, y) ∈ s
    · have hy : y ∈ Prod.mk x ⁻¹' s := hxy
      rw [indicator_of_mem hy, indicator_of_mem hxy]
    · have hy : y ∉ Prod.mk x ⁻¹' s := hxy
      rw [indicator_of_notMem hy, indicator_of_notMem hxy]
  -- Step 3: combine marginal `N(0,1)` density and conditional kernel via Tonelli
  have hmeas_cond : Measurable (s.indicator fun p : ℝ × ℝ ↦ gaussianPDF (ρ * p.1) v p.2) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ gaussianPDF (ρ * p.1) v p.2).indicator hs
  rw [lintegral_congr hinner, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
      hmeas_cond.lintegral_prod_right']
  simp only [Pi.mul_apply]
  have hpull : ∀ x : ℝ,
      gaussianPDF 0 1 x * ∫⁻ y, s.indicator (fun p : ℝ × ℝ ↦ gaussianPDF (ρ * p.1) v p.2) (x, y) =
        ∫⁻ y, s.indicator (bivariateStdNormalPDF ρ) (x, y) := fun x ↦ by
    rw [← lintegral_const_mul' _ _ gaussianPDF_lt_top.ne]
    refine lintegral_congr fun y ↦ ?_
    by_cases hxy : (x, y) ∈ s
    · rw [indicator_of_mem hxy, indicator_of_mem hxy, bivariateStdNormalPDF_apply,
        bivariateStdNormalPDFReal_eq_mul_gaussianPDFReal hρ,
        ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x), gaussianPDF_def, gaussianPDF_def]
    · rw [indicator_of_notMem hxy, indicator_of_notMem hxy, mul_zero]
  simp_rw [hpull]
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, Measure.volume_eq_prod ℝ ℝ,
    lintegral_prod _ ((measurable_bivariateStdNormalPDF ρ).indicator hs).aemeasurable]

/-- For `|ρ| < 1`, a Banach-valued map `g : ℝ × ℝ → E` is integrable under `bivariateStdGaussian ρ`
if and only if `p ↦ bivariateStdNormalPDFReal ρ p • g p` is Lebesgue-integrable on `ℝ × ℝ`. -/
theorem integrable_bivariateStdGaussian_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} (hρ : |ρ| < 1) {g : ℝ × ℝ → E} :
    Integrable g (bivariateStdGaussian ρ) ↔
      Integrable (fun p : ℝ × ℝ ↦ bivariateStdNormalPDFReal ρ p • g p) volume := by
  rw [bivariateStdGaussian_eq_withDensity_normalPDF hρ,
    integrable_withDensity_iff_integrable_smul' (measurable_bivariateStdNormalPDF ρ)
      (ae_of_all _ (bivariateStdNormalPDF_lt_top ρ))]
  simp only [toReal_bivariateStdNormalPDF]

/-- For `|ρ| < 1`, `bivariateStdNormalPDFReal ρ` is integrable on `ℝ × ℝ` with respect to
Lebesgue measure. -/
theorem integrable_bivariateStdNormalPDFReal {ρ : ℝ} (hρ : |ρ| < 1) :
    Integrable (bivariateStdNormalPDFReal ρ) (volume : Measure (ℝ × ℝ)) := by
  have hc : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (bivariateStdGaussian ρ) := integrable_const 1
  rw [integrable_bivariateStdGaussian_iff hρ] at hc
  simpa only [smul_eq_mul, mul_one] using hc

/-- **Bochner expectation identity for `bivariateStdGaussian ρ`**: for `|ρ| < 1` and any Banach
space `E`, `∫ p, g p ∂(bivariateStdGaussian ρ) = ∫ p, bivariateStdNormalPDFReal ρ p • g p`. -/
theorem integral_bivariateStdGaussian_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} (hρ : |ρ| < 1) (g : ℝ × ℝ → E) :
    ∫ p, g p ∂(bivariateStdGaussian ρ) =
      ∫ p : ℝ × ℝ, bivariateStdNormalPDFReal ρ p • g p ∂volume := by
  rw [bivariateStdGaussian_eq_withDensity_normalPDF hρ,
    integral_withDensity_eq_integral_toReal_smul (measurable_bivariateStdNormalPDF ρ)
      (ae_of_all _ (bivariateStdNormalPDF_lt_top ρ))]
  simp only [toReal_bivariateStdNormalPDF]

/-- **Scalar expectation identity for `bivariateStdGaussian ρ`**: for `|ρ| < 1` and `g : ℝ × ℝ → ℝ`,
`∫ p, g p ∂(bivariateStdGaussian ρ) = ∫ p, g p * bivariateStdNormalPDFReal ρ p ∂volume`. -/
theorem integral_real_bivariateStdGaussian_eq {ρ : ℝ} (hρ : |ρ| < 1) (g : ℝ × ℝ → ℝ) :
    ∫ p, g p ∂(bivariateStdGaussian ρ) =
      ∫ p : ℝ × ℝ, g p * bivariateStdNormalPDFReal ρ p ∂volume := by
  rw [integral_bivariateStdGaussian_eq hρ]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- For `|ρ| < 1`, the total integral of `bivariateStdNormalPDFReal ρ` over `ℝ × ℝ` equals `1`. -/
theorem integral_bivariateStdNormalPDFReal {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ p : ℝ × ℝ, bivariateStdNormalPDFReal ρ p ∂volume = 1 := by
  have h1 := integral_real_bivariateStdGaussian_eq hρ (fun _ ↦ 1)
  simp only [integral_const, probReal_univ, one_smul, one_mul] at h1
  exact h1.symm

/-- **Singular boundary contrast (`|ρ| = 1`)**: when `|ρ| = 1`, `bivariateStdGaussian ρ` is
mutually singular with respect to planar Lebesgue measure `volume` on `ℝ × ℝ`. -/
theorem mutuallySingular_bivariateStdGaussian_volume_of_abs_eq_one {ρ : ℝ} (hρ : |ρ| = 1) :
    bivariateStdGaussian ρ ⟂ₘ (volume : Measure (ℝ × ℝ)) := by
  have hρ2 : ρ ^ 2 = 1 := by rw [← sq_abs, hρ, one_pow]
  have hσ : Real.sqrt (1 - ρ ^ 2) = 0 := by rw [hρ2, sub_self, Real.sqrt_zero]
  let L : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 = ρ * p.1}
  have hL_meas : MeasurableSet L :=
    isClosed_eq continuous_snd (continuous_const.mul continuous_fst) |>.measurableSet
  refine ⟨Lᶜ, hL_meas.compl, ?_, ?_⟩
  · rw [bivariateStdGaussian_def, Measure.map_apply (by fun_prop) hL_meas.compl]
    have hpre : (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)) ⁻¹' Lᶜ = ∅ := by
      ext p
      simp [L, hσ]
    rw [hpre, measure_empty]
  · rw [compl_compl, Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hL_meas]
    have hslice : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' L) = 0 := fun x ↦ by
      have hset : Prod.mk x ⁻¹' L = {ρ * x} := by
        ext y
        simp [L]
      rw [hset, measure_singleton]
    simp_rw [hslice]
    simp

/-- Sharpness witness for `bivariateStdGaussian_eq_withDensity_normalPDF`: when `|ρ| = 1`,
`bivariateStdGaussian ρ ≠ volume.withDensity (bivariateStdNormalPDF ρ)`. -/
theorem bivariateStdGaussian_ne_withDensity_of_abs_eq_one {ρ : ℝ} (hρ : |ρ| = 1) :
    bivariateStdGaussian ρ ≠ (volume : Measure (ℝ × ℝ)).withDensity (bivariateStdNormalPDF ρ) := by
  intro heq
  have h1 : (bivariateStdGaussian ρ) Set.univ = 1 := measure_univ
  have hz : bivariateStdNormalPDF ρ = 0 := by
    ext p
    rw [Pi.zero_apply, bivariateStdNormalPDF_apply,
      bivariateStdNormalPDFReal_eq_zero_of_one_le_abs hρ.ge, ENNReal.ofReal_zero]
  rw [heq, hz, withDensity_zero] at h1
  simp at h1

/-! ### 3. Univariate and Bivariate Truncated Gaussian Moment Identities -/

private lemma integrable_mul_gaussianPDFReal_zero_one :
    Integrable (fun y : ℝ ↦ y * gaussianPDFReal 0 1 y) volume := by
  have hid : Integrable (fun y : ℝ ↦ y) (gaussianReal 0 1) := by
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 1 1
  have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero (g := fun y : ℝ ↦ y)).mp hid
  exact h.congr (ae_of_all _ fun y ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

private lemma hasDerivAt_neg_gaussianPDFReal_zero_one (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -gaussianPDFReal 0 1 t) (y * gaussianPDFReal 0 1 y) y := by
  refine (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 y).neg.congr_deriv ?_
  simp

private lemma tendsto_gaussianPDFReal_zero_one_cocompact :
    Tendsto (gaussianPDFReal 0 1) (cocompact ℝ) (𝓝 0) := by
  have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1 / 2) one_half_pos 0).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  rw [mul_zero] at h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (h.congr fun x ↦ ?_)
  simp only [TauCeti.Probability.gaussianPDFReal_zero_one, Real.rpow_zero, one_mul, norm_mul,
    Real.norm_eq_abs, Real.abs_exp,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)))]
  ring_nf

private lemma tendsto_neg_gaussianPDFReal_zero_one_atBot :
    Tendsto (fun t : ℝ ↦ -gaussianPDFReal 0 1 t) atBot (𝓝 0) := by
  simpa using (tendsto_gaussianPDFReal_zero_one_cocompact.mono_left atBot_le_cocompact).neg

private lemma integral_Iic_mul_gaussianPDFReal (a : ℝ) :
    ∫ y in Set.Iic a, y * gaussianPDFReal 0 1 y = -gaussianPDFReal 0 1 a := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto'
    (fun y _ ↦ hasDerivAt_neg_gaussianPDFReal_zero_one y)
    integrable_mul_gaussianPDFReal_zero_one.integrableOn
    tendsto_neg_gaussianPDFReal_zero_one_atBot, sub_zero]

private lemma integral_Iio_mul_gaussianPDFReal (a : ℝ) :
    ∫ y in Set.Iio a, y * gaussianPDFReal 0 1 y = -gaussianPDFReal 0 1 a := by
  rw [← integral_Iic_eq_integral_Iio, integral_Iic_mul_gaussianPDFReal]

/-- Truncated first moment of the standard normal density on `(-∞, 0]`:
`∫ y in Iic 0, y * φ(y) = -(√(2π))⁻¹`. -/
theorem integral_Iic_zero_mul_gaussianPDFReal :
    ∫ y in Set.Iic (0 : ℝ), y * gaussianPDFReal 0 1 y = -(Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [integral_Iic_mul_gaussianPDFReal 0, gaussianPDFReal_zero_one_zero]

/-- Truncated first moment of the standard normal density on `(-∞, 0)`:
`∫ y in Iio 0, y * φ(y) = -(√(2π))⁻¹`. -/
theorem integral_Iio_zero_mul_gaussianPDFReal :
    ∫ y in Set.Iio (0 : ℝ), y * gaussianPDFReal 0 1 y = -(Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [← integral_Iic_eq_integral_Iio, integral_Iic_zero_mul_gaussianPDFReal]

/-- Expectation of `y ↦ 1_{(-∞, 0)}(y) * y` under `gaussianReal 0 1`:
`∫ y, (Iio 0).indicator id y ∂(gaussianReal 0 1) = -(√(2π))⁻¹`. -/
theorem integral_indicator_Iio_zero_id_gaussianReal :
    ∫ y, (Set.Iio (0 : ℝ)).indicator id y ∂(gaussianReal 0 1) = -(Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hfun : (fun y : ℝ ↦ gaussianPDFReal 0 1 y • (Set.Iio (0 : ℝ)).indicator id y) =
      (Set.Iio (0 : ℝ)).indicator (fun y : ℝ ↦ y * gaussianPDFReal 0 1 y) := by
    ext y
    by_cases hy : y ∈ Set.Iio (0 : ℝ)
    · simp [hy, mul_comm]
    · simp [hy]
  rw [hfun, integral_indicator measurableSet_Iio, integral_Iio_zero_mul_gaussianPDFReal]

/-- Oriented interval integral of the standard normal density from `0` to `u`:
`∫ z in 0..u, φ(z) = Φ(u) - 1 / 2`. -/
theorem intervalIntegral_zero_gaussianPDFReal (u : ℝ) :
    ∫ z in (0 : ℝ)..u, gaussianPDFReal 0 1 z = cdf (gaussianReal 0 1) u - 1 / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z)
    (integrable_gaussianPDFReal 0 1).intervalIntegrable,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]

/-- Oriented second-moment interval integral of the standard normal density from `0` to `u`:
`∫ z in 0..u, z² φ(z) = -u φ(u) + Φ(u) - 1 / 2`. -/
theorem intervalIntegral_zero_sq_mul_gaussianPDFReal (u : ℝ) :
    ∫ z in (0 : ℝ)..u, z ^ 2 * gaussianPDFReal 0 1 z =
      -u * gaussianPDFReal 0 1 u + cdf (gaussianReal 0 1) u - 1 / 2 := by
  have hderiv : ∀ z : ℝ,
      HasDerivAt (fun t : ℝ ↦ -t * gaussianPDFReal 0 1 t + cdf (gaussianReal 0 1) t)
        (z ^ 2 * gaussianPDFReal 0 1 z) z := fun z ↦ by
    have ht : HasDerivAt (fun t : ℝ ↦ -t) (-1) z := (hasDerivAt_id' z).neg
    refine ((ht.mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z)).add
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z)).congr_deriv ?_
    simp only [sub_zero, NNReal.coe_one, div_one]
    ring
  have hint : IntervalIntegrable (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 1 z) volume 0 u :=
    ((continuous_pow 2).mul (by rw [gaussianPDFReal_def]; fun_prop)).intervalIntegrable 0 u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hderiv z) hint,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  ring

/-- Shifted negative half-line first moment of the standard normal density:
`∫ y in Iio 0, y * φ(y - m) = m * Φ(-m) - φ(m)`. -/
theorem integral_Iio_zero_shifted_gaussianPDFReal (m : ℝ) :
    ∫ y in Set.Iio (0 : ℝ), y * gaussianPDFReal 0 1 (y - m) =
      m * cdf (gaussianReal 0 1) (-m) - gaussianPDFReal 0 1 m := by
  have h1 : Integrable (fun y : ℝ ↦ (y - m) * gaussianPDFReal 0 1 (y - m)) volume :=
    integrable_mul_gaussianPDFReal_zero_one.comp_sub_right m
  have h2 : Integrable (fun y : ℝ ↦ m * gaussianPDFReal 0 1 (y - m)) volume :=
    ((integrable_gaussianPDFReal 0 1).comp_sub_right m).const_mul m
  have hsplit : (fun y : ℝ ↦ y * gaussianPDFReal 0 1 (y - m)) =
      fun y : ℝ ↦ (y - m) * gaussianPDFReal 0 1 (y - m) + m * gaussianPDFReal 0 1 (y - m) := by
    ext y
    ring
  rw [hsplit, integral_add h1.integrableOn h2.integrableOn]
  have hpre : (fun y : ℝ ↦ y - m) ⁻¹' Set.Iio (-m) = Set.Iio (0 : ℝ) := by
    ext y
    simp
  have hmp : MeasurePreserving (fun y : ℝ ↦ y - m) volume volume :=
    measurePreserving_sub_right volume m
  have hint1 : ∫ y in Set.Iio (0 : ℝ), (y - m) * gaussianPDFReal 0 1 (y - m) =
      -gaussianPDFReal 0 1 m := by
    rw [← hpre, hmp.setIntegral_preimage_emb (MeasurableEquiv.subRight m).measurableEmbedding
      (fun w : ℝ ↦ w * gaussianPDFReal 0 1 w) (Set.Iio (-m)),
      integral_Iio_mul_gaussianPDFReal (-m),
      TauCeti.Probability.gaussianPDFReal_zero_neg 1 m]
  have hint2 : ∫ y in Set.Iio (0 : ℝ), m * gaussianPDFReal 0 1 (y - m) =
      m * cdf (gaussianReal 0 1) (-m) := by
    rw [integral_const_mul, ← hpre,
      hmp.setIntegral_preimage_emb (MeasurableEquiv.subRight m).measurableEmbedding
        (gaussianPDFReal 0 1) (Set.Iio (-m)),
      ← integral_Iic_eq_integral_Iio,
      TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero (-m),
      ← TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero (-m)]
  rw [hint1, hint2]
  ring

/-- The Rice–Cramér–Leadbetter peak-height tail function for correlation parameter `ρ`:
`F_ρ(u) = Q(u / √(1 - ρ²)) - √(2π) ρ φ(u) Φ(-ρ u / √(1 - ρ²))`. -/
@[expose] def bivariatePeakTail (ρ u : ℝ) : ℝ :=
  gaussianQ (u / Real.sqrt (1 - ρ ^ 2)) -
    Real.sqrt (2 * Real.pi) * ρ * gaussianPDFReal 0 1 u *
      cdf (gaussianReal 0 1) (-ρ * u / Real.sqrt (1 - ρ ^ 2))

/-- Curried defining equation for `PaperLib.ProbabilityTheory.bivariatePeakTail`. -/
theorem bivariatePeakTail_def (ρ : ℝ) :
    bivariatePeakTail ρ = fun u : ℝ ↦
      gaussianQ (u / Real.sqrt (1 - ρ ^ 2)) -
        Real.sqrt (2 * Real.pi) * ρ * gaussianPDFReal 0 1 u *
          cdf (gaussianReal 0 1) (-ρ * u / Real.sqrt (1 - ρ ^ 2)) := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.bivariatePeakTail`. -/
@[grind =]
theorem bivariatePeakTail_apply (ρ u : ℝ) :
    bivariatePeakTail ρ u =
      gaussianQ (u / Real.sqrt (1 - ρ ^ 2)) -
        Real.sqrt (2 * Real.pi) * ρ * gaussianPDFReal 0 1 u *
          cdf (gaussianReal 0 1) (-ρ * u / Real.sqrt (1 - ρ ^ 2)) := rfl

private lemma sqrt_two_pi_mul_gaussianPDFReal_mul_cond {ρ : ℝ} (hρ : |ρ| < 1) (x : ℝ) :
    Real.sqrt (2 * Real.pi) * gaussianPDFReal 0 1 x *
        gaussianPDFReal 0 1 (-ρ * x / Real.sqrt (1 - ρ ^ 2)) =
      gaussianPDFReal 0 1 (x / Real.sqrt (1 - ρ ^ 2)) := by
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ2 : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1.le
  have hs2pi : Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  change Real.sqrt (2 * Real.pi) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) *
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((-ρ * x / σ) ^ 2 / 2))) =
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x / σ) ^ 2 / 2))
  have hexp : -(x ^ 2 / 2) + -((-ρ * x / σ) ^ 2 / 2) = -((x / σ) ^ 2 / 2) := by
    rw [div_pow, div_pow, hσ2]
    field_simp [h1.ne']
    ring
  calc Real.sqrt (2 * Real.pi) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((-ρ * x / σ) ^ 2 / 2)))
      = (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) *
          (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-(x ^ 2 / 2)) * Real.exp (-((-ρ * x / σ) ^ 2 / 2))) := by ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x / σ) ^ 2 / 2)) := by
        rw [hs2pi, one_mul, ← Real.exp_add, hexp]

/-- **Derivative of the Rice–Cramér–Leadbetter peak-height tail function**: for `|ρ| < 1`,
`bivariatePeakTail ρ` has derivative
`-(√(1 - ρ²) φ(x / √(1 - ρ²)) - √(2π) ρ x φ(x) Φ(-ρ x / √(1 - ρ²)))` at `x`. -/
theorem hasDerivAt_bivariatePeakTail {ρ : ℝ} (hρ : |ρ| < 1) (x : ℝ) :
    HasDerivAt (bivariatePeakTail ρ)
      (-(Real.sqrt (1 - ρ ^ 2) * gaussianPDFReal 0 1 (x / Real.sqrt (1 - ρ ^ 2)) -
          Real.sqrt (2 * Real.pi) * ρ * x * gaussianPDFReal 0 1 x *
            cdf (gaussianReal 0 1) (-ρ * x / Real.sqrt (1 - ρ ^ 2)))) x := by
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h1
  have hσ2 : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1.le
  have hQ : HasDerivAt (fun u : ℝ ↦ gaussianQ (u / σ))
      (-gaussianPDFReal 0 1 (x / σ) * (1 / σ)) x :=
    (hasDerivAt_gaussianQ (x / σ)).comp x ((hasDerivAt_id' x).div_const σ)
  have hφ : HasDerivAt (fun u : ℝ ↦ Real.sqrt (2 * Real.pi) * ρ * gaussianPDFReal 0 1 u)
      (Real.sqrt (2 * Real.pi) * ρ * (-x * gaussianPDFReal 0 1 x)) x := by
    refine ((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).const_mul
      (Real.sqrt (2 * Real.pi) * ρ)).congr_deriv ?_
    simp
  have harg : HasDerivAt (fun u : ℝ ↦ -ρ * u / σ) (-ρ / σ) x := by
    simpa [mul_one] using ((hasDerivAt_id' x).const_mul (-ρ)).div_const σ
  have hΦ : HasDerivAt (fun u : ℝ ↦ cdf (gaussianReal 0 1) (-ρ * u / σ))
      (gaussianPDFReal 0 1 (-ρ * x / σ) * (-ρ / σ)) x :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-ρ * x / σ)).comp x harg
  rw [bivariatePeakTail_def]
  refine (hQ.sub (hφ.mul hΦ)).congr_deriv ?_
  have hprod := sqrt_two_pi_mul_gaussianPDFReal_mul_cond hρ x
  change -gaussianPDFReal 0 1 (x / σ) * (1 / σ) -
      (Real.sqrt (2 * Real.pi) * ρ * (-x * gaussianPDFReal 0 1 x) *
          cdf (gaussianReal 0 1) (-ρ * x / σ) +
        Real.sqrt (2 * Real.pi) * ρ * gaussianPDFReal 0 1 x *
          (gaussianPDFReal 0 1 (-ρ * x / σ) * (-ρ / σ))) =
    -(σ * gaussianPDFReal 0 1 (x / σ) -
        Real.sqrt (2 * Real.pi) * ρ * x * gaussianPDFReal 0 1 x *
          cdf (gaussianReal 0 1) (-ρ * x / σ))
  have hmid : Real.sqrt (2 * Real.pi) * ρ * gaussianPDFReal 0 1 x *
      (gaussianPDFReal 0 1 (-ρ * x / σ) * (-ρ / σ)) =
      -(ρ ^ 2 / σ) * gaussianPDFReal 0 1 (x / σ) := by
    calc Real.sqrt (2 * Real.pi) * ρ * gaussianPDFReal 0 1 x *
          (gaussianPDFReal 0 1 (-ρ * x / σ) * (-ρ / σ))
        = -(ρ ^ 2 / σ) * (Real.sqrt (2 * Real.pi) * gaussianPDFReal 0 1 x *
            gaussianPDFReal 0 1 (-ρ * x / σ)) := by ring
      _ = -(ρ ^ 2 / σ) * gaussianPDFReal 0 1 (x / σ) := by rw [hprod]
  rw [hmid]
  have hcoef : -1 / σ + ρ ^ 2 / σ = -σ := by
    field_simp [hσ_pos.ne']
    linarith [hσ2]
  linear_combination gaussianPDFReal 0 1 (x / σ) * hcoef

private lemma tendsto_bivariatePeakTail_corrTerm {l : Filter ℝ}
    (hl : Tendsto (gaussianPDFReal 0 1) l (𝓝 0)) (ρ : ℝ) :
    Tendsto (fun u : ℝ ↦ Real.sqrt (2 * Real.pi) * ρ * gaussianPDFReal 0 1 u *
      cdf (gaussianReal 0 1) (-ρ * u / Real.sqrt (1 - ρ ^ 2))) l (𝓝 0) := by
  have hmaj : Tendsto (fun u : ℝ ↦ |Real.sqrt (2 * Real.pi) * ρ| * gaussianPDFReal 0 1 u)
      l (𝓝 0) := by
    simpa using hl.const_mul |Real.sqrt (2 * Real.pi) * ρ|
  refine squeeze_zero_norm (fun u ↦ ?_) hmaj
  have hφ_nn : 0 ≤ gaussianPDFReal 0 1 u := gaussianPDFReal_nonneg 0 1 u
  have hΦ_nn : 0 ≤ cdf (gaussianReal 0 1) (-ρ * u / Real.sqrt (1 - ρ ^ 2)) :=
    cdf_nonneg (gaussianReal 0 1) _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hφ_nn, abs_of_nonneg hΦ_nn]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hφ_nn) (cdf_le_one (gaussianReal 0 1) _)

/-- For `|ρ| < 1`, `bivariatePeakTail ρ u → 0` as `u → +∞`. -/
theorem tendsto_bivariatePeakTail_atTop {ρ : ℝ} (hρ : |ρ| < 1) :
    Tendsto (bivariatePeakTail ρ) atTop (𝓝 0) := by
  have hσ_pos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one hρ)
  have hQ : Tendsto (fun u : ℝ ↦ gaussianQ (u / Real.sqrt (1 - ρ ^ 2))) atTop (𝓝 0) :=
    tendsto_gaussianQ_atTop.comp (tendsto_id.atTop_div_const hσ_pos)
  have hprod := tendsto_bivariatePeakTail_corrTerm
    (tendsto_gaussianPDFReal_zero_one_cocompact.mono_left atTop_le_cocompact) ρ
  simpa [bivariatePeakTail_def] using hQ.sub hprod

/-- For `|ρ| < 1`, `bivariatePeakTail ρ u → 1` as `u → -∞`. -/
theorem tendsto_bivariatePeakTail_atBot {ρ : ℝ} (hρ : |ρ| < 1) :
    Tendsto (bivariatePeakTail ρ) atBot (𝓝 1) := by
  have hσ_pos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one hρ)
  have hQ : Tendsto (fun u : ℝ ↦ gaussianQ (u / Real.sqrt (1 - ρ ^ 2))) atBot (𝓝 1) :=
    tendsto_gaussianQ_atBot.comp (tendsto_id.atBot_div_const hσ_pos)
  have hprod := tendsto_bivariatePeakTail_corrTerm
    (tendsto_gaussianPDFReal_zero_one_cocompact.mono_left atBot_le_cocompact) ρ
  simpa [bivariatePeakTail_def] using hQ.sub hprod

private lemma integrable_bivariatePeakTail_deriv {ρ : ℝ} (hρ : |ρ| < 1) :
    Integrable (fun x : ℝ ↦
      -(Real.sqrt (1 - ρ ^ 2) * gaussianPDFReal 0 1 (x / Real.sqrt (1 - ρ ^ 2)) -
          Real.sqrt (2 * Real.pi) * ρ * x * gaussianPDFReal 0 1 x *
            cdf (gaussianReal 0 1) (-ρ * x / Real.sqrt (1 - ρ ^ 2)))) volume := by
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one hρ)
  have h1 : Integrable (fun x : ℝ ↦ σ * gaussianPDFReal 0 1 (x / σ)) volume :=
    ((integrable_gaussianPDFReal 0 1).comp_div hσ_pos.ne').const_mul σ
  have h2_dom : Integrable (fun x : ℝ ↦
      |Real.sqrt (2 * Real.pi) * ρ| * ‖x * gaussianPDFReal 0 1 x‖) volume :=
    integrable_mul_gaussianPDFReal_zero_one.norm.const_mul |Real.sqrt (2 * Real.pi) * ρ|
  have h2 : Integrable (fun x : ℝ ↦ Real.sqrt (2 * Real.pi) * ρ * x * gaussianPDFReal 0 1 x *
      cdf (gaussianReal 0 1) (-ρ * x / σ)) volume := by
    refine h2_dom.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (((((measurable_const.mul measurable_id).mul
        (measurable_gaussianPDFReal 0 1)).mul
          ((monotone_cdf _).measurable.comp (by fun_prop))))).aestronglyMeasurable
    · have hΦ_nn : 0 ≤ cdf (gaussianReal 0 1) (-ρ * x / σ) := cdf_nonneg (gaussianReal 0 1) _
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show Real.sqrt (2 * Real.pi) * ρ * x * gaussianPDFReal 0 1 x *
            cdf (gaussianReal 0 1) (-ρ * x / σ) =
          (Real.sqrt (2 * Real.pi) * ρ) * (x * gaussianPDFReal 0 1 x) *
            cdf (gaussianReal 0 1) (-ρ * x / σ) by ring,
        abs_mul, abs_mul, abs_of_nonneg hΦ_nn]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (cdf_le_one (gaussianReal 0 1) _)
  exact (h1.sub h2).neg

/-- **Exact Bivariate Gaussian Orthant-Weighted First-Moment Identity**: for `|ρ| < 1` and `u : ℝ`,
`E_ρ[1_{(u, ∞)}(Z₁) 1_{(-∞, 0)}(Z₂) Z₂] =
  -(√(2π))⁻¹ * (Q(u / √(1 - ρ²)) - √(2π) ρ φ(u) Φ(-ρ u / √(1 - ρ²)))`. -/
theorem integral_indicator_Ioi_mul_indicator_Iio_bivariateStdGaussian
    {ρ : ℝ} (hρ : |ρ| < 1) (u : ℝ) :
    ∫ p : ℝ × ℝ,
        (Set.Ioi u).indicator (fun _ ↦ (1 : ℝ)) p.1 *
          (Set.Iio (0 : ℝ)).indicator id p.2 ∂(bivariateStdGaussian ρ) =
      -(Real.sqrt (2 * Real.pi))⁻¹ *
        (gaussianQ (u / Real.sqrt (1 - ρ ^ 2)) -
          Real.sqrt (2 * Real.pi) * ρ * gaussianPDFReal 0 1 u *
            cdf (gaussianReal 0 1) (-ρ * u / Real.sqrt (1 - ρ ^ 2))) := by
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one hρ)
  let γ : Measure ℝ := gaussianReal 0 1
  let H : ℝ × ℝ → ℝ := fun p ↦
    (Set.Ioi u).indicator (fun _ ↦ (1 : ℝ)) p.1 * (Set.Iio (0 : ℝ)).indicator id p.2
  let T : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, ρ * q.1 + σ * q.2)
  -- Step 1: verify integrability under `N(0,1) ⊗ N(0,1)` and apply Fubini along the Cholesky map
  have hH_meas : Measurable H :=
    (measurable_const.indicator measurableSet_Ioi |>.comp measurable_fst).mul
      (measurable_id.indicator measurableSet_Iio |>.comp measurable_snd)
  have hT_meas : Measurable T := by fun_prop
  have hnorm_γ : Integrable (fun x : ℝ ↦ |x|) γ := by
    simpa only [pow_one, Real.norm_eq_abs] using
      (TauCeti.integrable_pow_gaussianReal 0 1 1).norm
  have hHT_int : Integrable (H ∘ T) (γ.prod γ) := by
    have hdom1 : Integrable (fun q : ℝ × ℝ ↦ |ρ| * |q.1|) (γ.prod γ) :=
      (hnorm_γ.const_mul |ρ|).comp_fst γ
    have hdom2 : Integrable (fun q : ℝ × ℝ ↦ σ * |q.2|) (γ.prod γ) :=
      (hnorm_γ.const_mul σ).comp_snd γ
    refine (hdom1.add hdom2).mono' (hH_meas.comp hT_meas).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    dsimp only [Function.comp_def, H, T]
    have hi1 : |(Set.Ioi u).indicator (fun _ : ℝ ↦ (1 : ℝ)) q.1| ≤ 1 := by
      by_cases hq1 : q.1 ∈ Set.Ioi u <;> simp [hq1]
    have hi2 : |(Set.Iio (0 : ℝ)).indicator id (ρ * q.1 + σ * q.2)| ≤
        |ρ| * |q.1| + σ * |q.2| := by
      by_cases hq2 : ρ * q.1 + σ * q.2 ∈ Set.Iio (0 : ℝ)
      · rw [indicator_of_mem hq2, id_eq]
        calc |ρ * q.1 + σ * q.2|
            ≤ |ρ * q.1| + |σ * q.2| := abs_add_le _ _
          _ = |ρ| * |q.1| + σ * |q.2| := by rw [abs_mul, abs_mul, abs_of_pos hσ_pos]
      · rw [indicator_of_notMem hq2, abs_zero]
        positivity
    rw [Real.norm_eq_abs, abs_mul]
    calc |(Set.Ioi u).indicator (fun _ : ℝ ↦ (1 : ℝ)) q.1| *
          |(Set.Iio (0 : ℝ)).indicator id (ρ * q.1 + σ * q.2)|
        ≤ 1 * (|ρ| * |q.1| + σ * |q.2|) :=
          mul_le_mul hi1 hi2 (abs_nonneg _) zero_le_one
      _ = |ρ| * |q.1| + σ * |q.2| := one_mul _
  change ∫ p, H p ∂(bivariateStdGaussian ρ) = _
  rw [bivariateStdGaussian_def, integral_map hT_meas.aemeasurable hH_meas.aestronglyMeasurable]
  change ∫ p, (H ∘ T) p ∂(γ.prod γ) = _
  rw [integral_prod (H ∘ T) hHT_int]
  -- Step 2: evaluate the inner Gaussian integral in `v` on `{v : ρ x + σ v < 0}`
  have hinner : ∀ x : ℝ,
      (∫ v, (H ∘ T) (x, v) ∂γ) =
        (Set.Ioi u).indicator (fun x ↦
          ρ * x * cdf (gaussianReal 0 1) (-ρ * x / σ) -
            σ * gaussianPDFReal 0 1 (-ρ * x / σ)) x := fun x ↦ by
    dsimp only [Function.comp_def, H, T]
    by_cases hx : x ∈ Set.Ioi u
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      simp only [one_mul]
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
      set c : ℝ := -ρ * x / σ
      have hcond : ∀ v : ℝ,
          gaussianPDFReal 0 1 v • (Set.Iio (0 : ℝ)).indicator id (ρ * x + σ * v) =
            (Set.Iio c).indicator (fun v ↦
              ρ * x * gaussianPDFReal 0 1 v + σ * (v * gaussianPDFReal 0 1 v)) v := fun v ↦ by
        have hiff : ρ * x + σ * v < 0 ↔ v < c := by
          dsimp only [c]
          rw [lt_div_iff₀ hσ_pos, mul_comm v σ]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        by_cases hv : v < c
        · have hv' : ρ * x + σ * v ∈ Set.Iio (0 : ℝ) := hiff.mpr hv
          rw [indicator_of_mem hv', indicator_of_mem hv, id_eq, smul_eq_mul]
          ring
        · have hv' : ρ * x + σ * v ∉ Set.Iio (0 : ℝ) := fun h ↦ hv (hiff.mp h)
          rw [indicator_of_notMem hv', indicator_of_notMem hv, smul_zero]
      simp_rw [hcond]
      rw [integral_indicator measurableSet_Iio,
        integral_add ((integrable_gaussianPDFReal 0 1).const_mul (ρ * x)).integrableOn
          (integrable_mul_gaussianPDFReal_zero_one.const_mul σ).integrableOn,
        integral_const_mul, integral_const_mul, ← integral_Iic_eq_integral_Iio,
        TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero c,
        ← TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero c,
        integral_Iio_mul_gaussianPDFReal c]
      ring
    · simp [hx]
  -- Step 3: recognize the outer integrand over `(u, ∞)` as `(√(2π))⁻¹ * (bivariatePeakTail ρ)'`
  simp_rw [hinner]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have houter_ind : (fun x : ℝ ↦ gaussianPDFReal 0 1 x •
      (Set.Ioi u).indicator (fun x ↦
        ρ * x * cdf (gaussianReal 0 1) (-ρ * x / σ) -
          σ * gaussianPDFReal 0 1 (-ρ * x / σ)) x) =
      (Set.Ioi u).indicator (fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (-(σ * gaussianPDFReal 0 1 (x / σ) -
            Real.sqrt (2 * Real.pi) * ρ * x * gaussianPDFReal 0 1 x *
              cdf (gaussianReal 0 1) (-ρ * x / σ)))) := by
    ext x
    by_cases hx : x ∈ Set.Ioi u
    · rw [indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul]
      have hprod := sqrt_two_pi_mul_gaussianPDFReal_mul_cond hρ x
      have hs2pi : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi) = 1 :=
        inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
      calc gaussianPDFReal 0 1 x *
            (ρ * x * cdf (gaussianReal 0 1) (-ρ * x / σ) -
              σ * gaussianPDFReal 0 1 (-ρ * x / σ))
          = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi)) *
              (gaussianPDFReal 0 1 x *
                (ρ * x * cdf (gaussianReal 0 1) (-ρ * x / σ) -
                  σ * gaussianPDFReal 0 1 (-ρ * x / σ))) := by rw [hs2pi, one_mul]
        _ = (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.sqrt (2 * Real.pi) * ρ * x * gaussianPDFReal 0 1 x *
                  cdf (gaussianReal 0 1) (-ρ * x / σ) -
                σ * (Real.sqrt (2 * Real.pi) * gaussianPDFReal 0 1 x *
                  gaussianPDFReal 0 1 (-ρ * x / σ))) := by ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ *
              (-(σ * gaussianPDFReal 0 1 (x / σ) -
                  Real.sqrt (2 * Real.pi) * ρ * x * gaussianPDFReal 0 1 x *
                    cdf (gaussianReal 0 1) (-ρ * x / σ))) := by
            rw [hprod]
            ring
    · simp [hx]
  -- Step 4: apply the fundamental theorem of calculus on `(u, ∞)`
  rw [houter_ind, integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x _ ↦ hasDerivAt_bivariatePeakTail hρ x)
      (integrable_bivariatePeakTail_deriv hρ).integrableOn
      (tendsto_bivariatePeakTail_atTop hρ),
    zero_sub, bivariatePeakTail_apply]
  ring

end PaperLib.ProbabilityTheory
