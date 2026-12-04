module

public import PaperLib.InformationTheory.Entropy.WeightedInfoGain.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic

import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.TruncatedNormal.Moments

/-!
# Piecewise-Asymmetric Gaussian Kernel Weighted Information Gain

Piecewise-asymmetric Gaussian similarity kernels, normalized asymmetric weights, exact truncated
normal mixture decompositions, moment bridges, closed-form asymmetric weighted information gain,
reduction to the symmetric quadratic case, and dimensionless location-scale invariance.

## Main definitions

- Asymmetric kernel and weight: `PaperLib.InformationTheory.asymmGaussianKernel`,
  `PaperLib.InformationTheory.asymmGaussianWeight`.
- Conjugate parameters and truncated moments: `PaperLib.InformationTheory.mTilde`,
  `PaperLib.InformationTheory.vTilde`, `PaperLib.InformationTheory.zScore`,
  `PaperLib.InformationTheory.leftMassCoeff`, `PaperLib.InformationTheory.rightMassCoeff`,
  `PaperLib.InformationTheory.leftTruncMean`, `PaperLib.InformationTheory.leftTruncVar`,
  `PaperLib.InformationTheory.rightTruncMean`, `PaperLib.InformationTheory.rightTruncVar`.
- Parameterized and standardized information gain:
  `PaperLib.InformationTheory.asymmGaussianInfoGain`,
  `PaperLib.InformationTheory.standardizedAsymmInfoGain`.

## Main results

- Kernel and weight properties: `PaperLib.InformationTheory.asymmGaussianKernel_def`,
  `PaperLib.InformationTheory.asymmGaussianKernel_apply`,
  `PaperLib.InformationTheory.asymmGaussianKernel_pos`,
  `PaperLib.InformationTheory.asymmGaussianKernel_nonneg`,
  `PaperLib.InformationTheory.measurable_asymmGaussianKernel`,
  `PaperLib.InformationTheory.asymmGaussianKernel_self`,
  `PaperLib.InformationTheory.asymmGaussianWeight_def`,
  `PaperLib.InformationTheory.asymmGaussianWeight_apply`,
  `PaperLib.InformationTheory.asymmGaussianWeight_nonneg`,
  `PaperLib.InformationTheory.measurable_asymmGaussianWeight`,
  `PaperLib.InformationTheory.asymmGaussianWeight_self`.
- Conjugate parameter and mixture decomposition identities:
  `PaperLib.InformationTheory.mTilde_def`, `PaperLib.InformationTheory.vTilde_def`,
  `PaperLib.InformationTheory.coe_vTilde`, `PaperLib.InformationTheory.vTilde_ne_zero`,
  `PaperLib.InformationTheory.zScore_def`, `PaperLib.InformationTheory.leftMassCoeff_def`,
  `PaperLib.InformationTheory.leftMassCoeff_pos`,
  `PaperLib.InformationTheory.rightMassCoeff_def`,
  `PaperLib.InformationTheory.rightMassCoeff_pos`,
  `PaperLib.InformationTheory.leftTruncMean_def`,
  `PaperLib.InformationTheory.leftTruncVar_def`,
  `PaperLib.InformationTheory.rightTruncMean_def`,
  `PaperLib.InformationTheory.rightTruncVar_def`,
  `PaperLib.InformationTheory.integral_asymmGaussianKernel_mul_gaussianPDFReal`,
  `PaperLib.InformationTheory.integral_asymmGaussianWeight_mul`,
  `PaperLib.InformationTheory.asymmGaussianWeight_mul_gaussianPDFReal`,
  `PaperLib.InformationTheory.integral_id_truncatedNormalMeasure_Iic`,
  `PaperLib.InformationTheory.variance_id_truncatedNormalMeasure_Iic`,
  `PaperLib.InformationTheory.integral_sub_sq_truncatedNormalMeasure_Iic`,
  `PaperLib.InformationTheory.integral_id_truncatedNormalMeasure_Ioi`,
  `PaperLib.InformationTheory.variance_id_truncatedNormalMeasure_Ioi`,
  `PaperLib.InformationTheory.integral_sub_sq_truncatedNormalMeasure_Ioi`.
- Closed-form asymmetric information gain and dimensionless invariance:
  `PaperLib.InformationTheory.weightedInfoGain_asymmGaussian_eq`,
  `PaperLib.InformationTheory.weightedInfoGain_asymmGaussian_at_target`,
  `PaperLib.InformationTheory.asymmGaussianInfoGain_def`,
  `PaperLib.InformationTheory.asymmGaussianInfoGain_eq`,
  `PaperLib.InformationTheory.asymmGaussianInfoGain_one_one_eq`,
  `PaperLib.InformationTheory.standardizedAsymmInfoGain_def`,
  `PaperLib.InformationTheory.standardizedAsymmInfoGain_eq`,
  `PaperLib.InformationTheory.asymmGaussianInfoGain_eq_standardized`,
  `PaperLib.InformationTheory.asymmGaussianInfoGain_le_target_iff_standardized`,
  `PaperLib.InformationTheory.weightedInfoGain_asymmGaussian_eq_unit`,
  `PaperLib.InformationTheory.weightedInfoGain_asymmGaussian_eq_unit_shift`,
  `PaperLib.InformationTheory.weightedInfoGain_asymmGaussian_affine_invariant`.

## References

- S. Guiașu, *Weighted entropy*, Reports on Mathematical Physics 2 (1971), 165–179.
  `doi:10.1016/0034-4877(71)90002-4`
- Y. Suhov, I. Stuhl, S. Yasaei Sekeh, and M. Kelbert, *Basic inequalities for weighted entropies*,
  Aequationes Mathematicae 90 (2016), 817–848. `doi:10.1007/s00010-015-0396-5`
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience, 2006.
  `doi:10.1002/047174882x`
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021.
  `doi:10.1007/978-3-030-61871-1`
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal

namespace PaperLib.InformationTheory

/-! ### 1. Piecewise-asymmetric Gaussian kernel and normalized weight -/

section KernelAndWeight

/-- Piecewise-asymmetric Gaussian similarity kernel centered at `γ` with left bandwidth
variance `va` (on `μ ≤ γ`) and right bandwidth variance `vb` (on `γ < μ`). -/
noncomputable def asymmGaussianKernel (γ : ℝ) (va vb : ℝ≥0) (μ : ℝ) : ℝ :=
  if μ ≤ γ then Real.exp (-(μ - γ) ^ 2 / (2 * (va : ℝ)))
  else Real.exp (-(μ - γ) ^ 2 / (2 * (vb : ℝ)))

/-- Definitional unfolding of `asymmGaussianKernel`. -/
theorem asymmGaussianKernel_def (γ : ℝ) (va vb : ℝ≥0) :
    asymmGaussianKernel γ va vb = fun μ ↦
      if μ ≤ γ then Real.exp (-(μ - γ) ^ 2 / (2 * (va : ℝ)))
      else Real.exp (-(μ - γ) ^ 2 / (2 * (vb : ℝ))) := by rfl

/-- Pointwise evaluation of `asymmGaussianKernel`. -/
@[grind =] theorem asymmGaussianKernel_apply (γ : ℝ) (va vb : ℝ≥0) (μ : ℝ) :
    asymmGaussianKernel γ va vb μ =
      if μ ≤ γ then Real.exp (-(μ - γ) ^ 2 / (2 * (va : ℝ)))
      else Real.exp (-(μ - γ) ^ 2 / (2 * (vb : ℝ))) := by rfl

/-- `asymmGaussianKernel` is strictly positive everywhere. -/
theorem asymmGaussianKernel_pos (γ : ℝ) (va vb : ℝ≥0) (μ : ℝ) :
    0 < asymmGaussianKernel γ va vb μ := by
  rw [asymmGaussianKernel_apply]
  split_ifs <;> exact Real.exp_pos _

/-- `asymmGaussianKernel` is nonnegative everywhere. -/
theorem asymmGaussianKernel_nonneg (γ : ℝ) (va vb : ℝ≥0) (μ : ℝ) :
    0 ≤ asymmGaussianKernel γ va vb μ :=
  (asymmGaussianKernel_pos γ va vb μ).le

private lemma asymmGaussianKernel_le_one (γ : ℝ) (va vb : ℝ≥0) (μ : ℝ) :
    asymmGaussianKernel γ va vb μ ≤ 1 := by
  rw [asymmGaussianKernel_apply]
  split_ifs <;>
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

/-- `asymmGaussianKernel γ va vb` is measurable. -/
@[fun_prop] theorem measurable_asymmGaussianKernel (γ : ℝ) (va vb : ℝ≥0) :
    Measurable (asymmGaussianKernel γ va vb) := by
  rw [asymmGaussianKernel_def]
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

/-- When left and right bandwidth variances coincide, `asymmGaussianKernel` reduces to
`gaussianKernel`. -/
theorem asymmGaussianKernel_self (γ : ℝ) (vφ : ℝ≥0) :
    asymmGaussianKernel γ vφ vφ = gaussianKernel γ vφ := by
  ext μ
  rw [asymmGaussianKernel_apply, gaussianKernel_apply, ite_self]

/-- Normalized piecewise-asymmetric Gaussian kernel weight relative to prior Gaussian density
`gaussianPDFReal m v`. -/
noncomputable def asymmGaussianWeight (m : ℝ) (v : ℝ≥0) (γ : ℝ) (va vb : ℝ≥0) : ℝ → ℝ :=
  normalizedWeight volume (asymmGaussianKernel γ va vb) (gaussianPDFReal m v)

/-- Definitional unfolding of `asymmGaussianWeight`. -/
theorem asymmGaussianWeight_def (m : ℝ) (v : ℝ≥0) (γ : ℝ) (va vb : ℝ≥0) :
    asymmGaussianWeight m v γ va vb =
      normalizedWeight volume (asymmGaussianKernel γ va vb) (gaussianPDFReal m v) := by rfl

/-- Pointwise evaluation of `asymmGaussianWeight`. -/
@[grind =] theorem asymmGaussianWeight_apply
    (m : ℝ) (v : ℝ≥0) (γ : ℝ) (va vb : ℝ≥0) (μ : ℝ) :
    asymmGaussianWeight m v γ va vb μ =
      (∫ y, asymmGaussianKernel γ va vb y * gaussianPDFReal m v y)⁻¹ *
        asymmGaussianKernel γ va vb μ := by
  rw [asymmGaussianWeight_def, normalizedWeight_apply]

/-- `asymmGaussianWeight` is nonnegative everywhere. -/
theorem asymmGaussianWeight_nonneg (m : ℝ) (v : ℝ≥0) (γ : ℝ) (va vb : ℝ≥0) (μ : ℝ) :
    0 ≤ asymmGaussianWeight m v γ va vb μ := by
  rw [asymmGaussianWeight_def]
  exact normalizedWeight_nonneg (asymmGaussianKernel_nonneg γ va vb)
    (ae_of_all _ (gaussianPDFReal_nonneg m v)) μ

/-- `asymmGaussianWeight m v γ va vb` is measurable. -/
@[fun_prop] theorem measurable_asymmGaussianWeight (m : ℝ) (v : ℝ≥0) (γ : ℝ) (va vb : ℝ≥0) :
    Measurable (asymmGaussianWeight m v γ va vb) := by
  simp_rw [asymmGaussianWeight_def, normalizedWeight_def]
  fun_prop

/-- When left and right bandwidth variances coincide, `asymmGaussianWeight` reduces to
`gaussianWeight`. -/
theorem asymmGaussianWeight_self (m : ℝ) (v : ℝ≥0) (γ : ℝ) (vφ : ℝ≥0) :
    asymmGaussianWeight m v γ vφ vφ = gaussianWeight m v γ vφ := by
  rw [asymmGaussianWeight_def, gaussianWeight_def, asymmGaussianKernel_self]

end KernelAndWeight

/-! ### 2. Conjugate parameters, mixture decomposition, and truncated moments -/

section TruncatedMixture

/-- Precision-weighted conjugate Gaussian mean `(m * vi + γ * v) / (vi + v)` for branch
variance `vi`. -/
noncomputable def mTilde (m : ℝ) (v : ℝ≥0) (γ : ℝ) (vi : ℝ≥0) : ℝ :=
  (m * vi + γ * v) / (vi + v)

/-- Definitional unfolding of `mTilde`. -/
theorem mTilde_def (m : ℝ) (v : ℝ≥0) (γ : ℝ) (vi : ℝ≥0) :
    mTilde m v γ vi = (m * vi + γ * v) / (vi + v) := by rfl

/-- Harmonic-sum conjugate Gaussian variance `(v * vi) / (v + vi)` for branch variance `vi`. -/
noncomputable def vTilde (v vi : ℝ≥0) : ℝ≥0 :=
  ⟨((v : ℝ) * vi) / (v + vi), by positivity⟩

/-- Definitional unfolding of `vTilde`. -/
theorem vTilde_def (v vi : ℝ≥0) :
    vTilde v vi = ⟨((v : ℝ) * vi) / (v + vi), by positivity⟩ := by rfl

/-- Real coercion of `vTilde v vi`. -/
theorem coe_vTilde (v vi : ℝ≥0) :
    (vTilde v vi : ℝ) = ((v : ℝ) * vi) / (v + vi) := by rfl

/-- `vTilde v vi` is nonzero whenever both `v` and `vi` are nonzero. -/
theorem vTilde_ne_zero {v vi : ℝ≥0} (hv : v ≠ 0) (hvi : vi ≠ 0) :
    vTilde v vi ≠ 0 := by
  have _hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have _hvi' : (0 : ℝ) < vi := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvi)
  exact NNReal.coe_ne_zero.mp (by rw [coe_vTilde]; positivity)

/-- Standardized truncation threshold `(γ - mTilde m v γ vi) / Real.sqrt (vTilde v vi)`. -/
noncomputable def zScore (m : ℝ) (v : ℝ≥0) (γ : ℝ) (vi : ℝ≥0) : ℝ :=
  (γ - mTilde m v γ vi) / Real.sqrt (vTilde v vi)

/-- Definitional unfolding of `zScore`. -/
theorem zScore_def (m : ℝ) (v : ℝ≥0) (γ : ℝ) (vi : ℝ≥0) :
    zScore m v γ vi = (γ - mTilde m v γ vi) / Real.sqrt (vTilde v vi) := by rfl

/-- Unnormalized left mixture mass coefficient on `(-∞, γ]`. -/
noncomputable def leftMassCoeff (m : ℝ) (v : ℝ≥0) (γ : ℝ) (va : ℝ≥0) : ℝ :=
  Real.sqrt (vTilde v va) *
    Real.exp
      (-2⁻¹ * (γ / Real.sqrt va) ^ 2 + 2⁻¹ * (mTilde m v γ va / Real.sqrt (vTilde v va)) ^ 2) *
    cdf (gaussianReal 0 1) (zScore m v γ va)

/-- Definitional unfolding of `leftMassCoeff`. -/
theorem leftMassCoeff_def (m : ℝ) (v : ℝ≥0) (γ : ℝ) (va : ℝ≥0) :
    leftMassCoeff m v γ va = Real.sqrt (vTilde v va) *
      Real.exp
        (-2⁻¹ * (γ / Real.sqrt va) ^ 2 + 2⁻¹ * (mTilde m v γ va / Real.sqrt (vTilde v va)) ^ 2) *
      cdf (gaussianReal 0 1) (zScore m v γ va) := by rfl

/-- `leftMassCoeff` is strictly positive whenever `v ≠ 0` and `va ≠ 0`. -/
theorem leftMassCoeff_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) {va : ℝ≥0} (hva : va ≠ 0) :
    0 < leftMassCoeff m v γ va := by
  have hvt : (0 : ℝ) < vTilde v va :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (vTilde_ne_zero hv hva))
  have hcdf : 0 < cdf (gaussianReal 0 1) (zScore m v γ va) :=
    cdf_gaussianReal_pos 0 one_ne_zero _
  rw [leftMassCoeff_def]
  positivity

/-- Unnormalized right mixture mass coefficient on `(γ, ∞)`. -/
noncomputable def rightMassCoeff (m : ℝ) (v : ℝ≥0) (γ : ℝ) (vb : ℝ≥0) : ℝ :=
  Real.sqrt (vTilde v vb) *
    Real.exp
      (-2⁻¹ * (γ / Real.sqrt vb) ^ 2 + 2⁻¹ * (mTilde m v γ vb / Real.sqrt (vTilde v vb)) ^ 2) *
    (1 - cdf (gaussianReal 0 1) (zScore m v γ vb))

/-- Definitional unfolding of `rightMassCoeff`. -/
theorem rightMassCoeff_def (m : ℝ) (v : ℝ≥0) (γ : ℝ) (vb : ℝ≥0) :
    rightMassCoeff m v γ vb = Real.sqrt (vTilde v vb) *
      Real.exp
        (-2⁻¹ * (γ / Real.sqrt vb) ^ 2 + 2⁻¹ * (mTilde m v γ vb / Real.sqrt (vTilde v vb)) ^ 2) *
      (1 - cdf (gaussianReal 0 1) (zScore m v γ vb)) := by rfl

/-- `rightMassCoeff` is strictly positive whenever `v ≠ 0` and `vb ≠ 0`. -/
theorem rightMassCoeff_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) {vb : ℝ≥0} (hvb : vb ≠ 0) :
    0 < rightMassCoeff m v γ vb := by
  have hvt : (0 : ℝ) < vTilde v vb :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (vTilde_ne_zero hv hvb))
  have hcdf : cdf (gaussianReal 0 1) (zScore m v γ vb) < 1 :=
    cdf_gaussianReal_lt_one 0 one_ne_zero _
  rw [rightMassCoeff_def]
  have _h1 : 0 < 1 - cdf (gaussianReal 0 1) (zScore m v γ vb) := sub_pos.mpr hcdf
  positivity

/-- Closed-form mean of the left-truncated conjugate Gaussian distribution on `(-∞, γ]`. -/
noncomputable def leftTruncMean (m : ℝ) (v : ℝ≥0) (γ : ℝ) (va : ℝ≥0) : ℝ :=
  mTilde m v γ va - Real.sqrt (vTilde v va) *
    (gaussianPDFReal 0 1 (zScore m v γ va) / cdf (gaussianReal 0 1) (zScore m v γ va))

/-- Definitional unfolding of `leftTruncMean`. -/
theorem leftTruncMean_def (m : ℝ) (v : ℝ≥0) (γ : ℝ) (va : ℝ≥0) :
    leftTruncMean m v γ va = mTilde m v γ va - Real.sqrt (vTilde v va) *
      (gaussianPDFReal 0 1 (zScore m v γ va) / cdf (gaussianReal 0 1) (zScore m v γ va)) := by rfl

/-- Closed-form variance of the left-truncated conjugate Gaussian distribution on `(-∞, γ]`. -/
noncomputable def leftTruncVar (m : ℝ) (v : ℝ≥0) (γ : ℝ) (va : ℝ≥0) : ℝ :=
  (vTilde v va : ℝ) *
    (1 - zScore m v γ va *
        (gaussianPDFReal 0 1 (zScore m v γ va) / cdf (gaussianReal 0 1) (zScore m v γ va)) -
      (gaussianPDFReal 0 1 (zScore m v γ va) / cdf (gaussianReal 0 1) (zScore m v γ va)) ^ 2)

/-- Definitional unfolding of `leftTruncVar`. -/
theorem leftTruncVar_def (m : ℝ) (v : ℝ≥0) (γ : ℝ) (va : ℝ≥0) :
    leftTruncVar m v γ va = (vTilde v va : ℝ) *
      (1 - zScore m v γ va *
          (gaussianPDFReal 0 1 (zScore m v γ va) / cdf (gaussianReal 0 1) (zScore m v γ va)) -
        (gaussianPDFReal 0 1 (zScore m v γ va) /
          cdf (gaussianReal 0 1) (zScore m v γ va)) ^ 2) := by
  rfl

/-- Closed-form mean of the right-truncated conjugate Gaussian distribution on `(γ, ∞)`. -/
noncomputable def rightTruncMean (m : ℝ) (v : ℝ≥0) (γ : ℝ) (vb : ℝ≥0) : ℝ :=
  mTilde m v γ vb + Real.sqrt (vTilde v vb) *
    (gaussianPDFReal 0 1 (zScore m v γ vb) / (1 - cdf (gaussianReal 0 1) (zScore m v γ vb)))

/-- Definitional unfolding of `rightTruncMean`. -/
theorem rightTruncMean_def (m : ℝ) (v : ℝ≥0) (γ : ℝ) (vb : ℝ≥0) :
    rightTruncMean m v γ vb = mTilde m v γ vb + Real.sqrt (vTilde v vb) *
      (gaussianPDFReal 0 1 (zScore m v γ vb) /
        (1 - cdf (gaussianReal 0 1) (zScore m v γ vb))) := by rfl

/-- Closed-form variance of the right-truncated conjugate Gaussian distribution on `(γ, ∞)`. -/
noncomputable def rightTruncVar (m : ℝ) (v : ℝ≥0) (γ : ℝ) (vb : ℝ≥0) : ℝ :=
  (vTilde v vb : ℝ) *
    (1 + zScore m v γ vb *
        (gaussianPDFReal 0 1 (zScore m v γ vb) /
          (1 - cdf (gaussianReal 0 1) (zScore m v γ vb))) -
      (gaussianPDFReal 0 1 (zScore m v γ vb) /
        (1 - cdf (gaussianReal 0 1) (zScore m v γ vb))) ^ 2)

/-- Definitional unfolding of `rightTruncVar`. -/
theorem rightTruncVar_def (m : ℝ) (v : ℝ≥0) (γ : ℝ) (vb : ℝ≥0) :
    rightTruncVar m v γ vb = (vTilde v vb : ℝ) *
      (1 + zScore m v γ vb *
          (gaussianPDFReal 0 1 (zScore m v γ vb) /
            (1 - cdf (gaussianReal 0 1) (zScore m v γ vb))) -
        (gaussianPDFReal 0 1 (zScore m v γ vb) /
          (1 - cdf (gaussianReal 0 1) (zScore m v γ vb))) ^ 2) := by rfl

private lemma gaussianKernel_mul_gaussianPDFReal_eq_common
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) {vi : ℝ≥0} (hvi : vi ≠ 0) (μ : ℝ) :
    gaussianKernel γ vi μ * gaussianPDFReal m v μ =
      ((Real.sqrt (v : ℝ))⁻¹ * Real.exp (-2⁻¹ * (m / Real.sqrt (v : ℝ)) ^ 2)) *
        (Real.sqrt (vTilde v vi) *
          Real.exp (-2⁻¹ * (γ / Real.sqrt vi) ^ 2 +
            2⁻¹ * (mTilde m v γ vi / Real.sqrt (vTilde v vi)) ^ 2)) *
        gaussianPDFReal (mTilde m v γ vi) (vTilde v vi) μ := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hvi' : (0 : ℝ) < vi := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvi)
  have hvt' : (0 : ℝ) < vTilde v vi :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (vTilde_ne_zero hv hvi))
  rw [gaussianKernel_apply, gaussianPDFReal, gaussianPDFReal]
  have hpref : (Real.sqrt (2 * π * (v : ℝ)))⁻¹ =
      (Real.sqrt (v : ℝ))⁻¹ * Real.sqrt (vTilde v vi) *
        (Real.sqrt (2 * π * (vTilde v vi : ℝ)))⁻¹ := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    simp only [mul_pow, inv_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), coe_vTilde]
    field_simp
  have hexp : Real.exp (-(μ - γ) ^ 2 / (2 * (vi : ℝ))) *
      Real.exp (-(μ - m) ^ 2 / (2 * (v : ℝ))) =
      Real.exp (-2⁻¹ * (m / Real.sqrt (v : ℝ)) ^ 2) *
        Real.exp (-2⁻¹ * (γ / Real.sqrt vi) ^ 2 +
          2⁻¹ * (mTilde m v γ vi / Real.sqrt (vTilde v vi)) ^ 2) *
        Real.exp (-(μ - mTilde m v γ vi) ^ 2 / (2 * (vTilde v vi : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [div_pow, div_pow, div_pow, Real.sq_sqrt hv'.le, Real.sq_sqrt hvi'.le,
      Real.sq_sqrt hvt'.le, mTilde_def, coe_vTilde]
    field_simp
    ring
  calc Real.exp (-(μ - γ) ^ 2 / (2 * (vi : ℝ))) *
        ((Real.sqrt (2 * π * (v : ℝ)))⁻¹ * Real.exp (-(μ - m) ^ 2 / (2 * (v : ℝ))))
      = (Real.sqrt (2 * π * (v : ℝ)))⁻¹ *
          (Real.exp (-(μ - γ) ^ 2 / (2 * (vi : ℝ))) *
            Real.exp (-(μ - m) ^ 2 / (2 * (v : ℝ)))) := by ring
    _ = ((Real.sqrt (v : ℝ))⁻¹ * Real.sqrt (vTilde v vi) *
          (Real.sqrt (2 * π * (vTilde v vi : ℝ)))⁻¹) *
          (Real.exp (-2⁻¹ * (m / Real.sqrt (v : ℝ)) ^ 2) *
            Real.exp (-2⁻¹ * (γ / Real.sqrt vi) ^ 2 +
              2⁻¹ * (mTilde m v γ vi / Real.sqrt (vTilde v vi)) ^ 2) *
            Real.exp (-(μ - mTilde m v γ vi) ^ 2 / (2 * (vTilde v vi : ℝ)))) := by
          rw [hpref, hexp]
    _ = _ := by ring

private lemma measureReal_gaussianReal_Iic_eq_cdf (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) :
    (gaussianReal m v).real (Set.Iic γ) =
      cdf (gaussianReal 0 1) ((γ - m) / Real.sqrt (v : ℝ)) := by
  rw [← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one m hv]

private lemma measureReal_gaussianReal_Ioi_eq_one_sub_cdf
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) :
    (gaussianReal m v).real (Set.Ioi γ) =
      1 - cdf (gaussianReal 0 1) ((γ - m) / Real.sqrt (v : ℝ)) := by
  rw [measureReal_Ioi_gaussianReal_eq_cdf m hv,
    show (m - γ) / Real.sqrt (v : ℝ) = -((γ - m) / Real.sqrt (v : ℝ)) by ring,
    cdf_gaussianReal_zero_one_neg]

private lemma integral_Iic_asymmGaussianKernel_mul_gaussianPDFReal
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) {va vb : ℝ≥0} (hva : va ≠ 0) :
    ∫ y in Set.Iic γ, asymmGaussianKernel γ va vb y * gaussianPDFReal m v y =
      ((Real.sqrt (v : ℝ))⁻¹ * Real.exp (-2⁻¹ * (m / Real.sqrt (v : ℝ)) ^ 2)) *
        leftMassCoeff m v γ va := by
  have hvaTilde : vTilde v va ≠ 0 := vTilde_ne_zero hv hva
  have hcongr : ∫ y in Set.Iic γ, asymmGaussianKernel γ va vb y * gaussianPDFReal m v y =
      ∫ y in Set.Iic γ, gaussianKernel γ va y * gaussianPDFReal m v y := by
    refine setIntegral_congr_fun measurableSet_Iic fun y hy ↦ ?_
    rw [asymmGaussianKernel_apply, gaussianKernel_apply]
    split_ifs with h
    · rfl
    · exact absurd hy h
  rw [hcongr]
  simp_rw [gaussianKernel_mul_gaussianPDFReal_eq_common m hv γ hva]
  rw [integral_const_mul, integral_Iic_gaussianPDFReal (mTilde m v γ va) hvaTilde γ,
    ← cdf_gaussianReal_eq (mTilde m v γ va) hvaTilde γ,
    cdf_gaussianReal_eq_cdf_zero_one (mTilde m v γ va) hvaTilde γ, ← zScore_def,
    leftMassCoeff_def]
  ring

private lemma integral_Ioi_asymmGaussianKernel_mul_gaussianPDFReal
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) {va vb : ℝ≥0} (hvb : vb ≠ 0) :
    ∫ y in Set.Ioi γ, asymmGaussianKernel γ va vb y * gaussianPDFReal m v y =
      ((Real.sqrt (v : ℝ))⁻¹ * Real.exp (-2⁻¹ * (m / Real.sqrt (v : ℝ)) ^ 2)) *
        rightMassCoeff m v γ vb := by
  have hvbTilde : vTilde v vb ≠ 0 := vTilde_ne_zero hv hvb
  have hcongr : ∫ y in Set.Ioi γ, asymmGaussianKernel γ va vb y * gaussianPDFReal m v y =
      ∫ y in Set.Ioi γ, gaussianKernel γ vb y * gaussianPDFReal m v y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [asymmGaussianKernel_apply, gaussianKernel_apply]
    split_ifs with h
    · exact absurd h (not_le.mpr hy)
    · rfl
  rw [hcongr]
  simp_rw [gaussianKernel_mul_gaussianPDFReal_eq_common m hv γ hvb]
  rw [integral_const_mul, integral_Ioi_gaussianPDFReal_eq_cdf (mTilde m v γ vb) hvbTilde γ,
    show (mTilde m v γ vb - γ) / Real.sqrt (vTilde v vb) = -zScore m v γ vb by
      rw [zScore_def]; ring,
    cdf_gaussianReal_zero_one_neg, rightMassCoeff_def]
  ring

private lemma integrable_asymmGaussianKernel_mul_gaussianPDFReal
    (m : ℝ) (v : ℝ≥0) (γ : ℝ) (va vb : ℝ≥0) :
    Integrable (fun y ↦ asymmGaussianKernel γ va vb y * gaussianPDFReal m v y) volume := by
  have hmeas : Measurable (fun y ↦ asymmGaussianKernel γ va vb y * gaussianPDFReal m v y) :=
    (measurable_asymmGaussianKernel γ va vb).mul (measurable_gaussianPDFReal m v)
  refine (integrable_gaussianPDFReal m v).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (asymmGaussianKernel_nonneg γ va vb y)
    (gaussianPDFReal_nonneg m v y))]
  exact mul_le_of_le_one_left (gaussianPDFReal_nonneg m v y) (asymmGaussianKernel_le_one γ va vb y)

/-- Exact normalizing integral of the piecewise-asymmetric Gaussian kernel against
`gaussianPDFReal m v`. -/
theorem integral_asymmGaussianKernel_mul_gaussianPDFReal
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) {va vb : ℝ≥0} (hva : va ≠ 0) (hvb : vb ≠ 0) :
    ∫ y, asymmGaussianKernel γ va vb y * gaussianPDFReal m v y =
      ((Real.sqrt (v : ℝ))⁻¹ * Real.exp (-2⁻¹ * (m / Real.sqrt (v : ℝ)) ^ 2)) *
        (leftMassCoeff m v γ va + rightMassCoeff m v γ vb) := by
  have hint := integrable_asymmGaussianKernel_mul_gaussianPDFReal m v γ va vb
  have hsplit := integral_add_compl (measurableSet_Iic (a := γ)) hint
  rw [Set.compl_Iic] at hsplit
  rw [← hsplit, integral_Iic_asymmGaussianKernel_mul_gaussianPDFReal m hv γ hva,
    integral_Ioi_asymmGaussianKernel_mul_gaussianPDFReal m hv γ hvb]
  ring

/-- `asymmGaussianWeight m v γ va vb` integrates to `1` against `gaussianPDFReal m v` whenever
`v ≠ 0`, `va ≠ 0`, and `vb ≠ 0`. -/
theorem integral_asymmGaussianWeight_mul
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) {va vb : ℝ≥0} (hva : va ≠ 0) (hvb : vb ≠ 0) :
    ∫ x, asymmGaussianWeight m v γ va vb x * gaussianPDFReal m v x = 1 := by
  have _hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hDa := leftMassCoeff_pos m hv γ hva
  have hDb := rightMassCoeff_pos m hv γ hvb
  rw [asymmGaussianWeight_def]
  refine integral_normalizedWeight_mul ?_
  rw [integral_asymmGaussianKernel_mul_gaussianPDFReal m hv γ hva hvb]
  positivity

/-- Mixture decomposition of the asymmetric Gaussian kernel posterior density: for `v, va, vb ≠ 0`,
multiplying `gaussianPDFReal m v` by `asymmGaussianWeight m v γ va vb` yields the convex
combination of the left-truncated conjugate Gaussian on `(-∞, γ]` and the right-truncated
conjugate Gaussian on `(γ, ∞)`. -/
theorem asymmGaussianWeight_mul_gaussianPDFReal
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) {va vb : ℝ≥0} (hva : va ≠ 0) (hvb : vb ≠ 0) (μ : ℝ) :
    asymmGaussianWeight m v γ va vb μ * gaussianPDFReal m v μ =
      (leftMassCoeff m v γ va / (leftMassCoeff m v γ va + rightMassCoeff m v γ vb)) *
        truncatedNormalPDFReal (mTilde m v γ va) (vTilde v va) (Set.Iic γ) μ +
      (rightMassCoeff m v γ vb / (leftMassCoeff m v γ va + rightMassCoeff m v γ vb)) *
        truncatedNormalPDFReal (mTilde m v γ vb) (vTilde v vb) (Set.Ioi γ) μ := by
  set Da : ℝ := leftMassCoeff m v γ va
  set Db : ℝ := rightMassCoeff m v γ vb
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hvaTilde : vTilde v va ≠ 0 := vTilde_ne_zero hv hva
  have hvbTilde : vTilde v vb ≠ 0 := vTilde_ne_zero hv hvb
  let C : ℝ := (Real.sqrt (v : ℝ))⁻¹ * Real.exp (-2⁻¹ * (m / Real.sqrt (v : ℝ)) ^ 2)
  have _hC_pos : 0 < C := by positivity
  have hDa_pos : 0 < Da := leftMassCoeff_pos m hv γ hva
  have hDb_pos : 0 < Db := rightMassCoeff_pos m hv γ hvb
  have hD_pos : 0 < Da + Db := add_pos hDa_pos hDb_pos
  have hZa : (gaussianReal (mTilde m v γ va) (vTilde v va)).real (Set.Iic γ) =
      cdf (gaussianReal 0 1) (zScore m v γ va) := by
    rw [measureReal_gaussianReal_Iic_eq_cdf _ hvaTilde, zScore_def]
  have hZb : (gaussianReal (mTilde m v γ vb) (vTilde v vb)).real (Set.Ioi γ) =
      1 - cdf (gaussianReal 0 1) (zScore m v γ vb) := by
    rw [measureReal_gaussianReal_Ioi_eq_one_sub_cdf _ hvbTilde, zScore_def]
  have hZa_pos : 0 < (gaussianReal (mTilde m v γ va) (vTilde v va)).real (Set.Iic γ) := by
    rw [hZa]
    exact cdf_gaussianReal_pos 0 one_ne_zero _
  have hZb_pos : 0 < (gaussianReal (mTilde m v γ vb) (vTilde v vb)).real (Set.Ioi γ) := by
    rw [hZb]
    exact sub_pos.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero _)
  have hDa_div : Da / cdf (gaussianReal 0 1) (zScore m v γ va) =
      Real.sqrt (vTilde v va) * Real.exp (-2⁻¹ * (γ / Real.sqrt va) ^ 2 +
        2⁻¹ * (mTilde m v γ va / Real.sqrt (vTilde v va)) ^ 2) := by
    dsimp only [Da]
    rw [leftMassCoeff_def]
    field_simp [(hZa ▸ hZa_pos).ne']
  have hDb_div : Db / (1 - cdf (gaussianReal 0 1) (zScore m v γ vb)) =
      Real.sqrt (vTilde v vb) * Real.exp (-2⁻¹ * (γ / Real.sqrt vb) ^ 2 +
        2⁻¹ * (mTilde m v γ vb / Real.sqrt (vTilde v vb)) ^ 2) := by
    dsimp only [Db]
    rw [rightMassCoeff_def]
    field_simp [(hZb ▸ hZb_pos).ne']
  rw [asymmGaussianWeight_apply, mul_assoc,
    integral_asymmGaussianKernel_mul_gaussianPDFReal m hv γ hva hvb]
  change (C * (Da + Db))⁻¹ * (asymmGaussianKernel γ va vb μ * gaussianPDFReal m v μ) = _
  rw [asymmGaussianKernel_apply]
  split_ifs with hμ
  · have hmem : μ ∈ Set.Iic γ := hμ
    have hnmem : μ ∉ Set.Ioi γ := not_lt.mpr hμ
    rw [truncatedNormalPDFReal_of_mem hmem, truncatedNormalPDFReal_of_notMem hnmem, mul_zero,
      add_zero, ← gaussianKernel_apply, gaussianKernel_mul_gaussianPDFReal_eq_common m hv γ hva,
      ← hDa_div, hZa]
    dsimp only [C]
    rw [div_pow]
    field_simp [hv'.ne', hD_pos.ne', (hZa ▸ hZa_pos).ne']
  · have hgt : γ < μ := lt_of_not_ge hμ
    have hnmem : μ ∉ Set.Iic γ := hμ
    have hmem : μ ∈ Set.Ioi γ := hgt
    rw [truncatedNormalPDFReal_of_notMem hnmem, truncatedNormalPDFReal_of_mem hmem, mul_zero,
      zero_add, ← gaussianKernel_apply, gaussianKernel_mul_gaussianPDFReal_eq_common m hv γ hvb,
      ← hDb_div, hZb]
    dsimp only [C]
    rw [div_pow]
    field_simp [hv'.ne', hD_pos.ne', (hZb ▸ hZb_pos).ne']

private lemma integral_id_truncatedNormalMeasure_Iic_eq
    (m₁ : ℝ) {v₁ : ℝ≥0} (hv₁ : v₁ ≠ 0) (γ : ℝ) :
    ∫ x, x ∂truncatedNormalMeasure m₁ v₁ (Set.Iic γ) =
      m₁ - Real.sqrt v₁ *
        (gaussianPDFReal 0 1 ((γ - m₁) / Real.sqrt v₁) /
          cdf (gaussianReal 0 1) ((γ - m₁) / Real.sqrt v₁)) := by
  have hvt' : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hs_pos : 0 < Real.sqrt v₁ := Real.sqrt_pos.mpr hvt'
  have hs₁ : Real.toEReal ⁻¹' Set.Ioo ⊥ (γ : EReal) ⊆ Set.Iic γ := fun x hx ↦
    (EReal.coe_lt_coe_iff.mp hx.2).le
  have hs₂ : Set.Iic γ ⊆ Real.toEReal ⁻¹' Set.Icc ⊥ (γ : EReal) := fun x hx ↦
    ⟨bot_le, EReal.coe_le_coe_iff.mpr hx⟩
  rw [integral_id_truncatedNormalMeasure hv₁ (EReal.bot_lt_coe γ) hs₁ hs₂,
    gaussianPDFRealEReal_bot, gaussianPDFRealEReal_coe,
    gaussianPDFReal_eq_gaussianPDFReal_zero_one,
    measureReal_gaussianReal_Iic_eq_cdf _ hv₁]
  have _hcdf : cdf (gaussianReal 0 1) ((γ - m₁) / Real.sqrt v₁) ≠ 0 :=
    (cdf_gaussianReal_pos 0 one_ne_zero _).ne'
  have hvsq : (v₁ : ℝ) = Real.sqrt v₁ ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg _)).symm
  generalize Real.sqrt v₁ = s at hs_pos hvsq ⊢
  rw [hvsq]
  field_simp
  ring

private lemma variance_id_truncatedNormalMeasure_Iic_eq
    (m₁ : ℝ) {v₁ : ℝ≥0} (hv₁ : v₁ ≠ 0) (γ : ℝ) :
    let α : ℝ := (γ - m₁) / Real.sqrt v₁
    let millsL : ℝ := gaussianPDFReal 0 1 α / cdf (gaussianReal 0 1) α
    variance id (truncatedNormalMeasure m₁ v₁ (Set.Iic γ)) =
      (v₁ : ℝ) * (1 - α * millsL - millsL ^ 2) := by
  intro α millsL
  have hvt' : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hs_pos : 0 < Real.sqrt v₁ := Real.sqrt_pos.mpr hvt'
  have hs₁ : Real.toEReal ⁻¹' Set.Ioo ⊥ (γ : EReal) ⊆ Set.Iic γ := fun x hx ↦
    (EReal.coe_lt_coe_iff.mp hx.2).le
  have hs₂ : Set.Iic γ ⊆ Real.toEReal ⁻¹' Set.Icc ⊥ (γ : EReal) := fun x hx ↦
    ⟨bot_le, EReal.coe_le_coe_iff.mpr hx⟩
  rw [variance_id_truncatedNormalMeasure hv₁ (EReal.bot_lt_coe γ) hs₁ hs₂,
    gaussianPDFRealEReal_bot, gaussianPDFRealEReal_coe, EReal.toReal_bot, EReal.toReal_coe,
    gaussianPDFReal_eq_gaussianPDFReal_zero_one,
    measureReal_gaussianReal_Iic_eq_cdf _ hv₁]
  have _hcdf : cdf (gaussianReal 0 1) α ≠ 0 := (cdf_gaussianReal_pos 0 one_ne_zero _).ne'
  have hγ : γ - m₁ = α * Real.sqrt v₁ := by
    dsimp only [α]
    field_simp
  have hvsq : (v₁ : ℝ) = Real.sqrt v₁ ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg _)).symm
  rw [hγ]
  dsimp only [millsL, α]
  generalize Real.sqrt v₁ = s at hs_pos hvsq ⊢
  rw [hvsq]
  field_simp
  ring

private lemma integral_id_truncatedNormalMeasure_Ioi_eq
    (m₁ : ℝ) {v₁ : ℝ≥0} (hv₁ : v₁ ≠ 0) (γ : ℝ) :
    ∫ x, x ∂truncatedNormalMeasure m₁ v₁ (Set.Ioi γ) =
      m₁ + Real.sqrt v₁ *
        (gaussianPDFReal 0 1 ((γ - m₁) / Real.sqrt v₁) /
          (1 - cdf (gaussianReal 0 1) ((γ - m₁) / Real.sqrt v₁))) := by
  have hvt' : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hs_pos : 0 < Real.sqrt v₁ := Real.sqrt_pos.mpr hvt'
  have hs₁ : Real.toEReal ⁻¹' Set.Ioo (γ : EReal) ⊤ ⊆ Set.Ioi γ := fun x hx ↦
    EReal.coe_lt_coe_iff.mp hx.1
  have hs₂ : Set.Ioi γ ⊆ Real.toEReal ⁻¹' Set.Icc (γ : EReal) ⊤ := fun x hx ↦
    ⟨EReal.coe_le_coe_iff.mpr hx.le, le_top⟩
  rw [integral_id_truncatedNormalMeasure hv₁ (EReal.coe_lt_top γ) hs₁ hs₂,
    gaussianPDFRealEReal_top, gaussianPDFRealEReal_coe,
    gaussianPDFReal_eq_gaussianPDFReal_zero_one,
    measureReal_gaussianReal_Ioi_eq_one_sub_cdf _ hv₁]
  have _hcdf : 1 - cdf (gaussianReal 0 1) ((γ - m₁) / Real.sqrt v₁) ≠ 0 :=
    sub_ne_zero.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero _).ne'
  have hvsq : (v₁ : ℝ) = Real.sqrt v₁ ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg _)).symm
  generalize Real.sqrt v₁ = s at hs_pos hvsq ⊢
  rw [hvsq]
  field_simp
  ring

private lemma variance_id_truncatedNormalMeasure_Ioi_eq
    (m₁ : ℝ) {v₁ : ℝ≥0} (hv₁ : v₁ ≠ 0) (γ : ℝ) :
    let α : ℝ := (γ - m₁) / Real.sqrt v₁
    let millsR : ℝ := gaussianPDFReal 0 1 α / (1 - cdf (gaussianReal 0 1) α)
    variance id (truncatedNormalMeasure m₁ v₁ (Set.Ioi γ)) =
      (v₁ : ℝ) * (1 + α * millsR - millsR ^ 2) := by
  intro α millsR
  have hvt' : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hs_pos : 0 < Real.sqrt v₁ := Real.sqrt_pos.mpr hvt'
  have hs₁ : Real.toEReal ⁻¹' Set.Ioo (γ : EReal) ⊤ ⊆ Set.Ioi γ := fun x hx ↦
    EReal.coe_lt_coe_iff.mp hx.1
  have hs₂ : Set.Ioi γ ⊆ Real.toEReal ⁻¹' Set.Icc (γ : EReal) ⊤ := fun x hx ↦
    ⟨EReal.coe_le_coe_iff.mpr hx.le, le_top⟩
  rw [variance_id_truncatedNormalMeasure hv₁ (EReal.coe_lt_top γ) hs₁ hs₂,
    gaussianPDFRealEReal_top, gaussianPDFRealEReal_coe, EReal.toReal_top, EReal.toReal_coe,
    gaussianPDFReal_eq_gaussianPDFReal_zero_one,
    measureReal_gaussianReal_Ioi_eq_one_sub_cdf _ hv₁]
  have _hcdf : 1 - cdf (gaussianReal 0 1) α ≠ 0 :=
    sub_ne_zero.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero _).ne'
  have hγ : γ - m₁ = α * Real.sqrt v₁ := by
    dsimp only [α]
    field_simp
  have hvsq : (v₁ : ℝ) = Real.sqrt v₁ ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg _)).symm
  rw [hγ]
  dsimp only [millsR, α]
  generalize Real.sqrt v₁ = s at hs_pos hvsq ⊢
  rw [hvsq]
  field_simp
  ring

/-- Mean of the left-truncated conjugate Gaussian measure
`truncatedNormalMeasure mTilde_a vTilde_a (Set.Iic γ)`. -/
theorem integral_id_truncatedNormalMeasure_Iic
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) {va : ℝ≥0} (hva : va ≠ 0) :
    ∫ x, x ∂truncatedNormalMeasure (mTilde m v γ va) (vTilde v va) (Set.Iic γ) =
      leftTruncMean m v γ va := by
  rw [integral_id_truncatedNormalMeasure_Iic_eq _ (vTilde_ne_zero hv hva),
    ← zScore_def, leftTruncMean_def]

/-- Variance of the left-truncated conjugate Gaussian measure
`truncatedNormalMeasure mTilde_a vTilde_a (Set.Iic γ)`. -/
theorem variance_id_truncatedNormalMeasure_Iic
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) {va : ℝ≥0} (hva : va ≠ 0) :
    variance id (truncatedNormalMeasure (mTilde m v γ va) (vTilde v va) (Set.Iic γ)) =
      leftTruncVar m v γ va := by
  rw [variance_id_truncatedNormalMeasure_Iic_eq _ (vTilde_ne_zero hv hva),
    ← zScore_def, leftTruncVar_def]

/-- Shifted second moment `∫ x, (x - m) ^ 2 ∂truncatedNormalMeasure m₁ v₁ (Set.Iic γ)` for any
reference point `m : ℝ`. -/
theorem integral_sub_sq_truncatedNormalMeasure_Iic
    (m₁ : ℝ) {v₁ : ℝ≥0} (hv₁ : v₁ ≠ 0) (γ m : ℝ) :
    let α : ℝ := (γ - m₁) / Real.sqrt v₁
    let millsL : ℝ := gaussianPDFReal 0 1 α / cdf (gaussianReal 0 1) α
    ∫ x, (x - m) ^ 2 ∂truncatedNormalMeasure m₁ v₁ (Set.Iic γ) =
      (v₁ : ℝ) + (m₁ - m) ^ 2 - Real.sqrt v₁ * (γ + m₁ - 2 * m) * millsL := by
  intro α millsL
  have hs_ne : gaussianReal m₁ v₁ (Set.Iic γ) ≠ 0 := by
    rw [← measureReal_ne_zero_iff (measure_ne_top _ _), measureReal_gaussianReal_Iic_eq_cdf _ hv₁]
    exact (cdf_gaussianReal_pos 0 one_ne_zero _).ne'
  have hprob : IsProbabilityMeasure (truncatedNormalMeasure m₁ v₁ (Set.Iic γ)) :=
    isProbabilityMeasure_truncatedNormalMeasure hs_ne
  have hmem : MemLp id 2 (truncatedNormalMeasure m₁ v₁ (Set.Iic γ)) :=
    memLp_id_truncatedNormalMeasure m₁ v₁ (Set.Iic γ) 2
  rw [InformationTheory.integral_sub_sq_eq_variance_add_sq hmem m,
    variance_id_truncatedNormalMeasure_Iic_eq m₁ hv₁ γ,
    integral_id_truncatedNormalMeasure_Iic_eq m₁ hv₁ γ]
  change (v₁ : ℝ) * (1 - α * millsL - millsL ^ 2) + (m₁ - Real.sqrt v₁ * millsL - m) ^ 2 =
    (v₁ : ℝ) + (m₁ - m) ^ 2 - Real.sqrt v₁ * (γ + m₁ - 2 * m) * millsL
  have hγ : γ - m₁ = α * Real.sqrt v₁ := by
    dsimp only [α]
    field_simp
  have hvsq : (v₁ : ℝ) = Real.sqrt v₁ ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg _)).symm
  rw [show γ + m₁ - 2 * m = (γ - m₁) + 2 * (m₁ - m) by ring, hγ]
  generalize Real.sqrt v₁ = s at hvsq ⊢
  rw [hvsq]
  ring

/-- Mean of the right-truncated conjugate Gaussian measure
`truncatedNormalMeasure mTilde_b vTilde_b (Set.Ioi γ)`. -/
theorem integral_id_truncatedNormalMeasure_Ioi
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) {vb : ℝ≥0} (hvb : vb ≠ 0) :
    ∫ x, x ∂truncatedNormalMeasure (mTilde m v γ vb) (vTilde v vb) (Set.Ioi γ) =
      rightTruncMean m v γ vb := by
  rw [integral_id_truncatedNormalMeasure_Ioi_eq _ (vTilde_ne_zero hv hvb),
    ← zScore_def, rightTruncMean_def]

/-- Variance of the right-truncated conjugate Gaussian measure
`truncatedNormalMeasure mTilde_b vTilde_b (Set.Ioi γ)`. -/
theorem variance_id_truncatedNormalMeasure_Ioi
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) {vb : ℝ≥0} (hvb : vb ≠ 0) :
    variance id (truncatedNormalMeasure (mTilde m v γ vb) (vTilde v vb) (Set.Ioi γ)) =
      rightTruncVar m v γ vb := by
  rw [variance_id_truncatedNormalMeasure_Ioi_eq _ (vTilde_ne_zero hv hvb),
    ← zScore_def, rightTruncVar_def]

/-- Shifted second moment `∫ x, (x - m) ^ 2 ∂truncatedNormalMeasure m₁ v₁ (Set.Ioi γ)` for any
reference point `m : ℝ`. -/
theorem integral_sub_sq_truncatedNormalMeasure_Ioi
    (m₁ : ℝ) {v₁ : ℝ≥0} (hv₁ : v₁ ≠ 0) (γ m : ℝ) :
    let α : ℝ := (γ - m₁) / Real.sqrt v₁
    let millsR : ℝ := gaussianPDFReal 0 1 α / (1 - cdf (gaussianReal 0 1) α)
    ∫ x, (x - m) ^ 2 ∂truncatedNormalMeasure m₁ v₁ (Set.Ioi γ) =
      (v₁ : ℝ) + (m₁ - m) ^ 2 + Real.sqrt v₁ * (γ + m₁ - 2 * m) * millsR := by
  intro α millsR
  have hs_ne : gaussianReal m₁ v₁ (Set.Ioi γ) ≠ 0 := by
    rw [← measureReal_ne_zero_iff (measure_ne_top _ _),
      measureReal_gaussianReal_Ioi_eq_one_sub_cdf _ hv₁]
    exact sub_ne_zero.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero _).ne'
  have hprob : IsProbabilityMeasure (truncatedNormalMeasure m₁ v₁ (Set.Ioi γ)) :=
    isProbabilityMeasure_truncatedNormalMeasure hs_ne
  have hmem : MemLp id 2 (truncatedNormalMeasure m₁ v₁ (Set.Ioi γ)) :=
    memLp_id_truncatedNormalMeasure m₁ v₁ (Set.Ioi γ) 2
  rw [InformationTheory.integral_sub_sq_eq_variance_add_sq hmem m,
    variance_id_truncatedNormalMeasure_Ioi_eq m₁ hv₁ γ,
    integral_id_truncatedNormalMeasure_Ioi_eq m₁ hv₁ γ]
  change (v₁ : ℝ) * (1 + α * millsR - millsR ^ 2) + (m₁ + Real.sqrt v₁ * millsR - m) ^ 2 =
    (v₁ : ℝ) + (m₁ - m) ^ 2 + Real.sqrt v₁ * (γ + m₁ - 2 * m) * millsR
  have hγ : γ - m₁ = α * Real.sqrt v₁ := by
    dsimp only [α]
    field_simp
  have hvsq : (v₁ : ℝ) = Real.sqrt v₁ ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg _)).symm
  rw [show γ + m₁ - 2 * m = (γ - m₁) + 2 * (m₁ - m) by ring, hγ]
  generalize Real.sqrt v₁ = s at hvsq ⊢
  rw [hvsq]
  ring

end TruncatedMixture

/-! ### 3. Closed-form asymmetric Gaussian weighted information gain -/

section AsymmetricInfoGain

private lemma integrable_gaussianPDFReal_mul_log
    (m₁ : ℝ) {v₁ : ℝ≥0} (hv₁ : v₁ ≠ 0) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x ↦ gaussianPDFReal m₁ v₁ x * Real.log (gaussianPDFReal m v x)) volume := by
  have _hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hfn : (fun x ↦ gaussianPDFReal m₁ v₁ x * Real.log (gaussianPDFReal m v x)) =
      fun x ↦ (-2⁻¹ * Real.log (2 * π * v)) * gaussianPDFReal m₁ v₁ x -
        (2 * (v : ℝ))⁻¹ * (gaussianPDFReal m₁ v₁ x * (x - m) ^ 2) := by
    ext x
    have hlog : Real.log (gaussianPDFReal m v x) =
        -2⁻¹ * Real.log (2 * π * v) - (2 * (v : ℝ))⁻¹ * (x - m) ^ 2 := by
      rw [gaussianPDFReal, Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
      ring
    rw [hlog]
    ring
  have hint1 : Integrable (gaussianPDFReal m₁ v₁) volume := integrable_gaussianPDFReal m₁ v₁
  have hint2 : Integrable (fun x ↦ gaussianPDFReal m₁ v₁ x * (x - m) ^ 2) volume := by
    simpa only [smul_eq_mul] using
      (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv₁).mp
        (InformationTheory.integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) m)
  rw [hfn]
  exact (hint1.const_mul _).sub (hint2.const_mul _)

private lemma integral_truncatedNormalPDFReal_mul_log
    (m₁ : ℝ) {v₁ : ℝ≥0} (hv₁ : v₁ ≠ 0) {s : Set ℝ} (hs : MeasurableSet s)
    (hs_pos : (gaussianReal m₁ v₁).real s ≠ 0) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x ↦ truncatedNormalPDFReal m₁ v₁ s x * Real.log (gaussianPDFReal m v x))
        volume ∧
      ∫ x, truncatedNormalPDFReal m₁ v₁ s x * Real.log (gaussianPDFReal m v x) =
        -2⁻¹ * Real.log (2 * π * v) -
          (variance id (truncatedNormalMeasure m₁ v₁ s) +
            ((∫ x, x ∂truncatedNormalMeasure m₁ v₁ s) - m) ^ 2) / (2 * v) := by
  have _hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hs_ne : gaussianReal m₁ v₁ s ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top _ _)).mp hs_pos
  have hprob : IsProbabilityMeasure (truncatedNormalMeasure m₁ v₁ s) :=
    isProbabilityMeasure_truncatedNormalMeasure hs_ne
  have hmem : MemLp id 2 (truncatedNormalMeasure m₁ v₁ s) :=
    memLp_id_truncatedNormalMeasure m₁ v₁ s 2
  have hfn : (fun x ↦ truncatedNormalPDFReal m₁ v₁ s x * Real.log (gaussianPDFReal m v x)) =
      fun x ↦ ((gaussianReal m₁ v₁).real s)⁻¹ *
        s.indicator (fun y ↦ gaussianPDFReal m₁ v₁ y * Real.log (gaussianPDFReal m v y)) x := by
    ext x
    rw [truncatedNormalPDFReal_def]
    by_cases hx : x ∈ s
    · simp only [hx, indicator_of_mem]
      ring
    · simp [hx]
  have hint : Integrable
      (fun x ↦ truncatedNormalPDFReal m₁ v₁ s x * Real.log (gaussianPDFReal m v x)) volume := by
    rw [hfn]
    exact ((integrable_gaussianPDFReal_mul_log m₁ hv₁ m hv).indicator hs).const_mul _
  refine ⟨hint, ?_⟩
  have hbridge : ∫ x, truncatedNormalPDFReal m₁ v₁ s x * Real.log (gaussianPDFReal m v x) =
      ∫ x, Real.log (gaussianPDFReal m v x) ∂truncatedNormalMeasure m₁ v₁ s := by
    rw [truncatedNormalMeasure_eq_withDensity m₁ hv₁ hs,
      integral_withDensity_eq_integral_toReal_smul₀
        (measurable_truncatedNormalPDF m₁ v₁ hs).aemeasurable
        (ae_of_all _ fun x ↦ by rw [truncatedNormalPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [toReal_truncatedNormalPDF, smul_eq_mul]
  have hlog_eq : (fun x ↦ Real.log (gaussianPDFReal m v x)) =
      fun x ↦ (-2⁻¹ * Real.log (2 * π * v)) - (2 * (v : ℝ))⁻¹ * (x - m) ^ 2 := by
    ext x
    rw [gaussianPDFReal, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
    ring
  have hint_sq : Integrable (fun x ↦ (x - m) ^ 2) (truncatedNormalMeasure m₁ v₁ s) :=
    InformationTheory.integrable_sub_sq_of_memLp_two hmem m
  rw [hbridge, hlog_eq, integral_sub (integrable_const _) (hint_sq.const_mul _),
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul,
    InformationTheory.integral_sub_sq_eq_variance_add_sq hmem m]
  field_simp

/-- Exact closed-form weighted information gain of `gaussianPDFReal m v` under the
piecewise-asymmetric Gaussian weight `asymmGaussianWeight m v γ va vb`. -/
theorem weightedInfoGain_asymmGaussian_eq
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) {va vb : ℝ≥0} (hva : va ≠ 0) (hvb : vb ≠ 0) :
    weightedInfoGain volume (asymmGaussianWeight m v γ va vb) (gaussianPDFReal m v) =
      2⁻¹ -
        ((leftTruncVar m v γ va + (leftTruncMean m v γ va - m) ^ 2) / (2 * v)) *
          (leftMassCoeff m v γ va / (leftMassCoeff m v γ va + rightMassCoeff m v γ vb)) -
        ((rightTruncVar m v γ vb + (rightTruncMean m v γ vb - m) ^ 2) / (2 * v)) *
          (rightMassCoeff m v γ vb / (leftMassCoeff m v γ va + rightMassCoeff m v γ vb)) := by
  set Da : ℝ := leftMassCoeff m v γ va
  set Db : ℝ := rightMassCoeff m v γ vb
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hvaTilde : vTilde v va ≠ 0 := vTilde_ne_zero hv hva
  have hvbTilde : vTilde v vb ≠ 0 := vTilde_ne_zero hv hvb
  have hDa_pos : 0 < Da := leftMassCoeff_pos m hv γ hva
  have hDb_pos : 0 < Db := rightMassCoeff_pos m hv γ hvb
  have hD_ne : Da + Db ≠ 0 := (add_pos hDa_pos hDb_pos).ne'
  have hZa_ne : (gaussianReal (mTilde m v γ va) (vTilde v va)).real (Set.Iic γ) ≠ 0 := by
    rw [measureReal_gaussianReal_Iic_eq_cdf _ hvaTilde]
    exact (cdf_gaussianReal_pos 0 one_ne_zero _).ne'
  have hZb_ne : (gaussianReal (mTilde m v γ vb) (vTilde v vb)).real (Set.Ioi γ) ≠ 0 := by
    rw [measureReal_gaussianReal_Ioi_eq_one_sub_cdf _ hvbTilde]
    exact sub_ne_zero.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero _).ne'
  obtain ⟨hintL, hIic⟩ := integral_truncatedNormalPDFReal_mul_log
    (mTilde m v γ va) hvaTilde measurableSet_Iic hZa_ne m hv
  obtain ⟨hintR, hIoi⟩ := integral_truncatedNormalPDFReal_mul_log
    (mTilde m v γ vb) hvbTilde measurableSet_Ioi hZb_ne m hv
  rw [integral_id_truncatedNormalMeasure_Iic m hv γ hva,
    variance_id_truncatedNormalMeasure_Iic m hv γ hva] at hIic
  rw [integral_id_truncatedNormalMeasure_Ioi m hv γ hvb,
    variance_id_truncatedNormalMeasure_Ioi m hv γ hvb] at hIoi
  have hmix : (fun x ↦ asymmGaussianWeight m v γ va vb x *
        (gaussianPDFReal m v x * Real.log (gaussianPDFReal m v x))) =
      fun x ↦ (Da / (Da + Db)) *
          (truncatedNormalPDFReal (mTilde m v γ va) (vTilde v va) (Set.Iic γ) x *
            Real.log (gaussianPDFReal m v x)) +
        (Db / (Da + Db)) *
          (truncatedNormalPDFReal (mTilde m v γ vb) (vTilde v vb) (Set.Ioi γ) x *
            Real.log (gaussianPDFReal m v x)) := by
    ext x
    rw [← mul_assoc, asymmGaussianWeight_mul_gaussianPDFReal m hv γ hva hvb x]
    ring
  have hw_meas : AEMeasurable (asymmGaussianWeight m v γ va vb) volume :=
    (measurable_asymmGaussianWeight m v γ va vb).aemeasurable
  have hw_nonneg : 0 ≤ᵐ[volume] asymmGaussianWeight m v γ va vb :=
    ae_of_all _ (asymmGaussianWeight_nonneg m v γ va vb)
  rw [weightedInfoGain_def, densityDiffEntropy_gaussianPDFReal m hv,
    weightedDiffEntropy_eq_neg_integral hw_meas hw_nonneg, hmix,
    integral_add (hintL.const_mul _) (hintR.const_mul _),
    integral_const_mul, integral_const_mul, hIic, hIoi,
    show 2 * π * Real.exp 1 * (v : ℝ) = (2 * π * v) * Real.exp 1 by ring,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  field_simp [hD_ne, hv'.ne']
  ring

private lemma asymmGaussian_dim_branch
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) {vi : ℝ≥0} (hvi : vi ≠ 0) :
    let δ : ℝ := (γ - m) / Real.sqrt v
    let ti : ℝ := (vi : ℝ) / v
    let ri : ℝ := Real.sqrt ti / Real.sqrt (ti + 1)
    Real.sqrt (vTilde v vi) = Real.sqrt v * ri ∧
      (vTilde v vi : ℝ) / v = ti / (ti + 1) ∧
      (mTilde m v γ vi - m) / Real.sqrt v = δ / (ti + 1) ∧
      zScore m v γ vi = δ * ri ∧
      Real.sqrt (vTilde v vi) *
        Real.exp (-2⁻¹ * (γ / Real.sqrt vi) ^ 2 +
          2⁻¹ * (mTilde m v γ vi / Real.sqrt (vTilde v vi)) ^ 2) =
        (Real.sqrt v * Real.exp (2⁻¹ * m ^ 2 / v)) *
          (ri * Real.exp (-2⁻¹ * δ ^ 2 / (ti + 1))) := by
  intro δ ti ri
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have _hvi' : (0 : ℝ) < vi := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvi)
  set sv : ℝ := Real.sqrt v
  set si : ℝ := Real.sqrt ti
  set s1 : ℝ := Real.sqrt (ti + 1)
  have hsv : 0 < sv := Real.sqrt_pos.mpr hv'
  have hsi : 0 < si := Real.sqrt_pos.mpr (by dsimp only [ti]; positivity)
  have hs1 : 0 < s1 := Real.sqrt_pos.mpr (by dsimp only [ti]; positivity)
  have hv_sq : (v : ℝ) = sv ^ 2 := (Real.sq_sqrt hv'.le).symm
  have hti_sq : ti = si ^ 2 := (Real.sq_sqrt (by dsimp only [ti]; positivity)).symm
  have hs1_sq : ti + 1 = s1 ^ 2 := (Real.sq_sqrt (by dsimp only [ti]; positivity)).symm
  have hti1 : s1 ^ 2 = si ^ 2 + 1 := by rw [← hs1_sq, hti_sq]
  have hvi_sq : (vi : ℝ) = sv ^ 2 * si ^ 2 := by
    rw [← hv_sq, ← hti_sq]
    dsimp only [ti]
    field_simp
  have hvi_sqrt : Real.sqrt vi = sv * si := by
    rw [hvi_sq, show sv ^ 2 * si ^ 2 = (sv * si) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hvt_eq : (vTilde v vi : ℝ) = sv ^ 2 * (si / s1) ^ 2 := by
    rw [coe_vTilde, hv_sq, hvi_sq, div_pow, hti1]
    field_simp
    ring
  have hvt_sqrt : Real.sqrt (vTilde v vi) = sv * ri := by
    change Real.sqrt (vTilde v vi) = sv * (si / s1)
    rw [hvt_eq, show sv ^ 2 * (si / s1) ^ 2 = (sv * (si / s1)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hvt_rat : (vTilde v vi : ℝ) / v = ti / (ti + 1) := by
    rw [coe_vTilde]
    dsimp only [ti]
    field_simp
    ring
  have hmt_sub : (mTilde m v γ vi - m) / sv = δ / (ti + 1) := by
    rw [mTilde_def]
    dsimp only [δ, ti]
    field_simp
    ring
  have hz_eq : zScore m v γ vi = δ * ri := by
    rw [zScore_def, mTilde_def, hvt_sqrt, hv_sq, hvi_sq]
    dsimp only [δ, ri]
    change (γ - (m * (sv ^ 2 * si ^ 2) + γ * sv ^ 2) / (sv ^ 2 * si ^ 2 + sv ^ 2)) /
        (sv * (si / s1)) = (γ - m) / sv * (si / s1)
    field_simp
    rw [hti1]
    ring
  have hmass : Real.sqrt (vTilde v vi) *
      Real.exp (-2⁻¹ * (γ / Real.sqrt vi) ^ 2 +
        2⁻¹ * (mTilde m v γ vi / Real.sqrt (vTilde v vi)) ^ 2) =
      (sv * Real.exp (2⁻¹ * m ^ 2 / v)) * (ri * Real.exp (-2⁻¹ * δ ^ 2 / (ti + 1))) := by
    rw [hvt_sqrt, hvi_sqrt, mTilde_def, hv_sq, hvi_sq]
    calc sv * ri * Real.exp (-2⁻¹ * (γ / (sv * si)) ^ 2 +
          2⁻¹ * (((m * (sv ^ 2 * si ^ 2) + γ * sv ^ 2) / (sv ^ 2 * si ^ 2 + sv ^ 2)) /
            (sv * ri)) ^ 2)
        = (sv * ri) * (Real.exp (2⁻¹ * m ^ 2 / sv ^ 2) *
            Real.exp (-2⁻¹ * δ ^ 2 / (ti + 1))) := by
          congr 2
          rw [← Real.exp_add]
          congr 1
          dsimp only [δ, ri]
          change -2⁻¹ * (γ / (sv * si)) ^ 2 +
              2⁻¹ * (((m * (sv ^ 2 * si ^ 2) + γ * sv ^ 2) / (sv ^ 2 * si ^ 2 + sv ^ 2)) /
                (sv * (si / s1))) ^ 2 =
            2⁻¹ * m ^ 2 / sv ^ 2 + -2⁻¹ * ((γ - m) / sv) ^ 2 / (ti + 1)
          rw [hs1_sq, div_pow, div_pow, div_pow, div_pow, mul_pow, mul_pow]
          field_simp
          rw [hti1]
          ring
      _ = _ := by ring
  exact ⟨hvt_sqrt, hvt_rat, hmt_sub, hz_eq, hmass⟩

private lemma weightedInfoGain_asymmGaussian_eq_dimensionless
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) {va vb : ℝ≥0} (hva : va ≠ 0) (hvb : vb ≠ 0) :
    let δ : ℝ := (γ - m) / Real.sqrt v
    let ta : ℝ := (va : ℝ) / v
    let tb : ℝ := (vb : ℝ) / v
    let ra : ℝ := Real.sqrt ta / Real.sqrt (ta + 1)
    let rb : ℝ := Real.sqrt tb / Real.sqrt (tb + 1)
    let za : ℝ := δ * ra
    let zb : ℝ := δ * rb
    let wa : ℝ := ra * Real.exp (-2⁻¹ * δ ^ 2 / (ta + 1)) * cdf (gaussianReal 0 1) za
    let wb : ℝ := rb * Real.exp (-2⁻¹ * δ ^ 2 / (tb + 1)) * (1 - cdf (gaussianReal 0 1) zb)
    let millsL : ℝ := gaussianPDFReal 0 1 za / cdf (gaussianReal 0 1) za
    let millsR : ℝ := gaussianPDFReal 0 1 zb / (1 - cdf (gaussianReal 0 1) zb)
    weightedInfoGain volume (asymmGaussianWeight m v γ va vb) (gaussianPDFReal m v) =
      2⁻¹ - 2⁻¹ * (ta / (ta + 1) * (1 - za * millsL - millsL ^ 2) +
          (δ / (ta + 1) - ra * millsL) ^ 2) * (wa / (wa + wb)) -
        2⁻¹ * (tb / (tb + 1) * (1 + zb * millsR - millsR ^ 2) +
          (δ / (tb + 1) + rb * millsR) ^ 2) * (wb / (wa + wb)) := by
  intro δ ta tb ra rb za zb wa wb millsL millsR
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have _hva' : (0 : ℝ) < va := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hva)
  have _hvb' : (0 : ℝ) < vb := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvb)
  obtain ⟨hva_sqrt, hva_rat, hmta_sub, hza_eq, hma_eq⟩ := asymmGaussian_dim_branch m hv γ hva
  obtain ⟨hvb_sqrt, hvb_rat, hmtb_sub, hzb_eq, hmb_eq⟩ := asymmGaussian_dim_branch m hv γ hvb
  let C : ℝ := Real.sqrt v * Real.exp (2⁻¹ * m ^ 2 / v)
  have hC_pos : 0 < C := by positivity
  have hwa_pos : 0 < wa := by
    have _h1 : 0 < ra := by dsimp only [ra, ta]; positivity
    have h2 : 0 < cdf (gaussianReal 0 1) za := cdf_gaussianReal_pos 0 one_ne_zero _
    dsimp only [wa]
    positivity
  have hwb_pos : 0 < wb := by
    have _h1 : 0 < rb := by dsimp only [rb, tb]; positivity
    have h2 : 0 < 1 - cdf (gaussianReal 0 1) zb :=
      sub_pos.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero _)
    dsimp only [wb]
    positivity
  have hw_ne : wa + wb ≠ 0 := (add_pos hwa_pos hwb_pos).ne'
  have hDa_eq : leftMassCoeff m v γ va = C * wa := by
    rw [leftMassCoeff_def, hma_eq, hza_eq]
    dsimp only [C, wa, za]
    ring
  have hDb_eq : rightMassCoeff m v γ vb = C * wb := by
    rw [rightMassCoeff_def, hmb_eq, hzb_eq]
    dsimp only [C, wb, zb]
    ring
  have hratioA : leftMassCoeff m v γ va /
      (leftMassCoeff m v γ va + rightMassCoeff m v γ vb) = wa / (wa + wb) := by
    rw [hDa_eq, hDb_eq]
    field_simp [hC_pos.ne', hw_ne]
  have hratioB : rightMassCoeff m v γ vb /
      (leftMassCoeff m v γ va + rightMassCoeff m v γ vb) = wb / (wa + wb) := by
    rw [hDa_eq, hDb_eq]
    field_simp [hC_pos.ne', hw_ne]
  have hv_sq : (v : ℝ) = Real.sqrt v ^ 2 := (Real.sq_sqrt hv'.le).symm
  have htermL : (leftTruncVar m v γ va + (leftTruncMean m v γ va - m) ^ 2) /
      (2 * (v : ℝ)) =
      2⁻¹ * (ta / (ta + 1) * (1 - za * millsL - millsL ^ 2) +
        (δ / (ta + 1) - ra * millsL) ^ 2) := by
    have hmeanL : leftTruncMean m v γ va - m = Real.sqrt v * (δ / (ta + 1) - ra * millsL) := by
      rw [leftTruncMean_def, hza_eq, hva_sqrt]
      have h1 : mTilde m v γ va - m = Real.sqrt v * (δ / (ta + 1)) := by
        rw [← hmta_sub]
        field_simp
      change mTilde m v γ va - Real.sqrt v * ra * millsL - m = _
      rw [show mTilde m v γ va - Real.sqrt v * ra * millsL - m =
        (mTilde m v γ va - m) - Real.sqrt v * ra * millsL by ring, h1]
      ring
    have hvarL : leftTruncVar m v γ va =
        (v : ℝ) * (ta / (ta + 1) * (1 - za * millsL - millsL ^ 2)) := by
      rw [leftTruncVar_def, hza_eq]
      change (vTilde v va : ℝ) * (1 - za * millsL - millsL ^ 2) = _
      rw [← hva_rat]
      field_simp
    rw [hvarL, hmeanL, mul_pow, ← hv_sq]
    field_simp
  have htermR : (rightTruncVar m v γ vb + (rightTruncMean m v γ vb - m) ^ 2) /
      (2 * (v : ℝ)) =
      2⁻¹ * (tb / (tb + 1) * (1 + zb * millsR - millsR ^ 2) +
        (δ / (tb + 1) + rb * millsR) ^ 2) := by
    have hmeanR : rightTruncMean m v γ vb - m = Real.sqrt v * (δ / (tb + 1) + rb * millsR) := by
      rw [rightTruncMean_def, hzb_eq, hvb_sqrt]
      have h1 : mTilde m v γ vb - m = Real.sqrt v * (δ / (tb + 1)) := by
        rw [← hmtb_sub]
        field_simp
      change mTilde m v γ vb + Real.sqrt v * rb * millsR - m = _
      rw [show mTilde m v γ vb + Real.sqrt v * rb * millsR - m =
        (mTilde m v γ vb - m) + Real.sqrt v * rb * millsR by ring, h1]
      ring
    have hvarR : rightTruncVar m v γ vb =
        (v : ℝ) * (tb / (tb + 1) * (1 + zb * millsR - millsR ^ 2)) := by
      rw [rightTruncVar_def, hzb_eq]
      change (vTilde v vb : ℝ) * (1 + zb * millsR - millsR ^ 2) = _
      rw [← hvb_rat]
      field_simp
    rw [hvarR, hmeanR, mul_pow, ← hv_sq]
    field_simp
  rw [weightedInfoGain_asymmGaussian_eq m hv γ hva hvb, hratioA, hratioB, htermL, htermR]

/-- Target evaluation of `weightedInfoGain` for `asymmGaussianWeight` at `m = γ`:
`2⁻¹ * ((r_- * √(1 - r_-) + r_+ * √(1 - r_+)) / (√(1 - r_-) + √(1 - r_+)))`, where
`r_- = v / (v + va)` and `r_+ = v / (v + vb)`. -/
theorem weightedInfoGain_asymmGaussian_at_target
    (γ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {va vb : ℝ≥0} (hva : va ≠ 0) (hvb : vb ≠ 0) :
    let ra : ℝ := (v : ℝ) / (v + va)
    let rb : ℝ := (v : ℝ) / (v + vb)
    weightedInfoGain volume (asymmGaussianWeight γ v γ va vb) (gaussianPDFReal γ v) =
      2⁻¹ * ((ra * Real.sqrt (1 - ra) + rb * Real.sqrt (1 - rb)) /
        (Real.sqrt (1 - ra) + Real.sqrt (1 - rb))) := by
  intro ra rb
  have _hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have _hva' : (0 : ℝ) < va := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hva)
  have _hvb' : (0 : ℝ) < vb := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvb)
  have hcdf0 : cdf (gaussianReal 0 1) 0 = 2⁻¹ := by
    have h := cdf_gaussianReal_zero_one_neg (0 : ℝ)
    rw [neg_zero] at h
    linarith
  rw [weightedInfoGain_asymmGaussian_eq_dimensionless γ hv γ hva hvb]
  have h1ra : 1 - ra = (va : ℝ) / (v + va) := by dsimp only [ra]; field_simp; ring
  have h1rb : 1 - rb = (vb : ℝ) / (v + vb) := by dsimp only [rb]; field_simp; ring
  have hta1 : (va : ℝ) / v / ((va : ℝ) / v + 1) = 1 - ra := by rw [h1ra]; field_simp; ring
  have htb1 : (vb : ℝ) / v / ((vb : ℝ) / v + 1) = 1 - rb := by rw [h1rb]; field_simp; ring
  have hsqa : Real.sqrt ((va : ℝ) / v) / Real.sqrt ((va : ℝ) / v + 1) = Real.sqrt (1 - ra) := by
    rw [← Real.sqrt_div (by positivity), hta1]
  have hsqb : Real.sqrt ((vb : ℝ) / v) / Real.sqrt ((vb : ℝ) / v + 1) = Real.sqrt (1 - rb) := by
    rw [← Real.sqrt_div (by positivity), htb1]
  simp only [sub_self, zero_div, zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero,
    Real.exp_zero, mul_one, hcdf0, hsqa, hsqb, zero_sub, zero_add, neg_sq]
  have hmillsL : (Real.sqrt (1 - ra) * (gaussianPDFReal 0 1 0 / (2⁻¹ : ℝ))) ^ 2 =
      (1 - ra) * (gaussianPDFReal 0 1 0 / (2⁻¹ : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by rw [h1ra]; positivity)]
  have hmillsR : (Real.sqrt (1 - rb) * (gaussianPDFReal 0 1 0 / (1 - (2⁻¹ : ℝ)))) ^ 2 =
      (1 - rb) * (gaussianPDFReal 0 1 0 / (1 - (2⁻¹ : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by rw [h1rb]; positivity)]
  rw [hta1, htb1, hmillsL, hmillsR]
  have hsqa_pos : 0 < Real.sqrt (1 - ra) := Real.sqrt_pos.mpr (by rw [h1ra]; positivity)
  have hsqb_pos : 0 < Real.sqrt (1 - rb) := Real.sqrt_pos.mpr (by rw [h1rb]; positivity)
  have hsum_ne : Real.sqrt (1 - ra) + Real.sqrt (1 - rb) ≠ 0 := (add_pos hsqa_pos hsqb_pos).ne'
  field_simp [hsum_ne]
  ring

/-- Sample-size parameterized asymmetric Gaussian information gain with sample mean `xbar`,
standard deviation `σ`, target `γ`, sample size `n`, left scale `a`, and right scale `b`,
corresponding to `v = σ ^ 2 / n`, `va = a ^ 2 * (σ ^ 2 / n)`, and `vb = b ^ 2 * (σ ^ 2 / n)`. -/
noncomputable def asymmGaussianInfoGain (xbar σ γ : ℝ) (n : ℕ) (a b : ℝ) : ℝ :=
  weightedInfoGain volume
    (asymmGaussianWeight xbar (σ ^ 2 / n).toNNReal γ
      (a ^ 2 * (σ ^ 2 / n)).toNNReal (b ^ 2 * (σ ^ 2 / n)).toNNReal)
    (gaussianPDFReal xbar (σ ^ 2 / n).toNNReal)

/-- Definitional unfolding of `asymmGaussianInfoGain`. -/
theorem asymmGaussianInfoGain_def (xbar σ γ : ℝ) (n : ℕ) (a b : ℝ) :
    asymmGaussianInfoGain xbar σ γ n a b =
      weightedInfoGain volume
        (asymmGaussianWeight xbar (σ ^ 2 / n).toNNReal γ
          (a ^ 2 * (σ ^ 2 / n)).toNNReal (b ^ 2 * (σ ^ 2 / n)).toNNReal)
        (gaussianPDFReal xbar (σ ^ 2 / n).toNNReal) := by rfl

/-- Reduction to the symmetric quadratic case: when `a = 1` and `b = 1`, `asymmGaussianInfoGain`
equals `symmGaussianInfoGain xbar σ γ n 2 1`. -/
theorem asymmGaussianInfoGain_one_one_eq (xbar σ γ : ℝ) (n : ℕ) :
    asymmGaussianInfoGain xbar σ γ n 1 1 = symmGaussianInfoGain xbar σ γ n 2 1 := by
  have h1 : (1 : ℝ) ^ 2 * (σ ^ 2 / (n : ℝ)) = σ ^ (2 : ℝ) / (n : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_two, Real.rpow_one]
    ring
  rw [asymmGaussianInfoGain_def, symmGaussianInfoGain_def, h1, asymmGaussianWeight_self]

/-- Exact closed-form formula for `asymmGaussianInfoGain` in `(xbar, σ, γ, n, a, b)` for
`0 < σ`, `0 < n`, `0 < a`, and `0 < b`. -/
theorem asymmGaussianInfoGain_eq (xbar : ℝ) {σ : ℝ} (hσ : 0 < σ) (γ : ℝ)
    {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let u : ℝ := (xbar - γ) / (σ / Real.sqrt n)
    let ra : ℝ := a / Real.sqrt (a ^ 2 + 1)
    let rb : ℝ := b / Real.sqrt (b ^ 2 + 1)
    let wa : ℝ := ra * Real.exp (-2⁻¹ * u ^ 2 / (a ^ 2 + 1)) * cdf (gaussianReal 0 1) (-(ra * u))
    let wb : ℝ :=
      rb * Real.exp (-2⁻¹ * u ^ 2 / (b ^ 2 + 1)) * (1 - cdf (gaussianReal 0 1) (-(rb * u)))
    let millsL : ℝ := gaussianPDFReal 0 1 (-(ra * u)) / cdf (gaussianReal 0 1) (-(ra * u))
    let millsR : ℝ :=
      gaussianPDFReal 0 1 (-(rb * u)) / (1 - cdf (gaussianReal 0 1) (-(rb * u)))
    asymmGaussianInfoGain xbar σ γ n a b =
      2⁻¹ - 2⁻¹ * (a ^ 2 / (a ^ 2 + 1) + u ^ 2 / (a ^ 2 + 1) ^ 2 +
          (a ^ 2 + 2) / (a ^ 2 + 1) * (ra * u) * millsL) * (wa / (wa + wb)) -
        2⁻¹ * (b ^ 2 / (b ^ 2 + 1) + u ^ 2 / (b ^ 2 + 1) ^ 2 -
          (b ^ 2 + 2) / (b ^ 2 + 1) * (rb * u) * millsR) * (wb / (wa + wb)) := by
  intro u ra rb wa wb millsL millsR
  have _hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_pos : 0 < σ ^ 2 / (n : ℝ) := by positivity
  have hv_ne : (σ ^ 2 / (n : ℝ)).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
  have hva_ne : (a ^ 2 * (σ ^ 2 / (n : ℝ))).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (by positivity)).ne'
  have hvb_ne : (b ^ 2 * (σ ^ 2 / (n : ℝ))).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (by positivity)).ne'
  rw [asymmGaussianInfoGain_def,
    weightedInfoGain_asymmGaussian_eq_dimensionless xbar hv_ne γ hva_ne hvb_ne]
  have hδ : (γ - xbar) / Real.sqrt ((σ ^ 2 / (n : ℝ)).toNNReal : ℝ) = -u := by
    rw [Real.coe_toNNReal _ hv_pos.le, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hσ.le]
    dsimp only [u]
    ring
  have hta : ((a ^ 2 * (σ ^ 2 / (n : ℝ))).toNNReal : ℝ) /
      ((σ ^ 2 / (n : ℝ)).toNNReal : ℝ) = a ^ 2 := by
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hv_pos.le]
    field_simp
  have htb : ((b ^ 2 * (σ ^ 2 / (n : ℝ))).toNNReal : ℝ) /
      ((σ ^ 2 / (n : ℝ)).toNNReal : ℝ) = b ^ 2 := by
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hv_pos.le]
    field_simp
  have hua : -u * (a / Real.sqrt (a ^ 2 + 1)) = -(ra * u) := by dsimp only [ra]; ring
  have hub : -u * (b / Real.sqrt (b ^ 2 + 1)) = -(rb * u) := by dsimp only [rb]; ring
  simp only [hδ, hta, htb, Real.sqrt_sq ha.le, Real.sqrt_sq hb.le, hua, hub, neg_sq]
  have hwa' : a / Real.sqrt (a ^ 2 + 1) * Real.exp (-2⁻¹ * u ^ 2 / (a ^ 2 + 1)) *
      cdf (gaussianReal 0 1) (-(ra * u)) = wa := rfl
  have hwb' : b / Real.sqrt (b ^ 2 + 1) * Real.exp (-2⁻¹ * u ^ 2 / (b ^ 2 + 1)) *
      (1 - cdf (gaussianReal 0 1) (-(rb * u))) = wb := rfl
  have hra2 : ra ^ 2 = a ^ 2 / (a ^ 2 + 1) := by
    dsimp only [ra]
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hrb2 : rb ^ 2 = b ^ 2 / (b ^ 2 + 1) := by
    dsimp only [rb]
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hL : a ^ 2 / (a ^ 2 + 1) * (1 - -(ra * u) *
        (gaussianPDFReal 0 1 (-(ra * u)) / cdf (gaussianReal 0 1) (-(ra * u))) -
        (gaussianPDFReal 0 1 (-(ra * u)) / cdf (gaussianReal 0 1) (-(ra * u))) ^ 2) +
      (-u / (a ^ 2 + 1) - a / Real.sqrt (a ^ 2 + 1) *
        (gaussianPDFReal 0 1 (-(ra * u)) / cdf (gaussianReal 0 1) (-(ra * u)))) ^ 2 =
      a ^ 2 / (a ^ 2 + 1) + u ^ 2 / (a ^ 2 + 1) ^ 2 +
        (a ^ 2 + 2) / (a ^ 2 + 1) * (ra * u) * millsL := by
    change a ^ 2 / (a ^ 2 + 1) * (1 - -(ra * u) * millsL - millsL ^ 2) +
      (-u / (a ^ 2 + 1) - ra * millsL) ^ 2 = _
    rw [sub_sq, mul_pow, hra2]
    field_simp
    ring
  have hR : b ^ 2 / (b ^ 2 + 1) * (1 + -(rb * u) *
        (gaussianPDFReal 0 1 (-(rb * u)) / (1 - cdf (gaussianReal 0 1) (-(rb * u)))) -
        (gaussianPDFReal 0 1 (-(rb * u)) / (1 - cdf (gaussianReal 0 1) (-(rb * u)))) ^ 2) +
      (-u / (b ^ 2 + 1) + b / Real.sqrt (b ^ 2 + 1) *
        (gaussianPDFReal 0 1 (-(rb * u)) / (1 - cdf (gaussianReal 0 1) (-(rb * u))))) ^ 2 =
      b ^ 2 / (b ^ 2 + 1) + u ^ 2 / (b ^ 2 + 1) ^ 2 -
        (b ^ 2 + 2) / (b ^ 2 + 1) * (rb * u) * millsR := by
    change b ^ 2 / (b ^ 2 + 1) * (1 + -(rb * u) * millsR - millsR ^ 2) +
      (-u / (b ^ 2 + 1) + rb * millsR) ^ 2 = _
    rw [add_sq, mul_pow, hrb2]
    field_simp
    ring
  rw [hwa', hwb', hL, hR]

/-- Dimensionless standardized asymmetric Gaussian information gain profile at standardized offset
`u = (xbar - γ) / (σ / Real.sqrt n)`. -/
noncomputable def standardizedAsymmInfoGain (a b u : ℝ) : ℝ :=
  asymmGaussianInfoGain u 1 0 1 a b

/-- Definitional unfolding of `standardizedAsymmInfoGain`. -/
theorem standardizedAsymmInfoGain_def (a b u : ℝ) :
    standardizedAsymmInfoGain a b u = asymmGaussianInfoGain u 1 0 1 a b := by rfl

/-- Closed-form expression for `standardizedAsymmInfoGain` for `0 < a` and `0 < b`. -/
theorem standardizedAsymmInfoGain_eq (a b u : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let ra : ℝ := a / Real.sqrt (a ^ 2 + 1)
    let rb : ℝ := b / Real.sqrt (b ^ 2 + 1)
    let wa : ℝ := ra * Real.exp (-2⁻¹ * u ^ 2 / (a ^ 2 + 1)) * cdf (gaussianReal 0 1) (-(ra * u))
    let wb : ℝ :=
      rb * Real.exp (-2⁻¹ * u ^ 2 / (b ^ 2 + 1)) * (1 - cdf (gaussianReal 0 1) (-(rb * u)))
    let millsL : ℝ := gaussianPDFReal 0 1 (-(ra * u)) / cdf (gaussianReal 0 1) (-(ra * u))
    let millsR : ℝ :=
      gaussianPDFReal 0 1 (-(rb * u)) / (1 - cdf (gaussianReal 0 1) (-(rb * u)))
    standardizedAsymmInfoGain a b u =
      2⁻¹ - 2⁻¹ * (a ^ 2 / (a ^ 2 + 1) + u ^ 2 / (a ^ 2 + 1) ^ 2 +
          (a ^ 2 + 2) / (a ^ 2 + 1) * (ra * u) * millsL) * (wa / (wa + wb)) -
        2⁻¹ * (b ^ 2 / (b ^ 2 + 1) + u ^ 2 / (b ^ 2 + 1) ^ 2 -
          (b ^ 2 + 2) / (b ^ 2 + 1) * (rb * u) * millsR) * (wb / (wa + wb)) := by
  rw [standardizedAsymmInfoGain_def]
  have h := asymmGaussianInfoGain_eq u zero_lt_one 0 zero_lt_one ha hb
  simpa only [sub_zero, Nat.cast_one, Real.sqrt_one, div_one] using h

/-- Dimensionless location-scale invariance: for all `0 < σ`, `0 < n`, `0 < a`, and `0 < b`,
`asymmGaussianInfoGain xbar σ γ n a b` depends on `(xbar, σ, γ, n)` solely through the
standardized offset `(xbar - γ) / (σ / Real.sqrt n)`. -/
theorem asymmGaussianInfoGain_eq_standardized (xbar : ℝ) {σ : ℝ} (hσ : 0 < σ) (γ : ℝ)
    {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    asymmGaussianInfoGain xbar σ γ n a b =
      standardizedAsymmInfoGain a b ((xbar - γ) / (σ / Real.sqrt n)) := by
  rw [asymmGaussianInfoGain_eq xbar hσ γ hn ha hb,
    standardizedAsymmInfoGain_eq a b ((xbar - γ) / (σ / Real.sqrt n)) ha hb]

/-- Invariance of target-maximality across `(σ, n, γ)`: global maximality of
`xbar ↦ asymmGaussianInfoGain xbar σ γ n a b` at `xbar = γ` is equivalent to global maximality of
the dimensionless profile `u ↦ standardizedAsymmInfoGain a b u` at `u = 0`. -/
theorem asymmGaussianInfoGain_le_target_iff_standardized
    {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) {n : ℕ} (hn : 0 < n)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ xbar : ℝ, asymmGaussianInfoGain xbar σ γ n a b ≤ asymmGaussianInfoGain γ σ γ n a b) ↔
      (∀ u : ℝ, standardizedAsymmInfoGain a b u ≤ standardizedAsymmInfoGain a b 0) := by
  have _hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hscale_ne : σ / Real.sqrt n ≠ 0 := by positivity
  have htarget : asymmGaussianInfoGain γ σ γ n a b = standardizedAsymmInfoGain a b 0 := by
    rw [asymmGaussianInfoGain_eq_standardized γ hσ γ hn ha hb, sub_self, zero_div]
  refine ⟨fun h u ↦ ?_, fun h xbar ↦ ?_⟩
  · have hx := h (γ + u * (σ / Real.sqrt n))
    rw [asymmGaussianInfoGain_eq_standardized _ hσ γ hn ha hb, htarget,
      add_sub_cancel_left, mul_div_cancel_right₀ u hscale_ne] at hx
    exact hx
  · rw [asymmGaussianInfoGain_eq_standardized xbar hσ γ hn ha hb, htarget]
    exact h ((xbar - γ) / (σ / Real.sqrt n))

/-- General standardization reduction to `N(0, 1)`: for arbitrary `va ≠ 0` and `vb ≠ 0`,
`weightedInfoGain` under `asymmGaussianWeight xbar (σ ^ 2 / n).toNNReal γ va vb` equals the
standardized gain under `asymmGaussianWeight 0 1 δ τa τb` with
`δ = (γ - xbar) / σ * Real.sqrt n`, `τa = n * va / σ ^ 2`, and `τb = n * vb / σ ^ 2`. -/
theorem weightedInfoGain_asymmGaussian_eq_unit
    (xbar : ℝ) {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) {n : ℕ} (hn : 0 < n)
    {va vb : ℝ≥0} (hva : va ≠ 0) (hvb : vb ≠ 0) :
    let δ : ℝ := (γ - xbar) / σ * Real.sqrt n
    let τa : ℝ≥0 := (n * (va : ℝ) / σ ^ 2).toNNReal
    let τb : ℝ≥0 := (n * (vb : ℝ) / σ ^ 2).toNNReal
    weightedInfoGain volume
        (asymmGaussianWeight xbar (σ ^ 2 / n).toNNReal γ va vb)
        (gaussianPDFReal xbar (σ ^ 2 / n).toNNReal) =
      weightedInfoGain volume (asymmGaussianWeight 0 1 δ τa τb) (gaussianPDFReal 0 1) := by
  intro δ τa τb
  have _hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have _hva' : (0 : ℝ) < va := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hva)
  have _hvb' : (0 : ℝ) < vb := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvb)
  have hv_pos : 0 < σ ^ 2 / (n : ℝ) := by positivity
  have hv_ne : (σ ^ 2 / (n : ℝ)).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
  have hτa_pos : 0 < (n : ℝ) * va / σ ^ 2 := by positivity
  have hτb_pos : 0 < (n : ℝ) * vb / σ ^ 2 := by positivity
  have hτa_ne : τa ≠ 0 := (Real.toNNReal_pos.mpr hτa_pos).ne'
  have hτb_ne : τb ≠ 0 := (Real.toNNReal_pos.mpr hτb_pos).ne'
  rw [weightedInfoGain_asymmGaussian_eq_dimensionless xbar hv_ne γ hva hvb,
    weightedInfoGain_asymmGaussian_eq_dimensionless 0 one_ne_zero δ hτa_ne hτb_ne]
  have hδ : (γ - xbar) / Real.sqrt ((σ ^ 2 / (n : ℝ)).toNNReal : ℝ) =
      (δ - 0) / Real.sqrt ((1 : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ hv_pos.le, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hσ.le,
      NNReal.coe_one, Real.sqrt_one, sub_zero, div_one]
    dsimp only [δ]
    field_simp
  have hta : (va : ℝ) / ((σ ^ 2 / (n : ℝ)).toNNReal : ℝ) = (τa : ℝ) / ((1 : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ hv_pos.le, NNReal.coe_one, div_one]
    dsimp only [τa]
    rw [Real.coe_toNNReal _ hτa_pos.le]
    field_simp
  have htb : (vb : ℝ) / ((σ ^ 2 / (n : ℝ)).toNNReal : ℝ) = (τb : ℝ) / ((1 : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ hv_pos.le, NNReal.coe_one, div_one]
    dsimp only [τb]
    rw [Real.coe_toNNReal _ hτb_pos.le]
    field_simp
  simp only [hδ, hta, htb]

/-- Shifted standardization reduction to `N(-δ, 1)` centered at `0`: for arbitrary `va ≠ 0` and
`vb ≠ 0`, `weightedInfoGain` under `asymmGaussianWeight xbar (σ ^ 2 / n).toNNReal γ va vb` equals
the shifted standardized gain under `asymmGaussianWeight (-δ) 1 0 τa τb`. -/
theorem weightedInfoGain_asymmGaussian_eq_unit_shift
    (xbar : ℝ) {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) {n : ℕ} (hn : 0 < n)
    {va vb : ℝ≥0} (hva : va ≠ 0) (hvb : vb ≠ 0) :
    let δ : ℝ := (γ - xbar) / σ * Real.sqrt n
    let τa : ℝ≥0 := (n * (va : ℝ) / σ ^ 2).toNNReal
    let τb : ℝ≥0 := (n * (vb : ℝ) / σ ^ 2).toNNReal
    weightedInfoGain volume
        (asymmGaussianWeight xbar (σ ^ 2 / n).toNNReal γ va vb)
        (gaussianPDFReal xbar (σ ^ 2 / n).toNNReal) =
      weightedInfoGain volume
        (asymmGaussianWeight (-δ) 1 0 τa τb) (gaussianPDFReal (-δ) 1) := by
  intro δ τa τb
  have _hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have _hva' : (0 : ℝ) < va := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hva)
  have _hvb' : (0 : ℝ) < vb := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvb)
  have hτa_pos : 0 < (n : ℝ) * va / σ ^ 2 := by positivity
  have hτb_pos : 0 < (n : ℝ) * vb / σ ^ 2 := by positivity
  have hτa_ne : τa ≠ 0 := (Real.toNNReal_pos.mpr hτa_pos).ne'
  have hτb_ne : τb ≠ 0 := (Real.toNNReal_pos.mpr hτb_pos).ne'
  rw [weightedInfoGain_asymmGaussian_eq_unit xbar hσ γ hn hva hvb,
    weightedInfoGain_asymmGaussian_eq_dimensionless 0 one_ne_zero δ hτa_ne hτb_ne,
    weightedInfoGain_asymmGaussian_eq_dimensionless (-δ) one_ne_zero 0 hτa_ne hτb_ne]
  simp only [sub_zero, zero_sub, neg_neg]

/-- Positive affine invariance under proportional variance-exponent-2 bandwidths: when
`va = ca * σ ^ 2 / n ^ κa` and `vb = cb * σ ^ 2 / n ^ κb` with `0 < ca`, `0 < cb`, and
arbitrary exponents `κa κb : ℝ`, `weightedInfoGain` is invariant under
`(xbar, γ, σ) ↦ (a * xbar + b, a * γ + b, a * σ)` for all `0 < a` and `b : ℝ`. -/
theorem weightedInfoGain_asymmGaussian_affine_invariant
    (xbar : ℝ) {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) {n : ℕ} (hn : 0 < n)
    {ca cb : ℝ} (hca : 0 < ca) (hcb : 0 < cb) (κa κb : ℝ)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    let xbar' : ℝ := a * xbar + b
    let γ' : ℝ := a * γ + b
    let σ' : ℝ := a * σ
    weightedInfoGain volume
        (asymmGaussianWeight xbar' (σ' ^ 2 / n).toNNReal γ'
          (ca * σ' ^ 2 / (n : ℝ) ^ κa).toNNReal (cb * σ' ^ 2 / (n : ℝ) ^ κb).toNNReal)
        (gaussianPDFReal xbar' (σ' ^ 2 / n).toNNReal) =
      weightedInfoGain volume
        (asymmGaussianWeight xbar (σ ^ 2 / n).toNNReal γ
          (ca * σ ^ 2 / (n : ℝ) ^ κa).toNNReal (cb * σ ^ 2 / (n : ℝ) ^ κb).toNNReal)
        (gaussianPDFReal xbar (σ ^ 2 / n).toNNReal) := by
  intro xbar' γ' σ'
  have _hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ' : 0 < σ' := by dsimp only [σ']; positivity
  have hva_pos : 0 < ca * σ ^ 2 / (n : ℝ) ^ κa := by positivity
  have hvb_pos : 0 < cb * σ ^ 2 / (n : ℝ) ^ κb := by positivity
  have hva'_pos : 0 < ca * σ' ^ 2 / (n : ℝ) ^ κa := by positivity
  have hvb'_pos : 0 < cb * σ' ^ 2 / (n : ℝ) ^ κb := by positivity
  have hva_ne : (ca * σ ^ 2 / (n : ℝ) ^ κa).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hva_pos).ne'
  have hvb_ne : (cb * σ ^ 2 / (n : ℝ) ^ κb).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hvb_pos).ne'
  have hva'_ne : (ca * σ' ^ 2 / (n : ℝ) ^ κa).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr hva'_pos).ne'
  have hvb'_ne : (cb * σ' ^ 2 / (n : ℝ) ^ κb).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr hvb'_pos).ne'
  rw [weightedInfoGain_asymmGaussian_eq_unit xbar' hσ' γ' hn hva'_ne hvb'_ne,
    weightedInfoGain_asymmGaussian_eq_unit xbar hσ γ hn hva_ne hvb_ne]
  have hδ : (γ' - xbar') / σ' * Real.sqrt n = (γ - xbar) / σ * Real.sqrt n := by
    dsimp only [xbar', γ', σ']
    field_simp
    ring
  have hτa : (n * ((ca * σ' ^ 2 / (n : ℝ) ^ κa).toNNReal : ℝ) / σ' ^ 2).toNNReal =
      (n * ((ca * σ ^ 2 / (n : ℝ) ^ κa).toNNReal : ℝ) / σ ^ 2).toNNReal := by
    rw [Real.coe_toNNReal _ hva'_pos.le, Real.coe_toNNReal _ hva_pos.le]
    congr 1
    dsimp only [σ']
    field_simp
  have hτb : (n * ((cb * σ' ^ 2 / (n : ℝ) ^ κb).toNNReal : ℝ) / σ' ^ 2).toNNReal =
      (n * ((cb * σ ^ 2 / (n : ℝ) ^ κb).toNNReal : ℝ) / σ ^ 2).toNNReal := by
    rw [Real.coe_toNNReal _ hvb'_pos.le, Real.coe_toNNReal _ hvb_pos.le]
    congr 1
    dsimp only [σ']
    field_simp
  rw [hδ, hτa, hτb]

/-- Exact rational non-symmetric benchmark via the `(3, 4, 5)` Pythagorean triple: at the target
`xbar = γ` with `a = 3 / 4` and `b = 4 / 3`, `asymmGaussianInfoGain γ σ γ n (3 / 4) (4 / 3)`
equals `6 / 25` for all `γ : ℝ`, `0 < σ`, and `0 < n`. -/
private theorem asymmGaussianInfoGain_pythagorean_witness
    (γ : ℝ) {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) :
    asymmGaussianInfoGain γ σ γ n (3 / 4) (4 / 3) = 6 / 25 := by
  rw [asymmGaussianInfoGain_eq γ hσ γ hn (by norm_num) (by norm_num)]
  have h1 : Real.sqrt ((3 / 4 : ℝ) ^ 2 + 1) = 5 / 4 := by
    rw [show (3 / 4 : ℝ) ^ 2 + 1 = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt ((4 / 3 : ℝ) ^ 2 + 1) = 5 / 3 := by
    rw [show (4 / 3 : ℝ) ^ 2 + 1 = (5 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [sub_self, h1, h2]
  norm_num

end AsymmetricInfoGain

end PaperLib.InformationTheory
