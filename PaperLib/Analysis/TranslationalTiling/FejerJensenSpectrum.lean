module

public import PaperLib.Analysis.TranslationalTiling.Periodicity
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Integral.Average

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Meromorphic.Divisor

/-!
# Fejér–Schwartz Kernel, Jensen Zero Bound, and Exponential-Sum Averages

Harmonic-analytic and complex-analytic building blocks for one-dimensional translational tilings:

1. **Positive band-limited Fejér–Schwartz kernel**: a Schwartz function
   `fejerSchwartzKernel : 𝓢(ℝ, ℂ)` satisfying `fejerSchwartzKernel 0 = 1`, real nonnegativity
   `(fejerSchwartzKernel x).im = 0` and `0 ≤ (fejerSchwartzKernel x).re`, and Fourier support
   `tsupport (𝓕 (fejerSchwartzKernel : ℝ → ℂ)) ⊆ Set.Ioo (-1 : ℝ) 1`, together with
   dilated kernels `fejerSchwartzKernelScaled a ha` with Fourier support in `(-a, a)`.
2. **Jensen linear bound on real Fourier zeros**: for compactly supported `φ ∈ L¹(ℝ)` with
   `∫ x, φ x ≠ 0`, the real zero set `{ξ : ℝ | |ξ| ≤ R ∧ 𝓕 φ ξ = 0}` is finite for
   all `R ≥ 1` with cardinality bounded linearly by `C * R`.
3. **Cesàro averages and mean-square Parseval identity for finite exponential sums**:
   convergence of symmetric averages `⨍ x in Set.Icc (-R) R, ...` of finite linear combinations
   of `Real.fourierChar (ξ * x)` and of their squared norms to `∑ ξ ∈ F, ‖c ξ‖ ^ 2`.

## Main declarations

* `MeasureTheory.fejerSchwartzKernel`,
  `MeasureTheory.fejerSchwartzKernel_zero`, `MeasureTheory.fejerSchwartzKernel_ne_zero`,
  `MeasureTheory.fejerSchwartzKernel_im`, `MeasureTheory.fejerSchwartzKernel_re_nonneg`,
  `MeasureTheory.tsupport_fourier_fejerSchwartzKernel_subset`,
  `MeasureTheory.fourier_fejerSchwartzKernel_eq_zero_of_notMem`
* `MeasureTheory.fejerSchwartzKernelScaled`,
  `MeasureTheory.fejerSchwartzKernelScaled_apply`, `MeasureTheory.fejerSchwartzKernelScaled_zero`,
  `MeasureTheory.fejerSchwartzKernelScaled_im`,
  `MeasureTheory.fejerSchwartzKernelScaled_re_nonneg`,
  `MeasureTheory.tsupport_fourier_fejerSchwartzKernelScaled_subset`
* `MeasureTheory.card_zeros_complexFourierIntegral_le`,
  `MeasureTheory.card_zeros_complexFourierIntegral_le_nonneg`,
  `MeasureTheory.card_zeros_indicator_Icc_zero_one`
* `MeasureTheory.tendsto_average_sum_fourierChar`,
  `MeasureTheory.tendsto_average_norm_sq_sum_fourierChar`,
  `MeasureTheory.tendsto_intervalAverage_sum_fourierChar`,
  `MeasureTheory.tendsto_intervalAverage_norm_sq_sum_fourierChar`
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Convolution FourierTransform SchwartzMap Topology

namespace MeasureTheory

/-! ### 1. Positive Band-Limited Fejér–Schwartz Kernel -/

section FejerKernel

private def fejerBumpRaw : ContDiffBump (0 : ℝ) :=
  ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩

private def fejerBumpHalf : 𝓢(ℝ, ℂ) :=
  (fejerBumpRaw.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp fejerBumpRaw.contDiff)

private lemma fejerBumpHalf_apply (ξ : ℝ) : fejerBumpHalf ξ = (fejerBumpRaw ξ : ℂ) := rfl

private def fejerBumpEven : 𝓢(ℝ, ℂ) :=
  fejerBumpHalf +
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ))
      fejerBumpHalf

private lemma fejerBumpEven_apply (ξ : ℝ) :
    fejerBumpEven ξ = ((fejerBumpRaw ξ + fejerBumpRaw (-ξ) : ℝ) : ℂ) := by
  simp [fejerBumpEven, fejerBumpHalf_apply]

private lemma fejerBumpEven_neg (ξ : ℝ) : fejerBumpEven (-ξ) = fejerBumpEven ξ := by
  simp only [fejerBumpEven_apply, neg_neg, add_comm]

private lemma fejerBumpEven_eq_zero_of_third_le {ξ : ℝ} (hξ : 1 / 3 ≤ |ξ|) :
    fejerBumpEven ξ = 0 := by
  have h1 : ξ ∉ Metric.ball (0 : ℝ) fejerBumpRaw.rOut := by
    simpa [fejerBumpRaw, Metric.mem_ball, Real.dist_eq] using hξ
  have h2 : -ξ ∉ Metric.ball (0 : ℝ) fejerBumpRaw.rOut := by
    simpa [fejerBumpRaw, Metric.mem_ball, Real.dist_eq, abs_neg] using hξ
  have hz1 : fejerBumpRaw ξ = 0 :=
    Function.notMem_support.mp (by rw [fejerBumpRaw.support_eq]; exact h1)
  have hz2 : fejerBumpRaw (-ξ) = 0 :=
    Function.notMem_support.mp (by rw [fejerBumpRaw.support_eq]; exact h2)
  rw [fejerBumpEven_apply, hz1, hz2, add_zero, Complex.ofReal_zero]

private def fejerPreKernel : 𝓢(ℝ, ℂ) :=
  𝓕⁻ (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) fejerBumpEven fejerBumpEven)

private lemma fourierInv_fejerBumpEven_im (x : ℝ) :
    (𝓕⁻ fejerBumpEven x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  have hconj : (starRingEnd ℂ) (∫ ξ : ℝ,
      Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) • fejerBumpEven ξ) =
      ∫ ξ : ℝ, (starRingEnd ℂ)
        (Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) • fejerBumpEven ξ) :=
    integral_conj.symm
  change (starRingEnd ℂ) (∫ ξ : ℝ, _) = ∫ ξ : ℝ, _
  rw [hconj]
  have hpt (ξ : ℝ) : (starRingEnd ℂ)
      (Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) • fejerBumpEven ξ) =
      Complex.exp (↑(2 * Real.pi * inner ℝ (-ξ) x) * Complex.I) • fejerBumpEven (-ξ) := by
    rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj]
    congr 1
    · congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Real.inner_apply]
      push_cast; ring
    · rw [fejerBumpEven_apply, Complex.conj_ofReal, ← fejerBumpEven_apply, fejerBumpEven_neg]
  simp_rw [hpt]
  exact integral_neg_eq_self
    (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) •
      fejerBumpEven ξ) volume

private lemma fejerPreKernel_eq_sq (x : ℝ) :
    fejerPreKernel x = (𝓕⁻ fejerBumpEven x) ^ 2 := by
  rw [fejerPreKernel, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    ← SchwartzMap.fourier_coe, SchwartzMap.fourier_convolution]
  simp only [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply', sq]
  rw [SchwartzMap.fourier_coe, ← Real.fourierInv_eq_fourier_neg,
    ← SchwartzMap.fourierInv_coe]

private lemma fejerPreKernel_im (x : ℝ) : (fejerPreKernel x).im = 0 := by
  rw [fejerPreKernel_eq_sq, sq, Complex.mul_im, fourierInv_fejerBumpEven_im x,
    mul_zero, zero_mul, add_zero]

private lemma fejerPreKernel_re_nonneg (x : ℝ) : 0 ≤ (fejerPreKernel x).re := by
  rw [fejerPreKernel_eq_sq, sq, Complex.mul_re, fourierInv_fejerBumpEven_im x,
    mul_zero, sub_zero]
  exact mul_self_nonneg _

private lemma fejerPreKernel_zero_re_pos : 0 < (fejerPreKernel 0).re := by
  rw [fejerPreKernel_eq_sq, sq, Complex.mul_re, fourierInv_fejerBumpEven_im 0,
    mul_zero, sub_zero]
  suffices hne : (𝓕⁻ fejerBumpEven 0).re ≠ 0 from mul_self_pos.mpr hne
  have hint : Integrable (fun ξ : ℝ ↦ fejerBumpRaw ξ + fejerBumpRaw (-ξ)) volume :=
    (fejerBumpRaw.continuous.integrable_of_hasCompactSupport
      fejerBumpRaw.hasCompactSupport).add
      ((fejerBumpRaw.continuous.comp continuous_neg).integrable_of_hasCompactSupport
        (fejerBumpRaw.hasCompactSupport.comp_homeomorph (Homeomorph.neg ℝ)))
  have hval : 𝓕⁻ fejerBumpEven 0 =
      ((∫ ξ : ℝ, fejerBumpRaw ξ + fejerBumpRaw (-ξ) : ℝ) : ℂ) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_smul]
    rw [show (∫ v : ℝ, fejerBumpEven v) =
        ∫ ξ : ℝ, Complex.ofRealCLM (fejerBumpRaw ξ + fejerBumpRaw (-ξ)) from
      integral_congr_ae (ae_of_all _ fun ξ ↦ fejerBumpEven_apply ξ),
      Complex.ofRealCLM.integral_comp_comm hint]
    rfl
  rw [hval, Complex.ofReal_re]
  have hcont : Continuous (fun ξ : ℝ ↦ fejerBumpRaw ξ + fejerBumpRaw (-ξ)) :=
    fejerBumpRaw.continuous.add (fejerBumpRaw.continuous.comp continuous_neg)
  have hnonneg : 0 ≤ fun ξ : ℝ ↦ fejerBumpRaw ξ + fejerBumpRaw (-ξ) := fun ξ ↦
    add_nonneg fejerBumpRaw.nonneg fejerBumpRaw.nonneg
  have h0_pos : 0 < fejerBumpRaw 0 + fejerBumpRaw (-0) := by
    have h1 : fejerBumpRaw 0 = 1 := fejerBumpRaw.one_of_mem_closedBall (by simp [fejerBumpRaw])
    rw [neg_zero, h1]; norm_num
  exact (integral_pos_iff_support_of_nonneg hnonneg hint).mpr
    (IsOpen.measure_pos volume hcont.isOpen_support ⟨0, h0_pos.ne'⟩) |>.ne'

/-- A nonnegative, real-valued Schwartz kernel on `ℝ` normalized by `fejerSchwartzKernel 0 = 1`
whose Fourier transform is compactly supported inside `(-1, 1)`. -/
def fejerSchwartzKernel : 𝓢(ℝ, ℂ) :=
  ((((fejerPreKernel 0).re)⁻¹ : ℝ) : ℂ) • fejerPreKernel

@[simp]
theorem fejerSchwartzKernel_zero : fejerSchwartzKernel 0 = 1 := by
  rw [fejerSchwartzKernel, smul_apply, smul_eq_mul]
  have h0 : fejerPreKernel 0 = ((fejerPreKernel 0).re : ℂ) :=
    Complex.ext rfl (fejerPreKernel_im 0)
  conv_lhs => rhs; rw [h0]
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ fejerPreKernel_zero_re_pos.ne', Complex.ofReal_one]

/-- Non-vanishing witness for `MeasureTheory.fejerSchwartzKernel`. -/
theorem fejerSchwartzKernel_ne_zero : fejerSchwartzKernel 0 ≠ 0 := by
  simp

/-- `fejerSchwartzKernel` takes purely real values everywhere on `ℝ`. -/
theorem fejerSchwartzKernel_im (x : ℝ) : (fejerSchwartzKernel x).im = 0 := by
  rw [fejerSchwartzKernel, smul_apply, smul_eq_mul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, fejerPreKernel_im x, mul_zero]

/-- `fejerSchwartzKernel` has nonnegative real part everywhere on `ℝ`. -/
theorem fejerSchwartzKernel_re_nonneg (x : ℝ) : 0 ≤ (fejerSchwartzKernel x).re := by
  rw [fejerSchwartzKernel, smul_apply, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (inv_nonneg.mpr fejerPreKernel_zero_re_pos.le) (fejerPreKernel_re_nonneg x)

private lemma tsupport_fourier_fejerSchwartzKernel_subset_Icc :
    tsupport (𝓕 (fejerSchwartzKernel : ℝ → ℂ)) ⊆ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
  have hfour : (𝓕 (fejerSchwartzKernel : ℝ → ℂ)) =
      fun ξ : ℝ ↦ ((((fejerPreKernel 0).re)⁻¹ : ℝ) : ℂ) *
        (fejerBumpEven ⋆[ContinuousLinearMap.mul ℂ ℂ] fejerBumpEven) ξ := by
    ext ξ
    rw [← SchwartzMap.fourier_coe, fejerSchwartzKernel, FourierTransform.fourier_smul,
      smul_apply, smul_eq_mul, fejerPreKernel,
      FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.convolution_apply]
  rw [hfour]
  have hsupp : Function.support (fun ξ : ℝ ↦ ((((fejerPreKernel 0).re)⁻¹ : ℝ) : ℂ) *
      (fejerBumpEven ⋆[ContinuousLinearMap.mul ℂ ℂ] fejerBumpEven) ξ) ⊆
      Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
    intro ξ hξ
    by_contra hnot
    apply hξ
    have hge : 3 / 4 < |ξ| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have hint_zero : (fejerBumpEven ⋆[ContinuousLinearMap.mul ℂ ℂ] fejerBumpEven) ξ = 0 := by
      change (∫ y : ℝ, fejerBumpEven y * fejerBumpEven (ξ - y)) = 0
      refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : 1 / 3 ≤ |y|
      · simp [fejerBumpEven_eq_zero_of_third_le hy]
      · push Not at hy
        have hxy : 1 / 3 ≤ |ξ - y| := by
          have htri : |ξ| ≤ |y| + |ξ - y| := by
            simpa [add_sub_cancel] using abs_add_le y (ξ - y)
          linarith
        simp [fejerBumpEven_eq_zero_of_third_le hxy]
    simp [hint_zero]
  exact closure_minimal hsupp isClosed_Icc

/-- The Fourier transform of `fejerSchwartzKernel` has topological support inside `(-1, 1)`. -/
theorem tsupport_fourier_fejerSchwartzKernel_subset :
    tsupport (𝓕 (fejerSchwartzKernel : ℝ → ℂ)) ⊆ Set.Ioo (-1 : ℝ) 1 :=
  tsupport_fourier_fejerSchwartzKernel_subset_Icc.trans
    (Set.Icc_subset_Ioo (by norm_num) (by norm_num))

/-- Outside `(-1, 1)`, the Fourier transform of `fejerSchwartzKernel` vanishes identically. -/
theorem fourier_fejerSchwartzKernel_eq_zero_of_notMem {ξ : ℝ}
    (hξ : ξ ∉ Set.Ioo (-1 : ℝ) 1) :
    𝓕 (fejerSchwartzKernel : ℝ → ℂ) ξ = 0 :=
  image_eq_zero_of_notMem_tsupport
    (fun hmem ↦ hξ (tsupport_fourier_fejerSchwartzKernel_subset hmem))

private def scaleCLE (a : ℝ) (ha : a ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toFun x := a * x
  map_add' x y := mul_add a x y
  map_smul' r x := by simp only [smul_eq_mul, RingHom.id_apply]; ring
  invFun x := a⁻¹ * x
  left_inv x := by simp [ha]
  right_inv x := by simp [ha]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

/-- Rescaled Fejér–Schwartz kernel `x ↦ fejerSchwartzKernel (a * x)` for `a > 0`, whose
Fourier transform is supported in `(-a, a)`. -/
def fejerSchwartzKernelScaled (a : ℝ) (ha : 0 < a) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE a ha.ne') fejerSchwartzKernel

/-- Evaluating the rescaled Fejér–Schwartz kernel at `x` gives `fejerSchwartzKernel (a * x)`. -/
@[simp]
theorem fejerSchwartzKernelScaled_apply (a : ℝ) (ha : 0 < a) (x : ℝ) :
    fejerSchwartzKernelScaled a ha x = fejerSchwartzKernel (a * x) := by
  rw [fejerSchwartzKernelScaled]
  exact congrFun
    (SchwartzMap.compCLMOfContinuousLinearEquiv_apply ℂ (scaleCLE a ha.ne') fejerSchwartzKernel)
    x

/-- The rescaled Fejér–Schwartz kernel evaluates to `1` at `0`. -/
theorem fejerSchwartzKernelScaled_zero (a : ℝ) (ha : 0 < a) :
    fejerSchwartzKernelScaled a ha 0 = 1 := by
  simp

/-- `fejerSchwartzKernelScaled a ha` takes purely real values everywhere on `ℝ`. -/
theorem fejerSchwartzKernelScaled_im (a : ℝ) (ha : 0 < a) (x : ℝ) :
    (fejerSchwartzKernelScaled a ha x).im = 0 := by
  rw [fejerSchwartzKernelScaled_apply]
  exact fejerSchwartzKernel_im (a * x)

/-- `fejerSchwartzKernelScaled a ha` has nonnegative real part everywhere on `ℝ`. -/
theorem fejerSchwartzKernelScaled_re_nonneg (a : ℝ) (ha : 0 < a) (x : ℝ) :
    0 ≤ (fejerSchwartzKernelScaled a ha x).re := by
  rw [fejerSchwartzKernelScaled_apply]
  exact fejerSchwartzKernel_re_nonneg (a * x)

/-- The Fourier transform of `fejerSchwartzKernelScaled a ha` has topological support in
`(-a, a)`. -/
theorem tsupport_fourier_fejerSchwartzKernelScaled_subset (a : ℝ) (ha : 0 < a) :
    tsupport (𝓕 (fejerSchwartzKernelScaled a ha : ℝ → ℂ)) ⊆ Set.Ioo (-a) a := by
  have hfour (ξ : ℝ) :
      𝓕 (fejerSchwartzKernelScaled a ha : ℝ → ℂ) ξ =
        (a⁻¹ : ℂ) * 𝓕 (fejerSchwartzKernel : ℝ → ℂ) (ξ / a) := by
    rw [Real.fourier_eq']
    have hfun : (fun x : ℝ ↦ Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I) •
        fejerSchwartzKernelScaled a ha x) =
        fun x : ℝ ↦ Complex.exp (↑(-2 * Real.pi * inner ℝ (a * x) (ξ / a)) * Complex.I) •
          fejerSchwartzKernel (a * x) := by
      ext x
      simp only [fejerSchwartzKernelScaled_apply, Real.inner_apply, smul_eq_mul]
      have harg : (a * x) * (ξ / a) = x * ξ := by field_simp [ha.ne']
      rw [harg]
    rw [hfun, Measure.integral_comp_mul_left
      (g := fun u : ℝ ↦ Complex.exp (↑(-2 * Real.pi * inner ℝ u (ξ / a)) * Complex.I) •
        fejerSchwartzKernel u) a, abs_inv, abs_of_pos ha, real_smul, Complex.ofReal_inv,
      ← Real.fourier_eq' (fejerSchwartzKernel : ℝ → ℂ) (ξ / a)]
  have hsupp : Function.support (𝓕 (fejerSchwartzKernelScaled a ha : ℝ → ℂ)) ⊆
      Set.Icc (-(3 / 4 * a)) (3 / 4 * a) := by
    intro ξ hξ
    by_contra hnot
    apply hξ
    rw [hfour]
    have hnot_div : ξ / a ∉ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · left; rw [div_lt_iff₀ ha]; linarith
      · right; rw [lt_div_iff₀ ha]; linarith
    have hz : 𝓕 (fejerSchwartzKernel : ℝ → ℂ) (ξ / a) = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun hmem ↦ hnot_div (tsupport_fourier_fejerSchwartzKernel_subset_Icc hmem))
    rw [hz, mul_zero]
  refine (closure_minimal hsupp isClosed_Icc).trans ?_
  intro ξ hξ
  exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩

end FejerKernel

/-! ### 2. Jensen Linear Bound on Real Fourier Zeros -/

section JensenZeroBound

private lemma complexFourierIntegral_zero (φ : ℝ → ℂ) :
    complexFourierIntegral φ 0 = ∫ x : ℝ, φ x := by
  simp [complexFourierIntegral_apply]

private lemma norm_complexFourierIntegral_le_of_support_subset {φ : ℝ → ℂ}
    (hφ : Integrable φ volume) {K : ℝ} (hK : 0 ≤ K)
    (hφ_out : ∀ x : ℝ, K < |x| → φ x = 0) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖complexFourierIntegral φ z‖ ≤
      (∫ x : ℝ, ‖φ x‖) * Real.exp (2 * Real.pi * K * R) := by
  rw [complexFourierIntegral_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt_bd (x : ℝ) :
      ‖Complex.exp (-2 * Real.pi * Complex.I * z * (x : ℂ)) * φ x‖ ≤
        Real.exp (2 * Real.pi * K * R) * ‖φ x‖ := by
    rw [norm_mul]
    by_cases hx : |x| ≤ K
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      rw [show (-2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ)).re = 2 * Real.pi * z.im * x by
        simp [Complex.mul_re, Complex.mul_im]]
      calc 2 * Real.pi * z.im * x ≤ |2 * Real.pi * z.im * x| := le_abs_self _
        _ = 2 * Real.pi * |x| * |z.im| := by
            rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]; ring
        _ ≤ 2 * Real.pi * K * R := by
            gcongr; exact (Complex.abs_im_le_norm z).trans hz
    · push Not at hx; simp [hφ_out x hx]
  have hint_integrand :
      Integrable (fun x : ℝ ↦
          ‖Complex.exp (-2 * Real.pi * Complex.I * z * (x : ℂ)) * φ x‖)
        volume := by
    refine (hφ.norm.const_mul (Real.exp (2 * Real.pi * K * R))).mono' ?_
      (ae_of_all _ fun x ↦ ?_)
    · exact ((Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal)).aestronglyMeasurable.mul hφ.aestronglyMeasurable).norm
    · rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_bd x
  calc (∫ x : ℝ, ‖Complex.exp (-2 * Real.pi * Complex.I * z * (x : ℂ)) * φ x‖)
      ≤ ∫ x : ℝ, Real.exp (2 * Real.pi * K * R) * ‖φ x‖ :=
        integral_mono hint_integrand (hφ.norm.const_mul _) hpt_bd
    _ = (∫ x : ℝ, ‖φ x‖) * Real.exp (2 * Real.pi * K * R) := by
        rw [integral_const_mul, mul_comm]

/-- **Jensen linear bound on real Fourier zeros.**
If `φ : ℝ → ℂ` is integrable with compact support and `∫ x, φ x ≠ 0`, then for every
`R ≥ 1`, the set `{ξ : ℝ | |ξ| ≤ R ∧ 𝓕 φ ξ = 0}` is finite and has cardinality at
most `C * R` for a constant `C ≥ 0` independent of `R`. -/
theorem card_zeros_complexFourierIntegral_le {φ : ℝ → ℂ} (hφ : Integrable φ volume)
    (hsupp : HasCompactSupport φ) (hint : (∫ x : ℝ, φ x) ≠ 0) :
    ∃ C ≥ 0, ∀ R : ℝ, 1 ≤ R →
      {ξ : ℝ | |ξ| ≤ R ∧ 𝓕 φ ξ = 0}.Finite ∧
        ({ξ : ℝ | |ξ| ≤ R ∧ 𝓕 φ ξ = 0}.ncard : ℝ) ≤ C * R := by
  classical
  obtain ⟨K₀, hK₀_sub⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    hsupp.isCompact.isBounded
  set K : ℝ := max K₀ 0
  have hK : 0 ≤ K := le_max_right K₀ 0
  have hφ_out (x : ℝ) (hx : K < |x|) : φ x = 0 := Function.notMem_support.mp fun hmem ↦ by
    have hcb := hK₀_sub (subset_tsupport φ hmem)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hcb
    linarith [le_max_left K₀ 0]
  set F : ℂ → ℂ := complexFourierIntegral φ
  have hF_ana : AnalyticOnNhd ℂ F Set.univ := analyticOnNhd_complexFourierIntegral hφ hsupp
  have hF0 : F 0 ≠ 0 := by rwa [show F 0 = ∫ x : ℝ, φ x from complexFourierIntegral_zero φ]
  set I₁ : ℝ := ∫ x : ℝ, ‖φ x‖
  set M₀ : ℝ := max I₁ 1
  have hM₀_ge : 1 ≤ M₀ := le_max_right I₁ 1
  have hF0_le_M₀ : ‖F 0‖ ≤ M₀ := by
    calc ‖F 0‖ = ‖∫ x : ℝ, φ x‖ := by dsimp only [F]; rw [complexFourierIntegral_zero]
      _ ≤ ∫ x : ℝ, ‖φ x‖ := norm_integral_le_integral_norm φ
      _ ≤ M₀ := le_max_left I₁ 1
  have hlog_M₀_nonneg : 0 ≤ Real.log (M₀ / ‖F 0‖) :=
    Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hF0)).mpr hF0_le_M₀)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := (Real.log (M₀ / ‖F 0‖) + 4 * Real.pi * K) / Real.log 2
  refine ⟨C, by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  set Z : Set ℝ := {ξ : ℝ | |ξ| ≤ R ∧ 𝓕 φ ξ = 0}
  let U : Set ℂ := Metric.closedBall (0 : ℂ) |R|
  have hU_ana : AnalyticOnNhd ℂ F U := hF_ana.mono (Set.subset_univ _)
  let D := MeromorphicOn.divisor F U
  have hD_fin : D.support.Finite := D.finiteSupport (isCompact_closedBall 0 |R|)
  have hmem_D (ξ : ℝ) (hξ : ξ ∈ Z) : (1 : ℤ) ≤ D (ξ : ℂ) := by
    have hξU : (ξ : ℂ) ∈ U := by
      simp only [U, Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR_pos]
      exact hξ.1
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hU_ana hξU]
    have hord_ne_top : analyticOrderAt F (ξ : ℂ) ≠ ⊤ := by
      intro htop
      have hev : F =ᶠ[𝓝 (ξ : ℂ)] 0 := analyticOrderAt_eq_top.mp htop
      exact hF0 (hF_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ (ξ : ℂ)) hev (Set.mem_univ (0 : ℂ)))
    have hord_ne_zero : analyticOrderAt F (ξ : ℂ) ≠ 0 :=
      (hF_ana (ξ : ℂ) (Set.mem_univ _)).analyticOrderAt_ne_zero.mpr
        ((complexFourierIntegral_ofReal φ ξ).trans hξ.2)
    lift analyticOrderAt F (ξ : ℂ) to ℕ using hord_ne_top with n hn
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hord_ne_zero
    simp only [ENat.map_natCast, WithTop.untop₀_coe, Nat.one_le_cast]
    omega
  have hZ_sub : Complex.ofReal '' Z ⊆ D.support := by
    rintro _ ⟨ξ, hξ, rfl⟩
    rw [Function.mem_support]
    have h1 := hmem_D ξ hξ
    omega
  have hZ_fin : Z.Finite :=
    (hD_fin.subset hZ_sub).of_finite_image Complex.ofReal_injective.injOn
  refine ⟨hZ_fin, ?_⟩
  have hcard_le : (Z.ncard : ℝ) ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by
    have hsub_fin : hZ_fin.toFinset.image Complex.ofReal ⊆ hD_fin.toFinset := by
      intro u hu
      rw [Finset.mem_image] at hu
      obtain ⟨ξ, hξ, rfl⟩ := hu
      rw [Set.Finite.mem_toFinset]
      exact hZ_sub ⟨ξ, hZ_fin.mem_toFinset.mp hξ, rfl⟩
    have hsum_int : (Z.ncard : ℤ) ≤ ∑ᶠ u, D u := by
      calc (Z.ncard : ℤ)
          = (hZ_fin.toFinset.card : ℤ) := by
              rw [Set.ncard_eq_toFinset_card Z hZ_fin]
        _ = ((hZ_fin.toFinset.image Complex.ofReal).card : ℤ) := by
              rw [Finset.card_image_of_injective _ Complex.ofReal_injective]
        _ = ∑ _ ∈ hZ_fin.toFinset.image Complex.ofReal, (1 : ℤ) := by simp
        _ ≤ ∑ u ∈ hZ_fin.toFinset.image Complex.ofReal, D u := by
              refine Finset.sum_le_sum fun u hu ↦ ?_
              obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hu
              exact hmem_D ξ (hZ_fin.mem_toFinset.mp hξ)
        _ ≤ ∑ u ∈ hD_fin.toFinset, D u := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun u _ _ ↦ ?_
              exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg hU_ana u
        _ = ∑ᶠ u, D u := by
              rw [finsum_eq_sum_of_support_subset _ (fun u hu ↦ hD_fin.mem_toFinset.mpr hu)]
    exact_mod_cast hsum_int
  set M : ℝ := M₀ * Real.exp (4 * Real.pi * K * R)
  have hM_ge : 1 ≤ M := by
    refine one_le_mul_of_one_le_of_one_le hM₀_ge ?_
    exact Real.one_le_exp (by positivity)
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) |2 * R|, ‖F z‖ ≤ M := by
    intro z hz
    have hz_norm : ‖z‖ ≤ 2 * R := by
      rw [Metric.mem_sphere, dist_zero_right, abs_of_pos (by positivity : 0 < 2 * R)] at hz
      exact hz.le
    calc ‖F z‖ ≤ I₁ * Real.exp (2 * Real.pi * K * (2 * R)) := by
          refine norm_complexFourierIntegral_le_of_support_subset hφ hK ?_ hz_norm
          exact hφ_out
      _ ≤ M₀ * Real.exp (4 * Real.pi * K * R) := by
          rw [show 2 * Real.pi * K * (2 * R) = 4 * Real.pi * K * R by ring]
          exact mul_le_mul_of_nonneg_right (le_max_left I₁ 1) (Real.exp_pos _).le
  have hjensen := AnalyticOnNhd.sum_divisor_le (c := (0 : ℂ)) (r := R) (R := 2 * R) (M := M)
    (by simp [hR_pos.ne'])
    (by rw [abs_of_pos hR_pos, abs_of_pos (by positivity : 0 < 2 * R)]; linarith)
    hM_ge (hF_ana.mono (Set.subset_univ _)) hF0 hbound
  have hlog_eq : Real.log (M / ‖F 0‖) / Real.log ((2 * R) / R) =
      (Real.log (M₀ / ‖F 0‖) + 4 * Real.pi * K * R) / Real.log 2 := by
    have hdiv_r : (2 * R) / R = 2 := by field_simp [hR_pos.ne']
    rw [hdiv_r, show M / ‖F 0‖ = (M₀ / ‖F 0‖) * Real.exp (4 * Real.pi * K * R) by
        dsimp [M]; ring,
      Real.log_mul (div_pos (by linarith) (norm_pos_iff.mpr hF0)).ne' (Real.exp_pos _).ne',
      Real.log_exp]
  refine hcard_le.trans (hjensen.trans ?_)
  rw [hlog_eq]
  have hmul : Real.log (M₀ / ‖F 0‖) + 4 * Real.pi * K * R ≤
      (Real.log (M₀ / ‖F 0‖) + 4 * Real.pi * K) * R := by
    have : Real.log (M₀ / ‖F 0‖) ≤ Real.log (M₀ / ‖F 0‖) * R :=
      le_mul_of_one_le_right hlog_M₀_nonneg hR
    linarith
  exact div_le_div_of_nonneg_right hmul hlog2_pos.le |>.trans_eq (by ring)

/-- Affine version of `card_zeros_complexFourierIntegral_le` valid for all `R ≥ 0`. -/
theorem card_zeros_complexFourierIntegral_le_nonneg {φ : ℝ → ℂ} (hφ : Integrable φ volume)
    (hsupp : HasCompactSupport φ) (hint : (∫ x : ℝ, φ x) ≠ 0) :
    ∃ C ≥ 0, ∀ R : ℝ, 0 ≤ R →
      {ξ : ℝ | |ξ| ≤ R ∧ 𝓕 φ ξ = 0}.Finite ∧
        ({ξ : ℝ | |ξ| ≤ R ∧ 𝓕 φ ξ = 0}.ncard : ℝ) ≤ C * R + C := by
  obtain ⟨C, hC, hbd⟩ := card_zeros_complexFourierIntegral_le hφ hsupp hint
  refine ⟨C, hC, fun R hR ↦ ?_⟩
  by_cases h1 : 1 ≤ R
  · obtain ⟨hfin, hle⟩ := hbd R h1
    exact ⟨hfin, hle.trans (le_add_of_nonneg_right hC)⟩
  · push Not at h1
    obtain ⟨hfin1, hle1⟩ := hbd 1 le_rfl
    have hsub :
        {ξ : ℝ | |ξ| ≤ R ∧ 𝓕 φ ξ = 0} ⊆ {ξ : ℝ | |ξ| ≤ 1 ∧ 𝓕 φ ξ = 0} :=
      fun ξ hξ ↦ ⟨hξ.1.trans h1.le, hξ.2⟩
    refine ⟨hfin1.subset hsub, ?_⟩
    have hnc : ({ξ : ℝ | |ξ| ≤ R ∧ 𝓕 φ ξ = 0}.ncard : ℝ) ≤
        ({ξ : ℝ | |ξ| ≤ 1 ∧ 𝓕 φ ξ = 0}.ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin1)
    linarith [mul_nonneg hC hR]

/-- Active witness for `card_zeros_complexFourierIntegral_le` on `Icc 0 1`. -/
theorem card_zeros_indicator_Icc_zero_one :
    ∃ C ≥ 0, ∀ R : ℝ, 1 ≤ R →
      {ξ : ℝ | |ξ| ≤ R ∧
          𝓕 (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) ξ = 0}.Finite ∧
        ({ξ : ℝ | |ξ| ≤ R ∧
          𝓕 (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) ξ = 0}.ncard : ℝ) ≤
          C * R := by
  have hint_on : IntegrableOn (fun _ : ℝ ↦ (1 : ℂ)) (Set.Icc 0 1) volume :=
    integrableOn_const (by simp : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤)
  refine card_zeros_complexFourierIntegral_le
    (hint_on.integrable_indicator measurableSet_Icc)
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (Set.support_indicator_subset)) ?_
  rw [integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]
  exact one_ne_zero

end JensenZeroBound

/-! ### 3. Cesàro Averages and Mean-Square Parseval for Finite Exponential Sums -/

section ExponentialAverages

private lemma continuous_fourierChar_coe (ξ : ℝ) :
    Continuous (fun x : ℝ ↦ (Real.fourierChar (ξ * x) : ℂ)) := by
  have hfun : (fun x : ℝ ↦ (Real.fourierChar (ξ * x) : ℂ)) =
      fun x : ℝ ↦ Complex.exp (↑(2 * Real.pi * (ξ * x)) * Complex.I) := by
    ext x; exact Real.fourierChar_apply (ξ * x)
  rw [hfun]
  fun_prop

private lemma norm_intervalIntegral_fourierChar_le {ξ : ℝ} (hξ : ξ ≠ 0) (a b : ℝ) :
    ‖∫ x in a..b, (Real.fourierChar (ξ * x) : ℂ)‖ ≤ 1 / (Real.pi * |ξ|) := by
  let k : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)
  have hk : k ≠ 0 := by
    simp only [k, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
      Real.pi_ne_zero, Complex.I_ne_zero, hξ, or_self, not_false_eq_true]
  let G : ℝ → ℂ := fun x ↦ k⁻¹ * Complex.exp (k * (x : ℂ))
  have hderiv (x : ℝ) (_ : x ∈ Set.uIcc a b) :
      HasDerivAt G (Real.fourierChar (ξ * x) : ℂ) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ k * (t : ℂ)) k x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul k
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (k * (t : ℂ)))
        (Complex.exp (k * (x : ℂ)) * k) x := hlin.cexp
    refine (hexp.const_mul k⁻¹).congr_deriv ?_
    rw [Real.fourierChar_apply, show k⁻¹ * (Complex.exp (k * (x : ℂ)) * k) =
        Complex.exp (k * (x : ℂ)) from by
      rw [mul_comm k⁻¹ _, mul_assoc, mul_inv_cancel₀ hk, mul_one]]
    congr 1; simp only [k]; push_cast; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ (Real.fourierChar (ξ * x) : ℂ)) volume a b :=
    (continuous_fourierChar_coe ξ).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hnorm_exp (t : ℝ) : ‖Complex.exp (k * (t : ℂ))‖ = 1 := by
    rw [show k * (t : ℂ) = ↑(2 * Real.pi * (ξ * t)) * Complex.I by simp [k]; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnorm_k : ‖k‖ = 2 * Real.pi * |ξ| := by
    simp [k, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_assoc]
  calc ‖G b - G a‖ ≤ ‖G b‖ + ‖G a‖ := norm_sub_le _ _
    _ = ‖k‖⁻¹ + ‖k‖⁻¹ := by simp [G, hnorm_exp]
    _ = 1 / (Real.pi * |ξ|) := by rw [hnorm_k]; ring

private lemma tendsto_intervalAverage_fourierChar {a b : ℝ → ℝ}
    (hle : ∀ᶠ R in atTop, a R ≤ b R)
    (hdiff : Tendsto (fun R : ℝ ↦ b R - a R) atTop atTop) (ξ : ℝ) :
    Tendsto (fun R : ℝ ↦ ((b R - a R)⁻¹ : ℂ) *
        ∫ x in a R..b R, (Real.fourierChar (ξ * x) : ℂ))
      atTop (nhds (if ξ = 0 then (1 : ℂ) else 0)) := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hle, hdiff.eventually (eventually_gt_atTop (0 : ℝ))] with R _ hpos
    have hfun :
        (fun x : ℝ ↦ (Real.fourierChar ((0 : ℝ) * x) : ℂ)) = fun _ ↦ (1 : ℂ) := by
      ext x; rw [zero_mul, Real.fourierChar_apply]; simp
    rw [hfun, intervalIntegral.integral_const, Complex.real_smul, mul_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hξ]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := 1 / (Real.pi * |ξ|))).div_atTop hdiff)
    filter_upwards [hle, hdiff.eventually (eventually_gt_atTop (0 : ℝ))] with R _ hpos
    rw [norm_mul, norm_inv, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_intervalIntegral_fourierChar_le hξ (a R) (b R))
      hpos.le

private lemma tendsto_intervalAverage_sum_fourierChar_gen {a b : ℝ → ℝ}
    (hle : ∀ᶠ R in atTop, a R ≤ b R)
    (hdiff : Tendsto (fun R : ℝ ↦ b R - a R) atTop atTop) (F : Finset ℝ) (c : ℝ → ℂ) :
    Tendsto (fun R : ℝ ↦ ((b R - a R)⁻¹ : ℂ) *
        ∫ x in a R..b R, ∑ ξ ∈ F, c ξ * (Real.fourierChar (ξ * x) : ℂ))
      atTop (nhds (if (0 : ℝ) ∈ F then c 0 else 0)) := by
  have hint (R : ℝ) (ξ : ℝ) :
      IntervalIntegrable (fun x : ℝ ↦ c ξ * (Real.fourierChar (ξ * x) : ℂ)) volume
        (a R) (b R) :=
    (continuous_const.mul (continuous_fourierChar_coe ξ)).intervalIntegrable (a R) (b R)
  have hfun (R : ℝ) :
      ((b R - a R)⁻¹ : ℂ) *
          ∫ x in a R..b R, ∑ ξ ∈ F, c ξ * (Real.fourierChar (ξ * x) : ℂ) =
        ∑ ξ ∈ F, c ξ * (((b R - a R)⁻¹ : ℂ) *
          ∫ x in a R..b R, (Real.fourierChar (ξ * x) : ℂ)) := by
    rw [intervalIntegral.integral_finsetSum fun ξ _ ↦ hint R ξ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]; ring
  simp_rw [hfun]
  have hsum_lim :
      (∑ ξ ∈ F, c ξ * (if ξ = 0 then (1 : ℂ) else 0)) =
        if (0 : ℝ) ∈ F then c 0 else 0 := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  rw [← hsum_lim]
  exact tendsto_finsetSum F fun ξ _ ↦
    tendsto_const_nhds.mul (tendsto_intervalAverage_fourierChar hle hdiff ξ)

private lemma setAverage_Icc_eq_intervalAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {R : ℝ} (hR : 0 < R) :
    ⨍ x in Set.Icc (-R) R, f x = ((2 * R)⁻¹ : ℝ) • ∫ x in (-R)..R, f x := by
  rw [setAverage_eq, Real.volume_real_Icc_of_le (by linarith),
    show R - -R = 2 * R by ring, intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc]

/-- **Cesàro average of a finite exponential sum.**
The symmetric average over `[-R, R]` of `∑ ξ ∈ F, c ξ * (Real.fourierChar (ξ * x) : ℂ)`
converges as `R → ∞` to `c 0` if `0 ∈ F` and to `0` otherwise. -/
theorem tendsto_average_sum_fourierChar (F : Finset ℝ) (c : ℝ → ℂ) :
    Tendsto (fun R : ℝ ↦ ⨍ x in Set.Icc (-R) R,
        ∑ ξ ∈ F, c ξ * (Real.fourierChar (ξ * x) : ℂ))
      atTop (nhds (if (0 : ℝ) ∈ F then c 0 else 0)) := by
  have hle : ∀ᶠ R : ℝ in atTop, -R ≤ R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; linarith
  have hdiff : Tendsto (fun R : ℝ ↦ R - -R) atTop atTop := by
    simpa [sub_neg_eq_add, two_mul] using tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  refine (tendsto_intervalAverage_sum_fourierChar_gen hle hdiff F c).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [setAverage_Icc_eq_intervalAverage hR, Complex.real_smul, Complex.ofReal_inv]
  congr 2; push_cast; ring

/-- **Interval-integral Cesàro average of a finite exponential sum.** -/
theorem tendsto_intervalAverage_sum_fourierChar (F : Finset ℝ) (c : ℝ → ℂ) :
    Tendsto (fun R : ℝ ↦ ((2 * R)⁻¹ : ℂ) *
        ∫ x in (-R)..R, ∑ ξ ∈ F, c ξ * (Real.fourierChar (ξ * x) : ℂ))
      atTop (nhds (if (0 : ℝ) ∈ F then c 0 else 0)) := by
  have hle : ∀ᶠ R : ℝ in atTop, -R ≤ R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; linarith
  have hdiff : Tendsto (fun R : ℝ ↦ R - -R) atTop atTop := by
    simpa [sub_neg_eq_add, two_mul] using tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  refine (tendsto_intervalAverage_sum_fourierChar_gen hle hdiff F c).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
  congr 2; push_cast; ring

private lemma norm_sq_sum_fourierChar_eq (F : Finset ℝ) (c : ℝ → ℂ) (x : ℝ) :
    ((‖∑ ξ ∈ F, c ξ * (Real.fourierChar (ξ * x) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ ξ ∈ F, ∑ η ∈ F,
        (c ξ * star (c η)) * (Real.fourierChar ((ξ - η) * x) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [map_sum, map_mul, Circle.starRingEnd_addChar, Complex.star_def]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
  rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply]
  have hexp :
      Complex.exp (↑(2 * Real.pi * (ξ * x)) * Complex.I) *
          Complex.exp (↑(2 * Real.pi * -(η * x)) * Complex.I) =
        Complex.exp (↑(2 * Real.pi * ((ξ - η) * x)) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  calc c ξ * Complex.exp (↑(2 * Real.pi * (ξ * x)) * Complex.I) *
        (starRingEnd ℂ (c η) * Complex.exp (↑(2 * Real.pi * -(η * x)) * Complex.I))
      = (c ξ * starRingEnd ℂ (c η)) *
          (Complex.exp (↑(2 * Real.pi * (ξ * x)) * Complex.I) *
            Complex.exp (↑(2 * Real.pi * -(η * x)) * Complex.I)) := by ring
    _ = (c ξ * starRingEnd ℂ (c η)) *
          Complex.exp (↑(2 * Real.pi * ((ξ - η) * x)) * Complex.I) := by rw [hexp]

private lemma tendsto_intervalAverage_norm_sq_sum_fourierChar_gen {a b : ℝ → ℝ}
    (hle : ∀ᶠ R in atTop, a R ≤ b R)
    (hdiff : Tendsto (fun R : ℝ ↦ b R - a R) atTop atTop) (F : Finset ℝ) (c : ℝ → ℂ) :
    Tendsto (fun R : ℝ ↦ (b R - a R)⁻¹ *
        ∫ x in a R..b R, ‖∑ ξ ∈ F, c ξ * (Real.fourierChar (ξ * x) : ℂ)‖ ^ 2)
      atTop (nhds (∑ ξ ∈ F, ‖c ξ‖ ^ 2)) := by
  have hint_term (R : ℝ) (ξ η : ℝ) :
      IntervalIntegrable
        (fun x : ℝ ↦ (c ξ * star (c η)) * (Real.fourierChar ((ξ - η) * x) : ℂ))
        volume (a R) (b R) :=
    (continuous_const.mul (continuous_fourierChar_coe (ξ - η))).intervalIntegrable
      (a R) (b R)
  have hcomplex :
      Tendsto (fun R : ℝ ↦ (((b R - a R)⁻¹ *
          ∫ x in a R..b R,
            ‖∑ ξ ∈ F, c ξ * (Real.fourierChar (ξ * x) : ℂ)‖ ^ 2 : ℝ) : ℂ))
        atTop (nhds ((∑ ξ ∈ F, ‖c ξ‖ ^ 2 : ℝ) : ℂ)) := by
    have hfun (R : ℝ) :
        (((b R - a R)⁻¹ *
            ∫ x in a R..b R,
              ‖∑ ξ ∈ F, c ξ * (Real.fourierChar (ξ * x) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
          ∑ ξ ∈ F, ∑ η ∈ F, (c ξ * star (c η)) *
            (((b R - a R)⁻¹ : ℂ) *
              ∫ x in a R..b R, (Real.fourierChar ((ξ - η) * x) : ℂ)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_inv, ← intervalIntegral.integral_ofReal]
      have hsub : (fun x : ℝ ↦
          ((‖∑ ξ ∈ F, c ξ * (Real.fourierChar (ξ * x) : ℂ)‖ ^ 2 : ℝ) : ℂ)) =
          fun x : ℝ ↦ ∑ ξ ∈ F, ∑ η ∈ F,
            (c ξ * star (c η)) * (Real.fourierChar ((ξ - η) * x) : ℂ) :=
        funext (norm_sq_sum_fourierChar_eq F c)
      rw [hsub]
      have hint1 : ∀ ξ ∈ F, IntervalIntegrable
          (fun x : ℝ ↦
            ∑ η ∈ F, (c ξ * star (c η)) * (Real.fourierChar ((ξ - η) * x) : ℂ))
          volume (a R) (b R) := fun ξ _ ↦
        (continuous_finsetSum F fun η _ ↦
          continuous_const.mul (continuous_fourierChar_coe (ξ - η))).intervalIntegrable
          (a R) (b R)
      rw [intervalIntegral.integral_finsetSum hint1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum (fun η _ ↦ hint_term R ξ η), Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, Complex.ofReal_sub]; ring
    simp_rw [hfun]
    have hlim_eq :
        (∑ ξ ∈ F, ∑ η ∈ F,
            (c ξ * star (c η)) * (if ξ - η = 0 then (1 : ℂ) else 0)) =
          ((∑ ξ ∈ F, ‖c ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
      have hinner :
          (∑ η ∈ F, (c ξ * star (c η)) * (if ξ - η = 0 then (1 : ℂ) else 0)) =
            c ξ * star (c ξ) := by
        simp only [sub_eq_zero, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single_of_mem ξ hξ (fun η _ hne ↦ ite_eq_right_iff.mpr
            (fun h ↦ absurd h.symm hne)), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [hinner, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← hlim_eq]
    refine tendsto_finsetSum F fun ξ _ ↦ tendsto_finsetSum F fun η _ ↦
      tendsto_const_nhds.mul (tendsto_intervalAverage_fourierChar hle hdiff (ξ - η))
  exact Complex.continuous_re.continuousAt.tendsto.comp hcomplex |>.congr fun _ ↦ rfl

/-- **Mean-square Parseval identity for finite exponential sums.**
The symmetric average over `[-R, R]` of
`‖∑ ξ ∈ F, c ξ * (Real.fourierChar (ξ * x) : ℂ)‖ ^ 2` converges as `R → ∞` to
`∑ ξ ∈ F, ‖c ξ‖ ^ 2`. -/
theorem tendsto_average_norm_sq_sum_fourierChar (F : Finset ℝ) (c : ℝ → ℂ) :
    Tendsto (fun R : ℝ ↦ ⨍ x in Set.Icc (-R) R,
        ‖∑ ξ ∈ F, c ξ * (Real.fourierChar (ξ * x) : ℂ)‖ ^ 2)
      atTop (nhds (∑ ξ ∈ F, ‖c ξ‖ ^ 2)) := by
  have hle : ∀ᶠ R : ℝ in atTop, -R ≤ R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; linarith
  have hdiff : Tendsto (fun R : ℝ ↦ R - -R) atTop atTop := by
    simpa [sub_neg_eq_add, two_mul] using tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  refine (tendsto_intervalAverage_norm_sq_sum_fourierChar_gen hle hdiff F c).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [setAverage_Icc_eq_intervalAverage hR, smul_eq_mul, show R - -R = 2 * R by ring]

/-- **Interval-integral mean-square Parseval identity for finite exponential sums.** -/
theorem tendsto_intervalAverage_norm_sq_sum_fourierChar (F : Finset ℝ) (c : ℝ → ℂ) :
    Tendsto (fun R : ℝ ↦ (2 * R)⁻¹ *
        ∫ x in (-R)..R, ‖∑ ξ ∈ F, c ξ * (Real.fourierChar (ξ * x) : ℂ)‖ ^ 2)
      atTop (nhds (∑ ξ ∈ F, ‖c ξ‖ ^ 2)) := by
  have hle : ∀ᶠ R : ℝ in atTop, -R ≤ R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; linarith
  have hdiff : Tendsto (fun R : ℝ ↦ R - -R) atTop atTop := by
    simpa [sub_neg_eq_add, two_mul] using tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  refine (tendsto_intervalAverage_norm_sq_sum_fourierChar_gen hle hdiff F c).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
  rw [show R - -R = 2 * R by ring]

end ExponentialAverages

end MeasureTheory
