module

public import TauCeti.Analysis.Complex.PlaneSeparation.Area
public import TauCeti.Analysis.Green.Affine.Basic
public import TauCeti.Analysis.Green.Examples.CurveArea.Jordan
public import TauCeti.Analysis.Green.Jordan

import TauCeti.Analysis.Contour.Winding.Number.Reverse
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.Topology.JordanCurve.Path

/-!
# Affine Covariance of Signed Area, Planar Area Moments, Centroids, and Steiner's Theorem

This module develops the affine transformation theory of planar signed area, first and second
polar area moments, area centroids (barycenters), and Steiner's parallel-axis theorem for closed
absolutely continuous curves on `ℂ`.

We establish determinant scaling of `TauCeti.signedArea` under arbitrary planar affine maps
(`PaperLib.Green.signedArea_affineMap`), define the first planar area moment
`PaperLib.Green.curveMoment`, the centroid `PaperLib.Green.curveCentroid`, and the second polar
area moment `PaperLib.Green.curvePolarMoment`, prove their winding-weighted Lebesgue integral
representations and boundary contour identities, derive full affine covariance of
`PaperLib.Green.curveMoment`, invertible affine equivariance of `PaperLib.Green.curveCentroid`,
and the orientation-independent Jordan-domain barycenter formula, and prove Steiner's parallel-axis
theorem, centroidal optimality, and circle evaluations.

## Main declarations

- `PaperLib.Green.signedArea_affineMap`, `PaperLib.Green.signedArea_add_const`,
  `PaperLib.Green.signedArea_const_add`, `PaperLib.Green.signedArea_const_mul`,
  `PaperLib.Green.signedArea_const_smul`, `PaperLib.Green.signedArea_conj`,
  `PaperLib.Green.signedArea_coordinateSwap`
- `PaperLib.Green.curveMoment`, `PaperLib.Green.curveMoment_def`,
  `PaperLib.Green.curveMoment_const`, `PaperLib.Green.curveMoment_functionConst`,
  `PaperLib.Green.curveMoment_self`, `PaperLib.Green.curveMoment_symm`,
  `PaperLib.Green.curveCentroid`, `PaperLib.Green.curveCentroid_def`,
  `PaperLib.Green.curveCentroid_symm`, `PaperLib.Green.curvePolarMoment`,
  `PaperLib.Green.curvePolarMoment_def`, `PaperLib.Green.curvePolarMoment_const`,
  `PaperLib.Green.curvePolarMoment_functionConst`, `PaperLib.Green.curvePolarMoment_self`,
  `PaperLib.Green.curvePolarMoment_symm`
- `PaperLib.Green.integrable_windingWeight_smul_id`,
  `PaperLib.Green.curveMoment_eq_integral_windingWeight`,
  `PaperLib.Green.curveMoment_re_eq_integral`, `PaperLib.Green.curveMoment_im_eq_integral`,
  `PaperLib.Green.curveMoment_eq_neg_I_div_two_mul_integral`
- `PaperLib.Green.curveMoment_affineMap`, `PaperLib.Green.curveCentroid_affineMap`,
  `PaperLib.Green.curveCentroid_add_const`, `PaperLib.Green.curveCentroid_const_mul`,
  `PaperLib.Green.curveCentroid_conj`,
  `PaperLib.Green.volume_real_filledHull_sdiff_pos`,
  `PaperLib.Green.curveCentroid_eq_barycenter_filledHull_sdiff`
- `PaperLib.Green.integrable_windingWeight_mul_norm_sq`,
  `PaperLib.Green.curvePolarMoment_eq_integral_windingWeight`,
  `PaperLib.Green.curvePolarMoment_sub_const`, `PaperLib.Green.curvePolarMoment_sub_eq_add_sq`,
  `PaperLib.Green.curvePolarMoment_sub_centroid_le`,
  `PaperLib.Green.curvePolarMoment_sub_eq_centroid_iff`
- `PaperLib.Green.curveMoment_circleMap`, `PaperLib.Green.curveCentroid_circleMap`,
  `PaperLib.Green.curvePolarMoment_circleMap`
-/

public section

noncomputable section

open MeasureTheory Set
open TauCeti TauCeti.Green
open scoped InnerProductSpace ComplexConjugate Real

namespace PaperLib.Green

/-- Orientation-aware Green identity along any closed absolutely continuous curve for globally
real `C¹` planar fields, valid for all interval endpoints `a b : ℝ`. -/
private lemma green_ac_all {γ : ℝ → ℂ} {a b : ℝ} {P Q : ℂ → ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q) :
    (∫ t in a..b, circulationFun P Q γ t) =
      ∫ z : ℂ, windingWeight γ a b z * curl P Q z := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (green_ac hab hγ hclosed hP hQ).2.2
  · simp [windingWeight_def, Contour.windingNumber_same]
  · have h := (green_ac hba hγ.symm hclosed.symm hP hQ).2.2
    have hrev : ∀ z : ℂ, windingWeight γ b a z * curl P Q z =
        -(windingWeight γ a b z * curl P Q z) := by
      intro z
      rw [windingWeight_def, windingWeight_def, uIcc_comm b a]
      split_ifs with hz
      · simp
      · rw [Contour.windingNumber_symm (Contour.cauchyPVExistsAt_of_avoidance hγ.continuousOn
          (fun t ht heq ↦ hz ⟨t, ht, heq⟩) (hγ.intervalIntegrable_inv_sub_mul_deriv hz)),
          Complex.neg_re, neg_mul]
    rw [intervalIntegral.integral_symm] at h
    simp_rw [hrev] at h
    rw [integral_neg] at h
    exact neg_inj.mp h

/-- Affine-pullback Green identity along any closed absolutely continuous curve `γ`, valid for any
continuous real-linear map `A : ℂ →L[ℝ] ℂ` (including singular maps), any translation `c : ℂ`,
and all `a b : ℝ`. -/
private lemma integral_circulationFun_affineMap_eq_windingWeight {γ : ℝ → ℂ} {a b : ℝ}
    (A : ℂ →L[ℝ] ℂ) (c : ℂ) {P Q : ℂ → ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q) :
    (∫ t in a..b, circulationFun P Q (affineMap A c ∘ γ) t) =
      ∫ z : ℂ, windingWeight γ a b z *
        (A.toLinearMap.det * curl P Q (affineMap A c z)) := by
  have hpull := contDiffOn_affinePullback (A := A) (c := c) (U := univ)
    hP.contDiffOn hQ.contDiffOn
  rw [preimage_univ, contDiffOn_univ, contDiffOn_univ] at hpull
  rw [integral_circulationFun_affineMap A c P Q hγ, green_ac_all hγ hclosed hpull.1 hpull.2]
  congr 1; ext z
  rw [curl_affinePullback A c (hP.differentiable one_ne_zero _) (hQ.differentiable one_ne_zero _)]

private lemma det_mul_left_complex (w : ℂ) :
    (ContinuousLinearMap.mul ℝ ℂ w).toLinearMap.det = ‖w‖ ^ 2 := by
  rw [LinearMap.det_complex, Complex.sq_norm, Complex.normSq_apply]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.mul_apply', mul_one,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero]
  ring

private lemma det_conjCLE_complex :
    Complex.conjCLE.toContinuousLinearMap.toLinearMap.det = -1 := by
  rw [LinearMap.det_complex]
  simp

section SignedAreaAffine

variable {γ : ℝ → ℂ} {a b : ℝ}

/-- Under any continuous real-linear map `A : ℂ →L[ℝ] ℂ` (including singular maps) and any
translation `c : ℂ`, the signed boundary area of a closed absolutely continuous curve transforms by
the signed real determinant `A.toLinearMap.det`. -/
theorem signedArea_affineMap (A : ℂ →L[ℝ] ℂ) (c : ℂ)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    signedArea (affineMap A c ∘ γ) a b = A.toLinearMap.det * signedArea γ a b := by
  rw [signedArea_eq_integral_circulationFun,
    integral_circulationFun_affineMap_eq_windingWeight A c hγ hclosed
      (Examples.contDiff_areaP (n := 1)) (Examples.contDiff_areaQ (n := 1))]
  simp_rw [Examples.curl_area, mul_one, mul_comm (windingWeight γ a b _) _]
  rw [MeasureTheory.integral_const_mul, ← signedArea_eq_integral_windingWeight hγ hclosed]

/-- Right translation leaves the signed boundary area of a closed absolutely continuous curve
invariant. -/
theorem signedArea_add_const (c : ℂ)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    signedArea (fun t ↦ γ t + c) a b = signedArea γ a b := by
  have heq : (fun t ↦ γ t + c) = affineMap (ContinuousLinearMap.id ℝ ℂ) c ∘ γ := by
    ext t; simp [affineMap_apply]
  rw [heq, signedArea_affineMap _ _ hγ hclosed]; simp

/-- Left translation leaves the signed boundary area of a closed absolutely continuous curve
invariant. -/
theorem signedArea_const_add (c : ℂ)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    signedArea (fun t ↦ c + γ t) a b = signedArea γ a b := by
  have heq : (fun t ↦ c + γ t) = fun t ↦ γ t + c := by ext t; exact add_comm c (γ t)
  rw [heq, signedArea_add_const c hγ hclosed]

/-- Complex multiplication by `w` scales the signed boundary area of a closed absolutely continuous
curve by `‖w‖ ^ 2`. -/
theorem signedArea_const_mul (w : ℂ)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    signedArea (fun t ↦ w * γ t) a b = ‖w‖ ^ 2 * signedArea γ a b := by
  have heq : (fun t ↦ w * γ t) = affineMap (ContinuousLinearMap.mul ℝ ℂ w) 0 ∘ γ := by
    ext t; simp [affineMap_apply]
  rw [heq, signedArea_affineMap _ 0 hγ hclosed, det_mul_left_complex]

/-- Real scalar multiplication by `r` scales the signed boundary area of a closed absolutely
continuous curve by `r ^ 2`. -/
theorem signedArea_const_smul (r : ℝ)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    signedArea (fun t ↦ r • γ t) a b = r ^ 2 * signedArea γ a b := by
  have heq : (fun t ↦ r • γ t) = fun t ↦ (r : ℂ) * γ t := by ext t; simp [Complex.real_smul]
  rw [heq, signedArea_const_mul (r : ℂ) hγ hclosed, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Complex conjugation negates the signed boundary area of a closed absolutely continuous curve. -/
theorem signedArea_conj
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    signedArea (fun t ↦ conj (γ t)) a b = -signedArea γ a b := by
  have heq : (fun t ↦ conj (γ t)) =
      affineMap Complex.conjCLE.toContinuousLinearMap 0 ∘ γ := by
    ext t; simp [affineMap_apply]
  rw [heq, signedArea_affineMap _ 0 hγ hclosed, det_conjCLE_complex, neg_one_mul]

/-- Interchanging the real and imaginary coordinates negates the signed boundary area of a closed
absolutely continuous curve. -/
theorem signedArea_coordinateSwap
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    signedArea (Complex.coordinateSwapCLE ∘ γ) a b = -signedArea γ a b := by
  have heq : (Complex.coordinateSwapCLE ∘ γ) =
      affineMap Complex.coordinateSwapCLE.toContinuousLinearMap 0 ∘ γ := by
    ext t; simp [affineMap_apply]
  rw [heq, signedArea_affineMap _ 0 hγ hclosed,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap, Complex.det_coordinateSwapCLE,
    neg_one_mul]

end SignedAreaAffine

section MomentCentroidDefs

/-- The **first planar area moment** of a plane curve `γ : ℝ → ℂ` on `[a, b]`, defined by the
boundary integral `⅓ ∫ₐᵇ (x y' - y x') γ`. For a closed absolutely continuous curve this equals
the winding-weighted area moment `∫ z, windingWeight γ a b z • z`. -/
noncomputable def curveMoment (γ : ℝ → ℂ) (a b : ℝ) : ℂ :=
  (∫ t in a..b, ((γ t).re * (deriv γ t).im - (γ t).im * (deriv γ t).re) • γ t) / 3

/-- Defining formula for `PaperLib.Green.curveMoment`. -/
theorem curveMoment_def (γ : ℝ → ℂ) (a b : ℝ) :
    curveMoment γ a b =
      (∫ t in a..b, ((γ t).re * (deriv γ t).im - (γ t).im * (deriv γ t).re) • γ t) / 3 :=
  (rfl)

/-- The first planar area moment of a constant curve vanishes. -/
@[simp]
theorem curveMoment_const (c : ℂ) (a b : ℝ) : curveMoment (fun _ ↦ c) a b = 0 := by
  simp [curveMoment_def]

/-- The first planar area moment of `Function.const ℝ c` vanishes. -/
@[simp, grind =]
theorem curveMoment_functionConst (c : ℂ) (a b : ℝ) : curveMoment (Function.const ℝ c) a b = 0 :=
  curveMoment_const c a b

/-- The first planar area moment over a degenerate interval `[a, a]` vanishes. -/
@[simp, grind =]
theorem curveMoment_self (γ : ℝ → ℂ) (a : ℝ) : curveMoment γ a a = 0 := by
  simp [curveMoment_def]

/-- Reversing the interval of integration negates the first planar area moment. -/
theorem curveMoment_symm (γ : ℝ → ℂ) (a b : ℝ) :
    curveMoment γ b a = -curveMoment γ a b := by
  rw [curveMoment_def, curveMoment_def, intervalIntegral.integral_symm, neg_div]

/-- The **centroid** (area barycenter) of a plane curve `γ : ℝ → ℂ` on `[a, b]`, defined as the
signed-area-normalized first moment
`(TauCeti.signedArea γ a b)⁻¹ • PaperLib.Green.curveMoment γ a b`. -/
noncomputable def curveCentroid (γ : ℝ → ℂ) (a b : ℝ) : ℂ :=
  (TauCeti.signedArea γ a b)⁻¹ • curveMoment γ a b

/-- Defining formula for `PaperLib.Green.curveCentroid`. -/
theorem curveCentroid_def (γ : ℝ → ℂ) (a b : ℝ) :
    curveCentroid γ a b = (TauCeti.signedArea γ a b)⁻¹ • curveMoment γ a b :=
  (rfl)

/-- Reversing the interval of integration preserves the curve centroid. -/
@[grind =]
theorem curveCentroid_symm (γ : ℝ → ℂ) (a b : ℝ) :
    curveCentroid γ b a = curveCentroid γ a b := by
  rw [curveCentroid_def, curveCentroid_def, TauCeti.signedArea_symm, curveMoment_symm, inv_neg,
    neg_smul_neg]

/-- The **second polar area moment** about the origin of a plane curve `γ : ℝ → ℂ` on `[a, b]`,
defined by the boundary integral `¼ ∫ₐᵇ ‖γ‖² (x y' - y x')`. For a closed absolutely continuous
curve this equals `∫ z, windingWeight γ a b z * ‖z‖ ^ 2`. -/
noncomputable def curvePolarMoment (γ : ℝ → ℂ) (a b : ℝ) : ℝ :=
  (∫ t in a..b, ‖γ t‖ ^ 2 * ((γ t).re * (deriv γ t).im - (γ t).im * (deriv γ t).re)) / 4

/-- Defining formula for `PaperLib.Green.curvePolarMoment`. -/
theorem curvePolarMoment_def (γ : ℝ → ℂ) (a b : ℝ) :
    curvePolarMoment γ a b =
      (∫ t in a..b, ‖γ t‖ ^ 2 * ((γ t).re * (deriv γ t).im - (γ t).im * (deriv γ t).re)) / 4 :=
  (rfl)

/-- The second polar area moment of a constant curve vanishes. -/
@[simp]
theorem curvePolarMoment_const (c : ℂ) (a b : ℝ) : curvePolarMoment (fun _ ↦ c) a b = 0 := by
  simp [curvePolarMoment_def]

/-- The second polar area moment of `Function.const ℝ c` vanishes. -/
@[simp, grind =]
theorem curvePolarMoment_functionConst (c : ℂ) (a b : ℝ) :
    curvePolarMoment (Function.const ℝ c) a b = 0 :=
  curvePolarMoment_const c a b

/-- The second polar area moment over a degenerate interval `[a, a]` vanishes. -/
@[simp, grind =]
theorem curvePolarMoment_self (γ : ℝ → ℂ) (a : ℝ) : curvePolarMoment γ a a = 0 := by
  simp [curvePolarMoment_def]

/-- Reversing the interval of integration negates the second polar area moment. -/
theorem curvePolarMoment_symm (γ : ℝ → ℂ) (a b : ℝ) :
    curvePolarMoment γ b a = -curvePolarMoment γ a b := by
  rw [curvePolarMoment_def, curvePolarMoment_def, intervalIntegral.integral_symm, neg_div]

end MomentCentroidDefs

section GreenHelperLemmas

private lemma integrable_windingWeight_mul_continuous {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) (hf : Continuous f) :
    Integrable (fun z : ℂ ↦ windingWeight γ a b z * f z) := by
  have hK : IsCompact (TauCeti.filledHull (γ '' uIcc a b)) :=
    Metric.isCompact_of_isClosed_isBounded
      (IsClosed.isClosed_filledHull (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed)
      (TauCeti.isBounded_filledHull.mpr
        (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isBounded)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hC0 : 0 ≤ C :=
    (norm_nonneg _).trans (hC (γ a) (TauCeti.subset_filledHull ⟨a, left_mem_uIcc, rfl⟩))
  refine ((hγ.integrable_windingWeight hclosed).norm.mul_const C).mono'
    ((hγ.measurable_windingWeight.mul hf.measurable).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ TauCeti.filledHull (γ '' uIcc a b)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _)
  · rw [hγ.windingWeight_eq_zero_of_notMem_filledHull hclosed hz, zero_mul, norm_zero]
    exact mul_nonneg le_rfl hC0

private lemma intervalIntegrable_momentIntegrand {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    IntervalIntegrable
      (fun t ↦ ((γ t).re * (deriv γ t).im - (γ t).im * (deriv γ t).re) • γ t) volume a b := by
  have hcirc := hγ.intervalIntegrable_circulationFun
    ((Examples.contDiff_areaP (n := 1)).continuous.continuousOn)
    ((Examples.contDiff_areaQ (n := 1)).continuous.continuousOn)
  have hscal : IntervalIntegrable
      (fun t ↦ (γ t).re * (deriv γ t).im - (γ t).im * (deriv γ t).re) volume a b := by
    have heq : (fun t ↦ (γ t).re * (deriv γ t).im - (γ t).im * (deriv γ t).re) =
        fun t ↦ 2 * circulationFun Examples.areaP Examples.areaQ γ t := by
      ext t
      rw [circulationFun_eq_oneForm, oneForm_apply, Examples.areaP_apply, Examples.areaQ_apply]
      ring
    exact heq ▸ hcirc.const_mul 2
  have hre := hscal.mul_continuousOn (Complex.continuous_re.comp_continuousOn hγ.continuousOn)
  have him := hscal.mul_continuousOn (Complex.continuous_im.comp_continuousOn hγ.continuousOn)
  have hcomb : (fun t ↦ ((γ t).re * (deriv γ t).im - (γ t).im * (deriv γ t).re) • γ t) =
      fun t ↦ Complex.ofRealCLM (((γ t).re * (deriv γ t).im - (γ t).im * (deriv γ t).re) *
          (γ t).re) +
        Complex.ofRealCLM (((γ t).re * (deriv γ t).im - (γ t).im * (deriv γ t).re) *
          (γ t).im) * Complex.I := by
    ext t; apply Complex.ext <;> simp
  rw [hcomb]
  exact IntervalIntegrable.add
    ⟨Complex.ofRealCLM.integrable_comp hre.1, Complex.ofRealCLM.integrable_comp hre.2⟩
    (IntervalIntegrable.mul_const
      ⟨Complex.ofRealCLM.integrable_comp him.1, Complex.ofRealCLM.integrable_comp him.2⟩
      Complex.I)

private lemma curveMoment_re_im (γ : ℝ → ℂ) (a b : ℝ)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    (curveMoment γ a b).re =
        (∫ t in a..b, ((γ t).re * (deriv γ t).im - (γ t).im * (deriv γ t).re) * (γ t).re) / 3 ∧
      (curveMoment γ a b).im =
        (∫ t in a..b, ((γ t).re * (deriv γ t).im - (γ t).im * (deriv γ t).re) * (γ t).im) / 3 := by
  have hint := intervalIntegrable_momentIntegrand hγ
  refine ⟨?_, ?_⟩
  · rw [curveMoment_def, Complex.div_ofNat_re, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm hint]; congr 2; ext t; simp [Complex.real_smul]
  · rw [curveMoment_def, Complex.div_ofNat_im, ← Complex.imCLM_apply,
      ← Complex.imCLM.intervalIntegral_comp_comm hint]; congr 2; ext t; simp [Complex.real_smul]

private lemma hasFDerivAt_re_mul_im (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ w.re * w.im) (z.im • Complex.reCLM + z.re • Complex.imCLM) z := by
  convert (Complex.reCLM.hasFDerivAt (x := z)).mul (Complex.imCLM.hasFDerivAt (x := z)) using 1
  · rfl
  · ext v; simp only [add_apply, smul_apply, smul_eq_mul, Complex.reCLM_apply,
      Complex.imCLM_apply]; ring

private lemma hasFDerivAt_re_sq (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ w.re ^ 2) ((2 * z.re) • Complex.reCLM) z := by
  convert (Complex.reCLM.hasFDerivAt (x := z)).mul (Complex.reCLM.hasFDerivAt (x := z)) using 1
  · ext w; exact sq w.re
  · ext v; simp only [add_apply, smul_apply, smul_eq_mul, Complex.reCLM_apply]; ring

private lemma hasFDerivAt_im_sq (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ w.im ^ 2) ((2 * z.im) • Complex.imCLM) z := by
  convert (Complex.imCLM.hasFDerivAt (x := z)).mul (Complex.imCLM.hasFDerivAt (x := z)) using 1
  · ext w; exact sq w.im
  · ext v; simp only [add_apply, smul_apply, smul_eq_mul, Complex.imCLM_apply]; ring

private lemma norm_sq_eq_re_sq_add_im_sq :
    (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2 := by
  ext z; rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma contDiff_norm_sq {n : WithTop ℕ∞} : ContDiff ℝ n (fun z : ℂ ↦ ‖z‖ ^ 2) :=
  norm_sq_eq_re_sq_add_im_sq ▸ (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)

private lemma hasFDerivAt_norm_sq (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z :=
  norm_sq_eq_re_sq_add_im_sq ▸ (hasFDerivAt_re_sq z).add (hasFDerivAt_im_sq z)

private def momentReP (z : ℂ) : ℝ := -(z.re * z.im) / 3

private def momentReQ (z : ℂ) : ℝ := z.re ^ 2 / 3

private def momentImP (z : ℂ) : ℝ := -(z.im ^ 2) / 3

private def momentImQ (z : ℂ) : ℝ := (z.re * z.im) / 3

private def polarP (z : ℂ) : ℝ := -(‖z‖ ^ 2 * z.im) / 4

private def polarQ (z : ℂ) : ℝ := (‖z‖ ^ 2 * z.re) / 4

private lemma contDiff_momentReP : ContDiff ℝ 1 momentReP :=
  ((Complex.reCLM.contDiff.mul Complex.imCLM.contDiff).neg).div_const 3

private lemma contDiff_momentReQ : ContDiff ℝ 1 momentReQ :=
  (Complex.reCLM.contDiff.pow 2).div_const 3

private lemma contDiff_momentImP : ContDiff ℝ 1 momentImP :=
  ((Complex.imCLM.contDiff.pow 2).neg).div_const 3

private lemma contDiff_momentImQ : ContDiff ℝ 1 momentImQ :=
  (Complex.reCLM.contDiff.mul Complex.imCLM.contDiff).div_const 3

private lemma contDiff_polarP : ContDiff ℝ 1 polarP :=
  ((contDiff_norm_sq.mul Complex.imCLM.contDiff).neg).div_const 4

private lemma contDiff_polarQ : ContDiff ℝ 1 polarQ :=
  (contDiff_norm_sq.mul Complex.reCLM.contDiff).div_const 4

private lemma curl_momentReField (z : ℂ) : curl momentReP momentReQ z = z.re := by
  have hdP : HasFDerivAt momentReP
      ((-(3 : ℝ)⁻¹) • (z.im • Complex.reCLM + z.re • Complex.imCLM)) z := by
    convert (hasFDerivAt_re_mul_im z).const_smul (-(3 : ℝ)⁻¹) using 1
    ext w; simp only [momentReP, Pi.smul_apply, smul_eq_mul]; ring
  have hdQ : HasFDerivAt momentReQ ((3 : ℝ)⁻¹ • ((2 * z.re) • Complex.reCLM)) z := by
    convert (hasFDerivAt_re_sq z).const_smul (3 : ℝ)⁻¹ using 1
    ext w; simp only [momentReQ, Pi.smul_apply, smul_eq_mul]; ring
  change fderiv ℝ momentReQ z 1 - fderiv ℝ momentReP z Complex.I = z.re
  rw [hdQ.fderiv, hdP.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.one_re, Complex.I_re, Complex.I_im]; ring

private lemma curl_momentImField (z : ℂ) : curl momentImP momentImQ z = z.im := by
  have hdP : HasFDerivAt momentImP ((-(3 : ℝ)⁻¹) • ((2 * z.im) • Complex.imCLM)) z := by
    convert (hasFDerivAt_im_sq z).const_smul (-(3 : ℝ)⁻¹) using 1
    ext w; simp only [momentImP, Pi.smul_apply, smul_eq_mul]; ring
  have hdQ : HasFDerivAt momentImQ
      ((3 : ℝ)⁻¹ • (z.im • Complex.reCLM + z.re • Complex.imCLM)) z := by
    convert (hasFDerivAt_re_mul_im z).const_smul (3 : ℝ)⁻¹ using 1
    ext w; simp only [momentImQ, Pi.smul_apply, smul_eq_mul]; ring
  change fderiv ℝ momentImQ z 1 - fderiv ℝ momentImP z Complex.I = z.im
  rw [hdQ.fderiv, hdP.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.one_re, Complex.one_im, Complex.I_im]; ring

private lemma curl_polarMomentField (z : ℂ) : curl polarP polarQ z = ‖z‖ ^ 2 := by
  have hdP : HasFDerivAt polarP ((-(4 : ℝ)⁻¹) •
      (z.im • ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) +
        ‖z‖ ^ 2 • Complex.imCLM)) z := by
    have hm := (hasFDerivAt_norm_sq z).mul (Complex.imCLM.hasFDerivAt (x := z))
    convert hm.const_smul (-(4 : ℝ)⁻¹) using 1
    · ext w; simp only [polarP, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Complex.imCLM_apply]; ring
    · ext v
      simp only [smul_apply, add_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
      ring
  have hdQ : HasFDerivAt polarQ ((4 : ℝ)⁻¹ •
      (z.re • ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) +
        ‖z‖ ^ 2 • Complex.reCLM)) z := by
    have hm := (hasFDerivAt_norm_sq z).mul (Complex.reCLM.hasFDerivAt (x := z))
    convert hm.const_smul (4 : ℝ)⁻¹ using 1
    · ext w; simp only [polarQ, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Complex.reCLM_apply]; ring
    · ext v
      simp only [smul_apply, add_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
      ring
  change fderiv ℝ polarQ z 1 - fderiv ℝ polarP z Complex.I = ‖z‖ ^ 2
  rw [hdQ.fderiv, hdP.fderiv, congrFun norm_sq_eq_re_sq_add_im_sq z]
  simp only [smul_apply, add_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]; ring

private lemma curveMoment_re_eq_circulation (γ : ℝ → ℂ) (a b : ℝ)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    (curveMoment γ a b).re = ∫ t in a..b, circulationFun momentReP momentReQ γ t := by
  rw [(curveMoment_re_im γ a b hγ).1, ← intervalIntegral.integral_div]
  congr 1; ext t
  rw [circulationFun_eq_oneForm, oneForm_apply, momentReP, momentReQ]
  ring

private lemma curveMoment_im_eq_circulation (γ : ℝ → ℂ) (a b : ℝ)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    (curveMoment γ a b).im = ∫ t in a..b, circulationFun momentImP momentImQ γ t := by
  rw [(curveMoment_re_im γ a b hγ).2, ← intervalIntegral.integral_div]
  congr 1; ext t
  rw [circulationFun_eq_oneForm, oneForm_apply, momentImP, momentImQ]
  ring

end GreenHelperLemmas

section FirstMomentRepresentations

variable {γ : ℝ → ℂ} {a b : ℝ}

/-- For a closed absolutely continuous curve `γ`, the vector-valued area moment integrand
`z ↦ windingWeight γ a b z • z` is Bochner integrable on `ℂ`. -/
theorem integrable_windingWeight_smul_id
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    Integrable (fun z : ℂ ↦ windingWeight γ a b z • z) := by
  have hre := integrable_windingWeight_mul_continuous hγ hclosed Complex.continuous_re
  have him := integrable_windingWeight_mul_continuous hγ hclosed Complex.continuous_im
  have heq : (fun z : ℂ ↦ windingWeight γ a b z • z) =
      fun z : ℂ ↦ Complex.ofRealCLM (windingWeight γ a b z * z.re) +
        Complex.ofRealCLM (windingWeight γ a b z * z.im) * Complex.I := by
    ext z
    apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.ofRealCLM.integrable_comp hre).add
    ((Complex.ofRealCLM.integrable_comp him).mul_const Complex.I)

private lemma windingWeight_smul_id_re_im (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) :
    (∫ z : ℂ, windingWeight γ a b z • z).re = ∫ z : ℂ, windingWeight γ a b z * z.re ∧
      (∫ z : ℂ, windingWeight γ a b z • z).im = ∫ z : ℂ, windingWeight γ a b z * z.im := by
  have hint := integrable_windingWeight_smul_id hγ hclosed
  constructor
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    congr 1; ext z; simp [Complex.real_smul]
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    congr 1; ext z; simp [Complex.real_smul]

/-- **Winding-weighted representation of the first planar area moment:** for any closed absolutely
continuous curve `γ`, `PaperLib.Green.curveMoment γ a b = ∫ z, windingWeight γ a b z • z`. -/
theorem curveMoment_eq_integral_windingWeight
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    curveMoment γ a b = ∫ z : ℂ, windingWeight γ a b z • z := by
  apply Complex.ext
  · rw [curveMoment_re_eq_circulation γ a b hγ,
      green_ac_all hγ hclosed contDiff_momentReP contDiff_momentReQ,
      (windingWeight_smul_id_re_im hγ hclosed).1]
    simp_rw [curl_momentReField]
  · rw [curveMoment_im_eq_circulation γ a b hγ,
      green_ac_all hγ hclosed contDiff_momentImP contDiff_momentImQ,
      (windingWeight_smul_id_re_im hγ hclosed).2]
    simp_rw [curl_momentImField]

private lemma green_vertical_only {Q R : ℂ → ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hQ : ContDiff ℝ 1 Q) (hdQ : ∀ z : ℂ, fderiv ℝ Q z 1 = R z) :
    (∫ t in a..b, Q (γ t) * (deriv γ t).im) = ∫ z : ℂ, windingWeight γ a b z * R z := by
  have hg := green_ac_all (P := fun _ ↦ 0) (Q := Q) hγ hclosed contDiff_const hQ
  have hbd : (∫ t in a..b, circulationFun (fun _ ↦ 0) Q γ t) =
      ∫ t in a..b, Q (γ t) * (deriv γ t).im := by
    congr 1; ext t; rw [circulationFun_eq_oneForm, oneForm_apply]; ring
  have hcurl : ∀ z : ℂ, curl (fun _ ↦ 0) Q z = R z := by
    intro z
    change fderiv ℝ Q z 1 - fderiv ℝ (fun _ : ℂ ↦ (0 : ℝ)) z Complex.I = R z
    rw [hdQ z, (hasFDerivAt_const (0 : ℝ) z).fderiv, zero_apply, sub_zero]
  rw [← hbd, hg]
  simp_rw [hcurl]

private lemma green_horizontal_only {P R : ℂ → ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hP : ContDiff ℝ 1 P) (hdP : ∀ z : ℂ, -fderiv ℝ P z Complex.I = R z) :
    (∫ t in a..b, P (γ t) * (deriv γ t).re) = ∫ z : ℂ, windingWeight γ a b z * R z := by
  have hg := green_ac_all (P := P) (Q := fun _ ↦ 0) hγ hclosed hP contDiff_const
  have hbd : (∫ t in a..b, circulationFun P (fun _ ↦ 0) γ t) =
      ∫ t in a..b, P (γ t) * (deriv γ t).re := by
    congr 1; ext t; rw [circulationFun_eq_oneForm, oneForm_apply]; ring
  have hcurl : ∀ z : ℂ, curl P (fun _ ↦ 0) z = R z := by
    intro z
    change fderiv ℝ (fun _ : ℂ ↦ (0 : ℝ)) z 1 - fderiv ℝ P z Complex.I = R z
    rw [(hasFDerivAt_const (0 : ℝ) z).fderiv, zero_apply, zero_sub, hdP z]
  rw [← hbd, hg]
  simp_rw [hcurl]

/-- Horizontal coordinate-square boundary formula for the real part of
`PaperLib.Green.curveMoment`: `(PaperLib.Green.curveMoment γ a b).re = ½ ∫ₐᵇ x² y'`. -/
theorem curveMoment_re_eq_integral
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    (curveMoment γ a b).re = (∫ t in a..b, (γ t).re ^ 2 * (deriv γ t).im) / 2 := by
  have hg := green_vertical_only (Q := fun z : ℂ ↦ z.re ^ 2 / 2) (R := Complex.re) hγ hclosed
    ((Complex.reCLM.contDiff.pow 2).div_const 2) fun z ↦ by
      have hd : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2 / 2)
          ((2 : ℝ)⁻¹ • ((2 * z.re) • Complex.reCLM)) z := by
        convert (hasFDerivAt_re_sq z).const_smul (2 : ℝ)⁻¹ using 1
        ext w; simp [div_eq_mul_inv, mul_comm]
      rw [hd.fderiv]; simp only [smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.one_re]; ring
  rw [curveMoment_eq_integral_windingWeight hγ hclosed,
    (windingWeight_smul_id_re_im hγ hclosed).1, ← hg, ← intervalIntegral.integral_div]
  congr 1; ext t; ring

/-- Vertical coordinate-square boundary formula for the imaginary part of
`PaperLib.Green.curveMoment`: `(PaperLib.Green.curveMoment γ a b).im = -½ ∫ₐᵇ y² x'`. -/
theorem curveMoment_im_eq_integral
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    (curveMoment γ a b).im = -(∫ t in a..b, (γ t).im ^ 2 * (deriv γ t).re) / 2 := by
  have hg := green_horizontal_only (P := fun z : ℂ ↦ -(z.im ^ 2) / 2) (R := Complex.im) hγ hclosed
    (((Complex.imCLM.contDiff.pow 2).neg).div_const 2) fun z ↦ by
      have hd : HasFDerivAt (fun w : ℂ ↦ -(w.im ^ 2) / 2)
          ((-(2 : ℝ)⁻¹) • ((2 * z.im) • Complex.imCLM)) z := by
        convert (hasFDerivAt_im_sq z).const_smul (-(2 : ℝ)⁻¹) using 1
        ext w; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hd.fderiv]; simp only [smul_apply, smul_eq_mul, Complex.imCLM_apply, Complex.I_im]; ring
  rw [curveMoment_eq_integral_windingWeight hγ hclosed,
    (windingWeight_smul_id_re_im hγ hclosed).2, ← hg,
    ← intervalIntegral.integral_neg, ← intervalIntegral.integral_div]
  congr 1; ext t; ring

/-- Complex norm-squared contour formula for `PaperLib.Green.curveMoment`:
`PaperLib.Green.curveMoment γ a b = -(I / 2) * ∫ₐᵇ ‖γ t‖² γ'(t)`. -/
theorem curveMoment_eq_neg_I_div_two_mul_integral
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    curveMoment γ a b = -(Complex.I / 2) * ∫ t in a..b, (‖γ t‖ ^ 2 : ℂ) * deriv γ t := by
  have hint_c : IntervalIntegrable (fun t ↦ (‖γ t‖ ^ 2 : ℂ) * deriv γ t) volume a b :=
    hγ.intervalIntegrable_deriv_of_finiteDimensional.continuousOn_mul
      (((Complex.continuous_ofReal.comp continuous_norm).comp_continuousOn hγ.continuousOn).pow 2)
  have hre_green : (∫ t in a..b, ‖γ t‖ ^ 2 * (deriv γ t).im) / 2 = (curveMoment γ a b).re := by
    have hg := green_vertical_only (Q := fun z : ℂ ↦ ‖z‖ ^ 2 / 2) (R := Complex.re) hγ hclosed
      (contDiff_norm_sq.div_const 2) fun z ↦ by
        have hdQ : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2 / 2)
            ((2 : ℝ)⁻¹ • ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)) z := by
          convert (hasFDerivAt_norm_sq z).const_smul (2 : ℝ)⁻¹ using 1
          ext w; simp [div_eq_mul_inv, mul_comm]
        rw [hdQ.fderiv]
        simp only [smul_apply, add_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
          Complex.one_re, Complex.one_im]
        ring
    rw [curveMoment_eq_integral_windingWeight hγ hclosed,
      (windingWeight_smul_id_re_im hγ hclosed).1, ← hg, ← intervalIntegral.integral_div]
    congr 1; ext t; ring
  have him_green : -(∫ t in a..b, ‖γ t‖ ^ 2 * (deriv γ t).re) / 2 = (curveMoment γ a b).im := by
    have hg := green_horizontal_only (P := fun z : ℂ ↦ -(‖z‖ ^ 2) / 2) (R := Complex.im) hγ hclosed
      (contDiff_norm_sq.neg.div_const 2) fun z ↦ by
        have hdP : HasFDerivAt (fun w : ℂ ↦ -(‖w‖ ^ 2) / 2)
            ((-(2 : ℝ)⁻¹) • ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)) z := by
          convert (hasFDerivAt_norm_sq z).const_smul (-(2 : ℝ)⁻¹) using 1
          ext w; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hdP.fderiv]
        simp only [smul_apply, add_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
          Complex.I_re, Complex.I_im]
        ring
    rw [curveMoment_eq_integral_windingWeight hγ hclosed,
      (windingWeight_smul_id_re_im hγ hclosed).2, ← hg,
      ← intervalIntegral.integral_neg, ← intervalIntegral.integral_div]
    congr 1; ext t; ring
  have hre_int : (∫ t in a..b, (‖γ t‖ ^ 2 : ℂ) * deriv γ t).re =
      ∫ t in a..b, ‖γ t‖ ^ 2 * (deriv γ t).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_c]
    congr 1; ext t; simp [← Complex.ofReal_pow]
  have him_int : (∫ t in a..b, (‖γ t‖ ^ 2 : ℂ) * deriv γ t).im =
      ∫ t in a..b, ‖γ t‖ ^ 2 * (deriv γ t).im := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint_c]
    congr 1; ext t; simp [← Complex.ofReal_pow]
  apply Complex.ext
  · rw [← hre_green]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.I_re, Complex.I_im, hre_int, him_int]; ring
  · rw [← him_green]
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.I_re, Complex.I_im, hre_int, him_int]; ring

end FirstMomentRepresentations

section AffineEquivarianceAndJordan

variable {γ : ℝ → ℂ} {a b : ℝ}

/-- Under any continuous real-linear map `A : ℂ →L[ℝ] ℂ` (including singular maps) and any
translation `c : ℂ`, the first planar area moment of a closed absolutely continuous curve satisfies
`PaperLib.Green.curveMoment (affineMap A c ∘ γ) a b =
  A.toLinearMap.det • (A (PaperLib.Green.curveMoment γ a b) + TauCeti.signedArea γ a b • c)`. -/
theorem curveMoment_affineMap (A : ℂ →L[ℝ] ℂ) (c : ℂ)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    curveMoment (affineMap A c ∘ γ) a b =
      A.toLinearMap.det • (A (curveMoment γ a b) + TauCeti.signedArea γ a b • c) := by
  have hγA : AbsolutelyContinuousOnInterval (affineMap A c ∘ γ) a b :=
    absolutelyContinuousOnInterval_affineMap A c hγ
  have hint_m := integrable_windingWeight_smul_id hγ hclosed
  have hint_w := hγ.integrable_windingWeight hclosed
  have hlin : ∫ z : ℂ, windingWeight γ a b z • A z = A (curveMoment γ a b) := by
    rw [curveMoment_eq_integral_windingWeight hγ hclosed, ← A.integral_comp_comm hint_m]
    congr 1; ext z; exact (A.map_smul (windingWeight γ a b z) z).symm
  have hconst : ∫ z : ℂ, windingWeight γ a b z • c = TauCeti.signedArea γ a b • c := by
    rw [integral_smul_const, ← TauCeti.signedArea_eq_integral_windingWeight hγ hclosed]
  have hA_int : Integrable (fun z : ℂ ↦ windingWeight γ a b z • A z) :=
    (A.integrable_comp hint_m).congr (Filter.Eventually.of_forall fun z ↦ A.map_smul _ _)
  have hsplit : (fun z : ℂ ↦ windingWeight γ a b z • affineMap A c z) =
      fun z : ℂ ↦ windingWeight γ a b z • A z + windingWeight γ a b z • c := by
    ext z; rw [affineMap_apply, smul_add]
  have hint_aff : Integrable (fun z : ℂ ↦ windingWeight γ a b z • affineMap A c z) :=
    hsplit ▸ hA_int.add (hint_w.smul_const c)
  have hsum : ∫ z : ℂ, A.toLinearMap.det • (windingWeight γ a b z • affineMap A c z) =
      A.toLinearMap.det • (A (curveMoment γ a b) + TauCeti.signedArea γ a b • c) := by
    rw [integral_smul, hsplit, integral_add hA_int (hint_w.smul_const c), hlin, hconst]
  rw [← hsum]
  have hint_rhs : Integrable
      (fun z : ℂ ↦ A.toLinearMap.det • (windingWeight γ a b z • affineMap A c z)) :=
    hint_aff.smul A.toLinearMap.det
  apply Complex.ext
  · rw [curveMoment_re_eq_circulation _ a b hγA,
      integral_circulationFun_affineMap_eq_windingWeight A c hγ hclosed
        contDiff_momentReP contDiff_momentReQ,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_rhs]
    congr 1; ext z
    rw [curl_momentReField]
    simp only [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  · rw [curveMoment_im_eq_circulation _ a b hγA,
      integral_circulationFun_affineMap_eq_windingWeight A c hγ hclosed
        contDiff_momentImP contDiff_momentImQ,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_rhs]
    congr 1; ext z
    rw [curl_momentImField]
    simp only [Complex.imCLM_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    ring

/-- **Invertible affine equivariance of the planar centroid:** for any `A : ℂ →L[ℝ] ℂ` with
`A.toLinearMap.det ≠ 0`, any translation `c : ℂ`, and any closed absolutely continuous curve `γ`
with `TauCeti.signedArea γ a b ≠ 0`, the centroid transforms equivariantly:
`PaperLib.Green.curveCentroid (affineMap A c ∘ γ) a b =
  affineMap A c (PaperLib.Green.curveCentroid γ a b)`. -/
theorem curveCentroid_affineMap (A : ℂ →L[ℝ] ℂ) (c : ℂ)
    (hdet : A.toLinearMap.det ≠ 0)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (harea : TauCeti.signedArea γ a b ≠ 0) :
    curveCentroid (affineMap A c ∘ γ) a b = affineMap A c (curveCentroid γ a b) := by
  rw [curveCentroid_def, signedArea_affineMap A c hγ hclosed,
    curveMoment_affineMap A c hγ hclosed, affineMap_apply, curveCentroid_def, A.map_smul,
    mul_inv, mul_smul (A.toLinearMap.det)⁻¹ (TauCeti.signedArea γ a b)⁻¹, smul_comm,
    inv_smul_smul₀ hdet, smul_add, inv_smul_smul₀ harea]

/-- Translation equivariance of `PaperLib.Green.curveCentroid` for closed absolutely continuous
curves of nonzero signed area. -/
theorem curveCentroid_add_const (c : ℂ)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (harea : TauCeti.signedArea γ a b ≠ 0) :
    curveCentroid (fun t ↦ γ t + c) a b = curveCentroid γ a b + c := by
  have heq : (fun t ↦ γ t + c) = affineMap (ContinuousLinearMap.id ℝ ℂ) c ∘ γ := by
    ext t; simp [affineMap_apply]
  rw [heq, curveCentroid_affineMap _ c (by simp) hγ hclosed harea, affineMap_apply]
  simp

/-- Complex similarity equivariance of `PaperLib.Green.curveCentroid` under multiplication by
`w ≠ 0` for closed absolutely continuous curves of nonzero signed area. -/
theorem curveCentroid_const_mul {w : ℂ} (hw : w ≠ 0)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (harea : TauCeti.signedArea γ a b ≠ 0) :
    curveCentroid (fun t ↦ w * γ t) a b = w * curveCentroid γ a b := by
  let A : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ w
  have heq : (fun t ↦ w * γ t) = affineMap A 0 ∘ γ := by ext t; simp [A, affineMap_apply]
  have hdet : A.toLinearMap.det ≠ 0 :=
    det_mul_left_complex w ▸ pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  rw [heq, curveCentroid_affineMap A 0 hdet hγ hclosed harea]; simp [A, affineMap_apply]

/-- Complex conjugation equivariance of `PaperLib.Green.curveCentroid` for closed absolutely
continuous curves of nonzero signed area. -/
theorem curveCentroid_conj
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (harea : TauCeti.signedArea γ a b ≠ 0) :
    curveCentroid (fun t ↦ conj (γ t)) a b = conj (curveCentroid γ a b) := by
  let A : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have heq : (fun t ↦ conj (γ t)) = affineMap A 0 ∘ γ := by ext t; simp [A, affineMap_apply]
  have hdet : A.toLinearMap.det ≠ 0 := by rw [det_conjCLE_complex]; norm_num
  rw [heq, curveCentroid_affineMap A 0 hdet hγ hclosed harea]; simp [A, affineMap_apply]

/-- The bounded Jordan inside `filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)` of any simple closed
absolutely continuous curve on `[a, b]` (`a < b`) has strictly positive finite Lebesgue area. -/
theorem volume_real_filledHull_sdiff_pos
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b)) :
    0 < volume.real (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) := by
  have hC : TauCeti.IsJordanCurve (γ '' uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact TauCeti.isJordanCurve_image_Icc hab (uIcc_of_le hab.le ▸ hγ.continuousOn) hclosed hinj
  exact hC.measureReal_filledHull_sdiff_pos

/-- **Jordan-domain barycenter identity:** for any simple closed absolutely continuous curve `γ`
on `[a, b]` (`a < b`), the boundary centroid `PaperLib.Green.curveCentroid γ a b` equals the
geometric Lebesgue barycenter `(volume.real Ω)⁻¹ • ∫ z in Ω, z` of the bounded inside
`Ω = filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)`, independent of the orientation sign
`jordanSign γ a b ∈ {1, -1}`. -/
theorem curveCentroid_eq_barycenter_filledHull_sdiff
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b)) :
    curveCentroid γ a b =
      (volume.real (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)))⁻¹ •
        ∫ z in TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b), z := by
  let Ω := TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
  let σ : ℝ := (Contour.jordanSign γ a b : ℝ)
  have hΩ : MeasurableSet Ω :=
    (IsClosed.isOpen_filledHull_sdiff
      (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed).measurableSet
  have hσ_ne : σ ≠ 0 := Int.cast_ne_zero.mpr (hγ.jordanSign_ne_zero hab hclosed hinj)
  have harea : TauCeti.signedArea γ a b = σ * volume.real Ω :=
    hγ.signedArea_eq_jordanSign_mul_volume_real hab hclosed hinj
  have hmom : curveMoment γ a b = σ • ∫ z in Ω, z := by
    rw [curveMoment_eq_integral_windingWeight hγ hclosed]
    have hw : (fun z : ℂ ↦ windingWeight γ a b z • z) = Ω.indicator (fun z ↦ σ • z) := by
      rw [hγ.windingWeight_eq_indicator_jordanSign hab hclosed hinj]
      ext z
      by_cases hz : z ∈ Ω
      · rw [indicator_of_mem hz, indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_smul]
    rw [hw, integral_indicator hΩ, integral_smul]
  rw [curveCentroid_def, harea, hmom, mul_inv, mul_smul, smul_comm σ⁻¹, inv_smul_smul₀ hσ_ne]

end AffineEquivarianceAndJordan

section PolarMomentAndSteiner

variable {γ : ℝ → ℂ} {a b : ℝ}

/-- For a closed absolutely continuous curve `γ`, the second polar area moment integrand
`z ↦ windingWeight γ a b z * ‖z‖ ^ 2` is Lebesgue integrable on `ℂ`. -/
theorem integrable_windingWeight_mul_norm_sq
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    Integrable (fun z : ℂ ↦ windingWeight γ a b z * ‖z‖ ^ 2) :=
  integrable_windingWeight_mul_continuous hγ hclosed (continuous_norm.pow 2)

private lemma curvePolarMoment_eq_circulation (γ : ℝ → ℂ) (a b : ℝ) :
    curvePolarMoment γ a b = ∫ t in a..b, circulationFun polarP polarQ γ t := by
  rw [curvePolarMoment_def, ← intervalIntegral.integral_div]
  congr 1; ext t
  rw [circulationFun_eq_oneForm, oneForm_apply, polarP, polarQ]
  ring

/-- **Winding-weighted representation of the second polar area moment:** for any closed absolutely
continuous curve `γ`,
`PaperLib.Green.curvePolarMoment γ a b = ∫ z, windingWeight γ a b z * ‖z‖ ^ 2`. -/
theorem curvePolarMoment_eq_integral_windingWeight
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    curvePolarMoment γ a b = ∫ z : ℂ, windingWeight γ a b z * ‖z‖ ^ 2 := by
  rw [curvePolarMoment_eq_circulation, green_ac_all hγ hclosed contDiff_polarP contDiff_polarQ]
  simp_rw [curl_polarMomentField]

private lemma real_inner_continuousLinearMap (p : ℂ) :
    ∃ L : ℂ →L[ℝ] ℝ, ∀ z : ℂ, L z = ⟪z, p⟫_ℝ :=
  ⟨p.re • Complex.reCLM + p.im • Complex.imCLM, fun z ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring⟩

/-- **General shift law for the second polar area moment:** shifting a closed absolutely continuous
curve by `-p` transforms `PaperLib.Green.curvePolarMoment` quadratically via
`PaperLib.Green.curveMoment` and `TauCeti.signedArea`:
`PaperLib.Green.curvePolarMoment (γ - p) =
  PaperLib.Green.curvePolarMoment γ - 2 * ⟪PaperLib.Green.curveMoment γ, p⟫_ℝ +
    TauCeti.signedArea γ * ‖p‖ ^ 2`. -/
theorem curvePolarMoment_sub_const (p : ℂ)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    curvePolarMoment (fun t ↦ γ t - p) a b =
      curvePolarMoment γ a b - 2 * ⟪curveMoment γ a b, p⟫_ℝ +
        TauCeti.signedArea γ a b * ‖p‖ ^ 2 := by
  have heq_curve : (fun t ↦ γ t - p) = affineMap (ContinuousLinearMap.id ℝ ℂ) (-p) ∘ γ := by
    ext t; simp [affineMap_apply, sub_eq_add_neg]
  rw [heq_curve, curvePolarMoment_eq_circulation,
    integral_circulationFun_affineMap_eq_windingWeight _ (-p) hγ hclosed
      contDiff_polarP contDiff_polarQ]
  have hcurl_shift : ∀ z : ℂ,
      (ContinuousLinearMap.id ℝ ℂ).toLinearMap.det *
        curl polarP polarQ (affineMap (ContinuousLinearMap.id ℝ ℂ) (-p) z) = ‖z - p‖ ^ 2 := by
    intro z
    rw [curl_polarMomentField]
    simp [affineMap_apply, sub_eq_add_neg]
  simp_rw [hcurl_shift, norm_sub_sq_real]
  obtain ⟨L, hL⟩ := real_inner_continuousLinearMap p
  have hint1 := integrable_windingWeight_mul_norm_sq hγ hclosed
  have hint_m := integrable_windingWeight_smul_id hγ hclosed
  have heqL : (fun z : ℂ ↦ windingWeight γ a b z * (2 * ⟪z, p⟫_ℝ)) =
      fun z : ℂ ↦ 2 * L (windingWeight γ a b z • z) := by
    ext z; rw [L.map_smul, smul_eq_mul, hL]; ring
  have hint2 : Integrable (fun z : ℂ ↦ windingWeight γ a b z * (2 * ⟪z, p⟫_ℝ)) :=
    heqL ▸ (L.integrable_comp hint_m).const_mul 2
  have hint3 := (hγ.integrable_windingWeight hclosed).mul_const (‖p‖ ^ 2)
  have hexpand : ∀ z : ℂ,
      windingWeight γ a b z * (‖z‖ ^ 2 - 2 * ⟪z, p⟫_ℝ + ‖p‖ ^ 2) =
        (windingWeight γ a b z * ‖z‖ ^ 2 - windingWeight γ a b z * (2 * ⟪z, p⟫_ℝ)) +
          windingWeight γ a b z * ‖p‖ ^ 2 := fun z ↦ by ring
  simp_rw [hexpand]
  rw [integral_add (f := fun z : ℂ ↦ windingWeight γ a b z * ‖z‖ ^ 2 -
        windingWeight γ a b z * (2 * ⟪z, p⟫_ℝ))
      (g := fun z : ℂ ↦ windingWeight γ a b z * ‖p‖ ^ 2) (hint1.sub hint2) hint3,
    integral_sub hint1 hint2, ← curvePolarMoment_eq_integral_windingWeight hγ hclosed,
    heqL, MeasureTheory.integral_const_mul, L.integral_comp_comm hint_m,
    ← curveMoment_eq_integral_windingWeight hγ hclosed, hL]
  have hconst_int : (∫ z : ℂ, windingWeight γ a b z * ‖p‖ ^ 2) =
      TauCeti.signedArea γ a b * ‖p‖ ^ 2 := by
    rw [integral_mul_const, ← TauCeti.signedArea_eq_integral_windingWeight hγ hclosed]
  rw [hconst_int]

/-- **Steiner's parallel-axis theorem:** for any closed absolutely continuous curve `γ` with
`TauCeti.signedArea γ a b ≠ 0` and any reference point `p : ℂ`,
`PaperLib.Green.curvePolarMoment (γ - p) =
  PaperLib.Green.curvePolarMoment (γ - PaperLib.Green.curveCentroid γ) +
    TauCeti.signedArea γ * ‖PaperLib.Green.curveCentroid γ - p‖ ^ 2`. -/
theorem curvePolarMoment_sub_eq_add_sq (p : ℂ)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (harea : TauCeti.signedArea γ a b ≠ 0) :
    curvePolarMoment (fun t ↦ γ t - p) a b =
      curvePolarMoment (fun t ↦ γ t - curveCentroid γ a b) a b +
        TauCeti.signedArea γ a b * ‖curveCentroid γ a b - p‖ ^ 2 := by
  have hM : curveMoment γ a b = TauCeti.signedArea γ a b • curveCentroid γ a b := by
    rw [curveCentroid_def, smul_inv_smul₀ harea]
  rw [curvePolarMoment_sub_const p hγ hclosed,
    curvePolarMoment_sub_const (curveCentroid γ a b) hγ hclosed,
    hM, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_sub_sq_real]
  ring

/-- **Centroidal optimality (inequality):** when `0 < TauCeti.signedArea γ a b`, the second polar
area moment of a closed absolutely continuous curve is minimized at
`PaperLib.Green.curveCentroid γ a b`. -/
theorem curvePolarMoment_sub_centroid_le (p : ℂ)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (harea : 0 < TauCeti.signedArea γ a b) :
    curvePolarMoment (fun t ↦ γ t - curveCentroid γ a b) a b ≤
      curvePolarMoment (fun t ↦ γ t - p) a b := by
  rw [curvePolarMoment_sub_eq_add_sq p hγ hclosed harea.ne']
  exact le_add_of_nonneg_right (mul_nonneg harea.le (sq_nonneg _))

/-- **Centroidal optimality (uniqueness):** when `0 < TauCeti.signedArea γ a b`, the shifted second
polar area moment about `p` equals the centroidal polar moment if and only if
`p = PaperLib.Green.curveCentroid γ a b`. -/
theorem curvePolarMoment_sub_eq_centroid_iff (p : ℂ)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (harea : 0 < TauCeti.signedArea γ a b) :
    curvePolarMoment (fun t ↦ γ t - p) a b =
      curvePolarMoment (fun t ↦ γ t - curveCentroid γ a b) a b ↔
        p = curveCentroid γ a b := by
  rw [curvePolarMoment_sub_eq_add_sq p hγ hclosed harea.ne', add_eq_left,
    mul_eq_zero, or_iff_right harea.ne', sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

end PolarMomentAndSteiner

section CircleEvaluations

private lemma circleMap_closed (c : ℂ) (R : ℝ) : circleMap c R 0 = circleMap c R (2 * π) := by
  simpa using ((periodic_circleMap c R) 0).symm

private lemma signedArea_circleMap_zero_two_pi (c : ℂ) (R : ℝ) :
    TauCeti.signedArea (circleMap c R) 0 (2 * π) = π * R ^ 2 := by
  simpa using TauCeti.signedArea_circleMap c R 0

/-- Concrete evaluation of the first planar area moment on the circle `circleMap c R` (`0 < R`)
over `[0, 2π]`: `PaperLib.Green.curveMoment (circleMap c R) 0 (2 * π) = (π * R ^ 2) • c`. -/
theorem curveMoment_circleMap (c : ℂ) {R : ℝ} (hR : 0 < R) :
    curveMoment (circleMap c R) 0 (2 * π) = (π * R ^ 2) • c := by
  have hγ0 := TauCeti.absolutelyContinuousOnInterval_circleMap 0 R 0 (2 * π)
  have hcl0 := circleMap_closed 0 R
  have hm0 : curveMoment (circleMap 0 R) 0 (2 * π) = 0 := by
    rw [curveMoment_eq_neg_I_div_two_mul_integral hγ0 hcl0]
    have hcongr : ∀ t : ℝ, (‖circleMap 0 R t‖ ^ 2 : ℂ) * deriv (circleMap 0 R) t =
        (R ^ 2 : ℂ) * deriv (circleMap 0 R) t := fun t ↦ by
      rw [norm_circleMap_zero, abs_of_pos hR]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const_mul]
    have hftc : (∫ t in (0 : ℝ)..(2 * π), deriv (circleMap 0 R) t) =
        circleMap 0 R (2 * π) - circleMap 0 R 0 := by
      simpa only [deriv_circleMap] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_circleMap 0 R t)
        (((continuous_circleMap 0 R).mul continuous_const).intervalIntegrable 0 (2 * π))
    rw [hftc, hcl0, sub_self, mul_zero, mul_zero]
  have heq : circleMap c R = affineMap (ContinuousLinearMap.id ℝ ℂ) c ∘ circleMap 0 R := by
    ext t; simp [circleMap, affineMap_apply, add_comm]
  rw [heq, curveMoment_affineMap _ c hγ0 hcl0, hm0, signedArea_circleMap_zero_two_pi]
  simp

/-- Concrete evaluation of the planar centroid on the circle `circleMap c R` (`0 < R`) over
`[0, 2π]`: `PaperLib.Green.curveCentroid (circleMap c R) 0 (2 * π) = c`. -/
theorem curveCentroid_circleMap (c : ℂ) {R : ℝ} (hR : 0 < R) :
    curveCentroid (circleMap c R) 0 (2 * π) = c := by
  rw [curveCentroid_def, signedArea_circleMap_zero_two_pi, curveMoment_circleMap c hR,
    inv_smul_smul₀ (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hR.ne'))]

/-- Concrete evaluation of the second polar area moment on the circle `circleMap c R` (`0 < R`)
over `[0, 2π]`:
`PaperLib.Green.curvePolarMoment (circleMap c R) 0 (2 * π) =
  π * R ^ 4 / 2 + π * R ^ 2 * ‖c‖ ^ 2`. -/
theorem curvePolarMoment_circleMap (c : ℂ) {R : ℝ} (hR : 0 < R) :
    curvePolarMoment (circleMap c R) 0 (2 * π) =
      π * R ^ 4 / 2 + π * R ^ 2 * ‖c‖ ^ 2 := by
  have harea_ne : TauCeti.signedArea (circleMap c R) 0 (2 * π) ≠ 0 := by
    rw [signedArea_circleMap_zero_two_pi]
    exact mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hR.ne')
  have hsteiner := curvePolarMoment_sub_eq_add_sq 0
    (TauCeti.absolutelyContinuousOnInterval_circleMap c R 0 (2 * π))
    (circleMap_closed c R) harea_ne
  simp only [sub_zero] at hsteiner
  have hsub : (fun t ↦ circleMap c R t - c) = circleMap 0 R :=
    funext (circleMap_sub_center c R)
  rw [hsteiner, curveCentroid_circleMap c hR, signedArea_circleMap_zero_two_pi, hsub]
  have hp0 : curvePolarMoment (circleMap 0 R) 0 (2 * π) = π * R ^ 4 / 2 := by
    rw [curvePolarMoment_def]
    have hint : ∀ t : ℝ, ‖circleMap 0 R t‖ ^ 2 *
        ((circleMap 0 R t).re * (deriv (circleMap 0 R) t).im -
          (circleMap 0 R t).im * (deriv (circleMap 0 R) t).re) =
        R ^ 2 * (2 * circulationFun Examples.areaP Examples.areaQ (circleMap 0 R) t) := fun t ↦ by
      rw [norm_circleMap_zero, sq_abs, circulationFun_eq_oneForm, oneForm_apply,
        Examples.areaP_apply, Examples.areaQ_apply]
      ring
    simp_rw [hint, Examples.circulationFun_area_circleMap]
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]; ring
  rw [hp0]

end CircleEvaluations

end PaperLib.Green
