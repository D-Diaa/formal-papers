/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.MeasureTheory.TangentialDerivative.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import PaperLib.Analysis.Calculus.Homogeneous
import PaperLib.Geometry.MeasureTheory.EssentialBoundary
import PaperLib.Geometry.MeasureTheory.SphericalPoincare.Smooth
import PaperLib.Geometry.MeasureTheory.TangentialDerivative.Rademacher
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Sharp Spherical Poincaré Inequalities for Lipschitz Functions

This module extends the sharp first-mode ($\lambda_1 = n - 1$) and second-mode /
barycenter-orthogonal ($\lambda_2 = 2 n$) spherical Poincaré inequalities from
`PaperLib.Geometry.MeasureTheory.SphericalPoincare.Smooth` to functions
`u : E → ℝ` that are Lipschitz on the unit sphere `Metric.sphere (0 : E) 1`, expressed in terms
of the intrinsic approximate tangential derivative `MeasureTheory.approxTangentialFDeriv`.

## Main declarations

* **Spherical integrability and barycenter helpers**:
  `MeasureTheory.integrableOn_sphere_of_lipschitzOnWith`,
  `MeasureTheory.integrableOn_sphere_sq_of_lipschitzOnWith`,
  `MeasureTheory.integrableOn_sphere_smul_of_lipschitzOnWith`,
  `MeasureTheory.integrableOn_sphere_norm_approxTangentialFDeriv_sq_of_lipschitzOnWith`,
  `MeasureTheory.integral_toSphere_smul_eq_zero_iff`,
  `MeasureTheory.integral_sphere_smul_eq_zero_iff`.
* **First-mode and second-mode Lipschitz spherical Poincaré inequalities**:
  `MeasureTheory.poincare_toSphere_of_lipschitzOnWith`,
  `MeasureTheory.poincare_toSphere_of_lipschitzOnWith_of_integral_eq_zero`,
  `MeasureTheory.poincare_toSphere_secondMode_general_of_lipschitzOnWith`,
  `MeasureTheory.poincare_toSphere_secondMode_of_lipschitzOnWith`,
  `MeasureTheory.poincare_toSphere_secondMode_of_lipschitzOnWith_of_barycenter_eq_zero`,
  `MeasureTheory.poincare_toSphere_euclideanSpace_secondMode_of_lipschitzOnWith`,
  `MeasureTheory.poincare_sphere_of_lipschitzOnWith`,
  `MeasureTheory.poincare_sphere_of_lipschitzOnWith_of_integral_eq_zero`,
  `MeasureTheory.poincare_sphere_secondMode_of_lipschitzOnWith`,
  `MeasureTheory.poincare_sphere_secondMode_of_lipschitzOnWith_of_barycenter_eq_zero`,
  `MeasureTheory.poincare_sphere_euclideanSpace_secondMode_of_lipschitzOnWith`.
-/

open Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped Convolution ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Smooth Radial Cutoff and Compactly Supported Lipschitz Extension -/

section RadialExtension

private noncomputable def radialCutoff (r : ℝ) : ℝ :=
  Real.smoothTransition (4 * r - 1) * (1 - Real.smoothTransition (2 * r - 3))

private lemma radialCutoff_contDiff : ContDiff ℝ ∞ radialCutoff :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

private lemma radialCutoff_zero_of_le_quarter {r : ℝ} (hr : r ≤ 1 / 4) : radialCutoff r = 0 := by
  rw [radialCutoff, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private lemma radialCutoff_zero_of_two_le {r : ℝ} (hr : 2 ≤ r) : radialCutoff r = 0 := by
  rw [radialCutoff, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero]

private lemma radialCutoff_one_of_mem_Icc {r : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ 3 / 2) :
    radialCutoff r = 1 := by
  rw [radialCutoff, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

private lemma radialCutoff_mem_Icc (r : ℝ) : 0 ≤ radialCutoff r ∧ radialCutoff r ≤ 1 := by
  have h2 := Real.smoothTransition.le_one (4 * r - 1)
  have h3 := Real.smoothTransition.nonneg (2 * r - 3)
  have h4 := Real.smoothTransition.le_one (2 * r - 3)
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (by linarith),
    (mul_le_of_le_one_left (by linarith) h2).trans (by linarith)⟩

private lemma exists_lipschitzWith_radialCutoff : ∃ C : ℝ≥0, LipschitzWith C radialCutoff := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (radialCutoff_contDiff.continuous_deriv (by simp)).continuousOn
  let M : ℝ≥0 := ⟨max M₀ 0, le_max_right _ _⟩
  refine ⟨M, lipschitzWith_of_nnNorm_deriv_le (radialCutoff_contDiff.differentiable (by simp))
    fun r ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  by_cases hr : r ∈ Icc (1 / 4 : ℝ) 2
  · exact (hM₀ r hr).trans (le_max_left _ _)
  · have h0 : deriv radialCutoff r = 0 := by
      have hev : radialCutoff =ᶠ[𝓝 r] fun _ ↦ 0 := by
        rcases not_and_or.mp hr with hr1 | hr2
        · exact Filter.Eventually.mono (isOpen_Iio.mem_nhds (not_le.mp hr1))
            fun _ hs ↦ radialCutoff_zero_of_le_quarter hs.le
        · exact Filter.Eventually.mono (isOpen_Ioi.mem_nhds (not_le.mp hr2))
            fun _ hs ↦ radialCutoff_zero_of_two_le hs.le
      rw [hev.deriv_eq, deriv_const]
    simp [h0]

private noncomputable def radExtend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (y : E) : ℝ := by
  classical exact if y = 0 then 0 else radialCutoff ‖y‖ * u (‖y‖⁻¹ • y)

private lemma radExtend_eq_of_mem_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) {y : E} (hy1 : 1 / 2 ≤ ‖y‖) (hy2 : ‖y‖ ≤ 3 / 2) :
    radExtend u y = u (‖y‖⁻¹ • y) := by
  simp [radExtend, norm_ne_zero_iff.mp (by linarith : ‖y‖ ≠ 0),
    radialCutoff_one_of_mem_Icc hy1 hy2]

private lemma radExtend_eq_on_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) {x : E} (hx : x ∈ sphere (0 : E) 1) : radExtend u x = u x := by
  have hx1 : ‖x‖ = 1 := by simpa using hx
  rw [radExtend_eq_of_mem_Icc u (by linarith) (by linarith), hx1, inv_one, one_smul]

private lemma radExtend_zero_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) {y : E} (hy : ‖y‖ ≤ 1 / 4) : radExtend u y = 0 := by
  by_cases hy0 : y = 0 <;> simp [radExtend, hy0, radialCutoff_zero_of_le_quarter hy]

private lemma norm_unit_sub_unit_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y₁ y₂ : E} (h1 : 1 / 4 < ‖y₁‖) (h2 : 1 / 4 < ‖y₂‖) :
    ‖‖y₁‖⁻¹ • y₁ - ‖y₂‖⁻¹ • y₂‖ ≤ 8 * ‖y₁ - y₂‖ := by
  have h1pos : 0 < ‖y₁‖ := by linarith
  have h2pos : 0 < ‖y₂‖ := by linarith
  have hinv_le : ‖y₁‖⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ h1pos).mpr (by linarith)
  have hdec : ‖y₁‖⁻¹ • y₁ - ‖y₂‖⁻¹ • y₂ = ‖y₁‖⁻¹ • (y₁ - y₂) + (‖y₁‖⁻¹ - ‖y₂‖⁻¹) • y₂ := by
    rw [smul_sub, sub_smul]; abel
  have h1' : ‖‖y₁‖⁻¹ • (y₁ - y₂)‖ ≤ 4 * ‖y₁ - y₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1pos.le)]
    exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
  have h2' : ‖(‖y₁‖⁻¹ - ‖y₂‖⁻¹) • y₂‖ ≤ 4 * ‖y₁ - y₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, show ‖y₁‖⁻¹ - ‖y₂‖⁻¹ = (‖y₂‖ - ‖y₁‖) / (‖y₁‖ * ‖y₂‖) by
      field_simp [h1pos.ne', h2pos.ne'], abs_div, abs_of_pos (mul_pos h1pos h2pos)]
    have hinv_diff : |‖y₂‖ - ‖y₁‖| / (‖y₁‖ * ‖y₂‖) * ‖y₂‖ = ‖y₁‖⁻¹ * |‖y₁‖ - ‖y₂‖| := by
      rw [abs_sub_comm]; field_simp [h1pos.ne', h2pos.ne']
    rw [hinv_diff]
    exact (mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le y₁ y₂) (by norm_num))
  exact (hdec ▸ norm_add_le _ _).trans ((add_le_add h1' h2').trans_eq (by ring))

private lemma exists_lipschitzWith_radExtend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzOnWith K u (sphere (0 : E) 1)) :
    ∃ Kv : ℝ≥0, LipschitzWith Kv (radExtend u) := by
  obtain ⟨Cχ, hCχ⟩ := exists_lipschitzWith_radialCutoff
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hu.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  refine ⟨⟨(Cχ : ℝ) * M + 8 * (K : ℝ), by positivity⟩, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  have hχ_diff (a b : E) : |radialCutoff ‖a‖ - radialCutoff ‖b‖| ≤ (Cχ : ℝ) * ‖a - b‖ :=
    (hCχ.dist_le_mul _ _).trans (by gcongr; rw [Real.dist_eq]; exact abs_norm_sub_norm_le a b)
  have hmem {y : E} (hy : 1 / 4 < ‖y‖) : ‖y‖⁻¹ • y ∈ sphere (0 : E) 1 := by
    simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
      inv_mul_cancel₀ (by linarith : ‖y‖ ≠ 0)]
  have hzero {a b : E} (ha : ‖a‖ ≤ 1 / 4) (hb : 1 / 4 < ‖b‖) :
      |radExtend u a - radExtend u b| ≤ ((Cχ : ℝ) * M + 8 * (K : ℝ)) * ‖a - b‖ := by
    rw [radExtend_zero_of_norm_le u ha, show radExtend u b = radialCutoff ‖b‖ * u (‖b‖⁻¹ • b) by
      simp [radExtend, norm_ne_zero_iff.mp (by linarith : ‖b‖ ≠ 0)], zero_sub, abs_neg, abs_mul]
    have hχb : |radialCutoff ‖b‖| ≤ (Cχ : ℝ) * ‖a - b‖ := by
      simpa [radialCutoff_zero_of_le_quarter ha, abs_sub_comm] using hχ_diff a b
    have hK0 : 0 ≤ (K : ℝ) := K.2
    exact (mul_le_mul hχb ((hM₀ _ (hmem hb)).trans (le_max_left _ _)) (abs_nonneg _)
      (by positivity)).trans (by nlinarith [norm_nonneg (a - b)])
  rw [Real.dist_eq, dist_eq_norm]
  by_cases h1 : ‖y₁‖ ≤ 1 / 4 <;> by_cases h2 : ‖y₂‖ ≤ 1 / 4
  · rw [radExtend_zero_of_norm_le u h1, radExtend_zero_of_norm_le u h2, sub_self, abs_zero]
    exact mul_nonneg (add_nonneg (mul_nonneg Cχ.2 hM_nn) (mul_nonneg (by norm_num) K.2))
      (norm_nonneg _)
  · exact hzero h1 (not_le.mp h2)
  · rw [abs_sub_comm, norm_sub_rev]; exact hzero h2 (not_le.mp h1)
  · have h1' : 1 / 4 < ‖y₁‖ := not_le.mp h1
    have h2' : 1 / 4 < ‖y₂‖ := not_le.mp h2
    simp only [radExtend, norm_ne_zero_iff.mp (by linarith : ‖y₁‖ ≠ 0),
      norm_ne_zero_iff.mp (by linarith : ‖y₂‖ ≠ 0), ↓reduceIte]
    have hu_diff : |u (‖y₁‖⁻¹ • y₁) - u (‖y₂‖⁻¹ • y₂)| ≤ 8 * (K : ℝ) * ‖y₁ - y₂‖ := by
      have hd := hu.dist_le_mul _ (hmem h1') _ (hmem h2')
      rw [Real.dist_eq, dist_eq_norm] at hd
      exact hd.trans (le_of_le_of_eq
        (mul_le_mul_of_nonneg_left (norm_unit_sub_unit_le h1' h2') K.2) (by ring))
    have hχ2 : |radialCutoff ‖y₂‖| ≤ 1 :=
      (abs_of_nonneg (radialCutoff_mem_Icc _).1).trans_le (radialCutoff_mem_Icc _).2
    rw [show radialCutoff ‖y₁‖ * u (‖y₁‖⁻¹ • y₁) - radialCutoff ‖y₂‖ * u (‖y₂‖⁻¹ • y₂) =
        (radialCutoff ‖y₁‖ - radialCutoff ‖y₂‖) * u (‖y₁‖⁻¹ • y₁) +
          radialCutoff ‖y₂‖ * (u (‖y₁‖⁻¹ • y₁) - u (‖y₂‖⁻¹ • y₂)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add
      (mul_le_mul (hχ_diff y₁ y₂) ((hM₀ _ (hmem h1')).trans (le_max_left M₀ 0))
        (abs_nonneg _) (by positivity))
      (mul_le_mul hχ2 hu_diff (abs_nonneg _) zero_le_one)).trans_eq ?_
    change _ = ((Cχ : ℝ) * max M₀ 0 + 8 * (K : ℝ)) * ‖y₁ - y₂‖
    ring

end RadialExtension

/-! ### Section 2: Spherical Measure Bridges, Tangential Identification, and Mollification -/

section MollificationAndSlicing

private lemma integral_sphere_restrict_eq_toSphere {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) :
    ∫ x in sphere (0 : E) 1, g x ∂μHE[finrank ℝ E - 1] =
      ∫ x : sphere (0 : E) 1, g x.1 ∂(volume : Measure E).toSphere := by
  rw [euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map]

private lemma average_sphere_restrict_eq_toSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : E → ℝ) : (⨍ x in sphere (0 : E) 1, g x ∂μHE[finrank ℝ E - 1]) =
      ⨍ x : sphere (0 : E) 1, g x.1 ∂(volume : Measure E).toSphere := by
  rw [average, average, Measure.restrict_apply_univ, euclideanHausdorffMeasure_sphere_zero_one,
    ← Measure.toSphere_apply_univ, integral_smul_measure, integral_smul_measure,
    integral_sphere_restrict_eq_toSphere]

private lemma integrableOn_sphere_iff_toSphere {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] (g : E → F) :
    IntegrableOn g (sphere (0 : E) 1) μHE[finrank ℝ E - 1] ↔
      Integrable (fun x : sphere (0 : E) 1 ↦ g x.1) (volume : Measure E).toSphere := by
  rw [IntegrableOn, euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integrable_map_iff]; rfl

private lemma integrable_toSphere_of_continuousOn {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] {g : E → F}
    (hg : ContinuousOn g (sphere (0 : E) 1)) :
    Integrable (fun x : sphere (0 : E) 1 ↦ g x.1) (volume : Measure E).toSphere :=
  (hg.comp_continuous continuous_subtype_val fun x ↦ x.2).integrable_of_hasCompactSupport
    (.of_compactSpace _)

private lemma isFiniteMeasure_euclideanHausdorff_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsFiniteMeasure (μHE[finrank ℝ E - 1].restrict (sphere (0 : E) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal]
      exact ENNReal.ofReal_lt_top⟩

private lemma ae_toSphere_of_ae_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : E → Prop} (hP : ∀ᵐ x ∂μHE[finrank ℝ E - 1], x ∈ sphere (0 : E) 1 → P x) :
    ∀ᵐ x : sphere (0 : E) 1 ∂(volume : Measure E).toSphere, P x.1 := by
  have h1 := (ae_restrict_iff' isClosed_sphere.measurableSet).mpr hP
  rwa [euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).ae_map_iff] at h1

private lemma toDual_tangentialGrad_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) {x : E} (hx : ‖x‖ = 1) :
    (toDual ℝ E) (tangentialGrad f x) = (fderiv ℝ f x).comp ((ℝ ∙ x)ᗮ.starProjection) := by
  ext w
  have hmem : w - (ℝ ∙ x)ᗮ.starProjection w ∈ ℝ ∙ x := by
    have h := (ℝ ∙ x)ᗮ.sub_starProjection_mem_orthogonal w
    rwa [Submodule.orthogonal_orthogonal] at h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hcx : c = ⟪x, w⟫ := by
    have horth : ⟪x, (ℝ ∙ x)ᗮ.starProjection w⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (Submodule.starProjection_apply_mem _ w)
    have hin : ⟪x, w - (ℝ ∙ x)ᗮ.starProjection w⟫ = ⟪x, c • x⟫ := congrArg (⟪x, ·⟫) hc.symm
    rw [inner_sub_right, horth, sub_zero, real_inner_smul_right, real_inner_self_eq_norm_sq, hx,
      one_pow, mul_one] at hin
    exact hin.symm
  rw [ContinuousLinearMap.comp_apply, show (ℝ ∙ x)ᗮ.starProjection w = w - ⟪x, w⟫ • x by
      rw [← hcx, hc]; abel,
    map_sub, map_smul, smul_eq_mul, toDual_apply_apply, tangentialGrad_apply, inner_sub_left,
    real_inner_smul_left, inner_gradient_left, inner_gradient_left, mul_comm]

private lemma r_smul_fderiv_radExtend_eq_approxTangentialFDeriv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 1 ≤ finrank ℝ E) (u : E → ℝ)
    {r : ℝ} (hr1 : 1 / 2 < r) (hr2 : r < 3 / 2)
    {x : E} (hx : x ∈ sphere (0 : E) 1) (hd : DifferentiableAt ℝ (radExtend u) (r • x))
    (hL_uniq : ∀ L', IsApproxTangentialFDerivAt (finrank ℝ E - 1) u (sphere (0 : E) 1) L' x →
      L' = approxTangentialFDeriv (finrank ℝ E - 1) u (sphere (0 : E) 1) x) :
    r • fderiv ℝ (radExtend u) (r • x) =
      approxTangentialFDeriv (finrank ℝ E - 1) u (sphere (0 : E) 1) x := by
  have hx1 : ‖x‖ = 1 := by simpa using hx
  have hrpos : 0 < r := by linarith
  have hradial0 : fderiv ℝ (radExtend u) (r • x) x = 0 := by
    have hconst : (fun t : ℝ ↦ radExtend u (t • x)) =ᶠ[𝓝 r] fun _ ↦ u x := by
      filter_upwards [(isOpen_Ioo (a := 1 / 2) (b := 3 / 2)).mem_nhds ⟨hr1, hr2⟩] with t ht
      have hnt : ‖t • x‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1]), hx1, mul_one]
      rw [radExtend_eq_of_mem_Icc u (hnt.symm ▸ ht.1.le) (hnt.symm ▸ ht.2.le), hnt, smul_smul,
        inv_mul_cancel₀ (by linarith [ht.1] : t ≠ 0), one_smul]
    have hderiv1 : HasDerivAt (fun t : ℝ ↦ radExtend u (t • x))
        (fderiv ℝ (radExtend u) (r • x) x) r := by
      simpa [Function.comp_def] using
        hd.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).smul_const x)
    exact hderiv1.unique ((hasDerivAt_const r (u x)).congr_of_eventuallyEq hconst)
  have hcomp_proj : (r • fderiv ℝ (radExtend u) (r • x)).comp ((ℝ ∙ x)ᗮ.starProjection) =
      r • fderiv ℝ (radExtend u) (r • x) := by
    ext w
    have hmem : w - (ℝ ∙ x)ᗮ.starProjection w ∈ ℝ ∙ x := by
      have h := (ℝ ∙ x)ᗮ.sub_starProjection_mem_orthogonal w
      rwa [Submodule.orthogonal_orthogonal] at h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      show (ℝ ∙ x)ᗮ.starProjection w = w - c • x by rw [hc]; abel,
      map_sub, map_smul, hradial0, mul_zero, sub_zero]
  have hxR : x ∈ reducedBoundary volume (⊤ : Opens E) (ball (0 : E) 1) := by
    rwa [reducedBoundary_ball hn 0 one_pos]
  have hTan_raw := isApproximateTangentPlaneAt_reducedBoundary hn hxR
  rw [reducedBoundary_ball hn 0 one_pos, outerNormal_ball_eq_of_mem_sphere hn one_pos hx,
    inv_one, one_smul, sub_zero] at hTan_raw
  let g : E → ℝ := fun z ↦ radExtend u (r • z)
  have hg_fderiv : HasFDerivAt g (r • fderiv ℝ (radExtend u) (r • x)) x :=
    (hd.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)).congr_fderiv
      (by ext w; simp [smul_eq_mul])
  have hg_eq : EqOn g u (sphere (0 : E) 1) := fun z hz ↦ by
    have hnz : ‖r • z‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hrpos.le, show ‖z‖ = 1 by simpa using hz, mul_one]
    dsimp [g]; rw [radExtend_eq_of_mem_Icc u (hnz.symm ▸ hr1.le) (hnz.symm ▸ hr2.le), hnz,
      smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
  have hTan_g := hg_fderiv.isApproxTangentialFDerivAt hTan_raw
  rw [hcomp_proj, isApproxTangentialFDerivAt_congr hg_eq hx] at hTan_g
  exact hL_uniq _ hTan_g

private lemma clm_real_norm_sq_eq_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : E →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ k : Fin (finrank ℝ E), (L (stdOrthonormalBasis ℝ E k)) ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [((toDual ℝ E).symm.norm_map L).symm, ← real_inner_self_eq_norm_sq,
    ← b.sum_inner_mul_inner ((toDual ℝ E).symm L)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [real_inner_comm ((toDual ℝ E).symm L), toDual_symm_apply, sq]

private lemma norm_sq_le_one_add_eps {E : Type*} [NormedAddCommGroup E] {X Y : E} {ε : ℝ}
    (hε : 0 < ε) : ‖X‖ ^ 2 ≤ (1 + ε) * ‖Y‖ ^ 2 + (1 + ε⁻¹) * ‖X - Y‖ ^ 2 := by
  have htri : ‖X‖ ≤ ‖Y‖ + ‖X - Y‖ := by simpa using norm_add_le Y (X - Y)
  have hsq : ‖X‖ ^ 2 ≤ (‖Y‖ + ‖X - Y‖) ^ 2 := by
    nlinarith [norm_nonneg X, norm_nonneg Y, norm_nonneg (X - Y)]
  have hsq_e : √ε * √ε = ε := Real.mul_self_sqrt hε.le
  have hinv_e : (√ε)⁻¹ * (√ε)⁻¹ = ε⁻¹ := by rw [← mul_inv, hsq_e]
  have hprod : √ε * (√ε)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hε)
  have hcross : 2 * ‖Y‖ * ‖X - Y‖ ≤ ε * ‖Y‖ ^ 2 + ε⁻¹ * ‖X - Y‖ ^ 2 := by
    nlinarith [sq_nonneg (√ε * ‖Y‖ - (√ε)⁻¹ * ‖X - Y‖)]
  linarith

private lemma tendsto_annulus_L2_shrinking_convolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {v : E → ℝ} {Kv : ℝ≥0} (hLip_v : LipschitzWith Kv v)
    (ρ : ℕ → ContDiffBump (0 : E)) (hρ_out : Tendsto (fun i ↦ (ρ i).rOut) atTop (𝓝 0))
    (hρ_ratio : ∀ i, (ρ i).rOut = 2 * (ρ i).rIn) {A : Set E} (hA_fin : volume A < ⊤) :
    let w : ℕ → E → ℝ := fun i ↦ (ρ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v
    (∀ i, ContDiff ℝ ∞ (w i)) ∧
    (∀ i y, ‖fderiv ℝ (w i) y - fderiv ℝ v y‖ ^ 2 ≤ (finrank ℝ E : ℝ) * (2 * (Kv : ℝ)) ^ 2) ∧
    (∀ i, AEStronglyMeasurable (fun y ↦ ‖fderiv ℝ (w i) y - fderiv ℝ v y‖ ^ 2)
      (volume.restrict A)) ∧
    Tendsto (fun i ↦ ∫ y in A, ‖fderiv ℝ (w i) y - fderiv ℝ v y‖ ^ 2 ∂volume) atTop (𝓝 0) := by
  let w : ℕ → E → ℝ := fun i ↦ (ρ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v
  have hw_cd (i : ℕ) : ContDiff ℝ ∞ (w i) :=
    (ρ i).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ i).contDiff_normed hLip_v.continuous.locallyIntegrable
  let b := stdOrthonormalBasis ℝ E
  have hF_le (i : ℕ) (y : E) :
      ‖fderiv ℝ (w i) y - fderiv ℝ v y‖ ^ 2 ≤ (finrank ℝ E : ℝ) * (2 * (Kv : ℝ)) ^ 2 := by
    rw [clm_real_norm_sq_eq_sum]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    have hwi : ‖fderiv ℝ (w i) y (b k)‖ ≤ Kv := by
      simpa [b.orthonormal.1 k] using hLip_v.norm_fderiv_normed_convolution_apply_le (ρ i) y (b k)
    have hv_k : ‖fderiv ℝ v y (b k)‖ ≤ Kv := ((fderiv ℝ v y).le_opNorm _).trans (by
      simpa [b.orthonormal.1 k] using
        mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hLip_v) (norm_nonneg (b k)))
    have hdiff_k : |(fderiv ℝ (w i) y - fderiv ℝ v y) (b k)| ≤ 2 * (Kv : ℝ) := by
      rw [sub_apply, ← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans ((add_le_add hwi hv_k).trans_eq (by ring))
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg ((fderiv ℝ (w i) y - fderiv ℝ v y) (b k))]) hdiff_k
  have haesm_F (i : ℕ) :
      AEStronglyMeasurable (fun y ↦ ‖fderiv ℝ (w i) y - fderiv ℝ v y‖ ^ 2) (volume.restrict A) :=
    ((((hw_cd i).continuous_fderiv (by simp)).measurable.sub
      (measurable_fderiv ℝ v)).norm.pow_const 2).aestronglyMeasurable
  refine ⟨hw_cd, hF_le, haesm_F, ?_⟩
  have hae_k (k : Fin (finrank ℝ E)) : ∀ᵐ y ∂volume,
      Tendsto (fun i ↦ fderiv ℝ (w i) y (b k)) atTop (𝓝 (fderiv ℝ v y (b k))) := by
    have hconv := hLip_v.ae_tendsto_fderiv_normed_convolution_apply (μ := volume) hρ_out (C := 2)
      (Eventually.of_forall fun i ↦ (hρ_ratio i).le) (b k)
    filter_upwards [hLip_v.ae_differentiableAt, hconv] with y hd hy; rwa [← hd.lineDeriv_eq_fderiv]
  have hae_conv : ∀ᵐ y ∂(volume.restrict A),
      Tendsto (fun i ↦ ‖fderiv ℝ (w i) y - fderiv ℝ v y‖ ^ 2) atTop (𝓝 0) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_all_iff.mpr hae_k] with y hy
    simp_rw [clm_real_norm_sq_eq_sum]
    have hsum : Tendsto (fun i ↦ ∑ k : Fin (finrank ℝ E),
        (fderiv ℝ (w i) y (b k) - fderiv ℝ v y (b k)) ^ 2)
        atTop (𝓝 (∑ _ : Fin (finrank ℝ E), (0 : ℝ))) :=
      tendsto_finsetSum _ fun k _ ↦ by
        simpa [sub_self] using ((hy k).sub_const (fderiv ℝ v y (b k))).pow 2
    simpa [Finset.sum_const_zero] using hsum
  simpa using tendsto_integral_filter_of_dominated_convergence
    (F := fun i y ↦ ‖fderiv ℝ (w i) y - fderiv ℝ v y‖ ^ 2)
    (fun _ : E ↦ (finrank ℝ E : ℝ) * (2 * (Kv : ℝ)) ^ 2) (Eventually.of_forall haesm_F)
    (Eventually.of_forall fun i ↦ ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hF_le i y)
    (integrable_const_iff.mpr (Or.inr ⟨by simpa using hA_fin⟩)) hae_conv

private lemma exists_good_mollified_slices {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 2 ≤ finrank ℝ E) {u : E → ℝ} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (sphere (0 : E) 1)) :
    let v := radExtend u
    ∃ (Kv : ℝ≥0) (vseq : ℕ → E → ℝ) (rseq : ℕ → ℝ),
      LipschitzWith Kv v ∧ (∀ j, ContDiff ℝ ∞ (vseq j)) ∧
      (∀ j, rseq j ∈ Ioo (1 / 2 : ℝ) (3 / 2)) ∧ Tendsto rseq atTop (𝓝 1) ∧
      (∀ j (x : sphere (0 : E) 1), |vseq j (rseq j • x.1) - u x.1| ≤
        (1 + (Kv : ℝ)) / ((j : ℝ) + 4)) ∧
      (∀ j, ∀ᵐ x : sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
        DifferentiableAt ℝ v (rseq j • x.1)) ∧
      Tendsto (fun j ↦ ∫ x : sphere (0 : E) 1,
        ‖fderiv ℝ (vseq j) (rseq j • x.1) - fderiv ℝ v (rseq j • x.1)‖ ^ 2
        ∂(volume : Measure E).toSphere) atTop (𝓝 0) := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let v := radExtend u
  obtain ⟨Kv, hLip_v⟩ := exists_lipschitzWith_radExtend hu
  let ρ : ℕ → ContDiffBump (0 : E) :=
    fun i ↦ ContDiffBump.shrinking (by norm_num : (0 : ℝ) < 1 / 8) i
  let w : ℕ → E → ℝ := fun i ↦ (ρ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v
  have hw_unif : TendstoUniformly w v atTop := ContDiffBump.tendstoUniformly_normed_convolution
    (ContDiffBump.tendsto_rOut_shrinking _) hLip_v.uniformContinuous
  let A : Set E := ball (0 : E) (3 / 2) \ closedBall (0 : E) (1 / 2)
  have hAm : MeasurableSet A := measurableSet_ball.diff measurableSet_closedBall
  have hA_fin : volume A < ⊤ := (measure_mono (sdiff_subset.trans
    (ball_subset_ball (by norm_num : (3 / 2 : ℝ) ≤ 2)))).trans_lt measure_ball_lt_top
  obtain ⟨hw_cd, hF_le, haesm_F, hL2_ann⟩ := tendsto_annulus_L2_shrinking_convolution hLip_v ρ
    (ContDiffBump.tendsto_rOut_shrinking _) (fun _ ↦ ContDiffBump.rOut_shrinking_eq_two_mul_rIn _ _)
    hA_fin
  have hae_r_diff : ∀ᵐ r : ℝ, 0 < r →
      ∀ᵐ x : sphere (0 : E) 1 ∂(volume : Measure E).toSphere, DifferentiableAt ℝ v (r • x.1) :=
    (ae_volumeIoiPow_iff (finrank ℝ E - 1) _).mp (Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        ((volume : Measure E).ae_toSphere_prod_volumeIoiPow_of_ae hLip_v.ae_differentiableAt)))
  have hchoose : ∀ j : ℕ, ∃ i : ℕ, ∃ r ∈ Ioo (1 - 1 / ((j : ℝ) + 4)) (1 + 1 / ((j : ℝ) + 4)),
      (∀ y : E, |w i y - v y| < 1 / ((j : ℝ) + 4)) ∧
      (∀ᵐ x : sphere (0 : E) 1 ∂(volume : Measure E).toSphere, DifferentiableAt ℝ v (r • x.1)) ∧
      ∫ x : sphere (0 : E) 1, ‖fderiv ℝ (w i) (r • x.1) - fderiv ℝ v (r • x.1)‖ ^ 2
        ∂(volume : Measure E).toSphere < 1 / ((j : ℝ) + 4) := by
    intro j
    let δ : ℝ := 1 / ((j : ℝ) + 4)
    have hδ : 0 < δ := by positivity
    have hδ4 : δ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    let S : Set ℝ := Ioo (1 - δ) (1 + δ)
    have hS_sub : S ⊆ Ioo (1 / 2) (3 / 2) := fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hSA : ∀ r ∈ S, ∀ x : sphere (0 : E) 1, r • x.1 ∈ A := fun r hr x ↦ by
      dsimp only [A]
      rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, norm_smul,
        Real.norm_of_nonneg (by linarith [(hS_sub hr).1]), norm_eq_of_mem_sphere x, mul_one]
      exact ⟨(hS_sub hr).2, (hS_sub hr).1⟩
    obtain ⟨i, hi_unif, hi_ann⟩ := ((Metric.tendstoUniformly_iff.mp hw_unif δ hδ).and
      ((tendsto_order.mp hL2_ann).2 _
        (by positivity : 0 < δ * (1 / 2 : ℝ) ^ (finrank ℝ E - 1) * (2 * δ)))).exists
    let F : E → ℝ := fun y ↦ ‖fderiv ℝ (w i) y - fderiv ℝ v y‖ ^ 2
    have hF_ind : Integrable (A.indicator F) volume := IntegrableOn.integrable_indicator
      (Integrable.mono' (integrable_const_iff.mpr (Or.inr ⟨by simpa using hA_fin⟩)) (haesm_F i)
        (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hF_le i y)) hAm
    let g : ℝ → ℝ := fun r ↦
      ∫ x : sphere (0 : E) 1, (A.indicator F) (r • x.1) ∂(volume : Measure E).toSphere
    have hg_Ioi_int : IntegrableOn (fun r : ℝ ↦ r ^ (finrank ℝ E - 1) * g r) (Ioi 0) volume := by
      have hg_wd := (integrable_and_integral_eq_integral_prod_toSphere (μ := volume)
        (A.indicator F) hF_ind).1.integral_prod_right
      rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul'] at hg_wd
      · rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
        exact hg_wd.congr (ae_of_all _ fun r ↦ by
          simp [g, ENNReal.toReal_ofReal (pow_nonneg r.2.le _), smul_eq_mul])
      · measurability
      · simp
    have hg_nn (r : ℝ) : 0 ≤ g r :=
      integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    have hg_S_int : IntegrableOn g S volume := by
      have hsub := hg_Ioi_int.mono_set fun r hr ↦ (hS_sub hr).1.trans' (by norm_num)
      have haesm : AEStronglyMeasurable g (volume.restrict S) :=
        (((measurable_id.pow_const (finrank ℝ E - 1)).inv.aestronglyMeasurable).mul hsub.1).congr
          ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr ↦ by
            have hr0 : r ^ (finrank ℝ E - 1) ≠ 0 := pow_ne_zero _ (by linarith [(hS_sub hr).1])
            simp only [Pi.mul_apply, Pi.inv_apply, id_eq]; field_simp [hr0]))
      refine Integrable.mono' (hsub.const_mul ((2 : ℝ) ^ (finrank ℝ E - 1))) haesm
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr ↦ ?_))
      rw [Real.norm_of_nonneg (hg_nn r)]
      calc g r = (2 : ℝ) ^ (finrank ℝ E - 1) * ((1 / 2 : ℝ) ^ (finrank ℝ E - 1) * g r) := by
            rw [← mul_assoc, ← mul_pow]; norm_num
        _ ≤ (2 : ℝ) ^ (finrank ℝ E - 1) * (r ^ (finrank ℝ E - 1) * g r) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (hS_sub hr).1.le _)
                (hg_nn r))
              (by positivity)
    have hint_S_lt : ∫ r in S, g r < δ * (2 * δ) := by
      have h1 : (1 / 2 : ℝ) ^ (finrank ℝ E - 1) * ∫ r in S, g r ≤
          ∫ r in S, r ^ (finrank ℝ E - 1) * g r := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (hg_S_int.const_mul _)
          (hg_Ioi_int.mono_set fun r hr ↦ (hS_sub hr).1.trans' (by norm_num)) measurableSet_Ioo
          fun r hr ↦ mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by norm_num) (hS_sub hr).1.le _) (hg_nn r)
      have h2 : ∫ r in S, r ^ (finrank ℝ E - 1) * g r ≤
          ∫ r in Ioi (0 : ℝ), r ^ (finrank ℝ E - 1) * g r :=
        setIntegral_mono_set hg_Ioi_int ((ae_restrict_iff' measurableSet_Ioi).mpr
          (ae_of_all _ fun r hr ↦ mul_nonneg (pow_nonneg hr.le _) (hg_nn r)))
          (Eventually.of_forall fun r hr ↦ (hS_sub hr).1.trans' (by norm_num))
      have h3 : ∫ r in Ioi (0 : ℝ), r ^ (finrank ℝ E - 1) * g r = ∫ y in A, F y := by
        rw [← integral_indicator hAm,
          integral_eq_integral_Ioi_integral_toSphere (μ := volume) (A.indicator F) hF_ind]; rfl
      exact (mul_lt_mul_iff_right₀ (a := (1 / 2 : ℝ) ^ (finrank ℝ E - 1)) (by positivity)).mp
        (by linarith [h1, h2, h3, hi_ann])
    have hae_S_diff : ∀ᵐ r ∂(volume.restrict S),
        ∀ᵐ x : sphere (0 : E) 1 ∂(volume : Measure E).toSphere, DifferentiableAt ℝ v (r • x.1) :=
      (ae_restrict_iff' measurableSet_Ioo).mpr
        (hae_r_diff.mono fun r hr hrS ↦ hr ((hS_sub hrS).1.trans' (by norm_num)))
    have hex_r : ∃ r ∈ S,
        (∀ᵐ x : sphere (0 : E) 1 ∂(volume : Measure E).toSphere, DifferentiableAt ℝ v (r • x.1)) ∧
        g r < δ := by
      by_contra hnone; push Not at hnone
      have _ : IsFiniteMeasure (volume.restrict S) := ⟨by simp [S, Real.volume_Ioo]⟩
      have hvolS : volume.real S = 2 * δ := by
        rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
      have hge_int : δ * (2 * δ) ≤ ∫ r in S, g r := by
        rw [show δ * (2 * δ) = volume.real S • δ by rw [hvolS, smul_eq_mul]; ring,
          ← setIntegral_const δ]
        refine setIntegral_mono_ae_restrict (integrable_const_iff.mpr (Or.inr (by infer_instance)))
          hg_S_int ?_
        filter_upwards [hae_S_diff, ae_restrict_mem measurableSet_Ioo] with r hd hr
        exact hnone r hr hd
      linarith
    obtain ⟨r, hrS, hr_diff, hr_lt⟩ := hex_r
    have hg_eq : g r = ∫ x : sphere (0 : E) 1,
        ‖fderiv ℝ (w i) (r • x.1) - fderiv ℝ v (r • x.1)‖ ^ 2 ∂(volume : Measure E).toSphere :=
      integral_congr_ae (ae_of_all _ fun x ↦ indicator_of_mem (hSA r hrS x) F)
    exact ⟨i, r, hrS, fun y ↦ by simpa [δ, Real.dist_eq, abs_sub_comm] using hi_unif y,
      hr_diff, hg_eq ▸ hr_lt⟩
  choose iseq rseq hr_Ioo h_unif hr_diff hr_L2 using hchoose
  have hδ_tend : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨Kv, fun j ↦ w (iseq j), rseq, hLip_v, fun j ↦ hw_cd (iseq j), fun j ↦ ?_, ?_,
    fun j x ↦ ?_, hr_diff, ?_⟩
  · have hδ4 : (1 : ℝ) / ((j : ℝ) + 4) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact ⟨by linarith [(hr_Ioo j).1], by linarith [(hr_Ioo j).2]⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      ((tendsto_const_nhds.sub hδ_tend).trans_eq (congr_arg 𝓝 (sub_zero (1 : ℝ))))
      ((tendsto_const_nhds.add hδ_tend).trans_eq (congr_arg 𝓝 (add_zero (1 : ℝ))))
      (fun j ↦ (hr_Ioo j).1.le) (fun j ↦ (hr_Ioo j).2.le)
  · have hr_sub : |rseq j - 1| < 1 / ((j : ℝ) + 4) :=
      abs_sub_lt_iff.mpr ⟨by linarith [(hr_Ioo j).2], by linarith [(hr_Ioo j).1]⟩
    have hv_diff : |v (rseq j • x.1) - u x.1| ≤ (Kv : ℝ) / ((j : ℝ) + 4) := by
      rw [← radExtend_eq_on_sphere u x.2]
      have hdist := hLip_v.dist_le_mul (rseq j • x.1) x.1
      rw [Real.dist_eq, dist_eq_norm,
        show rseq j • x.1 - x.1 = (rseq j - 1) • x.1 by rw [sub_smul, one_smul],
        norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_eq_abs] at hdist
      exact hdist.trans
        ((mul_le_mul_of_nonneg_left hr_sub.le Kv.2).trans_eq (mul_one_div (Kv : ℝ) _))
    have htri : |w (iseq j) (rseq j • x.1) - u x.1| ≤
        |w (iseq j) (rseq j • x.1) - v (rseq j • x.1)| + |v (rseq j • x.1) - u x.1| := by
      simpa using abs_add_le (w (iseq j) (rseq j • x.1) - v (rseq j • x.1))
        (v (rseq j • x.1) - u x.1)
    exact (htri.trans (add_le_add (h_unif j _).le hv_diff)).trans_eq (by ring)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ_tend
      (fun j ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun j ↦ (hr_L2 j).le)

private lemma countablyRectifiable_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h1 : 1 ≤ finrank ℝ E) : TauCeti.CountablyRectifiable (finrank ℝ E - 1) (sphere (0 : E) 1) := by
  rw [← reducedBoundary_ball h1 (0 : E) one_pos]
  exact (isCountableLipschitzImage_reducedBoundary (μ := volume) ⊤ (ball 0 1)).countablyRectifiable

end MollificationAndSlicing

/-! ### Section 3: Spherical Integrability Helpers and Lipschitz Poincaré Inequalities -/

@[expose] public section

section PublicIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A function Lipschitz on the unit sphere is integrable on `Metric.sphere (0 : E) 1`. -/
theorem integrableOn_sphere_of_lipschitzOnWith {u : E → ℝ} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (sphere (0 : E) 1)) :
    IntegrableOn u (sphere (0 : E) 1) μHE[finrank ℝ E - 1] :=
  (integrableOn_sphere_iff_toSphere u).mpr (integrable_toSphere_of_continuousOn hu.continuousOn)

/-- The square `x ↦ (u x) ^ 2` of a Lipschitz function on the unit sphere is integrable on it. -/
theorem integrableOn_sphere_sq_of_lipschitzOnWith {u : E → ℝ} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (sphere (0 : E) 1)) :
    IntegrableOn (fun x ↦ (u x) ^ 2) (sphere (0 : E) 1) μHE[finrank ℝ E - 1] :=
  (integrableOn_sphere_iff_toSphere _).mpr
    (integrable_toSphere_of_continuousOn (hu.continuousOn.pow 2))

/-- The first moment `x ↦ u x • x` of a Lipschitz function on the unit sphere is integrable. -/
theorem integrableOn_sphere_smul_of_lipschitzOnWith {u : E → ℝ} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (sphere (0 : E) 1)) :
    IntegrableOn (fun x ↦ u x • x) (sphere (0 : E) 1) μHE[finrank ℝ E - 1] :=
  (integrableOn_sphere_iff_toSphere _).mpr
    (integrable_toSphere_of_continuousOn (hu.continuousOn.smul continuousOn_id))

/-- For `u : E → ℝ` Lipschitz on the unit sphere, `‖approxTangentialFDeriv ...‖ ^ 2` is
integrable on `Metric.sphere (0 : E) 1` with respect to `μHE[Module.finrank ℝ E - 1]`. -/
theorem integrableOn_sphere_norm_approxTangentialFDeriv_sq_of_lipschitzOnWith {u : E → ℝ} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (sphere (0 : E) 1)) :
    IntegrableOn (fun x ↦
        ‖approxTangentialFDeriv (finrank ℝ E - 1) u (sphere (0 : E) 1) x‖ ^ 2)
      (sphere (0 : E) 1) μHE[finrank ℝ E - 1] := by
  rcases eq_or_ne (finrank ℝ E) 0 with h0 | hpos
  · have : Subsingleton E := Module.finrank_zero_iff.mp h0
    simp [show sphere (0 : E) 1 = ∅ by ext x; simp [Subsingleton.elim x 0]]
  · have h1 : 1 ≤ finrank ℝ E := Nat.one_le_iff_ne_zero.mpr hpos
    have _ := isFiniteMeasure_euclideanHausdorff_sphere (E := E)
    have hrect := countablyRectifiable_sphere h1 (E := E)
    have haesm := aestronglyMeasurable_approxTangentialFDeriv hrect
      isClosed_sphere.measurableSet.nullMeasurableSet hu
    have hae := ae_isApproxTangentialFDerivAt_approxTangentialFDeriv hrect
      isClosed_sphere.measurableSet.nullMeasurableSet hu
    refine Integrable.mono' (integrable_const ((K : ℝ) ^ 2)) (haesm.norm.pow 2)
      ((ae_restrict_iff' isClosed_sphere.measurableSet).mpr (hae.mono fun x hx hxS ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hK0 : (0 : ℝ) ≤ K := K.2
    exact sq_le_sq' (by linarith [norm_nonneg (approxTangentialFDeriv (finrank ℝ E - 1) u
      (sphere (0 : E) 1) x)]) (hx hxS).2.2.1

/-- Equivalence between vanishing vector barycenter and orthogonality to all linear functionals
with respect to `volume.toSphere`. -/
theorem integral_toSphere_smul_eq_zero_iff {u : E → ℝ} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (sphere (0 : E) 1)) :
    (∫ x : sphere (0 : E) 1, u x.1 • x.1 ∂(volume : Measure E).toSphere = 0) ↔
      ∀ v : E, ∫ x : sphere (0 : E) 1, u x.1 * ⟪x.1, v⟫ ∂(volume : Measure E).toSphere = 0 := by
  have hint := (integrableOn_sphere_iff_toSphere _).mp
    (integrableOn_sphere_smul_of_lipschitzOnWith hu)
  have hcomm (v : E) :
      ∫ x : sphere (0 : E) 1, u x.1 * ⟪x.1, v⟫ ∂(volume : Measure E).toSphere =
        ⟪v, ∫ x : sphere (0 : E) 1, u x.1 • x.1 ∂(volume : Measure E).toSphere⟫ := by
    simp_rw [show ∀ x : sphere (0 : E) 1, u x.1 * ⟪x.1, v⟫ = innerSL ℝ v (u x.1 • x.1) from
      fun x ↦ by rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm, mul_comm]]
    exact (innerSL ℝ v).integral_comp_comm hint
  exact ⟨fun h v ↦ by rw [hcomm v, h, inner_zero_right],
    fun h ↦ ext_inner_left ℝ fun v ↦ by rw [inner_zero_right, ← hcomm v, h v]⟩

/-- Equivalence between vanishing vector barycenter and orthogonality to all linear functionals
with respect to `μHE[Module.finrank ℝ E - 1]`. -/
theorem integral_sphere_smul_eq_zero_iff {u : E → ℝ} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (sphere (0 : E) 1)) :
    (∫ x in sphere (0 : E) 1, u x • x ∂μHE[finrank ℝ E - 1] = 0) ↔
      ∀ v : E, ∫ x in sphere (0 : E) 1, u x * ⟪x, v⟫ ∂μHE[finrank ℝ E - 1] = 0 := by
  simp_rw [integral_sphere_restrict_eq_toSphere]
  exact integral_toSphere_smul_eq_zero_iff hu

end PublicIntegrability

section PublicLipschitzPoincare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ae_r_smul_fderiv_eq_approxTangentialFDeriv {u : E → ℝ} {K : ℝ≥0}
    (hn : 2 ≤ finrank ℝ E) (hu : LipschitzOnWith K u (sphere (0 : E) 1))
    {r : ℝ} (hr1 : 1 / 2 < r) (hr2 : r < 3 / 2)
    (hr_diff : ∀ᵐ x : sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
      DifferentiableAt ℝ (radExtend u) (r • x.1)) :
    ∀ᵐ x : sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
      r • fderiv ℝ (radExtend u) (r • x.1) =
        approxTangentialFDeriv (finrank ℝ E - 1) u (sphere (0 : E) 1) x.1 ∧
      (approxTangentialFDeriv (finrank ℝ E - 1) u (sphere (0 : E) 1) x.1).comp
        ((ℝ ∙ x.1)ᗮ.starProjection) =
        approxTangentialFDeriv (finrank ℝ E - 1) u (sphere (0 : E) 1) x.1 := by
  have h1 : 1 ≤ finrank ℝ E := by omega
  have _ := isFiniteMeasure_euclideanHausdorff_sphere (E := E)
  have hae_tan := ae_toSphere_of_ae_sphere (ae_isApproxTangentialFDerivAt_approxTangentialFDeriv
    (countablyRectifiable_sphere h1 (E := E)) isClosed_sphere.measurableSet.nullMeasurableSet hu)
  have hae_plane := ae_toSphere_of_ae_sphere
    ((ae_approxTangentPlane_reducedBoundary h1 (⊤ : Opens E) (ball (0 : E) 1)).mono fun x hx hS ↦ by
      rw [reducedBoundary_ball h1 (0 : E) one_pos] at hx; exact hx hS)
  filter_upwards [hr_diff, hae_tan, hae_plane] with x hdx htan hplane
  refine ⟨r_smul_fderiv_radExtend_eq_approxTangentialFDeriv h1 u hr1 hr2 x.2 hdx htan.2.1.2, ?_⟩
  have hP_eq : approxTangentPlane (finrank ℝ E - 1) (sphere (0 : E) 1) x.1 = (ℝ ∙ x.1)ᗮ := by
    have hp := hplane.2
    rwa [outerNormal_ball_eq_of_mem_sphere h1 one_pos x.2, inv_one, one_smul, sub_zero] at hp
  have hcomp := approxTangentialFDeriv_comp_approxTangentProjection (finrank ℝ E - 1) u
    (sphere (0 : E) 1) x.1
  rwa [approxTangentProjection_def, hP_eq] at hcomp

private lemma tendsto_tangentialGrad_rhs_bound {u : E → ℝ} {K Kv : ℝ≥0} (hn : 2 ≤ finrank ℝ E)
    (hu : LipschitzOnWith K u (sphere (0 : E) 1)) (hLip_v : LipschitzWith Kv (radExtend u))
    {vseq : ℕ → E → ℝ} {rseq : ℕ → ℝ} (hvseq_cd : ∀ j, ContDiff ℝ ∞ (vseq j))
    (hr_Ioo : ∀ j, rseq j ∈ Ioo (1 / 2 : ℝ) (3 / 2))
    (hr_diff : ∀ j, ∀ᵐ x : sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
      DifferentiableAt ℝ (radExtend u) (rseq j • x.1))
    (hr_L2 : Tendsto (fun j ↦ ∫ x : sphere (0 : E) 1,
      ‖fderiv ℝ (vseq j) (rseq j • x.1) - fderiv ℝ (radExtend u) (rseq j • x.1)‖ ^ 2
      ∂(volume : Measure E).toSphere) atTop (𝓝 0))
    {Lseq : ℕ → ℝ} {L : ℝ} (hL_tend : Tendsto Lseq atTop (𝓝 L))
    (hL : ∀ j, Lseq j ≤ ∫ x : sphere (0 : E) 1,
      ‖tangentialGrad (fun z ↦ vseq j (rseq j • z)) x.1‖ ^ 2 ∂(volume : Measure E).toSphere) :
    L ≤ ∫ x : sphere (0 : E) 1,
      ‖approxTangentialFDeriv (finrank ℝ E - 1) u (sphere (0 : E) 1) x.1‖ ^ 2
      ∂(volume : Measure E).toSphere := by
  let σ := (volume : Measure E).toSphere
  let D (x : sphere (0 : E) 1) : E →L[ℝ] ℝ :=
    approxTangentialFDeriv (finrank ℝ E - 1) u (sphere (0 : E) 1) x.1
  have hD_int : Integrable (fun x : sphere (0 : E) 1 ↦ ‖D x‖ ^ 2) σ :=
    (integrableOn_sphere_iff_toSphere _).mp
      (integrableOn_sphere_norm_approxTangentialFDeriv_sq_of_lipschitzOnWith hu)
  suffices hε_le : ∀ ε > (0 : ℝ), L ≤ (1 + ε) * ∫ x : sphere (0 : E) 1, ‖D x‖ ^ 2 ∂σ by
    have hlim : Tendsto (fun ε : ℝ ↦ (1 + ε) * ∫ x : sphere (0 : E) 1, ‖D x‖ ^ 2 ∂σ)
        (𝓝[>] 0) (𝓝 ((1 + 0) * ∫ x : sphere (0 : E) 1, ‖D x‖ ^ 2 ∂σ)) :=
      (((continuous_const.add continuous_id).mul continuous_const).tendsto' 0 _ rfl).mono_left
        nhdsWithin_le_nhds
    simpa using ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hε_le)
  intro ε hε
  have hbound_j (j : ℕ) : Lseq j ≤ (1 + ε) * (∫ x : sphere (0 : E) 1, ‖D x‖ ^ 2 ∂σ) +
      (1 + ε⁻¹) * ((3 / 2 : ℝ) ^ 2 * ∫ x : sphere (0 : E) 1,
        ‖fderiv ℝ (vseq j) (rseq j • x.1) - fderiv ℝ (radExtend u) (rseq j • x.1)‖ ^ 2 ∂σ) := by
    let wj : E → ℝ := fun z ↦ vseq j (rseq j • z)
    let Ej (x : sphere (0 : E) 1) : E →L[ℝ] ℝ :=
      fderiv ℝ (vseq j) (rseq j • x.1) - fderiv ℝ (radExtend u) (rseq j • x.1)
    have hwj_cd : ContDiff ℝ 2 wj :=
      ((hvseq_cd j).of_le (by simp)).comp (contDiff_const.smul contDiff_id)
    have hwj_tgrad_int : Integrable (fun x : sphere (0 : E) 1 ↦ ‖tangentialGrad wj x.1‖ ^ 2) σ :=
      integrable_toSphere_of_continuousOn (((((hwj_cd.continuous_gradient (by simp)).sub
        (((hwj_cd.continuous_gradient (by simp)).inner continuous_id).smul
          continuous_id)).norm).pow 2).continuousOn)
    have herr_int : Integrable (fun x : sphere (0 : E) 1 ↦ ‖Ej x‖ ^ 2) σ := by
      have haesm : AEStronglyMeasurable (fun x : sphere (0 : E) 1 ↦ ‖Ej x‖ ^ 2) σ :=
        (((((hvseq_cd j).continuous_fderiv (by simp)).comp
          (continuous_const.smul continuous_subtype_val)).measurable.sub
          ((measurable_fderiv ℝ (radExtend u)).comp
            (continuous_const.smul continuous_subtype_val).measurable)).norm.pow_const
            2).aestronglyMeasurable
      obtain ⟨Mj, hMj⟩ := isCompact_univ.exists_bound_of_continuousOn
        ((((hvseq_cd j).continuous_fderiv (by simp)).comp
          (continuous_const.smul continuous_subtype_val)).continuousOn :
          ContinuousOn (fun x : sphere (0 : E) 1 ↦ fderiv ℝ (vseq j) (rseq j • x.1)) univ)
      refine Integrable.mono' (integrable_const ((Mj + (Kv : ℝ)) ^ 2)) haesm
        (ae_of_all _ fun x ↦ ?_)
      have hsub : ‖Ej x‖ ≤ Mj + (Kv : ℝ) := (norm_sub_le _ _).trans
        (add_le_add (hMj x (mem_univ x)) (norm_fderiv_le_of_lipschitz ℝ hLip_v))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [norm_nonneg (Ej x)]) hsub
    have hae_pt : ∀ᵐ x : sphere (0 : E) 1 ∂σ, ‖tangentialGrad wj x.1‖ ^ 2 ≤
        (1 + ε) * ‖D x‖ ^ 2 + (1 + ε⁻¹) * ((3 / 2 : ℝ) ^ 2 * ‖Ej x‖ ^ 2) := by
      filter_upwards [ae_r_smul_fderiv_eq_approxTangentialFDeriv hn hu (hr_Ioo j).1 (hr_Ioo j).2
        (hr_diff j)] with x ⟨hxL, hxcomp⟩
      have hfwj : fderiv ℝ wj x.1 = rseq j • fderiv ℝ (vseq j) (rseq j • x.1) := by
        have hwj_fd : HasFDerivAt wj
            ((fderiv ℝ (vseq j) (rseq j • x.1)).comp (rseq j • ContinuousLinearMap.id ℝ E)) x.1 :=
          (((hvseq_cd j).differentiable (by simp)) (rseq j • x.1)).hasFDerivAt.comp x.1
            ((hasFDerivAt_id x.1).const_smul (rseq j))
        rw [hwj_fd.fderiv]; ext w; simp [smul_eq_mul]
      have hdual_diff : (toDual ℝ E) (tangentialGrad wj x.1) - D x =
          (rseq j • Ej x).comp ((ℝ ∙ x.1)ᗮ.starProjection) := by
        rw [toDual_tangentialGrad_eq wj (norm_eq_of_mem_sphere x), hfwj]
        dsimp only [D, Ej]; conv_lhs => rw [← hxcomp, ← hxL]
        ext w; simp [smul_sub]
      have hdiff_le : ‖(toDual ℝ E) (tangentialGrad wj x.1) - D x‖ ≤ (3 / 2 : ℝ) * ‖Ej x‖ := by
        rw [hdual_diff]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_left ((ℝ ∙ x.1)ᗮ.starProjection_norm_le) (norm_nonneg _)).trans
            (by rw [mul_one, norm_smul, Real.norm_of_nonneg (by linarith [(hr_Ioo j).1])]
                exact mul_le_mul_of_nonneg_right (hr_Ioo j).2.le (norm_nonneg _)))
      have hsq_step := norm_sq_le_one_add_eps hε (X := (toDual ℝ E) (tangentialGrad wj x.1))
        (Y := D x)
      rw [LinearIsometryEquiv.norm_map] at hsq_step
      have hdiff_sq : ‖(toDual ℝ E) (tangentialGrad wj x.1) - D x‖ ^ 2 ≤
          (3 / 2 : ℝ) ^ 2 * ‖Ej x‖ ^ 2 := by
        rw [← mul_pow]
        exact sq_le_sq' (by linarith [norm_nonneg ((toDual ℝ E) (tangentialGrad wj x.1) - D x)])
          hdiff_le
      nlinarith [inv_nonneg.mpr hε.le]
    refine (hL j).trans ((integral_mono_ae hwj_tgrad_int
      ((hD_int.const_mul _).add ((herr_int.const_mul _).const_mul _)) hae_pt).trans_eq ?_)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hD_int.const_mul _) ((herr_int.const_mul _).const_mul _)]; rfl
  exact le_of_tendsto_of_tendsto hL_tend
    (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.mul hr_L2)))
    (Eventually.of_forall hbound_j)

private lemma tendsto_toSphere_of_unif {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {fseq : ℕ → sphere (0 : E) 1 → F} {f : sphere (0 : E) 1 → F}
    (hfseq_int : ∀ j, Integrable (fseq j) (volume : Measure E).toSphere)
    (hf_int : Integrable f (volume : Measure E).toSphere)
    {C : ℝ} (hC : Tendsto (fun j : ℕ ↦ C / ((j : ℝ) + 4)) atTop (𝓝 0))
    (hunif : ∀ j x, ‖fseq j x - f x‖ ≤ C / ((j : ℝ) + 4)) :
    Tendsto (fun j ↦ ∫ x : sphere (0 : E) 1, fseq j x ∂(volume : Measure E).toSphere)
      atTop (𝓝 (∫ x : sphere (0 : E) 1, f x ∂(volume : Measure E).toSphere)) := by
  let σ := (volume : Measure E).toSphere
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [mul_zero] using hC.const_mul (σ.real univ)) (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
  rw [← integral_sub (hfseq_int j) hf_int]
  exact ((norm_integral_le_integral_norm _).trans (integral_mono ((hfseq_int j).sub hf_int).norm
    (integrable_const _) (hunif j))).trans_eq (by rw [integral_const, smul_eq_mul])

private lemma tendsto_toSphere_sub_sq_of_unif {u : E → ℝ} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (sphere (0 : E) 1)) {wj : ℕ → E → ℝ}
    (hwj_cont : ∀ j, Continuous (wj j)) {C : ℝ} (hC_nn : 0 ≤ C)
    (hunif : ∀ j (x : sphere (0 : E) 1), |wj j x.1 - u x.1| ≤ C / ((j : ℝ) + 4))
    {mj : ℕ → ℝ} {m : ℝ} (hm_diff : ∀ j, |mj j - m| ≤ C / ((j : ℝ) + 4)) :
    Tendsto (fun j ↦ ∫ x : sphere (0 : E) 1, (wj j x.1 - mj j) ^ 2 ∂(volume : Measure E).toSphere)
      atTop (𝓝 (∫ x : sphere (0 : E) 1, (u x.1 - m) ^ 2 ∂(volume : Measure E).toSphere)) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hu.continuousOn
  let M : ℝ := max M₀ 0 + |m| + C
  refine tendsto_toSphere_of_unif (C := 4 * M * C)
    (fun j ↦ integrable_toSphere_of_continuousOn
      (((hwj_cont j).sub continuous_const).pow 2).continuousOn)
    (integrable_toSphere_of_continuousOn ((hu.continuousOn.sub continuousOn_const).pow 2))
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    fun j x ↦ ?_
  have hu_bd : |u x.1| ≤ max M₀ 0 := (hM₀ x.1 x.2).trans (le_max_left _ _)
  have hC_step : C / ((j : ℝ) + 4) ≤ C := div_le_self hC_nn (by linarith)
  have hwj_bd : |wj j x.1| ≤ max M₀ 0 + C := by
    have htri : |wj j x.1| ≤ |u x.1| + |wj j x.1 - u x.1| := by
      simpa using abs_add_le (u x.1) (wj j x.1 - u x.1)
    linarith [hunif j x]
  have hmj_bd : |mj j| ≤ |m| + C := by
    have htri : |mj j| ≤ |m| + |mj j - m| := by simpa using abs_add_le m (mj j - m)
    linarith [hm_diff j]
  have hdiff : |(wj j x.1 - mj j) - (u x.1 - m)| ≤ 2 * C / ((j : ℝ) + 4) := by
    rw [show (wj j x.1 - mj j) - (u x.1 - m) = (wj j x.1 - u x.1) - (mj j - m) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hunif j x) (hm_diff j)).trans_eq (by ring))
  have hsum : |(wj j x.1 - mj j) + (u x.1 - m)| ≤ 2 * M := by
    dsimp only [M]
    linarith [abs_sub (wj j x.1) (mj j), abs_sub (u x.1) m,
      abs_add_le (wj j x.1 - mj j) (u x.1 - m)]
  rw [Real.norm_eq_abs, sq_sub_sq, abs_mul]
  exact (mul_le_mul hsum hdiff (abs_nonneg _)
    (by dsimp only [M]; linarith [le_max_right M₀ 0, abs_nonneg m])).trans_eq (by ring)

private lemma abs_average_toSphere_sub_le {u : E → ℝ} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (sphere (0 : E) 1)) {w : E → ℝ} (hw : Continuous w) {C : ℝ}
    (hC_nn : 0 ≤ C) (hunif : ∀ x : sphere (0 : E) 1, |w x.1 - u x.1| ≤ C) :
    |⨍ x : sphere (0 : E) 1, w x.1 ∂(volume : Measure E).toSphere -
      ⨍ x : sphere (0 : E) 1, u x.1 ∂(volume : Measure E).toSphere| ≤ C := by
  let σ := (volume : Measure E).toSphere
  have hw_int := integrable_toSphere_of_continuousOn hw.continuousOn
  have hu_int := integrable_toSphere_of_continuousOn hu.continuousOn
  rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul, ← mul_sub, ← integral_sub hw_int hu_int,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  have h_int_abs : |∫ y : sphere (0 : E) 1, (w y.1 - u y.1) ∂σ| ≤
      ∫ y : sphere (0 : E) 1, |w y.1 - u y.1| ∂σ := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun y : sphere (0 : E) 1 ↦ w y.1 - u y.1)
  refine (mul_le_mul_of_nonneg_left (h_int_abs.trans (integral_mono (hw_int.sub hu_int).abs
    (integrable_const C) hunif)) (inv_nonneg.mpr measureReal_nonneg)).trans ?_
  rw [integral_const, smul_eq_mul, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right inv_mul_le_one hC_nn).trans_eq (one_mul C)

/-- **Sharp first-mode spherical Poincaré inequality for Lipschitz functions
(`volume.toSphere`).** -/
theorem poincare_toSphere_of_lipschitzOnWith (hn : 2 ≤ finrank ℝ E) {u : E → ℝ} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (sphere (0 : E) 1)) :
    ((finrank ℝ E : ℝ) - 1) * (∫ x : sphere (0 : E) 1,
        (u x.1 - ⨍ y : sphere (0 : E) 1, u y.1 ∂(volume : Measure E).toSphere) ^ 2
        ∂(volume : Measure E).toSphere) ≤
      ∫ x : sphere (0 : E) 1,
        ‖approxTangentialFDeriv (finrank ℝ E - 1) u (sphere (0 : E) 1) x.1‖ ^ 2
        ∂(volume : Measure E).toSphere := by
  obtain ⟨Kv, vseq, rseq, hLip_v, hvseq_cd, hr_Ioo, _, h_unif, hr_diff, hr_L2⟩ :=
    exists_good_mollified_slices hn hu
  let wj (j : ℕ) (z : E) : ℝ := vseq j (rseq j • z)
  have hwj_cd (j : ℕ) : ContDiff ℝ 2 (wj j) :=
    ((hvseq_cd j).of_le (by simp)).comp (contDiff_const.smul contDiff_id)
  exact tendsto_tangentialGrad_rhs_bound hn hu hLip_v hvseq_cd hr_Ioo hr_diff hr_L2
    (tendsto_const_nhds.mul (tendsto_toSphere_sub_sq_of_unif hu (fun j ↦ (hwj_cd j).continuous)
      (by positivity : 0 ≤ 1 + (Kv : ℝ)) h_unif
      (fun j ↦ abs_average_toSphere_sub_le hu (hwj_cd j).continuous (by positivity) (h_unif j))))
    (fun j ↦ poincare_toSphere_of_contDiff hn (hwj_cd j))

/-- **Mean-zero Lipschitz spherical Poincaré inequality (`volume.toSphere`).** -/
theorem poincare_toSphere_of_lipschitzOnWith_of_integral_eq_zero (hn : 2 ≤ finrank ℝ E)
    {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzOnWith K u (sphere (0 : E) 1))
    (hmean : ∫ x : sphere (0 : E) 1, u x.1 ∂(volume : Measure E).toSphere = 0) :
    ((finrank ℝ E : ℝ) - 1) * (∫ x : sphere (0 : E) 1, (u x.1) ^ 2 ∂(volume : Measure E).toSphere) ≤
      ∫ x : sphere (0 : E) 1,
        ‖approxTangentialFDeriv (finrank ℝ E - 1) u (sphere (0 : E) 1) x.1‖ ^ 2
        ∂(volume : Measure E).toSphere := by
  have havg : (⨍ y : sphere (0 : E) 1, u y.1 ∂(volume : Measure E).toSphere) = 0 := by
    rw [average_eq, hmean, smul_zero]
  simpa [havg] using poincare_toSphere_of_lipschitzOnWith hn hu

/-- **General second-mode spherical Poincaré inequality for Lipschitz functions
(`volume.toSphere`).** -/
theorem poincare_toSphere_secondMode_general_of_lipschitzOnWith (hn : 2 ≤ finrank ℝ E)
    {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzOnWith K u (sphere (0 : E) 1)) :
    let σ := (volume : Measure E).toSphere
    let m := ⨍ x : sphere (0 : E) 1, u x.1 ∂σ
    let b := ((finrank ℝ E : ℝ) / σ.real univ) • ∫ x : sphere (0 : E) 1, u x.1 • x.1 ∂σ
    (2 * (finrank ℝ E : ℝ)) * ((∫ x : sphere (0 : E) 1, (u x.1) ^ 2 ∂σ) -
        σ.real univ * m ^ 2 - (σ.real univ / (finrank ℝ E : ℝ)) * ‖b‖ ^ 2) ≤
      ∫ x : sphere (0 : E) 1,
        ‖approxTangentialFDeriv (finrank ℝ E - 1) u (sphere (0 : E) 1) x.1‖ ^ 2 ∂σ := by
  let σ := (volume : Measure E).toSphere
  obtain ⟨Kv, vseq, rseq, hLip_v, hvseq_cd, hr_Ioo, _, h_unif, hr_diff, hr_L2⟩ :=
    exists_good_mollified_slices hn hu
  let wj (j : ℕ) (z : E) : ℝ := vseq j (rseq j • z)
  have hwj_cd (j : ℕ) : ContDiff ℝ 2 (wj j) :=
    ((hvseq_cd j).of_le (by simp)).comp (contDiff_const.smul contDiff_id)
  have hdiv_tend : Tendsto (fun j : ℕ ↦ (1 + (Kv : ℝ)) / ((j : ℝ) + 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hm_tend : Tendsto (fun j ↦ ⨍ x : sphere (0 : E) 1, wj j x.1 ∂σ) atTop
      (𝓝 (⨍ x : sphere (0 : E) 1, u x.1 ∂σ)) := by
    simp_rw [average_eq, smul_eq_mul]
    exact tendsto_const_nhds.mul (tendsto_toSphere_of_unif
      (fun j ↦ integrable_toSphere_of_continuousOn (hwj_cd j).continuous.continuousOn)
      (integrable_toSphere_of_continuousOn hu.continuousOn) hdiv_tend
      fun j x ↦ by simpa [Real.norm_eq_abs] using h_unif j x)
  have hb_tend : Tendsto (fun j ↦ ((finrank ℝ E : ℝ) / σ.real univ) •
      ∫ x : sphere (0 : E) 1, wj j x.1 • x.1 ∂σ) atTop
      (𝓝 (((finrank ℝ E : ℝ) / σ.real univ) • ∫ x : sphere (0 : E) 1, u x.1 • x.1 ∂σ)) :=
    tendsto_const_nhds.smul (tendsto_toSphere_of_unif (fun j ↦ integrable_toSphere_of_continuousOn
        ((hwj_cd j).continuous.smul continuous_id).continuousOn)
      (integrable_toSphere_of_continuousOn (hu.continuousOn.smul continuousOn_id)) hdiv_tend
      fun j x ↦ by
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere x, mul_one]
        exact h_unif j x)
  have hsq_tend : Tendsto (fun j ↦ ∫ x : sphere (0 : E) 1, (wj j x.1) ^ 2 ∂σ) atTop
      (𝓝 (∫ x : sphere (0 : E) 1, (u x.1) ^ 2 ∂σ)) := by
    simpa only [sub_zero] using tendsto_toSphere_sub_sq_of_unif (mj := fun _ ↦ 0) (m := 0) hu
      (fun j ↦ (hwj_cd j).continuous) (by positivity : 0 ≤ 1 + (Kv : ℝ)) h_unif
      (fun _ ↦ by rw [sub_self, abs_zero]; positivity)
  let Lval (f : E → ℝ) : ℝ := (2 * (finrank ℝ E : ℝ)) *
    ((∫ x : sphere (0 : E) 1, (f x.1) ^ 2 ∂σ) -
      σ.real univ * (⨍ x : sphere (0 : E) 1, f x.1 ∂σ) ^ 2 -
      (σ.real univ / (finrank ℝ E : ℝ)) *
        ‖((finrank ℝ E : ℝ) / σ.real univ) • ∫ x : sphere (0 : E) 1, f x.1 • x.1 ∂σ‖ ^ 2)
  have hL_tend : Tendsto (fun j ↦ Lval (wj j)) atTop (𝓝 (Lval u)) :=
    tendsto_const_nhds.mul ((hsq_tend.sub (tendsto_const_nhds.mul (hm_tend.pow 2))).sub
      (tendsto_const_nhds.mul ((hb_tend.norm).pow 2)))
  exact tendsto_tangentialGrad_rhs_bound hn hu hLip_v hvseq_cd hr_Ioo hr_diff hr_L2 hL_tend
    (fun j ↦ poincare_toSphere_secondMode_general_of_contDiff hn (hwj_cd j))

/-- **Sharp second-mode (barycenter-orthogonal) Lipschitz Poincaré (`volume.toSphere`).** -/
theorem poincare_toSphere_secondMode_of_lipschitzOnWith (hn : 2 ≤ finrank ℝ E)
    {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzOnWith K u (sphere (0 : E) 1))
    (hmean : ∫ x : sphere (0 : E) 1, u x.1 ∂(volume : Measure E).toSphere = 0)
    (horth : ∀ v : E, ∫ x : sphere (0 : E) 1, u x.1 * ⟪x.1, v⟫ ∂(volume : Measure E).toSphere = 0) :
    (2 * (finrank ℝ E : ℝ)) * (∫ x : sphere (0 : E) 1, (u x.1) ^ 2 ∂(volume : Measure E).toSphere) ≤
      ∫ x : sphere (0 : E) 1,
        ‖approxTangentialFDeriv (finrank ℝ E - 1) u (sphere (0 : E) 1) x.1‖ ^ 2
        ∂(volume : Measure E).toSphere := by
  have hgen := poincare_toSphere_secondMode_general_of_lipschitzOnWith hn hu; dsimp only at hgen
  have havg : (⨍ x : sphere (0 : E) 1, u x.1 ∂(volume : Measure E).toSphere) = 0 := by
    rw [average_eq, hmean, smul_zero]
  simpa [havg, (integral_toSphere_smul_eq_zero_iff hu).mpr horth] using hgen

/-- **Sharp second-mode (vector-barycenter) Lipschitz Poincaré (`volume.toSphere`).** -/
theorem poincare_toSphere_secondMode_of_lipschitzOnWith_of_barycenter_eq_zero
    (hn : 2 ≤ finrank ℝ E) {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzOnWith K u (sphere (0 : E) 1))
    (hmean : ∫ x : sphere (0 : E) 1, u x.1 ∂(volume : Measure E).toSphere = 0)
    (hbary : ∫ x : sphere (0 : E) 1, u x.1 • x.1 ∂(volume : Measure E).toSphere = 0) :
    (2 * (finrank ℝ E : ℝ)) * (∫ x : sphere (0 : E) 1, (u x.1) ^ 2 ∂(volume : Measure E).toSphere) ≤
      ∫ x : sphere (0 : E) 1,
        ‖approxTangentialFDeriv (finrank ℝ E - 1) u (sphere (0 : E) 1) x.1‖ ^ 2
        ∂(volume : Measure E).toSphere :=
  poincare_toSphere_secondMode_of_lipschitzOnWith hn hu hmean
    ((integral_toSphere_smul_eq_zero_iff hu).mp hbary)

/-- **Sharp second-mode Lipschitz Poincaré on `EuclideanSpace ℝ (Fin n)` (`volume.toSphere`).** -/
theorem poincare_toSphere_euclideanSpace_secondMode_of_lipschitzOnWith {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hmean : ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u x.1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0)
    (horth : ∀ i : Fin n, ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u x.1 * x.1 i
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0) :
    (2 * (n : ℝ)) * (∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (u x.1) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ≤
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖approxTangentialFDeriv (n - 1) u (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) x.1‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have h := poincare_toSphere_secondMode_of_lipschitzOnWith (by rw [hfin]; exact hn) hu hmean
    fun v ↦ ?_
  · simpa only [hfin] using h
  · have hlin : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ u x.1 * ⟪x.1, v⟫) =
        fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ∑ i : Fin n, v i * (u x.1 * x.1 i) := by
      funext x; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlin, integral_finsetSum Finset.univ
      (f := fun i (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦ v i * (u x.1 * x.1 i))
      fun i _ ↦ integrable_toSphere_of_continuousOn (continuousOn_const.mul
        (hu.continuousOn.mul (EuclideanSpace.proj i).continuous.continuousOn))]
    simp_rw [integral_const_mul, horth, mul_zero, Finset.sum_const_zero]

/-- **Sharp first-mode spherical Poincaré inequality (`μHE[Module.finrank ℝ E - 1]`).** -/
theorem poincare_sphere_of_lipschitzOnWith (hn : 2 ≤ finrank ℝ E) {u : E → ℝ} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (sphere (0 : E) 1)) :
    ((finrank ℝ E : ℝ) - 1) * (∫ x in sphere (0 : E) 1,
        (u x - ⨍ y in sphere (0 : E) 1, u y ∂μHE[finrank ℝ E - 1]) ^ 2 ∂μHE[finrank ℝ E - 1]) ≤
      ∫ x in sphere (0 : E) 1,
        ‖approxTangentialFDeriv (finrank ℝ E - 1) u (sphere (0 : E) 1) x‖ ^ 2
        ∂μHE[finrank ℝ E - 1] := by
  rw [average_sphere_restrict_eq_toSphere, integral_sphere_restrict_eq_toSphere,
    integral_sphere_restrict_eq_toSphere]; exact poincare_toSphere_of_lipschitzOnWith hn hu

/-- **Mean-zero Lipschitz spherical Poincaré inequality (`μHE[Module.finrank ℝ E - 1]`).** -/
theorem poincare_sphere_of_lipschitzOnWith_of_integral_eq_zero (hn : 2 ≤ finrank ℝ E)
    {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzOnWith K u (sphere (0 : E) 1))
    (hmean : ∫ x in sphere (0 : E) 1, u x ∂μHE[finrank ℝ E - 1] = 0) :
    ((finrank ℝ E : ℝ) - 1) * (∫ x in sphere (0 : E) 1, (u x) ^ 2 ∂μHE[finrank ℝ E - 1]) ≤
      ∫ x in sphere (0 : E) 1,
        ‖approxTangentialFDeriv (finrank ℝ E - 1) u (sphere (0 : E) 1) x‖ ^ 2
        ∂μHE[finrank ℝ E - 1] := by
  rw [integral_sphere_restrict_eq_toSphere] at hmean
  rw [integral_sphere_restrict_eq_toSphere, integral_sphere_restrict_eq_toSphere]
  exact poincare_toSphere_of_lipschitzOnWith_of_integral_eq_zero hn hu hmean

/-- **Sharp second-mode (barycenter-orthogonal) Lipschitz Poincaré
(`μHE[Module.finrank ℝ E - 1]`).** -/
theorem poincare_sphere_secondMode_of_lipschitzOnWith (hn : 2 ≤ finrank ℝ E)
    {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzOnWith K u (sphere (0 : E) 1))
    (hmean : ∫ x in sphere (0 : E) 1, u x ∂μHE[finrank ℝ E - 1] = 0)
    (horth : ∀ v : E, ∫ x in sphere (0 : E) 1, u x * ⟪x, v⟫ ∂μHE[finrank ℝ E - 1] = 0) :
    (2 * (finrank ℝ E : ℝ)) * (∫ x in sphere (0 : E) 1, (u x) ^ 2 ∂μHE[finrank ℝ E - 1]) ≤
      ∫ x in sphere (0 : E) 1,
        ‖approxTangentialFDeriv (finrank ℝ E - 1) u (sphere (0 : E) 1) x‖ ^ 2
        ∂μHE[finrank ℝ E - 1] := by
  simp_rw [integral_sphere_restrict_eq_toSphere] at hmean horth ⊢
  exact poincare_toSphere_secondMode_of_lipschitzOnWith hn hu hmean horth

/-- **Sharp second-mode (vector-barycenter) Lipschitz Poincaré (`μHE[Module.finrank ℝ E - 1]`).** -/
theorem poincare_sphere_secondMode_of_lipschitzOnWith_of_barycenter_eq_zero
    (hn : 2 ≤ finrank ℝ E) {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzOnWith K u (sphere (0 : E) 1))
    (hmean : ∫ x in sphere (0 : E) 1, u x ∂μHE[finrank ℝ E - 1] = 0)
    (hbary : ∫ x in sphere (0 : E) 1, u x • x ∂μHE[finrank ℝ E - 1] = 0) :
    (2 * (finrank ℝ E : ℝ)) * (∫ x in sphere (0 : E) 1, (u x) ^ 2 ∂μHE[finrank ℝ E - 1]) ≤
      ∫ x in sphere (0 : E) 1,
        ‖approxTangentialFDeriv (finrank ℝ E - 1) u (sphere (0 : E) 1) x‖ ^ 2
        ∂μHE[finrank ℝ E - 1] :=
  poincare_sphere_secondMode_of_lipschitzOnWith hn hu hmean
    ((integral_sphere_smul_eq_zero_iff hu).mp hbary)

/-- **Sharp second-mode Lipschitz Poincaré on `EuclideanSpace ℝ (Fin n)` (`μHE[n - 1]`).** -/
theorem poincare_sphere_euclideanSpace_secondMode_of_lipschitzOnWith {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hmean : ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u x ∂μHE[n - 1] = 0)
    (horth : ∀ i : Fin n, ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u x * x i
      ∂μHE[n - 1] = 0) :
    (2 * (n : ℝ)) * (∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (u x) ^ 2 ∂μHE[n - 1]) ≤
      ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖approxTangentialFDeriv (n - 1) u (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) x‖ ^ 2
        ∂μHE[n - 1] := by
  have hdim1 : n - 1 = finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 := by
    rw [finrank_euclideanSpace_fin]
  simp_rw [hdim1, integral_sphere_restrict_eq_toSphere] at hmean horth ⊢
  convert poincare_toSphere_euclideanSpace_secondMode_of_lipschitzOnWith hn hu hmean
    (fun i ↦ by simpa [← hdim1] using horth i) using 2
  rw [hdim1]

end PublicLipschitzPoincare

end

end MeasureTheory
