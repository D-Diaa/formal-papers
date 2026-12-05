/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Two-Center Spherical and Bipolar Integration in Three Dimensions

Orthogonal invariance, exchange symmetry, Householder axial alignment, axisymmetric spherical
integration, and two-center bipolar distance coordinate transformations for Bochner integrals
taking values in an arbitrary real normed space `E` over `EuclideanSpace ℝ (Fin 3)` relative to a
nonzero displacement axis `kVec`.

## Main declarations

* `MeasureTheory.polarAxisVec`, `MeasureTheory.polarAxisAlignEquiv`,
  `MeasureTheory.integral_axisymmetric_linearIsometryEquiv`,
  `MeasureTheory.integral_twoCenter_linearIsometryEquiv`,
  `MeasureTheory.setIntegral_twoCenter_cutoff_linearIsometryEquiv`,
  `MeasureTheory.integral_twoCenter_swap`: Householder axial alignment, orthogonal invariance, and
  exchange symmetry of axisymmetric, two-center, and ellipsoidal-cutoff Bochner integrals.
* `MeasureTheory.integrable_axisymmetric_fin_three_iff`,
  `MeasureTheory.integrable_axisymmetric_fin_three_iff_iterated`,
  `MeasureTheory.integral_axisymmetric_fin_three_prod`,
  `MeasureTheory.integral_axisymmetric_fin_three`,
  `MeasureTheory.integrable_twoCenter_spherical_iff`,
  `MeasureTheory.integral_twoCenter_spherical_prod`,
  `MeasureTheory.integral_twoCenter_spherical`,
  `MeasureTheory.exists_not_integrable_axisymmetric_iterated_ne`: product and iterated axisymmetric
  spherical and two-center spherical reductions on `EuclideanSpace ℝ (Fin 3)`, together with a
  joint-integrability sharpness witness.
* `MeasureTheory.twoCenterRegion`, `MeasureTheory.twoCenterClosedRegion`,
  `MeasureTheory.twoCenterRegion_ae_eq_twoCenterClosedRegion`,
  `MeasureTheory.integrable_twoCenter_bipolar_iff`,
  `MeasureTheory.integrable_twoCenter_bipolar_closed_iff`,
  `MeasureTheory.integral_twoCenter_bipolar`,
  `MeasureTheory.integral_twoCenter_bipolar_closed`,
  `MeasureTheory.integrableOn_twoCenter_bipolar_cutoff_iff`,
  `MeasureTheory.setIntegral_twoCenter_bipolar_cutoff`: open and closed two-center bipolar domains,
  their almost-everywhere equality, and full-space and ellipsoidal-cutoff bipolar Jacobian
  formulas.
-/

public section
noncomputable section

open Set Metric MeasureTheory intervalIntegral
open scoped Real ENNReal InnerProductSpace Topology

namespace MeasureTheory

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: Orthogonal Invariance, Reflection Symmetry, and Axial Alignment -/

/-- Canonical polar-axis vector `(0, 0, k)` in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def polarAxisVec (k : ℝ) : E3 := WithLp.toLp 2 ![0, 0, k]

lemma polarAxisVec_def (k : ℝ) : polarAxisVec k = WithLp.toLp 2 ![0, 0, k] := rfl

@[simp, grind =] lemma polarAxisVec_zero (k : ℝ) : polarAxisVec k 0 = 0 := rfl

@[simp, grind =] lemma polarAxisVec_one (k : ℝ) : polarAxisVec k 1 = 0 := rfl

@[simp, grind =] lemma polarAxisVec_two (k : ℝ) : polarAxisVec k 2 = k := rfl

@[simp, grind =] theorem norm_polarAxisVec (k : ℝ) : ‖polarAxisVec k‖ = |k| := by
  have hsq : ‖polarAxisVec k‖ ^ 2 = k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

@[simp, grind =] theorem inner_polarAxisVec_left (k : ℝ) (p : E3) :
    ⟪polarAxisVec k, p⟫_ℝ = k * p 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

/-- Householder orthogonal equivalence on `EuclideanSpace ℝ (Fin 3)` mapping `(0, 0, ‖kVec‖)` to
`kVec`. -/
@[expose] def polarAxisAlignEquiv (kVec : E3) : E3 ≃ₗᵢ[ℝ] E3 :=
  (ℝ ∙ (polarAxisVec ‖kVec‖ - kVec))ᗮ.reflection

lemma polarAxisAlignEquiv_def (kVec : E3) :
    polarAxisAlignEquiv kVec = (ℝ ∙ (polarAxisVec ‖kVec‖ - kVec))ᗮ.reflection := rfl

@[simp, grind =] theorem polarAxisAlignEquiv_polarAxisVec (kVec : E3) :
    polarAxisAlignEquiv kVec (polarAxisVec ‖kVec‖) = kVec := Submodule.reflection_sub (by simp)

/-- `polarAxisAlignEquiv kVec` maps `kVec` back to `polarAxisVec ‖kVec‖`. -/
theorem polarAxisAlignEquiv_apply_self (kVec : E3) :
    polarAxisAlignEquiv kVec kVec = polarAxisVec ‖kVec‖ := by
  have h := Submodule.reflection_reflection
    (ℝ ∙ (polarAxisVec ‖kVec‖ - kVec))ᗮ (polarAxisVec ‖kVec‖)
  rwa [← polarAxisAlignEquiv_def, polarAxisAlignEquiv_polarAxisVec] at h

/-- `polarAxisAlignEquiv kVec` is self-inverse. -/
theorem polarAxisAlignEquiv_symm (kVec : E3) :
    (polarAxisAlignEquiv kVec).symm = polarAxisAlignEquiv kVec := rfl

private lemma isOpen_twoCenterCutoffSet (kVec : E3) (Λ : ℝ) :
    IsOpen {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ} :=
  isOpen_lt (continuous_norm.add (continuous_const.sub continuous_id).norm) continuous_const

private lemma indicator_twoCenterCutoff_eq {α : Type*} [Zero α] (v : E3) (Λ : ℝ) (F : ℝ × ℝ → α) :
    Set.indicator {p : E3 | ‖p‖ + ‖v - p‖ < Λ} (fun p ↦ F (‖p‖, ‖v - p‖)) =
      fun p ↦ Set.indicator {q : ℝ × ℝ | q.1 + q.2 < Λ} F (‖p‖, ‖v - p‖) := by
  ext p; by_cases hp : ‖p‖ + ‖v - p‖ < Λ <;> simp [Set.indicator, hp]

section OrthogonalIntegrable
variable {E : Type*} [NormedAddCommGroup E]
/-- Integrability of an axisymmetric integrand is invariant under every `U : E3 ≃ₗᵢ[ℝ] E3`. -/
theorem integrable_axisymmetric_linearIsometryEquiv_iff (U : E3 ≃ₗᵢ[ℝ] E3) (kVec : E3)
    (G : ℝ → ℝ → E) :
    Integrable (fun p : E3 ↦ G ‖p‖ (⟪U kVec, p⟫_ℝ / (‖U kVec‖ * ‖p‖))) volume ↔
      Integrable (fun p : E3 ↦ G ‖p‖ (⟪kVec, p⟫_ℝ / (‖kVec‖ * ‖p‖))) volume := by
  rw [← U.measurePreserving.integrable_comp_emb U.toMeasurableEquiv.measurableEmbedding]
  exact integrable_congr (Filter.Eventually.of_forall fun p ↦ by
    simp only [Function.comp_apply, U.norm_map, U.inner_map_map])

/-- Integrability of `p ↦ F (‖p‖, ‖kVec - p‖)` is invariant under every `U : E3 ≃ₗᵢ[ℝ] E3`. -/
theorem integrable_twoCenter_linearIsometryEquiv_iff (U : E3 ≃ₗᵢ[ℝ] E3) (kVec : E3)
    (F : ℝ × ℝ → E) :
    Integrable (fun p : E3 ↦ F (‖p‖, ‖U kVec - p‖)) volume ↔
      Integrable (fun p : E3 ↦ F (‖p‖, ‖kVec - p‖)) volume := by
  rw [← U.measurePreserving.integrable_comp_emb U.toMeasurableEquiv.measurableEmbedding]
  exact integrable_congr (Filter.Eventually.of_forall fun p ↦ by
    simp only [Function.comp_apply, ← map_sub, U.norm_map])

/-- Integrability on `{p | ‖p‖ + ‖kVec - p‖ < Λ}` is invariant under every `U : E3 ≃ₗᵢ[ℝ] E3`. -/
theorem integrableOn_twoCenter_cutoff_linearIsometryEquiv_iff (U : E3 ≃ₗᵢ[ℝ] E3) (kVec : E3)
    (Λ : ℝ) (F : ℝ × ℝ → E) :
    IntegrableOn (fun p : E3 ↦ F (‖p‖, ‖U kVec - p‖)) {p : E3 | ‖p‖ + ‖U kVec - p‖ < Λ} volume ↔
      IntegrableOn (fun p : E3 ↦ F (‖p‖, ‖kVec - p‖)) {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ} volume := by
  rw [← integrable_indicator_iff (isOpen_twoCenterCutoffSet (U kVec) Λ).measurableSet,
    ← integrable_indicator_iff (isOpen_twoCenterCutoffSet kVec Λ).measurableSet,
    indicator_twoCenterCutoff_eq, indicator_twoCenterCutoff_eq]
  exact integrable_twoCenter_linearIsometryEquiv_iff U kVec _
end OrthogonalIntegrable

section OrthogonalIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Bochner integral of an axisymmetric integrand is invariant under every `U : E3 ≃ₗᵢ[ℝ] E3`. -/
theorem integral_axisymmetric_linearIsometryEquiv (U : E3 ≃ₗᵢ[ℝ] E3) (kVec : E3) (G : ℝ → ℝ → E) :
    (∫ p : E3, G ‖p‖ (⟪U kVec, p⟫_ℝ / (‖U kVec‖ * ‖p‖))) =
      ∫ p : E3, G ‖p‖ (⟪kVec, p⟫_ℝ / (‖kVec‖ * ‖p‖)) := by
  rw [← U.measurePreserving.integral_comp U.toMeasurableEquiv.measurableEmbedding]
  congr 1 with p; simp only [U.norm_map, U.inner_map_map]

/-- Orthogonal invariance of two-center Bochner integrals on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integral_twoCenter_linearIsometryEquiv (U : E3 ≃ₗᵢ[ℝ] E3) (kVec : E3) (F : ℝ × ℝ → E) :
    (∫ p : E3, F (‖p‖, ‖U kVec - p‖)) = ∫ p : E3, F (‖p‖, ‖kVec - p‖) := by
  rw [← U.measurePreserving.integral_comp U.toMeasurableEquiv.measurableEmbedding]
  congr 1 with p; simp only [← map_sub, U.norm_map]

/-- Orthogonal invariance of ellipsoidal-cutoff two-center Bochner integrals. -/
theorem setIntegral_twoCenter_cutoff_linearIsometryEquiv (U : E3 ≃ₗᵢ[ℝ] E3) (kVec : E3) (Λ : ℝ)
    (F : ℝ × ℝ → E) :
    (∫ p in {p : E3 | ‖p‖ + ‖U kVec - p‖ < Λ}, F (‖p‖, ‖U kVec - p‖)) =
      ∫ p in {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ}, F (‖p‖, ‖kVec - p‖) := by
  rw [← integral_indicator (isOpen_twoCenterCutoffSet (U kVec) Λ).measurableSet,
    ← integral_indicator (isOpen_twoCenterCutoffSet kVec Λ).measurableSet,
    indicator_twoCenterCutoff_eq, indicator_twoCenterCutoff_eq]
  exact integral_twoCenter_linearIsometryEquiv U kVec _

/-- Exchange symmetry `p ↦ kVec - p` of two-center Bochner integrals on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem integral_twoCenter_swap (kVec : E3) (F : ℝ × ℝ → E) :
    (∫ p : E3, F (‖kVec - p‖, ‖p‖)) = ∫ p : E3, F (‖p‖, ‖kVec - p‖) := by
  let e : E3 ≃ᵐ E3 := (Homeomorph.subLeft kVec).toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := volume.measurePreserving_sub_left kVec
  rw [← hmp.integral_comp e.measurableEmbedding]; congr 1 with p; simp [e]
end OrthogonalIntegral

/-! ## Section 2: Axisymmetric Spherical Integration and Product Integrability -/

private def cylPolarFin3 (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 1 * Real.sqrt (1 - v 2 ^ 2) * Real.cos (v 0),
    v 1 * Real.sqrt (1 - v 2 ^ 2) * Real.sin (v 0), v 1 * v 2]

private def cylPolarJacobian (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(v 1 * Real.sqrt (1 - v 2 ^ 2) * Real.sin (v 0))
    | 0, 1 => Real.sqrt (1 - v 2 ^ 2) * Real.cos (v 0)
    | 0, 2 => -(v 1 * v 2 / Real.sqrt (1 - v 2 ^ 2) * Real.cos (v 0))
    | 1, 0 => v 1 * Real.sqrt (1 - v 2 ^ 2) * Real.cos (v 0)
    | 1, 1 => Real.sqrt (1 - v 2 ^ 2) * Real.sin (v 0)
    | 1, 2 => -(v 1 * v 2 / Real.sqrt (1 - v 2 ^ 2) * Real.sin (v 0))
    | 2, 0 => 0 | 2, 1 => v 2 | 2, 2 => v 1

private lemma hasFDerivAt_cylPolarFin3 {v : Fin 3 → ℝ} (hw : v 2 ∈ Set.Ioo (-1 : ℝ) 1) :
    HasFDerivAt cylPolarFin3 (Matrix.toLin' (cylPolarJacobian v)).toContinuousLinearMap v := by
  set L := (Matrix.toLin' (cylPolarJacobian v)).toContinuousLinearMap
  have hpos : 0 < 1 - v 2 ^ 2 := by nlinarith [hw.1, hw.2]
  have hρne : Real.sqrt (1 - v 2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hc (k : Fin 3) : HasFDerivAt (fun u : Fin 3 → ℝ ↦ u k)
      (ContinuousLinearMap.proj (R := ℝ) k) v := hasFDerivAt_apply k v
  have hpow : HasFDerivAt (fun u : Fin 3 → ℝ ↦ u 2 ^ 2)
      ((2 * v 2) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) v :=
    ((hc 2).pow 2).congr_fderiv (ContinuousLinearMap.ext fun u ↦ by simp)
  have hsub : HasFDerivAt (fun u : Fin 3 → ℝ ↦ 1 - u 2 ^ 2)
      ((-(2 * v 2)) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) v :=
    ((hasFDerivAt_const (1 : ℝ) v).sub hpow).congr_fderiv (ContinuousLinearMap.ext fun u ↦ by simp)
  have hrad : HasFDerivAt (fun u : Fin 3 → ℝ ↦ Real.sqrt (1 - u 2 ^ 2))
      ((-(v 2 / Real.sqrt (1 - v 2 ^ 2))) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) v :=
    (hsub.sqrt hpos.ne').congr_fderiv (ContinuousLinearMap.ext fun u ↦ by
      change (1 / (2 * Real.sqrt (1 - v 2 ^ 2))) * (-(2 * v 2) * u 2) =
        -(v 2 / Real.sqrt (1 - v 2 ^ 2)) * u 2; field_simp [hρne])
  have hL (k : Fin 3) (f' : (Fin 3 → ℝ) →L[ℝ] ℝ)
      (h : ∀ u, f' u = (cylPolarJacobian v).mulVec u k) :
      f' = (ContinuousLinearMap.proj (R := ℝ) k).comp L := ContinuousLinearMap.ext h
  rw [show L = ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i).comp L from
    by ext u i; rfl, hasFDerivAt_pi]; intro i; fin_cases i
  · exact (((hc 1).mul hrad).mul
      ((Real.hasDerivAt_cos (v 0)).comp_hasFDerivAt v (hc 0))).congr_fderiv
      (hL 0 _ fun u ↦ by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cylPolarJacobian]; ring)
  · exact (((hc 1).mul hrad).mul
      ((Real.hasDerivAt_sin (v 0)).comp_hasFDerivAt v (hc 0))).congr_fderiv
      (hL 1 _ fun u ↦ by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cylPolarJacobian]; ring)
  · exact ((hc 1).mul (hc 2)).congr_fderiv
      (hL 2 _ fun u ↦ by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cylPolarJacobian]; ring)

private lemma det_cylPolarJacobian {v : Fin 3 → ℝ} (hw : v 2 ∈ Set.Ioo (-1 : ℝ) 1) :
    ((Matrix.toLin' (cylPolarJacobian v)).toContinuousLinearMap).det = -(v 1 ^ 2) := by
  have hpos : 0 < 1 - v 2 ^ 2 := by nlinarith [hw.1, hw.2]
  have hρne : Real.sqrt (1 - v 2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hρsq : Real.sqrt (1 - v 2 ^ 2) ^ 2 = 1 - v 2 ^ 2 := Real.sq_sqrt hpos.le
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin', Matrix.det_fin_three]
  simp only [cylPolarJacobian, Matrix.of_apply]; field_simp [hρne]
  linear_combination -(v 1 ^ 2) * (Real.cos (v 0) ^ 2 + Real.sin (v 0) ^ 2) * hρsq -
    v 1 ^ 2 * Real.cos_sq_add_sin_sq (v 0)

private def fin3MeasEquivProd : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private lemma volume_preserving_fin3MeasEquivProd :
    MeasurePreserving fin3MeasEquivProd volume volume :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)).comp
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)

private def cylPolarDomain : Set (Fin 3 → ℝ) :=
  fin3MeasEquivProd ⁻¹' (Set.Ioo (-π) π ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1))

private lemma measurableSet_cylPolarDomain : MeasurableSet cylPolarDomain :=
  fin3MeasEquivProd.measurable (measurableSet_Ioo.prod (measurableSet_Ioi.prod measurableSet_Ioo))

private lemma norm_toLp_cylPolarFin3 {v : Fin 3 → ℝ} (hr : 0 < v 1)
    (hw : v 2 ∈ Set.Ioo (-1 : ℝ) 1) : ‖WithLp.toLp 2 (cylPolarFin3 v)‖ = v 1 := by
  have hpos : 0 < 1 - v 2 ^ 2 := by nlinarith [hw.1, hw.2]
  have hρsq : Real.sqrt (1 - v 2 ^ 2) ^ 2 = 1 - v 2 ^ 2 := Real.sq_sqrt hpos.le
  have hsq : ‖WithLp.toLp 2 (cylPolarFin3 v)‖ ^ 2 = v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 : cylPolarFin3 v 0 = v 1 * Real.sqrt (1 - v 2 ^ 2) * Real.cos (v 0) := rfl
    have h1 : cylPolarFin3 v 1 = v 1 * Real.sqrt (1 - v 2 ^ 2) * Real.sin (v 0) := rfl
    have h2 : cylPolarFin3 v 2 = v 1 * v 2 := rfl
    simp only [h0, h1, h2, Real.norm_eq_abs, sq_abs]
    linear_combination v 1 ^ 2 * (Real.cos (v 0) ^ 2 + Real.sin (v 0) ^ 2) * hρsq +
      v 1 ^ 2 * (1 - v 2 ^ 2) * Real.cos_sq_add_sin_sq (v 0)
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hr.le]

private lemma injOn_cylPolarFin3 : Set.InjOn cylPolarFin3 cylPolarDomain := by
  rintro u hu v hv heq
  have hu1 : 0 < u 1 := hu.2.1; have hu2 : u 2 ∈ Set.Ioo (-1 : ℝ) 1 := hu.2.2
  have hr : u 1 = v 1 := by
    rw [← norm_toLp_cylPolarFin3 hu1 hu2, ← norm_toLp_cylPolarFin3 hv.2.1 hv.2.2, heq]
  have h2 : u 1 * u 2 = v 1 * v 2 := congrFun heq 2
  have hw : u 2 = v 2 := mul_left_cancel₀ hu1.ne' (by rwa [← hr] at h2)
  have hrad : 0 < u 1 * Real.sqrt (1 - u 2 ^ 2) :=
    mul_pos hu1 (Real.sqrt_pos.mpr (by nlinarith [hu2.1, hu2.2]))
  have h0 : u 1 * Real.sqrt (1 - u 2 ^ 2) * Real.cos (u 0) =
      v 1 * Real.sqrt (1 - v 2 ^ 2) * Real.cos (v 0) := congrFun heq 0
  have h1 : u 1 * Real.sqrt (1 - u 2 ^ 2) * Real.sin (u 0) =
      v 1 * Real.sqrt (1 - v 2 ^ 2) * Real.sin (v 0) := congrFun heq 1
  have hc : Real.cos (u 0) = Real.cos (v 0) := mul_left_cancel₀ hrad.ne' (by rwa [← hr, ← hw] at h0)
  have hs : Real.sin (u 0) = Real.sin (v 0) := mul_left_cancel₀ hrad.ne' (by rwa [← hr, ← hw] at h1)
  have harg (θ : ℝ) (hθ : θ ∈ Set.Ioo (-π) π) :
      Complex.arg ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) = θ := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
      Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2.le⟩
  have hθ : u 0 = v 0 := by rw [← harg (u 0) hu.1, ← harg (v 0) hv.1, hc, hs]
  ext i; fin_cases i <;> assumption

private lemma cylPolarFin3_image_compl_null :
    volume (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (cylPolarFin3 '' cylPolarDomain) : Set E3)ᶜ) = 0 := by
  let K : Submodule ℝ E3 := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toLinearMap
  have hK0 : (volume : Measure E3) (K : Set E3) = 0 := Measure.addHaar_submodule _ _ fun htop ↦ by
    have hv : WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℝ) ∈ K := by rw [htop]; trivial
    simp [K, LinearMap.mem_ker] at hv
  refine measure_mono_null (fun p hp ↦ ?_) hK0
  simp only [K, SetLike.mem_coe, LinearMap.mem_ker]; change p 1 = 0; by_contra hp1; apply hp
  have hxy : 0 < p 0 ^ 2 + p 1 ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hp1)
  have hnsq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  have hr_sq : 0 < ‖p‖ ^ 2 := by linarith [sq_nonneg (p 2)]
  have hr : 0 < ‖p‖ := by nlinarith [norm_nonneg p]
  set w : ℝ := p 2 / ‖p‖
  have hw_sq : 1 - w ^ 2 = (p 0 ^ 2 + p 1 ^ 2) / ‖p‖ ^ 2 := by
    dsimp only [w]; field_simp [hr.ne']; linarith
  have hw : w ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp (by
    rw [← sq_lt_one_iff_abs_lt_one]; linarith [div_pos hxy hr_sq])
  let z : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
  have hθ : Complex.arg z ∈ Set.Ioo (-π) π :=
    ⟨Complex.neg_pi_lt_arg z, Complex.arg_lt_pi_iff.mpr (Or.inr (by simpa [z] using hp1))⟩
  have hzne : z ≠ 0 := fun hz ↦ hp1 (by simpa [z] using congrArg Complex.im hz)
  have hrad : ‖p‖ * Real.sqrt (1 - w ^ 2) = ‖z‖ := by
    rw [hw_sq, Real.sqrt_div (by positivity), Real.sqrt_sq hr.le, mul_div_cancel₀ _ hr.ne',
      Complex.norm_def, Complex.normSq_add_mul_I]
  refine ⟨![Complex.arg z, ‖p‖, w], ⟨hθ, hr, hw⟩, ?_⟩
  ext i; fin_cases i
  · change ‖p‖ * Real.sqrt (1 - w ^ 2) * Real.cos (Complex.arg z) = p 0
    rw [hrad, Complex.cos_arg hzne]
    simpa [z] using mul_div_cancel₀ (p 0) (norm_ne_zero_iff.mpr hzne)
  · change ‖p‖ * Real.sqrt (1 - w ^ 2) * Real.sin (Complex.arg z) = p 1; rw [hrad, Complex.sin_arg]
    simpa [z] using mul_div_cancel₀ (p 1) (norm_ne_zero_iff.mpr hzne)
  · exact mul_div_cancel₀ (p 2) hr.ne'

section AxisymmetricSpherical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma cylPolar_integrand_eq {kVec : E3} (hkpos : 0 < ‖kVec‖) (G : ℝ → ℝ → E)
    {v : Fin 3 → ℝ} (hv : v ∈ cylPolarDomain) :
    |((Matrix.toLin' (cylPolarJacobian v)).toContinuousLinearMap).det| •
      G ‖MeasurableEquiv.toLp 2 (Fin 3 → ℝ) (cylPolarFin3 v)‖
        (⟪polarAxisVec ‖kVec‖, MeasurableEquiv.toLp 2 (Fin 3 → ℝ) (cylPolarFin3 v)⟫_ℝ /
          (‖polarAxisVec ‖kVec‖‖ * ‖MeasurableEquiv.toLp 2 (Fin 3 → ℝ) (cylPolarFin3 v)‖)) =
    ((fin3MeasEquivProd v).2.1 ^ 2) •
      G (fin3MeasEquivProd v).2.1 (fin3MeasEquivProd v).2.2 := by
  have hr : 0 < v 1 := hv.2.1; have hw : v 2 ∈ Set.Ioo (-1 : ℝ) 1 := hv.2.2
  have hn : ‖WithLp.toLp 2 (cylPolarFin3 v)‖ = v 1 := norm_toLp_cylPolarFin3 hr hw
  have hinner : ⟪polarAxisVec ‖kVec‖, WithLp.toLp 2 (cylPolarFin3 v)⟫_ℝ /
      (‖polarAxisVec ‖kVec‖‖ * ‖WithLp.toLp 2 (cylPolarFin3 v)‖) = v 2 := by
    rw [inner_polarAxisVec_left, norm_polarAxisVec, abs_of_pos hkpos, hn]
    change (‖kVec‖ * (v 1 * v 2)) / (‖kVec‖ * v 1) = v 2; field_simp [hkpos.ne', hr.ne']
  rw [MeasurableEquiv.coe_toLp, det_cylPolarJacobian hw, abs_neg, abs_of_nonneg (sq_nonneg _),
    hinner, hn]; rfl

/-- Product-domain integrability characterization for axisymmetric functions on
`EuclideanSpace ℝ (Fin 3)` relative to any nonzero axis `kVec`. -/
theorem integrable_axisymmetric_fin_three_iff {kVec : E3} (hk : kVec ≠ 0) (G : ℝ → ℝ → E) :
    Integrable (fun p : E3 ↦ G ‖p‖ (⟪kVec, p⟫_ℝ / (‖kVec‖ * ‖p‖))) volume ↔
      IntegrableOn (fun q : ℝ × ℝ ↦ (q.1 ^ 2) • G q.1 q.2)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1) volume := by
  have hkpos : 0 < ‖kVec‖ := norm_pos_iff.mpr hk
  rw [← polarAxisAlignEquiv_polarAxisVec kVec,
    integrable_axisymmetric_linearIsometryEquiv_iff (polarAxisAlignEquiv kVec)
      (polarAxisVec ‖kVec‖) G]
  have hae : ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (cylPolarFin3 '' cylPolarDomain) : Set E3) =ᵐ[volume] Set.univ :=
    ae_eq_univ.mpr cylPolarFin3_image_compl_null
  rw [← integrableOn_univ, ← integrableOn_congr_set_ae hae]
  change IntegrableOn ((fun x : Fin 3 → ℝ ↦ G ‖MeasurableEquiv.toLp 2 (Fin 3 → ℝ) x‖
      (⟪polarAxisVec ‖kVec‖, MeasurableEquiv.toLp 2 (Fin 3 → ℝ) x⟫_ℝ /
        (‖polarAxisVec ‖kVec‖‖ * ‖MeasurableEquiv.toLp 2 (Fin 3 → ℝ) x‖))) ∘
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm)
    ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' (cylPolarFin3 '' cylPolarDomain)) volume ↔ _
  have hmpLp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  rw [hmpLp.integrableOn_comp_preimage
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_cylPolarDomain
      (fun v hv ↦ (hasFDerivAt_cylPolarFin3 hv.2.2).hasFDerivWithinAt) injOn_cylPolarFin3,
    integrableOn_congr_fun (fun v hv ↦ cylPolar_integrand_eq hkpos G hv)
      measurableSet_cylPolarDomain]
  change IntegrableOn ((fun z : ℝ × (ℝ × ℝ) ↦ (z.2.1 ^ 2) • G z.2.1 z.2.2) ∘ fin3MeasEquivProd)
      (fin3MeasEquivProd ⁻¹' (Set.Ioo (-π) π ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1)))
      volume ↔ _
  rw [volume_preserving_fin3MeasEquivProd.integrableOn_comp_preimage
      fin3MeasEquivProd.measurableEmbedding,
    IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hμ_ne : volume.restrict (Set.Ioo (-π) π) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
  exact Integrable.comp_snd_iff (f := fun q : ℝ × ℝ ↦ (q.1 ^ 2) • G q.1 q.2)
    (ν := volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1)) hμ_ne

/-- Iterated Tonelli–Fubini integrability characterization for axisymmetric functions on
`EuclideanSpace ℝ (Fin 3)` under a.e. strong measurability on `(0, ∞) × (-1, 1)`. -/
theorem integrable_axisymmetric_fin_three_iff_iterated {kVec : E3} (hk : kVec ≠ 0)
    {G : ℝ → ℝ → E} (hG : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ G q.1 q.2)
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1))) :
    Integrable (fun p : E3 ↦ G ‖p‖ (⟪kVec, p⟫_ℝ / (‖kVec‖ * ‖p‖))) volume ↔
      (∀ᵐ r ∂volume.restrict (Set.Ioi (0 : ℝ)),
        IntegrableOn (fun w ↦ G r w) (Set.Ioo (-1 : ℝ) 1) volume) ∧
      IntegrableOn (fun r ↦ r ^ 2 * ∫ w in Set.Ioo (-1 : ℝ) 1, ‖G r w‖)
        (Set.Ioi (0 : ℝ)) volume := by
  rw [integrable_axisymmetric_fin_three_iff hk G]
  have hG_smul : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ (q.1 ^ 2) • G q.1 q.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((continuous_fst.pow 2).aestronglyMeasurable).smul hG
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, integrable_prod_iff hG_smul]
  refine and_congr (Filter.eventually_congr ?_)
    (integrableOn_congr_fun (fun r _ ↦ ?_) measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact integrable_smul_iff (pow_ne_zero 2 (mem_Ioi.mp hr).ne') (fun w ↦ G r w)
  · simp_rw [norm_smul, Real.norm_of_nonneg (sq_nonneg r), integral_const_mul]

/-- Unconditional two-dimensional product-domain Bochner integral formula for axisymmetric
functions on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integral_axisymmetric_fin_three_prod {kVec : E3} (hk : kVec ≠ 0) (G : ℝ → ℝ → E) :
    (∫ p : E3, G ‖p‖ (⟪kVec, p⟫_ℝ / (‖kVec‖ * ‖p‖))) =
      (2 * π) • ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1, (q.1 ^ 2) • G q.1 q.2 := by
  have hkpos : 0 < ‖kVec‖ := norm_pos_iff.mpr hk
  conv_lhs =>
    rw [← polarAxisAlignEquiv_polarAxisVec kVec,
      integral_axisymmetric_linearIsometryEquiv (polarAxisAlignEquiv kVec)
        (polarAxisVec ‖kVec‖) G]
  have hae : ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (cylPolarFin3 '' cylPolarDomain) : Set E3) =ᵐ[volume] Set.univ :=
    ae_eq_univ.mpr cylPolarFin3_image_compl_null
  rw [← setIntegral_univ, ← setIntegral_congr_set hae]
  change ∫ p in (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' (cylPolarFin3 '' cylPolarDomain),
    (fun x : Fin 3 → ℝ ↦ G ‖MeasurableEquiv.toLp 2 (Fin 3 → ℝ) x‖
      (⟪polarAxisVec ‖kVec‖, MeasurableEquiv.toLp 2 (Fin 3 → ℝ) x⟫_ℝ /
        (‖polarAxisVec ‖kVec‖‖ * ‖MeasurableEquiv.toLp 2 (Fin 3 → ℝ) x‖)))
      ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm p) = _
  have hmpLp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  rw [hmpLp.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
      (fun x : Fin 3 → ℝ ↦ G ‖MeasurableEquiv.toLp 2 (Fin 3 → ℝ) x‖
        (⟪polarAxisVec ‖kVec‖, MeasurableEquiv.toLp 2 (Fin 3 → ℝ) x⟫_ℝ /
          (‖polarAxisVec ‖kVec‖‖ * ‖MeasurableEquiv.toLp 2 (Fin 3 → ℝ) x‖)))
      (cylPolarFin3 '' cylPolarDomain),
    integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_cylPolarDomain
      (fun v hv ↦ (hasFDerivAt_cylPolarFin3 hv.2.2).hasFDerivWithinAt) injOn_cylPolarFin3,
    setIntegral_congr_fun measurableSet_cylPolarDomain
      (fun v hv ↦ cylPolar_integrand_eq hkpos G hv), cylPolarDomain,
    volume_preserving_fin3MeasEquivProd.setIntegral_preimage_emb
      fin3MeasEquivProd.measurableEmbedding
      (fun z : ℝ × (ℝ × ℝ) ↦ (z.2.1 ^ 2) • G z.2.1 z.2.2)
      (Set.Ioo (-π) π ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1)),
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_fun_snd (fun q : ℝ × ℝ ↦ (q.1 ^ 2) • G q.1 q.2)]
  have hvol : (volume.restrict (Set.Ioo (-π) π)).real Set.univ = 2 * π := by
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, show π - -π = 2 * π by ring,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hvol]

/-- Iterated spherical Bochner integral formula for integrable axisymmetric functions on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem integral_axisymmetric_fin_three {kVec : E3} (hk : kVec ≠ 0) {G : ℝ → ℝ → E}
    (hG : Integrable (fun p : E3 ↦ G ‖p‖ (⟪kVec, p⟫_ℝ / (‖kVec‖ * ‖p‖))) volume) :
    (∫ p : E3, G ‖p‖ (⟪kVec, p⟫_ℝ / (‖kVec‖ * ‖p‖))) =
      (2 * π) • ∫ r in Set.Ioi (0 : ℝ), ∫ w in Set.Ioo (-1 : ℝ) 1, (r ^ 2) • G r w := by
  have hprod := (integrable_axisymmetric_fin_three_iff hk G).mp hG
  rw [integral_axisymmetric_fin_three_prod hk G]
  rw [Measure.volume_eq_prod] at hprod ⊢; exact congrArg ((2 * π) • ·) (setIntegral_prod _ hprod)

private lemma norm_sub_eq_sqrt_ae {kVec : E3} (hk : kVec ≠ 0) :
    ∀ᵐ p : E3 ∂volume, ‖kVec - p‖ =
      Real.sqrt (‖kVec‖ ^ 2 + ‖p‖ ^ 2 - 2 * ‖kVec‖ * ‖p‖ * (⟪kVec, p⟫_ℝ / (‖kVec‖ * ‖p‖))) := by
  have h0 : ∀ᵐ p : E3 ∂volume, p ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [h0] with p hp
  have hkpos : (‖kVec‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hk
  have hppos : (‖p‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hp
  rw [← Real.sqrt_sq (norm_nonneg (kVec - p)), norm_sub_sq_real]; congr 1
  field_simp [hkpos, hppos]; ring

/-- Spherical product-domain integrability characterization for two-center functions. -/
theorem integrable_twoCenter_spherical_iff {kVec : E3} (hk : kVec ≠ 0) (F : ℝ × ℝ → E) :
    Integrable (fun p : E3 ↦ F (‖p‖, ‖kVec - p‖)) volume ↔
      IntegrableOn (fun q : ℝ × ℝ ↦ (q.1 ^ 2) •
          F (q.1, Real.sqrt (‖kVec‖ ^ 2 + q.1 ^ 2 - 2 * ‖kVec‖ * q.1 * q.2)))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1) volume := by
  rw [integrable_congr ((norm_sub_eq_sqrt_ae hk).mono fun p hp ↦ by rw [hp])]
  exact integrable_axisymmetric_fin_three_iff hk
    (fun r w ↦ F (r, Real.sqrt (‖kVec‖ ^ 2 + r ^ 2 - 2 * ‖kVec‖ * r * w)))

/-- Unconditional two-dimensional spherical product-domain Bochner integral formula for two-center
functions on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integral_twoCenter_spherical_prod {kVec : E3} (hk : kVec ≠ 0) (F : ℝ × ℝ → E) :
    (∫ p : E3, F (‖p‖, ‖kVec - p‖)) =
      ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1, (2 * π * q.1 ^ 2) •
        F (q.1, Real.sqrt (‖kVec‖ ^ 2 + q.1 ^ 2 - 2 * ‖kVec‖ * q.1 * q.2)) := by
  rw [integral_congr_ae ((norm_sub_eq_sqrt_ae hk).mono fun p hp ↦ by rw [hp]),
    integral_axisymmetric_fin_three_prod hk
      (fun r w ↦ F (r, Real.sqrt (‖kVec‖ ^ 2 + r ^ 2 - 2 * ‖kVec‖ * r * w))), ← integral_smul]
  exact setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun _ _ ↦ by rw [smul_smul]

/-- Iterated spherical Bochner integral formula for integrable two-center functions. -/
theorem integral_twoCenter_spherical {kVec : E3} (hk : kVec ≠ 0) {F : ℝ × ℝ → E}
    (hF : Integrable (fun p : E3 ↦ F (‖p‖, ‖kVec - p‖)) volume) :
    (∫ p : E3, F (‖p‖, ‖kVec - p‖)) =
      ∫ r in Set.Ioi (0 : ℝ), ∫ w in Set.Ioo (-1 : ℝ) 1,
        (2 * π * r ^ 2) • F (r, Real.sqrt (‖kVec‖ ^ 2 + r ^ 2 - 2 * ‖kVec‖ * r * w)) := by
  have h1 : IntegrableOn (fun q : ℝ × ℝ ↦ (2 * π) • (q.1 ^ 2) •
      F (q.1, Real.sqrt (‖kVec‖ ^ 2 + q.1 ^ 2 - 2 * ‖kVec‖ * q.1 * q.2)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1) volume :=
    ((integrable_twoCenter_spherical_iff hk F).mp hF).smul (2 * π)
  have hprod : IntegrableOn (fun q : ℝ × ℝ ↦ (2 * π * q.1 ^ 2) •
      F (q.1, Real.sqrt (‖kVec‖ ^ 2 + q.1 ^ 2 - 2 * ‖kVec‖ * q.1 * q.2)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1) volume :=
    h1.congr_fun (fun _ _ ↦ by dsimp only; rw [smul_smul])
      (measurableSet_Ioi.prod measurableSet_Ioo)
  rw [integral_twoCenter_spherical_prod hk F]
  rw [Measure.volume_eq_prod] at hprod ⊢; exact setIntegral_prod _ hprod

private lemma not_integrable_exp_add_cos {kVec : E3} (hk : kVec ≠ 0) :
    ¬ Integrable (fun p : E3 ↦ Real.exp (-‖p‖) + ⟪kVec, p⟫_ℝ / (‖kVec‖ * ‖p‖)) volume := by
  rw [integrable_axisymmetric_fin_three_iff hk (fun r w ↦ Real.exp (-r) + w)]; intro hint
  have hint_sub := hint.mono_set (Set.prod_mono (Set.Ioi_subset_Ioi zero_le_one)
    (Set.Ioo_subset_Ioo (by norm_num : (-1 : ℝ) ≤ 1 / 2) le_rfl))
  have hle : ∀ᵐ q ∂volume.restrict (Set.Ioi (1 : ℝ) ×ˢ Set.Ioo (1 / 2 : ℝ) 1),
      ENNReal.ofReal (1 / 2 : ℝ) ≤ ‖(q.1 ^ 2) • (Real.exp (-q.1) + q.2)‖ₑ := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
    have hr1 : 1 < q.1 := hq.1; have hw1 : 1 / 2 < q.2 := hq.2.1
    have h1 : 1 ≤ q.1 ^ 2 := by nlinarith
    have h2 : 1 / 2 ≤ Real.exp (-q.1) + q.2 := by linarith [Real.exp_pos (-q.1)]
    rw [smul_eq_mul, Real.eNorm_eq_ofReal (by nlinarith)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hpos : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hinf : (∫⁻ _ in Set.Ioi (1 : ℝ) ×ˢ Set.Ioo (1 / 2 : ℝ) 1,
      ENNReal.ofReal (1 / 2 : ℝ)) = ⊤ := by
    rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioi,
      Real.volume_Ioo, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ENNReal.top_mul hpos,
      ENNReal.mul_top hpos]
  exact (hinf ▸ lintegral_mono_ae hle).not_gt hint_sub.hasFiniteIntegral

/-- Sharpness witness for joint product integrability in `integral_axisymmetric_fin_three`: for
`G r w = Real.exp (-r) + w`, the lifted function on `EuclideanSpace ℝ (Fin 3)` is not integrable,
whereas the iterated spherical integral evaluates to `8 * π > 0`. -/
theorem exists_not_integrable_axisymmetric_iterated_ne {kVec : E3} (hk : kVec ≠ 0) :
    ∃ G : ℝ → ℝ → ℝ,
      ¬ Integrable (fun p : E3 ↦ G ‖p‖ (⟪kVec, p⟫_ℝ / (‖kVec‖ * ‖p‖))) volume ∧
      (∫ p : E3, G ‖p‖ (⟪kVec, p⟫_ℝ / (‖kVec‖ * ‖p‖))) = 0 ∧
      (2 * π) * (∫ r in Set.Ioi (0 : ℝ), ∫ w in Set.Ioo (-1 : ℝ) 1, r ^ 2 * G r w) = 8 * π := by
  refine ⟨fun r w ↦ Real.exp (-r) + w, not_integrable_exp_add_cos hk,
    integral_undef (not_integrable_exp_add_cos hk), ?_⟩
  have hinner (r : ℝ) :
      (∫ w in Set.Ioo (-1 : ℝ) 1, r ^ 2 * (Real.exp (-r) + w)) = 2 * (Real.exp (-r) * r ^ 2) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      show (fun w : ℝ ↦ r ^ 2 * (Real.exp (-r) + w)) =
        fun w ↦ r ^ 2 * Real.exp (-r) + r ^ 2 * w from funext fun _ ↦ by ring,
      intervalIntegral.integral_add intervalIntegrable_const (intervalIntegrable_id.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]; ring
  have hgamma : (∫ r in Set.Ioi (0 : ℝ), Real.exp (-r) * r ^ 2) = 2 := by
    have h3 := Real.Gamma_eq_integral (s := 3) (by norm_num)
    have hcongr : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((3 : ℝ) - 1)) =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hcongr, show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial] at h3
    simpa using h3.symm
  simp_rw [hinner, integral_const_mul, hgamma]; ring
end AxisymmetricSpherical

/-! ## Section 3: Two-Center Bipolar Distance Coordinates -/

private def prodCLM (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearMap.prod
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma det_prodCLM (a b c d : ℝ) : (prodCLM a b c d).det = a * d - b * c := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]; simp [prodCLM, LinearMap.toMatrix_apply]

/-- Open two-center bipolar domain `{(p, l) ∈ ℝ × ℝ | |p - l| < k ∧ k < p + l}`. -/
@[expose] def twoCenterRegion (k : ℝ) : Set (ℝ × ℝ) := {q | |q.1 - q.2| < k ∧ k < q.1 + q.2}

lemma twoCenterRegion_def (k : ℝ) :
    twoCenterRegion k = {q : ℝ × ℝ | |q.1 - q.2| < k ∧ k < q.1 + q.2} := rfl

@[simp, grind =] lemma mem_twoCenterRegion_iff (k : ℝ) (q : ℝ × ℝ) :
    q ∈ twoCenterRegion k ↔ |q.1 - q.2| < k ∧ k < q.1 + q.2 := Iff.rfl

/-- Closed two-center bipolar domain `{(p, l) ∈ ℝ × ℝ | |p - l| ≤ k ∧ k ≤ p + l}`. -/
@[expose] def twoCenterClosedRegion (k : ℝ) : Set (ℝ × ℝ) := {q | |q.1 - q.2| ≤ k ∧ k ≤ q.1 + q.2}

lemma twoCenterClosedRegion_def (k : ℝ) :
    twoCenterClosedRegion k = {q : ℝ × ℝ | |q.1 - q.2| ≤ k ∧ k ≤ q.1 + q.2} := rfl

@[simp, grind =] lemma mem_twoCenterClosedRegion_iff (k : ℝ) (q : ℝ × ℝ) :
    q ∈ twoCenterClosedRegion k ↔ |q.1 - q.2| ≤ k ∧ k ≤ q.1 + q.2 := Iff.rfl

/-- `twoCenterRegion k` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_twoCenterRegion (k : ℝ) : IsOpen (twoCenterRegion k) :=
  (isOpen_lt (continuous_fst.sub continuous_snd).abs continuous_const).inter
    (isOpen_lt continuous_const (continuous_fst.add continuous_snd))

/-- `twoCenterRegion k` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_twoCenterRegion (k : ℝ) : MeasurableSet (twoCenterRegion k) :=
  (isOpen_twoCenterRegion k).measurableSet

/-- `twoCenterClosedRegion k` is a closed subset of `ℝ × ℝ`. -/
theorem isClosed_twoCenterClosedRegion (k : ℝ) : IsClosed (twoCenterClosedRegion k) :=
  (isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const).inter
    (isClosed_le continuous_const (continuous_fst.add continuous_snd))

/-- `twoCenterClosedRegion k` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_twoCenterClosedRegion (k : ℝ) : MeasurableSet (twoCenterClosedRegion k) :=
  (isClosed_twoCenterClosedRegion k).measurableSet

/-- Every point `(p, l) ∈ twoCenterRegion k` has strictly positive coordinates and `k > 0`. -/
theorem pos_of_mem_twoCenterRegion {k : ℝ} {q : ℝ × ℝ} (hq : q ∈ twoCenterRegion k) :
    0 < q.1 ∧ 0 < q.2 ∧ 0 < k := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hq.1
  exact ⟨by linarith [hq.2], by linarith [hq.2], lt_of_le_of_lt (abs_nonneg _) hq.1⟩

/-- `twoCenterRegion k` is empty whenever `k ≤ 0`. -/
theorem twoCenterRegion_eq_empty_of_nonpos {k : ℝ} (hk : k ≤ 0) : twoCenterRegion k = ∅ := by
  ext q; simp only [mem_twoCenterRegion_iff, mem_empty_iff_false, iff_false]
  intro hq; linarith [abs_nonneg (q.1 - q.2), hq.1]

/-- Inclusion `twoCenterRegion k ⊆ twoCenterClosedRegion k`. -/
theorem twoCenterRegion_subset_twoCenterClosedRegion (k : ℝ) :
    twoCenterRegion k ⊆ twoCenterClosedRegion k := fun _ hq ↦ ⟨hq.1.le, hq.2.le⟩

/-- Every pair `(‖p‖, ‖kVec - p‖)` lies in `twoCenterClosedRegion ‖kVec‖`. -/
theorem norm_sub_mem_twoCenterClosedRegion (kVec p : E3) :
    (‖p‖, ‖kVec - p‖) ∈ twoCenterClosedRegion ‖kVec‖ := by
  refine ⟨?_, ?_⟩
  · calc |‖p‖ - ‖kVec - p‖| ≤ ‖p + (kVec - p)‖ := by
          rw [← sub_neg_eq_add, ← norm_neg (kVec - p)]; exact abs_norm_sub_norm_le p (-(kVec - p))
      _ = ‖kVec‖ := by rw [add_sub_cancel]
  · calc ‖kVec‖ = ‖p + (kVec - p)‖ := by rw [add_sub_cancel]
      _ ≤ ‖p‖ + ‖kVec - p‖ := norm_add_le p (kVec - p)

private lemma volume_affineLine_eq_zero (a b c : ℝ) (hb : b = 1 ∨ b = -1) :
    volume {q : ℝ × ℝ | a * q.1 + b * q.2 = c} = 0 := by
  have hm : MeasurableSet {q : ℝ × ℝ | a * q.1 + b * q.2 = c} :=
    (isClosed_eq ((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd)) continuous_const).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have hslice (x : ℝ) : volume (Prod.mk x ⁻¹' {q : ℝ × ℝ | a * q.1 + b * q.2 = c}) = 0 := by
    rcases hb with rfl | rfl
    · rw [show Prod.mk x ⁻¹' {q : ℝ × ℝ | a * q.1 + 1 * q.2 = c} = {c - a * x} by
        ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        change a * x + 1 * y = c ↔ y = c - a * x; constructor <;> intro h <;> linarith,
        measure_singleton]
    · rw [show Prod.mk x ⁻¹' {q : ℝ × ℝ | a * q.1 + -1 * q.2 = c} = {a * x - c} by
        ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        change a * x + -1 * y = c ↔ y = a * x - c; constructor <;> intro h <;> linarith,
        measure_singleton]
  simp_rw [hslice]; simp

/-- Open and closed two-center bipolar domains agree almost everywhere for every `k : ℝ`. -/
theorem twoCenterRegion_ae_eq_twoCenterClosedRegion (k : ℝ) :
    twoCenterRegion k =ᵐ[volume] twoCenterClosedRegion k := by
  rw [ae_eq_set]
  have h1 : twoCenterRegion k \ twoCenterClosedRegion k = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hq ↦ hq.2 ⟨hq.1.1.le, hq.1.2.le⟩
  refine ⟨by rw [h1, measure_empty], ?_⟩
  have hsub : twoCenterClosedRegion k \ twoCenterRegion k ⊆
      ({q : ℝ × ℝ | 1 * q.1 + (-1) * q.2 = k} ∪ {q : ℝ × ℝ | 1 * q.1 + (-1) * q.2 = -k}) ∪
        {q : ℝ × ℝ | 1 * q.1 + 1 * q.2 = k} := by
    rintro ⟨p, l⟩ ⟨⟨hle, hge⟩, hnot⟩
    rw [mem_twoCenterRegion_iff, not_and_or, not_lt, not_lt] at hnot
    rcases hnot with h1 | h2
    · left
      rcases (abs_eq (le_trans (abs_nonneg _) hle)).mp (le_antisymm hle h1) with hp | hn
      · left; change 1 * p + -1 * l = k; linarith
      · right; change 1 * p + -1 * l = -k; linarith
    · right; change 1 * p + 1 * l = k; linarith
  exact measure_mono_null hsub (measure_union_null
    (measure_union_null (volume_affineLine_eq_zero 1 (-1) k (Or.inr rfl))
      (volume_affineLine_eq_zero 1 (-1) (-k) (Or.inr rfl)))
    (volume_affineLine_eq_zero 1 1 k (Or.inl rfl)))

private def bipolarToSpherical (k : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1, (k ^ 2 + q.1 ^ 2 - q.2 ^ 2) / (2 * k * q.1))

private def bipolarToSphericalFDeriv (k : ℝ) (q : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  prodCLM 1 0 ((q.1 ^ 2 - k ^ 2 + q.2 ^ 2) / (2 * k * q.1 ^ 2)) (-q.2 / (k * q.1))

private lemma hasFDerivAt_bipolarToSpherical {k : ℝ} (hk : 0 < k) {q : ℝ × ℝ} (hq : 0 < q.1) :
    HasFDerivAt (bipolarToSpherical k) (bipolarToSphericalFDeriv k q) q := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
  have h1 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 ^ 2)
      ((2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hfst.pow 2).congr_fderiv (ContinuousLinearMap.ext fun u ↦ by simp)
  have h2 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2 ^ 2)
      ((2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hsnd.pow 2).congr_fderiv (ContinuousLinearMap.ext fun u ↦ by simp)
  have hnum : HasFDerivAt (fun x : ℝ × ℝ ↦ k ^ 2 + x.1 ^ 2 - x.2 ^ 2)
      ((2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (((hasFDerivAt_const (k ^ 2) q).add h1).sub h2).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ by simp)
  have hlin : HasFDerivAt (fun x : ℝ × ℝ ↦ 2 * k * x.1)
      ((2 * k) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hfst.const_mul (2 * k)).congr_fderiv (ContinuousLinearMap.ext fun u ↦ by simp)
  have hinv : HasFDerivAt (fun x : ℝ × ℝ ↦ (2 * k * x.1)⁻¹)
      ((-(2 * k) / (2 * k * q.1) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    ((hasDerivAt_inv (by positivity : 2 * k * q.1 ≠ 0)).comp_hasFDerivAt q hlin).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ by
        change -((2 * k * q.1) ^ 2)⁻¹ * (2 * k * u.1) = -(2 * k) / (2 * k * q.1) ^ 2 * u.1
        ring)
  have hdiv : HasFDerivAt (fun x : ℝ × ℝ ↦ (k ^ 2 + x.1 ^ 2 - x.2 ^ 2) / (2 * k * x.1))
      (((q.1 ^ 2 - k ^ 2 + q.2 ^ 2) / (2 * k * q.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-q.2 / (k * q.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    ((hnum.mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ div_eq_mul_inv _ _)).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ by
        change (k ^ 2 + q.1 ^ 2 - q.2 ^ 2) * (-(2 * k) / (2 * k * q.1) ^ 2 * u.1) +
            (2 * k * q.1)⁻¹ * (2 * q.1 * u.1 - 2 * q.2 * u.2) =
          (q.1 ^ 2 - k ^ 2 + q.2 ^ 2) / (2 * k * q.1 ^ 2) * u.1 + -q.2 / (k * q.1) * u.2
        field_simp [hk.ne', hq.ne']; ring)
  exact (hfst.prodMk hdiv).congr_fderiv
    (ContinuousLinearMap.ext fun u ↦ by ext <;> simp [bipolarToSphericalFDeriv, prodCLM])

private lemma bipolarToSpherical_bijOn {k : ℝ} (hk : 0 < k) :
    Set.BijOn (bipolarToSpherical k) (twoCenterRegion k)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1) := by
  refine ⟨fun q hq ↦ ?_, fun q₁ hq₁ q₂ hq₂ heq ↦ ?_, fun rw hrw ↦ ?_⟩
  · obtain ⟨hp, _, _⟩ := pos_of_mem_twoCenterRegion hq
    obtain ⟨hd1, hd2⟩ := abs_lt.mp hq.1
    have hsq1 : (k - q.1) ^ 2 < q.2 ^ 2 := by
      nlinarith [abs_lt.mp (show |k - q.1| < q.2 from abs_lt.mpr ⟨by linarith, by linarith [hq.2]⟩)]
    refine ⟨hp, ?_, ?_⟩
    · change -1 < (k ^ 2 + q.1 ^ 2 - q.2 ^ 2) / (2 * k * q.1)
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    · change (k ^ 2 + q.1 ^ 2 - q.2 ^ 2) / (2 * k * q.1) < 1
      rw [div_lt_iff₀ (by positivity)]; nlinarith
  · obtain ⟨_, hl₁, _⟩ := pos_of_mem_twoCenterRegion hq₁
    obtain ⟨hp₂, hl₂, _⟩ := pos_of_mem_twoCenterRegion hq₂
    have hp : (bipolarToSpherical k q₁).1 = (bipolarToSpherical k q₂).1 := congrArg Prod.fst heq
    have hw : (bipolarToSpherical k q₁).2 = (bipolarToSpherical k q₂).2 := congrArg Prod.snd heq
    dsimp only [bipolarToSpherical] at hp hw
    rw [hp, div_eq_div_iff (by positivity) (by positivity)] at hw
    have hlsq : q₁.2 ^ 2 = q₂.2 ^ 2 := by
      have hsub := mul_right_cancel₀ (by positivity : (2 * k * q₂.1) ≠ 0) hw; linarith
    exact Prod.ext hp (by rw [← Real.sqrt_sq hl₁.le, ← Real.sqrt_sq hl₂.le, hlsq])
  · have hr : 0 < rw.1 := hrw.1; have hkr : 0 < k * rw.1 := mul_pos hk hr
    have hrad_gt : (k - rw.1) ^ 2 < k ^ 2 + rw.1 ^ 2 - 2 * k * rw.1 * rw.2 := by nlinarith [hrw.2.2]
    have hrad_lt : k ^ 2 + rw.1 ^ 2 - 2 * k * rw.1 * rw.2 < (k + rw.1) ^ 2 := by nlinarith [hrw.2.1]
    set l : ℝ := Real.sqrt (k ^ 2 + rw.1 ^ 2 - 2 * k * rw.1 * rw.2)
    have hlsq : l ^ 2 = k ^ 2 + rw.1 ^ 2 - 2 * k * rw.1 * rw.2 :=
      Real.sq_sqrt (le_trans (sq_nonneg _) hrad_gt.le)
    have hl_gt : |k - rw.1| < l :=
      Real.sqrt_sq_eq_abs (k - rw.1) ▸ Real.sqrt_lt_sqrt (sq_nonneg _) hrad_gt
    have hl_lt : l < k + rw.1 := Real.sqrt_sq (by positivity : 0 ≤ k + rw.1) ▸
      Real.sqrt_lt_sqrt (le_trans (sq_nonneg _) hrad_gt.le) hrad_lt
    obtain ⟨h1, h2⟩ := abs_lt.mp hl_gt
    refine ⟨(rw.1, l), ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith⟩, Prod.ext rfl ?_⟩
    dsimp only [bipolarToSpherical]; rw [hlsq]; field_simp [hk.ne', hr.ne']; ring

section TwoCenterBipolar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma bipolar_jacobian_eval {k : ℝ} (hkpos : 0 < k) {q : ℝ × ℝ}
    (hq : q ∈ twoCenterRegion k) :
    |(bipolarToSphericalFDeriv k q).det| * (bipolarToSpherical k q).1 ^ 2 = q.1 * q.2 / k ∧
      Real.sqrt (k ^ 2 + (bipolarToSpherical k q).1 ^ 2 -
        2 * k * (bipolarToSpherical k q).1 * (bipolarToSpherical k q).2) = q.2 := by
  obtain ⟨hp, hl, _⟩ := pos_of_mem_twoCenterRegion hq
  have hdet : |(bipolarToSphericalFDeriv k q).det| = q.2 / (k * q.1) := by
    rw [bipolarToSphericalFDeriv, det_prodCLM, zero_mul, sub_zero, one_mul,
      show -q.2 / (k * q.1) = -(q.2 / (k * q.1)) by ring, abs_neg, abs_of_pos (by positivity)]
  dsimp only [bipolarToSpherical]; refine ⟨by rw [hdet]; field_simp [hkpos.ne', hp.ne'], ?_⟩
  have hinside : k ^ 2 + q.1 ^ 2 -
      2 * k * q.1 * ((k ^ 2 + q.1 ^ 2 - q.2 ^ 2) / (2 * k * q.1)) = q.2 ^ 2 := by
    field_simp [hkpos.ne', hp.ne']; ring
  rw [hinside, Real.sqrt_sq hl.le]

/-- Integrability characterization of a two-center function in bipolar distance coordinates
`(p, l) = (‖pVec‖, ‖kVec - pVec‖)` on `twoCenterRegion ‖kVec‖`. -/
theorem integrable_twoCenter_bipolar_iff {kVec : E3} (hk : kVec ≠ 0) (F : ℝ × ℝ → E) :
    Integrable (fun p : E3 ↦ F (‖p‖, ‖kVec - p‖)) volume ↔
      IntegrableOn (fun q : ℝ × ℝ ↦ (q.1 * q.2) • F q) (twoCenterRegion ‖kVec‖) volume := by
  set k : ℝ := ‖kVec‖; have hkpos : 0 < k := norm_pos_iff.mpr hk
  have hbij := bipolarToSpherical_bijOn hkpos
  rw [integrable_twoCenter_spherical_iff hk F, ← hbij.image_eq,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (measurableSet_twoCenterRegion k)
      (fun q hq ↦ (hasFDerivAt_bipolarToSpherical hkpos
        (pos_of_mem_twoCenterRegion hq).1).hasFDerivWithinAt) hbij.injOn,
    integrableOn_congr_fun (g := fun q : ℝ × ℝ ↦ (1 / k) • ((q.1 * q.2) • F q)) (fun q hq ↦ by
      obtain ⟨hj, hr⟩ := bipolar_jacobian_eval hkpos hq
      change |(bipolarToSphericalFDeriv k q).det| • ((bipolarToSpherical k q).1 ^ 2) • _ =
        (1 / k) • ((q.1 * q.2) • F q)
      rw [hr, smul_smul, hj, smul_smul]; congr 1; ring) (measurableSet_twoCenterRegion k)]
  exact integrable_smul_iff (one_div_ne_zero hkpos.ne') _

/-- Integrability characterization of a two-center function on `twoCenterClosedRegion ‖kVec‖`. -/
theorem integrable_twoCenter_bipolar_closed_iff {kVec : E3} (hk : kVec ≠ 0) (F : ℝ × ℝ → E) :
    Integrable (fun p : E3 ↦ F (‖p‖, ‖kVec - p‖)) volume ↔
      IntegrableOn (fun q : ℝ × ℝ ↦ (q.1 * q.2) • F q) (twoCenterClosedRegion ‖kVec‖) volume :=
  (integrable_twoCenter_bipolar_iff hk F).trans
    (integrableOn_congr_set_ae (twoCenterRegion_ae_eq_twoCenterClosedRegion ‖kVec‖))

/-- Exact two-center bipolar Bochner integral formula over `twoCenterRegion ‖kVec‖`. -/
theorem integral_twoCenter_bipolar {kVec : E3} (hk : kVec ≠ 0) (F : ℝ × ℝ → E) :
    (∫ p : E3, F (‖p‖, ‖kVec - p‖)) =
      ∫ q in twoCenterRegion ‖kVec‖, (2 * π * q.1 * q.2 / ‖kVec‖) • F q := by
  set k : ℝ := ‖kVec‖; have hkpos : 0 < k := norm_pos_iff.mpr hk
  have hbij := bipolarToSpherical_bijOn hkpos
  rw [integral_twoCenter_spherical_prod hk F, ← hbij.image_eq,
    integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_twoCenterRegion k)
      (fun q hq ↦ (hasFDerivAt_bipolarToSpherical hkpos
        (pos_of_mem_twoCenterRegion hq).1).hasFDerivWithinAt) hbij.injOn]
  refine setIntegral_congr_fun (measurableSet_twoCenterRegion k) fun q hq ↦ ?_
  obtain ⟨hj, hr⟩ := bipolar_jacobian_eval hkpos hq
  rw [hr, smul_smul, show |(bipolarToSphericalFDeriv k q).det| *
      (2 * π * (bipolarToSpherical k q).1 ^ 2) =
    2 * π * (|(bipolarToSphericalFDeriv k q).det| * (bipolarToSpherical k q).1 ^ 2) by ring, hj]
  congr 1; ring

/-- Exact two-center bipolar Bochner integral formula over `twoCenterClosedRegion ‖kVec‖`. -/
theorem integral_twoCenter_bipolar_closed {kVec : E3} (hk : kVec ≠ 0) (F : ℝ × ℝ → E) :
    (∫ p : E3, F (‖p‖, ‖kVec - p‖)) =
      ∫ q in twoCenterClosedRegion ‖kVec‖, (2 * π * q.1 * q.2 / ‖kVec‖) • F q :=
  (integral_twoCenter_bipolar hk F).trans
    (setIntegral_congr_set (twoCenterRegion_ae_eq_twoCenterClosedRegion ‖kVec‖))

private lemma indicator_smul_cutoff (w : ℝ × ℝ → ℝ) (Λ : ℝ) (F : ℝ × ℝ → E) :
    (fun q : ℝ × ℝ ↦ w q • Set.indicator {q : ℝ × ℝ | q.1 + q.2 < Λ} F q) =
      Set.indicator {q : ℝ × ℝ | q.1 + q.2 < Λ} (fun q ↦ w q • F q) := by
  ext q; by_cases hq : q.1 + q.2 < Λ <;> simp [Set.indicator, hq]

/-- Integrability characterization of an ellipsoidal-cutoff two-center function in bipolar
distance coordinates. -/
theorem integrableOn_twoCenter_bipolar_cutoff_iff {kVec : E3} (hk : kVec ≠ 0) (Λ : ℝ)
    (F : ℝ × ℝ → E) :
    IntegrableOn (fun p : E3 ↦ F (‖p‖, ‖kVec - p‖)) {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ} volume ↔
      IntegrableOn (fun q : ℝ × ℝ ↦ (q.1 * q.2) • F q)
        {q ∈ twoCenterRegion ‖kVec‖ | q.1 + q.2 < Λ} volume := by
  have hmA : MeasurableSet {q : ℝ × ℝ | q.1 + q.2 < Λ} :=
    (isOpen_lt (continuous_fst.add continuous_snd) continuous_const).measurableSet
  rw [← integrable_indicator_iff (isOpen_twoCenterCutoffSet kVec Λ).measurableSet,
    indicator_twoCenterCutoff_eq, integrable_twoCenter_bipolar_iff hk]
  simp only [IntegrableOn, indicator_smul_cutoff (fun q ↦ q.1 * q.2),
    integrable_indicator_iff hmA, Measure.restrict_restrict hmA]
  rw [Set.inter_comm]; rfl

/-- Exact ellipsoidal-cutoff two-center bipolar Bochner integral formula. -/
theorem setIntegral_twoCenter_bipolar_cutoff {kVec : E3} (hk : kVec ≠ 0) (Λ : ℝ) (F : ℝ × ℝ → E) :
    (∫ p in {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ}, F (‖p‖, ‖kVec - p‖)) =
      ∫ q in {q ∈ twoCenterRegion ‖kVec‖ | q.1 + q.2 < Λ},
        (2 * π * q.1 * q.2 / ‖kVec‖) • F q := by
  have hmA : MeasurableSet {q : ℝ × ℝ | q.1 + q.2 < Λ} :=
    (isOpen_lt (continuous_fst.add continuous_snd) continuous_const).measurableSet
  rw [← integral_indicator (isOpen_twoCenterCutoffSet kVec Λ).measurableSet,
    indicator_twoCenterCutoff_eq, integral_twoCenter_bipolar hk,
    indicator_smul_cutoff (fun q ↦ 2 * π * q.1 * q.2 / ‖kVec‖), setIntegral_indicator hmA]; rfl
end TwoCenterBipolar

end MeasureTheory
