/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.TransportTrace
public import TauCeti.Analysis.BoundedVariation.HalfSpace
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Exterior Green-Flux Calibration and Smooth Brenier Approximation

This module establishes the bounded-domain Gauss–Green trace/outer-normal identity for globally
`C¹` vector fields, the smooth convex-mollified Brenier transport approximation, the smooth
exterior radial calibration field, and the exterior Green-flux volume bound on
`EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `setIntegral_trace_fderiv_eq_integral_inner_outerNormal_of_subset_ball` (in
  `PaperLib.Geometry.MeasureTheory`): Gauss–Green identity for globally `C¹` vector fields on
  bounded finite-perimeter sets.
* `PaperLib.Geometry.MeasureTheory.exists_contDiff_brenier_approx_of_isOpen`: smooth
  convex-mollified Brenier approximation on a bounded open set of unit-ball volume with `L¹`
  derivative and trace deficit bounds.
* `PaperLib.Geometry.MeasureTheory.volume_sdiff_ball_le_of_contDiff_map`: exterior Green-flux
  calibration bounding `volume.real (F \ Metric.closedBall x₀ 1)` via a smooth unit-ball-valued
  map `T_ε`.
-/

public section

noncomputable section

open Filter _root_.MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff Convolution Gradient RealInnerProductSpace

namespace PaperLib.Geometry.MeasureTheory

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma bump_normed_zero_of_notMem {n : ℕ} (ρ : ContDiffBump (0 : Euc n)) {y : Euc n}
    (hy : y ∉ Metric.closedBall (0 : Euc n) ρ.rOut) : ρ.normed volume y = 0 :=
  Function.notMem_support.1 (by
    rw [ρ.support_normed_eq (μ := volume)]; exact fun h ↦ hy (ball_subset_closedBall h))

/-- Shared local-integrability, finite-variation, total-mass, and support properties of the
variation measure `variationMeasure volume ⊤ (F.indicator 1)` when `F ⊆ ball x₀ R` has finite
perimeter. -/
private lemma variationMeasure_indicator_props {n : ℕ} {F : Set (Euc n)} {x₀ : Euc n} {R : ℝ}
    (hF_meas : NullMeasurableSet F volume) (hF_sub : F ⊆ Metric.ball x₀ R)
    (hperim : perimeter volume ⊤ F < ⊤) :
    LocallyIntegrableOn (F.indicator (1 : Euc n → ℝ)) (⊤ : Opens (Euc n)) volume ∧
      (∀ K, IsCompact K → K ⊆ (⊤ : Opens (Euc n)) →
        ∃ U : Opens (Euc n), K ⊆ (U : Set (Euc n)) ∧
          totalVariationOn volume U (F.indicator 1) ≠ ⊤) ∧
      variationMeasure volume ⊤ (F.indicator 1) univ = perimeter volume ⊤ F ∧
      ∀ᵐ y : (⊤ : Opens (Euc n)) ∂variationMeasure volume ⊤ (F.indicator 1),
        (y : Euc n) ∈ Metric.closedBall x₀ R := by
  have hu : LocallyIntegrableOn (F.indicator (1 : Euc n → ℝ)) (⊤ : Opens (Euc n)) volume := by
    refine ((locallyIntegrable_const (1 : ℝ)).indicator
      (measurableSet_toMeasurable volume F)).congr ?_ |>.locallyIntegrableOn _
    filter_upwards [hF_meas.toMeasurable_ae_eq] with x hx
    change (toMeasurable volume F).indicator (1 : Euc n → ℝ) x = F.indicator (1 : Euc n → ℝ) x
    have hx' : x ∈ toMeasurable volume F ↔ x ∈ F := hx
    by_cases hxF : x ∈ F <;> simp [hxF, hx'.2, mt hx'.1]
  have hfin : ∀ K, IsCompact K → K ⊆ (⊤ : Opens (Euc n)) →
      ∃ U : Opens (Euc n), K ⊆ (U : Set (Euc n)) ∧
        totalVariationOn volume U (F.indicator 1) ≠ ⊤ :=
    fun K _ _ ↦ ⟨⊤, subset_univ K, by rw [← perimeter_def]; exact hperim.ne⟩
  refine ⟨hu, hfin, by rw [perimeter_def]; exact variationMeasure_univ hu hfin, ?_⟩
  let Uext : Opens (Euc n) := ⟨(Metric.closedBall x₀ R)ᶜ, isClosed_closedBall.isOpen_compl⟩
  change variationMeasure volume ⊤ (F.indicator 1) (((↑) : (⊤ : Opens (Euc n)) → Euc n) ⁻¹' Uext) =
    0
  rw [variationMeasure_preimage_coe hu hfin (le_top : Uext ≤ ⊤)]
  have hcongr : totalVariationOn volume Uext (F.indicator 1) = totalVariationOn volume Uext 0 :=
    totalVariationOn_congr_ae ((ae_restrict_mem Uext.isOpen.measurableSet).mono fun z hz ↦ by
      simp [show z ∉ F from fun hmem ↦ hz (ball_subset_closedBall (hF_sub hmem))])
  rw [hcongr, totalVariationOn_zero]

/-- **Bounded-domain Gauss–Green identity.** For a bounded null-measurable set `F ⊆ ball x₀ R`
(`0 ≤ R`) of finite perimeter, the divergence integral against every globally `C¹` vector field `Φ`
equals the outer-normal boundary flux integral without compact-support assumptions, since the
perimeter measure of `F` vanishes outside `closedBall x₀ R`. -/
theorem setIntegral_trace_fderiv_eq_integral_inner_outerNormal_of_subset_ball {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 ≤ R)
    (hF_meas : NullMeasurableSet F volume) (hF_sub : F ⊆ Metric.ball x₀ R)
    (hperim : perimeter volume ⊤ F < ⊤)
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 1 Φ) :
    ∫ x in F, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      ∫ y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))),
        ⟪Φ y, outerNormal volume ⊤ F y⟫ ∂variationMeasure volume ⊤ (F.indicator 1) := by
  obtain ⟨hu, hfin, -, hlam_supp⟩ := variationMeasure_indicator_props hF_meas hF_sub hperim
  let b : ContDiffBump x₀ := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let φ : Euc n → Euc n := fun x ↦ b x • Φ x
  have hgg : ∫ x, LinearMap.trace ℝ (Euc n) (fderiv ℝ φ x : Euc n →ₗ[ℝ] Euc n) * F.indicator 1 x =
      ∫ y : (⊤ : Opens (Euc n)),
        ⟪φ y, outerNormal volume ⊤ F y⟫ ∂variationMeasure volume ⊤ (F.indicator 1) :=
    integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal hu hfin
      ((b.contDiff (n := 1)).smul hΦ) b.hasCompactSupport.smul_right (subset_univ _)
  have hφ_eq_ball : ∀ x ∈ Metric.ball x₀ (R + 1), φ =ᶠ[𝓝 x] Φ := fun x hx ↦
    Filter.Eventually.mono (isOpen_ball.mem_nhds hx) fun z hz ↦ by
      simp [φ, b.one_of_mem_closedBall (ball_subset_closedBall hz)]
  have hlhs : ∫ x, LinearMap.trace ℝ (Euc n) (fderiv ℝ φ x : Euc n →ₗ[ℝ] Euc n) * F.indicator 1 x =
      ∫ x in F, LinearMap.trace ℝ (Euc n) (fderiv ℝ Φ x : Euc n →ₗ[ℝ] Euc n) := by
    have h1 : (fun x ↦
        LinearMap.trace ℝ (Euc n) (fderiv ℝ φ x : Euc n →ₗ[ℝ] Euc n) * F.indicator 1 x) =
        F.indicator (fun x ↦ LinearMap.trace ℝ (Euc n) (fderiv ℝ φ x : Euc n →ₗ[ℝ] Euc n)) := by
      ext x; by_cases hx : x ∈ F <;> simp [hx]
    rw [h1, integral_indicator₀ hF_meas]
    exact setIntegral_congr_fun₀ hF_meas fun x hx ↦ by
      rw [(hφ_eq_ball x (ball_subset_ball (by linarith) (hF_sub hx))).fderiv_eq]
  have hrhs : ∫ y : (⊤ : Opens (Euc n)), ⟪φ y, outerNormal volume ⊤ F y⟫
        ∂variationMeasure volume ⊤ (F.indicator 1) =
      ∫ y : (⊤ : Opens (Euc n)), ⟪Φ y, outerNormal volume ⊤ F y⟫
        ∂variationMeasure volume ⊤ (F.indicator 1) :=
    integral_congr_ae (hlam_supp.mono fun y hy ↦ by
      simp [φ, b.one_of_mem_closedBall (closedBall_subset_closedBall (by linarith) hy)])
  rw [← hlhs, hgg, hrhs]

private lemma mollify_hessian_err_le {n : ℕ} {F K_ε : Set (Euc n)} (hF_meas : MeasurableSet F)
    (hK_sub : K_ε ⊆ F) (hK_meas : MeasurableSet K_ε) (ρ : ContDiffBump (0 : Euc n))
    (hK_ball : ∀ x ∈ K_ε, ∀ y ∈ Metric.closedBall 0 ρ.rOut, x - y ∈ F)
    {H : Euc n → Euc n →L[ℝ] Euc n} (hH_int : IntegrableOn H F volume)
    (hH_err_int : IntegrableOn (fun x ↦ ‖H x - ContinuousLinearMap.id ℝ (Euc n)‖) F volume)
    {R₀ : ℝ} (hF_sub : F ⊆ Metric.ball 0 R₀) :
    let B_ε := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (F.indicator H)
    ∫ x in K_ε, ‖B_ε x - ContinuousLinearMap.id ℝ (Euc n)‖ ≤
      ∫ z in F, ‖H z - ContinuousLinearMap.id ℝ (Euc n)‖ := by
  let φ : Euc n → ℝ := ρ.normed volume
  let H_trunc : Euc n → (Euc n →L[ℝ] Euc n) := F.indicator H
  let B_ε : Euc n → (Euc n →L[ℝ] Euc n) := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H_trunc
  have hH_trunc_int : Integrable H_trunc volume := hH_int.integrable_indicator hF_meas
  let g_err : Euc n → ℝ := F.indicator fun z ↦ ‖H z - ContinuousLinearMap.id ℝ (Euc n)‖
  have hg_err_int : Integrable g_err volume := hH_err_int.integrable_indicator hF_meas
  have hB_err_cont : Continuous (fun x ↦ ‖B_ε x - ContinuousLinearMap.id ℝ (Euc n)‖) :=
    ((ρ.hasCompactSupport_normed.contDiff_convolution_left _ (ρ.contDiff_normed (n := 0))
      hH_trunc_int.locallyIntegrable).continuous.sub continuous_const).norm
  let conv_g : Euc n → ℝ := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g_err
  have hconv_int : Integrable conv_g volume :=
    ρ.integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg_err_int
  have hpt : ∀ x ∈ K_ε, ‖B_ε x - ContinuousLinearMap.id ℝ (Euc n)‖ ≤ conv_g x := fun x hxK ↦ by
    have hexB := (ρ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ.continuous_normed (μ := volume))
      hH_trunc_int.locallyIntegrable x
    simp only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply] at hexB
    have hdiff_eq : B_ε x - ContinuousLinearMap.id ℝ (Euc n) =
        ∫ y, φ y • (H_trunc (x - y) - ContinuousLinearMap.id ℝ (Euc n)) := by
      conv_lhs => rw [show ContinuousLinearMap.id ℝ (Euc n) =
        ∫ y, φ y • ContinuousLinearMap.id ℝ (Euc n) by
        rw [integral_smul_const, ρ.integral_normed, one_smul]]
      change (∫ y, φ y • H_trunc (x - y)) - ∫ y, φ y • ContinuousLinearMap.id ℝ (Euc n) = _
      rw [← integral_sub hexB (ρ.integrable_normed.smul_const _)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only [φ]; rw [smul_sub])
    rw [hdiff_eq]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall
      fun y ↦ ?_))
    dsimp only [conv_g, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      H_trunc, g_err]
    by_cases hy : y ∈ Metric.closedBall (0 : Euc n) ρ.rOut
    · rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed y),
        indicator_of_mem (hK_ball x hxK y hy), indicator_of_mem (hK_ball x hxK y hy)]
    · simp only [φ, bump_normed_zero_of_notMem ρ hy, norm_smul, norm_zero, zero_mul]
  have hint_K : IntegrableOn (fun x ↦ ‖B_ε x - ContinuousLinearMap.id ℝ (Euc n)‖) K_ε volume :=
    ((hB_err_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₀)).mono_set
      (hF_sub.trans ball_subset_closedBall)).mono_set hK_sub
  calc ∫ x in K_ε, ‖B_ε x - ContinuousLinearMap.id ℝ (Euc n)‖
      ≤ ∫ x in K_ε, conv_g x := setIntegral_mono_on hint_K hconv_int.integrableOn hK_meas hpt
    _ ≤ ∫ x, conv_g x := setIntegral_le_integral hconv_int (Eventually.of_forall fun x ↦
        integral_nonneg fun y ↦ mul_nonneg (ρ.nonneg_normed y)
          (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _))
    _ = (∫ y, φ y) * (∫ z, g_err z) :=
        integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) ρ.integrable_normed hg_err_int
    _ = ∫ z in F, ‖H z - ContinuousLinearMap.id ℝ (Euc n)‖ := by
        rw [ρ.integral_normed, one_mul, integral_indicator hF_meas]

private lemma setIntegral_trace_fderiv_le_perimeter {n : ℕ} {F : Set (Euc n)} {x₀ : Euc n} {R : ℝ}
    (hR : 0 ≤ R) (hF_meas : NullMeasurableSet F volume) (hF_sub : F ⊆ Metric.ball x₀ R)
    (hperim : perimeter volume ⊤ F < ⊤) {Φ : Euc n → Euc n} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_norm : ∀ x, ‖Φ x‖ ≤ 1) :
    ∫ x in F, LinearMap.trace ℝ (Euc n) (fderiv ℝ Φ x : Euc n →ₗ[ℝ] Euc n) ≤
      (perimeter volume ⊤ F).toReal := by
  rw [setIntegral_trace_fderiv_eq_integral_inner_outerNormal_of_subset_ball hR hF_meas hF_sub
    hperim hΦ_cd]
  obtain ⟨-, -, hlam_univ, -⟩ := variationMeasure_indicator_props hF_meas hF_sub hperim
  set lam := variationMeasure volume ⊤ (F.indicator 1)
  have hlam_fin : IsFiniteMeasure lam := ⟨by rw [hlam_univ]; exact hperim⟩
  have hν_norm : ∀ᵐ y : (⊤ : Opens (Euc n)) ∂lam, ‖outerNormal volume ⊤ F y‖ = 1 :=
    ae_mem_reducedBoundary.mono fun _ hy ↦ norm_outerNormal hy
  have hν_int : Integrable (fun y : (⊤ : Opens (Euc n)) ↦ outerNormal volume ⊤ F y) lam :=
    integrableOn_univ.1 (integrableOn_outerNormal (measure_ne_top lam univ))
  have hint_inn :
      Integrable (fun y : (⊤ : Opens (Euc n)) ↦ ⟪Φ y, outerNormal volume ⊤ F y⟫) lam :=
    (integrable_const (1 : ℝ)).mono'
      ((hΦ_cd.continuous.comp continuous_subtype_val).aestronglyMeasurable.inner
        hν_int.aestronglyMeasurable)
      (hν_norm.mono fun y hy1 ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (by rw [hy1, mul_one]; exact hΦ_norm y))
  refine (integral_mono_ae hint_inn (integrable_const 1) (hν_norm.mono fun y hy1 ↦
    (real_inner_le_norm _ _).trans (by rw [hy1, mul_one]; exact hΦ_norm y))).trans_eq ?_
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def]; congr 1

/-- **Smooth convex-mollified Brenier approximation.** For a bounded open set `F` of unit-ball
volume and finite perimeter in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`), and any `η > 0`, there is
a smooth map `T_ε : E → E` taking values in `closedBall 0 1` whose derivative deviation, trace
deviation, and perimeter-trace deficit over `F` are controlled by the perimeter deficit
`D = (perimeter volume ⊤ F).toReal - n * ωₙ` up to `η`. -/
theorem exists_contDiff_brenier_approx_of_isOpen {n : ℕ} (hn : 1 ≤ n)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF_open : IsOpen F)
    (hF_bdd : Bornology.IsBounded F)
    (hF_vol : volume F = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hF_perim : perimeter volume ⊤ F < ⊤) {η : ℝ} (hη : 0 < η) :
    let ωₙ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    let D : ℝ := (perimeter volume ⊤ F).toReal - (n : ℝ) * ωₙ
    0 ≤ D ∧
      ∃ T_ε : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        ContDiff ℝ ∞ T_ε ∧ (∀ x, ‖T_ε x‖ ≤ 1) ∧
        ∫ x in F, ‖fderiv ℝ T_ε x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤
          Real.sqrt (D * (4 * (n : ℝ) * ωₙ + 2 * D)) + D + η ∧
        ∫ x in F, |LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (fderiv ℝ T_ε x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) -
              (n : ℝ)| ≤ D + η ∧
        (perimeter volume ⊤ F).toReal -
            ∫ x in F, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
              (fderiv ℝ T_ε x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≤
          D + η := by
  dsimp only
  set ωₙ : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  set D : ℝ := (perimeter volume ⊤ F).toReal - (n : ℝ) * ωₙ
  have hF_meas : MeasurableSet F := hF_open.measurableSet
  have hF_vol_lt : volume F < ⊤ := hF_vol ▸ measure_ball_lt_top
  have hF_real : volume.real F = ωₙ := by simp [measureReal_def, hF_vol, ωₙ]
  obtain ⟨R, hR⟩ := hF_bdd.subset_ball (0 : Euc n)
  set R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  have hF_sub : F ⊆ Metric.ball (0 : Euc n) R₀ := fun _ hx ↦
    ball_subset_ball (le_max_left R 0) (hR hx)
  obtain ⟨hD_nonneg, v_real, T, S₀, H, v, hv_cont, hv_lip, hv_conv, hT_meas, hT_norm, hT_grad_ae,
      hS₀_ae, hHm, hS_prop, hdet_vol, hH_int_F, hH_err_int, hH_err_bound⟩ :=
    exists_brenier_alexandrov_hessian_bound hn hF_open hF_bdd hF_vol hF_perim
  let b_vec := EuclideanSpace.basisFun (Fin n) ℝ
  have hFc_ne : Fᶜ.Nonempty := ⟨(R₀ + 1) • b_vec ⟨0, hn⟩, fun hmem ↦ by
    have hb := mem_ball_zero_iff.1 (hF_sub hmem)
    rw [norm_smul, Real.norm_of_nonneg (by linarith), b_vec.orthonormal.1 ⟨0, hn⟩, mul_one] at hb
    linarith⟩
  let K : ℕ → Set (Euc n) := fun k ↦ {x ∈ F | 1 / ((k : ℝ) + 1) < Metric.infDist x Fᶜ}
  have hK_open : ∀ k, IsOpen (K k) := fun k ↦
    hF_open.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt Fᶜ))
  have hdiff_anti : Antitone (fun k ↦ F \ K k) := fun i j hij x hx ↦
    ⟨hx.1, fun hxj ↦ hx.2 ⟨hxj.1, lt_of_le_of_lt (by gcongr) hxj.2⟩⟩
  have hdiff_inter : (⋂ k, F \ K k) = ∅ := by
    ext x; simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt
      ((hF_open.isClosed_compl.notMem_iff_infDist_pos hFc_ne).1 (not_not.2 (hx 0).1))
    exact (hx k).2 ⟨(hx 0).1, hk⟩
  have hdiff_tendsto : Tendsto (fun k ↦ volume.real (F \ K k)) atTop (𝓝 0) := by
    have hm : Tendsto (fun k ↦ volume (F \ K k)) atTop (𝓝 0) := by
      simpa [Function.comp_def, hdiff_inter] using tendsto_measure_iInter_atTop
        (fun k ↦ (hF_meas.diff (hK_open k).measurableSet).nullMeasurableSet)
        hdiff_anti ⟨0, (measure_mono sdiff_subset).trans_lt hF_vol_lt |>.ne⟩
    simpa [Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
  obtain ⟨k, hk⟩ := ((hdiff_tendsto.const_mul (2 * (n : ℝ) + 1)).eventually
    (gt_mem_nhds (by simpa only [mul_zero] using hη))).exists
  set ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε : 0 < ε := by positivity
  let K_ε : Set (Euc n) := K k
  have hK_ε_meas : MeasurableSet K_ε := (hK_open k).measurableSet
  have hK_ε_sub : K_ε ⊆ F := fun _ hx ↦ hx.1
  have hK_ε_ball : ∀ x ∈ K_ε, ∀ y ∈ Metric.closedBall (0 : Euc n) ε, x - y ∈ F :=
    fun x hx y hy ↦ by
      by_contra hnot
      have hle := Metric.infDist_le_dist_of_mem (x := x) (show x - y ∈ Fᶜ from hnot)
      rw [dist_eq_norm, sub_sub_cancel] at hle
      exact not_lt_of_ge (hle.trans (mem_closedBall_zero_iff.1 hy)) hx.2
  let ρ : ContDiffBump (0 : Euc n) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let φ : Euc n → ℝ := ρ.normed volume
  let H_trunc : Euc n → (Euc n →L[ℝ] Euc n) := F.indicator H
  have hH_trunc_int : Integrable H_trunc volume := hH_int_F.integrable_indicator hF_meas
  let T_ε : Euc n → Euc n := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] T
  obtain ⟨hT_ε_cd, hT_ε_norm, hT_ε_pos⟩ :=
    mollify_gradient_eq_and_pos hv_cont hv_lip hv_conv hT_meas hT_norm hT_grad_ae ρ
  let B_ε : Euc n → (Euc n →L[ℝ] Euc n) := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H_trunc
  have hH_symm : ∀ᵐ z ∂volume, ((H_trunc z : Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n).IsSymmetric :=
    hS₀_ae.mono fun z hz ↦ by
      by_cases hF : z ∈ F
      · simp [H_trunc, hF, (hS_prop z (by simpa using hz)).2.1.isSymmetric]
      · simp [H_trunc, hF]
  have hB_pos_sub : ∀ x ∈ K_ε,
      ((fderiv ℝ T_ε x - B_ε x : Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n).IsPositive :=
    fun x hxK ↦ by
      have h := mollify_fderiv_sub_conv_hessian_isPositive hT_meas hT_norm hS₀_ae hHm hS_prop
        hH_trunc_int ρ hT_ε_pos (fun y hy ↦ indicator_of_mem (hK_ε_ball x hxK y hy) _) hH_symm
      rwa [← ContinuousLinearMap.toLinearMap_sub] at h
  let trT : Euc n → ℝ := fun x ↦ LinearMap.trace ℝ (Euc n) (fderiv ℝ T_ε x : Euc n →ₗ[ℝ] Euc n)
  let trB : Euc n → ℝ := fun x ↦ LinearMap.trace ℝ (Euc n) (B_ε x : Euc n →ₗ[ℝ] Euc n)
  have hint_F : ∀ f : Euc n → ℝ, Continuous f → IntegrableOn f F volume := fun f hf ↦
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₀)).mono_set
      (hF_sub.trans ball_subset_closedBall)
  have htrT_cont : Continuous trT :=
    ((TauCeti.traceCLM ℝ (Euc n)).continuous.comp (hT_ε_cd.continuous_fderiv (by simp))).congr
      fun x ↦ by
        change TauCeti.traceCLM ℝ (Euc n) (fderiv ℝ T_ε x) = trT x; rw [TauCeti.traceCLM_apply]
  have htrT_int : IntegrableOn trT F volume := hint_F trT htrT_cont
  have hfd_err_int :
      IntegrableOn (fun x ↦ ‖fderiv ℝ T_ε x - ContinuousLinearMap.id ℝ (Euc n)‖) F volume :=
    hint_F _ ((hT_ε_cd.continuous_fderiv (by simp)).sub continuous_const).norm
  have htr_abs_int : IntegrableOn (fun x ↦ |trT x - (n : ℝ)|) F volume :=
    hint_F _ (htrT_cont.sub continuous_const).abs
  have hgg_le : ∫ x in F, trT x ≤ (perimeter volume ⊤ F).toReal :=
    setIntegral_trace_fderiv_le_perimeter hR₀ hF_meas.nullMeasurableSet hF_sub hF_perim
      (hT_ε_cd.of_le (by simp)) hT_ε_norm
  have htrT_nn : ∀ x, 0 ≤ trT x := fun x ↦
    (norm_nonneg _).trans (opNorm_le_trace_of_isPositive (hT_ε_pos x))
  have htrB_ge_n : ∀ x ∈ K_ε, (n : ℝ) ≤ trB x ∧ trB x ≤ trT x ∧
      ‖fderiv ℝ T_ε x - B_ε x‖ ≤ trT x - trB x := fun x hxK ↦ by
    have hnorm := opNorm_le_trace_of_isPositive (A := fderiv ℝ T_ε x - B_ε x) (hB_pos_sub x hxK)
    rw [ContinuousLinearMap.toLinearMap_sub, map_sub] at hnorm
    have hφ_c : Continuous φ := ρ.continuous_normed
    have hφ_supp : HasCompactSupport φ := ρ.hasCompactSupport_normed
    have hexB := hφ_supp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_c
      hH_trunc_int.locallyIntegrable x
    have htrB_eq : trB x = ∫ y, φ y * TauCeti.traceCLM ℝ (Euc n) (H_trunc (x - y)) := by
      have h1 := ((TauCeti.traceCLM ℝ (Euc n)).integral_comp_comm hexB).symm
      dsimp only [trB]; rw [← TauCeti.traceCLM_apply]
      refine h1.trans (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
      change TauCeti.traceCLM ℝ (Euc n) (φ y • H_trunc (x - y)) = _
      rw [map_smul, smul_eq_mul]
    have hge : ∀ᵐ y ∂volume,
        φ y * (n : ℝ) ≤ φ y * TauCeti.traceCLM ℝ (Euc n) (H_trunc (x - y)) := by
      filter_upwards
        [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hS₀_ae,
         (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hdet_vol]
        with y hyS hyd
      by_cases hy : y ∈ Metric.closedBall (0 : Euc n) ε
      · have hxF : x - y ∈ F := hK_ε_ball x hxK y hy
        obtain ⟨hsub, -, -⟩ := opNorm_sub_id_le_sqrt_of_isPositive_det_eq_one
          (hS_prop _ (by simpa using hyS)).2.1 (hyd hxF)
        simp only [H_trunc, indicator_of_mem hxF, TauCeti.traceCLM_apply]
        exact mul_le_mul_of_nonneg_left (by linarith) (ρ.nonneg_normed y)
      · simp only [φ, bump_normed_zero_of_notMem ρ hy, zero_mul, le_refl]
    have htrB_int :
        Integrable (fun y ↦ φ y * TauCeti.traceCLM ℝ (Euc n) (H_trunc (x - y))) volume :=
      ((TauCeti.traceCLM ℝ (Euc n)).integrable_comp hexB).congr (Eventually.of_forall fun y ↦ by
        simp only [ContinuousLinearMap.lsmul_apply, map_smul, smul_eq_mul])
    have htrB_ge : (n : ℝ) ≤ trB x := by
      rw [htrB_eq]
      refine le_trans ?_ (integral_mono_ae (ρ.integrable_normed.mul_const _) htrB_int hge)
      rw [integral_mul_const, ρ.integral_normed, one_mul]
    exact ⟨htrB_ge, sub_nonneg.1 ((norm_nonneg _).trans hnorm), hnorm⟩
  have hB_err_cont : Continuous (fun x ↦ ‖B_ε x - ContinuousLinearMap.id ℝ (Euc n)‖) :=
    ((ρ.hasCompactSupport_normed.contDiff_convolution_left _ (ρ.contDiff_normed (n := 0))
      hH_trunc_int.locallyIntegrable).continuous.sub continuous_const).norm
  have hB_err_le : ∫ x in K_ε, ‖B_ε x - ContinuousLinearMap.id ℝ (Euc n)‖ ≤
      Real.sqrt (D * (4 * (n : ℝ) * ωₙ + 2 * D)) :=
    (mollify_hessian_err_le hF_meas hK_ε_sub hK_ε_meas ρ hK_ε_ball hH_int_F hH_err_int
      hF_sub).trans hH_err_bound
  have hFK_union : K_ε ∪ (F \ K_ε) = F := union_sdiff_cancel hK_ε_sub
  have hFK_disj : Disjoint K_ε (F \ K_ε) := disjoint_sdiff_self_right
  have hvol_split : volume.real K_ε + volume.real (F \ K_ε) = ωₙ := by
    rw [← measureReal_union hFK_disj (hF_meas.diff hK_ε_meas)
      ((measure_mono hK_ε_sub).trans_lt hF_vol_lt).ne
      ((measure_mono sdiff_subset).trans_lt hF_vol_lt).ne, hFK_union, hF_real]
  set δ_vol : ℝ := volume.real (F \ K_ε)
  have hδ_vol_nn : 0 ≤ δ_vol := measureReal_nonneg
  have hK_int_const : IntegrableOn (fun _ : Euc n ↦ (n : ℝ)) K_ε volume :=
    integrableOn_const ((measure_mono hK_ε_sub).trans_lt hF_vol_lt).ne
  have hdiff_int_const : ∀ C : ℝ, IntegrableOn (fun _ : Euc n ↦ C) (F \ K_ε) volume := fun _ ↦
    integrableOn_const ((measure_mono sdiff_subset).trans_lt hF_vol_lt).ne
  have hK_eq : volume.real K_ε = ωₙ - δ_vol := by linarith
  have htr_split := setIntegral_union hFK_disj (hF_meas.diff hK_ε_meas)
    (htrT_int.mono_set hK_ε_sub) (htrT_int.mono_set sdiff_subset)
  rw [hFK_union] at htr_split
  have h1 : (perimeter volume ⊤ F).toReal - ∫ x in F, trT x ≤ D + η := by
    have hK_ge : (n : ℝ) * volume.real K_ε ≤ ∫ x in K_ε, trT x := by
      have h := setIntegral_mono_on hK_int_const (htrT_int.mono_set hK_ε_sub) hK_ε_meas
        fun x hx ↦ (htrB_ge_n x hx).1.trans (htrB_ge_n x hx).2.1
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
    have hKF := setIntegral_mono_set htrT_int (Eventually.of_forall htrT_nn)
      hK_ε_sub.eventuallySubset
    have hn_delta : (n : ℝ) * δ_vol ≤ η := by nlinarith
    dsimp [D]; rw [hK_eq] at hK_ge; linarith
  have h2 : ∫ x in F, |trT x - (n : ℝ)| ≤ D + η := by
    have hsplit := setIntegral_union hFK_disj (hF_meas.diff hK_ε_meas)
      (htr_abs_int.mono_set hK_ε_sub) (htr_abs_int.mono_set sdiff_subset)
    rw [hFK_union] at hsplit
    have hK_part : ∫ x in K_ε, |trT x - (n : ℝ)| =
        (∫ x in K_ε, trT x) - (n : ℝ) * volume.real K_ε := by
      rw [setIntegral_congr_fun hK_ε_meas fun x hx ↦ abs_of_nonneg
          (sub_nonneg.2 ((htrB_ge_n x hx).1.trans (htrB_ge_n x hx).2.1)),
        integral_sub (htrT_int.mono_set hK_ε_sub) hK_int_const, setIntegral_const, smul_eq_mul,
        mul_comm]
    have hdiff_part :
        ∫ x in F \ K_ε, |trT x - (n : ℝ)| ≤ (∫ x in F \ K_ε, trT x) + (n : ℝ) * δ_vol :=
      (setIntegral_mono_on (htr_abs_int.mono_set sdiff_subset)
        ((htrT_int.mono_set sdiff_subset).add (hdiff_int_const (n : ℝ)))
        (hF_meas.diff hK_ε_meas) fun x _ ↦ (abs_sub _ _).trans (by
          rw [abs_of_nonneg (htrT_nn x), abs_of_nonneg (Nat.cast_nonneg n)]; rfl)).trans_eq <| by
        change ∫ x in F \ K_ε, (trT x + (n : ℝ)) = _
        rw [integral_add (htrT_int.mono_set sdiff_subset) (hdiff_int_const (n : ℝ)),
          setIntegral_const, smul_eq_mul, mul_comm]
    have h2n : 2 * (n : ℝ) * δ_vol ≤ η := by nlinarith
    rw [hsplit, hK_part]; dsimp [D]; rw [hK_eq]; linarith
  have h3 : ∫ x in F, ‖fderiv ℝ T_ε x - ContinuousLinearMap.id ℝ (Euc n)‖ ≤
      Real.sqrt (D * (4 * (n : ℝ) * ωₙ + 2 * D)) + D + η := by
    have hsplit := setIntegral_union hFK_disj (hF_meas.diff hK_ε_meas)
      (hfd_err_int.mono_set hK_ε_sub) (hfd_err_int.mono_set sdiff_subset)
    rw [hFK_union] at hsplit
    have hK_part : ∫ x in K_ε, ‖fderiv ℝ T_ε x - ContinuousLinearMap.id ℝ (Euc n)‖ ≤
        (∫ x in K_ε, trT x) - (n : ℝ) * volume.real K_ε +
          ∫ x in K_ε, ‖B_ε x - ContinuousLinearMap.id ℝ (Euc n)‖ := by
      have hi1 : IntegrableOn (fun x ↦ trT x - (n : ℝ)) K_ε volume :=
        (htrT_int.mono_set hK_ε_sub).sub hK_int_const
      have hi2 := (hint_F _ hB_err_cont).mono_set hK_ε_sub
      refine (setIntegral_mono_on (hfd_err_int.mono_set hK_ε_sub) (hi1.add hi2) hK_ε_meas
        fun x hx ↦ by
          obtain ⟨hnB, -, hnorm⟩ := htrB_ge_n x hx
          dsimp only [Pi.add_apply]
          exact (norm_sub_le_norm_sub_add_norm_sub _ (B_ε x) _).trans (by linarith)).trans_eq <| by
        change ∫ x in K_ε, ((trT x - (n : ℝ)) + ‖B_ε x - ContinuousLinearMap.id ℝ (Euc n)‖) = _
        rw [integral_add hi1 hi2, integral_sub (htrT_int.mono_set hK_ε_sub) hK_int_const,
          setIntegral_const, smul_eq_mul, mul_comm]
    have hdiff_part : ∫ x in F \ K_ε, ‖fderiv ℝ T_ε x - ContinuousLinearMap.id ℝ (Euc n)‖ ≤
        (∫ x in F \ K_ε, trT x) + δ_vol :=
      (setIntegral_mono_on (hfd_err_int.mono_set sdiff_subset)
        ((htrT_int.mono_set sdiff_subset).add (hdiff_int_const 1)) (hF_meas.diff hK_ε_meas)
        fun x _ ↦ (norm_sub_le _ _).trans (add_le_add (opNorm_le_trace_of_isPositive
          (hT_ε_pos x)) ContinuousLinearMap.norm_id_le)).trans_eq <| by
        change ∫ x in F \ K_ε, (trT x + 1) = _
        rw [integral_add (htrT_int.mono_set sdiff_subset) (hdiff_int_const 1),
          setIntegral_const, smul_eq_mul, mul_one]
    have hn1 : ((n : ℝ) + 1) * δ_vol ≤ η := by nlinarith
    rw [hsplit]; dsimp [D] at hB_err_le ⊢; rw [hK_eq] at hK_part; linarith
  exact ⟨hD_nonneg, T_ε, hT_ε_cd, hT_ε_norm, h3, h2, h1⟩

/-! ### 3. Exterior Green-flux calibration -/

section ExteriorFlux

/-- Smooth exterior radial vector field `Φ_δ(y)` on `Euc n` (`1 ≤ n`, `0 < δ`):
vanishes on `closedBall 0 1`, is globally `n`-Lipschitz, and satisfies `0 ≤ div Φ_δ ≤ n` with
`div Φ_δ(y) = n` whenever `1 + δ ≤ ‖y‖`. -/
private lemma exists_smooth_exterior_radial_field {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : Euc n → Euc n, ContDiff ℝ ∞ Φ ∧ (∀ y ∈ Metric.closedBall (0 : Euc n) 1, Φ y = 0) ∧
      LipschitzWith (n : ℝ≥0) Φ ∧
      (∀ y, 0 ≤ LinearMap.trace ℝ (Euc n) (fderiv ℝ Φ y : Euc n →ₗ[ℝ] Euc n)) ∧
      (∀ y, 1 + δ ≤ ‖y‖ →
        LinearMap.trace ℝ (Euc n) (fderiv ℝ Φ y : Euc n →ₗ[ℝ] Euc n) = (n : ℝ)) := by
  have hn_fin : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let χ : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s - (1 + δ / 2)) / (δ / 2))
  have hχ_cd : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ_nonneg : ∀ s, 0 ≤ χ s := fun _ ↦ Real.smoothTransition.nonneg _
  have hχ_le_one : ∀ s, χ s ≤ 1 := fun _ ↦ Real.smoothTransition.le_one _
  have hχ_zero : ∀ s, s ≤ 1 + δ / 2 → χ s = 0 := fun s hs ↦
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hχ_one : ∀ s, 1 + δ ≤ s → χ s = 1 := fun s hs ↦
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).2 (by linarith))
  have hχ_mono : Monotone χ := fun a b hab ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
  let g : ℝ → ℝ := fun s ↦ (n : ℝ) * s ^ (n - 1) * χ s
  have hg_cd : ContDiff ℝ ∞ g := (contDiff_const.mul (contDiff_id.pow _)).mul hχ_cd
  have hg_c : Continuous g := hg_cd.continuous
  let G : ℝ → ℝ := fun r ↦ ∫ s in (1 : ℝ)..r, g s
  have hG_deriv : ∀ r, HasDerivAt G (g r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hg_c.intervalIntegrable _ _)
      (hg_c.stronglyMeasurableAtFilter _ _) hg_c.continuousAt
  have hG_cd : ContDiff ℝ ∞ G := contDiff_infty_iff_deriv.2
    ⟨fun r ↦ (hG_deriv r).differentiableAt, (funext fun r ↦ (hG_deriv r).deriv) ▸ hg_cd⟩
  have hG_zero : ∀ r, r ≤ 1 + δ / 2 → G r = 0 := fun r hr ↦
    (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
      have hs_le : s ≤ 1 + δ / 2 := by
        rcases le_total 1 r with h1r | hr1
        · rw [uIcc_of_le h1r] at hs; exact hs.2.trans hr
        · rw [uIcc_of_ge hr1] at hs; linarith [hs.2]
      simp [g, hχ_zero s hs_le]).trans intervalIntegral.integral_zero
  have hG_bounds : ∀ r, 1 ≤ r → 0 ≤ G r ∧ G r ≤ χ r * r ^ n := fun r h1r ↦ by
    have h0 : 0 ≤ G r := intervalIntegral.integral_nonneg h1r fun s hs ↦
      mul_nonneg (mul_nonneg hn_pos.le (pow_nonneg (by linarith [hs.1]) _)) (hχ_nonneg s)
    have hpow_int : ∫ s in (1 : ℝ)..r, (n : ℝ) * s ^ (n - 1) = r ^ n - 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_pow n s)
        ((continuous_const.mul (continuous_pow _)).intervalIntegrable _ _), one_pow]
    have hle : G r ≤ ∫ s in (1 : ℝ)..r, χ r * ((n : ℝ) * s ^ (n - 1)) :=
      intervalIntegral.integral_mono_on h1r (hg_c.intervalIntegrable _ _)
        ((continuous_const.mul (continuous_const.mul (continuous_pow _))).intervalIntegrable _ _)
        fun s hs ↦ by
          dsimp [g]; rw [mul_comm _ (χ s)]
          exact mul_le_mul_of_nonneg_right (hχ_mono hs.2)
            (mul_nonneg hn_pos.le (pow_nonneg (by linarith [hs.1]) _))
    rw [intervalIntegral.integral_const_mul, hpow_int] at hle
    exact ⟨h0, hle.trans (by nlinarith [hχ_nonneg r])⟩
  let Φ : Euc n → Euc n := fun y ↦ if y = 0 then 0 else (G ‖y‖ / ‖y‖ ^ n) • y
  have hΦ_zero_ball : ∀ y : Euc n, ‖y‖ < 1 + δ / 2 → Φ y = 0 := fun y hy ↦ by
    by_cases hy0 : y = 0 <;> simp [Φ, hy0, hG_zero ‖y‖ hy.le]
  have hΦ_cd : ContDiff ℝ ∞ Φ := contDiff_iff_contDiffAt.2 fun y ↦ by
    by_cases hy1 : ‖y‖ < 1 + δ / 2
    · exact (contDiffAt_const (c := (0 : Euc n))).congr_of_eventuallyEq
        (Filter.Eventually.mono ((isOpen_lt continuous_norm continuous_const).mem_nhds hy1)
          fun z hz ↦ hΦ_zero_ball z hz)
    · have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hy1; linarith
      have hnorm_cd : ContDiffAt ℝ ∞ (fun z : Euc n ↦ ‖z‖) y := contDiffAt_norm ℝ hy0
      exact (((hG_cd.contDiffAt.comp y hnorm_cd).div (hnorm_cd.pow n)
        (pow_ne_zero n (norm_ne_zero_iff.2 hy0))).smul contDiffAt_id).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_ne.mem_nhds hy0) fun z hz ↦ by simp [Φ, hz])
  have hΦ_fderiv_gt : ∀ y : Euc n, 1 < ‖y‖ →
      LinearMap.trace ℝ (Euc n) (fderiv ℝ Φ y : Euc n →ₗ[ℝ] Euc n) = (n : ℝ) * χ ‖y‖ ∧
      ‖fderiv ℝ Φ y‖ ≤ (n : ℝ) := fun y hy1 ↦ by
    set r := ‖y‖; have hr0 : 0 < r := zero_lt_one.trans hy1
    have hy0 : y ≠ 0 := norm_ne_zero_iff.1 hr0.ne'
    let ψ : ℝ → ℝ := fun t ↦ G t / t ^ n
    have hψ_deriv : HasDerivAt ψ ((n : ℝ) * (χ r - ψ r) / r) r := by
      refine ((hG_deriv r).div (hasDerivAt_pow n r) (pow_ne_zero n hr0.ne')).congr_deriv ?_
      have hpow1 : r ^ n = r ^ (n - 1) * r := by
        cases n with | zero => omega | succ m => simp [pow_succ]
      dsimp only [g, ψ]; have hrn : r ^ n ≠ 0 := pow_ne_zero n hr0.ne'
      field_simp [hr0.ne', hrn]; rw [hpow1]; ring
    have hnorm_fd : HasFDerivAt (fun z : Euc n ↦ ‖z‖) (r⁻¹ • innerSL ℝ y) y := by
      refine (hasFDerivAt_norm_rpow_of_ne 1 hy0).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp) |>.congr_fderiv ?_
      rw [one_mul, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    have hcomp : HasFDerivAt (fun z : Euc n ↦ ψ ‖z‖)
        (((n : ℝ) * (χ r - ψ r) / r ^ 2) • innerSL ℝ y) y := by
      refine (hψ_deriv.comp_hasFDerivAt y hnorm_fd).congr_fderiv ?_
      ext v; simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
      change (n : ℝ) * (χ r - ψ r) / r * (r⁻¹ * ⟪y, v⟫) = (n : ℝ) * (χ r - ψ r) / r ^ 2 * ⟪y, v⟫
      field_simp [hr0.ne']
    have hΦ_fd : HasFDerivAt Φ ((((n : ℝ) * (χ r - ψ r) / r ^ 2) • innerSL ℝ y).smulRight y +
        ψ r • ContinuousLinearMap.id ℝ (Euc n)) y := by
      refine ((hcomp.smul (hasFDerivAt_id y)).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_ne.mem_nhds hy0) fun z hz ↦ by
          simp [Φ, ψ, hz])).congr_fderiv ?_
      ext v; simp only [add_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.id_apply, id_eq]
      exact add_comm _ _
    rw [hΦ_fd.fderiv]
    have htr : LinearMap.trace ℝ (Euc n)
        (((((n : ℝ) * (χ r - ψ r) / r ^ 2) • innerSL ℝ y).smulRight y +
          ψ r • ContinuousLinearMap.id ℝ (Euc n) : Euc n →L[ℝ] Euc n) :
          Euc n →ₗ[ℝ] Euc n) = (n : ℝ) * χ r := by
      rw [ContinuousLinearMap.toLinearMap_add, map_add,
        show ((((n : ℝ) * (χ r - ψ r) / r ^ 2) • innerSL ℝ y).smulRight y :
            Euc n →L[ℝ] Euc n).toLinearMap =
          ((((n : ℝ) * (χ r - ψ r) / r ^ 2) • innerSL ℝ y :
            Euc n →L[ℝ] ℝ) : Euc n →ₗ[ℝ] ℝ).smulRight y from rfl,
        LinearMap.trace_smulRight,
        show LinearMap.trace ℝ (Euc n) ((ψ r • ContinuousLinearMap.id ℝ (Euc n) :
            Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n) = (n : ℝ) * ψ r by
          rw [ContinuousLinearMap.toLinearMap_smul, map_smul, ContinuousLinearMap.coe_id,
            LinearMap.trace_id, hn_fin, smul_eq_mul, mul_comm]]
      simp only [ContinuousLinearMap.coe_coe, FunLike.coe_smul, Pi.smul_apply,
        innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0.ne'
      change (n : ℝ) * (χ r - ψ r) / r ^ 2 * r ^ 2 + (n : ℝ) * ψ r = (n : ℝ) * χ r
      field_simp [hr2]; ring
    obtain ⟨hG0, hG_ub⟩ := hG_bounds r hy1.le
    have hψ0 : 0 ≤ ψ r := div_nonneg hG0 (pow_nonneg hr0.le n)
    have hψ_le_χ : ψ r ≤ χ r := (div_le_iff₀ (pow_pos hr0 n)).2 hG_ub
    set a := ψ r; set b := a + (n : ℝ) * (χ r - a)
    have ha_bounds : 0 ≤ a ∧ a ≤ (n : ℝ) :=
      ⟨hψ0, (hψ_le_χ.trans (hχ_le_one r)).trans (by exact_mod_cast hn)⟩
    have hb_bounds : 0 ≤ b ∧ b ≤ (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      refine ⟨by dsimp [b]; nlinarith [hψ_le_χ, hψ0], ?_⟩
      rw [show b = (n : ℝ) * χ r - ((n : ℝ) - 1) * a by dsimp [b]; ring]
      nlinarith [hχ_le_one r, hψ0]
    refine ⟨htr, ContinuousLinearMap.opNorm_le_bound _ hn_pos.le fun v ↦ ?_⟩
    set c := ⟪y, v⟫ / r ^ 2; set v_par := c • y; set v_perp := v - v_par
    have horth : ⟪v_par, v_perp⟫ = 0 := by
      rw [inner_sub_right, show ⟪v_par, v⟫ = c * ⟪y, v⟫ from real_inner_smul_left y v c,
        show ⟪v_par, v_par⟫ = c * (c * r ^ 2) by
          dsimp [v_par, r]; rw [real_inner_smul_left, real_inner_smul_right,
            real_inner_self_eq_norm_sq]]
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0.ne'
      dsimp [c]; field_simp [hr2]; ring
    have hv_norm_sq : ‖v‖ ^ 2 = ‖v_par‖ ^ 2 + ‖v_perp‖ ^ 2 := by
      rw [show v = v_par + v_perp from (add_sub_cancel _ _).symm, norm_add_sq_real, horth]; ring
    set w := (((((n : ℝ) * (χ r - ψ r) / r ^ 2) • innerSL ℝ y).smulRight y +
      ψ r • ContinuousLinearMap.id ℝ (Euc n)) v)
    have hAv_eq : w = b • v_par + a • v_perp := by
      simp only [w, add_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
        innerSL_apply_apply, ContinuousLinearMap.id_apply, smul_eq_mul, b, a, v_par, v_perp,
        smul_sub, smul_smul]
      rw [show (n : ℝ) * (χ r - ψ r) / r ^ 2 * ⟪y, v⟫ = (n : ℝ) * (χ r - ψ r) * c by
        dsimp [c]; ring]; module
    have hAv_sq : ‖w‖ ^ 2 ≤ (n : ℝ) ^ 2 * ‖v‖ ^ 2 := by
      rw [hAv_eq, norm_add_sq_real, show ⟪b • v_par, a • v_perp⟫ = 0 by
          simp [real_inner_smul_left, real_inner_smul_right, horth],
        mul_zero, add_zero, norm_smul b v_par, norm_smul a v_perp,
        Real.norm_of_nonneg hb_bounds.1, Real.norm_of_nonneg ha_bounds.1, mul_pow, mul_pow,
        hv_norm_sq, mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb_bounds.1 hb_bounds.2 2) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha_bounds.1 ha_bounds.2 2) (sq_nonneg _))
    nlinarith [norm_nonneg w, norm_nonneg v, sq_nonneg ((n : ℝ) * ‖v‖ - ‖w‖),
      mul_nonneg hn_pos.le (norm_nonneg v)]
  have hΦ_zero_on : ∀ y : Euc n, ‖y‖ ≤ 1 + δ / 4 → fderiv ℝ Φ y = 0 := fun y hy ↦ by
    have h0 : Φ =ᶠ[𝓝 y] fun _ ↦ (0 : Euc n) :=
      Filter.Eventually.mono ((isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖y‖ < 1 + δ / 2 by linarith)) fun z hz ↦ hΦ_zero_ball z hz
    rw [h0.fderiv_eq, fderiv_const_apply]
  refine ⟨Φ, hΦ_cd, fun y hy ↦ hΦ_zero_ball y (by rw [mem_closedBall_zero_iff] at hy; linarith),
    lipschitzWith_of_nnNorm_fderiv_le (hΦ_cd.differentiable (by simp)) fun y ↦ by
      change ‖fderiv ℝ Φ y‖ ≤ (n : ℝ)
      rcases le_or_gt ‖y‖ 1 with hy1 | hy1
      · rw [hΦ_zero_on y (by linarith), norm_zero]; exact hn_pos.le
      · exact (hΦ_fderiv_gt y hy1).2,
    fun y ↦ by rcases le_or_gt ‖y‖ 1 with hy1 | hy1
               · rw [hΦ_zero_on y (by linarith)]; simp
               · rw [(hΦ_fderiv_gt y hy1).1]; exact mul_nonneg hn_pos.le (hχ_nonneg _),
    fun y hy ↦ by rw [(hΦ_fderiv_gt y (by linarith)).1, hχ_one ‖y‖ hy, mul_one]⟩

/-- **Exterior Green-flux calibration.** Let `F ⊆ ball x₀ R` (`0 ≤ R`, `1 ≤ n`) be null-measurable
with finite perimeter, and let `T_ε : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` be
smooth with `∀ x, ‖T_ε x‖ ≤ 1`. Then `volume.real (F \ closedBall x₀ 1)` is bounded by the bulk
displacement, derivative-deviation, trace-deviation, and perimeter-trace deficit integrals of `T_ε`
over `F`. -/
theorem volume_sdiff_ball_le_of_contDiff_map {n : ℕ} (hn : 1 ≤ n)
    {F : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 ≤ R)
    (hF_meas : NullMeasurableSet F volume) (hF_sub : F ⊆ Metric.ball x₀ R)
    (hperim : perimeter volume ⊤ F < ⊤)
    {T_ε : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hT_smooth : ContDiff ℝ ∞ T_ε) (hT_norm : ∀ x, ‖T_ε x‖ ≤ 1) :
    volume.real (F \ Metric.closedBall x₀ 1) ≤
      ((n : ℝ) * ∫ x in F, ‖x - x₀ - T_ε x‖) +
        (∫ x in F, ‖fderiv ℝ T_ε x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖) +
        (R + 1) * (∫ x in F,
          |LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (fderiv ℝ T_ε x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) -
              (n : ℝ)|) +
        (R + 1) * ((perimeter volume ⊤ F).toReal -
          ∫ x in F, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (fderiv ℝ T_ε x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hF_vol : volume F < ⊤ := (measure_mono hF_sub).trans_lt measure_ball_lt_top
  set lam := variationMeasure volume ⊤ (F.indicator 1)
  obtain ⟨-, -, hlam_univ, hlam_ball⟩ := variationMeasure_indicator_props hF_meas hF_sub hperim
  have hlam_fin : IsFiniteMeasure lam := ⟨by rw [hlam_univ]; exact hperim⟩
  have hν_norm : ∀ᵐ y : (⊤ : Opens (Euc n)) ∂lam, ‖outerNormal volume ⊤ F y‖ = 1 :=
    ae_mem_reducedBoundary.mono fun y hy ↦ norm_outerNormal hy
  have hint_F : ∀ f : Euc n → ℝ, Continuous f → IntegrableOn f F volume := fun f hf ↦
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
      (hF_sub.trans ball_subset_closedBall)
  have hν_int : Integrable (fun y : (⊤ : Opens (Euc n)) ↦ outerNormal volume ⊤ F y) lam :=
    integrableOn_univ.1 (integrableOn_outerNormal (measure_ne_top lam univ))
  have hint_lam_inner : ∀ Φ : Euc n → Euc n, Continuous Φ →
      Integrable (fun y : (⊤ : Opens (Euc n)) ↦ ⟪Φ y, outerNormal volume ⊤ F y⟫) lam :=
    fun Φ hΦ ↦ by
      obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hΦ.continuousOn
      refine Integrable.mono' (integrable_const (max C 0))
        ((hΦ.comp continuous_subtype_val).aestronglyMeasurable.inner hν_int.aestronglyMeasurable) ?_
      filter_upwards [hlam_ball, hν_norm] with y hy hy1
      exact (norm_inner_le_norm _ _).trans
        (by rw [hy1, mul_one]; exact (hC y hy).trans (le_max_left _ _))
  set RHS : ℝ :=
    ((n : ℝ) * ∫ x in F, ‖x - x₀ - T_ε x‖) +
      (∫ x in F, ‖fderiv ℝ T_ε x - ContinuousLinearMap.id ℝ (Euc n)‖) +
      (R + 1) *
        (∫ x in F, |LinearMap.trace ℝ (Euc n) (fderiv ℝ T_ε x : Euc n →ₗ[ℝ] Euc n) - (n : ℝ)|) +
      (R + 1) * ((perimeter volume ⊤ F).toReal -
        ∫ x in F, LinearMap.trace ℝ (Euc n) (fderiv ℝ T_ε x : Euc n →ₗ[ℝ] Euc n))
  have hw_cont : Continuous (fun y : (⊤ : Opens (Euc n)) ↦ ‖(y : Euc n) - x₀ - T_ε y‖) :=
    ((continuous_subtype_val.sub continuous_const).sub
      (hT_smooth.continuous.comp continuous_subtype_val)).norm
  have hw_int_lam : Integrable (fun y : (⊤ : Opens (Euc n)) ↦ ‖(y : Euc n) - x₀ - T_ε y‖) lam :=
    Integrable.mono' (integrable_const (R + 1)) hw_cont.aestronglyMeasurable
      (hlam_ball.mono fun y hy ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add (mem_closedBall_iff_norm.1 hy) (hT_norm y)))
  have hbdry_le : ∫ y : (⊤ : Opens (Euc n)), ‖(y : Euc n) - x₀ - T_ε y‖ ∂lam ≤ RHS := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set τ : ℝ := η / (lam.real univ + 1); have hτ : 0 < τ := div_pos hη (by positivity)
    let w : Euc n → Euc n := fun x ↦ x - x₀ - T_ε x
    have hw_cd : ContDiff ℝ ∞ w := (contDiff_id.sub contDiff_const).sub hT_smooth
    let s : Euc n → ℝ := fun x ↦ Real.sqrt (‖w x‖ ^ 2 + τ ^ 2)
    let g : Euc n → ℝ := fun x ↦ s x - τ
    have hs_pos : ∀ x, 0 < s x := fun x ↦ Real.sqrt_pos.2 (by positivity)
    have hg_cd : ContDiff ℝ ∞ g := ContDiff.sub (contDiff_iff_contDiffAt.2 fun x ↦
      (Real.contDiffAt_sqrt (by positivity)).comp x
        (((contDiff_norm_sq ℝ).comp hw_cd |>.add contDiff_const).contDiffAt)) contDiff_const
    have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ by
      dsimp [g, s]; have : τ = Real.sqrt (τ ^ 2) := (Real.sqrt_sq hτ.le).symm
      linarith [Real.sqrt_le_sqrt (show τ ^ 2 ≤ ‖w x‖ ^ 2 + τ ^ 2 by linarith [sq_nonneg ‖w x‖])]
    have hg_le_w : ∀ x, g x ≤ ‖w x‖ := fun x ↦ by
      dsimp [g, s]
      have h1 := Real.sqrt_le_sqrt (show ‖w x‖ ^ 2 + τ ^ 2 ≤ (‖w x‖ + τ) ^ 2 by
        nlinarith [norm_nonneg (w x)])
      rw [Real.sqrt_sq (by positivity)] at h1; linarith
    have hw_le_g_add : ∀ x, ‖w x‖ ≤ g x + τ := fun x ↦ by
      dsimp [g, s]; rw [sub_add_cancel]
      exact (Real.sqrt_sq (norm_nonneg (w x))).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [sq_nonneg τ]))
    have hg_fderiv_norm :
        ∀ x, ‖fderiv ℝ g x‖ ≤ ‖fderiv ℝ T_ε x - ContinuousLinearMap.id ℝ (Euc n)‖ := fun x ↦ by
      have hw_fd : HasFDerivAt w (ContinuousLinearMap.id ℝ (Euc n) - fderiv ℝ T_ε x) x :=
        ((hasFDerivAt_id x).sub_const x₀).sub (hT_smooth.differentiable (by simp) x).hasFDerivAt
      have hsq_fd : HasFDerivAt (fun z ↦ ‖w z‖ ^ 2 + τ ^ 2) ((2 : ℝ) • ((innerSL ℝ (w x)).comp
          (ContinuousLinearMap.id ℝ (Euc n) - fderiv ℝ T_ε x))) x := by
        refine (((hasStrictFDerivAt_norm_sq (w x)).hasFDerivAt.comp x hw_fd).add_const
          (τ ^ 2)).congr_fderiv ?_
        ext v; simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          sub_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, nsmul_eq_mul,
          smul_eq_mul, inner_sub_right]; ring
      have hg_fd : HasFDerivAt g ((s x)⁻¹ • ((innerSL ℝ (w x)).comp
          (ContinuousLinearMap.id ℝ (Euc n) - fderiv ℝ T_ε x))) x := by
        refine (((Real.hasDerivAt_sqrt (by positivity : ‖w x‖ ^ 2 + τ ^ 2 ≠ 0)).comp_hasFDerivAt
          x hsq_fd).sub_const τ).congr_fderiv ?_
        ext v; simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, smul_eq_mul, s]; field_simp [(hs_pos x).ne']
      rw [hg_fd.fderiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hs_pos x).le)]
      calc (s x)⁻¹ * ‖(innerSL ℝ (w x)).comp (ContinuousLinearMap.id ℝ (Euc n) - fderiv ℝ T_ε x)‖
          ≤ (s x)⁻¹ * (‖innerSL ℝ (w x)‖ * ‖ContinuousLinearMap.id ℝ (Euc n) - fderiv ℝ T_ε x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
              (inv_nonneg.2 (hs_pos x).le)
        _ ≤ (s x)⁻¹ * (s x * ‖fderiv ℝ T_ε x - ContinuousLinearMap.id ℝ (Euc n)‖) := by
            gcongr
            · rw [innerSL_apply_norm]; simpa [g] using hw_le_g_add x
            · rw [norm_sub_rev]
        _ = ‖fderiv ℝ T_ε x - ContinuousLinearMap.id ℝ (Euc n)‖ :=
            inv_mul_cancel_left₀ (hs_pos x).ne' _
    have hgg_T := setIntegral_trace_fderiv_eq_integral_inner_outerNormal_of_subset_ball hR
      hF_meas hF_sub hperim (hT_smooth.of_le (by simp))
    have hgg_gT := setIntegral_trace_fderiv_eq_integral_inner_outerNormal_of_subset_ball hR
      hF_meas hF_sub hperim (Φ := fun z ↦ g z • T_ε z) ((hg_cd.smul hT_smooth).of_le (by simp))
    have h_one_sub_int : Integrable (fun y : (⊤ : Opens (Euc n)) ↦
        1 - ⟪T_ε y, outerNormal volume ⊤ F y⟫) lam :=
      (integrable_const 1).sub (hint_lam_inner T_ε hT_smooth.continuous)
    have h_one_sub_eq : ∫ y : (⊤ : Opens (Euc n)), (1 - ⟪T_ε y, outerNormal volume ⊤ F y⟫) ∂lam =
        (perimeter volume ⊤ F).toReal -
          ∫ x in F, LinearMap.trace ℝ (Euc n) (fderiv ℝ T_ε x : Euc n →ₗ[ℝ] Euc n) := by
      rw [integral_sub (integrable_const 1) (hint_lam_inner T_ε hT_smooth.continuous),
        integral_const, smul_eq_mul, mul_one, measureReal_def, hlam_univ, hgg_T]
    have hg_int_lam : Integrable (fun y : (⊤ : Opens (Euc n)) ↦ g y) lam :=
      Integrable.mono' hw_int_lam
        (hg_cd.continuous.comp continuous_subtype_val).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hg_nonneg y)]; exact hg_le_w y)
    have hg_bdry : ∫ y : (⊤ : Opens (Euc n)), g y ∂lam ≤
        (∫ x in F, LinearMap.trace ℝ (Euc n)
          (fderiv ℝ (fun z ↦ g z • T_ε z) x : Euc n →ₗ[ℝ] Euc n)) +
        (R + 1) * ((perimeter volume ⊤ F).toReal -
          ∫ x in F, LinearMap.trace ℝ (Euc n) (fderiv ℝ T_ε x : Euc n →ₗ[ℝ] Euc n)) := by
      have hgT_int := hint_lam_inner (fun z ↦ g z • T_ε z)
        (hg_cd.continuous.smul hT_smooth.continuous)
      rw [hgg_gT, ← h_one_sub_eq, ← integral_const_mul]
      change ∫ y : (⊤ : Opens (Euc n)), g y ∂lam ≤
        (∫ y : (⊤ : Opens (Euc n)), ⟪g y • T_ε y, outerNormal volume ⊤ F y⟫ ∂lam) +
          ∫ y : (⊤ : Opens (Euc n)), (R + 1) * (1 - ⟪T_ε y, outerNormal volume ⊤ F y⟫) ∂lam
      rw [← integral_add hgT_int (h_one_sub_int.const_mul (R + 1))]
      refine integral_mono_ae hg_int_lam (hgT_int.add (h_one_sub_int.const_mul (R + 1))) ?_
      filter_upwards [hlam_ball, hν_norm] with y hy hy1
      have h1_nonneg : 0 ≤ 1 - ⟪T_ε y, outerNormal volume ⊤ F y⟫ := by
        have := real_inner_le_norm (T_ε y) (outerNormal volume ⊤ F y)
        rw [hy1, mul_one] at this; linarith [hT_norm y]
      have hg_R1 : g y ≤ R + 1 := (hg_le_w y).trans <|
        (norm_sub_le ((y : Euc n) - x₀) (T_ε y)).trans
          (add_le_add (mem_closedBall_iff_norm.1 hy) (hT_norm y))
      simp only [real_inner_smul_left]; nlinarith [hg_nonneg y]
    have hcont_tr : ∀ Φ : Euc n → Euc n, ContDiff ℝ 1 Φ →
        Continuous (fun x ↦ LinearMap.trace ℝ (Euc n) (fderiv ℝ Φ x : Euc n →ₗ[ℝ] Euc n)) :=
      fun Φ hΦ ↦ ((TauCeti.traceCLM ℝ (Euc n)).continuous.comp
        (hΦ.continuous_fderiv one_ne_zero)).congr fun x ↦ by simp [TauCeti.traceCLM_apply]
    have hbulk : ∫ x in F, LinearMap.trace ℝ (Euc n)
          (fderiv ℝ (fun z ↦ g z • T_ε z) x : Euc n →ₗ[ℝ] Euc n) ≤
        ((n : ℝ) * ∫ x in F, ‖x - x₀ - T_ε x‖) +
          (∫ x in F, ‖fderiv ℝ T_ε x - ContinuousLinearMap.id ℝ (Euc n)‖) +
          (R + 1) * (∫ x in F,
            |LinearMap.trace ℝ (Euc n) (fderiv ℝ T_ε x : Euc n →ₗ[ℝ] Euc n) - (n : ℝ)|) := by
      have hi1 := (hint_F _ hw_cd.continuous.norm).const_mul (n : ℝ)
      have hi2 := hint_F (fun x ↦ ‖fderiv ℝ T_ε x - ContinuousLinearMap.id ℝ (Euc n)‖)
        (((hT_smooth.continuous_fderiv (by simp)).sub continuous_const).norm)
      have hi3 := (hint_F
        (fun x ↦ |LinearMap.trace ℝ (Euc n) (fderiv ℝ T_ε x : Euc n →ₗ[ℝ] Euc n) - (n : ℝ)|)
        (((hcont_tr T_ε (hT_smooth.of_le (by simp))).sub continuous_const).abs)).const_mul (R + 1)
      have hi_lhs := hint_F _ (hcont_tr _ ((hg_cd.smul hT_smooth).of_le (by simp)))
      refine (setIntegral_mono_on₀ hi_lhs ((hi1.add hi2).add hi3) hF_meas fun x hx ↦ ?_).trans_eq
        (by have hadd1 := integral_add (μ := volume.restrict F) (hi1.add hi2) hi3
            have hadd2 := integral_add (μ := volume.restrict F) hi1 hi2
            dsimp only [Pi.add_apply] at hadd1 hadd2 ⊢
            rw [hadd1, hadd2, integral_const_mul, integral_const_mul])
      dsimp only [Pi.add_apply]
      rw [show fderiv ℝ (g • T_ε) x = fderiv ℝ (fun z ↦ g z • T_ε z) x from rfl,
        trace_fderiv_smul (hg_cd.differentiable (by simp) x)
          (hT_smooth.differentiable (by simp) x)]
      have hgrad_term :
          fderiv ℝ g x (T_ε x) ≤ ‖fderiv ℝ T_ε x - ContinuousLinearMap.id ℝ (Euc n)‖ :=
        (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.trans_le <|
          ((fderiv ℝ g x).le_opNorm _).trans <|
            (mul_le_mul (hg_fderiv_norm x) (hT_norm x) (norm_nonneg _) (norm_nonneg _)).trans_eq
              (mul_one _)
      have hg_R1 : g x ≤ R + 1 := (hg_le_w x).trans <| (norm_sub_le (x - x₀) (T_ε x)).trans
        (add_le_add (mem_closedBall_iff_norm.1 (ball_subset_closedBall (hF_sub hx))) (hT_norm x))
      set trT := LinearMap.trace ℝ (Euc n) (fderiv ℝ T_ε x : Euc n →ₗ[ℝ] Euc n)
      have htr_term : g x * (trT - (n : ℝ)) ≤ (R + 1) * |trT - (n : ℝ)| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (hg_nonneg x)).trans
          (mul_le_mul_of_nonneg_right hg_R1 (abs_nonneg _))
      linarith [show g x * trT = (n : ℝ) * g x + g x * (trT - (n : ℝ)) by ring,
        mul_le_mul_of_nonneg_left (hg_le_w x) hn_pos.le]
    have hstep1 : ∫ y : (⊤ : Opens (Euc n)), ‖(y : Euc n) - x₀ - T_ε y‖ ∂lam ≤
        (∫ y : (⊤ : Opens (Euc n)), g y ∂lam) + τ * lam.real univ := by
      refine (integral_mono hw_int_lam (hg_int_lam.add (integrable_const τ)) fun y ↦
        hw_le_g_add y).trans_eq ?_
      have h := integral_add hg_int_lam (integrable_const τ)
      dsimp only [Pi.add_apply]; rw [h, integral_const, smul_eq_mul, mul_comm]
    have hτ_le : τ * lam.real univ ≤ η := by
      dsimp [τ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [hη.le, measureReal_nonneg (μ := lam) (s := univ)]
    exact hstep1.trans <| (add_le_add hg_bdry hτ_le).trans <| by dsimp only [RHS]; linarith [hbulk]
  have hshell_le : ∀ δ > 0, volume.real (F \ Metric.ball x₀ (1 + δ)) ≤
      ∫ y : (⊤ : Opens (Euc n)), ‖(y : Euc n) - x₀ - T_ε y‖ ∂lam := fun δ hδ ↦ by
    obtain ⟨Φ, hΦ_cd, hΦ_zero, hΦ_lip, hΦ_div0, hΦ_div_eq⟩ :=
      exists_smooth_exterior_radial_field (n := n) hn hδ
    let Ψ : Euc n → Euc n := fun x ↦ Φ (x - x₀)
    have hΨ_cd : ContDiff ℝ ∞ Ψ := hΦ_cd.comp (contDiff_id.sub contDiff_const)
    have hΨ_fderiv : ∀ x, fderiv ℝ Ψ x = fderiv ℝ Φ (x - x₀) := fun _ ↦ fderiv_comp_sub x₀
    have hgg_Ψ := setIntegral_trace_fderiv_eq_integral_inner_outerNormal_of_subset_ball hR
      hF_meas hF_sub hperim (hΨ_cd.of_le (by simp))
    have hΨ_norm_le : ∀ y : Euc n, ‖Ψ y‖ ≤ (n : ℝ) * ‖y - x₀ - T_ε y‖ := fun y ↦ by
      have hT0 : Φ (T_ε y) = 0 := hΦ_zero (T_ε y) (mem_closedBall_zero_iff.2 (hT_norm y))
      simpa [Ψ, hT0, dist_eq_norm] using hΦ_lip.dist_le_mul (y - x₀) (T_ε y)
    have hrhs_le : ∫ y : (⊤ : Opens (Euc n)), ⟪Ψ y, outerNormal volume ⊤ F y⟫ ∂lam ≤
        (n : ℝ) * ∫ y : (⊤ : Opens (Euc n)), ‖(y : Euc n) - x₀ - T_ε y‖ ∂lam := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hint_lam_inner Ψ hΨ_cd.continuous) (hw_int_lam.const_mul _) ?_
      filter_upwards [hν_norm] with y hy1
      exact (real_inner_le_norm _ _).trans (by rw [hy1, mul_one]; exact hΨ_norm_le y)
    have hlhs_ge : (n : ℝ) * volume.real (F \ Metric.ball x₀ (1 + δ)) ≤
        ∫ x in F, LinearMap.trace ℝ (Euc n) (fderiv ℝ Ψ x : Euc n →ₗ[ℝ] Euc n) := by
      have hint_Ψ : IntegrableOn
          (fun x ↦ LinearMap.trace ℝ (Euc n) (fderiv ℝ Ψ x : Euc n →ₗ[ℝ] Euc n)) F volume :=
        hint_F _ (((TauCeti.traceCLM ℝ (Euc n)).continuous.comp
          (hΨ_cd.continuous_fderiv (by simp))).congr fun x ↦ by simp [TauCeti.traceCLM_apply])
      calc (n : ℝ) * volume.real (F \ Metric.ball x₀ (1 + δ))
          = ∫ _ in F \ Metric.ball x₀ (1 + δ), (n : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ = ∫ x in F \ Metric.ball x₀ (1 + δ),
              LinearMap.trace ℝ (Euc n) (fderiv ℝ Ψ x : Euc n →ₗ[ℝ] Euc n) :=
            setIntegral_congr_fun₀ (hF_meas.diff isOpen_ball.measurableSet.nullMeasurableSet)
              fun x hx ↦ by
                rw [hΨ_fderiv, hΦ_div_eq (x - x₀) (by simpa [mem_ball, dist_eq_norm] using hx.2)]
        _ ≤ ∫ x in F, LinearMap.trace ℝ (Euc n) (fderiv ℝ Ψ x : Euc n →ₗ[ℝ] Euc n) :=
            setIntegral_mono_set hint_Ψ (Eventually.of_forall fun x ↦ by
              change 0 ≤ LinearMap.trace ℝ (Euc n) (fderiv ℝ Ψ x : Euc n →ₗ[ℝ] Euc n)
              rw [hΨ_fderiv]; exact hΦ_div0 (x - x₀)) sdiff_subset.eventuallySubset
    exact le_of_mul_le_mul_left (hlhs_ge.trans (hgg_Ψ ▸ hrhs_le)) hn_pos
  let S : ℕ → Set (Euc n) := fun k ↦ F \ Metric.ball x₀ (1 + 1 / ((k : ℝ) + 1))
  have hS_union : (⋃ k, S k) = F \ Metric.closedBall x₀ 1 := by
    ext x; simp only [mem_iUnion, S, Set.mem_sdiff, mem_ball, mem_closedBall, not_lt, not_le]
    refine ⟨fun ⟨k, hxF, hxk⟩ ↦
        ⟨hxF, by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]⟩,
      fun ⟨hxF, hx1⟩ ↦ ⟨⌊(dist x x₀ - 1)⁻¹⌋₊, hxF, ?_⟩⟩
    have := inv_lt_of_inv_lt₀ (sub_pos.2 hx1) (Nat.lt_floor_add_one (dist x x₀ - 1)⁻¹)
    rw [← one_div] at this; linarith
  have hlim_real : Tendsto (fun k ↦ volume.real (S k)) atTop
      (𝓝 (volume.real (F \ Metric.closedBall x₀ 1))) :=
    (ENNReal.tendsto_toReal ((measure_mono sdiff_subset).trans_lt hF_vol).ne).comp
      (hS_union ▸ tendsto_measure_iUnion_atTop fun i j hij x hx ↦
        ⟨hx.1, fun hjb ↦ hx.2 (ball_subset_ball (by gcongr) hjb)⟩)
  exact (le_of_tendsto hlim_real <| Eventually.of_forall fun k ↦
    hshell_le (1 / ((k : ℝ) + 1)) (by positivity)).trans hbdry_le

end ExteriorFlux

end PaperLib.Geometry.MeasureTheory
