/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Ray Differentiability, Lipschitz Ray FTC, and Perturbed Ball Sampling

Analytical infrastructure for directional ray sampling along randomized unit directions on
finite-dimensional real inner product spaces:

1. **Ray sampling and Lipschitz gradient bounds**: `raySample z dir δ t = z - (t * δ) • dir`
   parametrizes `[z, z - δ • dir]`; gradients of locally `M`-Lipschitz maps have norm `≤ M`.
2. **Lipschitz ray FTC**: if `h : E → ℝ` is `M`-Lipschitz on `closedBall z δ` (`δ > 0`) and `Gh`
   agrees a.e. along `raySample z v δ` (`‖v‖ ≤ 1`) with a Fréchet gradient of `h`, then
   `t ↦ ⟪Gh (raySample z v δ t), v⟫` integrates to `(h z - h (z - δ • v)) / δ` on
   `uniformMeasure 0 1`.
3. **Perturbed ball direction AC and null avoidance**: pushing `uniformBallMeasure ζ r` forward by
   `TauCeti.sphereDirection e` is absolutely continuous w.r.t. `volume.toSphere` (and
   `uniformSphereMeasure E`), so perturbed rays avoid any volume-null set almost surely.
4. **Randomized search ray descent inequality**: for `y ∈ closedBall ζ r` with
   `r < ‖ζ‖ * √(1 - (1 - ‖ζ‖ ^ 2 / (128 * M ^ 2)) ^ 2)`, `‖y‖⁻¹ • y` deviates from `‖ζ‖⁻¹ • ζ`
   by `< ‖ζ‖ / (8 * M)`, giving integrability and the integral bound `≤ (1 / 2) * ‖ζ‖ ^ 2`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace NonsmoothOptimization

/-! ### 1. Ray Sampling and Geometric Inclusion -/

section RaySample

variable {E : Type*}

/-- Point at step `t` along the ray from `z` in direction `-dir` with scale `δ`. -/
def raySample [Sub E] [SMul ℝ E] (z dir : E) (δ t : ℝ) : E :=
  z - (t * δ) • dir

/-- Definitional unfolding of `raySample`. -/
theorem raySample_def [Sub E] [SMul ℝ E] :
    (raySample : E → E → ℝ → ℝ → E) = fun z dir δ t ↦ z - (t * δ) • dir := by
  funext z dir δ t; rw [raySample]

/-- Pointwise evaluation formula for `raySample`. -/
@[simp, grind =]
theorem raySample_apply [Sub E] [SMul ℝ E] (z dir : E) (δ t : ℝ) :
    raySample z dir δ t = z - (t * δ) • dir := by
  rw [raySample]

/-- Continuity of `t ↦ raySample z dir δ t`. -/
@[continuity, fun_prop]
theorem continuous_raySample [NormedAddCommGroup E] [NormedSpace ℝ E] (z dir : E) (δ : ℝ) :
    Continuous (raySample z dir δ) := by
  rw [raySample_def]
  exact continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const)

/-- For `t ∈ [0, 1]`, `δ ≥ 0`, and `‖dir‖ ≤ 1`, `raySample z dir δ t ∈ closedBall z δ`. -/
theorem raySample_mem_closedBall [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {z dir : E} {δ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hδ : 0 ≤ δ) (hdir : ‖dir‖ ≤ 1) :
    raySample z dir δ t ∈ closedBall z δ := by
  rw [raySample_apply, mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg (mul_nonneg ht0 hδ)]
  nlinarith [mul_nonneg ht0 hδ]

/-- For `t ∈ [0, 1)`, `δ > 0`, and `‖dir‖ ≤ 1`, `raySample z dir δ t ∈ ball z δ`. -/
theorem raySample_mem_ball [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {z dir : E} {δ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hδ : 0 < δ) (hdir : ‖dir‖ ≤ 1) :
    raySample z dir δ t ∈ ball z δ := by
  rw [raySample_apply, mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg (mul_nonneg ht0 hδ.le)]
  exact (mul_le_mul_of_nonneg_left hdir (mul_nonneg ht0 hδ.le)).trans_lt
    (by rw [mul_one]; exact (mul_lt_mul_of_pos_right ht1 hδ).trans_eq (one_mul δ))

end RaySample

/-! ### 2. Lipschitz Gradient Bound and Ray Fundamental Theorem of Calculus -/

section RayFTC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A Fréchet gradient of an `M`-Lipschitz map on a neighborhood `s` of `w` has norm `≤ M`. -/
theorem norm_gradient_le_of_lipschitzOnWith {h : E → ℝ} {M : ℝ} (hM : 0 ≤ M) {s : Set E}
    {w v : E} (hs : s ∈ 𝓝 w) (hlip : LipschitzOnWith ⟨M, hM⟩ h s) (hv : HasGradientAt h v w) :
    ‖v‖ ≤ M := by
  have hf := norm_fderiv_le_of_lipschitzOn ℝ hs hlip
  rwa [hv.hasFDerivAt.fderiv, LinearIsometryEquiv.norm_map] at hf

omit [CompleteSpace E] in
private lemma lipschitzOnWith_comp_raySample {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) {h : E → ℝ}
    {z v : E} (hlip : LipschitzOnWith ⟨M, hM⟩ h (closedBall z δ)) (hv : ‖v‖ ≤ 1) :
    LipschitzOnWith (⟨M, hM⟩ * ⟨δ, hδ⟩) (fun t ↦ h (raySample z v δ t)) (uIcc 0 1) := by
  have hmap : MapsTo (raySample z v δ) (uIcc 0 1) (closedBall z δ) := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one, mem_Icc] at ht
    exact raySample_mem_closedBall ht.1 ht.2 hδ hv
  refine hlip.comp (LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_).lipschitzOnWith hmap
  rw [dist_eq_norm, raySample_apply, raySample_apply,
    show (z - (t₁ * δ) • v) - (z - (t₂ * δ) • v) = ((t₂ - t₁) * δ) • v by
      rw [sub_sub_sub_cancel_left, ← sub_smul, sub_mul],
    norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hδ, ← Real.norm_eq_abs, ← dist_eq_norm,
    dist_comm]
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by rw [mul_one, mul_comm]; rfl)

private lemma ae_deriv_raySample_eq {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) {h : E → ℝ}
    {z v : E} (hlip : LipschitzOnWith ⟨M, hM⟩ h (closedBall z δ)) (hv : ‖v‖ ≤ 1) {Gh : E → E}
    (hGrad : ∀ᵐ t ∂uniformMeasure 0 1,
      HasGradientAt h (Gh (raySample z v δ t)) (raySample z v δ t)) :
    AbsolutelyContinuousOnInterval (fun t ↦ h (raySample z v δ t)) 0 1 ∧
      (fun t ↦ (-δ)⁻¹ * deriv (fun s ↦ h (raySample z v δ s)) t)
        =ᵐ[uniformMeasure 0 1] fun t ↦ ⟪Gh (raySample z v δ t), v⟫ := by
  refine ⟨(lipschitzOnWith_comp_raySample hδ.le hM hlip hv).absolutelyContinuousOnInterval, ?_⟩
  filter_upwards [hGrad] with t ht
  have hray_d : HasDerivAt (raySample z v δ) (-(δ • v)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s * δ) • v) (δ • v) t := by
      simpa [one_mul] using ((hasDerivAt_id t).mul_const δ).smul_const v
    rw [raySample_def]; exact h1.const_sub z
  have hd : HasDerivAt (fun s ↦ h (raySample z v δ s)) (-δ * ⟪Gh (raySample z v δ t), v⟫) t := by
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply, inner_neg_right,
      real_inner_smul_right, mul_comm] using ht.hasFDerivAt.comp_hasDerivAt t hray_d
  rw [hd.deriv, ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.2 hδ.ne'), one_mul]

/-- Integrability of `t ↦ ⟪Gh (raySample z v δ t), v⟫` under `uniformMeasure 0 1` when `h` is
`M`-Lipschitz on `closedBall z δ` and `Gh` agrees a.e. along the ray with a gradient of `h`. -/
theorem integrable_ray_inner_gradient {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) {h : E → ℝ}
    {z v : E} (hlip : LipschitzOnWith ⟨M, hM⟩ h (closedBall z δ)) (hv : ‖v‖ ≤ 1) {Gh : E → E}
    (hGrad : ∀ᵐ t ∂uniformMeasure 0 1,
      HasGradientAt h (Gh (raySample z v δ t)) (raySample z v δ t)) :
    Integrable (fun t ↦ ⟪Gh (raySample z v δ t), v⟫) (uniformMeasure 0 1) := by
  obtain ⟨hac, hae⟩ := ae_deriv_raySample_eq hδ hM hlip hv hGrad
  exact ((integrable_uniformMeasure ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    zero_le_one).1 hac.intervalIntegrable_deriv)).const_mul (-δ)⁻¹).congr hae

/-- **Lipschitz ray fundamental theorem of calculus**: under the hypotheses of
`integrable_ray_inner_gradient`, the expected directional derivative along `raySample z v δ` on
`uniformMeasure 0 1` equals `(h z - h (z - δ • v)) / δ`. -/
theorem ray_integral_inner_gradient_eq_sub {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) {h : E → ℝ}
    {z v : E} (hlip : LipschitzOnWith ⟨M, hM⟩ h (closedBall z δ)) (hv : ‖v‖ ≤ 1) {Gh : E → E}
    (hGrad : ∀ᵐ t ∂uniformMeasure 0 1,
      HasGradientAt h (Gh (raySample z v δ t)) (raySample z v δ t)) :
    ∫ t, ⟪Gh (raySample z v δ t), v⟫ ∂uniformMeasure 0 1 = (h z - h (z - δ • v)) / δ := by
  obtain ⟨hac, hae⟩ := ae_deriv_raySample_eq hδ hM hlip hv hGrad
  rw [integral_congr_ae hae.symm, integral_const_mul,
    TauCeti.Probability.integral_uniformMeasure zero_le_one, hac.integral_deriv_eq_sub]
  simp only [sub_zero, inv_one, one_smul, raySample_apply, one_mul, zero_mul, zero_smul]
  field_simp [hδ.ne']; ring

end RayFTC

/-! ### 3. Absolute Continuity of Ball Directions and Null-Set Avoidance -/

section PerturbedRay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pushing forward `uniformBallMeasure ζ r` (`r > 0`) by `TauCeti.sphereDirection e` yields a
measure absolutely continuous with respect to `(volume : Measure E).toSphere`. -/
theorem map_sphereDirection_uniformBallMeasure_absolutelyContinuous [Nontrivial E]
    {r : ℝ} (hr : 0 < r) (ζ : E) (e : sphere (0 : E) 1) :
    (uniformBallMeasure ζ r).map (TauCeti.sphereDirection e) ≪ (volume : Measure E).toSphere := by
  intro S hS
  obtain ⟨T, hST, hT_meas, hT_null⟩ := exists_measurable_superset_of_null hS
  refine measure_mono_null hST ?_
  rw [Measure.map_apply (TauCeti.measurable_sphereDirection e) hT_meas]
  refine uniformBallMeasure_absolutelyContinuous hr.ne' ?_
  have hdir (y : E) (hy0 : y ≠ 0) :
      TauCeti.sphereDirection e y = (homeomorphUnitSphereProd E ⟨y, hy0⟩).1 := by
    have hpol : ((homeomorphUnitSphereProd E ⟨y, hy0⟩).2 : ℝ) •
        ((homeomorphUnitSphereProd E ⟨y, hy0⟩).1 : E) = y :=
      TauCeti.homeomorphUnitSphereProd_snd_smul_fst ⟨y, hy0⟩
    conv_lhs => rw [← hpol]
    exact TauCeti.sphereDirection_smul_of_pos e (homeomorphUnitSphereProd E ⟨y, hy0⟩).2.2 _
  have hsub : ((TauCeti.sphereDirection e ⁻¹' T) \ {0} : Set E) =
      ((↑) : ({0}ᶜ : Set E) → E) ''
        ((homeomorphUnitSphereProd E) ⁻¹' (T ×ˢ (univ : Set (Ioi (0 : ℝ))))) := by
    ext x
    simp only [Set.mem_sdiff, mem_preimage, mem_singleton_iff, mem_image, mem_prod, mem_univ,
      and_true, Subtype.exists, mem_compl_iff]
    exact ⟨fun ⟨hxT, hx0⟩ ↦ ⟨x, hx0, by rwa [← hdir x hx0], rfl⟩,
      fun ⟨y, hy0, hyT, hxy⟩ ↦ ⟨by rw [← hxy, hdir y hy0]; exact hyT, hxy ▸ hy0⟩⟩
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl
  have hdiff : volume (((TauCeti.sphereDirection e ⁻¹' T) \ {0}) : Set E) = 0 := by
    rw [hsub, ← hemb.comap_apply,
      ((volume : Measure E).measurePreserving_homeomorphUnitSphereProd).measure_preimage
        (hT_meas.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, hT_null, zero_mul]
  rwa [measure_sdiff_null (measure_singleton (0 : E))] at hdiff

/-- Pushing forward `uniformBallMeasure ζ r` (`r > 0`) by `TauCeti.sphereDirection e` is
absolutely continuous with respect to `uniformSphereMeasure E`. -/
theorem map_sphereDirection_uniformBallMeasure_absolutelyContinuous_uniformSphereMeasure
    [Nontrivial E] {r : ℝ} (hr : 0 < r) (ζ : E) (e : sphere (0 : E) 1) :
    (uniformBallMeasure ζ r).map (TauCeti.sphereDirection e) ≪ uniformSphereMeasure E := by
  refine (map_sphereDirection_uniformBallMeasure_absolutelyContinuous hr ζ e).trans ?_
  rw [uniformSphereMeasure_def]
  exact Measure.absolutelyContinuous_smul
    (ENNReal.inv_ne_zero.2 (measure_ne_top (volume : Measure E).toSphere univ))

private lemma quasiMeasurePreserving_ray_sphereDirection [Nontrivial E] {r : ℝ} (hr : 0 < r)
    (ζ : E) (e : sphere (0 : E) 1) :
    QuasiMeasurePreserving (fun u : E ↦ TauCeti.sphereDirection e (ζ + r • u))
      (uniformBallMeasure (0 : E) 1) (volume : Measure E).toSphere := by
  have hmeas : Measurable (fun u : E ↦ ζ + r • u) :=
    (continuous_const.add (continuous_const.smul continuous_id)).measurable
  refine ⟨((TauCeti.measurable_sphereDirection e).comp hmeas).aemeasurable, ?_⟩
  change ((uniformBallMeasure (0 : E) 1).map
    ((TauCeti.sphereDirection e) ∘ (fun u : E ↦ ζ + r • u))) ≪ (volume : Measure E).toSphere
  rw [← Measure.map_map (TauCeti.measurable_sphereDirection e) hmeas,
    ← uniformBallMeasure_eq_map_unitBall ζ hr.le]
  exact map_sphereDirection_uniformBallMeasure_absolutelyContinuous hr ζ e

private lemma quasiMeasurePreserving_mul_uniformMeasure {δ : ℝ} (hδ : 0 < δ) :
    QuasiMeasurePreserving (fun t : ℝ ↦ t * δ) (uniformMeasure 0 1) volume := by
  have hqmp : QuasiMeasurePreserving (fun t : ℝ ↦ t * δ) volume volume := by
    simpa [smul_eq_mul, mul_comm] using
      Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hδ.ne'
  have hle : uniformMeasure 0 1 ≤ volume := by
    rw [uniformMeasure_eq_smul]
    simpa using (Measure.restrict_le_self : volume.restrict (Set.Ioc (0 : ℝ) 1) ≤ volume)
  exact QuasiMeasurePreserving.mono_left hqmp (Measure.absolutelyContinuous_of_le hle)

/-- For any `volume`-null set `B : Set E` and `r, δ > 0`, almost every `(u, t)` under
`uniformBallMeasure 0 1` and `uniformMeasure 0 1` satisfies
`raySample z (TauCeti.sphereDirection e (ζ + r • u) : E) δ t ∉ B`. -/
theorem ae_raySample_not_mem_of_volume_null [Nontrivial E] {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (ζ z : E) (e : sphere (0 : E) 1) {B : Set E} (hB : volume B = 0) :
    ∀ᵐ u ∂uniformBallMeasure (0 : E) 1, ∀ᵐ t ∂uniformMeasure 0 1,
      raySample z (TauCeti.sphereDirection e (ζ + r • u) : E) δ t ∉ B := by
  have hvol : ∀ᵐ w : E ∂volume, z - w ∉ B :=
    (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 hB)
  have hθ : ∀ᵐ θ : sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
      ∀ᵐ t ∂uniformMeasure 0 1, raySample z (θ : E) δ t ∉ B := by
    filter_upwards [(volume : Measure E).ae_toSphere_ae_Ioi_of_ae hvol] with θ hθ
    filter_upwards [(quasiMeasurePreserving_mul_uniformMeasure hδ).ae hθ,
      ae_mem_Ioc_uniformMeasure] with t ht ht_ioc
    simpa [raySample_apply] using ht (mul_pos ht_ioc.1 hδ)
  exact (quasiMeasurePreserving_ray_sphereDirection hr ζ e).ae hθ

private lemma ae_prod_of_ae_iterated {μ : Measure E} {ν : Measure ℝ} [SFinite ν]
    {f : E × ℝ → E} (hf : Measurable f) {B : Set E} (hB : volume B = 0)
    (h_iter : ∀ B' : Set E, volume B' = 0 → ∀ᵐ u ∂μ, ∀ᵐ t ∂ν, f (u, t) ∉ B') :
    ∀ᵐ p ∂(μ.prod ν), f p ∉ B := by
  obtain ⟨B', hBB', hB'_meas, hB'_null⟩ := exists_measurable_superset_of_null hB
  exact ((Measure.ae_prod_iff_ae_ae (hf hB'_meas).compl).2
    (h_iter B' hB'_null)).mono fun _ hp hmem ↦ hp (hBB' hmem)

/-- Product-measure version of `ae_raySample_not_mem_of_volume_null`. -/
theorem ae_raySample_prod_not_mem_of_volume_null [Nontrivial E] {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (ζ z : E) (e : sphere (0 : E) 1) {B : Set E} (hB : volume B = 0) :
    ∀ᵐ p ∂((uniformBallMeasure (0 : E) 1).prod (uniformMeasure 0 1)),
      raySample z (TauCeti.sphereDirection e (ζ + r • p.1) : E) δ p.2 ∉ B := by
  have hmeas : Measurable (fun p : E × ℝ ↦
      raySample z (TauCeti.sphereDirection e (ζ + r • p.1) : E) δ p.2) := by
    simp_rw [raySample_apply]
    exact measurable_const.sub ((measurable_snd.mul continuous_const.measurable).smul
      (continuous_subtype_val.measurable.comp ((TauCeti.measurable_sphereDirection e).comp
        (continuous_const.add (continuous_const.smul continuous_fst)).measurable)))
  exact ae_prod_of_ae_iterated hmeas hB fun _ hB' ↦
    ae_raySample_not_mem_of_volume_null hr hδ ζ z e hB'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma sphereDirection_add_smul_eq_normalize {r : ℝ} (hr : 0 < r) {ζ u : E}
    (hrζ : r < ‖ζ‖) (hu : u ∈ closedBall (0 : E) 1) (e : sphere (0 : E) 1) :
    (TauCeti.sphereDirection e (ζ + r • u) : E) = NormedSpace.normalize (ζ + r • u) := by
  have hu_norm : ‖u‖ ≤ 1 := by simpa using hu
  have hne : ζ + r • u ≠ 0 := fun hzero ↦ by
    have hnorm_eq : ‖ζ‖ = ‖r • u‖ := by rw [eq_neg_of_add_eq_zero_left hzero, norm_neg]
    rw [norm_smul, Real.norm_of_nonneg hr.le] at hnorm_eq; nlinarith
  exact TauCeti.coe_sphereDirection_of_ne_zero e hne

/-- If `0 < r < ‖ζ‖`, `δ > 0`, and `volume B = 0`, then a.e. under `uniformBallMeasure 0 1` and
`uniformMeasure 0 1`, `raySample z (NormedSpace.normalize (ζ + r • u)) δ t` avoids `B`. -/
theorem ae_raySample_normalize_not_mem_of_volume_null [Nontrivial E] {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) {ζ : E} (hrζ : r < ‖ζ‖) (z : E) {B : Set E} (hB : volume B = 0) :
    ∀ᵐ u ∂uniformBallMeasure (0 : E) 1, ∀ᵐ t ∂uniformMeasure 0 1,
      raySample z (NormedSpace.normalize (ζ + r • u)) δ t ∉ B := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  let e : sphere (0 : E) 1 :=
    ⟨NormedSpace.normalize x₀, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hx₀)⟩
  filter_upwards [ae_raySample_not_mem_of_volume_null hr hδ ζ z e hB,
    ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with u hu hu_ball
  rwa [← sphereDirection_add_smul_eq_normalize hr hrζ hu_ball e]

private lemma measurable_raySample_normalize (r δ : ℝ) (ζ z : E) :
    Measurable (fun p : E × ℝ ↦ raySample z (NormedSpace.normalize (ζ + r • p.1)) δ p.2) := by
  simp_rw [raySample_apply]
  exact measurable_const.sub ((measurable_snd.mul continuous_const.measurable).smul
    (TauCeti.measurable_normalize.comp
      (continuous_const.add (continuous_const.smul continuous_fst)).measurable))

/-- Product-measure version of `ae_raySample_normalize_not_mem_of_volume_null`. -/
theorem ae_raySample_normalize_prod_not_mem_of_volume_null [Nontrivial E] {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) {ζ : E} (hrζ : r < ‖ζ‖) (z : E) {B : Set E} (hB : volume B = 0) :
    ∀ᵐ p ∂((uniformBallMeasure (0 : E) 1).prod (uniformMeasure 0 1)),
      raySample z (NormedSpace.normalize (ζ + r • p.1)) δ p.2 ∉ B :=
  ae_prod_of_ae_iterated (measurable_raySample_normalize r δ ζ z) hB fun _ hB' ↦
    ae_raySample_normalize_not_mem_of_volume_null hr hδ hrζ z hB'

end PerturbedRay

/-! ### 4. Perturbed Search Direction Error Bound -/

section RandSearchDir

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private lemma radius_lt_norm_of_randSearchBound {M r : ℝ} {ζ : E} (hM : 0 < M)
    (hζ : 0 < ‖ζ‖) (hζM : ‖ζ‖ ≤ M)
    (hr_lt : r < ‖ζ‖ * Real.sqrt (1 - (1 - ‖ζ‖ ^ 2 / (128 * M ^ 2)) ^ 2)) : r < ‖ζ‖ := by
  have hc_lt : ‖ζ‖ ^ 2 / (128 * M ^ 2) < 1 := (div_lt_one (by positivity)).2 (by nlinarith)
  have hsqrt_lt : Real.sqrt (1 - (1 - ‖ζ‖ ^ 2 / (128 * M ^ 2)) ^ 2) < 1 :=
    (Real.sqrt_lt' one_pos).2 (by simpa using sub_lt_self 1 (sq_pos_of_pos (sub_pos.2 hc_lt)))
  exact hr_lt.trans (by nlinarith)

/-- **Randomized search direction error bound**: if `0 < ‖ζ‖ ≤ M` and `y ∈ closedBall ζ r` with
`0 < r < ‖ζ‖ * √(1 - (1 - ‖ζ‖ ^ 2 / (128 * M ^ 2)) ^ 2)`, then `y ≠ 0` and
`‖(‖y‖⁻¹ • y) - (‖ζ‖⁻¹ • ζ)‖ < ‖ζ‖ / (8 * M)`. -/
theorem randSearchDirError_lt {M r : ℝ} {ζ y : E} (hM : 0 < M) (hζ : 0 < ‖ζ‖) (hζM : ‖ζ‖ ≤ M)
    (hr : 0 < r) (hr_lt : r < ‖ζ‖ * Real.sqrt (1 - (1 - ‖ζ‖ ^ 2 / (128 * M ^ 2)) ^ 2))
    (hy : y ∈ closedBall ζ r) :
    y ≠ 0 ∧ ‖(‖y‖⁻¹ • y) - (‖ζ‖⁻¹ • ζ)‖ < ‖ζ‖ / (8 * M) := by
  have hrζ : r < ‖ζ‖ := radius_lt_norm_of_randSearchBound hM hζ hζM hr_lt
  have hy_dist : ‖y - ζ‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hy
  have hy_norm_pos : 0 < ‖y‖ := by
    have htri : ‖ζ‖ ≤ ‖y‖ + ‖ζ - y‖ := by simpa [add_sub_cancel] using norm_add_le y (ζ - y)
    rw [norm_sub_rev] at htri; linarith
  refine ⟨norm_ne_zero_iff.1 hy_norm_pos.ne', ?_⟩
  set c : ℝ := ‖ζ‖ ^ 2 / (128 * M ^ 2)
  have hc_pos : 0 < c := by positivity
  have hc_lt : c < 1 := (div_lt_one (by positivity)).2 (by nlinarith)
  have h1c_sq_le : (1 - c) ^ 2 ≤ 1 := by nlinarith
  have hr_sq : r ^ 2 < ‖ζ‖ ^ 2 * (1 - (1 - c) ^ 2) := by
    have hlt_sq := pow_lt_pow_left₀ hr_lt hr.le (by norm_num : 2 ≠ 0)
    rwa [mul_pow, Real.sq_sqrt (by linarith)] at hlt_sq
  have hy_sq : ‖y‖ ^ 2 - 2 * ⟪y, ζ⟫ + ‖ζ‖ ^ 2 ≤ r ^ 2 := by
    rw [← norm_sub_sq_real]; exact pow_le_pow_left₀ (norm_nonneg _) hy_dist 2
  have h_inner_bound : ‖y‖ ^ 2 + (1 - c) ^ 2 * ‖ζ‖ ^ 2 < 2 * ⟪y, ζ⟫ := by nlinarith
  have hamgm : 2 * (1 - c) * (‖y‖ * ‖ζ‖) ≤ ‖y‖ ^ 2 + (1 - c) ^ 2 * ‖ζ‖ ^ 2 := by
    nlinarith [sq_nonneg (‖y‖ - (1 - c) * ‖ζ‖)]
  have h_unit_inner : 1 - c < ⟪‖y‖⁻¹ • y, ‖ζ‖⁻¹ • ζ⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]
    exact ((lt_div_iff₀ (mul_pos hy_norm_pos hζ)).2 (by linarith)).trans_eq
      (by field_simp [hy_norm_pos.ne', hζ.ne'])
  have hunit (x : E) (hx : 0 < ‖x‖) : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx.le), inv_mul_cancel₀ hx.ne']
  have hdiff_sq : ‖(‖y‖⁻¹ • y) - (‖ζ‖⁻¹ • ζ)‖ ^ 2 < (‖ζ‖ / (8 * M)) ^ 2 := by
    rw [norm_sub_sq_real, hunit y hy_norm_pos, hunit ζ hζ]
    have hc_eq : 2 * c = (‖ζ‖ / (8 * M)) ^ 2 := by simp only [c]; ring
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hdiff_sq

end RandSearchDir

/-! ### 5. Expected Inner Product Along Perturbed Search Rays -/

section RandSearchRay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ae_mem_Ioo_uniformMeasure :
    ∀ᵐ t : ℝ ∂uniformMeasure 0 1, t ∈ Ioo (0 : ℝ) 1 := by
  have hle : uniformMeasure 0 1 ≤ volume := by
    rw [uniformMeasure_eq_smul]
    simpa using (Measure.restrict_le_self : volume.restrict (Set.Ioc (0 : ℝ) 1) ≤ volume)
  have h1 : (uniformMeasure 0 1) ({1} : Set ℝ) = 0 := by
    rw [← nonpos_iff_eq_zero]; exact (hle {1}).trans_eq Real.volume_singleton
  filter_upwards [ae_mem_Ioc_uniformMeasure, show ∀ᵐ t : ℝ ∂uniformMeasure 0 1, t ≠ 1 by
    simpa [ae_iff] using h1] with t ht hne
  exact ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_normalize_le_one (x : E) : ‖NormedSpace.normalize x‖ ≤ 1 := by
  by_cases hx : x = 0 <;> simp [NormedSpace.norm_normalize, hx]

private lemma volume_ball_not_hasGradientAt_eq_zero {h : E → ℝ} {Gh : E → E} {z : E} {δ : ℝ}
    (hGrad : ∀ᵐ w ∂volume, w ∈ ball z δ → HasGradientAt h (Gh w) w) :
    volume {w ∈ ball z δ | ¬ HasGradientAt h (Gh w) w} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hGrad] with w hw hmem; exact hmem.2 (hw hmem.1)

/-- Integrability of `p ↦ ⟪Gh (raySample z (NormedSpace.normalize (ζ + r • p.1)) δ p.2), ζ⟫`
over `(uniformBallMeasure 0 1).prod (uniformMeasure 0 1)`. -/
theorem integrable_inner_randSearchRay [Nontrivial E] {δ M r : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    {h : E → ℝ} {z ζ : E} (hlip : LipschitzOnWith ⟨M, hM⟩ h (closedBall z δ))
    (hr : 0 < r) (hrζ : r < ‖ζ‖) {Gh : E → E}
    (hGrad : ∀ᵐ w ∂volume, w ∈ ball z δ → HasGradientAt h (Gh w) w) :
    Integrable (fun p : E × ℝ ↦
        ⟪Gh (raySample z (NormedSpace.normalize (ζ + r • p.1)) δ p.2), ζ⟫)
      ((uniformBallMeasure (0 : E) 1).prod (uniformMeasure 0 1)) := by
  let μP := (uniformBallMeasure (0 : E) 1).prod (uniformMeasure 0 1)
  let gMeas : E × ℝ → ℝ := fun p ↦
    fderiv ℝ h (raySample z (NormedSpace.normalize (ζ + r • p.1)) δ p.2) ζ
  have hae_grad : ∀ᵐ p : E × ℝ ∂μP,
      raySample z (NormedSpace.normalize (ζ + r • p.1)) δ p.2 ∈ ball z δ ∧
        HasGradientAt h (Gh (raySample z (NormedSpace.normalize (ζ + r • p.1)) δ p.2))
          (raySample z (NormedSpace.normalize (ζ + r • p.1)) δ p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_mem_Ioo_uniformMeasure,
      ae_raySample_normalize_prod_not_mem_of_volume_null hr hδ hrζ z
        (volume_ball_not_hasGradientAt_eq_zero hGrad)] with p hp2 hpB
    have hmem := raySample_mem_ball (z := z) hp2.1.le hp2.2 hδ
      (norm_normalize_le_one (ζ + r • p.1))
    exact ⟨hmem, not_not.1 fun hneg ↦ hpB ⟨hmem, hneg⟩⟩
  have hae_eq : gMeas =ᵐ[μP]
      fun p ↦ ⟪Gh (raySample z (NormedSpace.normalize (ζ + r • p.1)) δ p.2), ζ⟫ := by
    filter_upwards [hae_grad] with p hp
    dsimp only [gMeas]; rw [hp.2.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
  have hae_bound : ∀ᵐ p : E × ℝ ∂μP, ‖gMeas p‖ ≤ M * ‖ζ‖ := by
    filter_upwards [hae_grad, hae_eq] with p hp heq
    have hG_norm := norm_gradient_le_of_lipschitzOnWith hM
      (mem_nhds_iff.2 ⟨ball z δ, ball_subset_closedBall, isOpen_ball, hp.1⟩) hlip hp.2
    rw [heq, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hG_norm (norm_nonneg _))
  exact (Integrable.of_bound ((measurable_fderiv_apply_const ℝ h ζ).comp
    (measurable_raySample_normalize r δ ζ z)).aestronglyMeasurable (M * ‖ζ‖) hae_bound).congr hae_eq

/-- **Expected inner-product descent bound over perturbed search rays**: if `h` is `M`-Lipschitz
on `closedBall z δ` (`δ > 0`, `M > 0`), `0 < ‖ζ‖ ≤ M`,
`h z - h (z - δ • (‖ζ‖⁻¹ • ζ)) ≤ δ * ‖ζ‖ / 4`,
`0 < r < ‖ζ‖ * √(1 - (1 - ‖ζ‖ ^ 2 / (128 * M ^ 2)) ^ 2)`, and `Gh` agrees a.e. on `ball z δ` with
a Fréchet gradient of `h`, then the expected inner product along perturbed search rays is at most
`(1 / 2) * ‖ζ‖ ^ 2`. -/
theorem integral_inner_randSearchRay_le [Nontrivial E] {δ M r : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    {h : E → ℝ} {z ζ : E} (hlip : LipschitzOnWith ⟨M, hM.le⟩ h (closedBall z δ))
    (hζ : 0 < ‖ζ‖) (hζM : ‖ζ‖ ≤ M)
    (hdrop : h z - h (z - δ • (‖ζ‖⁻¹ • ζ)) ≤ δ * ‖ζ‖ / 4) (hr : 0 < r)
    (hr_lt : r < ‖ζ‖ * Real.sqrt (1 - (1 - ‖ζ‖ ^ 2 / (128 * M ^ 2)) ^ 2))
    {Gh : E → E} (hGrad : ∀ᵐ w ∂volume, w ∈ ball z δ → HasGradientAt h (Gh w) w) :
    ∫ p : E × ℝ, ⟪Gh (raySample z (NormedSpace.normalize (ζ + r • p.1)) δ p.2), ζ⟫
        ∂((uniformBallMeasure (0 : E) 1).prod (uniformMeasure 0 1)) ≤
      (1 / 2) * ‖ζ‖ ^ 2 := by
  have hrζ : r < ‖ζ‖ := radius_lt_norm_of_randSearchBound hM hζ hζM hr_lt
  let μB := uniformBallMeasure (0 : E) 1
  let μU := uniformMeasure 0 1
  have := isProbabilityMeasure_uniformBallMeasure (c := (0 : E)) zero_le_one
  have hint_prod := integrable_inner_randSearchRay hδ hM.le hlip hr hrζ hGrad
  rw [integral_prod _ hint_prod]
  let v₀ : E := ‖ζ‖⁻¹ • ζ
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hζ.le), inv_mul_cancel₀ hζ.ne']
  have hζ_eq_v₀ : ζ = ‖ζ‖ • v₀ := by simp [v₀, smul_smul, mul_inv_cancel₀ hζ.ne']
  have hz₀_mem : z - δ • v₀ ∈ closedBall z δ := by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hδ.le, hv₀_norm, mul_one]
  have hae_inner : ∀ᵐ u ∂μB,
      (∫ t : ℝ, ⟪Gh (raySample z (NormedSpace.normalize (ζ + r • u)) δ t), ζ⟫ ∂μU) ≤
        (1 / 2) * ‖ζ‖ ^ 2 := by
    filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1,
      ae_raySample_normalize_not_mem_of_volume_null hr hδ hrζ z
        (volume_ball_not_hasGradientAt_eq_zero hGrad),
      hint_prod.prod_right_ae] with u hu_ball hu_notB hu_int
    have hy_mem : ζ + r • u ∈ closedBall ζ r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith [show ‖u‖ ≤ 1 by simpa using hu_ball]
    obtain ⟨hy_ne, herr⟩ := randSearchDirError_lt hM hζ hζM hr hr_lt hy_mem
    let vu : E := NormedSpace.normalize (ζ + r • u)
    have hvu_norm : ‖vu‖ = 1 := NormedSpace.norm_normalize hy_ne
    have hGrad_u : ∀ᵐ t ∂μU, HasGradientAt h (Gh (raySample z vu δ t)) (raySample z vu δ t) := by
      filter_upwards [hu_notB, ae_mem_Ioo_uniformMeasure] with t ht ht_ioo
      exact not_not.1 fun hneg ↦
        ht ⟨raySample_mem_ball ht_ioo.1.le ht_ioo.2 hδ hvu_norm.le, hneg⟩
    have hint_vu := integrable_ray_inner_gradient hδ hM.le hlip hvu_norm.le hGrad_u
    have hftc := ray_integral_inner_gradient_eq_sub hδ hM.le hlip hvu_norm.le hGrad_u
    have hvu_mem : z - δ • vu ∈ closedBall z δ := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hδ.le, hvu_norm, mul_one]
    have hlip_pts : h (z - δ • v₀) - h (z - δ • vu) ≤ M * δ * ‖vu - v₀‖ := by
      have hdist := hlip.norm_sub_le hz₀_mem hvu_mem
      change ‖h (z - δ • v₀) - h (z - δ • vu)‖ ≤ M * ‖(z - δ • v₀) - (z - δ • vu)‖ at hdist
      rw [show (z - δ • v₀) - (z - δ • vu) = δ • (vu - v₀) by
          rw [sub_sub_sub_cancel_left, smul_sub], norm_smul, Real.norm_of_nonneg hδ.le] at hdist
      exact (Real.le_norm_self _).trans (hdist.trans_eq (by ring))
    have herr1 : ‖vu - v₀‖ < ‖ζ‖ / (8 * M) := by simpa [vu, v₀, NormedSpace.normalize] using herr
    have hterm1 : ‖ζ‖ * ∫ t, ⟪Gh (raySample z vu δ t), vu⟫ ∂μU ≤ (3 / 8) * ‖ζ‖ ^ 2 := by
      rw [hftc]
      have herr' : M * δ * ‖vu - v₀‖ < δ * ‖ζ‖ / 8 :=
        (mul_lt_mul_of_pos_left herr1 (mul_pos hM hδ)).trans_eq (by field_simp [hM.ne'])
      have hdiv : (h z - h (z - δ • vu)) / δ < (3 / 8) * ‖ζ‖ := (div_lt_iff₀ hδ).2 (by linarith)
      have := mul_lt_mul_of_pos_left hdiv hζ; linarith
    have hint_rem : Integrable (fun t ↦ ⟪Gh (raySample z vu δ t), ‖ζ‖ • (v₀ - vu)⟫) μU := by
      have hfun : (fun t ↦ ⟪Gh (raySample z vu δ t), ‖ζ‖ • (v₀ - vu)⟫) =
          fun t ↦ ⟪Gh (raySample z vu δ t), ζ⟫ - ‖ζ‖ * ⟪Gh (raySample z vu δ t), vu⟫ := by
        ext t; rw [← real_inner_smul_right, ← inner_sub_right, smul_sub, ← hζ_eq_v₀]
      rw [hfun]; exact hu_int.sub (hint_vu.const_mul ‖ζ‖)
    have hrem_bound : ∫ t, ⟪Gh (raySample z vu δ t), ‖ζ‖ • (v₀ - vu)⟫ ∂μU ≤ (1 / 8) * ‖ζ‖ ^ 2 := by
      rw [← show ∫ _ : ℝ, (1 / 8 : ℝ) * ‖ζ‖ ^ 2 ∂μU = (1 / 8) * ‖ζ‖ ^ 2 by simp]
      refine integral_mono_ae hint_rem (integrable_const _) ?_
      filter_upwards [hGrad_u, ae_mem_Ioo_uniformMeasure] with t ht ht_ioo
      have hG_norm := norm_gradient_le_of_lipschitzOnWith hM.le
        (mem_nhds_iff.2 ⟨ball z δ, ball_subset_closedBall, isOpen_ball,
          raySample_mem_ball ht_ioo.1.le ht_ioo.2 hδ hvu_norm.le⟩) hlip ht
      have herr_rev : ‖v₀ - vu‖ < ‖ζ‖ / (8 * M) := by rwa [norm_sub_rev]
      calc
        ⟪Gh (raySample z vu δ t), ‖ζ‖ • (v₀ - vu)⟫
            ≤ ‖Gh (raySample z vu δ t)‖ * ‖‖ζ‖ • (v₀ - vu)‖ := real_inner_le_norm _ _
        _ = ‖Gh (raySample z vu δ t)‖ * (‖ζ‖ * ‖v₀ - vu‖) := by
            rw [norm_smul, Real.norm_of_nonneg hζ.le]
        _ ≤ M * (‖ζ‖ * (‖ζ‖ / (8 * M))) := by gcongr
        _ = (1 / 8) * ‖ζ‖ ^ 2 := by field_simp [hM.ne']
    have hsplit : ∫ t : ℝ, ⟪Gh (raySample z vu δ t), ζ⟫ ∂μU =
        ‖ζ‖ * (∫ t : ℝ, ⟪Gh (raySample z vu δ t), vu⟫ ∂μU) +
          ∫ t : ℝ, ⟪Gh (raySample z vu δ t), ‖ζ‖ • (v₀ - vu)⟫ ∂μU := by
      rw [← integral_const_mul, ← integral_add (hint_vu.const_mul ‖ζ‖) hint_rem]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [← real_inner_smul_right, ← inner_add_right, smul_sub, ← hζ_eq_v₀, add_sub_cancel]
    change ∫ t : ℝ, ⟪Gh (raySample z vu δ t), ζ⟫ ∂μU ≤ (1 / 2) * ‖ζ‖ ^ 2
    linarith
  rw [← show ∫ _ : E, (1 / 2 : ℝ) * ‖ζ‖ ^ 2 ∂μB = (1 / 2) * ‖ζ‖ ^ 2 by simp]
  exact integral_mono_ae hint_prod.integral_prod_left (integrable_const _) hae_inner

end RandSearchRay

/-! ### 6. Domain Witness on `ℝ` -/

section Witnesses

/-- Concrete witness on `ℝ` verifying joint satisfiability of `ray_integral_inner_gradient_eq_sub`
and `integral_inner_randSearchRay_le` for `h x = |x|` at `z = 0`, `δ = 1`, `ζ = -1`,
`r = 1 / 16`. -/
theorem abs_randSearchRay_witness :
    let Gh : ℝ → ℝ := fun w ↦ if w = 0 then 0 else if 0 < w then 1 else -1
    (∫ t : ℝ, ⟪Gh (raySample 0 1 1 t), (1 : ℝ)⟫ ∂uniformMeasure 0 1 = -1) ∧
      (∫ p : ℝ × ℝ, ⟪Gh (raySample 0 (NormedSpace.normalize ((-1 : ℝ) + (1 / 16 : ℝ) • p.1))
          1 p.2), (-1 : ℝ)⟫ ∂((uniformBallMeasure (0 : ℝ) 1).prod (uniformMeasure 0 1)) ≤
        (1 / 2 : ℝ)) := by
  intro Gh
  let h : ℝ → ℝ := fun x ↦ |x|
  have hlip : LipschitzOnWith ⟨1, zero_le_one⟩ h (closedBall (0 : ℝ) 1) :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      change |h x - h y| ≤ 1 * |x - y|
      rw [one_mul]; exact abs_abs_sub_abs_le_abs_sub x y).lipschitzOnWith
  have hGrad_vol : ∀ᵐ w : ℝ ∂volume, w ∈ ball (0 : ℝ) 1 → HasGradientAt h (Gh w) w := by
    filter_upwards [show ∀ᵐ w : ℝ ∂volume, w ≠ 0 by simp [ae_iff]] with w hw _
    rcases lt_or_gt_of_ne hw with hw_neg | hw_pos
    · simpa [Gh, hw, hw_neg.not_gt] using (hasDerivAt_abs_neg hw_neg).hasGradientAt'
    · simpa [Gh, hw, hw_pos] using (hasDerivAt_abs_pos hw_pos).hasGradientAt'
  refine ⟨?_, ?_⟩
  · have hGrad_ray : ∀ᵐ t ∂uniformMeasure 0 1,
        HasGradientAt h (Gh (raySample 0 1 1 t)) (raySample 0 1 1 t) := by
      filter_upwards [ae_mem_Ioc_uniformMeasure] with t ht
      have hneg : -t < 0 := neg_lt_zero.2 ht.1
      have hray : raySample 0 (1 : ℝ) 1 t = -t := by simp [raySample_apply]
      have hGh : Gh (-t) = -1 := by simp [Gh, hneg.ne, hneg.not_gt]
      rw [hray, hGh]
      exact (hasDerivAt_abs_neg hneg).hasGradientAt'
    simpa [h] using ray_integral_inner_gradient_eq_sub (E := ℝ) zero_lt_one zero_le_one hlip
      (by simp : ‖(1 : ℝ)‖ ≤ 1) hGrad_ray
  · have hr_lt : (1 / 16 : ℝ) <
        ‖(-1 : ℝ)‖ * Real.sqrt (1 - (1 - ‖(-1 : ℝ)‖ ^ 2 / (128 * (1 : ℝ) ^ 2)) ^ 2) := by
      rw [norm_neg, norm_one, one_mul, Real.lt_sqrt (by norm_num)]
      norm_num
    simpa using integral_inner_randSearchRay_le (E := ℝ) zero_lt_one zero_lt_one hlip
      (by norm_num : 0 < ‖(-1 : ℝ)‖) (by norm_num : ‖(-1 : ℝ)‖ ≤ 1)
      (by norm_num [h]) (by norm_num : (0 : ℝ) < 1 / 16) hr_lt hGrad_vol

end Witnesses

end NonsmoothOptimization
