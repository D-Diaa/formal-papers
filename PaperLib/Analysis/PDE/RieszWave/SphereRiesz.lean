module

public import PaperLib.Analysis.PDE.RieszWave.Spectral
public import PaperLib.Analysis.PDE.RieszWave.Shift

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Double-Sphere Riesz Evaluations and Coupled Covariance Mass Estimates

This module connects the 3D wave fundamental solution measure
`PaperLib.MeasureTheory.waveFundSolMeasure` directly to isotropic Riesz kernels and establishes
genuine coupled double-sphere total-mass estimates for Riesz-modulated spatial covariance densities
`spatialCovDensity φ β`.

## Main declarations

* Exact single- and double-sphere Riesz kernel evaluations against `waveFundSolMeasure r`:
  `integrable_rieszKernel_sub_waveFundSolMeasure`,
  `integral_waveFundSolMeasure_rieszKernel_sub_eq_of_ne_zero`,
  `integral_waveFundSolMeasure_rieszKernel_zero`,
  `integral_waveFundSolMeasure_twoRadius_rieszKernel_sub_eq`, and
  `integral_waveFundSolMeasure_rieszKernel_sub_eq` (identifying the double-sphere integral
  `∫ η, ∫ ξ, rieszKernel β (η - ξ) ∂(waveFundSolMeasure r) ∂(waveFundSolMeasure r)` with
  `sphericalRieszIntegral β r`).
* Uniform shifted single- and double-sphere Riesz upper bounds:
  `integral_waveFundSolMeasure_rieszKernel_sub_le`,
  `integral_waveFundSolMeasure_shifted_double_rieszKernel_le`,
  `lintegral_uniformSphere_rieszKernel_sub_le`, and
  `lintegral_doubleUniformSphere_rieszKernel_sub_le`.
* Genuine coupled double-sphere base measure `PaperLib.MeasureTheory.waveDoubleSphereBaseMeasure`
  and actual coupled total masses `PaperLib.MeasureTheory.doubleSphereNuMass`,
  `PaperLib.MeasureTheory.doubleSphereMu1Mass`, `PaperLib.MeasureTheory.doubleSphereMu2Mass`, and
  `PaperLib.MeasureTheory.doubleSphereSpatialShiftMass`, together with uniform `O(1)`, `O(h)`,
  `O(h ^ αtilde)`, and `O(‖z‖ ^ αtilde)` bounds (`doubleSphereNuMass_le`,
  `exists_doubleSphereNuMass_le`, `doubleSphereMu1Mass_le`, `exists_doubleSphereMu1Mass_le`,
  `exists_doubleSphereMu2Mass_le`, `exists_doubleSphereMu2Mass_le_of_lt_half`,
  `exists_doubleSphereSpatialShiftMass_le`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set intervalIntegral
open scoped ENNReal RealInnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### 1. Exact Single-Sphere and Double-Sphere Riesz Integrals -/

section SingleAndDoubleSphereRiesz

private lemma chordDist_nonneg_sq {a r z : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hz : z ≤ 1) :
    0 ≤ a ^ 2 + r ^ 2 - 2 * a * r * z := by
  have h1 : 0 ≤ (a - r) ^ 2 + 2 * a * r * (1 - z) := by
    have : 0 ≤ 1 - z := sub_nonneg.mpr hz
    positivity
  linarith

private lemma norm_sub_smul_sphere_eq {a r : ℝ} (hr : 0 ≤ r)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = a)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖v - r • (u : EuclideanSpace ℝ (Fin 3))‖ =
      √(a ^ 2 + r ^ 2 - 2 * r * ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫) := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hsq : ‖v - r • (u : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      a ^ 2 + r ^ 2 - 2 * r * ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫ := by
    rw [norm_sub_sq_real, hv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hu, mul_one,
      inner_smul_right]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma radialChordProfile_eq {β a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = a)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    rieszKernel β (v - r • (u : EuclideanSpace ℝ (Fin 3))) =
      (a ^ 2 + r ^ 2 - 2 * a * r * ⟪a⁻¹ • v, (u : EuclideanSpace ℝ (Fin 3))⟫) ^ (-β / 2) := by
  have hu_norm := norm_sub_smul_sphere_eq hr.le hv u
  rw [rieszKernel_apply, hu_norm, Real.sqrt_eq_rpow]
  have hinner : 2 * a * r * ⟪a⁻¹ • v, (u : EuclideanSpace ℝ (Fin 3))⟫ =
      2 * r * ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫ := by
    rw [inner_smul_left]; simp only [RCLike.conj_to_real]; field_simp [ha.ne']
  rw [hinner, ← Real.rpow_mul (by
    have hcs : ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫ ≤ a := by
      calc ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫
          ≤ |⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫| := le_abs_self _
        _ ≤ ‖v‖ * ‖(u : EuclideanSpace ℝ (Fin 3))‖ :=
            abs_real_inner_le_norm v (u : EuclideanSpace ℝ (Fin 3))
        _ = a := by rw [hv, mem_sphere_zero_iff_norm.mp u.property, mul_one]
    have hsq : 0 ≤ a ^ 2 + r ^ 2 - 2 * r * a := by nlinarith [sq_nonneg (a - r)]
    nlinarith)]
  congr 1; ring

private lemma intervalIntegrable_chordRpow {β a r : ℝ} (hβ2 : β < 2) (ha : 0 < a) (hr : 0 < r) :
    IntervalIntegrable (fun z : ℝ ↦ (a ^ 2 + r ^ 2 - 2 * a * r * z) ^ (-β / 2))
      volume (-1 : ℝ) 1 := by
  have har : 0 < 2 * a * r := by positivity
  have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-β / 2)) volume ((a - r) ^ 2) ((a + r) ^ 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < -β / 2)
  have h2 := h1.comp_sub_left (a ^ 2 + r ^ 2)
  have hlo : a ^ 2 + r ^ 2 - (a - r) ^ 2 = 2 * a * r := by ring
  have hhi : a ^ 2 + r ^ 2 - (a + r) ^ 2 = -(2 * a * r) := by ring
  rw [hlo, hhi] at h2
  have h3 : IntervalIntegrable (fun x : ℝ ↦ (a ^ 2 + r ^ 2 - x) ^ (-β / 2))
      volume (-(2 * a * r)) (2 * a * r) := h2.symm
  have h4 := (h3.comp_mul_left (c := 2 * a * r))
  have h4' : IntervalIntegrable (fun z : ℝ ↦ (a ^ 2 + r ^ 2 - 2 * a * r * z) ^ (-β / 2))
      volume (-(2 * a * r) / (2 * a * r)) (2 * a * r / (2 * a * r)) := by
    simpa [mul_assoc] using h4
  have hlo' : -(2 * a * r) / (2 * a * r) = -1 := by field_simp [har.ne']
  have hhi' : (2 * a * r) / (2 * a * r) = 1 := div_self har.ne'
  rwa [hlo', hhi'] at h4'

private lemma integral_chordRpow_eq {β a r : ℝ} (hβ2 : β < 2) (ha : 0 < a) (hr : 0 < r) :
    (1 / 2 : ℝ) * ∫ z in (-1 : ℝ)..1, (a ^ 2 + r ^ 2 - 2 * a * r * z) ^ (-β / 2) =
      (1 / (2 * a * r)) * ∫ u in |a - r|..(a + r), u ^ (1 - β) := by
  have har : 0 < 2 * a * r := by positivity
  have h1 : ∫ z in (-1 : ℝ)..1, (a ^ 2 + r ^ 2 - 2 * a * r * z) ^ (-β / 2) =
      (2 * a * r)⁻¹ * ∫ s in ((a - r) ^ 2)..((a + r) ^ 2), s ^ (-β / 2) := by
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun x : ℝ ↦ (a ^ 2 + r ^ 2 - x) ^ (-β / 2)) (a := (-1 : ℝ)) (b := 1) (c := 2 * a * r)
      har.ne'
    have hshift := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ s ^ (-β / 2)) (a ^ 2 + r ^ 2) (a := -(2 * a * r)) (b := 2 * a * r)
    have hlo : a ^ 2 + r ^ 2 - 2 * a * r = (a - r) ^ 2 := by ring
    have hhi : a ^ 2 + r ^ 2 - -(2 * a * r) = (a + r) ^ 2 := by ring
    rw [hlo, hhi] at hshift
    rw [mul_neg, mul_one, smul_eq_mul, hshift] at hsub
    simpa [mul_assoc] using hsub
  have h2 : ∫ s in ((a - r) ^ 2)..((a + r) ^ 2), s ^ (-β / 2) =
      2 * ∫ u in |a - r|..(a + r), u ^ (1 - β) := by
    have hpow_lo : |a - r| ^ 2 = (a - r) ^ 2 := sq_abs (a - r)
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -β / 2)),
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 1 - β))]
    have hexp1 : -β / 2 + 1 = (2 - β) / 2 := by ring
    have hexp2 : 1 - β + 1 = 2 - β := by ring
    rw [hexp1, hexp2, ← hpow_lo]
    have hsq1 : ((a + r) ^ 2) ^ ((2 - β) / 2) = (a + r) ^ (2 - β) := by
      rw [← Real.rpow_natCast (a + r) 2, ← Real.rpow_mul (by positivity)]
      congr 1; norm_num; ring
    have hsq2 : (|a - r| ^ 2) ^ ((2 - β) / 2) = |a - r| ^ (2 - β) := by
      rw [← Real.rpow_natCast |a - r| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; norm_num; ring
    rw [hsq1, hsq2]
    have h2β : 2 - β ≠ 0 := by linarith
    field_simp [h2β]
  rw [h1, h2]
  field_simp [har.ne']

private lemma map_inner_uniformSphereMeasure_fin_three
    {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ⟪e, (u : EuclideanSpace ℝ (Fin 3))⟫) =
      (TauCeti.Probability.uniformMeasure (0 : ℝ) 1).map (fun x ↦ -1 + 2 * x) := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hcoord := TauCeti.Probability.map_inner_uniformSphereMeasure hd e
  have hdim : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) / 2 = 1 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [hdim, TauCeti.Probability.betaMeasure_one_one, he] at hcoord
  simpa only [one_mul] using hcoord

private lemma lintegral_uniformSphere_rieszKernel_sub_lt_top {β r : ℝ}
    (hβ2 : β < 2) (hr : 0 < r) (v : EuclideanSpace ℝ (Fin 3)) :
    ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ENNReal.ofReal (rieszKernel β (v - r • (u : EuclideanSpace ℝ (Fin 3))))
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) < ⊤ := by
  by_cases hv : v = 0
  · subst hv
    have hconst : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ENNReal.ofReal (rieszKernel β (0 - r • (u : EuclideanSpace ℝ (Fin 3)))) =
          ENNReal.ofReal (r ^ (-β)) := fun u ↦ by
      rw [zero_sub, rieszKernel_apply, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        mem_sphere_zero_iff_norm.mp u.property, mul_one]
    simp_rw [hconst]
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  · set a : ℝ := ‖v‖
    have ha : 0 < a := norm_pos_iff.mpr hv
    set e : EuclideanSpace ℝ (Fin 3) := a⁻¹ • v
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_cancel₀ ha.ne']
    let f : ℝ → ℝ := fun z ↦ (a ^ 2 + r ^ 2 - 2 * a * r * z) ^ (-β / 2)
    have hf_int : IntervalIntegrable f volume (-1 : ℝ) 1 := intervalIntegrable_chordRpow hβ2 ha hr
    have hcomp_eq : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ENNReal.ofReal (rieszKernel β (v - r • (u : EuclideanSpace ℝ (Fin 3)))) =
          ENNReal.ofReal (f ⟪e, (u : EuclideanSpace ℝ (Fin 3))⟫) :=
      fun u ↦ congrArg ENNReal.ofReal (radialChordProfile_eq ha hr rfl u)
    simp_rw [hcomp_eq]
    have hmeas_inner : Measurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ⟪e, (u : EuclideanSpace ℝ (Fin 3))⟫) :=
      (continuous_const.inner continuous_subtype_val).measurable
    have hmeas_f : Measurable (fun z : ℝ ↦ ENNReal.ofReal (f z)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const (-β / 2))
    have hmeas_aff : Measurable (fun x : ℝ ↦ (-1 : ℝ) + 2 * x) := by fun_prop
    rw [← lintegral_map hmeas_f hmeas_inner, map_inner_uniformSphereMeasure_fin_three he,
      lintegral_map hmeas_f hmeas_aff]
    have hunif : TauCeti.Probability.uniformMeasure (0 : ℝ) 1 = volume.restrict (Set.Ioc 0 1) := by
      rw [TauCeti.Probability.uniformMeasure_eq_smul]; norm_num
    rw [hunif]
    have hcomp_int : IntervalIntegrable (fun x : ℝ ↦ f (-1 + 2 * x)) volume 0 1 := by
      have h1 := hf_int.comp_add_left (-1)
      have h2 := h1.comp_mul_left (c := (2 : ℝ))
      have hlo : ((-1 : ℝ) - (-1)) / 2 = 0 := by norm_num
      have hhi : ((1 : ℝ) - (-1)) / 2 = 1 := by norm_num
      rw [hlo, hhi] at h2
      exact h2
    have hcomp_on : IntegrableOn (fun x : ℝ ↦ f (-1 + 2 * x)) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hcomp_int
    have hcomp_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), 0 ≤ f (-1 + 2 * x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact Real.rpow_nonneg (chordDist_nonneg_sq ha.le hr.le (by linarith [hx.2])) _
    rw [← ofReal_integral_eq_lintegral_ofReal hcomp_on hcomp_nn]
    exact ENNReal.ofReal_lt_top

/-- Integrability of `ξ ↦ rieszKernel β (v - ξ)` against `waveFundSolMeasure r` for every
`β < 2`, `r > 0`, and `v : EuclideanSpace ℝ (Fin 3)`. -/
theorem integrable_rieszKernel_sub_waveFundSolMeasure {β r : ℝ}
    (hβ2 : β < 2) (hr : 0 < r) (v : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ rieszKernel β (v - ξ))
      (waveFundSolMeasure r) := by
  have hmeas : Measurable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ rieszKernel β (v - ξ)) := by
    simp only [rieszKernel_apply]; fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ rieszKernel_nonneg _ _),
    waveFundSolMeasure_def, lintegral_smul_measure, smul_eq_mul]
  have hmeas_smul : Measurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      r • (u : EuclideanSpace ℝ (Fin 3))) :=
    ((continuous_const_smul r).comp continuous_subtype_val).measurable
  have hmap_eq := lintegral_map (f := fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal (rieszKernel β (v - ξ)))
    (ENNReal.measurable_ofReal.comp hmeas) hmeas_smul
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
  rw [hmap_eq]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_uniformSphere_rieszKernel_sub_lt_top hβ2 hr v)

/-- Exact single-sphere Riesz integral at a nonzero center `v ≠ 0`:
`∫ ξ, rieszKernel β (v - ξ) ∂(waveFundSolMeasure r)` equals
`(1 / (2 * ‖v‖)) * ∫ u in |‖v‖ - r|..(‖v‖ + r), u ^ (1 - β)`. -/
theorem integral_waveFundSolMeasure_rieszKernel_sub_eq_of_ne_zero {β r : ℝ}
    (hβ2 : β < 2) (hr : 0 < r) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ∫ ξ, rieszKernel β (v - ξ) ∂(waveFundSolMeasure r) =
      (1 / (2 * ‖v‖)) * ∫ u in |‖v‖ - r|..(‖v‖ + r), u ^ (1 - β) := by
  set a : ℝ := ‖v‖
  have ha : 0 < a := norm_pos_iff.mpr hv
  set e : EuclideanSpace ℝ (Fin 3) := a⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_cancel₀ ha.ne']
  have hmeas : Measurable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ rieszKernel β (v - ξ)) := by
    simp only [rieszKernel_apply]; fun_prop
  rw [integral_waveFundSolMeasure hr.le hmeas.aestronglyMeasurable, smul_eq_mul]
  let f : ℝ → ℝ := fun z ↦ (a ^ 2 + r ^ 2 - 2 * a * r * z) ^ (-β / 2)
  have hcomp : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        rieszKernel β (v - r • (u : EuclideanSpace ℝ (Fin 3)))) =
      fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        f ⟪e, (u : EuclideanSpace ℝ (Fin 3))⟫ := funext (radialChordProfile_eq ha hr rfl)
  rw [hcomp]
  have hf_meas : Measurable f :=
    (measurable_const.sub (measurable_const.mul measurable_id)).pow_const (-β / 2)
  have hmeas_inner : Measurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ⟪e, (u : EuclideanSpace ℝ (Fin 3))⟫) :=
    (continuous_const.inner continuous_subtype_val).measurable
  have hmeas_aff : AEMeasurable (fun x : ℝ ↦ (-1 : ℝ) + 2 * x)
      (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) := by fun_prop
  rw [← integral_map hmeas_inner.aemeasurable hf_meas.aestronglyMeasurable,
    map_inner_uniformSphereMeasure_fin_three he,
    integral_map hmeas_aff hf_meas.aestronglyMeasurable,
    TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp only [sub_zero, inv_one, one_smul]
  have hchange : ∫ x in (0 : ℝ)..1, f (-1 + 2 * x) =
      (1 / 2 : ℝ) * ∫ z in (-1 : ℝ)..1, f z := by
    have hmul := intervalIntegral.integral_comp_mul_left (fun y ↦ f (-1 + y))
      (a := (0 : ℝ)) (b := 1) (c := (2 : ℝ)) two_ne_zero
    have hadd := intervalIntegral.integral_comp_add_left f (-1 : ℝ) (a := (0 : ℝ)) (b := 2)
    have h0 : (-1 : ℝ) + 0 = -1 := by norm_num
    have h2 : (-1 : ℝ) + 2 = 1 := by norm_num
    rw [h0, h2] at hadd
    simpa [smul_eq_mul, hadd] using hmul
  rw [hchange, integral_chordRpow_eq hβ2 ha hr]
  field_simp [ha.ne', hr.ne']

/-- Exact single-sphere Riesz integral at the origin `v = 0`:
`∫ ξ, rieszKernel β (0 - ξ) ∂(waveFundSolMeasure r) = r ^ (1 - β)`. -/
theorem integral_waveFundSolMeasure_rieszKernel_zero {β r : ℝ} (hr : 0 < r) :
    ∫ ξ, rieszKernel β ((0 : EuclideanSpace ℝ (Fin 3)) - ξ) ∂(waveFundSolMeasure r) =
      r ^ (1 - β) := by
  have hmeas : Measurable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      rieszKernel β ((0 : EuclideanSpace ℝ (Fin 3)) - ξ)) := by
    simp only [rieszKernel_apply]; fun_prop
  rw [integral_waveFundSolMeasure hr.le hmeas.aestronglyMeasurable, smul_eq_mul]
  have hconst : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        rieszKernel β ((0 : EuclideanSpace ℝ (Fin 3)) - r • (u : EuclideanSpace ℝ (Fin 3)))) =
      fun _ ↦ r ^ (-β) := funext fun u ↦ by
    rw [zero_sub, rieszKernel_apply, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp u.property, mul_one]
  rw [hconst, MeasureTheory.integral_const, probReal_univ, one_smul]
  calc r * r ^ (-β) = r ^ (1 : ℝ) * r ^ (-β) := by rw [Real.rpow_one]
    _ = r ^ (1 + -β) := (Real.rpow_add hr 1 (-β)).symm
    _ = r ^ (1 - β) := by ring_nf

/-- Exact two-radius double-sphere Riesz integral: for `β < 2` and `r₁, r₂ > 0`,
`∫ η, (∫ ξ, rieszKernel β (η - ξ) ∂(waveFundSolMeasure r₁)) ∂(waveFundSolMeasure r₂)` equals
`((r₂ + r₁) ^ (2 - β) - |r₂ - r₁| ^ (2 - β)) / (2 * (2 - β))`. -/
theorem integral_waveFundSolMeasure_twoRadius_rieszKernel_sub_eq {β r₁ r₂ : ℝ}
    (hβ2 : β < 2) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∫ η, (∫ ξ, rieszKernel β (η - ξ) ∂(waveFundSolMeasure r₁)) ∂(waveFundSolMeasure r₂) =
      ((r₂ + r₁) ^ (2 - β) - |r₂ - r₁| ^ (2 - β)) / (2 * (2 - β)) := by
  have hmeas : Measurable fun η : EuclideanSpace ℝ (Fin 3) ↦
      ∫ ξ, rieszKernel β (η - ξ) ∂(waveFundSolMeasure r₁) := by
    have : SigmaFinite (waveFundSolMeasure r₁) :=
      (isFiniteMeasure_waveFundSolMeasure r₁).toSigmaFinite
    have hjoint : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        rieszKernel β (p.1 - p.2) := by
      simp only [rieszKernel_apply]; fun_prop
    exact hjoint.stronglyMeasurable.integral_prod_right'.measurable
  rw [integral_waveFundSolMeasure hr₂.le hmeas.aestronglyMeasurable, smul_eq_mul]
  have hconst : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ∫ ξ, rieszKernel β (r₂ • (u : EuclideanSpace ℝ (Fin 3)) - ξ) ∂(waveFundSolMeasure r₁)) =
      fun _ ↦ (1 / (2 * r₂)) * (((r₂ + r₁) ^ (2 - β) - |r₂ - r₁| ^ (2 - β)) / (2 - β)) := by
    ext u
    have hu_norm : ‖r₂ • (u : EuclideanSpace ℝ (Fin 3))‖ = r₂ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₂,
        mem_sphere_zero_iff_norm.mp u.property, mul_one]
    have hne : r₂ • (u : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hu_norm; linarith
    rw [integral_waveFundSolMeasure_rieszKernel_sub_eq_of_ne_zero hβ2 hr₁ hne, hu_norm,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 1 - β))]
    have hexp : 1 - β + 1 = 2 - β := by ring
    rw [hexp]
  rw [hconst, MeasureTheory.integral_const, probReal_univ, one_smul]
  have h2β : 2 - β ≠ 0 := by linarith
  field_simp [hr₂.ne', h2β]

/-- Exact identification of `sphericalRieszIntegral β r` with the double-sphere Riesz integral
against `waveFundSolMeasure r`: for `β < 2` and `r > 0`,
`∫ η, (∫ ξ, rieszKernel β (η - ξ) ∂(waveFundSolMeasure r)) ∂(waveFundSolMeasure r)` equals
`sphericalRieszIntegral β r`. -/
theorem integral_waveFundSolMeasure_rieszKernel_sub_eq {β r : ℝ} (hβ2 : β < 2) (hr : 0 < r) :
    ∫ η, (∫ ξ, rieszKernel β (η - ξ) ∂(waveFundSolMeasure r)) ∂(waveFundSolMeasure r) =
      sphericalRieszIntegral β r := by
  rw [integral_waveFundSolMeasure_twoRadius_rieszKernel_sub_eq hβ2 hr hr,
    sphericalRieszIntegral_eq hβ2 hr.le]
  have h2β : 0 < 2 - β := by linarith
  have h2r : r + r = 2 * r := by ring
  rw [sub_self, abs_zero, Real.zero_rpow h2β.ne', sub_zero, h2r,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
  have hpow2 : (2 : ℝ) ^ (2 - β) / 2 = (2 : ℝ) ^ (1 - β) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one 2, ← Real.rpow_add zero_lt_two]; congr 1; ring
  rw [← hpow2]
  field_simp [h2β.ne']

private lemma inv_two_mul_integral_rpow_le {β a r : ℝ}
    (hβ0 : 0 < β) (hβ2 : β < 2) (ha : 0 < a) (hr : 0 < r) :
    (1 / (2 * a)) * ∫ u in |a - r|..(a + r), u ^ (1 - β) ≤
      (5 / (2 - β)) * r ^ (1 - β) := by
  have h2β : 0 < 2 - β := by linarith
  have hle : |a - r| ≤ a + r := by
    rcases le_or_gt a r with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith
    · rw [abs_of_pos (sub_pos.mpr h)]; linarith
  have hInt : IntervalIntegrable (fun u : ℝ ↦ u ^ (1 - β)) volume |a - r| (a + r) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < 1 - β)
  rcases le_or_gt a (r / 2) with ha1 | ha1
  · have hlow : r / 2 ≤ |a - r| := by rw [abs_of_nonpos (by linarith)]; linarith
    have hhigh : a + r ≤ (3 / 2) * r := by linarith
    have hwidth : a + r - |a - r| = 2 * a := by rw [abs_of_nonpos (by linarith)]; ring
    have hpt : ∀ u ∈ Set.Icc |a - r| (a + r),
        u ^ (1 - β) ≤ (3 / 2) * 2 ^ β * r ^ (1 - β) := fun u hu ↦ by
      have hu_lo : r / 2 ≤ u := hlow.trans hu.1
      have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
      have hu_hi : u ≤ (3 / 2) * r := hu.2.trans hhigh
      have hpow : u ^ (1 - β) = u * u ^ (-β) := by
        calc u ^ (1 - β) = u ^ (1 + -β) := by ring_nf
          _ = u ^ (1 : ℝ) * u ^ (-β) := Real.rpow_add hu_pos 1 (-β)
          _ = u * u ^ (-β) := by rw [Real.rpow_one]
      have hinv : u ^ (-β) ≤ (r / 2) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hu_lo (by linarith)
      have hr2 : (r / 2) ^ (-β) = 2 ^ β * r ^ (-β) := by
        rw [div_eq_mul_inv, Real.mul_rpow hr.le (by positivity), Real.inv_rpow zero_le_two,
          ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
      have hrpow : r * r ^ (-β) = r ^ (1 - β) := by
        calc r * r ^ (-β) = r ^ (1 : ℝ) * r ^ (-β) := by rw [Real.rpow_one]
          _ = r ^ (1 + -β) := (Real.rpow_add hr 1 (-β)).symm
          _ = r ^ (1 - β) := by ring_nf
      calc u ^ (1 - β) = u * u ^ (-β) := hpow
        _ ≤ ((3 / 2) * r) * (2 ^ β * r ^ (-β)) :=
            mul_le_mul hu_hi (hinv.trans_eq hr2) (Real.rpow_nonneg hu_pos.le _) (by positivity)
        _ = (3 / 2) * 2 ^ β * (r * r ^ (-β)) := by ring
        _ = (3 / 2) * 2 ^ β * r ^ (1 - β) := by rw [hrpow]
    have hint_le : ∫ u in |a - r|..(a + r), u ^ (1 - β) ≤
        2 * a * ((3 / 2) * 2 ^ β * r ^ (1 - β)) := by
      calc ∫ u in |a - r|..(a + r), u ^ (1 - β)
          ≤ ∫ _ in |a - r|..(a + r), (3 / 2) * 2 ^ β * r ^ (1 - β) :=
            intervalIntegral.integral_mono_on hle hInt intervalIntegrable_const hpt
        _ = (a + r - |a - r|) * ((3 / 2) * 2 ^ β * r ^ (1 - β)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ = 2 * a * ((3 / 2) * 2 ^ β * r ^ (1 - β)) := by rw [hwidth]
    have hconst : (3 / 2) * (2 : ℝ) ^ β ≤ 5 / (2 - β) := by
      have h2le : (2 : ℝ) ^ β * (2 - β) ≤ 10 / 3 := by
        have hre : (2 : ℝ) ^ β = Real.exp (β * Real.log 2) := by
          rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
        rcases le_or_gt β 1 with hβ1 | hβ1
        · have hcvx := (convexOn_exp).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
            (sub_nonneg.mpr hβ1) hβ0.le (by ring : (1 - β) + β = 1)
          simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero,
            Real.exp_log zero_lt_two] at hcvx
          have : (2 : ℝ) ^ β ≤ 1 + β := by rw [hre]; linarith
          nlinarith
        · have hcvx := (convexOn_exp).2 (Set.mem_univ (Real.log 2))
            (Set.mem_univ (2 * Real.log 2))
            (sub_nonneg.mpr hβ2.le) (sub_nonneg.mpr hβ1.le)
            (by ring : (2 - β) + (β - 1) = 1)
          have hcomb : (2 - β) • Real.log 2 + (β - 1) • (2 * Real.log 2) = β * Real.log 2 := by
            simp only [smul_eq_mul]; ring
          have hexp2 : Real.exp (2 * Real.log 2) = 4 := by
            rw [mul_comm, Real.exp_mul, Real.exp_log zero_lt_two]; norm_num
          rw [hcomb, smul_eq_mul, smul_eq_mul, Real.exp_log zero_lt_two, hexp2] at hcvx
          have : (2 : ℝ) ^ β ≤ 2 * β := by rw [hre]; linarith
          nlinarith
      rw [le_div_iff₀ h2β]; linarith
    calc (1 / (2 * a)) * ∫ u in |a - r|..(a + r), u ^ (1 - β)
        ≤ (1 / (2 * a)) * (2 * a * ((3 / 2) * 2 ^ β * r ^ (1 - β))) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ((3 / 2) * 2 ^ β) * r ^ (1 - β) := by field_simp [ha.ne']
      _ ≤ (5 / (2 - β)) * r ^ (1 - β) :=
          mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hr.le _)
  · rcases le_or_gt a r with ha2 | ha2
    · have hint_eq : ∫ u in |a - r|..(a + r), u ^ (1 - β) ≤ (2 * r) ^ (2 - β) / (2 - β) := by
        rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 1 - β))]
        have hexp : 1 - β + 1 = 2 - β := by ring
        rw [hexp]
        have hup : (a + r) ^ (2 - β) ≤ (2 * r) ^ (2 - β) :=
          Real.rpow_le_rpow (by linarith) (by linarith) h2β.le
        have hnn : 0 ≤ |a - r| ^ (2 - β) := Real.rpow_nonneg (abs_nonneg _) _
        exact div_le_div_of_nonneg_right (by linarith) h2β.le
      have hinv : 1 / (2 * a) ≤ 1 / r :=
        one_div_le_one_div_of_le hr (by linarith)
      have h2pow : (2 : ℝ) ^ (2 - β) ≤ 5 := by
        have hle4 : (2 : ℝ) ^ (2 - β) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        linarith
      have hsplit : (1 / r) * ((2 * r) ^ (2 - β) / (2 - β)) =
          ((2 : ℝ) ^ (2 - β) / (2 - β)) * r ^ (1 - β) := by
        rw [Real.mul_rpow zero_le_two hr.le]
        have hrpow : r⁻¹ * r ^ (2 - β) = r ^ (1 - β) := by
          rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]; congr 1; ring
        calc (1 / r) * (2 ^ (2 - β) * r ^ (2 - β) / (2 - β))
            = (2 ^ (2 - β) / (2 - β)) * (r⁻¹ * r ^ (2 - β)) := by ring
          _ = (2 ^ (2 - β) / (2 - β)) * r ^ (1 - β) := by rw [hrpow]
      calc (1 / (2 * a)) * ∫ u in |a - r|..(a + r), u ^ (1 - β)
          ≤ (1 / r) * ((2 * r) ^ (2 - β) / (2 - β)) :=
            mul_le_mul hinv hint_eq (intervalIntegral.integral_nonneg hle fun u hu ↦
              Real.rpow_nonneg ((abs_nonneg _).trans hu.1) _) (by positivity)
        _ = ((2 : ℝ) ^ (2 - β) / (2 - β)) * r ^ (1 - β) := hsplit
        _ ≤ (5 / (2 - β)) * r ^ (1 - β) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2pow h2β.le)
              (Real.rpow_nonneg hr.le _)
    · rcases le_or_gt a (2 * r) with ha3 | ha3
      · have hint_eq : ∫ u in |a - r|..(a + r), u ^ (1 - β) ≤ (3 * r) ^ (2 - β) / (2 - β) := by
          rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 1 - β))]
          have hexp : 1 - β + 1 = 2 - β := by ring
          rw [hexp]
          refine div_le_div_of_nonneg_right ?_ h2β.le
          have hup : (a + r) ^ (2 - β) ≤ (3 * r) ^ (2 - β) :=
            Real.rpow_le_rpow (by linarith) (by linarith) h2β.le
          linarith [Real.rpow_nonneg (abs_nonneg (a - r)) (2 - β)]
        have hinv : 1 / (2 * a) ≤ 1 / (2 * r) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have h3pow : (3 : ℝ) ^ (2 - β) / 2 ≤ 5 := by
          have hle9 : (3 : ℝ) ^ (2 - β) ≤ (3 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have : (3 : ℝ) ^ (2 : ℝ) = 9 := by norm_num
          linarith
        have hsplit : (1 / (2 * r)) * ((3 * r) ^ (2 - β) / (2 - β)) =
            (((3 : ℝ) ^ (2 - β) / 2) / (2 - β)) * r ^ (1 - β) := by
          rw [Real.mul_rpow (by norm_num) hr.le]
          have hrpow : r⁻¹ * r ^ (2 - β) = r ^ (1 - β) := by
            rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]; congr 1; ring
          calc (1 / (2 * r)) * ((3 : ℝ) ^ (2 - β) * r ^ (2 - β) / (2 - β))
              = (((3 : ℝ) ^ (2 - β) / 2) / (2 - β)) * (r⁻¹ * r ^ (2 - β)) := by ring
            _ = (((3 : ℝ) ^ (2 - β) / 2) / (2 - β)) * r ^ (1 - β) := by rw [hrpow]
        calc (1 / (2 * a)) * ∫ u in |a - r|..(a + r), u ^ (1 - β)
            ≤ (1 / (2 * r)) * ((3 * r) ^ (2 - β) / (2 - β)) :=
              mul_le_mul hinv hint_eq (intervalIntegral.integral_nonneg hle fun u hu ↦
                Real.rpow_nonneg ((abs_nonneg _).trans hu.1) _) (by positivity)
          _ = (((3 : ℝ) ^ (2 - β) / 2) / (2 - β)) * r ^ (1 - β) := hsplit
          _ ≤ (5 / (2 - β)) * r ^ (1 - β) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h3pow h2β.le)
                (Real.rpow_nonneg hr.le _)
      · have hlow : a / 2 ≤ |a - r| := by rw [abs_of_nonneg (by linarith)]; linarith
        have hhigh : a + r ≤ (3 / 2) * a := by linarith
        have hwidth : a + r - |a - r| = 2 * r := by rw [abs_of_nonneg (by linarith)]; ring
        have hpt : ∀ u ∈ Set.Icc |a - r| (a + r),
            u ^ (1 - β) ≤ (3 / 2) * a * r ^ (-β) := fun u hu ↦ by
          have hu_lo : r ≤ u := (by linarith : r ≤ a / 2).trans (hlow.trans hu.1)
          have hu_pos : 0 < u := hr.trans_le hu_lo
          have hu_hi : u ≤ (3 / 2) * a := hu.2.trans hhigh
          have hpow : u ^ (1 - β) = u * u ^ (-β) := by
            calc u ^ (1 - β) = u ^ (1 + -β) := by ring_nf
              _ = u ^ (1 : ℝ) * u ^ (-β) := Real.rpow_add hu_pos 1 (-β)
              _ = u * u ^ (-β) := by rw [Real.rpow_one]
          rw [hpow]
          exact mul_le_mul hu_hi (Real.rpow_le_rpow_of_nonpos hr hu_lo (by linarith))
            (Real.rpow_nonneg hu_pos.le _) (by positivity)
        have hint_le : ∫ u in |a - r|..(a + r), u ^ (1 - β) ≤
            2 * r * ((3 / 2) * a * r ^ (-β)) := by
          calc ∫ u in |a - r|..(a + r), u ^ (1 - β)
              ≤ ∫ _ in |a - r|..(a + r), (3 / 2) * a * r ^ (-β) :=
                intervalIntegral.integral_mono_on hle hInt intervalIntegrable_const hpt
            _ = (a + r - |a - r|) * ((3 / 2) * a * r ^ (-β)) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
            _ = 2 * r * ((3 / 2) * a * r ^ (-β)) := by rw [hwidth]
        have hrpow : r * r ^ (-β) = r ^ (1 - β) := by
          calc r * r ^ (-β) = r ^ (1 : ℝ) * r ^ (-β) := by rw [Real.rpow_one]
            _ = r ^ (1 + -β) := (Real.rpow_add hr 1 (-β)).symm
            _ = r ^ (1 - β) := by ring_nf
        have h32le : (3 / 2 : ℝ) ≤ 5 / (2 - β) := by rw [le_div_iff₀ h2β]; linarith
        calc (1 / (2 * a)) * ∫ u in |a - r|..(a + r), u ^ (1 - β)
            ≤ (1 / (2 * a)) * (2 * r * ((3 / 2) * a * r ^ (-β))) :=
              mul_le_mul_of_nonneg_left hint_le (by positivity)
          _ = (3 / 2) * (r * r ^ (-β)) := by field_simp [ha.ne']
          _ = (3 / 2) * r ^ (1 - β) := by rw [hrpow]
          _ ≤ (5 / (2 - β)) * r ^ (1 - β) :=
              mul_le_mul_of_nonneg_right h32le (Real.rpow_nonneg hr.le _)

/-- Uniform upper bound for the shifted single-sphere Riesz integral: for every `0 < β < 2`,
`r > 0`, and every shift `v : EuclideanSpace ℝ (Fin 3)`,
`∫ ξ, rieszKernel β (v - ξ) ∂(waveFundSolMeasure r) ≤ (5 / (2 - β)) * r ^ (1 - β)`. -/
theorem integral_waveFundSolMeasure_rieszKernel_sub_le {β r : ℝ}
    (hβ0 : 0 < β) (hβ2 : β < 2) (hr : 0 < r) (v : EuclideanSpace ℝ (Fin 3)) :
    ∫ ξ, rieszKernel β (v - ξ) ∂(waveFundSolMeasure r) ≤ (5 / (2 - β)) * r ^ (1 - β) := by
  by_cases hv : v = 0
  · subst hv
    rw [integral_waveFundSolMeasure_rieszKernel_zero hr]
    have h1le : (1 : ℝ) ≤ 5 / (2 - β) := by rw [le_div_iff₀ (by linarith)]; linarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1le (Real.rpow_nonneg hr.le _)
  · rw [integral_waveFundSolMeasure_rieszKernel_sub_eq_of_ne_zero hβ2 hr hv]
    exact inv_two_mul_integral_rpow_le hβ0 hβ2 (norm_pos_iff.mpr hv) hr

/-- Uniform upper bound for the shifted double-sphere Riesz integral: for every `0 < β < 2`,
`r₁, r₂ > 0`, and every shift `w : EuclideanSpace ℝ (Fin 3)`,
`∫ η, (∫ ξ, rieszKernel β (η - ξ - w) ∂(waveFundSolMeasure r₁)) ∂(waveFundSolMeasure r₂)` is
bounded above by `(5 / (2 - β)) * r₂ * r₁ ^ (1 - β)`. -/
theorem integral_waveFundSolMeasure_shifted_double_rieszKernel_le {β r₁ r₂ : ℝ}
    (hβ0 : 0 < β) (hβ2 : β < 2) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (w : EuclideanSpace ℝ (Fin 3)) :
    ∫ η, (∫ ξ, rieszKernel β (η - ξ - w) ∂(waveFundSolMeasure r₁)) ∂(waveFundSolMeasure r₂) ≤
      (5 / (2 - β)) * r₂ * r₁ ^ (1 - β) := by
  have : SigmaFinite (waveFundSolMeasure r₁) :=
    (isFiniteMeasure_waveFundSolMeasure r₁).toSigmaFinite
  have hpt : ∀ η : EuclideanSpace ℝ (Fin 3),
      ∫ ξ, rieszKernel β (η - ξ - w) ∂(waveFundSolMeasure r₁) ≤
        (5 / (2 - β)) * r₁ ^ (1 - β) := fun η ↦ by
    have hrew : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ rieszKernel β (η - ξ - w)) =
        fun ξ ↦ rieszKernel β ((η - w) - ξ) := by
      ext ξ; congr 1; abel
    rw [hrew]
    exact integral_waveFundSolMeasure_rieszKernel_sub_le hβ0 hβ2 hr₁ (η - w)
  have hmeas : Measurable fun η : EuclideanSpace ℝ (Fin 3) ↦
      ∫ ξ, rieszKernel β (η - ξ - w) ∂(waveFundSolMeasure r₁) := by
    have hjoint : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        rieszKernel β (p.1 - p.2 - w) := by
      simp only [rieszKernel_apply]; fun_prop
    exact hjoint.stronglyMeasurable.integral_prod_right'.measurable
  have hint : Integrable (fun η : EuclideanSpace ℝ (Fin 3) ↦
      ∫ ξ, rieszKernel β (η - ξ - w) ∂(waveFundSolMeasure r₁)) (waveFundSolMeasure r₂) := by
    refine Integrable.mono' (integrable_const ((5 / (2 - β)) * r₁ ^ (1 - β)))
      hmeas.aestronglyMeasurable (ae_of_all _ fun η ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ rieszKernel_nonneg _ _)]
    exact hpt η
  calc ∫ η, (∫ ξ, rieszKernel β (η - ξ - w) ∂(waveFundSolMeasure r₁)) ∂(waveFundSolMeasure r₂)
      ≤ ∫ _ : EuclideanSpace ℝ (Fin 3), ((5 / (2 - β)) * r₁ ^ (1 - β)) ∂(waveFundSolMeasure r₂) :=
        integral_mono hint (integrable_const _) hpt
    _ = (5 / (2 - β)) * r₂ * r₁ ^ (1 - β) := by
        rw [MeasureTheory.integral_const, waveFundSolMeasure_real_univ_of_nonneg hr₂.le,
          smul_eq_mul]
        ring

/-- `ℝ≥0∞`-integral bound for a shifted single-sphere Riesz kernel against
`uniformSphereMeasure`. -/
theorem lintegral_uniformSphere_rieszKernel_sub_le {β r : ℝ}
    (hβ0 : 0 < β) (hβ2 : β < 2) (hr : 0 < r) (v : EuclideanSpace ℝ (Fin 3)) :
    ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ENNReal.ofReal (rieszKernel β (v - r • (u : EuclideanSpace ℝ (Fin 3))))
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ≤
      ENNReal.ofReal ((5 / (2 - β)) * r ^ (-β)) := by
  have hmeas : Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      rieszKernel β (v - r • (u : EuclideanSpace ℝ (Fin 3))) := by
    simp only [rieszKernel_apply]; fun_prop
  have hint : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      rieszKernel β (v - r • (u : EuclideanSpace ℝ (Fin 3))))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ rieszKernel_nonneg _ _)]
    exact lintegral_uniformSphere_rieszKernel_sub_lt_top hβ2 hr v
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ rieszKernel_nonneg _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hfull := integral_waveFundSolMeasure_rieszKernel_sub_le hβ0 hβ2 hr v
  have hmeas_full : Measurable fun ξ : EuclideanSpace ℝ (Fin 3) ↦ rieszKernel β (v - ξ) := by
    simp only [rieszKernel_apply]; fun_prop
  rw [integral_waveFundSolMeasure hr.le hmeas_full.aestronglyMeasurable, smul_eq_mul] at hfull
  have hrpow : r ^ (1 - β) = r * r ^ (-β) := by
    calc r ^ (1 - β) = r ^ (1 + -β) := by ring_nf
      _ = r ^ (1 : ℝ) * r ^ (-β) := Real.rpow_add hr 1 (-β)
      _ = r * r ^ (-β) := by rw [Real.rpow_one]
  rw [hrpow] at hfull
  have hmul : r * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        rieszKernel β (v - r • (u : EuclideanSpace ℝ (Fin 3)))
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) ≤
      r * ((5 / (2 - β)) * r ^ (-β)) := by
    linarith
  exact le_of_mul_le_mul_left hmul hr

/-- `ℝ≥0∞`-integral bound for a shifted double-sphere Riesz kernel against
`uniformSphereMeasure.prod uniformSphereMeasure`. -/
theorem lintegral_doubleUniformSphere_rieszKernel_sub_le {β r : ℝ}
    (hβ0 : 0 < β) (hβ2 : β < 2) (hr : 0 < r) (c : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    ∫⁻ uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ENNReal.ofReal (rieszKernel β (c • (uv.2 : EuclideanSpace ℝ (Fin 3)) -
        r • (uv.1 : EuclideanSpace ℝ (Fin 3)) - w))
      ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) ≤
      ENNReal.ofReal ((5 / (2 - β)) * r ^ (-β)) := by
  set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  have hjoint : Measurable fun uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ENNReal.ofReal (rieszKernel β (c • (uv.2 : EuclideanSpace ℝ (Fin 3)) -
        r • (uv.1 : EuclideanSpace ℝ (Fin 3)) - w)) := by
    refine ENNReal.measurable_ofReal.comp ?_; simp only [rieszKernel_apply]; fun_prop
  rw [lintegral_prod_symm _ hjoint.aemeasurable]
  calc ∫⁻ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ENNReal.ofReal (rieszKernel β (c • (v : EuclideanSpace ℝ (Fin 3)) -
            r • (u : EuclideanSpace ℝ (Fin 3)) - w)) ∂σ ∂σ
      ≤ ∫⁻ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ENNReal.ofReal ((5 / (2 - β)) * r ^ (-β)) ∂σ := by
        refine lintegral_mono fun v ↦ ?_
        have hrew : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            ENNReal.ofReal (rieszKernel β (c • (v : EuclideanSpace ℝ (Fin 3)) -
              r • (u : EuclideanSpace ℝ (Fin 3)) - w))) =
            fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              ENNReal.ofReal (rieszKernel β ((c • (v : EuclideanSpace ℝ (Fin 3)) - w) -
                r • (u : EuclideanSpace ℝ (Fin 3)))) := by
          ext u; congr 2; abel
        rw [hrew]
        exact lintegral_uniformSphere_rieszKernel_sub_le hβ0 hβ2 hr
          (c • (v : EuclideanSpace ℝ (Fin 3)) - w)
    _ = ENNReal.ofReal ((5 / (2 - β)) * r ^ (-β)) := by
        rw [lintegral_const, measure_univ, mul_one]

end SingleAndDoubleSphereRiesz

/-! ### 2. Actual Coupled Double-Sphere Covariance Measures and Genuine Total-Mass Bounds -/

section CoupledDoubleSphereMasses

/-- Base double-sphere wave measure `dr G(t - r, dξ) G(t - r, dη)` on `(0, t) × ℝ³ × ℝ³`. -/
def waveDoubleSphereBaseMeasure (t : ℝ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  (((volume.restrict (Set.Ioo (0 : ℝ) t)).prod
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))))).withDensity
    (fun p ↦ ENNReal.ofReal ((t - p.1) ^ 2))).map
      (fun p ↦ (p.1, (t - p.1) • (p.2.1 : EuclideanSpace ℝ (Fin 3)),
        (t - p.1) • (p.2.2 : EuclideanSpace ℝ (Fin 3))))

/-- Definitional unfolding of `PaperLib.MeasureTheory.waveDoubleSphereBaseMeasure`. -/
theorem waveDoubleSphereBaseMeasure_def (t : ℝ) :
    waveDoubleSphereBaseMeasure t =
      (((volume.restrict (Set.Ioo (0 : ℝ) t)).prod
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))))).withDensity
        (fun p ↦ ENNReal.ofReal ((t - p.1) ^ 2))).map
          (fun p ↦ (p.1, (t - p.1) • (p.2.1 : EuclideanSpace ℝ (Fin 3)),
            (t - p.1) • (p.2.2 : EuclideanSpace ℝ (Fin 3)))) := by
  rw [waveDoubleSphereBaseMeasure]

private lemma measurable_waveDoubleSphereMap (t : ℝ) :
    Measurable (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (p.1, (t - p.1) • (p.2.1 : EuclideanSpace ℝ (Fin 3)),
        (t - p.1) • (p.2.2 : EuclideanSpace ℝ (Fin 3)))) :=
  measurable_fst.prodMk
    (((measurable_const.sub measurable_fst).smul
        (continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_const.sub measurable_fst).smul
        (continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_snd))))

/-- Almost everywhere under `waveDoubleSphereBaseMeasure t`, `r ∈ (0, t)` and
`‖ξ‖ = ‖η‖ = t - r`. -/
theorem ae_waveDoubleSphereBaseMeasure (t : ℝ) :
    ∀ᵐ q ∂(waveDoubleSphereBaseMeasure t),
      q.1 ∈ Set.Ioo (0 : ℝ) t ∧ ‖q.2.1‖ = t - q.1 ∧ ‖q.2.2‖ = t - q.1 := by
  rw [waveDoubleSphereBaseMeasure_def]
  set σ2 := (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
  have hmeas_set : MeasurableSet
      {q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
        q.1 ∈ Set.Ioo (0 : ℝ) t ∧ ‖q.2.1‖ = t - q.1 ∧ ‖q.2.2‖ = t - q.1} := by
    have hm1 : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
        q.1 ∈ Set.Ioo (0 : ℝ) t} := measurableSet_Ioo.preimage measurable_fst
    have hm2 : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
        ‖q.2.1‖ = t - q.1} :=
      measurableSet_eq_fun (continuous_norm.measurable.comp (measurable_fst.comp measurable_snd))
        (measurable_const.sub measurable_fst)
    have hm3 : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
        ‖q.2.2‖ = t - q.1} :=
      measurableSet_eq_fun (continuous_norm.measurable.comp (measurable_snd.comp measurable_snd))
        (measurable_const.sub measurable_fst)
    exact hm1.inter (hm2.inter hm3)
  rw [ae_map_iff (measurable_waveDoubleSphereMap t).aemeasurable hmeas_set]
  refine (ae_withDensity_iff
    (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_fst).pow_const 2))).mpr ?_
  have hae_fst : ∀ᵐ p ∂((volume.restrict (Set.Ioo (0 : ℝ) t)).prod σ2), p.1 ∈ Set.Ioo (0 : ℝ) t :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hae_fst] with p hp _
  refine ⟨hp, ?_, ?_⟩
  · have htr : 0 < t - p.1 := sub_pos.mpr hp.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htr,
      mem_sphere_zero_iff_norm.mp p.2.1.property, mul_one]
  · have htr : 0 < t - p.1 := sub_pos.mpr hp.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htr,
      mem_sphere_zero_iff_norm.mp p.2.2.property, mul_one]

/-- Actual coupled total mass of the measure `ν(dr; dξ, dη)` with density
`|((t + h - r) / (t - r)) * f(((t + h - r) / (t - r)) • η - ξ)|` against
`waveDoubleSphereBaseMeasure t`. -/
def doubleSphereNuMass (f : EuclideanSpace ℝ (Fin 3) → ℝ) (t h : ℝ) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal |((t + h - q.1) / (t - q.1)) *
      f (((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1)| ∂(waveDoubleSphereBaseMeasure t)

/-- Definitional unfolding of `PaperLib.MeasureTheory.doubleSphereNuMass`. -/
theorem doubleSphereNuMass_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (t h : ℝ) :
    doubleSphereNuMass f t h =
      ∫⁻ q, ENNReal.ofReal |((t + h - q.1) / (t - q.1)) *
        f (((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1)|
        ∂(waveDoubleSphereBaseMeasure t) := by
  rw [doubleSphereNuMass]

/-- Zero-density evaluation of `PaperLib.MeasureTheory.doubleSphereNuMass`. -/
@[simp, grind =] theorem doubleSphereNuMass_zero_density (t h : ℝ) :
    doubleSphereNuMass (fun _ ↦ 0) t h = 0 := by
  simp [doubleSphereNuMass_def]

/-- Actual coupled total mass of the measure `μ_1^h(dr; dξ, dη)` with density
`(h / (t - r)) * f(η - ξ)` against `waveDoubleSphereBaseMeasure t`. -/
def doubleSphereMu1Mass (f : EuclideanSpace ℝ (Fin 3) → ℝ) (t h : ℝ) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal ((h / (t - q.1)) * f (q.2.2 - q.2.1)) ∂(waveDoubleSphereBaseMeasure t)

/-- Definitional unfolding of `PaperLib.MeasureTheory.doubleSphereMu1Mass`. -/
theorem doubleSphereMu1Mass_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (t h : ℝ) :
    doubleSphereMu1Mass f t h =
      ∫⁻ q, ENNReal.ofReal ((h / (t - q.1)) * f (q.2.2 - q.2.1))
        ∂(waveDoubleSphereBaseMeasure t) := by
  rw [doubleSphereMu1Mass]

/-- At `h = 0`, `PaperLib.MeasureTheory.doubleSphereMu1Mass` vanishes. -/
@[simp, grind =] theorem doubleSphereMu1Mass_zero_increment (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) : doubleSphereMu1Mass f t 0 = 0 := by
  simp [doubleSphereMu1Mass_def]

/-- Actual coupled total mass of the measure `μ_2^h(dr; dξ, dη)` with density
`((t + h - r) / (t - r)) * |f(((t + h - r) / (t - r)) • η - ξ) - f(η - ξ)|` against
`waveDoubleSphereBaseMeasure t`. -/
def doubleSphereMu2Mass (f : EuclideanSpace ℝ (Fin 3) → ℝ) (t h : ℝ) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (((t + h - q.1) / (t - q.1)) *
      |f (((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1) - f (q.2.2 - q.2.1)|)
    ∂(waveDoubleSphereBaseMeasure t)

/-- Definitional unfolding of `PaperLib.MeasureTheory.doubleSphereMu2Mass`. -/
theorem doubleSphereMu2Mass_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (t h : ℝ) :
    doubleSphereMu2Mass f t h =
      ∫⁻ q, ENNReal.ofReal (((t + h - q.1) / (t - q.1)) *
        |f (((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1) - f (q.2.2 - q.2.1)|)
      ∂(waveDoubleSphereBaseMeasure t) := by
  rw [doubleSphereMu2Mass]

/-- At `h = 0`, `PaperLib.MeasureTheory.doubleSphereMu2Mass` vanishes. -/
@[simp, grind =] theorem doubleSphereMu2Mass_zero_increment (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) : doubleSphereMu2Mass f t 0 = 0 := by
  rw [doubleSphereMu2Mass_def]
  have hzero : ∀ᵐ q ∂(waveDoubleSphereBaseMeasure t),
      ENNReal.ofReal (((t + 0 - q.1) / (t - q.1)) *
        |f (((t + 0 - q.1) / (t - q.1)) • q.2.2 - q.2.1) - f (q.2.2 - q.2.1)|) = 0 := by
    filter_upwards [ae_waveDoubleSphereBaseMeasure t] with q hq
    have htr : t - q.1 ≠ 0 := (sub_pos.mpr hq.1.2).ne'
    simp [div_self htr]
  rw [lintegral_congr_ae hzero, lintegral_zero]

/-- Actual coupled spatial-shift covariance integral
`∫_0^t ∫_{S_{t-r}} ∫_{S_{t-r}} |f(η - ξ + z) - f(η - ξ)| G(t-r, dξ) G(t-r, dη) dr`
without baking any power of `‖z‖` into the definition. -/
def doubleSphereSpatialShiftMass (f : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal |f (q.2.2 - q.2.1 + z) - f (q.2.2 - q.2.1)| ∂(waveDoubleSphereBaseMeasure t)

/-- Definitional unfolding of `PaperLib.MeasureTheory.doubleSphereSpatialShiftMass`. -/
theorem doubleSphereSpatialShiftMass_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    doubleSphereSpatialShiftMass f t z =
      ∫⁻ q, ENNReal.ofReal |f (q.2.2 - q.2.1 + z) - f (q.2.2 - q.2.1)|
        ∂(waveDoubleSphereBaseMeasure t) := by
  rw [doubleSphereSpatialShiftMass]

/-- At shift `z = 0`, `PaperLib.MeasureTheory.doubleSphereSpatialShiftMass` vanishes. -/
@[simp, grind =] theorem doubleSphereSpatialShiftMass_zero_shift
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) :
    doubleSphereSpatialShiftMass f t 0 = 0 := by
  simp [doubleSphereSpatialShiftMass_def]

private lemma lintegral_waveDoubleSphereBase_weight_riesz_le {γ t : ℝ}
    (hγ0 : 0 < γ) (hγ2 : γ < 2) (ht : 0 ≤ t)
    {w_time : ℝ → ℝ} (hw_meas : Measurable w_time) (hw_nn : ∀ r ∈ Set.Ioo (0 : ℝ) t, 0 ≤ w_time r)
    (hw_int : IntervalIntegrable (fun r ↦ w_time r * (t - r) ^ (2 - γ)) volume 0 t)
    {c_scale : ℝ → ℝ} (hc_meas : Measurable c_scale) (shift : EuclideanSpace ℝ (Fin 3)) :
    ∫⁻ q, ENNReal.ofReal (w_time q.1 * rieszKernel γ (c_scale q.1 • q.2.2 - q.2.1 + shift))
      ∂(waveDoubleSphereBaseMeasure t) ≤
      ENNReal.ofReal ((5 / (2 - γ)) * ∫ r in (0 : ℝ)..t, w_time r * (t - r) ^ (2 - γ)) := by
  have h2γ : 0 < 2 - γ := by linarith
  set σ2 := (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
  have hfn_meas : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal (w_time q.1 * rieszKernel γ (c_scale q.1 • q.2.2 - q.2.1 + shift)) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul (hw_meas.comp measurable_fst) ?_)
    simp only [rieszKernel_apply]; fun_prop
  rw [waveDoubleSphereBaseMeasure_def, lintegral_map hfn_meas (measurable_waveDoubleSphereMap t)]
  have hwd := lintegral_withDensity_eq_lintegral_mul
    ((volume.restrict (Set.Ioo (0 : ℝ) t)).prod σ2)
    (f := fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ ENNReal.ofReal ((t - p.1) ^ 2))
    (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_fst).pow_const 2))
    (g := fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ENNReal.ofReal (w_time p.1 * rieszKernel γ
        (c_scale p.1 • ((t - p.1) • (p.2.2 : EuclideanSpace ℝ (Fin 3))) -
          (t - p.1) • (p.2.1 : EuclideanSpace ℝ (Fin 3)) + shift)))
    (hfn_meas.comp (measurable_waveDoubleSphereMap t))
  dsimp only [Pi.mul_apply] at hwd
  rw [hwd]
  have hprod_meas : Measurable
      (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ENNReal.ofReal ((t - p.1) ^ 2) *
          ENNReal.ofReal (w_time p.1 * rieszKernel γ
            (c_scale p.1 • ((t - p.1) • (p.2.2 : EuclideanSpace ℝ (Fin 3))) -
              (t - p.1) • (p.2.1 : EuclideanSpace ℝ (Fin 3)) + shift))) :=
    Measurable.mul
      (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_fst).pow_const 2))
      (hfn_meas.comp (measurable_waveDoubleSphereMap t))
  rw [lintegral_prod _ hprod_meas.aemeasurable]
  have hinner : ∀ r ∈ Set.Ioo (0 : ℝ) t,
      (∫⁻ uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ENNReal.ofReal ((t - r) ^ 2) *
          ENNReal.ofReal (w_time r * rieszKernel γ
            (c_scale r • ((t - r) • (uv.2 : EuclideanSpace ℝ (Fin 3))) -
              (t - r) • (uv.1 : EuclideanSpace ℝ (Fin 3)) + shift)) ∂σ2) ≤
      ENNReal.ofReal ((5 / (2 - γ)) * (w_time r * (t - r) ^ (2 - γ))) := fun r hr ↦ by
    have htr : 0 < t - r := sub_pos.mpr hr.2
    have hwnn : 0 ≤ w_time r := hw_nn r hr
    have hfactor : ∀ uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ENNReal.ofReal ((t - r) ^ 2) *
          ENNReal.ofReal (w_time r * rieszKernel γ
            (c_scale r • ((t - r) • (uv.2 : EuclideanSpace ℝ (Fin 3))) -
              (t - r) • (uv.1 : EuclideanSpace ℝ (Fin 3)) + shift)) =
        ENNReal.ofReal ((t - r) ^ 2 * w_time r) *
          ENNReal.ofReal (rieszKernel γ
            ((c_scale r * (t - r)) • (uv.2 : EuclideanSpace ℝ (Fin 3)) -
              (t - r) • (uv.1 : EuclideanSpace ℝ (Fin 3)) - (-shift))) := fun uv ↦ by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hwnn),
        mul_assoc, smul_smul, sub_neg_eq_add]
    simp_rw [hfactor]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hbd := lintegral_doubleUniformSphere_rieszKernel_sub_le hγ0 hγ2 htr
      (c_scale r * (t - r)) (-shift)
    refine (mul_le_mul_right hbd _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hwnn)]
    congr 1
    have hpow : (t - r) ^ 2 * (t - r) ^ (-γ) = (t - r) ^ (2 - γ) := by
      rw [← Real.rpow_natCast (t - r) 2, ← Real.rpow_add htr, Nat.cast_ofNat, ← sub_eq_add_neg]
    calc (t - r) ^ 2 * w_time r * (5 / (2 - γ) * (t - r) ^ (-γ))
        = (5 / (2 - γ)) * (w_time r * ((t - r) ^ 2 * (t - r) ^ (-γ))) := by ring
      _ = (5 / (2 - γ)) * (w_time r * (t - r) ^ (2 - γ)) := by rw [hpow]
  have hle_Ioo : (∫⁻ r in Set.Ioo (0 : ℝ) t,
        ∫⁻ uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ENNReal.ofReal ((t - r) ^ 2) *
            ENNReal.ofReal (w_time r * rieszKernel γ
              (c_scale r • ((t - r) • (uv.2 : EuclideanSpace ℝ (Fin 3))) -
                (t - r) • (uv.1 : EuclideanSpace ℝ (Fin 3)) + shift)) ∂σ2) ≤
      ∫⁻ r in Set.Ioo (0 : ℝ) t,
        ENNReal.ofReal ((5 / (2 - γ)) * (w_time r * (t - r) ^ (2 - γ))) :=
    setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hinner)
  refine hle_Ioo.trans ?_
  rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  have hInt : IntegrableOn (fun r : ℝ ↦ (5 / (2 - γ)) * (w_time r * (t - r) ^ (2 - γ)))
      (Set.Ioc 0 t) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hw_int).const_mul (5 / (2 - γ))
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
        ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ by
          by_cases hrt : r = t
          · subst hrt; simp [Real.zero_rpow h2γ.ne']
          · have hlt : r < t := lt_of_le_of_ne hr.2 hrt
            exact mul_nonneg (by positivity)
              (mul_nonneg (hw_nn r ⟨hr.1, hlt⟩) (Real.rpow_nonneg (sub_nonneg.mpr hr.2) _))),
      ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul]

private lemma intervalIntegrable_sub_rpow {γ t : ℝ} (hγ : -1 < γ) :
    IntervalIntegrable (fun r : ℝ ↦ (t - r) ^ γ) volume 0 t := by
  have hcomp : IntervalIntegrable (fun r : ℝ ↦ r ^ γ) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' hγ
  have hsub := (hcomp.comp_sub_left t).symm
  simpa only [sub_zero, sub_self] using hsub

private lemma integral_sub_rpow_eq {γ t : ℝ} (hγ : -1 < γ) :
    ∫ r in (0 : ℝ)..t, (t - r) ^ γ = t ^ (γ + 1) / (γ + 1) := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ γ) t (a := (0 : ℝ)) (b := t)
  simp only [sub_zero, sub_self] at hsub
  rw [hsub, integral_rpow (Or.inl hγ), Real.zero_rpow (by linarith), sub_zero]

private lemma ae_ne_endpoint (t : ℝ) : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ t :=
  compl_mem_ae_iff.mpr (measure_singleton t)

private lemma ae_invTime_mul_rpow_eq {γ t h : ℝ} (ht : 0 ≤ t) :
    (fun r : ℝ ↦ (h / (t - r)) * (t - r) ^ (2 - γ)) =ᵐ[volume.restrict (uIoc (0 : ℝ) t)]
      fun r : ℝ ↦ h * (t - r) ^ (1 - γ) := by
  rw [uIoc_of_le ht]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (ae_ne_endpoint t)] with r hr hne
  have htr : 0 < t - r := sub_pos.mpr (lt_of_le_of_ne hr.2 hne)
  have hpow : (t - r) ^ (2 - γ) / (t - r) = (t - r) ^ (1 - γ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (t - r), ← Real.rpow_add htr]; congr 1; ring
  calc (h / (t - r)) * (t - r) ^ (2 - γ) = h * ((t - r) ^ (2 - γ) / (t - r)) := by ring
    _ = h * (t - r) ^ (1 - γ) := by rw [hpow]

private lemma ae_timeRatio_mul_rpow_eq {γ t h : ℝ} (ht : 0 ≤ t) :
    (fun r : ℝ ↦ ((t + h - r) / (t - r)) * (t - r) ^ (2 - γ)) =ᵐ[volume.restrict (uIoc (0 : ℝ) t)]
      fun r : ℝ ↦ (t - r) ^ (2 - γ) + h * (t - r) ^ (1 - γ) := by
  filter_upwards [ae_invTime_mul_rpow_eq (γ := γ) (h := h) ht,
    ae_restrict_of_ae (ae_ne_endpoint t)] with r hr hne
  have htr : t - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hsplit : (t + h - r) / (t - r) = 1 + h / (t - r) := by field_simp [htr]; ring
  calc ((t + h - r) / (t - r)) * (t - r) ^ (2 - γ)
      = (t - r) ^ (2 - γ) + (h / (t - r)) * (t - r) ^ (2 - γ) := by rw [hsplit]; ring
    _ = (t - r) ^ (2 - γ) + h * (t - r) ^ (1 - γ) := by rw [hr]

private lemma intervalIntegrable_timeRatio_mul_rpow {γ t h : ℝ} (hγ2 : γ < 2) (ht : 0 ≤ t) :
    IntervalIntegrable (fun r : ℝ ↦ ((t + h - r) / (t - r)) * (t - r) ^ (2 - γ)) volume 0 t :=
  ((intervalIntegrable_sub_rpow (γ := 2 - γ) (t := t) (by linarith)).add
    ((intervalIntegrable_sub_rpow (γ := 1 - γ) (t := t) (by linarith)).const_mul h)).congr_ae
    (ae_timeRatio_mul_rpow_eq ht).symm

private lemma integral_timeRatio_mul_rpow_eq {γ t h : ℝ} (hγ2 : γ < 2) (ht : 0 ≤ t) :
    ∫ r in (0 : ℝ)..t, ((t + h - r) / (t - r)) * (t - r) ^ (2 - γ) =
      t ^ (3 - γ) / (3 - γ) + h * (t ^ (2 - γ) / (2 - γ)) := by
  have h1 := intervalIntegrable_sub_rpow (γ := 2 - γ) (t := t) (by linarith)
  have h2 := (intervalIntegrable_sub_rpow (γ := 1 - γ) (t := t) (by linarith)).const_mul h
  rw [intervalIntegral.integral_congr_ae_restrict (ae_timeRatio_mul_rpow_eq ht),
    intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    integral_sub_rpow_eq (by linarith), integral_sub_rpow_eq (by linarith)]
  have e1 : 2 - γ + 1 = 3 - γ := by ring
  have e2 : 1 - γ + 1 = 2 - γ := by ring
  rw [e1, e2]

private lemma intervalIntegrable_invTime_mul_rpow {γ t h : ℝ} (hγ2 : γ < 2) (ht : 0 ≤ t) :
    IntervalIntegrable (fun r : ℝ ↦ (h / (t - r)) * (t - r) ^ (2 - γ)) volume 0 t :=
  ((intervalIntegrable_sub_rpow (γ := 1 - γ) (t := t) (by linarith)).const_mul h).congr_ae
    (ae_invTime_mul_rpow_eq ht).symm

private lemma integral_invTime_mul_rpow_eq {γ t h : ℝ} (hγ2 : γ < 2) (ht : 0 ≤ t) :
    ∫ r in (0 : ℝ)..t, (h / (t - r)) * (t - r) ^ (2 - γ) = h * (t ^ (2 - γ) / (2 - γ)) := by
  rw [intervalIntegral.integral_congr_ae_restrict (ae_invTime_mul_rpow_eq ht),
    intervalIntegral.integral_const_mul, integral_sub_rpow_eq (by linarith)]
  have e2 : 1 - γ + 1 = 2 - γ := by ring
  rw [e2]

/-- Explicit coupled total-mass bound for `doubleSphereNuMass (spatialCovDensity φ β) t h`. -/
theorem doubleSphereNuMass_le {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {δ β t h : ℝ}
    (hφ : IsAdmissibleCovFactor φ δ) (hβ0 : 0 < β) (hβ2 : β < 2) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    doubleSphereNuMass (spatialCovDensity φ β) t h ≤
      ENNReal.ofReal (covFactorSup φ * (5 / (2 - β)) *
        (t ^ (3 - β) / (3 - β) + h * (t ^ (2 - β) / (2 - β)))) := by
  rw [doubleSphereNuMass_def]
  have hM := covFactorSup_pos hφ
  have hae : ∀ᵐ q ∂(waveDoubleSphereBaseMeasure t),
      ENNReal.ofReal |((t + h - q.1) / (t - q.1)) *
        spatialCovDensity φ β (((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1)| ≤
      ENNReal.ofReal (covFactorSup φ) *
        ENNReal.ofReal (((t + h - q.1) / (t - q.1)) *
          rieszKernel β (((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1 + 0)) := by
    filter_upwards [ae_waveDoubleSphereBaseMeasure t] with q hq
    have htr : 0 < t - q.1 := sub_pos.mpr hq.1.2
    have hrat_nn : 0 ≤ (t + h - q.1) / (t - q.1) := div_nonneg (by linarith) htr.le
    rw [← ENNReal.ofReal_mul hM.le, add_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_of_nonneg hrat_nn, spatialCovDensity_apply, abs_mul,
      abs_of_nonneg (rieszKernel_nonneg _ _)]
    calc ((t + h - q.1) / (t - q.1)) * (|φ (((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1)| *
            rieszKernel β (((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1))
        ≤ ((t + h - q.1) / (t - q.1)) * (covFactorSup φ *
            rieszKernel β (((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (abs_le_covFactorSup hφ _) (rieszKernel_nonneg _ _))
            hrat_nn
      _ = covFactorSup φ * (((t + h - q.1) / (t - q.1)) *
            rieszKernel β (((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1)) := by ring
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hbd := lintegral_waveDoubleSphereBase_weight_riesz_le hβ0 hβ2 ht
    (w_time := fun r ↦ (t + h - r) / (t - r)) (by fun_prop)
    (fun r hr ↦ div_nonneg (by linarith [hr.2]) (sub_pos.mpr hr.2).le)
    (intervalIntegrable_timeRatio_mul_rpow hβ2 ht)
    (c_scale := fun r ↦ (t + h - r) / (t - r)) (by fun_prop) (0 : EuclideanSpace ℝ (Fin 3))
  rw [integral_timeRatio_mul_rpow_eq hβ2 ht] at hbd
  refine (mul_le_mul_right hbd _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hM.le, mul_assoc]

/-- Uniform `O(1)` coupled total-mass bound for `doubleSphereNuMass (spatialCovDensity φ β) t h`
for `t, h ≥ 0`, `t + h ≤ T`. -/
theorem exists_doubleSphereNuMass_le {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {δ β T : ℝ}
    (hφ : IsAdmissibleCovFactor φ δ) (hβ0 : 0 < β) (hβ2 : β < 2) (hT : 0 < T) :
    ∃ C > 0, ∀ t ≥ 0, ∀ h ≥ 0, t + h ≤ T →
      doubleSphereNuMass (spatialCovDensity φ β) t h ≤ ENNReal.ofReal C := by
  have hM := covFactorSup_pos hφ
  have h2β : 0 < 2 - β := by linarith
  have h3β : 0 < 3 - β := by linarith
  refine ⟨covFactorSup φ * (5 / (2 - β)) *
      (T ^ (3 - β) / (3 - β) + T * (T ^ (2 - β) / (2 - β))), by positivity,
    fun t ht h hh hth ↦ ?_⟩
  refine (doubleSphereNuMass_le hφ hβ0 hβ2 ht hh).trans (ENNReal.ofReal_le_ofReal ?_)
  have htT : t ≤ T := by linarith
  have hhT : h ≤ T := by linarith
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · exact div_le_div_of_nonneg_right (Real.rpow_le_rpow ht htT h3β.le) h3β.le
  · exact mul_le_mul hhT (div_le_div_of_nonneg_right (Real.rpow_le_rpow ht htT h2β.le) h2β.le)
      (by positivity) hT.le

/-- Explicit coupled total-mass bound for `doubleSphereMu1Mass (spatialCovDensity φ β) t h`. -/
theorem doubleSphereMu1Mass_le {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {δ β t h : ℝ}
    (hφ : IsAdmissibleCovFactor φ δ) (hβ0 : 0 < β) (hβ2 : β < 2) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    doubleSphereMu1Mass (spatialCovDensity φ β) t h ≤
      ENNReal.ofReal (covFactorSup φ * (5 / (2 - β)) * (h * (t ^ (2 - β) / (2 - β)))) := by
  rw [doubleSphereMu1Mass_def]
  have hM := covFactorSup_pos hφ
  have hae : ∀ᵐ q ∂(waveDoubleSphereBaseMeasure t),
      ENNReal.ofReal ((h / (t - q.1)) * spatialCovDensity φ β (q.2.2 - q.2.1)) ≤
      ENNReal.ofReal (covFactorSup φ) *
        ENNReal.ofReal ((h / (t - q.1)) * rieszKernel β ((1 : ℝ) • q.2.2 - q.2.1 + 0)) := by
    filter_upwards [ae_waveDoubleSphereBaseMeasure t] with q hq
    have htr : 0 < t - q.1 := sub_pos.mpr hq.1.2
    have hrat_nn : 0 ≤ h / (t - q.1) := div_nonneg hh htr.le
    rw [← ENNReal.ofReal_mul hM.le, one_smul, add_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [spatialCovDensity_apply]
    have hφ_le : φ (q.2.2 - q.2.1) ≤ covFactorSup φ :=
      (le_abs_self _).trans (abs_le_covFactorSup hφ _)
    calc (h / (t - q.1)) * (φ (q.2.2 - q.2.1) * rieszKernel β (q.2.2 - q.2.1))
        ≤ (h / (t - q.1)) * (covFactorSup φ * rieszKernel β (q.2.2 - q.2.1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hφ_le (rieszKernel_nonneg _ _)) hrat_nn
      _ = covFactorSup φ * ((h / (t - q.1)) * rieszKernel β (q.2.2 - q.2.1)) := by ring
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hbd := lintegral_waveDoubleSphereBase_weight_riesz_le hβ0 hβ2 ht
    (w_time := fun r ↦ h / (t - r)) (by fun_prop)
    (fun r hr ↦ div_nonneg hh (sub_pos.mpr hr.2).le)
    (intervalIntegrable_invTime_mul_rpow hβ2 ht)
    (c_scale := fun _ ↦ (1 : ℝ)) measurable_const (0 : EuclideanSpace ℝ (Fin 3))
  rw [integral_invTime_mul_rpow_eq hβ2 ht] at hbd
  refine (mul_le_mul_right hbd _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hM.le, mul_assoc]

/-- Uniform linear `O(h)` coupled total-mass bound for `doubleSphereMu1Mass (spatialCovDensity φ β)`
on `t ∈ [0, T]`, `h ≥ 0`. -/
theorem exists_doubleSphereMu1Mass_le {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {δ β T : ℝ}
    (hφ : IsAdmissibleCovFactor φ δ) (hβ0 : 0 < β) (hβ2 : β < 2) (hT : 0 < T) :
    ∃ C > 0, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ h ≥ 0,
      doubleSphereMu1Mass (spatialCovDensity φ β) t h ≤ ENNReal.ofReal (C * h) := by
  have hM := covFactorSup_pos hφ
  have h2β : 0 < 2 - β := by linarith
  refine ⟨covFactorSup φ * (5 / (2 - β)) * (T ^ (2 - β) / (2 - β)), by positivity,
    fun t ht h hh ↦ ?_⟩
  refine (doubleSphereMu1Mass_le hφ hβ0 hβ2 ht.1 hh).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : t ^ (2 - β) / (2 - β) ≤ T ^ (2 - β) / (2 - β) :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1 ht.2 h2β.le) h2β.le
  calc covFactorSup φ * (5 / (2 - β)) * (h * (t ^ (2 - β) / (2 - β)))
      ≤ covFactorSup φ * (5 / (2 - β)) * (h * (T ^ (2 - β) / (2 - β))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hh) (by positivity)
    _ = covFactorSup φ * (5 / (2 - β)) * (T ^ (2 - β) / (2 - β)) * h := by ring

/-- Genuine coupled `O(h ^ αtilde)` total-mass bound for
`doubleSphereMu2Mass (spatialCovDensity φ β) t h` when `0 < β < 2`, `0 < αtilde < 1`,
`αtilde + β < 2`, and `t, h ≥ 0`, `t + h ≤ T`. -/
theorem exists_doubleSphereMu2Mass_le {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {δ αtilde β T : ℝ}
    (hφ : IsAdmissibleCovFactor φ δ) (hβ0 : 0 < β) (hβ2 : β < 2)
    (hα0 : 0 < αtilde) (hα1 : αtilde < 1) (hαβ : αtilde + β < 2) (hT : 0 < T) :
    ∃ C > 0, ∀ t ≥ 0, ∀ h ≥ 0, t + h ≤ T →
      doubleSphereMu2Mass (spatialCovDensity φ β) t h ≤ ENNReal.ofReal (C * h ^ αtilde) := by
  have hM := covFactorSup_pos hφ
  have hL := covFactorLipschitz_nonneg φ
  have h2β : 0 < 2 - β := by linarith
  have h3β : 0 < 3 - β := by linarith
  have h2αβ : 0 < 2 - (αtilde + β) := by linarith
  have h3αβ : 0 < 3 - (αtilde + β) := by linarith
  set C_diff : ℝ := 3 ^ αtilde + max (2 ^ αtilde) (β * 2 ^ (β + 1))
  have : 0 < C_diff := by positivity
  set A_β : ℝ := (5 / (2 - β)) * (T ^ (3 - β) / (3 - β) + T * (T ^ (2 - β) / (2 - β)))
  set A_αβ : ℝ := (5 / (2 - (αtilde + β))) *
    (T ^ (3 - (αtilde + β)) / (3 - (αtilde + β)) +
      T * (T ^ (2 - (αtilde + β)) / (2 - (αtilde + β))))
  refine ⟨covFactorLipschitz φ * T ^ (1 - αtilde) * A_β +
      2 * (covFactorSup φ * C_diff) * A_αβ, by positivity,
    fun t ht h hh hth ↦ ?_⟩
  rw [doubleSphereMu2Mass_def]
  have htT : t ≤ T := by linarith
  have hhT : h ≤ T := by linarith
  have hae : ∀ᵐ q ∂(waveDoubleSphereBaseMeasure t),
      ENNReal.ofReal (((t + h - q.1) / (t - q.1)) *
        |spatialCovDensity φ β (((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1) -
          spatialCovDensity φ β (q.2.2 - q.2.1)|) ≤
      ENNReal.ofReal (covFactorLipschitz φ * h) *
        ENNReal.ofReal (((t + h - q.1) / (t - q.1)) *
          rieszKernel β ((1 : ℝ) • q.2.2 - q.2.1 + 0)) +
      (ENNReal.ofReal (covFactorSup φ * C_diff * h ^ αtilde) *
        ENNReal.ofReal (((t + h - q.1) / (t - q.1)) *
          rieszKernel (αtilde + β) (((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1 + 0)) +
       ENNReal.ofReal (covFactorSup φ * C_diff * h ^ αtilde) *
        ENNReal.ofReal (((t + h - q.1) / (t - q.1)) *
          rieszKernel (αtilde + β) ((1 : ℝ) • q.2.2 - q.2.1 + 0))) := by
    filter_upwards [ae_waveDoubleSphereBaseMeasure t] with q hq
    have htr : 0 < t - q.1 := sub_pos.mpr hq.1.2
    have hrat_nn : 0 ≤ (t + h - q.1) / (t - q.1) := div_nonneg (by linarith) htr.le
    have h1 := abs_spatialCovDensity_rescaled_sub_le_of_bound
      (hL := abs_sub_le_covFactorLipschitz hφ) (hM := abs_le_covFactorSup hφ)
      (β := β) ((t + h - q.1) / (t - q.1)) q.2.1 q.2.2
    have hscale : |(t + h - q.1) / (t - q.1) - 1| * ‖q.2.2‖ = h := by
      have hsub : (t + h - q.1) / (t - q.1) - 1 = h / (t - q.1) := by
        field_simp [htr.ne']; ring
      rw [hsub, abs_div, abs_of_nonneg hh, abs_of_pos htr, hq.2.2, div_mul_cancel₀ _ htr.ne']
    rw [hscale] at h1
    set u : EuclideanSpace ℝ (Fin 3) := q.2.2 - q.2.1
    set z : EuclideanSpace ℝ (Fin 3) := (h / (t - q.1)) • q.2.2
    have huz : u + z = ((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1 := by
      ext i; simp only [u, z, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [htr.ne']; ring
    have hznorm : ‖z‖ = h := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg hh, abs_of_pos htr, hq.2.2,
        div_mul_cancel₀ _ htr.ne']
    have hdiff := abs_spatialDiffOp_rieszKernel_le_rpow_mul hβ0 hα0.le hα1.le u z
    rw [spatialDiffOp_apply, huz, hznorm] at hdiff
    have hpt : ((t + h - q.1) / (t - q.1)) *
        |spatialCovDensity φ β (((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1) -
          spatialCovDensity φ β (q.2.2 - q.2.1)| ≤
        (covFactorLipschitz φ * h) * (((t + h - q.1) / (t - q.1)) * rieszKernel β u) +
        ((covFactorSup φ * C_diff * h ^ αtilde) *
          (((t + h - q.1) / (t - q.1)) *
            rieszKernel (αtilde + β) (((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1)) +
         (covFactorSup φ * C_diff * h ^ αtilde) *
          (((t + h - q.1) / (t - q.1)) * rieszKernel (αtilde + β) u)) := by
      have hcomb : |spatialCovDensity φ β (((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1) -
            spatialCovDensity φ β u| ≤
          covFactorLipschitz φ * h * rieszKernel β u +
            covFactorSup φ * (C_diff * h ^ αtilde *
              (rieszKernel (αtilde + β) (((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1) +
                rieszKernel (αtilde + β) u)) :=
        h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left hdiff hM.le) _)
      have hmul := mul_le_mul_of_nonneg_left hcomb hrat_nn
      linarith
    have hnn1 : 0 ≤ covFactorLipschitz φ * h := mul_nonneg hL hh
    have hnn2 : 0 ≤ covFactorSup φ * C_diff * h ^ αtilde := by positivity
    have hnn_k1 : 0 ≤ ((t + h - q.1) / (t - q.1)) * rieszKernel β u :=
      mul_nonneg hrat_nn (rieszKernel_nonneg _ _)
    have hnn_k2 : 0 ≤ ((t + h - q.1) / (t - q.1)) *
        rieszKernel (αtilde + β) (((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1) :=
      mul_nonneg hrat_nn (rieszKernel_nonneg _ _)
    have hnn_k3 : 0 ≤ ((t + h - q.1) / (t - q.1)) * rieszKernel (αtilde + β) u :=
      mul_nonneg hrat_nn (rieszKernel_nonneg _ _)
    refine (ENNReal.ofReal_le_ofReal hpt).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg hnn1 hnn_k1)
        (add_nonneg (mul_nonneg hnn2 hnn_k2) (mul_nonneg hnn2 hnn_k3)),
      ENNReal.ofReal_add (mul_nonneg hnn2 hnn_k2) (mul_nonneg hnn2 hnn_k3),
      ENNReal.ofReal_mul hnn1, ENNReal.ofReal_mul hnn2, ENNReal.ofReal_mul hnn2,
      one_smul, add_zero, add_zero]
  refine (lintegral_mono_ae hae).trans ?_
  have hm1 : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal (covFactorLipschitz φ * h) *
        ENNReal.ofReal (((t + h - q.1) / (t - q.1)) *
          rieszKernel β ((1 : ℝ) • q.2.2 - q.2.1 + 0)) := by
    refine measurable_const.mul (ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_))
    · fun_prop
    · simp only [rieszKernel_apply]; fun_prop
  have hm2 : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal (covFactorSup φ * C_diff * h ^ αtilde) *
        ENNReal.ofReal (((t + h - q.1) / (t - q.1)) *
          rieszKernel (αtilde + β) (((t + h - q.1) / (t - q.1)) • q.2.2 - q.2.1 + 0)) := by
    refine measurable_const.mul (ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_))
    · fun_prop
    · simp only [rieszKernel_apply]; fun_prop
  rw [lintegral_add_left hm1, lintegral_add_left hm2,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hbd1 := lintegral_waveDoubleSphereBase_weight_riesz_le hβ0 hβ2 ht
    (w_time := fun r ↦ (t + h - r) / (t - r)) (by fun_prop)
    (fun r hr ↦ div_nonneg (by linarith [hr.2]) (sub_pos.mpr hr.2).le)
    (intervalIntegrable_timeRatio_mul_rpow hβ2 ht)
    (c_scale := fun _ ↦ (1 : ℝ)) measurable_const (0 : EuclideanSpace ℝ (Fin 3))
  rw [integral_timeRatio_mul_rpow_eq hβ2 ht] at hbd1
  have hbd2 := lintegral_waveDoubleSphereBase_weight_riesz_le (by linarith : 0 < αtilde + β) hαβ ht
    (w_time := fun r ↦ (t + h - r) / (t - r)) (by fun_prop)
    (fun r hr ↦ div_nonneg (by linarith [hr.2]) (sub_pos.mpr hr.2).le)
    (intervalIntegrable_timeRatio_mul_rpow hαβ ht)
    (c_scale := fun r ↦ (t + h - r) / (t - r)) (by fun_prop) (0 : EuclideanSpace ℝ (Fin 3))
  rw [integral_timeRatio_mul_rpow_eq hαβ ht] at hbd2
  have hbd3 := lintegral_waveDoubleSphereBase_weight_riesz_le (by linarith : 0 < αtilde + β) hαβ ht
    (w_time := fun r ↦ (t + h - r) / (t - r)) (by fun_prop)
    (fun r hr ↦ div_nonneg (by linarith [hr.2]) (sub_pos.mpr hr.2).le)
    (intervalIntegrable_timeRatio_mul_rpow hαβ ht)
    (c_scale := fun _ ↦ (1 : ℝ)) measurable_const (0 : EuclideanSpace ℝ (Fin 3))
  rw [integral_timeRatio_mul_rpow_eq hαβ ht] at hbd3
  have hAβ_le : (5 / (2 - β)) * (t ^ (3 - β) / (3 - β) + h * (t ^ (2 - β) / (2 - β))) ≤ A_β := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · exact div_le_div_of_nonneg_right (Real.rpow_le_rpow ht htT h3β.le) h3β.le
    · exact mul_le_mul hhT (div_le_div_of_nonneg_right (Real.rpow_le_rpow ht htT h2β.le) h2β.le)
        (by positivity) hT.le
  have hAαβ_le : (5 / (2 - (αtilde + β))) *
      (t ^ (3 - (αtilde + β)) / (3 - (αtilde + β)) +
        h * (t ^ (2 - (αtilde + β)) / (2 - (αtilde + β)))) ≤ A_αβ := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · exact div_le_div_of_nonneg_right (Real.rpow_le_rpow ht htT h3αβ.le) h3αβ.le
    · exact mul_le_mul hhT
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow ht htT h2αβ.le) h2αβ.le)
        (by positivity) hT.le
  have h1' := hbd1.trans (ENNReal.ofReal_le_ofReal hAβ_le)
  have h2' := hbd2.trans (ENNReal.ofReal_le_ofReal hAαβ_le)
  have h3' := hbd3.trans (ENNReal.ofReal_le_ofReal hAαβ_le)
  refine (add_le_add (mul_le_mul_right h1' (ENNReal.ofReal (covFactorLipschitz φ * h)))
    (add_le_add (mul_le_mul_right h2' (ENNReal.ofReal (covFactorSup φ * C_diff * h ^ αtilde)))
      (mul_le_mul_right h3' (ENNReal.ofReal (covFactorSup φ * C_diff * h ^ αtilde))))).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hL hh),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hh_pow : h ≤ T ^ (1 - αtilde) * h ^ αtilde := by
    simpa [Real.rpow_one] using rpow_le_rpow_sub_mul_rpow_of_le hh hhT hα0 hα1.le
  have hterm1 : covFactorLipschitz φ * h * A_β ≤
      covFactorLipschitz φ * T ^ (1 - αtilde) * A_β * h ^ αtilde := by
    calc covFactorLipschitz φ * h * A_β
        ≤ covFactorLipschitz φ * (T ^ (1 - αtilde) * h ^ αtilde) * A_β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_pow hL) (by positivity)
      _ = covFactorLipschitz φ * T ^ (1 - αtilde) * A_β * h ^ αtilde := by ring
  linarith

/-- Specialization of `exists_doubleSphereMu2Mass_le` to `0 < β < 2` and
`0 < αtilde < (2 - β) / 2`. -/
theorem exists_doubleSphereMu2Mass_le_of_lt_half {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {δ αtilde β T : ℝ}
    (hφ : IsAdmissibleCovFactor φ δ) (hβ0 : 0 < β) (hβ2 : β < 2) (hα0 : 0 < αtilde)
    (hα_half : αtilde < (2 - β) / 2) (hT : 0 < T) :
    ∃ C > 0, ∀ t ≥ 0, ∀ h ≥ 0, t + h ≤ T →
      doubleSphereMu2Mass (spatialCovDensity φ β) t h ≤ ENNReal.ofReal (C * h ^ αtilde) :=
  exists_doubleSphereMu2Mass_le hφ hβ0 hβ2 hα0 (by linarith) (by linarith) hT

/-- Genuine coupled spatial-shift covariance bound: for admissible `φ`, `0 < β < 2`,
`αtilde ∈ (0, 1)` with `αtilde + β < 2`, `T > 0`, and `R > 0`, there exists `C > 0` such that
`doubleSphereSpatialShiftMass (spatialCovDensity φ β) t z ≤ ENNReal.ofReal (C * ‖z‖ ^ αtilde)`
for all `t ∈ [0, T]` and `‖z‖ ≤ R`. -/
theorem exists_doubleSphereSpatialShiftMass_le {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {δ αtilde β T R : ℝ}
    (hφ : IsAdmissibleCovFactor φ δ) (hβ0 : 0 < β) (hβ2 : β < 2)
    (hα0 : 0 < αtilde) (hα1 : αtilde < 1) (hαβ : αtilde + β < 2) (hT : 0 < T) (hR : 0 < R) :
    ∃ C > 0, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : EuclideanSpace ℝ (Fin 3), ‖z‖ ≤ R →
      doubleSphereSpatialShiftMass (spatialCovDensity φ β) t z ≤
        ENNReal.ofReal (C * ‖z‖ ^ αtilde) := by
  have hM := covFactorSup_pos hφ
  have hL := covFactorLipschitz_nonneg φ
  have : 0 < 2 - β := by linarith
  have h3β : 0 < 3 - β := by linarith
  have : 0 < 2 - (αtilde + β) := by linarith
  have h3αβ : 0 < 3 - (αtilde + β) := by linarith
  set C_diff : ℝ := 3 ^ αtilde + max (2 ^ αtilde) (β * 2 ^ (β + 1))
  have : 0 < C_diff := by positivity
  set B_β : ℝ := (5 / (2 - β)) * (T ^ (3 - β) / (3 - β))
  set B_αβ : ℝ := (5 / (2 - (αtilde + β))) * (T ^ (3 - (αtilde + β)) / (3 - (αtilde + β)))
  refine ⟨covFactorLipschitz φ * R ^ (1 - αtilde) * B_β +
      2 * (covFactorSup φ * C_diff) * B_αβ, by positivity,
    fun t ht z hz ↦ ?_⟩
  rw [doubleSphereSpatialShiftMass_def]
  have hae : ∀ᵐ q ∂(waveDoubleSphereBaseMeasure t),
      ENNReal.ofReal |spatialCovDensity φ β (q.2.2 - q.2.1 + z) -
          spatialCovDensity φ β (q.2.2 - q.2.1)| ≤
      ENNReal.ofReal (covFactorLipschitz φ * ‖z‖) *
        ENNReal.ofReal ((1 : ℝ) * rieszKernel β ((1 : ℝ) • q.2.2 - q.2.1 + 0)) +
      (ENNReal.ofReal (covFactorSup φ * C_diff * ‖z‖ ^ αtilde) *
        ENNReal.ofReal ((1 : ℝ) * rieszKernel (αtilde + β) ((1 : ℝ) • q.2.2 - q.2.1 + z)) +
       ENNReal.ofReal (covFactorSup φ * C_diff * ‖z‖ ^ αtilde) *
        ENNReal.ofReal ((1 : ℝ) * rieszKernel (αtilde + β) ((1 : ℝ) • q.2.2 - q.2.1 + 0))) := by
    refine ae_of_all _ fun q ↦ ?_
    set u : EuclideanSpace ℝ (Fin 3) := q.2.2 - q.2.1
    have h1 := abs_spatialCovDensity_sub_le φ β (u + z) u
    have hφ_lip : |φ (u + z) - φ u| ≤ covFactorLipschitz φ * ‖z‖ := by
      simpa [add_sub_cancel_left] using abs_sub_le_covFactorLipschitz hφ (u + z) u
    have hdiff := abs_spatialDiffOp_rieszKernel_le_rpow_mul hβ0 hα0.le hα1.le u z
    rw [spatialDiffOp_apply] at hdiff
    have hpt : |spatialCovDensity φ β (u + z) - spatialCovDensity φ β u| ≤
        (covFactorLipschitz φ * ‖z‖) * rieszKernel β u +
        ((covFactorSup φ * C_diff * ‖z‖ ^ αtilde) * rieszKernel (αtilde + β) (u + z) +
         (covFactorSup φ * C_diff * ‖z‖ ^ αtilde) * rieszKernel (αtilde + β) u) := by
      have hcomb := h1.trans (add_le_add
        (mul_le_mul_of_nonneg_right hφ_lip (rieszKernel_nonneg _ _))
        (mul_le_mul (abs_le_covFactorSup hφ _) hdiff (abs_nonneg _) hM.le))
      linarith
    have hnn1 : 0 ≤ covFactorLipschitz φ * ‖z‖ := mul_nonneg hL (norm_nonneg z)
    have hnn2 : 0 ≤ covFactorSup φ * C_diff * ‖z‖ ^ αtilde := by positivity
    have hk1 : 0 ≤ rieszKernel β u := rieszKernel_nonneg _ _
    have hk2 : 0 ≤ rieszKernel (αtilde + β) (u + z) := rieszKernel_nonneg _ _
    have hk3 : 0 ≤ rieszKernel (αtilde + β) u := rieszKernel_nonneg _ _
    refine (ENNReal.ofReal_le_ofReal hpt).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg hnn1 hk1)
        (add_nonneg (mul_nonneg hnn2 hk2) (mul_nonneg hnn2 hk3)),
      ENNReal.ofReal_add (mul_nonneg hnn2 hk2) (mul_nonneg hnn2 hk3),
      ENNReal.ofReal_mul hnn1, ENNReal.ofReal_mul hnn2, ENNReal.ofReal_mul hnn2,
      one_mul, one_mul, one_mul, one_smul, add_zero]
  refine (lintegral_mono_ae hae).trans ?_
  have hm1 : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal (covFactorLipschitz φ * ‖z‖) *
        ENNReal.ofReal ((1 : ℝ) * rieszKernel β ((1 : ℝ) • q.2.2 - q.2.1 + 0)) := by
    refine measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_const.mul ?_))
    simp only [rieszKernel_apply]; fun_prop
  have hm2 : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal (covFactorSup φ * C_diff * ‖z‖ ^ αtilde) *
        ENNReal.ofReal ((1 : ℝ) * rieszKernel (αtilde + β) ((1 : ℝ) • q.2.2 - q.2.1 + z)) := by
    refine measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_const.mul ?_))
    simp only [rieszKernel_apply]; fun_prop
  rw [lintegral_add_left hm1, lintegral_add_left hm2,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hint_const : ∀ γ : ℝ, γ < 2 →
      IntervalIntegrable (fun r : ℝ ↦ (1 : ℝ) * (t - r) ^ (2 - γ)) volume 0 t := fun γ hγ ↦ by
    simpa [one_mul] using intervalIntegrable_sub_rpow (γ := 2 - γ) (t := t) (by linarith)
  have hint_eq : ∀ γ : ℝ, γ < 2 →
      ∫ r in (0 : ℝ)..t, (1 : ℝ) * (t - r) ^ (2 - γ) = t ^ (3 - γ) / (3 - γ) := fun γ hγ ↦ by
    have h := integral_sub_rpow_eq (γ := 2 - γ) (t := t) (by linarith)
    have he : 2 - γ + 1 = 3 - γ := by ring
    simpa [one_mul, he] using h
  have hbd1 := lintegral_waveDoubleSphereBase_weight_riesz_le hβ0 hβ2 ht.1
    (w_time := fun _ ↦ (1 : ℝ)) measurable_const (fun _ _ ↦ zero_le_one)
    (hint_const β hβ2) (c_scale := fun _ ↦ (1 : ℝ)) measurable_const (0 : EuclideanSpace ℝ (Fin 3))
  rw [hint_eq β hβ2] at hbd1
  have hbd2 := lintegral_waveDoubleSphereBase_weight_riesz_le
    (by linarith : 0 < αtilde + β) hαβ ht.1
    (w_time := fun _ ↦ (1 : ℝ)) measurable_const (fun _ _ ↦ zero_le_one)
    (hint_const (αtilde + β) hαβ) (c_scale := fun _ ↦ (1 : ℝ)) measurable_const z
  rw [hint_eq (αtilde + β) hαβ] at hbd2
  have hbd3 := lintegral_waveDoubleSphereBase_weight_riesz_le
    (by linarith : 0 < αtilde + β) hαβ ht.1
    (w_time := fun _ ↦ (1 : ℝ)) measurable_const (fun _ _ ↦ zero_le_one)
    (hint_const (αtilde + β) hαβ) (c_scale := fun _ ↦ (1 : ℝ)) measurable_const
    (0 : EuclideanSpace ℝ (Fin 3))
  rw [hint_eq (αtilde + β) hαβ] at hbd3
  have hBβ_le : (5 / (2 - β)) * (t ^ (3 - β) / (3 - β)) ≤ B_β :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1 ht.2 h3β.le) h3β.le) (by positivity)
  have hBαβ_le : (5 / (2 - (αtilde + β))) * (t ^ (3 - (αtilde + β)) / (3 - (αtilde + β))) ≤ B_αβ :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1 ht.2 h3αβ.le) h3αβ.le) (by positivity)
  have h1' := hbd1.trans (ENNReal.ofReal_le_ofReal hBβ_le)
  have h2' := hbd2.trans (ENNReal.ofReal_le_ofReal hBαβ_le)
  have h3' := hbd3.trans (ENNReal.ofReal_le_ofReal hBαβ_le)
  refine (add_le_add (mul_le_mul_right h1' (ENNReal.ofReal (covFactorLipschitz φ * ‖z‖)))
    (add_le_add
      (mul_le_mul_right h2' (ENNReal.ofReal (covFactorSup φ * C_diff * ‖z‖ ^ αtilde)))
      (mul_le_mul_right h3' (ENNReal.ofReal (covFactorSup φ * C_diff * ‖z‖ ^ αtilde))))).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hL (norm_nonneg z)),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hz_pow : ‖z‖ ≤ R ^ (1 - αtilde) * ‖z‖ ^ αtilde := by
    simpa [Real.rpow_one] using rpow_le_rpow_sub_mul_rpow_of_le (norm_nonneg z) hz hα0 hα1.le
  have hterm1 : covFactorLipschitz φ * ‖z‖ * B_β ≤
      covFactorLipschitz φ * R ^ (1 - αtilde) * B_β * ‖z‖ ^ αtilde := by
    calc covFactorLipschitz φ * ‖z‖ * B_β
        ≤ covFactorLipschitz φ * (R ^ (1 - αtilde) * ‖z‖ ^ αtilde) * B_β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_pow hL) (by positivity)
      _ = covFactorLipschitz φ * R ^ (1 - αtilde) * B_β * ‖z‖ ^ αtilde := by ring
  linarith

end CoupledDoubleSphereMasses

end PaperLib.MeasureTheory
