module

public import PaperLib.Probability.Distributions.UniformSphere
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Three-Dimensional Spherical Shell Measures, Polar Integration, and Inverse Abel Transform

This module establishes the foundational measure-theoretic, geometric, and analytic machinery for
three-dimensional isotropic random flights in `EuclideanSpace ℝ (Fin 3)`, building on
`ProbabilityTheory.unitSphereUniformMeasure3` and Archimedes' theorem from
`PaperLib.Probability.Distributions.UniformSphere`.

## Main definitions

* `PaperLib.ProbabilityTheory.sphericalShellMeasure`: the pushforward of
  `ProbabilityTheory.unitSphereUniformMeasure3` onto the sphere of radius `|v * t|`.
* `PaperLib.ProbabilityTheory.radialDensity`, `PaperLib.ProbabilityTheory.symmRadialDensity`,
  `PaperLib.ProbabilityTheory.symmIsotropicDensity`: radial, symmetrized radial, and symmetrized
  isotropic densities associated with an isotropic three-dimensional profile.
* `PaperLib.ProbabilityTheory.abelProjection`: the diameter-projected (Abel) marginal density
  `2 π ∫_{|x|}^∞ ρ_I(r, t) r dr`.

## Main results

* `PaperLib.ProbabilityTheory.toSphere_volume_univ_fin3`,
  `PaperLib.ProbabilityTheory.toSphere_real_univ_fin3`: exact evaluation `4 * Real.pi` of the
  three-dimensional unit sphere surface area.
* `PaperLib.ProbabilityTheory.isProbabilityMeasure_sphericalShellMeasure`,
  `PaperLib.ProbabilityTheory.integral_sphericalShellMeasure`: probability-measure instance and
  pushforward integration formula for spherical shells.
* `PaperLib.ProbabilityTheory.measureReal_unitSphereUniformMeasure3_inner_le`,
  `PaperLib.ProbabilityTheory.measureReal_unitSphereUniformMeasure3_norm_add_smul_le`: exact
  spherical-cap measure and sharp cosine-law upper bound on shifted ball intersections.
* `PaperLib.ProbabilityTheory.integral_fin3_eq_four_pi_mul_Ioi`,
  `PaperLib.ProbabilityTheory.integral_fin3_eq_four_pi_mul_Icc`: three-dimensional Euclidean
  polar integration formulas.
* `PaperLib.ProbabilityTheory.hasDerivAt_abelProjection_pos`,
  `PaperLib.ProbabilityTheory.hasDerivAt_abelProjection_neg`,
  `PaperLib.ProbabilityTheory.abelProjection_inv_isotropic`,
  `PaperLib.ProbabilityTheory.abelProjection_inv_symmRadial`: two-sided Generalized Inverse Abel
  Transform and density recovery identities.
* `PaperLib.ProbabilityTheory.hasLaw_inner_sphericalShellMeasure`: one-dimensional uniform
  projection law of a spherical shell.

## References

* R. Barakat, *Isotropic random flights*, Journal of Physics A: Mathematical, Nuclear and General
  (1973), DOI: 10.1088/0305-4470/6/6/008.
* B. D. Hughes, *Random Walks and Random Environments*, Oxford University Press (1995),
  DOI: 10.1093/oso/9780198537885.001.0001.
* O. Kallenberg, *Foundations of Modern Probability*, Springer, Cham (2021),
  DOI: 10.1007/978-3-030-61871-1.
* A. D. Kolesnik, *Random Motions at Finite Speed in Higher Dimensions*, Journal of Statistical
  Physics (2008), DOI: 10.1007/s10955-008-9532-0.
* E. Orsingher and A. De Gregorio, *Random Flights in Higher Spaces*, Journal of Theoretical
  Probability (2007), DOI: 10.1007/s10959-007-0093-y.
* K. Pearson, *The Problem of the Random Walk*, Nature (1905), DOI: 10.1038/072294b0.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Surface Area of the 3D Euclidean Unit Sphere -/

section SurfaceArea

/-- The surface measure `(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere` of the whole
unit sphere in `EuclideanSpace ℝ (Fin 3)` equals `ENNReal.ofReal (4 * Real.pi)`. -/
theorem toSphere_volume_univ_fin3 :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ =
      ENNReal.ofReal (4 * Real.pi) := by
  rw [TauCeti.toSphere_volume_apply_univ]
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]
  congr 1
  have hgamma : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hrpow : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = (1 : ℝ) + 1 / 2 by norm_num,
      Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hgamma, hrpow]
  have hsqrt : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hsqrt]
  ring

/-- The real-valued surface area
`(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ` of the unit sphere in
`EuclideanSpace ℝ (Fin 3)` equals `4 * Real.pi`. -/
theorem toSphere_real_univ_fin3 :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ =
      4 * Real.pi := by
  rw [Measure.real_def, toSphere_volume_univ_fin3, ENNReal.toReal_ofReal (by positivity)]

end SurfaceArea

/-! ### 2. Spherical Shell Measures in 3D -/

section SphericalShell

/-- The uniform probability measure on the sphere of radius `|v * t|` in
`EuclideanSpace ℝ (Fin 3)`, defined as the pushforward of `unitSphereUniformMeasure3` under
`u ↦ (v * t) • (u : EuclideanSpace ℝ (Fin 3))`. -/
def sphericalShellMeasure (v t : ℝ) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  unitSphereUniformMeasure3.map
    (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (v * t) • (u : EuclideanSpace ℝ (Fin 3)))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphericalShellMeasure`. -/
theorem sphericalShellMeasure_def (v t : ℝ) :
    sphericalShellMeasure v t =
      unitSphereUniformMeasure3.map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          (v * t) • (u : EuclideanSpace ℝ (Fin 3))) :=
  (rfl)

/-- Evaluation of `PaperLib.ProbabilityTheory.sphericalShellMeasure` on measurable sets. -/
@[simp, grind =]
theorem sphericalShellMeasure_apply (v t : ℝ) {s : Set (EuclideanSpace ℝ (Fin 3))}
    (hs : MeasurableSet s) :
    sphericalShellMeasure v t s =
      unitSphereUniformMeasure3
        ((fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          (v * t) • (u : EuclideanSpace ℝ (Fin 3))) ⁻¹' s) :=
  Measure.map_apply (by fun_prop) hs

/-- `sphericalShellMeasure v t` is a probability measure for all `v, t : ℝ`. -/
instance isProbabilityMeasure_sphericalShellMeasure (v t : ℝ) :
    IsProbabilityMeasure (sphericalShellMeasure v t) := by
  rw [sphericalShellMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
    (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (v * t) • (u : EuclideanSpace ℝ (Fin 3)))).aemeasurable).mpr inferInstance

/-- Integration against `sphericalShellMeasure v t` pulls back to integration against
`unitSphereUniformMeasure3` along `u ↦ (v * t) • (u : EuclideanSpace ℝ (Fin 3))`. -/
theorem integral_sphericalShellMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v t : ℝ) (f : EuclideanSpace ℝ (Fin 3) → F) :
    ∫ y, f y ∂sphericalShellMeasure v t =
      ∫ u, f ((v * t) • (u : EuclideanSpace ℝ (Fin 3))) ∂unitSphereUniformMeasure3 := by
  by_cases hF : CompleteSpace F
  · have := hF
    rw [sphericalShellMeasure_def]
    rcases eq_or_ne (v * t) 0 with hvt | hvt
    · simp only [hvt, zero_smul]
      rw [Measure.map_const, measure_univ, one_smul, integral_dirac,
        integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    · have hclosed : IsClosedEmbedding
          (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            (v * t) • (u : EuclideanSpace ℝ (Fin 3))) :=
        (Homeomorph.smulOfNeZero (v * t) hvt).isClosedEmbedding.comp
          (IsClosedEmbedding.subtypeVal isClosed_sphere)
      exact hclosed.integral_map f
  · rw [integral_of_not_completeSpace hF, integral_of_not_completeSpace hF]

end SphericalShell

/-! ### 3. Spherical-Cap Measure Bounds -/

section SphericalCap

/-- Exact normalized measure of a spherical cap `{u | ⟪v, u⟫ ≤ t}` under
`unitSphereUniformMeasure3` for any unit vector `v` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem measureReal_unitSphereUniformMeasure3_inner_le
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (t : ℝ) :
    unitSphereUniformMeasure3.real
        {u | ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ ≤ t} =
      max 0 (min 1 ((t + 1) / 2)) := by
  let X : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
    fun u ↦ ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ
  have hX : pdf.IsUniform X (Set.Icc (-1 : ℝ) 1) unitSphereUniformMeasure3 := by
    rw [unitSphereUniformMeasure3_def]
    exact isUniform_inner_uniformSphereMeasure_of_finrank_eq_three (by simp) hv
  have hcdf := ((isUniform_Icc_iff_cdf_eq (by norm_num : (-1 : ℝ) < 1)).mp hX).2 t
  have hmeas : Measurable X := by fun_prop
  have hset : {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ ≤ t} = X ⁻¹' Set.Iic t := rfl
  rw [hset, Measure.real_def, ← Measure.map_apply hmeas measurableSet_Iic,
    ← Measure.real_def, ← cdf_eq_real, hcdf]
  by_cases h1 : t ≤ -1
  · rw [ite_eq_left h1, min_eq_right (by linarith), max_eq_left (by linarith)]
  · push Not at h1
    rw [ite_eq_right (not_le.mpr h1)]
    by_cases h2 : 1 ≤ t
    · rw [ite_eq_left h2, min_eq_left (by linarith), max_eq_right (by norm_num)]
    · push Not at h2
      rw [ite_eq_right (not_le.mpr h2), min_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring

/-- Sharp upper bound on the `unitSphereUniformMeasure3`-measure of the spherical cap
`{u | ‖x + a • u‖ ≤ R}` for `x ≠ 0`, `a > 0`, and `R : ℝ`. -/
theorem measureReal_unitSphereUniformMeasure3_norm_add_smul_le
    (x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ 0) {a : ℝ} (ha : 0 < a) (R : ℝ) :
    unitSphereUniformMeasure3.real
        {u | ‖x + a • (u : EuclideanSpace ℝ (Fin 3))‖ ≤ R} ≤
      max 0 (min 1 ((R ^ 2 - (‖x‖ - a) ^ 2) / (4 * a * ‖x‖))) := by
  by_cases hR : R < 0
  · have hempty : {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ‖x + a • (u : EuclideanSpace ℝ (Fin 3))‖ ≤ R} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hR.trans_le (norm_nonneg _)
    rw [hempty, measureReal_empty]
    exact le_max_left 0 _
  · push Not at hR
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let v : EuclideanSpace ℝ (Fin 3) := ‖x‖⁻¹ • x
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
    have hxv : x = ‖x‖ • v := by
      rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
    let t : ℝ := 2 * ((R ^ 2 - (‖x‖ - a) ^ 2) / (4 * a * ‖x‖)) - 1
    have hset : {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ‖x + a • (u : EuclideanSpace ℝ (Fin 3))‖ ≤ R} =
        {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ ≤ t} := by
      ext u
      simp only [Set.mem_ofPred_eq]
      have hu : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere u
      have hsq : ‖x + a • (u : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
          (‖x‖ - a) ^ 2 + 2 * a * ‖x‖ * (⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ + 1) := by
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ha.le, hu, mul_one,
          real_inner_smul_right]
        nth_rw 2 [hxv]
        rw [real_inner_smul_left]
        ring
      have h4 : 0 < 4 * a * ‖x‖ := by positivity
      rw [← sq_le_sq₀ (norm_nonneg _) hR, hsq]
      dsimp only [t]
      constructor <;> intro h
      · have h1 : (⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ + 1) / 2 ≤
            (R ^ 2 - (‖x‖ - a) ^ 2) / (4 * a * ‖x‖) := by
          rw [div_le_div_iff₀ (by norm_num) h4]
          linarith
        linarith
      · have h1 : (⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ + 1) / 2 ≤
            (R ^ 2 - (‖x‖ - a) ^ 2) / (4 * a * ‖x‖) := by linarith
        rw [div_le_div_iff₀ (by norm_num) h4] at h1
        linarith
    rw [hset, measureReal_unitSphereUniformMeasure3_inner_le hv t]
    have ht : (t + 1) / 2 = (R ^ 2 - (‖x‖ - a) ^ 2) / (4 * a * ‖x‖) := by
      dsimp only [t]; ring
    rw [ht]

end SphericalCap

/-! ### 4. 3D Euclidean Polar Integration -/

section PolarIntegration

private lemma setIntegral_Ioi_eq_intervalIntegral {a R : ℝ} (haR : a ≤ R) {g : ℝ → ℝ}
    (hg : ∀ r, R < r → g r = 0) :
    ∫ r in Set.Ioi a, g r = ∫ r in a..R, g r := by
  have hind : (Set.Ioc a R).indicator g = (Set.Ioi a).indicator g := by
    ext r
    simp only [Set.indicator, Set.mem_Ioc, Set.mem_Ioi]
    by_cases hra : a < r
    · by_cases hrR : r ≤ R
      · simp [hra, hrR]
      · have hgt : R < r := not_le.mp hrR
        simp [hra, hrR, hg r hgt]
    · simp [hra]
  rw [← integral_indicator measurableSet_Ioi, ← hind, integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le haR]

/-- Polar-coordinate integration of a radial function on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integral_fin3_eq_four_pi_mul_Ioi (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), f ‖x‖ =
      (4 * Real.pi) * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r := by
  rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3))) f]
  simp only [finrank_euclideanSpace_fin, Nat.add_one_sub_one, smul_eq_mul]
  rw [nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc]
  have h3 : (3 : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) =
      4 * Real.pi := by
    have h := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere_real_apply_univ
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat] at h
    rw [← h, toSphere_real_univ_fin3]
  rw [h3]

/-- Polar-coordinate integration of a compactly supported radial function on
`EuclideanSpace ℝ (Fin 3)` over the interval `0..R`. -/
theorem integral_fin3_eq_four_pi_mul_Icc {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hf : ∀ r, R < r → f r = 0) :
    ∫ x : EuclideanSpace ℝ (Fin 3), f ‖x‖ =
      (4 * Real.pi) * ∫ r in (0 : ℝ)..R, r ^ 2 * f r := by
  rw [integral_fin3_eq_four_pi_mul_Ioi]
  congr 1
  exact setIntegral_Ioi_eq_intervalIntegral hR fun r hr ↦ by rw [hf r hr, mul_zero]

end PolarIntegration

/-! ### 5. Radial Densities, Abel Projection, and Generalized Inverse Abel Transform -/

section AbelTransform

/-- Radial probability density `ρ_r(r, t) = 4 π r² ρ_I(r, t)` associated with an isotropic
three-dimensional density `ρ_I`. -/
def radialDensity (ρI : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  4 * Real.pi * r ^ 2 * ρI r t

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.radialDensity`. -/
theorem radialDensity_def (ρI : ℝ → ℝ → ℝ) (r t : ℝ) :
    radialDensity ρI r t = 4 * Real.pi * r ^ 2 * ρI r t :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.radialDensity`. -/
@[grind =]
theorem radialDensity_apply (ρI : ℝ → ℝ → ℝ) (r t : ℝ) :
    radialDensity ρI r t = 4 * Real.pi * r ^ 2 * ρI r t :=
  (rfl)

/-- Symmetrized radial density `(1 / 2) * ρ_r(|x|, t)` on `ℝ`. -/
def symmRadialDensity (ρr : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ρr |x| t

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.symmRadialDensity`. -/
theorem symmRadialDensity_def (ρr : ℝ → ℝ → ℝ) (x t : ℝ) :
    symmRadialDensity ρr x t = (1 / 2 : ℝ) * ρr |x| t :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.symmRadialDensity`. -/
@[grind =]
theorem symmRadialDensity_apply (ρr : ℝ → ℝ → ℝ) (x t : ℝ) :
    symmRadialDensity ρr x t = (1 / 2 : ℝ) * ρr |x| t :=
  (rfl)

/-- Evenness of `PaperLib.ProbabilityTheory.symmRadialDensity` in `x`. -/
theorem symmRadialDensity_even (ρr : ℝ → ℝ → ℝ) (x t : ℝ) :
    symmRadialDensity ρr (-x) t = symmRadialDensity ρr x t := by
  simp only [symmRadialDensity_apply, abs_neg]

/-- Evaluation of `PaperLib.ProbabilityTheory.symmRadialDensity` for nonnegative `x`. -/
theorem symmRadialDensity_eq_of_nonneg (ρr : ℝ → ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    symmRadialDensity ρr x t = (1 / 2 : ℝ) * ρr x t := by
  simp only [symmRadialDensity_apply, abs_of_nonneg hx]

/-- Evaluation of `PaperLib.ProbabilityTheory.symmRadialDensity` for negative `x`. -/
theorem symmRadialDensity_eq_of_neg (ρr : ℝ → ℝ → ℝ) {x : ℝ} (hx : x < 0) (t : ℝ) :
    symmRadialDensity ρr x t = (1 / 2 : ℝ) * ρr (-x) t := by
  simp only [symmRadialDensity_apply, abs_of_neg hx]

/-- Symmetrized isotropic density `(1 / 2) * ρ_I(|x|, t)` on `ℝ`. -/
def symmIsotropicDensity (ρI : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ρI |x| t

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.symmIsotropicDensity`. -/
theorem symmIsotropicDensity_def (ρI : ℝ → ℝ → ℝ) (x t : ℝ) :
    symmIsotropicDensity ρI x t = (1 / 2 : ℝ) * ρI |x| t :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.symmIsotropicDensity`. -/
@[grind =]
theorem symmIsotropicDensity_apply (ρI : ℝ → ℝ → ℝ) (x t : ℝ) :
    symmIsotropicDensity ρI x t = (1 / 2 : ℝ) * ρI |x| t :=
  (rfl)

/-- Evenness of `PaperLib.ProbabilityTheory.symmIsotropicDensity` in `x`. -/
theorem symmIsotropicDensity_even (ρI : ℝ → ℝ → ℝ) (x t : ℝ) :
    symmIsotropicDensity ρI (-x) t = symmIsotropicDensity ρI x t := by
  simp only [symmIsotropicDensity_apply, abs_neg]

/-- Diameter-projected (Abel) marginal density
`2 π ∫_{|x|}^∞ ρ_I(r, t) r dr` of an isotropic three-dimensional density `ρ_I`. -/
def abelProjection (ρI : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  2 * Real.pi * ∫ r in Set.Ioi |x|, ρI r t * r

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.abelProjection`. -/
theorem abelProjection_def (ρI : ℝ → ℝ → ℝ) (x t : ℝ) :
    abelProjection ρI x t = 2 * Real.pi * ∫ r in Set.Ioi |x|, ρI r t * r :=
  (rfl)

/-- Evenness of `PaperLib.ProbabilityTheory.abelProjection` in `x`. -/
@[simp]
theorem abelProjection_neg (ρI : ℝ → ℝ → ℝ) (x t : ℝ) :
    abelProjection ρI (-x) t = abelProjection ρI x t := by
  simp only [abelProjection_def, abs_neg]

/-- When `ρ_I(r, t) = 0` for `r > R` and `|x| ≤ R`, `abelProjection ρI x t` reduces to the
interval integral `2 π ∫ r in |x|..R, ρI r t * r`. -/
theorem abelProjection_eq_intervalIntegral {ρI : ℝ → ℝ → ℝ} {x t R : ℝ} (hxR : |x| ≤ R)
    (hsupp : ∀ r, R < r → ρI r t = 0) :
    abelProjection ρI x t = 2 * Real.pi * ∫ r in |x|..R, ρI r t * r := by
  rw [abelProjection_def]
  congr 1
  exact setIntegral_Ioi_eq_intervalIntegral hxR fun r hr ↦ by rw [hsupp r hr, zero_mul]

/-- **Generalized Inverse Abel Transform (positive branch)**: for `x > 0`, if `r ↦ ρI r t` is
continuous at `x`, strongly measurable near `x`, and `r ↦ ρI r t * r` is integrable on
`Set.Ioi x`, then `y ↦ abelProjection ρI y t` has derivative `-2 π ρI x t * x` at `x`. -/
theorem hasDerivAt_abelProjection_pos {ρI : ℝ → ℝ → ℝ} {x t : ℝ} (hx : 0 < x)
    (hcont : ContinuousAt (fun r ↦ ρI r t) x)
    (hmeas : StronglyMeasurableAtFilter (fun r ↦ ρI r t) (𝓝 x))
    (hint : IntegrableOn (fun r ↦ ρI r t * r) (Set.Ioi x)) :
    HasDerivAt (fun y ↦ abelProjection ρI y t) (-2 * Real.pi * (ρI x t * x)) x := by
  let g : ℝ → ℝ := fun r ↦ ρI r t * r
  have hg_cont : ContinuousAt g x := hcont.mul continuousAt_id
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 x) := by
    obtain ⟨s, hs, hfs⟩ := hmeas
    exact ⟨s, hs, hfs.mul continuous_id.aestronglyMeasurable⟩
  have hg_filt : IntegrableAtFilter g (𝓝 x) :=
    (volume.finiteAt_nhds x).integrableAtFilter_of_tendsto_ae hg_meas
      (hg_cont.mono_left inf_le_left)
  obtain ⟨U, hU_nhds, hU_int⟩ := hg_filt
  have hmem : U ∩ Set.Ioi (0 : ℝ) ∩ Set.Iio (x + 1) ∈ 𝓝 x :=
    Filter.inter_mem (Filter.inter_mem hU_nhds (isOpen_Ioi.mem_nhds hx))
      (isOpen_Iio.mem_nhds (lt_add_one x))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let a : ℝ := x - δ / 2
  let b : ℝ := x + 1
  have hax : a < x := by dsimp only [a]; linarith
  have hxb : x < b := by dsimp only [b]; linarith
  have ha_pos : 0 < a := by
    have ha_ball : a ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by dsimp only [a]; linarith)]
      dsimp only [a]; linarith
    exact (hball ha_ball).1.2
  have hIoc_ax : IntegrableOn g (Set.Ioc a x) := by
    refine hU_int.mono_set fun r hr ↦ ?_
    rw [Set.mem_Ioc] at hr
    have hr_ball : r ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]
      dsimp only [a] at hr; linarith
    exact (hball hr_ball).1.1
  have hIoc_xb : IntegrableOn g (Set.Ioc x b) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hIoc_ab : IntegrableOn g (Set.Ioc a b) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc hax.le hxb.le]
    exact hIoc_ax.union hIoc_xb
  have hIoi_b : IntegrableOn g (Set.Ioi b) :=
    hint.mono_set (Set.Ioi_subset_Ioi hxb.le)
  have heq : (fun y ↦ abelProjection ρI y t) =ᶠ[𝓝 x]
      fun y ↦ 2 * Real.pi * ((∫ r in y..b, g r) + ∫ r in Set.Ioi b, g r) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hax, hxb⟩] with y hy
    have hy_pos : 0 < y := ha_pos.trans hy.1
    rw [abelProjection_def, abs_of_pos hy_pos]
    congr 1
    have hy_Ioi : IntegrableOn g (Set.Ioi y) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hy.2.le]
      exact (hIoc_ab.mono_set (Set.Ioc_subset_Ioc hy.1.le le_rfl)).union hIoi_b
    exact (intervalIntegral.integral_interval_add_Ioi hy_Ioi hIoi_b).symm
  have hderiv_int : HasDerivAt (fun y ↦ ∫ r in y..b, g r) (-g x) x :=
    intervalIntegral.integral_hasDerivAt_left
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxb.le).mpr hIoc_xb) hg_meas hg_cont
  have hderiv_full : HasDerivAt
      (fun y ↦ 2 * Real.pi * ((∫ r in y..b, g r) + ∫ r in Set.Ioi b, g r))
      (2 * Real.pi * (-g x)) x :=
    (hderiv_int.add_const (∫ r in Set.Ioi b, g r)).const_mul (2 * Real.pi)
  refine (hderiv_full.congr_of_eventuallyEq heq).congr_deriv ?_
  dsimp only [g]
  ring

/-- **Generalized Inverse Abel Transform (negative branch)**: for `x < 0`, if `r ↦ ρI r t` is
continuous at `-x`, strongly measurable near `-x`, and `r ↦ ρI r t * r` is integrable on
`Set.Ioi (-x)`, then `y ↦ abelProjection ρI y t` has derivative `-2 π ρI (-x) t * x` at `x`. -/
theorem hasDerivAt_abelProjection_neg {ρI : ℝ → ℝ → ℝ} {x t : ℝ} (hx : x < 0)
    (hcont : ContinuousAt (fun r ↦ ρI r t) (-x))
    (hmeas : StronglyMeasurableAtFilter (fun r ↦ ρI r t) (𝓝 (-x)))
    (hint : IntegrableOn (fun r ↦ ρI r t * r) (Set.Ioi (-x))) :
    HasDerivAt (fun y ↦ abelProjection ρI y t) (-2 * Real.pi * (ρI (-x) t * x)) x := by
  have hpos := hasDerivAt_abelProjection_pos (neg_pos.mpr hx) hcont hmeas hint
  have hcomp : HasDerivAt (fun y ↦ abelProjection ρI (-y) t)
      ((-2 * Real.pi * (ρI (-x) t * (-x))) * (-1)) x :=
    hpos.comp x (hasDerivAt_neg x)
  have hfun : (fun y ↦ abelProjection ρI (-y) t) = fun y ↦ abelProjection ρI y t := by
    ext y
    exact abelProjection_neg ρI y t
  rw [hfun] at hcomp
  refine hcomp.congr_deriv ?_
  ring

private lemma deriv_abelProjection_eq {ρI : ℝ → ℝ → ℝ} {x t : ℝ} (hx : x ≠ 0)
    (hcont : ContinuousAt (fun r ↦ ρI r t) |x|)
    (hmeas : StronglyMeasurableAtFilter (fun r ↦ ρI r t) (𝓝 |x|))
    (hint : IntegrableOn (fun r ↦ ρI r t * r) (Set.Ioi |x|)) :
    deriv (fun y ↦ abelProjection ρI y t) x = -2 * Real.pi * (ρI |x| t * x) := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · rw [abs_of_neg hx_neg] at hcont hmeas hint ⊢
    exact (hasDerivAt_abelProjection_neg hx_neg hcont hmeas hint).deriv
  · rw [abs_of_pos hx_pos] at hcont hmeas hint ⊢
    exact (hasDerivAt_abelProjection_pos hx_pos hcont hmeas hint).deriv

/-- **Generalized Inverse Abel Transform (isotropic density recovery)**: for `x ≠ 0`, under local
continuity/measurability at `|x|` and tail integrability on `Set.Ioi |x|`,
`-(1 / (2 π x)) * d/dx (abelProjection ρI x t) = ρI |x| t`. -/
theorem abelProjection_inv_isotropic {ρI : ℝ → ℝ → ℝ} {x t : ℝ} (hx : x ≠ 0)
    (hcont : ContinuousAt (fun r ↦ ρI r t) |x|)
    (hmeas : StronglyMeasurableAtFilter (fun r ↦ ρI r t) (𝓝 |x|))
    (hint : IntegrableOn (fun r ↦ ρI r t * r) (Set.Ioi |x|)) :
    -(1 / (2 * Real.pi * x)) * deriv (fun y ↦ abelProjection ρI y t) x = ρI |x| t := by
  rw [deriv_abelProjection_eq hx hcont hmeas hint]
  have hpi : 2 * Real.pi * x ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx
  field_simp [hpi]

/-- **Generalized Inverse Abel Transform (symmetrized radial density recovery)**: for `x ≠ 0`,
`-x * d/dx (abelProjection ρI x t) = symmRadialDensity (radialDensity ρI) x t`. -/
theorem abelProjection_inv_symmRadial {ρI : ℝ → ℝ → ℝ} {x t : ℝ} (hx : x ≠ 0)
    (hcont : ContinuousAt (fun r ↦ ρI r t) |x|)
    (hmeas : StronglyMeasurableAtFilter (fun r ↦ ρI r t) (𝓝 |x|))
    (hint : IntegrableOn (fun r ↦ ρI r t * r) (Set.Ioi |x|)) :
    -x * deriv (fun y ↦ abelProjection ρI y t) x =
      symmRadialDensity (radialDensity ρI) x t := by
  rw [deriv_abelProjection_eq hx hcont hmeas hint, symmRadialDensity_apply, radialDensity_apply,
    sq_abs]
  ring

/-- **One-dimensional uniform projection law of a 3D spherical shell**: for `0 < v * t` and any
unit vector `e` in `EuclideanSpace ℝ (Fin 3)`, the inner-product projection `y ↦ ⟪e, y⟫_ℝ` under
`sphericalShellMeasure v t` has the uniform law
`TauCeti.Probability.uniformMeasure (-(v * t)) (v * t)`. -/
theorem hasLaw_inner_sphericalShellMeasure {v t : ℝ} (hvt : 0 < v * t)
    {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) :
    HasLaw (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪e, y⟫_ℝ)
      (TauCeti.Probability.uniformMeasure (-(v * t)) (v * t)) (sphericalShellMeasure v t) := by
  have hunif : pdf.IsUniform
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ⟪e, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ)
      (Set.Icc (-1 : ℝ) 1) unitSphereUniformMeasure3 := by
    rw [unitSphereUniformMeasure3_def]
    exact isUniform_inner_uniformSphereMeasure_of_finrank_eq_three (by simp) he
  have haff := isUniform_Icc_affine (by norm_num : (-1 : ℝ) < 1) hvt.ne' 0 hunif
  have hmin : min ((v * t) * (-1 : ℝ) + 0) ((v * t) * 1 + 0) = -(v * t) := by
    rw [min_eq_left (by linarith)]
    ring
  have hmax : max ((v * t) * (-1 : ℝ) + 0) ((v * t) * 1 + 0) = v * t := by
    rw [max_eq_right (by linarith)]
    ring
  have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (v * t) * ⟪e, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ + 0) =
      fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ⟪e, (v * t) • (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    ext u
    rw [add_zero, real_inner_smul_right]
  rw [hmin, hmax, hfun, isUniform_Icc_iff_hasLaw_uniformMeasure] at haff
  refine ⟨by fun_prop, ?_⟩
  rw [sphericalShellMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  exact haff.map_eq

end AbelTransform

end PaperLib.ProbabilityTheory
