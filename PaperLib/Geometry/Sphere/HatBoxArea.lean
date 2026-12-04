/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PaperLib.MeasureTheory.Measure.Atomless
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.CapMeasure
import PaperLib.Probability.Distributions.UniformSphere
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Spherical Surface Measure on Concentric 3D Spheres and Archimedes' Hat-Box Theorem

This module defines the canonical surface area measure
`PaperLib.MeasureTheory.sphereSurfaceMeasure3 R` on concentric spheres
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R` in `ℝ³` and proves Archimedes' hat-box theorem
together with its zonal, chordal-ball, and annular integration formulas, all proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Concentric spherical surface measure**: `PaperLib.MeasureTheory.sphereSurfaceMeasure3 R` pushes
   the unit sphere surface measure `(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere` forward
   along radial scaling `u ↦ R • u` and scales by `R ^ 2` for `R > 0` (vanishing for `R ≤ 0`). We
   prove the normalized uniform-sphere decomposition
   (`PaperLib.MeasureTheory.sphereSurfaceMeasure3_eq_smul_uniform`), total surface area `4π R²`
   (`PaperLib.MeasureTheory.sphereSurfaceMeasure3_univ`), finiteness
   (`PaperLib.MeasureTheory.isFiniteMeasure_sphereSurfaceMeasure3`), concentration on
   `Metric.sphere 0 R` (`PaperLib.MeasureTheory.ae_mem_sphere_sphereSurfaceMeasure3`), atomlessness
   (`PaperLib.MeasureTheory.isAtomless_sphereSurfaceMeasure3`), and orthogonal invariance
   (`PaperLib.MeasureTheory.sphereSurfaceMeasure3_map_linearIsometryEquiv`).
2. **Zonal integration and Archimedes' hat-box theorem**: pushing `sphereSurfaceMeasure3 R` forward
   along `x ↦ ⟪v, x⟫_ℝ` reduces Lebesgue and Bochner integrals of zonal observables to
   1-dimensional integrals (`PaperLib.MeasureTheory.lintegral_sphereSurfaceMeasure3_inner`,
   `PaperLib.MeasureTheory.integral_sphereSurfaceMeasure3_inner`). Specializing to height thresholds
   yields Archimedes' hat-box theorem: closed and open spherical caps of height `h ∈ [0, 2R]` have
   surface measure `2π R h` (`PaperLib.MeasureTheory.sphereSurfaceMeasure3_cap`,
   `PaperLib.MeasureTheory.sphereSurfaceMeasure3_openCap`), depending only on the height `h` and
   not on the axis direction (`PaperLib.MeasureTheory.sphereSurfaceMeasure3_cap_eq_of_height`).
3. **Chordal-distance caps and annular integration**: for an interior or eccentric point `u` at
   radius `‖u‖ = r₀` with `0 < r₀ < R`, the chordal ball `{x ∈ sphere 0 R | ‖x - u‖ ≤ d}` for
   `R - r₀ ≤ d ≤ R + r₀` has surface measure `π (R / r₀) (d² - (R - r₀)²)`
   (`PaperLib.MeasureTheory.sphereSurfaceMeasure3_closedBall_inter_sphere`), and integrating a
   radial function `g ‖x - u‖` over the chordal annulus `a < ‖x - u‖ ≤ b` reduces to the
   1-dimensional weighted integral `2π (R / r₀) ∫ v in a..b, g v * v`
   (`PaperLib.MeasureTheory.lintegral_sphereSurfaceMeasure3_annulus`,
   `PaperLib.MeasureTheory.setIntegral_sphereSurfaceMeasure3_annulus`).
4. **Canonical boundary evaluations**: hemisphere area `2π R²`, zero-height cap area `0`,
   full-sphere cap area `4π R²`, and degenerate radius `R = 0` nullity.

## Main definitions

* `PaperLib.MeasureTheory.sphereSurfaceMeasure3`: concentric spherical surface area measure on
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R`.

## Main results

* `PaperLib.MeasureTheory.sphereSurfaceMeasure3_def`,
  `PaperLib.MeasureTheory.sphereSurfaceMeasure3_of_nonpos`,
  `PaperLib.MeasureTheory.sphereSurfaceMeasure3_of_pos`,
  `PaperLib.MeasureTheory.sphereSurfaceMeasure3_eq_smul_uniform`,
  `PaperLib.MeasureTheory.sphereSurfaceMeasure3_univ`,
  `PaperLib.MeasureTheory.isFiniteMeasure_sphereSurfaceMeasure3`,
  `PaperLib.MeasureTheory.ae_mem_sphere_sphereSurfaceMeasure3`,
  `PaperLib.MeasureTheory.isAtomless_sphereSurfaceMeasure3`,
  `PaperLib.MeasureTheory.sphereSurfaceMeasure3_map_linearIsometryEquiv`: unfolding, uniform
  measure decomposition, total mass, finiteness, sphere concentration, atomlessness, and `O(3)`
  invariance.
* `PaperLib.MeasureTheory.lintegral_sphereSurfaceMeasure3_inner`,
  `PaperLib.MeasureTheory.integral_sphereSurfaceMeasure3_inner`: zonal Lebesgue and Bochner
  integration formulas along arbitrary vectors `v : EuclideanSpace ℝ (Fin 3)`.
* `PaperLib.MeasureTheory.sphereSurfaceMeasure3_cap`,
  `PaperLib.MeasureTheory.sphereSurfaceMeasure3_openCap`,
  `PaperLib.MeasureTheory.sphereSurfaceMeasure3_cap_eq_of_height`: Archimedes' hat-box theorem for
  closed and open caps and height invariance across unit axes.
* `PaperLib.MeasureTheory.sphereSurfaceMeasure3_closedBall_inter_sphere`,
  `PaperLib.MeasureTheory.lintegral_sphereSurfaceMeasure3_annulus`,
  `PaperLib.MeasureTheory.setIntegral_sphereSurfaceMeasure3_annulus`: chordal-distance cap area and
  eccentric spherical-shell integration formulas.
* `PaperLib.MeasureTheory.sphereSurfaceMeasure3_closedHemisphere`,
  `PaperLib.MeasureTheory.sphereSurfaceMeasure3_openHemisphere`,
  `PaperLib.MeasureTheory.sphereSurfaceMeasure3_cap_zero`,
  `PaperLib.MeasureTheory.sphereSurfaceMeasure3_cap_two_mul`,
  `PaperLib.MeasureTheory.sphereSurfaceMeasure3_zero`: canonical boundary evaluations.

## References

* M. Berger, *Geometry II*, Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-540-93816-3.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics 44, Cambridge University Press, Cambridge, 1995, ISBN 0-521-46576-1,
  doi:10.1017/cbo9780511623813.
* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Probability and Its Applications,
  Springer-Verlag, Berlin, 2008, doi:10.1007/978-3-540-78859-1.

## Tags

spherical surface measure, Archimedes hat-box theorem, spherical cap, zonal integral, Euclidean
space
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Real
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.MeasureTheory

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Concentric Spherical Surface Measure on `ℝ³` -/

section SurfaceMeasure

/-- Canonical surface area measure on the sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R`
of radius `R` centered at the origin in `ℝ³`, defined for `R > 0` by pushing forward the unit
sphere surface measure along `u ↦ R • u` and scaling by `R ^ 2`, and set to `0` for `R ≤ 0`. -/
@[expose]
def sphereSurfaceMeasure3 (R : ℝ) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  if 0 < R then
    ENNReal.ofReal (R ^ 2) •
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          R • (u : EuclideanSpace ℝ (Fin 3))))
  else 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.sphereSurfaceMeasure3`. -/
theorem sphereSurfaceMeasure3_def (R : ℝ) :
    sphereSurfaceMeasure3 R =
      if 0 < R then
        ENNReal.ofReal (R ^ 2) •
          ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map
            (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              R • (u : EuclideanSpace ℝ (Fin 3))))
      else 0 :=
  rfl

/-- For `R ≤ 0`, `PaperLib.MeasureTheory.sphereSurfaceMeasure3 R` is the zero measure. -/
@[simp]
theorem sphereSurfaceMeasure3_of_nonpos {R : ℝ} (hR : R ≤ 0) :
    sphereSurfaceMeasure3 R = 0 := by
  rw [sphereSurfaceMeasure3_def, ite_eq_right (not_lt_of_ge hR)]

/-- For `R > 0`, `PaperLib.MeasureTheory.sphereSurfaceMeasure3 R` is the `R ^ 2`-rescaled
pushforward of `(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere` under radial dilation by
`R`. -/
theorem sphereSurfaceMeasure3_of_pos {R : ℝ} (hR : 0 < R) :
    sphereSurfaceMeasure3 R =
      ENNReal.ofReal (R ^ 2) •
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map
          (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            R • (u : EuclideanSpace ℝ (Fin 3)))) := by
  rw [sphereSurfaceMeasure3_def, ite_eq_left hR]

private lemma toSphere_volume_fin3_univ :
    (volume : Measure E3).toSphere Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  congr 1
  have hG : Real.Gamma ((3 : ℝ) / 2) = (1 / 2) * √Real.pi := by
    rw [show ((3 : ℝ) / 2) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpow : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show ((3 : ℝ) / 2) = (1 : ℝ) + 1 / 2 by norm_num,
      Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsq : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Nat.cast_ofNat, hG, hpow]
  field_simp
  ring

private lemma toSphere_volume_fin3_eq_smul :
    (volume : Measure E3).toSphere =
      ENNReal.ofReal (4 * Real.pi) • TauCeti.Probability.uniformSphereMeasure E3 := by
  rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul, toSphere_volume_fin3_univ,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
    one_smul]

/-- For `R > 0`, `PaperLib.MeasureTheory.sphereSurfaceMeasure3 R` equals `4 * π * R ^ 2` times
the pushforward of `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))` under
radial dilation `u ↦ R • u`. -/
theorem sphereSurfaceMeasure3_eq_smul_uniform {R : ℝ} (hR : 0 < R) :
    sphereSurfaceMeasure3 R =
      ENNReal.ofReal (4 * Real.pi * R ^ 2) •
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
          (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            R • (u : EuclideanSpace ℝ (Fin 3)))) := by
  have hmeas : AEMeasurable (fun u : Metric.sphere (0 : E3) 1 ↦ R • (u : E3))
      (TauCeti.Probability.uniformSphereMeasure E3) := by fun_prop
  rw [sphereSurfaceMeasure3_of_pos hR, toSphere_volume_fin3_eq_smul,
    Measure.map_smul (ENNReal.ofReal (4 * Real.pi)) hmeas, smul_smul,
    ← ENNReal.ofReal_mul (sq_nonneg R)]
  congr 2
  ring

/-- The total surface measure of the sphere of radius `R > 0` in `ℝ³` is `4 * π * R ^ 2`. -/
theorem sphereSurfaceMeasure3_univ {R : ℝ} (hR : 0 < R) :
    sphereSurfaceMeasure3 R Set.univ = ENNReal.ofReal (4 * Real.pi * R ^ 2) := by
  have hmeas : Measurable (fun u : Metric.sphere (0 : E3) 1 ↦ R • (u : E3)) := by fun_prop
  rw [sphereSurfaceMeasure3_eq_smul_uniform hR, smul_apply, smul_eq_mul,
    Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]

/-- For every `R : ℝ`, `PaperLib.MeasureTheory.sphereSurfaceMeasure3 R` is a finite measure. -/
instance isFiniteMeasure_sphereSurfaceMeasure3 (R : ℝ) :
    IsFiniteMeasure (sphereSurfaceMeasure3 R) := by
  refine ⟨?_⟩
  by_cases hR : 0 < R
  · rw [sphereSurfaceMeasure3_univ hR]
    exact ENNReal.ofReal_lt_top
  · rw [sphereSurfaceMeasure3_of_nonpos (le_of_not_gt hR)]
    simp

/-- For `R > 0`, `PaperLib.MeasureTheory.sphereSurfaceMeasure3 R` is concentrated on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R`. -/
theorem ae_mem_sphere_sphereSurfaceMeasure3 {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x ∂sphereSurfaceMeasure3 R, x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
  have hmeas : AEMeasurable (fun u : Metric.sphere (0 : E3) 1 ↦ R • (u : E3))
      (volume : Measure E3).toSphere := by
    fun_prop
  rw [sphereSurfaceMeasure3_of_pos hR, ae_iff, ← Set.compl_def, smul_apply, smul_eq_mul,
    Measure.map_apply_of_aemeasurable hmeas isClosed_sphere.measurableSet.compl]
  have hzero : ((volume : Measure E3).toSphere
      ((fun u : Metric.sphere (0 : E3) 1 ↦ R • (u : E3)) ⁻¹'
        (Metric.sphere (0 : E3) R)ᶜ)) = 0 := by
    have hemp : (fun u : Metric.sphere (0 : E3) 1 ↦ R • (u : E3)) ⁻¹'
        (Metric.sphere (0 : E3) R)ᶜ = ∅ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_sphere, dist_zero_right,
        norm_smul, Real.norm_of_nonneg hR.le, norm_eq_of_mem_sphere u, mul_one,
        Set.mem_empty_iff_false, iff_false, not_not]
    rw [hemp, measure_empty]
  rw [hzero, mul_zero]

/-- For every `R : ℝ`, `PaperLib.MeasureTheory.sphereSurfaceMeasure3 R` is atomless. -/
instance isAtomless_sphereSurfaceMeasure3 (R : ℝ) :
    IsAtomless (sphereSurfaceMeasure3 R) := by
  rw [isAtomless_iff_nullSingletonClass]
  refine ⟨fun x ↦ ?_⟩
  by_cases hR : 0 < R
  · have hmeas : Measurable (fun u : Metric.sphere (0 : E3) 1 ↦ R • (u : E3)) := by fun_prop
    have hsub : ((fun u : Metric.sphere (0 : E3) 1 ↦ R • (u : E3)) ⁻¹' {x}).Subsingleton := by
      intro u₁ hu₁ u₂ hu₂
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hu₁ hu₂
      exact Subtype.ext (smul_right_injective E3 hR.ne' (hu₁.trans hu₂.symm))
    rw [sphereSurfaceMeasure3_eq_smul_uniform hR, smul_apply, smul_eq_mul,
      Measure.map_apply hmeas (measurableSet_singleton x)]
    rcases hsub.eq_empty_or_singleton with hemp | ⟨u₀, hu₀⟩
    · simp [hemp]
    · rw [hu₀, TauCeti.Probability.uniformSphereMeasure_singleton (by simp) u₀, mul_zero]
  · simp [sphereSurfaceMeasure3_of_nonpos (le_of_not_gt hR)]

/-- `PaperLib.MeasureTheory.sphereSurfaceMeasure3 R` is invariant under every linear isometric
equivalence of `ℝ³` (`O(3)` invariance). -/
theorem sphereSurfaceMeasure3_map_linearIsometryEquiv (R : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (sphereSurfaceMeasure3 R).map f = sphereSurfaceMeasure3 R := by
  by_cases hR : 0 < R
  · have hscale : Measurable (fun u : Metric.sphere (0 : E3) 1 ↦ R • (u : E3)) := by fun_prop
    have hf_meas : Measurable (f : E3 → E3) := f.continuous.measurable
    let g : Metric.sphere (0 : E3) 1 → Metric.sphere (0 : E3) 1 :=
      Subtype.map f fun x hx ↦ by simpa using hx
    have hg_meas : Measurable g := (hf_meas.comp measurable_subtype_coe).subtype_mk
    have hcomp : (f : E3 → E3) ∘ (fun u : Metric.sphere (0 : E3) 1 ↦ R • (u : E3)) =
        (fun u : Metric.sphere (0 : E3) 1 ↦ R • (u : E3)) ∘ g := by
      funext u
      exact f.map_smul R (u : E3)
    rw [sphereSurfaceMeasure3_eq_smul_uniform hR,
      Measure.map_smul (ENNReal.ofReal (4 * Real.pi * R ^ 2)) hf_meas.aemeasurable,
      Measure.map_map hf_meas hscale, hcomp, ← Measure.map_map hscale hg_meas,
      f.map_uniformSphereMeasure]
  · simp [sphereSurfaceMeasure3_of_nonpos (le_of_not_gt hR)]

end SurfaceMeasure

/-! ### 2. Zonal Integration and Archimedes' Hat-Box Theorem -/

section HatBox

private lemma map_inner_sphereSurfaceMeasure3 {R : ℝ} (hR : 0 < R) (v : E3) :
    (sphereSurfaceMeasure3 R).map (fun x : E3 ↦ ⟪v, x⟫_ℝ) =
      ENNReal.ofReal (2 * Real.pi * R ^ 2) •
        ((volume.restrict (Set.Ioo (-1 : ℝ) 1)).map (fun t : ℝ ↦ R * ‖v‖ * t)) := by
  have hmeas_scale : Measurable (fun u : Metric.sphere (0 : E3) 1 ↦ R • (u : E3)) := by
    fun_prop
  have hmeas_inner : Measurable (fun x : E3 ↦ ⟪v, x⟫_ℝ) := by fun_prop
  rw [sphereSurfaceMeasure3_eq_smul_uniform hR,
    Measure.map_smul (ENNReal.ofReal (4 * Real.pi * R ^ 2)) hmeas_inner.aemeasurable,
    Measure.map_map hmeas_inner hmeas_scale]
  by_cases hv : v = 0
  · subst hv
    have hvol : volume (Set.Ioo (-1 : ℝ) 1) = ENNReal.ofReal 2 := by
      rw [Real.volume_Ioo]
      norm_num
    have hconst : ((fun x : E3 ↦ ⟪(0 : E3), x⟫_ℝ) ∘
        fun u : Metric.sphere (0 : E3) 1 ↦ R • (u : E3)) = fun _ ↦ (0 : ℝ) := by
      ext u
      simp
    have hconst2 : (fun t : ℝ ↦ R * ‖(0 : E3)‖ * t) = fun _ ↦ (0 : ℝ) := by
      ext t
      simp
    rw [hconst, hconst2, Measure.map_const, Measure.map_const, measure_univ, one_smul,
      Measure.restrict_apply_univ, hvol, smul_smul, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  · set w : E3 := ‖v‖⁻¹ • v
    have hw_norm : ‖w‖ = 1 := norm_smul_inv_norm hv
    have hv_eq : v = ‖v‖ • w := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v).symm
    have hcomp : ((fun x : E3 ↦ ⟪v, x⟫_ℝ) ∘ fun u : Metric.sphere (0 : E3) 1 ↦ R • (u : E3)) =
        (fun t : ℝ ↦ R * ‖v‖ * t) ∘ (fun u : Metric.sphere (0 : E3) 1 ↦ ⟪w, (u : E3)⟫_ℝ) := by
      ext u
      simp only [Function.comp_apply]
      conv_lhs => rw [hv_eq]
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    have hmap_w : (TauCeti.Probability.uniformSphereMeasure E3).map
        (fun u : Metric.sphere (0 : E3) 1 ↦ ⟪w, (u : E3)⟫_ℝ) =
        TauCeti.Probability.uniformMeasure (-1) 1 :=
      map_inner_uniformSphereMeasure_of_finrank_eq_three (by simp) hw_norm
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmap_w,
      TauCeti.Probability.uniformMeasure_eq_smul,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      Measure.map_smul _ (by fun_prop : AEMeasurable (fun t : ℝ ↦ R * ‖v‖ * t) _), smul_smul]
    congr 1
    rw [show (1 : ℝ) - -1 = 2 by norm_num, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

/-- Lebesgue integral of a zonal observable `x ↦ f ⟪v, x⟫_ℝ` with respect to
`PaperLib.MeasureTheory.sphereSurfaceMeasure3 R` for `R > 0`. -/
theorem lintegral_sphereSurfaceMeasure3_inner {R : ℝ} (hR : 0 < R)
    (v : EuclideanSpace ℝ (Fin 3)) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f ⟪v, x⟫_ℝ ∂sphereSurfaceMeasure3 R =
      ENNReal.ofReal (2 * Real.pi * R ^ 2) *
        ∫⁻ t in Set.Ioo (-1 : ℝ) 1, f (R * ‖v‖ * t) := by
  have hinner : Measurable (fun x : E3 ↦ ⟪v, x⟫_ℝ) := by fun_prop
  have hlin : Measurable (fun t : ℝ ↦ R * ‖v‖ * t) := by fun_prop
  calc ∫⁻ x, f ⟪v, x⟫_ℝ ∂sphereSurfaceMeasure3 R
      = ∫⁻ y, f y ∂((sphereSurfaceMeasure3 R).map (fun x : E3 ↦ ⟪v, x⟫_ℝ)) :=
        (lintegral_map hf hinner).symm
    _ = ENNReal.ofReal (2 * Real.pi * R ^ 2) *
          ∫⁻ y, f y ∂((volume.restrict (Set.Ioo (-1 : ℝ) 1)).map
            (fun t : ℝ ↦ R * ‖v‖ * t)) := by
        rw [map_inner_sphereSurfaceMeasure3 hR v, lintegral_smul_measure]
        rfl
    _ = ENNReal.ofReal (2 * Real.pi * R ^ 2) *
          ∫⁻ t in Set.Ioo (-1 : ℝ) 1, f (R * ‖v‖ * t) := by
        rw [lintegral_map hf hlin]

/-- Bochner integral of a zonal observable `x ↦ f ⟪v, x⟫_ℝ` with respect to
`PaperLib.MeasureTheory.sphereSurfaceMeasure3 R` for `R > 0`. -/
theorem integral_sphereSurfaceMeasure3_inner {R : ℝ} (hR : 0 < R)
    (v : EuclideanSpace ℝ (Fin 3)) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f ⟪v, x⟫_ℝ ∂sphereSurfaceMeasure3 R =
      2 * Real.pi * R ^ 2 * ∫ t in (-1 : ℝ)..1, f (R * ‖v‖ * t) := by
  have hinner : AEMeasurable (fun x : E3 ↦ ⟪v, x⟫_ℝ) (sphereSurfaceMeasure3 R) := by fun_prop
  have hlin : AEMeasurable (fun t : ℝ ↦ R * ‖v‖ * t) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
    fun_prop
  calc ∫ x, f ⟪v, x⟫_ℝ ∂sphereSurfaceMeasure3 R
      = ∫ y, f y ∂((sphereSurfaceMeasure3 R).map (fun x : E3 ↦ ⟪v, x⟫_ℝ)) :=
        (integral_map hinner hf.aestronglyMeasurable).symm
    _ = (ENNReal.ofReal (2 * Real.pi * R ^ 2)).toReal •
          ∫ y, f y ∂((volume.restrict (Set.Ioo (-1 : ℝ) 1)).map
            (fun t : ℝ ↦ R * ‖v‖ * t)) := by
        rw [map_inner_sphereSurfaceMeasure3 hR v, integral_smul_measure]
    _ = 2 * Real.pi * R ^ 2 * ∫ t in Set.Ioo (-1 : ℝ) 1, f (R * ‖v‖ * t) := by
        rw [integral_map hlin hf.aestronglyMeasurable,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    _ = 2 * Real.pi * R ^ 2 * ∫ t in (-1 : ℝ)..1, f (R * ‖v‖ * t) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          intervalIntegral.integral_of_le (by norm_num)]

private lemma sphereSurfaceMeasure3_inner_eq_zero {R : ℝ} (hR : 0 < R) {v : E3}
    (hv : v ≠ 0) (c : ℝ) :
    sphereSurfaceMeasure3 R {x : E3 | ⟪x, v⟫_ℝ = c} = 0 := by
  have hset : {x : E3 | ⟪x, v⟫_ℝ = c} = (fun x : E3 ↦ ⟪v, x⟫_ℝ) ⁻¹' {c} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, real_inner_comm]
  have hmeas_inner : Measurable (fun x : E3 ↦ ⟪v, x⟫_ℝ) := by fun_prop
  have hRnorm : R * ‖v‖ ≠ 0 := mul_ne_zero hR.ne' (norm_ne_zero_iff.mpr hv)
  have hpre : (fun t : ℝ ↦ R * ‖v‖ * t) ⁻¹' {c} = {c / (R * ‖v‖)} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [mul_comm, eq_div_iff hRnorm]
  rw [hset, ← Measure.map_apply hmeas_inner (measurableSet_singleton c),
    map_inner_sphereSurfaceMeasure3 hR v, smul_apply, smul_eq_mul,
    Measure.map_apply (by fun_prop) (measurableSet_singleton c), hpre,
    Measure.restrict_apply (measurableSet_singleton _),
    measure_mono_null Set.inter_subset_left (measure_singleton _), mul_zero]

/-- **Archimedes' hat-box theorem (closed spherical cap)**: on the sphere of radius `R > 0` in
`ℝ³`, the closed spherical cap of height `h` (`0 ≤ h ≤ 2R`) in unit direction `v` has surface
measure `2 * π * R * h`. -/
theorem sphereSurfaceMeasure3_cap {R : ℝ} (hR : 0 < R) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ = 1) {h : ℝ} (hh0 : 0 ≤ h) (hh2 : h ≤ 2 * R) :
    sphereSurfaceMeasure3 R
        {x | x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R ∧ R - h ≤ ⟪x, v⟫_ℝ} =
      ENNReal.ofReal (2 * Real.pi * R * h) := by
  have hae : ({x | x ∈ Metric.sphere (0 : E3) R ∧ R - h ≤ ⟪x, v⟫_ℝ} : Set E3)
      =ᵐ[sphereSurfaceMeasure3 R] {x | R - h ≤ ⟪v, x⟫_ℝ} := by
    filter_upwards [ae_mem_sphere_sphereSurfaceMeasure3 hR] with x hx
    simp only [real_inner_comm x v]
    exact and_iff_right hx
  have hmeas_set : MeasurableSet {x : E3 | R - h ≤ ⟪v, x⟫_ℝ} :=
    (isClosed_le continuous_const (continuous_const.inner continuous_id)).measurableSet
  have hIci_meas : Measurable ((Set.Ici (R - h)).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator measurableSet_Ici
  have hind : (fun x : E3 ↦ ({x : E3 | R - h ≤ ⟪v, x⟫_ℝ}).indicator (1 : E3 → ℝ≥0∞) x) =
      fun x : E3 ↦ (Set.Ici (R - h)).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) ⟪v, x⟫_ℝ := by
    ext x
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ici, Pi.one_apply]
  rw [measure_congr hae, ← lintegral_indicator_one hmeas_set, hind,
    lintegral_sphereSurfaceMeasure3_inner hR v hIci_meas, hv, mul_one]
  set c : ℝ := 1 - h / R
  have hc1 : -1 ≤ c := by
    dsimp [c]
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    exact (div_le_iff₀ hR).mpr (by linarith)
  have hRc : R * c = R - h := by
    dsimp [c]
    field_simp [hR.ne']
  have hcongr : ∫⁻ t in Set.Ioo (-1 : ℝ) 1,
        (Set.Ici (R - h)).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (R * t) =
      ∫⁻ t in Set.Ioo (-1 : ℝ) 1, (Set.Ico c 1).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) t := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hiff : R - h ≤ R * t ↔ c ≤ t := by
      rw [← hRc, mul_le_mul_iff_right₀ hR]
    by_cases hlt : R - h ≤ R * t
    · have hct : t ∈ Set.Ico c 1 := ⟨hiff.mp hlt, ht.2⟩
      simp [hlt, hct]
    · have hct : t ∉ Set.Ico c 1 := fun hmem ↦ hlt (hiff.mpr hmem.1)
      simp [hlt, hct]
  have hvol_eq : volume (Set.Ico c 1 ∩ Set.Ioo (-1 : ℝ) 1) = ENNReal.ofReal (h / R) := by
    have hsub1 : Set.Ioo c 1 ⊆ Set.Ico c 1 ∩ Set.Ioo (-1 : ℝ) 1 := fun t ht ↦
      ⟨⟨ht.1.le, ht.2⟩, ⟨hc1.trans_lt ht.1, ht.2⟩⟩
    have hsub2 : Set.Ico c 1 ∩ Set.Ioo (-1 : ℝ) 1 ⊆ Set.Ico c 1 := Set.inter_subset_left
    have h1c : 1 - c = h / R := by dsimp [c]; ring
    refine le_antisymm ?_ ?_
    · exact (measure_mono hsub2).trans_eq (by rw [Real.volume_Ico, h1c])
    · exact (by rw [Real.volume_Ioo, h1c] :
        ENNReal.ofReal (h / R) = volume (Set.Ioo c 1)).trans_le (measure_mono hsub1)
  rw [hcongr, lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    setLIntegral_one, hvol_eq, ← ENNReal.ofReal_mul' (div_nonneg hh0 hR.le)]
  congr 1
  have hR0 : R ≠ 0 := hR.ne'
  field_simp

/-- **Archimedes' hat-box theorem (open spherical cap)**: on the sphere of radius `R > 0` in `ℝ³`,
the open spherical cap of height `h` (`0 ≤ h ≤ 2R`) in unit direction `v` has surface measure
`2 * π * R * h`. -/
theorem sphereSurfaceMeasure3_openCap {R : ℝ} (hR : 0 < R) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ = 1) {h : ℝ} (hh0 : 0 ≤ h) (hh2 : h ≤ 2 * R) :
    sphereSurfaceMeasure3 R
        {x | x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R ∧ R - h < ⟪x, v⟫_ℝ} =
      ENNReal.ofReal (2 * Real.pi * R * h) := by
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (hv ▸ one_ne_zero)
  have hunion : {x : E3 | x ∈ Metric.sphere (0 : E3) R ∧ R - h ≤ ⟪x, v⟫_ℝ} =
      {x : E3 | x ∈ Metric.sphere (0 : E3) R ∧ R - h < ⟪x, v⟫_ℝ} ∪
        {x : E3 | x ∈ Metric.sphere (0 : E3) R ∧ ⟪x, v⟫_ℝ = R - h} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun ⟨hx, hle⟩ ↦ (lt_or_eq_of_le hle).elim (fun hlt ↦ Or.inl ⟨hx, hlt⟩)
        (fun heq ↦ Or.inr ⟨hx, heq.symm⟩),
      fun h ↦ h.elim (fun ⟨hx, hlt⟩ ↦ ⟨hx, hlt.le⟩) (fun ⟨hx, heq⟩ ↦ ⟨hx, heq.ge⟩)⟩
  have hdisj : Disjoint {x : E3 | x ∈ Metric.sphere (0 : E3) R ∧ R - h < ⟪x, v⟫_ℝ}
      {x : E3 | x ∈ Metric.sphere (0 : E3) R ∧ ⟪x, v⟫_ℝ = R - h} :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.ne' hx₂.2
  have hslice_meas : MeasurableSet {x : E3 | x ∈ Metric.sphere (0 : E3) R ∧ ⟪x, v⟫_ℝ = R - h} :=
    isClosed_sphere.measurableSet.inter
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hslice_null : sphereSurfaceMeasure3 R
      {x : E3 | x ∈ Metric.sphere (0 : E3) R ∧ ⟪x, v⟫_ℝ = R - h} = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) (sphereSurfaceMeasure3_inner_eq_zero hR hv_ne (R - h))
  rw [← add_zero (sphereSurfaceMeasure3 R _), ← hslice_null,
    ← measure_union hdisj hslice_meas, ← hunion]
  exact sphereSurfaceMeasure3_cap hR hv hh0 hh2

/-- **Hat-box invariance**: on a sphere of radius `R > 0` in `ℝ³`, spherical caps of equal height
`h` (`0 ≤ h ≤ 2R`) have identical surface measure regardless of the unit axis direction. -/
theorem sphereSurfaceMeasure3_cap_eq_of_height {R : ℝ} (hR : 0 < R)
    {v₁ v₂ : EuclideanSpace ℝ (Fin 3)} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    {h : ℝ} (hh0 : 0 ≤ h) (hh2 : h ≤ 2 * R) :
    sphereSurfaceMeasure3 R
        {x | x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R ∧ R - h ≤ ⟪x, v₁⟫_ℝ} =
      sphereSurfaceMeasure3 R
        {x | x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R ∧ R - h ≤ ⟪x, v₂⟫_ℝ} := by
  rw [sphereSurfaceMeasure3_cap hR hv₁ hh0 hh2, sphereSurfaceMeasure3_cap hR hv₂ hh0 hh2]

end HatBox

/-! ### 3. Chordal-Distance Cap Area and Eccentric Annular Integration -/

section ChordalAnnulus

/-- **Chordal-distance spherical cap area**: for `0 < r₀ < R` and `‖u‖ = r₀`, the intersection of
the closed chordal ball `Metric.closedBall u d` (`R - r₀ ≤ d ≤ R + r₀`) with
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R` has surface measure
`π * (R / r₀) * (d ^ 2 - (R - r₀) ^ 2)`. -/
theorem sphereSurfaceMeasure3_closedBall_inter_sphere {r₀ R d : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = r₀)
    (hd1 : R - r₀ ≤ d) (hd2 : d ≤ R + r₀) :
    sphereSurfaceMeasure3 R
        {x | x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R ∧ ‖x - u‖ ≤ d} =
      ENNReal.ofReal (Real.pi * (R / r₀) * (d ^ 2 - (R - r₀) ^ 2)) := by
  have hR_pos : 0 < R := hr₀.trans hR
  have hd_nonneg : 0 ≤ d := by linarith
  let v : E3 := r₀⁻¹ • u
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le), hu, inv_mul_cancel₀ hr₀.ne']
  have huv : u = r₀ • v := (smul_inv_smul₀ hr₀.ne' u).symm
  let h : ℝ := (d ^ 2 - (R - r₀) ^ 2) / (2 * r₀)
  have hh0 : 0 ≤ h := by
    have hsq : (R - r₀) ^ 2 ≤ d ^ 2 := sq_le_sq' (by linarith) hd1
    exact div_nonneg (sub_nonneg.mpr hsq) (by positivity)
  have hh2 : h ≤ 2 * R := by
    have hsq : d ^ 2 ≤ (R + r₀) ^ 2 := sq_le_sq' (by linarith) hd2
    dsimp [h]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hset : {x : E3 | x ∈ Metric.sphere (0 : E3) R ∧ ‖x - u‖ ≤ d} =
      {x : E3 | x ∈ Metric.sphere (0 : E3) R ∧ R - h ≤ ⟪x, v⟫_ℝ} := by
    ext x
    simp only [Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
    refine and_congr_right fun hxR ↦ ?_
    have hnorm_sq : ‖x - u‖ ^ 2 = R ^ 2 + r₀ ^ 2 - 2 * r₀ * ⟪x, v⟫_ℝ := by
      rw [norm_sub_sq_real, hxR, hu]
      conv_lhs => rw [huv, real_inner_smul_right]
      ring
    rw [← sq_le_sq₀ (norm_nonneg _) hd_nonneg, hnorm_sq]
    have hr₀0 : r₀ ≠ 0 := hr₀.ne'
    have hR_sub : R - h = (R ^ 2 + r₀ ^ 2 - d ^ 2) / (2 * r₀) := by
      dsimp [h]
      field_simp
      ring
    rw [hR_sub, div_le_iff₀ (by positivity)]
    constructor <;> intro hineq <;> linarith
  rw [hset, sphereSurfaceMeasure3_cap hR_pos hv hh0 hh2]
  congr 1
  have hr₀0 : r₀ ≠ 0 := hr₀.ne'
  dsimp [h]
  field_simp

private lemma sphereSurfaceMeasure3_annulus_set {r₀ R a b : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) {u : E3} (hu : ‖u‖ = r₀)
    (ha : R - r₀ ≤ a) (hab : a ≤ b) (hb : b ≤ R + r₀) :
    sphereSurfaceMeasure3 R
        {x | x ∈ Metric.sphere (0 : E3) R ∧ a < ‖x - u‖ ∧ ‖x - u‖ ≤ b} =
      ENNReal.ofReal (Real.pi * (R / r₀) * (b ^ 2 - a ^ 2)) := by
  let Ba : Set E3 := {x | x ∈ Metric.sphere (0 : E3) R ∧ ‖x - u‖ ≤ a}
  let Bb : Set E3 := {x | x ∈ Metric.sphere (0 : E3) R ∧ ‖x - u‖ ≤ b}
  have hsub : Ba ⊆ Bb := fun x hx ↦ ⟨hx.1, hx.2.trans hab⟩
  have hdiff : Bb \ Ba = {x | x ∈ Metric.sphere (0 : E3) R ∧ a < ‖x - u‖ ∧ ‖x - u‖ ≤ b} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Ba, Bb, not_and, not_le]
    constructor
    · rintro ⟨⟨hxS, hxb⟩, hna⟩
      exact ⟨hxS, hna hxS, hxb⟩
    · rintro ⟨hxS, hxa, hxb⟩
      exact ⟨⟨hxS, hxb⟩, fun _ ↦ hxa⟩
  have hBa_meas : MeasurableSet Ba :=
    isClosed_sphere.measurableSet.inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have ha2 : R - r₀ ≤ b := ha.trans hab
  have hb1 : a ≤ R + r₀ := hab.trans hb
  have hdiff_nn : 0 ≤ Real.pi * (R / r₀) * (a ^ 2 - (R - r₀) ^ 2) := by
    have hR0 : 0 < R := hr₀.trans hR
    have hsq : (R - r₀) ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) ha
    exact mul_nonneg (mul_nonneg Real.pi_pos.le (div_pos hR0 hr₀).le) (sub_nonneg.mpr hsq)
  rw [← hdiff, measure_sdiff hsub hBa_meas.nullMeasurableSet (measure_ne_top _ _),
    sphereSurfaceMeasure3_closedBall_inter_sphere hr₀ hR hu ha2 hb,
    sphereSurfaceMeasure3_closedBall_inter_sphere hr₀ hR hu ha hb1, ← ENNReal.ofReal_sub _ hdiff_nn]
  congr 1
  ring

private lemma map_dist_restrict_annulus {r₀ R a b : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) {u : E3} (hu : ‖u‖ = r₀)
    (ha : R - r₀ ≤ a) (hab : a ≤ b) (hb : b ≤ R + r₀) :
    ((sphereSurfaceMeasure3 R).restrict
        {x | x ∈ Metric.sphere (0 : E3) R ∧ a < ‖x - u‖ ∧ ‖x - u‖ ≤ b}).map
        (fun x : E3 ↦ ‖x - u‖) =
      ENNReal.ofReal (2 * Real.pi * (R / r₀)) •
        ((volume.restrict (Set.Ioc a b)).withDensity (fun v ↦ ENNReal.ofReal v)) := by
  let A : Set E3 := {x | x ∈ Metric.sphere (0 : E3) R ∧ a < ‖x - u‖ ∧ ‖x - u‖ ≤ b}
  have hφ : Measurable (fun x : E3 ↦ ‖x - u‖) := by fun_prop
  have hfin1 : IsFiniteMeasure ((sphereSurfaceMeasure3 R).restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_ne_top _ _).lt_top⟩
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply hφ measurableSet_Iic, Measure.restrict_apply (hφ measurableSet_Iic),
    smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  by_cases ht : t ≤ a
  · have hinter1 : (fun x : E3 ↦ ‖x - u‖) ⁻¹' Set.Iic t ∩ A = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and, not_le, A]
      intro hxt _ hax
      linarith
    have hinter2 : Set.Iic t ∩ Set.Ioc a b = ∅ := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false,
        iff_false, not_and, not_le]
      intro hvt hav
      linarith
    rw [hinter1, measure_empty, hinter2, setLIntegral_empty, mul_zero]
  · push Not at ht
    set c : ℝ := min b t
    have hac : a ≤ c := le_min hab ht.le
    have hcb : c ≤ b := min_le_left b t
    have hinter1 : (fun x : E3 ↦ ‖x - u‖) ⁻¹' Set.Iic t ∩ A =
        {x | x ∈ Metric.sphere (0 : E3) R ∧ a < ‖x - u‖ ∧ ‖x - u‖ ≤ c} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq,
        le_min_iff, A, c]
      tauto
    have hinter2 : Set.Iic t ∩ Set.Ioc a b = Set.Ioc a c := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff, c]
      tauto
    have hint_id : ∫⁻ v in Set.Ioc a c, ENNReal.ofReal v =
        ENNReal.ofReal ((c ^ 2 - a ^ 2) / 2) := by
      have hnonneg : ∀ v ∈ Set.Ioc a c, 0 ≤ v := fun v hv ↦ by linarith [hv.1]
      have hintegrable : IntegrableOn (fun v : ℝ ↦ v) (Set.Ioc a c) :=
        continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hintegrable
        (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg),
        ← intervalIntegral.integral_of_le hac, integral_id]
    have hR0 : 0 < R := hr₀.trans hR
    rw [hinter1, sphereSurfaceMeasure3_annulus_set hr₀ hR hu ha hac (hcb.trans hb),
      hinter2, hint_id, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

/-- **Annular Lebesgue integration on concentric 3D spheres**: for `0 < r₀ < R`, `‖u‖ = r₀`,
`R - r₀ ≤ a ≤ b ≤ R + r₀`, and measurable `g : ℝ → ℝ≥0∞`, integrating `g ‖x - u‖` over the
chordal annulus `{x ∈ sphere 0 R | a < ‖x - u‖ ∧ ‖x - u‖ ≤ b}` equals
`ENNReal.ofReal (2 * π * (R / r₀)) * ∫⁻ v in Set.Ioc a b, g v * ENNReal.ofReal v`. -/
theorem lintegral_sphereSurfaceMeasure3_annulus {r₀ R a b : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = r₀)
    (ha : R - r₀ ≤ a) (hab : a ≤ b) (hb : b ≤ R + r₀)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in {x | x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R ∧
        a < ‖x - u‖ ∧ ‖x - u‖ ≤ b},
      g ‖x - u‖ ∂sphereSurfaceMeasure3 R =
    ENNReal.ofReal (2 * Real.pi * (R / r₀)) *
      ∫⁻ v in Set.Ioc a b, g v * ENNReal.ofReal v := by
  have hφ : Measurable (fun x : E3 ↦ ‖x - u‖) := by fun_prop
  calc ∫⁻ x in {x | x ∈ Metric.sphere (0 : E3) R ∧ a < ‖x - u‖ ∧ ‖x - u‖ ≤ b},
          g ‖x - u‖ ∂sphereSurfaceMeasure3 R
      = ∫⁻ v, g v ∂(((sphereSurfaceMeasure3 R).restrict
          {x | x ∈ Metric.sphere (0 : E3) R ∧ a < ‖x - u‖ ∧ ‖x - u‖ ≤ b}).map
          (fun x : E3 ↦ ‖x - u‖)) := (lintegral_map hg hφ).symm
    _ = ENNReal.ofReal (2 * Real.pi * (R / r₀)) *
          ∫⁻ v, g v ∂((volume.restrict (Set.Ioc a b)).withDensity
            (fun v ↦ ENNReal.ofReal v)) := by
        rw [map_dist_restrict_annulus hr₀ hR hu ha hab hb, lintegral_smul_measure]
        rfl
    _ = ENNReal.ofReal (2 * Real.pi * (R / r₀)) *
          ∫⁻ v in Set.Ioc a b, g v * ENNReal.ofReal v := by
        have hwd := lintegral_withDensity_eq_lintegral_mul (volume.restrict (Set.Ioc a b))
          measurable_id'.ennreal_ofReal hg
        rw [hwd]
        refine congrArg (ENNReal.ofReal (2 * Real.pi * (R / r₀)) * ·)
          (lintegral_congr fun v ↦ mul_comm _ _)

/-- **Annular Bochner integration on concentric 3D spheres**: for `0 < r₀ < R`, `‖u‖ = r₀`,
`R - r₀ ≤ a ≤ b ≤ R + r₀`, and measurable `g : ℝ → ℝ`, integrating `g ‖x - u‖` over the
chordal annulus `{x ∈ sphere 0 R | a < ‖x - u‖ ∧ ‖x - u‖ ≤ b}` equals
`2 * π * (R / r₀) * ∫ v in a..b, g v * v`. -/
theorem setIntegral_sphereSurfaceMeasure3_annulus {r₀ R a b : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = r₀)
    (ha : R - r₀ ≤ a) (hab : a ≤ b) (hb : b ≤ R + r₀)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ x in {x | x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R ∧
        a < ‖x - u‖ ∧ ‖x - u‖ ≤ b},
      g ‖x - u‖ ∂sphereSurfaceMeasure3 R =
    2 * Real.pi * (R / r₀) * ∫ v in a..b, g v * v := by
  have hφ : AEMeasurable (fun x : E3 ↦ ‖x - u‖)
      ((sphereSurfaceMeasure3 R).restrict
        {x | x ∈ Metric.sphere (0 : E3) R ∧ a < ‖x - u‖ ∧ ‖x - u‖ ≤ b}) := by
    fun_prop
  have hw : (fun v : ℝ ↦ ENNReal.ofReal v) =
      fun v : ℝ ↦ ((Real.toNNReal v : ℝ≥0) : ℝ≥0∞) := by
    ext v
    exact rfl
  have hR_pos : 0 < R := hr₀.trans hR
  calc ∫ x in {x | x ∈ Metric.sphere (0 : E3) R ∧ a < ‖x - u‖ ∧ ‖x - u‖ ≤ b},
          g ‖x - u‖ ∂sphereSurfaceMeasure3 R
      = ∫ v, g v ∂(((sphereSurfaceMeasure3 R).restrict
          {x | x ∈ Metric.sphere (0 : E3) R ∧ a < ‖x - u‖ ∧ ‖x - u‖ ≤ b}).map
          (fun x : E3 ↦ ‖x - u‖)) := (integral_map hφ hg.aestronglyMeasurable).symm
    _ = (ENNReal.ofReal (2 * Real.pi * (R / r₀))).toReal •
          ∫ v, g v ∂((volume.restrict (Set.Ioc a b)).withDensity
            (fun v ↦ ((Real.toNNReal v : ℝ≥0) : ℝ≥0∞))) := by
        rw [map_dist_restrict_annulus hr₀ hR hu ha hab hb, hw, integral_smul_measure]
    _ = 2 * Real.pi * (R / r₀) *
          ∫ v in Set.Ioc a b, Real.toNNReal v • g v := by
        have hwd := integral_withDensity_eq_integral_smul (μ := volume.restrict (Set.Ioc a b))
          (f := fun v : ℝ ↦ Real.toNNReal v) measurable_id.real_toNNReal g
        rw [hwd, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    _ = 2 * Real.pi * (R / r₀) * ∫ v in Set.Ioc a b, g v * v := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
        have hv_nonneg : 0 ≤ v := by linarith [hv.1]
        rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal v hv_nonneg, mul_comm]
    _ = 2 * Real.pi * (R / r₀) * ∫ v in a..b, g v * v := by
        rw [intervalIntegral.integral_of_le hab]

end ChordalAnnulus

/-! ### 4. Special Cases -/

section SpecialCases

/-- Every closed hemisphere on the sphere of radius `R > 0` in `ℝ³` has surface measure
`2 * π * R ^ 2`. -/
theorem sphereSurfaceMeasure3_closedHemisphere {R : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    sphereSurfaceMeasure3 R
        {x | x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R ∧ 0 ≤ ⟪x, v⟫_ℝ} =
      ENNReal.ofReal (2 * Real.pi * R ^ 2) := by
  have h := sphereSurfaceMeasure3_cap hR hv hR.le (by linarith)
  rw [sub_self, show 2 * Real.pi * R * R = 2 * Real.pi * R ^ 2 by ring] at h
  exact h

/-- Every open hemisphere on the sphere of radius `R > 0` in `ℝ³` has surface measure
`2 * π * R ^ 2`. -/
theorem sphereSurfaceMeasure3_openHemisphere {R : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    sphereSurfaceMeasure3 R
        {x | x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R ∧ 0 < ⟪x, v⟫_ℝ} =
      ENNReal.ofReal (2 * Real.pi * R ^ 2) := by
  have h := sphereSurfaceMeasure3_openCap hR hv hR.le (by linarith)
  rw [sub_self, show 2 * Real.pi * R * R = 2 * Real.pi * R ^ 2 by ring] at h
  exact h

/-- A zero-height closed spherical cap (`h = 0`) on the sphere of radius `R > 0` in `ℝ³` has
surface measure `0`. -/
theorem sphereSurfaceMeasure3_cap_zero {R : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    sphereSurfaceMeasure3 R
        {x | x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R ∧ R ≤ ⟪x, v⟫_ℝ} = 0 := by
  have h := sphereSurfaceMeasure3_cap hR hv le_rfl (by positivity)
  simpa only [sub_zero, mul_zero, ENNReal.ofReal_zero] using h

/-- A full-sphere closed spherical cap (`h = 2 * R`) on the sphere of radius `R > 0` in `ℝ³` has
surface measure `4 * π * R ^ 2`. -/
theorem sphereSurfaceMeasure3_cap_two_mul {R : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    sphereSurfaceMeasure3 R
        {x | x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R ∧ -R ≤ ⟪x, v⟫_ℝ} =
      ENNReal.ofReal (4 * Real.pi * R ^ 2) := by
  have h := sphereSurfaceMeasure3_cap hR hv (by positivity) le_rfl
  rw [show R - 2 * R = -R by ring,
    show 2 * Real.pi * R * (2 * R) = 4 * Real.pi * R ^ 2 by ring] at h
  exact h

/-- At radius `R = 0`, `PaperLib.MeasureTheory.sphereSurfaceMeasure3 0` is the degenerate zero
measure. -/
theorem sphereSurfaceMeasure3_zero : sphereSurfaceMeasure3 0 = 0 :=
  sphereSurfaceMeasure3_of_nonpos le_rfl

end SpecialCases

end PaperLib.MeasureTheory
