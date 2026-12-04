/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.EuclideanWave
public import PaperLib.Analysis.Wave.HyperbolicMean

import PaperLib.Topology.GeometricManifolds.HyperbolicBoundary
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Hyperbolic Conformal Waves, Geodesic Cap Decay, and Sharp Huygens Principle on `ℍ³`

In three-dimensional hyperbolic space `HypSpace 2 = ℍ³`, the conformal shift identity
`∂_r² (sinh r * M^H_f(r, x)) = sinh r * (Δ_H M^H_f(r, x) + M^H_f(r, x))` yields the
Klainerman–Sarnak spherical-means propagator `hypWaveOp f g τ₀ τ x` solving the shifted conformal
wave equation `∂_τ² u - Δ_H u - u = 0` with prescribed Cauchy data `(f, g)` at initial time `τ₀`.

This module develops:
1. Hyperbolic geodesic closed balls `hypClosedBall`, geodesic spheres `hypGeodesicSphere`, the
   Klainerman–Sarnak wave operator `hypWaveOp`, its expanded radial-derivative form
   `hypWaveOpExpanded`, and the frame-independent geodesic spherical surface measure
   `hypGeodesicSphereMeasure` with total mass `4π sinh² r` and surface-integral bridge.
2. Joint `C^k` regularity of `hypRadialDerivMean` and `hypWaveOp`, explicit first time derivative,
   Laplace–Beltrami commutation `Δ_H (R^H_f(r, ·)) = R^H_{Δ_H f}(r, ·)`, the classical
   `C^3 × C^2` conformal wave Cauchy problem `∂_τ² u - Δ_H u - u = 0`, and singular origin Cauchy
   limits as `τ₀ → 0⁺`, `τ → 0`, and `τ → 0⁺`.
3. The hyperbolic geodesic sphere–ball cap area bound
   `μ^H_{x,r}(B_R(x₀)) ≤ 4π min(sinh² r, sinh² R)`, quantitative and uniform `O(e^{-|τ|})`
   compact-support exponential decay, and the sharp Huygens principle inside and outside the
   hyperbolic light cone.
4. An explicit non-vacuity witness via `q ↦ hypTime q.ofWithMetric`, where
   `hypWaveOp hypTime 0 0 τ x = cosh (2τ) * hypTime x`.

## Main declarations

* `TauCeti.Mostow.hypClosedBall`, `TauCeti.Mostow.hypGeodesicSphere`,
  `TauCeti.Mostow.hypDist_riemannianExp_hypOriginFrame`
* `TauCeti.Mostow.hypWaveOp`, `TauCeti.Mostow.hypWaveOpExpanded`,
  `TauCeti.Mostow.hypGeodesicSphereMeasure`, `TauCeti.Mostow.hypGeodesicSphereMeasure_eq_map_frame`,
  `TauCeti.Mostow.hypGeodesicSphereMeasure_apply_frame`,
  `TauCeti.Mostow.hypGeodesicSphereMeasure_univ`,
  `TauCeti.Mostow.hypSphericalMean_eq_geodesicSphereIntegral`
* `TauCeti.Mostow.hypWaveOp_zero`, `TauCeti.Mostow.hypWaveOp_neg`, `TauCeti.Mostow.hypWaveOp_shift`,
  `TauCeti.Mostow.hypWaveOp_eq_expanded`, `TauCeti.Mostow.hypWaveOp_smul`,
  `TauCeti.Mostow.hypWaveOp_add`, `TauCeti.Mostow.hypWaveOp_self`,
  `TauCeti.Mostow.hypWaveOp_even_pos`, `TauCeti.Mostow.hypWaveOp_odd_vel`
* `TauCeti.Mostow.contDiff_hypRadialDerivMean_coords`,
  `TauCeti.Mostow.contMDiff_hypRadialDerivMean`, `TauCeti.Mostow.contMDiff_hypWaveOp`,
  `TauCeti.Mostow.hasDerivAt_hypWaveOp`, `TauCeti.Mostow.deriv_hypWaveOp`,
  `TauCeti.Mostow.deriv_hypWaveOp_self`,
  `TauCeti.Mostow.laplaceBeltrami_hypRadialDerivMean`, `TauCeti.Mostow.hypWaveOp_waveEq`,
  `TauCeti.Mostow.hypWaveOp_zero_waveEq`, `TauCeti.Mostow.tendsto_hypWaveOp_initialTime`,
  `TauCeti.Mostow.tendsto_deriv_hypWaveOp_initialTime`, `TauCeti.Mostow.tendsto_hypWaveOp_zero`,
  `TauCeti.Mostow.tendsto_hypWaveOp_zero_right`, `TauCeti.Mostow.tendsto_deriv_hypWaveOp_zero`,
  `TauCeti.Mostow.tendsto_deriv_hypWaveOp_zero_right`
* `TauCeti.Mostow.toSphere_hypGeodesicSphere_inter_hypClosedBall_le`,
  `TauCeti.Mostow.toSphere_real_hypGeodesicSphere_inter_hypClosedBall_le`,
  `TauCeti.Mostow.hypGeodesicSphereMeasure_hypClosedBall_le`,
  `TauCeti.Mostow.hypGeodesicSphereMeasure_real_hypClosedBall_le`,
  `TauCeti.Mostow.abs_hypWaveOp_le_of_support_subset`,
  `TauCeti.Mostow.exists_abs_hypWaveOp_le_exp_neg`,
  `TauCeti.Mostow.hypWaveOp_eq_zero_of_disjoint_sphere`,
  `TauCeti.Mostow.hypWaveOp_eq_zero_of_lt_abs_sub`,
  `TauCeti.Mostow.hypWaveOp_eq_zero_of_abs_sub_lt`,
  `TauCeti.Mostow.hypWaveOp_witness_hypTime`
-/

public section

open Bundle InnerProductSpace Laplacian Manifold MeasureTheory Metric Set Filter Topology
  TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Laplacian Manifold Real Topology

noncomputable section

namespace TauCeti.Mostow

open LorentzGroup WithMetric

private abbrev HypVec (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

private abbrev hypSphMeas (m : ℕ) : Measure (HypSphere m) :=
  (volume : Measure (HypVec m)).toSphere

/-! ### Geodesic balls, spheres, and radial distances on `HypSpace m` -/

section GeodesicSets
variable {m : ℕ}

/-- The closed hyperbolic geodesic ball `{y | hypDist x₀ y ≤ R}` of radius `R` centered at `x₀`. -/
def hypClosedBall (x₀ : HypSpace m) (R : ℝ) : Set (HypSpace m) := {y | hypDist x₀ y ≤ R}

/-- The hyperbolic geodesic sphere `{y | hypDist x y = r}` of radius `r` centered at `x`. -/
def hypGeodesicSphere (x : HypSpace m) (r : ℝ) : Set (HypSpace m) := {y | hypDist x y = r}

theorem hypClosedBall_def (x₀ : HypSpace m) (R : ℝ) :
    hypClosedBall x₀ R = {y | hypDist x₀ y ≤ R} := by rfl

theorem hypGeodesicSphere_def (x : HypSpace m) (r : ℝ) :
    hypGeodesicSphere x r = {y | hypDist x y = r} := by rfl

@[simp, grind =] theorem mem_hypClosedBall {x₀ y : HypSpace m} {R : ℝ} :
    y ∈ hypClosedBall x₀ R ↔ hypDist x₀ y ≤ R := Iff.rfl

@[simp, grind =] theorem mem_hypGeodesicSphere {x y : HypSpace m} {r : ℝ} :
    y ∈ hypGeodesicSphere x r ↔ hypDist x y = r := Iff.rfl

theorem isClosed_hypClosedBall (x₀ : HypSpace m) (R : ℝ) : IsClosed (hypClosedBall x₀ R) :=
  isClosed_le (continuous_hypDist.comp (continuous_const.prodMk continuous_id)) continuous_const

theorem measurableSet_hypClosedBall (x₀ : HypSpace m) (R : ℝ) :
    MeasurableSet (hypClosedBall x₀ R) :=
  (isClosed_hypClosedBall x₀ R).measurableSet

theorem isClosed_hypGeodesicSphere (x : HypSpace m) (r : ℝ) : IsClosed (hypGeodesicSphere x r) :=
  isClosed_eq (continuous_hypDist.comp (continuous_const.prodMk continuous_id)) continuous_const

/-- Under `MetricSpace.ofRiemannianMetric`, `hypClosedBall x₀ R` coincides with
`closedBall x₀ R`. -/
theorem hypClosedBall_eq_closedBall (x₀ : HypSpace m) (R : ℝ) :
    let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
    hypClosedBall x₀ R = closedBall x₀ R := by
  dsimp only
  let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  ext y; rw [mem_hypClosedBall, mem_closedBall, hypDist_eq_dist, hypDist_comm]

/-- Under `MetricSpace.ofRiemannianMetric`, `hypGeodesicSphere x r` coincides with `sphere x r`. -/
theorem hypGeodesicSphere_eq_sphere (x : HypSpace m) (r : ℝ) :
    let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
    hypGeodesicSphere x r = sphere x r := by
  dsimp only
  let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  ext y; rw [mem_hypGeodesicSphere, mem_sphere, hypDist_eq_dist, hypDist_comm]

private lemma abs_sinh_eq (r : ℝ) : |Real.sinh r| = Real.sinh |r| := by
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hr)]
  · rw [abs_of_neg hr, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hr.le), Real.sinh_neg]

/-- Every radial geodesic from `p` in unit direction `hypOriginFrame p θ` lies at hyperbolic
distance `|r|` from `p`. -/
theorem hypDist_riemannianExp_hypOriginFrame (p : HypSpace m) (r : ℝ) (θ : HypSphere m) :
    hypDist p (riemannianExp (𝓡 (m + 1)) (HypSpace m) p
      (r • hypOriginFrame p (θ : EuclideanSpace ℝ (Fin (m + 1))))) = |r| := by
  rw [riemannianExp_hypOriginFrame]
  set B : LorentzGroup m := boostTo p.ofWithMetric
  have hBp : B • hypOrigin m = p := by rw [boostTo_smul_hypOrigin, toWithMetric_ofWithMetric]
  rw [← hypDist_smul B⁻¹, inv_smul_smul,
    show B⁻¹ • p = hypOrigin m by rw [← hBp, inv_smul_smul],
    hypDist_hypOrigin, ofWithMetric_toWithMetric, norm_smul, hypSphere_norm θ, mul_one,
    Real.norm_eq_abs, abs_sinh_eq, Real.arsinh_sinh]

end GeodesicSets

/-! ### Klainerman–Sarnak hyperbolic wave operator and geodesic sphere measure -/

section WaveDefs

/-- The **Klainerman–Sarnak hyperbolic wave operator** on `HypSpace 2 = ℍ³` for Cauchy data
`(f, g)` prescribed at initial time `τ₀`, evaluated at time `τ` and point `x`. -/
def hypWaveOp (f g : HypSpace 2 → ℝ) (τ₀ τ : ℝ) (x : HypSpace 2) : ℝ :=
  deriv (fun s ↦ Real.sinh (s - τ₀) * hypSphericalMean f (s - τ₀) x) τ +
    Real.sinh (τ - τ₀) * hypSphericalMean g (τ - τ₀) x

/-- The **expanded geodesic-radial representation** of the Klainerman–Sarnak hyperbolic wave
operator on `HypSpace 2 = ℍ³`. -/
def hypWaveOpExpanded (f g : HypSpace 2 → ℝ) (τ₀ τ : ℝ) (x : HypSpace 2) : ℝ :=
  Real.cosh (τ - τ₀) * hypSphericalMean f (τ - τ₀) x +
    Real.sinh (τ - τ₀) * hypRadialDerivMean f (τ - τ₀) x +
    Real.sinh (τ - τ₀) * hypSphericalMean g (τ - τ₀) x

/-- The **geodesic spherical surface measure** on the geodesic sphere of radius `r` centered at
`x : HypSpace 2`, pushing forward the unit-sphere measure along `riemannianExp` scaled by
`sinh² r`. -/
def hypGeodesicSphereMeasure (x : HypSpace 2) (r : ℝ) : Measure (HypSpace 2) :=
  ENNReal.ofReal (Real.sinh r ^ 2) •
    Measure.map (fun θ : HypSphere 2 ↦ riemannianExp (𝓡 3) (HypSpace 2) x
      (r • hypOriginFrame x (θ : EuclideanSpace ℝ (Fin 3))))
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

theorem hypWaveOp_def (f g : HypSpace 2 → ℝ) (τ₀ τ : ℝ) (x : HypSpace 2) :
    hypWaveOp f g τ₀ τ x =
      deriv (fun s ↦ Real.sinh (s - τ₀) * hypSphericalMean f (s - τ₀) x) τ +
        Real.sinh (τ - τ₀) * hypSphericalMean g (τ - τ₀) x := by rfl

theorem hypWaveOpExpanded_def (f g : HypSpace 2 → ℝ) (τ₀ τ : ℝ) (x : HypSpace 2) :
    hypWaveOpExpanded f g τ₀ τ x =
      Real.cosh (τ - τ₀) * hypSphericalMean f (τ - τ₀) x +
        Real.sinh (τ - τ₀) * hypRadialDerivMean f (τ - τ₀) x +
        Real.sinh (τ - τ₀) * hypSphericalMean g (τ - τ₀) x := by rfl

theorem hypGeodesicSphereMeasure_def (x : HypSpace 2) (r : ℝ) :
    hypGeodesicSphereMeasure x r = ENNReal.ofReal (Real.sinh r ^ 2) •
      Measure.map (fun θ : HypSphere 2 ↦ riemannianExp (𝓡 3) (HypSpace 2) x
        (r • hypOriginFrame x (θ : EuclideanSpace ℝ (Fin 3))))
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by rfl

private lemma continuous_exp_frame (x : HypSpace 2) (r : ℝ)
    (Φ : HypVec 2 ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) x) :
    Continuous (fun θ : HypSphere 2 ↦
      riemannianExp (𝓡 3) (HypSpace 2) x (r • Φ (θ : HypVec 2))) := by
  let U : HypVec 2 ≃ₗᵢ[ℝ] HypVec 2 := Φ.trans (hypOriginFrame x).symm
  have hfun : (fun θ : HypSphere 2 ↦ riemannianExp (𝓡 3) (HypSpace 2) x (r • Φ ↑θ)) =
      fun θ : HypSphere 2 ↦ (boostTo x.ofWithMetric).toIsom
        (toWithMetric (hypMetric 2) (Real.sinh r • U (θ : HypVec 2))) := funext fun θ ↦ by
    let θU : HypSphere 2 := ⟨U ↑θ, by
      rw [mem_sphere_zero_iff_norm, U.norm_map]; exact hypSphere_norm θ⟩
    rw [show Φ ↑θ = hypOriginFrame x θU by simp [θU, U], riemannianExp_hypOriginFrame]
    exact (toIsom_apply _ _).symm
  rw [hfun]
  exact ((boostTo x.ofWithMetric).toIsom.contMDiff.continuous).comp
    (WithMetric.continuous_toWithMetric.comp
      ((U.continuous.comp continuous_subtype_val).const_smul (Real.sinh r)))

/-- **Frame independence of `hypGeodesicSphereMeasure` (measure identity).** Any orthonormal frame
`Φ : ℝ³ ≃ₗᵢ[ℝ] T_x ℍ³` induces the same geodesic spherical surface measure. -/
theorem hypGeodesicSphereMeasure_eq_map_frame (x : HypSpace 2) (r : ℝ)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) x) :
    hypGeodesicSphereMeasure x r = ENNReal.ofReal (Real.sinh r ^ 2) •
      Measure.map (fun θ : HypSphere 2 ↦
        riemannianExp (𝓡 3) (HypSpace 2) x (r • Φ (θ : EuclideanSpace ℝ (Fin 3))))
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  let U : HypVec 2 ≃ₗᵢ[ℝ] HypVec 2 := Φ.trans (hypOriginFrame x).symm
  let eU : HypSphere 2 → HypSphere 2 := Subtype.map U fun v hv ↦ by
    rwa [mem_sphere_zero_iff_norm, U.norm_map, ← mem_sphere_zero_iff_norm]
  have hmp : Measure.map eU (hypSphMeas 2) = hypSphMeas 2 := by
    rw [LinearIsometryEquiv.map_toSphere, U.measurePreserving.map_eq]
  have hcomp : (fun θ : HypSphere 2 ↦ riemannianExp (𝓡 3) (HypSpace 2) x (r • Φ ↑θ)) =
      (fun θ : HypSphere 2 ↦ riemannianExp (𝓡 3) (HypSpace 2) x (r • hypOriginFrame x ↑θ)) ∘
        eU := funext fun θ ↦ by
    change riemannianExp (𝓡 3) (HypSpace 2) x (r • Φ ↑θ) =
      riemannianExp (𝓡 3) (HypSpace 2) x (r • hypOriginFrame x (U ↑θ))
    simp [U]
  rw [hypGeodesicSphereMeasure_def, hcomp,
    ← Measure.map_map (continuous_exp_frame x r (hypOriginFrame x)).measurable
      (U.continuous.measurable.subtype_map _), hmp]

/-- **Frame-independent evaluation of `hypGeodesicSphereMeasure` on measurable sets.** -/
theorem hypGeodesicSphereMeasure_apply_frame (x : HypSpace 2) (r : ℝ)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) x)
    {A : Set (HypSpace 2)} (hA : MeasurableSet A) :
    hypGeodesicSphereMeasure x r A = ENNReal.ofReal (Real.sinh r ^ 2) *
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        {θ : HypSphere 2 | riemannianExp (𝓡 3) (HypSpace 2) x
          (r • Φ (θ : EuclideanSpace ℝ (Fin 3))) ∈ A} := by
  rw [hypGeodesicSphereMeasure_eq_map_frame x r Φ, smul_apply,
    Measure.map_apply (continuous_exp_frame x r Φ).measurable hA, smul_eq_mul]
  rfl

/-- The total geodesic surface measure of the sphere of radius `r` in `ℍ³` is `4π sinh² r`. -/
theorem hypGeodesicSphereMeasure_univ (x : HypSpace 2) (r : ℝ) :
    hypGeodesicSphereMeasure x r univ = ENNReal.ofReal (4 * Real.pi * Real.sinh r ^ 2) := by
  rw [hypGeodesicSphereMeasure_apply_frame x r (hypOriginFrame x) MeasurableSet.univ,
    show {θ : HypSphere 2 | riemannianExp (𝓡 3) (HypSpace 2) x
      (r • hypOriginFrame x ↑θ) ∈ (univ : Set (HypSpace 2))} = univ from rfl,
    toSphere_univ_of_finrank_three (by simp), ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1; ring

/-- Real-valued total geodesic surface measure: `4π sinh² r`. -/
theorem hypGeodesicSphereMeasure_real_univ (x : HypSpace 2) (r : ℝ) :
    (hypGeodesicSphereMeasure x r).real univ = 4 * Real.pi * Real.sinh r ^ 2 := by
  rw [measureReal_def, hypGeodesicSphereMeasure_univ, ENNReal.toReal_ofReal (by positivity)]

/-- **Geodesic sphere surface integral conversion.** For `r ≠ 0` and any `f` that is
`AEStronglyMeasurable` for `hypGeodesicSphereMeasure x r`, the hyperbolic spherical mean equals
`(4π sinh² r)⁻¹ * ∫ y, f y ∂hypGeodesicSphereMeasure x r`. -/
theorem hypSphericalMean_eq_geodesicSphereIntegral {f : HypSpace 2 → ℝ} {r : ℝ} (hr : r ≠ 0)
    (x : HypSpace 2) (hf : AEStronglyMeasurable f (hypGeodesicSphereMeasure x r)) :
    hypSphericalMean f r x =
      (4 * Real.pi * Real.sinh r ^ 2)⁻¹ * ∫ y, f y ∂hypGeodesicSphereMeasure x r := by
  have hsinh_ne : Real.sinh r ≠ 0 := mt Real.sinh_eq_zero.mp hr
  have hc_pos : 0 < Real.sinh r ^ 2 := sq_pos_of_ne_zero hsinh_ne
  have hc_ne0 : ENNReal.ofReal (Real.sinh r ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  set φ : HypSphere 2 → HypSpace 2 :=
    fun θ ↦ riemannianExp (𝓡 3) (HypSpace 2) x (r • hypOriginFrame x ↑θ)
  have hac : Measure.map φ (hypSphMeas 2) ≪ hypGeodesicSphereMeasure x r :=
    Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
      rw [hypGeodesicSphereMeasure_def, smul_apply, smul_eq_mul, mul_eq_zero] at hs
      exact hs.resolve_left hc_ne0
  rw [hypGeodesicSphereMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le,
    smul_eq_mul,
    integral_map (continuous_exp_frame x r (hypOriginFrame x)).measurable.aemeasurable
      (hf.mono_ac hac),
    hypSphericalMean_eq_exp f r x (hypOriginFrame x), average_eq,
    volume_toSphere_univ_of_finrank_three (by simp), smul_eq_mul]
  field_simp [Real.pi_ne_zero, hsinh_ne]

@[simp] theorem hypWaveOp_zero (τ₀ τ : ℝ) (x : HypSpace 2) :
    hypWaveOp (0 : HypSpace 2 → ℝ) 0 τ₀ τ x = 0 := by simp [hypWaveOp_def]

@[simp] theorem hypWaveOpExpanded_zero (τ₀ τ : ℝ) (x : HypSpace 2) :
    hypWaveOpExpanded (0 : HypSpace 2 → ℝ) 0 τ₀ τ x = 0 := by simp [hypWaveOpExpanded_def]

/-- Time-translation invariance: `hypWaveOp f g τ₀ τ x` depends only on `τ - τ₀`. -/
theorem hypWaveOp_shift (f g : HypSpace 2 → ℝ) (τ₀ τ : ℝ) (x : HypSpace 2) :
    hypWaveOp f g τ₀ τ x = hypWaveOp f g 0 (τ - τ₀) x := by
  simp only [hypWaveOp_def, sub_zero]; congr 1
  simpa only [Function.comp_def] using
    deriv_comp_sub_const (f := fun r ↦ Real.sinh r * hypSphericalMean f r x) τ₀ τ

@[simp] theorem hypWaveOp_neg (f g : HypSpace 2 → ℝ) (τ₀ τ : ℝ) (x : HypSpace 2) :
    hypWaveOp (-f) (-g) τ₀ τ x = -hypWaveOp f g τ₀ τ x := by
  rw [hypWaveOp_def, hypWaveOp_def,
    show (fun s ↦ Real.sinh (s - τ₀) * hypSphericalMean (-f) (s - τ₀) x) =
      -(fun s ↦ Real.sinh (s - τ₀) * hypSphericalMean f (s - τ₀) x) from
      funext fun s ↦ by simp [hypSphericalMean_neg],
    deriv.neg, hypSphericalMean_neg, mul_neg, neg_add]

private lemma hasDerivAt_sinh_mul_hypSphericalMean {f : HypSpace 2 → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 1 f) (τ₀ τ : ℝ) (x : HypSpace 2) :
    HasDerivAt (fun s ↦ Real.sinh (s - τ₀) * hypSphericalMean f (s - τ₀) x)
      (Real.cosh (τ - τ₀) * hypSphericalMean f (τ - τ₀) x +
        Real.sinh (τ - τ₀) * hypRadialDerivMean f (τ - τ₀) x) τ := by
  have hsub := (hasDerivAt_id' τ).sub_const τ₀
  have hsinh : HasDerivAt (fun s ↦ Real.sinh (s - τ₀)) (Real.cosh (τ - τ₀)) τ := by
    simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_sinh (τ - τ₀)).comp τ hsub
  have hM : HasDerivAt (fun s ↦ hypSphericalMean f (s - τ₀) x)
      (hypRadialDerivMean f (τ - τ₀) x) τ := by
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_hypSphericalMean hf (τ - τ₀) x).comp τ hsub
  exact hsinh.mul hM

/-- For `f ∈ C^1(HypSpace 2, ℝ)`, `hypWaveOp` equals `hypWaveOpExpanded` everywhere. -/
theorem hypWaveOp_eq_expanded {f : HypSpace 2 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 1 f)
    (g : HypSpace 2 → ℝ) (τ₀ τ : ℝ) (x : HypSpace 2) :
    hypWaveOp f g τ₀ τ x = hypWaveOpExpanded f g τ₀ τ x := by
  rw [hypWaveOp_def, hypWaveOpExpanded_def, (hasDerivAt_sinh_mul_hypSphericalMean hf τ₀ τ x).deriv]

/-- Homogeneity of the hyperbolic wave operator for `f ∈ C^1(HypSpace 2, ℝ)`. -/
theorem hypWaveOp_smul (c : ℝ) {f : HypSpace 2 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 1 f)
    (g : HypSpace 2 → ℝ) (τ₀ τ : ℝ) (x : HypSpace 2) :
    hypWaveOp (c • f) (c • g) τ₀ τ x = c * hypWaveOp f g τ₀ τ x := by
  have h1 := hasDerivAt_sinh_mul_hypSphericalMean hf τ₀ τ x
  have h2 : (fun s ↦ Real.sinh (s - τ₀) * hypSphericalMean (c • f) (s - τ₀) x) =
      fun s ↦ c * (Real.sinh (s - τ₀) * hypSphericalMean f (s - τ₀) x) := funext fun s ↦ by
    rw [hypSphericalMean_smul, smul_eq_mul]; ring
  rw [hypWaveOp_def, hypWaveOp_def, h2, (h1.const_mul c).deriv, h1.deriv,
    hypSphericalMean_smul, smul_eq_mul]; ring

/-- Additivity of the hyperbolic wave operator for `C^1` positions and continuous velocities. -/
theorem hypWaveOp_add {f₁ f₂ g₁ g₂ : HypSpace 2 → ℝ}
    (hf₁ : ContMDiff (𝓡 3) 𝓘(ℝ) 1 f₁) (hf₂ : ContMDiff (𝓡 3) 𝓘(ℝ) 1 f₂)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (τ₀ τ : ℝ) (x : HypSpace 2) :
    hypWaveOp (f₁ + f₂) (g₁ + g₂) τ₀ τ x =
      hypWaveOp f₁ g₁ τ₀ τ x + hypWaveOp f₂ g₂ τ₀ τ x := by
  have hi {h : HypSpace 2 → ℝ} (hh : Continuous h) (s : ℝ) :
      Integrable (fun θ : HypSphere 2 ↦ h (boostTo x.ofWithMetric •
        toWithMetric (hypMetric 2) (Real.sinh (s - τ₀) • ↑θ))) (hypSphMeas 2) := by
    have hcont : Continuous (fun θ : HypSphere 2 ↦ h ((boostTo x.ofWithMetric).toIsom
        (toWithMetric (hypMetric 2) (Real.sinh (s - τ₀) • (θ : HypVec 2))))) :=
      hh.comp (((boostTo x.ofWithMetric).toIsom.contMDiff.continuous).comp
        (WithMetric.continuous_toWithMetric.comp
          (continuous_subtype_val.const_smul (Real.sinh (s - τ₀)))))
    simpa only [toIsom_apply] using
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfun : (fun s ↦ Real.sinh (s - τ₀) * hypSphericalMean (f₁ + f₂) (s - τ₀) x) =
      (fun s ↦ Real.sinh (s - τ₀) * hypSphericalMean f₁ (s - τ₀) x) +
        fun s ↦ Real.sinh (s - τ₀) * hypSphericalMean f₂ (s - τ₀) x := funext fun s ↦ by
    simp [hypSphericalMean_add (hi hf₁.continuous s) (hi hf₂.continuous s), mul_add]
  rw [hypWaveOp_def, hypWaveOp_def, hypWaveOp_def, hfun,
    deriv_add (hasDerivAt_sinh_mul_hypSphericalMean hf₁ τ₀ τ x).differentiableAt
      (hasDerivAt_sinh_mul_hypSphericalMean hf₂ τ₀ τ x).differentiableAt,
    hypSphericalMean_add (hi hg₁ τ) (hi hg₂ τ)]; ring

/-- **Initial position evaluation.** `hypWaveOp f g τ₀ τ₀ x = f x` whenever `f ∈ C^1`. -/
theorem hypWaveOp_self {f : HypSpace 2 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 1 f)
    (g : HypSpace 2 → ℝ) (τ₀ : ℝ) (x : HypSpace 2) :
    hypWaveOp f g τ₀ τ₀ x = f x := by
  rw [hypWaveOp_eq_expanded hf, hypWaveOpExpanded_def]; simp

/-- **Even time-reflection symmetry for position data:**
`K^H_{f, 0}(0, -τ, x) = K^H_{f, 0}(0, τ, x)`. -/
theorem hypWaveOp_even_pos (f : HypSpace 2 → ℝ) (τ : ℝ) (x : HypSpace 2) :
    hypWaveOp f 0 0 (-τ) x = hypWaveOp f 0 0 τ x := by
  set h : ℝ → ℝ := fun s ↦ Real.sinh s * hypSphericalMean f s x
  have hodd : (fun s ↦ h (-s)) = -h := funext fun s ↦ by
    simp [h, Real.sinh_neg, hypSphericalMean_neg_radius]
  have hd : deriv h (-τ) = deriv h τ := by
    have h1 := deriv_comp_neg h τ; rw [hodd, deriv.neg] at h1; linarith
  simpa [hypWaveOp_def, h] using hd

/-- **Odd time-reflection symmetry for velocity data:**
`K^H_{0, g}(0, -τ, x) = -K^H_{0, g}(0, τ, x)`. -/
theorem hypWaveOp_odd_vel (g : HypSpace 2 → ℝ) (τ : ℝ) (x : HypSpace 2) :
    hypWaveOp 0 g 0 (-τ) x = -hypWaveOp 0 g 0 τ x := by
  simp [hypWaveOp_def, Real.sinh_neg, hypSphericalMean_neg_radius]

end WaveDefs

/-! ### Regularity, Laplace–Beltrami commutation, Cauchy problem, and singular origin limits -/

section CauchyProblem

/-- Joint `C^k` regularity of `hypRadialDerivMean` in hyperboloid graph coordinates when
`f ∈ C^(k + 1)(HypSpace m, F)`. -/
theorem contDiff_hypRadialDerivMean_coords {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ∞} {f : HypSpace m → F}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, F) (k + 1) f) :
    ContDiff ℝ k (fun q : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
      hypRadialDerivMean f q.1 (toWithMetric (hypMetric m) q.2)) := by
  have h1 : (1 : WithTop ℕ∞) ≤ ((k + 1 : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast le_add_left (a := (1 : ℕ∞)) (b := k) le_rfl
  set M : ℝ × HypVec m → F := fun q ↦ hypSphericalMean f q.1 (toWithMetric (hypMetric m) q.2)
  have hM : ContDiff ℝ (k + 1) M := contDiff_hypSphericalMean_coords hf
  rw [show (fun q : ℝ × HypVec m ↦ hypRadialDerivMean f q.1 (toWithMetric (hypMetric m) q.2)) =
      fun q ↦ fderiv ℝ M q ((1 : ℝ), (0 : HypVec m)) from funext fun q ↦
    (hasDerivAt_hypSphericalMean (hf.of_le (by exact_mod_cast h1)) q.1
        (toWithMetric (hypMetric m) q.2)).unique <| by
      simpa only [Function.comp_def] using (hM.differentiable
        (ne_of_gt (lt_of_lt_of_le (by norm_num) h1)) q).hasFDerivAt.comp_hasDerivAt q.1
        (HasDerivAt.prodMk (hasDerivAt_id' q.1) (hasDerivAt_const q.1 q.2))]
  exact (hM.fderiv_right le_rfl).clm_apply contDiff_const

/-- Joint `C^k` manifold regularity of `hypRadialDerivMean` when `f ∈ C^(k + 1)`. -/
theorem contMDiff_hypRadialDerivMean {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ∞} {f : HypSpace m → F}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, F) (k + 1) f) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (m + 1))) 𝓘(ℝ, F) k
      (fun q : ℝ × HypSpace m ↦ hypRadialDerivMean f q.1 q.2) := by
  have hcoord : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (m + 1))) 𝓘(ℝ, F) k
      (fun q : ℝ × HypVec m ↦ hypRadialDerivMean f q.1 (toWithMetric (hypMetric m) q.2)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_hypRadialDerivMean_coords hf).contMDiff
  simpa only [Function.comp_def, toWithMetric_ofWithMetric] using
    hcoord.comp (contMDiff_fst.prodMk (contMDiff_ofWithMetric.comp contMDiff_snd))

/-- **Joint `C^k` manifold regularity of `hypWaveOp`.** If `f ∈ C^(k + 1)` and `g ∈ C^k`
(`k : ℕ∞`), then `(τ, x) ↦ hypWaveOp f g τ₀ τ x` belongs to `C^k(ℝ × HypSpace 2, ℝ)`. -/
theorem contMDiff_hypWaveOp {k : ℕ∞} {f g : HypSpace 2 → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) (k + 1) f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ) k g) (τ₀ : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) k
      (fun q : ℝ × HypSpace 2 ↦ hypWaveOp f g τ₀ q.1 q.2) := by
  have hf1 : ContMDiff (𝓡 3) 𝓘(ℝ) 1 f :=
    hf.of_le (by exact_mod_cast le_add_left (a := (1 : ℕ∞)) (b := k) le_rfl)
  have hfk : ContMDiff (𝓡 3) 𝓘(ℝ) k f :=
    hf.of_le (by exact_mod_cast le_self_add (a := k) (b := (1 : ℕ∞)))
  have hsub : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) k (fun q : ℝ × HypSpace 2 ↦ q.1 - τ₀) :=
    ((contDiff_id.sub contDiff_const).of_le le_top).contMDiff.comp contMDiff_fst
  have hsh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) k
      (fun q : ℝ × HypSpace 2 ↦ (q.1 - τ₀, q.2)) := hsub.prodMk contMDiff_snd
  have hcosh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) k
      (fun q : ℝ × HypSpace 2 ↦ Real.cosh (q.1 - τ₀)) :=
    (Real.contDiff_cosh.of_le le_top).contMDiff.comp hsub
  have hsinh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) k
      (fun q : ℝ × HypSpace 2 ↦ Real.sinh (q.1 - τ₀)) :=
    (Real.contDiff_sinh.of_le le_top).contMDiff.comp hsub
  rw [show (fun q : ℝ × HypSpace 2 ↦ hypWaveOp f g τ₀ q.1 q.2) = fun q ↦
      Real.cosh (q.1 - τ₀) * hypSphericalMean f (q.1 - τ₀) q.2 +
        Real.sinh (q.1 - τ₀) * hypRadialDerivMean f (q.1 - τ₀) q.2 +
        Real.sinh (q.1 - τ₀) * hypSphericalMean g (q.1 - τ₀) q.2 from
    funext fun q ↦ hypWaveOp_eq_expanded hf1 g τ₀ q.1 q.2]
  exact ((hcosh.mul ((contMDiff_hypSphericalMean hfk).comp hsh)).add
    (hsinh.mul ((contMDiff_hypRadialDerivMean hf).comp hsh))).add
      (hsinh.mul ((contMDiff_hypSphericalMean hg).comp hsh))

private lemma contDiff_hypSphericalMean_radius {m : ℕ} {k : ℕ∞} {f : HypSpace m → ℝ}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) k f) (p : HypSpace m) :
    ContDiff ℝ k (fun s ↦ hypSphericalMean f s p) := by
  have hc := (contDiff_hypSphericalMean_coords (k := k) hf).comp
    (contDiff_id.prodMk (contDiff_const (c := p.ofWithMetric)))
  simpa only [Function.comp_def, id_eq, toWithMetric_ofWithMetric] using hc

/-- Explicit time derivative (`HasDerivAt`) of `hypWaveOp` for `f ∈ C^2`, `g ∈ C^1`. -/
theorem hasDerivAt_hypWaveOp {f g : HypSpace 2 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 2 f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ) 1 g) (τ₀ τ : ℝ) (x : HypSpace 2) :
    HasDerivAt (fun s ↦ hypWaveOp f g τ₀ s x)
      (Real.sinh (τ - τ₀) * hypSphericalMean f (τ - τ₀) x +
        2 * Real.cosh (τ - τ₀) * deriv (fun t ↦ hypSphericalMean f t x) (τ - τ₀) +
        Real.sinh (τ - τ₀) * deriv (deriv (fun t ↦ hypSphericalMean f t x)) (τ - τ₀) +
        Real.cosh (τ - τ₀) * hypSphericalMean g (τ - τ₀) x +
        Real.sinh (τ - τ₀) * deriv (fun t ↦ hypSphericalMean g t x) (τ - τ₀)) τ := by
  have hf1 : ContMDiff (𝓡 3) 𝓘(ℝ) 1 f := hf.of_le (by norm_num)
  have hMf2 : ContDiff ℝ 2 (fun t ↦ hypSphericalMean f t x) :=
    contDiff_hypSphericalMean_radius hf x
  have hMg1 : ContDiff ℝ 1 (fun t ↦ hypSphericalMean g t x) :=
    contDiff_hypSphericalMean_radius hg x
  have hsub := (hasDerivAt_id' τ).sub_const τ₀
  have hsc {h : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt h a (τ - τ₀)) :
      HasDerivAt (fun s ↦ h (s - τ₀)) a τ := by
    simpa only [Function.comp_def, mul_one] using hd.comp τ hsub
  rw [show (fun s ↦ hypWaveOp f g τ₀ s x) = fun s ↦
      Real.cosh (s - τ₀) * hypSphericalMean f (s - τ₀) x +
        Real.sinh (s - τ₀) * deriv (fun t ↦ hypSphericalMean f t x) (s - τ₀) +
        Real.sinh (s - τ₀) * hypSphericalMean g (s - τ₀) x from funext fun s ↦ by
    rw [hypWaveOp_eq_expanded hf1, hypWaveOpExpanded_def, deriv_hypSphericalMean hf1]]
  refine ((((hsc (Real.hasDerivAt_cosh (τ - τ₀))).mul
      (hsc (hMf2.differentiable (by norm_num) (τ - τ₀)).hasDerivAt)).add
    ((hsc (Real.hasDerivAt_sinh (τ - τ₀))).mul
      (hsc (hMf2.deriv'.differentiable one_ne_zero (τ - τ₀)).hasDerivAt))).add
    ((hsc (Real.hasDerivAt_sinh (τ - τ₀))).mul
      (hsc (hMg1.differentiable one_ne_zero (τ - τ₀)).hasDerivAt))).congr_deriv (by ring)

/-- Explicit time derivative of `hypWaveOp` for `f ∈ C^2`, `g ∈ C^1`. -/
theorem deriv_hypWaveOp {f g : HypSpace 2 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 2 f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ) 1 g) (τ₀ τ : ℝ) (x : HypSpace 2) :
    deriv (fun s ↦ hypWaveOp f g τ₀ s x) τ =
      Real.sinh (τ - τ₀) * hypSphericalMean f (τ - τ₀) x +
        2 * Real.cosh (τ - τ₀) * deriv (fun t ↦ hypSphericalMean f t x) (τ - τ₀) +
        Real.sinh (τ - τ₀) * deriv (deriv (fun t ↦ hypSphericalMean f t x)) (τ - τ₀) +
        Real.cosh (τ - τ₀) * hypSphericalMean g (τ - τ₀) x +
        Real.sinh (τ - τ₀) * deriv (fun t ↦ hypSphericalMean g t x) (τ - τ₀) :=
  (hasDerivAt_hypWaveOp hf hg τ₀ τ x).deriv

/-- **Initial velocity evaluation.** `∂_τ K^H_{f,g}(τ₀, τ₀, x) = g x` for `f ∈ C^2`, `g ∈ C^1`. -/
theorem deriv_hypWaveOp_self {f g : HypSpace 2 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 2 f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ) 1 g) (τ₀ : ℝ) (x : HypSpace 2) :
    deriv (fun s ↦ hypWaveOp f g τ₀ s x) τ₀ = g x := by
  rw [deriv_hypWaveOp hf hg τ₀ τ₀ x, sub_self,
    deriv_hypSphericalMean_zero
      (hasDerivAt_hypSphericalMean (hf.of_le (by norm_num)) 0 x).differentiableAt]
  simp

private lemma hypRadialDerivMean_comp_smul {m : ℕ} (A : LorentzGroup m)
    {f : HypSpace m → ℝ} (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 1 f) (r : ℝ) (p : HypSpace m) :
    hypRadialDerivMean (fun z ↦ f (A • z)) r p = hypRadialDerivMean f r (A • p) := by
  have hfA : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 1 (fun z ↦ f (A • z)) := by
    rw [show (fun z ↦ f (A • z)) = f ∘ A.toIsom from funext fun z ↦ by simp [toIsom_apply]]
    exact hf.comp (A.toIsom.contMDiff.of_le (by simp))
  rw [← deriv_hypSphericalMean hfA, ← deriv_hypSphericalMean hf]
  congr 1; funext s; exact hypSphericalMean_comp_smul A f s p

private lemma second_fderiv_eq_deriv_deriv_line {m : ℕ} {G : HypVec m → ℝ}
    (hG : ContDiff ℝ 2 G) (u : HypVec m) :
    fderiv ℝ (fderiv ℝ G) 0 u u = deriv (deriv (fun t : ℝ ↦ G (t • u))) 0 := by
  have h1 : deriv (fun τ : ℝ ↦ G (τ • u)) = fun t ↦ fderiv ℝ G (t • u) u := funext fun t ↦
    ((hG.differentiable (by norm_num) (t • u)).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (hasDerivAt_id t).smul_const u)).deriv
  have hfd : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) 0) ((0 : ℝ) • u) := by
    rw [zero_smul]; exact ((hG.fderiv_right (by norm_num)).differentiable one_ne_zero 0).hasFDerivAt
  rw [h1]; exact ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt 0
    (hfd.comp_hasDerivAt (0 : ℝ)
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const u))).deriv.symm

private lemma hasDerivAt_deriv_deriv_swap_zero {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) (r : ℝ) :
    HasDerivAt (fun s ↦ deriv (deriv (fun t ↦ φ (s, t))) 0)
      (deriv (deriv (fun t ↦ fderiv ℝ φ (r, t) ((1 : ℝ), (0 : ℝ)))) 0) r := by
  have hD1 : ContDiff ℝ 2 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hD2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ φ)) := hD1.fderiv_right le_rfl
  set D2 := fderiv ℝ (fderiv ℝ φ); set D3 := fderiv ℝ D2
  set e1 : ℝ × ℝ := (1, 0); set e2 : ℝ × ℝ := (0, 1)
  let ev (w : ℝ × ℝ) := ContinuousLinearMap.apply ℝ ℝ w
  let ev1 (w : ℝ × ℝ) := ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) w
  have hd_t (s : ℝ) : deriv (fun t ↦ φ (s, t)) = fun t ↦ fderiv ℝ φ (s, t) e2 := funext fun t ↦
    ((hφ.differentiable (by norm_num) (s, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))).deriv
  have hd2_s (s : ℝ) : deriv (deriv (fun t ↦ φ (s, t))) 0 = D2 (s, 0) e2 e2 := by
    rw [hd_t]
    exact ((ev e2).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hD1.differentiable (by norm_num) (s, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const 0 s).prodMk (hasDerivAt_id' 0)))).deriv
  have hL : HasDerivAt (fun s ↦ deriv (deriv (fun t ↦ φ (s, t))) 0) (D3 (r, 0) e1 e2 e2) r := by
    simp_rw [hd2_s]
    exact (((ev e2).comp (ev1 e2)).hasFDerivAt.comp_hasDerivAt r
      ((hD2.differentiable one_ne_zero (r, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id' r).prodMk (hasDerivAt_const r (0 : ℝ)))))
  have hR : deriv (deriv (fun t ↦ fderiv ℝ φ (r, t) e1)) 0 = D3 (r, 0) e2 e2 e1 := by
    have h1 : deriv (fun t ↦ fderiv ℝ φ (r, t) e1) = fun t ↦ D2 (r, t) e2 e1 := funext fun t ↦
      ((ev e1).hasFDerivAt.comp_hasDerivAt t
        ((hD1.differentiable (by norm_num) (r, t)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_const t r).prodMk (hasDerivAt_id' t)))).deriv
    rw [h1]
    exact (((ev e1).comp (ev1 e2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hD2.differentiable one_ne_zero (r, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const 0 r).prodMk (hasDerivAt_id' 0)))).deriv
  refine hL.congr_deriv ?_; rw [hR]
  have hD2d := (hD2.differentiable one_ne_zero (r, (0 : ℝ))).hasFDerivAt
  have hsym2 : (fun q ↦ D2 q e1 e2) = fun q ↦ D2 q e2 e1 := funext fun q ↦
    (hφ.of_le (by norm_num) : ContDiff ℝ 2 φ).contDiffAt.isSymmSndFDerivAt (by simp) e1 e2
  have ha : HasFDerivAt (fun q ↦ D2 q e1 e2) (((ev e2).comp (ev1 e1)).comp (D3 (r, 0))) (r, 0) :=
    ((ev e2).comp (ev1 e1)).hasFDerivAt.comp (r, 0) hD2d
  have hb : HasFDerivAt (fun q ↦ D2 q e2 e1) (((ev e1).comp (ev1 e2)).comp (D3 (r, 0))) (r, 0) :=
    ((ev e1).comp (ev1 e2)).hasFDerivAt.comp (r, 0) hD2d
  rw [hsym2] at ha
  have hstep : D3 (r, 0) e2 e1 e2 = D3 (r, 0) e2 e2 e1 := by
    simpa [ev, ev1] using congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L e2) (ha.unique hb)
  rw [← hstep, hD1.contDiffAt.isSymmSndFDerivAt (x := (r, (0 : ℝ))) (by simp) e2 e1]

private lemma deriv_laplacian_prod_zero {m : ℕ} {H : ℝ × HypVec m → ℝ}
    (hH : ContDiff ℝ 3 H) (r : ℝ) :
    deriv (fun s ↦ Δ (fun v ↦ H (s, v)) 0) r =
      Δ (fun v ↦ fderiv ℝ H (r, v) ((1 : ℝ), (0 : HypVec m))) 0 := by
  set b := stdOrthonormalBasis ℝ (HypVec m)
  have hR_c2 : ContDiff ℝ 2 (fun v ↦ fderiv ℝ H (r, v) ((1 : ℝ), (0 : HypVec m))) :=
    ((hH.fderiv_right (by norm_num)).comp (contDiff_const.prodMk contDiff_id)).clm_apply
      contDiff_const
  have hterm (i : Fin (Module.finrank ℝ (HypVec m))) :
      HasDerivAt (fun s ↦ fderiv ℝ (fderiv ℝ (fun v ↦ H (s, v))) 0 (b i) (b i))
        (fderiv ℝ (fderiv ℝ (fun v ↦ fderiv ℝ H (r, v) ((1 : ℝ), (0 : HypVec m)))) 0
          (b i) (b i)) r := by
    set φ : ℝ × ℝ → ℝ := fun q ↦ H (q.1, q.2 • b i)
    have hφ : ContDiff ℝ 3 φ := hH.comp (contDiff_fst.prodMk (contDiff_snd.smul contDiff_const))
    have hφ_e1 (t : ℝ) :
        fderiv ℝ φ (r, t) ((1 : ℝ), (0 : ℝ)) =
          fderiv ℝ H (r, t • b i) ((1 : ℝ), (0 : HypVec m)) := by
      have h1 := (hH.differentiable (by norm_num) (r, t • b i)).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id' r).prodMk (hasDerivAt_const r (t • b i)))
      have h2 := (hφ.differentiable (by norm_num) (r, t)).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id' r).prodMk (hasDerivAt_const r t))
      exact h2.unique h1
    have hL_eq : (fun s ↦ fderiv ℝ (fderiv ℝ (fun v ↦ H (s, v))) 0 (b i) (b i)) =
        fun s ↦ deriv (deriv (fun t ↦ φ (s, t))) 0 := funext fun s ↦
      second_fderiv_eq_deriv_deriv_line
        ((hH.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)) (b i)
    rw [hL_eq, second_fderiv_eq_deriv_deriv_line hR_c2 (b i)]
    simpa only [hφ_e1] using hasDerivAt_deriv_deriv_swap_zero hφ r
  have hsum_eq : (fun s ↦ Δ (fun v ↦ H (s, v)) 0) =
      fun s ↦ ∑ i, fderiv ℝ (fderiv ℝ (fun v ↦ H (s, v))) 0 (b i) (b i) := funext fun s ↦ by
    rw [laplacian_eq_traceL, traceL_apply]
  rw [hsum_eq, (HasDerivAt.fun_sum fun i _ ↦ hterm i).deriv, laplacian_eq_traceL, traceL_apply]

/-- **Laplace–Beltrami commutation with the geodesic radial derivative mean.** For
`f ∈ C^3(HypSpace m, ℝ)`, `Δ_H (fun q ↦ R^H_f(r, q)) p = R^H_{Δ_H f}(r, p)`. -/
theorem laplaceBeltrami_hypRadialDerivMean {m : ℕ} {f : HypSpace m → ℝ}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 3 f) (r : ℝ) (p : HypSpace m) :
    laplaceBeltrami (𝓡 (m + 1)) (fun q ↦ hypRadialDerivMean f r q) p =
      hypRadialDerivMean (laplaceBeltrami (𝓡 (m + 1)) f) r p := by
  suffices h0 : ∀ (f₀ : HypSpace m → ℝ), ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 3 f₀ →
      laplaceBeltrami (𝓡 (m + 1)) (fun q ↦ hypRadialDerivMean f₀ r q) (hypOrigin m) =
        hypRadialDerivMean (laplaceBeltrami (𝓡 (m + 1)) f₀) r (hypOrigin m) by
    set B := boostTo p.ofWithMetric
    have hBp : B • hypOrigin m = p := by rw [boostTo_smul_hypOrigin, toWithMetric_ofWithMetric]
    have hfB : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 3 (f ∘ B.toIsom) :=
      hf.comp (B.toIsom.contMDiff.of_le (by simp))
    have hf1 : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 1 f := hf.of_le (by norm_num)
    have hf2 : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 f := hf.of_le (by norm_num)
    have hΔf1 : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 1 (laplaceBeltrami (𝓡 (m + 1)) f) :=
      contMDiff_laplaceBeltrami (n := 1) (m := ∞) (k := ∞) (by simp) (by simp)
        ((show (1 + 2 : ℕ∞ω) = 3 by norm_num) ▸ hf)
    have hR2 : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 (fun q ↦ hypRadialDerivMean f r q) :=
      (contMDiff_hypRadialDerivMean (k := 2) hf).comp (contMDiff_const.prodMk contMDiff_id)
    have h1 := B.toIsom.laplaceBeltrami_comp (φ := fun q ↦ hypRadialDerivMean f r q)
      (x := hypOrigin m) hR2.contMDiffAt
    rw [show (fun q ↦ hypRadialDerivMean f r q) ∘ B.toIsom =
        fun q ↦ hypRadialDerivMean (f ∘ B.toIsom) r q from funext fun q ↦ by
      simp only [Function.comp_apply, toIsom_apply]
      rw [← hypRadialDerivMean_comp_smul B hf1 r q]; congr 1; funext z; simp [toIsom_apply],
      toIsom_apply, hBp] at h1
    rw [← h1, h0 (f ∘ B.toIsom) hfB,
      show laplaceBeltrami (𝓡 (m + 1)) (f ∘ B.toIsom) =
        fun q ↦ laplaceBeltrami (𝓡 (m + 1)) f (B • q) from funext fun q ↦ by
        simpa only [toIsom_apply] using B.toIsom.laplaceBeltrami_comp hf2.contMDiffAt,
      hypRadialDerivMean_comp_smul B hΔf1 r (hypOrigin m), hBp]
  intro f₀ hf₀
  set H : ℝ × HypVec m → ℝ :=
    fun q ↦ hypSphericalMean f₀ q.1 (toWithMetric (hypMetric m) q.2)
  have hH3 : ContDiff ℝ 3 H := contDiff_hypSphericalMean_coords (k := 3) hf₀
  have hf₀1 : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 1 f₀ := hf₀.of_le (by norm_num)
  have hf₀2 : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 f₀ := hf₀.of_le (by norm_num)
  have hΔ1 : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 1 (laplaceBeltrami (𝓡 (m + 1)) f₀) :=
    contMDiff_laplaceBeltrami (n := 1) (m := ∞) (k := ∞) (by simp) (by simp)
      ((show (1 + 2 : ℕ∞ω) = 3 by norm_num) ▸ hf₀)
  have hR_eq : (fun q ↦ hypRadialDerivMean f₀ r q) =
      (fun v ↦ fderiv ℝ H (r, v) ((1 : ℝ), (0 : HypVec m))) ∘ ofWithMetric := funext fun q ↦ by
    have hd := (hH3.differentiable (by norm_num) (r, q.ofWithMetric)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r q.ofWithMetric))
    exact (hasDerivAt_hypSphericalMean hf₀1 r q).unique (by
      simpa only [H, Function.comp_def, toWithMetric_ofWithMetric] using hd)
  have hR_c2 : ContDiffAt ℝ 2 (fun v ↦ fderiv ℝ H (r, v) ((1 : ℝ), (0 : HypVec m))) 0 :=
    (((hH3.fderiv_right (by norm_num)).comp (contDiff_const.prodMk contDiff_id)).clm_apply
      contDiff_const).contDiffAt
  have hlap_eq : (fun s ↦ Δ (fun v ↦ H (s, v)) 0) =
      fun s ↦ hypSphericalMean (laplaceBeltrami (𝓡 (m + 1)) f₀) s (hypOrigin m) := funext fun s ↦ by
    have hM2 : ContDiffAt ℝ 2 (fun v ↦ H (s, v)) 0 :=
      ((hH3.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)).contDiffAt
    have h1 := hypSpace_laplaceBeltrami_comp_ofWithMetric_hypOrigin hM2
    rw [show (fun v ↦ H (s, v)) ∘ ofWithMetric = fun q ↦ hypSphericalMean f₀ s q from
      funext fun q ↦ by simp [H]] at h1
    rw [← h1, laplaceBeltrami_hypSphericalMean hf₀2 s (hypOrigin m)]
  rw [hR_eq, hypSpace_laplaceBeltrami_comp_ofWithMetric_hypOrigin hR_c2,
    ← deriv_laplacian_prod_zero hH3 r, hlap_eq, deriv_hypSphericalMean hΔ1 r (hypOrigin m)]

/-- **Classical conformal wave Cauchy problem on `ℍ³`.** For `f ∈ C^3(HypSpace 2, ℝ)` and
`g ∈ C^2(HypSpace 2, ℝ)`, `u(τ, x) = hypWaveOp f g τ₀ τ x` satisfies
`∂_τ² u - Δ_H u - u = 0` everywhere on `ℝ × HypSpace 2`. -/
theorem hypWaveOp_waveEq {f g : HypSpace 2 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 3 f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ) 2 g) (τ₀ τ : ℝ) (x : HypSpace 2) :
    deriv (deriv (fun s ↦ hypWaveOp f g τ₀ s x)) τ -
      laplaceBeltrami (𝓡 3) (fun y ↦ hypWaveOp f g τ₀ τ y) x -
      hypWaveOp f g τ₀ τ x = 0 := by
  have hf2 : ContMDiff (𝓡 3) 𝓘(ℝ) 2 f := hf.of_le (by norm_num)
  have hf1 : ContMDiff (𝓡 3) 𝓘(ℝ) 1 f := hf.of_le (by norm_num)
  have hg1 : ContMDiff (𝓡 3) 𝓘(ℝ) 1 g := hg.of_le (by norm_num)
  have hΔf1 : ContMDiff (𝓡 3) 𝓘(ℝ) 1 (laplaceBeltrami (𝓡 3) f) :=
    contMDiff_laplaceBeltrami (n := 1) (m := ∞) (k := ∞) (by simp) (by simp)
      ((show (1 + 2 : ℕ∞ω) = 3 by norm_num) ▸ hf)
  set u₁ : ℝ → HypSpace 2 → ℝ :=
    fun s y ↦ deriv (fun t ↦ Real.sinh (t - τ₀) * hypSphericalMean f (t - τ₀) y) s
  set u₂ : ℝ → HypSpace 2 → ℝ := fun s y ↦ Real.sinh (s - τ₀) * hypSphericalMean g (s - τ₀) y
  have hu₁_eq (s : ℝ) : u₁ s x = deriv (fun t ↦ Real.sinh t * hypSphericalMean f t x) (s - τ₀) := by
    simpa only [u₁, Function.comp_def] using
      deriv_comp_sub_const (f := fun t ↦ Real.sinh t * hypSphericalMean f t x) τ₀ s
  have hu₁_d1 (s : ℝ) : HasDerivAt (fun t ↦ u₁ t x)
      (Real.sinh (s - τ₀) * (hypSphericalMean (laplaceBeltrami (𝓡 3) f) (s - τ₀) x +
        hypSphericalMean f (s - τ₀) x)) s := by
    simpa only [Function.comp_def, ← hu₁_eq, mul_one] using
      (hasDerivAt_deriv_sinh_mul_hypSphericalMean_three hf2 x (s - τ₀)).comp s
        ((hasDerivAt_id' s).sub_const τ₀)
  have hu₁_d2 : HasDerivAt (deriv (fun t ↦ u₁ t x))
      ((Real.cosh (τ - τ₀) * hypSphericalMean (laplaceBeltrami (𝓡 3) f) (τ - τ₀) x +
          Real.sinh (τ - τ₀) * hypRadialDerivMean (laplaceBeltrami (𝓡 3) f) (τ - τ₀) x) +
        (Real.cosh (τ - τ₀) * hypSphericalMean f (τ - τ₀) x +
          Real.sinh (τ - τ₀) * hypRadialDerivMean f (τ - τ₀) x)) τ := by
    rw [show deriv (fun t ↦ u₁ t x) =
        fun s ↦ Real.sinh (s - τ₀) * hypSphericalMean (laplaceBeltrami (𝓡 3) f) (s - τ₀) x +
          Real.sinh (s - τ₀) * hypSphericalMean f (s - τ₀) x from funext fun s ↦ by
      rw [(hu₁_d1 s).deriv, mul_add]]
    exact (hasDerivAt_sinh_mul_hypSphericalMean hΔf1 τ₀ τ x).add
      (hasDerivAt_sinh_mul_hypSphericalMean hf1 τ₀ τ x)
  have hu₂_d2 : HasDerivAt (deriv (fun t ↦ u₂ t x))
      (Real.sinh (τ - τ₀) * (hypSphericalMean (laplaceBeltrami (𝓡 3) g) (τ - τ₀) x +
        hypSphericalMean g (τ - τ₀) x)) τ := by
    rw [show deriv (fun t ↦ u₂ t x) =
        fun s ↦ deriv (fun t ↦ Real.sinh t * hypSphericalMean g t x) (s - τ₀) from
      funext fun s ↦ by
        simpa only [u₂, Function.comp_def] using
          deriv_comp_sub_const (f := fun t ↦ Real.sinh t * hypSphericalMean g t x) τ₀ s]
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_deriv_sinh_mul_hypSphericalMean_three hg x (τ - τ₀)).comp τ
        ((hasDerivAt_id' τ).sub_const τ₀)
  have hu_d1 : deriv (fun t ↦ hypWaveOp f g τ₀ t x) =
      deriv (fun t ↦ u₁ t x) + deriv (fun t ↦ u₂ t x) := funext fun s ↦
    deriv_add (hu₁_d1 s).differentiableAt
      (hasDerivAt_sinh_mul_hypSphericalMean hg1 τ₀ s x).differentiableAt
  set c : ℝ := Real.cosh (τ - τ₀); set s : ℝ := Real.sinh (τ - τ₀)
  set Mf : HypSpace 2 → ℝ := fun y ↦ hypSphericalMean f (τ - τ₀) y
  set Rf : HypSpace 2 → ℝ := fun y ↦ hypRadialDerivMean f (τ - τ₀) y
  set Mg : HypSpace 2 → ℝ := fun y ↦ hypSphericalMean g (τ - τ₀) y
  have hMf : ContMDiff (𝓡 3) 𝓘(ℝ) 2 Mf :=
    (contMDiff_hypSphericalMean hf2).comp (contMDiff_const.prodMk contMDiff_id)
  have hRf : ContMDiff (𝓡 3) 𝓘(ℝ) 2 Rf :=
    (contMDiff_hypRadialDerivMean (k := 2) hf).comp (contMDiff_const.prodMk contMDiff_id)
  have hMg : ContMDiff (𝓡 3) 𝓘(ℝ) 2 Mg :=
    (contMDiff_hypSphericalMean hg).comp (contMDiff_const.prodMk contMDiff_id)
  have hcMf : ContMDiff (𝓡 3) 𝓘(ℝ) 2 (c • Mf) := contMDiff_const.mul hMf
  have hsRf : ContMDiff (𝓡 3) 𝓘(ℝ) 2 (s • Rf) := contMDiff_const.mul hRf
  have hsMg : ContMDiff (𝓡 3) 𝓘(ℝ) 2 (s • Mg) := contMDiff_const.mul hMg
  have hfun : (fun y ↦ hypWaveOp f g τ₀ τ y) = (c • Mf + s • Rf) + s • Mg :=
    funext fun y ↦ by rw [hypWaveOp_eq_expanded hf1, hypWaveOpExpanded_def]; rfl
  rw [hu_d1, (hu₁_d2.add hu₂_d2).deriv, hfun,
    laplaceBeltrami_add (𝓡 3) (hcMf.add hsRf) hsMg x, laplaceBeltrami_add (𝓡 3) hcMf hsRf x,
    laplaceBeltrami_smul (𝓡 3) c hMf x, laplaceBeltrami_smul (𝓡 3) s hRf x,
    laplaceBeltrami_smul (𝓡 3) s hMg x,
    laplaceBeltrami_hypSphericalMean hf2 (τ - τ₀) x,
    laplaceBeltrami_hypRadialDerivMean hf (τ - τ₀) x,
    laplaceBeltrami_hypSphericalMean hg (τ - τ₀) x,
    hypWaveOp_eq_expanded hf1, hypWaveOpExpanded_def]
  simp only [c, s]; ring

/-- **Classical conformal wave equation with zero initial position** (`g ∈ C^2`). -/
theorem hypWaveOp_zero_waveEq {g : HypSpace 2 → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ) 2 g)
    (τ₀ τ : ℝ) (x : HypSpace 2) :
    deriv (deriv (fun s ↦ hypWaveOp 0 g τ₀ s x)) τ -
      laplaceBeltrami (𝓡 3) (fun y ↦ hypWaveOp 0 g τ₀ τ y) x -
      hypWaveOp 0 g τ₀ τ x = 0 :=
  hypWaveOp_waveEq contMDiff_const hg τ₀ τ x

private lemma continuous_hypWaveOp_zero {f g : HypSpace 2 → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 1 f) (hg : Continuous g) (x : HypSpace 2) :
    Continuous fun r : ℝ ↦ hypWaveOp f g 0 r x :=
  (contMDiff_hypWaveOp (k := 0) hf (contMDiff_zero_iff.mpr hg) 0).continuous.comp
    (continuous_id.prodMk continuous_const)

private lemma continuous_deriv_hypWaveOp_zero {f g : HypSpace 2 → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 2 f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ) 1 g) (x : HypSpace 2) :
    Continuous fun r : ℝ ↦ deriv (fun s ↦ hypWaveOp f g 0 s x) r := by
  have hMf2 : ContDiff ℝ 2 (fun t ↦ hypSphericalMean f t x) :=
    contDiff_hypSphericalMean_radius hf x
  have hMg1 : ContDiff ℝ 1 (fun t ↦ hypSphericalMean g t x) :=
    contDiff_hypSphericalMean_radius hg x
  rw [show (fun r : ℝ ↦ deriv (fun s ↦ hypWaveOp f g 0 s x) r) = fun r ↦
      Real.sinh r * hypSphericalMean f r x +
        2 * Real.cosh r * deriv (fun t ↦ hypSphericalMean f t x) r +
        Real.sinh r * deriv (deriv (fun t ↦ hypSphericalMean f t x)) r +
        Real.cosh r * hypSphericalMean g r x +
        Real.sinh r * deriv (fun t ↦ hypSphericalMean g t x) r from
    funext fun r ↦ by simpa only [sub_zero] using deriv_hypWaveOp hf hg 0 r x]
  exact ((((Real.continuous_sinh.mul hMf2.continuous).add
    ((continuous_const.mul Real.continuous_cosh).mul (hMf2.continuous_deriv (by norm_num)))).add
    (Real.continuous_sinh.mul (hMf2.deriv'.continuous_deriv le_rfl))).add
    (Real.continuous_cosh.mul hMg1.continuous)).add
    (Real.continuous_sinh.mul (hMg1.continuous_deriv le_rfl))

private lemma tendsto_sub_nhdsWithin_zero (τ : ℝ) :
    Tendsto (fun τ₀ : ℝ ↦ τ - τ₀) (𝓝[>] 0) (𝓝 τ) := by
  simpa only [sub_zero] using
    ((continuous_sub_left τ).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/-- **Singular initial-time limit for the hyperbolic wave solution** (`τ₀ → 0⁺`, `C^1 × C^0`). -/
theorem tendsto_hypWaveOp_initialTime {f g : HypSpace 2 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 1 f)
    (hg : Continuous g) (τ : ℝ) (x : HypSpace 2) :
    Tendsto (fun τ₀ ↦ hypWaveOp f g τ₀ τ x) (𝓝[>] 0) (𝓝 (hypWaveOp f g 0 τ x)) := by
  simpa only [Function.comp_def, ← hypWaveOp_shift] using
    ((continuous_hypWaveOp_zero hf hg x).continuousAt (x := τ)).tendsto.comp
      (tendsto_sub_nhdsWithin_zero τ)

/-- **Singular initial-time limit for the time derivative** (`τ₀ → 0⁺`, `C^2 × C^1`). -/
theorem tendsto_deriv_hypWaveOp_initialTime {f g : HypSpace 2 → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 2 f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ) 1 g) (τ : ℝ) (x : HypSpace 2) :
    Tendsto (fun τ₀ ↦ deriv (fun s ↦ hypWaveOp f g τ₀ s x) τ)
      (𝓝[>] 0) (𝓝 (deriv (fun s ↦ hypWaveOp f g 0 s x) τ)) := by
  have hshift (τ₀ : ℝ) : deriv (fun s ↦ hypWaveOp f g τ₀ s x) τ =
      deriv (fun s ↦ hypWaveOp f g 0 s x) (τ - τ₀) := by
    rw [deriv_hypWaveOp hf hg τ₀ τ x, deriv_hypWaveOp hf hg 0 (τ - τ₀) x, sub_zero]
  simpa only [Function.comp_def, ← hshift] using
    ((continuous_deriv_hypWaveOp_zero hf hg x).continuousAt (x := τ)).tendsto.comp
      (tendsto_sub_nhdsWithin_zero τ)

/-- **Two-sided Cauchy position limit at `τ = 0`** (`C^1 × C^0`). -/
theorem tendsto_hypWaveOp_zero {f g : HypSpace 2 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 1 f)
    (hg : Continuous g) (x : HypSpace 2) :
    Tendsto (fun τ ↦ hypWaveOp f g 0 τ x) (𝓝 0) (𝓝 (f x)) := by
  rw [← hypWaveOp_self hf g 0 x]
  exact (continuous_hypWaveOp_zero hf hg x).continuousAt.tendsto

/-- **Right-hand Cauchy position limit at `τ = 0`** (`C^1 × C^0`). -/
theorem tendsto_hypWaveOp_zero_right {f g : HypSpace 2 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 1 f)
    (hg : Continuous g) (x : HypSpace 2) :
    Tendsto (fun τ ↦ hypWaveOp f g 0 τ x) (𝓝[>] 0) (𝓝 (f x)) :=
  (tendsto_hypWaveOp_zero hf hg x).mono_left nhdsWithin_le_nhds

/-- **Two-sided Cauchy velocity limit at `τ = 0`** (`C^2 × C^1`). -/
theorem tendsto_deriv_hypWaveOp_zero {f g : HypSpace 2 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 2 f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ) 1 g) (x : HypSpace 2) :
    Tendsto (fun τ ↦ deriv (fun s ↦ hypWaveOp f g 0 s x) τ) (𝓝 0) (𝓝 (g x)) := by
  rw [← deriv_hypWaveOp_self hf hg 0 x]
  exact (continuous_deriv_hypWaveOp_zero hf hg x).continuousAt.tendsto

/-- **Right-hand Cauchy velocity limit at `τ = 0`** (`C^2 × C^1`). -/
theorem tendsto_deriv_hypWaveOp_zero_right {f g : HypSpace 2 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 2 f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ) 1 g) (x : HypSpace 2) :
    Tendsto (fun τ ↦ deriv (fun s ↦ hypWaveOp f g 0 s x) τ) (𝓝[>] 0) (𝓝 (g x)) :=
  (tendsto_deriv_hypWaveOp_zero hf hg x).mono_left nhdsWithin_le_nhds

end CauchyProblem

/-! ### Geodesic sphere–ball cap bound, exponential decay, and sharp Huygens principle -/

section CapDecayHuygens

private lemma hypTime_eq_cosh_hypDist (q : HypSpace 2) :
    hypTime q.ofWithMetric = Real.cosh (hypDist (hypOrigin 2) q) := by
  have hsq : hypTime q.ofWithMetric ^ 2 = Real.cosh (hypDist (hypOrigin 2) q) ^ 2 := by
    rw [hypTime_sq, ← sinh_hypDist_hypOrigin]
    linarith [Real.cosh_sq_sub_sinh_sq (hypDist (hypOrigin 2) q)]
  nlinarith [hypTime_pos q.ofWithMetric, Real.cosh_pos (hypDist (hypOrigin 2) q)]

private lemma hypCap_alg_subcase_small_d {d R : ℝ} (hd : 0 < d) (hdR : d < R) :
    Real.sinh (d + R) * (Real.cosh R - Real.cosh (R - d)) ≤
      2 * Real.sinh d * Real.sinh R ^ 2 := by
  set A : ℝ := Real.exp R; set B : ℝ := Real.exp d
  have hA : 0 < A := Real.exp_pos R; have hB : 0 < B := Real.exp_pos d
  have hB1 : 1 < B := by simpa [B] using Real.one_lt_exp_iff.mpr hd
  have hBA : B < A := Real.exp_lt_exp.mpr hdR
  set u : ℝ := A ^ 2 - B ^ 2
  have hu : 0 < u := by nlinarith
  have hpoly : 0 ≤ B * u ^ 2 + u * (B - 1) * (3 * B ^ 2 + B - 1) +
      2 * B ^ 2 * (B - 1) ^ 2 * (B + 1) := by
    have h3 : 0 < 3 * B ^ 2 + B - 1 := by nlinarith
    positivity
  have hident : B * (B ^ 2 - 1) * (A ^ 2 - 1) ^ 2 - (A ^ 2 * B ^ 2 - 1) * (A ^ 2 - B) * (B - 1) =
      (B - 1) * (B * u ^ 2 + u * (B - 1) * (3 * B ^ 2 + B - 1) +
        2 * B ^ 2 * (B - 1) ^ 2 * (B + 1)) := by dsimp only [u]; ring
  have hnum : (A ^ 2 * B ^ 2 - 1) * (A ^ 2 - B) * (B - 1) ≤ B * (B ^ 2 - 1) * (A ^ 2 - 1) ^ 2 := by
    have := mul_nonneg (show 0 ≤ B - 1 by linarith) hpoly; linarith
  simp only [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_add, Real.exp_sub]
  change (B * A - (B * A)⁻¹) / 2 * ((A + A⁻¹) / 2 - (A / B + (A / B)⁻¹) / 2) ≤
    2 * ((B - B⁻¹) / 2) * ((A - A⁻¹) / 2) ^ 2
  rw [← sub_nonneg, show 2 * ((B - B⁻¹) / 2) * ((A - A⁻¹) / 2) ^ 2 -
      (B * A - (B * A)⁻¹) / 2 * ((A + A⁻¹) / 2 - (A / B + (A / B)⁻¹) / 2) =
      (B * (B ^ 2 - 1) * (A ^ 2 - 1) ^ 2 - (A ^ 2 * B ^ 2 - 1) * (A ^ 2 - B) * (B - 1)) /
        (4 * A ^ 2 * B ^ 2) by field_simp [hA.ne', hB.ne']; ring]
  exact div_nonneg (by linarith) (by positivity)

private lemma hypCap_alg_ineq {r R d : ℝ} (hR : 0 ≤ R) (hRr : R < r) (hd : 0 < d)
    (hcosh : Real.cosh (r - d) ≤ Real.cosh R) :
    Real.sinh r * (Real.cosh R - Real.cosh (r - d)) ≤ 2 * Real.sinh d * Real.sinh R ^ 2 := by
  set w : ℝ := r - d
  have hsd : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd
  have hw_le : w ≤ R := (le_abs_self w).trans (by
    have h1 := Real.cosh_le_cosh.mp hcosh; rwa [abs_of_nonneg hR] at h1)
  have hcw1 : 1 ≤ Real.cosh w := Real.one_le_cosh w
  have hcR1 : 1 ≤ Real.cosh R := Real.one_le_cosh R
  have hshR_sq : Real.sinh R ^ 2 = Real.cosh R ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq R]
  have hsr_eq : Real.sinh r = Real.sinh d * Real.cosh w + Real.cosh d * Real.sinh w := by
    rw [show r = d + w by ring, Real.sinh_add]
  rcases le_or_gt w 0 with hw0 | hw0
  · have hsw0 : Real.sinh w ≤ 0 := Real.sinh_nonpos_iff.mpr hw0
    have hsr_le : Real.sinh r ≤ Real.sinh d * Real.cosh w := by nlinarith [Real.cosh_pos d]
    have hcw_bound : Real.cosh w * (Real.cosh R - Real.cosh w) ≤ Real.sinh R ^ 2 := by
      nlinarith [hshR_sq, hcosh]
    nlinarith [sq_nonneg (Real.sinh R)]
  · rcases le_or_gt R d with hRd | hdR
    · have hsub : 0 ≤ Real.sinh (d - R) := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hRd)
      rw [Real.sinh_sub] at hsub
      have hsr_le : Real.sinh r ≤ 2 * Real.sinh d * Real.cosh R := by
        have hsw : Real.sinh w ≤ Real.sinh R := Real.sinh_le_sinh.mpr hw_le
        nlinarith [Real.cosh_pos d, hcosh]
      have hc_bound : Real.cosh R * (Real.cosh R - Real.cosh w) ≤ Real.sinh R ^ 2 := by
        nlinarith [hshR_sq]
      nlinarith
    · have hsr_le : Real.sinh r ≤ Real.sinh (d + R) := Real.sinh_le_sinh.mpr (by linarith)
      have hcw_ge : Real.cosh (R - d) ≤ Real.cosh w := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith), abs_of_nonneg hw0.le]; linarith
      calc Real.sinh r * (Real.cosh R - Real.cosh w)
          ≤ Real.sinh (d + R) * (Real.cosh R - Real.cosh (R - d)) :=
            mul_le_mul hsr_le (by linarith) (by linarith) (Real.sinh_nonneg_iff.mpr (by linarith))
        _ ≤ 2 * Real.sinh d * Real.sinh R ^ 2 := hypCap_alg_subcase_small_d hd hdR

/-- **Normalized hyperbolic geodesic sphere–ball intersection bound (`toSphere`, `ℝ≥0∞`).**
For `r > 0`, `R ≥ 0`, and `x, x₀ : HypSpace 2`, the unit-sphere measure of directions whose
length-`r` geodesic from `x` lands in `hypClosedBall x₀ R` is at most
`4π min(1, sinh² R / sinh² r)`. -/
theorem toSphere_hypGeodesicSphere_inter_hypClosedBall_le {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (x x₀ : HypSpace 2) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        {θ : HypSphere 2 | riemannianExp (𝓡 3) (HypSpace 2) x
          (r • hypOriginFrame x (θ : EuclideanSpace ℝ (Fin 3))) ∈ hypClosedBall x₀ R} ≤
      ENNReal.ofReal (4 * Real.pi * min 1 (Real.sinh R ^ 2 / Real.sinh r ^ 2)) := by
  set S : Set (HypSphere 2) :=
    {θ | riemannianExp (𝓡 3) (HypSpace 2) x (r • hypOriginFrame x ↑θ) ∈ hypClosedBall x₀ R}
  have hsr : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hsR : 0 ≤ Real.sinh R := Real.sinh_nonneg_iff.mpr hR
  rcases le_or_gt r R with hrR | hRr
  · have hle : Real.sinh r ≤ Real.sinh R := Real.sinh_le_sinh.mpr hrR
    rw [min_eq_left ((one_le_div (sq_pos_of_pos hsr)).mpr (pow_le_pow_left₀ hsr.le hle 2)),
      mul_one, ← toSphere_univ_of_finrank_three (E := HypVec 2) (by simp)]
    exact measure_mono (subset_univ S)
  · have hlt : Real.sinh R ≤ Real.sinh r := Real.sinh_le_sinh.mpr hRr.le
    rw [min_eq_right ((div_le_one (sq_pos_of_pos hsr)).mpr (pow_le_pow_left₀ hsR hlt 2))]
    set B := boostTo x.ofWithMetric; set q : HypSpace 2 := B⁻¹ • x₀
    set d : ℝ := hypDist (hypOrigin 2) q
    have hS_q (θ : HypSphere 2) : θ ∈ S ↔
        hypDist q (toWithMetric (hypMetric 2) (Real.sinh r • (θ : HypVec 2))) ≤ R := by
      simp only [S, mem_ofPred_eq, mem_hypClosedBall, riemannianExp_hypOriginFrame]
      rw [← hypDist_smul B⁻¹ x₀, inv_smul_smul]
    rcases eq_or_lt_of_le (hypDist_nonneg (hypOrigin 2) q) with hd0 | hd_pos
    · have hq0 : q = hypOrigin 2 := (hypDist_eq_zero.mp hd0.symm).symm
      have hSe : S = ∅ := by
        ext θ; simp only [hS_q, hq0, mem_empty_iff_false, iff_false, not_le]
        rw [hypDist_hypOrigin, ofWithMetric_toWithMetric, norm_smul, hypSphere_norm θ, mul_one,
          Real.norm_of_nonneg hsr.le, Real.arsinh_sinh]; exact hRr
      rw [hSe, measure_empty]; exact bot_le
    · have hsd : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd_pos
      have hqnorm : ‖q.ofWithMetric‖ = Real.sinh d := (sinh_hypDist_hypOrigin q).symm
      set u : HypVec 2 := (Real.sinh d)⁻¹ • q.ofWithMetric
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsd.le), hqnorm, inv_mul_cancel₀ hsd.ne']
      set t : ℝ := (Real.cosh r * Real.cosh d - Real.cosh R) / (Real.sinh r * Real.sinh d)
      have hScap : S = closedSphericalCap u t := by
        ext θ; rw [hS_q, mem_closedSphericalCap]
        have hcosh_iff : hypDist q (toWithMetric (hypMetric 2) (Real.sinh r • ↑θ)) ≤ R ↔
            Real.cosh (hypDist q (toWithMetric (hypMetric 2) (Real.sinh r • ↑θ))) ≤
              Real.cosh R := by
          rw [Real.cosh_le_cosh, abs_of_nonneg (hypDist_nonneg _ _), abs_of_nonneg hR]
        have htime_θ : hypTime (Real.sinh r • (θ : HypVec 2)) = Real.cosh r := by
          rw [hypTime_def, norm_smul, hypSphere_norm θ, mul_one, Real.norm_of_nonneg hsr.le,
            show 1 + Real.sinh r ^ 2 = Real.cosh r ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq r],
            Real.sqrt_sq (Real.cosh_pos r).le]
        have hlaw : Real.cosh (hypDist q (toWithMetric (hypMetric 2) (Real.sinh r • ↑θ))) =
            Real.cosh r * Real.cosh d -
              Real.sinh r * Real.sinh d * ⟪(θ : HypVec 2), u⟫_ℝ := by
          rw [cosh_hypDist_eq, ofWithMetric_toWithMetric, hypTime_eq_cosh_hypDist q, htime_θ,
            inner_smul_right, real_inner_comm (θ : HypVec 2),
            show ⟪(θ : HypVec 2), u⟫_ℝ = (Real.sinh d)⁻¹ * ⟪(θ : HypVec 2), q.ofWithMetric⟫_ℝ by
              rw [real_inner_smul_right]]
          change Real.cosh d * Real.cosh r - Real.sinh r * ⟪(θ : HypVec 2), q.ofWithMetric⟫_ℝ = _
          field_simp [hsd.ne']
        rw [hcosh_iff, hlaw, div_le_iff₀ (mul_pos hsr hsd)]
        constructor <;> intro h <;> linarith
      rw [hScap]
      rcases lt_or_ge 1 t with ht1 | ht1
      · rw [closedSphericalCap_eq_empty_of_one_lt ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩ ht1,
          measure_empty]; exact bot_le
      · have ht_ge : -1 ≤ t := by
          rw [le_div_iff₀ (mul_pos hsr hsd)]
          have hadd : Real.cosh R ≤ Real.cosh (r + d) := by
            rw [Real.cosh_le_cosh, abs_of_nonneg hR, abs_of_nonneg (by linarith)]; linarith
          rw [Real.cosh_add] at hadd; linarith
        rw [toSphere_closedSphericalCap_of_finrank_three (E := HypVec 2) (by simp) hu ⟨ht_ge, ht1⟩]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1mt : 1 - t = (Real.cosh R - Real.cosh (r - d)) / (Real.sinh r * Real.sinh d) := by
          dsimp only [t]; rw [Real.cosh_sub]; field_simp [hsr.ne', hsd.ne']; ring
        have hcosh_le : Real.cosh (r - d) ≤ Real.cosh R := by
          have := (div_le_one (mul_pos hsr hsd)).mp ht1; rw [Real.cosh_sub]; linarith
        have halg := hypCap_alg_ineq hR hRr hd_pos hcosh_le
        have hdiv : (Real.cosh R - Real.cosh (r - d)) / (Real.sinh r * Real.sinh d) ≤
            2 * (Real.sinh R ^ 2 / Real.sinh r ^ 2) := by
          rw [div_le_iff₀ (mul_pos hsr hsd),
            show 2 * (Real.sinh R ^ 2 / Real.sinh r ^ 2) * (Real.sinh r * Real.sinh d) =
              2 * Real.sinh d * Real.sinh R ^ 2 / Real.sinh r by field_simp [hsr.ne'],
            le_div_iff₀ hsr]
          linarith
        rw [h1mt]; nlinarith [Real.pi_pos]

/-- **Normalized hyperbolic geodesic sphere–ball intersection bound (`toSphere.real`).** -/
theorem toSphere_real_hypGeodesicSphere_inter_hypClosedBall_le {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (x x₀ : HypSpace 2) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real
        {θ : HypSphere 2 | riemannianExp (𝓡 3) (HypSpace 2) x
          (r • hypOriginFrame x (θ : EuclideanSpace ℝ (Fin 3))) ∈ hypClosedBall x₀ R} ≤
      4 * Real.pi * min 1 (Real.sinh R ^ 2 / Real.sinh r ^ 2) := by
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (toSphere_hypGeodesicSphere_inter_hypClosedBall_le hr hR x x₀)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (by positivity) (le_min zero_le_one (by positivity))))

/-- **Hyperbolic geodesic sphere–ball surface area bound (`ℝ≥0∞`).** For `r > 0`, `R ≥ 0`, and
`x, x₀ : HypSpace 2`, `hypGeodesicSphereMeasure x r (hypClosedBall x₀ R) ≤
4π min(sinh² r, sinh² R)`. -/
theorem hypGeodesicSphereMeasure_hypClosedBall_le {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (x x₀ : HypSpace 2) :
    hypGeodesicSphereMeasure x r (hypClosedBall x₀ R) ≤
      ENNReal.ofReal (4 * Real.pi * min (Real.sinh r ^ 2) (Real.sinh R ^ 2)) := by
  have hsr : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  rw [hypGeodesicSphereMeasure_apply_frame x r (hypOriginFrame x)
    (measurableSet_hypClosedBall x₀ R)]
  have hcap := toSphere_hypGeodesicSphere_inter_hypClosedBall_le hr hR x x₀
  refine (mul_le_mul_right hcap _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg (Real.sinh r))]; congr 1
  rw [← mul_assoc, mul_comm (Real.sinh r ^ 2), mul_assoc,
    mul_min_of_nonneg _ _ (sq_nonneg (Real.sinh r)), mul_one,
    mul_div_cancel₀ _ (sq_pos_of_pos hsr).ne']

/-- **Hyperbolic geodesic sphere–ball surface area bound (real-valued).** -/
theorem hypGeodesicSphereMeasure_real_hypClosedBall_le {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (x x₀ : HypSpace 2) :
    (hypGeodesicSphereMeasure x r).real (hypClosedBall x₀ R) ≤
      4 * Real.pi * min (Real.sinh r ^ 2) (Real.sinh R ^ 2) := by
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hypGeodesicSphereMeasure_hypClosedBall_le hr hR x x₀)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (by positivity) (le_min (sq_nonneg _) (sq_nonneg _))))

private lemma norm_curveVelocity_exp_originFrame (p : HypSpace 2) (r : ℝ) (θ : HypSphere 2) :
    ‖curveVelocity (𝓡 3) (fun s ↦ riemannianExp (𝓡 3) (HypSpace 2) p
      (s • hypOriginFrame p (θ : EuclideanSpace ℝ (Fin 3)))) r‖ = 1 := by
  let B := (boostTo p.ofWithMetric).toIsom
  let γ₀ : ℝ → HypSpace 2 := fun s ↦ toWithMetric (hypMetric 2) (Real.sinh s • (θ : HypVec 2))
  have hγ_eq : (fun s ↦ riemannianExp (𝓡 3) (HypSpace 2) p (s • hypOriginFrame p ↑θ)) = B ∘ γ₀ :=
    funext fun s ↦ by simpa [B, γ₀] using riemannianExp_hypOriginFrame p s θ
  have hγ₀_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ₀ r :=
    (contMDiff_toWithMetric.comp
      ((Real.contDiff_sinh (n := ∞)).smul contDiff_const).contMDiff).mdifferentiable (by simp) r
  have hvel_B : curveVelocity (𝓡 3) (B ∘ γ₀) r =
      mfderiv (𝓡 3) (𝓡 3) B (γ₀ r) (curveVelocity (𝓡 3) γ₀ r) := by
    let e1 : TangentSpace 𝓘(ℝ, ℝ) r := (NormedSpace.fromTangentSpace r).symm 1
    rw [curveVelocity_apply, curveVelocity_apply]
    exact mfderiv_comp_apply r (B.contMDiff.mdifferentiable (by simp) (γ₀ r)) hγ₀_md e1
  have hnorm_B : ∀ γ : ℝ → HypSpace 2, γ = B ∘ γ₀ →
      ‖curveVelocity (𝓡 3) γ r‖ = ‖curveVelocity (𝓡 3) γ₀ r‖ := by
    rintro _ rfl; rw [hvel_B, B.norm_mfderiv]
  rw [hnorm_B _ hγ_eq]
  have hcast : tangentSpaceCastModel (𝓡 3) (γ₀ r) (curveVelocity (𝓡 3) γ₀ r) =
      Real.cosh r • (θ : HypVec 2) := by
    rw [tangentSpaceCastModel_curveVelocity hγ₀_md]
    exact ((Real.hasDerivAt_sinh r).smul_const (θ : HypVec 2)).deriv
  have hsq : ‖curveVelocity (𝓡 3) γ₀ r‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hypSpace_inner_def, hcast]
    simp only [γ₀, real_inner_self_eq_norm_sq, norm_smul, hypSphere_norm θ, mul_one,
      Real.norm_eq_abs, sq_abs, inner_smul_left, inner_smul_right, conj_trivial]
    have hch : 1 + Real.sinh r ^ 2 = Real.cosh r ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq r]
    rw [hch]; field_simp [(sq_pos_of_pos (Real.cosh_pos r)).ne']
    linarith [Real.cosh_sq_sub_sinh_sq r]
  nlinarith [norm_nonneg (curveVelocity (𝓡 3) γ₀ r)]

private lemma deriv_exp_eq_zero_of_notMem_hypClosedBall {f : HypSpace 2 → ℝ} {x₀ : HypSpace 2}
    {R : ℝ} (hf : Function.support f ⊆ hypClosedBall x₀ R) (p : HypSpace 2) (r : ℝ)
    (θ : HypSphere 2)
    (hnm : riemannianExp (𝓡 3) (HypSpace 2) p (r • hypOriginFrame p ↑θ) ∉ hypClosedBall x₀ R) :
    deriv (fun s ↦ f (riemannianExp (𝓡 3) (HypSpace 2) p (s • hypOriginFrame p ↑θ))) r = 0 := by
  let γ : ℝ → HypSpace 2 := fun s ↦ riemannianExp (𝓡 3) (HypSpace 2) p (s • hypOriginFrame p ↑θ)
  have hγc : Continuous γ := by
    have heq : γ = fun s ↦ (boostTo p.ofWithMetric).toIsom
        (toWithMetric (hypMetric 2) (Real.sinh s • (θ : HypVec 2))) :=
      funext fun s ↦ by simpa [γ] using riemannianExp_hypOriginFrame p s θ
    rw [heq]
    exact ((boostTo p.ofWithMetric).toIsom.contMDiff.continuous).comp
      (WithMetric.continuous_toWithMetric.comp (Real.continuous_sinh.smul continuous_const))
  have hev : (fun s ↦ f (γ s)) =ᶠ[𝓝 r] (0 : ℝ → ℝ) := by
    filter_upwards [hγc.continuousAt.preimage_mem_nhds
      ((isClosed_hypClosedBall x₀ R).isOpen_compl.mem_nhds hnm)] with s hs
    exact Function.notMem_support.mp fun h ↦ hs (hf h)
  rw [hev.deriv_eq]; exact deriv_const r 0

private lemma abs_average_le_of_support_hypBall {r R C : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (x x₀ : HypSpace 2) {h : HypSphere 2 → ℝ}
    (hvan : ∀ θ : HypSphere 2,
      riemannianExp (𝓡 3) (HypSpace 2) x (r • hypOriginFrame x ↑θ) ∉ hypClosedBall x₀ R →
        h θ = 0)
    (hbd : ∀ θ : HypSphere 2, |h θ| ≤ C) :
    |⨍ θ : HypSphere 2, h θ ∂hypSphMeas 2| ≤ (Real.sinh R ^ 2 / Real.sinh r ^ 2) * C := by
  set A : Set (HypSphere 2) :=
    {θ | riemannianExp (𝓡 3) (HypSpace 2) x (r • hypOriginFrame x ↑θ) ∈ hypClosedBall x₀ R}
  have h1 : ∫ θ : HypSphere 2, h θ ∂hypSphMeas 2 = ∫ θ in A, h θ ∂hypSphMeas 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ hvan θ hθ).symm
  have h2 : ‖∫ θ in A, h θ ∂hypSphMeas 2‖ ≤ C * (hypSphMeas 2).real A :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ A) fun θ _ ↦ by
      simpa only [Real.norm_eq_abs] using hbd θ
  have h3 : (hypSphMeas 2).real A ≤ 4 * Real.pi * (Real.sinh R ^ 2 / Real.sinh r ^ 2) :=
    (toSphere_real_hypGeodesicSphere_inter_hypClosedBall_le hr hR x x₀).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  rw [average_eq, volume_toSphere_univ_of_finrank_three (E := HypVec 2) (by simp), smul_eq_mul,
    abs_mul, abs_of_pos (inv_pos.mpr (by positivity)), h1, ← Real.norm_eq_abs]
  calc (4 * Real.pi)⁻¹ * ‖∫ θ in A, h θ ∂hypSphMeas 2‖
      ≤ (4 * Real.pi)⁻¹ * (C * (4 * Real.pi * (Real.sinh R ^ 2 / Real.sinh r ^ 2))) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hC)) (by positivity)
    _ = (Real.sinh R ^ 2 / Real.sinh r ^ 2) * C := by field_simp [Real.pi_ne_zero]

/-- **Quantitative exponential decay for compactly supported hyperbolic waves.** If
`f ∈ C^1(HypSpace 2, ℝ)` and `g : HypSpace 2 → ℝ` are supported in `hypClosedBall x₀ R` (`0 ≤ R`)
with uniform bounds `|f| ≤ C₀`, `‖mgradient (𝓡 3) f‖ ≤ C₁`, and `|g| ≤ Cg`, then for all `τ ≠ τ₀`
and `x : HypSpace 2`,
`|hypWaveOp f g τ₀ τ x| ≤ (sinh² R / sinh² |τ - τ₀|) cosh |τ - τ₀| C₀ +
  (sinh² R / sinh |τ - τ₀|) (C₁ + Cg)`. -/
theorem abs_hypWaveOp_le_of_support_subset {f g : HypSpace 2 → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 1 f) {x₀ : HypSpace 2} {R C₀ C₁ Cg : ℝ}
    (hR : 0 ≤ R) (hsupp_f : Function.support f ⊆ hypClosedBall x₀ R)
    (hsupp_g : Function.support g ⊆ hypClosedBall x₀ R)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCg : 0 ≤ Cg)
    (hf_bd : ∀ y, |f y| ≤ C₀) (hdf_bd : ∀ y, ‖mgradient (𝓡 3) f y‖ ≤ C₁)
    (hg_bd : ∀ y, |g y| ≤ Cg) {τ₀ τ : ℝ} (hτ : τ ≠ τ₀) (x : HypSpace 2) :
    |hypWaveOp f g τ₀ τ x| ≤
      (Real.sinh R ^ 2 / Real.sinh |τ - τ₀| ^ 2) * Real.cosh |τ - τ₀| * C₀ +
        (Real.sinh R ^ 2 / Real.sinh |τ - τ₀|) * (C₁ + Cg) := by
  set s : ℝ := τ - τ₀; set r : ℝ := |s|
  have hr : 0 < r := abs_pos.mpr (sub_ne_zero.mpr hτ)
  have hsr : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hmean_abs (h : HypSpace 2 → ℝ) : |hypSphericalMean h s x| = |hypSphericalMean h r x| := by
    rcases le_or_gt 0 s with hs | hs
    · rw [show r = s from abs_of_nonneg hs]
    · rw [show r = -s from abs_of_neg hs, hypSphericalMean_neg_radius]
  have hRf_abs : |hypRadialDerivMean f s x| = |hypRadialDerivMean f r x| := by
    rcases le_or_gt 0 s with hs | hs
    · rw [show r = s from abs_of_nonneg hs]
    · rw [show r = -s from abs_of_neg hs, hypRadialDerivMean_neg_radius hf, abs_neg]
  have hb1 : |hypSphericalMean f r x| ≤ (Real.sinh R ^ 2 / Real.sinh r ^ 2) * C₀ := by
    rw [hypSphericalMean_eq_exp f r x (hypOriginFrame x)]
    exact abs_average_le_of_support_hypBall hr hR hC₀ x x₀
      (fun θ hθ ↦ Function.notMem_support.mp fun h ↦ hθ (hsupp_f h)) (fun _ ↦ hf_bd _)
  have hb2 : |hypRadialDerivMean f r x| ≤ (Real.sinh R ^ 2 / Real.sinh r ^ 2) * C₁ := by
    rw [hypRadialDerivMean_eq_deriv_exp f r x (hypOriginFrame x)]
    refine abs_average_le_of_support_hypBall hr hR hC₁ x x₀
      (fun θ hθ ↦ deriv_exp_eq_zero_of_notMem_hypClosedBall hsupp_f x r θ hθ) fun θ ↦ ?_
    let γ : ℝ → HypSpace 2 := fun t ↦ riemannianExp (𝓡 3) (HypSpace 2) x (t • hypOriginFrame x ↑θ)
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ r := by
      have heq : γ = (boostTo x.ofWithMetric).toIsom ∘ toWithMetric (hypMetric 2) ∘
          fun t ↦ Real.sinh t • (θ : HypVec 2) :=
        funext fun t ↦ by simpa [γ] using riemannianExp_hypOriginFrame x t θ
      rw [heq]
      exact ((boostTo x.ofWithMetric).toIsom.contMDiff.comp (contMDiff_toWithMetric.comp
        ((Real.contDiff_sinh (n := ∞)).smul contDiff_const).contMDiff)).mdifferentiable (by simp) r
    have hder : deriv (fun t ↦ f (γ t)) r =
        ⟪mgradient (𝓡 3) f (γ r), curveVelocity (𝓡 3) γ r⟫_ℝ := by
      let e1 : TangentSpace 𝓘(ℝ, ℝ) r := (NormedSpace.fromTangentSpace r).symm 1
      have hdiff := mdifferentiableAt_iff_differentiableAt.mp
        ((hf.mdifferentiable one_ne_zero (γ r)).comp r hγ_md)
      rw [inner_mgradient, mvfderiv_apply_eq_mfderiv_apply, curveVelocity_apply]
      change deriv (f ∘ γ) r =
        mfderiv (𝓡 3) 𝓘(ℝ) f (γ r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ r e1)
      rw [← mfderiv_comp_apply r (hf.mdifferentiable one_ne_zero (γ r)) hγ_md e1,
        ← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_eq_fderiv_apply,
        hdiff.hasDerivAt.hasFDerivAt.fderiv]
      simp [e1, NormedSpace.fromTangentSpace_symm_apply]
    change |deriv (fun t ↦ f (γ t)) r| ≤ C₁
    rw [hder]
    exact (abs_real_inner_le_norm _ _).trans (by
      rw [norm_curveVelocity_exp_originFrame x r θ, mul_one]; exact hdf_bd (γ r))
  have hb3 : |hypSphericalMean g r x| ≤ (Real.sinh R ^ 2 / Real.sinh r ^ 2) * Cg := by
    rw [hypSphericalMean_eq_exp g r x (hypOriginFrame x)]
    exact abs_average_le_of_support_hypBall hr hR hCg x x₀
      (fun θ hθ ↦ Function.notMem_support.mp fun h ↦ hθ (hsupp_g h)) (fun _ ↦ hg_bd _)
  rw [hypWaveOp_eq_expanded hf, hypWaveOpExpanded_def]
  calc |Real.cosh s * hypSphericalMean f s x + Real.sinh s * hypRadialDerivMean f s x +
          Real.sinh s * hypSphericalMean g s x|
      ≤ |Real.cosh s * hypSphericalMean f s x| + |Real.sinh s * hypRadialDerivMean f s x| +
          |Real.sinh s * hypSphericalMean g s x| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = Real.cosh r * |hypSphericalMean f r x| + Real.sinh r * |hypRadialDerivMean f r x| +
          Real.sinh r * |hypSphericalMean g r x| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.cosh_pos s), ← Real.cosh_abs,
          abs_sinh_eq, hmean_abs f, hRf_abs, hmean_abs g]
    _ ≤ Real.cosh r * ((Real.sinh R ^ 2 / Real.sinh r ^ 2) * C₀) +
          Real.sinh r * ((Real.sinh R ^ 2 / Real.sinh r ^ 2) * C₁) +
          Real.sinh r * ((Real.sinh R ^ 2 / Real.sinh r ^ 2) * Cg) := by gcongr
    _ = (Real.sinh R ^ 2 / Real.sinh r ^ 2) * Real.cosh r * C₀ +
          (Real.sinh R ^ 2 / Real.sinh r) * (C₁ + Cg) := by field_simp [hsr.ne']; ring

/-- **Uniform `O(e^{-|τ|})` exponential decay for compactly supported hyperbolic waves.** -/
theorem exists_abs_hypWaveOp_le_exp_neg {f g : HypSpace 2 → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 1 f) {x₀ : HypSpace 2} {R C₀ C₁ Cg : ℝ}
    (hR : 0 ≤ R) (hsupp_f : Function.support f ⊆ hypClosedBall x₀ R)
    (hsupp_g : Function.support g ⊆ hypClosedBall x₀ R)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCg : 0 ≤ Cg)
    (hf_bd : ∀ y, |f y| ≤ C₀) (hdf_bd : ∀ y, ‖mgradient (𝓡 3) f y‖ ≤ C₁)
    (hg_bd : ∀ y, |g y| ≤ Cg) (τ₀ : ℝ) :
    ∃ C ≥ 0, ∀ τ : ℝ, 1 ≤ |τ - τ₀| → ∀ x : HypSpace 2,
      |hypWaveOp f g τ₀ τ x| ≤ C * Real.exp (-|τ|) := by
  refine ⟨Real.exp |τ₀| * (Real.sinh R ^ 2 * (16 * C₀ + 4 * (C₁ + Cg))), by positivity,
    fun τ hτ x ↦ ?_⟩
  set r : ℝ := |τ - τ₀|
  have hr : 0 < r := by linarith
  have hτ_ne : τ ≠ τ₀ := sub_ne_zero.mp (abs_pos.mp hr)
  have hexp_ge : 2 ≤ Real.exp r :=
    (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]).trans
      (Real.exp_le_exp.mpr hτ)
  have hsinh_ge : Real.exp r / 4 ≤ Real.sinh r := by
    rw [Real.sinh_eq, Real.exp_neg]
    have hinv : (Real.exp r)⁻¹ ≤ Real.exp r / 4 := by
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos r)]; nlinarith
    linarith
  have hcosh_le : Real.cosh r ≤ Real.exp r := by
    rw [Real.cosh_eq, Real.exp_neg]
    have : (Real.exp r)⁻¹ ≤ Real.exp r := by
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos r)]; nlinarith
    linarith
  have hsr : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hterm1 : Real.cosh r / Real.sinh r ^ 2 ≤ 16 * Real.exp (-r) := by
    rw [Real.exp_neg, div_le_iff₀ (sq_pos_of_pos hsr)]
    have hsq : Real.exp r ^ 2 / 16 ≤ Real.sinh r ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hsinh_ge 2; linarith
    calc Real.cosh r ≤ Real.exp r := hcosh_le
      _ = 16 * (Real.exp r)⁻¹ * (Real.exp r ^ 2 / 16) := by field_simp [(Real.exp_pos r).ne']
      _ ≤ 16 * (Real.exp r)⁻¹ * Real.sinh r ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hterm2 : 1 / Real.sinh r ≤ 4 * Real.exp (-r) := by
    rw [Real.exp_neg, div_le_iff₀ hsr]
    calc (1 : ℝ) = 4 * (Real.exp r)⁻¹ * (Real.exp r / 4) := by field_simp [(Real.exp_pos r).ne']
      _ ≤ 4 * (Real.exp r)⁻¹ * Real.sinh r := mul_le_mul_of_nonneg_left hsinh_ge (by positivity)
  have hexp_shift : Real.exp (-r) ≤ Real.exp |τ₀| * Real.exp (-|τ|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [abs_sub_abs_le_abs_sub τ τ₀])
  calc |hypWaveOp f g τ₀ τ x|
      ≤ (Real.sinh R ^ 2 / Real.sinh r ^ 2) * Real.cosh r * C₀ +
          (Real.sinh R ^ 2 / Real.sinh r) * (C₁ + Cg) :=
        abs_hypWaveOp_le_of_support_subset hf hR hsupp_f hsupp_g hC₀ hC₁ hCg hf_bd hdf_bd hg_bd
          hτ_ne x
    _ = Real.sinh R ^ 2 * (Real.cosh r / Real.sinh r ^ 2) * C₀ +
          Real.sinh R ^ 2 * (1 / Real.sinh r) * (C₁ + Cg) := by ring
    _ ≤ Real.sinh R ^ 2 * (16 * Real.exp (-r)) * C₀ +
          Real.sinh R ^ 2 * (4 * Real.exp (-r)) * (C₁ + Cg) := by gcongr
    _ = (Real.sinh R ^ 2 * (16 * C₀ + 4 * (C₁ + Cg))) * Real.exp (-r) := by ring
    _ ≤ (Real.sinh R ^ 2 * (16 * C₀ + 4 * (C₁ + Cg))) * (Real.exp |τ₀| * Real.exp (-|τ|)) :=
        mul_le_mul_of_nonneg_left hexp_shift (by positivity)
    _ = Real.exp |τ₀| * (Real.sinh R ^ 2 * (16 * C₀ + 4 * (C₁ + Cg))) * Real.exp (-|τ|) := by ring

/-- **Sharp Huygens Principle on `ℍ³`.** If `f ∈ C^1` and `g` have supports in `hypClosedBall x₀ R`
and `hypGeodesicSphere x |τ - τ₀|` is disjoint from `hypClosedBall x₀ R`, then
`hypWaveOp f g τ₀ τ x = 0`. -/
theorem hypWaveOp_eq_zero_of_disjoint_sphere {f g : HypSpace 2 → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 1 f) {x₀ : HypSpace 2} {R : ℝ}
    (hsupp_f : Function.support f ⊆ hypClosedBall x₀ R)
    (hsupp_g : Function.support g ⊆ hypClosedBall x₀ R) {τ₀ τ : ℝ} {x : HypSpace 2}
    (hdisj : Disjoint (hypGeodesicSphere x |τ - τ₀|) (hypClosedBall x₀ R)) :
    hypWaveOp f g τ₀ τ x = 0 := by
  have hnm (θ : HypSphere 2) :
      riemannianExp (𝓡 3) (HypSpace 2) x ((τ - τ₀) • hypOriginFrame x ↑θ) ∉
        hypClosedBall x₀ R :=
    Set.disjoint_left.mp hdisj (by
      rw [mem_hypGeodesicSphere]; exact hypDist_riemannianExp_hypOriginFrame x (τ - τ₀) θ)
  rw [hypWaveOp_eq_expanded hf, hypWaveOpExpanded_def,
    hypSphericalMean_eq_exp f (τ - τ₀) x (hypOriginFrame x),
    hypRadialDerivMean_eq_deriv_exp f (τ - τ₀) x (hypOriginFrame x),
    hypSphericalMean_eq_exp g (τ - τ₀) x (hypOriginFrame x),
    show (fun θ : HypSphere 2 ↦
        f (riemannianExp (𝓡 3) (HypSpace 2) x ((τ - τ₀) • hypOriginFrame x ↑θ))) = fun _ ↦ 0 from
      funext fun θ ↦ Function.notMem_support.mp fun h ↦ hnm θ (hsupp_f h),
    show (fun θ : HypSphere 2 ↦
        deriv (fun s ↦ f (riemannianExp (𝓡 3) (HypSpace 2) x (s • hypOriginFrame x ↑θ)))
          (τ - τ₀)) = fun _ ↦ 0 from
      funext fun θ ↦ deriv_exp_eq_zero_of_notMem_hypClosedBall hsupp_f x (τ - τ₀) θ (hnm θ),
    show (fun θ : HypSphere 2 ↦
        g (riemannianExp (𝓡 3) (HypSpace 2) x ((τ - τ₀) • hypOriginFrame x ↑θ))) = fun _ ↦ 0 from
      funext fun θ ↦ Function.notMem_support.mp fun h ↦ hnm θ (hsupp_g h)]
  simp

/-- **Sharp Huygens Principle (interior of the hyperbolic light cone):**
`hypDist x x₀ + R < |τ - τ₀|`. -/
theorem hypWaveOp_eq_zero_of_lt_abs_sub {f g : HypSpace 2 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 1 f)
    {x₀ : HypSpace 2} {R : ℝ} (hsupp_f : Function.support f ⊆ hypClosedBall x₀ R)
    (hsupp_g : Function.support g ⊆ hypClosedBall x₀ R) {τ₀ τ : ℝ} {x : HypSpace 2}
    (hlt : hypDist x x₀ + R < |τ - τ₀|) :
    hypWaveOp f g τ₀ τ x = 0 :=
  hypWaveOp_eq_zero_of_disjoint_sphere hf hsupp_f hsupp_g <|
    Set.disjoint_left.mpr fun y hyS hyB ↦ by
      linarith [hypDist_triangle x x₀ y, mem_hypGeodesicSphere.mp hyS, mem_hypClosedBall.mp hyB]

/-- **Finite speed of propagation (exterior of the hyperbolic light cone):**
`|τ - τ₀| < hypDist x x₀ - R`. -/
theorem hypWaveOp_eq_zero_of_abs_sub_lt {f g : HypSpace 2 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 1 f)
    {x₀ : HypSpace 2} {R : ℝ} (hsupp_f : Function.support f ⊆ hypClosedBall x₀ R)
    (hsupp_g : Function.support g ⊆ hypClosedBall x₀ R) {τ₀ τ : ℝ} {x : HypSpace 2}
    (hlt : |τ - τ₀| < hypDist x x₀ - R) :
    hypWaveOp f g τ₀ τ x = 0 :=
  hypWaveOp_eq_zero_of_disjoint_sphere hf hsupp_f hsupp_g <|
    Set.disjoint_left.mpr fun y hyS hyB ↦ by
      have htri := hypDist_triangle x y x₀; rw [hypDist_comm y x₀] at htri
      linarith [mem_hypGeodesicSphere.mp hyS, mem_hypClosedBall.mp hyB]

end CapDecayHuygens

/-! ### Non-vacuity witness -/

section Witness

/-- Explicit non-vacuity witness on `HypSpace 2 = ℍ³`: for `f q = hypTime q.ofWithMetric` and
`g = 0`, `hypWaveOp f 0 0 τ x = Real.cosh (2 * τ) * hypTime x.ofWithMetric` solves the conformal
wave equation `∂_τ² u - Δ_H u - u = 0`. -/
theorem hypWaveOp_witness_hypTime (x : HypSpace 2) (τ : ℝ) :
    hypWaveOp (fun q : HypSpace 2 ↦ hypTime q.ofWithMetric) 0 0 τ x =
        Real.cosh (2 * τ) * hypTime x.ofWithMetric ∧
      deriv (deriv (fun s ↦
        hypWaveOp (fun q : HypSpace 2 ↦ hypTime q.ofWithMetric) 0 0 s x)) τ -
        laplaceBeltrami (𝓡 3) (fun y ↦
          hypWaveOp (fun q : HypSpace 2 ↦ hypTime q.ofWithMetric) 0 0 τ y) x -
        hypWaveOp (fun q : HypSpace 2 ↦ hypTime q.ofWithMetric) 0 0 τ x = 0 := by
  let f : HypSpace 2 → ℝ := fun q ↦ hypTime q.ofWithMetric
  have hf3 : ContMDiff (𝓡 3) 𝓘(ℝ) 3 f :=
    (contDiff_hypTime.of_le (by simp)).contMDiff.comp contMDiff_ofWithMetric
  refine ⟨?_, hypWaveOp_waveEq hf3 contMDiff_const 0 τ x⟩
  have hfun : (fun s : ℝ ↦ Real.sinh (s - 0) * hypSphericalMean f (s - 0) x) =
      fun s ↦ (Real.sinh (2 * s) / 2) * hypTime x.ofWithMetric := funext fun s ↦ by
    rw [sub_zero, hypSphericalMean_hypTime, Real.sinh_two_mul]; ring
  rw [hypWaveOp_def, hypSphericalMean_zero, mul_zero, add_zero, hfun]
  have hd : HasDerivAt (fun s : ℝ ↦ Real.sinh (2 * s)) (Real.cosh (2 * τ) * 2) τ :=
    (Real.hasDerivAt_sinh (2 * τ)).comp τ (by simpa using (hasDerivAt_id' τ).const_mul (2 : ℝ))
  exact ((hd.div_const 2).mul_const (hypTime x.ofWithMetric)).congr_deriv (by ring) |>.deriv

end Witness

end TauCeti.Mostow

end
