/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundedVariation.SphereJacobian

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical Dual Profile and Orthogonal Reflection Averaging

This module defines the spherical dual weight profile `RiemannianBV.sphereDualProfile` on
`(0, ∞)` (and `(-1, ∞)`), proves its `C¹` regularity, boundedness by
`RiemannianBV.sphereVolumeRatio d`, asymptotic limit `sphereDualProfile d s → sphereVolumeRatio d`
as `s → ∞`, derivative bounds and vanishing product `2 * s * sphereDualProfileDeriv d s → 0` as
`s → ∞`, and establishes orthogonal reflection averaging over unit spheres in finite-dimensional
real inner product spaces.

## Main declarations

* `RiemannianBV.sphereDualProfile`, `RiemannianBV.sphereDualProfileDeriv`: normalized spherical
  dual profile and its derivative on `(-1, ∞)`.
* `RiemannianBV.sphereDualProfile_nonneg`, `RiemannianBV.sphereDualProfile_le_sphereVolumeRatio`,
  `RiemannianBV.tendsto_sphereDualProfile_atTop`: bounds and `atTop` convergence to `k_d`.
* `RiemannianBV.sphereDualProfile_hasDerivAt`, `RiemannianBV.contDiffOn_sphereDualProfile`,
  `RiemannianBV.sphereDualProfileDeriv_bounds`,
  `RiemannianBV.tendsto_mul_sphereDualProfileDeriv_atTop`: `C¹` regularity and derivative decay.
* `RiemannianBV.integral_sphere_comp_inner_mul_inner`,
  `RiemannianBV.integral_sphere_dualKernel_mul_inner`: Householder reflection identity on unit
  spheres in finite-dimensional real inner product spaces.
-/

public section
noncomputable section
open Filter Function MeasureTheory Metric Module Set TauCeti
open scoped ContDiff InnerProductSpace Real Topology

namespace RiemannianBV

/-! ### Section 1: Spherical Dual Profile and Derivative Estimates -/

/-- Normalized spherical dual profile `p_d(s)` for `d : ℕ` and `s > -1`: the spherical average of
`u₀^2 * √((s + 1) / (s * u₀^2 + 1))` over the Euclidean unit `(d - 1)`-sphere. -/
def sphereDualProfile (d : ℕ) (s : ℝ) : ℝ :=
  (roundSphereVolume (d - 1))⁻¹ *
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (if h : 0 < d then (u : EuclideanSpace ℝ (Fin d)) ⟨0, h⟩ else 0) ^ 2 *
        Real.sqrt ((s + 1) /
          (s * (if h : 0 < d then (u : EuclideanSpace ℝ (Fin d)) ⟨0, h⟩ else 0) ^ 2 + 1))
      ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- Explicit derivative formula for `RiemannianBV.sphereDualProfile` on `(-1, ∞)`. -/
def sphereDualProfileDeriv (d : ℕ) (s : ℝ) : ℝ :=
  (roundSphereVolume (d - 1))⁻¹ *
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (if h : 0 < d then (u : EuclideanSpace ℝ (Fin d)) ⟨0, h⟩ else 0) ^ 2 *
        (1 - (if h : 0 < d then (u : EuclideanSpace ℝ (Fin d)) ⟨0, h⟩ else 0) ^ 2) /
        (2 * Real.sqrt (s + 1) *
          (s * (if h : 0 < d then (u : EuclideanSpace ℝ (Fin d)) ⟨0, h⟩ else 0) ^ 2 + 1) *
          Real.sqrt
            (s * (if h : 0 < d then (u : EuclideanSpace ℝ (Fin d)) ⟨0, h⟩ else 0) ^ 2 + 1))
      ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- Unfolding of `RiemannianBV.sphereDualProfile`. -/
theorem sphereDualProfile_def (d : ℕ) (s : ℝ) :
    sphereDualProfile d s =
      (roundSphereVolume (d - 1))⁻¹ *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (if h : 0 < d then (u : EuclideanSpace ℝ (Fin d)) ⟨0, h⟩ else 0) ^ 2 *
            Real.sqrt ((s + 1) /
              (s * (if h : 0 < d then (u : EuclideanSpace ℝ (Fin d)) ⟨0, h⟩ else 0) ^ 2 + 1))
          ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [sphereDualProfile]

/-- Unfolding of `RiemannianBV.sphereDualProfileDeriv`. -/
theorem sphereDualProfileDeriv_def (d : ℕ) (s : ℝ) :
    sphereDualProfileDeriv d s =
      (roundSphereVolume (d - 1))⁻¹ *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (if h : 0 < d then (u : EuclideanSpace ℝ (Fin d)) ⟨0, h⟩ else 0) ^ 2 *
            (1 - (if h : 0 < d then (u : EuclideanSpace ℝ (Fin d)) ⟨0, h⟩ else 0) ^ 2) /
            (2 * Real.sqrt (s + 1) *
              (s * (if h : 0 < d then (u : EuclideanSpace ℝ (Fin d)) ⟨0, h⟩ else 0) ^ 2 + 1) *
              Real.sqrt
                (s * (if h : 0 < d then (u : EuclideanSpace ℝ (Fin d)) ⟨0, h⟩ else 0) ^ 2 + 1))
          ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [sphereDualProfileDeriv]

private lemma firstCoord_eq {d : ℕ} (hd : 1 ≤ d)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (if h : 0 < d then (u : EuclideanSpace ℝ (Fin d)) ⟨0, h⟩ else 0) =
      (u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩ := by
  split_ifs with h
  · rfl
  · omega

private lemma firstCoord_sq_le_one {d : ℕ} (hd : 1 ≤ d)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 ≤ 1 := by
  have h1 : ‖(u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩‖ ≤
      ‖(u : EuclideanSpace ℝ (Fin d))‖ := PiLp.norm_apply_le _ _
  rw [mem_sphere_zero_iff_norm.mp u.2, Real.norm_eq_abs] at h1
  nlinarith [abs_nonneg ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩),
    sq_abs ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩)]

private lemma denom_pos_of_gt_neg_one {s q : ℝ} (hs : -1 < s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 < s * q + 1 := by
  rcases le_or_gt 0 s with hs0 | hs0 <;> nlinarith

private lemma kernel_le_abs {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    0 ≤ ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 *
        Real.sqrt ((s + 1) / (s * ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 + 1)) ∧
      ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 *
          Real.sqrt ((s + 1) / (s * ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 + 1)) ≤
        |(u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩| := by
  set c := (u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩
  have hq1 := firstCoord_sq_le_one hd u
  have hd_pos : 0 < s * c ^ 2 + 1 := by positivity
  refine ⟨mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rcases eq_or_ne c 0 with hc0 | hc0
  · change c ^ 2 * _ ≤ |c|; simp [hc0]
  · have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
    have hfrac : c ^ 2 * ((s + 1) / (s * c ^ 2 + 1)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hd_pos]; nlinarith
    have hsq : (c ^ 2 * Real.sqrt ((s + 1) / (s * c ^ 2 + 1))) ^ 2 ≤ |c| ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hd_pos.le), sq_abs]
      calc (c ^ 2) ^ 2 * ((s + 1) / (s * c ^ 2 + 1))
          = c ^ 2 * (c ^ 2 * ((s + 1) / (s * c ^ 2 + 1))) := by ring
        _ ≤ c ^ 2 * 1 := mul_le_mul_of_nonneg_left hfrac hc2_pos.le
        _ = c ^ 2 := mul_one _
    exact (sq_le_sq₀ (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (abs_nonneg _)).mp hsq

private lemma norm_euclideanSingle_one (d : ℕ) (i : Fin d) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  rw [← EuclideanSpace.basisFun_apply]
  exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i

private lemma continuous_sphereCoord {d : ℕ} (hd : 1 ≤ d) :
    Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩ :=
  (EuclideanSpace.proj (⟨0, hd⟩ : Fin d)).continuous.comp continuous_subtype_val

private lemma continuous_sphereDualKernel {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : -1 < s) :
    Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 *
        Real.sqrt ((s + 1) / (s * ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 + 1)) := by
  have hc := continuous_sphereCoord hd
  have hden : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      s * ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 + 1 :=
    ((hc.pow 2).const_mul s).add continuous_const
  exact (hc.pow 2).mul ((continuous_const.div hden fun u ↦
    (denom_pos_of_gt_neg_one hs (sq_nonneg _) (firstCoord_sq_le_one hd u)).ne').sqrt)

private lemma continuous_sphereDualKernelDeriv {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : -1 < t) :
    Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 *
        (1 - ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2) /
        (2 * Real.sqrt (t + 1) * (t * ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 + 1) *
          Real.sqrt (t * ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 + 1)) := by
  have hc := continuous_sphereCoord hd
  have hnum : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 *
        (1 - ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2) :=
    (hc.pow 2).mul (continuous_const.sub (hc.pow 2))
  have hden1 : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      t * ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 + 1 :=
    ((hc.pow 2).const_mul t).add continuous_const
  have hden : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      2 * Real.sqrt (t + 1) * (t * ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 + 1) *
        Real.sqrt (t * ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 + 1) :=
    (hden1.const_mul (2 * Real.sqrt (t + 1))).mul hden1.sqrt
  exact hnum.div hden fun u ↦ by
    have hd_pos := denom_pos_of_gt_neg_one ht (sq_nonneg _) (firstCoord_sq_le_one hd u)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Real.sqrt_pos.mpr (by linarith)).ne') hd_pos.ne') (Real.sqrt_pos.mpr hd_pos).ne'

/-- Nonnegativity `0 ≤ sphereDualProfile d s`. -/
theorem sphereDualProfile_nonneg (d : ℕ) (s : ℝ) :
    0 ≤ sphereDualProfile d s := by
  rw [sphereDualProfile_def]
  have hσ : 0 ≤ (roundSphereVolume (d - 1))⁻¹ := inv_nonneg.mpr (roundSphereVolume_pos _).le
  exact mul_nonneg hσ (integral_nonneg fun u ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))

/-- Upper bound `sphereDualProfile d s ≤ sphereVolumeRatio d` for `2 ≤ d` and `0 ≤ s`. -/
theorem sphereDualProfile_le_sphereVolumeRatio {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : 0 ≤ s) :
    sphereDualProfile d s ≤ sphereVolumeRatio d := by
  have hd1 : 1 ≤ d := by omega
  let V := EuclideanSpace ℝ (Fin d)
  let μ₀ := Measure.toSphere (volume : Measure V)
  let e₀ : V := EuclideanSpace.single ⟨0, hd1⟩ (1 : ℝ)
  have hσ_pos : 0 < roundSphereVolume (d - 1) := roundSphereVolume_pos (d - 1)
  have hint_k : Integrable (fun u : sphere (0 : V) 1 ↦
      ((u : V) ⟨0, hd1⟩) ^ 2 *
        Real.sqrt ((s + 1) / (s * ((u : V) ⟨0, hd1⟩) ^ 2 + 1))) μ₀ :=
    (continuous_sphereDualKernel hd1 (by linarith)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_abs : Integrable (fun u : sphere (0 : V) 1 ↦ |⟪e₀, (u : V)⟫_ℝ|) μ₀ :=
    ((continuous_const.inner continuous_subtype_val).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : ∀ u : sphere (0 : V) 1, ⟪e₀, (u : V)⟫_ℝ = (u : V) ⟨0, hd1⟩ := fun u ↦ by
    dsimp only [e₀]; rw [EuclideanSpace.inner_single_left]; simp
  have hratio : (roundSphereVolume (d - 1))⁻¹ * ∫ u : sphere (0 : V) 1, |⟪e₀, (u : V)⟫_ℝ| ∂μ₀ =
      sphereVolumeRatio d := by
    have hdim : 2 ≤ Module.finrank ℝ V := by rw [finrank_euclideanSpace_fin]; exact hd
    have h := integral_sphere_abs_inner_eq_mul_norm hdim e₀
    rwa [finrank_euclideanSpace_fin, norm_euclideanSingle_one d ⟨0, hd1⟩, mul_one] at h
  rw [← hratio, sphereDualProfile_def]
  simp_rw [firstCoord_eq hd1]
  refine mul_le_mul_of_nonneg_left (integral_mono hint_k hint_abs fun u ↦ ?_)
    (inv_nonneg.mpr hσ_pos.le)
  rw [he]
  exact (kernel_le_abs hd1 hs u).2

/-- Asymptotic limit `sphereDualProfile d s → sphereVolumeRatio d` as `s → ∞` for `2 ≤ d`. -/
theorem tendsto_sphereDualProfile_atTop {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (sphereDualProfile d) atTop (𝓝 (sphereVolumeRatio d)) := by
  have hd1 : 1 ≤ d := by omega
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd1⟩ (1 : ℝ)
  have he : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ⟪e₀, (u : EuclideanSpace ℝ (Fin d))⟫_ℝ = (u : EuclideanSpace ℝ (Fin d)) ⟨0, hd1⟩ :=
    fun u ↦ by dsimp only [e₀]; rw [EuclideanSpace.inner_single_left]; simp
  have hratio : (roundSphereVolume (d - 1))⁻¹ *
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        |⟪e₀, (u : EuclideanSpace ℝ (Fin d))⟫_ℝ|
        ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      sphereVolumeRatio d := by
    have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_euclideanSpace_fin]; exact hd
    have h := integral_sphere_abs_inner_eq_mul_norm hdim e₀
    rwa [finrank_euclideanSpace_fin, norm_euclideanSingle_one d ⟨0, hd1⟩, mul_one] at h
  have hprof : sphereDualProfile d = fun s ↦ (roundSphereVolume (d - 1))⁻¹ *
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd1⟩) ^ 2 *
          Real.sqrt ((s + 1) / (s * ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd1⟩) ^ 2 + 1))
        ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    ext s; rw [sphereDualProfile_def]; simp_rw [firstCoord_eq hd1]
  rw [← hratio, hprof]
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun s (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦
      ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd1⟩) ^ 2 *
        Real.sqrt ((s + 1) / (s * ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd1⟩) ^ 2 + 1)))
    (fun u ↦ |⟪e₀, (u : EuclideanSpace ℝ (Fin d))⟫_ℝ|)
    ?_ ?_ ?_ ?_).const_mul _
  · filter_upwards [eventually_gt_atTop (-1 : ℝ)] with s hs
    exact (continuous_sphereDualKernel hd1 hs).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    refine ae_of_all _ fun u ↦ ?_
    rw [he, Real.norm_of_nonneg (kernel_le_abs hd1 hs u).1]
    exact (kernel_le_abs hd1 hs u).2
  · exact ((continuous_const.inner continuous_subtype_val).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · refine ae_of_all _ fun u ↦ ?_
    rw [he]
    set c : ℝ := (u : EuclideanSpace ℝ (Fin d)) ⟨0, hd1⟩
    rcases eq_or_ne c 0 with hc0 | hc0
    · simp [hc0]
    · have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
      have hdiv : Tendsto (fun s : ℝ ↦ (s + 1) / (s * c ^ 2 + 1)) atTop (𝓝 (c ^ 2)⁻¹) := by
        have hnum : Tendsto (fun s : ℝ ↦ 1 + s⁻¹) atTop (𝓝 (1 : ℝ)) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
        have hden : Tendsto (fun s : ℝ ↦ c ^ 2 + s⁻¹) atTop (𝓝 (c ^ 2)) := by
          simpa using (tendsto_const_nhds (x := c ^ 2)).add tendsto_inv_atTop_zero
        have hq : Tendsto (fun s : ℝ ↦ (s + 1) / (s * c ^ 2 + 1)) atTop (𝓝 (1 / c ^ 2)) :=
          (hnum.div hden hc2.ne').congr' (by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
            dsimp only [Pi.div_apply]
            field_simp [hs.ne'])
        simpa only [one_div] using hq
      have hsq : Tendsto (fun s : ℝ ↦ c ^ 2 * Real.sqrt ((s + 1) / (s * c ^ 2 + 1)))
          atTop (𝓝 (c ^ 2 * Real.sqrt (c ^ 2)⁻¹)) :=
        tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv)
      have hval : c ^ 2 * Real.sqrt (c ^ 2)⁻¹ = |c| := by
        rw [Real.sqrt_inv, Real.sqrt_sq_eq_abs, ← sq_abs c, pow_two, mul_assoc,
          mul_inv_cancel₀ (abs_pos.mpr hc0).ne', mul_one]
      rwa [hval] at hsq

private lemma hasDerivAt_sphereDualKernel {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : -1 < s)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    HasDerivAt (fun t : ℝ ↦ ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 *
        Real.sqrt ((t + 1) / (t * ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 + 1)))
      (((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 *
        (1 - ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2) /
        (2 * Real.sqrt (s + 1) *
          (s * ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 + 1) *
          Real.sqrt (s * ((u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ 2 + 1))) s := by
  set c := (u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩
  have hq1 := firstCoord_sq_le_one hd u
  have hd_pos : 0 < s * c ^ 2 + 1 := denom_pos_of_gt_neg_one hs (sq_nonneg _) hq1
  have hs_pos : 0 < s + 1 := by linarith
  have hf1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 s := (hasDerivAt_id' s).add_const 1
  have hf2 : HasDerivAt (fun t : ℝ ↦ t * c ^ 2 + 1) (1 * c ^ 2) s :=
    ((hasDerivAt_id' s).mul_const (c ^ 2)).add_const 1
  have hq : HasDerivAt (fun t : ℝ ↦ (t + 1) / (t * c ^ 2 + 1))
      ((1 - c ^ 2) / (s * c ^ 2 + 1) ^ 2) s := by
    convert hf1.div hf2 hd_pos.ne' using 1; ring
  have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt ((t + 1) / (t * c ^ 2 + 1)))
      (((1 - c ^ 2) / (s * c ^ 2 + 1) ^ 2) / (2 * Real.sqrt ((s + 1) / (s * c ^ 2 + 1)))) s :=
    hq.sqrt (div_pos hs_pos hd_pos).ne'
  convert hsq.const_mul (c ^ 2) using 1
  rw [Real.sqrt_div hs_pos.le]
  have hsq_s : 0 < Real.sqrt (s + 1) := Real.sqrt_pos.mpr hs_pos
  have hsq_d : 0 < Real.sqrt (s * c ^ 2 + 1) := Real.sqrt_pos.mpr hd_pos
  have hden_cs : 0 < c ^ 2 * s + 1 := by linarith
  field_simp [hsq_s.ne', hsq_d.ne', hd_pos.ne']
  rw [Real.sq_sqrt hden_cs.le]

/-- Differentiability of `RiemannianBV.sphereDualProfile d` on `Ioi (-1 : ℝ)`. -/
theorem sphereDualProfile_hasDerivAt {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : -1 < s) :
    HasDerivAt (sphereDualProfile d) (sphereDualProfileDeriv d s) s := by
  let V := EuclideanSpace ℝ (Fin d)
  let μ₀ := Measure.toSphere (volume : Measure V)
  let e : ℝ := (s + 1) / 2
  have he_pos : 0 < e := by dsimp [e]; linarith
  let a : ℝ := s - e
  have ha_pos : 0 < a + 1 := by dsimp [a, e]; linarith
  have hm_pos : 0 < min 1 (a + 1) := lt_min zero_lt_one ha_pos
  let M_bd : ℝ := (2 * Real.sqrt (a + 1) * min 1 (a + 1) * Real.sqrt (min 1 (a + 1)))⁻¹
  let F : ℝ → sphere (0 : V) 1 → ℝ := fun t u ↦
    ((u : V) ⟨0, hd⟩) ^ 2 * Real.sqrt ((t + 1) / (t * ((u : V) ⟨0, hd⟩) ^ 2 + 1))
  let F' : ℝ → sphere (0 : V) 1 → ℝ := fun t u ↦
    ((u : V) ⟨0, hd⟩) ^ 2 * (1 - ((u : V) ⟨0, hd⟩) ^ 2) /
      (2 * Real.sqrt (t + 1) * (t * ((u : V) ⟨0, hd⟩) ^ 2 + 1) *
        Real.sqrt (t * ((u : V) ⟨0, hd⟩) ^ 2 + 1))
  have hF_meas : ∀ᶠ t in 𝓝 s, AEStronglyMeasurable (F t) μ₀ := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact (continuous_sphereDualKernel hd ht).aestronglyMeasurable
  have hF_int : Integrable (F s) μ₀ :=
    (continuous_sphereDualKernel hd hs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable (F' s) μ₀ :=
    (continuous_sphereDualKernelDeriv hd hs).aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂μ₀, ∀ t ∈ Metric.ball s e, ‖F' t u‖ ≤ M_bd := by
    refine ae_of_all _ fun u t ht ↦ ?_
    have hta : a < t := by rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; linarith
    have hq1 := firstCoord_sq_le_one hd u
    have ht1 : a + 1 ≤ t + 1 := by linarith
    have hden_ge : min 1 (a + 1) ≤ t * ((u : V) ⟨0, hd⟩) ^ 2 + 1 := by
      rcases le_or_gt 0 t with ht0 | ht0
      · exact (min_le_left _ _).trans (by nlinarith [sq_nonneg ((u : V) ⟨0, hd⟩)])
      · exact (min_le_right _ _).trans (by nlinarith)
    have hden_pos : 0 < 2 * Real.sqrt (t + 1) * (t * ((u : V) ⟨0, hd⟩) ^ 2 + 1) *
        Real.sqrt (t * ((u : V) ⟨0, hd⟩) ^ 2 + 1) :=
      mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith)))
        (hm_pos.trans_le hden_ge)) (Real.sqrt_pos.mpr (hm_pos.trans_le hden_ge))
    have hnum_nn : 0 ≤ ((u : V) ⟨0, hd⟩) ^ 2 * (1 - ((u : V) ⟨0, hd⟩) ^ 2) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have hnum_le : ((u : V) ⟨0, hd⟩) ^ 2 * (1 - ((u : V) ⟨0, hd⟩) ^ 2) ≤ 1 := by
      nlinarith [sq_nonneg ((u : V) ⟨0, hd⟩)]
    have hden_lb : 2 * Real.sqrt (a + 1) * min 1 (a + 1) * Real.sqrt (min 1 (a + 1)) ≤
        2 * Real.sqrt (t + 1) * (t * ((u : V) ⟨0, hd⟩) ^ 2 + 1) *
        Real.sqrt (t * ((u : V) ⟨0, hd⟩) ^ 2 + 1) := by
      have h0 : 0 ≤ 2 * Real.sqrt (t + 1) * (t * ((u : V) ⟨0, hd⟩) ^ 2 + 1) :=
        mul_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _)) (hm_pos.trans_le hden_ge).le
      gcongr
    rw [Real.norm_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
    exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans (by
      rw [one_div]; exact inv_anti₀ (by positivity) hden_lb)
  have h_deriv : ∀ᵐ u ∂μ₀, ∀ t ∈ Metric.ball s e, HasDerivAt (fun t ↦ F t u) (F' t u) t :=
    ae_of_all _ fun u t ht ↦ hasDerivAt_sphereDualKernel hd (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; linarith) u
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s he_pos)
    hF_meas hF_int hF'_meas h_bound (integrable_const M_bd) h_deriv).2
  have hprof : sphereDualProfile d = fun t ↦ (roundSphereVolume (d - 1))⁻¹ * ∫ u, F t u ∂μ₀ := by
    ext t; rw [sphereDualProfile_def]; simp_rw [firstCoord_eq hd]; rfl
  have hder : sphereDualProfileDeriv d s =
      (roundSphereVolume (d - 1))⁻¹ * ∫ u, F' s u ∂μ₀ := by
    rw [sphereDualProfileDeriv_def]; simp_rw [firstCoord_eq hd]; rfl
  rw [hprof, hder]
  exact hd_int.const_mul (roundSphereVolume (d - 1))⁻¹

private lemma continuousOn_sphereDualProfileDeriv {d : ℕ} (hd : 1 ≤ d) :
    ContinuousOn (sphereDualProfileDeriv d) (Ioi (-1 : ℝ)) := by
  let V := EuclideanSpace ℝ (Fin d)
  let μ₀ := Measure.toSphere (volume : Measure V)
  intro s (hs : -1 < s)
  let e : ℝ := (s + 1) / 2
  have he_pos : 0 < e := by dsimp [e]; linarith
  let a : ℝ := s - e
  have ha_pos : 0 < a + 1 := by dsimp [a, e]; linarith
  have hm_pos : 0 < min 1 (a + 1) := lt_min zero_lt_one ha_pos
  let M_bd : ℝ := (2 * Real.sqrt (a + 1) * min 1 (a + 1) * Real.sqrt (min 1 (a + 1)))⁻¹
  let F' : ℝ → sphere (0 : V) 1 → ℝ := fun t u ↦
    ((u : V) ⟨0, hd⟩) ^ 2 * (1 - ((u : V) ⟨0, hd⟩) ^ 2) /
      (2 * Real.sqrt (t + 1) * (t * ((u : V) ⟨0, hd⟩) ^ 2 + 1) *
        Real.sqrt (t * ((u : V) ⟨0, hd⟩) ^ 2 + 1))
  have hc : ContinuousAt (fun t ↦ ∫ u : sphere (0 : V) 1, F' t u ∂μ₀) s := by
    refine continuousAt_of_dominated (bound := fun _ ↦ M_bd) ?_ ?_ (integrable_const M_bd) ?_
    · filter_upwards [Ioi_mem_nhds hs] with t ht
      exact (continuous_sphereDualKernelDeriv hd ht).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds s he_pos] with t ht
      refine ae_of_all _ fun u ↦ ?_
      have hta : a < t := by rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; linarith
      have hq1 := firstCoord_sq_le_one hd u
      have ht1 : a + 1 ≤ t + 1 := by linarith
      have hden_ge : min 1 (a + 1) ≤ t * ((u : V) ⟨0, hd⟩) ^ 2 + 1 := by
        rcases le_or_gt 0 t with ht0 | ht0
        · exact (min_le_left _ _).trans (by nlinarith [sq_nonneg ((u : V) ⟨0, hd⟩)])
        · exact (min_le_right _ _).trans (by nlinarith)
      have hden_pos : 0 < 2 * Real.sqrt (t + 1) * (t * ((u : V) ⟨0, hd⟩) ^ 2 + 1) *
          Real.sqrt (t * ((u : V) ⟨0, hd⟩) ^ 2 + 1) :=
        mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith)))
          (hm_pos.trans_le hden_ge)) (Real.sqrt_pos.mpr (hm_pos.trans_le hden_ge))
      have hnum_nn : 0 ≤ ((u : V) ⟨0, hd⟩) ^ 2 * (1 - ((u : V) ⟨0, hd⟩) ^ 2) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      have hnum_le : ((u : V) ⟨0, hd⟩) ^ 2 * (1 - ((u : V) ⟨0, hd⟩) ^ 2) ≤ 1 := by
        nlinarith [sq_nonneg ((u : V) ⟨0, hd⟩)]
      have hden_lb : 2 * Real.sqrt (a + 1) * min 1 (a + 1) * Real.sqrt (min 1 (a + 1)) ≤
          2 * Real.sqrt (t + 1) * (t * ((u : V) ⟨0, hd⟩) ^ 2 + 1) *
          Real.sqrt (t * ((u : V) ⟨0, hd⟩) ^ 2 + 1) := by
        have h0 : 0 ≤ 2 * Real.sqrt (t + 1) * (t * ((u : V) ⟨0, hd⟩) ^ 2 + 1) :=
          mul_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _)) (hm_pos.trans_le hden_ge).le
        gcongr
      rw [Real.norm_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
      exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans (by
        rw [one_div]; exact inv_anti₀ (by positivity) hden_lb)
    · refine ae_of_all _ fun u ↦ ?_
      have hden : 0 < 2 * Real.sqrt (s + 1) * (s * ((u : V) ⟨0, hd⟩) ^ 2 + 1) *
          Real.sqrt (s * ((u : V) ⟨0, hd⟩) ^ 2 + 1) :=
        mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith)))
          (denom_pos_of_gt_neg_one hs (sq_nonneg _) (firstCoord_sq_le_one hd u)))
          (Real.sqrt_pos.mpr (denom_pos_of_gt_neg_one hs (sq_nonneg _) (firstCoord_sq_le_one hd u)))
      exact continuousAt_const.div (((continuousAt_const.mul ((continuousAt_id.add
        continuousAt_const).sqrt)).mul ((continuousAt_id.mul continuousAt_const).add
        continuousAt_const)).mul ((continuousAt_id.mul continuousAt_const).add
        continuousAt_const).sqrt) hden.ne'
  have hder : sphereDualProfileDeriv d = fun t ↦ (roundSphereVolume (d - 1))⁻¹ * ∫ u, F' t u ∂μ₀ :=
    by ext t; rw [sphereDualProfileDeriv_def]; simp_rw [firstCoord_eq hd]; rfl
  rw [hder]
  exact (continuousAt_const.mul hc).continuousWithinAt

/-- Continuous differentiability (`C¹`) of `RiemannianBV.sphereDualProfile d` on `(-1, ∞)`. -/
theorem contDiffOn_sphereDualProfile {d : ℕ} (hd : 1 ≤ d) :
    ContDiffOn ℝ 1 (sphereDualProfile d) (Ioi (-1 : ℝ)) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi (-1 : ℝ))]
  refine ⟨fun s hs ↦ (sphereDualProfile_hasDerivAt hd hs).differentiableAt.differentiableWithinAt,
    ?_⟩
  refine (continuousOn_sphereDualProfileDeriv hd).congr fun s hs ↦ ?_
  rw [(sphereDualProfile_hasDerivAt hd hs).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ioi (-1 : ℝ) s hs)]

/-- Uniform derivative bound `0 ≤ 2 * s * sphereDualProfileDeriv d s ≤ 1` for `s ≥ 0`. -/
theorem sphereDualProfileDeriv_bounds {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ 2 * s * sphereDualProfileDeriv d s ∧ 2 * s * sphereDualProfileDeriv d s ≤ 1 := by
  let V := EuclideanSpace ℝ (Fin d)
  let μ₀ := Measure.toSphere (volume : Measure V)
  have hσ_pos : 0 < roundSphereVolume (d - 1) := roundSphereVolume_pos (d - 1)
  have hvol : (roundSphereVolume (d - 1))⁻¹ * ∫ _ : sphere (0 : V) 1, (1 : ℝ) ∂μ₀ = 1 := by
    have h_eq : (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) =
        roundSphereVolume (d - 1) := by
      rw [roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (d - 1),
        show ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) by rw [Nat.cast_sub hd, Nat.cast_one]; ring]
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def,
      toSphere_volume_apply_univ, finrank_euclideanSpace_fin, h_eq,
      ENNReal.toReal_ofReal hσ_pos.le, inv_mul_cancel₀ hσ_pos.ne']
  have hpt : ∀ u : sphere (0 : V) 1,
      0 ≤ 2 * s * (((u : V) ⟨0, hd⟩) ^ 2 * (1 - ((u : V) ⟨0, hd⟩) ^ 2) /
        (2 * Real.sqrt (s + 1) * (s * ((u : V) ⟨0, hd⟩) ^ 2 + 1) *
          Real.sqrt (s * ((u : V) ⟨0, hd⟩) ^ 2 + 1))) ∧
      2 * s * (((u : V) ⟨0, hd⟩) ^ 2 * (1 - ((u : V) ⟨0, hd⟩) ^ 2) /
        (2 * Real.sqrt (s + 1) * (s * ((u : V) ⟨0, hd⟩) ^ 2 + 1) *
          Real.sqrt (s * ((u : V) ⟨0, hd⟩) ^ 2 + 1))) ≤ 1 := fun u ↦ by
    set q := ((u : V) ⟨0, hd⟩) ^ 2
    have hq0 : 0 ≤ q := sq_nonneg _
    have hq1 : q ≤ 1 := firstCoord_sq_le_one hd u
    have hs1 : 1 ≤ Real.sqrt (s + 1) := Real.one_le_sqrt.mpr (by linarith)
    have hsd : 1 ≤ Real.sqrt (s * q + 1) := Real.one_le_sqrt.mpr (by nlinarith)
    have hden_pos : 0 < 2 * Real.sqrt (s + 1) * (s * q + 1) * Real.sqrt (s * q + 1) := by
      positivity
    refine ⟨mul_nonneg (by positivity) (div_nonneg (mul_nonneg hq0 (by linarith)) hden_pos.le), ?_⟩
    rw [mul_div_assoc', div_le_one hden_pos]
    have hsq1 : s * q ≤ s * q + 1 := by linarith
    have h1q : 1 - q ≤ 1 := by linarith
    calc 2 * s * (q * (1 - q)) = 2 * (s * q) * (1 - q) := by ring
      _ ≤ 2 * (s * q + 1) * 1 := by gcongr
      _ = 2 * 1 * (s * q + 1) * 1 := by ring
      _ ≤ 2 * Real.sqrt (s + 1) * (s * q + 1) * Real.sqrt (s * q + 1) := by gcongr
  rw [sphereDualProfileDeriv_def]
  simp_rw [firstCoord_eq hd]
  rw [mul_left_comm, ← integral_const_mul]
  refine ⟨mul_nonneg (inv_nonneg.mpr hσ_pos.le) (integral_nonneg fun u ↦ (hpt u).1), ?_⟩
  conv_rhs => rw [← hvol]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ (integrable_const 1) fun u ↦ (hpt u).2)
    (inv_nonneg.mpr hσ_pos.le)
  exact (continuous_const.mul (continuous_sphereDualKernelDeriv hd
    (by linarith))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Asymptotic decay `2 * s * sphereDualProfileDeriv d s → 0` as `s → ∞`. -/
theorem tendsto_mul_sphereDualProfileDeriv_atTop {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun s : ℝ ↦ 2 * s * sphereDualProfileDeriv d s) atTop (𝓝 0) := by
  let V := EuclideanSpace ℝ (Fin d)
  let μ₀ := Measure.toSphere (volume : Measure V)
  have hlim : Tendsto (fun s : ℝ ↦ ∫ u : sphere (0 : V) 1,
      2 * s * (((u : V) ⟨0, hd⟩) ^ 2 * (1 - ((u : V) ⟨0, hd⟩) ^ 2) /
        (2 * Real.sqrt (s + 1) * (s * ((u : V) ⟨0, hd⟩) ^ 2 + 1) *
          Real.sqrt (s * ((u : V) ⟨0, hd⟩) ^ 2 + 1))) ∂μ₀) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : sphere (0 : V) 1, (0 : ℝ) ∂μ₀ by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const 1) ?_
    · filter_upwards [eventually_gt_atTop (-1 : ℝ)] with s hs
      exact (continuous_const.mul (continuous_sphereDualKernelDeriv hd hs)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      refine ae_of_all _ fun u ↦ ?_
      set q := ((u : V) ⟨0, hd⟩) ^ 2
      have hq0 : 0 ≤ q := sq_nonneg _
      have hq1 : q ≤ 1 := firstCoord_sq_le_one hd u
      have hs1 : 1 ≤ Real.sqrt (s + 1) := Real.one_le_sqrt.mpr (by linarith)
      have hsd : 1 ≤ Real.sqrt (s * q + 1) := Real.one_le_sqrt.mpr (by nlinarith)
      have hden_pos : 0 < 2 * Real.sqrt (s + 1) * (s * q + 1) * Real.sqrt (s * q + 1) := by
        positivity
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (div_nonneg
        (mul_nonneg hq0 (by linarith)) hden_pos.le)), mul_div_assoc', div_le_one hden_pos]
      have hsq1 : s * q ≤ s * q + 1 := by linarith
      have h1q : 1 - q ≤ 1 := by linarith
      calc 2 * s * (q * (1 - q)) = 2 * (s * q) * (1 - q) := by ring
        _ ≤ 2 * (s * q + 1) * 1 := by gcongr
        _ = 2 * 1 * (s * q + 1) * 1 := by ring
        _ ≤ 2 * Real.sqrt (s + 1) * (s * q + 1) * Real.sqrt (s * q + 1) := by gcongr
    · refine ae_of_all _ fun u ↦ ?_
      set c := (u : V) ⟨0, hd⟩
      rcases eq_or_ne c 0 with hc0 | hc0
      · simp [hc0]
      · have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
        have hdom : ∀ᶠ s in atTop,
            0 ≤ 2 * s * (c ^ 2 * (1 - c ^ 2) /
              (2 * Real.sqrt (s + 1) * (s * c ^ 2 + 1) * Real.sqrt (s * c ^ 2 + 1))) ∧
            2 * s * (c ^ 2 * (1 - c ^ 2) /
              (2 * Real.sqrt (s + 1) * (s * c ^ 2 + 1) * Real.sqrt (s * c ^ 2 + 1))) ≤
              (Real.sqrt (s + 1))⁻¹ := by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
          have hq1 := firstCoord_sq_le_one hd u
          have hs1 : 0 < Real.sqrt (s + 1) := Real.sqrt_pos.mpr (by linarith)
          have hsd : 1 ≤ Real.sqrt (s * c ^ 2 + 1) := Real.one_le_sqrt.mpr (by nlinarith)
          have hden_pos : 0 < 2 * Real.sqrt (s + 1) * (s * c ^ 2 + 1) *
              Real.sqrt (s * c ^ 2 + 1) := by positivity
          refine ⟨mul_nonneg (by positivity) (div_nonneg (mul_nonneg hc2.le (by linarith))
              hden_pos.le), ?_⟩
          rw [mul_div_assoc', div_le_iff₀ hden_pos, show (Real.sqrt (s + 1))⁻¹ *
              (2 * Real.sqrt (s + 1) * (s * c ^ 2 + 1) * Real.sqrt (s * c ^ 2 + 1)) =
              2 * (s * c ^ 2 + 1) * Real.sqrt (s * c ^ 2 + 1) by field_simp [hs1.ne']]
          have hsq1 : s * c ^ 2 ≤ s * c ^ 2 + 1 := by linarith
          have h1c : 1 - c ^ 2 ≤ 1 := by linarith
          calc 2 * s * (c ^ 2 * (1 - c ^ 2)) = 2 * (s * c ^ 2) * (1 - c ^ 2) := by ring
            _ ≤ 2 * (s * c ^ 2 + 1) * 1 := by gcongr
            _ ≤ 2 * (s * c ^ 2 + 1) * Real.sqrt (s * c ^ 2 + 1) := by gcongr
        have hinv : Tendsto (fun s : ℝ ↦ (Real.sqrt (s + 1))⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
            (tendsto_id.atTop_add tendsto_const_nhds))
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
          (hdom.mono fun _ h ↦ h.1) (hdom.mono fun _ h ↦ h.2)
  have hrew : (fun s : ℝ ↦ 2 * s * sphereDualProfileDeriv d s) =
      fun s ↦ (roundSphereVolume (d - 1))⁻¹ * ∫ u : sphere (0 : V) 1,
        2 * s * (((u : V) ⟨0, hd⟩) ^ 2 * (1 - ((u : V) ⟨0, hd⟩) ^ 2) /
          (2 * Real.sqrt (s + 1) * (s * ((u : V) ⟨0, hd⟩) ^ 2 + 1) *
            Real.sqrt (s * ((u : V) ⟨0, hd⟩) ^ 2 + 1))) ∂μ₀ := by
    ext s; rw [sphereDualProfileDeriv_def]; simp_rw [firstCoord_eq hd]
    rw [mul_left_comm, ← integral_const_mul]
  rw [hrew]
  simpa only [mul_zero] using hlim.const_mul (roundSphereVolume (d - 1))⁻¹

/-! ### Section 2: Orthogonal Reflection Averaging on Unit Spheres -/

private lemma integral_toSphere_linearIsometryEquiv
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (Φ : V ≃ₗᵢ[ℝ] W) (h : sphere (0 : W) 1 → ℝ) :
    ∫ u : sphere (0 : V) 1, h ⟨Φ u.1, by simp⟩ ∂Measure.toSphere (volume : Measure V) =
      ∫ θ : sphere (0 : W) 1, h θ ∂Measure.toSphere (volume : Measure W) := by
  have hmap := LinearIsometryEquiv.map_toSphere Φ (volume : Measure V)
  rw [Φ.measurePreserving.map_eq] at hmap
  have hemb : MeasurableEmbedding (Subtype.map Φ fun (u : V) (hu : u ∈ sphere (0 : V) 1) ↦
      mem_sphere_zero_iff_norm.mpr (by rw [Φ.norm_map]; exact mem_sphere_zero_iff_norm.mp hu)) :=
    Homeomorph.measurableEmbedding
      { toFun := Subtype.map Φ fun _ hu ↦ by simpa [Φ.norm_map] using hu
        invFun := Subtype.map Φ.symm fun _ hu ↦ by simpa [Φ.symm.norm_map] using hu
        left_inv := fun u ↦ Subtype.ext (Φ.symm_apply_apply u.1)
        right_inv := fun u ↦ Subtype.ext (Φ.apply_symm_apply u.1)
        continuous_toFun := Φ.continuous.subtype_map _
        continuous_invFun := Φ.symm.continuous.subtype_map _ }
  rw [← hmap, hemb.integral_map]; rfl

private def householderReflection {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e₀ : V} (he₀ : ‖e₀‖ = 1) : V ≃ₗᵢ[ℝ] V where
  toFun u := (2 * ⟪e₀, u⟫_ℝ) • e₀ - u
  invFun u := (2 * ⟪e₀, u⟫_ℝ) • e₀ - u
  map_add' x y := by rw [inner_add_right, mul_add, add_smul]; abel
  map_smul' c x := by
    rw [real_inner_smul_right, RingHom.id_apply]
    module
  left_inv x := by
    have hnorm : ⟪e₀, x⟫_ℝ = ⟪e₀, (2 * ⟪e₀, x⟫_ℝ) • e₀ - x⟫_ℝ := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀]; ring
    change (2 * ⟪e₀, (2 * ⟪e₀, x⟫_ℝ) • e₀ - x⟫_ℝ) • e₀ - ((2 * ⟪e₀, x⟫_ℝ) • e₀ - x) = x
    rw [← hnorm]; abel
  right_inv x := by
    have hnorm : ⟪e₀, x⟫_ℝ = ⟪e₀, (2 * ⟪e₀, x⟫_ℝ) • e₀ - x⟫_ℝ := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀]; ring
    change (2 * ⟪e₀, (2 * ⟪e₀, x⟫_ℝ) • e₀ - x⟫_ℝ) • e₀ - ((2 * ⟪e₀, x⟫_ℝ) • e₀ - x) = x
    rw [← hnorm]; abel
  norm_map' x := by
    change ‖(2 * ⟪e₀, x⟫_ℝ) • e₀ - x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₀, real_inner_comm x e₀]
    ring

/-- **Spherical inner-product symmetry via Householder reflection**: for any unit vector `e₀ : V`,
vector `v : V`, and continuous scalar profile `ψ : ℝ → ℝ`,
`∫_{S(V)} ψ ⟪e₀, w⟫ ⟪v, w⟫ = ⟪e₀, v⟫ ∫_{S(V)} ψ ⟪e₀, w⟫ ⟪e₀, w⟫`. -/
theorem integral_sphere_comp_inner_mul_inner {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {e₀ : V} (he₀ : ‖e₀‖ = 1) (v : V) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ∫ w : sphere (0 : V) 1, ψ ⟪e₀, (w : V)⟫_ℝ * ⟪v, (w : V)⟫_ℝ
        ∂Measure.toSphere (volume : Measure V) =
      ⟪e₀, v⟫_ℝ * ∫ w : sphere (0 : V) 1, ψ ⟪e₀, (w : V)⟫_ℝ * ⟪e₀, (w : V)⟫_ℝ
        ∂Measure.toSphere (volume : Measure V) := by
  let μ₀ := Measure.toSphere (volume : Measure V)
  let R := householderReflection he₀
  let v_perp : V := v - ⟪e₀, v⟫_ℝ • e₀
  have hv_orth : ⟪v_perp, e₀⟫_ℝ = 0 := by
    dsimp only [v_perp]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₀, real_inner_comm]
    ring
  have hperp_int : ∫ w : sphere (0 : V) 1, ψ ⟪e₀, (w : V)⟫_ℝ * ⟪v_perp, (w : V)⟫_ℝ ∂μ₀ = 0 := by
    have hinv := integral_toSphere_linearIsometryEquiv R
      (fun w : sphere (0 : V) 1 ↦ ψ ⟪e₀, (w : V)⟫_ℝ * ⟪v_perp, (w : V)⟫_ℝ)
    have hrew : ∀ w : sphere (0 : V) 1,
        ψ ⟪e₀, R (w : V)⟫_ℝ * ⟪v_perp, R (w : V)⟫_ℝ =
          -(ψ ⟪e₀, (w : V)⟫_ℝ * ⟪v_perp, (w : V)⟫_ℝ) := fun w ↦ by
      have h1 : ⟪e₀, R (w : V)⟫_ℝ = ⟪e₀, (w : V)⟫_ℝ := by
        change ⟪e₀, (2 * ⟪e₀, (w : V)⟫_ℝ) • e₀ - (w : V)⟫_ℝ = _
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀]; ring
      have h2 : ⟪v_perp, R (w : V)⟫_ℝ = -⟪v_perp, (w : V)⟫_ℝ := by
        change ⟪v_perp, (2 * ⟪e₀, (w : V)⟫_ℝ) • e₀ - (w : V)⟫_ℝ = _
        rw [inner_sub_right, real_inner_smul_right, hv_orth, mul_zero, zero_sub]
      rw [h1, h2, mul_neg]
    simp_rw [hrew, integral_neg] at hinv
    linarith
  have hcont_c : Continuous fun w : sphere (0 : V) 1 ↦ ψ ⟪e₀, (w : V)⟫_ℝ :=
    hψ.comp (continuous_const.inner continuous_subtype_val)
  have hint_par : Integrable (fun w : sphere (0 : V) 1 ↦
      ⟪e₀, v⟫_ℝ * (ψ ⟪e₀, (w : V)⟫_ℝ * ⟪e₀, (w : V)⟫_ℝ)) μ₀ :=
    (continuous_const.mul (hcont_c.mul (continuous_const.inner
      continuous_subtype_val))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_perp : Integrable (fun w : sphere (0 : V) 1 ↦
      ψ ⟪e₀, (w : V)⟫_ℝ * ⟪v_perp, (w : V)⟫_ℝ) μ₀ :=
    (hcont_c.mul (continuous_const.inner
      continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdecomp : ∀ w : sphere (0 : V) 1,
      ψ ⟪e₀, (w : V)⟫_ℝ * ⟪v, (w : V)⟫_ℝ =
        ⟪e₀, v⟫_ℝ * (ψ ⟪e₀, (w : V)⟫_ℝ * ⟪e₀, (w : V)⟫_ℝ) +
          ψ ⟪e₀, (w : V)⟫_ℝ * ⟪v_perp, (w : V)⟫_ℝ := fun w ↦ by
    have hv_eq : v = ⟪e₀, v⟫_ℝ • e₀ + v_perp := by dsimp [v_perp]; abel
    conv_lhs => rw [hv_eq, inner_add_left, real_inner_smul_left]
    ring
  simp_rw [hdecomp]
  rw [integral_add hint_par hint_perp, hperp_int, add_zero, integral_const_mul]

/-- **Spherical dual vector identity**: in any finite-dimensional real inner product space `V` of
dimension `d ≥ 1` (and used primarily for `d ≥ 2`), averaging the smooth dual kernel against
`⟪v, w⟫` over the unit sphere in `V` yields `sphereDualProfile d (‖u‖^2 / ε^2) * ⟪u, v⟫`. -/
theorem integral_sphere_dualKernel_mul_inner {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (hd : 1 ≤ Module.finrank ℝ V)
    (u v : V) {ε : ℝ} (hε : 0 < ε) :
    (roundSphereVolume (Module.finrank ℝ V - 1))⁻¹ *
        ∫ w : sphere (0 : V) 1,
          (Real.sqrt (‖u‖ ^ 2 + ε ^ 2) *
            (⟪u, (w : V)⟫_ℝ / Real.sqrt (⟪u, (w : V)⟫_ℝ ^ 2 + ε ^ 2))) *
            ⟪v, (w : V)⟫_ℝ
          ∂Measure.toSphere (volume : Measure V) =
      sphereDualProfile (Module.finrank ℝ V) (‖u‖ ^ 2 / ε ^ 2) * ⟪u, v⟫_ℝ := by
  classical
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let e₀ : V := ‖u‖⁻¹ • u
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
  have hu_eq : u = ‖u‖ • e₀ := by
    dsimp only [e₀]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
  let ψ : ℝ → ℝ := fun t ↦
    Real.sqrt (‖u‖ ^ 2 + ε ^ 2) * (‖u‖ * t / Real.sqrt ((‖u‖ * t) ^ 2 + ε ^ 2))
  have hψ_cont : Continuous ψ :=
    continuous_const.mul ((continuous_const.mul continuous_id).div
      ((((continuous_const.mul continuous_id).pow 2).add continuous_const).sqrt)
      fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  have hrew1 : ∀ w : sphere (0 : V) 1,
      (Real.sqrt (‖u‖ ^ 2 + ε ^ 2) *
        (⟪u, (w : V)⟫_ℝ / Real.sqrt (⟪u, (w : V)⟫_ℝ ^ 2 + ε ^ 2))) * ⟪v, (w : V)⟫_ℝ =
        ψ ⟪e₀, (w : V)⟫_ℝ * ⟪v, (w : V)⟫_ℝ := fun w ↦ by
    have huw : ⟪u, (w : V)⟫_ℝ = ‖u‖ * ⟪e₀, (w : V)⟫_ℝ := by
      conv_lhs => rw [hu_eq, real_inner_smul_left]
    dsimp only [ψ]
    rw [huw]
  simp_rw [hrew1]
  rw [integral_sphere_comp_inner_mul_inner he₀ v hψ_cont]
  have hsing : Orthonormal ℝ ((↑) : ({e₀} : Set V) → V) :=
    ⟨fun ⟨_, hx⟩ ↦ mem_singleton_iff.mp hx ▸ he₀, fun ⟨_, hx⟩ ⟨_, hy⟩ hne ↦
      absurd (Subtype.ext ((mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm)) hne⟩
  obtain ⟨u_set, b, heu, hb⟩ := hsing.exists_orthonormalBasis_extension
  have hu_card : u_set.card = Module.finrank ℝ V :=
    (Module.finrank_eq_card_finset_basis b.toBasis).symm
  let w₀ : u_set := ⟨e₀, heu (mem_singleton e₀)⟩
  let e_fin := u_set.equivFinOfCardEq hu_card
  let σ : u_set ≃ Fin (Module.finrank ℝ V) := e_fin.trans (Equiv.swap (e_fin w₀) ⟨0, hd⟩)
  let b' : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := b.reindex σ
  have hb'0 : b' ⟨0, hd⟩ = e₀ := by
    have hσ0 : σ.symm ⟨0, hd⟩ = w₀ := by rw [Equiv.symm_apply_eq]; simp [σ]
    dsimp only [b']
    rw [OrthonormalBasis.reindex_apply, hσ0, hb]
  have hcoord : ∀ w : V, (b'.repr w) ⟨0, hd⟩ = ⟪e₀, w⟫_ℝ := fun w ↦ by
    rw [b'.repr_apply_apply w ⟨0, hd⟩, hb'0]
  have hsph := (integral_toSphere_linearIsometryEquiv b'.repr
    (fun z : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) 1 ↦
      ((z : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) ⟨0, hd⟩) ^ 2 *
        Real.sqrt ((‖u‖ ^ 2 / ε ^ 2 + 1) /
          ((‖u‖ ^ 2 / ε ^ 2) *
            ((z : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) ⟨0, hd⟩) ^ 2 + 1)))).symm
  have hrew2 : ∀ w : sphere (0 : V) 1,
      ψ ⟪e₀, (w : V)⟫_ℝ * ⟪e₀, (w : V)⟫_ℝ =
        ‖u‖ * (((b'.repr (w : V)) ⟨0, hd⟩) ^ 2 * Real.sqrt ((‖u‖ ^ 2 / ε ^ 2 + 1) /
          ((‖u‖ ^ 2 / ε ^ 2) * ((b'.repr (w : V)) ⟨0, hd⟩) ^ 2 + 1))) := fun w ↦ by
    rw [hcoord (w : V)]
    set t := ⟪e₀, (w : V)⟫_ℝ
    dsimp only [ψ]
    have hden1 : 0 < ‖u‖ ^ 2 * t ^ 2 + ε ^ 2 := by positivity
    have hden2 : 0 < (‖u‖ ^ 2 / ε ^ 2) * t ^ 2 + 1 := by positivity
    have hsq_eq : (‖u‖ ^ 2 + ε ^ 2) / (‖u‖ ^ 2 * t ^ 2 + ε ^ 2) =
        (‖u‖ ^ 2 / ε ^ 2 + 1) / ((‖u‖ ^ 2 / ε ^ 2) * t ^ 2 + 1) := by
      field_simp [hε.ne']
    rw [← hsq_eq, Real.sqrt_div (by positivity), mul_pow]
    field_simp [(Real.sqrt_pos.mpr hden1).ne']
  simp_rw [hrew2, integral_const_mul]
  rw [← hsph, sphereDualProfile_def]
  simp_rw [firstCoord_eq hd]
  have huv : ⟪e₀, v⟫_ℝ * ‖u‖ = ⟪u, v⟫_ℝ := by
    conv_rhs => rw [hu_eq, real_inner_smul_left]
    ring
  calc (roundSphereVolume (Module.finrank ℝ V - 1))⁻¹ *
        (⟪e₀, v⟫_ℝ * (‖u‖ * ∫ z : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) 1,
          ((z : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) ⟨0, hd⟩) ^ 2 *
            Real.sqrt ((‖u‖ ^ 2 / ε ^ 2 + 1) /
              ((‖u‖ ^ 2 / ε ^ 2) *
                ((z : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) ⟨0, hd⟩) ^ 2 + 1))
          ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ V))))))
      = ((roundSphereVolume (Module.finrank ℝ V - 1))⁻¹ *
          ∫ z : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) 1,
            ((z : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) ⟨0, hd⟩) ^ 2 *
              Real.sqrt ((‖u‖ ^ 2 / ε ^ 2 + 1) /
                ((‖u‖ ^ 2 / ε ^ 2) *
                  ((z : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) ⟨0, hd⟩) ^ 2 + 1))
            ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ V))))) *
          (⟪e₀, v⟫_ℝ * ‖u‖) := by ring
    _ = _ := by rw [huv]

end RiemannianBV
