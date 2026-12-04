/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SphereDirichletSpectrum
public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.JumpDirichletHeatKernel.StableKilledKernel
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
import PaperLib.Probability.JumpDirichletHeatKernel.ConeRadialMode
import PaperLib.Probability.JumpDirichletHeatKernel.StableExitProcess
import PaperLib.Probability.MarkovProcess.ConeModeProjection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Dirichlet Heat Kernel in Smooth Euclidean Cones

For Brownian motion killed upon exiting a smooth open cone
`K = openConeOfSphere Ω ⊆ EuclideanSpace ℝ (Fin d)` (`d = n + 1`, `n ≥ 1`), separation of variables
in polar coordinates decomposes the Dirichlet transition density `stableKilledKernel d 2 K` along a
Dirichlet Laplace–Beltrami eigenbasis `(lam, m)` of the spherical slice `Ω ⊆ Sⁿ` into radial
Hankel–Weber heat modes governed by `Real.besselI`:

1. **Spectral indices and single-mode Bessel–eigenfunction kernel**: Bessel order `coneEigenBeta`,
   harmonic homogeneity exponent `coneEigenExp` solving `b² + (d - 2) b = λ`, and the single-mode
   kernel `coneHeatKernelMode` with positive/nonpositive-time, origin, and exterior vanishing APIs.
2. **Analytical properties and `d = 1` reflection base case (under standard Lean axioms)**: spatial
   symmetry, exact parabolic cone scaling, diagonal nonnegativity, ground-mode strict interior
   positivity, modified Bessel ratio monotonicity `besselI_le_rpow_mul_of_le` and summability
   transfer across `t ≥ t₀`, large-time power-law asymptotics
   `tendsto_rpow_mul_coneHeatKernelMode_atTop`, and the closed-form half-integer identity
   `besselI_one_half` identifying the `d = 1` radial Bessel factor with the reflected half-line
   Gaussian kernel `halfLine_reflected_gaussian_eq_besselI`.
3. **Hypothesis-sharpness theorems (under standard Lean axioms)**: strict anomalous decay
   `tendsto_rpow_dim_div_two_mul_coneHeatKernelMode_zero` whenever `λ > 0` versus whole-space
   Gaussian scaling `tendsto_rpow_mul_gaussianWholeSpaceKernel_atTop`, and strict diagonal loss
   `tsum_tail_coneHeatKernelMode_diag_lt` when the ground mode `j = 0` is omitted.
4. **Bañuelos–Smits cone Dirichlet heat kernel expansion**: unconditional proof of
   `banuelosSmits_cone_heatKernel_hasSum`, global `ℝ × ℝᵈ × ℝᵈ` series convergence
   `hasSum_coneHeatKernelMode_global`, and `stableKilledKernel_eq_tsum_coneHeatKernelMode` under
   standard Lean axioms via parabolic uniqueness, polar mode projection, Parseval completeness,
   Weber's radial semigroup identity, and Bessel power-series Cauchy–Schwarz, together with the
   smooth-cone eigenbasis corollaries `exists_eigenbasis_and_hasSum_of_isSmoothOpenCone`,
   `stableKilledKernel_cone_diag_pos`, and `stableKilledKernel_posQuadrant2D_diag_pos`.

## Main declarations

* `ProbabilityTheory.coneEigenBeta`, `ProbabilityTheory.coneEigenExp`,
  `ProbabilityTheory.coneHeatKernelMode`.
* `ProbabilityTheory.coneHeatKernelMode_symm`, `ProbabilityTheory.coneHeatKernelMode_scale`,
  `ProbabilityTheory.coneHeatKernelMode_diag_nonneg`,
  `ProbabilityTheory.coneHeatKernelMode_ground_pos`.
* `ProbabilityTheory.besselI_le_rpow_mul_of_le`,
  `ProbabilityTheory.summable_coneHeatKernelMode_of_le`,
  `ProbabilityTheory.tendsto_rpow_mul_coneHeatKernelMode_atTop`.
* `ProbabilityTheory.besselI_one_half`, `ProbabilityTheory.halfLine_reflected_gaussian_eq_besselI`.
* `ProbabilityTheory.tendsto_rpow_mul_gaussianWholeSpaceKernel_atTop`,
  `ProbabilityTheory.tendsto_rpow_dim_div_two_mul_coneHeatKernelMode_zero`,
  `ProbabilityTheory.tsum_tail_coneHeatKernelMode_diag_lt`.
* `ProbabilityTheory.banuelosSmits_cone_heatKernel_hasSum`,
  `ProbabilityTheory.hasSum_coneHeatKernelMode_global`,
  `ProbabilityTheory.stableKilledKernel_eq_tsum_coneHeatKernelMode`,
  `ProbabilityTheory.exists_eigenbasis_and_hasSum_of_isSmoothOpenCone`,
  `ProbabilityTheory.stableKilledKernel_cone_diag_pos`,
  `ProbabilityTheory.stableKilledKernel_posQuadrant2D_diag_pos`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Nat Topology

namespace ProbabilityTheory

/-! ### Section 1: Spectral Indices and Single-Mode Bessel–Eigenfunction Heat Kernel -/

section SpectralIndicesAndMode

/-- The modified Bessel order `β_d(λ) = √(λ + (d - 2)² / 4)` associated with a spherical Dirichlet
eigenvalue `lam` in Euclidean dimension `d`. -/
def coneEigenBeta (d : ℕ) (lam : ℝ) : ℝ :=
  Real.sqrt (lam + ((d : ℝ) - 2) ^ 2 / 4)

/-- Definitional unfolding of `ProbabilityTheory.coneEigenBeta`. -/
theorem coneEigenBeta_def (d : ℕ) (lam : ℝ) :
    coneEigenBeta d lam = Real.sqrt (lam + ((d : ℝ) - 2) ^ 2 / 4) := (rfl)

/-- `coneEigenBeta d lam` is always nonnegative. -/
theorem coneEigenBeta_nonneg (d : ℕ) (lam : ℝ) : 0 ≤ coneEigenBeta d lam :=
  Real.sqrt_nonneg _

/-- Equivalent half-dimension form `coneEigenBeta d lam = √(λ + (d / 2 - 1)²)`. -/
theorem coneEigenBeta_eq_sqrt_half (d : ℕ) (lam : ℝ) :
    coneEigenBeta d lam = Real.sqrt (lam + ((d : ℝ) / 2 - 1) ^ 2) := by
  rw [coneEigenBeta_def]; congr 1; ring

/-- Whenever `0 < lam`, the Bessel index `coneEigenBeta d lam` is strictly positive. -/
theorem coneEigenBeta_pos_of_pos (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    0 < coneEigenBeta d lam :=
  Real.sqrt_pos_of_pos (by positivity)

/-- `lam ↦ coneEigenBeta d lam` is monotone nondecreasing on `ℝ`. -/
theorem monotone_coneEigenBeta (d : ℕ) : Monotone (coneEigenBeta d) :=
  fun _ _ hab ↦ Real.sqrt_le_sqrt (by linarith)

/-- `coneEigenBeta d lam → +∞` as `lam → +∞`. -/
theorem tendsto_coneEigenBeta_atTop (d : ℕ) :
    Tendsto (coneEigenBeta d) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)

/-- The radial harmonic homogeneity exponent `b_d(λ) = β_d(λ) - (d - 2) / 2` associated with a
spherical Dirichlet eigenvalue `lam` in Euclidean dimension `d`. -/
def coneEigenExp (d : ℕ) (lam : ℝ) : ℝ :=
  coneEigenBeta d lam - ((d : ℝ) - 2) / 2

/-- Definitional unfolding of `ProbabilityTheory.coneEigenExp`. -/
theorem coneEigenExp_def (d : ℕ) (lam : ℝ) :
    coneEigenExp d lam = coneEigenBeta d lam - ((d : ℝ) - 2) / 2 := (rfl)

/-- Equivalent form `coneEigenExp d lam = 1 - d / 2 + coneEigenBeta d lam`. -/
theorem coneEigenExp_eq_one_sub_half_add (d : ℕ) (lam : ℝ) :
    coneEigenExp d lam = 1 - (d : ℝ) / 2 + coneEigenBeta d lam := by
  rw [coneEigenExp_def]; ring

/-- Relation `coneEigenExp d lam + d / 2 = coneEigenBeta d lam + 1` between the radial homogeneity
exponent and the large-time decay exponent. -/
theorem coneEigenExp_add_half_sub_one (d : ℕ) (lam : ℝ) :
    coneEigenExp d lam + (d : ℝ) / 2 = coneEigenBeta d lam + 1 := by
  rw [coneEigenExp_def]; ring

/-- Whenever `0 < lam`, the radial homogeneity exponent `coneEigenExp d lam` is strictly positive.
-/
theorem coneEigenExp_pos_of_pos (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    0 < coneEigenExp d lam := by
  have habs : |((d : ℝ) - 2) / 2| < coneEigenBeta d lam := by
    rw [← Real.sqrt_sq_eq_abs, coneEigenBeta_def]
    exact Real.sqrt_lt_sqrt (sq_nonneg _)
      (by linarith [show (((d : ℝ) - 2) / 2) ^ 2 = ((d : ℝ) - 2) ^ 2 / 4 by ring])
  rw [coneEigenExp_def]
  linarith [le_abs_self (((d : ℝ) - 2) / 2)]

/-- Whenever `0 ≤ lam + (d - 2)² / 4`, `b = coneEigenExp d lam` satisfies the polar radial indicial
equation `b² + (d - 2) b = lam`. -/
theorem coneEigenExp_quadratic (d : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam + ((d : ℝ) - 2) ^ 2 / 4) :
    coneEigenExp d lam ^ 2 + ((d : ℝ) - 2) * coneEigenExp d lam = lam := by
  calc coneEigenExp d lam ^ 2 + ((d : ℝ) - 2) * coneEigenExp d lam
      = coneEigenBeta d lam ^ 2 - ((d : ℝ) - 2) ^ 2 / 4 := by rw [coneEigenExp_def]; ring
    _ = lam := by rw [coneEigenBeta_def, Real.sq_sqrt hlam]; ring

/-- Single-mode Bessel–eigenfunction cone heat kernel term in dimension `d` at Bessel order `beta`
and spherical profile `u : S^{d-1} → ℝ` (extended by zero for `t ≤ 0`). -/
def coneHeatKernelMode (d : ℕ) (beta : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < t then
    (1 / t) * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) *
      (‖x‖ * ‖y‖) ^ (1 - (d : ℝ) / 2) * Real.besselI beta (‖x‖ * ‖y‖ / t) *
      TauCeti.Manifold.sphereZeroHomogeneousExt u x *
      TauCeti.Manifold.sphereZeroHomogeneousExt u y
  else 0

/-- Definitional unfolding of `ProbabilityTheory.coneHeatKernelMode`. -/
theorem coneHeatKernelMode_def (d : ℕ) (beta : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    coneHeatKernelMode d beta u t x y =
      if 0 < t then
        (1 / t) * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) *
          (‖x‖ * ‖y‖) ^ (1 - (d : ℝ) / 2) * Real.besselI beta (‖x‖ * ‖y‖ / t) *
          TauCeti.Manifold.sphereZeroHomogeneousExt u x *
          TauCeti.Manifold.sphereZeroHomogeneousExt u y
      else 0 := (rfl)

/-- Positive-time evaluation of `coneHeatKernelMode`. -/
theorem coneHeatKernelMode_of_pos (d : ℕ) (beta : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    coneHeatKernelMode d beta u t x y =
      (1 / t) * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) *
        (‖x‖ * ‖y‖) ^ (1 - (d : ℝ) / 2) * Real.besselI beta (‖x‖ * ‖y‖ / t) *
        TauCeti.Manifold.sphereZeroHomogeneousExt u x *
        TauCeti.Manifold.sphereZeroHomogeneousExt u y := by
  simp only [coneHeatKernelMode, ht, ↓reduceIte]

/-- `coneHeatKernelMode` vanishes identically for nonpositive times `t ≤ 0`. -/
@[simp]
theorem coneHeatKernelMode_of_nonpos (d : ℕ) (beta : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) {t : ℝ} (ht : t ≤ 0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    coneHeatKernelMode d beta u t x y = 0 := by
  simp only [coneHeatKernelMode, not_lt.mpr ht, ↓reduceIte]

/-- `coneHeatKernelMode` vanishes when the first spatial argument is `0`. -/
@[simp]
theorem coneHeatKernelMode_zero_left (d : ℕ) (beta : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    coneHeatKernelMode d beta u t 0 y = 0 := by
  by_cases ht : 0 < t
  · simp [coneHeatKernelMode_of_pos d beta u ht]
  · exact coneHeatKernelMode_of_nonpos d beta u (not_lt.mp ht) 0 y

/-- `coneHeatKernelMode` vanishes when the second spatial argument is `0`. -/
@[simp]
theorem coneHeatKernelMode_zero_right (d : ℕ) (beta : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coneHeatKernelMode d beta u t x 0 = 0 := by
  by_cases ht : 0 < t
  · simp [coneHeatKernelMode_of_pos d beta u ht]
  · exact coneHeatKernelMode_of_nonpos d beta u (not_lt.mp ht) x 0

/-- If `u` vanishes outside `Ω ⊆ S^{d-1}`, then `coneHeatKernelMode d beta u t x y = 0` whenever
`x ∉ openConeOfSphere Ω` or `y ∉ openConeOfSphere Ω`. -/
theorem coneHeatKernelMode_of_notMem {d : ℕ} (beta : ℝ)
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ} (hu : ∀ p ∉ Ω, u p = 0) (t : ℝ)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : x ∉ TauCeti.Manifold.openConeOfSphere Ω ∨ y ∉ TauCeti.Manifold.openConeOfSphere Ω) :
    coneHeatKernelMode d beta u t x y = 0 := by
  have hext_zero : ∀ {z : EuclideanSpace ℝ (Fin d)},
      z ∉ TauCeti.Manifold.openConeOfSphere Ω →
        TauCeti.Manifold.sphereZeroHomogeneousExt u z = 0 := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact TauCeti.Manifold.sphereZeroHomogeneousExt_zero u
    · rw [TauCeti.Manifold.sphereZeroHomogeneousExt_of_ne_zero hz0]
      exact hu _ fun hp ↦
        hz (TauCeti.Manifold.mem_openConeOfSphere_iff_sphereUnitProj.mpr ⟨hz0, hp⟩)
  by_cases ht : 0 < t
  · rw [coneHeatKernelMode_of_pos d beta u ht]
    rcases hxy with hx | hy
    · simp [hext_zero hx]
    · simp [hext_zero hy]
  · exact coneHeatKernelMode_of_nonpos d beta u (not_lt.mp ht) x y

end SpectralIndicesAndMode

/-! ### Section 2: Scaling, Positivity, Monotonicity, Half-Integer Bridge, and Large-Time Limit -/

section ModePropertiesAndHalfLineBridge

/-- Spatial symmetry `coneHeatKernelMode d beta u t x y = coneHeatKernelMode d beta u t y x`. -/
theorem coneHeatKernelMode_symm (d : ℕ) (beta : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    coneHeatKernelMode d beta u t x y = coneHeatKernelMode d beta u t y x := by
  by_cases ht : 0 < t
  · rw [coneHeatKernelMode_of_pos d beta u ht, coneHeatKernelMode_of_pos d beta u ht,
      add_comm (‖x‖ ^ 2) (‖y‖ ^ 2), mul_comm ‖x‖ ‖y‖]
    ring
  · simp [not_lt.mp ht]

/-- Parabolic cone scaling `p(r² t, r • x, r • y) = r⁻ᵈ p(t, x, y)` for `0 < r`. -/
theorem coneHeatKernelMode_scale (d : ℕ) (beta : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    coneHeatKernelMode d beta u (r ^ 2 * t) (r • x) (r • y) =
      r ^ (-(d : ℝ)) * coneHeatKernelMode d beta u t x y := by
  by_cases ht : 0 < t
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hrt : 0 < r ^ 2 * t := by positivity
    have hxy : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
    rw [coneHeatKernelMode_of_pos d beta u hrt, coneHeatKernelMode_of_pos d beta u ht,
      norm_smul, norm_smul, Real.norm_of_nonneg hr.le,
      TauCeti.Manifold.sphereZeroHomogeneousExt_smul_pos hr x,
      TauCeti.Manifold.sphereZeroHomogeneousExt_smul_pos hr y]
    have hexp : -((r * ‖x‖) ^ 2 + (r * ‖y‖) ^ 2) / (2 * (r ^ 2 * t)) =
        -(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t) := by
      field_simp [hr.ne', ht.ne']
    have harg : r * ‖x‖ * (r * ‖y‖) / (r ^ 2 * t) = ‖x‖ * ‖y‖ / t := by
      field_simp [hr.ne', ht.ne']
    have hpow : (1 / (r ^ 2 * t)) * (r * ‖x‖ * (r * ‖y‖)) ^ (1 - (d : ℝ) / 2) =
        r ^ (-(d : ℝ)) * ((1 / t) * (‖x‖ * ‖y‖) ^ (1 - (d : ℝ) / 2)) := by
      have hmul : r * ‖x‖ * (r * ‖y‖) = r ^ 2 * (‖x‖ * ‖y‖) := by ring
      have hr2_inv : (r ^ 2)⁻¹ = r ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
      have hr2_pow : (r ^ 2) ^ (1 - (d : ℝ) / 2) = r ^ (2 - (d : ℝ)) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
        congr 1; push_cast; ring
      rw [hmul, Real.mul_rpow (sq_nonneg r) hxy.le, hr2_pow, one_div_mul_eq_div, div_eq_mul_inv,
        mul_inv, hr2_inv]
      have hadd : r ^ (-2 : ℝ) * r ^ (2 - (d : ℝ)) = r ^ (-(d : ℝ)) := by
        rw [← Real.rpow_add hr]; congr 1; ring
      calc r ^ (2 - (d : ℝ)) * (‖x‖ * ‖y‖) ^ (1 - (d : ℝ) / 2) * (r ^ (-2 : ℝ) * t⁻¹)
          = (r ^ (-2 : ℝ) * r ^ (2 - (d : ℝ))) * (1 / t * (‖x‖ * ‖y‖) ^ (1 - (d : ℝ) / 2)) := by
            ring
        _ = r ^ (-(d : ℝ)) * (1 / t * (‖x‖ * ‖y‖) ^ (1 - (d : ℝ) / 2)) := by rw [hadd]
    rw [hexp, harg]
    calc 1 / (r ^ 2 * t) * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) *
            (r * ‖x‖ * (r * ‖y‖)) ^ (1 - (d : ℝ) / 2) * Real.besselI beta (‖x‖ * ‖y‖ / t) *
            TauCeti.Manifold.sphereZeroHomogeneousExt u x *
            TauCeti.Manifold.sphereZeroHomogeneousExt u y
        = ((1 / (r ^ 2 * t)) * (r * ‖x‖ * (r * ‖y‖)) ^ (1 - (d : ℝ) / 2)) *
            (Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) * Real.besselI beta (‖x‖ * ‖y‖ / t) *
              TauCeti.Manifold.sphereZeroHomogeneousExt u x *
              TauCeti.Manifold.sphereZeroHomogeneousExt u y) := by ring
      _ = r ^ (-(d : ℝ)) * (1 / t * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) *
            (‖x‖ * ‖y‖) ^ (1 - (d : ℝ) / 2) * Real.besselI beta (‖x‖ * ‖y‖ / t) *
            TauCeti.Manifold.sphereZeroHomogeneousExt u x *
            TauCeti.Manifold.sphereZeroHomogeneousExt u y) := by rw [hpow]; ring
  · have ht0 : t ≤ 0 := not_lt.mp ht
    have hrt0 : r ^ 2 * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) ht0
    simp [ht0, hrt0]

/-- Diagonal nonnegativity `0 ≤ coneHeatKernelMode d beta u t x x` whenever `-1 < beta`. -/
theorem coneHeatKernelMode_diag_nonneg (d : ℕ) {beta : ℝ} (hbeta : -1 < beta)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ coneHeatKernelMode d beta u t x x := by
  by_cases ht : 0 < t
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [coneHeatKernelMode_of_pos d beta u ht]
      have hxx : 0 < ‖x‖ * ‖x‖ := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hx)
      have hbessel : 0 < Real.besselI beta (‖x‖ * ‖x‖ / t) :=
        Real.besselI_pos hbeta (div_pos hxx ht)
      have hpref : 0 ≤ 1 / t * Real.exp (-(‖x‖ ^ 2 + ‖x‖ ^ 2) / (2 * t)) *
          (‖x‖ * ‖x‖) ^ (1 - (d : ℝ) / 2) * Real.besselI beta (‖x‖ * ‖x‖ / t) := by positivity
      rw [mul_assoc]
      exact mul_nonneg hpref (mul_self_nonneg _)
  · simp [not_lt.mp ht]

/-- Strict interior positivity of the ground mode `j = 0` on `openConeOfSphere Ω` for any Dirichlet
Laplace–Beltrami eigenbasis `(lam, m)` on `Ω`. -/
theorem coneHeatKernelMode_ground_pos {d n : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)]
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {lam : ℕ → ℝ} {m : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (heig : TauCeti.Manifold.IsSphereDirichletEigenbasis n Ω lam m) {t : ℝ} (ht : 0 < t)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ TauCeti.Manifold.openConeOfSphere Ω)
    (hy : y ∈ TauCeti.Manifold.openConeOfSphere Ω) :
    0 < coneHeatKernelMode d (coneEigenBeta d (lam 0)) (m 0) t x y := by
  have hx0 : x ≠ 0 := fun h0 ↦ TauCeti.Manifold.zero_notMem_openConeOfSphere Ω (h0 ▸ hx)
  have hy0 : y ≠ 0 := fun h0 ↦ TauCeti.Manifold.zero_notMem_openConeOfSphere Ω (h0 ▸ hy)
  have hxy : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.mpr hx0) (norm_pos_iff.mpr hy0)
  have hbeta : -1 < coneEigenBeta d (lam 0) :=
    ( show (-1 : ℝ) < 0 by norm_num ).trans_le (coneEigenBeta_nonneg d (lam 0))
  have hbessel : 0 < Real.besselI (coneEigenBeta d (lam 0)) (‖x‖ * ‖y‖ / t) :=
    Real.besselI_pos hbeta (div_pos hxy ht)
  have hux : 0 < TauCeti.Manifold.sphereZeroHomogeneousExt (m 0) x :=
    heig.sphereZeroHomogeneousExt_ground_pos hx
  have huy : 0 < TauCeti.Manifold.sphereZeroHomogeneousExt (m 0) y :=
    heig.sphereZeroHomogeneousExt_ground_pos hy
  rw [coneHeatKernelMode_of_pos d _ _ ht]
  positivity

/-- Ratio monotonicity of the modified Bessel function: for `0 ≤ beta` and `0 < z ≤ z₀`,
`I_beta(z) ≤ (z / z₀) ^ beta * I_beta(z₀)`. -/
theorem besselI_le_rpow_mul_of_le {beta z z₀ : ℝ} (hbeta : 0 ≤ beta) (hz : 0 < z)
    (hzz₀ : z ≤ z₀) :
    Real.besselI beta z ≤ (z / z₀) ^ beta * Real.besselI beta z₀ := by
  have hz₀ : 0 < z₀ := hz.trans_le hzz₀
  refine hasSum_le (fun k ↦ ?_) (Real.hasSum_besselI beta z)
    ((Real.hasSum_besselI beta z₀).mul_left ((z / z₀) ^ beta))
  have hden : 0 < (k ! : ℝ) * Real.Gamma ((k : ℝ) + beta + 1) :=
    mul_pos (Nat.cast_pos.mpr k.factorial_pos) (Real.Gamma_pos_of_pos (by positivity))
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hden.le
  have hz2 : 0 < z / 2 := half_pos hz
  have hz₀2 : 0 < z₀ / 2 := half_pos hz₀
  rw [Real.rpow_add hz2, Real.rpow_add hz₀2, ← mul_assoc,
    mul_comm ((z / z₀) ^ beta) ((z₀ / 2) ^ (2 * (k : ℝ))), mul_assoc,
    ← Real.mul_rpow (div_nonneg hz.le hz₀.le) hz₀2.le,
    show z / z₀ * (z₀ / 2) = z / 2 by field_simp [hz₀.ne']]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hz2.le (by linarith) (by positivity)) (by positivity)

/-- Mode summability transfers forward in time from `t₀ > 0` to every `t ≥ t₀` whenever
`0 ≤ beta j` for all `j`. -/
theorem summable_coneHeatKernelMode_of_le (d : ℕ) {beta : ℕ → ℝ} (hbeta : ∀ j, 0 ≤ beta j)
    (u : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) {t₀ t : ℝ} (ht₀ : 0 < t₀)
    (htt₀ : t₀ ≤ t) {x y : EuclideanSpace ℝ (Fin d)}
    (hsum : Summable (fun j : ℕ ↦ coneHeatKernelMode d (beta j) (u j) t₀ x y)) :
    Summable (fun j : ℕ ↦ coneHeatKernelMode d (beta j) (u j) t x y) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [coneHeatKernelMode_zero_left]; exact summable_zero
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [coneHeatKernelMode_zero_right]; exact summable_zero
  have ht : 0 < t := ht₀.trans_le htt₀
  have hxy : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  let c₀ : ℝ := 1 / t₀ * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t₀)) *
    (‖x‖ * ‖y‖) ^ (1 - (d : ℝ) / 2)
  let c : ℝ := 1 / t * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) *
    (‖x‖ * ‖y‖) ^ (1 - (d : ℝ) / 2)
  have hc₀ : 0 < c₀ := by positivity
  have hc : 0 < c := by positivity
  refine Summable.of_norm_bounded (hsum.norm.mul_left (c / c₀)) fun j ↦ ?_
  have hb_t : 0 < Real.besselI (beta j) (‖x‖ * ‖y‖ / t) :=
    Real.besselI_pos (by linarith [hbeta j]) (div_pos hxy ht)
  have hb_t₀ : 0 < Real.besselI (beta j) (‖x‖ * ‖y‖ / t₀) :=
    Real.besselI_pos (by linarith [hbeta j]) (div_pos hxy ht₀)
  have hz_le : ‖x‖ * ‖y‖ / t ≤ ‖x‖ * ‖y‖ / t₀ :=
    div_le_div_of_nonneg_left hxy.le ht₀ htt₀
  have hratio_le : ((‖x‖ * ‖y‖ / t) / (‖x‖ * ‖y‖ / t₀)) ^ beta j ≤ 1 :=
    Real.rpow_le_one (by positivity) (div_le_one_of_le₀ hz_le (by positivity)) (hbeta j)
  have hb_le : Real.besselI (beta j) (‖x‖ * ‖y‖ / t) ≤ Real.besselI (beta j) (‖x‖ * ‖y‖ / t₀) :=
    (besselI_le_rpow_mul_of_le (hbeta j) (div_pos hxy ht) hz_le).trans
      (mul_le_of_le_one_left hb_t₀.le hratio_le)
  rw [coneHeatKernelMode_of_pos d _ _ ht, coneHeatKernelMode_of_pos d _ _ ht₀,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have habs_t : |c * Real.besselI (beta j) (‖x‖ * ‖y‖ / t) *
      TauCeti.Manifold.sphereZeroHomogeneousExt (u j) x *
      TauCeti.Manifold.sphereZeroHomogeneousExt (u j) y| =
      c * Real.besselI (beta j) (‖x‖ * ‖y‖ / t) *
        |TauCeti.Manifold.sphereZeroHomogeneousExt (u j) x *
          TauCeti.Manifold.sphereZeroHomogeneousExt (u j) y| := by
    rw [mul_assoc (c * _), abs_mul, abs_of_pos (mul_pos hc hb_t)]
  have habs_t₀ : |c₀ * Real.besselI (beta j) (‖x‖ * ‖y‖ / t₀) *
      TauCeti.Manifold.sphereZeroHomogeneousExt (u j) x *
      TauCeti.Manifold.sphereZeroHomogeneousExt (u j) y| =
      c₀ * Real.besselI (beta j) (‖x‖ * ‖y‖ / t₀) *
        |TauCeti.Manifold.sphereZeroHomogeneousExt (u j) x *
          TauCeti.Manifold.sphereZeroHomogeneousExt (u j) y| := by
    rw [mul_assoc (c₀ * _), abs_mul, abs_of_pos (mul_pos hc₀ hb_t₀)]
  change |c * Real.besselI (beta j) (‖x‖ * ‖y‖ / t) *
      TauCeti.Manifold.sphereZeroHomogeneousExt (u j) x *
      TauCeti.Manifold.sphereZeroHomogeneousExt (u j) y| ≤
    c / c₀ * |c₀ * Real.besselI (beta j) (‖x‖ * ‖y‖ / t₀) *
      TauCeti.Manifold.sphereZeroHomogeneousExt (u j) x *
      TauCeti.Manifold.sphereZeroHomogeneousExt (u j) y|
  have hcancel : c / c₀ * (c₀ * Real.besselI (beta j) (‖x‖ * ‖y‖ / t₀) *
      |TauCeti.Manifold.sphereZeroHomogeneousExt (u j) x *
        TauCeti.Manifold.sphereZeroHomogeneousExt (u j) y|) =
      c * Real.besselI (beta j) (‖x‖ * ‖y‖ / t₀) *
        |TauCeti.Manifold.sphereZeroHomogeneousExt (u j) x *
          TauCeti.Manifold.sphereZeroHomogeneousExt (u j) y| := by
    field_simp [hc₀.ne']
  rw [habs_t, habs_t₀, hcancel]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_le hc.le) (abs_nonneg _)

/-- Large-time power-law asymptotics of a single Bessel–eigenfunction mode for `-1 < beta` and
`x, y ≠ 0`. -/
theorem tendsto_rpow_mul_coneHeatKernelMode_atTop (d : ℕ) {beta : ℝ} (hbeta : -1 < beta)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    Tendsto (fun t : ℝ ↦ t ^ (beta + 1) * coneHeatKernelMode d beta u t x y) atTop
      (𝓝 ((‖x‖ * ‖y‖) ^ (1 - (d : ℝ) / 2 + beta) / ((2 : ℝ) ^ beta * Real.Gamma (beta + 1)) *
        TauCeti.Manifold.sphereZeroHomogeneousExt u x *
        TauCeti.Manifold.sphereZeroHomogeneousExt u y)) := by
  set r : ℝ := ‖x‖ * ‖y‖
  have hr : 0 < r := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  have hGamma_pos : 0 < Real.Gamma (beta + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t))) atTop (𝓝 1) := by
    rw [← Real.exp_zero]
    refine Real.continuous_exp.tendsto 0 |>.comp ?_
    exact tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop (zero_lt_two : (0 : ℝ) < 2))
  have hz_gt : Tendsto (fun t : ℝ ↦ r / t) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
      (eventually_gt_atTop 0).mono fun t ht ↦ div_pos hr ht⟩
  have hbessel : Tendsto (fun t : ℝ ↦ (r / t / 2) ^ (-beta) * Real.besselI beta (r / t))
      atTop (𝓝 (Real.Gamma (beta + 1))⁻¹) :=
    (Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero beta).comp hz_gt
  have hlim_eq : 1 * r ^ (1 - (d : ℝ) / 2) * ((r / 2) ^ beta * (Real.Gamma (beta + 1))⁻¹) *
      TauCeti.Manifold.sphereZeroHomogeneousExt u x *
      TauCeti.Manifold.sphereZeroHomogeneousExt u y =
      r ^ (1 - (d : ℝ) / 2 + beta) / ((2 : ℝ) ^ beta * Real.Gamma (beta + 1)) *
        TauCeti.Manifold.sphereZeroHomogeneousExt u x *
        TauCeti.Manifold.sphereZeroHomogeneousExt u y := by
    rw [one_mul, Real.div_rpow hr.le zero_le_two, Real.rpow_add hr]
    field_simp [hGamma_pos.ne']
  rw [← hlim_eq]
  have hprod := (((hexp.mul_const (r ^ (1 - (d : ℝ) / 2)))).mul
    (hbessel.const_mul ((r / 2) ^ beta))).mul_const
    (TauCeti.Manifold.sphereZeroHomogeneousExt u x) |>.mul_const
    (TauCeti.Manifold.sphereZeroHomogeneousExt u y)
  refine hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only
  rw [coneHeatKernelMode_of_pos d beta u ht]
  have ht_pow : t ^ (beta + 1) * (1 / t) = (r / 2) ^ beta * (r / t / 2) ^ (-beta) := by
    have h1 : t ^ (beta + 1) * (1 / t) = t ^ beta := by
      rw [Real.rpow_add_one ht.ne' beta]; field_simp [ht.ne']
    have h2 : (r / t / 2) ^ (-beta) = t ^ beta / (r / 2) ^ beta := by
      rw [div_right_comm, Real.rpow_neg (by positivity),
        Real.div_rpow (half_pos hr).le ht.le, inv_div]
    rw [h1, h2, mul_div_cancel₀ _ (by positivity)]
  change 1 * _ * _ * _ * _ = _ at hlim_eq
  calc Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) * r ^ (1 - (d : ℝ) / 2) *
          ((r / 2) ^ beta * ((r / t / 2) ^ (-beta) * Real.besselI beta (r / t))) *
          TauCeti.Manifold.sphereZeroHomogeneousExt u x *
          TauCeti.Manifold.sphereZeroHomogeneousExt u y
      = (r / 2) ^ beta * (r / t / 2) ^ (-beta) * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) *
          r ^ (1 - (d : ℝ) / 2) * Real.besselI beta (r / t) *
          TauCeti.Manifold.sphereZeroHomogeneousExt u x *
          TauCeti.Manifold.sphereZeroHomogeneousExt u y := by ring
    _ = t ^ (beta + 1) * (1 / t * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) *
          r ^ (1 - (d : ℝ) / 2) * Real.besselI beta (r / t) *
          TauCeti.Manifold.sphereZeroHomogeneousExt u x *
          TauCeti.Manifold.sphereZeroHomogeneousExt u y) := by
        rw [← ht_pow]; ring

private lemma factorial_mul_gamma_add_three_halves (k : ℕ) :
    (k ! : ℝ) * Real.Gamma ((k : ℝ) + 1 / 2 + 1) =
      ((2 * k + 1)! : ℝ) * Real.sqrt Real.pi / (2 : ℝ) ^ (2 * k + 1) := by
  induction k with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, zero_add, mul_zero,
      Nat.factorial_one, pow_one]
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  | succ k ih =>
    have hk_arg : ((k + 1 : ℕ) : ℝ) + 1 / 2 + 1 = ((k : ℝ) + 1 / 2 + 1) + 1 := by
      push_cast; ring
    have hk_ne : (k : ℝ) + 1 / 2 + 1 ≠ 0 := by positivity
    have hfact2 : (2 * (k + 1) + 1)! = (2 * k + 3) * ((2 * k + 2) * (2 * k + 1)!) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
    have hpow2 : (2 : ℝ) ^ (2 * (k + 1) + 1) = 4 * (2 : ℝ) ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; ring
    rw [Nat.factorial_succ, Nat.cast_mul, hk_arg, Real.Gamma_add_one hk_ne, hfact2, hpow2]
    calc ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) *
            (((k : ℝ) + 1 / 2 + 1) * Real.Gamma ((k : ℝ) + 1 / 2 + 1))
        = ((k + 1 : ℕ) : ℝ) * ((k : ℝ) + 1 / 2 + 1) *
            ((k ! : ℝ) * Real.Gamma ((k : ℝ) + 1 / 2 + 1)) := by ring
      _ = (((2 * k + 3) * ((2 * k + 2) * (2 * k + 1)!) : ℕ) : ℝ) * Real.sqrt Real.pi /
            (4 * (2 : ℝ) ^ (2 * k + 1)) := by
          rw [ih]; push_cast; field_simp; ring

/-- Closed-form half-integer modified Bessel identity `I_{1/2}(z) = √(2 / (π z)) * sinh z` for
`0 < z`. -/
theorem besselI_one_half {z : ℝ} (hz : 0 < z) :
    Real.besselI (1 / 2) z = Real.sqrt (2 / (Real.pi * z)) * Real.sinh z := by
  refine (Real.hasSum_besselI (1 / 2) z).unique
    (((Real.hasSum_sinh z).mul_left (Real.sqrt (2 / (Real.pi * z)))).congr_fun fun k ↦ ?_)
  have hz2 : 0 < z / 2 := half_pos hz
  have hpow : (z / 2) ^ (2 * (k : ℝ) + 1 / 2) = (z / 2) ^ (2 * k) * Real.sqrt (z / 2) := by
    rw [show 2 * (k : ℝ) + 1 / 2 = ((2 * k : ℕ) : ℝ) + (1 / 2 : ℝ) by push_cast; ring,
      Real.rpow_add hz2, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hsqrt_eq : 2 * Real.sqrt (z / 2) / Real.sqrt Real.pi =
      Real.sqrt (2 / (Real.pi * z)) * z := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hz2.le, Real.sq_sqrt Real.pi_pos.le,
      Real.sq_sqrt (by positivity)]
    field_simp [hz.ne', Real.pi_ne_zero]
  have h2pow : (z / 2) ^ (2 * k) * (2 : ℝ) ^ (2 * k + 1) = 2 * z ^ (2 * k) := by
    rw [div_pow, pow_succ]; field_simp
  rw [factorial_mul_gamma_add_three_halves k, hpow]
  calc (z / 2) ^ (2 * k) * Real.sqrt (z / 2) /
          (((2 * k + 1)! : ℝ) * Real.sqrt Real.pi / (2 : ℝ) ^ (2 * k + 1))
      = ((z / 2) ^ (2 * k) * (2 : ℝ) ^ (2 * k + 1)) * Real.sqrt (z / 2) /
          (((2 * k + 1)! : ℝ) * Real.sqrt Real.pi) := by field_simp
    _ = (2 * Real.sqrt (z / 2) / Real.sqrt Real.pi) * (z ^ (2 * k) / ((2 * k + 1)! : ℝ)) := by
        rw [h2pow]; field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
    _ = Real.sqrt (2 / (Real.pi * z)) * (z ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)) := by
        rw [hsqrt_eq, pow_succ]; ring

/-- One-dimensional half-line base case: for `0 < t`, `0 < x`, and `0 < y`, the radial Bessel
factor of order `1 / 2` equals the reflected 1D Brownian Dirichlet heat kernel on `(0, ∞)`. -/
theorem halfLine_reflected_gaussian_eq_besselI {t x y : ℝ} (ht : 0 < t) (hx : 0 < x)
    (hy : 0 < y) :
    (1 / t) * Real.exp (-(x ^ 2 + y ^ 2) / (2 * t)) * Real.sqrt (x * y) *
        Real.besselI (1 / 2) (x * y / t) =
      (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
        (Real.exp (-(x - y) ^ 2 / (2 * t)) - Real.exp (-(x + y) ^ 2 / (2 * t))) := by
  have hxy : 0 < x * y := mul_pos hx hy
  have hz : 0 < x * y / t := div_pos hxy ht
  have hpref : (1 / t) * Real.sqrt (x * y) * Real.sqrt (2 / (Real.pi * (x * y / t))) / 2 =
      (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hxy.le, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp [ht.ne', hx.ne', hy.ne', Real.pi_ne_zero]
  have hexp_sub : -(x ^ 2 + y ^ 2) / (2 * t) + x * y / t = -(x - y) ^ 2 / (2 * t) := by
    field_simp [ht.ne']; ring
  have hexp_add : -(x ^ 2 + y ^ 2) / (2 * t) + -(x * y / t) = -(x + y) ^ 2 / (2 * t) := by
    field_simp [ht.ne']; ring
  rw [besselI_one_half hz, Real.sinh_eq]
  calc 1 / t * Real.exp (-(x ^ 2 + y ^ 2) / (2 * t)) * Real.sqrt (x * y) *
          (Real.sqrt (2 / (Real.pi * (x * y / t))) *
            ((Real.exp (x * y / t) - Real.exp (-(x * y / t))) / 2))
      = (1 / t * Real.sqrt (x * y) * Real.sqrt (2 / (Real.pi * (x * y / t))) / 2) *
          (Real.exp (-(x ^ 2 + y ^ 2) / (2 * t)) * Real.exp (x * y / t) -
            Real.exp (-(x ^ 2 + y ^ 2) / (2 * t)) * Real.exp (-(x * y / t))) := by ring
    _ = (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
          (Real.exp (-(x - y) ^ 2 / (2 * t)) - Real.exp (-(x + y) ^ 2 / (2 * t))) := by
        rw [hpref, ← Real.exp_add, ← Real.exp_add, hexp_sub, hexp_add]

end ModePropertiesAndHalfLineBridge

/-! ### Section 3: Hypothesis-Sharpness Theorems (under standard Lean axioms) -/

section SharpnessTheorems

/-- Whole-space Brownian scaling `(2 π t)^(d / 2) * gaussianWholeSpaceKernel t x y → 1` as
`t → ∞` (the boundaryless `∂Ω = ∅` Gaussian regime). -/
theorem tendsto_rpow_mul_gaussianWholeSpaceKernel_atTop (d : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ ↦ (2 * Real.pi * t) ^ ((d : ℝ) / 2) * gaussianWholeSpaceKernel t x y)
      atTop (𝓝 1) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * t))) atTop (𝓝 1) := by
    rw [← Real.exp_zero]
    refine Real.continuous_exp.tendsto 0 |>.comp ?_
    simpa using tendsto_const_nhds (x := -‖x - y‖ ^ 2).div_atTop
      (tendsto_id.const_mul_atTop (zero_lt_two : (0 : ℝ) < 2))
  refine hexp.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only
  rw [gaussianWholeSpaceKernel_of_pos ht, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
    show 4 * Real.pi * (t / 2) = 2 * Real.pi * t by ring,
    show 4 * (t / 2) = 2 * t by ring, ← mul_assoc,
    ← Real.rpow_add (by positivity : 0 < 2 * Real.pi * t),
    show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]

/-- Sharpness of boundary nonemptiness (`λ > 0`): whenever `0 < lam`, the free-Gaussian rescaled
mode `t^(d / 2) * coneHeatKernelMode d (coneEigenBeta d lam) u t x y` decays strictly to `0` as
`t → ∞`, contrasting with `tendsto_rpow_mul_gaussianWholeSpaceKernel_atTop`. -/
theorem tendsto_rpow_dim_div_two_mul_coneHeatKernelMode_zero (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ ↦ t ^ ((d : ℝ) / 2) * coneHeatKernelMode d (coneEigenBeta d lam) u t x y)
      atTop (𝓝 0) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hb_pos : 0 < coneEigenExp d lam := coneEigenExp_pos_of_pos d hlam
  have hbeta_gt : -1 < coneEigenBeta d lam :=
    (show (-1 : ℝ) < 0 by norm_num).trans (coneEigenBeta_pos_of_pos d hlam)
  have ht_decay : Tendsto (fun t : ℝ ↦ t ^ (-coneEigenExp d lam)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hb_pos
  have hmode := tendsto_rpow_mul_coneHeatKernelMode_atTop d hbeta_gt u hx hy
  have hprod := ht_decay.mul hmode
  rw [zero_mul] at hprod
  refine hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← Real.rpow_add ht,
    show -coneEigenExp d lam + (coneEigenBeta d lam + 1) = (d : ℝ) / 2 by
      linarith [coneEigenExp_add_half_sub_one d lam]]

/-- Sharpness of `parseval` completeness: omitting the `j = 0` ground mode from a summable
diagonal cone heat-kernel series yields a strictly smaller sum at every `t > 0` and
`x ∈ openConeOfSphere Ω`. -/
theorem tsum_tail_coneHeatKernelMode_diag_lt {d n : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)]
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {lam : ℕ → ℝ} {m : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (heig : TauCeti.Manifold.IsSphereDirichletEigenbasis n Ω lam m) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ TauCeti.Manifold.openConeOfSphere Ω)
    (hsum : Summable (fun j : ℕ ↦ coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t x x)) :
    (∑' j : ℕ, coneHeatKernelMode d (coneEigenBeta d (lam (j + 1))) (m (j + 1)) t x x) <
      ∑' j : ℕ, coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t x x := by
  rw [hsum.tsum_eq_zero_add]
  exact lt_add_of_pos_left _ (coneHeatKernelMode_ground_pos heig ht hx hx)

end SharpnessTheorems

/-! ### Section 4: Bañuelos–Smits Bessel–Eigenfunction Expansion and Corollaries -/

section BanuelosSmitsExpansion

open scoped ENNReal Laplacian Manifold

private lemma coneHeatKernelMode_eq_coneRadialHeatKernel_mul (d : ℕ) (beta : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) {t : ℝ} (ht : 0 < t)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hy : y ≠ 0) :
    coneHeatKernelMode d beta u t x y =
      coneRadialHeatKernel d beta t ‖x‖ ‖y‖ *
        (TauCeti.Manifold.sphereZeroHomogeneousExt u x *
          TauCeti.Manifold.sphereZeroHomogeneousExt u y) := by
  rw [coneHeatKernelMode_of_pos d beta u ht,
    coneRadialHeatKernel_of_pos d beta ht (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)]
  ring

private lemma banuelosSmits_cone_heatKernel_hasSum_diag
    {d n : ℕ} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)]
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hΩ : TauCeti.Manifold.IsSmoothSphereDomain n Ω)
    {lam : ℕ → ℝ} {m : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (heig : TauCeti.Manifold.IsSphereDirichletEigenbasis n Ω lam m)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ TauCeti.Manifold.openConeOfSphere Ω) :
    HasSum (fun j : ℕ ↦ coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t x x)
      (stableKilledKernel d 2 (TauCeti.Manifold.openConeOfSphere Ω) t x x) := by
  have hx0 : x ≠ 0 := fun h0 ↦ TauCeti.Manifold.zero_notMem_openConeOfSphere Ω (h0 ▸ hx)
  refine (hasSum_coneRadialHeatKernel_diag hΩ heig ht hx).congr_fun fun j ↦ ?_
  rw [coneHeatKernelMode_eq_coneRadialHeatKernel_mul d _ (m j) ht hx0 hx0, coneEigenBeta_def]
  ring

/-- **Bañuelos–Smits Bessel–eigenfunction expansion of the cone Dirichlet heat kernel**
(Bañuelos–Smits 1997, *Probab. Theory Related Fields* 108, Lemma 1, pp. 299–319; see also
DeBlassie 1987 and Grigor'yan–Saloff-Coste 2002): for every smooth spherical domain `Ω ⊆ Sⁿ`
(`d = n + 1`), every complete orthonormal Dirichlet Laplace–Beltrami eigenbasis `(lam, m)` on `Ω`,
every `t > 0`, and every `x, y ∈ openConeOfSphere Ω`, the modified Bessel–eigenfunction series is
absolutely summable and sums to the killed Brownian transition density
`stableKilledKernel d 2 (openConeOfSphere Ω) t x y`. -/
theorem banuelosSmits_cone_heatKernel_hasSum
    {d n : ℕ} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)]
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hΩ : TauCeti.Manifold.IsSmoothSphereDomain n Ω)
    {lam : ℕ → ℝ} {m : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (heig : TauCeti.Manifold.IsSphereDirichletEigenbasis n Ω lam m)
    {t : ℝ} (ht : 0 < t) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ TauCeti.Manifold.openConeOfSphere Ω)
    (hy : y ∈ TauCeti.Manifold.openConeOfSphere Ω) :
    Summable (fun j : ℕ ↦
      |TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x *
          TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y| *
        Real.besselI (coneEigenBeta d (lam j)) (‖x‖ * ‖y‖ / t)) ∧
      HasSum (fun j : ℕ ↦ coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t x y)
        (stableKilledKernel d 2 (TauCeti.Manifold.openConeOfSphere Ω) t x y) := by
  have hd_eq : d = n + 1 := by
    simpa [finrank_euclideanSpace_fin] using
      Fact.out (p := Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)
  have hd1 : 1 ≤ d := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hx0 : x ≠ 0 := fun h0 ↦ TauCeti.Manifold.zero_notMem_openConeOfSphere Ω (h0 ▸ hx)
  have hy0 : y ≠ 0 := fun h0 ↦ TauCeti.Manifold.zero_notMem_openConeOfSphere Ω (h0 ▸ hy)
  have hrx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hry : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let K := TauCeti.Manifold.openConeOfSphere Ω
  have hK_open : IsOpen K := TauCeti.Manifold.isOpen_openConeOfSphere hΩ.isOpen
  have hdiag_x := (banuelosSmits_cone_heatKernel_hasSum_diag hΩ heig ht hx).summable
  have hdiag_y := (banuelosSmits_cone_heatKernel_hasSum_diag hΩ heig ht hy).summable
  have hmode_bound : ∀ j : ℕ,
      |coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t x y| ≤
        (coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t x x +
          coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t y y) / 2 := by
    intro j
    let β := coneEigenBeta d (lam j)
    have hβ_nn : 0 ≤ β := coneEigenBeta_nonneg d (lam j)
    have hβ_gt : -1 < β := (show (-1 : ℝ) < 0 by norm_num).trans_le hβ_nn
    have hbess_cs := Real.besselI_mul_le_sqrt hβ_nn (div_pos hrx (Real.sqrt_pos.mpr ht))
      (div_pos hry (Real.sqrt_pos.mpr ht))
    have harg_xy : ‖x‖ / Real.sqrt t * (‖y‖ / Real.sqrt t) = ‖x‖ * ‖y‖ / t := by
      rw [div_mul_div_comm, Real.mul_self_sqrt ht.le]
    have harg_x2 : (‖x‖ / Real.sqrt t) ^ 2 = ‖x‖ * ‖x‖ / t := by
      rw [div_pow, Real.sq_sqrt ht.le, sq]
    have harg_y2 : (‖y‖ / Real.sqrt t) ^ 2 = ‖y‖ * ‖y‖ / t := by
      rw [div_pow, Real.sq_sqrt ht.le, sq]
    rw [harg_xy, harg_x2, harg_y2] at hbess_cs
    let Ax : ℝ := (1 / t) * Real.exp (-(‖x‖ ^ 2 + ‖x‖ ^ 2) / (2 * t)) *
      (‖x‖ * ‖x‖) ^ (1 - (d : ℝ) / 2)
    let Ay : ℝ := (1 / t) * Real.exp (-(‖y‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) *
      (‖y‖ * ‖y‖) ^ (1 - (d : ℝ) / 2)
    let Axy : ℝ := (1 / t) * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) *
      (‖x‖ * ‖y‖) ^ (1 - (d : ℝ) / 2)
    have hA_sqrt : Axy = Real.sqrt (Ax * Ay) := by
      refine (Real.sqrt_eq_iff_eq_sq (by dsimp only [Ax, Ay]; positivity)
        (by dsimp only [Axy]; positivity)).mpr ?_ |>.symm
      have hpow : ((‖x‖ * ‖y‖) ^ (1 - (d : ℝ) / 2)) ^ 2 =
          (‖x‖ * ‖x‖) ^ (1 - (d : ℝ) / 2) * (‖y‖ * ‖y‖) ^ (1 - (d : ℝ) / 2) := by
        rw [← Real.rpow_natCast ((‖x‖ * ‖y‖) ^ (1 - (d : ℝ) / 2)) 2,
          ← Real.rpow_mul (by positivity), mul_comm (1 - (d : ℝ) / 2) ((2 : ℕ) : ℝ),
          Real.rpow_mul (by positivity), Real.rpow_natCast,
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; ring
      have hexp : (Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t))) ^ 2 =
          Real.exp (-(‖x‖ ^ 2 + ‖x‖ ^ 2) / (2 * t)) *
            Real.exp (-(‖y‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      dsimp only [Axy, Ax, Ay]
      rw [mul_pow, mul_pow, hexp, hpow]
      ring
    have hmod_le : |coneHeatKernelMode d β (m j) t x y| ≤
        Real.sqrt (coneHeatKernelMode d β (m j) t x x *
          coneHeatKernelMode d β (m j) t y y) := by
      have hmode_eq : |coneHeatKernelMode d β (m j) t x y| =
          Axy * Real.besselI β (‖x‖ * ‖y‖ / t) *
            |TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x *
              TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y| := by
        rw [coneHeatKernelMode_of_pos d β (m j) ht, mul_assoc (Axy * _), abs_mul,
          abs_of_pos (mul_pos (by dsimp only [Axy]; positivity)
            (Real.besselI_pos hβ_gt (by positivity)))]
      have hdiag_prod :
          coneHeatKernelMode d β (m j) t x x * coneHeatKernelMode d β (m j) t y y =
            (Ax * Ay) * (Real.besselI β (‖x‖ * ‖x‖ / t) * Real.besselI β (‖y‖ * ‖y‖ / t)) *
              (TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x *
                TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y) ^ 2 := by
        rw [coneHeatKernelMode_of_pos d β (m j) ht, coneHeatKernelMode_of_pos d β (m j) ht]
        dsimp only [Ax, Ay]
        ring
      have hsqrt_m : |TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x *
          TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y| =
          Real.sqrt ((TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x *
            TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
      rw [hmode_eq, hdiag_prod, hA_sqrt, hsqrt_m]
      have hsqrt_rhs :
          Real.sqrt (Ax * Ay * (Real.besselI β (‖x‖ * ‖x‖ / t) *
              Real.besselI β (‖y‖ * ‖y‖ / t)) *
            (TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x *
              TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y) ^ 2) =
          Real.sqrt (Ax * Ay) *
            Real.sqrt (Real.besselI β (‖x‖ * ‖x‖ / t) * Real.besselI β (‖y‖ * ‖y‖ / t)) *
            Real.sqrt ((TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x *
              TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y) ^ 2) := by
        have h1 : 0 ≤ Ax * Ay := by dsimp only [Ax, Ay]; positivity
        have h2 : 0 ≤ Real.besselI β (‖x‖ * ‖x‖ / t) * Real.besselI β (‖y‖ * ‖y‖ / t) := by
          have := Real.besselI_pos hβ_gt (by positivity : 0 < ‖x‖ * ‖x‖ / t)
          have := Real.besselI_pos hβ_gt (by positivity : 0 < ‖y‖ * ‖y‖ / t)
          positivity
        rw [Real.sqrt_mul (mul_nonneg h1 h2), Real.sqrt_mul h1]
      rw [hsqrt_rhs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbess_cs (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have ham_gm : Real.sqrt (coneHeatKernelMode d β (m j) t x x *
        coneHeatKernelMode d β (m j) t y y) ≤
        (coneHeatKernelMode d β (m j) t x x + coneHeatKernelMode d β (m j) t y y) / 2 := by
      have hdx := coneHeatKernelMode_diag_nonneg d hβ_gt (m j) t x
      have hdy := coneHeatKernelMode_diag_nonneg d hβ_gt (m j) t y
      rw [← Real.sqrt_sq (by positivity :
        0 ≤ (coneHeatKernelMode d β (m j) t x x + coneHeatKernelMode d β (m j) t y y) / 2)]
      have hsq : 0 ≤ (coneHeatKernelMode d β (m j) t x x -
          coneHeatKernelMode d β (m j) t y y) ^ 2 := sq_nonneg _
      exact Real.sqrt_le_sqrt (by nlinarith)
    exact hmod_le.trans ham_gm
  refine ⟨?_, ?_⟩
  · let c : ℝ := (1 / t) * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) *
      (‖x‖ * ‖y‖) ^ (1 - (d : ℝ) / 2)
    have hc : 0 < c := by dsimp only [c]; positivity
    have hsum_maj : Summable (fun j : ℕ ↦
        (coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t x x +
          coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t y y) / 2) :=
      (hdiag_x.add hdiag_y).div_const 2
    have hsum_abs : Summable (fun j : ℕ ↦
        |coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t x y|) :=
      Summable.of_nonneg_of_le (fun j ↦ abs_nonneg _) hmode_bound hsum_maj
    have heq_mul : (fun j : ℕ ↦
        |TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x *
            TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y| *
          Real.besselI (coneEigenBeta d (lam j)) (‖x‖ * ‖y‖ / t)) =
        fun j ↦ c⁻¹ * |coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t x y| := by
      ext j
      have hβ_gt : -1 < coneEigenBeta d (lam j) :=
        (show (-1 : ℝ) < 0 by norm_num).trans (coneEigenBeta_pos_of_pos d (heig.lam_pos j))
      have hb_pos : 0 < Real.besselI (coneEigenBeta d (lam j)) (‖x‖ * ‖y‖ / t) :=
        Real.besselI_pos hβ_gt (by positivity)
      rw [coneHeatKernelMode_of_pos d _ _ ht]
      have hmode_abs : |((1 / t) * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) *
          (‖x‖ * ‖y‖) ^ (1 - (d : ℝ) / 2)) *
          Real.besselI (coneEigenBeta d (lam j)) (‖x‖ * ‖y‖ / t) *
          TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x *
          TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y| =
          c * Real.besselI (coneEigenBeta d (lam j)) (‖x‖ * ‖y‖ / t) *
            |TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x *
              TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y| := by
        change |c * Real.besselI (coneEigenBeta d (lam j)) (‖x‖ * ‖y‖ / t) *
            TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x *
            TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y| = _
        rw [mul_assoc (c * Real.besselI (coneEigenBeta d (lam j)) (‖x‖ * ‖y‖ / t)),
          abs_mul (c * _), abs_of_pos (mul_pos hc hb_pos)]
      rw [hmode_abs]
      field_simp [hc.ne']
    rw [heq_mul]
    exact hsum_abs.mul_left c⁻¹
  · let s : ℝ := t / 2
    have hs : 0 < s := half_pos ht
    have hst : s + s = t := add_halves t
    let σ := TauCeti.riemannianVolume (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    have : IsFiniteMeasure σ := TauCeti.isFiniteMeasure_riemannianVolume_sphere
    let F : ℕ → ℝ → ℝ := fun j ρ ↦
      ρ ^ (d - 1) *
        (coneRadialHeatKernel d (coneEigenBeta d (lam j)) s ‖x‖ ρ *
          TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x) *
        (coneRadialHeatKernel d (coneEigenBeta d (lam j)) s ‖y‖ ρ *
          TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y)
    have hF_int : ∀ j : ℕ, Integrable (F j) (volume.restrict (Ioi 0)) := by
      intro j
      have hβ_gt : -1 < coneEigenBeta d (lam j) :=
        (show (-1 : ℝ) < 0 by norm_num).trans (coneEigenBeta_pos_of_pos d (heig.lam_pos j))
      have hint_m := (integrableOn_coneRadialHeatKernel_mul hd1 hβ_gt hs hs ‖x‖ ‖y‖).const_mul
        (TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x *
          TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y)
      refine IntegrableOn.congr_fun hint_m (fun ρ _ ↦ ?_) measurableSet_Ioi
      dsimp only [F]
      rw [coneRadialHeatKernel_symm d (coneEigenBeta d (lam j)) s ρ ‖y‖]
      ring
    have hF_norm_sum : Summable (fun j : ℕ ↦ ∫ ρ in Ioi (0 : ℝ), ‖F j ρ‖) := by
      have hmaj : ∀ j : ℕ, ∫ ρ in Ioi (0 : ℝ), ‖F j ρ‖ ≤
          (coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t x x +
            coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t y y) / 2 := by
        intro j
        have hβ_gt : -1 < coneEigenBeta d (lam j) :=
          (show (-1 : ℝ) < 0 by norm_num).trans (coneEigenBeta_pos_of_pos d (heig.lam_pos j))
        let Gx : ℝ → ℝ := fun ρ ↦ ρ ^ (d - 1) *
          (coneRadialHeatKernel d (coneEigenBeta d (lam j)) s ‖x‖ ρ *
            TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x) ^ 2
        let Gy : ℝ → ℝ := fun ρ ↦ ρ ^ (d - 1) *
          (coneRadialHeatKernel d (coneEigenBeta d (lam j)) s ‖y‖ ρ *
            TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y) ^ 2
        have hint_gx : IntegrableOn Gx (Ioi 0) := by
          refine IntegrableOn.congr_fun
            ((integrableOn_coneRadialHeatKernel_mul hd1 hβ_gt hs hs ‖x‖ ‖x‖).const_mul
              (TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x ^ 2)) (fun ρ _ ↦ ?_)
            measurableSet_Ioi
          dsimp only [Gx]
          rw [coneRadialHeatKernel_symm d (coneEigenBeta d (lam j)) s ρ ‖x‖]
          ring
        have hint_gy : IntegrableOn Gy (Ioi 0) := by
          refine IntegrableOn.congr_fun
            ((integrableOn_coneRadialHeatKernel_mul hd1 hβ_gt hs hs ‖y‖ ‖y‖).const_mul
              (TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y ^ 2)) (fun ρ _ ↦ ?_)
            measurableSet_Ioi
          dsimp only [Gy]
          rw [coneRadialHeatKernel_symm d (coneEigenBeta d (lam j)) s ρ ‖y‖]
          ring
        have hmono : ∫ ρ in Ioi (0 : ℝ), ‖F j ρ‖ ≤ ∫ ρ in Ioi (0 : ℝ), (Gx ρ + Gy ρ) / 2 := by
          refine setIntegral_mono_on (hF_int j).norm ((hint_gx.add hint_gy).div_const 2)
            measurableSet_Ioi fun ρ hρ ↦ ?_
          change 0 < ρ at hρ
          dsimp only [F, Gx, Gy]
          rw [Real.norm_eq_abs, mul_assoc (ρ ^ (d - 1)), abs_mul,
            abs_of_nonneg (pow_nonneg hρ.le _), ← mul_add, mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ.le _)
          let ax := coneRadialHeatKernel d (coneEigenBeta d (lam j)) s ‖x‖ ρ *
            TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x
          let ay := coneRadialHeatKernel d (coneEigenBeta d (lam j)) s ‖y‖ ρ *
            TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y
          change |ax * ay| ≤ (ax ^ 2 + ay ^ 2) / 2
          rw [abs_mul, ← sq_abs ax, ← sq_abs ay]
          nlinarith [sq_nonneg (|ax| - |ay|)]
        have hgx_val : ∫ ρ in Ioi (0 : ℝ), Gx ρ =
            coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t x x := by
          have heq : EqOn Gx (fun ρ ↦
              TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x ^ 2 *
                (ρ ^ (d - 1) * coneRadialHeatKernel d (coneEigenBeta d (lam j)) s ‖x‖ ρ *
                  coneRadialHeatKernel d (coneEigenBeta d (lam j)) s ρ ‖x‖)) (Ioi 0) :=
            fun ρ _ ↦ by
              dsimp only [Gx]
              rw [coneRadialHeatKernel_symm d (coneEigenBeta d (lam j)) s ρ ‖x‖]; ring
          rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
            integral_coneRadialHeatKernel_mul hd1 hβ_gt hs hs ‖x‖ ‖x‖, hst,
            coneHeatKernelMode_eq_coneRadialHeatKernel_mul d _ (m j) ht hx0 hx0]
          ring
        have hgy_val : ∫ ρ in Ioi (0 : ℝ), Gy ρ =
            coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t y y := by
          have heq : EqOn Gy (fun ρ ↦
              TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y ^ 2 *
                (ρ ^ (d - 1) * coneRadialHeatKernel d (coneEigenBeta d (lam j)) s ‖y‖ ρ *
                  coneRadialHeatKernel d (coneEigenBeta d (lam j)) s ρ ‖y‖)) (Ioi 0) :=
            fun ρ _ ↦ by
              dsimp only [Gy]
              rw [coneRadialHeatKernel_symm d (coneEigenBeta d (lam j)) s ρ ‖y‖]; ring
          rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
            integral_coneRadialHeatKernel_mul hd1 hβ_gt hs hs ‖y‖ ‖y‖, hst,
            coneHeatKernelMode_eq_coneRadialHeatKernel_mul d _ (m j) ht hy0 hy0]
          ring
        rw [integral_div, integral_add hint_gx hint_gy, hgx_val, hgy_val] at hmono
        exact hmono
      exact Summable.of_nonneg_of_le (fun j ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        norm_nonneg _) hmaj ((hdiag_x.add hdiag_y).div_const 2)
    have hhs_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
    have hterm_mode : (fun j : ℕ ↦ ∫ ρ in Ioi (0 : ℝ), F j ρ) =
        fun j ↦ coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t x y := by
      ext j
      have hβ_gt : -1 < coneEigenBeta d (lam j) :=
        (show (-1 : ℝ) < 0 by norm_num).trans (coneEigenBeta_pos_of_pos d (heig.lam_pos j))
      have heq : EqOn (F j) (fun ρ ↦
          (TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x *
              TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y) *
            (ρ ^ (d - 1) * coneRadialHeatKernel d (coneEigenBeta d (lam j)) s ‖x‖ ρ *
              coneRadialHeatKernel d (coneEigenBeta d (lam j)) s ρ ‖y‖)) (Ioi 0) :=
        fun ρ _ ↦ by
          dsimp only [F]
          rw [coneRadialHeatKernel_symm d (coneEigenBeta d (lam j)) s ρ ‖y‖]
          ring
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
        integral_coneRadialHeatKernel_mul hd1 hβ_gt hs hs ‖x‖ ‖y‖, hst,
        coneHeatKernelMode_eq_coneRadialHeatKernel_mul d _ (m j) ht hx0 hy0]
      ring
    rw [hterm_mode] at hhs_int
    have htsum_pt : EqOn (fun ρ : ℝ ↦ ∑' j : ℕ, F j ρ) (fun ρ : ℝ ↦
        ρ ^ (d - 1) * ∫ θ in Ω,
          stableKilledKernel d 2 K s x (ρ • (θ : _)) *
            stableKilledKernel d 2 K s y (ρ • (θ : _)) ∂σ) (Ioi 0) := by
      intro ρ hρ
      change 0 < ρ at hρ
      let fx : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
        fun θ ↦ stableKilledKernel d 2 K s x (ρ • (θ : _))
      let fy : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
        fun θ ↦ stableKilledKernel d 2 K s y (ρ • (θ : _))
      have hfx : MemLp fx 2 (σ.restrict Ω) := memLp_stableKilledKernel_sphere hΩ hs hx hρ
      have hfy : MemLp fy 2 (σ.restrict Ω) := memLp_stableKilledKernel_sphere hΩ hs hy hρ
      have hp_add := heig.parseval (fx + fy) (hfx.add hfy)
      have hp_sub := heig.parseval (fx - fy) (hfx.sub hfy)
      have hp_pol := ((hp_add.sub hp_sub).div_const 4).mul_left (ρ ^ (d - 1))
      have hterm_pol : (fun j : ℕ ↦ ρ ^ (d - 1) *
          (((∫ θ in Ω, (fx + fy) θ * m j θ ∂σ) ^ 2 -
            (∫ θ in Ω, (fx - fy) θ * m j θ ∂σ) ^ 2) / 4)) = fun j ↦ F j ρ := by
        ext j
        have hmj : MemLp (m j) 2 (σ.restrict Ω) := memLp_sphereDirichletEigenbasis hΩ heig j
        have : ENNReal.HolderTriple 2 2 1 := inferInstance
        have hint_fx : IntegrableOn (fun θ ↦ fx θ * m j θ) Ω σ := hfx.integrable_mul hmj
        have hint_fy : IntegrableOn (fun θ ↦ fy θ * m j θ) Ω σ := hfy.integrable_mul hmj
        have hadd_eq : ∫ θ in Ω, (fx + fy) θ * m j θ ∂σ =
            (∫ θ in Ω, fx θ * m j θ ∂σ) + ∫ θ in Ω, fy θ * m j θ ∂σ := by
          rw [show (fun θ ↦ (fx + fy) θ * m j θ) = fun θ ↦ fx θ * m j θ + fy θ * m j θ by
            ext θ; simp [add_mul]]
          exact integral_add hint_fx hint_fy
        have hsub_eq : ∫ θ in Ω, (fx - fy) θ * m j θ ∂σ =
            (∫ θ in Ω, fx θ * m j θ ∂σ) - ∫ θ in Ω, fy θ * m j θ ∂σ := by
          rw [show (fun θ ↦ (fx - fy) θ * m j θ) = fun θ ↦ fx θ * m j θ - fy θ * m j θ by
            ext θ; simp [sub_mul]]
          exact integral_sub hint_fx hint_fy
        have hpx := integral_stableKilledKernel_mul_eigenfunction hΩ heig j hs hx hρ
        have hpy := integral_stableKilledKernel_mul_eigenfunction hΩ heig j hs hy hρ
        dsimp only [fx, fy] at hadd_eq hsub_eq
        rw [hadd_eq, hsub_eq, hpx, hpy]
        dsimp only [F]
        rw [coneEigenBeta_def]
        ring
      have hsum_pol : ρ ^ (d - 1) *
          ((∫ θ in Ω, (fx + fy) θ ^ 2 ∂σ - ∫ θ in Ω, (fx - fy) θ ^ 2 ∂σ) / 4) =
          ρ ^ (d - 1) * ∫ θ in Ω, fx θ * fy θ ∂σ := by
        have hint_add : IntegrableOn (fun θ ↦ (fx + fy) θ ^ 2) Ω σ := (hfx.add hfy).integrable_sq
        have hint_sub : IntegrableOn (fun θ ↦ (fx - fy) θ ^ 2) Ω σ := (hfx.sub hfy).integrable_sq
        rw [← integral_sub hint_add hint_sub, ← integral_div]
        congr 1
        refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun θ _ ↦ ?_
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      rw [hterm_pol, hsum_pol] at hp_pol
      exact hp_pol.tsum_eq
    have hck : stableKilledKernel d 2 K t x y =
        ∫ z : EuclideanSpace ℝ (Fin d),
          stableKilledKernel d 2 K s x z * stableKilledKernel d 2 K s y z := by
      rw [← hst, stableKilledKernel_chapman_kolmogorov zero_lt_two le_rfl hK_open hs hs x y]
      have heq_set : ∫ z in K, stableKilledKernel d 2 K s x z * stableKilledKernel d 2 K s z y =
          ∫ z in K, stableKilledKernel d 2 K s x z * stableKilledKernel d 2 K s y z :=
        setIntegral_congr_fun hK_open.measurableSet fun z _ ↦ by
          rw [stableKilledKernel_symm zero_lt_two le_rfl hK_open hs z y]
      rw [heq_set]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        simp [stableKilledKernel_of_notMem d 2 K s (Or.inr hz)]
    have hxy_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        stableKilledKernel d 2 K s x z * stableKilledKernel d 2 K s y z) volume := by
      have hmul := integrableOn_stableKilledKernel_mul zero_lt_two le_rfl hK_open hs hs x y
      have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦
          stableKilledKernel d 2 K s x z * stableKilledKernel d 2 K s z y) =
          fun z ↦ stableKilledKernel d 2 K s x z * stableKilledKernel d 2 K s y z := by
        ext z; rw [stableKilledKernel_symm zero_lt_two le_rfl hK_open hs z y]
      rw [heq] at hmul
      exact ((integrable_indicator_iff hK_open.measurableSet).mpr hmul).congr
        (Eventually.of_forall fun z ↦ by
          by_cases hz : z ∈ K
          · simp [hz]
          · simp [hz])
    have hint_eq : (∫ ρ in Ioi (0 : ℝ), ∑' j : ℕ, F j ρ) =
        stableKilledKernel d 2 K t x y := by
      rw [setIntegral_congr_fun measurableSet_Ioi htsum_pt, hck,
        TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hxy_int,
        finrank_euclideanSpace_fin, ← TauCeti.riemannianVolume_sphere_eq_toSphere (E := _) (n := n)]
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
      change 0 < ρ at hρ
      rw [smul_eq_mul]
      congr 1
      change (∫ θ in Ω, stableKilledKernel d 2 K s x (ρ • (θ : _)) *
          stableKilledKernel d 2 K s y (ρ • (θ : _)) ∂σ) =
        ∫ u, stableKilledKernel d 2 K s x (ρ • (u : _)) *
          stableKilledKernel d 2 K s y (ρ • (u : _)) ∂σ
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ ?_
      have hr_not : ρ • (θ : EuclideanSpace ℝ (Fin d)) ∉ K := fun hm ↦ by
        obtain ⟨r', p', hr', hp', heq⟩ := TauCeti.Manifold.mem_openConeOfSphere_iff.mp hm
        have hnorm : ρ = r' := by
          have h := congrArg norm heq
          simpa [norm_smul, Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg hr'.le,
            norm_eq_of_mem_sphere] using h
        subst hnorm
        exact hθ (Subtype.ext (smul_right_injective _ hρ.ne' heq) ▸ hp')
      simp [stableKilledKernel_of_notMem d 2 K s (Or.inr hr_not)]
    exact hint_eq ▸ hhs_int

/-- Global convergence of the Bessel–eigenfunction mode series to
`stableKilledKernel d 2 (openConeOfSphere Ω) t x y` for all `t : ℝ` and all
`x, y : EuclideanSpace ℝ (Fin d)`. -/
theorem hasSum_coneHeatKernelMode_global
    {d n : ℕ} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)]
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hΩ : TauCeti.Manifold.IsSmoothSphereDomain n Ω)
    {lam : ℕ → ℝ} {m : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (heig : TauCeti.Manifold.IsSphereDirichletEigenbasis n Ω lam m)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    HasSum (fun j : ℕ ↦ coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t x y)
      (stableKilledKernel d 2 (TauCeti.Manifold.openConeOfSphere Ω) t x y) := by
  by_cases ht : 0 < t
  · by_cases hx : x ∈ TauCeti.Manifold.openConeOfSphere Ω
    · by_cases hy : y ∈ TauCeti.Manifold.openConeOfSphere Ω
      · exact (banuelosSmits_cone_heatKernel_hasSum hΩ heig ht hx hy).2
      · rw [stableKilledKernel_of_notMem d 2 _ t (Or.inr hy)]
        convert hasSum_zero with j
        exact coneHeatKernelMode_of_notMem _ (heig.eq_zero_of_notMem j) t (Or.inr hy)
    · rw [stableKilledKernel_of_notMem d 2 _ t (Or.inl hx)]
      convert hasSum_zero with j
      exact coneHeatKernelMode_of_notMem _ (heig.eq_zero_of_notMem j) t (Or.inl hx)
  · have ht0 : t ≤ 0 := not_lt.mp ht
    simp only [coneHeatKernelMode_of_nonpos _ _ _ ht0, stableKilledKernel_of_nonpos _ _ _ ht0]
    exact hasSum_zero

/-- Global `tsum` representation of `stableKilledKernel d 2 (openConeOfSphere Ω) t x y` for all
`t : ℝ` and all `x, y : EuclideanSpace ℝ (Fin d)`. -/
theorem stableKilledKernel_eq_tsum_coneHeatKernelMode
    {d n : ℕ} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)]
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hΩ : TauCeti.Manifold.IsSmoothSphereDomain n Ω)
    {lam : ℕ → ℝ} {m : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (heig : TauCeti.Manifold.IsSphereDirichletEigenbasis n Ω lam m)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    stableKilledKernel d 2 (TauCeti.Manifold.openConeOfSphere Ω) t x y =
      ∑' j : ℕ, coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t x y :=
  (hasSum_coneHeatKernelMode_global hΩ heig t x y).tsum_eq.symm

/-- Every smooth open cone `K ⊆ EuclideanSpace ℝ (Fin d)` admits a complete orthonormal Dirichlet
Laplace–Beltrami eigenbasis `(lam, m)` on `sphereSlice K` whose Bessel–eigenfunction modes are
absolutely summable on `(0, ∞) × K × K` and sum globally to `stableKilledKernel d 2 K`. -/
@[megatheorem_corollary]
theorem exists_eigenbasis_and_hasSum_of_isSmoothOpenCone
    {d n : ℕ} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : TauCeti.Manifold.IsSmoothOpenCone n K) :
    ∃ (lam : ℕ → ℝ) (m : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ),
      TauCeti.Manifold.IsSphereDirichletEigenbasis n (TauCeti.Manifold.sphereSlice K) lam m ∧
        (∀ {t : ℝ}, 0 < t → ∀ {x y : EuclideanSpace ℝ (Fin d)}, x ∈ K → y ∈ K →
          Summable (fun j : ℕ ↦
            |TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x *
                TauCeti.Manifold.sphereZeroHomogeneousExt (m j) y| *
              Real.besselI (coneEigenBeta d (lam j)) (‖x‖ * ‖y‖ / t))) ∧
        ∀ (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)),
          HasSum (fun j : ℕ ↦ coneHeatKernelMode d (coneEigenBeta d (lam j)) (m j) t x y)
            (stableKilledKernel d 2 K t x y) := by
  obtain ⟨lam, m, heig⟩ := hK.exists_sphereDirichletEigenbasis
  have hΩ := hK.isSmoothSphereDomain_sphereSlice
  have hKeq := hK.eq_openConeOfSphere_sphereSlice
  refine ⟨lam, m, heig, fun {_} ht {_ _} hx hy ↦ ?_, fun t x y ↦ ?_⟩
  · exact (banuelosSmits_cone_heatKernel_hasSum hΩ heig ht
      (hKeq ▸ hx) (hKeq ▸ hy)).1
  · simpa only [← hKeq] using hasSum_coneHeatKernelMode_global hΩ heig t x y

/-- Strict interior diagonal positivity `0 < stableKilledKernel d 2 K t x x` on any smooth open
cone `K ⊆ EuclideanSpace ℝ (Fin d)` for `0 < t` and `x ∈ K`. -/
@[megatheorem_corollary]
theorem stableKilledKernel_cone_diag_pos
    {d n : ℕ} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : TauCeti.Manifold.IsSmoothOpenCone n K)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) :
    0 < stableKilledKernel d 2 K t x x := by
  obtain ⟨lam, m, heig, -, hsum⟩ := exists_eigenbasis_and_hasSum_of_isSmoothOpenCone hK
  have hx_cone : x ∈ TauCeti.Manifold.openConeOfSphere (TauCeti.Manifold.sphereSlice K) :=
    hK.eq_openConeOfSphere_sphereSlice ▸ hx
  have h0_pos : 0 < coneHeatKernelMode d (coneEigenBeta d (lam 0)) (m 0) t x x :=
    coneHeatKernelMode_ground_pos heig ht hx_cone hx_cone
  have hle : coneHeatKernelMode d (coneEigenBeta d (lam 0)) (m 0) t x x ≤
      stableKilledKernel d 2 K t x x :=
    le_hasSum (hsum t x x) 0 fun j _ ↦ coneHeatKernelMode_diag_nonneg d
      ((show (-1 : ℝ) < 0 by norm_num).trans_le (coneEigenBeta_nonneg d (lam j))) (m j) t x
  exact h0_pos.trans_le hle

/-- Specialization of `stableKilledKernel_cone_diag_pos` to the planar positive quadrant
`posQuadrant2D ⊆ ℝ²`. -/
@[megatheorem_corollary]
theorem stableKilledKernel_posQuadrant2D_diag_pos {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ TauCeti.Manifold.posQuadrant2D) :
    0 < stableKilledKernel 2 2 TauCeti.Manifold.posQuadrant2D t x x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact stableKilledKernel_cone_diag_pos TauCeti.Manifold.isSmoothOpenCone_posQuadrant2D ht hx

end BanuelosSmitsExpansion

end ProbabilityTheory
