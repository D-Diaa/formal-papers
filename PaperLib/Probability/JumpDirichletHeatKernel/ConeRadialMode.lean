/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Geometry.Riemannian.SphereDirichletSpectrum
public import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

import PaperLib.Geometry.Riemannian.SphereLaplacian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial Hankel–Weber Heat Kernel, Single-Mode Caloric Flow, and Weber Semigroup Identity

For dimension `d ≥ 1` and Bessel order `beta > -1`, this module develops the Hankel–Weber
radial heat kernel, single-mode caloric flows on open Euclidean cones, and Weber's second
exponential integral establishing the radial Chapman–Kolmogorov semigroup identity:

1. **`coneRadialHeatKernel` and basic APIs**: the radial Hankel–Weber transition density
   `t⁻¹ exp(-(r² + ρ²)/(2t)) (r ρ)^(1 - d/2) I_beta(r ρ / t)` for `0 < t, r, ρ` (extended by `0`
   outside `(0, ∞)³`), with nonpositive-argument vanishing, nonnegativity, strict positivity,
   radial symmetry, smoothness on `(0, ∞)`, and the radial Bessel parabolic ODE.
2. **`radialConeHeatFlow` and `coneEigenModeFlow`**: radial Hankel–Weber convolution against
   `ψ ∈ C_c(0, ∞)` and its tensorization with `sphereZeroHomogeneousExt u`, proved to be spatially
   `C²` and time-differentiable and to satisfy `(1 / 2) Δ v = ∂_t v` on `(0, ∞) × K` when
   `Δ_{Sⁿ} u = -lam u` and `beta² = lam + (d - 2)² / 4`.
3. **Weber's second exponential integral and radial Chapman–Kolmogorov**: proved from scratch via
   Chu–Vandermonde for `ascPochhammer ℝ j`, Tonelli's theorem on `(0, ∞)` in `ℝ≥0∞`, and
   `integral_rpow_mul_exp_neg_mul_rpow`.

## Main declarations

* `ProbabilityTheory.coneRadialHeatKernel`, `ProbabilityTheory.coneRadialHeatKernel_def`,
  `ProbabilityTheory.coneRadialHeatKernel_of_pos`, `ProbabilityTheory.coneRadialHeatKernel_pos`,
  `ProbabilityTheory.coneRadialHeatKernel_nonneg`, `ProbabilityTheory.coneRadialHeatKernel_symm`,
  `ProbabilityTheory.coneRadialHeatKernel_of_nonpos_time`,
  `ProbabilityTheory.coneRadialHeatKernel_of_nonpos_left`,
  `ProbabilityTheory.coneRadialHeatKernel_of_nonpos_right`.
* `ProbabilityTheory.radialConeHeatFlow`, `ProbabilityTheory.radialConeHeatFlow_def`,
  `ProbabilityTheory.coneEigenModeFlow`, `ProbabilityTheory.coneEigenModeFlow_def`.
* `ProbabilityTheory.contDiffAt_coneRadialHeatKernel_time`,
  `ProbabilityTheory.contDiffAt_coneRadialHeatKernel_radius`,
  `ProbabilityTheory.deriv_coneRadialHeatKernel_time`,
  `ProbabilityTheory.radial_heat_bessel_ode`,
  `ProbabilityTheory.hasDerivAt_coneRadialHeatKernel_time`,
  `ProbabilityTheory.laplacian_coneRadialHeatKernel_eq`.
* `ProbabilityTheory.contDiffOn_radialConeHeatFlow`,
  `ProbabilityTheory.contDiffOn_coneEigenModeFlow`,
  `ProbabilityTheory.hasDerivAt_radialConeHeatFlow`,
  `ProbabilityTheory.hasDerivAt_coneEigenModeFlow`,
  `ProbabilityTheory.laplacian_coneEigenModeFlow_eq`.
* `ProbabilityTheory.integrableOn_exp_neg_mul_besselI_mul_besselI`,
  `ProbabilityTheory.integral_exp_neg_mul_besselI_mul_besselI`,
  `ProbabilityTheory.integrableOn_coneRadialHeatKernel_mul`,
  `ProbabilityTheory.integral_coneRadialHeatKernel_mul`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Laplacian Manifold Nat RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Hankel–Weber Radial Heat Kernel, APIs, and Parabolic Bessel ODE -/

section RadialHeatKernel

/-- Hankel–Weber radial heat kernel of dimension `d` and Bessel order `beta`:
`t⁻¹ * exp(-(r² + ρ²) / (2t)) * (r * ρ)^(1 - d / 2) * I_beta(r * ρ / t)` for `0 < t`, `0 < r`,
`0 < ρ`, and `0` otherwise. -/
def coneRadialHeatKernel (d : ℕ) (beta t r ρ : ℝ) : ℝ :=
  if 0 < t ∧ 0 < r ∧ 0 < ρ then
    (1 / t) * Real.exp (-(r ^ 2 + ρ ^ 2) / (2 * t)) *
      (r * ρ) ^ (1 - (d : ℝ) / 2) * Real.besselI beta (r * ρ / t)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.coneRadialHeatKernel`. -/
theorem coneRadialHeatKernel_def (d : ℕ) (beta t r ρ : ℝ) :
    coneRadialHeatKernel d beta t r ρ =
      if 0 < t ∧ 0 < r ∧ 0 < ρ then
        (1 / t) * Real.exp (-(r ^ 2 + ρ ^ 2) / (2 * t)) *
          (r * ρ) ^ (1 - (d : ℝ) / 2) * Real.besselI beta (r * ρ / t)
      else 0 := (rfl)

/-- Positive-argument evaluation of `coneRadialHeatKernel`. -/
theorem coneRadialHeatKernel_of_pos (d : ℕ) (beta : ℝ) {t r ρ : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hρ : 0 < ρ) :
    coneRadialHeatKernel d beta t r ρ =
      (1 / t) * Real.exp (-(r ^ 2 + ρ ^ 2) / (2 * t)) *
        (r * ρ) ^ (1 - (d : ℝ) / 2) * Real.besselI beta (r * ρ / t) := by
  simp only [coneRadialHeatKernel, ht, hr, hρ, and_self, ↓reduceIte]

/-- `coneRadialHeatKernel` vanishes for nonpositive time `t ≤ 0`. -/
@[simp]
theorem coneRadialHeatKernel_of_nonpos_time (d : ℕ) (beta : ℝ) {t : ℝ}
    (ht : t ≤ 0) (r ρ : ℝ) :
    coneRadialHeatKernel d beta t r ρ = 0 := by
  simp only [coneRadialHeatKernel, not_lt_of_ge ht, false_and, ↓reduceIte]

/-- `coneRadialHeatKernel` vanishes for nonpositive left radius `r ≤ 0`. -/
@[simp]
theorem coneRadialHeatKernel_of_nonpos_left (d : ℕ) (beta t : ℝ) {r : ℝ}
    (hr : r ≤ 0) (ρ : ℝ) :
    coneRadialHeatKernel d beta t r ρ = 0 := by
  simp only [coneRadialHeatKernel, not_lt_of_ge hr, false_and, and_false, ↓reduceIte]

/-- `coneRadialHeatKernel` vanishes for nonpositive right radius `ρ ≤ 0`. -/
@[simp]
theorem coneRadialHeatKernel_of_nonpos_right (d : ℕ) (beta t r : ℝ) {ρ : ℝ}
    (hρ : ρ ≤ 0) :
    coneRadialHeatKernel d beta t r ρ = 0 := by
  simp only [coneRadialHeatKernel, not_lt_of_ge hρ, and_false, ↓reduceIte]

/-- `coneRadialHeatKernel` vanishes at `t = 0`. -/
theorem coneRadialHeatKernel_zero_time (d : ℕ) (beta r ρ : ℝ) :
    coneRadialHeatKernel d beta 0 r ρ = 0 :=
  coneRadialHeatKernel_of_nonpos_time d beta le_rfl r ρ

/-- `coneRadialHeatKernel` vanishes at `r = 0`. -/
theorem coneRadialHeatKernel_zero_left (d : ℕ) (beta t ρ : ℝ) :
    coneRadialHeatKernel d beta t 0 ρ = 0 :=
  coneRadialHeatKernel_of_nonpos_left d beta t le_rfl ρ

/-- `coneRadialHeatKernel` vanishes at `ρ = 0`. -/
theorem coneRadialHeatKernel_zero_right (d : ℕ) (beta t r : ℝ) :
    coneRadialHeatKernel d beta t r 0 = 0 :=
  coneRadialHeatKernel_of_nonpos_right d beta t r le_rfl

/-- Strict positivity of `coneRadialHeatKernel` when `-1 < beta` and `0 < t, r, ρ`. -/
theorem coneRadialHeatKernel_pos (d : ℕ) {beta : ℝ} (hbeta : -1 < beta) {t r ρ : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hρ : 0 < ρ) :
    0 < coneRadialHeatKernel d beta t r ρ := by
  rw [coneRadialHeatKernel_of_pos d beta ht hr hρ]
  have hb := Real.besselI_pos hbeta (div_pos (mul_pos hr hρ) ht)
  positivity

/-- Nonnegativity of `coneRadialHeatKernel` for all `t, r, ρ` when `-1 < beta`. -/
theorem coneRadialHeatKernel_nonneg (d : ℕ) {beta : ℝ} (hbeta : -1 < beta) (t r ρ : ℝ) :
    0 ≤ coneRadialHeatKernel d beta t r ρ := by
  by_cases ht : 0 < t
  · by_cases hr : 0 < r
    · by_cases hρ : 0 < ρ
      · exact (coneRadialHeatKernel_pos d hbeta ht hr hρ).le
      · rw [coneRadialHeatKernel_of_nonpos_right d beta t r (not_lt.mp hρ)]
    · rw [coneRadialHeatKernel_of_nonpos_left d beta t (not_lt.mp hr) ρ]
  · rw [coneRadialHeatKernel_of_nonpos_time d beta (not_lt.mp ht) r ρ]

/-- Radial symmetry `coneRadialHeatKernel d beta t r ρ = coneRadialHeatKernel d beta t ρ r`. -/
theorem coneRadialHeatKernel_symm (d : ℕ) (beta t r ρ : ℝ) :
    coneRadialHeatKernel d beta t r ρ = coneRadialHeatKernel d beta t ρ r := by
  by_cases ht : 0 < t
  · by_cases hr : 0 < r
    · by_cases hρ : 0 < ρ
      · rw [coneRadialHeatKernel_of_pos d beta ht hr hρ,
          coneRadialHeatKernel_of_pos d beta ht hρ hr,
          add_comm (r ^ 2) (ρ ^ 2), mul_comm r ρ]
      · rw [coneRadialHeatKernel_of_nonpos_right d beta t r (not_lt.mp hρ),
          coneRadialHeatKernel_of_nonpos_left d beta t (not_lt.mp hρ) r]
    · by_cases hρ : 0 < ρ
      · rw [coneRadialHeatKernel_of_nonpos_left d beta t (not_lt.mp hr) ρ,
          coneRadialHeatKernel_of_nonpos_right d beta t ρ (not_lt.mp hr)]
      · rw [coneRadialHeatKernel_of_nonpos_left d beta t (not_lt.mp hr) ρ,
          coneRadialHeatKernel_of_nonpos_left d beta t (not_lt.mp hρ) r]
  · rw [coneRadialHeatKernel_of_nonpos_time d beta (not_lt.mp ht) r ρ,
      coneRadialHeatKernel_of_nonpos_time d beta (not_lt.mp ht) ρ r]

/-- Radial Hankel–Weber heat flow obtained by integrating `coneRadialHeatKernel d beta t ‖x‖ ρ`
against `ρ ^ (d - 1) * ψ ρ` over `ρ ∈ (0, ∞)`. -/
def radialConeHeatFlow (d : ℕ) (beta : ℝ) (ψ : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ρ in Ioi (0 : ℝ), ρ ^ (d - 1) * coneRadialHeatKernel d beta t ‖x‖ ρ * ψ ρ

/-- Definitional unfolding of `ProbabilityTheory.radialConeHeatFlow`. -/
theorem radialConeHeatFlow_def (d : ℕ) (beta : ℝ) (ψ : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    radialConeHeatFlow d beta ψ t x =
      ∫ ρ in Ioi (0 : ℝ), ρ ^ (d - 1) * coneRadialHeatKernel d beta t ‖x‖ ρ * ψ ρ := (rfl)

/-- Single-mode caloric function `coneEigenModeFlow d beta u ψ t x` obtained by multiplying
`radialConeHeatFlow d beta ψ t x` by the zero-homogeneous angular profile
`sphereZeroHomogeneousExt u x`. -/
def coneEigenModeFlow (d : ℕ) (beta : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) (ψ : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  radialConeHeatFlow d beta ψ t x * TauCeti.Manifold.sphereZeroHomogeneousExt u x

/-- Definitional unfolding of `ProbabilityTheory.coneEigenModeFlow`. -/
theorem coneEigenModeFlow_def (d : ℕ) (beta : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) (ψ : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coneEigenModeFlow d beta u ψ t x =
      radialConeHeatFlow d beta ψ t x * TauCeti.Manifold.sphereZeroHomogeneousExt u x := (rfl)

private lemma besselI_analyticAt_pos (beta : ℝ) {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ (Real.besselI beta) x := by
  have hre : (fun y : ℝ ↦ (Complex.besselI (beta : ℂ) (y : ℂ)).re) =ᶠ[𝓝 x]
      Real.besselI beta :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y _ ↦ Complex.besselI_ofReal_re beta y
  have hmem : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [hx])
  have han : AnalyticAt ℂ (Complex.besselI (beta : ℂ)) (x : ℂ) :=
    Complex.analyticAt_besselI (beta : ℂ) hmem
  have hanR : AnalyticAt ℝ (fun y : ℝ ↦ Complex.besselI (beta : ℂ) (y : ℂ)) x :=
    han.restrictScalars.comp (Complex.ofRealCLM.analyticAt x)
  exact ((Complex.reCLM.analyticAt _).comp hanR).congr hre

private lemma contDiffAt_besselI_pos (beta : ℝ) {x : ℝ} (hx : 0 < x) {m : ℕ∞ω} :
    ContDiffAt ℝ m (Real.besselI beta) x :=
  (besselI_analyticAt_pos beta hx).contDiffAt

private lemma contDiffAt_coneRadialHeatKernel_joint (d : ℕ) (beta : ℝ) {t r ρ : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hρ : 0 < ρ) {m : ℕ∞ω} :
    ContDiffAt ℝ m (fun p : ℝ × ℝ × ℝ ↦ coneRadialHeatKernel d beta p.1 p.2.1 p.2.2)
      (t, r, ρ) := by
  have hev : (fun p : ℝ × ℝ × ℝ ↦ coneRadialHeatKernel d beta p.1 p.2.1 p.2.2) =ᶠ[𝓝 (t, r, ρ)]
      fun p ↦ (1 / p.1) * Real.exp (-(p.2.1 ^ 2 + p.2.2 ^ 2) / (2 * p.1)) *
        (p.2.1 * p.2.2) ^ (1 - (d : ℝ) / 2) * Real.besselI beta (p.2.1 * p.2.2 / p.1) := by
    filter_upwards [(isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_Ioi)).mem_nhds
      ⟨ht, hr, hρ⟩] with q hq
    exact coneRadialHeatKernel_of_pos d beta hq.1 hq.2.1 hq.2.2
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have ht_cd : ContDiffAt ℝ m (fun p : ℝ × ℝ × ℝ ↦ p.1) (t, r, ρ) := contDiffAt_fst
  have hr_cd : ContDiffAt ℝ m (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (t, r, ρ) :=
    contDiffAt_fst.comp (t, r, ρ) contDiffAt_snd
  have hρ_cd : ContDiffAt ℝ m (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (t, r, ρ) :=
    contDiffAt_snd.comp (t, r, ρ) contDiffAt_snd
  have hinv : ContDiffAt ℝ m (fun p : ℝ × ℝ × ℝ ↦ 1 / p.1) (t, r, ρ) :=
    contDiffAt_const.div ht_cd ht.ne'
  have hexp : ContDiffAt ℝ m (fun p : ℝ × ℝ × ℝ ↦
      Real.exp (-(p.2.1 ^ 2 + p.2.2 ^ 2) / (2 * p.1))) (t, r, ρ) :=
    Real.contDiff_exp.contDiffAt.comp (t, r, ρ)
      (((hr_cd.pow 2 |>.add (hρ_cd.pow 2)).neg).div (contDiffAt_const.mul ht_cd)
        (mul_ne_zero two_ne_zero ht.ne'))
  have hrpow : ContDiffAt ℝ m (fun p : ℝ × ℝ × ℝ ↦
      (p.2.1 * p.2.2) ^ (1 - (d : ℝ) / 2)) (t, r, ρ) :=
    (hr_cd.mul hρ_cd).rpow_const_of_ne (mul_pos hr hρ).ne'
  have hbess : ContDiffAt ℝ m (fun p : ℝ × ℝ × ℝ ↦
      Real.besselI beta (p.2.1 * p.2.2 / p.1)) (t, r, ρ) :=
    (contDiffAt_besselI_pos beta (div_pos (mul_pos hr hρ) ht)).comp (t, r, ρ)
      ((hr_cd.mul hρ_cd).div ht_cd ht.ne')
  exact ((hinv.mul hexp).mul hrpow).mul hbess

private lemma hasDerivAt_besselI_deriv (beta : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (Real.besselI beta)) (deriv (deriv (Real.besselI beta)) x) x := by
  have hcd2 : ContDiffAt ℝ 2 (Real.besselI beta) x := contDiffAt_besselI_pos beta hx
  have hfder : DifferentiableAt ℝ (fun y : ℝ ↦ fderiv ℝ (Real.besselI beta) y 1) x :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x
      ((hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hder_eq : deriv (Real.besselI beta) = fun y : ℝ ↦ fderiv ℝ (Real.besselI beta) y 1 := by
    ext y; exact (fderiv_apply_one_eq_deriv (f := Real.besselI beta) (x := y)).symm
  exact (hder_eq ▸ hfder).hasDerivAt

/-- `C^m`-smoothness of `s ↦ coneRadialHeatKernel d beta s r ρ` at `t > 0` when `r, ρ > 0`. -/
theorem contDiffAt_coneRadialHeatKernel_time (d : ℕ) (beta : ℝ) {t r ρ : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hρ : 0 < ρ) {m : ℕ∞ω} :
    ContDiffAt ℝ m (fun s : ℝ ↦ coneRadialHeatKernel d beta s r ρ) t :=
  (contDiffAt_coneRadialHeatKernel_joint d beta ht hr hρ).comp t
    (contDiffAt_id.prodMk contDiffAt_const)

/-- `C^m`-smoothness of `s ↦ coneRadialHeatKernel d beta t s ρ` at `r > 0` when `t, ρ > 0`. -/
theorem contDiffAt_coneRadialHeatKernel_radius (d : ℕ) (beta : ℝ) {t r ρ : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hρ : 0 < ρ) {m : ℕ∞ω} :
    ContDiffAt ℝ m (fun s : ℝ ↦ coneRadialHeatKernel d beta t s ρ) r :=
  (contDiffAt_coneRadialHeatKernel_joint d beta ht hr hρ).comp r
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

/-- Explicit time derivative of `coneRadialHeatKernel d beta · r ρ` at `t > 0` when `r, ρ > 0`. -/
theorem deriv_coneRadialHeatKernel_time (d : ℕ) (beta : ℝ) {t r ρ : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hρ : 0 < ρ) :
    deriv (fun s : ℝ ↦ coneRadialHeatKernel d beta s r ρ) t =
      (1 / 2 : ℝ) * ((r ^ 2 + ρ ^ 2) / t ^ 2 - 2 / t) * coneRadialHeatKernel d beta t r ρ -
        (r * ρ / t ^ 2) * (1 / t) * Real.exp (-(r ^ 2 + ρ ^ 2) / (2 * t)) *
          (r * ρ) ^ (1 - (d : ℝ) / 2) * deriv (Real.besselI beta) (r * ρ / t) := by
  have hev : (fun s : ℝ ↦ coneRadialHeatKernel d beta s r ρ) =ᶠ[𝓝 t]
      fun s ↦ (1 / s) * Real.exp (-(r ^ 2 + ρ ^ 2) / (2 * s)) *
        (r * ρ) ^ (1 - (d : ℝ) / 2) * Real.besselI beta (r * ρ / s) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      coneRadialHeatKernel_of_pos d beta hs hr hρ
  rw [hev.deriv_eq]
  have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(t ^ 2)⁻¹) t := by
    simpa only [one_div] using hasDerivAt_inv ht.ne'
  have harg1 : HasDerivAt (fun s : ℝ ↦ -(r ^ 2 + ρ ^ 2) / (2 * s))
      ((r ^ 2 + ρ ^ 2) / (2 * t ^ 2)) t := by
    convert (hasDerivAt_inv ht.ne').const_mul (-(r ^ 2 + ρ ^ 2) / 2) using 1
    · ext s; ring
    · ring
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(r ^ 2 + ρ ^ 2) / (2 * s)))
      (Real.exp (-(r ^ 2 + ρ ^ 2) / (2 * t)) * ((r ^ 2 + ρ ^ 2) / (2 * t ^ 2))) t :=
    (Real.hasDerivAt_exp _).comp t harg1
  have harg2 : HasDerivAt (fun s : ℝ ↦ r * ρ / s) (-(r * ρ / t ^ 2)) t := by
    convert (hasDerivAt_inv ht.ne').const_mul (r * ρ) using 1
    · ext s; ring
    · ring
  have hbess : HasDerivAt (fun s : ℝ ↦ Real.besselI beta (r * ρ / s))
      (deriv (Real.besselI beta) (r * ρ / t) * (-(r * ρ / t ^ 2))) t :=
    ((contDiffAt_besselI_pos beta (div_pos (mul_pos hr hρ) ht) (m := 1)).differentiableAt
      (by simp)).hasDerivAt.comp t harg2
  have htot : HasDerivAt
      (fun s : ℝ ↦ 1 / s * Real.exp (-(r ^ 2 + ρ ^ 2) / (2 * s)) *
        (r * ρ) ^ (1 - (d : ℝ) / 2) * Real.besselI beta (r * ρ / s)) _ t :=
    ((hinv.mul hexp).mul_const ((r * ρ) ^ (1 - (d : ℝ) / 2))).mul hbess
  rw [htot.deriv, coneRadialHeatKernel_of_pos d beta ht hr hρ]
  dsimp only [Pi.mul_apply]
  field_simp [ht.ne']
  ring

/-- Radial Bessel parabolic ODE solved by `coneRadialHeatKernel d beta t r ρ` when
`beta ^ 2 = lam + (d - 2) ^ 2 / 4`. -/
theorem radial_heat_bessel_ode (d : ℕ) {lam beta : ℝ}
    (hbeta_sq : beta ^ 2 = lam + ((d : ℝ) - 2) ^ 2 / 4) {t r ρ : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hρ : 0 < ρ) :
    deriv (deriv (fun s : ℝ ↦ coneRadialHeatKernel d beta t s ρ)) r +
        ((d : ℝ) - 1) / r * deriv (fun s : ℝ ↦ coneRadialHeatKernel d beta t s ρ) r -
        lam / r ^ 2 * coneRadialHeatKernel d beta t r ρ =
      2 * deriv (fun s : ℝ ↦ coneRadialHeatKernel d beta s r ρ) t := by
  let k : ℝ := 1 - (d : ℝ) / 2
  let c₀ : ℝ := (1 / t) * Real.exp (-ρ ^ 2 / (2 * t)) * ρ ^ k
  have hker_eq : (fun s : ℝ ↦ coneRadialHeatKernel d beta t s ρ) =ᶠ[𝓝 r]
      fun s : ℝ ↦ c₀ * (Real.exp (-s ^ 2 / (2 * t)) * s ^ k *
        Real.besselI beta (s * ρ / t)) := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds hr) fun s hs ↦ ?_
    dsimp only
    rw [coneRadialHeatKernel_of_pos d beta ht hs hρ, Real.mul_rpow hs.le hρ.le,
      show -(s ^ 2 + ρ ^ 2) / (2 * t) = -ρ ^ 2 / (2 * t) + (-s ^ 2 / (2 * t)) by ring,
      Real.exp_add]
    simp only [c₀, k]; ring
  have hderiv1 : ∀ᶠ s in 𝓝 r,
      HasDerivAt (fun x : ℝ ↦ c₀ * (Real.exp (-x ^ 2 / (2 * t)) * x ^ k *
          Real.besselI beta (x * ρ / t)))
        (c₀ * Real.exp (-s ^ 2 / (2 * t)) * s ^ k *
          (((k / s - s / t) * Real.besselI beta (s * ρ / t)) +
            (ρ / t) * deriv (Real.besselI beta) (s * ρ / t))) s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have hexp_s : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * t)))
        (Real.exp (-s ^ 2 / (2 * t)) * (-s / t)) s := by
      have harg : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2 * t)) (-s / t) s := by
        convert (hasDerivAt_pow 2 s).neg.div_const (2 * t) using 1
        field_simp [ht.ne']; ring
      exact (Real.hasDerivAt_exp _).comp s harg
    have hpow_s : HasDerivAt (fun x : ℝ ↦ x ^ k) (k * s ^ (k - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    have hbess_s : HasDerivAt (fun x : ℝ ↦ Real.besselI beta (x * ρ / t))
        (deriv (Real.besselI beta) (s * ρ / t) * (ρ / t)) s := by
      have harg : HasDerivAt (fun x : ℝ ↦ x * ρ / t) (ρ / t) s := by
        simpa using ((hasDerivAt_id s).mul_const ρ).div_const t
      exact ((contDiffAt_besselI_pos beta (div_pos (mul_pos hs hρ) ht) (m := 1)).differentiableAt
        (by simp)).hasDerivAt.comp s harg
    have hprod := ((hexp_s.mul hpow_s).mul hbess_s).const_mul c₀
    refine hprod.congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [Real.rpow_sub_one hs.ne' k]
    field_simp [hs.ne', ht.ne']
    ring
  have hderiv1_r := hderiv1.self_of_nhds
  have hderiv1_eq : (fun s : ℝ ↦ deriv (fun x : ℝ ↦ coneRadialHeatKernel d beta t x ρ) s) =ᶠ[𝓝 r]
      fun s : ℝ ↦ c₀ * Real.exp (-s ^ 2 / (2 * t)) * s ^ k *
        (((k / s - s / t) * Real.besselI beta (s * ρ / t)) +
          (ρ / t) * deriv (Real.besselI beta) (s * ρ / t)) := by
    filter_upwards [(eventually_eventually_nhds.mpr hker_eq).and hderiv1] with s ⟨hs_ker, hs_der⟩
    rw [Filter.EventuallyEq.deriv_eq hs_ker, hs_der.deriv]
  have hr_ne : r ≠ 0 := hr.ne'
  have hz_pos : 0 < r * ρ / t := div_pos (mul_pos hr hρ) ht
  have hexp_r : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / (2 * t)))
      (Real.exp (-r ^ 2 / (2 * t)) * (-r / t)) r := by
    have harg : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / (2 * t)) (-r / t) r := by
      convert (hasDerivAt_pow 2 r).neg.div_const (2 * t) using 1
      field_simp [ht.ne']; ring
    exact (Real.hasDerivAt_exp _).comp r harg
  have hpow_r : HasDerivAt (fun s : ℝ ↦ s ^ k) (k * r ^ (k - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr_ne)
  have hbr0 : HasDerivAt (fun s : ℝ ↦ Real.besselI beta (s * ρ / t))
      (deriv (Real.besselI beta) (r * ρ / t) * (ρ / t)) r := by
    have harg : HasDerivAt (fun s : ℝ ↦ s * ρ / t) (ρ / t) r := by
      simpa using ((hasDerivAt_id r).mul_const ρ).div_const t
    exact ((contDiffAt_besselI_pos beta hz_pos (m := 1)).differentiableAt
      (by simp)).hasDerivAt.comp r harg
  have hbr1 : HasDerivAt (fun s : ℝ ↦ deriv (Real.besselI beta) (s * ρ / t))
      (deriv (deriv (Real.besselI beta)) (r * ρ / t) * (ρ / t)) r := by
    have harg : HasDerivAt (fun s : ℝ ↦ s * ρ / t) (ρ / t) r := by
      simpa using ((hasDerivAt_id r).mul_const ρ).div_const t
    exact (hasDerivAt_besselI_deriv beta hz_pos).comp r harg
  have hcoef_r : HasDerivAt (fun s : ℝ ↦ k / s - s / t) (-k / r ^ 2 - 1 / t) r := by
    convert ((hasDerivAt_inv hr_ne).const_mul k).sub ((hasDerivAt_id r).div_const t) using 1
    · ext s; simp [div_eq_mul_inv]
    · ring
  have hpref_r : HasDerivAt (fun s : ℝ ↦ c₀ * Real.exp (-s ^ 2 / (2 * t)) * s ^ k)
      (c₀ * Real.exp (-r ^ 2 / (2 * t)) * r ^ k * (k / r - r / t)) r := by
    have hprod' : HasDerivAt (fun s : ℝ ↦ c₀ * Real.exp (-s ^ 2 / (2 * t)) * s ^ k) _ r :=
      (hexp_r.const_mul c₀).mul hpow_r
    refine hprod'.congr_deriv ?_
    rw [Real.rpow_sub_one hr_ne k]; field_simp [hr_ne, ht.ne']; ring
  have hsecond_r : HasDerivAt
      (fun s : ℝ ↦ c₀ * Real.exp (-s ^ 2 / (2 * t)) * s ^ k *
        (((k / s - s / t) * Real.besselI beta (s * ρ / t)) +
          (ρ / t) * deriv (Real.besselI beta) (s * ρ / t))) _ r :=
    hpref_r.mul ((hcoef_r.mul hbr0).add (hbr1.const_mul (ρ / t)))
  have hderiv2_val : deriv (deriv (fun s : ℝ ↦ coneRadialHeatKernel d beta t s ρ)) r =
      c₀ * Real.exp (-r ^ 2 / (2 * t)) * r ^ k *
        ((k / r - r / t) *
          (((k / r - r / t) * Real.besselI beta (r * ρ / t)) +
            (ρ / t) * deriv (Real.besselI beta) (r * ρ / t)) +
          ((-k / r ^ 2 - 1 / t) * Real.besselI beta (r * ρ / t) +
            (k / r - r / t) * (deriv (Real.besselI beta) (r * ρ / t) * (ρ / t)) +
            (ρ / t) * (deriv (deriv (Real.besselI beta)) (r * ρ / t) * (ρ / t)))) := by
    rw [hderiv1_eq.deriv_eq, hsecond_r.deriv]
    ring
  have hode := Real.sq_mul_deriv_deriv_besselI_sub beta hz_pos.ne'
  have hlam_eq : lam = beta ^ 2 - ((d : ℝ) - 2) ^ 2 / 4 := by linarith
  have hker_r_eq : coneRadialHeatKernel d beta t r ρ =
      c₀ * Real.exp (-r ^ 2 / (2 * t)) * r ^ k * Real.besselI beta (r * ρ / t) := by
    rw [coneRadialHeatKernel_of_pos d beta ht hr hρ, Real.mul_rpow hr.le hρ.le,
      show -(r ^ 2 + ρ ^ 2) / (2 * t) = -ρ ^ 2 / (2 * t) + (-r ^ 2 / (2 * t)) by ring,
      Real.exp_add]
    simp only [c₀, k]; ring
  have htime_r := deriv_coneRadialHeatKernel_time d beta ht hr hρ
  rw [hderiv2_val, hker_eq.deriv_eq, hderiv1_r.deriv, hker_r_eq, htime_r, hker_r_eq]
  have hc0_eq : (1 / t) * Real.exp (-(r ^ 2 + ρ ^ 2) / (2 * t)) * (r * ρ) ^ (1 - (d : ℝ) / 2) =
      c₀ * Real.exp (-r ^ 2 / (2 * t)) * r ^ k := by
    rw [show (1 - (d : ℝ) / 2) = k from rfl, Real.mul_rpow hr.le hρ.le,
      show -(r ^ 2 + ρ ^ 2) / (2 * t) = -ρ ^ 2 / (2 * t) + (-r ^ 2 / (2 * t)) by ring,
      Real.exp_add]
    simp only [c₀, k]; ring
  rw [show r * ρ / t ^ 2 * (1 / t) * Real.exp (-(r ^ 2 + ρ ^ 2) / (2 * t)) *
        (r * ρ) ^ (1 - (d : ℝ) / 2) =
      r * ρ / t ^ 2 * (1 / t * Real.exp (-(r ^ 2 + ρ ^ 2) / (2 * t)) *
        (r * ρ) ^ (1 - (d : ℝ) / 2)) by ring, hc0_eq]
  have hd_eq : (d : ℝ) = 2 - 2 * k := by simp only [k]; ring
  rw [hlam_eq, hd_eq]
  have hmul_ode : (ρ / t) ^ 2 * deriv (deriv (Real.besselI beta)) (r * ρ / t) =
      ((r * ρ / t) ^ 2 + beta ^ 2) / r ^ 2 * Real.besselI beta (r * ρ / t) -
        (ρ / (r * t)) * deriv (Real.besselI beta) (r * ρ / t) := by
    have hmul_r : r ^ 2 * ((ρ / t) ^ 2 * deriv (deriv (Real.besselI beta)) (r * ρ / t)) =
        ((r * ρ / t) ^ 2 + beta ^ 2) * Real.besselI beta (r * ρ / t) -
          (r * ρ / t) * deriv (Real.besselI beta) (r * ρ / t) := by
      have hsq : r ^ 2 * (ρ / t) ^ 2 = (r * ρ / t) ^ 2 := by ring
      rw [← mul_assoc, hsq]
      linarith [hode]
    refine mul_right_cancel₀ (pow_ne_zero 2 hr_ne) ?_
    rw [sub_mul]
    have h1 : ((r * ρ / t) ^ 2 + beta ^ 2) / r ^ 2 * Real.besselI beta (r * ρ / t) * r ^ 2 =
        ((r * ρ / t) ^ 2 + beta ^ 2) * Real.besselI beta (r * ρ / t) := by
      field_simp [hr_ne]
    have h2 : ρ / (r * t) * deriv (Real.besselI beta) (r * ρ / t) * r ^ 2 =
        (r * ρ / t) * deriv (Real.besselI beta) (r * ρ / t) := by
      field_simp [hr_ne, ht.ne']
    have h3 : ((ρ / t) ^ 2 * deriv (deriv (Real.besselI beta)) (r * ρ / t)) * r ^ 2 =
        r ^ 2 * ((ρ / t) ^ 2 * deriv (deriv (Real.besselI beta)) (r * ρ / t)) := mul_comm _ _
    linear_combination hmul_r - h1 + h2 + h3
  have hmain : (k / r - r / t) *
        (((k / r - r / t) * Real.besselI beta (r * ρ / t)) +
          (ρ / t) * deriv (Real.besselI beta) (r * ρ / t)) +
        ((-k / r ^ 2 - 1 / t) * Real.besselI beta (r * ρ / t) +
          (k / r - r / t) * (deriv (Real.besselI beta) (r * ρ / t) * (ρ / t)) +
          (ρ / t) * (deriv (deriv (Real.besselI beta)) (r * ρ / t) * (ρ / t))) +
        ((2 - 2 * k - 1) / r) *
          (((k / r - r / t) * Real.besselI beta (r * ρ / t)) +
            (ρ / t) * deriv (Real.besselI beta) (r * ρ / t)) -
        ((beta ^ 2 - (2 - 2 * k - 2) ^ 2 / 4) / r ^ 2) * Real.besselI beta (r * ρ / t) =
      ((r ^ 2 + ρ ^ 2) / t ^ 2 - 2 / t) * Real.besselI beta (r * ρ / t) -
        2 * (r * ρ / t ^ 2) * deriv (Real.besselI beta) (r * ρ / t) := by
    have hsplit : (k / r - r / t) *
          (((k / r - r / t) * Real.besselI beta (r * ρ / t)) +
            (ρ / t) * deriv (Real.besselI beta) (r * ρ / t)) +
          ((-k / r ^ 2 - 1 / t) * Real.besselI beta (r * ρ / t) +
            (k / r - r / t) * (deriv (Real.besselI beta) (r * ρ / t) * (ρ / t)) +
            (ρ / t) * (deriv (deriv (Real.besselI beta)) (r * ρ / t) * (ρ / t))) +
          ((2 - 2 * k - 1) / r) *
            (((k / r - r / t) * Real.besselI beta (r * ρ / t)) +
              (ρ / t) * deriv (Real.besselI beta) (r * ρ / t)) -
          ((beta ^ 2 - (2 - 2 * k - 2) ^ 2 / 4) / r ^ 2) * Real.besselI beta (r * ρ / t) =
        (ρ / t) ^ 2 * deriv (deriv (Real.besselI beta)) (r * ρ / t) +
          (ρ / (r * t) - 2 * (r * ρ / t ^ 2)) * deriv (Real.besselI beta) (r * ρ / t) +
          (r ^ 2 / t ^ 2 - 2 / t - beta ^ 2 / r ^ 2) * Real.besselI beta (r * ρ / t) := by
      field_simp [hr_ne, ht.ne']; ring
    rw [hsplit, hmul_ode]
    field_simp [hr_ne, ht.ne']; ring
  set A := c₀ * Real.exp (-r ^ 2 / (2 * t)) * r ^ k
  set L1 := (k / r - r / t) * (((k / r - r / t) * Real.besselI beta (r * ρ / t)) +
      (ρ / t) * deriv (Real.besselI beta) (r * ρ / t)) +
    ((-k / r ^ 2 - 1 / t) * Real.besselI beta (r * ρ / t) +
      (k / r - r / t) * (deriv (Real.besselI beta) (r * ρ / t) * (ρ / t)) +
      (ρ / t) * (deriv (deriv (Real.besselI beta)) (r * ρ / t) * (ρ / t)))
  set L2 := ((k / r - r / t) * Real.besselI beta (r * ρ / t)) +
      (ρ / t) * deriv (Real.besselI beta) (r * ρ / t)
  have hfactor : A * L1 + (2 - 2 * k - 1) / r * (A * L2) -
      (beta ^ 2 - (2 - 2 * k - 2) ^ 2 / 4) / r ^ 2 * (A * Real.besselI beta (r * ρ / t)) =
      A * (L1 + (2 - 2 * k - 1) / r * L2 -
        (beta ^ 2 - (2 - 2 * k - 2) ^ 2 / 4) / r ^ 2 * Real.besselI beta (r * ρ / t)) := by
    ring
  rw [hfactor]
  dsimp only [L1, L2]
  rw [hmain]
  ring

/-- Time-derivative identity for `coneRadialHeatKernel` formulated via `HasDerivAt`. -/
theorem hasDerivAt_coneRadialHeatKernel_time (d : ℕ) (beta : ℝ) {t r ρ : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hρ : 0 < ρ) :
    HasDerivAt (fun s : ℝ ↦ coneRadialHeatKernel d beta s r ρ)
      ((1 / 2 : ℝ) * ((r ^ 2 + ρ ^ 2) / t ^ 2 - 2 / t) * coneRadialHeatKernel d beta t r ρ -
        (r * ρ / t ^ 2) * (1 / t) * Real.exp (-(r ^ 2 + ρ ^ 2) / (2 * t)) *
          (r * ρ) ^ (1 - (d : ℝ) / 2) * deriv (Real.besselI beta) (r * ρ / t)) t := by
  have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ coneRadialHeatKernel d beta s r ρ) t :=
    (contDiffAt_coneRadialHeatKernel_time d beta ht hr hρ (m := 1)).differentiableAt one_ne_zero
  exact (deriv_coneRadialHeatKernel_time d beta ht hr hρ) ▸ hdiff.hasDerivAt

/-- Radial-spherical Euclidean Laplacian identity for
`y ↦ coneRadialHeatKernel d beta t ‖y‖ ρ * sphereZeroHomogeneousExt u y` whenever `u` solves
`Δ_{Sⁿ} u = -lam u` on `Ω` and `beta² = lam + (d - 2)² / 4`. -/
theorem laplacian_coneRadialHeatKernel_eq {d n : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)]
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hΩ : IsOpen Ω)
    {lam beta : ℝ} (hbeta_sq : beta ^ 2 = lam + ((d : ℝ) - 2) ^ 2 / 4)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hu_cd : ContMDiffOn (𝓡 n) 𝓘(ℝ) 2 u Ω)
    (hu_eig : ∀ p ∈ Ω, TauCeti.Manifold.laplaceBeltrami (𝓡 n) u p = -lam * u p)
    {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ TauCeti.Manifold.openConeOfSphere Ω) :
    (1 / 2 : ℝ) * Δ (fun y : EuclideanSpace ℝ (Fin d) ↦
        coneRadialHeatKernel d beta t ‖y‖ ρ * TauCeti.Manifold.sphereZeroHomogeneousExt u y) x =
      deriv (fun s : ℝ ↦ coneRadialHeatKernel d beta s ‖x‖ ρ) t *
        TauCeti.Manifold.sphereZeroHomogeneousExt u x := by
  have hx0 : x ≠ 0 := fun h0 ↦ TauCeti.Manifold.zero_notMem_openConeOfSphere Ω (h0 ▸ hx)
  have hrx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let R : ℝ → ℝ := fun s ↦ coneRadialHeatKernel d beta t s ρ
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ R ‖y‖
  let g : EuclideanSpace ℝ (Fin d) → ℝ := TauCeti.Manifold.sphereZeroHomogeneousExt u
  have hR_cd : ContDiffAt ℝ 2 R ‖x‖ := contDiffAt_coneRadialHeatKernel_radius d beta ht hrx hρ
  have hf_cd : ContDiffAt ℝ 2 f x := hR_cd.comp x (contDiffAt_norm ℝ hx0)
  have hg_cd_on : ContDiffOn ℝ 2 g (TauCeti.Manifold.openConeOfSphere Ω) :=
    TauCeti.Manifold.contDiffOn_sphereZeroHomogeneousExt hΩ hu_cd
  have hg_cd : ContDiffAt ℝ 2 g x :=
    hg_cd_on.contDiffAt ((TauCeti.Manifold.isOpen_openConeOfSphere hΩ).mem_nhds hx)
  have hmul_lap := hf_cd.laplacian_fun_mul hg_cd
  have hΔf : Δ f x = deriv (deriv R) ‖x‖ + ((d : ℝ) - 1) * deriv R ‖x‖ / ‖x‖ := by
    simpa only [finrank_euclideanSpace_fin] using hR_cd.laplacian_comp_norm hx0
  have hΔg : Δ g x = -(lam / ‖x‖ ^ 2 * g x) :=
    TauCeti.Manifold.laplacian_sphereZeroHomogeneousExt_of_laplaceBeltrami hΩ hu_cd hu_eig hx
  have hf_fderiv : fderiv ℝ f x = (deriv R ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x := by
    have hR_diff : HasDerivAt R (deriv R ‖x‖) ‖x‖ :=
      (hR_cd.differentiableAt (by norm_num)).hasDerivAt
    have hcomp : HasFDerivAt f ((deriv R ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) x := by
      have hc := hR_diff.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx0)
      rwa [smul_smul] at hc
    exact hcomp.fderiv
  have hgrad_f : gradient f x = (deriv R ‖x‖ * ‖x‖⁻¹) • x := by
    apply ext_inner_right ℝ
    intro v
    rw [gradient, InnerProductSpace.toDual_symm_apply, hf_fderiv, smul_apply,
      real_inner_smul_left, smul_eq_mul]
    simp
  have hg_euler : fderiv ℝ g x x = 0 := by
    have hg_diff : DifferentiableAt ℝ g x := hg_cd.differentiableAt (by norm_num)
    simpa using TauCeti.fderiv_apply_self_of_homogeneous (ℓ := 0) hg_diff
      fun s hs ↦ by simpa using TauCeti.Manifold.sphereZeroHomogeneousExt_smul_pos hs x
  have hinner_fg : ⟪gradient f x, gradient g x⟫_ℝ = 0 := by
    rw [real_inner_comm, hgrad_f, real_inner_smul_right,
      show ⟪gradient g x, x⟫_ℝ = fderiv ℝ g x x from by
        rw [gradient, InnerProductSpace.toDual_symm_apply],
      hg_euler, mul_zero]
  have hode := radial_heat_bessel_ode d hbeta_sq ht hrx hρ
  rw [hmul_lap, hinner_fg, mul_zero, add_zero, hΔf, hΔg]
  change (1 / 2 : ℝ) * (R ‖x‖ * -(lam / ‖x‖ ^ 2 * g x) +
      g x * (deriv (deriv R) ‖x‖ + ((d : ℝ) - 1) * deriv R ‖x‖ / ‖x‖)) =
    deriv (fun s ↦ coneRadialHeatKernel d beta s ‖x‖ ρ) t * g x
  have hcomb : R ‖x‖ * -(lam / ‖x‖ ^ 2 * g x) +
      g x * (deriv (deriv R) ‖x‖ + ((d : ℝ) - 1) * deriv R ‖x‖ / ‖x‖) =
      (deriv (deriv R) ‖x‖ + ((d : ℝ) - 1) / ‖x‖ * deriv R ‖x‖ - lam / ‖x‖ ^ 2 * R ‖x‖) * g x := by
    ring
  rw [hcomb]
  change (1 / 2 : ℝ) * ((deriv (deriv (fun s ↦ coneRadialHeatKernel d beta t s ρ)) ‖x‖ +
      ((d : ℝ) - 1) / ‖x‖ * deriv (fun s ↦ coneRadialHeatKernel d beta t s ρ) ‖x‖ -
      lam / ‖x‖ ^ 2 * coneRadialHeatKernel d beta t ‖x‖ ρ) * g x) =
    deriv (fun s ↦ coneRadialHeatKernel d beta s ‖x‖ ρ) t * g x
  rw [hode]
  ring

end RadialHeatKernel

/-! ### Section 2: Radial Hankel–Weber Flow and Single-Mode Caloric Regularity -/

section RadialFlow

private lemma exists_interval_supp_bounds {ψ : ℝ → ℝ} (hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ Ioi 0) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ Function.support ψ ⊆ Icc a b := by
  by_cases hne : (tsupport ψ).Nonempty
  · have hc := hψ_supp.isCompact
    obtain ⟨amin, hamin_mem, hamin⟩ := hc.exists_isMinOn hne continuousOn_id
    obtain ⟨amax, hamax_mem, hamax⟩ := hc.exists_isMaxOn hne continuousOn_id
    refine ⟨amin, amax, hψ_sub hamin_mem, (hamin hamin_mem).trans (hamax hamin_mem), fun x hx ↦ ?_⟩
    exact ⟨hamin (subset_closure hx), hamax (subset_closure hx)⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨1, 1, zero_lt_one, le_rfl, fun x hx ↦ False.elim (hne.subset (subset_closure hx))⟩

private lemma integral_Ioi_eq_Icc_of_support (d : ℕ) {ψ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hsupp : Function.support ψ ⊆ Icc a b) (G : ℝ → ℝ) :
    ∫ ρ in Ioi (0 : ℝ), ρ ^ (d - 1) * G ρ * ψ ρ =
      ∫ ρ in Icc a b, ρ ^ (d - 1) * G ρ * ψ ρ := by
  have hcomp_eq : ∀ ρ : ℝ,
      (Ioi (0 : ℝ)).indicator (fun ρ ↦ ρ ^ (d - 1) * G ρ * ψ ρ) ρ =
      (Icc a b).indicator (fun ρ ↦ ρ ^ (d - 1) * G ρ * ψ ρ) ρ := by
    intro ρ
    by_cases hρ_mem : ρ ∈ Icc a b
    · rw [Set.indicator_of_mem (ha.trans_le hρ_mem.1), Set.indicator_of_mem hρ_mem]
    · rw [Set.indicator_of_notMem hρ_mem]
      by_cases hρ0 : ρ ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hρ0, Function.notMem_support.mp fun h ↦ hρ_mem (hsupp h),
          mul_zero]
      · rw [Set.indicator_of_notMem hρ0]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
  exact integral_congr_ae (ae_of_all _ hcomp_eq)

private lemma radialConeHeatFlow_eq_integral_subtype (d : ℕ) (beta : ℝ) {ψ : ℝ → ℝ}
    {a b : ℝ} (ha : 0 < a) (hsupp : Function.support ψ ⊆ Icc a b)
    (F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (t : ℝ)
    (hF_eq : ∀ (x : EuclideanSpace ℝ (Fin d)) (ρ : Set.Icc a b),
      F (x, (ρ : ℝ)) = coneRadialHeatKernel d beta t ‖x‖ (ρ : ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    radialConeHeatFlow d beta ψ t x =
      ∫ ρ : Set.Icc a b, ((ρ : ℝ) ^ (d - 1) * ψ (ρ : ℝ)) • F (x, (ρ : ℝ))
        ∂(volume.comap Subtype.val) := by
  rw [radialConeHeatFlow, integral_Ioi_eq_Icc_of_support d ha hsupp,
    ← integral_subtype_comap measurableSet_Icc
      (fun ρ : ℝ ↦ ρ ^ (d - 1) * coneRadialHeatKernel d beta t ‖x‖ ρ * ψ ρ)]
  refine integral_congr_ae (ae_of_all _ fun ρ ↦ ?_)
  dsimp only
  rw [hF_eq x ρ, smul_eq_mul]
  ring

private lemma integrable_subtype_weight (d : ℕ) {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (a b : ℝ) :
    Integrable (fun ρ : Set.Icc a b ↦ (ρ : ℝ) ^ (d - 1) * ψ (ρ : ℝ))
      (volume.comap Subtype.val) :=
  (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
    (((continuous_pow (d - 1)).mul hψ_cont).continuousOn.integrableOn_Icc)

private lemma contDiffOn_coneRadialHeatKernel_prod_norm (d : ℕ) (beta : ℝ) {t : ℝ} (ht : 0 < t)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : ∀ x ∈ U, x ≠ 0) :
    ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      coneRadialHeatKernel d beta t ‖p.1‖ p.2) (U ×ˢ Ioi (0 : ℝ)) := by
  intro ⟨x, ρ⟩ ⟨hxU, hρ0⟩
  have hx0 : x ≠ 0 := hU x hxU
  have hnorm : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖q.1‖) (x, ρ) :=
    (contDiffAt_norm ℝ hx0).comp (x, ρ) contDiffAt_fst
  exact ((contDiffAt_coneRadialHeatKernel_joint d beta ht (norm_pos_iff.mpr hx0) hρ0).comp
    (x, ρ) (contDiffAt_const.prodMk (hnorm.prodMk contDiffAt_snd))).contDiffWithinAt

/-- Spatial `C²` regularity of `radialConeHeatFlow d beta ψ t` on `E \ {0}` for `t > 0` and
`ψ ∈ C_c(0, ∞)`. -/
theorem contDiffOn_radialConeHeatFlow (d : ℕ) (beta : ℝ) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ioi 0)
    {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ 2 (radialConeHeatFlow d beta ψ t)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨a, b, ha, -, hsupp⟩ := exists_interval_supp_bounds hψ_supp hψ_sub
  let F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ coneRadialHeatKernel d beta t ‖p.1‖ p.2
  let W : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioi (0 : ℝ)
  have hW : IsOpen W := isOpen_compl_singleton.prod isOpen_Ioi
  have hF_cd : ContDiffOn ℝ 2 F W :=
    contDiffOn_coneRadialHeatKernel_prod_norm d beta ht fun _ hx ↦ hx
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcd_int := TauCeti.contDiffOn_integral_smul_of_contDiffOn (E := EuclideanSpace ℝ (Fin d))
    (P := ℝ) (G := ℝ) (ι := (Subtype.val : Set.Icc a b → ℝ))
    (integrable_subtype_weight d hψ_cont a b) continuous_subtype_val hW hF_cd
    (U := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) fun x hx ρ ↦ ⟨hx, ha.trans_le ρ.2.1⟩
  exact hcd_int.congr fun x _ ↦
    radialConeHeatFlow_eq_integral_subtype d beta ha hsupp F t (fun _ _ ↦ rfl) x

/-- Spatial `C²` regularity of `coneEigenModeFlow d beta u ψ t` on `openConeOfSphere Ω` for
`t > 0`, `u ∈ C²(Ω)`, and `ψ ∈ C_c(0, ∞)`. -/
theorem contDiffOn_coneEigenModeFlow {d n : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)]
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hΩ : IsOpen Ω) (beta : ℝ)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hu_cd : ContMDiffOn (𝓡 n) 𝓘(ℝ) 2 u Ω)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ Ioi 0) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ 2 (coneEigenModeFlow d beta u ψ t)
      (TauCeti.Manifold.openConeOfSphere Ω) := by
  have hflow : ContDiffOn ℝ 2 (radialConeHeatFlow d beta ψ t)
      (TauCeti.Manifold.openConeOfSphere Ω) :=
    (contDiffOn_radialConeHeatFlow d beta hψ_cont hψ_supp hψ_sub ht).mono
      fun x hx h0 ↦ TauCeti.Manifold.zero_notMem_openConeOfSphere Ω (h0 ▸ hx)
  exact hflow.mul (TauCeti.Manifold.contDiffOn_sphereZeroHomogeneousExt hΩ hu_cd)

/-- Time derivative of `s ↦ radialConeHeatFlow d beta ψ s x` at `t > 0` for `x ≠ 0`. -/
theorem hasDerivAt_radialConeHeatFlow (d : ℕ) (beta : ℝ) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ioi 0)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ radialConeHeatFlow d beta ψ s x)
      (∫ ρ in Ioi (0 : ℝ), ρ ^ (d - 1) *
        deriv (fun s : ℝ ↦ coneRadialHeatKernel d beta s ‖x‖ ρ) t * ψ ρ) t := by
  obtain ⟨a, b, ha, -, hsupp⟩ := exists_interval_supp_bounds hψ_supp hψ_sub
  have hrx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let F : ℝ × ℝ → ℝ := fun p ↦ coneRadialHeatKernel d beta p.1 ‖x‖ p.2
  let W : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
  have hW : IsOpen W := isOpen_Ioi.prod isOpen_Ioi
  have hF_cd : ContDiffOn ℝ 2 F W := fun ⟨s, ρ⟩ ⟨hs, hρ⟩ ↦
    ((contDiffAt_coneRadialHeatKernel_joint d beta hs hrx hρ).comp (s, ρ)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))).contDiffWithinAt
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hfderiv := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (E := ℝ) (P := ℝ) (G := ℝ)
    (ι := (Subtype.val : Set.Icc a b → ℝ)) (integrable_subtype_weight d hψ_cont a b)
    continuous_subtype_val hW (hF_cd.of_le (by norm_num))
    (fun ρ ↦ ⟨ht, ha.trans_le ρ.2.1⟩)
  have hderiv := hfderiv.hasDerivAt
  have hcongr_lhs : (fun s : ℝ ↦ ∫ ρ : Set.Icc a b,
      ((ρ : ℝ) ^ (d - 1) * ψ (ρ : ℝ)) • F (s, (ρ : ℝ)) ∂(volume.comap Subtype.val)) =
      fun s : ℝ ↦ radialConeHeatFlow d beta ψ s x := by
    funext s
    exact (radialConeHeatFlow_eq_integral_subtype d beta ha hsupp
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ coneRadialHeatKernel d beta s ‖p.1‖ p.2) s
      (fun _ _ ↦ rfl) x).symm
  rw [hcongr_lhs] at hderiv
  refine hderiv.congr_deriv ?_
  have hrhs_eq : (∫ ρ : Set.Icc a b,
      ((ρ : ℝ) ^ (d - 1) * ψ (ρ : ℝ)) • fderiv ℝ (fun s ↦ F (s, (ρ : ℝ))) t
        ∂(volume.comap Subtype.val)) 1 =
      ∫ ρ : Set.Icc a b,
        ((ρ : ℝ) ^ (d - 1) * ψ (ρ : ℝ)) • deriv (fun s ↦ F (s, (ρ : ℝ))) t
          ∂(volume.comap Subtype.val) := by
    rw [ContinuousLinearMap.integral_apply]
    · refine integral_congr_ae (ae_of_all _ fun ρ ↦ ?_)
      simp only [smul_apply, smul_eq_mul, fderiv_apply_one_eq_deriv]
    · have hF1 : ContDiffOn ℝ 1 F W := hF_cd.of_le (by norm_num)
      have hD_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun s ↦ F (s, p.2)) p.1) W :=
        (hF1.fderiv_partial_of_isOpen (m := 0) hW).continuousOn
      have hsub_on : ContinuousOn (fun ρ : Set.Icc a b ↦ fderiv ℝ (fun s ↦ F (s, (ρ : ℝ))) t)
          univ := by
        intro ρ _
        have hpt : ContinuousAt (fun p : ℝ × ℝ ↦ fderiv ℝ (fun s ↦ F (s, p.2)) p.1) (t, (ρ : ℝ)) :=
          hD_cont.continuousAt (hW.mem_nhds ⟨ht, ha.trans_le ρ.2.1⟩)
        have harg : ContinuousAt (fun r : Set.Icc a b ↦ (t, (r : ℝ))) ρ :=
          (continuous_const.prodMk continuous_subtype_val).continuousAt
        exact ContinuousAt.continuousWithinAt (hpt.tendsto.comp harg.tendsto)
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hsub_on
      exact (integrable_subtype_weight d hψ_cont a b).smul_bdd C
        (continuousOn_univ.mp hsub_on).stronglyMeasurable.aestronglyMeasurable
        (ae_of_all _ fun ρ ↦ hC ρ (mem_univ ρ))
  rw [hrhs_eq, integral_subtype_comap measurableSet_Icc
    (fun ρ : ℝ ↦ (ρ ^ (d - 1) * ψ ρ) • deriv (fun s ↦ F (s, ρ)) t),
    integral_Ioi_eq_Icc_of_support d ha hsupp]
  refine setIntegral_congr_fun measurableSet_Icc fun ρ _ ↦ ?_
  dsimp only [F]
  rw [smul_eq_mul]
  ring

/-- Time differentiability of `s ↦ coneEigenModeFlow d beta u ψ s x` at `t > 0` for `x ≠ 0`. -/
theorem hasDerivAt_coneEigenModeFlow (d : ℕ) (beta : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ioi 0)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ coneEigenModeFlow d beta u ψ s x)
      (deriv (fun s : ℝ ↦ coneEigenModeFlow d beta u ψ s x) t) t :=
  ((hasDerivAt_radialConeHeatFlow d beta hψ_cont hψ_supp hψ_sub ht hx).mul_const
    (TauCeti.Manifold.sphereZeroHomogeneousExt u x)).differentiableAt.hasDerivAt

/-- Single-mode heat equation `(1 / 2) * Δ_x coneEigenModeFlow = ∂_t coneEigenModeFlow`
on `(0, ∞) × openConeOfSphere Ω` whenever `u` solves `Δ_{Sⁿ} u = -lam u` and
`beta² = lam + (d - 2)² / 4`. -/
theorem laplacian_coneEigenModeFlow_eq {d n : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)]
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hΩ : IsOpen Ω)
    {lam beta : ℝ} (hbeta_sq : beta ^ 2 = lam + ((d : ℝ) - 2) ^ 2 / 4)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hu_cd : ContMDiffOn (𝓡 n) 𝓘(ℝ) 2 u Ω)
    (hu_eig : ∀ p ∈ Ω, TauCeti.Manifold.laplaceBeltrami (𝓡 n) u p = -lam * u p)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ Ioi 0) {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ TauCeti.Manifold.openConeOfSphere Ω) :
    (1 / 2 : ℝ) * Δ (coneEigenModeFlow d beta u ψ t) x =
      deriv (fun s : ℝ ↦ coneEigenModeFlow d beta u ψ s x) t := by
  have hx0 : x ≠ 0 := fun h0 ↦ TauCeti.Manifold.zero_notMem_openConeOfSphere Ω (h0 ▸ hx)
  obtain ⟨a, b, ha, -, hsupp⟩ := exists_interval_supp_bounds hψ_supp hψ_sub
  let g : EuclideanSpace ℝ (Fin d) → ℝ := TauCeti.Manifold.sphereZeroHomogeneousExt u
  have hderiv_mode :=
    (hasDerivAt_radialConeHeatFlow d beta hψ_cont hψ_supp hψ_sub ht hx0).mul_const (g x)
  have hdt : deriv (fun s : ℝ ↦ coneEigenModeFlow d beta u ψ s x) t =
      (∫ ρ in Ioi (0 : ℝ), ρ ^ (d - 1) *
        deriv (fun s : ℝ ↦ coneRadialHeatKernel d beta s ‖x‖ ρ) t * ψ ρ) * g x :=
    hderiv_mode.deriv
  rw [hdt]
  let F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦
    coneRadialHeatKernel d beta t ‖p.1‖ p.2 * g p.1
  let W : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    TauCeti.Manifold.openConeOfSphere Ω ×ˢ Ioi (0 : ℝ)
  have hW : IsOpen W := (TauCeti.Manifold.isOpen_openConeOfSphere hΩ).prod isOpen_Ioi
  have hker_cd : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      coneRadialHeatKernel d beta t ‖p.1‖ p.2) W :=
    contDiffOn_coneRadialHeatKernel_prod_norm d beta ht
      fun y hy h0 ↦ TauCeti.Manifold.zero_notMem_openConeOfSphere Ω (h0 ▸ hy)
  have hg_cd : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ g p.1) W :=
    (TauCeti.Manifold.contDiffOn_sphereZeroHomogeneousExt hΩ hu_cd).comp contDiff_fst.contDiffOn
      fun _ hp ↦ hp.1
  have hF_cd : ContDiffOn ℝ 2 F W := hker_cd.mul hg_cd
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hΔ_int := TauCeti.laplacian_integral_smul_of_contDiffOn (E := EuclideanSpace ℝ (Fin d))
    (P := ℝ) (G := ℝ) (ι := (Subtype.val : Set.Icc a b → ℝ))
    (integrable_subtype_weight d hψ_cont a b) continuous_subtype_val hW hF_cd
    fun ρ ↦ ⟨hx, ha.trans_le ρ.2.1⟩
  have hmode_eq : coneEigenModeFlow d beta u ψ t =
      fun y ↦ ∫ ρ : Set.Icc a b, ((ρ : ℝ) ^ (d - 1) * ψ (ρ : ℝ)) • F (y, (ρ : ℝ))
        ∂(volume.comap Subtype.val) := by
    funext y
    change radialConeHeatFlow d beta ψ t y * g y = _
    rw [radialConeHeatFlow_eq_integral_subtype d beta ha hsupp
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ coneRadialHeatKernel d beta t ‖p.1‖ p.2) t
      (fun _ _ ↦ rfl) y, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun ρ ↦ ?_)
    dsimp only [F]
    rw [smul_eq_mul, smul_eq_mul]
    ring
  rw [hmode_eq, hΔ_int]
  have hpde_sub : ∀ ρ : Set.Icc a b,
      ((ρ : ℝ) ^ (d - 1) * ψ (ρ : ℝ)) • Δ (fun y ↦ F (y, (ρ : ℝ))) x =
        2 * (((ρ : ℝ) ^ (d - 1) * ψ (ρ : ℝ)) *
          (deriv (fun s ↦ coneRadialHeatKernel d beta s ‖x‖ (ρ : ℝ)) t * g x)) := by
    intro ρ
    have hpde := laplacian_coneRadialHeatKernel_eq hΩ hbeta_sq hu_cd hu_eig ht
      (ha.trans_le ρ.2.1) hx
    rw [smul_eq_mul]
    linear_combination 2 * ((ρ : ℝ) ^ (d - 1) * ψ (ρ : ℝ)) * hpde
  rw [integral_congr_ae (ae_of_all (volume.comap Subtype.val) hpde_sub), integral_const_mul,
    ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul,
    integral_subtype_comap measurableSet_Icc
      (fun ρ : ℝ ↦ (ρ ^ (d - 1) * ψ ρ) *
        (deriv (fun s ↦ coneRadialHeatKernel d beta s ‖x‖ ρ) t * g x)),
    integral_Ioi_eq_Icc_of_support d ha hsupp, ← integral_mul_const]
  refine (setIntegral_congr_fun measurableSet_Icc fun ρ _ ↦ ?_).symm
  ring

end RadialFlow

/-! ### Section 3: Chu–Vandermonde, Weber's Second Exponential Integral, and Chapman–Kolmogorov -/

section WeberAndChapmanKolmogorov

private lemma descFactorial_succ_succ (k m : ℕ) :
    (k + 1).descFactorial (m + 1) =
      k.descFactorial (m + 1) + (m + 1) * k.descFactorial m := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_succ_succ, Nat.factorial_succ]
  ring

private lemma ascPochhammer_eval_add_natCast (j k : ℕ) (x : ℝ) :
    (ascPochhammer ℝ j).eval (x + k) =
      ∑ n ∈ Finset.range (j + 1),
        (j.choose n : ℝ) * (k.descFactorial n : ℝ) *
          (ascPochhammer ℝ (j - n)).eval (x + n) := by
  induction k generalizing j x with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro n _ hn
      rcases n with _ | m
      · exact absurd rfl hn
      · simp
    · simp
  | succ k ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hcomp := congrArg (Polynomial.eval (x + k))
        (ascPochhammer_succ_comp_X_add_one ℝ j)
      simp only [Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_comp,
        Polynomial.eval_X, Polynomial.eval_one] at hcomp
      rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hcomp
      have hshift : x + ((k + 1 : ℕ) : ℝ) = x + k + 1 := by push_cast; ring
      have hshift' : x + 1 + (k : ℝ) = x + k + 1 := by ring
      rw [hshift, hcomp, ih (j + 1) x, ← hshift', ih j (x + 1),
        Finset.sum_range_succ' (fun n ↦ ((j + 1).choose n : ℝ) * (k.descFactorial n : ℝ) *
          (ascPochhammer ℝ (j + 1 - n)).eval (x + n)),
        Finset.sum_range_succ' (fun n ↦ ((j + 1).choose n : ℝ) *
          ((k + 1).descFactorial n : ℝ) * (ascPochhammer ℝ (j + 1 - n)).eval (x + n)),
        Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hchoose_nat : (j + 1) * j.choose m = (m + 1) * (j + 1).choose (m + 1) := by
        by_cases hmj : m ≤ j
        · refine Nat.eq_of_mul_eq_mul_right (by positivity : 0 < m ! * (j - m)!) ?_
          calc ((j + 1) * j.choose m) * (m ! * (j - m)!)
              = (j + 1) * (j.choose m * m ! * (j - m)!) := by ring
            _ = (j + 1) * j ! := by rw [Nat.choose_mul_factorial_mul_factorial hmj]
            _ = (j + 1)! := (Nat.factorial_succ j).symm
            _ = (j + 1).choose (m + 1) * (m + 1)! * ((j + 1) - (m + 1))! :=
                (Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hmj)).symm
            _ = (j + 1).choose (m + 1) * ((m + 1) * m !) * (j - m)! := by
                rw [Nat.factorial_succ m, Nat.succ_sub_succ_eq_sub]
            _ = ((m + 1) * (j + 1).choose (m + 1)) * (m ! * (j - m)!) := by ring
        · have hjm : j < m := Nat.lt_of_not_ge hmj
          simp [Nat.choose_eq_zero_of_lt hjm, Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hjm)]
      have hchoose : ((j : ℝ) + 1) * (j.choose m : ℝ) =
          ((m : ℝ) + 1) * ((j + 1).choose (m + 1) : ℝ) := by exact_mod_cast hchoose_nat
      have hdesc : ((k + 1).descFactorial (m + 1) : ℝ) =
          (k.descFactorial (m + 1) : ℝ) + ((m : ℝ) + 1) * (k.descFactorial m : ℝ) := by
        exact_mod_cast descFactorial_succ_succ k m
      have harg : x + 1 + (m : ℝ) = x + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      have hsub : j + 1 - (m + 1) = j - m := by omega
      rw [hsub, harg, hdesc]
      linear_combination (k.descFactorial m : ℝ) *
        (ascPochhammer ℝ (j - m)).eval (x + ((m + 1 : ℕ) : ℝ)) * hchoose

private lemma gamma_add_nat_div_eq_sum (j k : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.Gamma (j + k + x) /
        ((j ! : ℝ) * (k ! : ℝ) * Real.Gamma (j + x) * Real.Gamma (k + x)) =
      ∑ n ∈ Finset.range (min j k + 1),
        1 / (((j - n)! : ℝ) * ((k - n)! : ℝ) * (n ! : ℝ) * Real.Gamma ((n : ℝ) + x)) := by
  have hΓ_ne : ∀ m : ℕ, Real.Gamma ((m : ℝ) + x) ≠ 0 := fun m ↦
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpoch_jk : Real.Gamma ((j : ℝ) + k + x) / Real.Gamma (k + x) =
      (ascPochhammer ℝ j).eval (x + k) := by
    have h := Real.Gamma_add_nat_div_Gamma_eq (n := j) (x + k) fun m hm ↦ by linarith
    simpa [add_comm, add_left_comm, add_assoc] using h
  have hlhs_eq : Real.Gamma (j + k + x) /
      ((j ! : ℝ) * (k ! : ℝ) * Real.Gamma (j + x) * Real.Gamma (k + x)) =
      (ascPochhammer ℝ j).eval (x + k) / ((j ! : ℝ) * (k ! : ℝ) * Real.Gamma (j + x)) := by
    rw [← hpoch_jk]
    field_simp [hΓ_ne j, hΓ_ne k]
  rw [hlhs_eq, ascPochhammer_eval_add_natCast, Finset.sum_div]
  have hterm : ∀ n ∈ Finset.range (j + 1),
      (j.choose n : ℝ) * (k.descFactorial n : ℝ) * (ascPochhammer ℝ (j - n)).eval (x + n) /
          ((j ! : ℝ) * (k ! : ℝ) * Real.Gamma (j + x)) =
        if n ≤ k then
          1 / (((j - n)! : ℝ) * ((k - n)! : ℝ) * (n ! : ℝ) * Real.Gamma ((n : ℝ) + x))
        else 0 := by
    intro n hn
    have hnj : n ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hpoch_jn : (ascPochhammer ℝ (j - n)).eval (x + n) =
        Real.Gamma (j + x) / Real.Gamma ((n : ℝ) + x) := by
      have h := Real.Gamma_add_nat_div_Gamma_eq (n := j - n) (x + n) fun m hm ↦ by linarith
      have hsum_eq : x + (n : ℝ) + ((j - n : ℕ) : ℝ) = (j : ℝ) + x := by
        rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hnj]; ring
      simpa [hsum_eq, add_comm] using h.symm
    by_cases hnk : n ≤ k
    · simp only [hnk, ↓reduceIte, hpoch_jn]
      have hch : (j.choose n : ℝ) * (n ! : ℝ) * ((j - n)! : ℝ) = (j ! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hnj
      have hdesc : (k.descFactorial n : ℝ) * ((k - n)! : ℝ) = (k ! : ℝ) := by
        exact_mod_cast (mul_comm _ _).trans (Nat.factorial_mul_descFactorial hnk)
      have hch_ne : (j.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hnj).ne'
      have hdesc_ne : (k.descFactorial n : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.descFactorial_pos.mpr hnk).ne'
      have hfac_ne : (j ! : ℝ) ≠ 0 ∧ (k ! : ℝ) ≠ 0 ∧ (n ! : ℝ) ≠ 0 ∧
          ((j - n)! : ℝ) ≠ 0 ∧ ((k - n)! : ℝ) ≠ 0 := by
        refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
      rw [← hch, ← hdesc]
      field_simp [hΓ_ne j, hΓ_ne n, hch_ne, hdesc_ne]
    · simp only [hnk, ↓reduceIte, Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hnk),
        Nat.cast_zero, mul_zero, zero_mul, zero_div]
  rw [Finset.sum_congr rfl hterm]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left j k))) ?_).symm.trans
    (Finset.sum_congr rfl fun n hn ↦ ?_)
  · intro n hn hnot
    rw [Finset.mem_range, Nat.lt_succ_iff] at hn
    rw [Finset.mem_range, Nat.lt_succ_iff, not_le, min_lt_iff] at hnot
    have hkn : ¬ n ≤ k := by omega
    simp [hkn]
  · rw [Finset.mem_range, Nat.lt_succ_iff] at hn
    have hnk : n ≤ k := hn.trans (min_le_right j k)
    simp only [hnk, ↓reduceIte]

private lemma integrableOn_rpow_mul_exp_neg_mul_sq {q p : ℝ} (hq : -1 < q) (hp : 0 < p) :
    IntegrableOn (fun ρ : ℝ ↦ ρ ^ q * Real.exp (-p * ρ ^ 2)) (Ioi 0) := by
  have hint_eq : ∫ ρ in Ioi (0 : ℝ), ρ ^ q * Real.exp (-p * ρ ^ 2) =
      p ^ (-(q + 1) / 2) * (1 / 2) * Real.Gamma ((q + 1) / 2) := by
    simpa [Real.rpow_two] using
      integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := q) (b := p) two_pos hq hp
  have hne : ∫ ρ in Ioi (0 : ℝ), ρ ^ q * Real.exp (-p * ρ ^ 2) ≠ 0 := by
    rw [hint_eq]
    have hΓ := Real.Gamma_pos_of_pos (by linarith : 0 < (q + 1) / 2)
    positivity
  exact MeasureTheory.Integrable.of_integral_ne_zero hne

private lemma hasSum_exp_series (x : ℝ) :
    HasSum (fun r : ℕ ↦ x ^ r / (r ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := ℝ) x)

private lemma lintegral_ofReal_weber_integrand {beta p a b : ℝ} (hbeta : -1 < beta)
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ ρ in Ioi (0 : ℝ),
        ENNReal.ofReal (ρ * Real.exp (-p * ρ ^ 2) *
          Real.besselI beta (a * ρ) * Real.besselI beta (b * ρ)) =
      ENNReal.ofReal (1 / (2 * p) * Real.exp ((a ^ 2 + b ^ 2) / (4 * p)) *
        Real.besselI beta (a * b / (2 * p))) := by
  let f : ℝ → ℝ := fun ρ ↦
    ρ * Real.exp (-p * ρ ^ 2) * Real.besselI beta (a * ρ) * Real.besselI beta (b * ρ)
  let A : ℕ → ℝ → ℝ := fun j ρ ↦
    (a * ρ / 2) ^ (2 * (j : ℝ) + beta) / ((j ! : ℝ) * Real.Gamma (j + beta + 1))
  let B : ℕ → ℝ → ℝ := fun k ρ ↦
    (b * ρ / 2) ^ (2 * (k : ℝ) + beta) / ((k ! : ℝ) * Real.Gamma (k + beta + 1))
  let T : ℕ → ℕ → ℝ → ℝ := fun j k ρ ↦
    ρ * Real.exp (-p * ρ ^ 2) * A j ρ * B k ρ
  have hΓ_pos : ∀ m : ℕ, 0 < Real.Gamma ((m : ℝ) + beta + 1) := fun m ↦
    Real.Gamma_pos_of_pos (by linarith [m.cast_nonneg (α := ℝ)])
  have hA_nn : ∀ j (ρ : ℝ), 0 < ρ → 0 ≤ A j ρ := fun j ρ hρ ↦ by
    have := hΓ_pos j; dsimp only [A]; positivity
  have hB_nn : ∀ k (ρ : ℝ), 0 < ρ → 0 ≤ B k ρ := fun k ρ hρ ↦ by
    have := hΓ_pos k; dsimp only [B]; positivity
  have hprod_sum : ∀ u v : ℕ → ℝ≥0∞,
      (∑' j, u j) * (∑' k, v k) = ∑' jk : ℕ × ℕ, u jk.1 * v jk.2 := fun u v ↦ by
    rw [tsum_prod (f := fun j k ↦ u j * v k)]
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]
  have hf_eq : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal (f ρ) =
      ∑' jk : ℕ × ℕ, ENNReal.ofReal (T jk.1 jk.2 ρ) := by
    intro ρ hρ
    have hρp : 0 < ρ := hρ
    have hsA := Real.hasSum_besselI beta (a * ρ)
    have hsB := Real.hasSum_besselI beta (b * ρ)
    have hA_sum : ENNReal.ofReal (Real.besselI beta (a * ρ)) =
        ∑' j : ℕ, ENNReal.ofReal (A j ρ) := by
      rw [← hsA.tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hA_nn j ρ hρp) hsA.summable
    have hB_sum : ENNReal.ofReal (Real.besselI beta (b * ρ)) =
        ∑' k : ℕ, ENNReal.ofReal (B k ρ) := by
      rw [← hsB.tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hB_nn k ρ hρp) hsB.summable
    have hpre_nn : 0 ≤ ρ * Real.exp (-p * ρ ^ 2) := by positivity
    have hba_nn : 0 ≤ Real.besselI beta (a * ρ) :=
      (Real.besselI_pos hbeta (mul_pos ha hρp)).le
    have hbb_nn : 0 ≤ Real.besselI beta (b * ρ) :=
      (Real.besselI_pos hbeta (mul_pos hb hρp)).le
    dsimp only [f]
    rw [ENNReal.ofReal_mul (mul_nonneg hpre_nn hba_nn), ENNReal.ofReal_mul hpre_nn,
      hA_sum, hB_sum, mul_assoc, hprod_sum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun ⟨j, k⟩ ↦ ?_
    dsimp only [T]
    rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hpre_nn (hA_nn j ρ hρp)),
      ENNReal.ofReal_mul hpre_nn]
  have hT_meas : ∀ jk : ℕ × ℕ,
      AEMeasurable (fun ρ ↦ ENNReal.ofReal (T jk.1 jk.2 ρ)) (volume.restrict (Ioi 0)) := by
    intro ⟨j, k⟩
    refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
    fun_prop
  have hlint_eq : ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (f ρ) =
      ∑' jk : ℕ × ℕ, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (T jk.1 jk.2 ρ) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hf_eq, lintegral_tsum hT_meas]
  let I : ℕ → ℕ → ℝ := fun j k ↦
    ((a / 2) ^ (2 * (j : ℝ) + beta) * (b / 2) ^ (2 * (k : ℝ) + beta) /
      ((j ! : ℝ) * (k ! : ℝ) * Real.Gamma (j + beta + 1) * Real.Gamma (k + beta + 1))) *
      (p ^ (-(j + k + beta + 1)) * (1 / 2) * Real.Gamma (j + k + beta + 1))
  have hT_lint : ∀ j k : ℕ,
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (T j k ρ) = ENNReal.ofReal (I j k) := by
    intro j k
    let c : ℝ := (a / 2) ^ (2 * (j : ℝ) + beta) * (b / 2) ^ (2 * (k : ℝ) + beta) /
      ((j ! : ℝ) * (k ! : ℝ) * Real.Gamma (j + beta + 1) * Real.Gamma (k + beta + 1))
    let q : ℝ := 2 * (j + k + beta) + 1
    have hq : -1 < q := by linarith [j.cast_nonneg (α := ℝ), k.cast_nonneg (α := ℝ)]
    have hT_eq_on : EqOn (T j k) (fun ρ ↦ c * (ρ ^ q * Real.exp (-p * ρ ^ 2))) (Ioi 0) := by
      intro ρ hρ
      have hρp : 0 < ρ := hρ
      dsimp only [T, A, B]
      have ha_eq : (a * ρ / 2) ^ (2 * (j : ℝ) + beta) =
          (a / 2) ^ (2 * (j : ℝ) + beta) * ρ ^ (2 * (j : ℝ) + beta) := by
        rw [show a * ρ / 2 = (a / 2) * ρ by ring]
        exact Real.mul_rpow (by positivity) hρp.le
      have hb_eq : (b * ρ / 2) ^ (2 * (k : ℝ) + beta) =
          (b / 2) ^ (2 * (k : ℝ) + beta) * ρ ^ (2 * (k : ℝ) + beta) := by
        rw [show b * ρ / 2 = (b / 2) * ρ by ring]
        exact Real.mul_rpow (by positivity) hρp.le
      have hpow_eq : ρ * ρ ^ (2 * (j : ℝ) + beta) * ρ ^ (2 * (k : ℝ) + beta) = ρ ^ q := by
        nth_rw 1 [← Real.rpow_one ρ]
        rw [← Real.rpow_add hρp, ← Real.rpow_add hρp]
        congr 1; dsimp only [q]; ring
      rw [ha_eq, hb_eq]
      calc ρ * Real.exp (-p * ρ ^ 2) *
              ((a / 2) ^ (2 * (j : ℝ) + beta) * ρ ^ (2 * (j : ℝ) + beta) /
                ((j ! : ℝ) * Real.Gamma (j + beta + 1))) *
              ((b / 2) ^ (2 * (k : ℝ) + beta) * ρ ^ (2 * (k : ℝ) + beta) /
                ((k ! : ℝ) * Real.Gamma (k + beta + 1)))
          = c * (ρ * ρ ^ (2 * (j : ℝ) + beta) * ρ ^ (2 * (k : ℝ) + beta) *
              Real.exp (-p * ρ ^ 2)) := by dsimp only [c]; ring
        _ = c * (ρ ^ q * Real.exp (-p * ρ ^ 2)) := by rw [hpow_eq]
    have hT_int : IntegrableOn (T j k) (Ioi 0) :=
      IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_mul_sq hq hp).const_mul c)
        (fun ρ hρ ↦ (hT_eq_on hρ).symm) measurableSet_Ioi
    have hT_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] T j k := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have hρp : 0 < ρ := hρ
      dsimp only [T]
      exact mul_nonneg (mul_nonneg (by positivity) (hA_nn j ρ hρp)) (hB_nn k ρ hρp)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hT_int hT_nn,
      setIntegral_congr_fun measurableSet_Ioi hT_eq_on, integral_const_mul]
    have hgam : ∫ ρ in Ioi (0 : ℝ), ρ ^ q * Real.exp (-p * ρ ^ 2) =
        p ^ (-(j + k + beta + 1)) * (1 / 2) * Real.Gamma (j + k + beta + 1) := by
      have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := q) (b := p) two_pos hq hp
      simp only [Real.rpow_two] at h
      have hq_exp : -(q + 1) / 2 = -((j : ℝ) + k + beta + 1) := by dsimp only [q]; ring
      have hq_gam : (q + 1) / 2 = (j : ℝ) + k + beta + 1 := by dsimp only [q]; ring
      rw [h, hq_exp, hq_gam]
    rw [hgam]
  let W : ℕ → ℕ → ℕ → ℝ := fun r s n ↦
    1 / (2 * p) * ((a ^ 2 / (4 * p)) ^ r / (r ! : ℝ)) *
      ((b ^ 2 / (4 * p)) ^ s / (s ! : ℝ)) *
      ((a * b / (4 * p)) ^ (2 * (n : ℝ) + beta) / ((n ! : ℝ) * Real.Gamma (n + beta + 1)))
  have hI_eq_sum : ∀ j k : ℕ, ENNReal.ofReal (I j k) =
      ∑ n ∈ Finset.range (min j k + 1), ENNReal.ofReal (W (j - n) (k - n) n) := by
    intro j k
    have hI_val : I j k = ∑ n ∈ Finset.range (min j k + 1), W (j - n) (k - n) n := by
      have hcv := gamma_add_nat_div_eq_sum j k (by linarith : 0 < beta + 1)
      simp only [← add_assoc] at hcv
      have hI_fac : I j k =
          (1 / (2 * p) * (a ^ 2 / (4 * p)) ^ j * (b ^ 2 / (4 * p)) ^ k *
            (a * b / (4 * p)) ^ beta) *
          (Real.Gamma (j + k + beta + 1) /
            ((j ! : ℝ) * (k ! : ℝ) * Real.Gamma (j + beta + 1) * Real.Gamma (k + beta + 1))) := by
        dsimp only [I]
        have ha2 : (a / 2) ^ (2 * (j : ℝ) + beta) = (a ^ 2 / 4) ^ j * (a / 2) ^ beta := by
          rw [Real.rpow_add (by positivity), show 2 * (j : ℝ) = ((2 * j : ℕ) : ℝ) by
            push_cast; ring, Real.rpow_natCast, pow_mul]
          congr 1; ring
        have hb2 : (b / 2) ^ (2 * (k : ℝ) + beta) = (b ^ 2 / 4) ^ k * (b / 2) ^ beta := by
          rw [Real.rpow_add (by positivity), show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by
            push_cast; ring, Real.rpow_natCast, pow_mul]
          congr 1; ring
        have hp_pow : p ^ (-((j : ℝ) + k + beta + 1)) =
            p⁻¹ * (p ^ j)⁻¹ * (p ^ k)⁻¹ * p ^ (-beta) := by
          rw [show -((j : ℝ) + k + beta + 1) = (-1 : ℝ) + (-(j : ℝ)) + (-(k : ℝ)) + (-beta) by
            ring, Real.rpow_add hp, Real.rpow_add hp, Real.rpow_add hp, Real.rpow_neg_one,
            Real.rpow_neg hp.le, Real.rpow_neg hp.le, Real.rpow_natCast, Real.rpow_natCast]
        have hab_pow : (a / 2) ^ beta * (b / 2) ^ beta * p ^ (-beta) =
            (a * b / (4 * p)) ^ beta := by
          rw [← Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg hp.le,
            ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hp.le]
          congr 1; ring
        have ha_p : (a ^ 2 / 4) ^ j * (p ^ j)⁻¹ = (a ^ 2 / (4 * p)) ^ j := by
          rw [← inv_pow, ← mul_pow]; congr 1; ring
        have hb_p : (b ^ 2 / 4) ^ k * (p ^ k)⁻¹ = (b ^ 2 / (4 * p)) ^ k := by
          rw [← inv_pow, ← mul_pow]; congr 1; ring
        rw [ha2, hb2, hp_pow, ← hab_pow, ← ha_p, ← hb_p]
        ring
      rw [hI_fac, hcv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_le : n ≤ min j k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hnj : n ≤ j := hn_le.trans (min_le_left j k)
      have hnk : n ≤ k := hn_le.trans (min_le_right j k)
      have ha_split : (a ^ 2 / (4 * p)) ^ j =
          (a ^ 2 / (4 * p)) ^ (j - n) * (a ^ 2 / (4 * p)) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hnj]
      have hb_split : (b ^ 2 / (4 * p)) ^ k =
          (b ^ 2 / (4 * p)) ^ (k - n) * (b ^ 2 / (4 * p)) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hnk]
      have hab_n : (a ^ 2 / (4 * p)) ^ n * (b ^ 2 / (4 * p)) ^ n * (a * b / (4 * p)) ^ beta =
          (a * b / (4 * p)) ^ (2 * (n : ℝ) + beta) := by
        rw [← mul_pow, show (a ^ 2 / (4 * p)) * (b ^ 2 / (4 * p)) = (a * b / (4 * p)) ^ 2 by
          ring, ← pow_mul, ← Real.rpow_natCast (a * b / (4 * p)) (2 * n),
          ← Real.rpow_add (by positivity)]
        congr 1; push_cast; ring
      rw [ha_split, hb_split]
      dsimp only [W]
      rw [← hab_n]
      ring
    rw [hI_val]
    have hW_nn : ∀ n, 0 ≤ W (j - n) (k - n) n := fun n ↦ by
      have := hΓ_pos n; dsimp only [W]; positivity
    exact ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hW_nn n
  let g : ℕ × ℕ × ℕ → ℕ × ℕ := fun t ↦ (t.1 + t.2.2, t.2.1 + t.2.2)
  have hfiber : ∀ jk : ℕ × ℕ,
      (∑' x : g ⁻¹' {jk}, ENNReal.ofReal (W x.1.1 x.1.2.1 x.1.2.2)) =
        ENNReal.ofReal (I jk.1 jk.2) := by
    intro ⟨j, k⟩
    rw [hI_eq_sum j k]
    let e : ↥(Finset.range (min j k + 1)) ≃ ↥(g ⁻¹' {(j, k)}) :=
      { toFun := fun ⟨n, hn⟩ ↦ ⟨(j - n, k - n, n), by
          have hn' : n ≤ min j k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          simp only [mem_preimage, mem_singleton_iff, g, Prod.mk.injEq]
          exact ⟨Nat.sub_add_cancel (hn'.trans (min_le_left j k)),
            Nat.sub_add_cancel (hn'.trans (min_le_right j k))⟩⟩
        invFun := fun ⟨⟨r, s, n⟩, hr⟩ ↦ ⟨n, by
          simp only [mem_preimage, mem_singleton_iff, g, Prod.mk.injEq] at hr
          rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff]
          omega⟩
        left_inv := fun ⟨n, _⟩ ↦ rfl
        right_inv := fun ⟨⟨r, s, n⟩, hr⟩ ↦ by
          simp only [mem_preimage, mem_singleton_iff, g, Prod.mk.injEq] at hr
          apply Subtype.ext
          ext <;> simp <;> omega }
    rw [← e.tsum_eq, tsum_fintype, Finset.univ_eq_attach]
    dsimp only [e]
    exact Finset.sum_attach (Finset.range (min j k + 1))
      fun n ↦ ENNReal.ofReal (W (j - n) (k - n) n)
  have htriple : (∑' t : ℕ × ℕ × ℕ, ENNReal.ofReal (W t.1 t.2.1 t.2.2)) =
      ENNReal.ofReal (1 / (2 * p) * Real.exp ((a ^ 2 + b ^ 2) / (4 * p)) *
        Real.besselI beta (a * b / (2 * p))) := by
    let U : ℕ → ℝ := fun r ↦ (a ^ 2 / (4 * p)) ^ r / (r ! : ℝ)
    let V : ℕ → ℝ := fun s ↦ (b ^ 2 / (4 * p)) ^ s / (s ! : ℝ)
    let Z : ℕ → ℝ := fun n ↦
      (a * b / (4 * p)) ^ (2 * (n : ℝ) + beta) / ((n ! : ℝ) * Real.Gamma (n + beta + 1))
    have hU_nn : ∀ r, 0 ≤ U r := fun r ↦ by dsimp only [U]; positivity
    have hV_nn : ∀ s, 0 ≤ V s := fun s ↦ by dsimp only [V]; positivity
    have hZ_nn : ∀ n, 0 ≤ Z n := fun n ↦ by
      have := hΓ_pos n; dsimp only [Z]; positivity
    have hW_split : (fun t : ℕ × ℕ × ℕ ↦ ENNReal.ofReal (W t.1 t.2.1 t.2.2)) =
        fun t : ℕ × ℕ × ℕ ↦ ENNReal.ofReal (1 / (2 * p)) *
          (ENNReal.ofReal (U t.1) * (ENNReal.ofReal (V t.2.1) * ENNReal.ofReal (Z t.2.2))) := by
      ext ⟨r, s, n⟩
      dsimp only [W]
      rw [← ENNReal.ofReal_mul (hV_nn s), ← ENNReal.ofReal_mul (hU_nn r),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [U, V, Z]; ring
    have hU_hasSum : HasSum U (Real.exp (a ^ 2 / (4 * p))) :=
      hasSum_exp_series (a ^ 2 / (4 * p))
    have hV_hasSum : HasSum V (Real.exp (b ^ 2 / (4 * p))) :=
      hasSum_exp_series (b ^ 2 / (4 * p))
    have hZ_hasSum : HasSum Z (Real.besselI beta (a * b / (2 * p))) := by
      convert Real.hasSum_besselI beta (a * b / (2 * p)) using 2 with n
      dsimp only [Z]
      rw [show a * b / (2 * p) / 2 = a * b / (4 * p) by ring]
    have hU_sum : (∑' r : ℕ, ENNReal.ofReal (U r)) =
        ENNReal.ofReal (Real.exp (a ^ 2 / (4 * p))) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hU_nn hU_hasSum.summable, hU_hasSum.tsum_eq]
    have hV_sum : (∑' s : ℕ, ENNReal.ofReal (V s)) =
        ENNReal.ofReal (Real.exp (b ^ 2 / (4 * p))) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hV_nn hV_hasSum.summable, hV_hasSum.tsum_eq]
    have hZ_sum : (∑' n : ℕ, ENNReal.ofReal (Z n)) =
        ENNReal.ofReal (Real.besselI beta (a * b / (2 * p))) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hZ_nn hZ_hasSum.summable, hZ_hasSum.tsum_eq]
    have hVZ : ∑' sn : ℕ × ℕ, ENNReal.ofReal (V sn.1) * ENNReal.ofReal (Z sn.2) =
        (∑' s : ℕ, ENNReal.ofReal (V s)) * (∑' n : ℕ, ENNReal.ofReal (Z n)) :=
      (hprod_sum (fun s ↦ ENNReal.ofReal (V s)) (fun n ↦ ENNReal.ofReal (Z n))).symm
    have hUVZ : ∑' t : ℕ × ℕ × ℕ,
        ENNReal.ofReal (U t.1) * (ENNReal.ofReal (V t.2.1) * ENNReal.ofReal (Z t.2.2)) =
        (∑' r : ℕ, ENNReal.ofReal (U r)) *
          ((∑' s : ℕ, ENNReal.ofReal (V s)) * (∑' n : ℕ, ENNReal.ofReal (Z n))) := by
      rw [tsum_prod' (f := fun t : ℕ × ℕ × ℕ ↦
        ENNReal.ofReal (U t.1) * (ENNReal.ofReal (V t.2.1) * ENNReal.ofReal (Z t.2.2)))]
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right, hVZ]
    rw [hW_split, ENNReal.tsum_mul_left, hUVZ, hU_sum, hV_sum, hZ_sum,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity), ← mul_assoc (Real.exp _), ← Real.exp_add]
    rw [show a ^ 2 / (4 * p) + b ^ 2 / (4 * p) = (a ^ 2 + b ^ 2) / (4 * p) by ring, ← mul_assoc]
  rw [hlint_eq]
  simp_rw [hT_lint _ _]
  rw [← tsum_congr hfiber,
    tsum_fiberwise (fun t : ℕ × ℕ × ℕ ↦ ENNReal.ofReal (W t.1 t.2.1 t.2.2)) g, htriple]

/-- Integrability on `(0, ∞)` for Weber's second exponential integral when `-1 < beta` and
`0 < p, a, b`. -/
theorem integrableOn_exp_neg_mul_besselI_mul_besselI {beta p a b : ℝ} (hbeta : -1 < beta)
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun ρ : ℝ ↦
      ρ * Real.exp (-p * ρ ^ 2) * Real.besselI beta (a * ρ) * Real.besselI beta (b * ρ))
      (Ioi 0) := by
  have hcont : ContinuousOn (fun ρ : ℝ ↦
      ρ * Real.exp (-p * ρ ^ 2) * Real.besselI beta (a * ρ) * Real.besselI beta (b * ρ))
      (Ioi 0) := by
    have hpre : ContinuousOn (fun ρ : ℝ ↦ ρ * Real.exp (-p * ρ ^ 2)) (Ioi 0) :=
      continuousOn_id.mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (continuousOn_pow 2)))
    have hba : ContinuousOn (fun ρ : ℝ ↦ Real.besselI beta (a * ρ)) (Ioi 0) := fun ρ hρ ↦
      ((contDiffAt_besselI_pos beta (mul_pos ha hρ) (m := 0)).continuousAt.comp
        (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    have hbb : ContinuousOn (fun ρ : ℝ ↦ Real.besselI beta (b * ρ)) (Ioi 0) := fun ρ hρ ↦
      ((contDiffAt_besselI_pos beta (mul_pos hb hρ) (m := 0)).continuousAt.comp
        (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    exact (hpre.mul hba).mul hbb
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun ρ : ℝ ↦
      ρ * Real.exp (-p * ρ ^ 2) * Real.besselI beta (a * ρ) * Real.besselI beta (b * ρ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hρp : 0 < ρ := hρ
    exact mul_nonneg
      (mul_nonneg (by positivity) (Real.besselI_pos hbeta (mul_pos ha hρp)).le)
      (Real.besselI_pos hbeta (mul_pos hb hρp)).le
  have hfin : HasFiniteIntegral (fun ρ : ℝ ↦
      ρ * Real.exp (-p * ρ ^ 2) * Real.besselI beta (a * ρ) * Real.besselI beta (b * ρ))
      (volume.restrict (Ioi 0)) := by
    rw [hasFiniteIntegral_iff_ofReal hnn, lintegral_ofReal_weber_integrand hbeta hp ha hb]
    exact ENNReal.ofReal_lt_top
  exact ⟨hcont.aestronglyMeasurable measurableSet_Ioi, hfin⟩

/-- **Weber's second exponential integral**: for `-1 < beta` and `0 < p, a, b`,
`∫_{0}^{∞} ρ e^{-p ρ²} I_beta(a ρ) I_beta(b ρ) dρ` equals
`(2 p)⁻¹ exp((a² + b²) / (4 p)) I_beta(a b / (2 p))`. -/
theorem integral_exp_neg_mul_besselI_mul_besselI {beta p a b : ℝ} (hbeta : -1 < beta)
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) :
    ∫ ρ in Ioi (0 : ℝ), ρ * Real.exp (-p * ρ ^ 2) *
        Real.besselI beta (a * ρ) * Real.besselI beta (b * ρ) =
      1 / (2 * p) * Real.exp ((a ^ 2 + b ^ 2) / (4 * p)) *
        Real.besselI beta (a * b / (2 * p)) := by
  have hint := integrableOn_exp_neg_mul_besselI_mul_besselI hbeta hp ha hb
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun ρ : ℝ ↦
      ρ * Real.exp (-p * ρ ^ 2) * Real.besselI beta (a * ρ) * Real.besselI beta (b * ρ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hρp : 0 < ρ := hρ
    exact mul_nonneg
      (mul_nonneg (by positivity) (Real.besselI_pos hbeta (mul_pos ha hρp)).le)
      (Real.besselI_pos hbeta (mul_pos hb hρp)).le
  have hof : ENNReal.ofReal (∫ ρ in Ioi (0 : ℝ), ρ * Real.exp (-p * ρ ^ 2) *
        Real.besselI beta (a * ρ) * Real.besselI beta (b * ρ)) =
      ENNReal.ofReal (1 / (2 * p) * Real.exp ((a ^ 2 + b ^ 2) / (4 * p)) *
        Real.besselI beta (a * b / (2 * p))) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
      lintegral_ofReal_weber_integrand hbeta hp ha hb]
  have hlhs_nn : 0 ≤ ∫ ρ in Ioi (0 : ℝ), ρ * Real.exp (-p * ρ ^ 2) *
      Real.besselI beta (a * ρ) * Real.besselI beta (b * ρ) :=
    integral_nonneg_of_ae hnn
  have hrhs_nn : 0 ≤ 1 / (2 * p) * Real.exp ((a ^ 2 + b ^ 2) / (4 * p)) *
      Real.besselI beta (a * b / (2 * p)) :=
    mul_nonneg (by positivity) (Real.besselI_pos hbeta (by positivity)).le
  have hto := congrArg ENNReal.toReal hof
  rwa [ENNReal.toReal_ofReal hlhs_nn, ENNReal.toReal_ofReal hrhs_nn] at hto

private lemma radial_coneRadialHeatKernel_mul_eq {d : ℕ} (hd : 1 ≤ d) (beta : ℝ)
    {s t r₁ r₂ : ℝ} (hs : 0 < s) (ht : 0 < t) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    EqOn (fun ρ : ℝ ↦
        ρ ^ (d - 1) * coneRadialHeatKernel d beta s r₁ ρ *
          coneRadialHeatKernel d beta t ρ r₂)
      (fun ρ : ℝ ↦
        ((1 / s) * (1 / t) * Real.exp (-r₁ ^ 2 / (2 * s) - r₂ ^ 2 / (2 * t)) *
          (r₁ * r₂) ^ (1 - (d : ℝ) / 2)) *
          (ρ * Real.exp (-(1 / (2 * s) + 1 / (2 * t)) * ρ ^ 2) *
            Real.besselI beta ((r₁ / s) * ρ) * Real.besselI beta ((r₂ / t) * ρ)))
      (Ioi 0) := by
  intro ρ hρ
  have hρp : 0 < ρ := hρ
  dsimp only
  rw [coneRadialHeatKernel_of_pos d beta hs hr₁ hρp,
    coneRadialHeatKernel_of_pos d beta ht hρp hr₂,
    Real.mul_rpow hr₁.le hρp.le, Real.mul_rpow hρp.le hr₂.le,
    ← Real.rpow_natCast ρ (d - 1), Nat.cast_sub hd, Nat.cast_one]
  have hρ_pow : ρ ^ ((d : ℝ) - 1) * ρ ^ (1 - (d : ℝ) / 2) * ρ ^ (1 - (d : ℝ) / 2) = ρ := by
    rw [← Real.rpow_add hρp, ← Real.rpow_add hρp,
      show (d : ℝ) - 1 + (1 - (d : ℝ) / 2) + (1 - (d : ℝ) / 2) = 1 by ring, Real.rpow_one]
  have hr_pow : r₁ ^ (1 - (d : ℝ) / 2) * r₂ ^ (1 - (d : ℝ) / 2) =
      (r₁ * r₂) ^ (1 - (d : ℝ) / 2) :=
    (Real.mul_rpow hr₁.le hr₂.le).symm
  have hexp_eq : Real.exp (-(r₁ ^ 2 + ρ ^ 2) / (2 * s)) *
      Real.exp (-(ρ ^ 2 + r₂ ^ 2) / (2 * t)) =
      Real.exp (-r₁ ^ 2 / (2 * s) - r₂ ^ 2 / (2 * t)) *
        Real.exp (-(1 / (2 * s) + 1 / (2 * t)) * ρ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hb1 : Real.besselI beta (r₁ * ρ / s) = Real.besselI beta (r₁ / s * ρ) := by
    congr 1; ring
  have hb2 : Real.besselI beta (ρ * r₂ / t) = Real.besselI beta (r₂ / t * ρ) := by
    congr 1; ring
  rw [hb1, hb2]
  calc ρ ^ ((d : ℝ) - 1) *
          (1 / s * Real.exp (-(r₁ ^ 2 + ρ ^ 2) / (2 * s)) *
            (r₁ ^ (1 - (d : ℝ) / 2) * ρ ^ (1 - (d : ℝ) / 2)) *
            Real.besselI beta (r₁ / s * ρ)) *
          (1 / t * Real.exp (-(ρ ^ 2 + r₂ ^ 2) / (2 * t)) *
            (ρ ^ (1 - (d : ℝ) / 2) * r₂ ^ (1 - (d : ℝ) / 2)) *
            Real.besselI beta (r₂ / t * ρ))
      = (1 / s) * (1 / t) *
          (Real.exp (-(r₁ ^ 2 + ρ ^ 2) / (2 * s)) * Real.exp (-(ρ ^ 2 + r₂ ^ 2) / (2 * t))) *
          (r₁ ^ (1 - (d : ℝ) / 2) * r₂ ^ (1 - (d : ℝ) / 2)) *
          ((ρ ^ ((d : ℝ) - 1) * ρ ^ (1 - (d : ℝ) / 2) * ρ ^ (1 - (d : ℝ) / 2)) *
            Real.besselI beta (r₁ / s * ρ) * Real.besselI beta (r₂ / t * ρ)) := by ring
    _ = ((1 / s) * (1 / t) * Real.exp (-r₁ ^ 2 / (2 * s) - r₂ ^ 2 / (2 * t)) *
          (r₁ * r₂) ^ (1 - (d : ℝ) / 2)) *
          (ρ * Real.exp (-(1 / (2 * s) + 1 / (2 * t)) * ρ ^ 2) *
            Real.besselI beta (r₁ / s * ρ) * Real.besselI beta (r₂ / t * ρ)) := by
        rw [hexp_eq, hr_pow, hρ_pow]; ring

/-- Integrability of the radial Chapman–Kolmogorov product on `(0, ∞)` for `1 ≤ d`,
`-1 < beta`, `0 < s`, and `0 < t`. -/
theorem integrableOn_coneRadialHeatKernel_mul {d : ℕ} (hd : 1 ≤ d) {beta : ℝ}
    (hbeta : -1 < beta) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (r₁ r₂ : ℝ) :
    IntegrableOn (fun ρ : ℝ ↦
      ρ ^ (d - 1) * coneRadialHeatKernel d beta s r₁ ρ * coneRadialHeatKernel d beta t ρ r₂)
      (Ioi 0) := by
  by_cases hr₁ : 0 < r₁
  · by_cases hr₂ : 0 < r₂
    · have hp : 0 < 1 / (2 * s) + 1 / (2 * t) := by positivity
      have hint := (integrableOn_exp_neg_mul_besselI_mul_besselI hbeta hp
        (div_pos hr₁ hs) (div_pos hr₂ ht)).const_mul
        ((1 / s) * (1 / t) * Real.exp (-r₁ ^ 2 / (2 * s) - r₂ ^ 2 / (2 * t)) *
          (r₁ * r₂) ^ (1 - (d : ℝ) / 2))
      exact IntegrableOn.congr_fun hint
        (radial_coneRadialHeatKernel_mul_eq hd beta hs ht hr₁ hr₂).symm measurableSet_Ioi
    · have h0 : (fun ρ : ℝ ↦ ρ ^ (d - 1) * coneRadialHeatKernel d beta s r₁ ρ *
          coneRadialHeatKernel d beta t ρ r₂) = 0 := by
        ext ρ; simp [coneRadialHeatKernel_of_nonpos_right d beta t ρ (not_lt.mp hr₂)]
      rw [h0]; exact integrableOn_zero
  · have h0 : (fun ρ : ℝ ↦ ρ ^ (d - 1) * coneRadialHeatKernel d beta s r₁ ρ *
        coneRadialHeatKernel d beta t ρ r₂) = 0 := by
      ext ρ; simp [coneRadialHeatKernel_of_nonpos_left d beta s (not_lt.mp hr₁) ρ]
    rw [h0]; exact integrableOn_zero

/-- **Radial Hankel–Weber Chapman–Kolmogorov semigroup identity**: for `1 ≤ d`, `-1 < beta`,
`0 < s`, `0 < t`, and `r₁, r₂ : ℝ`,
`∫_{0}^{∞} ρ^{d-1} k_β(s, r₁, ρ) k_β(t, ρ, r₂) dρ = k_β(s + t, r₁, r₂)`. -/
theorem integral_coneRadialHeatKernel_mul {d : ℕ} (hd : 1 ≤ d) {beta : ℝ}
    (hbeta : -1 < beta) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (r₁ r₂ : ℝ) :
    ∫ ρ in Ioi (0 : ℝ),
        ρ ^ (d - 1) * coneRadialHeatKernel d beta s r₁ ρ * coneRadialHeatKernel d beta t ρ r₂ =
      coneRadialHeatKernel d beta (s + t) r₁ r₂ := by
  by_cases hr₁ : 0 < r₁
  · by_cases hr₂ : 0 < r₂
    · have hst : 0 < s + t := add_pos hs ht
      have hp : 0 < 1 / (2 * s) + 1 / (2 * t) := by positivity
      rw [setIntegral_congr_fun measurableSet_Ioi
          (radial_coneRadialHeatKernel_mul_eq hd beta hs ht hr₁ hr₂),
        integral_const_mul,
        integral_exp_neg_mul_besselI_mul_besselI hbeta hp (div_pos hr₁ hs) (div_pos hr₂ ht),
        coneRadialHeatKernel_of_pos d beta hst hr₁ hr₂]
      have h2p : 2 * (1 / (2 * s) + 1 / (2 * t)) = (s + t) / (s * t) := by
        field_simp [hs.ne', ht.ne']; ring
      have hpre : (1 / s) * (1 / t) * (1 / (2 * (1 / (2 * s) + 1 / (2 * t)))) = 1 / (s + t) := by
        rw [h2p]; field_simp [hs.ne', ht.ne', hst.ne']
      have harg : (r₁ / s) * (r₂ / t) / (2 * (1 / (2 * s) + 1 / (2 * t))) = r₁ * r₂ / (s + t) := by
        rw [h2p]; field_simp [hs.ne', ht.ne', hst.ne']
      have hexp_arg : -r₁ ^ 2 / (2 * s) - r₂ ^ 2 / (2 * t) +
          ((r₁ / s) ^ 2 + (r₂ / t) ^ 2) / (4 * (1 / (2 * s) + 1 / (2 * t))) =
          -(r₁ ^ 2 + r₂ ^ 2) / (2 * (s + t)) := by
        rw [show 4 * (1 / (2 * s) + 1 / (2 * t)) = 2 * (2 * (1 / (2 * s) + 1 / (2 * t))) by ring,
          h2p]
        field_simp [hs.ne', ht.ne', hst.ne']
        ring
      calc 1 / s * (1 / t) * Real.exp (-r₁ ^ 2 / (2 * s) - r₂ ^ 2 / (2 * t)) *
              (r₁ * r₂) ^ (1 - (d : ℝ) / 2) *
              (1 / (2 * (1 / (2 * s) + 1 / (2 * t))) *
                Real.exp (((r₁ / s) ^ 2 + (r₂ / t) ^ 2) / (4 * (1 / (2 * s) + 1 / (2 * t)))) *
                Real.besselI beta (r₁ / s * (r₂ / t) / (2 * (1 / (2 * s) + 1 / (2 * t)))))
          = (1 / s * (1 / t) * (1 / (2 * (1 / (2 * s) + 1 / (2 * t))))) *
              (Real.exp (-r₁ ^ 2 / (2 * s) - r₂ ^ 2 / (2 * t)) *
                Real.exp (((r₁ / s) ^ 2 + (r₂ / t) ^ 2) / (4 * (1 / (2 * s) + 1 / (2 * t))))) *
              (r₁ * r₂) ^ (1 - (d : ℝ) / 2) *
              Real.besselI beta (r₁ / s * (r₂ / t) / (2 * (1 / (2 * s) + 1 / (2 * t)))) := by ring
        _ = 1 / (s + t) * Real.exp (-(r₁ ^ 2 + r₂ ^ 2) / (2 * (s + t))) *
              (r₁ * r₂) ^ (1 - (d : ℝ) / 2) * Real.besselI beta (r₁ * r₂ / (s + t)) := by
            rw [hpre, ← Real.exp_add, hexp_arg, harg]
    · have hr₂' : r₂ ≤ 0 := not_lt.mp hr₂
      simp [coneRadialHeatKernel_of_nonpos_right, hr₂']
  · have hr₁' : r₁ ≤ 0 := not_lt.mp hr₁
    simp [coneRadialHeatKernel_of_nonpos_left, hr₁']

end WeberAndChapmanKolmogorov

end ProbabilityTheory

end
