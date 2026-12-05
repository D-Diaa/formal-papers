/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FreeLaplacian.Basic
public import PaperLib.Analysis.Sobolev.BesselKernel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Analysis.WholeSpaceSchrodinger.H2Graph
public import PaperLib.Probability.ParabolicSPDE.BesselCalculus

import PaperLib.Analysis.NonlinearParabolicRegularity.HeatResolventKernel
import PaperLib.Analysis.Sobolev.AdamsBessel
import PaperLib.Analysis.Sobolev.BesselKernelBounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convolution.Young

/-!
# Screened Poisson Fundamental Solution and Bessel Potential Resolvent

This module develops the radial screened Poisson (Yukawa / modified Helmholtz) fundamental
solution `R_{d,κ}(r) = (2π)^{-d/2} (κ / r)^{d/2 - 1} K_{d/2 - 1}(κ r)` and the associated
spatial kernel `G_{d,κ}^{SP}(x) = R_{d,κ}(‖x‖)` on any finite-dimensional real inner product space
`E` of dimension `d = Module.finrank ℝ E`. All theorems are proved `sorry`-free under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Analysis.PDE.screenedPoissonRadial`: the radial screened Poisson fundamental
  solution `R_{d,κ}(r)` defined via Macdonald's modified Bessel function `Real.besselK`.
* `PaperLib.Analysis.PDE.screenedPoissonKernel`: the spatial screened Poisson kernel
  `G_{d,κ}^{SP}(x) = R_{d,κ}(‖x‖)` on `E`.

## Main results

* `PaperLib.Analysis.PDE.screenedPoissonRadial_of_nonpos`,
  `PaperLib.Analysis.PDE.screenedPoissonRadial_of_pos`,
  `PaperLib.Analysis.PDE.screenedPoissonRadial_pos`,
  `PaperLib.Analysis.PDE.screenedPoissonKernel_pos`,
  `PaperLib.Analysis.PDE.contDiffOn_screenedPoissonRadial_Ioi`,
  `PaperLib.Analysis.PDE.contDiffOn_screenedPoissonKernel_compl_zero`:
  totalization, strict positivity, and `C^∞` smoothness away from the origin.
* `PaperLib.Analysis.PDE.hasDerivAt_besselK_order_lower`,
  `PaperLib.Analysis.PDE.hasDerivAt_screenedPoissonRadial`,
  `PaperLib.Analysis.PDE.deriv_screenedPoissonRadial`,
  `PaperLib.Analysis.PDE.deriv_screenedPoissonRadial_neg`,
  `PaperLib.Analysis.PDE.strictAntiOn_screenedPoissonRadial_Ioi`:
  order-lowering derivative of `K_μ`, exact radial derivative, and strict radial decrease.
* `PaperLib.Analysis.PDE.deriv_deriv_screenedPoissonRadial_add_eq`,
  `PaperLib.Analysis.PDE.neg_deriv_log_abs_deriv_screenedPoissonRadial_eq`,
  `PaperLib.Analysis.PDE.neg_deriv_log_abs_deriv_screenedPoissonRadial_eq_ratio`,
  `PaperLib.Analysis.PDE.div_lt_neg_deriv_log_abs_deriv_screenedPoissonRadial`:
  radial modified Helmholtz differential equation and strict logarithmic-derivative lower bound
  `-(d/dr) log |R_{d,κ}'(r)| > (d - 1) / r`.
* `PaperLib.Analysis.PDE.tendsto_mul_exp_mul_screenedPoissonRadial`,
  `PaperLib.Analysis.PDE.exists_screenedPoissonRadial_le_of_inv_le`,
  `PaperLib.Analysis.PDE.exists_screenedPoissonRadial_le_of_le`,
  `PaperLib.Analysis.PDE.tendsto_exp_mul_screenedPoissonRadial_atTop`,
  `PaperLib.Analysis.PDE.tendsto_screenedPoissonRadial_atTop`:
  large-argument asymptotic, quantitative exponential decay, and vanishing as `r → ∞`.
* `PaperLib.Analysis.PDE.screenedPoissonKernel_eq_shiftedBesselKernel`,
  `PaperLib.Analysis.PDE.screenedPoissonKernel_one_eq_besselKernel`,
  `PaperLib.Analysis.PDE.screenedPoissonKernel_eq_besselKernel_smul`,
  `PaperLib.Analysis.PDE.screenedPoissonKernel_eq_tauCeti_besselKernel_smul`,
  `PaperLib.Analysis.PDE.integrable_screenedPoissonKernel`,
  `PaperLib.Analysis.PDE.integral_screenedPoissonKernel`,
  `PaperLib.Analysis.PDE.fourier_screenedPoissonKernel`,
  `PaperLib.Analysis.PDE.angularFourier_screenedPoissonKernel`:
  pointwise identification with the shifted and unshifted Euclidean Bessel potential kernels,
  total mass `κ⁻²`, and unitary/angular-frequency Fourier transforms (`d ≥ 2`).
* `PaperLib.Analysis.PDE.resolvent_neg_freeLaplacian_eq_convolutionLp`,
  `PaperLib.Analysis.PDE.ae_integrable_and_resolvent_neg_freeLaplacian_eq_integral`,
  `PaperLib.Analysis.PDE.neg_freeLaplacian_add_smul_eq_iff_eq_convolutionLp`,
  `PaperLib.Analysis.PDE.laplacianH2_resolvent_ae_eq_convolutionLp`,
  `PaperLib.Analysis.PDE.ae_integrable_and_laplacianH2_resolvent_eq_integral`,
  `PaperLib.Analysis.PDE.integral_screenedPoissonRadial_mul_sub_laplacian`:
  identification with the integral kernel of `(-Δ + κ²)⁻¹` on `L²(E; ℂ)`, `L²(E; ℝ)`, and
  `C_c²(E; ℝ)` (`d ≥ 2`).
* `PaperLib.Analysis.PDE.screenedPoissonRadial_three_eq`,
  `PaperLib.Analysis.PDE.screenedPoissonKernel_three_eq_ite`,
  `PaperLib.Analysis.PDE.screenedPoissonRadial_two_one_pos`,
  `PaperLib.Analysis.PDE.deriv_screenedPoissonRadial_two_one_neg`,
  `PaperLib.Analysis.PDE.inv_lt_neg_deriv_log_abs_deriv_screenedPoissonRadial_two_one`,
  `PaperLib.Analysis.PDE.shiftedBesselKernel_real_zero_eq`,
  `PaperLib.Analysis.PDE.screenedPoissonKernel_real_zero_ne_shiftedBesselKernel`:
  three-dimensional Yukawa formula, `d = 2` non-vacuity witness, and `d = 1` origin boundary.

## References

* D. R. Adams and L. I. Hedberg, *Function Spaces and Potential Theory*, Grundlehren der
  mathematischen Wissenschaften 314, Springer, 1996, DOI `10.1007/978-3-662-03282-4`.
* N. Aronszajn and K. T. Smith, *Theory of Bessel potentials. I*, Ann. Inst. Fourier **11**
  (1961), 385–475, DOI `10.5802/aif.116`.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 2003,
  DOI `10.1007/978-3-642-61497-2`.
* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics 14, American
  Mathematical Society, 2001, DOI `10.1090/gsm/014`.
* W. Magnus, F. Oberhettinger, and R. P. Soni, *Formulas and Theorems for the Special Functions
  of Mathematical Physics*, Springer, 1966, DOI `10.1007/978-3-662-11761-3`.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press, 1971, DOI `10.1515/9781400883882`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal FourierTransform InnerProductSpace Laplacian
  LinearPMap Real RealInnerProductSpace

namespace PaperLib.Analysis.PDE

/-! ### 1. Definition, totalization, positivity, and smoothness -/

section Definitions

/-- The radial screened Poisson (Yukawa / modified Helmholtz) fundamental solution
`R_{d,κ}(r) = (2π)^{-d/2} (κ / r)^{d/2 - 1} K_{d/2 - 1}(κ r)`. -/
@[expose]
def screenedPoissonRadial (d : ℕ) (κ r : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-((d : ℝ) / 2)) * (κ / r) ^ ((d : ℝ) / 2 - 1) *
    Real.besselK ((d : ℝ) / 2 - 1) (κ * r)

/-- Definitional unfolding of `PaperLib.Analysis.PDE.screenedPoissonRadial`. -/
theorem screenedPoissonRadial_def (d : ℕ) (κ r : ℝ) :
    screenedPoissonRadial d κ r =
      (2 * Real.pi) ^ (-((d : ℝ) / 2)) * (κ / r) ^ ((d : ℝ) / 2 - 1) *
        Real.besselK ((d : ℝ) / 2 - 1) (κ * r) :=
  rfl

/-- The spatial screened Poisson kernel `G_{d,κ}^{SP}(x) = R_{d,κ}(‖x‖)` on a real inner product
space `E` of dimension `d = Module.finrank ℝ E`. -/
@[expose]
def screenedPoissonKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ : ℝ) (x : E) : ℝ :=
  screenedPoissonRadial (Module.finrank ℝ E) κ ‖x‖

/-- Definitional unfolding of `PaperLib.Analysis.PDE.screenedPoissonKernel`. -/
theorem screenedPoissonKernel_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ : ℝ) (x : E) :
    screenedPoissonKernel κ x = screenedPoissonRadial (Module.finrank ℝ E) κ ‖x‖ :=
  rfl

/-- Spatial evenness of `screenedPoissonKernel`: `G_{d,κ}^{SP}(-x) = G_{d,κ}^{SP}(x)`. -/
@[simp, grind =]
theorem screenedPoissonKernel_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ : ℝ) (x : E) :
    screenedPoissonKernel κ (-x) = screenedPoissonKernel κ x := by
  simp [screenedPoissonKernel_def]

end Definitions

section PositivityAndSmoothness

private lemma besselK_of_nonpos (ν : ℝ) {x : ℝ} (hx : x ≤ 0) : Real.besselK ν x = 0 := by
  rw [Real.besselK_def]
  exact integral_undef (Real.not_integrableOn_exp_neg_mul_cosh_mul_cosh_of_nonpos ν hx)

/-- Totalization on `(-∞, 0]`: for `κ > 0` and `r ≤ 0`, `R_{d,κ}(r) = 0`. -/
theorem screenedPoissonRadial_of_nonpos {d : ℕ} {κ r : ℝ} (hκ : 0 < κ) (hr : r ≤ 0) :
    screenedPoissonRadial d κ r = 0 := by
  rw [screenedPoissonRadial_def, besselK_of_nonpos _ (mul_nonpos_of_nonneg_of_nonpos hκ.le hr),
    mul_zero]

/-- Explicit power factorization on `(0, ∞)`: for `κ > 0` and `r > 0`,
`R_{d,κ}(r) = (2π)^{-d/2} κ^{d/2 - 1} r^{1 - d/2} K_{d/2 - 1}(κ r)`. -/
theorem screenedPoissonRadial_of_pos {d : ℕ} {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    screenedPoissonRadial d κ r =
      (2 * Real.pi) ^ (-((d : ℝ) / 2)) * κ ^ ((d : ℝ) / 2 - 1) * r ^ (1 - (d : ℝ) / 2) *
        Real.besselK ((d : ℝ) / 2 - 1) (κ * r) := by
  have hrpow :
      (κ / r) ^ ((d : ℝ) / 2 - 1) = κ ^ ((d : ℝ) / 2 - 1) * r ^ (1 - (d : ℝ) / 2) := by
    rw [div_eq_mul_inv, Real.mul_rpow hκ.le (inv_nonneg.mpr hr.le), Real.inv_rpow hr.le,
      ← Real.rpow_neg hr.le]
    congr 2
    ring
  rw [screenedPoissonRadial_def, hrpow]
  ring

/-- Strict positivity on `(0, ∞)`: for `κ > 0` and `r > 0`, `0 < R_{d,κ}(r)`. -/
theorem screenedPoissonRadial_pos {d : ℕ} {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    0 < screenedPoissonRadial d κ r := by
  rw [screenedPoissonRadial_def]
  have hpi : 0 < (2 * Real.pi) ^ (-((d : ℝ) / 2)) := by positivity
  have hkr : 0 < (κ / r) ^ ((d : ℝ) / 2 - 1) := by positivity
  have hb : 0 < Real.besselK ((d : ℝ) / 2 - 1) (κ * r) :=
    Real.besselK_pos _ (mul_pos hκ hr)
  positivity

/-- Global nonnegativity: for `κ > 0` and all `r : ℝ`, `0 ≤ R_{d,κ}(r)`. -/
theorem screenedPoissonRadial_nonneg {d : ℕ} {κ : ℝ} (hκ : 0 < κ) (r : ℝ) :
    0 ≤ screenedPoissonRadial d κ r := by
  rcases le_or_gt r 0 with hr | hr
  · rw [screenedPoissonRadial_of_nonpos hκ hr]
  · exact (screenedPoissonRadial_pos hκ hr).le

/-- At the origin, the spatial screened Poisson kernel vanishes: `G_{d,κ}^{SP}(0) = 0`. -/
@[simp, grind =]
theorem screenedPoissonKernel_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ : ℝ) :
    screenedPoissonKernel κ (0 : E) = 0 := by
  rw [screenedPoissonKernel_def, screenedPoissonRadial_def, norm_zero, mul_zero,
    besselK_of_nonpos _ le_rfl, mul_zero]

/-- Strict positivity of `G_{d,κ}^{SP}` away from the origin for `κ > 0`. -/
theorem screenedPoissonKernel_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ : ℝ} (hκ : 0 < κ) {x : E} (hx : x ≠ 0) :
    0 < screenedPoissonKernel κ x :=
  screenedPoissonRadial_pos hκ (norm_pos_iff.mpr hx)

/-- Global nonnegativity of `G_{d,κ}^{SP}` for `κ > 0`. -/
theorem screenedPoissonKernel_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ : ℝ} (hκ : 0 < κ) (x : E) :
    0 ≤ screenedPoissonKernel κ x :=
  screenedPoissonRadial_nonneg hκ ‖x‖

/-- Smoothness of `R_{d,κ}` on `(0, ∞)` for `κ > 0`: `R_{d,κ} ∈ C^∞((0, ∞))`. -/
theorem contDiffOn_screenedPoissonRadial_Ioi (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ContDiffOn ℝ ∞ (screenedPoissonRadial d κ) (Ioi 0) := by
  have h1 : ContDiffOn ℝ ∞ (fun r : ℝ ↦ (κ / r) ^ ((d : ℝ) / 2 - 1)) (Ioi 0) := fun r hr ↦ by
    have hdiv : ContDiffAt ℝ ∞ (fun s : ℝ ↦ κ / s) r :=
      contDiffAt_const.div contDiffAt_id (ne_of_gt hr)
    exact (hdiv.rpow_const_of_ne (div_pos hκ hr).ne').contDiffWithinAt
  have h2 : ContDiffOn ℝ ∞ (fun r : ℝ ↦ Real.besselK ((d : ℝ) / 2 - 1) (κ * r)) (Ioi 0) := by
    refine (Real.contDiffOn_besselK_Ioi ((d : ℝ) / 2 - 1)).comp
      (contDiffOn_const.mul contDiffOn_id) ?_
    intro r hr
    exact mul_pos hκ hr
  change ContDiffOn ℝ ∞ (fun r : ℝ ↦
    (2 * Real.pi) ^ (-((d : ℝ) / 2)) * (κ / r) ^ ((d : ℝ) / 2 - 1) *
      Real.besselK ((d : ℝ) / 2 - 1) (κ * r)) (Ioi 0)
  exact (contDiffOn_const.mul h1).mul h2

/-- Smoothness of `G_{d,κ}^{SP}` away from the origin for `κ > 0`:
`G_{d,κ}^{SP} ∈ C^∞(E \ {0})`. -/
theorem contDiffOn_screenedPoissonKernel_compl_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {κ : ℝ} (hκ : 0 < κ) :
    ContDiffOn ℝ ∞ (screenedPoissonKernel κ : E → ℝ) ({0}ᶜ) := by
  intro x hx
  have hx0 : x ≠ 0 := hx
  have hnorm_cd : ContDiffAt ℝ ∞ (fun y : E ↦ ‖y‖) x := contDiffAt_norm ℝ hx0
  have hrad_cd : ContDiffAt ℝ ∞ (screenedPoissonRadial (Module.finrank ℝ E) κ) ‖x‖ :=
    (contDiffOn_screenedPoissonRadial_Ioi (Module.finrank ℝ E) hκ).contDiffAt
      (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hx0))
  exact (hrad_cd.comp x hnorm_cd).contDiffWithinAt

end PositivityAndSmoothness

/-! ### 2. Radial derivative, strict decrease, and logarithmic-derivative lower bound -/

section RadialDerivatives

/-- Order-lowering derivative formula for Macdonald's modified Bessel function:
for every `μ : ℝ` and `x > 0`, `K_μ'(x) = -(μ / x) K_μ(x) - K_{μ - 1}(x)`. -/
theorem hasDerivAt_besselK_order_lower (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.besselK μ) (-(μ / x) * Real.besselK μ x - Real.besselK (μ - 1) x) x := by
  have h1 := Real.hasDerivAt_besselK μ hx
  have hrec := Real.besselK_add_one_sub_besselK_sub_one μ hx
  have hEq :
      -(Real.besselK (μ - 1) x + Real.besselK (μ + 1) x) / 2 =
        -(μ / x) * Real.besselK μ x - Real.besselK (μ - 1) x := by
    field_simp [hx.ne'] at hrec ⊢
    linarith
  rwa [hEq] at h1

/-- Exact derivative formula `deriv (Real.besselK μ) x = -(μ / x) K_μ(x) - K_{μ - 1}(x)` for
`x > 0`. -/
theorem deriv_besselK_order_lower (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (Real.besselK μ) x = -(μ / x) * Real.besselK μ x - Real.besselK (μ - 1) x :=
  (hasDerivAt_besselK_order_lower μ hx).deriv

/-- Exact radial `HasDerivAt` of `R_{d,κ}` on `(0, ∞)`:
`R_{d,κ}'(r) = -(2π)^{-d/2} κ^{d/2} r^{1 - d/2} K_{d/2}(κ r)`. -/
theorem hasDerivAt_screenedPoissonRadial (d : ℕ) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    HasDerivAt (screenedPoissonRadial d κ)
      (-(2 * Real.pi) ^ (-((d : ℝ) / 2)) * κ ^ ((d : ℝ) / 2) * r ^ (1 - (d : ℝ) / 2) *
        Real.besselK ((d : ℝ) / 2) (κ * r)) r := by
  set ν : ℝ := (d : ℝ) / 2 - 1
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (-ν)) (-ν * r ^ (-ν - 1)) r := by
    simpa using (Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := -ν))
  have hbess : HasDerivAt (Real.besselK ν)
      (ν / (κ * r) * Real.besselK ν (κ * r) - Real.besselK (ν + 1) (κ * r)) (κ * r) := by
    have h1 := Real.hasDerivAt_besselK ν (mul_pos hκ hr)
    have hrec := Real.besselK_add_one_sub_besselK_sub_one ν (mul_pos hκ hr)
    have hEq : -(Real.besselK (ν - 1) (κ * r) + Real.besselK (ν + 1) (κ * r)) / 2 =
        ν / (κ * r) * Real.besselK ν (κ * r) - Real.besselK (ν + 1) (κ * r) := by
      field_simp [(mul_pos hκ hr).ne'] at hrec ⊢; linarith
    rwa [hEq] at h1
  have hbess_comp : HasDerivAt (fun s : ℝ ↦ Real.besselK ν (κ * s))
      ((ν / (κ * r) * Real.besselK ν (κ * r) - Real.besselK (ν + 1) (κ * r)) * κ) r := by
    simpa [Function.comp_def] using hbess.comp r ((hasDerivAt_id r).const_mul κ)
  have hprod := (hpow.mul hbess_comp).const_mul ((2 * Real.pi) ^ (-((d : ℝ) / 2)) * κ ^ ν)
  have hν : -ν = 1 - (d : ℝ) / 2 := by simp only [ν]; ring
  have hcongr : (fun s : ℝ ↦ (2 * Real.pi) ^ (-((d : ℝ) / 2)) * κ ^ ν *
      (s ^ (-ν) * Real.besselK ν (κ * s))) =ᶠ[𝓝 r] screenedPoissonRadial d κ := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    rw [screenedPoissonRadial_of_pos hκ hs, ← hν]; ring
  have hr_mul : r ^ (-ν) * r⁻¹ = r ^ (-ν - 1) := by
    rw [← Real.rpow_neg_one r, ← Real.rpow_add hr, sub_eq_add_neg]
  have hκ_mul : κ ^ ν * κ = κ ^ ((d : ℝ) / 2) := by
    conv_lhs => rhs; rw [← Real.rpow_one κ]
    rw [← Real.rpow_add hκ]; congr 1; simp only [ν]; ring
  have hν_add : ν + 1 = (d : ℝ) / 2 := by simp only [ν]; ring
  refine (hprod.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  have hsub : r ^ (-ν) * (ν / (κ * r) * Real.besselK ν (κ * r) * κ) =
      ν * (r ^ (-ν) * r⁻¹) * Real.besselK ν (κ * r) := by field_simp [hκ.ne', hr.ne']
  have hcancel : -ν * r ^ (-ν - 1) * Real.besselK ν (κ * r) +
      r ^ (-ν) * ((ν / (κ * r) * Real.besselK ν (κ * r) -
        Real.besselK (ν + 1) (κ * r)) * κ) =
      -(κ * r ^ (-ν) * Real.besselK (ν + 1) (κ * r)) := by
    calc
      _ = -ν * r ^ (-ν - 1) * Real.besselK ν (κ * r) +
            r ^ (-ν) * (ν / (κ * r) * Real.besselK ν (κ * r) * κ) -
            κ * r ^ (-ν) * Real.besselK (ν + 1) (κ * r) := by ring
      _ = -(κ * r ^ (-ν) * Real.besselK (ν + 1) (κ * r)) := by rw [hsub, hr_mul]; ring
  rw [hcancel, hν_add]
  calc
    (2 * Real.pi) ^ (-((d : ℝ) / 2)) * κ ^ ν *
        -(κ * r ^ (-ν) * Real.besselK ((d : ℝ) / 2) (κ * r))
        = -(2 * Real.pi) ^ (-((d : ℝ) / 2)) * (κ ^ ν * κ) * r ^ (-ν) *
            Real.besselK ((d : ℝ) / 2) (κ * r) := by ring
    _ = -(2 * Real.pi) ^ (-((d : ℝ) / 2)) * κ ^ ((d : ℝ) / 2) * r ^ (1 - (d : ℝ) / 2) *
          Real.besselK ((d : ℝ) / 2) (κ * r) := by rw [hκ_mul, hν]

/-- Exact derivative formula for `R_{d,κ}` on `(0, ∞)`. -/
theorem deriv_screenedPoissonRadial (d : ℕ) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    deriv (screenedPoissonRadial d κ) r =
      -(2 * Real.pi) ^ (-((d : ℝ) / 2)) * κ ^ ((d : ℝ) / 2) * r ^ (1 - (d : ℝ) / 2) *
        Real.besselK ((d : ℝ) / 2) (κ * r) :=
  (hasDerivAt_screenedPoissonRadial d hκ hr).deriv

/-- Strict negativity of `R_{d,κ}'(r)` for `κ > 0` and `r > 0`. -/
theorem deriv_screenedPoissonRadial_neg (d : ℕ) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    deriv (screenedPoissonRadial d κ) r < 0 := by
  rw [deriv_screenedPoissonRadial d hκ hr]
  have hpi : 0 < (2 * Real.pi) ^ (-((d : ℝ) / 2)) := by positivity
  have hκp : 0 < κ ^ ((d : ℝ) / 2) := by positivity
  have hrp : 0 < r ^ (1 - (d : ℝ) / 2) := by positivity
  have hb : 0 < Real.besselK ((d : ℝ) / 2) (κ * r) := Real.besselK_pos _ (mul_pos hκ hr)
  nlinarith [mul_pos (mul_pos hpi hκp) (mul_pos hrp hb)]

/-- Strict radial decrease: `R_{d,κ}` is strictly decreasing on `(0, ∞)` for `κ > 0`. -/
theorem strictAntiOn_screenedPoissonRadial_Ioi (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    StrictAntiOn (screenedPoissonRadial d κ) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
    (contDiffOn_screenedPoissonRadial_Ioi d hκ).continuousOn fun r hr ↦ ?_
  rw [interior_Ioi] at hr
  exact deriv_screenedPoissonRadial_neg d hκ hr

private def radialDerivMag (d : ℕ) (κ r : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-((d : ℝ) / 2)) * κ ^ ((d : ℝ) / 2) * r ^ (1 - (d : ℝ) / 2) *
    Real.besselK ((d : ℝ) / 2) (κ * r)

private lemma radialDerivMag_pos (d : ℕ) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    0 < radialDerivMag d κ r := by
  unfold radialDerivMag
  have hb : 0 < Real.besselK ((d : ℝ) / 2) (κ * r) := Real.besselK_pos _ (mul_pos hκ hr)
  positivity

private lemma hasDerivAt_radialDerivMag (d : ℕ) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    HasDerivAt (radialDerivMag d κ)
      (-(((d : ℝ) - 1) / r) * radialDerivMag d κ r -
        κ ^ 2 * screenedPoissonRadial d κ r) r := by
  have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (1 - (d : ℝ) / 2))
      ((1 - (d : ℝ) / 2) * r ^ ((1 - (d : ℝ) / 2) - 1)) r := by
    simpa using Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := 1 - (d : ℝ) / 2)
  have hbess : HasDerivAt (fun s : ℝ ↦ Real.besselK ((d : ℝ) / 2) (κ * s))
      ((-(((d : ℝ) / 2) / (κ * r)) * Real.besselK ((d : ℝ) / 2) (κ * r) -
        Real.besselK ((d : ℝ) / 2 - 1) (κ * r)) * κ) r := by
    simpa [Function.comp_def] using
      (hasDerivAt_besselK_order_lower ((d : ℝ) / 2) (mul_pos hκ hr)).comp r
        ((hasDerivAt_id r).const_mul κ)
  have hprod := (hrpow.mul hbess).const_mul ((2 * Real.pi) ^ (-((d : ℝ) / 2)) * κ ^ ((d : ℝ) / 2))
  have hfn : (fun y : ℝ ↦ (2 * Real.pi) ^ (-((d : ℝ) / 2)) * κ ^ ((d : ℝ) / 2) *
      ((fun s : ℝ ↦ s ^ (1 - (d : ℝ) / 2)) * fun s : ℝ ↦
        Real.besselK ((d : ℝ) / 2) (κ * s)) y) = radialDerivMag d κ := by
    ext s; simp only [Pi.mul_apply, radialDerivMag]; ring
  rw [hfn] at hprod
  refine hprod.congr_deriv ?_
  have hr_div : r ^ (1 - (d : ℝ) / 2) / r = r ^ (-((d : ℝ) / 2)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one r, ← Real.rpow_add hr]; congr 1; ring
  have hr_sub : r ^ ((1 - (d : ℝ) / 2) - 1) = r ^ (-((d : ℝ) / 2)) := by congr 1; ring
  have hκ_sq : κ ^ ((d : ℝ) / 2) * κ = κ ^ 2 * κ ^ ((d : ℝ) / 2 - 1) := by
    conv_lhs => rhs; rw [← Real.rpow_one κ]
    rw [← Real.rpow_add hκ, show (2 : ℝ) = (2 : ℕ) by rfl,
      ← Real.rpow_natCast κ 2, ← Real.rpow_add hκ]
    congr 1; ring
  rw [hr_sub, screenedPoissonRadial_of_pos hκ hr]
  calc
    (2 * Real.pi) ^ (-((d : ℝ) / 2)) * κ ^ ((d : ℝ) / 2) *
        ((1 - (d : ℝ) / 2) * r ^ (-((d : ℝ) / 2)) * Real.besselK ((d : ℝ) / 2) (κ * r) +
          r ^ (1 - (d : ℝ) / 2) * ((-((d : ℝ) / 2 / (κ * r)) *
            Real.besselK ((d : ℝ) / 2) (κ * r) -
            Real.besselK ((d : ℝ) / 2 - 1) (κ * r)) * κ))
        = (2 * Real.pi) ^ (-((d : ℝ) / 2)) * κ ^ ((d : ℝ) / 2) *
            ((1 - (d : ℝ) / 2) * r ^ (-((d : ℝ) / 2)) * Real.besselK ((d : ℝ) / 2) (κ * r) -
              ((d : ℝ) / 2) * (r ^ (1 - (d : ℝ) / 2) / r) * Real.besselK ((d : ℝ) / 2) (κ * r) -
              κ * r ^ (1 - (d : ℝ) / 2) * Real.besselK ((d : ℝ) / 2 - 1) (κ * r)) := by
          congr 1; field_simp [hκ.ne', hr.ne']; ring
    _ = -(((d : ℝ) - 1) / r) *
            ((2 * Real.pi) ^ (-((d : ℝ) / 2)) * κ ^ ((d : ℝ) / 2) *
              r ^ (1 - (d : ℝ) / 2) * Real.besselK ((d : ℝ) / 2) (κ * r)) -
          (2 * Real.pi) ^ (-((d : ℝ) / 2)) * (κ ^ ((d : ℝ) / 2) * κ) * r ^ (1 - (d : ℝ) / 2) *
            Real.besselK ((d : ℝ) / 2 - 1) (κ * r) := by
          rw [hr_div, show r ^ (-((d : ℝ) / 2)) = r ^ (1 - (d : ℝ) / 2) / r from hr_div.symm]
          ring
    _ = -(((d : ℝ) - 1) / r) * radialDerivMag d κ r -
          κ ^ 2 * ((2 * Real.pi) ^ (-((d : ℝ) / 2)) * κ ^ ((d : ℝ) / 2 - 1) *
            r ^ (1 - (d : ℝ) / 2) * Real.besselK ((d : ℝ) / 2 - 1) (κ * r)) := by
          rw [hκ_sq]; simp only [radialDerivMag]; ring

private lemma deriv_eq_neg_radialDerivMag_eventually (d : ℕ) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    deriv (screenedPoissonRadial d κ) =ᶠ[𝓝 r] -radialDerivMag d κ := by
  filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
  rw [Pi.neg_apply, deriv_screenedPoissonRadial d hκ hs, radialDerivMag]
  ring

private lemma abs_deriv_eq_radialDerivMag_eventually (d : ℕ) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    (fun s ↦ |deriv (screenedPoissonRadial d κ) s|) =ᶠ[𝓝 r] radialDerivMag d κ := by
  filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
  have hneg : deriv (screenedPoissonRadial d κ) s = -radialDerivMag d κ s := by
    rw [deriv_screenedPoissonRadial d hκ hs, radialDerivMag]
    ring
  rw [hneg, abs_neg, abs_of_pos (radialDerivMag_pos d hκ hs)]

/-- Second-order differentiability of `R_{d,κ}` on `(0, ∞)` for `κ > 0`. -/
theorem differentiableAt_deriv_screenedPoissonRadial (d : ℕ) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    DifferentiableAt ℝ (deriv (screenedPoissonRadial d κ)) r := by
  have h := (hasDerivAt_radialDerivMag d hκ hr).neg
  exact (h.congr_of_eventuallyEq (deriv_eq_neg_radialDerivMag_eventually d hκ hr)).differentiableAt

/-- Radial modified Helmholtz differential equation:
`R_{d,κ}''(r) + ((d - 1) / r) R_{d,κ}'(r) = κ² R_{d,κ}(r)` for `κ > 0` and `r > 0`. -/
theorem deriv_deriv_screenedPoissonRadial_add_eq (d : ℕ) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    deriv (deriv (screenedPoissonRadial d κ)) r +
        ((d : ℝ) - 1) / r * deriv (screenedPoissonRadial d κ) r =
      κ ^ 2 * screenedPoissonRadial d κ r := by
  have h := ((hasDerivAt_radialDerivMag d hκ hr).neg).congr_of_eventuallyEq
    (deriv_eq_neg_radialDerivMag_eventually d hκ hr)
  have hdr : deriv (screenedPoissonRadial d κ) r = -radialDerivMag d κ r :=
    (deriv_eq_neg_radialDerivMag_eventually d hκ hr).eq_of_nhds
  rw [h.deriv, hdr]
  ring

private lemma hasDerivAt_log_abs_deriv_screenedPoissonRadial (d : ℕ) {κ r : ℝ} (hκ : 0 < κ)
    (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ Real.log |deriv (screenedPoissonRadial d κ) s|)
      ((-(((d : ℝ) - 1) / r) * radialDerivMag d κ r -
        κ ^ 2 * screenedPoissonRadial d κ r) / radialDerivMag d κ r) r := by
  have hlog := (hasDerivAt_radialDerivMag d hκ hr).log (radialDerivMag_pos d hκ hr).ne'
  have hev : (fun s : ℝ ↦ Real.log (radialDerivMag d κ s)) =ᶠ[𝓝 r]
      fun s : ℝ ↦ Real.log |deriv (screenedPoissonRadial d κ) s| := by
    filter_upwards [abs_deriv_eq_radialDerivMag_eventually d hκ hr] with s hs
    rw [hs]
  exact hlog.congr_of_eventuallyEq hev.symm

/-- Differentiability of `s ↦ log |R_{d,κ}'(s)|` on `(0, ∞)` for `κ > 0`. -/
theorem differentiableAt_log_abs_deriv_screenedPoissonRadial (d : ℕ) {κ r : ℝ} (hκ : 0 < κ)
    (hr : 0 < r) :
    DifferentiableAt ℝ (fun s : ℝ ↦ Real.log |deriv (screenedPoissonRadial d κ) s|) r :=
  (hasDerivAt_log_abs_deriv_screenedPoissonRadial d hκ hr).differentiableAt

/-- Exact logarithmic-derivative formula in terms of `R_{d,κ}(r) / |R_{d,κ}'(r)|`:
`-(d/dr) log |R_{d,κ}'(r)| = (d - 1) / r + κ² R_{d,κ}(r) / |R_{d,κ}'(r)|`. -/
theorem neg_deriv_log_abs_deriv_screenedPoissonRadial_eq_ratio (d : ℕ) {κ r : ℝ} (hκ : 0 < κ)
    (hr : 0 < r) :
    -deriv (fun s : ℝ ↦ Real.log |deriv (screenedPoissonRadial d κ) s|) r =
      ((d : ℝ) - 1) / r +
        κ ^ 2 * (screenedPoissonRadial d κ r / |deriv (screenedPoissonRadial d κ) r|) := by
  have habs : |deriv (screenedPoissonRadial d κ) r| = radialDerivMag d κ r :=
    (abs_deriv_eq_radialDerivMag_eventually d hκ hr).eq_of_nhds
  rw [(hasDerivAt_log_abs_deriv_screenedPoissonRadial d hκ hr).deriv, habs]
  have hg_pos : radialDerivMag d κ r ≠ 0 := (radialDerivMag_pos d hκ hr).ne'
  calc
    -((-(((d : ℝ) - 1) / r) * radialDerivMag d κ r -
        κ ^ 2 * screenedPoissonRadial d κ r) / radialDerivMag d κ r)
        = ((d : ℝ) - 1) / r * (radialDerivMag d κ r / radialDerivMag d κ r) +
            κ ^ 2 * (screenedPoissonRadial d κ r / radialDerivMag d κ r) := by ring
    _ = ((d : ℝ) - 1) / r +
          κ ^ 2 * (screenedPoissonRadial d κ r / radialDerivMag d κ r) := by
        rw [div_self hg_pos, mul_one]

/-- Exact logarithmic-derivative formula in terms of `K_{d/2 - 1} / K_{d/2}`:
`-(d/dr) log |R_{d,κ}'(r)| = (d - 1) / r + κ K_{d/2 - 1}(κ r) / K_{d/2}(κ r)`. -/
theorem neg_deriv_log_abs_deriv_screenedPoissonRadial_eq (d : ℕ) {κ r : ℝ} (hκ : 0 < κ)
    (hr : 0 < r) :
    -deriv (fun s : ℝ ↦ Real.log |deriv (screenedPoissonRadial d κ) s|) r =
      ((d : ℝ) - 1) / r +
        κ * (Real.besselK ((d : ℝ) / 2 - 1) (κ * r) / Real.besselK ((d : ℝ) / 2) (κ * r)) := by
  rw [neg_deriv_log_abs_deriv_screenedPoissonRadial_eq_ratio d hκ hr]
  have habs : |deriv (screenedPoissonRadial d κ) r| = radialDerivMag d κ r :=
    (abs_deriv_eq_radialDerivMag_eventually d hκ hr).eq_of_nhds
  rw [habs, screenedPoissonRadial_of_pos hκ hr]
  unfold radialDerivMag
  have hπ : (2 * Real.pi) ^ (-((d : ℝ) / 2)) ≠ 0 := by positivity
  have hrp : r ^ (1 - (d : ℝ) / 2) ≠ 0 := by positivity
  have hκ_sq : κ ^ ((d : ℝ) / 2) = κ * κ ^ ((d : ℝ) / 2 - 1) := by
    conv_lhs => rw [show (d : ℝ) / 2 = 1 + ((d : ℝ) / 2 - 1) by ring, Real.rpow_add hκ,
      Real.rpow_one]
  have hκm : κ ^ ((d : ℝ) / 2 - 1) ≠ 0 := by positivity
  rw [hκ_sq]
  congr 1
  field_simp [hπ, hrp, hκm, hκ.ne', (Real.besselK_pos ((d : ℝ) / 2) (mul_pos hκ hr)).ne']

/-- Strict logarithmic-derivative lower bound:
`-(d/dr) log |R_{d,κ}'(r)| > (d - 1) / r` for all `κ > 0` and `r > 0`. -/
theorem div_lt_neg_deriv_log_abs_deriv_screenedPoissonRadial (d : ℕ) {κ r : ℝ} (hκ : 0 < κ)
    (hr : 0 < r) :
    ((d : ℝ) - 1) / r <
      -deriv (fun s : ℝ ↦ Real.log |deriv (screenedPoissonRadial d κ) s|) r := by
  rw [neg_deriv_log_abs_deriv_screenedPoissonRadial_eq d hκ hr]
  have hb1 : 0 < Real.besselK ((d : ℝ) / 2 - 1) (κ * r) :=
    Real.besselK_pos _ (mul_pos hκ hr)
  have hb2 : 0 < Real.besselK ((d : ℝ) / 2) (κ * r) :=
    Real.besselK_pos _ (mul_pos hκ hr)
  linarith [mul_pos hκ (div_pos hb1 hb2)]

end RadialDerivatives

/-! ### 3. Large-argument exponential asymptotic and decay bounds -/

section LargeArgumentDecay

/-- Exact leading asymptotic of `R_{d,κ}(r)` as `r → ∞` for `d ≥ 2` and `κ > 0`:
`2 (2π)^{(d - 1)/2} κ^{-(d - 3)/2} r^{(d - 1)/2} e^{κ r} R_{d,κ}(r) → 1`. -/
theorem tendsto_mul_exp_mul_screenedPoissonRadial {d : ℕ} (_hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun r : ℝ ↦
        2 * (2 * Real.pi) ^ (((d : ℝ) - 1) / 2) * κ ^ (-(((d : ℝ) - 3) / 2)) *
          r ^ (((d : ℝ) - 1) / 2) * Real.exp (κ * r) * screenedPoissonRadial d κ r)
      atTop (𝓝 1) := by
  have hb := (Real.tendsto_sqrt_mul_exp_mul_besselK ((d : ℝ) / 2 - 1)).comp
    (tendsto_id.const_mul_atTop hκ)
  refine hb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  dsimp only [Function.comp_def, id_eq]
  rw [screenedPoissonRadial_of_pos hκ hr]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hpi_pow :
      (2 * Real.pi) ^ (((d : ℝ) - 1) / 2) * (2 * Real.pi) ^ (-((d : ℝ) / 2)) =
        (2 * Real.pi) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add h2pi]
    congr 1
    ring
  have hκ_pow : κ ^ (-(((d : ℝ) - 3) / 2)) * κ ^ ((d : ℝ) / 2 - 1) = κ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hκ]
    congr 1
    ring
  have hr_pow : r ^ (((d : ℝ) - 1) / 2) * r ^ (1 - (d : ℝ) / 2) = r ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hsqrt :
      Real.sqrt (2 * (κ * r) / Real.pi) =
        2 * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * κ ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by
    rw [show 2 * (κ * r) / Real.pi = 4 * (2 * Real.pi)⁻¹ * (κ * r) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity),
      ← Real.rpow_neg_one (2 * Real.pi), Real.sqrt_eq_rpow, ← Real.rpow_mul h2pi.le,
      Real.sqrt_eq_rpow, Real.mul_rpow hκ.le hr.le]
    norm_num
    ring
  calc
    Real.sqrt (2 * (κ * r) / Real.pi) * Real.exp (κ * r) *
        Real.besselK ((d : ℝ) / 2 - 1) (κ * r)
        = 2 * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * κ ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) *
            Real.exp (κ * r) * Real.besselK ((d : ℝ) / 2 - 1) (κ * r) := by rw [hsqrt]
    _ = 2 * ((2 * Real.pi) ^ (((d : ℝ) - 1) / 2) * (2 * Real.pi) ^ (-((d : ℝ) / 2))) *
          (κ ^ (-(((d : ℝ) - 3) / 2)) * κ ^ ((d : ℝ) / 2 - 1)) *
          (r ^ (((d : ℝ) - 1) / 2) * r ^ (1 - (d : ℝ) / 2)) *
          Real.exp (κ * r) * Real.besselK ((d : ℝ) / 2 - 1) (κ * r) := by
        rw [hpi_pow, hκ_pow, hr_pow]
    _ = 2 * (2 * Real.pi) ^ (((d : ℝ) - 1) / 2) * κ ^ (-(((d : ℝ) - 3) / 2)) *
          r ^ (((d : ℝ) - 1) / 2) * Real.exp (κ * r) *
          ((2 * Real.pi) ^ (-((d : ℝ) / 2)) * κ ^ ((d : ℝ) / 2 - 1) *
            r ^ (1 - (d : ℝ) / 2) * Real.besselK ((d : ℝ) / 2 - 1) (κ * r)) := by ring

/-- Quantitative exponential decay for `r ≥ κ⁻¹` (`d ≥ 2`, `κ > 0`):
there exists `C₁ > 0` such that `R_{d,κ}(r) ≤ C₁ r^{-(d - 1)/2} e^{-κ r}` for all `r ≥ κ⁻¹`. -/
theorem exists_screenedPoissonRadial_le_of_inv_le {d : ℕ} (_hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C₁ > 0, ∀ r : ℝ, κ⁻¹ ≤ r →
      screenedPoissonRadial d κ r ≤ C₁ * r ^ (-(((d : ℝ) - 1) / 2)) * Real.exp (-κ * r) := by
  obtain ⟨C₀, hC₀, hbound⟩ := Real.exists_abs_besselK_sub_leading_le ((d : ℝ) / 2 - 1)
  refine ⟨(2 * Real.pi) ^ (-((d : ℝ) / 2)) * (Real.sqrt (Real.pi / 2) + C₀) *
    κ ^ (((d : ℝ) - 3) / 2), by positivity, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (inv_pos.mpr hκ) hr
  have hκr : 1 ≤ κ * r := by
    calc
      (1 : ℝ) = κ * κ⁻¹ := (mul_inv_cancel₀ hκ.ne').symm
      _ ≤ κ * r := mul_le_mul_of_nonneg_left hr hκ.le
  have hκr_pos : 0 < κ * r := lt_of_lt_of_le zero_lt_one hκr
  have hb_abs := hbound (κ * r) hκr
  have hb_le :
      Real.besselK ((d : ℝ) / 2 - 1) (κ * r) ≤
        (Real.sqrt (Real.pi / 2) + C₀) * (κ * r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(κ * r)) := by
    have h1 : Real.besselK ((d : ℝ) / 2 - 1) (κ * r) -
        Real.sqrt (Real.pi / (2 * (κ * r))) * Real.exp (-(κ * r)) ≤
          C₀ * (κ * r) ^ (-(3 : ℝ) / 2) * Real.exp (-(κ * r)) :=
      (abs_le.mp hb_abs).2
    have hpow : (κ * r) ^ (-(3 : ℝ) / 2) ≤ (κ * r) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hκr (by norm_num)
    have hsqrt_eq :
        Real.sqrt (Real.pi / (2 * (κ * r))) =
          Real.sqrt (Real.pi / 2) * (κ * r) ^ (-(1 / 2 : ℝ)) := by
      rw [show Real.pi / (2 * (κ * r)) = (Real.pi / 2) * (κ * r)⁻¹ by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_inv]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hκr_pos.le]
    have h2 : Real.besselK ((d : ℝ) / 2 - 1) (κ * r) ≤
        Real.sqrt (Real.pi / 2) * (κ * r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(κ * r)) +
          C₀ * (κ * r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(κ * r)) := by
      have hC_le : C₀ * (κ * r) ^ (-(3 : ℝ) / 2) * Real.exp (-(κ * r)) ≤
          C₀ * (κ * r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(κ * r)) := by
        gcongr
      have h3 :
          Real.sqrt (Real.pi / (2 * (κ * r))) * Real.exp (-(κ * r)) =
            Real.sqrt (Real.pi / 2) * (κ * r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(κ * r)) := by
        rw [hsqrt_eq]
      linarith [h1, hC_le, h3]
    linarith
  rw [screenedPoissonRadial_of_pos hκ hr_pos]
  have hmul_pow : (κ * r) ^ (-(1 / 2 : ℝ)) = κ ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) :=
    Real.mul_rpow hκ.le hr_pos.le
  have hκ_exp : κ ^ ((d : ℝ) / 2 - 1) * κ ^ (-(1 / 2 : ℝ)) = κ ^ (((d : ℝ) - 3) / 2) := by
    rw [← Real.rpow_add hκ]
    congr 1
    ring
  have hr_exp : r ^ (1 - (d : ℝ) / 2) * r ^ (-(1 / 2 : ℝ)) = r ^ (-(((d : ℝ) - 1) / 2)) := by
    rw [← Real.rpow_add hr_pos]
    congr 1
    ring
  calc
    (2 * Real.pi) ^ (-((d : ℝ) / 2)) * κ ^ ((d : ℝ) / 2 - 1) * r ^ (1 - (d : ℝ) / 2) *
        Real.besselK ((d : ℝ) / 2 - 1) (κ * r)
        ≤ (2 * Real.pi) ^ (-((d : ℝ) / 2)) * κ ^ ((d : ℝ) / 2 - 1) * r ^ (1 - (d : ℝ) / 2) *
            ((Real.sqrt (Real.pi / 2) + C₀) * (κ * r) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-(κ * r))) := by
          gcongr
    _ = (2 * Real.pi) ^ (-((d : ℝ) / 2)) * (Real.sqrt (Real.pi / 2) + C₀) *
          (κ ^ ((d : ℝ) / 2 - 1) * κ ^ (-(1 / 2 : ℝ))) *
          (r ^ (1 - (d : ℝ) / 2) * r ^ (-(1 / 2 : ℝ))) * Real.exp (-κ * r) := by
        rw [hmul_pow, show -(κ * r) = -κ * r by ring]
        ring
    _ = (2 * Real.pi) ^ (-((d : ℝ) / 2)) * (Real.sqrt (Real.pi / 2) + C₀) *
          κ ^ (((d : ℝ) - 3) / 2) * r ^ (-(((d : ℝ) - 1) / 2)) * Real.exp (-κ * r) := by
        rw [hκ_exp, hr_exp]

/-- Quantitative exponential decay on `[r₀, ∞)` for any `r₀ > 0` (`d ≥ 2`, `κ > 0`):
there exists `C > 0` such that for all `r ≥ r₀`,
`R_{d,κ}(r) ≤ C r^{-(d - 1)/2} e^{-κ r} ≤ (C r₀^{-(d - 1)/2}) e^{-κ r}`. -/
theorem exists_screenedPoissonRadial_le_of_le {d : ℕ} (hd : 2 ≤ d) {κ r₀ : ℝ} (hκ : 0 < κ)
    (hr₀ : 0 < r₀) :
    ∃ C > 0, ∀ r : ℝ, r₀ ≤ r →
      screenedPoissonRadial d κ r ≤ C * r ^ (-(((d : ℝ) - 1) / 2)) * Real.exp (-κ * r) ∧
        C * r ^ (-(((d : ℝ) - 1) / 2)) * Real.exp (-κ * r) ≤
          C * r₀ ^ (-(((d : ℝ) - 1) / 2)) * Real.exp (-κ * r) := by
  obtain ⟨C₁, hC₁, hC₁_bd⟩ := exists_screenedPoissonRadial_le_of_inv_le hd hκ
  set M : ℝ := max r₀ κ⁻¹
  let g : ℝ → ℝ := fun r ↦
    r ^ (((d : ℝ) - 1) / 2) * Real.exp (κ * r) * screenedPoissonRadial d κ r
  have hg_cont : ContinuousOn g (Icc r₀ M) := by
    have hsub : Icc r₀ M ⊆ Ioi (0 : ℝ) := fun r hr ↦ lt_of_lt_of_le hr₀ hr.1
    refine (((continuousOn_id.rpow_const fun r hr ↦ Or.inl (hsub hr).ne').mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((contDiffOn_screenedPoissonRadial_Ioi d hκ).continuousOn.mono hsub))
  obtain ⟨C₂', hC₂'⟩ := (isCompact_Icc.bddAbove_image hg_cont)
  set C₂ : ℝ := max 1 C₂'
  have hC₂ : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₂')
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hr₀ hr
  have hfirst :
      screenedPoissonRadial d κ r ≤
        max C₁ C₂ * r ^ (-(((d : ℝ) - 1) / 2)) * Real.exp (-κ * r) := by
    rcases le_or_gt r M with hrM | hrM
    · have hg_le : g r ≤ C₂ :=
        (hC₂' ⟨r, ⟨hr, hrM⟩, rfl⟩).trans (le_max_right 1 C₂')
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hg_le (Real.rpow_nonneg hr_pos.le (-(((d : ℝ) - 1) / 2))))
        (Real.exp_pos (-κ * r)).le
      have hsimp :
          g r * r ^ (-(((d : ℝ) - 1) / 2)) * Real.exp (-κ * r) =
            screenedPoissonRadial d κ r := by
        have hr_cancel : r ^ (((d : ℝ) - 1) / 2) * r ^ (-(((d : ℝ) - 1) / 2)) = 1 := by
          rw [← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero]
        have hexp_cancel : Real.exp (κ * r) * Real.exp (-κ * r) = 1 := by
          rw [← Real.exp_add, show κ * r + -κ * r = 0 by ring, Real.exp_zero]
        calc
          g r * r ^ (-(((d : ℝ) - 1) / 2)) * Real.exp (-κ * r)
              = (r ^ (((d : ℝ) - 1) / 2) * r ^ (-(((d : ℝ) - 1) / 2))) *
                  (Real.exp (κ * r) * Real.exp (-κ * r)) * screenedPoissonRadial d κ r := by
                simp only [g]; ring
          _ = screenedPoissonRadial d κ r := by rw [hr_cancel, hexp_cancel, one_mul, one_mul]
      calc
        screenedPoissonRadial d κ r
            = g r * r ^ (-(((d : ℝ) - 1) / 2)) * Real.exp (-κ * r) := hsimp.symm
        _ ≤ C₂ * r ^ (-(((d : ℝ) - 1) / 2)) * Real.exp (-κ * r) := hmul
        _ ≤ max C₁ C₂ * r ^ (-(((d : ℝ) - 1) / 2)) * Real.exp (-κ * r) := by
            gcongr
            exact le_max_right C₁ C₂
    · have hinv : κ⁻¹ ≤ r := (le_max_right r₀ κ⁻¹).trans hrM.le
      calc
        screenedPoissonRadial d κ r
            ≤ C₁ * r ^ (-(((d : ℝ) - 1) / 2)) * Real.exp (-κ * r) := hC₁_bd r hinv
        _ ≤ max C₁ C₂ * r ^ (-(((d : ℝ) - 1) / 2)) * Real.exp (-κ * r) := by
            gcongr
            exact le_max_left C₁ C₂
  have hsecond :
      max C₁ C₂ * r ^ (-(((d : ℝ) - 1) / 2)) * Real.exp (-κ * r) ≤
        max C₁ C₂ * r₀ ^ (-(((d : ℝ) - 1) / 2)) * Real.exp (-κ * r) := by
    have hexp_neg : -(((d : ℝ) - 1) / 2) ≤ 0 := by
      have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hr_le := Real.rpow_le_rpow_of_nonpos hr₀ hr hexp_neg
    gcongr
  exact ⟨hfirst, hsecond⟩

/-- Super-exponential-factor vanishing as `r → ∞` (`d ≥ 2`, `κ > 0`):
`lim_{r → ∞} e^{κ r} R_{d,κ}(r) = 0`. -/
theorem tendsto_exp_mul_screenedPoissonRadial_atTop {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun r : ℝ ↦ Real.exp (κ * r) * screenedPoissonRadial d κ r) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_screenedPoissonRadial_le_of_le hd hκ zero_lt_one
  have hexp_pos : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have htend : Tendsto (fun r : ℝ ↦ C * r ^ (-(((d : ℝ) - 1) / 2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hexp_pos).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
    exact mul_nonneg (Real.exp_pos _).le (screenedPoissonRadial_nonneg hκ r)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr_bd := (hC r hr).1
    have hmul := mul_le_mul_of_nonneg_left hr_bd (Real.exp_pos (κ * r)).le
    have hexp_cancel : Real.exp (κ * r) * Real.exp (-κ * r) = 1 := by
      rw [← Real.exp_add, show κ * r + -κ * r = 0 by ring, Real.exp_zero]
    calc
      Real.exp (κ * r) * screenedPoissonRadial d κ r
          ≤ Real.exp (κ * r) * (C * r ^ (-(((d : ℝ) - 1) / 2)) * Real.exp (-κ * r)) := hmul
      _ = C * r ^ (-(((d : ℝ) - 1) / 2)) * (Real.exp (κ * r) * Real.exp (-κ * r)) := by ring
      _ = C * r ^ (-(((d : ℝ) - 1) / 2)) := by rw [hexp_cancel, mul_one]

/-- Vanishing of `R_{d,κ}(r)` as `r → ∞` (`d ≥ 2`, `κ > 0`). -/
theorem tendsto_screenedPoissonRadial_atTop {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (screenedPoissonRadial d κ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_mul_screenedPoissonRadial_atTop hd hκ) ?_ ?_
  · filter_upwards with r
    exact screenedPoissonRadial_nonneg hκ r
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have h1 : (1 : ℝ) ≤ Real.exp (κ * r) := Real.one_le_exp (mul_nonneg hκ.le hr)
    calc
      screenedPoissonRadial d κ r
          = 1 * screenedPoissonRadial d κ r := (one_mul _).symm
      _ ≤ Real.exp (κ * r) * screenedPoissonRadial d κ r := by
          gcongr
          exact screenedPoissonRadial_nonneg hκ r

end LargeArgumentDecay

/-! ### 4. Pointwise identification with the Bessel potential kernel and Fourier transform -/

section BesselPotentialIdentification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise identification with the shifted Euclidean Bessel potential kernel on `E`
(`dim E ≥ 2`, `κ > 0`): for every `x : E` (including `x = 0`),
`G_{d,κ}^{SP}(x) = G_2^{(κ²)}(x)`. -/
theorem screenedPoissonKernel_eq_shiftedBesselKernel (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ}
    (hκ : 0 < κ) (x : E) :
    screenedPoissonKernel κ x = ProbabilityTheory.shiftedBesselKernel (κ ^ 2) 2 x := by
  set d : ℕ := Module.finrank ℝ E
  by_cases hx : x = 0
  · subst hx
    rw [screenedPoissonKernel_zero, ProbabilityTheory.shiftedBesselKernel_def]
    have hgamma : (Real.Gamma ((2 : ℝ) / 2))⁻¹ = 1 := by norm_num
    rw [hgamma, one_mul]
    refine (integral_undef ?_).symm
    intro hint
    have hint_Ioc :
        IntegrableOn (fun t : ℝ ↦ t ^ ((2 : ℝ) / 2 - 1) * Real.exp (-(κ ^ 2 * t)) *
          TauCeti.heatKernel t (0 : E)) (Ioc 0 1) volume :=
      hint.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
    have hnot : ¬ IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc (0 : ℝ) 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
        intervalIntegrable_inv_iff]
      simp
    apply hnot
    have hc_pos : 0 < (4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-(κ ^ 2)) := by positivity
    have hconst_int :
        IntegrableOn (fun t : ℝ ↦
          ((4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-(κ ^ 2)))⁻¹ *
            (t ^ ((2 : ℝ) / 2 - 1) * Real.exp (-(κ ^ 2 * t)) *
              TauCeti.heatKernel t (0 : E))) (Ioc 0 1) volume :=
      hint_Ioc.const_mul _
    refine hconst_int.mono' measurable_id.inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hd_half : (1 : ℝ) ≤ (d : ℝ) / 2 := by
      have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdim
      linarith
    have hpow_le : t ^ (-1 : ℝ) ≤ t ^ (-((d : ℝ) / 2)) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
    have hpow_simp : t⁻¹ = t ^ (-1 : ℝ) := (Real.rpow_neg_one t).symm
    have hexp_le : Real.exp (-(κ ^ 2)) ≤ Real.exp (-(κ ^ 2 * t)) := by
      gcongr
      nlinarith [sq_nonneg κ]
    have hheat :
        TauCeti.heatKernel t (0 : E) =
          (4 * Real.pi) ^ (-((d : ℝ) / 2)) * t ^ (-((d : ℝ) / 2)) := by
      rw [TauCeti.heatKernel_apply, norm_zero, zero_pow two_ne_zero, neg_zero, zero_div,
        Real.exp_zero, mul_one, Real.mul_rpow (by positivity) ht0.le]
      dsimp only [d]
      simp only [neg_div]
    have ht0_pow : t ^ ((2 : ℝ) / 2 - 1) = 1 := by norm_num
    rw [ht0_pow, one_mul, hheat, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
    have hlow :
        (4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-(κ ^ 2)) * t⁻¹ ≤
          Real.exp (-(κ ^ 2 * t)) *
            ((4 * Real.pi) ^ (-((d : ℝ) / 2)) * t ^ (-((d : ℝ) / 2))) := by
      rw [hpow_simp]
      calc
        (4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-(κ ^ 2)) * t ^ (-1 : ℝ)
            ≤ (4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-(κ ^ 2 * t)) *
                t ^ (-((d : ℝ) / 2)) := by gcongr
        _ = Real.exp (-(κ ^ 2 * t)) *
              ((4 * Real.pi) ^ (-((d : ℝ) / 2)) * t ^ (-((d : ℝ) / 2))) := by ring
    calc
      t⁻¹ = ((4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-(κ ^ 2)))⁻¹ *
            ((4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-(κ ^ 2)) * t⁻¹) := by
          field_simp [hc_pos.ne']
      _ ≤ ((4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-(κ ^ 2)))⁻¹ *
            (Real.exp (-(κ ^ 2 * t)) *
              ((4 * Real.pi) ^ (-((d : ℝ) / 2)) * t ^ (-((d : ℝ) / 2)))) := by gcongr
  · set r : ℝ := ‖x‖
    have hr : 0 < r := norm_pos_iff.mpr hx
    set c : ℝ := r / (2 * κ)
    have hc : 0 < c := by positivity
    rw [screenedPoissonKernel_def, ProbabilityTheory.shiftedBesselKernel_def]
    have hgamma : (Real.Gamma ((2 : ℝ) / 2))⁻¹ = 1 := by norm_num
    rw [hgamma, one_mul]
    have h_even :
        Real.besselK ((d : ℝ) / 2 - 1) (κ * r) = Real.besselK (1 - (d : ℝ) / 2) (κ * r) := by
      rw [← Real.besselK_neg_left ((d : ℝ) / 2 - 1) (κ * r)]
      congr 1; ring
    rw [screenedPoissonRadial_def, h_even, Real.besselK_eq_basset_integral _ (mul_pos hκ hr)]
    let f : ℝ → ℝ := fun t ↦
      t ^ ((2 : ℝ) / 2 - 1) * Real.exp (-(κ ^ 2 * t)) * TauCeti.heatKernel t x
    have hsub : ∫ t in Ioi (0 : ℝ), f t = c * ∫ u in Ioi (0 : ℝ), f (c * u) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      have hscale := Measure.integral_comp_mul_left (g := (Ioi (0 : ℝ)).indicator f) c
      have hcomp : (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator f (c * u)) =
          (Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ f (c * u)) := by
        ext u
        by_cases hu : 0 < u
        · simp [hu, mul_pos hc hu]
        · have hcu : ¬ (0 < c * u) := fun h ↦ hu (pos_of_mul_pos_right h hc.le)
          simp [hu, hcu]
      rw [hcomp, abs_of_pos (inv_pos.mpr hc)] at hscale
      have heq := congrArg (fun z : ℝ ↦ c * z) hscale
      dsimp only [smul_eq_mul] at heq
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at heq
      exact heq.symm
    rw [hsub]
    have heq_integrand : EqOn (fun u : ℝ ↦ c * f (c * u))
        (fun u : ℝ ↦ (2 * Real.pi) ^ (-((d : ℝ) / 2)) * (κ / r) ^ ((d : ℝ) / 2 - 1) *
          (1 / 2) * (u ^ ((1 - (d : ℝ) / 2) - 1) *
            Real.exp (-(κ * r / 2) * (u + u⁻¹)))) (Ioi 0) := by
      intro u hu
      have hu0 : 0 < u := hu
      have hcu0 : 0 < c * u := mul_pos hc hu0
      dsimp only [f]
      have ht0 : (c * u) ^ ((2 : ℝ) / 2 - 1) = 1 := by norm_num
      rw [ht0, one_mul, TauCeti.heatKernel_apply]
      have hexp :
          -(κ ^ 2 * (c * u)) + -r ^ 2 / (4 * (c * u)) = -(κ * r / 2) * (u + u⁻¹) := by
        dsimp only [c]; field_simp [hκ.ne', hr.ne', hu0.ne']; ring
      have hexp_mul : Real.exp (-(κ ^ 2 * (c * u))) * Real.exp (-r ^ 2 / (4 * (c * u))) =
          Real.exp (-(κ * r / 2) * (u + u⁻¹)) := by rw [← Real.exp_add, hexp]
      have h4pi : (4 * Real.pi * (c * u)) ^ (-((d : ℝ) / 2)) =
          (2 * Real.pi) ^ (-((d : ℝ) / 2)) * 2 ^ (-((d : ℝ) / 2)) *
            c ^ (-((d : ℝ) / 2)) * u ^ (-((d : ℝ) / 2)) := by
        rw [show 4 * Real.pi * (c * u) = ((2 * Real.pi) * 2) * (c * u) by ring,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hc.le hu0.le]
        ring
      have hpre :
          c * ((2 * Real.pi) ^ (-((d : ℝ) / 2)) * 2 ^ (-((d : ℝ) / 2)) *
            c ^ (-((d : ℝ) / 2))) =
            (2 * Real.pi) ^ (-((d : ℝ) / 2)) * (κ / r) ^ ((d : ℝ) / 2 - 1) * (1 / 2) := by
        have hc_pow : c * c ^ (-((d : ℝ) / 2)) = c ^ (1 - (d : ℝ) / 2) := by
          conv_lhs => lhs; rw [← Real.rpow_one c]
          rw [← Real.rpow_add hc, ← sub_eq_add_neg]
        have hc_inv : c ^ (1 - (d : ℝ) / 2) = (2 * (κ / r)) ^ ((d : ℝ) / 2 - 1) := by
          have hinv : c⁻¹ = 2 * (κ / r) := by dsimp only [c]; field_simp [hκ.ne', hr.ne']
          rw [← hinv, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
          congr 1; ring
        have h2_pow : (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * (2 : ℝ) ^ (-((d : ℝ) / 2)) = 1 / 2 := by
          rw [← Real.rpow_add two_pos,
            show (d : ℝ) / 2 - 1 + -((d : ℝ) / 2) = -1 by ring, Real.rpow_neg_one]
          norm_num
        have h2kr : (2 * (κ / r)) ^ ((d : ℝ) / 2 - 1) =
            (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * (κ / r) ^ ((d : ℝ) / 2 - 1) :=
          Real.mul_rpow two_pos.le (by positivity)
        rw [show c * ((2 * Real.pi) ^ (-((d : ℝ) / 2)) * 2 ^ (-((d : ℝ) / 2)) *
              c ^ (-((d : ℝ) / 2))) =
            (2 * Real.pi) ^ (-((d : ℝ) / 2)) * (c * c ^ (-((d : ℝ) / 2))) *
              2 ^ (-((d : ℝ) / 2)) by ring,
          hc_pow, hc_inv, h2kr]
        calc
          (2 * Real.pi) ^ (-((d : ℝ) / 2)) *
              ((2 : ℝ) ^ ((d : ℝ) / 2 - 1) * (κ / r) ^ ((d : ℝ) / 2 - 1)) *
              (2 : ℝ) ^ (-((d : ℝ) / 2))
              = (2 * Real.pi) ^ (-((d : ℝ) / 2)) * (κ / r) ^ ((d : ℝ) / 2 - 1) *
                  ((2 : ℝ) ^ ((d : ℝ) / 2 - 1) * (2 : ℝ) ^ (-((d : ℝ) / 2))) := by ring
          _ = (2 * Real.pi) ^ (-((d : ℝ) / 2)) * (κ / r) ^ ((d : ℝ) / 2 - 1) * (1 / 2) := by
              rw [h2_pow]
      have hu_pow : u ^ (-((d : ℝ) / 2)) = u ^ ((1 - (d : ℝ) / 2) - 1) := by congr 1; ring
      rw [show -(Module.finrank ℝ E : ℝ) / 2 = -((d : ℝ) / 2) from neg_div _ _]
      calc
        c * (Real.exp (-(κ ^ 2 * (c * u))) *
            ((4 * Real.pi * (c * u)) ^ (-((d : ℝ) / 2)) * Real.exp (-r ^ 2 / (4 * (c * u)))))
            = (c * ((2 * Real.pi) ^ (-((d : ℝ) / 2)) * 2 ^ (-((d : ℝ) / 2)) *
                c ^ (-((d : ℝ) / 2)))) * u ^ (-((d : ℝ) / 2)) *
                (Real.exp (-(κ ^ 2 * (c * u))) * Real.exp (-r ^ 2 / (4 * (c * u)))) := by
              rw [h4pi]; ring
        _ = (2 * Real.pi) ^ (-((d : ℝ) / 2)) * (κ / r) ^ ((d : ℝ) / 2 - 1) * (1 / 2) *
              (u ^ ((1 - (d : ℝ) / 2) - 1) * Real.exp (-(κ * r / 2) * (u + u⁻¹))) := by
            rw [hpre, hu_pow, hexp_mul]; ring
    rw [← integral_const_mul c (fun u : ℝ ↦ f (c * u)),
      setIntegral_congr_fun measurableSet_Ioi heq_integrand, integral_const_mul]
    ring

/-- At `κ = 1` with `dim E ≥ 2`, `G_{d,1}^{SP}` coincides everywhere with the unshifted
Euclidean Bessel potential kernel `ProbabilityTheory.besselKernel 2`. -/
theorem screenedPoissonKernel_one_eq_besselKernel (hdim : 2 ≤ Module.finrank ℝ E) (x : E) :
    screenedPoissonKernel 1 x = ProbabilityTheory.besselKernel 2 x := by
  rw [screenedPoissonKernel_eq_shiftedBesselKernel hdim one_pos x, one_pow,
    ProbabilityTheory.shiftedBesselKernel_one]

/-- Rescaling identity (`dim E ≥ 2`, `κ > 0`):
`G_{d,κ}^{SP}(x) = κ^{d - 2} G_2(κ x)`. -/
theorem screenedPoissonKernel_eq_besselKernel_smul (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ}
    (hκ : 0 < κ) (x : E) :
    screenedPoissonKernel κ x =
      κ ^ ((Module.finrank ℝ E : ℝ) - 2) * ProbabilityTheory.besselKernel 2 (κ • x) := by
  rw [← screenedPoissonKernel_one_eq_besselKernel hdim (κ • x)]
  by_cases hx : x = 0
  · subst hx
    simp [screenedPoissonKernel_zero]
  · have hκx : κ • x ≠ 0 := smul_ne_zero hκ.ne' hx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hκr : 0 < ‖κ • x‖ := norm_pos_iff.mpr hκx
    rw [screenedPoissonKernel_def, screenedPoissonKernel_def,
      screenedPoissonRadial_of_pos hκ hr, screenedPoissonRadial_of_pos one_pos hκr,
      norm_smul, Real.norm_of_nonneg hκ.le]
    simp only [Real.one_rpow, mul_one, one_mul]
    have hpow_r : (κ * ‖x‖) ^ (1 - (Module.finrank ℝ E : ℝ) / 2) =
        κ ^ (1 - (Module.finrank ℝ E : ℝ) / 2) * ‖x‖ ^ (1 - (Module.finrank ℝ E : ℝ) / 2) :=
      Real.mul_rpow hκ.le hr.le
    have hκ_comb :
        κ ^ ((Module.finrank ℝ E : ℝ) - 2) * κ ^ (1 - (Module.finrank ℝ E : ℝ) / 2) =
          κ ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) := by
      rw [← Real.rpow_add hκ]; congr 1; ring
    rw [hpow_r]
    calc
      (2 * Real.pi) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
          κ ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) * ‖x‖ ^ (1 - (Module.finrank ℝ E : ℝ) / 2) *
          Real.besselK ((Module.finrank ℝ E : ℝ) / 2 - 1) (κ * ‖x‖)
          = κ ^ ((Module.finrank ℝ E : ℝ) - 2) *
              ((2 * Real.pi) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
                (κ ^ (1 - (Module.finrank ℝ E : ℝ) / 2) *
                  ‖x‖ ^ (1 - (Module.finrank ℝ E : ℝ) / 2)) *
                Real.besselK ((Module.finrank ℝ E : ℝ) / 2 - 1) (κ * ‖x‖)) := by
            rw [← hκ_comb]; ring

/-- Rescaling identity to the Fourier-normalized Bessel potential kernel (`dim E ≥ 2`, `κ > 0`):
`G_{d,κ}^{SP}(x) = (2π)^{-d} κ^{d - 2} \widetilde{G}_2((κ / (2π)) • x)`. -/
theorem screenedPoissonKernel_eq_tauCeti_besselKernel_smul (hdim : 2 ≤ Module.finrank ℝ E)
    {κ : ℝ} (hκ : 0 < κ) (x : E) :
    screenedPoissonKernel κ x =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * κ ^ ((Module.finrank ℝ E : ℝ) - 2) *
        TauCeti.besselKernel 2 ((κ / (2 * Real.pi)) • x) := by
  rw [screenedPoissonKernel_eq_besselKernel_smul hdim hκ x,
    ProbabilityTheory.besselKernel_eq_smul_tauCeti 2 (κ • x), smul_smul, div_eq_inv_mul]
  ring

section MeasureAndFourier

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `L¹` integrability of `G_{d,κ}^{SP}` on `E` for `dim E ≥ 2` and `κ > 0`. -/
theorem integrable_screenedPoissonKernel (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 < κ) :
    Integrable (screenedPoissonKernel κ : E → ℝ) volume := by
  have heq : (screenedPoissonKernel κ : E → ℝ) = ProbabilityTheory.shiftedBesselKernel (κ ^ 2) 2 :=
    funext (screenedPoissonKernel_eq_shiftedBesselKernel hdim hκ)
  rw [heq]
  exact ProbabilityTheory.integrable_shiftedBesselKernel (sq_pos_of_pos hκ) zero_lt_two

/-- Exact total mass `∫_E G_{d,κ}^{SP}(x) dx = κ⁻²` for `dim E ≥ 2` and `κ > 0`. -/
theorem integral_screenedPoissonKernel (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 < κ) :
    ∫ x : E, screenedPoissonKernel κ x = (κ ^ 2)⁻¹ := by
  have heq : (screenedPoissonKernel κ : E → ℝ) = ProbabilityTheory.shiftedBesselKernel (κ ^ 2) 2 :=
    funext (screenedPoissonKernel_eq_shiftedBesselKernel hdim hκ)
  rw [heq, ProbabilityTheory.integral_shiftedBesselKernel (sq_pos_of_pos hκ) zero_lt_two]
  norm_num [Real.rpow_neg_one]

/-- Unitary-normalized Fourier transform of `G_{d,κ}^{SP}` (`dim E ≥ 2`, `κ > 0`):
`∫_E e^{-2π i ⟪x, ξ⟫} R_{d,κ}(‖x‖) dx = (κ² + 4π² ‖ξ‖²)⁻¹`. -/
theorem fourier_screenedPoissonKernel (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 < κ)
    (ξ : E) :
    𝓕 (fun x : E ↦ (screenedPoissonKernel κ x : ℂ)) ξ =
      (((κ ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  have heq : (fun x : E ↦ (screenedPoissonKernel κ x : ℂ)) =
      fun x : E ↦ (ProbabilityTheory.shiftedBesselKernel (κ ^ 2) 2 x : ℂ) := by
    ext x
    rw [screenedPoissonKernel_eq_shiftedBesselKernel hdim hκ x]
  rw [heq, ProbabilityTheory.fourier_shiftedBesselKernel (sq_pos_of_pos hκ) zero_lt_two ξ]
  norm_num [Real.rpow_neg_one]

/-- Angular-frequency Fourier transform of `G_{d,κ}^{SP}` (`dim E ≥ 2`, `κ > 0`):
`(2π)^{-d/2} ∫_E e^{-i ⟪x, p⟫} R_{d,κ}(‖x‖) dx = (2π)^{-d/2} (κ² + ‖p‖²)⁻¹`. -/
theorem angularFourier_screenedPoissonKernel (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 < κ)
    (p : E) :
    (((2 * Real.pi) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ x : E, Complex.exp (-Complex.I * (inner ℝ x p : ℂ)) * (screenedPoissonKernel κ x : ℂ) =
      (((2 * Real.pi) ^ (-((Module.finrank ℝ E : ℝ) / 2)) * (κ ^ 2 + ‖p‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hF := fourier_screenedPoissonKernel hdim hκ ((2 * Real.pi)⁻¹ • p)
  rw [Real.fourier_eq] at hF
  have hint_eq :
      ∫ x : E, Complex.exp (-Complex.I * (inner ℝ x p : ℂ)) * (screenedPoissonKernel κ x : ℂ) =
        ∫ v : E, Real.fourierChar (-⟪v, (2 * Real.pi)⁻¹ • p⟫) •
          (screenedPoissonKernel κ v : ℂ) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2
    rw [real_inner_smul_right]
    push_cast
    field_simp [Real.pi_ne_zero]
  have hnorm_sq : 4 * Real.pi ^ 2 * ‖(2 * Real.pi)⁻¹ • p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num]
    field_simp [Real.pi_ne_zero]
  rw [hint_eq, hF, hnorm_sq]
  push_cast
  rfl

end MeasureAndFourier

end BesselPotentialIdentification

/-! ### 5. Integral kernel of `(-Δ + κ²)⁻¹` on `L²(E)` and `C_c²(E)` -/

section Resolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `κ > 0`, `-κ²` lies in the resolvent set of `-MeasureTheory.freeLaplacian E`. -/
theorem neg_sq_mem_resolventSet_neg_freeLaplacian {κ : ℝ} (hκ : 0 < κ) :
    -((κ ^ 2 : ℝ) : ℂ) ∈ (-MeasureTheory.freeLaplacian E).resolventSet := by
  have hpos := MeasureTheory.ofReal_pos_mem_resolventSet_freeLaplacian E (sq_pos_of_pos hκ)
  rwa [LinearPMap.mem_resolventSet_neg_iff]

private lemma neg_resolvent_neg_freeLaplacian_eq {κ : ℝ} (hκ : 0 < κ)
    (f : Lp ℂ 2 (volume : Measure E)) :
    -((-MeasureTheory.freeLaplacian E).resolvent (-((κ ^ 2 : ℝ) : ℂ)) f) =
      (MeasureTheory.freeLaplacian E).resolvent ((κ ^ 2 : ℝ) : ℂ) f := by
  have hpos := MeasureTheory.ofReal_pos_mem_resolventSet_freeLaplacian E (sq_pos_of_pos hκ)
  rw [LinearPMap.resolvent_neg hpos, neg_apply, neg_neg]

private lemma ae_integrable_screenedPoissonKernel_smul {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 < κ) (f : Lp F 2 (volume : Measure E)) :
    ∀ᵐ x ∂(volume : Measure E),
      Integrable (fun y : E ↦ screenedPoissonKernel κ (x - y) • f y) volume := by
  have hG : Integrable (screenedPoissonKernel κ : E → ℝ) volume :=
    integrable_screenedPoissonKernel hdim hκ
  have h_ball : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure E), x ∈ Metric.ball (0 : E) n →
      Integrable (fun y : E ↦ screenedPoissonKernel κ (x - y) • f y) volume := by
    intro n
    have hprod := TauCeti.integrable_convolution_integrand_restrict (p := 2) hG (Lp.memLp f)
      (s := Metric.ball (0 : E) n) measure_ball_lt_top
    have hright := hprod.prod_right_ae
    rw [ae_restrict_iff' measurableSet_ball] at hright
    filter_upwards [hright] with x hx hmem
    have hx'' : Integrable (fun y : E ↦
        screenedPoissonKernel κ (x - y) • f (x - (x - y))) volume :=
      ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
        (Homeomorph.subLeft x).measurableEmbedding).mpr (hx hmem)
    simpa only [sub_sub_cancel] using hx''
  filter_upwards [ae_all_iff.mpr h_ball] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (by simpa [Metric.mem_ball, dist_zero_right] using hn)

/-- Complex `L²(E; ℂ)` resolvent kernel representation (`dim E ≥ 2`, `κ > 0`):
`(-Δ + κ²)⁻¹ f = G_{d,κ}^{SP} ⋆ f` in `L²(E; ℂ)`. -/
theorem resolvent_neg_freeLaplacian_eq_convolutionLp (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ}
    (hκ : 0 < κ) (f : Lp ℂ 2 (volume : Measure E)) :
    -((-MeasureTheory.freeLaplacian E).resolvent (-((κ ^ 2 : ℝ) : ℂ)) f) =
      TauCeti.convolutionLp ENNReal.ofNat_ne_top (screenedPoissonKernel κ) volume f := by
  rw [neg_resolvent_neg_freeLaplacian_eq hκ f]
  have hc_nspec : ((κ ^ 2 : ℝ) : ℂ) ∉ (MeasureTheory.freeLaplacian E).spectrum := by
    rw [LinearPMap.mem_spectrum_iff, not_not]
    exact MeasureTheory.ofReal_pos_mem_resolventSet_freeLaplacian E (sq_pos_of_pos hκ)
  rw [MeasureTheory.resolvent_freeLaplacian_eq_fourierMultiplierCLM hc_nspec]
  let m : Lp ℂ ∞ (volume : Measure E) :=
    (MeasureTheory.memLp_top_freeLaplacianResolventSymbol E hc_nspec).toLp
      (fun ξ : E ↦ ((((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + ((κ ^ 2 : ℝ) : ℂ))⁻¹)
  have hm_ae : m =ᵐ[volume] 𝓕 (fun x : E ↦ (screenedPoissonKernel κ x : ℂ)) := by
    filter_upwards [(MeasureTheory.memLp_top_freeLaplacianResolventSymbol E hc_nspec).coeFn_toLp]
      with ξ hξ
    rw [hξ, fourier_screenedPoissonKernel hdim hκ ξ]
    push_cast
    congr 1
    ring
  have hconv :=
    TauCeti.PDE.convolutionLp_eq_fourierMultiplierCLM
      (integrable_screenedPoissonKernel hdim hκ) hm_ae
  exact (congrFun (congrArg DFunLike.coe hconv) f).symm

/-- Almost-everywhere pointwise convolution integral for the complex `L²(E; ℂ)` resolvent
(`dim E ≥ 2`, `κ > 0`). -/
theorem ae_integrable_and_resolvent_neg_freeLaplacian_eq_integral
    (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 < κ) (f : Lp ℂ 2 (volume : Measure E)) :
    ∀ᵐ x ∂(volume : Measure E),
      Integrable (fun y : E ↦
        (screenedPoissonRadial (Module.finrank ℝ E) κ ‖x - y‖ : ℂ) * f y) volume ∧
      (((-((-MeasureTheory.freeLaplacian E).resolvent (-((κ ^ 2 : ℝ) : ℂ)) f) :
          Lp ℂ 2 volume) : E → ℂ) x) =
        ∫ y : E, (screenedPoissonRadial (Module.finrank ℝ E) κ ‖x - y‖ : ℂ) * f y := by
  have hL2 := resolvent_neg_freeLaplacian_eq_convolutionLp hdim hκ f
  have hG : Integrable (screenedPoissonKernel κ : E → ℝ) volume :=
    integrable_screenedPoissonKernel hdim hκ
  have hint_ae := ae_integrable_screenedPoissonKernel_smul hdim hκ f
  have hconv_ae :=
    TauCeti.convolutionLp_ae_eq_convolution_coeFn ENNReal.ofNat_ne_top hG f
  filter_upwards [Lp.ext_iff.mp hL2, hint_ae, hconv_ae] with x hx_eq hx_int hx_conv
  have hx_int' :
      Integrable (fun y : E ↦
        (screenedPoissonRadial (Module.finrank ℝ E) κ ‖x - y‖ : ℂ) * f y) volume := by
    simpa only [screenedPoissonKernel_def, Complex.real_smul] using hx_int
  refine ⟨hx_int', ?_⟩
  rw [hx_eq, hx_conv]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, screenedPoissonKernel_def,
    Complex.real_smul]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun t : E ↦ (screenedPoissonRadial (Module.finrank ℝ E) κ ‖t‖ : ℂ) * f (x - t))
    (volume : Measure E) x
  simpa only [sub_sub_cancel] using hsub.symm

/-- Equivalence `(-Δ + κ²) u = f ↔ u = G_{d,κ}^{SP} ⋆ f` for `u ∈ H²(E; ℂ)` and
`f ∈ L²(E; ℂ)` (`dim E ≥ 2`, `κ > 0`). -/
theorem neg_freeLaplacian_add_smul_eq_iff_eq_convolutionLp
    (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 < κ)
    (u : (-MeasureTheory.freeLaplacian E).domain) (f : Lp ℂ 2 (volume : Measure E)) :
    (-MeasureTheory.freeLaplacian E) u + ((κ ^ 2 : ℝ) : ℂ) • (u : Lp ℂ 2 volume) = f ↔
      (u : Lp ℂ 2 volume) =
        TauCeti.convolutionLp ENNReal.ofNat_ne_top (screenedPoissonKernel κ) volume f := by
  have hz : -((κ ^ 2 : ℝ) : ℂ) ∈ (-MeasureTheory.freeLaplacian E).resolventSet :=
    neg_sq_mem_resolventSet_neg_freeLaplacian hκ
  have hres := LinearPMap.isResolventAt_resolvent hz
  rw [← resolvent_neg_freeLaplacian_eq_convolutionLp hdim hκ f]
  constructor
  · intro h
    have hneg :
        (-((κ ^ 2 : ℝ) : ℂ)) • (u : Lp ℂ 2 volume) - (-MeasureTheory.freeLaplacian E) u = -f := by
      rw [neg_smul, ← h]
      abel
    have hu := hres.apply_smul_sub u
    rw [hneg, map_neg] at hu
    simpa only [neg_neg] using hu.symm
  · intro h
    have hmem := hres.mem_domain (-f)
    have hsm := hres.smul_sub_apply (-f)
    have hu_coe :
        ((-MeasureTheory.freeLaplacian E).resolvent (-((κ ^ 2 : ℝ) : ℂ))) (-f) =
          (u : Lp ℂ 2 volume) := by
      rw [map_neg]
      exact h.symm
    have hu_eq :
        (⟨((-MeasureTheory.freeLaplacian E).resolvent (-((κ ^ 2 : ℝ) : ℂ))) (-f), hmem⟩ :
          (-MeasureTheory.freeLaplacian E).domain) = u :=
      Subtype.ext hu_coe
    rw [hu_eq, hu_coe, neg_smul] at hsm
    have hsm' : (-MeasureTheory.freeLaplacian E) u + ((κ ^ 2 : ℝ) : ℂ) • (u : Lp ℂ 2 volume) =
        -(-(((κ ^ 2 : ℝ) : ℂ) • (u : Lp ℂ 2 volume)) - (-MeasureTheory.freeLaplacian E) u) := by
      abel
    rw [hsm', hsm, neg_neg]

/-- Real `L²(E; ℝ)` resolvent kernel representation (`dim E ≥ 2`, `κ > 0`):
for `f ∈ L²(E; ℝ)`, the unique solution `u = (-Δ + κ²)⁻¹ f ∈ H²(E; ℝ)` satisfies
`u = G_{d,κ}^{SP} ⋆ f` almost everywhere. -/
theorem laplacianH2_resolvent_ae_eq_convolutionLp (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ}
    (hκ : 0 < κ)
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : TopologicalSpace.Opens E) : Set E))) :
    (((TauCeti.LaplacianH2Space.negLaplacianAddConstCLE (E := E)
        (sq_pos_of_pos hκ)).symm f).toL2CLM : E → ℝ) =ᵐ[volume]
      TauCeti.convolutionLp ENNReal.ofNat_ne_top (screenedPoissonKernel κ) volume
        (TauCeti.castLpₗᵢ (𝕜 := ℝ)
          (TopologicalSpace.Opens.coe_top (α := E) ▸ Measure.restrict_univ) f) := by
  set u :=
    (TauCeti.LaplacianH2Space.negLaplacianAddConstCLE (E := E) (sq_pos_of_pos hκ)).symm f
  have hrep :=
    ProbabilityTheory.toL2CLM_eq_convolutionLp_shiftedBesselKernel_negLaplacianAddConstCLM
      (sq_pos_of_pos hκ) u
  have happ : u.negLaplacianAddConstCLM (κ ^ 2) = f :=
    TauCeti.LaplacianH2Space.negLaplacianAddConstCLE_apply_symm_apply (sq_pos_of_pos hκ) f
  have hker :
      ProbabilityTheory.shiftedBesselKernel (κ ^ 2) 2 = (screenedPoissonKernel κ : E → ℝ) :=
    (funext (screenedPoissonKernel_eq_shiftedBesselKernel hdim hκ)).symm
  rw [happ, hker] at hrep
  exact hrep

/-- Almost-everywhere pointwise convolution integral for the real `L²(E; ℝ)` resolvent
(`dim E ≥ 2`, `κ > 0`). -/
theorem ae_integrable_and_laplacianH2_resolvent_eq_integral
    (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 < κ)
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : TopologicalSpace.Opens E) : Set E))) :
    ∀ᵐ x ∂(volume : Measure E),
      Integrable (fun y : E ↦
        screenedPoissonRadial (Module.finrank ℝ E) κ ‖x - y‖ *
          (TauCeti.castLpₗᵢ (𝕜 := ℝ)
            (TopologicalSpace.Opens.coe_top (α := E) ▸ Measure.restrict_univ) f :
            E → ℝ) y) volume ∧
      ((((TauCeti.LaplacianH2Space.negLaplacianAddConstCLE (E := E)
          (sq_pos_of_pos hκ)).symm f).toL2CLM : E → ℝ) x) =
        ∫ y : E, screenedPoissonRadial (Module.finrank ℝ E) κ ‖x - y‖ *
          (TauCeti.castLpₗᵢ (𝕜 := ℝ)
            (TopologicalSpace.Opens.coe_top (α := E) ▸ Measure.restrict_univ) f :
            E → ℝ) y := by
  let g :=
    TauCeti.castLpₗᵢ (𝕜 := ℝ)
      (TopologicalSpace.Opens.coe_top (α := E) ▸ Measure.restrict_univ) f
  have hL2 := laplacianH2_resolvent_ae_eq_convolutionLp hdim hκ f
  have hG : Integrable (screenedPoissonKernel κ : E → ℝ) volume :=
    integrable_screenedPoissonKernel hdim hκ
  have hint_ae := ae_integrable_screenedPoissonKernel_smul hdim hκ g
  have hconv_ae :=
    TauCeti.convolutionLp_ae_eq_convolution_coeFn ENNReal.ofNat_ne_top hG g
  filter_upwards [hL2, hint_ae, hconv_ae] with x hx_eq hx_int hx_conv
  have hx_int' :
      Integrable (fun y : E ↦
        screenedPoissonRadial (Module.finrank ℝ E) κ ‖x - y‖ * g y) volume := by
    simpa only [screenedPoissonKernel_def, smul_eq_mul] using hx_int
  refine ⟨hx_int', ?_⟩
  rw [hx_eq, hx_conv]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    screenedPoissonKernel_def]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun t : E ↦ screenedPoissonRadial (Module.finrank ℝ E) κ ‖t‖ * g (x - t))
    (volume : Measure E) x
  simpa only [sub_sub_cancel] using hsub.symm

/-- Classical `C_c²` fundamental solution identity (`dim E ≥ 2`, `κ > 0`):
for every `φ ∈ C_c²(E; ℝ)` and every `x : E`,
`∫_E R_{d,κ}(‖x - y‖) (κ² φ(y) - Δ φ(y)) dy = φ(x)`. -/
theorem integral_screenedPoissonRadial_mul_sub_laplacian (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ}
    (hκ : 0 < κ) {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (x : E) :
    ∫ y : E, screenedPoissonRadial (Module.finrank ℝ E) κ ‖x - y‖ * (κ ^ 2 * φ y - Δ φ y) =
      φ x := by
  have hres := ProbabilityTheory.shiftedBesselKernel_two_conv_sub_laplacian
    (sq_pos_of_pos hκ) hφ hc x
  have heq :
      (fun y : E ↦
          screenedPoissonRadial (Module.finrank ℝ E) κ ‖x - y‖ * (κ ^ 2 * φ y - Δ φ y)) =
        fun y : E ↦
          ProbabilityTheory.shiftedBesselKernel (κ ^ 2) 2 (x - y) * (κ ^ 2 * φ y - Δ φ y) := by
    ext y
    rw [← screenedPoissonKernel_def, screenedPoissonKernel_eq_shiftedBesselKernel hdim hκ]
  rw [heq, hres]

end Resolvent

/-! ### 6. Three-dimensional Yukawa formula, positivity witness, and `d = 1` boundary -/

section Witnesses

/-- Three-dimensional radial Yukawa formula: for `κ > 0` and `r > 0`,
`R_{3,κ}(r) = exp (-κ r) / (4π r)`. -/
theorem screenedPoissonRadial_three_eq {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    screenedPoissonRadial 3 κ r = Real.exp (-κ * r) / (4 * Real.pi * r) := by
  rw [screenedPoissonRadial_of_pos hκ hr]
  have hnu : ((3 : ℕ) : ℝ) / 2 - 1 = 1 / 2 := by norm_num
  have hk_half := Real.sqrt_mul_exp_mul_besselK_one_half (mul_pos hκ hr)
  have hK :
      Real.besselK (1 / 2) (κ * r) =
        Real.sqrt (Real.pi / (2 * (κ * r))) * Real.exp (-(κ * r)) := by
    have hsqrt_pos : 0 < Real.sqrt (2 * (κ * r) / Real.pi) := by positivity
    have heq : Real.besselK (1 / 2) (κ * r) =
        (Real.sqrt (2 * (κ * r) / Real.pi))⁻¹ * Real.exp (-(κ * r)) := by
      have hexp_ne : Real.exp (κ * r) ≠ 0 := (Real.exp_pos _).ne'
      calc
        Real.besselK (1 / 2) (κ * r)
            = (Real.sqrt (2 * (κ * r) / Real.pi) * Real.exp (κ * r))⁻¹ *
                (Real.sqrt (2 * (κ * r) / Real.pi) * Real.exp (κ * r) *
                  Real.besselK (1 / 2) (κ * r)) := by
                field_simp [hsqrt_pos.ne', hexp_ne]
        _ = (Real.sqrt (2 * (κ * r) / Real.pi) * Real.exp (κ * r))⁻¹ * 1 := by rw [hk_half]
        _ = (Real.sqrt (2 * (κ * r) / Real.pi))⁻¹ * Real.exp (-(κ * r)) := by
            rw [mul_one, mul_inv, Real.exp_neg]
    rw [heq, Real.sqrt_div (by positivity), inv_div, ← Real.sqrt_div (by positivity),
      show Real.pi / (2 * (κ * r)) = Real.pi / (2 * (κ * r)) by rfl]
  rw [hnu, hK]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_simp :
      (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * κ ^ (1 / 2 : ℝ) * r ^ (1 - 3 / 2 : ℝ) *
          (Real.sqrt (Real.pi / (2 * (κ * r))) * Real.exp (-(κ * r))) =
        Real.exp (-κ * r) / (4 * Real.pi * r) := by
    rw [show Real.pi / (2 * (κ * r)) = Real.pi * 2⁻¹ * κ⁻¹ * r⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_neg_one 2, ← Real.rpow_neg_one κ, ← Real.rpow_neg_one r,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hκ.le, ← Real.rpow_mul hr.le]
    have h2pi_split : (2 * Real.pi) ^ (-(3 / 2 : ℝ)) =
        (2 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.pi ^ (-(3 / 2 : ℝ)) :=
      Real.mul_rpow two_pos.le hpi.le
    have h2_pow : (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (2 : ℝ) ^ (-1 * (1 / 2 : ℝ)) = (4 : ℝ)⁻¹ := by
      rw [← Real.rpow_add two_pos]
      norm_num
    have hpi_pow : Real.pi ^ (-(3 / 2 : ℝ)) * Real.pi ^ (1 / 2 : ℝ) = Real.pi⁻¹ := by
      rw [← Real.rpow_add hpi, show -(3 / 2 : ℝ) + 1 / 2 = -1 by norm_num, Real.rpow_neg_one]
    have hκ_pow : κ ^ (1 / 2 : ℝ) * κ ^ (-1 * (1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hκ]
      norm_num
    have hr_pow : r ^ (1 - 3 / 2 : ℝ) * r ^ (-1 * (1 / 2 : ℝ)) = r⁻¹ := by
      rw [← Real.rpow_add hr, show (1 - 3 / 2 : ℝ) + -1 * (1 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    rw [h2pi_split, show -(κ * r) = -κ * r by ring]
    calc
      (2 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.pi ^ (-(3 / 2 : ℝ)) * κ ^ (1 / 2 : ℝ) *
          r ^ (1 - 3 / 2 : ℝ) *
          (Real.pi ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-1 * (1 / 2 : ℝ)) * κ ^ (-1 * (1 / 2 : ℝ)) *
            r ^ (-1 * (1 / 2 : ℝ)) * Real.exp (-κ * r))
          = ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * (2 : ℝ) ^ (-1 * (1 / 2 : ℝ))) *
              (Real.pi ^ (-(3 / 2 : ℝ)) * Real.pi ^ (1 / 2 : ℝ)) *
              (κ ^ (1 / 2 : ℝ) * κ ^ (-1 * (1 / 2 : ℝ))) *
              (r ^ (1 - 3 / 2 : ℝ) * r ^ (-1 * (1 / 2 : ℝ))) * Real.exp (-κ * r) := by ring
      _ = 4⁻¹ * Real.pi⁻¹ * 1 * r⁻¹ * Real.exp (-κ * r) := by
          rw [h2_pow, hpi_pow, hκ_pow, hr_pow]
      _ = Real.exp (-κ * r) / (4 * Real.pi * r) := by ring
  simpa only [show ((3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) by norm_num] using hsqrt_simp

/-- Three-dimensional Yukawa kernel coincides everywhere with `shiftedBesselKernel (κ²) 2` on
any 3-dimensional real inner product space `E`. -/
theorem screenedPoissonKernel_three_eq_shiftedBesselKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : Module.finrank ℝ E = 3)
    {κ : ℝ} (hκ : 0 < κ) (x : E) :
    screenedPoissonKernel κ x = ProbabilityTheory.shiftedBesselKernel (κ ^ 2) 2 x :=
  screenedPoissonKernel_eq_shiftedBesselKernel (by omega) hκ x

/-- Three-dimensional spatial Yukawa formula on any 3-dimensional real inner product space `E`:
`G_{3,κ}^{SP}(x) = if x = 0 then 0 else exp (-κ ‖x‖) / (4π ‖x‖)`. -/
theorem screenedPoissonKernel_three_eq_ite {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq E]
    (hdim : Module.finrank ℝ E = 3) {κ : ℝ} (hκ : 0 < κ) (x : E) :
    screenedPoissonKernel κ x =
      if x = 0 then 0 else Real.exp (-κ * ‖x‖) / (4 * Real.pi * ‖x‖) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, screenedPoissonKernel_def, hdim]
    exact screenedPoissonRadial_three_eq hκ (norm_pos_iff.mpr hx)

/-- Non-vacuity witness at `d = 2`, `κ = 1`, `r = 1`: `0 < R_{2,1}(1)`. -/
theorem screenedPoissonRadial_two_one_pos : 0 < screenedPoissonRadial 2 1 1 :=
  screenedPoissonRadial_pos one_pos one_pos

/-- Non-vacuity witness at `d = 2`, `κ = 1`, `r = 1`: `R_{2,1}'(1) < 0`. -/
theorem deriv_screenedPoissonRadial_two_one_neg : deriv (screenedPoissonRadial 2 1) 1 < 0 :=
  deriv_screenedPoissonRadial_neg 2 one_pos one_pos

/-- Non-vacuity witness at `d = 2`, `κ = 1`: for all `r > 0`,
`r⁻¹ < -(d/dr) log |R_{2,1}'(r)|`. -/
theorem inv_lt_neg_deriv_log_abs_deriv_screenedPoissonRadial_two_one {r : ℝ} (hr : 0 < r) :
    r⁻¹ < -deriv (fun s : ℝ ↦ Real.log |deriv (screenedPoissonRadial 2 1) s|) r := by
  have h := div_lt_neg_deriv_log_abs_deriv_screenedPoissonRadial 2 one_pos hr
  rwa [show (((2 : ℕ) : ℝ) - 1) / r = r⁻¹ by norm_num] at h

/-- Dimensional boundary at `d = 1`: on `ℝ`, `G_2^{(κ²)}(0) = (2 κ)⁻¹` for `κ > 0`. -/
theorem shiftedBesselKernel_real_zero_eq {κ : ℝ} (hκ : 0 < κ) :
    ProbabilityTheory.shiftedBesselKernel (κ ^ 2) 2 (0 : ℝ) = (2 * κ)⁻¹ := by
  rw [ProbabilityTheory.shiftedBesselKernel_def,
    show (Real.Gamma ((2 : ℝ) / 2))⁻¹ = 1 by norm_num, one_mul]
  have heq : EqOn
      (fun t : ℝ ↦ t ^ ((2 : ℝ) / 2 - 1) * Real.exp (-(κ ^ 2 * t)) *
        TauCeti.heatKernel t (0 : ℝ))
      (fun t : ℝ ↦ (4 * Real.pi) ^ (-(1 / 2 : ℝ)) *
        (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(κ ^ 2 * t)))) (Ioi 0) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := ht
    have ht0_pow : t ^ ((2 : ℝ) / 2 - 1) = 1 := by norm_num
    rw [ht0_pow, one_mul, TauCeti.heatKernel_apply, norm_zero, zero_pow two_ne_zero, neg_zero,
      zero_div, Real.exp_zero, mul_one, Module.finrank_self, Nat.cast_one,
      Real.mul_rpow (by positivity) ht0.le]
    simp only [neg_div]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
  let f : ℝ → ℝ := fun t ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-t)
  have hsub :
      ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(κ ^ 2 * t)) =
        κ⁻¹ * ∫ u in Ioi (0 : ℝ), f u := by
    have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
    have hscale := Measure.integral_comp_mul_left (g := (Ioi (0 : ℝ)).indicator f) (κ ^ 2)
    have hcomp :
        (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator f (κ ^ 2 * t)) =
          (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦
            κ⁻¹ * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(κ ^ 2 * t)))) := by
      ext t
      by_cases ht : 0 < t
      · rw [indicator_of_mem (mul_pos hκ2 ht), indicator_of_mem ht]
        dsimp only [f]
        have hκ_pow : (κ ^ 2) ^ (-(1 / 2 : ℝ)) = κ⁻¹ := by
          rw [← Real.rpow_natCast κ 2, ← Real.rpow_mul hκ.le]; norm_num [Real.rpow_neg_one]
        rw [Real.mul_rpow hκ2.le ht.le, hκ_pow]; ring
      · have hκ2t : ¬ (0 < κ ^ 2 * t) := fun h ↦ ht (pos_of_mul_pos_right h hκ2.le)
        simp [ht, hκ2t]
    rw [hcomp, abs_of_pos (inv_pos.mpr hκ2), integral_indicator measurableSet_Ioi,
      integral_indicator measurableSet_Ioi] at hscale
    have h2 : κ ^ 2 * ∫ t in Ioi (0 : ℝ), κ⁻¹ * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(κ ^ 2 * t))) =
        ∫ u in Ioi (0 : ℝ), f u := by
      have hs := congrArg (fun z : ℝ ↦ κ ^ 2 * z) hscale
      dsimp only [smul_eq_mul] at hs
      rwa [← mul_assoc, mul_inv_cancel₀ hκ2.ne', one_mul] at hs
    rw [integral_const_mul] at h2
    calc
      ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(κ ^ 2 * t))
          = κ⁻¹ * (κ ^ 2 * (κ⁻¹ *
              ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(κ ^ 2 * t)))) := by
            field_simp [hκ.ne']
      _ = κ⁻¹ * ∫ u in Ioi (0 : ℝ), f u := by rw [h2]
  have hf_gamma : ∫ u in Ioi (0 : ℝ), f u = Real.Gamma (1 / 2) := by
    rw [Real.Gamma_eq_integral (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [f]; rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, mul_comm]
  have h4pi : (4 * Real.pi) ^ (-(1 / 2 : ℝ)) = (2 * Real.sqrt Real.pi)⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      show (4 * Real.pi) = 2 ^ 2 * Real.pi by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le]
  rw [hsub, hf_gamma, Real.Gamma_one_half_eq, h4pi]
  field_simp [hκ.ne', Real.sqrt_ne_zero'.mpr Real.pi_pos]

/-- At `d = 1`, `R_{1,κ}(0) = 0` for all `κ : ℝ`. -/
@[simp]
theorem screenedPoissonRadial_one_zero (κ : ℝ) : screenedPoissonRadial 1 κ 0 = 0 := by
  rw [screenedPoissonRadial_def, mul_zero, besselK_of_nonpos _ le_rfl, mul_zero]

/-- Sharpness of `d ≥ 2`: on `ℝ` (`dim ℝ = 1`), `R_{1,κ}(‖0‖) ≠ G_2^{(κ²)}(0)` for `κ > 0`. -/
theorem screenedPoissonKernel_real_zero_ne_shiftedBesselKernel {κ : ℝ} (hκ : 0 < κ) :
    screenedPoissonRadial 1 κ ‖(0 : ℝ)‖ ≠
      ProbabilityTheory.shiftedBesselKernel (κ ^ 2) 2 (0 : ℝ) := by
  rw [norm_zero, screenedPoissonRadial_one_zero, shiftedBesselKernel_real_zero_eq hκ]
  exact ne_of_lt (inv_pos.mpr (by positivity))

end Witnesses

end PaperLib.Analysis.PDE
