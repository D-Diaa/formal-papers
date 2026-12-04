/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge.MobiusCycleInversion
public import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Holomorphic Disk Cauchy Extraction, Bergman–Petersson Bounds, and Beurling–Fejér Hinge Majorants

This module develops classical holomorphic disk and bidisk Cauchy integral coefficient extraction,
sharp radial disk Bergman `L¹`/`L²` reproducing kernel bounds, explicit Bergman, Parseval, and
Petersson sup-envelope norm estimates for Möbius-deconvolved linear functionals
`∑_{m ≤ M} w(m) b(m)` of divisor-summed modular generating series against Eisenstein constant-term
and logarithmic-derivative main terms, and non-negative Fejér and Beurling–Selberg hinge majorant
inequalities isolating prime and prime-power contributions cleanly from composite divisor terms,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Holomorphic disk and bidisk Cauchy coefficient extraction**: The circle integral extractor
   `cauchyDiskCoeff F r m = (2πi)⁻¹ ∮_{|z|=r} z^{-(m+1)} F(z) dz` equals the `m`-th Taylor
   coefficient `(m!)⁻¹ F^{(m)}(0)`, is invariant across radii `0 < r < R`, extracts
   `(UpperHalfPlane.qExpansion h ϕ).coeff m` from `UpperHalfPlane.cuspFunction h ϕ`, and satisfies
   circle `L¹`, disk sup-norm, and iterated bidisk `cauchyBidiskCoeff` Cauchy estimates.
2. **Sharp radial disk Bergman `L¹` and `L²` bounds**: Polar integration over `[0, R] × [0, 2π]`
   establishes the `L¹` area bound with constant `(m + 2) / (2π R^{m + 2})` and the sharp `A²(D_R)`
   Bergman reproducing bound `‖a_m‖² ≤ ((m + 1) / (π R^{2m + 2})) * diskBergmanL2Sq F R`.
3. **Möbius-deconvolved linear functionals and Eisenstein–Petersson bounds**: Adjoint divisor
   reciprocity rewrites `∑_{m ≤ M} w(m) b(m)` via `dualMobiusWeight χ w M n`; twisted Eisenstein +
   logarithmic-derivative coefficients `eisensteinLogDerivSeriesCoeff` deconvolve in closed form to
   `m^r (c₀ + c₁ Λ(m))`; and the cuspidal remainder is controlled in `L²` by `diskBergmanL2Sq`,
   horizontal-line Parseval integrals, and the weight-`k` Petersson sup-envelope at optimal Hecke
   height `y = h / (2πM)`.
4. **Non-negative Fejér kernels and Beurling–Selberg hinge majorants**: Positivity and peak
   evaluation of `fejerKernel K θ`, the quadratic Beurling–Fejér majorant
   `beurlingQuadHingeMajorant δ x = (x + δ)² / (4δ) ≥ max(x, 0)` with exact `L¹` excess `δ² / 6`
   on `[-δ, δ]`, and two-sided ramp majorants/minorants for `1_{[0, ∞)}`.
5. **Clean isolation of prime and prime-power terms from composites**: Vanishing of `Λ(m)` on
   multi-prime composites splits `∑_{m ≤ M} w(m) Λ(m)` into primes plus higher prime powers `p^k`
   (`k ≥ 2`), with an explicit `√M log M` bound on the higher prime-power tail and a two-sided
   Beurling–Fejér hinge sandwich isolating pure prime contributions.

## Main definitions

* `cauchyDiskCoeff`, `cauchyBidiskCoeff`, `diskBergmanL1`, `diskBergmanL2Sq`: Cauchy circle and
  bidisk extractors and polar disk Bergman `L¹`/`L²` functionals.
* `deconvLinearFunctional`, `dualMobiusWeight`, `eisensteinLogDerivSeriesCoeff`: Möbius-deconvolved
  linear forms, adjoint divisor weights, and Eisenstein + `L'/L` generating coefficients.
* `fejerKernel`, `posHinge`, `beurlingQuadHingeMajorant`, `fejerRampStepMajorant`,
  `fejerRampStepMinorant`: non-negative Fejér and Beurling–Selberg hinge majorants and minorants.

## Main results

* `cauchyDiskCoeff_eq_iteratedDeriv`, `cauchyDiskCoeff_cuspFunction_eq_qExpansion_coeff`,
  `norm_cauchyBidiskCoeff_le_sup`, `norm_sq_taylorCoeff_le_diskBergmanL2Sq`: Cauchy extraction and
  sharp Bergman `A²(D_R)` reproducing bounds.
* `deconvLinearFunctional_eq_dual_sum`, `mobiusCycleDeconv_eisensteinLogDerivSeriesCoeff`,
  `norm_sq_deconvLinearFunctional_sub_le_diskBergman`,
  `norm_sq_deconvLinearFunctional_sub_le_petersson`: adjoint reciprocity, Eisenstein `L'/L`
  deconvolution, and Bergman/Petersson linear-functional bounds.
* `posHinge_le_beurlingQuadHingeMajorant`, `integral_beurlingQuadHingeMajorant_sub_posHinge`,
  `sum_higher_primePow_vonMangoldt_le`, `prime_hinge_majorant_minorant_sandwich`: Beurling–Fejér
  hinge majorant optimality, explicit `√M log M` prime-power bound, and prime isolation sandwich.

## References

* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
* J. D. Vaaler, *Some extremal functions in Fourier analysis*, Bull. Amer. Math. Soc. (N.S.) **12**
  (1985), 183–216.
* H. L. Montgomery, *Ten Lectures on the Interface Between Analytic Number Theory and Harmonic
  Analysis*, CBMS Regional Conference Series in Mathematics **84**, Amer. Math. Soc. (1994), Ch. 1.

## Tags

Cauchy integral formula, Bergman space, Petersson norm, Beurling-Selberg majorant, Fejér kernel,
Möbius deconvolution, von Mangoldt function
-/

public noncomputable section

open Finset Filter Function MeasureTheory Metric Set UpperHalfPlane intervalIntegral
open scoped ArithmeticFunction.Moebius ComplexConjugate Manifold Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge

/-! ### 1. Holomorphic Disk and Bidisk Cauchy Integral Coefficient Extraction -/

section CauchyDiskExtraction

/-- Normalized Cauchy circle integral coefficient extractor on `|z| = r`:
`a_m(F; r) = (2πi)⁻¹ ∮_{|z| = r} z^{-(m+1)} F(z) dz`. -/
@[expose]
def cauchyDiskCoeff (F : ℂ → ℂ) (r : ℝ) (m : ℕ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, r), (1 / z ^ (m + 1)) * F z

/-- Identification of `cauchyDiskCoeff` with `cauchyPowerSeries F 0 r m` evaluated at `1`. -/
theorem cauchyDiskCoeff_eq_cauchyPowerSeries (F : ℂ → ℂ) (r : ℝ) (m : ℕ) :
    cauchyDiskCoeff F r m = cauchyPowerSeries F 0 r m (fun _ ↦ 1) := by
  rw [cauchyPowerSeries_apply]
  simp only [cauchyDiskCoeff, sub_zero, one_div, smul_eq_mul, pow_succ, mul_inv_rev]
  congr 2
  ext z
  ring

private theorem circleIntegrable_inv_pow_mul {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Metric.sphere 0 R)) (n : ℕ) :
    CircleIntegrable (fun z ↦ (1 / z ^ (n + 1)) * f z) 0 R := by
  refine ContinuousOn.circleIntegrable hR.le
    ((continuousOn_const.div (continuousOn_id.pow (n + 1)) fun z hz ↦ ?_).mul hf)
  refine pow_ne_zero _ fun (hz0 : z = 0) ↦ hR.ne ?_
  rw [Metric.mem_sphere, dist_zero_right, hz0, norm_zero] at hz
  exact hz

/-- Linearity of `cauchyDiskCoeff` under subtraction of continuous functions on `|z| = R`. -/
theorem cauchyDiskCoeff_sub {F₁ F₂ : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (h₁ : ContinuousOn F₁ (Metric.sphere 0 R)) (h₂ : ContinuousOn F₂ (Metric.sphere 0 R))
    (n : ℕ) :
    cauchyDiskCoeff (F₁ - F₂) R n = cauchyDiskCoeff F₁ R n - cauchyDiskCoeff F₂ R n := by
  simp only [cauchyDiskCoeff, Pi.sub_apply, mul_sub]
  rw [← mul_sub, ← circleIntegral.integral_sub (circleIntegrable_inv_pow_mul hR h₁ n)
    (circleIntegrable_inv_pow_mul hR h₂ n)]

/-- **Cauchy Integral Coefficient Formula**: if `F` is continuous on the closed disk `|z| ≤ r`
(`r > 0`) and holomorphic on the open disk `|z| < r`, `cauchyDiskCoeff F r m` equals the `m`-th
Taylor coefficient `(m!)⁻¹ F^{(m)}(0)`. -/
theorem cauchyDiskCoeff_eq_iteratedDeriv {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : DiffContOnCl ℂ F (Metric.ball 0 r)) (m : ℕ) :
    cauchyDiskCoeff F r m = (m.factorial : ℂ)⁻¹ * iteratedDeriv m F 0 := by
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hint := DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hr m hF
  simp only [sub_zero, smul_eq_mul] at hint
  rw [cauchyDiskCoeff, hint, div_eq_mul_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h2pi,
    one_mul]

/-- Radius invariance of `cauchyDiskCoeff F r m` across all radii `0 < r < R` inside a disk of
holomorphy `Metric.ball 0 R`. -/
theorem cauchyDiskCoeff_radius_invariant {F : ℂ → ℂ} {R r₁ r₂ : ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R)) (hr₁ : 0 < r₁) (h₁ : r₁ < R)
    (hr₂ : 0 < r₂) (h₂ : r₂ < R) (m : ℕ) :
    cauchyDiskCoeff F r₁ m = cauchyDiskCoeff F r₂ m := by
  have hdc₁ : DiffContOnCl ℂ F (Metric.ball 0 r₁) :=
    (hF.mono (closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball h₁))).diffContOnCl
  have hdc₂ : DiffContOnCl ℂ F (Metric.ball 0 r₂) :=
    (hF.mono (closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball h₂))).diffContOnCl
  rw [cauchyDiskCoeff_eq_iteratedDeriv hr₁ hdc₁, cauchyDiskCoeff_eq_iteratedDeriv hr₂ hdc₂]

/-- **Modular `q`-Expansion Cauchy Extraction**: for any `h`-periodic holomorphic function
`ϕ : ℍ → ℂ` bounded at `i∞` and any radius `0 < r < 1`, `cauchyDiskCoeff` applied to
`UpperHalfPlane.cuspFunction h ϕ` extracts `(UpperHalfPlane.qExpansion h ϕ).coeff m`. -/
theorem cauchyDiskCoeff_cuspFunction_eq_qExpansion_coeff {ϕ : ℍ → ℂ} {h r : ℝ}
    (hh : 0 < h) (hper : Function.Periodic (ϕ ∘ UpperHalfPlane.ofComplex) h) (hhol : MDiff ϕ)
    (hbdd : IsBoundedAtImInfty ϕ) (hr₀ : 0 < r) (hr₁ : r < 1) (m : ℕ) :
    cauchyDiskCoeff (UpperHalfPlane.cuspFunction h ϕ) r m =
      (UpperHalfPlane.qExpansion h ϕ).coeff m := by
  have hdiff := UpperHalfPlane.differentiableOn_cuspFunction_ball hh hper hhol hbdd
  have hdc : DiffContOnCl ℂ (UpperHalfPlane.cuspFunction h ϕ) (Metric.ball 0 r) :=
    (hdiff.mono (closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball hr₁))).diffContOnCl
  rw [cauchyDiskCoeff_eq_iteratedDeriv hr₀ hdc, UpperHalfPlane.qExpansion_coeff]

/-- Circle `L¹` mean bound on `cauchyDiskCoeff F r m`. -/
theorem norm_cauchyDiskCoeff_le_circle_l1 (F : ℂ → ℂ) (r : ℝ) (m : ℕ) :
    ‖cauchyDiskCoeff F r m‖ ≤
      ((2 * Real.pi)⁻¹ * ∫ θ in 0..(2 * Real.pi), ‖F (circleMap 0 r θ)‖) * |r|⁻¹ ^ m := by
  rw [cauchyDiskCoeff_eq_cauchyPowerSeries]
  calc ‖cauchyPowerSeries F 0 r m (fun _ ↦ 1)‖
    _ ≤ ‖cauchyPowerSeries F 0 r m‖ * ∏ _i : Fin m, ‖(1 : ℂ)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖cauchyPowerSeries F 0 r m‖ := by simp
    _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ in 0..(2 * Real.pi), ‖F (circleMap 0 r θ)‖) * |r|⁻¹ ^ m :=
        norm_cauchyPowerSeries_le F 0 r m

/-- **Cauchy's Sup-Norm Estimate** on a circle of radius `r > 0`. -/
theorem norm_cauchyDiskCoeff_le_sup {F : ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn F (Metric.sphere 0 r))
    (hB : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖F z‖ ≤ B) (m : ℕ) :
    ‖cauchyDiskCoeff F r m‖ ≤ B / r ^ m := by
  have hcir : ∀ θ : ℝ, circleMap 0 r θ ∈ Metric.sphere (0 : ℂ) r := fun θ ↦ by
    simp [abs_of_pos hr]
  have hint : IntervalIntegrable (fun θ ↦ ‖F (circleMap 0 r θ)‖) volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuous_norm.comp_continuousOn hcont).comp (continuous_circleMap 0 r).continuousOn
      fun θ _ ↦ hcir θ
  have hmean : (2 * Real.pi)⁻¹ * ∫ θ in 0..(2 * Real.pi), ‖F (circleMap 0 r θ)‖ ≤ B := by
    have hle : ∫ θ in 0..(2 * Real.pi), ‖F (circleMap 0 r θ)‖ ≤ ∫ _θ in 0..(2 * Real.pi), B :=
      intervalIntegral.integral_mono_on Real.two_pi_pos.le hint intervalIntegrable_const
        fun θ _ ↦ hB _ (hcir θ)
    have hconst : ∫ _θ in 0..(2 * Real.pi), B = 2 * Real.pi * B := by simp [mul_comm]
    rw [hconst] at hle
    exact (inv_mul_le_iff₀ Real.two_pi_pos).mpr hle
  refine (norm_cauchyDiskCoeff_le_circle_l1 F r m).trans ?_
  rw [abs_of_pos hr, inv_pow, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hmean (by positivity)

/-- Iterated bidisk Cauchy coefficient extractor on `|z₁| = r₁, |z₂| = r₂`. -/
@[expose]
def cauchyBidiskCoeff (G : ℂ → ℂ → ℂ) (r₁ r₂ : ℝ) (m₁ m₂ : ℕ) : ℂ :=
  cauchyDiskCoeff (fun z₁ ↦ cauchyDiskCoeff (G z₁) r₂ m₂) r₁ m₁

/-- **Cauchy's Bidisk Sup-Norm Estimate**: if `G` is jointly continuous on
`|z₁| = r₁ × |z₂| = r₂` (`r₁, r₂ > 0`) and bounded by `B`, then
`‖cauchyBidiskCoeff G r₁ r₂ m₁ m₂‖ ≤ B / (r₁^{m₁} r₂^{m₂})`. -/
theorem norm_cauchyBidiskCoeff_le_sup {G : ℂ → ℂ → ℂ} {r₁ r₂ B : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hG : ContinuousOn G.uncurry (Metric.sphere (0 : ℂ) r₁ ×ˢ Metric.sphere (0 : ℂ) r₂))
    (hB : ∀ z₁ ∈ Metric.sphere (0 : ℂ) r₁, ∀ z₂ ∈ Metric.sphere (0 : ℂ) r₂, ‖G z₁ z₂‖ ≤ B)
    (m₁ m₂ : ℕ) :
    ‖cauchyBidiskCoeff G r₁ r₂ m₁ m₂‖ ≤ B / (r₁ ^ m₁ * r₂ ^ m₂) := by
  have hcir₁ : ∀ θ : ℝ, circleMap 0 r₁ θ ∈ Metric.sphere (0 : ℂ) r₁ := fun θ ↦ by
    simp [abs_of_pos hr₁]
  have hcir₂ : ∀ θ : ℝ, circleMap 0 r₂ θ ∈ Metric.sphere (0 : ℂ) r₂ := fun θ ↦ by
    simp [abs_of_pos hr₂]
  let H : ℝ → ℝ → ℂ := fun θ₁ θ₂ ↦
    deriv (circleMap 0 r₂) θ₂ * ((1 / circleMap 0 r₂ θ₂ ^ (m₂ + 1)) *
      G (circleMap 0 r₁ θ₁) (circleMap 0 r₂ θ₂))
  have hH_cont : Continuous H.uncurry := by
    refine Continuous.mul ?_ (Continuous.mul ?_ ?_)
    · simp only [deriv_circleMap]
      exact ((continuous_circleMap 0 r₂).comp continuous_snd).mul continuous_const
    · refine continuous_const.div ?_ fun p ↦ pow_ne_zero _ (circleMap_ne_center hr₂.ne')
      exact ((continuous_circleMap 0 r₂).comp continuous_snd).pow (m₂ + 1)
    · exact hG.comp_continuous (((continuous_circleMap 0 r₁).comp continuous_fst).prodMk
        ((continuous_circleMap 0 r₂).comp continuous_snd)) fun p ↦ ⟨hcir₁ p.1, hcir₂ p.2⟩
  have hslice_cont : Continuous (fun θ₁ : ℝ ↦ cauchyDiskCoeff (G (circleMap 0 r₁ θ₁)) r₂ m₂) := by
    have hpar : Continuous (fun θ₁ : ℝ ↦ ∫ θ₂ in 0..(2 * Real.pi), H θ₁ θ₂) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH_cont 0 (2 * Real.pi)
    simpa only [cauchyDiskCoeff, circleIntegral, smul_eq_mul] using
      hpar.const_mul ((2 * Real.pi * Complex.I : ℂ)⁻¹)
  have hcont₂ : ∀ z₁ ∈ Metric.sphere (0 : ℂ) r₁, ContinuousOn (G z₁) (Metric.sphere 0 r₂) :=
    fun z₁ hz₁ ↦ hG.comp (continuousOn_const.prodMk continuousOn_id) fun z₂ hz₂ ↦ ⟨hz₁, hz₂⟩
  have hinner : ∀ θ₁ : ℝ, ‖cauchyDiskCoeff (G (circleMap 0 r₁ θ₁)) r₂ m₂‖ ≤ B / r₂ ^ m₂ :=
    fun θ₁ ↦ norm_cauchyDiskCoeff_le_sup hr₂ (hcont₂ _ (hcir₁ θ₁)) (hB _ (hcir₁ θ₁)) m₂
  have hmean : (2 * Real.pi)⁻¹ *
      ∫ θ₁ in 0..(2 * Real.pi), ‖cauchyDiskCoeff (G (circleMap 0 r₁ θ₁)) r₂ m₂‖ ≤ B / r₂ ^ m₂ := by
    have hint_sl : IntervalIntegrable
        (fun θ₁ ↦ ‖cauchyDiskCoeff (G (circleMap 0 r₁ θ₁)) r₂ m₂‖) volume 0 (2 * Real.pi) :=
      (continuous_norm.comp hslice_cont).intervalIntegrable 0 (2 * Real.pi)
    have hle := intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_sl
      intervalIntegrable_const fun θ₁ _ ↦ hinner θ₁
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    exact (inv_mul_le_iff₀ Real.two_pi_pos).mpr hle
  refine (norm_cauchyDiskCoeff_le_circle_l1 _ r₁ m₁).trans ?_
  rw [abs_of_pos hr₁, inv_pow, mul_comm (r₁ ^ m₁), ← div_div, div_eq_mul_inv (B / r₂ ^ m₂)]
  exact mul_le_mul_of_nonneg_right hmean (by positivity)

end CauchyDiskExtraction

/-! ### 2. Sharp Radial Disk Bergman `L¹` and `L²` Reproducing Bounds -/

section DiskBergmanBounds

/-- Polar area `L¹` norm `∫_0^R r (∫_0^{2π} ‖F(r e^{iθ})‖ dθ) dr` on the disk `D_R`. -/
@[expose]
def diskBergmanL1 (F : ℂ → ℂ) (R : ℝ) : ℝ :=
  ∫ r in 0..R, r * ∫ θ in 0..(2 * Real.pi), ‖F (circleMap 0 r θ)‖

/-- Polar area `L²` Bergman norm squared `∫_0^R r (∫_0^{2π} ‖F(r e^{iθ})‖² dθ) dr` on `D_R`. -/
@[expose]
def diskBergmanL2Sq (F : ℂ → ℂ) (R : ℝ) : ℝ :=
  ∫ r in 0..R, r * ∫ θ in 0..(2 * Real.pi), ‖F (circleMap 0 r θ)‖ ^ 2

private theorem circleMap_mem_closedBall_of_mem_Icc {R : ℝ} {r : ℝ} (hr : r ∈ Set.Icc 0 R)
    (θ : ℝ) : circleMap 0 r θ ∈ Metric.closedBall (0 : ℂ) R := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hr.1]
  exact hr.2

private theorem continuousOn_polar_circle_integral {g : ℂ → ℝ} {R : ℝ}
    (hg : ContinuousOn g (Metric.closedBall 0 R)) :
    ContinuousOn (fun r : ℝ ↦ ∫ θ in 0..(2 * Real.pi), g (circleMap 0 r θ)) (Set.Icc 0 R) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f : Set.Icc 0 R → ℝ → ℝ := fun r θ ↦ g (circleMap 0 r.1 θ)
  have hf_cont : Continuous f.uncurry := by
    refine hg.comp_continuous ?_ fun (p : Set.Icc 0 R × ℝ) ↦
      circleMap_mem_closedBall_of_mem_Icc p.1.2 p.2
    exact Continuous.add continuous_const
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_cont 0
    (2 * Real.pi)

/-- Elementary `L¹`–`L²` Cauchy–Schwarz inequality on `[0, 2π]` for continuous real functions. -/
private theorem sq_mean_circle_le_mean_sq {u : ℝ → ℝ} (hu : Continuous u) :
    ((2 * Real.pi)⁻¹ * ∫ θ in 0..(2 * Real.pi), u θ) ^ 2 ≤
      (2 * Real.pi)⁻¹ * ∫ θ in 0..(2 * Real.pi), u θ ^ 2 := by
  set c := (2 * Real.pi)⁻¹ * ∫ θ in 0..(2 * Real.pi), u θ
  have hnonneg : 0 ≤ ∫ θ in 0..(2 * Real.pi), (u θ - c) ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ sq_nonneg _
  have hexp : ∀ θ : ℝ, (u θ - c) ^ 2 = u θ ^ 2 - (2 * c * u θ - c ^ 2) := fun _ ↦ by ring
  simp_rw [hexp] at hnonneg
  have hint_sq : IntervalIntegrable (fun θ ↦ u θ ^ 2) volume 0 (2 * Real.pi) :=
    (hu.pow 2).intervalIntegrable 0 (2 * Real.pi)
  have hint_lin : IntervalIntegrable (fun θ ↦ 2 * c * u θ) volume 0 (2 * Real.pi) :=
    (hu.const_mul (2 * c)).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_sub hint_sq (hint_lin.sub intervalIntegrable_const),
    intervalIntegral.integral_sub hint_lin intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      at hnonneg
  have huc : ∫ θ in 0..(2 * Real.pi), u θ = 2 * Real.pi * c := by
    dsimp [c]
    field_simp [Real.pi_ne_zero]
  rw [huc] at hnonneg
  have hmul : 2 * Real.pi * c ^ 2 ≤ ∫ θ in 0..(2 * Real.pi), u θ ^ 2 := by nlinarith
  exact (le_inv_mul_iff₀ Real.two_pi_pos).mpr (by linarith)

/-- **Disk Bergman `L¹` Coefficient Bound**: for `F` holomorphic on `Metric.ball 0 R₀` and any
`0 < R < R₀`, `‖(m!)⁻¹ F^{(m)}(0)‖ ≤ ((m + 2) / (2π R^{m + 2})) * diskBergmanL1 F R`. -/
theorem norm_taylorCoeff_le_diskBergmanL1 {F : ℂ → ℂ} {R₀ R : ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R₀)) (hR : 0 < R) (hRR₀ : R < R₀) (m : ℕ) :
    ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m F 0‖ ≤
      ((m + 2 : ℝ) / (2 * Real.pi * R ^ (m + 2))) * diskBergmanL1 F R := by
  set a := (m.factorial : ℂ)⁻¹ * iteratedDeriv m F 0
  have hcontF : ContinuousOn F (Metric.closedBall 0 R) :=
    (hF.mono (Metric.closedBall_subset_ball hRR₀)).continuousOn
  have hcont_int : ContinuousOn
      (fun r : ℝ ↦ r * ∫ θ in 0..(2 * Real.pi), ‖F (circleMap 0 r θ)‖) (Set.Icc 0 R) :=
    continuousOn_id.mul
      (continuousOn_polar_circle_integral (continuous_norm.comp_continuousOn hcontF))
  have hpt : ∀ r ∈ Set.Icc 0 R, ‖a‖ * r ^ (m + 1) ≤
      (2 * Real.pi)⁻¹ * (r * ∫ θ in 0..(2 * Real.pi), ‖F (circleMap 0 r θ)‖) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · simp
    · have hdc : DiffContOnCl ℂ F (Metric.ball 0 r) :=
        (hF.mono (closure_ball_subset_closedBall.trans
          (Metric.closedBall_subset_ball (hr.2.trans_lt hRR₀)))).diffContOnCl
      have ha_eq := (cauchyDiskCoeff_eq_iteratedDeriv hr_pos hdc m).symm
      have hc := norm_cauchyDiskCoeff_le_circle_l1 F r m
      rw [← ha_eq, abs_of_pos hr_pos, inv_pow, ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos hr_pos m)] at hc
      calc ‖a‖ * r ^ (m + 1)
        _ = (‖a‖ * r ^ m) * r := by rw [pow_succ]; ring
        _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ in 0..(2 * Real.pi), ‖F (circleMap 0 r θ)‖) * r :=
            mul_le_mul_of_nonneg_right hc hr_pos.le
        _ = (2 * Real.pi)⁻¹ * (r * ∫ θ in 0..(2 * Real.pi), ‖F (circleMap 0 r θ)‖) := by ring
  have hint_lhs : IntervalIntegrable (fun r ↦ ‖a‖ * r ^ (m + 1)) volume 0 R :=
    (continuous_const.mul (continuous_pow (m + 1))).intervalIntegrable 0 R
  have hint_rhs : IntervalIntegrable
      (fun r ↦ (2 * Real.pi)⁻¹ * (r * ∫ θ in 0..(2 * Real.pi), ‖F (circleMap 0 r θ)‖))
      volume 0 R :=
    (continuousOn_const.mul hcont_int).intervalIntegrable_of_Icc hR.le
  have hint_le := intervalIntegral.integral_mono_on hR.le hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by positivity), sub_zero,
    intervalIntegral.integral_const_mul, ← diskBergmanL1] at hint_le
  have hden : 0 < R ^ (m + 2) / (m + 2 : ℝ) := by positivity
  rw [show (m + 1 + 1 : ℕ) = m + 2 by omega] at hint_le
  have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m + 2 : ℝ) := by push_cast; ring
  rw [hcast] at hint_le
  refine ((le_div_iff₀ hden).mpr hint_le).trans (le_of_eq ?_)
  field_simp [Real.pi_ne_zero, hR.ne']

/-- **Sharp Disk Bergman `L²` Reproducing Kernel Bound**: for `F` holomorphic on
`Metric.ball 0 R₀` and any `0 < R < R₀`,
`‖(m!)⁻¹ F^{(m)}(0)‖² ≤ ((m + 1) / (π R^{2m + 2})) * diskBergmanL2Sq F R`. -/
theorem norm_sq_taylorCoeff_le_diskBergmanL2Sq {F : ℂ → ℂ} {R₀ R : ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R₀)) (hR : 0 < R) (hRR₀ : R < R₀) (m : ℕ) :
    ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m F 0‖ ^ 2 ≤
      ((m + 1 : ℝ) / (Real.pi * R ^ (2 * m + 2))) * diskBergmanL2Sq F R := by
  set a := (m.factorial : ℂ)⁻¹ * iteratedDeriv m F 0
  have hcontF : ContinuousOn F (Metric.closedBall 0 R) :=
    (hF.mono (Metric.closedBall_subset_ball hRR₀)).continuousOn
  have hcont_sq : ContinuousOn (fun z : ℂ ↦ ‖F z‖ ^ 2) (Metric.closedBall 0 R) :=
    (continuous_pow 2).comp_continuousOn (continuous_norm.comp_continuousOn hcontF)
  have hcont_int : ContinuousOn
      (fun r : ℝ ↦ r * ∫ θ in 0..(2 * Real.pi), ‖F (circleMap 0 r θ)‖ ^ 2) (Set.Icc 0 R) :=
    continuousOn_id.mul (continuousOn_polar_circle_integral hcont_sq)
  have hpt : ∀ r ∈ Set.Icc 0 R, ‖a‖ ^ 2 * r ^ (2 * m + 1) ≤
      (2 * Real.pi)⁻¹ * (r * ∫ θ in 0..(2 * Real.pi), ‖F (circleMap 0 r θ)‖ ^ 2) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · simp
    · have hdc : DiffContOnCl ℂ F (Metric.ball 0 r) :=
        (hF.mono (closure_ball_subset_closedBall.trans
          (Metric.closedBall_subset_ball (hr.2.trans_lt hRR₀)))).diffContOnCl
      have ha_eq := (cauchyDiskCoeff_eq_iteratedDeriv hr_pos hdc m).symm
      have hc := norm_cauchyDiskCoeff_le_circle_l1 F r m
      rw [← ha_eq, abs_of_pos hr_pos, inv_pow, ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos hr_pos m)] at hc
      have hsq1 : ‖a‖ ^ 2 * r ^ (2 * m) ≤
          ((2 * Real.pi)⁻¹ * ∫ θ in 0..(2 * Real.pi), ‖F (circleMap 0 r θ)‖) ^ 2 := by
        calc ‖a‖ ^ 2 * r ^ (2 * m)
          _ = (‖a‖ * r ^ m) ^ 2 := by ring
          _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ in 0..(2 * Real.pi), ‖F (circleMap 0 r θ)‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hc 2
      have hu_cont : Continuous (fun θ : ℝ ↦ ‖F (circleMap 0 r θ)‖) :=
        continuous_norm.comp (hcontF.comp_continuous (continuous_circleMap 0 r) fun θ ↦
          circleMap_mem_closedBall_of_mem_Icc hr θ)
      have hcs := sq_mean_circle_le_mean_sq hu_cont
      calc ‖a‖ ^ 2 * r ^ (2 * m + 1)
        _ = (‖a‖ ^ 2 * r ^ (2 * m)) * r := by rw [pow_succ]; ring
        _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ in 0..(2 * Real.pi), ‖F (circleMap 0 r θ)‖ ^ 2) * r :=
            mul_le_mul_of_nonneg_right (hsq1.trans hcs) hr_pos.le
        _ = (2 * Real.pi)⁻¹ * (r * ∫ θ in 0..(2 * Real.pi), ‖F (circleMap 0 r θ)‖ ^ 2) := by ring
  have hint_lhs : IntervalIntegrable (fun r ↦ ‖a‖ ^ 2 * r ^ (2 * m + 1)) volume 0 R :=
    (continuous_const.mul (continuous_pow (2 * m + 1))).intervalIntegrable 0 R
  have hint_rhs : IntervalIntegrable
      (fun r ↦ (2 * Real.pi)⁻¹ * (r * ∫ θ in 0..(2 * Real.pi), ‖F (circleMap 0 r θ)‖ ^ 2))
      volume 0 R :=
    (continuousOn_const.mul hcont_int).intervalIntegrable_of_Icc hR.le
  have hint_le := intervalIntegral.integral_mono_on hR.le hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by positivity), sub_zero,
    intervalIntegral.integral_const_mul, ← diskBergmanL2Sq] at hint_le
  have hden : 0 < R ^ (2 * m + 2) / (2 * m + 2 : ℝ) := by positivity
  rw [show (2 * m + 1 + 1 : ℕ) = 2 * m + 2 by omega] at hint_le
  have hcast : ((2 * m + 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hint_le
  refine ((le_div_iff₀ hden).mpr hint_le).trans (le_of_eq ?_)
  field_simp [Real.pi_ne_zero, hR.ne']

end DiskBergmanBounds

/-! ### 3. Möbius-Deconvolved Linear Functionals and Bergman / Petersson Norm Bounds -/

section DeconvolvedLinearFunctionals

/-- Finite linear functional `∑_{m = 1}^M w(m) b(m)` on a primitive cycle sequence `b`. -/
@[expose]
def deconvLinearFunctional (w b : ℕ → ℂ) (M : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, w m * b m

/-- Adjoint divisor-summed Möbius dual weight
`W_{χ, M}(w, n) = ∑_{d = 1}^{⌊M / n⌋} w(d * n) μ(d) χ(d)`. -/
@[expose]
def dualMobiusWeight (χ : ℕ →* ℂ) (w : ℕ → ℂ) (M n : ℕ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 (M / n), w (d * n) * ((μ d : ℂ) * χ d)

/-- **Adjoint Divisor Reciprocity**: pairing `w` against `mobiusCycleDeconv χ A` over `1 ≤ m ≤ M`
equals pairing `dualMobiusWeight χ w M` directly against `A` over `1 ≤ n ≤ M`. -/
theorem deconvLinearFunctional_eq_dual_sum (χ : ℕ →* ℂ) (w A : ℕ → ℂ) (M : ℕ) :
    deconvLinearFunctional w (mobiusCycleDeconv χ A) M =
      ∑ n ∈ Finset.Icc 1 M, dualMobiusWeight χ w M n * A n := by
  simp only [deconvLinearFunctional, mobiusCycleDeconv_eq_antidiagonal, smul_eq_mul,
    Finset.mul_sum, dualMobiusWeight, Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun ⟨m, p⟩ _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, ⟨d, n⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨hm1, hmM⟩, hmul, hne⟩ := h
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hmul.symm ▸ hne))
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hmul.symm ▸ hne))
    exact ⟨⟨hn_pos, (Nat.le_mul_of_pos_left n hd_pos).trans (hmul.le.trans hmM)⟩,
      hd_pos, (Nat.le_div_iff_mul_le hn_pos).mpr (hmul.le.trans hmM)⟩
  · rintro ⟨m₁, ⟨d₁, n₁⟩⟩ h₁ ⟨m₂, ⟨d₂, n₂⟩⟩ h₂ heq
    simp only [Sigma.mk.injEq] at heq
    obtain ⟨rfl, hd_eq⟩ := heq
    obtain rfl : d₁ = d₂ := eq_of_heq hd_eq
    have hm₁ := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h₁).2).1
    have hm₂ := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h₂).2).1
    obtain rfl : m₁ = m₂ := hm₁.symm.trans hm₂
    rfl
  · rintro ⟨n, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    obtain ⟨⟨hn1, _⟩, hd1, hdM⟩ := h
    refine ⟨⟨d * n, (d, n)⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨Nat.mul_pos hd1 hn1, (Nat.le_div_iff_mul_le hn1).mp hdM⟩, trivial,
      (Nat.mul_pos hd1 hn1).ne'⟩
  · rintro ⟨m, ⟨d, n⟩⟩ h
    simp only [(Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h).2).1]
    ring

/-- Twisted Eisenstein + logarithmic-derivative generating coefficient sequence
`A_E(m) = ∑_{d ∣ m} χ(d) (m / d)^r (c₀ + c₁ Λ(m / d))`. -/
@[expose]
def eisensteinLogDerivSeriesCoeff (χ : ℕ →* ℂ) (c₀ c₁ : ℂ) (r m : ℕ) : ℂ :=
  divisorCycleConv χ
    (fun n ↦ (n : ℂ) ^ r * (c₀ + c₁ * (ArithmeticFunction.vonMangoldt n : ℂ))) m

/-- **Closed-Form Eisenstein + `L'/L` Deconvolution**: `mobiusCycleDeconv χ` reduces
`eisensteinLogDerivSeriesCoeff χ c₀ c₁ r` to `m^r (c₀ + c₁ Λ(m))` for every `m > 0`. -/
theorem mobiusCycleDeconv_eisensteinLogDerivSeriesCoeff (χ : ℕ →* ℂ) (c₀ c₁ : ℂ) (r : ℕ)
    {m : ℕ} (hm : 0 < m) :
    mobiusCycleDeconv χ (eisensteinLogDerivSeriesCoeff χ c₀ c₁ r) m =
      (m : ℂ) ^ r * (c₀ + c₁ * (ArithmeticFunction.vonMangoldt m : ℂ)) := by
  exact mobiusCycleDeconv_divisorCycleConv χ
    (fun n ↦ (n : ℂ) ^ r * (c₀ + c₁ * (ArithmeticFunction.vonMangoldt n : ℂ))) hm

/-- Linear splitting of `deconvLinearFunctional` across any decomposition `A = A_E + A_cusp`. -/
theorem deconvLinearFunctional_sub (χ : ℕ →* ℂ) (w A A_E : ℕ → ℂ) (M : ℕ) :
    deconvLinearFunctional w (mobiusCycleDeconv χ A) M -
        deconvLinearFunctional w (mobiusCycleDeconv χ A_E) M =
      ∑ n ∈ Finset.Icc 1 M, dualMobiusWeight χ w M n * (A n - A_E n) := by
  rw [deconvLinearFunctional_eq_dual_sum, deconvLinearFunctional_eq_dual_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm

/-- Subtraction compatibility of `UpperHalfPlane.qExpansion` coefficients. -/
private theorem qExpansion_coeff_sub {ϕ E : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    (hϕ_per : Function.Periodic (ϕ ∘ UpperHalfPlane.ofComplex) h) (hϕ_hol : MDiff ϕ)
    (hϕ_bdd : IsBoundedAtImInfty ϕ)
    (hE_per : Function.Periodic (E ∘ UpperHalfPlane.ofComplex) h) (hE_hol : MDiff E)
    (hE_bdd : IsBoundedAtImInfty E) (n : ℕ) :
    (UpperHalfPlane.qExpansion h (ϕ - E)).coeff n =
      (UpperHalfPlane.qExpansion h ϕ).coeff n - (UpperHalfPlane.qExpansion h E).coeff n := by
  have hΔ_per : Function.Periodic (((ϕ - E : ℍ → ℂ)) ∘ UpperHalfPlane.ofComplex) h :=
    fun z ↦ congrArg₂ (· - ·) (hϕ_per z) (hE_per z)
  have hΔ_hol : MDiff (ϕ - E) := hϕ_hol.sub hE_hol
  have hΔ_bdd : IsBoundedAtImInfty (ϕ - E) := hϕ_bdd.sub hE_bdd
  rw [UpperHalfPlane.qExpansion_coeff_eq_intervalIntegral hh hΔ_per hΔ_hol hΔ_bdd n zero_lt_one,
    UpperHalfPlane.qExpansion_coeff_eq_intervalIntegral hh hϕ_per hϕ_hol hϕ_bdd n zero_lt_one,
    UpperHalfPlane.qExpansion_coeff_eq_intervalIntegral hh hE_per hE_hol hE_bdd n zero_lt_one,
    ← mul_sub]
  congr 1
  simp only [Pi.sub_apply, mul_sub]
  refine intervalIntegral.integral_sub ?_ ?_
  · refine Continuous.intervalIntegrable ?_ 0 h
    fun_prop (disch := simp [Function.Periodic.qParam_ne_zero])
  · refine Continuous.intervalIntegrable ?_ 0 h
    fun_prop (disch := simp [Function.Periodic.qParam_ne_zero])

/-- **Disk Bergman `L²` Bound on Möbius-Deconvolved Modular Linear Functionals**: bounds the
squared deviation of `deconvLinearFunctional` between `ϕ` and an Eisenstein main term `E` by
`diskBergmanL2Sq (cuspFunction h ϕ - cuspFunction h E) R`. -/
theorem norm_sq_deconvLinearFunctional_sub_le_diskBergman (χ : ℕ →* ℂ) (w : ℕ → ℂ)
    {ϕ E : ℍ → ℂ} {h R : ℝ} (hh : 0 < h)
    (hϕ_per : Function.Periodic (ϕ ∘ UpperHalfPlane.ofComplex) h) (hϕ_hol : MDiff ϕ)
    (hϕ_bdd : IsBoundedAtImInfty ϕ)
    (hE_per : Function.Periodic (E ∘ UpperHalfPlane.ofComplex) h) (hE_hol : MDiff E)
    (hE_bdd : IsBoundedAtImInfty E)
    (hR₀ : 0 < R) (hR₁ : R < 1) (M : ℕ) :
    ‖deconvLinearFunctional w
          (mobiusCycleDeconv χ (fun n ↦ (UpperHalfPlane.qExpansion h ϕ).coeff n)) M -
        deconvLinearFunctional w
          (mobiusCycleDeconv χ (fun n ↦ (UpperHalfPlane.qExpansion h E).coeff n)) M‖ ^ 2 ≤
      (∑ n ∈ Finset.Icc 1 M,
          ‖dualMobiusWeight χ w M n‖ *
            Real.sqrt ((n + 1 : ℝ) / (Real.pi * R ^ (2 * n + 2)))) ^ 2 *
        diskBergmanL2Sq (UpperHalfPlane.cuspFunction h ϕ - UpperHalfPlane.cuspFunction h E) R := by
  set FΔ := UpperHalfPlane.cuspFunction h ϕ - UpperHalfPlane.cuspFunction h E
  have hdiff₁ := UpperHalfPlane.differentiableOn_cuspFunction_ball hh hϕ_per hϕ_hol hϕ_bdd
  have hdiff₂ := UpperHalfPlane.differentiableOn_cuspFunction_ball hh hE_per hE_hol hE_bdd
  have hFΔ_diff : DifferentiableOn ℂ FΔ (Metric.ball 0 1) := hdiff₁.sub hdiff₂
  have hcoeff : ∀ n : ℕ, (UpperHalfPlane.qExpansion h ϕ).coeff n -
      (UpperHalfPlane.qExpansion h E).coeff n = (n.factorial : ℂ)⁻¹ * iteratedDeriv n FΔ 0 := by
    intro n
    have h₁ := cauchyDiskCoeff_cuspFunction_eq_qExpansion_coeff hh hϕ_per hϕ_hol hϕ_bdd hR₀ hR₁ n
    have h₂ := cauchyDiskCoeff_cuspFunction_eq_qExpansion_coeff hh hE_per hE_hol hE_bdd hR₀ hR₁ n
    have hdc : DiffContOnCl ℂ FΔ (Metric.ball 0 R) :=
      (hFΔ_diff.mono (closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball hR₁))).diffContOnCl
    have hsp := (Metric.sphere_subset_closedBall (x := (0 : ℂ)) (ε := R)).trans
      (Metric.closedBall_subset_ball hR₁)
    rw [← h₁, ← h₂, ← cauchyDiskCoeff_sub hR₀ (hdiff₁.mono hsp).continuousOn
      (hdiff₂.mono hsp).continuousOn n, cauchyDiskCoeff_eq_iteratedDeriv hR₀ hdc n]
  have hberg_nonneg : 0 ≤ diskBergmanL2Sq FΔ R := by
    refine intervalIntegral.integral_nonneg hR₀.le fun r hr ↦ mul_nonneg hr.1 ?_
    exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  rw [deconvLinearFunctional_sub]
  have hsum_le : ‖∑ n ∈ Finset.Icc 1 M, dualMobiusWeight χ w M n *
      ((UpperHalfPlane.qExpansion h ϕ).coeff n - (UpperHalfPlane.qExpansion h E).coeff n)‖ ≤
      (∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight χ w M n‖ *
        Real.sqrt ((n + 1 : ℝ) / (Real.pi * R ^ (2 * n + 2)))) *
        Real.sqrt (diskBergmanL2Sq FΔ R) := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul, hcoeff n, mul_assoc, ← Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (norm_sq_taylorCoeff_le_diskBergmanL2Sq hFΔ_diff hR₀ hR₁ n))
      (norm_nonneg _)
  calc ‖∑ n ∈ Finset.Icc 1 M, dualMobiusWeight χ w M n *
        ((UpperHalfPlane.qExpansion h ϕ).coeff n - (UpperHalfPlane.qExpansion h E).coeff n)‖ ^ 2
    _ ≤ ((∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight χ w M n‖ *
          Real.sqrt ((n + 1 : ℝ) / (Real.pi * R ^ (2 * n + 2)))) *
          Real.sqrt (diskBergmanL2Sq FΔ R)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
    _ = (∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight χ w M n‖ *
          Real.sqrt ((n + 1 : ℝ) / (Real.pi * R ^ (2 * n + 2)))) ^ 2 *
          diskBergmanL2Sq FΔ R := by
        rw [mul_pow, Real.sq_sqrt hberg_nonneg]

/-- **Petersson Sup-Envelope Bound on Möbius-Deconvolved Modular Linear Functionals**: if the
cuspidal difference `ϕ - E` has weight-`k` Petersson sup-envelope
`‖petersson k (ϕ - E) (ϕ - E) τ‖ ≤ B_pet` on `ℍ`, then at optimal Hecke height `y = h / (2πM)`
(`M ≥ 1`), the squared linear functional deviation is bounded by
`exp(2) * B_pet * (2πM / h)^k * ∑_{n = 1}^M ‖W_{χ, M}(w, n)‖²`. -/
theorem norm_sq_deconvLinearFunctional_sub_le_petersson (χ : ℕ →* ℂ) (w : ℕ → ℂ)
    {ϕ E : ℍ → ℂ} {h B_pet : ℝ} (hh : 0 < h)
    (hϕ_per : Function.Periodic (ϕ ∘ UpperHalfPlane.ofComplex) h) (hϕ_hol : MDiff ϕ)
    (hϕ_bdd : IsBoundedAtImInfty ϕ)
    (hE_per : Function.Periodic (E ∘ UpperHalfPlane.ofComplex) h) (hE_hol : MDiff E)
    (hE_bdd : IsBoundedAtImInfty E) (k : ℕ)
    (hpet : ∀ τ : ℍ, ‖UpperHalfPlane.petersson (k : ℤ) (ϕ - E) (ϕ - E) τ‖ ≤ B_pet)
    {M : ℕ} (hM : 1 ≤ M) :
    ‖deconvLinearFunctional w
          (mobiusCycleDeconv χ (fun n ↦ (UpperHalfPlane.qExpansion h ϕ).coeff n)) M -
        deconvLinearFunctional w
          (mobiusCycleDeconv χ (fun n ↦ (UpperHalfPlane.qExpansion h E).coeff n)) M‖ ^ 2 ≤
      Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k *
        ∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight χ w M n‖ ^ 2 := by
  let Δ : ℍ → ℂ := ϕ - E
  have hΔ_per : Function.Periodic (Δ ∘ UpperHalfPlane.ofComplex) h :=
    fun z ↦ congrArg₂ (· - ·) (hϕ_per z) (hE_per z)
  have hΔ_hol : MDiff Δ := hϕ_hol.sub hE_hol
  have hΔ_bdd : IsBoundedAtImInfty Δ := hϕ_bdd.sub hE_bdd
  have hM_pos : (0 : ℝ) < M := by positivity
  let y : ℝ := h / (2 * Real.pi * M)
  have hy : 0 < y := by positivity
  rw [deconvLinearFunctional_sub]
  have hrew : ∑ n ∈ Finset.Icc 1 M, dualMobiusWeight χ w M n *
      ((UpperHalfPlane.qExpansion h ϕ).coeff n - (UpperHalfPlane.qExpansion h E).coeff n) =
      ∑ n ∈ Finset.Icc 1 M, dualMobiusWeight χ w M n *
        (UpperHalfPlane.qExpansion h Δ).coeff n := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [qExpansion_coeff_sub hh hϕ_per hϕ_hol hϕ_bdd hE_per hE_hol hE_bdd n]
  rw [hrew]
  have htri : ‖∑ n ∈ Finset.Icc 1 M,
      dualMobiusWeight χ w M n * (UpperHalfPlane.qExpansion h Δ).coeff n‖ ^ 2 ≤
      (∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight χ w M n‖ *
        ‖(UpperHalfPlane.qExpansion h Δ).coeff n‖) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M)
    (fun n ↦ ‖dualMobiusWeight χ w M n‖ * Real.exp (2 * Real.pi * n * y / h))
    (fun n ↦ ‖(UpperHalfPlane.qExpansion h Δ).coeff n‖ * Real.exp (-(2 * Real.pi * n * y / h)))
  have hcancel : ∑ n ∈ Finset.Icc 1 M,
      (‖dualMobiusWeight χ w M n‖ * Real.exp (2 * Real.pi * n * y / h)) *
        (‖(UpperHalfPlane.qExpansion h Δ).coeff n‖ * Real.exp (-(2 * Real.pi * n * y / h))) =
      ∑ n ∈ Finset.Icc 1 M,
        ‖dualMobiusWeight χ w M n‖ * ‖(UpperHalfPlane.qExpansion h Δ).coeff n‖ := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp : Real.exp (2 * Real.pi * n * y / h) * Real.exp (-(2 * Real.pi * n * y / h)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (‖dualMobiusWeight χ w M n‖ * Real.exp (2 * Real.pi * n * y / h)) *
          (‖(UpperHalfPlane.qExpansion h Δ).coeff n‖ * Real.exp (-(2 * Real.pi * n * y / h)))
      _ = (‖dualMobiusWeight χ w M n‖ * ‖(UpperHalfPlane.qExpansion h Δ).coeff n‖) *
            (Real.exp (2 * Real.pi * n * y / h) * Real.exp (-(2 * Real.pi * n * y / h))) := by ring
      _ = ‖dualMobiusWeight χ w M n‖ * ‖(UpperHalfPlane.qExpansion h Δ).coeff n‖ := by
          rw [hexp, mul_one]
  rw [hcancel] at hcs
  have hw_exp : ∑ n ∈ Finset.Icc 1 M,
      (‖dualMobiusWeight χ w M n‖ * Real.exp (2 * Real.pi * n * y / h)) ^ 2 ≤
      Real.exp 2 * ∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight χ w M n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hnM : (n : ℝ) ≤ M := mod_cast (Finset.mem_Icc.mp hn).2
    have hexp_le : Real.exp (2 * Real.pi * n * y / h) ^ 2 ≤ Real.exp 2 := by
      rw [sq, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hy_val : 2 * Real.pi * (n : ℝ) * y / h = (n : ℝ) / M := by
        dsimp [y]
        field_simp [hh.ne', Real.pi_ne_zero, hM_pos.ne']
      rw [hy_val]
      have hn_div : (n : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr hnM
      linarith
    calc (‖dualMobiusWeight χ w M n‖ * Real.exp (2 * Real.pi * n * y / h)) ^ 2
      _ = Real.exp (2 * Real.pi * n * y / h) ^ 2 * ‖dualMobiusWeight χ w M n‖ ^ 2 := by ring
      _ ≤ Real.exp 2 * ‖dualMobiusWeight χ w M n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
  have hbessel : ∑ n ∈ Finset.Icc 1 M,
      (‖(UpperHalfPlane.qExpansion h Δ).coeff n‖ * Real.exp (-(2 * Real.pi * n * y / h))) ^ 2 ≤
      B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k := by
    have hsub_range : ∑ n ∈ Finset.Icc 1 M,
        (‖(UpperHalfPlane.qExpansion h Δ).coeff n‖ * Real.exp (-(2 * Real.pi * n * y / h))) ^ 2 ≤
        ∑ n ∈ Finset.range (M + 1), ‖(UpperHalfPlane.qExpansion h Δ).coeff n‖ ^ 2 *
          Real.exp (-(4 * Real.pi * n * y / h)) := by
      have hcongr : ∑ n ∈ Finset.Icc 1 M,
          (‖(UpperHalfPlane.qExpansion h Δ).coeff n‖ * Real.exp (-(2 * Real.pi * n * y / h))) ^ 2 =
          ∑ n ∈ Finset.Icc 1 M,
            ‖(UpperHalfPlane.qExpansion h Δ).coeff n‖ ^ 2 *
              Real.exp (-(4 * Real.pi * n * y / h)) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
        congr 2
        ring
      rw [hcongr]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun _ _ _ ↦ by positivity
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)
    have hline := UpperHalfPlane.sum_range_norm_sq_qExpansion_coeff_mul_exp_le hh hΔ_per hΔ_hol
      hΔ_bdd hy (M + 1)
    have hpt_pet : ∀ x : ℝ, ‖Δ ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2 ≤
        B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k := by
      intro x
      let τ : ℍ := ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩
      have hp := hpet τ
      have him : τ.im = y := by simp [τ]
      rw [UpperHalfPlane.petersson, zpow_natCast, norm_mul, norm_mul, Complex.norm_conj, ← sq,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg τ.im_pos.le, him] at hp
      have hy_inv : y⁻¹ = 2 * Real.pi * (M : ℝ) / h := by
        dsimp [y]
        field_simp [hh.ne', Real.pi_ne_zero, hM_pos.ne']
      rw [← hy_inv, inv_pow]
      exact (le_mul_inv_iff₀ (pow_pos hy k)).mpr hp
    have hint_le : ∫ x in 0..h, ‖Δ ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2 ≤
        ∫ _x in 0..h, B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k :=
      intervalIntegral.integral_mono_on hh.le
        (Continuous.intervalIntegrable (by fun_prop) 0 h)
        intervalIntegrable_const fun x _ ↦ hpt_pet x
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    refine hsub_range.trans (hline.trans ?_)
    calc h⁻¹ * ∫ x in 0..h, ‖Δ ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2
      _ ≤ h⁻¹ * (h * (B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hh.le)
      _ = B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k := inv_mul_cancel_left₀ hh.ne' _
  refine htri.trans (hcs.trans ?_)
  calc (∑ n ∈ Finset.Icc 1 M,
          (‖dualMobiusWeight χ w M n‖ * Real.exp (2 * Real.pi * n * y / h)) ^ 2) *
        (∑ n ∈ Finset.Icc 1 M,
          (‖(UpperHalfPlane.qExpansion h Δ).coeff n‖ *
            Real.exp (-(2 * Real.pi * n * y / h))) ^ 2)
    _ ≤ (Real.exp 2 * ∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight χ w M n‖ ^ 2) *
          (B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k) :=
        mul_le_mul hw_exp hbessel (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (mul_nonneg (Real.exp_nonneg 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    _ = Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k *
          ∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight χ w M n‖ ^ 2 := by ring

end DeconvolvedLinearFunctionals

/-! ### 4. Non-Negative Fejér Kernels and Beurling–Selberg Hinge Majorants -/

section HingeMajorants

/-- Classical non-negative Fejér trigonometric kernel of order `K`:
`F_K(θ) = K⁻¹ ‖∑_{j = 0}^{K - 1} e^{i j θ}‖²`. -/
@[expose]
def fejerKernel (K : ℕ) (θ : ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ‖∑ j ∈ Finset.range K, Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2

theorem fejerKernel_nonneg (K : ℕ) (θ : ℝ) : 0 ≤ fejerKernel K θ := by
  unfold fejerKernel; positivity

@[simp] theorem fejerKernel_zero {K : ℕ} (hK : 1 ≤ K) : fejerKernel K 0 = K := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [fejerKernel, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  field_simp [hK0]

/-- The positive Cesàro-`1` / Fejér hinge `x_+ = max(x, 0)`. -/
@[expose]
def posHinge (x : ℝ) : ℝ := max x 0

/-- Quadratic Beurling–Fejér upper majorant `H⁺_δ(x) = (x + δ)² / (4δ)` of `posHinge`. -/
@[expose]
def beurlingQuadHingeMajorant (δ x : ℝ) : ℝ := (x + δ) ^ 2 / (4 * δ)

/-- Piecewise-linear Fejér ramp step majorant `S⁺_δ(x) = ((x + δ)_+ - x_+) / δ` of `1_{[0, ∞)}`. -/
@[expose]
def fejerRampStepMajorant (δ x : ℝ) : ℝ := (posHinge (x + δ) - posHinge x) / δ

/-- Piecewise-linear Fejér ramp step minorant `S⁻_δ(x) = (x_+ - (x - δ)_+) / δ` of `1_{[0, ∞)}`. -/
@[expose]
def fejerRampStepMinorant (δ x : ℝ) : ℝ := (posHinge x - posHinge (x - δ)) / δ

theorem posHinge_nonneg (x : ℝ) : 0 ≤ posHinge x := by exact le_max_right x 0

/-- **Beurling–Fejér Quadratic Hinge Majorant Inequality**: for every `δ > 0` and `x : ℝ`,
`0 ≤ posHinge x ≤ beurlingQuadHingeMajorant δ x`, with exact equality at `x = ±δ`. -/
theorem posHinge_le_beurlingQuadHingeMajorant {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    posHinge x ≤ beurlingQuadHingeMajorant δ x := by
  unfold posHinge beurlingQuadHingeMajorant
  refine max_le ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have hsq : 0 ≤ (x - δ) ^ 2 := sq_nonneg (x - δ); nlinarith

@[simp] theorem beurlingQuadHingeMajorant_tangency {δ : ℝ} (hδ : 0 < δ) :
    beurlingQuadHingeMajorant δ δ = posHinge δ ∧
      beurlingQuadHingeMajorant δ (-δ) = posHinge (-δ) := by
  constructor
  · simp only [beurlingQuadHingeMajorant, posHinge, max_eq_left hδ.le]; field_simp [hδ.ne']; ring
  · have hneg : max (-δ) 0 = 0 := max_eq_right (by linarith)
    simp [beurlingQuadHingeMajorant, posHinge, hneg]

/-- **Exact `L¹` Excess of `beurlingQuadHingeMajorant`** over `[-δ, δ]`:
`∫_{-δ}^δ (beurlingQuadHingeMajorant δ x - posHinge x) dx = δ² / 6`. -/
theorem integral_beurlingQuadHingeMajorant_sub_posHinge {δ : ℝ} (hδ : 0 < δ) :
    (∫ x in (-δ)..δ, (beurlingQuadHingeMajorant δ x - posHinge x)) = δ ^ 2 / 6 := by
  have h1 : IntervalIntegrable (beurlingQuadHingeMajorant δ) volume (-δ) δ := by
    unfold beurlingQuadHingeMajorant
    exact (((continuous_id.add continuous_const).pow 2).div_const _).intervalIntegrable _ _
  have h2 : IntervalIntegrable posHinge volume (-δ) δ :=
    (continuous_id.max continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2]
  have hint_maj : ∫ x in (-δ)..δ, beurlingQuadHingeMajorant δ x = 2 * δ ^ 2 / 3 := by
    unfold beurlingQuadHingeMajorant
    simp_rw [div_eq_inv_mul, intervalIntegral.integral_const_mul]
    have hsh := intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ 2) δ (a := -δ) (b := δ)
    simp only [neg_add_cancel] at hsh; rw [hsh, integral_pow]; field_simp [hδ.ne']; ring
  have hint_hinge : ∫ x in (-δ)..δ, posHinge x = δ ^ 2 / 2 := by
    have hl_int : IntervalIntegrable posHinge volume (-δ) 0 :=
      (continuous_id.max continuous_const).intervalIntegrable (-δ) 0
    have hr_int : IntervalIntegrable posHinge volume 0 δ :=
      (continuous_id.max continuous_const).intervalIntegrable 0 δ
    rw [← intervalIntegral.integral_add_adjacent_intervals hl_int hr_int]
    have hleft : ∫ x in (-δ)..0, posHinge x = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by linarith)] at hx; exact max_eq_right hx.2
    have hright : ∫ x in 0..δ, posHinge x = δ ^ 2 / 2 := by
      have hc : ∫ x in 0..δ, posHinge x = ∫ x in 0..δ, x := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le hδ.le] at hx; exact max_eq_left hx.1
      rw [hc, integral_id]; ring
    rw [hleft, hright, zero_add]
  rw [hint_maj, hint_hinge]; ring

/-- **Two-Sided Fejér Ramp Sandwich** for the step indicator `1_{[0, ∞)}`. -/
theorem fejerRampStep_sandwich {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    fejerRampStepMinorant δ x ≤ (if 0 ≤ x then (1 : ℝ) else 0) ∧
      (if 0 ≤ x then (1 : ℝ) else 0) ≤ fejerRampStepMajorant δ x := by
  unfold fejerRampStepMinorant fejerRampStepMajorant posHinge
  split_ifs with hx
  · constructor
    · rw [div_le_one hδ, max_eq_left hx]
      rcases le_total 0 (x - δ) with hsub | hsub
      · rw [max_eq_left hsub]; linarith
      · rw [max_eq_right hsub]; linarith
    · rw [le_div_iff₀ hδ, max_eq_left (by linarith : 0 ≤ x + δ), max_eq_left hx]; linarith
  · have hx' : x < 0 := lt_of_not_ge hx
    constructor
    · rw [div_nonpos_iff]; right
      rw [max_eq_right hx'.le, max_eq_right (by linarith), sub_zero]
      exact ⟨le_rfl, hδ.le⟩
    · rw [div_nonneg_iff]; left
      rw [max_eq_right hx'.le, sub_zero]
      exact ⟨le_max_right _ _, hδ.le⟩

end HingeMajorants

/-! ### 5. Clean Isolation of Prime and Prime-Power Contributions from Composite Terms -/

section PrimePowerIsolation

/-- **Composite Vanishing & Prime / Prime-Power Decomposition**: `Λ(m)` vanishes on all non-prime-
powers (`m = 1` and all multi-prime composites), splitting `∑_{1 ≤ m ≤ M} w(m) Λ(m)` cleanly into
primes plus higher prime powers (`IsPrimePow m ∧ ¬ m.Prime`). -/
theorem sum_vonMangoldt_eq_primes_add_higher_primePows (w : ℕ → ℝ) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, w m * ArithmeticFunction.vonMangoldt m =
      (∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, w p * Real.log p) +
        ∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ IsPrimePow m ∧ ¬ m.Prime),
          w m * ArithmeticFunction.vonMangoldt m := by
  have hrestrict : ∑ m ∈ Finset.Icc 1 M, w m * ArithmeticFunction.vonMangoldt m =
      ∑ m ∈ (Finset.Icc 1 M).filter IsPrimePow, w m * ArithmeticFunction.vonMangoldt m := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) IsPrimePow]
    have hzero : ∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ ¬ IsPrimePow m),
        w m * ArithmeticFunction.vonMangoldt m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (Finset.mem_filter.mp hm).2, mul_zero]
    rw [hzero, add_zero]
  rw [hrestrict, ← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 M).filter IsPrimePow)
    Nat.Prime]
  congr 1
  · rw [Finset.filter_filter]
    have hfilt : (Finset.Icc 1 M).filter (fun m ↦ IsPrimePow m ∧ m.Prime) =
        (Finset.Icc 1 M).filter Nat.Prime := by
      ext m
      simp only [Finset.mem_filter, and_congr_right_iff]
      exact fun _ ↦ ⟨fun h ↦ h.2, fun hp ↦ ⟨hp.prime.isPrimePow, hp⟩⟩
    rw [hfilt]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  · rw [Finset.filter_filter]

/-- **Explicit Unconditional `√M log M` Higher Prime-Power Bound**: the total von Mangoldt weight
of all non-prime prime powers `p^k` (`k ≥ 2`) in `[1, M]` is at most `⌊√M⌋ * log M`. -/
theorem sum_higher_primePow_vonMangoldt_le (M : ℕ) :
    ∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ IsPrimePow m ∧ ¬ m.Prime),
        ArithmeticFunction.vonMangoldt m ≤
      (Nat.sqrt M : ℝ) * Real.log M := by
  rcases le_or_gt M 1 with hM1 | hM2
  · rcases M with _ | _ | M
    · simp
    · simp [Finset.filter_singleton, not_isPrimePow_one]
    · omega
  · let S := (Finset.Icc 1 M).filter (fun m ↦ IsPrimePow m ∧ ¬ m.Prime)
    let P := (Finset.Icc 2 (Nat.sqrt M)).filter Nat.Prime
    let T := P.sigma fun p ↦ Finset.Icc 2 (Nat.log p M)
    have hsub : S ⊆ T.image (fun pk ↦ pk.1 ^ pk.2) := by
      intro m hm
      obtain ⟨hm_icc, hpp, hnpr⟩ := Finset.mem_filter.mp hm
      obtain ⟨_, hmM⟩ := Finset.mem_Icc.mp hm_icc
      obtain ⟨p, k, hp_pr, hk_pos, rfl⟩ := (isPrimePow_nat_iff m).mp hpp
      have hp : p.Prime := hp_pr
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1
        exact hnpr (by simpa using hp)
      have hp_sq : p * p ≤ M := by
        calc p * p = p ^ 2 := (sq p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
          _ ≤ M := hmM
      have hp_sqrt : p ≤ Nat.sqrt M := Nat.le_sqrt.mpr hp_sq
      have hk_log : k ≤ Nat.log p M := Nat.le_log_of_pow_le hp.one_lt hmM
      refine Finset.mem_image.mpr ⟨⟨p, k⟩, ?_, rfl⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_sqrt⟩,
        hp⟩, Finset.mem_Icc.mpr ⟨hk2, hk_log⟩⟩
    calc ∑ m ∈ S, ArithmeticFunction.vonMangoldt m
      _ ≤ ∑ m ∈ T.image (fun pk ↦ pk.1 ^ pk.2), ArithmeticFunction.vonMangoldt m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ ∑ pk ∈ T, ArithmeticFunction.vonMangoldt (pk.1 ^ pk.2) :=
          Finset.sum_image_le_of_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
      _ = ∑ p ∈ P, ∑ k ∈ Finset.Icc 2 (Nat.log p M),
            ArithmeticFunction.vonMangoldt (p ^ k) := Finset.sum_sigma _ _ _
      _ ≤ ∑ _p ∈ P, Real.log M := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
          have hcongr : ∑ k ∈ Finset.Icc 2 (Nat.log p M), ArithmeticFunction.vonMangoldt (p ^ k) =
              ∑ _k ∈ Finset.Icc 2 (Nat.log p M), Real.log p := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
            rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
              ArithmeticFunction.vonMangoldt_apply_prime hp_pr]
          rw [hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard_le : ((Nat.log p M + 1 - 2 : ℕ) : ℝ) ≤ (Nat.log p M : ℝ) := by
            exact_mod_cast (by omega : Nat.log p M + 1 - 2 ≤ Nat.log p M)
          have hlogp_nonneg : 0 ≤ Real.log p :=
            Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
          have hpow_le : ((p ^ Nat.log p M : ℕ) : ℝ) ≤ M :=
            mod_cast Nat.pow_log_le_self p (by omega)
          have hpow_pos : (0 : ℝ) < (p ^ Nat.log p M : ℕ) :=
            mod_cast pow_pos hp_pr.pos _
          calc ((Nat.log p M + 1 - 2 : ℕ) : ℝ) * Real.log p
            _ ≤ (Nat.log p M : ℝ) * Real.log p :=
                mul_le_mul_of_nonneg_right hcard_le hlogp_nonneg
            _ = Real.log ((p ^ Nat.log p M : ℕ) : ℝ) := by
                push_cast
                rw [Real.log_pow]
            _ ≤ Real.log M := Real.log_le_log hpow_pos hpow_le
      _ ≤ (Nat.sqrt M : ℝ) * Real.log M := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hP_sub : P ⊆ Finset.Icc 1 (Nat.sqrt M) := fun p hp ↦ by
            obtain ⟨hp_icc, _⟩ := Finset.mem_filter.mp hp
            obtain ⟨hp2, hps⟩ := Finset.mem_Icc.mp hp_icc
            exact Finset.mem_Icc.mpr ⟨by omega, hps⟩
          have hcard : (P.card : ℝ) ≤ Nat.sqrt M := by
            have hc : P.card ≤ Nat.sqrt M := by simpa using Finset.card_le_card hP_sub
            exact_mod_cast hc
          exact mul_le_mul_of_nonneg_right hcard (Real.log_nonneg (by exact_mod_cast hM2.le))

/-- **Beurling–Fejér Hinge Prime Isolation Sandwich**:
(1) Non-negative Fejér-modulated quadratic hinge majorants upper-bound prime sums cleanly;
(2) Subtracting the explicit `log X * √M * log M` higher prime-power tail lower-bounds the pure
prime logarithmic hinge sum in terms of the full deconvolved von Mangoldt sum. -/
theorem prime_hinge_majorant_minorant_sandwich {X δ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ)
    (K M : ℕ) (θ : ℕ → ℝ) :
    (∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime,
        posHinge (Real.log (X / p)) * fejerKernel K (θ p) * Real.log p ≤
      ∑ m ∈ Finset.Icc 1 M,
        beurlingQuadHingeMajorant δ (Real.log (X / m)) * fejerKernel K (θ m) *
          ArithmeticFunction.vonMangoldt m) ∧
    (∑ m ∈ Finset.Icc 1 M, posHinge (Real.log (X / m)) * ArithmeticFunction.vonMangoldt m -
        Real.log X * (Nat.sqrt M : ℝ) * Real.log M ≤
      ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, posHinge (Real.log (X / p)) * Real.log p) := by
  constructor
  · rw [sum_vonMangoldt_eq_primes_add_higher_primePows
      (fun m ↦ beurlingQuadHingeMajorant δ (Real.log (X / m)) * fejerKernel K (θ m)) M]
    have hmaj : ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime,
        posHinge (Real.log (X / p)) * fejerKernel K (θ p) * Real.log p ≤
        ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime,
          beurlingQuadHingeMajorant δ (Real.log (X / p)) * fejerKernel K (θ p) * Real.log p := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_pr := (Finset.mem_filter.mp hp).2
      have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (posHinge_le_beurlingQuadHingeMajorant hδ _)
          (fejerKernel_nonneg K (θ p))) hlog_nn
    have htail_nn : 0 ≤ ∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ IsPrimePow m ∧ ¬ m.Prime),
        beurlingQuadHingeMajorant δ (Real.log (X / m)) * fejerKernel K (θ m) *
          ArithmeticFunction.vonMangoldt m := by
      refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (mul_nonneg ?_ (fejerKernel_nonneg K (θ m)))
        ArithmeticFunction.vonMangoldt_nonneg
      exact (posHinge_nonneg _).trans (posHinge_le_beurlingQuadHingeMajorant hδ _)
    linarith
  · rw [sum_vonMangoldt_eq_primes_add_higher_primePows (fun m ↦ posHinge (Real.log (X / m))) M]
    have htail_le : ∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ IsPrimePow m ∧ ¬ m.Prime),
        posHinge (Real.log (X / m)) * ArithmeticFunction.vonMangoldt m ≤
        Real.log X * ((Nat.sqrt M : ℝ) * Real.log M) := by
      calc ∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ IsPrimePow m ∧ ¬ m.Prime),
            posHinge (Real.log (X / m)) * ArithmeticFunction.vonMangoldt m
        _ ≤ ∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ IsPrimePow m ∧ ¬ m.Prime),
              Real.log X * ArithmeticFunction.vonMangoldt m := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm1 : (1 : ℝ) ≤ m := mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
            have hhinge_le : posHinge (Real.log (X / m)) ≤ Real.log X := by
              refine max_le ?_ (Real.log_nonneg hX)
              exact Real.log_le_log (div_pos (zero_lt_one.trans_le hX) (zero_lt_one.trans_le hm1))
                (div_le_self (zero_le_one.trans hX) hm1)
            exact mul_le_mul_of_nonneg_right hhinge_le ArithmeticFunction.vonMangoldt_nonneg
        _ = Real.log X * ∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ IsPrimePow m ∧ ¬ m.Prime),
              ArithmeticFunction.vonMangoldt m := (Finset.mul_sum _ _ _).symm
        _ ≤ Real.log X * ((Nat.sqrt M : ℝ) * Real.log M) :=
            mul_le_mul_of_nonneg_left (sum_higher_primePow_vonMangoldt_le M) (Real.log_nonneg hX)
    linarith

end PrimePowerIsolation

end PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
