/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Notation
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Euclidean Heat Kernel, Bessel Resolvent Kernel, and Flat Resolvent Identity

Provides the Euclidean Fourier-analytic engine on `CoordinateSpace (2 * n)` used by the flat-ball
Dolbeault resolvent parametrix:

1. **Heat and Bessel kernels (`EuclideanKernels`)**:
   - `dHeatKern n s z = (2π s)⁻ⁿ exp(-‖z‖² / (2s))`
   - `besselKernel n m z = ((m-1)!)⁻¹ (2π)⁻ⁿ ∫_{0}^{∞} t^{m-1-n} e^{-t} exp(-‖z‖² / (2t)) dt`
   - `scaledBesselKernel n m ε z = ε⁻ⁿ besselKernel n m ((√ε)⁻¹ • z)`
   - Gaussian inverse Fourier transform, normalization `∫ dHeatKern = 1`, semigroup law
     `∫ dHeatKern s₁ (z - y₁) * dHeatKern s₂ (z - y₂) = dHeatKern (s₁ + s₂) (y₁ - y₂)`,
     exponential decay and `∫ besselKernel = 1`, and the double-time Beta integral identity
     evaluating `∫₀^∞ ∫₀^∞ (t₁ⁿ e^{-t₁} / n!) (t₂ⁿ e^{-t₂} / n!) dHeatKern (ε(t₁ + t₂)) y`.
2. **Flat resolvent operator and weak delta identity (`FlatResolvent`)**:
   - `flatResolventOp n ε φ = φ - (ε / 2) • Δ φ` on `𝓢(CoordinateSpace (2 * n), F)`
   - Symmetry for the complex inner product via Green's identity
   - Exact weak delta identity
     `∫₀^∞ (tⁿ e^{-t} / n!) (∫_z ⟪dHeatKern (ε t) (z - y) • u, (L_ε^{n+1} φ) z⟫ dz) dt = ⟪u, φ y⟫`
   - Superpolynomial off-support bound for `(flatResolventOp n ε)^[k]` applied to
     `z ↦ ζ(z) * dHeatKern n (ε * t) (z - y)` when `dist z y ≥ r`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Laplacian LineDeriv
  RealInnerProductSpace SchwartzMap

namespace TauCeti

/-! ### Part 1: Elementary Real Decay, Gamma, and Beta Integrals -/

section ElementaryBounds

/-- Elementary AM-GM exponent split: `-t - a² / (2t) ≤ -t / 2 - a` for `t > 0`, `a ≥ 0`. -/
theorem neg_sub_sq_div_le {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    -t - a ^ 2 / (2 * t) ≤ -t / 2 - a := by
  have hsq : 0 ≤ (t - a) ^ 2 / (2 * t) := by positivity
  have hring : (t - a) ^ 2 / (2 * t) = t / 2 - a + a ^ 2 / (2 * t) := by
    field_simp
    ring
  have _ := ha
  linarith

/-- Polynomial absorption by decaying exponential: `u^k exp(-u) ≤ k!` for `u ≥ 0`. -/
theorem pow_mul_exp_neg_le_factorial (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ k * Real.exp (-u) ≤ (k.factorial : ℝ) := by
  have h1 : u ^ k / (k.factorial : ℝ) ≤ Real.exp u := by
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    calc u ^ k / (k.factorial : ℝ)
        ≤ ∑ i ∈ Finset.range (k + 1), u ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i : ℕ ↦ u ^ i / (i.factorial : ℝ))
            (fun i _ ↦ by positivity) hmem
      _ ≤ Real.exp u := Real.sum_le_exp_of_nonneg hu (k + 1)
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have h2 : u ^ k ≤ (k.factorial : ℝ) * Real.exp u := by
    rw [mul_comm]
    exact (div_le_iff₀ hfac).mp h1
  calc u ^ k * Real.exp (-u)
      ≤ ((k.factorial : ℝ) * Real.exp u) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (k.factorial : ℝ) * (Real.exp u * Real.exp (-u)) := by ring
    _ = (k.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Beta integral for natural exponents:
`∫_{0}^{s} t^n (s - t)^n dt = s^{2n+1} (n! * n! / (2n + 1)!)`. -/
theorem integral_Ioo_pow_mul_sub_pow (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioo (0 : ℝ) s, t ^ n * (s - t) ^ n =
      s ^ (2 * n + 1) * ((n.factorial : ℝ) * (n.factorial : ℝ) / ((2 * n + 1).factorial : ℝ)) := by
  have hioo : ∫ t in Ioo (0 : ℝ) s, t ^ n * (s - t) ^ n =
      ∫ t in (0 : ℝ)..s, t ^ n * (s - t) ^ n := by
    rw [intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo]
  rw [hioo]
  apply Complex.ofReal_injective
  have hcast :
      (((∫ t in (0 : ℝ)..s, t ^ n * (s - t) ^ n : ℝ) : ℂ)) =
        ∫ t in (0 : ℝ)..s,
          ((t : ℂ) ^ (((n : ℂ) + 1) - 1) * ((s : ℂ) - t) ^ (((n : ℂ) + 1) - 1)) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [add_sub_cancel_right, Complex.cpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_sub]
  rw [hcast, Complex.betaIntegral_scaled ((n : ℂ) + 1) ((n : ℂ) + 1) hs]
  have hre : 0 < (((n : ℂ) + 1)).re := by
    rw [Complex.add_re, Complex.natCast_re, Complex.one_re]
    positivity
  have hbg := Complex.Gamma_mul_Gamma_eq_betaIntegral hre hre
  have hsum : ((n : ℂ) + 1) + ((n : ℂ) + 1) = (((2 * n + 1 : ℕ) : ℂ) + 1) := by
    push_cast; ring
  have hsum_sub : ((n : ℂ) + 1) + ((n : ℂ) + 1) - 1 = ((2 * n + 1 : ℕ) : ℂ) := by
    push_cast; ring
  rw [hsum_sub, Complex.cpow_natCast]
  rw [hsum, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial] at hbg
  have hfac_ne : (((2 * n + 1).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hbeta : Complex.betaIntegral ((n : ℂ) + 1) ((n : ℂ) + 1) =
      (((n.factorial : ℕ) : ℂ) * ((n.factorial : ℕ) : ℂ)) / (((2 * n + 1).factorial : ℕ) : ℂ) :=
    eq_div_of_mul_eq hfac_ne (by rw [mul_comm]; exact hbg.symm)
  rw [hbeta]
  push_cast
  ring

end ElementaryBounds

/-! ### Part 2: Euclidean Heat Kernel and Bessel Kernel -/

section EuclideanKernels

/-- The Euclidean heat kernel on `CoordinateSpace (2 * n)` at time `s > 0`:
`dHeatKern n s z = (2π s)⁻ⁿ exp(-‖z‖² / (2s))`. -/
def dHeatKern (n : ℕ) (s : ℝ) (z : CoordinateSpace (2 * n)) : ℝ :=
  (2 * Real.pi * s)⁻¹ ^ n * Real.exp (-‖z‖ ^ 2 / (2 * s))

theorem dHeatKern_apply (n : ℕ) (s : ℝ) (z : CoordinateSpace (2 * n)) :
    dHeatKern n s z = (2 * Real.pi * s)⁻¹ ^ n * Real.exp (-‖z‖ ^ 2 / (2 * s)) := (rfl)

@[simp]
theorem heatKernel_zero (n : ℕ) (s : ℝ) :
    dHeatKern n s 0 = (2 * Real.pi * s)⁻¹ ^ n := by
  simp [dHeatKern]

theorem dHeatKern_neg (n : ℕ) (s : ℝ) (z : CoordinateSpace (2 * n)) :
    dHeatKern n s (-z) = dHeatKern n s z := by
  simp [dHeatKern]

theorem heatKernel_nonneg (n : ℕ) {s : ℝ} (hs : 0 < s) (z : CoordinateSpace (2 * n)) :
    0 ≤ dHeatKern n s z := by
  unfold dHeatKern
  positivity

theorem dHeatKern_pos (n : ℕ) {s : ℝ} (hs : 0 < s) (z : CoordinateSpace (2 * n)) :
    0 < dHeatKern n s z := by
  unfold dHeatKern
  positivity

/-- The unit-scale Bessel resolvent kernel of order `m` on `CoordinateSpace (2 * n)`:
for `m ≥ n + 1`, this is the inverse Fourier transform of `(1 + 2π² ‖ξ‖²)⁻ᵐ`. -/
def besselKernel (n m : ℕ) (z : CoordinateSpace (2 * n)) : ℝ :=
  ((m - 1).factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n *
    ∫ t in Ioi (0 : ℝ), t ^ (m - 1 - n) * Real.exp (-t) * Real.exp (-‖z‖ ^ 2 / (2 * t))

/-- The `ε`-scaled Bessel resolvent kernel of order `m` on `CoordinateSpace (2 * n)`. -/
def scaledBesselKernel (n m : ℕ) (ε : ℝ) (z : CoordinateSpace (2 * n)) : ℝ :=
  ε⁻¹ ^ n * besselKernel n m ((√ε)⁻¹ • z)

theorem scaledBesselKernel_apply (n m : ℕ) (ε : ℝ) (z : CoordinateSpace (2 * n)) :
    scaledBesselKernel n m ε z = ε⁻¹ ^ n * besselKernel n m ((√ε)⁻¹ • z) := (rfl)

@[simp]
theorem scaledBesselKernel_one (n m : ℕ) (z : CoordinateSpace (2 * n)) :
    scaledBesselKernel n m 1 z = besselKernel n m z := by
  simp [scaledBesselKernel]

/-- Representation of `scaledBesselKernel` as a Laplace transform of `dHeatKern`. -/
theorem scaledBesselKernel_eq_integral (n m : ℕ) (hm : n + 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (z : CoordinateSpace (2 * n)) :
    scaledBesselKernel n m ε z =
      ((m - 1).factorial : ℝ)⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ (m - 1) * Real.exp (-t) * dHeatKern n (ε * t) z := by
  unfold scaledBesselKernel besselKernel
  have h1 : ε⁻¹ ^ n * (((m - 1).factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n *
      ∫ t in Ioi (0 : ℝ), t ^ (m - 1 - n) * Real.exp (-t) *
        Real.exp (-‖(√ε)⁻¹ • z‖ ^ 2 / (2 * t))) =
      ((m - 1).factorial : ℝ)⁻¹ *
        ∫ t in Ioi (0 : ℝ), (ε⁻¹ ^ n * (2 * Real.pi)⁻¹ ^ n) *
          (t ^ (m - 1 - n) * Real.exp (-t) * Real.exp (-‖(√ε)⁻¹ • z‖ ^ 2 / (2 * t))) := by
    rw [MeasureTheory.integral_const_mul]
    ring
  rw [h1]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hnorm : ‖(√ε)⁻¹ • z‖ ^ 2 / (2 * t) = ‖z‖ ^ 2 / (2 * (ε * t)) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg ε)), mul_pow, inv_pow,
      Real.sq_sqrt hε.le]
    field_simp
  have hpow : t ^ (m - 1) * (2 * Real.pi * (ε * t))⁻¹ ^ n =
      ε⁻¹ ^ n * (2 * Real.pi)⁻¹ ^ n * t ^ (m - 1 - n) := by
    have hsplit : m - 1 = (m - 1 - n) + n := by omega
    conv_lhs => rw [hsplit]
    rw [pow_add, show 2 * Real.pi * (ε * t) = (2 * Real.pi) * ε * t by ring,
      mul_inv, mul_inv, mul_pow, mul_pow]
    calc t ^ (m - 1 - n) * t ^ n * ((2 * Real.pi)⁻¹ ^ n * ε⁻¹ ^ n * t⁻¹ ^ n)
        = ε⁻¹ ^ n * (2 * Real.pi)⁻¹ ^ n * t ^ (m - 1 - n) * (t * t⁻¹) ^ n := by
          rw [mul_pow]; ring
      _ = ε⁻¹ ^ n * (2 * Real.pi)⁻¹ ^ n * t ^ (m - 1 - n) := by
          rw [mul_inv_cancel₀ ht0, one_pow, mul_one]
  unfold dHeatKern
  rw [neg_div, neg_div, hnorm]
  calc ε⁻¹ ^ n * (2 * Real.pi)⁻¹ ^ n *
          (t ^ (m - 1 - n) * Real.exp (-t) * Real.exp (-(‖z‖ ^ 2 / (2 * (ε * t)))))
      = (ε⁻¹ ^ n * (2 * Real.pi)⁻¹ ^ n * t ^ (m - 1 - n)) *
          Real.exp (-t) * Real.exp (-(‖z‖ ^ 2 / (2 * (ε * t)))) := by ring
    _ = (t ^ (m - 1) * (2 * Real.pi * (ε * t))⁻¹ ^ n) *
          Real.exp (-t) * Real.exp (-(‖z‖ ^ 2 / (2 * (ε * t)))) := by rw [← hpow]
    _ = t ^ (m - 1) * Real.exp (-t) *
          ((2 * Real.pi * (ε * t))⁻¹ ^ n * Real.exp (-(‖z‖ ^ 2 / (2 * (ε * t))))) := by ring

private theorem heatGauss_re_pos {s : ℝ} (hs : 0 < s) :
    0 < ((2 * Real.pi ^ 2 * s : ℝ) : ℂ).re := by
  rw [Complex.ofReal_re]
  positivity

/-- The Schwartz Gaussian `ξ ↦ exp(-2π² s ‖ξ‖²)` whose inverse Fourier transform is
`dHeatKern n s`. -/
private def heatGauss (n : ℕ) {s : ℝ} (hs : 0 < s) : 𝓢(CoordinateSpace (2 * n), ℂ) :=
  SchwartzMap.gaussian (V := CoordinateSpace (2 * n)) (b := ((2 * Real.pi ^ 2 * s : ℝ) : ℂ))
    (heatGauss_re_pos hs)

/-- The inverse Fourier transform of `ξ ↦ exp(-2π² s ‖ξ‖²)` is `dHeatKern n s`. -/
private theorem fourierInv_heatGauss (n : ℕ) {s : ℝ} (hs : 0 < s) (z : CoordinateSpace (2 * n)) :
    (𝓕⁻ (heatGauss n hs) : 𝓢(CoordinateSpace (2 * n), ℂ)) z = (dHeatKern n s z : ℂ) := by
  unfold heatGauss
  rw [SchwartzMap.fourierInv_gaussian (heatGauss_re_pos hs) z]
  have hdim : (Module.finrank ℝ (CoordinateSpace (2 * n)) : ℂ) / 2 = (n : ℂ) := by
    rw [finrank_euclideanSpace_fin]
    push_cast
    ring
  rw [hdim, Complex.cpow_natCast]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hcoef : (Real.pi : ℂ) / ((2 * Real.pi ^ 2 * s : ℝ) : ℂ) =
      (((2 * Real.pi * s)⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hexp : -(Real.pi : ℂ) ^ 2 * (‖z‖ : ℂ) ^ 2 / ((2 * Real.pi ^ 2 * s : ℝ) : ℂ) =
      ((-‖z‖ ^ 2 / (2 * s) : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [hcoef, hexp, ← Complex.ofReal_pow, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rfl

/-- `dHeatKern n s` is integrable on `CoordinateSpace (2 * n)`. -/
theorem integrable_dolHeatKernel (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (dHeatKern n s) (volume : Measure (CoordinateSpace (2 * n))) := by
  have hint : Integrable (fun z ↦ ((𝓕⁻ (heatGauss n hs) : 𝓢(CoordinateSpace (2 * n), ℂ)) z).re) :=
    Complex.reCLM.integrable_comp (𝓕⁻ (heatGauss n hs) : 𝓢(CoordinateSpace (2 * n), ℂ)).integrable
  refine hint.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [fourierInv_heatGauss n hs z, Complex.ofReal_re]

/-- The Euclidean heat kernel has total mass `1`. -/
theorem integral_dHeatKern (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ z : CoordinateSpace (2 * n), dHeatKern n s z = 1 := by
  apply Complex.ofReal_injective
  have hofReal : ((∫ z : CoordinateSpace (2 * n), dHeatKern n s z : ℝ) : ℂ) =
      ∫ z : CoordinateSpace (2 * n), (dHeatKern n s z : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.integral_comp_comm (integrable_dolHeatKernel n hs)).symm
  rw [hofReal, Complex.ofReal_one]
  have h1 : (∫ z : CoordinateSpace (2 * n), (dHeatKern n s z : ℂ)) =
      (𝓕 (𝓕⁻ (heatGauss n hs) : 𝓢(CoordinateSpace (2 * n), ℂ))) 0 := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [fourierInv_heatGauss n hs z]
    simp
  rw [h1, FourierInvPair.fourier_fourierInv_eq]
  simp [heatGauss, SchwartzMap.gaussian_apply]

/-- Gaussian semigroup property:
`∫ z, dHeatKern n s₁ (z - y₁) * dHeatKern n s₂ (z - y₂) = dHeatKern n (s₁ + s₂) (y₁ - y₂)`. -/
theorem integral_heatKernel_mul_heatKernel (n : ℕ) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (y₁ y₂ : CoordinateSpace (2 * n)) :
    ∫ z : CoordinateSpace (2 * n),
        dHeatKern n s₁ (z - y₁) * dHeatKern n s₂ (z - y₂) =
      dHeatKern n (s₁ + s₂) (y₁ - y₂) := by
  apply Complex.ofReal_injective
  have hint_prod : Integrable (fun z : CoordinateSpace (2 * n) ↦
      dHeatKern n s₁ (z - y₁) * dHeatKern n s₂ (z - y₂)) volume := by
    have h1 : Integrable (fun z : CoordinateSpace (2 * n) ↦ dHeatKern n s₂ (z - y₂)) volume :=
      (integrable_dolHeatKernel n hs₂).comp_sub_right y₂
    refine (h1.const_mul ((2 * Real.pi * s₁)⁻¹ ^ n)).mono' ?_
      (Filter.Eventually.of_forall fun z ↦ ?_)
    · exact ((by unfold dHeatKern; fun_prop : Continuous fun z ↦
        dHeatKern n s₁ (z - y₁) * dHeatKern n s₂ (z - y₂))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg n hs₁ _) (heatKernel_nonneg n hs₂ _))]
      refine mul_le_mul_of_nonneg_right ?_ (heatKernel_nonneg n hs₂ _)
      unfold dHeatKern
      have hexp : Real.exp (-‖z - y₁‖ ^ 2 / (2 * s₁)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
      calc (2 * Real.pi * s₁)⁻¹ ^ n * Real.exp (-‖z - y₁‖ ^ 2 / (2 * s₁))
          ≤ (2 * Real.pi * s₁)⁻¹ ^ n * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (2 * Real.pi * s₁)⁻¹ ^ n := mul_one _
  have hofReal : ((∫ z : CoordinateSpace (2 * n),
      dHeatKern n s₁ (z - y₁) * dHeatKern n s₂ (z - y₂) : ℝ) : ℂ) =
      ∫ z : CoordinateSpace (2 * n),
        ((dHeatKern n s₁ (z - y₁) * dHeatKern n s₂ (z - y₂) : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.integral_comp_comm hint_prod).symm
  rw [hofReal]
  have htrans :
      (∫ z : CoordinateSpace (2 * n),
          ((dHeatKern n s₁ (z - y₁) * dHeatKern n s₂ (z - y₂) : ℝ) : ℂ)) =
        ∫ z : CoordinateSpace (2 * n),
          (𝓕⁻ (heatGauss n hs₁) : 𝓢(CoordinateSpace (2 * n), ℂ)) ((y₁ - y₂) - z) •
            (𝓕⁻ (heatGauss n hs₂) : 𝓢(CoordinateSpace (2 * n), ℂ)) z := by
    rw [← integral_add_right_eq_self _ y₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [fourierInv_heatGauss n hs₁, fourierInv_heatGauss n hs₂, smul_eq_mul, Complex.ofReal_mul]
    have hsub : z + y₂ - y₁ = -((y₁ - y₂) - z) := by abel
    rw [hsub, dHeatKern_neg, add_sub_cancel_right]
  rw [htrans, ← SchwartzMap.fourierMultiplierCLM_apply_eq_integral,
    SchwartzMap.fourierMultiplierCLM_apply, FourierInvPair.fourier_fourierInv_eq]
  have hprod :
      SchwartzMap.smulLeftCLM ℂ (heatGauss n hs₁ : CoordinateSpace (2 * n) → ℂ)
          (heatGauss n hs₂) =
        heatGauss n (add_pos hs₁ hs₂) := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply (heatGauss n hs₁).hasTemperateGrowth]
    simp only [heatGauss, SchwartzMap.gaussian_apply, smul_eq_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hprod, fourierInv_heatGauss n (add_pos hs₁ hs₂)]

/-- Convolution of `dHeatKern n s` against a Schwartz function in frequency space. -/
theorem integral_heatKernel_mul_schwartz (n : ℕ) {s : ℝ} (hs : 0 < s)
    (φ : 𝓢(CoordinateSpace (2 * n), ℂ)) (y : CoordinateSpace (2 * n)) :
    ∫ z : CoordinateSpace (2 * n), (dHeatKern n s (z - y) : ℂ) * φ z =
      ∫ ξ : CoordinateSpace (2 * n),
        Real.fourierChar (⟪ξ, y⟫_ℝ) •
          ((Real.exp (-2 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2) : ℝ) •
            (𝓕 φ : 𝓢(CoordinateSpace (2 * n), ℂ)) ξ) := by
  have h1 :
      (∫ z : CoordinateSpace (2 * n), (dHeatKern n s (z - y) : ℂ) * φ z) =
        SchwartzMap.fourierMultiplierCLM ℂ (heatGauss n hs) φ y := by
    rw [SchwartzMap.fourierMultiplierCLM_apply_eq_integral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [fourierInv_heatGauss n hs, smul_eq_mul]
    have hneg : y - z = -(z - y) := by abel
    rw [hneg, dHeatKern_neg]
  rw [h1, SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply (heatGauss n hs).hasTemperateGrowth]
  simp only [heatGauss, SchwartzMap.gaussian_apply, Complex.real_smul, smul_eq_mul]
  congr 1
  congr 1
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem besselKernel_nonneg (n m : ℕ) (z : CoordinateSpace (2 * n)) :
    0 ≤ besselKernel n m z := by
  unfold besselKernel
  refine mul_nonneg (by positivity) ?_
  exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
    have : 0 ≤ t := ht.le
    positivity

/-- Exponential decay of `besselKernel n m`: `besselKernel n m z ≤ C exp(-‖z‖)` for `m ≥ n + 1`. -/
theorem exists_besselKernel_le_mul_exp (n m : ℕ) (hm : n + 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : CoordinateSpace (2 * n),
      besselKernel n m z ≤ C * Real.exp (-‖z‖) := by
  have _ := hm
  let k := m - 1 - n
  let I₀ : ℝ := ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-((1 / 2 : ℝ) * t))
  have hI₀_nn : 0 ≤ I₀ :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (pow_nonneg ht.le k) (Real.exp_pos _).le
  refine ⟨((m - 1).factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n * I₀, by positivity, fun z ↦ ?_⟩
  unfold besselKernel
  have hint_dom : IntegrableOn (fun t : ℝ ↦
      t ^ k * Real.exp (-((1 / 2 : ℝ) * t)) * Real.exp (-‖z‖)) (Ioi 0) volume :=
    (integrableOn_pow_mul_exp_neg_mul_Ioi k (b := 1 / 2) (by norm_num)).mul_const _
  have hint_lhs : IntegrableOn (fun t : ℝ ↦
      t ^ k * Real.exp (-t) * Real.exp (-‖z‖ ^ 2 / (2 * t))) (Ioi 0) volume := by
    refine (integrableOn_pow_mul_exp_neg_mul_Ioi k (b := 1) one_pos).mono' ?_ ?_
    · exact (((continuousOn_id.pow k).mul
          (Real.continuous_exp.comp continuous_neg).continuousOn).mul
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
            fun t ht ↦ mul_ne_zero two_ne_zero (Set.mem_Ioi.mp ht).ne'))).aestronglyMeasurable
          measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := ht.le
      rw [Real.norm_of_nonneg (by positivity), one_mul]
      have hexp : Real.exp (-‖z‖ ^ 2 / (2 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
      calc t ^ k * Real.exp (-t) * Real.exp (-‖z‖ ^ 2 / (2 * t))
          ≤ t ^ k * Real.exp (-t) * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = t ^ k * Real.exp (-t) := mul_one _
  have hle : (∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-t) * Real.exp (-‖z‖ ^ 2 / (2 * t))) ≤
      I₀ * Real.exp (-‖z‖) := by
    rw [← MeasureTheory.integral_mul_const]
    refine setIntegral_mono_on hint_lhs hint_dom measurableSet_Ioi fun t ht ↦ ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht.le k)
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h := neg_sub_sq_div_le ht (norm_nonneg z)
    rw [neg_div]
    linarith
  have hcoef_nn : 0 ≤ ((m - 1).factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n := by positivity
  calc ((m - 1).factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n *
          ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-t) * Real.exp (-‖z‖ ^ 2 / (2 * t))
      ≤ ((m - 1).factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n * (I₀ * Real.exp (-‖z‖)) :=
        mul_le_mul_of_nonneg_left hle hcoef_nn
    _ = (((m - 1).factorial : ℝ)⁻¹ * (2 * Real.pi)⁻¹ ^ n * I₀) * Real.exp (-‖z‖) := by ring

/-- Continuity of `besselKernel n m` for `m ≥ n + 1`. -/
theorem continuous_besselKernel (n m : ℕ) (hm : n + 1 ≤ m) :
    Continuous (besselKernel n m) := by
  let k := m - 1 - n
  have _ := hm
  unfold besselKernel
  refine continuous_const.mul ?_
  refine MeasureTheory.continuous_of_dominated
      (bound := fun t : ℝ ↦ t ^ k * Real.exp (-(1 * t))) ?_ ?_ ?_ ?_
  · intro z
    exact (((continuousOn_id.pow k).mul (Real.continuous_exp.comp continuous_neg).continuousOn).mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun t ht ↦ mul_ne_zero two_ne_zero (Set.mem_Ioi.mp ht).ne'))).aestronglyMeasurable
      measurableSet_Ioi
  · intro z
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := ht.le
    rw [Real.norm_of_nonneg (by positivity), one_mul]
    have hexp : Real.exp (-‖z‖ ^ 2 / (2 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
    calc t ^ k * Real.exp (-t) * Real.exp (-‖z‖ ^ 2 / (2 * t))
        ≤ t ^ k * Real.exp (-t) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = t ^ k * Real.exp (-t) := mul_one _
  · exact integrableOn_pow_mul_exp_neg_mul_Ioi k one_pos
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    fun_prop

/-- Integrability of `z ↦ exp(-c ‖z‖)` on `CoordinateSpace d` for `c > 0`. -/
theorem integrable_exp_neg_mul_norm_coord (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : CoordinateSpace d ↦ Real.exp (-c * ‖z‖)) volume := by
  have h1 : Integrable (fun z : CoordinateSpace d ↦ ∏ j : Fin d, Real.exp (-(c / √(d + 1)) * |z j|))
      volume := by
    let e := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    have h1d : Integrable (fun x : ℝ ↦ Real.exp (-(c / √(d + 1)) * |x|)) volume := by
      have ha : 0 < c / √(d + 1) := by positivity
      have hpos : IntegrableOn (fun x : ℝ ↦ Real.exp (-(c / √(d + 1)) * x)) (Ioi 0) volume :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      have hneg : IntegrableOn (fun x : ℝ ↦ Real.exp ((c / √(d + 1)) * x)) (Iic 0) volume := by
        have hcomp := (integrable_indicator_iff measurableSet_Ioi).mpr hpos
        have hneg_ind := hcomp.comp_neg
        have hIio : IntegrableOn (fun x : ℝ ↦ Real.exp ((c / √(d + 1)) * x)) (Iio 0) volume := by
          rw [← integrable_indicator_iff measurableSet_Iio]
          refine hneg_ind.congr (Filter.Eventually.of_forall fun x ↦ ?_)
          by_cases hx : x < 0
          · have hnx : 0 < -x := neg_pos.mpr hx
            simp [Set.indicator, hx, hnx]
          · have hnx : ¬ (0 < -x) := by linarith
            simp [Set.indicator, hx, hnx]
        exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
      refine IntegrableOn.union ?_ ?_
      · refine hneg.congr_fun (fun x hx ↦ ?_) measurableSet_Iic
        rw [abs_of_nonpos hx]; ring_nf
      · refine hpos.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
        rw [abs_of_pos hx]
    have hpi : Integrable (fun x : Fin d → ℝ ↦ ∏ j : Fin d, Real.exp (-(c / √(d + 1)) * |x j|))
        volume :=
      Integrable.fintype_prod (f := fun (_ : Fin d) (x : ℝ) ↦ Real.exp (-(c / √(d + 1)) * |x|))
        fun _ ↦ h1d
    exact (e.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr hpi
  refine h1.mono' (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hsum : ∑ j : Fin d, |z j| ≤ √(d + 1) * ‖z‖ := by
    have hsq : (∑ j : Fin d, |z j|) ^ 2 ≤ (d : ℝ) * ∑ j : Fin d, |z j| ^ 2 := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin d ↦ |z j|)
      simpa using hcs
    have hnorm : ∑ j : Fin d, |z j| ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs]
    have hle : (∑ j : Fin d, |z j|) ^ 2 ≤ (√(d + 1) * ‖z‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← hnorm]
      calc (∑ j : Fin d, |z j|) ^ 2 ≤ (d : ℝ) * ∑ j : Fin d, |z j| ^ 2 := hsq
        _ ≤ ((d : ℝ) + 1) * ∑ j : Fin d, |z j| ^ 2 := by
            gcongr; linarith
    exact le_of_sq_le_sq hle (by positivity)
  have hdiv : (∑ j : Fin d, |z j|) / √(d + 1) ≤ ‖z‖ := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hrew : ∑ j : Fin d, -(c / √(d + 1)) * |z j| = -c * ((∑ j : Fin d, |z j|) / √(d + 1)) := by
    rw [← Finset.mul_sum]
    ring
  rw [hrew]
  nlinarith

/-- `besselKernel n m` is integrable on `CoordinateSpace (2 * n)` and has total integral `1`
for all `m ≥ n + 1`. -/
theorem integrable_besselKernel (n m : ℕ) (hm : n + 1 ≤ m) :
    Integrable (besselKernel n m) (volume : Measure (CoordinateSpace (2 * n))) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_besselKernel_le_mul_exp n m hm
  have hdom : Integrable (fun z : CoordinateSpace (2 * n) ↦ C * Real.exp (-1 * ‖z‖)) volume :=
    (integrable_exp_neg_mul_norm_coord (2 * n) one_pos).const_mul C
  refine hdom.mono' (continuous_besselKernel n m hm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (besselKernel_nonneg n m z), neg_one_mul]
  exact hC z

/-- The unit-scale Bessel kernel has total integral `1` for `m ≥ n + 1`. -/
theorem integral_besselKernel (n m : ℕ) (hm : n + 1 ≤ m) :
    ∫ z : CoordinateSpace (2 * n), besselKernel n m z = 1 := by
  have hrewrite : ∀ z : CoordinateSpace (2 * n), besselKernel n m z =
      ((m - 1).factorial : ℝ)⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ (m - 1) * Real.exp (-t) * dHeatKern n t z := fun z ↦ by
    have h := scaledBesselKernel_eq_integral n m hm one_pos z
    simpa [scaledBesselKernel_one, one_mul] using h
  simp_rw [hrewrite, MeasureTheory.integral_const_mul]
  let F : CoordinateSpace (2 * n) × ℝ → ℝ :=
    fun p ↦ p.2 ^ (m - 1) * Real.exp (-p.2) * dHeatKern n p.2 p.1
  have hF_meas : AEStronglyMeasurable F
      ((volume : Measure (CoordinateSpace (2 * n))).prod
        (volume.restrict (Ioi (0 : ℝ)))) := by
    have hm : Measurable F := by
      unfold F dHeatKern
      fun_prop
    exact hm.aestronglyMeasurable
  have hF_int : Integrable F
      ((volume : Measure (CoordinateSpace (2 * n))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      dsimp only [F]
      exact (integrable_dolHeatKernel n ht).const_mul _
    · have hnorm_eq : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
          (∫ z : CoordinateSpace (2 * n), ‖F (z, t)‖) = t ^ (m - 1) * Real.exp (-(1 * t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 ≤ t := ht.le
        have h1 : ∀ z, ‖F (z, t)‖ = (t ^ (m - 1) * Real.exp (-t)) * dHeatKern n t z := fun z ↦
          Real.norm_of_nonneg (mul_nonneg (by positivity) (heatKernel_nonneg n ht z))
        simp_rw [h1, MeasureTheory.integral_const_mul, integral_dHeatKern n ht, mul_one, one_mul]
      exact (integrableOn_pow_mul_exp_neg_mul_Ioi (m - 1) one_pos).congr
        (hnorm_eq.mono fun _ h ↦ h.symm)
  rw [MeasureTheory.integral_integral_swap hF_int]
  have hinner : ∫ t in Ioi (0 : ℝ), ∫ z : CoordinateSpace (2 * n), F (z, t) =
      ∫ t in Ioi (0 : ℝ), t ^ (m - 1) * Real.exp (-(1 * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp_rw [F, MeasureTheory.integral_const_mul, integral_dHeatKern n ht, mul_one, one_mul]
  rw [hinner, integral_pow_mul_exp_neg_mul_Ioi (m - 1) one_pos, one_pow, div_one]
  have hfac : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact inv_mul_cancel₀ hfac

/-- **Double-time Beta-integral heat-kernel identity**:
integrating `dHeatKern n (ε (t₁ + t₂)) y` against the product Gamma density
`((n!)⁻¹ t₁ⁿ e^{-t₁}) ((n!)⁻¹ t₂ⁿ e^{-t₂})` yields `scaledBesselKernel n (2 * (n + 1)) ε y`. -/
theorem double_integral_heatKernel_eq_scaledBesselKernel (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (y : CoordinateSpace (2 * n)) :
    ∫ t₁ in Ioi (0 : ℝ), ∫ t₂ in Ioi (0 : ℝ),
        ((n.factorial : ℝ)⁻¹ * t₁ ^ n * Real.exp (-t₁)) *
          ((n.factorial : ℝ)⁻¹ * t₂ ^ n * Real.exp (-t₂)) *
            dHeatKern n (ε * (t₁ + t₂)) y =
      scaledBesselKernel n (2 * (n + 1)) ε y := by
  let H : ℝ → ℝ := fun s ↦ Real.exp (-s) * dHeatKern n (ε * s) y
  have hshift (t₁ : ℝ) (ht₁ : 0 < t₁) :
      (∫ t₂ in Ioi (0 : ℝ),
          ((n.factorial : ℝ)⁻¹ * t₁ ^ n * Real.exp (-t₁)) *
            ((n.factorial : ℝ)⁻¹ * t₂ ^ n * Real.exp (-t₂)) *
              dHeatKern n (ε * (t₁ + t₂)) y) =
        ((n.factorial : ℝ)⁻¹ * (n.factorial : ℝ)⁻¹) *
          ∫ s in Ioi (0 : ℝ),
            if t₁ < s then t₁ ^ n * (s - t₁) ^ n * H s else 0 := by
    have hfactor : ∀ t₂ : ℝ,
        ((n.factorial : ℝ)⁻¹ * t₁ ^ n * Real.exp (-t₁)) *
          ((n.factorial : ℝ)⁻¹ * t₂ ^ n * Real.exp (-t₂)) *
            dHeatKern n (ε * (t₁ + t₂)) y =
          ((n.factorial : ℝ)⁻¹ * (n.factorial : ℝ)⁻¹) *
            (t₁ ^ n * t₂ ^ n * H (t₁ + t₂)) := fun t₂ ↦ by
      simp only [H, neg_add, Real.exp_add]
      ring
    simp_rw [hfactor, MeasureTheory.integral_const_mul]
    congr 1
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_left_eq_self _ (-t₁)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    by_cases hs : t₁ < s
    · have hs0 : 0 < s := lt_trans ht₁ hs
      have hst : 0 < -t₁ + s := by linarith
      simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hst),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hs0), hs, ↓reduceIte]
      have h1 : -t₁ + s = s - t₁ := by ring
      have h2 : t₁ + (s - t₁) = s := by ring
      rw [h1, h2]
    · have hst : ¬ (0 < -t₁ + s) := by linarith
      simp only [Set.indicator_of_notMem (show -t₁ + s ∉ Ioi (0 : ℝ) from hst)]
      by_cases hs0 : 0 < s
      · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hs0), hs]
      · simp [Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs0)]
  rw [setIntegral_congr_fun measurableSet_Ioi hshift, MeasureTheory.integral_const_mul]
  let G : ℝ × ℝ → ℝ := fun p ↦ if p.1 < p.2 then p.1 ^ n * (p.2 - p.1) ^ n * H p.2 else 0
  have hG_int : Integrable G
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hH_meas : Measurable H := by
      unfold H dHeatKern
      fun_prop
    have hm : Measurable G :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        (((measurable_fst.pow_const n).mul ((measurable_snd.sub measurable_fst).pow_const n)).mul
          (hH_meas.comp measurable_snd)) measurable_const
    have hG_meas : AEStronglyMeasurable G
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      hm.aestronglyMeasurable
    rw [integrable_prod_iff' hG_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hdom : IntegrableOn (fun t₁ : ℝ ↦
          if t₁ < s then s ^ n * s ^ n * |H s| else 0) (Ioi 0) volume := by
        have hioo : IntegrableOn (fun _ : ℝ ↦ s ^ n * s ^ n * |H s|) (Ioo 0 s) volume :=
          integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        rw [← integrable_indicator_iff measurableSet_Ioo] at hioo
        rw [← integrable_indicator_iff measurableSet_Ioi]
        refine hioo.congr (Filter.Eventually.of_forall fun t₁ ↦ ?_)
        by_cases h1 : 0 < t₁
        · by_cases h2 : t₁ < s
          · simp [Set.indicator, h1, h2]
          · simp [Set.indicator, h1, h2]
        · simp [Set.indicator, h1]
      refine hdom.mono'
        (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t₁ ht₁
      simp only [G]
      split_ifs with hlt
      · have ht₁_pos : 0 < t₁ := ht₁
        have hpos : 0 ≤ t₁ ^ n * (s - t₁) ^ n := mul_nonneg (pow_nonneg ht₁_pos.le n)
          (pow_nonneg (sub_nonneg.mpr hlt.le) n)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ ht₁_pos.le hlt.le n)
            (pow_le_pow_left₀ (sub_nonneg.mpr hlt.le) (by linarith) n)
            (pow_nonneg (sub_nonneg.mpr hlt.le) n) (pow_nonneg (by linarith) n))
          (abs_nonneg _)
      · simp
    · have hbound : IntegrableOn (fun s : ℝ ↦
          (2 * Real.pi * ε)⁻¹ ^ n * s ^ (n + 1) * Real.exp (-(1 * s))) (Ioi 0) volume := by
        refine ((integrableOn_pow_mul_exp_neg_mul_Ioi (n + 1) one_pos).const_mul
          ((2 * Real.pi * ε)⁻¹ ^ n)).congr (Filter.Eventually.of_forall fun s ↦ by ring)
      refine hbound.mono' (hm.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs_pos : 0 < s := hs
      have hH_nn : 0 ≤ H s :=
        mul_nonneg (Real.exp_pos _).le (heatKernel_nonneg n (mul_pos hε hs_pos) y)
      have hH_le : H s ≤ (2 * Real.pi * ε * s)⁻¹ ^ n * Real.exp (-s) := by
        unfold H dHeatKern
        have hexp : Real.exp (-‖y‖ ^ 2 / (2 * (ε * s))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
        calc Real.exp (-s) * ((2 * Real.pi * (ε * s))⁻¹ ^ n * Real.exp (-‖y‖ ^ 2 / (2 * (ε * s))))
            ≤ Real.exp (-s) * ((2 * Real.pi * (ε * s))⁻¹ ^ n * 1) := by
              have hnn : 0 ≤ (2 * Real.pi * (ε * s))⁻¹ ^ n := by positivity
              gcongr
          _ = (2 * Real.pi * ε * s)⁻¹ ^ n * Real.exp (-s) := by ring
      have hint_eq : (∫ t₁ in Ioi (0 : ℝ), ‖G (t₁, s)‖) =
          H s * ∫ t₁ in Ioo (0 : ℝ) s, t₁ ^ n * (s - t₁) ^ n := by
        rw [← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_indicator measurableSet_Ioi,
          ← MeasureTheory.integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t₁ ↦ ?_)
        by_cases h1 : 0 < t₁
        · by_cases h2 : t₁ < s
          · have hnn : 0 ≤ t₁ ^ n * (s - t₁) ^ n * H s :=
              mul_nonneg (mul_nonneg (pow_nonneg h1.le n) (pow_nonneg (sub_nonneg.mpr h2.le) n))
                hH_nn
            simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr h1),
              Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨h1, h2⟩), G, h2, ↓reduceIte,
              Real.norm_of_nonneg hnn]
            ring
          · simp [Set.indicator, h1, h2, G]
        · simp [Set.indicator, h1]
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _),
        hint_eq, integral_Ioo_pow_mul_sub_pow n hs_pos]
      have hfac_le : (n.factorial : ℝ) * (n.factorial : ℝ) / ((2 * n + 1).factorial : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hnat : n.factorial * n.factorial ≤ (2 * n + 1).factorial := by
          have h1 : n.factorial * n.factorial ≤ (n + n).factorial := by
            have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n n)
            rw [Nat.add_sub_cancel_left] at hc
            have hpos : 1 ≤ (n + n).choose n := Nat.choose_pos (Nat.le_add_right n n)
            nlinarith
          have h2 : (n + n).factorial ≤ (2 * n + 1).factorial :=
            Nat.factorial_le (by omega)
          exact h1.trans h2
        exact_mod_cast hnat
      have hs0 : s ≠ 0 := hs_pos.ne'
      have hpow_s : (2 * Real.pi * ε * s)⁻¹ ^ n * s ^ (2 * n + 1) =
          (2 * Real.pi * ε)⁻¹ ^ n * s ^ (n + 1) := by
        rw [mul_inv, mul_pow, show 2 * n + 1 = n + (n + 1) by omega, pow_add]
        calc (2 * Real.pi * ε)⁻¹ ^ n * s⁻¹ ^ n * (s ^ n * s ^ (n + 1))
            = (2 * Real.pi * ε)⁻¹ ^ n * s ^ (n + 1) * (s⁻¹ * s) ^ n := by
              rw [mul_pow]; ring
          _ = (2 * Real.pi * ε)⁻¹ ^ n * s ^ (n + 1) := by
              rw [inv_mul_cancel₀ hs0, one_pow, mul_one]
      rw [one_mul]
      calc H s * (s ^ (2 * n + 1) *
              ((n.factorial : ℝ) * (n.factorial : ℝ) / ((2 * n + 1).factorial : ℝ)))
          ≤ ((2 * Real.pi * ε * s)⁻¹ ^ n * Real.exp (-s)) * (s ^ (2 * n + 1) * 1) := by
            gcongr
        _ = ((2 * Real.pi * ε * s)⁻¹ ^ n * s ^ (2 * n + 1)) * Real.exp (-s) := by ring
        _ = (2 * Real.pi * ε)⁻¹ ^ n * s ^ (n + 1) * Real.exp (-s) := by rw [hpow_s]
  rw [MeasureTheory.integral_integral_swap hG_int]
  have houter :
      (∫ s in Ioi (0 : ℝ), ∫ t₁ in Ioi (0 : ℝ), G (t₁, s)) =
        ((n.factorial : ℝ) * (n.factorial : ℝ) / ((2 * n + 1).factorial : ℝ)) *
          ∫ s in Ioi (0 : ℝ), s ^ (2 * n + 1) * H s := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have h1 : (∫ t₁ in Ioi (0 : ℝ), G (t₁, s)) =
        (∫ t₁ in Ioo (0 : ℝ) s, t₁ ^ n * (s - t₁) ^ n) * H s := by
      rw [← MeasureTheory.integral_mul_const,
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t₁ ↦ ?_)
      by_cases h1 : 0 < t₁
      · by_cases h2 : t₁ < s
        · simp [Set.indicator, h1, h2, G]
        · simp [Set.indicator, h1, h2, G]
      · simp [Set.indicator, h1, G]
    rw [h1, integral_Ioo_pow_mul_sub_pow n hs]
    ring
  rw [houter, scaledBesselKernel_eq_integral n (2 * (n + 1)) (by omega) hε y]
  have hdeg : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  rw [hdeg]
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcoeff :
      (n.factorial : ℝ)⁻¹ * (n.factorial : ℝ)⁻¹ *
          ((n.factorial : ℝ) * (n.factorial : ℝ) / ((2 * n + 1).factorial : ℝ)) =
        ((2 * n + 1).factorial : ℝ)⁻¹ := by
    field_simp
  rw [← mul_assoc, hcoeff]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  simp only [H]
  ring

end EuclideanKernels

/-! ### Part 3: Flat Resolvent Operator, Weak Delta Identity, and Off-Support Decay -/

section FlatResolvent

/-- The flat Euclidean resolvent operator `φ ↦ φ - (ε / 2) • Δ φ` on Schwartz functions on
`CoordinateSpace (2 * n)` with values in a complex normed space `F`. -/
def flatResolventOp (n : ℕ) (ε : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (φ : 𝓢(CoordinateSpace (2 * n), F)) : 𝓢(CoordinateSpace (2 * n), F) :=
  φ - ((ε / 2 : ℝ) : ℂ) • Δ φ

@[simp]
theorem flatResolventOp_zero (n : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (φ : 𝓢(CoordinateSpace (2 * n), F)) :
    flatResolventOp n 0 φ = φ := by
  simp [flatResolventOp]

theorem flatResolventOp_apply_eq_coordinateDeriv (n : ℕ) (ε : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (φ : 𝓢(CoordinateSpace (2 * n), F)) (z : CoordinateSpace (2 * n)) :
    flatResolventOp n ε φ z =
      φ z - ((ε / 2 : ℝ) : ℂ) • ∑ j : Fin (2 * n), coordinateDeriv [j, j] (φ : _ → F) z := by
  simp only [flatResolventOp, sub_apply, smul_apply]
  congr 2
  let b := EuclideanSpace.basisFun (Fin (2 * n)) ℝ
  rw [SchwartzMap.laplacian_eq_sum b, _root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbj : b j = EuclideanSpace.single j 1 := by
    ext i
    simp [b, EuclideanSpace.single, eq_comm]
  have h1 : ((∂_{b j} φ : 𝓢(CoordinateSpace (2 * n), F)) : CoordinateSpace (2 * n) → F) =
      coordinateDeriv [j] (φ : _ → F) := by
    funext w
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, coordinateDeriv_cons, coordinateDeriv_nil, hbj]
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, h1, hbj]
  exact (coordinateDeriv_cons j [j] (φ : _ → F) z).symm

theorem flatResolventOp_postcompCLM (n : ℕ) (ε : ℝ) {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : F →L[ℂ] G) (φ : 𝓢(CoordinateSpace (2 * n), F)) :
    flatResolventOp n ε (φ.postcompCLM (L.restrictScalars ℝ)) =
      (flatResolventOp n ε φ).postcompCLM (L.restrictScalars ℝ) := by
  ext z
  simp only [flatResolventOp, SchwartzMap.postcompCLM_apply, sub_apply, smul_apply,
    TauCeti.laplacian_postcompCLM]
  change L (φ z) - ((ε / 2 : ℝ) : ℂ) • L ((Δ φ) z) = L (φ z - ((ε / 2 : ℝ) : ℂ) • (Δ φ) z)
  rw [map_sub, map_smul]

theorem flatResolventOp_iterate_postcompCLM (n : ℕ) (ε : ℝ) {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : F →L[ℂ] G) (k : ℕ) (φ : 𝓢(CoordinateSpace (2 * n), F)) :
    (flatResolventOp n ε)^[k] (φ.postcompCLM (L.restrictScalars ℝ)) =
      ((flatResolventOp n ε)^[k] φ).postcompCLM (L.restrictScalars ℝ) := by
  induction k generalizing φ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      flatResolventOp_postcompCLM, ih]

theorem tsupport_flatResolventOp_subset (n : ℕ) (ε : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (φ : 𝓢(CoordinateSpace (2 * n), F)) :
    tsupport (flatResolventOp n ε φ : CoordinateSpace (2 * n) → F) ⊆
      tsupport (φ : CoordinateSpace (2 * n) → F) := by
  refine closure_minimal (fun z hz ↦ ?_) isClosed_closure
  by_contra hnot
  have hev : (φ : CoordinateSpace (2 * n) → F) =ᶠ[𝓝 z] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hnot
  have hval : flatResolventOp n ε φ z = 0 := by
    rw [flatResolventOp_apply_eq_coordinateDeriv, hev.eq_of_nhds, Pi.zero_apply]
    have hsum : ∑ j : Fin (2 * n), coordinateDeriv [j, j] (φ : _ → F) z = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [(hev.coordinateDeriv [j, j]).eq_of_nhds, coordinateDeriv_zero]
      rfl
    rw [hsum, smul_zero, sub_zero]
  exact hz hval

theorem tsupport_flatResolventOp_iterate_subset (n : ℕ) (ε : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (k : ℕ) (φ : 𝓢(CoordinateSpace (2 * n), F)) :
    tsupport ((flatResolventOp n ε)^[k] φ : CoordinateSpace (2 * n) → F) ⊆
      tsupport (φ : CoordinateSpace (2 * n) → F) := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (tsupport_flatResolventOp_subset n ε _).trans ih

theorem fourier_flatResolventOp_apply (n : ℕ) (ε : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (φ : 𝓢(CoordinateSpace (2 * n), F)) (ξ : CoordinateSpace (2 * n)) :
    (𝓕 (flatResolventOp n ε φ) : 𝓢(CoordinateSpace (2 * n), F)) ξ =
      ((1 + 2 * Real.pi ^ 2 * ε * ‖ξ‖ ^ 2 : ℝ) : ℂ) •
        (𝓕 φ : 𝓢(CoordinateSpace (2 * n), F)) ξ := by
  unfold flatResolventOp
  rw [← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), map_sub, map_smul,
    SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourierTransformCLM_apply,
    sub_apply, smul_apply, SchwartzMap.fourier_laplacian_apply,
    ← Complex.coe_smul, smul_smul]
  have hcoef : (1 : ℂ) - ((ε / 2 : ℝ) : ℂ) * ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) =
      ((1 + 2 * Real.pi ^ 2 * ε * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [← hcoef, sub_smul, one_smul]

theorem fourier_flatResolventOp_iterate_apply (n : ℕ) (ε : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (k : ℕ) (φ : 𝓢(CoordinateSpace (2 * n), F)) (ξ : CoordinateSpace (2 * n)) :
    (𝓕 ((flatResolventOp n ε)^[k] φ) : 𝓢(CoordinateSpace (2 * n), F)) ξ =
      (((1 + 2 * Real.pi ^ 2 * ε * ‖ξ‖ ^ 2) ^ k : ℝ) : ℂ) •
        (𝓕 φ : 𝓢(CoordinateSpace (2 * n), F)) ξ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', fourier_flatResolventOp_apply, ih, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← pow_succ']

/-- Symmetry of `flatResolventOp` for the complex inner product on Schwartz functions. -/
theorem integral_inner_flatResolventOp_right (n : ℕ) (ε : ℝ) {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (f g : 𝓢(CoordinateSpace (2 * n), F)) :
    ∫ z : CoordinateSpace (2 * n), ⟪f z, flatResolventOp n ε g z⟫_ℂ =
      ∫ z : CoordinateSpace (2 * n), ⟪flatResolventOp n ε f z, g z⟫_ℂ := by
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  let _ : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  let B : F →L[ℝ] F →L[ℝ] ℂ :=
    LinearMap.mkContinuous₂
      { toFun u :=
          { toFun v := ⟪u, v⟫_ℂ
            map_add' v₁ v₂ := inner_add_right u v₁ v₂
            map_smul' c v := by
              simp only [RingHom.id_apply, ← Complex.coe_smul, inner_smul_right, smul_eq_mul] }
        map_add' u₁ u₂ := by ext v; exact inner_add_left u₁ u₂ v
        map_smul' c u := by
          ext v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, smul_eq_mul] }
      1 (fun u v ↦ by simpa [one_mul] using norm_inner_le_norm u v)
  let Bsym : F →L[ℝ] F →L[ℝ] ℂ := B.flip
  let b := stdOrthonormalBasis ℝ (CoordinateSpace (2 * n))
  have hlap : ∫ z : CoordinateSpace (2 * n), ⟪f z, (Δ g) z⟫_ℂ =
      ∫ z : CoordinateSpace (2 * n), ⟪(Δ f) z, g z⟫_ℂ := by
    have h1 := SchwartzMap.integral_bilinear_laplacian_right_eq_neg_sum
      (μ := volume) b f g B
    have h2 := SchwartzMap.integral_bilinear_laplacian_right_eq_neg_sum
      (μ := volume) b g f Bsym
    have heq : (∫ z, B (f z) ((Δ g) z)) = ∫ z, Bsym (g z) ((Δ f) z) := by
      rw [h1, h2]
      rfl
    exact heq
  have hint1 : Integrable (fun z ↦ ⟪f z, g z⟫_ℂ) volume :=
    (SchwartzMap.pairing B f g).integrable
  have hint2 : Integrable (fun z ↦ ⟪f z, (Δ g) z⟫_ℂ) volume :=
    (SchwartzMap.pairing B f (Δ g)).integrable
  have hint3 : Integrable (fun z ↦ ⟪(Δ f) z, g z⟫_ℂ) volume :=
    (SchwartzMap.pairing B (Δ f) g).integrable
  have hL : (∫ z, ⟪f z, flatResolventOp n ε g z⟫_ℂ) =
      (∫ z, ⟪f z, g z⟫_ℂ) - ((ε / 2 : ℝ) : ℂ) * (∫ z, ⟪f z, (Δ g) z⟫_ℂ) := by
    have hpt : (fun z ↦ ⟪f z, flatResolventOp n ε g z⟫_ℂ) =
        (fun z ↦ ⟪f z, g z⟫_ℂ - ((ε / 2 : ℝ) : ℂ) * ⟪f z, (Δ g) z⟫_ℂ) := by
      funext z
      simp only [flatResolventOp, sub_apply, smul_apply, inner_sub_right, inner_smul_right]
    rw [hpt, integral_sub hint1 (hint2.const_mul _), MeasureTheory.integral_const_mul]
  have hR : (∫ z, ⟪flatResolventOp n ε f z, g z⟫_ℂ) =
      (∫ z, ⟪f z, g z⟫_ℂ) - ((ε / 2 : ℝ) : ℂ) * (∫ z, ⟪(Δ f) z, g z⟫_ℂ) := by
    have hpt : (fun z ↦ ⟪flatResolventOp n ε f z, g z⟫_ℂ) =
        (fun z ↦ ⟪f z, g z⟫_ℂ - ((ε / 2 : ℝ) : ℂ) * ⟪(Δ f) z, g z⟫_ℂ) := by
      funext z
      simp only [flatResolventOp, sub_apply, smul_apply, inner_sub_left, inner_smul_left,
        Complex.conj_ofReal]
    rw [hpt, integral_sub hint1 (hint3.const_mul _), MeasureTheory.integral_const_mul]
  rw [hL, hR, hlap]

theorem integral_inner_flatResolventOp_iterate_right (n : ℕ) (ε : ℝ) {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (k : ℕ) (f g : 𝓢(CoordinateSpace (2 * n), F)) :
    ∫ z : CoordinateSpace (2 * n), ⟪f z, ((flatResolventOp n ε)^[k] g) z⟫_ℂ =
      ∫ z : CoordinateSpace (2 * n), ⟪((flatResolventOp n ε)^[k] f) z, g z⟫_ℂ := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      ih f (flatResolventOp n ε g), integral_inner_flatResolventOp_right]

/-- **Scalar weak delta identity** for `(flatResolventOp n ε)^[n + 1]` via the heat-kernel
Laplace transform. -/
theorem integral_heatKernel_mul_flatResolventOp_pow (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (y : CoordinateSpace (2 * n)) (φ : 𝓢(CoordinateSpace (2 * n), ℂ)) :
    ∫ t in Ioi (0 : ℝ), ((n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)) •
        (∫ z : CoordinateSpace (2 * n),
          (dHeatKern n (ε * t) (z - y) : ℂ) * ((flatResolventOp n ε)^[n + 1] φ) z) =
      φ y := by
  let a : CoordinateSpace (2 * n) → ℝ := fun ξ ↦ 1 + 2 * Real.pi ^ 2 * ε * ‖ξ‖ ^ 2
  have ha_pos (ξ : CoordinateSpace (2 * n)) : 0 < a ξ := by unfold a; positivity
  let K : ℝ × CoordinateSpace (2 * n) → ℂ := fun p ↦
    ((n.factorial : ℝ)⁻¹ * p.1 ^ n * Real.exp (-(a p.2 * p.1)) * a p.2 ^ (n + 1) : ℝ) •
      (Real.fourierChar (⟪p.2, y⟫_ℝ) • (𝓕 φ : 𝓢(CoordinateSpace (2 * n), ℂ)) p.2)
  have hinner_eq : ∀ t ∈ Ioi (0 : ℝ),
      ((n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)) •
          (∫ z : CoordinateSpace (2 * n),
            (dHeatKern n (ε * t) (z - y) : ℂ) * ((flatResolventOp n ε)^[n + 1] φ) z) =
        ∫ ξ : CoordinateSpace (2 * n), K (t, ξ) := by
    intro t ht
    rw [integral_heatKernel_mul_schwartz n (mul_pos hε ht), ← MeasureTheory.integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [fourier_flatResolventOp_iterate_apply]
    dsimp only [K]
    rw [Complex.coe_smul, smul_smul, smul_comm (Real.fourierChar (⟪ξ, y⟫_ℝ)), smul_smul]
    congr 1
    have hexp : Real.exp (-t) * Real.exp (-2 * Real.pi ^ 2 * (ε * t) * ‖ξ‖ ^ 2) =
        Real.exp (-(a ξ * t)) := by
      dsimp only [a]
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [a] at hexp ⊢
    calc (n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t) *
            (Real.exp (-2 * Real.pi ^ 2 * (ε * t) * ‖ξ‖ ^ 2) *
              (1 + 2 * Real.pi ^ 2 * ε * ‖ξ‖ ^ 2) ^ (n + 1))
        = (n.factorial : ℝ)⁻¹ * t ^ n *
            (Real.exp (-t) * Real.exp (-2 * Real.pi ^ 2 * (ε * t) * ‖ξ‖ ^ 2)) *
            (1 + 2 * Real.pi ^ 2 * ε * ‖ξ‖ ^ 2) ^ (n + 1) := by ring
      _ = (n.factorial : ℝ)⁻¹ * t ^ n *
            Real.exp (-((1 + 2 * Real.pi ^ 2 * ε * ‖ξ‖ ^ 2) * t)) *
            (1 + 2 * Real.pi ^ 2 * ε * ‖ξ‖ ^ 2) ^ (n + 1) := by rw [hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner_eq]
  have hK_meas : AEStronglyMeasurable K
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (CoordinateSpace (2 * n)))) := by
    have ha_cont : Continuous a :=
      continuous_const.add (continuous_const.mul (continuous_norm.pow 2))
    have hcont1 : Continuous (fun p : ℝ × CoordinateSpace (2 * n) ↦
        (n.factorial : ℝ)⁻¹ * p.1 ^ n * Real.exp (-(a p.2 * p.1)) * a p.2 ^ (n + 1)) :=
      (((continuous_const.mul (continuous_fst.pow n)).mul
        (Real.continuous_exp.comp (((ha_cont.comp continuous_snd).mul continuous_fst).neg))).mul
        ((ha_cont.comp continuous_snd).pow (n + 1)))
    have hcont2 : Continuous (fun p : ℝ × CoordinateSpace (2 * n) ↦
        Real.fourierChar (⟪p.2, y⟫_ℝ) • (𝓕 φ : 𝓢(CoordinateSpace (2 * n), ℂ)) p.2) :=
      (Real.continuous_fourierChar.comp (continuous_inner.comp
        (continuous_snd.prodMk continuous_const))).smul
        ((𝓕 φ : 𝓢(CoordinateSpace (2 * n), ℂ)).continuous.comp continuous_snd)
    exact (hcont1.smul hcont2).aestronglyMeasurable
  have hK_int : Integrable K
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (CoordinateSpace (2 * n)))) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun ξ ↦ ?_
      have hscalar : IntegrableOn (fun t : ℝ ↦
          (n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-(a ξ * t)) * a ξ ^ (n + 1)) (Ioi 0) volume := by
        have h1 := integrableOn_pow_mul_exp_neg_mul_Ioi n (ha_pos ξ)
        have h2 := (h1.const_mul (n.factorial : ℝ)⁻¹).mul_const (a ξ ^ (n + 1))
        refine h2.congr (Filter.Eventually.of_forall fun t ↦ ?_)
        ring
      exact hscalar.smul_const
        (Real.fourierChar (⟪ξ, y⟫_ℝ) • (𝓕 φ : 𝓢(CoordinateSpace (2 * n), ℂ)) ξ)
    · have hnorm_eq : ∀ ξ : CoordinateSpace (2 * n),
          (∫ t in Ioi (0 : ℝ), ‖K (t, ξ)‖) = ‖(𝓕 φ : 𝓢(CoordinateSpace (2 * n), ℂ)) ξ‖ := by
        intro ξ
        have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖K (t, ξ)‖ =
            ((n.factorial : ℝ)⁻¹ * a ξ ^ (n + 1) *
              ‖(𝓕 φ : 𝓢(CoordinateSpace (2 * n), ℂ)) ξ‖) *
              (t ^ n * Real.exp (-(a ξ * t))) := by
          intro t ht
          have ht0 : 0 ≤ t := ht.le
          have ha0 : 0 ≤ a ξ := (ha_pos ξ).le
          have hc_nn : 0 ≤ (n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-(a ξ * t)) * a ξ ^ (n + 1) := by
            positivity
          simp only [K, norm_smul, Circle.norm_smul, Real.norm_of_nonneg hc_nn]
          ring
        rw [setIntegral_congr_fun measurableSet_Ioi hpt, MeasureTheory.integral_const_mul,
          integral_pow_mul_exp_neg_mul_Ioi n (ha_pos ξ)]
        have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have han : a ξ ^ (n + 1) ≠ 0 := pow_ne_zero _ (ha_pos ξ).ne'
        field_simp
      simp_rw [hnorm_eq]
      exact (𝓕 φ : 𝓢(CoordinateSpace (2 * n), ℂ)).integrable.norm
  rw [MeasureTheory.integral_integral_swap hK_int]
  have houter : ∀ ξ : CoordinateSpace (2 * n),
      (∫ t in Ioi (0 : ℝ), K (t, ξ)) =
        Real.fourierChar (⟪ξ, y⟫_ℝ) • (𝓕 φ : 𝓢(CoordinateSpace (2 * n), ℂ)) ξ := by
    intro ξ
    have hsmul : (fun t : ℝ ↦ K (t, ξ)) = fun t ↦
        (((n.factorial : ℝ)⁻¹ * a ξ ^ (n + 1)) * (t ^ n * Real.exp (-(a ξ * t)))) •
          (Real.fourierChar (⟪ξ, y⟫_ℝ) • (𝓕 φ : 𝓢(CoordinateSpace (2 * n), ℂ)) ξ) := by
      funext t; simp only [K]; congr 1; ring
    rw [hsmul, _root_.integral_smul_const, MeasureTheory.integral_const_mul,
      integral_pow_mul_exp_neg_mul_Ioi n (ha_pos ξ)]
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have han : a ξ ^ (n + 1) ≠ 0 := pow_ne_zero _ (ha_pos ξ).ne'
    have h1 : (n.factorial : ℝ)⁻¹ * a ξ ^ (n + 1) * ((n.factorial : ℝ) / a ξ ^ (n + 1)) = 1 := by
      field_simp
    rw [h1, one_smul]
  simp_rw [houter]
  have hinv : (∫ ξ : CoordinateSpace (2 * n),
      Real.fourierChar (⟪ξ, y⟫_ℝ) • (𝓕 φ : 𝓢(CoordinateSpace (2 * n), ℂ)) ξ) =
      (𝓕⁻ (𝓕 φ : 𝓢(CoordinateSpace (2 * n), ℂ)) : 𝓢(CoordinateSpace (2 * n), ℂ)) y := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  rw [hinv, FourierPair.fourierInv_fourier_eq]

/-- **Vector-valued weak delta identity** for `(flatResolventOp n ε)^[n + 1]` against `⟪u, ·⟫_ℂ`. -/
theorem integral_heatKernel_inner_flatResolventOp_pow (n : ℕ) {ε : ℝ} (hε : 0 < ε) {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (y : CoordinateSpace (2 * n)) (u : F) (φ : 𝓢(CoordinateSpace (2 * n), F)) :
    ∫ t in Ioi (0 : ℝ), ((n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)) •
        (∫ z : CoordinateSpace (2 * n),
          ⟪(dHeatKern n (ε * t) (z - y) : ℂ) • u,
            ((flatResolventOp n ε)^[n + 1] φ) z⟫_ℂ) =
      ⟪u, φ y⟫_ℂ := by
  let L : F →L[ℂ] ℂ := innerSL ℂ u
  let ψ : 𝓢(CoordinateSpace (2 * n), ℂ) := φ.postcompCLM (L.restrictScalars ℝ)
  have h := integral_heatKernel_mul_flatResolventOp_pow n hε y ψ
  have hrew : ∀ t : ℝ,
      (∫ z : CoordinateSpace (2 * n),
        ⟪(dHeatKern n (ε * t) (z - y) : ℂ) • u, ((flatResolventOp n ε)^[n + 1] φ) z⟫_ℂ) =
      ∫ z : CoordinateSpace (2 * n),
        (dHeatKern n (ε * t) (z - y) : ℂ) * ((flatResolventOp n ε)^[n + 1] ψ) z := by
    intro t
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [ψ]
    rw [flatResolventOp_iterate_postcompCLM, SchwartzMap.postcompCLM_apply, inner_smul_left,
      Complex.conj_ofReal]
    rfl
  simp_rw [hrew]
  simpa [ψ, L] using h

end FlatResolvent

end TauCeti
