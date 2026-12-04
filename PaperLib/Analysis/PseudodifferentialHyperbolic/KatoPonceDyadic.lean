/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley
public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Operator.Multiplication

/-!
# Inhomogeneous Dyadic Littlewood–Paley Operators and Band-Limited Sobolev Estimates

This module develops inhomogeneous dyadic Littlewood–Paley frequency localization on
`CoordinateSpace n` (`ℝⁿ`), Plancherel `H^t` bounds, band-limited Bessel-potential lifts, and
compact Fourier-support orthogonality, all proved under standard Lean axioms.

Given any smooth radial cutoff `φ : ContDiffBump (0 : CoordinateSpace n)`, we package the
inhomogeneous Littlewood–Paley partition `φ.inhomogeneousLittlewoodPaley j` as Schwartz multipliers
`dyadicSymbol φ j` and partial low-pass sums `dyadicLowSymbol φ m`, and study their `L²` Fourier
multiplier operators `dyadicBlock φ j` (`Δⱼ`) and `dyadicLowPass φ m` (`Sₘ = ∑_{k < m} Δₖ`).

## Main definitions

* `unitDyadicBump`, `angularDyadicBump`: canonical smooth radial cutoffs adapted to unit
  frequencies `ζ` (`rIn = 1 / 2`, `rOut = 1`) and angular frequencies `ξ = 2π ζ`
  (`rIn = π`, `rOut = 2π`).
* `dyadicSymbol`, `dyadicLowSymbol`: the `j`-th inhomogeneous Littlewood–Paley symbol `ψⱼ` and
  low-pass symbol `∑_{k < m} ψₖ` as complex Schwartz functions.
* `dyadicBlock`, `dyadicLowPass`: the `L²` Fourier multiplier operators `Δⱼ` and `Sₘ`.
* `dyadicKernelL1`, `dyadicFirstMoment`: the `L¹` kernel norm and first-moment constants
  controlling `L^∞` and mean-value estimates.
* `dyadicLowPassConv`: pointwise convolution representative of `Sₘ f`.
* `ofBandLimited`, `dyadicLowPassSobolev`: lifts of band-limited `L²` functions and low-pass
  truncations `S_{N+1} G` to `H^s(CoordinateSpace n, ℂ)`.

## Main results

* `norm_dyadicBlock_le`, `norm_dyadicLowPass_le`, `ae_norm_dyadicBlock_le`,
  `ae_norm_dyadicLowPass_le`: uniform `L²` and `L^∞` bounds for `Δⱼ` and `Sₘ`.
* `ae_norm_dyadicBlock_le_of_fderiv`: mean-value `L^∞` decay `‖Δₖ f‖_∞ ≤ C · 2^{-k} M` for `k ≥ 1`
  and `C¹` functions with uniformly bounded Fréchet derivative.
* `continuous_dyadicLowPassConv`, `continuous_dyadicLowPassConv_of_integrable`: continuity of the
  low-pass convolution representative for any a.e. bounded or integrable measurable function `f`.
* `exists_sum_two_pow_mul_norm_dyadicBlock_sq_le`, `exists_norm_ofBandLimited_sq_le`,
  `tendsto_dyadicLowPassSobolev`: Plancherel `H^t` bounds, band-limited reconstruction, and strong
  convergence `S_{N+1} G → G` in `H^s`.
* `ae_fourier_mul_eq_zero_of_compact_support`, `norm_sum_sq_le_of_disjoint_fourier_support`:
  compact Fourier-support propagation under pointwise products and almost-orthogonality of sums
  with separated frequency bands.

## References

* J.-M. Bony, *Calcul symbolique et propagation des singularités pour les équations aux dérivées
  partielles non linéaires*, Ann. Sci. Éc. Norm. Supér. (4) **14** (1981), no. 2, 209–246,
  doi:10.24033/asens.1404.
* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*,
  Comm. Pure Appl. Math. **41** (1988), no. 7, 891–907, doi:10.1002/cpa.3160410704.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton Mathematical Series 43, Princeton University Press, 1993,
  doi:10.1515/9781400883929.
* H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011,
  doi:10.1007/978-3-642-16830-7.
-/

noncomputable section

open MeasureTheory Metric Set Filter ContinuousLinearMap FourierTransform TemperedDistribution
  TauCeti
open scoped ENNReal NNReal Real SchwartzMap BesselPotentialSpace ContDiff RealInnerProductSpace
  Pointwise Topology

namespace PaperLib.Analysis.PseudodifferentialHyperbolic

/-! ### Canonical radial cutoffs and dyadic Littlewood–Paley multipliers -/

/-- Canonical smooth radial bump on `CoordinateSpace n` for unit frequencies `ζ`, equal to `1` on
`closedBall 0 (1 / 2)` and supported in `ball 0 1`. -/
@[expose] public def unitDyadicBump (n : ℕ) : ContDiffBump (0 : CoordinateSpace n) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Canonical smooth radial bump on `CoordinateSpace n` for angular frequencies `ξ = 2π ζ`, equal
to `1` on `closedBall 0 π` and supported in `ball 0 (2 * π)`. -/
@[expose] public def angularDyadicBump (n : ℕ) : ContDiffBump (0 : CoordinateSpace n) where
  rIn := π
  rOut := 2 * π
  rIn_pos := Real.pi_pos
  rIn_lt_rOut := by linarith [Real.pi_pos]

/-- The `j`-th inhomogeneous Littlewood–Paley cutoff associated with `φ` as a complex Schwartz
function. -/
public def dyadicSymbol {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) (j : ℕ) :
    𝓢(CoordinateSpace n, ℂ) :=
  ((φ.hasCompactSupport_inhomogeneousLittlewoodPaley j).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff_inhomogeneousLittlewoodPaley j))

/-- Pointwise evaluation of `dyadicSymbol φ j`. -/
@[simp]
public theorem dyadicSymbol_apply {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) (j : ℕ)
    (ζ : CoordinateSpace n) :
    dyadicSymbol φ j ζ = (φ.inhomogeneousLittlewoodPaley j ζ : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ζ

/-- The low-pass cutoff `∑_{k < m} ψₖ` associated with `φ` as a complex Schwartz function. -/
public def dyadicLowSymbol {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) (m : ℕ) :
    𝓢(CoordinateSpace n, ℂ) :=
  ∑ k ∈ Finset.range m, dyadicSymbol φ k

/-- The zeroth low-pass symbol vanishes. -/
@[simp]
public theorem dyadicLowSymbol_zero {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) :
    dyadicLowSymbol φ 0 = 0 := by
  simp [dyadicLowSymbol]

/-- Pointwise evaluation of the `(m + 1)`-st low-pass symbol as the dilated bump
`φ (2⁻ᵐ • ζ)`. -/
public theorem dyadicLowSymbol_succ_apply {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n))
    (m : ℕ) (ζ : CoordinateSpace n) :
    dyadicLowSymbol φ (m + 1) ζ = (φ (((2 : ℝ) ^ m)⁻¹ • ζ) : ℂ) := by
  rw [dyadicLowSymbol, sum_apply]
  simp only [dyadicSymbol_apply, ← Complex.ofReal_sum]
  exact congrArg Complex.ofReal (φ.sum_inhomogeneousLittlewoodPaley_range m ζ)

/-- The `j`-th Littlewood–Paley block `Δⱼ` on `L²(CoordinateSpace n, ℂ)` associated with `φ`. -/
public def dyadicBlock {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) (j : ℕ) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
  Lp.fourierMultiplierCLM ℂ ((dyadicSymbol φ j).toLp ∞ volume)

/-- The low-pass operator `Sₘ = ∑_{k < m} Δₖ` on `L²(CoordinateSpace n, ℂ)` associated with `φ`. -/
public def dyadicLowPass {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) (m : ℕ) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
  ∑ k ∈ Finset.range m, dyadicBlock φ k

/-- The zeroth low-pass operator vanishes. -/
@[simp]
public theorem dyadicLowPass_zero {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) :
    dyadicLowPass φ 0 = 0 := by
  simp [dyadicLowPass]

/-- The low-pass operator `dyadicLowPass φ m` is the `L²` Fourier multiplier with symbol
`dyadicLowSymbol φ m`. -/
public theorem dyadicLowPass_eq_fourierMultiplierCLM {n : ℕ}
    (φ : ContDiffBump (0 : CoordinateSpace n)) (m : ℕ) :
    dyadicLowPass φ m = Lp.fourierMultiplierCLM ℂ ((dyadicLowSymbol φ m).toLp ∞ volume) := by
  rw [dyadicLowPass, dyadicLowSymbol]
  have hsum : (∑ k ∈ Finset.range m, dyadicSymbol φ k).toLp ∞
        (volume : Measure (CoordinateSpace n)) =
      ∑ k ∈ Finset.range m, (dyadicSymbol φ k).toLp ∞ volume := by
    refine Lp.ext ?_
    have hcoe : ∀ k, ((dyadicSymbol φ k).toLp ∞ (volume : Measure (CoordinateSpace n)) :
        CoordinateSpace n → ℂ) =ᵐ[volume] dyadicSymbol φ k :=
      fun k ↦ (dyadicSymbol φ k).coeFn_toLp ∞ volume
    filter_upwards [(∑ k ∈ Finset.range m, dyadicSymbol φ k).coeFn_toLp ∞ volume,
      Lp.coeFn_fun_finsetSum (Finset.range m) fun k ↦ (dyadicSymbol φ k).toLp ∞ volume,
      ae_all_iff.2 hcoe] with ζ h1 h2 h3
    rw [h1, h2, sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ (h3 k).symm
  rw [hsum, Lp.fourierMultiplierCLM_sum]
  rfl

/-- The `L^∞` norm of `dyadicSymbol φ j` is at most `1`. -/
public theorem norm_dyadicSymbol_toLp_le_one {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n))
    (j : ℕ) :
    ‖(dyadicSymbol φ j).toLp ∞ (volume : Measure (CoordinateSpace n))‖ ≤ 1 := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [(dyadicSymbol φ j).coeFn_toLp ∞ volume] with ζ hζ
  rw [hζ, dyadicSymbol_apply, Complex.norm_real, Real.norm_eq_abs]
  exact φ.abs_inhomogeneousLittlewoodPaley_le_one j ζ

/-- The `L^∞` norm of `dyadicLowSymbol φ m` is at most `1`. -/
public theorem norm_dyadicLowSymbol_toLp_le_one {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n))
    (m : ℕ) :
    ‖(dyadicLowSymbol φ m).toLp ∞ (volume : Measure (CoordinateSpace n))‖ ≤ 1 := by
  cases m with
  | zero =>
    rw [dyadicLowSymbol_zero]
    have h0 : ((0 : 𝓢(CoordinateSpace n, ℂ)).toLp ∞
        (volume : Measure (CoordinateSpace n))) = 0 :=
      Lp.ext ((SchwartzMap.coeFn_toLp 0 ∞ volume).trans (Lp.coeFn_zero _ _ _).symm)
    rw [h0, norm_zero]
    exact zero_le_one
  | succ m =>
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
    filter_upwards [(dyadicLowSymbol φ (m + 1)).coeFn_toLp ∞ volume] with ζ hζ
    rw [hζ, dyadicLowSymbol_succ_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg φ.nonneg]
    exact φ.le_one

/-- Uniform `L²` operator-norm bound `‖Δⱼ‖ ≤ 1`. -/
public theorem norm_dyadicBlock_le {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) (j : ℕ) :
    ‖dyadicBlock φ j‖ ≤ 1 :=
  (Lp.norm_fourierMultiplierCLM_le _).trans (norm_dyadicSymbol_toLp_le_one φ j)

/-- Uniform `L²` operator-norm bound `‖Sₘ‖ ≤ 1`. -/
public theorem norm_dyadicLowPass_le {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) (m : ℕ) :
    ‖dyadicLowPass φ m‖ ≤ 1 := by
  rw [dyadicLowPass_eq_fourierMultiplierCLM]
  exact (Lp.norm_fourierMultiplierCLM_le _).trans (norm_dyadicLowSymbol_toLp_le_one φ m)

/-- Fourier-side action of `dyadicBlock φ j` on `L²`. -/
public theorem ae_fourier_dyadicBlock {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) (j : ℕ)
    (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    ((𝓕 (dyadicBlock φ j u) : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
        CoordinateSpace n → ℂ) =ᵐ[volume]
      fun ζ ↦ (φ.inhomogeneousLittlewoodPaley j ζ : ℂ) *
        (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ := by
  rw [dyadicBlock, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) ((dyadicSymbol φ j).toLp ∞ volume)
      (𝓕 u : Lp ℂ 2 volume),
    (dyadicSymbol φ j).coeFn_toLp ∞ volume] with ζ h1 h2
  rw [h1, Pi.smul_apply', h2, dyadicSymbol_apply, smul_eq_mul]

/-- Fourier-side action of `dyadicLowPass φ (m + 1)` on `L²`. -/
public theorem ae_fourier_dyadicLowPass_succ {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n))
    (m : ℕ) (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    ((𝓕 (dyadicLowPass φ (m + 1) u) : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
        CoordinateSpace n → ℂ) =ᵐ[volume]
      fun ζ ↦ (φ (((2 : ℝ) ^ m)⁻¹ • ζ) : ℂ) *
        (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ := by
  rw [dyadicLowPass_eq_fourierMultiplierCLM, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) ((dyadicLowSymbol φ (m + 1)).toLp ∞ volume)
      (𝓕 u : Lp ℂ 2 volume),
    (dyadicLowSymbol φ (m + 1)).coeFn_toLp ∞ volume] with ζ h1 h2
  rw [h1, Pi.smul_apply', h2, dyadicLowSymbol_succ_apply, smul_eq_mul]

/-! ### `L^∞`, mean-value, and convolution-representative bounds -/

/-- The `L¹` norm of `𝓕⁻ (dyadicSymbol φ 0)`, controlling `L^∞` norms of `dyadicLowPass` and
`dyadicBlock`. -/
public def dyadicKernelL1 {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) : ℝ :=
  ∫ z : CoordinateSpace n, ‖𝓕⁻ (dyadicSymbol φ 0) z‖

/-- Nonnegativity of `dyadicKernelL1 φ`. -/
public theorem dyadicKernelL1_nonneg {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) :
    0 ≤ dyadicKernelL1 φ :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- Uniform `L¹` bound for the inverse Fourier kernel of `dyadicLowSymbol φ m`. -/
public theorem integral_norm_fourierInv_dyadicLowSymbol_le {n : ℕ}
    (φ : ContDiffBump (0 : CoordinateSpace n)) (m : ℕ) :
    ∫ z : CoordinateSpace n, ‖𝓕⁻ (dyadicLowSymbol φ m) z‖ ≤ dyadicKernelL1 φ := by
  cases m with
  | zero =>
    rw [dyadicLowSymbol_zero, FourierTransform.fourierInv_zero]
    simpa using dyadicKernelL1_nonneg φ
  | succ m =>
    have hfun : (dyadicLowSymbol φ (m + 1) : CoordinateSpace n → ℂ) =
        fun ζ ↦ (dyadicSymbol φ 0 : CoordinateSpace n → ℂ) (((2 : ℝ) ^ m)⁻¹ • ζ) := by
      ext ζ
      rw [dyadicLowSymbol_succ_apply, dyadicSymbol_apply,
        ContDiffBump.inhomogeneousLittlewoodPaley_zero]
    have heq : ∀ z, 𝓕⁻ (dyadicLowSymbol φ (m + 1)) z =
        𝓕⁻ (fun ζ ↦ (dyadicSymbol φ 0 : CoordinateSpace n → ℂ)
          (((2 : ℝ) ^ m)⁻¹ • ζ)) z := fun z ↦ by
      rw [congrFun (SchwartzMap.fourierInv_coe _) z, hfun]
    simp_rw [heq]
    have hsc := integral_norm_fourierInv_comp_smul (dyadicSymbol φ 0 : CoordinateSpace n → ℂ)
      (inv_ne_zero (pow_ne_zero m (two_ne_zero)))
    have hcoe : ∀ z, 𝓕⁻ (dyadicSymbol φ 0 : CoordinateSpace n → ℂ) z =
        𝓕⁻ (dyadicSymbol φ 0) z :=
      fun z ↦ (congrFun (SchwartzMap.fourierInv_coe (dyadicSymbol φ 0)) z).symm
    simp_rw [hcoe] at hsc
    exact hsc.le

/-- Uniform `L¹` bound for the inverse Fourier kernel of `dyadicSymbol φ j`. -/
public theorem integral_norm_fourierInv_dyadicSymbol_le {n : ℕ}
    (φ : ContDiffBump (0 : CoordinateSpace n)) (j : ℕ) :
    ∫ z : CoordinateSpace n, ‖𝓕⁻ (dyadicSymbol φ j) z‖ ≤ 2 * dyadicKernelL1 φ := by
  cases j with
  | zero =>
    change dyadicKernelL1 φ ≤ 2 * dyadicKernelL1 φ
    linarith [dyadicKernelL1_nonneg φ]
  | succ j =>
    have hsub : dyadicSymbol φ (j + 1) =
        dyadicLowSymbol φ (j + 2) - dyadicLowSymbol φ (j + 1) := by
      ext ζ
      simp only [sub_apply, dyadicSymbol_apply, dyadicLowSymbol_succ_apply,
        ContDiffBump.inhomogeneousLittlewoodPaley_succ_apply, Complex.ofReal_sub]
    have hinv_sub : 𝓕⁻ (dyadicSymbol φ (j + 1)) =
        𝓕⁻ (dyadicLowSymbol φ (j + 2)) - 𝓕⁻ (dyadicLowSymbol φ (j + 1)) := by
      rw [hsub]
      exact map_sub (fourierInvCLM ℂ 𝓢(CoordinateSpace n, ℂ)) _ _
    rw [hinv_sub]
    have hi1 : Integrable (fun z ↦ ‖𝓕⁻ (dyadicLowSymbol φ (j + 2)) z‖) :=
      (𝓕⁻ (dyadicLowSymbol φ (j + 2))).integrable.norm
    have hi2 : Integrable (fun z ↦ ‖𝓕⁻ (dyadicLowSymbol φ (j + 1)) z‖) :=
      (𝓕⁻ (dyadicLowSymbol φ (j + 1))).integrable.norm
    calc ∫ z, ‖(𝓕⁻ (dyadicLowSymbol φ (j + 2)) - 𝓕⁻ (dyadicLowSymbol φ (j + 1))) z‖
        ≤ ∫ z, (‖𝓕⁻ (dyadicLowSymbol φ (j + 2)) z‖ +
            ‖𝓕⁻ (dyadicLowSymbol φ (j + 1)) z‖) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hi1.add hi2)
            (ae_of_all _ fun z ↦ norm_sub_le _ _)
      _ = (∫ z, ‖𝓕⁻ (dyadicLowSymbol φ (j + 2)) z‖) +
            ∫ z, ‖𝓕⁻ (dyadicLowSymbol φ (j + 1)) z‖ :=
          integral_add hi1 hi2
      _ ≤ dyadicKernelL1 φ + dyadicKernelL1 φ :=
          add_le_add (integral_norm_fourierInv_dyadicLowSymbol_le φ _)
            (integral_norm_fourierInv_dyadicLowSymbol_le φ _)
      _ = 2 * dyadicKernelL1 φ := by ring

/-- Pointwise `L^∞` bound for a Schwartz Fourier multiplier `L²` operator. -/
public theorem ae_norm_fourierMultiplierCLM_le {n : ℕ} (σ : 𝓢(CoordinateSpace n, ℂ))
    {u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))} {M : ℝ}
    (hu : ∀ᵐ x, ‖u x‖ ≤ M) :
    ∀ᵐ x, ‖Lp.fourierMultiplierCLM ℂ (σ.toLp ∞ volume) u x‖ ≤
      (∫ z, ‖𝓕⁻ σ z‖) * M := by
  filter_upwards [σ.coeFn_fourierMultiplierCLM_toLp u] with x hx
  rw [hx]
  have hint : Integrable (fun y ↦ ‖𝓕⁻ σ (x - y)‖ * M) := by
    have h1 : Integrable (fun y ↦ ‖𝓕⁻ σ (x - y)‖) :=
      (𝓕⁻ σ).integrable.norm.comp_sub_left x
    exact h1.mul_const M
  calc ‖∫ y, 𝓕⁻ σ (x - y) • u y‖
      ≤ ∫ y, ‖𝓕⁻ σ (x - y) • u y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖𝓕⁻ σ (x - y)‖ * M := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint ?_
        filter_upwards [hu] with y hy
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    _ = (∫ y, ‖𝓕⁻ σ (x - y)‖) * M := integral_mul_const _ _
    _ = (∫ z, ‖𝓕⁻ σ z‖) * M := by
        rw [MeasureTheory.integral_sub_left_eq_self (fun z ↦ ‖𝓕⁻ σ z‖) volume x]

/-- Uniform pointwise `L^∞` bound for the low-pass operator `dyadicLowPass φ m`. -/
public theorem ae_norm_dyadicLowPass_le {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) (m : ℕ)
    {u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))} {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x, ‖u x‖ ≤ M) :
    ∀ᵐ x, ‖dyadicLowPass φ m u x‖ ≤ dyadicKernelL1 φ * M := by
  rw [dyadicLowPass_eq_fourierMultiplierCLM]
  filter_upwards [ae_norm_fourierMultiplierCLM_le (dyadicLowSymbol φ m) hu] with x hx
  exact hx.trans
    (mul_le_mul_of_nonneg_right (integral_norm_fourierInv_dyadicLowSymbol_le φ m) hM)

/-- Uniform pointwise `L^∞` bound for the Littlewood–Paley block `dyadicBlock φ j`. -/
public theorem ae_norm_dyadicBlock_le {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) (j : ℕ)
    {u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))} {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x, ‖u x‖ ≤ M) :
    ∀ᵐ x, ‖dyadicBlock φ j u x‖ ≤ (2 * dyadicKernelL1 φ) * M := by
  filter_upwards [ae_norm_fourierMultiplierCLM_le (dyadicSymbol φ j) hu] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right (integral_norm_fourierInv_dyadicSymbol_le φ j) hM)

/-- First-moment constant for the mean-value bound on `dyadicBlock φ k` (`k ≥ 1`). -/
public def dyadicFirstMoment {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) : ℝ :=
  2 * ∫ z : CoordinateSpace n, ‖z‖ * ‖𝓕⁻ (dyadicSymbol φ 1) z‖

/-- Nonnegativity of `dyadicFirstMoment φ`. -/
public theorem dyadicFirstMoment_nonneg {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) :
    0 ≤ dyadicFirstMoment φ :=
  mul_nonneg zero_le_two (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Pointwise Lipschitz bound for a `C¹` function with bounded derivative. -/
private theorem norm_sub_le_of_fderiv_le {n : ℕ} {f : CoordinateSpace n → ℂ} {M : ℝ}
    (hf : ContDiff ℝ 1 f) (hgrad : ∀ x, ‖fderiv ℝ f x‖ ≤ M) (x y : CoordinateSpace n) :
    ‖f y - f x‖ ≤ M * ‖y - x‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hgrad 0)
  have hlip : LipschitzWith (Real.toNNReal M) f :=
    lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable one_ne_zero) fun z ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM]
      exact hgrad z
  simpa [dist_eq_norm, Real.coe_toNNReal M hM] using hlip.dist_le_mul y x

/-- Mean-value `L^∞` decay `‖Δₖ f‖_∞ ≤ C · 2^{-k} M` for `k ≥ 1` and `C¹` functions with
uniformly bounded derivative `‖fderiv ℝ f x‖ ≤ M`. -/
public theorem ae_norm_dyadicBlock_le_of_fderiv {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n))
    {k : ℕ} (hk : 1 ≤ k) {u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))}
    {f : CoordinateSpace n → ℂ} {M : ℝ} (hf : ContDiff ℝ 1 f)
    (hgrad : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    (hae : (u : CoordinateSpace n → ℂ) =ᵐ[volume] f) :
    ∀ᵐ x, ‖dyadicBlock φ k u x‖ ≤ dyadicFirstMoment φ * ((2 : ℝ) ^ k)⁻¹ * M := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hzero : ∫ z : CoordinateSpace n, 𝓕⁻ (dyadicSymbol φ (j + 1)) z = 0 := by
    have hinv : 𝓕 (𝓕⁻ (dyadicSymbol φ (j + 1))) = dyadicSymbol φ (j + 1) :=
      FourierTransform.fourier_fourierInv_eq (dyadicSymbol φ (j + 1))
    have h0 : 𝓕 (𝓕⁻ (dyadicSymbol φ (j + 1))) 0 = dyadicSymbol φ (j + 1) 0 := by rw [hinv]
    rw [congrFun (SchwartzMap.fourier_coe _) 0, Real.fourier_eq] at h0
    simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul] at h0
    have h0le : ‖(0 : CoordinateSpace n)‖ ≤ (2 : ℝ) ^ (((j + 1 : ℕ) : ℤ) - 1) * φ.rIn := by
      rw [norm_zero]
      exact mul_nonneg (by positivity) φ.rIn_pos.le
    rw [h0, dyadicSymbol_apply, ContDiffBump.inhomogeneousLittlewoodPaley_succ,
      ContDiffBump.littlewoodPaley_eq_zero_of_norm_le φ h0le, Complex.ofReal_zero]
  have hscale : ∀ z, 𝓕⁻ (dyadicSymbol φ (j + 1)) z =
      ((2 : ℝ) ^ j) ^ n • 𝓕⁻ (dyadicSymbol φ 1) ((2 : ℝ) ^ j • z) := fun z ↦ by
    have hfun : (dyadicSymbol φ (j + 1) : CoordinateSpace n → ℂ) =
        fun ζ ↦ (dyadicSymbol φ 1 : CoordinateSpace n → ℂ) (((2 : ℝ) ^ j)⁻¹ • ζ) := by
      ext ζ
      rw [dyadicSymbol_apply, dyadicSymbol_apply,
        φ.inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply j ζ]
    rw [congrFun (SchwartzMap.fourierInv_coe _) z, hfun, fourierInv_comp_smul,
      finrank_euclideanSpace_fin, abs_of_pos (by positivity), inv_pow, inv_inv, inv_inv,
      ← congrFun (SchwartzMap.fourierInv_coe (dyadicSymbol φ 1)) _]
  have hint_scale : ∫ z : CoordinateSpace n, ‖z‖ * ‖𝓕⁻ (dyadicSymbol φ (j + 1)) z‖ =
      ((2 : ℝ) ^ j)⁻¹ *
        ∫ z : CoordinateSpace n, ‖z‖ * ‖𝓕⁻ (dyadicSymbol φ 1) z‖ := by
    have heq : (fun z : CoordinateSpace n ↦ ‖z‖ * ‖𝓕⁻ (dyadicSymbol φ (j + 1)) z‖) =
        fun z ↦ ((2 : ℝ) ^ j) ^ n * ((2 : ℝ) ^ j)⁻¹ *
          (‖(2 : ℝ) ^ j • z‖ * ‖𝓕⁻ (dyadicSymbol φ 1) ((2 : ℝ) ^ j • z)‖) := by
      ext z
      rw [hscale z, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      field_simp
    rw [heq, integral_const_mul,
      Measure.integral_comp_smul volume (fun z ↦ ‖z‖ * ‖𝓕⁻ (dyadicSymbol φ 1) z‖),
      finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (by positivity)]
    have hne : ((2 : ℝ) ^ j) ^ n ≠ 0 := by positivity
    field_simp
  filter_upwards [(dyadicSymbol φ (j + 1)).coeFn_fourierMultiplierCLM_toLp u] with x hx
  rw [dyadicBlock, hx]
  have hdom : Integrable (fun z ↦ (‖z‖ * ‖𝓕⁻ (dyadicSymbol φ (j + 1)) z‖) * M) := by
    have h' := (𝓕⁻ (dyadicSymbol φ (j + 1))).integrable_pow_mul (μ := volume) 1
    have h1 : Integrable fun z ↦ ‖z‖ * ‖𝓕⁻ (dyadicSymbol φ (j + 1)) z‖ := by
      simpa [pow_one] using h'
    exact h1.mul_const M
  have hconv : ∫ y, 𝓕⁻ (dyadicSymbol φ (j + 1)) (x - y) • u y =
      ∫ z, 𝓕⁻ (dyadicSymbol φ (j + 1)) z * (f (x - z) - f x) := by
    have h1 : ∫ y, 𝓕⁻ (dyadicSymbol φ (j + 1)) (x - y) • u y =
        ∫ y, 𝓕⁻ (dyadicSymbol φ (j + 1)) (x - y) • f y :=
      integral_congr_ae (hae.mono fun y hy ↦ by simp only [hy])
    have hEq : ∫ y, 𝓕⁻ (dyadicSymbol φ (j + 1)) (x - y) • f y =
        ∫ z, 𝓕⁻ (dyadicSymbol φ (j + 1)) z • f (x - z) := by
      rw [← MeasureTheory.integral_sub_left_eq_self
        (fun y ↦ 𝓕⁻ (dyadicSymbol φ (j + 1)) (x - y) • f y) volume x]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [sub_sub_cancel]
    have h1' : ∫ z, 𝓕⁻ (dyadicSymbol φ (j + 1)) z • f (x - z) =
        ∫ z, (𝓕⁻ (dyadicSymbol φ (j + 1)) z * (f (x - z) - f x) +
          𝓕⁻ (dyadicSymbol φ (j + 1)) z * f x) := by
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp [mul_sub]
    have hint1 : Integrable (fun z ↦ 𝓕⁻ (dyadicSymbol φ (j + 1)) z * (f (x - z) - f x)) := by
      have hc : Continuous (fun z ↦ 𝓕⁻ (dyadicSymbol φ (j + 1)) z * (f (x - z) - f x)) :=
        (𝓕⁻ (dyadicSymbol φ (j + 1))).continuous.mul
          ((hf.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const)
      refine hdom.mono' hc.aestronglyMeasurable (.of_forall fun z ↦ ?_)
      rw [norm_mul]
      have hmv := norm_sub_le_of_fderiv_le hf hgrad x (x - z)
      simp only [sub_sub_cancel_left, norm_neg] at hmv
      calc ‖𝓕⁻ (dyadicSymbol φ (j + 1)) z‖ * ‖f (x - z) - f x‖
          ≤ ‖𝓕⁻ (dyadicSymbol φ (j + 1)) z‖ * (M * ‖z‖) :=
            mul_le_mul_of_nonneg_left hmv (norm_nonneg _)
        _ = ‖z‖ * ‖𝓕⁻ (dyadicSymbol φ (j + 1)) z‖ * M := by ring
    have hint2 : Integrable (fun z ↦ 𝓕⁻ (dyadicSymbol φ (j + 1)) z * f x) :=
      (𝓕⁻ (dyadicSymbol φ (j + 1))).integrable.mul_const (f x)
    rw [h1, hEq, h1', integral_add hint1 hint2, integral_mul_const, hzero, zero_mul, add_zero]
  rw [hconv]
  calc ‖∫ z, 𝓕⁻ (dyadicSymbol φ (j + 1)) z * (f (x - z) - f x)‖
      ≤ ∫ z, ‖𝓕⁻ (dyadicSymbol φ (j + 1)) z * (f (x - z) - f x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z, ‖z‖ * ‖𝓕⁻ (dyadicSymbol φ (j + 1)) z‖ * M := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom
          (.of_forall fun z ↦ ?_)
        dsimp only
        rw [norm_mul]
        have hmv := norm_sub_le_of_fderiv_le hf hgrad x (x - z)
        simp only [sub_sub_cancel_left, norm_neg] at hmv
        calc ‖𝓕⁻ (dyadicSymbol φ (j + 1)) z‖ * ‖f (x - z) - f x‖
            ≤ ‖𝓕⁻ (dyadicSymbol φ (j + 1)) z‖ * (M * ‖z‖) :=
              mul_le_mul_of_nonneg_left hmv (norm_nonneg _)
          _ = ‖z‖ * ‖𝓕⁻ (dyadicSymbol φ (j + 1)) z‖ * M := by ring
    _ = (∫ z, ‖z‖ * ‖𝓕⁻ (dyadicSymbol φ (j + 1)) z‖) * M := integral_mul_const _ _
    _ = dyadicFirstMoment φ * ((2 : ℝ) ^ (j + 1))⁻¹ * M := by
        rw [hint_scale, dyadicFirstMoment, pow_succ, mul_inv]
        ring

/-- Explicit everywhere-defined convolution representative of the low-pass operator `Sₘ f`. -/
public def dyadicLowPassConv {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) (m : ℕ)
    (f : CoordinateSpace n → ℂ) (x : CoordinateSpace n) : ℂ :=
  ∫ z, 𝓕⁻ (dyadicLowSymbol φ m) z * f (x - z)

/-- The convolution representative `dyadicLowPassConv φ m f` agrees a.e. with `dyadicLowPass φ m u`
whenever `u =ᵐ f`. -/
public theorem ae_eq_dyadicLowPassConv {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) (m : ℕ)
    {u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))} {f : CoordinateSpace n → ℂ}
    (hae : (u : CoordinateSpace n → ℂ) =ᵐ[volume] f) :
    (dyadicLowPass φ m u : CoordinateSpace n → ℂ) =ᵐ[volume] dyadicLowPassConv φ m f := by
  rw [dyadicLowPass_eq_fourierMultiplierCLM]
  filter_upwards [(dyadicLowSymbol φ m).coeFn_fourierMultiplierCLM_toLp u] with x hx
  rw [hx, dyadicLowPassConv]
  have h1 : ∫ y, 𝓕⁻ (dyadicLowSymbol φ m) (x - y) • u y =
      ∫ y, 𝓕⁻ (dyadicLowSymbol φ m) (x - y) * f y :=
    integral_congr_ae (hae.mono fun y hy ↦ by simp [hy])
  rw [h1, ← MeasureTheory.integral_sub_left_eq_self
    (fun y ↦ 𝓕⁻ (dyadicLowSymbol φ m) (x - y) * f y) volume x]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [sub_sub_cancel]

/-- Change-of-variables identity `dyadicLowPassConv φ m f x = ∫ y, K (x - y) * f y`. -/
private theorem dyadicLowPassConv_eq_integral_sub {n : ℕ}
    (φ : ContDiffBump (0 : CoordinateSpace n)) (m : ℕ) (f : CoordinateSpace n → ℂ)
    (x : CoordinateSpace n) :
    dyadicLowPassConv φ m f x = ∫ y, 𝓕⁻ (dyadicLowSymbol φ m) (x - y) * f y := by
  rw [dyadicLowPassConv, ← MeasureTheory.integral_sub_left_eq_self
    (fun y ↦ 𝓕⁻ (dyadicLowSymbol φ m) (x - y) * f y) volume x]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [sub_sub_cancel]

/-- Uniform pointwise bound for `dyadicLowPassConv φ m f`. -/
public theorem norm_dyadicLowPassConv_le {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n)) (m : ℕ)
    {f : CoordinateSpace n → ℂ} {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ x, ‖f x‖ ≤ M)
    (x : CoordinateSpace n) :
    ‖dyadicLowPassConv φ m f x‖ ≤ dyadicKernelL1 φ * M := by
  rw [dyadicLowPassConv_eq_integral_sub]
  have hdom : Integrable (fun y ↦ ‖𝓕⁻ (dyadicLowSymbol φ m) (x - y)‖ * M) :=
    ((𝓕⁻ (dyadicLowSymbol φ m)).integrable.norm.comp_sub_left x).mul_const M
  calc ‖∫ y, 𝓕⁻ (dyadicLowSymbol φ m) (x - y) * f y‖
      ≤ ∫ y, ‖𝓕⁻ (dyadicLowSymbol φ m) (x - y) * f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖𝓕⁻ (dyadicLowSymbol φ m) (x - y)‖ * M :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom
          (hbound.mono fun y hy ↦ by
            dsimp only; rw [norm_mul]; exact mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    _ = (∫ y, ‖𝓕⁻ (dyadicLowSymbol φ m) (x - y)‖) * M := integral_mul_const _ _
    _ = (∫ z, ‖𝓕⁻ (dyadicLowSymbol φ m) z‖) * M := by
        rw [MeasureTheory.integral_sub_left_eq_self
          (fun z ↦ ‖𝓕⁻ (dyadicLowSymbol φ m) z‖) volume x]
    _ ≤ dyadicKernelL1 φ * M :=
        mul_le_mul_of_nonneg_right (integral_norm_fourierInv_dyadicLowSymbol_le φ m) hM

/-- Uniform Lipschitz estimate for `dyadicLowPassConv φ m f` when `f` is bounded and `C¹` with
bounded Fréchet derivative. -/
public theorem norm_dyadicLowPassConv_sub_le {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n))
    (m : ℕ) {f : CoordinateSpace n → ℂ} {M : ℝ} (hM : 0 ≤ M) (hf : ContDiff ℝ 1 f)
    (hgrad : ∀ x, ‖fderiv ℝ f x‖ ≤ M) (hfb : ∃ B, ∀ x, ‖f x‖ ≤ B)
    (x y : CoordinateSpace n) :
    ‖dyadicLowPassConv φ m f y - dyadicLowPassConv φ m f x‖ ≤
      dyadicKernelL1 φ * M * ‖y - x‖ := by
  obtain ⟨B, hB⟩ := hfb
  have hint : ∀ w, Integrable (fun z ↦ 𝓕⁻ (dyadicLowSymbol φ m) z * f (w - z)) := fun w ↦ by
    refine ((𝓕⁻ (dyadicLowSymbol φ m)).integrable.norm.mul_const B).mono'
      (((𝓕⁻ (dyadicLowSymbol φ m)).continuous.mul
        (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (.of_forall fun z ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
  rw [dyadicLowPassConv, dyadicLowPassConv, ← integral_sub (hint y) (hint x)]
  have hdom : Integrable (fun z ↦ ‖𝓕⁻ (dyadicLowSymbol φ m) z‖ * (M * ‖y - x‖)) :=
    (𝓕⁻ (dyadicLowSymbol φ m)).integrable.norm.mul_const _
  calc ‖∫ z, (𝓕⁻ (dyadicLowSymbol φ m) z * f (y - z) -
          𝓕⁻ (dyadicLowSymbol φ m) z * f (x - z))‖
      ≤ ∫ z, ‖𝓕⁻ (dyadicLowSymbol φ m) z * (f (y - z) - f (x - z))‖ := by
        simpa only [mul_sub] using norm_integral_le_integral_norm _
    _ ≤ ∫ z, ‖𝓕⁻ (dyadicLowSymbol φ m) z‖ * (M * ‖y - x‖) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom
          (.of_forall fun z ↦ ?_)
        dsimp only
        rw [norm_mul]
        have hmv := norm_sub_le_of_fderiv_le hf hgrad (x - z) (y - z)
        simpa only [sub_sub_sub_cancel_right] using
          mul_le_mul_of_nonneg_left hmv (norm_nonneg _)
    _ = (∫ z, ‖𝓕⁻ (dyadicLowSymbol φ m) z‖) * (M * ‖y - x‖) := integral_mul_const _ _
    _ ≤ dyadicKernelL1 φ * (M * ‖y - x‖) :=
        mul_le_mul_of_nonneg_right (integral_norm_fourierInv_dyadicLowSymbol_le φ m)
          (by positivity)
    _ = dyadicKernelL1 φ * M * ‖y - x‖ := by ring

/-- Polynomial decay majorant `(1 + ‖z‖) ^ (n + 1) * ‖K z‖ ≤ C` for any Schwartz function `K`. -/
private theorem exists_one_add_norm_pow_mul_schwartz_le {n : ℕ}
    (K : 𝓢(CoordinateSpace n, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : CoordinateSpace n, (1 + ‖z‖) ^ (n + 1) * ‖K z‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := K.decay' 0 0
  obtain ⟨C₁, hC₁⟩ := K.decay' (n + 1) 0
  refine ⟨2 ^ (n + 1) * max (max C₀ 0) (max C₁ 0), by positivity, fun z ↦ ?_⟩
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · have h0 : ‖K z‖ ≤ max (max C₀ 0) (max C₁ 0) := by
      have h' := hC₀ z
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h'
      exact h'.trans ((le_max_left C₀ 0).trans (le_max_left _ _))
    have hpow : (1 + ‖z‖) ^ (n + 1) ≤ (2 : ℝ) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    exact mul_le_mul hpow h0 (norm_nonneg _) (by positivity)
  · have h1 : ‖z‖ ^ (n + 1) * ‖K z‖ ≤ max (max C₀ 0) (max C₁ 0) := by
      have h' := hC₁ z
      simp only [norm_iteratedFDeriv_zero] at h'
      exact h'.trans ((le_max_left C₁ 0).trans (le_max_right _ _))
    have hpow : (1 + ‖z‖) ^ (n + 1) ≤ (2 : ℝ) ^ (n + 1) * ‖z‖ ^ (n + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    calc (1 + ‖z‖) ^ (n + 1) * ‖K z‖
        ≤ ((2 : ℝ) ^ (n + 1) * ‖z‖ ^ (n + 1)) * ‖K z‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (2 : ℝ) ^ (n + 1) * (‖z‖ ^ (n + 1) * ‖K z‖) := by ring
      _ ≤ (2 : ℝ) ^ (n + 1) * max (max C₀ 0) (max C₁ 0) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Continuity of the low-pass convolution representative `dyadicLowPassConv φ m f` for any
a.e. bounded measurable function `f`. -/
public theorem continuous_dyadicLowPassConv {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n))
    (m : ℕ) {f : CoordinateSpace n → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    (hfb : ∃ B, ∀ᵐ x, ‖f x‖ ≤ B) :
    Continuous (dyadicLowPassConv φ m f) := by
  set K : 𝓢(CoordinateSpace n, ℂ) := 𝓕⁻ (dyadicLowSymbol φ m)
  obtain ⟨B, hB⟩ := hfb
  obtain ⟨C, hC0, hC⟩ := exists_one_add_norm_pow_mul_schwartz_le K
  rw [continuous_iff_continuousAt]
  intro x₀
  have hfun : dyadicLowPassConv φ m f = fun x ↦ ∫ y, K (x - y) * f y :=
    funext (dyadicLowPassConv_eq_integral_sub φ m f)
  rw [hfun]
  let B₀ : ℝ := max B 0
  let bound : CoordinateSpace n → ℝ :=
    fun y ↦ (C * (2 : ℝ) ^ (n + 1) * B₀) * (1 + ‖x₀ - y‖) ^ (-((n + 1 : ℕ) : ℝ))
  have hbound_int : Integrable bound volume := by
    have hr : (Module.finrank ℝ (CoordinateSpace n) : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      rw [finrank_euclideanSpace_fin]
      exact_mod_cast Nat.lt_succ_self n
    exact ((integrable_one_add_norm (E := CoordinateSpace n) (μ := volume) hr).comp_sub_left x₀
      ).const_mul _
  refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · refine Eventually.of_forall fun x ↦ ?_
    exact (K.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf_meas
  · refine Filter.Eventually.mono (Metric.closedBall_mem_nhds x₀ zero_lt_one) fun x hx ↦ ?_
    filter_upwards [hB] with y hy
    rw [dist_eq_norm] at hx
    have h1 : 1 + ‖x₀ - y‖ ≤ 2 * (1 + ‖x - y‖) := by
      have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (x₀ - x) (x - y)
      rw [norm_sub_rev x₀ x] at htri
      linarith [norm_nonneg (x - y)]
    have hpow : (1 + ‖x₀ - y‖) ^ (n + 1) ≤ (2 : ℝ) ^ (n + 1) * (1 + ‖x - y‖) ^ (n + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1 _
    have hK_le : ‖K (x - y)‖ ≤
        (C * (2 : ℝ) ^ (n + 1)) * (1 + ‖x₀ - y‖) ^ (-((n + 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      calc ‖K (x - y)‖ * (1 + ‖x₀ - y‖) ^ (n + 1)
          ≤ ‖K (x - y)‖ * ((2 : ℝ) ^ (n + 1) * (1 + ‖x - y‖) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ = (2 : ℝ) ^ (n + 1) * ((1 + ‖x - y‖) ^ (n + 1) * ‖K (x - y)‖) := by ring
        _ ≤ (2 : ℝ) ^ (n + 1) * C := mul_le_mul_of_nonneg_left (hC (x - y)) (by positivity)
        _ = C * (2 : ℝ) ^ (n + 1) := by ring
    rw [norm_mul]
    calc ‖K (x - y)‖ * ‖f y‖
        ≤ ((C * (2 : ℝ) ^ (n + 1)) * (1 + ‖x₀ - y‖) ^ (-((n + 1 : ℕ) : ℝ))) * B₀ :=
          mul_le_mul hK_le (hy.trans (le_max_left B 0)) (norm_nonneg _) (by positivity)
      _ = bound y := by dsimp only [bound]; ring
  · refine Eventually.of_forall fun y ↦ ?_
    exact ((K.continuous.comp (continuous_id.sub continuous_const)).mul continuous_const
      ).continuousAt

/-- Continuity of the low-pass convolution representative `dyadicLowPassConv φ m f` for any
integrable function `f`. -/
public theorem continuous_dyadicLowPassConv_of_integrable {n : ℕ}
    (φ : ContDiffBump (0 : CoordinateSpace n)) (m : ℕ)
    {f : CoordinateSpace n → ℂ} (hf : Integrable f volume) :
    Continuous (dyadicLowPassConv φ m f) := by
  set K : 𝓢(CoordinateSpace n, ℂ) := 𝓕⁻ (dyadicLowSymbol φ m)
  obtain ⟨C₀, hC₀⟩ := K.decay' 0 0
  have hfun : dyadicLowPassConv φ m f = fun x ↦ ∫ y, K (x - y) * f y :=
    funext (dyadicLowPassConv_eq_integral_sub φ m f)
  rw [hfun]
  let C : ℝ := max C₀ 0
  refine MeasureTheory.continuous_of_dominated (bound := fun y ↦ C * ‖f y‖) ?_ ?_
    (hf.norm.const_mul C) ?_
  · intro x
    exact (K.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  · intro x
    refine Eventually.of_forall fun y ↦ ?_
    rw [norm_mul]
    have hK : ‖K (x - y)‖ ≤ C := by
      have h' := hC₀ (x - y)
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h'
      exact h'.trans (le_max_left C₀ 0)
    exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  · refine Eventually.of_forall fun y ↦ ?_
    exact (K.continuous.comp (continuous_id.sub continuous_const)).mul continuous_const

/-! ### Plancherel and Bessel-potential space bounds -/

/-- On the Fourier side, `(inclusion hr G).toLp` equals `⟨ζ⟩^r * 𝓕 ((inclusion hs G).toLp)`. -/
public theorem ae_fourier_inclusion_toLp {n : ℕ} {s r : ℝ} (hs : 0 ≤ s) (hr : r ≤ s)
    (G : H^{s}(CoordinateSpace n, ℂ)) :
    ((𝓕 (BesselPotentialSpace.inclusion hr G).toLp :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) : CoordinateSpace n → ℂ) =ᵐ[volume]
      fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) *
        (𝓕 (BesselPotentialSpace.inclusion hs G).toLp :
          Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ := by
  set G0 : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    (BesselPotentialSpace.inclusion hs G).toLp
  set Gr : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    (BesselPotentialSpace.inclusion hr G).toLp
  have hGr :
      smulLeftCLM ℂ (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ))
        (𝓕 (G0 : 𝓢'(CoordinateSpace n, ℂ))) =
      ((𝓕 Gr : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
        𝓢'(CoordinateSpace n, ℂ)) := by
    have hG0 : (G0 : 𝓢'(CoordinateSpace n, ℂ)) = G.toDistr := by
      have h0 := (BesselPotentialSpace.inclusion hs G).bessel_toDistr_eq_toLp
      rw [besselPotential_zero, ContinuousLinearMap.id_apply,
        BesselPotentialSpace.toDistr_inclusion] at h0
      exact h0.symm
    rw [hG0, ← BesselPotentialSpace.toDistr_inclusion hr G,
      ← fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
      (BesselPotentialSpace.inclusion hr G).bessel_toDistr_eq_toLp,
      Lp.fourier_toTemperedDistribution_eq]
  rw [Lp.fourier_toTemperedDistribution_eq] at hGr
  have hcont : Continuous
      (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun ζ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ζ‖ ^ 2).ne')
  have hloc : LocallyIntegrable (fun ζ : CoordinateSpace n ↦
      (((1 + ‖ζ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) * (𝓕 G0 : Lp ℂ 2 volume) ζ) volume :=
    ((Lp.memLp (𝓕 G0 : Lp ℂ 2 volume)).locallyIntegrable one_le_two).continuous_smul hcont
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 Gr : Lp ℂ 2 volume) hloc fun ψ ↦ ?_
  rw [← hGr, Lp.smulLeftCLM_toTemperedDistribution_apply (by fun_prop)]
  simp only [smul_eq_mul]

/-- Plancherel Littlewood–Paley upper bound in `H^t` for every `t ≤ s`, `0 ≤ s`. -/
public theorem exists_sum_two_pow_mul_norm_dyadicBlock_sq_le {n : ℕ}
    (φ : ContDiffBump (0 : CoordinateSpace n)) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℝ} (hs : 0 ≤ s) (ht : t ≤ s)
      (G : H^{s}(CoordinateSpace n, ℂ)) (N : ℕ),
      ∑ j ∈ Finset.range N, ((2 : ℝ) ^ j) ^ (2 * t) *
          ‖dyadicBlock φ j (BesselPotentialSpace.inclusion hs G).toLp‖ ^ 2 ≤
        C * ‖BesselPotentialSpace.inclusion ht G‖ ^ 2 := by
  obtain ⟨c, hc0, hc⟩ :=
    φ.exists_one_add_norm_sq_rpow_le_of_mem_tsupport_inhomogeneousLittlewoodPaley (-2 * t)
  obtain ⟨L, hL⟩ := φ.exists_sum_sq_inhomogeneousLittlewoodPaley_le
  refine ⟨max (c * L) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun hs ht G N ↦ ?_⟩
  set g0 : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    (BesselPotentialSpace.inclusion hs G).toLp
  set gt : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    (BesselPotentialSpace.inclusion ht G).toLp
  set fg0 : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := 𝓕 g0
  set fgt : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := 𝓕 gt
  have hgt : (fgt : CoordinateSpace n → ℂ) =ᵐ[volume]
      fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) * fg0 ζ :=
    ae_fourier_inclusion_toLp hs ht G
  have hnorm_j : ∀ j, ‖dyadicBlock φ j g0‖ ^ 2 =
      ∫ ζ, (φ.inhomogeneousLittlewoodPaley j ζ) ^ 2 * ‖fg0 ζ‖ ^ 2 := fun j ↦ by
    rw [← Lp.norm_fourier_eq, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ((ae_fourier_dyadicBlock φ j g0).mono fun ζ hζ ↦ ?_)
    dsimp only
    rw [hζ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_gt : ‖BesselPotentialSpace.inclusion ht G‖ ^ 2 =
      ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ t * ‖fg0 ζ‖ ^ 2 := by
    rw [← BesselPotentialSpace.norm_toLp_eq, ← Lp.norm_fourier_eq,
      ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae (hgt.mono fun ζ hζ ↦ ?_)
    dsimp only
    rw [hζ, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  have hint_gt : Integrable (fun ζ ↦ (1 + ‖ζ‖ ^ 2) ^ t * ‖fg0 ζ‖ ^ 2) := by
    have h := (Lp.memLp fgt).norm.integrable_sq
    refine h.congr (hgt.mono fun ζ hζ ↦ ?_)
    dsimp only
    rw [hζ, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  have hint_j : ∀ j, Integrable (fun ζ ↦ (φ.inhomogeneousLittlewoodPaley j ζ) ^ 2 *
      ((1 + ‖ζ‖ ^ 2) ^ t * ‖fg0 ζ‖ ^ 2)) := fun j ↦ by
    have hmeas_lp : AEStronglyMeasurable
        (fun ζ ↦ (φ.inhomogeneousLittlewoodPaley j ζ) ^ 2) volume :=
      ((φ.contDiff_inhomogeneousLittlewoodPaley (n := (⊤ : ℕ∞)) j).continuous.pow
        2).aestronglyMeasurable
    refine hint_gt.mono' (hmeas_lp.mul hint_gt.aestronglyMeasurable) (.of_forall fun ζ ↦ ?_)
    have hsq : (φ.inhomogeneousLittlewoodPaley j ζ) ^ 2 ≤ 1 :=
      (sq_le_one_iff_abs_le_one _).2 (φ.abs_inhomogeneousLittlewoodPaley_le_one j ζ)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) hsq
  have hterm : ∀ j, ((2 : ℝ) ^ j) ^ (2 * t) * ‖dyadicBlock φ j g0‖ ^ 2 ≤
      c * ∫ ζ, (φ.inhomogeneousLittlewoodPaley j ζ) ^ 2 *
        ((1 + ‖ζ‖ ^ 2) ^ t * ‖fg0 ζ‖ ^ 2) := fun j ↦ by
    rw [hnorm_j j, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) ((hint_j j).const_mul c)
      (.of_forall fun ζ ↦ ?_)
    dsimp only
    by_cases hζ : ζ ∈ tsupport (φ.inhomogeneousLittlewoodPaley j)
    · have h1 := hc j ζ hζ
      have hpow : ((2 : ℝ) ^ j) ^ (2 * t) ≤ c * (1 + ‖ζ‖ ^ 2) ^ t := by
        have hpos1 : (0 : ℝ) < 1 + ‖ζ‖ ^ 2 := by positivity
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        have h1' : (1 + ‖ζ‖ ^ 2) ^ (-t) ≤ c * ((2 : ℝ) ^ j) ^ (-(2 * t)) := by
          rwa [show (-2 * t / 2 : ℝ) = -t by ring, show (-2 * t : ℝ) = -(2 * t) by ring] at h1
        rw [Real.rpow_neg hpos1.le, Real.rpow_neg hpos2.le] at h1'
        have h1'' : ((2 : ℝ) ^ j) ^ (2 * t) * ((1 + ‖ζ‖ ^ 2) ^ t)⁻¹ ≤ c := by
          have := mul_le_mul_of_nonneg_left h1' (Real.rpow_pos_of_pos hpos2 (2 * t)).le
          rwa [← mul_assoc, mul_comm (((2 : ℝ) ^ j) ^ (2 * t)) c, mul_assoc,
            mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos2 (2 * t)).ne', mul_one] at this
        have := mul_le_mul_of_nonneg_right h1'' (Real.rpow_pos_of_pos hpos1 t).le
        rwa [mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hpos1 t).ne', mul_one] at this
      calc ((2 : ℝ) ^ j) ^ (2 * t) * ((φ.inhomogeneousLittlewoodPaley j ζ) ^ 2 *
              ‖fg0 ζ‖ ^ 2)
          ≤ (c * (1 + ‖ζ‖ ^ 2) ^ t) * ((φ.inhomogeneousLittlewoodPaley j ζ) ^ 2 *
              ‖fg0 ζ‖ ^ 2) := by gcongr
        _ = c * ((φ.inhomogeneousLittlewoodPaley j ζ) ^ 2 *
              ((1 + ‖ζ‖ ^ 2) ^ t * ‖fg0 ζ‖ ^ 2)) := by ring
    · have h0 : φ.inhomogeneousLittlewoodPaley j ζ = 0 :=
        image_eq_zero_of_notMem_tsupport hζ
      simp [h0]
  calc ∑ j ∈ Finset.range N, ((2 : ℝ) ^ j) ^ (2 * t) * ‖dyadicBlock φ j g0‖ ^ 2
      ≤ ∑ j ∈ Finset.range N, c * ∫ ζ, (φ.inhomogeneousLittlewoodPaley j ζ) ^ 2 *
          ((1 + ‖ζ‖ ^ 2) ^ t * ‖fg0 ζ‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = c * ∫ ζ, (∑ j ∈ Finset.range N, (φ.inhomogeneousLittlewoodPaley j ζ) ^ 2) *
          ((1 + ‖ζ‖ ^ 2) ^ t * ‖fg0 ζ‖ ^ 2) := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ fun j _ ↦ hint_j j]
        congr 1
        refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
        dsimp only
        rw [Finset.sum_mul]
    _ ≤ c * ∫ ζ, (L : ℝ) * ((1 + ‖ζ‖ ^ 2) ^ t * ‖fg0 ζ‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left
          (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) (hint_gt.const_mul L)
            (.of_forall fun ζ ↦ ?_)) hc0
        exact mul_le_mul_of_nonneg_right (hL (Finset.range N) ζ) (by positivity)
    _ = (c * L) * ‖BesselPotentialSpace.inclusion ht G‖ ^ 2 := by
        rw [integral_const_mul, ← hnorm_gt]
        ring
    _ ≤ max (c * L) 1 * ‖BesselPotentialSpace.inclusion ht G‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

private theorem ofBandLimited_memLp {n : ℕ}
    (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {R : ℝ}
    (hu : ∀ᵐ ζ, R < ‖ζ‖ →
      (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0) (s : ℝ) :
    MemLp (fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
      (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ) 2 volume := by
  set fu : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := 𝓕 u
  have hbound : ∀ᵐ ζ, ‖(((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * fu ζ‖ ≤
      max ((1 + R ^ 2) ^ (s / 2)) 1 * ‖fu ζ‖ := by
    filter_upwards [hu] with ζ hζ
    by_cases hle : ‖ζ‖ ≤ R
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rcases le_or_gt 0 s with hs0 | hs0
      · have h1 : (1 + ‖ζ‖ ^ 2) ^ (s / 2) ≤ (1 + R ^ 2) ^ (s / 2) :=
          Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)
        exact h1.trans (le_max_left _ _)
      · have h1 : (1 + ‖ζ‖ ^ 2) ^ (s / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖ζ‖]) (by linarith)
        exact h1.trans (le_max_right _ _)
    · have hz : fu ζ = 0 := hζ (lt_of_not_ge hle)
      simp [hz]
  have hcont : Continuous
      (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun ζ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ζ‖ ^ 2).ne')
  have hmeas : AEStronglyMeasurable
      (fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * fu ζ) volume :=
    hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable fu)
  exact ((Lp.memLp fu).norm.const_mul _).mono' hmeas hbound

/-- Construct an element of `H^s` from a band-limited `L²` function `u` whose Fourier transform
vanishes a.e. outside `closedBall 0 R`. -/
public def ofBandLimited {n : ℕ} (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {R : ℝ}
    (hu : ∀ᵐ ζ, R < ‖ζ‖ →
      (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0)
    (s : ℝ) : H^{s}(CoordinateSpace n, ℂ) :=
  (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ s 2).symm
    (𝓕⁻ ((ofBandLimited_memLp u hu s).toLp _))

/-- The underlying tempered distribution of `ofBandLimited u hu s` is `u`. -/
public theorem toDistr_ofBandLimited {n : ℕ} (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    {R : ℝ} (hu : ∀ᵐ ζ, R < ‖ζ‖ →
      (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0) (s : ℝ) :
    (ofBandLimited u hu s).toDistr = (u : 𝓢'(CoordinateSpace n, ℂ)) := by
  have h1 : besselPotential (CoordinateSpace n) ℂ s (ofBandLimited u hu s).toDistr =
      besselPotential (CoordinateSpace n) ℂ s (u : 𝓢'(CoordinateSpace n, ℂ)) := by
    have hf : 𝓕 (besselPotential (CoordinateSpace n) ℂ s (ofBandLimited u hu s).toDistr) =
        𝓕 (besselPotential (CoordinateSpace n) ℂ s (u : 𝓢'(CoordinateSpace n, ℂ))) := by
      rw [(ofBandLimited u hu s).bessel_toDistr_eq_toLp,
        fourier_besselPotential_eq_smulLeftCLM_fourier_apply, Lp.fourier_toTemperedDistribution_eq,
        Lp.fourier_toTemperedDistribution_eq,
        ← BesselPotentialSpace.toLpₗᵢ_apply (ofBandLimited u hu s)]
      simp only [ofBandLimited, LinearIsometryEquiv.apply_symm_apply,
        FourierTransform.fourier_fourierInv_eq]
      ext ψ
      rw [Lp.smulLeftCLM_toTemperedDistribution_apply (by fun_prop),
        Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [(ofBandLimited_memLp u hu s).coeFn_toLp] with ζ hζ
      simp [hζ]
    have hinv := congrArg
      (𝓕⁻ : 𝓢'(CoordinateSpace n, ℂ) → 𝓢'(CoordinateSpace n, ℂ)) hf
    simpa only [FourierTransform.fourierInv_fourier_eq] using hinv
  have h2 := congrArg (besselPotential (CoordinateSpace n) ℂ (-s)) h1
  simpa [besselPotential_besselPotential_apply] using h2

/-- For `0 ≤ s`, the `L²` inclusion of `ofBandLimited u hu s` recovers `u`. -/
public theorem toLp_inclusion_ofBandLimited {n : ℕ}
    (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {R : ℝ}
    (hu : ∀ᵐ ζ, R < ‖ζ‖ →
      (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0)
    {s : ℝ} (hs : 0 ≤ s) :
    (BesselPotentialSpace.inclusion hs (ofBandLimited u hu s)).toLp = u := by
  refine LinearMap.ker_eq_bot.1 (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure (CoordinateSpace n))) (p := 2)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
  have h0 := (BesselPotentialSpace.inclusion hs (ofBandLimited u hu s)).bessel_toDistr_eq_toLp
  rw [besselPotential_zero, ContinuousLinearMap.id_apply,
    BesselPotentialSpace.toDistr_inclusion, toDistr_ofBandLimited] at h0
  exact h0.symm

/-- Plancherel formula for the squared `H^s` norm of `ofBandLimited u hu s`. -/
public theorem norm_ofBandLimited_eq {n : ℕ} (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    {R : ℝ} (hu : ∀ᵐ ζ, R < ‖ζ‖ →
      (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0) (s : ℝ) :
    ‖ofBandLimited u hu s‖ ^ 2 =
      ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ s *
        ‖(𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ‖ ^ 2 := by
  rw [← BesselPotentialSpace.norm_toLp_eq, ← Lp.norm_fourier_eq, ← Lp.integral_norm_sq_eq_norm_sq,
    ← BesselPotentialSpace.toLpₗᵢ_apply (ofBandLimited u hu s)]
  simp only [ofBandLimited, LinearIsometryEquiv.apply_symm_apply,
    FourierTransform.fourier_fourierInv_eq]
  refine integral_congr_ae ((ofBandLimited_memLp u hu s).coeFn_toLp.mono fun ζ hζ ↦ ?_)
  dsimp only
  rw [hζ, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 2
  ring

/-- Bernstein-type `H^s` norm bound `‖ofBandLimited u hu s‖ ≤ (1 + R²)^{s/2} ‖u‖` for `s ≥ 0`. -/
public theorem norm_ofBandLimited_le {n : ℕ} (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    {R : ℝ} (hu : ∀ᵐ ζ, R < ‖ζ‖ →
      (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖ofBandLimited u hu s‖ ≤ (1 + R ^ 2) ^ (s / 2) * ‖u‖ := by
  set fu : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := 𝓕 u
  have hsq : ‖ofBandLimited u hu s‖ ^ 2 ≤ ((1 + R ^ 2) ^ (s / 2) * ‖u‖) ^ 2 := by
    rw [norm_ofBandLimited_eq, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show s / 2 * (2 : ℕ) = s by norm_num, ← Lp.norm_fourier_eq, ← Lp.integral_norm_sq_eq_norm_sq,
      ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
      ((Lp.memLp fu).norm.integrable_sq.const_mul _) ?_
    filter_upwards [hu] with ζ hζ
    by_cases hle : ‖ζ‖ ≤ R
    · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by gcongr) hs)
        (sq_nonneg _)
    · rw [hζ (lt_of_not_ge hle), norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- Plancherel Littlewood–Paley reconstruction bound for a band-limited `L²` function. -/
public theorem exists_norm_ofBandLimited_sq_le {n : ℕ}
    (φ : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
      {R : ℝ} (hu : ∀ᵐ ζ, R < ‖ζ‖ →
        (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0)
      (M : ℕ), R ≤ (2 : ℝ) ^ M * φ.rIn →
      ‖ofBandLimited u hu s‖ ^ 2 ≤
        C * ∑ m ∈ Finset.range (M + 1),
          ((2 : ℝ) ^ m) ^ (2 * s) * ‖dyadicBlock φ m u‖ ^ 2 := by
  obtain ⟨c, hc0, hc⟩ :=
    φ.exists_one_add_norm_sq_rpow_le_of_mem_tsupport_inhomogeneousLittlewoodPaley (2 * s)
  obtain ⟨L, hL⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  refine ⟨max (L * c) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun u R hu M hM ↦ ?_⟩
  set fu : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := 𝓕 u
  have hnorm_m : ∀ m, ‖dyadicBlock φ m u‖ ^ 2 =
      ∫ ζ, (φ.inhomogeneousLittlewoodPaley m ζ) ^ 2 * ‖fu ζ‖ ^ 2 := fun m ↦ by
    rw [← Lp.norm_fourier_eq, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ((ae_fourier_dyadicBlock φ m u).mono fun ζ hζ ↦ ?_)
    dsimp only
    rw [hζ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hint_m : ∀ m, Integrable (fun ζ ↦ ((2 : ℝ) ^ m) ^ (2 * s) *
      ((φ.inhomogeneousLittlewoodPaley m ζ) ^ 2 * ‖fu ζ‖ ^ 2)) := fun m ↦ by
    have hmeas_lp : AEStronglyMeasurable
        (fun ζ ↦ (φ.inhomogeneousLittlewoodPaley m ζ) ^ 2) volume :=
      ((φ.contDiff_inhomogeneousLittlewoodPaley (n := (⊤ : ℕ∞)) m).continuous.pow
        2).aestronglyMeasurable
    have hfu_sq : Integrable (fun ζ ↦ ‖fu ζ‖ ^ 2) volume := (Lp.memLp fu).norm.integrable_sq
    refine (hfu_sq.const_mul (((2 : ℝ) ^ m) ^ (2 * s))).mono'
      ((hmeas_lp.mul hfu_sq.aestronglyMeasurable).const_mul _) (.of_forall fun ζ ↦ ?_)
    have hsq : (φ.inhomogeneousLittlewoodPaley m ζ) ^ 2 ≤ 1 :=
      (sq_le_one_iff_abs_le_one _).2 (φ.abs_inhomogeneousLittlewoodPaley_le_one m ζ)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hsq) (by positivity)
  rw [norm_ofBandLimited_eq]
  have hsum_eq : ∑ m ∈ Finset.range (M + 1),
        ((2 : ℝ) ^ m) ^ (2 * s) * ‖dyadicBlock φ m u‖ ^ 2 =
      ∫ ζ, (∑ m ∈ Finset.range (M + 1), ((2 : ℝ) ^ m) ^ (2 * s) *
        (φ.inhomogeneousLittlewoodPaley m ζ) ^ 2) * ‖fu ζ‖ ^ 2 := by
    simp_rw [hnorm_m, ← integral_const_mul]
    rw [← integral_finsetSum _ fun m _ ↦ hint_m m]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    dsimp only
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsum_eq, ← integral_const_mul]
  have hint_rhs : Integrable (fun ζ ↦ max (L * c) 1 *
      ((∑ m ∈ Finset.range (M + 1), ((2 : ℝ) ^ m) ^ (2 * s) *
          (φ.inhomogeneousLittlewoodPaley m ζ) ^ 2) * ‖fu ζ‖ ^ 2)) := by
    have hsum_int : Integrable (fun ζ ↦ ∑ m ∈ Finset.range (M + 1),
        ((2 : ℝ) ^ m) ^ (2 * s) *
          ((φ.inhomogeneousLittlewoodPaley m ζ) ^ 2 * ‖fu ζ‖ ^ 2)) :=
      integrable_finsetSum _ fun m _ ↦ hint_m m
    refine (hsum_int.const_mul (max (L * c) 1)).congr (.of_forall fun ζ ↦ ?_)
    dsimp only
    rw [Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) hint_rhs ?_
  filter_upwards [hu] with ζ hζ
  by_cases hle : ‖ζ‖ ≤ R
  · have hsum1 : ∑ m ∈ Finset.range (M + 1),
        φ.inhomogeneousLittlewoodPaley m ζ = 1 := by
      rw [φ.sum_inhomogeneousLittlewoodPaley_range]
      refine φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
      rw [norm_smul, norm_inv, norm_pow, Real.norm_two, inv_mul_le_iff₀ (by positivity)]
      exact hle.trans hM
    set t := (Finset.range (M + 1)).filter fun m ↦
      φ.inhomogeneousLittlewoodPaley m ζ ≠ 0
    have ht_card : t.card ≤ L := by
      rcases t.eq_empty_or_nonempty with ht | ht
      · simp [ht]
      have hsub : t ⊆ Finset.Ico (t.min' ht) (t.min' ht + L) := fun m hm ↦ by
        refine Finset.mem_Ico.2 ⟨t.min'_le m hm, lt_of_not_ge fun hmL ↦ ?_⟩
        exact mul_ne_zero (Finset.mem_filter.1 (t.min'_mem ht)).2 (Finset.mem_filter.1 hm).2
          (hL _ _ hmL ζ)
      exact (Finset.card_le_card hsub).trans (by simp)
    have h1 : (1 : ℝ) ≤ L * ∑ m ∈ Finset.range (M + 1),
        (φ.inhomogeneousLittlewoodPaley m ζ) ^ 2 := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := t)
        (f := fun m ↦ φ.inhomogeneousLittlewoodPaley m ζ)
      have htsum : ∑ m ∈ t, φ.inhomogeneousLittlewoodPaley m ζ = 1 := by
        rw [← hsum1]
        exact Finset.sum_filter_ne_zero _
      rw [htsum, one_pow] at hcs
      have hsq_le : ∑ m ∈ t, (φ.inhomogeneousLittlewoodPaley m ζ) ^ 2 ≤
          ∑ m ∈ Finset.range (M + 1), (φ.inhomogeneousLittlewoodPaley m ζ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
      exact hcs.trans (mul_le_mul (Nat.cast_le.2 ht_card) hsq_le
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg L))
    have hwt : (1 + ‖ζ‖ ^ 2) ^ s ≤ (L * c) * ∑ m ∈ Finset.range (M + 1),
        ((2 : ℝ) ^ m) ^ (2 * s) * (φ.inhomogeneousLittlewoodPaley m ζ) ^ 2 := by
      calc (1 + ‖ζ‖ ^ 2) ^ s
          = (1 + ‖ζ‖ ^ 2) ^ s * 1 := (mul_one _).symm
        _ ≤ (1 + ‖ζ‖ ^ 2) ^ s * (L * ∑ m ∈ Finset.range (M + 1),
              (φ.inhomogeneousLittlewoodPaley m ζ) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = L * ∑ m ∈ Finset.range (M + 1), (1 + ‖ζ‖ ^ 2) ^ s *
              (φ.inhomogeneousLittlewoodPaley m ζ) ^ 2 := by
            rw [mul_left_comm, Finset.mul_sum]
        _ ≤ L * ∑ m ∈ Finset.range (M + 1), (c * ((2 : ℝ) ^ m) ^ (2 * s)) *
              (φ.inhomogeneousLittlewoodPaley m ζ) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (Nat.cast_nonneg L)
            by_cases hm : ζ ∈ tsupport (φ.inhomogeneousLittlewoodPaley m)
            · have hm' : (1 + ‖ζ‖ ^ 2) ^ s ≤ c * ((2 : ℝ) ^ m) ^ (2 * s) := by
                have hcm := hc m ζ hm
                rwa [show (2 * s / 2 : ℝ) = s by ring] at hcm
              exact mul_le_mul_of_nonneg_right hm' (sq_nonneg _)
            · rw [image_eq_zero_of_notMem_tsupport hm, zero_pow two_ne_zero, mul_zero, mul_zero]
        _ = (L * c) * ∑ m ∈ Finset.range (M + 1), ((2 : ℝ) ^ m) ^ (2 * s) *
              (φ.inhomogeneousLittlewoodPaley m ζ) ^ 2 := by
            rw [mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hwt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ ↦ by positivity))) (sq_nonneg _)
  · rw [hζ (lt_of_not_ge hle), norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero, mul_zero]

/-- Low-pass truncation `S_{N+1} G` in `H^s(CoordinateSpace n, ℂ)` associated with `φ`. -/
public def dyadicLowPassSobolev {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n))
    {s : ℝ} (hs : 0 ≤ s) (N : ℕ) (G : H^{s}(CoordinateSpace n, ℂ)) :
    H^{s}(CoordinateSpace n, ℂ) :=
  ofBandLimited (dyadicLowPass φ (N + 1) (BesselPotentialSpace.inclusion hs G).toLp)
    (R := (2 : ℝ) ^ N * φ.rOut)
    (by
      filter_upwards [ae_fourier_dyadicLowPass_succ φ N
        (BesselPotentialSpace.inclusion hs G).toLp] with ζ hζ hlt
      rw [hζ]
      have hzero : φ (((2 : ℝ) ^ N)⁻¹ • ζ) = 0 := by
        refine φ.zero_of_le_dist ?_
        rw [dist_zero_right, norm_smul, norm_inv, norm_pow, Real.norm_two,
          inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      simp [hzero])
    s

/-- The `L²` inclusion of `dyadicLowPassSobolev φ hs N G` equals `dyadicLowPass φ (N + 1)`
applied to the `L²` inclusion of `G`. -/
public theorem toLp_inclusion_dyadicLowPassSobolev {n : ℕ}
    (φ : ContDiffBump (0 : CoordinateSpace n)) {s : ℝ} (hs : 0 ≤ s) (N : ℕ)
    (G : H^{s}(CoordinateSpace n, ℂ)) :
    (BesselPotentialSpace.inclusion hs (dyadicLowPassSobolev φ hs N G)).toLp =
      dyadicLowPass φ (N + 1) (BesselPotentialSpace.inclusion hs G).toLp :=
  toLp_inclusion_ofBandLimited _ _ hs

private theorem tendsto_integral_bump_sub_one_sq {n : ℕ}
    (φ : ContDiffBump (0 : CoordinateSpace n))
    (fG : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    Tendsto (fun N ↦ ∫ ζ, (φ (((2 : ℝ) ^ N)⁻¹ • ζ) - 1) ^ 2 * ‖fG ζ‖ ^ 2)
      atTop (𝓝 0) := by
  have hfG_sq : Integrable (fun ζ ↦ ‖fG ζ‖ ^ 2) volume := (Lp.memLp fG).norm.integrable_sq
  have hmeas : ∀ N, AEStronglyMeasurable
      (fun ζ ↦ (φ (((2 : ℝ) ^ N)⁻¹ • ζ) - 1) ^ 2 * ‖fG ζ‖ ^ 2) volume :=
    fun N ↦ by
      have hc : Continuous
          (fun ζ : CoordinateSpace n ↦ (φ (((2 : ℝ) ^ N)⁻¹ • ζ) - 1) ^ 2) :=
        ((φ.continuous.comp (continuous_const_smul ((2 : ℝ) ^ N)⁻¹)).sub
          continuous_const).pow 2
      exact hc.aestronglyMeasurable.mul hfG_sq.aestronglyMeasurable
  have hlim : Tendsto
      (fun N ↦ ∫ ζ, (φ (((2 : ℝ) ^ N)⁻¹ • ζ) - 1) ^ 2 * ‖fG ζ‖ ^ 2)
      atTop (𝓝 (∫ _ : CoordinateSpace n, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ζ ↦ 4 * ‖fG ζ‖ ^ 2) hmeas (hfG_sq.const_mul 4)
      (fun N ↦ .of_forall fun ζ ↦ ?_) (.of_forall fun ζ ↦ ?_)
    · rw [Real.norm_of_nonneg (by positivity)]
      have h0 := φ.nonneg (x := ((2 : ℝ) ^ N)⁻¹ • ζ)
      have h1 := φ.le_one (x := ((2 : ℝ) ^ N)⁻¹ • ζ)
      have hsq' : (φ (((2 : ℝ) ^ N)⁻¹ • ζ) - 1) ^ 2 ≤ 4 := by nlinarith
      exact mul_le_mul_of_nonneg_right hsq' (sq_nonneg _)
    · have hev : ∀ᶠ N in atTop, φ (((2 : ℝ) ^ N)⁻¹ • ζ) = 1 := by
        obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (‖ζ‖ / φ.rIn) (one_lt_two (α := ℝ))
        refine eventually_atTop.2 ⟨M, fun N hN ↦ φ.one_of_mem_closedBall ?_⟩
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_pow, Real.norm_two,
          inv_mul_le_iff₀ (by positivity)]
        have h2 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ one_le_two hN
        have hlt : ‖ζ‖ / φ.rIn ≤ (2 : ℝ) ^ N := hM.le.trans h2
        exact (div_le_iff₀ φ.rIn_pos).1 hlt
      refine tendsto_const_nhds.congr' (hev.mono fun N hN ↦ ?_)
      simp [hN]
  simpa only [integral_zero] using hlim

/-- The low-pass truncations `dyadicLowPassSobolev φ hs N G` converge strongly to `G` in `H^s`. -/
public theorem tendsto_dyadicLowPassSobolev {n : ℕ} (φ : ContDiffBump (0 : CoordinateSpace n))
    {s : ℝ} (hs : 0 ≤ s) (G : H^{s}(CoordinateSpace n, ℂ)) :
    Tendsto (fun N ↦ dyadicLowPassSobolev φ hs N G) atTop (𝓝 G) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set fG : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := 𝓕 G.toLp
  have hsq : Tendsto (fun N ↦ ‖dyadicLowPassSobolev φ hs N G - G‖ ^ 2) atTop (𝓝 0) := by
    have hformula : ∀ N, ‖dyadicLowPassSobolev φ hs N G - G‖ ^ 2 =
        ∫ ζ, (φ (((2 : ℝ) ^ N)⁻¹ • ζ) - 1) ^ 2 * ‖fG ζ‖ ^ 2 := fun N ↦ by
      have hfsub : (𝓕 ((dyadicLowPassSobolev φ hs N G).toLp - G.toLp) :
            Lp ℂ 2 (volume : Measure (CoordinateSpace n))) =
          (𝓕 (dyadicLowPassSobolev φ hs N G).toLp : Lp ℂ 2 volume) - fG :=
        map_sub (fourierCLM ℂ (Lp ℂ 2 (volume : Measure (CoordinateSpace n)))) _ _
      rw [← BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.toLp_sub,
        ← Lp.norm_fourier_eq, hfsub, ← Lp.integral_norm_sq_eq_norm_sq]
      have h1 : ((𝓕 (dyadicLowPassSobolev φ hs N G).toLp :
            Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
            CoordinateSpace n → ℂ) =ᵐ[volume]
          fun ζ ↦ (φ (((2 : ℝ) ^ N)⁻¹ • ζ) : ℂ) * fG ζ := by
        have ha := ae_fourier_inclusion_toLp hs le_rfl (dyadicLowPassSobolev φ hs N G)
        have hb := ae_fourier_inclusion_toLp hs le_rfl G
        rw [BesselPotentialSpace.inclusion_self, toLp_inclusion_dyadicLowPassSobolev] at ha
        rw [BesselPotentialSpace.inclusion_self] at hb
        filter_upwards [ha, hb, ae_fourier_dyadicLowPass_succ φ N
          (BesselPotentialSpace.inclusion hs G).toLp] with ζ h1 h2 h3
        rw [h1, h3, h2]
        ring
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub
        (𝓕 (dyadicLowPassSobolev φ hs N G).toLp : Lp ℂ 2 volume) fG, h1]
        with ζ hsub h1'
      rw [hsub, Pi.sub_apply, h1', ← sub_one_mul, norm_mul, mul_pow,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hformula]
    exact tendsto_integral_bump_sub_one_sq φ fG
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-! ### Compact Fourier-support propagation and orthogonality -/

/-- If `h ∈ L²` is orthogonal to every Schwartz function whose Fourier transform vanishes on a
closed set `K`, then `𝓕 h = 0` a.e. outside `K`. -/
public theorem ae_fourier_eq_zero_of_forall_inner_eq_zero {n : ℕ}
    {h : Lp ℂ 2 (volume : Measure (CoordinateSpace n))} {K : Set (CoordinateSpace n)}
    (hK : IsClosed K)
    (horth : ∀ w : 𝓢(CoordinateSpace n, ℂ), (∀ ζ ∈ K, 𝓕 w ζ = 0) →
      inner ℂ h (w.toLp 2 (volume : Measure (CoordinateSpace n))) = 0) :
    ∀ᵐ ζ, ζ ∉ K → (𝓕 h : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
  set fh : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := 𝓕 h
  have hopen : IsOpen Kᶜ := hK.isOpen_compl
  refine hopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp fh).locallyIntegrable one_le_two).locallyIntegrableOn Kᶜ)
    fun ψ hψ hψc hψsub ↦ ?_
  set φ : 𝓢(CoordinateSpace n, ℂ) :=
    (hψc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hψ)
  have hφ_apply : ∀ ζ, φ ζ = (ψ ζ : ℂ) := fun _ ↦ rfl
  set w : 𝓢(CoordinateSpace n, ℂ) := 𝓕⁻ φ
  have hwK : ∀ ζ ∈ K, 𝓕 w ζ = 0 := fun ζ hζ ↦ by
    have hff : 𝓕 w = φ := FourierTransform.fourier_fourierInv_eq φ
    rw [hff, hφ_apply]
    have hnot : ζ ∉ tsupport ψ := fun ht ↦ (hψsub ht) hζ
    rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero]
  have hinner := horth w hwK
  have hff : 𝓕 w = φ := FourierTransform.fourier_fourierInv_eq φ
  rw [← Lp.inner_fourier_eq, SchwartzMap.toLp_fourier_eq, hff, L2.inner_def] at hinner
  have hinner' : ∫ ζ, starRingEnd ℂ (fh ζ) * φ ζ = 0 := by
    refine (integral_congr_ae
      ((φ.coeFn_toLp 2 volume).mono fun ζ hζ ↦ ?_)).symm.trans hinner
    simp [hζ, RCLike.inner_apply, mul_comm, fh]
  have hconj : ∫ ζ, ψ ζ • fh ζ = 0 := by
    have h' := congrArg (starRingEnd ℂ) hinner'
    rw [map_zero, ← integral_conj] at h'
    refine (integral_congr_ae (.of_forall fun ζ ↦ ?_)).trans h'
    rw [hφ_apply, Complex.real_smul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      Complex.conj_ofReal, mul_comm]
  exact hconj

/-- An `L²` function whose Fourier transform vanishes a.e. outside a compact set `A` has
integrable Fourier transform. -/
public theorem integrable_fourier_of_compact_support {n : ℕ}
    {u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))} {A : Set (CoordinateSpace n)}
    (hA : IsCompact A)
    (hu : ∀ᵐ ζ, ζ ∉ A →
      (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0) :
    Integrable ((𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
        CoordinateSpace n → ℂ) volume := by
  set fu : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := 𝓕 u
  have h1 : MemLp (A.indicator fun _ : CoordinateSpace n ↦ (1 : ℝ)) 2 volume :=
    memLp_indicator_const 2 hA.measurableSet.nullMeasurableSet (1 : ℝ)
      (Or.inr hA.measure_lt_top.ne)
  have hdom : Integrable (fun ζ ↦ A.indicator (fun _ ↦ (1 : ℝ)) ζ * ‖fu ζ‖) volume :=
    h1.integrable_mul (Lp.memLp fu).norm
  refine hdom.mono' (Lp.aestronglyMeasurable fu) ?_
  filter_upwards [hu] with ζ hζ
  by_cases hmem : ζ ∈ A
  · simp [indicator_of_mem hmem]
  · simp [indicator_of_notMem hmem, hζ hmem]

/-- An `L²` function with compact Fourier support equals the classical `L¹` inverse Fourier
transform of its `L²` Fourier transform almost everywhere. -/
public theorem ae_eq_fourierInv_of_compact_support {n : ℕ}
    {u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))} {A : Set (CoordinateSpace n)}
    (hA : IsCompact A)
    (hu : ∀ᵐ ζ, ζ ∉ A →
      (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0) :
    (u : CoordinateSpace n → ℂ) =ᵐ[volume]
      𝓕⁻ ((𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
        CoordinateSpace n → ℂ) := by
  set fu : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := 𝓕 u
  have hu1 : Integrable (fu : CoordinateSpace n → ℂ) volume :=
    integrable_fourier_of_compact_support hA hu
  set v : Lp ℂ 1 (volume : Measure (CoordinateSpace n)) := (memLp_one_iff_integrable.2 hu1).toLp _
  have h1 : (u : CoordinateSpace n → ℂ) =ᵐ[volume]
      𝓕⁻ (v : CoordinateSpace n → ℂ) := by
    refine Lp.ae_eq_fourierInv_of_fourier_eq (v := v) ?_
    rw [Lp.fourier_toTemperedDistribution_eq]
    ext ψ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.2 hu1)] with ζ hζ
    simp [v, hζ, fu]
  have h2 : 𝓕⁻ (v : CoordinateSpace n → ℂ) = 𝓕⁻ (fu : CoordinateSpace n → ℂ) := by
    ext x
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.2 hu1)] with ζ hζ
    simp [v, hζ]
  rwa [h2] at h1

/-- Pointwise product of compact-Fourier-support `L²` functions has Fourier support in `A + B`. -/
public theorem ae_fourier_mul_eq_zero_of_compact_support {n : ℕ}
    {u v uv : Lp ℂ 2 (volume : Measure (CoordinateSpace n))}
    (huv : (uv : CoordinateSpace n → ℂ) =ᵐ[volume] fun x ↦ u x * v x)
    {A B : Set (CoordinateSpace n)} (hA : IsCompact A) (hB : IsCompact B)
    (hu : ∀ᵐ ζ, ζ ∉ A →
      (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0)
    (hv : ∀ᵐ ζ, ζ ∉ B →
      (𝓕 v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0) :
    ∀ᵐ ζ, ζ ∉ A + B →
      (𝓕 uv : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
  set fu : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := 𝓕 u
  set fv : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := 𝓕 v
  have hu1 : Integrable (fu : CoordinateSpace n → ℂ) volume :=
    integrable_fourier_of_compact_support hA hu
  have hv1 : Integrable (fv : CoordinateSpace n → ℂ) volume :=
    integrable_fourier_of_compact_support hB hv
  have hu_inv : (u : CoordinateSpace n → ℂ) =ᵐ[volume]
      𝓕⁻ (fu : CoordinateSpace n → ℂ) :=
    ae_eq_fourierInv_of_compact_support hA hu
  have hv_inv : (v : CoordinateSpace n → ℂ) =ᵐ[volume]
      𝓕⁻ (fv : CoordinateSpace n → ℂ) :=
    ae_eq_fourierInv_of_compact_support hB hv
  refine ae_fourier_eq_zero_of_forall_inner_eq_zero (hA.add hB).isClosed fun w hw ↦ ?_
  rw [L2.inner_def]
  have hpair : ∫ x, inner ℂ ((uv : CoordinateSpace n → ℂ) x)
        ((w.toLp 2 volume : CoordinateSpace n → ℂ) x) =
      starRingEnd ℂ (∫ x, (𝓕⁻ (fu : CoordinateSpace n → ℂ) x *
        𝓕⁻ (fv : CoordinateSpace n → ℂ) x) * starRingEnd ℂ (w x)) := by
    rw [← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [huv, hu_inv, hv_inv, w.coeFn_toLp 2 volume] with x h1 h2 h3 h4
    simp only [RCLike.inner_apply, h1, h2, h3, h4, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    ring
  rw [hpair]
  suffices h0 : ∫ x, (𝓕⁻ (fu : CoordinateSpace n → ℂ) x *
      𝓕⁻ (fv : CoordinateSpace n → ℂ) x) * starRingEnd ℂ (w x) = 0 by
    rw [h0, map_zero]
  have hFu_int : Integrable (fun p : CoordinateSpace n × CoordinateSpace n ↦
      fu p.1 * fv p.2) (volume.prod volume) := hu1.mul_prod hv1
  have htriple : Integrable
      (fun q : CoordinateSpace n × (CoordinateSpace n × CoordinateSpace n) ↦
        (𝐞 ⟪q.1, q.2.1 + q.2.2⟫ • starRingEnd ℂ (w q.1)) * (fu q.2.1 * fv q.2.2))
      (volume.prod (volume.prod volume)) := by
    have hdom : Integrable
        (fun q : CoordinateSpace n × (CoordinateSpace n × CoordinateSpace n) ↦
          ‖w q.1‖ * (‖fu q.2.1‖ * ‖fv q.2.2‖))
        (volume.prod (volume.prod volume)) :=
      w.integrable.norm.mul_prod (hu1.norm.mul_prod hv1.norm)
    refine hdom.mono' ?_ (.of_forall fun q ↦ ?_)
    · have h1 : AEStronglyMeasurable
          (fun q : CoordinateSpace n × (CoordinateSpace n × CoordinateSpace n) ↦
            𝐞 ⟪q.1, q.2.1 + q.2.2⟫ • starRingEnd ℂ (w q.1))
          (volume.prod (volume.prod volume)) :=
        Continuous.aestronglyMeasurable (by fun_prop)
      have h2 : AEStronglyMeasurable
          (fun q : CoordinateSpace n × (CoordinateSpace n × CoordinateSpace n) ↦
            fu q.2.1 * fv q.2.2) (volume.prod (volume.prod volume)) :=
        hFu_int.aestronglyMeasurable.comp_snd
      exact h1.mul h2
    · rw [norm_mul, Circle.norm_smul, Complex.norm_conj, norm_mul]
  have hrew : ∀ x, (𝓕⁻ (fu : CoordinateSpace n → ℂ) x *
      𝓕⁻ (fv : CoordinateSpace n → ℂ) x) * starRingEnd ℂ (w x) =
      ∫ p : CoordinateSpace n × CoordinateSpace n,
        (𝐞 ⟪x, p.1 + p.2⟫ • starRingEnd ℂ (w x)) * (fu p.1 * fv p.2) := fun x ↦ by
    rw [Real.fourierInv_eq, Real.fourierInv_eq,
      ← integral_prod_mul (fun η ↦ 𝐞 ⟪η, x⟫ • fu η)
        (fun ξ ↦ 𝐞 ⟪ξ, x⟫ • fv ξ),
      ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [real_inner_comm x p.1, real_inner_comm x p.2]
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, inner_add_right, mul_add,
      Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  simp_rw [hrew]
  rw [integral_integral_swap htriple]
  refine integral_eq_zero_of_ae ?_
  have hprod_ae : ∀ᵐ p : CoordinateSpace n × CoordinateSpace n ∂(volume.prod volume),
      (p.1 ∉ A → fu p.1 = 0) ∧ (p.2 ∉ B → fv p.2 = 0) :=
    (Measure.quasiMeasurePreserving_fst.ae hu).and (Measure.quasiMeasurePreserving_snd.ae hv)
  filter_upwards [hprod_ae] with p ⟨hp1, hp2⟩
  by_cases hmem : p.1 ∈ A ∧ p.2 ∈ B
  · have hsumAB : p.1 + p.2 ∈ A + B := Set.add_mem_add hmem.1 hmem.2
    have hfw : ∫ x, 𝐞 ⟪x, p.1 + p.2⟫ • starRingEnd ℂ (w x) = 0 := by
      have hconj : ∫ x, 𝐞 ⟪x, p.1 + p.2⟫ • starRingEnd ℂ (w x) =
          starRingEnd ℂ (𝓕 (w : CoordinateSpace n → ℂ) (p.1 + p.2)) := by
        rw [Real.fourier_eq, ← integral_conj]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, map_mul,
          ← Complex.exp_conj]
        congr 1
        congr 1
        simp only [Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring
      rw [hconj, ← congrFun (SchwartzMap.fourier_coe w) (p.1 + p.2), hw _ hsumAB, map_zero]
    rw [integral_mul_const, hfw, zero_mul]
    rfl
  · rw [not_and_or] at hmem
    rcases hmem with h1 | h2
    · simp [hp1 h1]
    · simp [hp2 h2]

/-- Band-limited almost-orthogonality: if `uₖ` have Fourier supports `Bₖ` that are pairwise
disjoint for `|k - k'| ≥ D`, then
`‖∑ k ∈ s, u k‖² ≤ (2 * D) * ∑ k ∈ s, ‖u k‖²`. -/
public theorem norm_sum_sq_le_of_disjoint_fourier_support {n : ℕ} {D : ℕ}
    (s : Finset ℕ) (u : ℕ → Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    (B : ℕ → Set (CoordinateSpace n))
    (hsupp : ∀ k ∈ s, ∀ᵐ ζ, ζ ∉ B k →
      (𝓕 (u k) : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0)
    (hdisj : ∀ k ∈ s, ∀ k' ∈ s,
      D ≤ Int.natAbs ((k : ℤ) - (k' : ℤ)) → Disjoint (B k) (B k')) :
    ‖∑ k ∈ s, u k‖ ^ 2 ≤ (2 * D : ℝ) * ∑ k ∈ s, ‖u k‖ ^ 2 := by
  have horth : ∀ k ∈ s, ∀ k' ∈ s, D ≤ Int.natAbs ((k : ℤ) - (k' : ℤ)) →
      inner ℂ (u k) (u k') = 0 := by
    intro k hk k' hk' hdist
    rw [← Lp.inner_fourier_eq, L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hsupp k hk, hsupp k' hk'] with ζ h1 h2
    by_cases hζ : ζ ∈ B k
    · have hnot : ζ ∉ B k' := Set.disjoint_left.1 (hdisj k hk k' hk' hdist) hζ
      simp [h2 hnot]
    · simp [h1 hζ]
  have hexp : ‖∑ k ∈ s, u k‖ ^ 2 =
      ∑ k ∈ s, ∑ k' ∈ s, RCLike.re (inner ℂ (u k) (u k')) := by
    rw [← Complex.ofReal_inj]
    have h : (‖∑ k ∈ s, u k‖ : ℂ) ^ 2 =
        inner ℂ (∑ k ∈ s, u k) (∑ k ∈ s, u k) := by
      have h' := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ k ∈ s, u k)
      exact h'.symm
    push_cast
    rw [h, sum_inner]
    simp_rw [inner_sum]
    have hre : ∀ (z : ℂ), (RCLike.re z : ℂ) = (z + starRingEnd ℂ z) / 2 := fun z ↦ by
      rw [Complex.add_conj]
      change (z.re : ℂ) = (↑(2 * z.re) : ℂ) / 2
      push_cast
      ring
    have hsym : ∑ k ∈ s, ∑ k' ∈ s, inner ℂ (u k) (u k') =
        ∑ k ∈ s, ∑ k' ∈ s, starRingEnd ℂ (inner ℂ (u k) (u k')) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [inner_conj_symm]
    simp_rw [hre, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [← hsym]
    ring
  rw [hexp]
  have hbound : ∑ k ∈ s, ∑ k' ∈ s, RCLike.re (inner ℂ (u k) (u k')) ≤
      ∑ k ∈ s, ∑ k' ∈ s.filter (fun (k' : ℕ) ↦ Int.natAbs ((k : ℤ) - (k' : ℤ)) < D),
        (‖u k‖ ^ 2 + ‖u k'‖ ^ 2) / 2 := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not s
      (fun (k' : ℕ) ↦ Int.natAbs ((k : ℤ) - (k' : ℤ)) < D)]
    have hfar : ∑ k' ∈ s.filter (fun (k' : ℕ) ↦ ¬ Int.natAbs ((k : ℤ) - (k' : ℤ)) < D),
        RCLike.re (inner ℂ (u k) (u k')) = 0 :=
      Finset.sum_eq_zero fun k' hk' ↦ by
        rw [Finset.mem_filter] at hk'
        rw [horth k hk k' hk'.1 (not_lt.1 hk'.2), map_zero]
    rw [hfar, add_zero]
    refine Finset.sum_le_sum fun k' _ ↦ ?_
    have hcs : RCLike.re (inner ℂ (u k) (u k')) ≤ ‖u k‖ * ‖u k'‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    nlinarith [sq_nonneg (‖u k‖ - ‖u k'‖)]
  refine hbound.trans ?_
  have hcard : ∀ k : ℕ,
      ((s.filter (fun (k' : ℕ) ↦ Int.natAbs ((k : ℤ) - (k' : ℤ)) < D)).card : ℝ) ≤
        2 * D := fun k ↦ by
    have hsub : s.filter (fun (k' : ℕ) ↦ Int.natAbs ((k : ℤ) - (k' : ℤ)) < D) ⊆
        Finset.Ico (k + 1 - D) (k + D) := by
      intro k' hk'
      rw [Finset.mem_filter] at hk'
      rw [Finset.mem_Ico]
      have hd := hk'.2
      omega
    exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
  have hsplit : ∑ k ∈ s,
        ∑ k' ∈ s.filter (fun (k' : ℕ) ↦ Int.natAbs ((k : ℤ) - (k' : ℤ)) < D),
          (‖u k‖ ^ 2 + ‖u k'‖ ^ 2) / 2 =
      ∑ k ∈ s,
        ((s.filter (fun (k' : ℕ) ↦ Int.natAbs ((k : ℤ) - (k' : ℤ)) < D)).card : ℝ) *
          ‖u k‖ ^ 2 := by
    simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hswap : ∑ k ∈ s,
          ∑ k' ∈ s.filter (fun (k' : ℕ) ↦ Int.natAbs ((k : ℤ) - (k' : ℤ)) < D),
            ‖u k'‖ ^ 2 / 2 =
        ∑ k' ∈ s,
          ((s.filter (fun (k : ℕ) ↦ Int.natAbs ((k' : ℤ) - (k : ℤ)) < D)).card : ℝ) *
            (‖u k'‖ ^ 2 / 2) := by
      have h1 : ∀ k,
          ∑ k' ∈ s.filter (fun (k' : ℕ) ↦ Int.natAbs ((k : ℤ) - (k' : ℤ)) < D),
            ‖u k'‖ ^ 2 / 2 =
          ∑ k' ∈ s, if Int.natAbs ((k : ℤ) - (k' : ℤ)) < D then ‖u k'‖ ^ 2 / 2 else 0 :=
        fun k ↦ Finset.sum_filter _ _
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      have h2 : ∑ k ∈ s,
            (if Int.natAbs ((k : ℤ) - (k' : ℤ)) < D then ‖u k'‖ ^ 2 / 2 else 0) =
          ∑ k ∈ s.filter (fun (k : ℕ) ↦ Int.natAbs ((k' : ℤ) - (k : ℤ)) < D),
            ‖u k'‖ ^ 2 / 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcomm : Int.natAbs ((k : ℤ) - (k' : ℤ)) = Int.natAbs ((k' : ℤ) - (k : ℤ)) := by
          rw [← Int.natAbs_neg, neg_sub]
        rw [hcomm]
      rw [h2, Finset.sum_const, nsmul_eq_mul]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hcard k) (sq_nonneg _)

end PaperLib.Analysis.PseudodifferentialHyperbolic
