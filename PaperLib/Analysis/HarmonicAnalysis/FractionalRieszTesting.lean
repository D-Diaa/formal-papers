/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import PaperLib.Analysis.HarmonicAnalysis.DyadicLattice.Basic
public import PaperLib.Analysis.HarmonicAnalysis.QuasicubeMuckenhoupt

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Fractional Riesz Kernels, Truncated Singular Integrals, Sawyer Testing, and Strong Energy

This module develops the real-variable operator, testing, variance, and strong-energy framework for
two-weight $T1$ theorems on `EuclideanSpace ℝ (Fin n)` under standard Lean axioms:

1. **Smooth radial and tangent-line kernel truncations** (`MeasureTheory.IsSmoothCutoffProfile`,
   `MeasureTheory.canonicalSmoothCutoff`, `MeasureTheory.smoothWindow`,
   `MeasureTheory.sourceRadialCutoff`, `MeasureTheory.targetRadialCutoff`,
   `MeasureTheory.tangentLineProfile`, `MeasureTheory.tangentLineMultiplier`).
2. **Uniformly truncated integral operators and Sawyer testing constants**
   (`MeasureTheory.truncatedKernelOp`, `MeasureTheory.formalAdjointKernel`,
   `MeasureTheory.eOpNormL2`, `MeasureTheory.uniformTruncatedOpNorm`,
   `MeasureTheory.forwardTestingConst`, `MeasureTheory.dualTestingConst`,
   `MeasureTheory.forwardTestingConst_le_uniformTruncatedOpNorm`).
3. **Euclidean and conformal fractional Riesz kernels** (`MeasureTheory.fractionalRieszConst`,
   `MeasureTheory.fractionalRieszVecKernel`, `MeasureTheory.fractionalRieszScalarKernel`,
   `MeasureTheory.conformalRieszVecKernel`, `MeasureTheory.conformalRieszScalarKernel`), proving
   positivity of `c_{α,n}`, the three-dimensional Biot–Savart value `c_{1,3} = (4π)⁻¹`,
   antisymmetry, and covariance under affine orthogonal motions `x ↦ a + U x`.
4. **Weighted coordinate variance and strong energy constants**
   (`MeasureTheory.meanZeroIndicator`, `MeasureTheory.weightedCoordVariance`,
   `MeasureTheory.qEdist`, `MeasureTheory.IsDeepSubcube`, `MeasureTheory.maxDeepSubcubes`,
   `MeasureTheory.altDyadicCubes`, `MeasureTheory.refinedMaxDeepSubcubes`,
   `MeasureTheory.strongEnergySq`, `MeasureTheory.strongEnergyConst`,
   `MeasureTheory.dualStrongEnergyConst`).

## Main definitions

* `MeasureTheory.IsSmoothCutoffProfile`, `MeasureTheory.canonicalSmoothCutoff`,
  `MeasureTheory.smoothWindow`, `MeasureTheory.sourceRadialCutoff`,
  `MeasureTheory.targetRadialCutoff`, `MeasureTheory.tangentLineProfile`,
  `MeasureTheory.tangentLineMultiplier`: smooth radial and piecewise-$C^1$ tangent-line
  truncation multipliers.
* `MeasureTheory.truncatedKernelOp`, `MeasureTheory.formalAdjointKernel`,
  `MeasureTheory.eOpNormL2`, `MeasureTheory.uniformTruncatedOpNorm`,
  `MeasureTheory.forwardTestingConst`, `MeasureTheory.dualTestingConst`: truncated singular
  integral operators, uniform $L^2(\mu) \to L^2(\nu)$ operator norms, and Sawyer testing constants.
* `MeasureTheory.fractionalRieszConst`, `MeasureTheory.fractionalRieszVecKernel`,
  `MeasureTheory.fractionalRieszScalarKernel`, `MeasureTheory.conformalRieszVecKernel`,
  `MeasureTheory.conformalRieszScalarKernel`: Euclidean and conformal fractional Riesz kernels.
* `MeasureTheory.meanZeroIndicator`, `MeasureTheory.weightedCoordVariance`,
  `MeasureTheory.qEdist`, `MeasureTheory.IsDeepSubcube`, `MeasureTheory.maxDeepSubcubes`,
  `MeasureTheory.altDyadicCubes`, `MeasureTheory.refinedMaxDeepSubcubes`,
  `MeasureTheory.strongEnergySq`, `MeasureTheory.strongEnergyConst`,
  `MeasureTheory.dualStrongEnergyConst`: weighted coordinate variance and strong energy constants
  over dyadic lattices.

## Main results

* `MeasureTheory.isSmoothCutoffProfile_canonicalSmoothCutoff`: existence of a canonical smooth
  radial cutoff profile.
* `MeasureTheory.tangentLineMultiplier_eq_one_of_mem_Icc`,
  `MeasureTheory.tangentLineMultiplier_eq_zero_of_ge`: annulus unit-value and outer support
  vanishing of tangent-line truncation multipliers.
* `MeasureTheory.forwardTestingConst_le_uniformTruncatedOpNorm`: necessity of forward Sawyer
  testing from uniform $L^2$ boundedness.
* `MeasureTheory.fractionalRieszConst_pos`, `MeasureTheory.fractionalRieszConst_one_three`,
  `MeasureTheory.fractionalRieszVecKernel_swap`,
  `MeasureTheory.fractionalRieszVecKernel_rigidMotion`: positivity, three-dimensional Biot–Savart
  normalization, antisymmetry, and orthogonal-motion covariance of fractional Riesz kernels.
* `MeasureTheory.qEdist_pullback`: pullback invariance of preimage infimal distance.

## References

* J. Heinonen, *Lectures on Analysis on Metric Spaces*, Springer, 2001,
  doi:10.1007/978-1-4613-0131-8.
* D. V. Cruz-Uribe, J. M. Martell, and C. Pérez, *Weights, Extrapolation and the Theory of Rubio
  de Francia*, Springer, 2011, doi:10.1007/978-3-0348-0072-3.
* E. T. Sawyer, *A characterization of a two-weight norm inequality for maximal operators*, Studia
  Math. 75 (1982), doi:10.4064/sm-75-1-1-11.
* B. Muckenhoupt, *Weighted norm inequalities for the Hardy maximal function*, Trans. Amer. Math.
  Soc. 165 (1972), doi:10.1090/s0002-9947-1972-0293384-6.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*, Colloq. Math.
  126 (2012), doi:10.4064/cm126-1-1.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Smooth Radial and Tangent-Line Truncation Multipliers -/

/-- A function `η₀ : ℝ → ℝ` is a **smooth radial cutoff profile** if `η₀ ∈ C^∞(ℝ)`,
`0 ≤ η₀ ≤ 1` everywhere, `η₀ = 0` on `[0, 1/2]`, and `η₀ = 1` on `[1, ∞)`. -/
@[expose]
def IsSmoothCutoffProfile (η₀ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) η₀ ∧ (∀ t, 0 ≤ η₀ t ∧ η₀ t ≤ 1) ∧
    (∀ t ∈ Icc (0 : ℝ) (1 / 2), η₀ t = 0) ∧ (∀ t ∈ Ici (1 : ℝ), η₀ t = 1)

/-- Definitional expansion of `IsSmoothCutoffProfile`. -/
theorem isSmoothCutoffProfile_def (η₀ : ℝ → ℝ) :
    IsSmoothCutoffProfile η₀ =
      (ContDiff ℝ (⊤ : ℕ∞) η₀ ∧ (∀ t, 0 ≤ η₀ t ∧ η₀ t ≤ 1) ∧
        (∀ t ∈ Icc (0 : ℝ) (1 / 2), η₀ t = 0) ∧ (∀ t ∈ Ici (1 : ℝ), η₀ t = 1)) :=
  rfl

/-- Logical characterization of `IsSmoothCutoffProfile`. -/
@[simp, grind =]
theorem isSmoothCutoffProfile_iff {η₀ : ℝ → ℝ} :
    IsSmoothCutoffProfile η₀ ↔
      ContDiff ℝ (⊤ : ℕ∞) η₀ ∧ (∀ t, 0 ≤ η₀ t ∧ η₀ t ≤ 1) ∧
        (∀ t ∈ Icc (0 : ℝ) (1 / 2), η₀ t = 0) ∧ (∀ t ∈ Ici (1 : ℝ), η₀ t = 1) :=
  Iff.rfl

/-- Canonical smooth cutoff profile `η₀(t) = Real.smoothTransition (2 * t - 1)`. -/
@[expose]
def canonicalSmoothCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t - 1)

/-- Definitional expansion of `canonicalSmoothCutoff`. -/
theorem canonicalSmoothCutoff_def (t : ℝ) :
    canonicalSmoothCutoff t = Real.smoothTransition (2 * t - 1) :=
  rfl

/-- `canonicalSmoothCutoff` satisfies `IsSmoothCutoffProfile`. -/
theorem isSmoothCutoffProfile_canonicalSmoothCutoff :
    IsSmoothCutoffProfile canonicalSmoothCutoff := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  · intro t
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro t ht
    exact Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])
  · intro t ht
    have h1 : 1 ≤ 2 * t - 1 := by linarith [mem_Ici.mp ht]
    exact Real.smoothTransition.one_of_one_le h1

/-- Two-sided smooth annular window `τ_{ε,R}(t) = η₀(t / ε) * η₀(R / t)` (`0` for `t ≤ 0`). -/
@[expose]
def smoothWindow (η₀ : ℝ → ℝ) (ε R t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else η₀ (t / ε) * η₀ (R / t)

/-- Definitional expansion of `smoothWindow`. -/
theorem smoothWindow_def (η₀ : ℝ → ℝ) (ε R t : ℝ) :
    smoothWindow η₀ ε R t = if t ≤ 0 then 0 else η₀ (t / ε) * η₀ (R / t) :=
  rfl

@[simp]
theorem smoothWindow_zero (η₀ : ℝ → ℝ) (ε R : ℝ) : smoothWindow η₀ ε R 0 = 0 := by
  simp [smoothWindow]

/-- Source-radial cutoff `s_{ε,R}(x, y) = τ_{ε,R}(dist x y)` (`0` on `x = y`). -/
@[expose]
def sourceRadialCutoff {X : Type*} [PseudoMetricSpace X] (η₀ : ℝ → ℝ) (ε R : ℝ) (x y : X) : ℝ :=
  smoothWindow η₀ ε R (dist x y)

/-- Definitional expansion of `sourceRadialCutoff`. -/
theorem sourceRadialCutoff_def {X : Type*} [PseudoMetricSpace X]
    (η₀ : ℝ → ℝ) (ε R : ℝ) (x y : X) :
    sourceRadialCutoff η₀ ε R x y = smoothWindow η₀ ε R (dist x y) :=
  rfl

/-- Pulled-back target-radial cutoff `q_{ε,R}(x, y) = τ_{ε,R}(dist (Ψ y) (Ψ x))`
(`0` on `x = y`). -/
@[expose]
def targetRadialCutoff {X Y : Type*} [PseudoMetricSpace Y] (η₀ : ℝ → ℝ) (Ψ : X → Y) (ε R : ℝ)
    (x y : X) : ℝ :=
  smoothWindow η₀ ε R (dist (Ψ y) (Ψ x))

/-- Definitional expansion of `targetRadialCutoff`. -/
theorem targetRadialCutoff_def {X Y : Type*} [PseudoMetricSpace Y]
    (η₀ : ℝ → ℝ) (Ψ : X → Y) (ε R : ℝ) (x y : X) :
    targetRadialCutoff η₀ Ψ ε R x y = smoothWindow η₀ ε R (dist (Ψ y) (Ψ x)) :=
  rfl

/-- Piecewise-$C^1$ **tangent-line radial truncation profile** `ρ_{ε,R}^d(r)` matching `r^{-d}`
together with its first derivative at `r = ε` and `r = R`, and vanishing for `r ≥ (1 + d⁻¹) R`. -/
@[expose]
def tangentLineProfile (d ε R r : ℝ) : ℝ :=
  if r ≤ 0 then 0
  else if r < ε then ε ^ (-d) * (1 + d - d * r / ε)
  else if r ≤ R then r ^ (-d)
  else if r < (1 + d⁻¹) * R then R ^ (-d) * (1 + d - d * r / R)
  else 0

/-- Definitional expansion of `tangentLineProfile`. -/
theorem tangentLineProfile_def (d ε R r : ℝ) :
    tangentLineProfile d ε R r =
      if r ≤ 0 then 0
      else if r < ε then ε ^ (-d) * (1 + d - d * r / ε)
      else if r ≤ R then r ^ (-d)
      else if r < (1 + d⁻¹) * R then R ^ (-d) * (1 + d - d * r / R)
      else 0 :=
  rfl

/-- Dimensionless **tangent-line truncation multiplier** `t_{ε,R}(x, y) = dist(x, y)^d ρ_{ε,R}^d`
vanishing whenever `dist x y ≤ 0` (in particular on the diagonal `x = y`). -/
@[expose]
def tangentLineMultiplier {X : Type*} [PseudoMetricSpace X] (d ε R : ℝ) (x y : X) : ℝ :=
  if dist x y ≤ 0 then 0 else dist x y ^ d * tangentLineProfile d ε R (dist x y)

/-- Definitional expansion of `tangentLineMultiplier`. -/
theorem tangentLineMultiplier_def {X : Type*} [PseudoMetricSpace X]
    (d ε R : ℝ) (x y : X) :
    tangentLineMultiplier d ε R x y =
      if dist x y ≤ 0 then 0 else dist x y ^ d * tangentLineProfile d ε R (dist x y) :=
  rfl

@[simp]
theorem tangentLineMultiplier_self {X : Type*} [PseudoMetricSpace X] (d ε R : ℝ) (x : X) :
    tangentLineMultiplier d ε R x x = 0 := by
  simp [tangentLineMultiplier]

/-- Symmetry of `tangentLineMultiplier` in `(x, y)`. -/
theorem tangentLineMultiplier_symm {X : Type*} [PseudoMetricSpace X] (d ε R : ℝ) (x y : X) :
    tangentLineMultiplier d ε R x y = tangentLineMultiplier d ε R y x := by
  simp only [tangentLineMultiplier, dist_comm]

/-- On the un-truncated annulus `ε ≤ dist x y ≤ R` (`0 < ε`),
`tangentLineMultiplier d ε R x y = 1`. -/
theorem tangentLineMultiplier_eq_one_of_mem_Icc {X : Type*} [PseudoMetricSpace X]
    (d : ℝ) {ε R : ℝ} (hε : 0 < ε) {x y : X}
    (hlo : ε ≤ dist x y) (hhi : dist x y ≤ R) :
    tangentLineMultiplier d ε R x y = 1 := by
  have hr_pos : 0 < dist x y := lt_of_lt_of_le hε hlo
  rw [tangentLineMultiplier_def, ite_eq_right (not_le_of_gt hr_pos), tangentLineProfile_def,
    ite_eq_right (not_le_of_gt hr_pos), ite_eq_right (not_lt.mpr hlo), ite_eq_left hhi,
    ← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero]

/-- Outside the outer support radius `(1 + d⁻¹) * R ≤ dist x y` (`0 < ε < R`, `0 < d`),
`tangentLineMultiplier d ε R x y = 0`. -/
theorem tangentLineMultiplier_eq_zero_of_ge {X : Type*} [PseudoMetricSpace X]
    {d ε R : ℝ} (hd : 0 < d) (hε : 0 < ε) (hεR : ε < R) {x y : X}
    (hfar : (1 + d⁻¹) * R ≤ dist x y) :
    tangentLineMultiplier d ε R x y = 0 := by
  have hR_pos : 0 < R := lt_trans hε hεR
  have hgt_R : R < (1 + d⁻¹) * R := by
    have hd_inv : 0 < d⁻¹ := inv_pos.mpr hd
    nlinarith
  have hr_gt_R : R < dist x y := lt_of_lt_of_le hgt_R hfar
  have hr_pos : 0 < dist x y := lt_trans hR_pos hr_gt_R
  have hr_ge_ε : ε ≤ dist x y := (lt_trans hεR hr_gt_R).le
  rw [tangentLineMultiplier_def, ite_eq_right (not_le_of_gt hr_pos), tangentLineProfile_def,
    ite_eq_right (not_le_of_gt hr_pos), ite_eq_right (not_lt.mpr hr_ge_ε),
    ite_eq_right (not_le_of_gt hr_gt_R), ite_eq_right (not_lt.mpr hfar), mul_zero]

/-! ### 2. Truncated Kernel Operators, Uniform $L^2$ Norms, and Sawyer Testing -/

/-- Truncated off-diagonal Bochner integral operator
`(T_{ε,R,μ}^{K,m} f)(x) = ∫_{y ≠ x} m_{ε,R}(x, y) f(y) K(x, y) dμ(y)`. -/
@[expose]
def truncatedKernelOp {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ → ℝ → X → X → ℝ) (K : X → X → E) (ε R : ℝ) (μ : Measure X) (f : X → ℝ) (x : X) : E :=
  ∫ y, ({z : X | z ≠ x}.indicator fun z ↦ (m ε R x z * f z) • K x z) y ∂μ

/-- Definitional expansion of `truncatedKernelOp`. -/
theorem truncatedKernelOp_def {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ → ℝ → X → X → ℝ) (K : X → X → E) (ε R : ℝ) (μ : Measure X) (f : X → ℝ) (x : X) :
    truncatedKernelOp m K ε R μ f x =
      ∫ y, ({z : X | z ≠ x}.indicator fun z ↦ (m ε R x z * f z) • K x z) y ∂μ :=
  rfl

/-- Formal transpose kernel `K^*(x, y) = K(y, x)` for real scalar or vector kernels. -/
@[expose]
def formalAdjointKernel {X E : Type*} (K : X → X → E) (x y : X) : E :=
  K y x

/-- Definitional expansion of `formalAdjointKernel`. -/
theorem formalAdjointKernel_def {X E : Type*} (K : X → X → E) (x y : X) :
    formalAdjointKernel K x y = K y x :=
  rfl

@[simp]
theorem formalAdjointKernel_apply {X E : Type*} (K : X → X → E) (x y : X) :
    formalAdjointKernel K x y = K y x :=
  rfl

/-- Extended-nonnegative $L^2(\mu) \to L^2(\nu)$ operator norm
`⨆_{f ∈ L^2(μ)} ‖T f‖_{L^2(ν)} / ‖f‖_{L^2(μ)}` in `ℝ≥0∞`. -/
@[expose]
def eOpNormL2 {X E₁ E₂ : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (μ ν : Measure X) (T : (X → E₁) → (X → E₂)) : ℝ≥0∞ :=
  ⨆ (f : X → E₁) (_ : MemLp f 2 μ), eLpNorm (T f) 2 ν / eLpNorm f 2 μ

/-- Definitional expansion of `eOpNormL2`. -/
theorem eOpNormL2_def {X E₁ E₂ : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (μ ν : Measure X) (T : (X → E₁) → (X → E₂)) :
    eOpNormL2 μ ν T = ⨆ (f : X → E₁) (_ : MemLp f 2 μ), eLpNorm (T f) 2 ν / eLpNorm f 2 μ :=
  rfl

/-- Uniformly truncated $L^2(\mu) \to L^2(\nu)$ operator norm
`𝔑_K^m(μ, ν) = ⨆_{0 < ε < R} ‖T_{ε,R,μ}^{K,m}‖_{L^2(μ) → L^2(ν)}`. -/
@[expose]
def uniformTruncatedOpNorm {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ → ℝ → X → X → ℝ) (K : X → X → E) (μ ν : Measure X) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (R : ℝ) (_ : 0 < ε) (_ : ε < R), eOpNormL2 μ ν (truncatedKernelOp m K ε R μ)

/-- Definitional expansion of `uniformTruncatedOpNorm`. -/
theorem uniformTruncatedOpNorm_def {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ → ℝ → X → X → ℝ) (K : X → X → E) (μ ν : Measure X) :
    uniformTruncatedOpNorm m K μ ν =
      ⨆ (ε : ℝ) (R : ℝ) (_ : 0 < ε) (_ : ε < R),
        eOpNormL2 μ ν (truncatedKernelOp m K ε R μ) :=
  rfl

/-- Forward Sawyer **testing constant** over a family `ℱ` of sets:
`𝔗_{K,ℱ}^m(μ, ν) =`
`⨆_{Q ∈ ℱ, 0 < μ(Q) < ∞, 0 < ε < R} ‖1_Q T_{ε,R,μ}^{K,m} 1_Q‖_{L^2(ν)} / μ(Q)^{1/2}`. -/
@[expose]
def forwardTestingConst {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ → ℝ → X → X → ℝ) (K : X → X → E) (ℱ : Set (Set X)) (μ ν : Measure X) : ℝ≥0∞ :=
  ⨆ (Q ∈ ℱ) (_ : 0 < μ Q) (_ : μ Q < ⊤) (ε : ℝ) (R : ℝ) (_ : 0 < ε) (_ : ε < R),
    eLpNorm (Q.indicator (truncatedKernelOp m K ε R μ (Q.indicator fun _ ↦ (1 : ℝ)))) 2 ν /
      μ Q ^ ((1 : ℝ) / 2)

/-- Definitional expansion of `forwardTestingConst`. -/
theorem forwardTestingConst_def {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ → ℝ → X → X → ℝ) (K : X → X → E) (ℱ : Set (Set X)) (μ ν : Measure X) :
    forwardTestingConst m K ℱ μ ν =
      ⨆ (Q ∈ ℱ) (_ : 0 < μ Q) (_ : μ Q < ⊤) (ε : ℝ) (R : ℝ) (_ : 0 < ε) (_ : ε < R),
        eLpNorm (Q.indicator (truncatedKernelOp m K ε R μ (Q.indicator fun _ ↦ (1 : ℝ)))) 2 ν /
          μ Q ^ ((1 : ℝ) / 2) :=
  rfl

/-- Dual Sawyer **testing constant** over `ℱ`:
`𝔗_{K,ℱ}^{m,dual}(μ, ν) = 𝔗_{K^*,ℱ}^m(ν, μ)`. -/
@[expose]
def dualTestingConst {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ → ℝ → X → X → ℝ) (K : X → X → E) (ℱ : Set (Set X)) (μ ν : Measure X) : ℝ≥0∞ :=
  forwardTestingConst m (formalAdjointKernel K) ℱ ν μ

/-- Definitional expansion of `dualTestingConst`. -/
theorem dualTestingConst_def {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ → ℝ → X → X → ℝ) (K : X → X → E) (ℱ : Set (Set X)) (μ ν : Measure X) :
    dualTestingConst m K ℱ μ ν = forwardTestingConst m (formalAdjointKernel K) ℱ ν μ :=
  rfl

/-- **Necessity of Forward Testing**: for any family `ℱ` of measurable sets, the forward testing
constant is bounded by the uniform $L^2(\mu) \to L^2(\nu)$ operator norm. -/
theorem forwardTestingConst_le_uniformTruncatedOpNorm {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ → ℝ → X → X → ℝ) (K : X → X → E) {ℱ : Set (Set X)}
    (hℱ : ∀ Q ∈ ℱ, MeasurableSet Q) (μ ν : Measure X) :
    forwardTestingConst m K ℱ μ ν ≤ uniformTruncatedOpNorm m K μ ν := by
  rw [forwardTestingConst_def]
  refine iSup₂_le fun Q hQ ↦ iSup₂_le fun _hQ0 hQfin ↦ iSup₂_le fun ε R ↦
    iSup₂_le fun hε hεR ↦ ?_
  have hQ_meas : MeasurableSet Q := hℱ Q hQ
  let f : X → ℝ := Q.indicator fun _ ↦ (1 : ℝ)
  have hf_mem : MemLp f 2 μ :=
    memLp_indicator_const 2 hQ_meas.nullMeasurableSet (1 : ℝ) (Or.inr hQfin.ne)
  have hf_norm : eLpNorm f 2 μ = μ Q ^ ((1 : ℝ) / 2) := by
    rw [eLpNorm_indicator_const hQ_meas.nullMeasurableSet (by norm_num) (by norm_num)]
    simp [one_div]
  have hind_le :
      eLpNorm (Q.indicator (truncatedKernelOp m K ε R μ f)) 2 ν ≤
        eLpNorm (truncatedKernelOp m K ε R μ f) 2 ν :=
    eLpNorm_indicator_le _ hQ_meas.nullMeasurableSet
  calc
    eLpNorm (Q.indicator (truncatedKernelOp m K ε R μ f)) 2 ν / μ Q ^ ((1 : ℝ) / 2)
      ≤ eLpNorm (truncatedKernelOp m K ε R μ f) 2 ν / eLpNorm f 2 μ := by
        rw [hf_norm]; gcongr
    _ ≤ eOpNormL2 μ ν (truncatedKernelOp m K ε R μ) :=
        le_iSup₂ (f := fun g (_ : MemLp g 2 μ) ↦
          eLpNorm (truncatedKernelOp m K ε R μ g) 2 ν / eLpNorm g 2 μ) f hf_mem
    _ ≤ uniformTruncatedOpNorm m K μ ν := by
        rw [uniformTruncatedOpNorm_def]
        exact le_iSup₂_of_le ε R (le_iSup₂_of_le hε hεR le_rfl)

/-! ### 3. Euclidean and Conformal Fractional Riesz Kernels -/

/-- Classical Fourier-normalized **fractional Riesz constant**
`c_{α,n} = Γ((n + 1 - α) / 2) / (π^{n/2} 2^α Γ((α + 1) / 2))`. -/
@[expose]
def fractionalRieszConst (n : ℕ) (α : ℝ) : ℝ :=
  Real.Gamma (((n : ℝ) + 1 - α) / 2) /
    (Real.pi ^ ((n : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma ((α + 1) / 2))

/-- Definitional expansion of `fractionalRieszConst`. -/
theorem fractionalRieszConst_def (n : ℕ) (α : ℝ) :
    fractionalRieszConst n α =
      Real.Gamma (((n : ℝ) + 1 - α) / 2) /
        (Real.pi ^ ((n : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma ((α + 1) / 2)) :=
  rfl

/-- For every `0 ≤ α < n`, `fractionalRieszConst n α > 0`. -/
theorem fractionalRieszConst_pos {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hαn : α < n) :
    0 < fractionalRieszConst n α := by
  rw [fractionalRieszConst_def]
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.rpow_pos_of_pos two_pos _))
      (Real.Gamma_pos_of_pos (by linarith)))

/-- Three-dimensional `1`-fractional Riesz / Biot–Savart constant evaluation:
`fractionalRieszConst 3 1 = (4 * Real.pi)⁻¹`. -/
theorem fractionalRieszConst_one_three :
    fractionalRieszConst 3 1 = (4 * Real.pi)⁻¹ := by
  rw [fractionalRieszConst_def]
  have hnum : (((3 : ℕ) : ℝ) + 1 - 1) / 2 = 1 / 2 + 1 := by norm_num
  have hden : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  have hpi_pow : Real.pi ^ (((3 : ℕ) : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show (((3 : ℕ) : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hnum, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, hden, Real.Gamma_one,
    hpi_pow, Real.rpow_one]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi_ne, hsqrt_ne]
  ring

/-- Euclidean **$\alpha$-fractional Riesz vector kernel**
`𝐊^{α,n}(x, y) = c_{α,n} (y - x) / ‖y - x‖^{n + 1 - α}` (`0` on `x = y`). -/
@[expose]
def fractionalRieszVecKernel (n : ℕ) (α : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (fractionalRieszConst n α / ‖y - x‖ ^ ((n : ℝ) + 1 - α)) • (y - x)

/-- Definitional expansion of `fractionalRieszVecKernel`. -/
theorem fractionalRieszVecKernel_def (n : ℕ) (α : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    fractionalRieszVecKernel n α x y =
      (fractionalRieszConst n α / ‖y - x‖ ^ ((n : ℝ) + 1 - α)) • (y - x) :=
  rfl

/-- Scalar `j`-th component `K_j^{α,n}(x, y)` of the fractional Riesz vector kernel. -/
@[expose]
def fractionalRieszScalarKernel (n : ℕ) (α : ℝ) (j : Fin n)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (fractionalRieszVecKernel n α x y).ofLp j

/-- Definitional expansion of `fractionalRieszScalarKernel`. -/
theorem fractionalRieszScalarKernel_def (n : ℕ) (α : ℝ) (j : Fin n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    fractionalRieszScalarKernel n α j x y = (fractionalRieszVecKernel n α x y).ofLp j :=
  rfl

/-- **Conformal $\alpha$-fractional Riesz vector kernel**
`𝐊_Ψ^{α,n}(x, y) = c_{α,n} (y - x) / ‖Ψ(y) - Ψ(x)‖^{n + 1 - α}` associated to `Ψ : ℝⁿ → ℝⁿ`. -/
@[expose]
def conformalRieszVecKernel (n : ℕ) (α : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (fractionalRieszConst n α / ‖Ψ y - Ψ x‖ ^ ((n : ℝ) + 1 - α)) • (y - x)

/-- Definitional expansion of `conformalRieszVecKernel`. -/
theorem conformalRieszVecKernel_def (n : ℕ) (α : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    conformalRieszVecKernel n α Ψ x y =
      (fractionalRieszConst n α / ‖Ψ y - Ψ x‖ ^ ((n : ℝ) + 1 - α)) • (y - x) :=
  rfl

/-- Scalar `j`-th component `K_{Ψ,j}^{α,n}(x, y)` of the conformal fractional Riesz kernel. -/
@[expose]
def conformalRieszScalarKernel (n : ℕ) (α : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (conformalRieszVecKernel n α Ψ x y).ofLp j

/-- Definitional expansion of `conformalRieszScalarKernel`. -/
theorem conformalRieszScalarKernel_def (n : ℕ) (α : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    conformalRieszScalarKernel n α Ψ j x y = (conformalRieszVecKernel n α Ψ x y).ofLp j :=
  rfl

@[simp]
theorem conformalRieszVecKernel_id (n : ℕ) (α : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    conformalRieszVecKernel n α id x y = fractionalRieszVecKernel n α x y :=
  rfl

/-- Antisymmetry of `conformalRieszVecKernel`: `𝐊_Ψ^{α,n}(y, x) = -𝐊_Ψ^{α,n}(x, y)`. -/
theorem conformalRieszVecKernel_swap (n : ℕ) (α : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    conformalRieszVecKernel n α Ψ y x = -conformalRieszVecKernel n α Ψ x y := by
  rw [conformalRieszVecKernel_def, conformalRieszVecKernel_def, norm_sub_rev (Ψ x) (Ψ y),
    ← smul_neg, neg_sub]

/-- Antisymmetry of `fractionalRieszVecKernel`: `𝐊^{α,n}(y, x) = -𝐊^{α,n}(x, y)`. -/
theorem fractionalRieszVecKernel_swap (n : ℕ) (α : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    fractionalRieszVecKernel n α y x = -fractionalRieszVecKernel n α x y :=
  conformalRieszVecKernel_swap n α id x y

/-- Orthogonal-motion covariance of `fractionalRieszVecKernel`: for `ρ(x) = a + U x` (`U ∈ O(n)`),
`𝐊^{α,n}(ρ x, ρ y) = U (𝐊^{α,n}(x, y))`. -/
theorem fractionalRieszVecKernel_rigidMotion (n : ℕ) (α : ℝ)
    (a : EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    fractionalRieszVecKernel n α (a + U x) (a + U y) =
      U (fractionalRieszVecKernel n α x y) := by
  have hdiff : (a + U y) - (a + U x) = U (y - x) := by
    rw [add_sub_add_left_eq_sub, ← U.map_sub]
  rw [fractionalRieszVecKernel_def, fractionalRieszVecKernel_def, hdiff, U.norm_map, map_smul]

/-! ### 4. Weighted Coordinate Variance and Strong Energy Constants -/

/-- Mean-zero coordinate indicator `(P_J^μ 𝐱)(x) = 1_J(x) • (x - ⨍_{z ∈ J} z dμ)` on `J`. -/
@[expose]
def meanZeroIndicator {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure E) (J : Set E) (x : E) : E :=
  J.indicator (fun y ↦ y - ⨍ z in J, z ∂μ) x

/-- Definitional expansion of `meanZeroIndicator`. -/
theorem meanZeroIndicator_def {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure E) (J : Set E) (x : E) :
    meanZeroIndicator μ J x = J.indicator (fun y ↦ y - ⨍ z in J, z ∂μ) x :=
  rfl

/-- Extended-nonnegative **weighted coordinate variance**
`‖P_J^μ 𝐱‖_{L^2(μ)}^2 = ∫⁻_{x ∈ J} ‖x - m_J^μ‖^2 dμ(x)` in `ℝ≥0∞`. -/
@[expose]
def weightedCoordVariance {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure E) (J : Set E) : ℝ≥0∞ :=
  ∫⁻ x in J, ENNReal.ofReal (‖x - ⨍ z in J, z ∂μ‖ ^ 2) ∂μ

/-- Definitional expansion of `weightedCoordVariance`. -/
theorem weightedCoordVariance_def {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure E) (J : Set E) :
    weightedCoordVariance μ J =
      ∫⁻ x in J, ENNReal.ofReal (‖x - ⨍ z in J, z ∂μ‖ ^ 2) ∂μ :=
  rfl

/-- Preimage extended infimal distance `qdist_Ω(E, F) = ⨅_{x ∈ Ω⁻¹(E), y ∈ Ω⁻¹(F)} edist x y`. -/
@[expose]
def qEdist {X : Type*} [PseudoEMetricSpace X] (Ω : X ≃ X) (E F : Set X) : ℝ≥0∞ :=
  ⨅ x ∈ Ω.symm '' E, ⨅ y ∈ Ω.symm '' F, edist x y

/-- Definitional expansion of `qEdist`. -/
theorem qEdist_def {X : Type*} [PseudoEMetricSpace X] (Ω : X ≃ X) (E F : Set X) :
    qEdist Ω E F = ⨅ x ∈ Ω.symm '' E, ⨅ y ∈ Ω.symm '' F, edist x y :=
  rfl

/-- Pullback invariance of `qEdist`: `qEdist (F⁻¹ ∘ Ω) (F⁻¹ '' E) (F⁻¹ '' G) = qEdist Ω E G`. -/
theorem qEdist_pullback {X : Type*} [PseudoEMetricSpace X] (F Ω : X ≃ X) (E G : Set X) :
    qEdist (Ω.trans F.symm) (F.symm '' E) (F.symm '' G) = qEdist Ω E G := by
  have himg (S : Set X) : (Ω.trans F.symm).symm '' (F.symm '' S) = Ω.symm '' S := by
    rw [← Set.image_comp]
    congr 1
    ext s
    simp
  rw [qEdist_def, qEdist_def, himg E, himg G]

/-- Canonical lift `WithLp.toLp 2 '' C` of a subset `C ⊆ (Fin n → ℝ)` into
`EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def axisEuclideanSet {n : ℕ} (C : Set (Fin n → ℝ)) : Set (EuclideanSpace ℝ (Fin n)) :=
  WithLp.toLp 2 '' C

/-- Deep embedding `J ⋐_{r,ε} K` between positive-side axis-aligned cubes `J, K ⊆ (Fin n → ℝ)`:
`J ⊆ K`, `ℓ(J) ≤ 2^{-r} ℓ(K)`, and Euclidean boundary separation
`2⁻¹ * ℓ(J)^ε * ℓ(K)^{1 - ε} ≤ infEdist(J_E, ∂ K_E)`. -/
@[expose]
def IsDeepSubcube {n : ℕ} (r : ℕ) (ε : ℝ) (J K : Set (Fin n → ℝ)) : Prop :=
  IsAxisCube J ∧ IsAxisCube K ∧ J ⊆ K ∧
    cubeSideLen J ≤ (2 : ℝ)⁻¹ ^ r * cubeSideLen K ∧
    ENNReal.ofReal ((2⁻¹ : ℝ) * cubeSideLen J ^ ε * cubeSideLen K ^ (1 - ε)) ≤
      qEdist (Equiv.refl _) (axisEuclideanSet J) (frontier (axisEuclideanSet K))

/-- Definitional expansion of `IsDeepSubcube`. -/
theorem isDeepSubcube_def {n : ℕ} (r : ℕ) (ε : ℝ) (J K : Set (Fin n → ℝ)) :
    IsDeepSubcube r ε J K =
      (IsAxisCube J ∧ IsAxisCube K ∧ J ⊆ K ∧
        cubeSideLen J ≤ (2 : ℝ)⁻¹ ^ r * cubeSideLen K ∧
        ENNReal.ofReal ((2⁻¹ : ℝ) * cubeSideLen J ^ ε * cubeSideLen K ^ (1 - ε)) ≤
          qEdist (Equiv.refl _) (axisEuclideanSet J) (frontier (axisEuclideanSet K))) :=
  rfl

/-- Maximal `(r, ε)`-deep dyadic subcubes `M_{r,ε-deep}(K)` inside `K` from a dyadic lattice `𝒟`. -/
@[expose]
def maxDeepSubcubes {n : ℕ} (r : ℕ) (ε : ℝ) (𝒟 : Set (Set (Fin n → ℝ)))
    (K : Set (Fin n → ℝ)) : Set (Set (Fin n → ℝ)) :=
  {J ∈ 𝒟 | IsDeepSubcube r ε J K ∧ ∀ J' ∈ 𝒟, IsDeepSubcube r ε J' K → J ⊆ J' → J = J'}

/-- Definitional expansion of `maxDeepSubcubes`. -/
theorem maxDeepSubcubes_def {n : ℕ} (r : ℕ) (ε : ℝ) (𝒟 : Set (Set (Fin n → ℝ)))
    (K : Set (Fin n → ℝ)) :
    maxDeepSubcubes r ε 𝒟 K =
      {J ∈ 𝒟 | IsDeepSubcube r ε J K ∧ ∀ J' ∈ 𝒟, IsDeepSubcube r ε J' K → J ⊆ J' → J = J'} :=
  rfl

/-- Family `A𝒟` of **alternate dyadic cubes** whose `2ⁿ` generation-`1` half-subcubes all belong
to `𝒟`. -/
@[expose]
def altDyadicCubes {n : ℕ} (𝒟 : Set (Set (Fin n → ℝ))) : Set (Set (Fin n → ℝ)) :=
  {K | IsAxisCube K ∧ dyadicGen 1 K ⊆ 𝒟}

/-- Definitional expansion of `altDyadicCubes`. -/
theorem altDyadicCubes_def {n : ℕ} (𝒟 : Set (Set (Fin n → ℝ))) :
    altDyadicCubes 𝒟 = {K | IsAxisCube K ∧ dyadicGen 1 K ⊆ 𝒟} :=
  rfl

/-- Refined level-`ℓ` maximal deep family `M_{r,ε-deep,𝒟}^ℓ(K)` associated to an alternate cube
`K ∈ A𝒟`. -/
@[expose]
def refinedMaxDeepSubcubes {n : ℕ} (r : ℕ) (ε : ℝ) (𝒟 : Set (Set (Fin n → ℝ))) (ℓ : ℕ)
    (K : Set (Fin n → ℝ)) : Set (Set (Fin n → ℝ)) :=
  {J | ∃ K' ∈ dyadicGen 1 K, J ∈ maxDeepSubcubes r ε 𝒟 ((parentCube 𝒟)^[ℓ] K') ∧
    ∃ L ∈ maxDeepSubcubes r ε 𝒟 K, J ⊆ L}

/-- Definitional expansion of `refinedMaxDeepSubcubes`. -/
theorem refinedMaxDeepSubcubes_def {n : ℕ} (r : ℕ) (ε : ℝ) (𝒟 : Set (Set (Fin n → ℝ))) (ℓ : ℕ)
    (K : Set (Fin n → ℝ)) :
    refinedMaxDeepSubcubes r ε 𝒟 ℓ K =
      {J | ∃ K' ∈ dyadicGen 1 K, J ∈ maxDeepSubcubes r ε 𝒟 ((parentCube 𝒟)^[ℓ] K') ∧
        ∃ L ∈ maxDeepSubcubes r ε 𝒟 K, J ⊆ L} :=
  rfl

/-- `Ω`-quasicube image `Ω(C)` of an axis cube `C ⊆ (Fin n → ℝ)`. -/
@[expose]
def axisQuasicubeImage {n : ℕ}
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (C : Set (Fin n → ℝ)) : Set (EuclideanSpace ℝ (Fin n)) :=
  Ω '' axisEuclideanSet C

/-- `Ω`-quasicube center `Ω(c_C)` of an axis cube `C ⊆ (Fin n → ℝ)`. -/
@[expose]
def axisQuasicubeCenter {n : ℕ}
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (C : Set (Fin n → ℝ)) : EuclideanSpace ℝ (Fin n) :=
  Ω (WithLp.toLp 2 fun i : Fin n ↦ cubeCorner C i + cubeSideLen C / 2)

/-- `Ω`-quasicube Lebesgue volume side scale `|Ω(C)|^{1/n}` of an axis cube `C ⊆ (Fin n → ℝ)`. -/
@[expose]
def axisQuasicubeVolSide {n : ℕ}
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (C : Set (Fin n → ℝ)) : ℝ :=
  (volume.real (axisQuasicubeImage Ω C)) ^ ((n : ℝ)⁻¹)

/-- Single-quasicube Poisson–variance energy summand
`(P^α(J_Ω, 1_{I_Ω} σ) / |J_Ω|^{1/n})^2 * ‖P_{J_Ω}^ω 𝐱‖_{L^2(ω)}^2`. -/
@[expose]
def singleCubeEnergyTerm {n : ℕ} (α : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n)))
    (I J : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  let aJ := axisQuasicubeVolSide Ω J
  let cJ := axisQuasicubeCenter Ω J
  let IJ := axisQuasicubeImage Ω I
  let JJ := axisQuasicubeImage Ω J
  (eFractionalPoisson α aJ cJ (σ.restrict IJ) / ENNReal.ofReal aJ) ^ 2 *
    weightedCoordVariance ω JJ

/-- Squared **forward strong energy characteristic** `(ℰ_{α,Ω}^{strong}(σ, ω))^2` summing the
dyadic-subpartition supremum and the alternate-top refined supremum over all Lerner–Nazarov dyadic
lattices `𝒟`. -/
@[expose]
def strongEnergySq (n : ℕ) (α : ℝ) (r : ℕ) (ε : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  (⨆ (𝒟 : Set (Set (Fin n → ℝ))) (_ : IsDyadicLattice 𝒟)
      (I ∈ 𝒟) (_ : 0 < σ (axisQuasicubeImage Ω I))
      (𝒮 : Set (Set (Fin n → ℝ))) (_ : 𝒮 ⊆ 𝒟) (_ : 𝒮.PairwiseDisjoint id) (_ : ⋃₀ 𝒮 = I),
      (∑' I_s : 𝒮, ∑' J : maxDeepSubcubes r ε 𝒟 I_s.1,
        singleCubeEnergyTerm α Ω σ ω I J.1) / σ (axisQuasicubeImage Ω I)) +
    (⨆ (𝒟 : Set (Set (Fin n → ℝ))) (_ : IsDyadicLattice 𝒟)
        (I ∈ altDyadicCubes 𝒟) (_ : 0 < σ (axisQuasicubeImage Ω I)) (ℓ : ℕ),
        (∑' J : refinedMaxDeepSubcubes r ε 𝒟 ℓ I,
          singleCubeEnergyTerm α Ω σ ω I J.1) / σ (axisQuasicubeImage Ω I))

/-- Definitional expansion of `strongEnergySq`. -/
theorem strongEnergySq_def (n : ℕ) (α : ℝ) (r : ℕ) (ε : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n))) :
    strongEnergySq n α r ε Ω σ ω =
      (⨆ (𝒟 : Set (Set (Fin n → ℝ))) (_ : IsDyadicLattice 𝒟)
          (I ∈ 𝒟) (_ : 0 < σ (axisQuasicubeImage Ω I))
          (𝒮 : Set (Set (Fin n → ℝ))) (_ : 𝒮 ⊆ 𝒟) (_ : 𝒮.PairwiseDisjoint id) (_ : ⋃₀ 𝒮 = I),
          (∑' I_s : 𝒮, ∑' J : maxDeepSubcubes r ε 𝒟 I_s.1,
            singleCubeEnergyTerm α Ω σ ω I J.1) / σ (axisQuasicubeImage Ω I)) +
        (⨆ (𝒟 : Set (Set (Fin n → ℝ))) (_ : IsDyadicLattice 𝒟)
            (I ∈ altDyadicCubes 𝒟) (_ : 0 < σ (axisQuasicubeImage Ω I)) (ℓ : ℕ),
            (∑' J : refinedMaxDeepSubcubes r ε 𝒟 ℓ I,
              singleCubeEnergyTerm α Ω σ ω I J.1) / σ (axisQuasicubeImage Ω I)) :=
  rfl

/-- Forward **strong energy constant** `ℰ_{α,Ω}^{strong}(σ, ω)` in `ℝ≥0∞`. -/
@[expose]
def strongEnergyConst (n : ℕ) (α : ℝ) (r : ℕ) (ε : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  (strongEnergySq n α r ε Ω σ ω) ^ ((1 : ℝ) / 2)

/-- Definitional expansion of `strongEnergyConst`. -/
theorem strongEnergyConst_def (n : ℕ) (α : ℝ) (r : ℕ) (ε : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n))) :
    strongEnergyConst n α r ε Ω σ ω = (strongEnergySq n α r ε Ω σ ω) ^ ((1 : ℝ) / 2) :=
  rfl

/-- Dual **strong energy constant** `ℰ_{α,Ω}^{strong,dual}(σ, ω) = ℰ_{α,Ω}^{strong}(ω, σ)`. -/
@[expose]
def dualStrongEnergyConst (n : ℕ) (α : ℝ) (r : ℕ) (ε : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  strongEnergyConst n α r ε Ω ω σ

/-- Definitional expansion of `dualStrongEnergyConst`. -/
theorem dualStrongEnergyConst_def (n : ℕ) (α : ℝ) (r : ℕ) (ε : ℝ)
    (Ω : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (σ ω : Measure (EuclideanSpace ℝ (Fin n))) :
    dualStrongEnergyConst n α r ε Ω σ ω = strongEnergyConst n α r ε Ω ω σ :=
  rfl

end MeasureTheory
