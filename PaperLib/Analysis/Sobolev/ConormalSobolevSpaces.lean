/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.HalfPlaneConormal
public import PaperLib.Analysis.Sobolev.HalfSpaceDensity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Indexed Weighted Sobolev Combinators and Half-Plane Conormal Spaces

This module provides a canonical, universe-polymorphic indexed weighted `L^p` Sobolev norm and
membership combinator (`PaperLib.Analysis.Sobolev.indexedWeightedLpNormSq`,
`PaperLib.Analysis.Sobolev.indexedWeightedLpNorm`,
`PaperLib.Analysis.Sobolev.MemIndexedWeightedLp`), and instantiates it on the coordinate upper
half-plane `PaperLib.Sobolev.coordHalfSpace (1 : Fin 2)` in the **classical-Sobolev** regime.

Every half-plane Sobolev membership predicate pairs `L^p` integrability of the pointwise
differential operators from `PaperLib.Analysis.Sobolev.HalfPlaneConormal` with explicit
`HasClassicalMixedDeriv` regularity (`ContDiffAt` in time and `ContDiffOn` in space on the open
upper half-plane whenever positive-order derivatives are taken), ensuring that discontinuous or
nowhere-differentiable `L²` functions cannot spuriously satisfy positive-order Sobolev membership
via default junk values of `deriv`/`fderiv`. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.Sobolev.indexedWeightedLpNormSq`,
  `PaperLib.Analysis.Sobolev.indexedWeightedLpNorm`,
  `PaperLib.Analysis.Sobolev.MemIndexedWeightedLp`: general `ℓ²`-aggregated weighted `L^p(μ)`
  seminorm, norm, and regularity-guarded membership combinator for finite operator families.
* `PaperLib.Analysis.Sobolev.halfPlaneMeasure`, `PaperLib.Analysis.Sobolev.spatialL2Norm`,
  `PaperLib.Analysis.Sobolev.HasClassicalMixedDeriv`: Lebesgue measure on `ℝ²_+`, spatial `L²`
  norm, and classical mixed-partial regularity predicate on open domains in `ℝ²`.
* `PaperLib.Analysis.Sobolev.conormalLpNormSq`, `PaperLib.Analysis.Sobolev.conormalLpNorm`,
  `PaperLib.Analysis.Sobolev.IsInConormalLp`, `PaperLib.Analysis.Sobolev.conormalL2NormSq`,
  `PaperLib.Analysis.Sobolev.conormalLInfNormSq`: classical half-plane conormal spaces `Y_p^{l,m}`,
  `Y^{l,m}`, and `Y_\infty^{l,m}`.
* `PaperLib.Analysis.Sobolev.timeLpNormSq`, `PaperLib.Analysis.Sobolev.timeL2NormSq`,
  `PaperLib.Analysis.Sobolev.timeLInfNormSq`, `PaperLib.Analysis.Sobolev.anisotropicHNormSq`,
  `PaperLib.Analysis.Sobolev.spatialHNormSq`, `PaperLib.Analysis.Sobolev.parabolicTangentialNormSq`,
  `PaperLib.Analysis.Sobolev.innerWeightedConormalL2NormSq` (and corresponding norms/predicates):
  pure time-derivative `Y^l`/`Y_\infty^l`, anisotropic `\overline{H}^{l,m}`, classical spatial
  `H^m`, parabolic tangential `|||\cdot|||_m`, and polynomially weighted inner conormal `Z^{l,m}_s`
  spaces.
* `PaperLib.Analysis.Sobolev.timeSupNorm`, `PaperLib.Analysis.Sobolev.timeL2IntervalNormSq`,
  `PaperLib.Analysis.Sobolev.timeL2IntervalNorm`: Bochner `L^∞(0, T)` and `L²(0, T)` time-interval
  norms.

## Main results

* `PaperLib.Analysis.Sobolev.indexedWeightedLpNorm_add_le`,
  `PaperLib.Analysis.Sobolev.indexedWeightedLpNormSq_two_eq_sum_integral`,
  `PaperLib.Analysis.Sobolev.indexedWeightedLpNormSq_le_mul_of_bound`: triangle inequality,
  Hilbert-space integral formula, and weight-comparison estimates on the abstract combinator.
* `PaperLib.Analysis.Sobolev.conormalL2NormSq_le_mul_anisotropicHNormSq`,
  `PaperLib.Analysis.Sobolev.IsInAnisotropicH.isInConormalL2`: embedding `\overline{H}^{l,m} ↪
  Y^{l,m}`.
* `PaperLib.Analysis.Sobolev.innerWeightedConormalL2NormSq_mono`,
  `PaperLib.Analysis.Sobolev.IsInInnerConormalL2.mono`: weight and order monotonicity
  in `Z^{l,m}_s`.
* `PaperLib.Analysis.Sobolev.spatialL2Norm_gaussian_pos`,
  `PaperLib.Analysis.Sobolev.isInSpatialH_one_gaussian`: non-degeneracy and classical `H¹(ℝ²_+)`
  Gaussian witness.

## References

* J. L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Springer, 1972, doi:10.1007/978-3-642-65217-2.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators II*, Springer, 2005,
  doi:10.1007/b138375.
* F. Boyer and P. Fabrie, *Mathematical Tools for the Study of the Incompressible Navier-Stokes
  Equations and Related Models*, Springer, 2013, doi:10.1007/978-1-4614-5975-0.
* N. Masmoudi and F. Rousset, *Uniform Regularity for the Navier-Stokes Equation with Navier
  Boundary Condition*, Arch. Ration. Mech. Anal. **203** (2012), 529–575,
  doi:10.1007/s00205-011-0456-5.
-/

public section

noncomputable section

open ConormalSobolev Filter MeasureTheory PaperLib.Sobolev Set
open scoped ContDiff ENNReal Topology

namespace PaperLib.Analysis.Sobolev

/-! ### 1. General indexed weighted `L^p` Sobolev combinators -/

section IndexedWeightedLp

variable {ι E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Squared `ℓ²`-aggregated weighted `L^p(μ)` norm
`∑ α ∈ S, lpNorm (fun x ↦ w α x • D α x) p μ ^ 2` for a finite index set `S : Finset ι`,
scalar weight family `w : ι → E → ℝ`, and operator family `D : ι → E → F`. -/
def indexedWeightedLpNormSq (μ : Measure E) (p : ℝ≥0∞) (S : Finset ι)
    (w : ι → E → ℝ) (D : ι → E → F) : ℝ :=
  ∑ α ∈ S, lpNorm (fun x ↦ w α x • D α x) p μ ^ 2

/-- Definitional unfolding of `indexedWeightedLpNormSq`. -/
theorem indexedWeightedLpNormSq_def (μ : Measure E) (p : ℝ≥0∞) (S : Finset ι)
    (w : ι → E → ℝ) (D : ι → E → F) :
    indexedWeightedLpNormSq μ p S w D =
      ∑ α ∈ S, lpNorm (fun x ↦ w α x • D α x) p μ ^ 2 := by rfl

/-- `ℓ²`-aggregated weighted `L^p(μ)` norm `√(indexedWeightedLpNormSq μ p S w D)`. -/
def indexedWeightedLpNorm (μ : Measure E) (p : ℝ≥0∞) (S : Finset ι)
    (w : ι → E → ℝ) (D : ι → E → F) : ℝ :=
  Real.sqrt (indexedWeightedLpNormSq μ p S w D)

/-- Definitional unfolding of `indexedWeightedLpNorm`. -/
theorem indexedWeightedLpNorm_def (μ : Measure E) (p : ℝ≥0∞) (S : Finset ι)
    (w : ι → E → ℝ) (D : ι → E → F) :
    indexedWeightedLpNorm μ p S w D = Real.sqrt (indexedWeightedLpNormSq μ p S w D) := by rfl

/-- Weighted `L^p(μ)` membership predicate over `α ∈ S` paired with an explicit per-index
regularity predicate `Reg : ι → Prop`. -/
def MemIndexedWeightedLp (μ : Measure E) (p : ℝ≥0∞) (S : Finset ι)
    (Reg : ι → Prop) (w : ι → E → ℝ) (D : ι → E → F) : Prop :=
  ∀ α ∈ S, Reg α ∧ MemLp (fun x ↦ w α x • D α x) p μ

/-- Characterization of `MemIndexedWeightedLp`. -/
theorem memIndexedWeightedLp_iff (μ : Measure E) (p : ℝ≥0∞) (S : Finset ι)
    (Reg : ι → Prop) (w : ι → E → ℝ) (D : ι → E → F) :
    MemIndexedWeightedLp μ p S Reg w D ↔
      ∀ α ∈ S, Reg α ∧ MemLp (fun x ↦ w α x • D α x) p μ := by rfl

theorem indexedWeightedLpNormSq_nonneg (μ : Measure E) (p : ℝ≥0∞) (S : Finset ι)
    (w : ι → E → ℝ) (D : ι → E → F) :
    0 ≤ indexedWeightedLpNormSq μ p S w D :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem indexedWeightedLpNorm_nonneg (μ : Measure E) (p : ℝ≥0∞) (S : Finset ι)
    (w : ι → E → ℝ) (D : ι → E → F) :
    0 ≤ indexedWeightedLpNorm μ p S w D :=
  Real.sqrt_nonneg _

@[simp]
theorem indexedWeightedLpNorm_sq (μ : Measure E) (p : ℝ≥0∞) (S : Finset ι)
    (w : ι → E → ℝ) (D : ι → E → F) :
    indexedWeightedLpNorm μ p S w D ^ 2 = indexedWeightedLpNormSq μ p S w D :=
  Real.sq_sqrt (indexedWeightedLpNormSq_nonneg μ p S w D)

@[simp]
theorem indexedWeightedLpNormSq_zero (μ : Measure E) (p : ℝ≥0∞) (S : Finset ι)
    (w : ι → E → ℝ) :
    indexedWeightedLpNormSq μ p S w (0 : ι → E → F) = 0 := by
  rw [indexedWeightedLpNormSq_def]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hz : (fun x ↦ w α x • (0 : ι → E → F) α x) = 0 := by ext x; simp
  rw [hz]
  simp

@[simp]
theorem indexedWeightedLpNorm_zero (μ : Measure E) (p : ℝ≥0∞) (S : Finset ι)
    (w : ι → E → ℝ) :
    indexedWeightedLpNorm μ p S w (0 : ι → E → F) = 0 := by
  simp [indexedWeightedLpNorm_def]

@[simp]
theorem indexedWeightedLpNormSq_neg (μ : Measure E) (p : ℝ≥0∞) (S : Finset ι)
    (w : ι → E → ℝ) (D : ι → E → F) :
    indexedWeightedLpNormSq μ p S w (-D) = indexedWeightedLpNormSq μ p S w D := by
  rw [indexedWeightedLpNormSq_def, indexedWeightedLpNormSq_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hneg : (fun x ↦ w α x • (-D) α x) = -(fun x ↦ w α x • D α x) := by
    ext x; simp [smul_neg]
  rw [hneg, lpNorm_neg]

@[simp]
theorem indexedWeightedLpNorm_neg (μ : Measure E) (p : ℝ≥0∞) (S : Finset ι)
    (w : ι → E → ℝ) (D : ι → E → F) :
    indexedWeightedLpNorm μ p S w (-D) = indexedWeightedLpNorm μ p S w D := by
  simp [indexedWeightedLpNorm_def]

theorem indexedWeightedLpNormSq_const_smul (μ : Measure E) (p : ℝ≥0∞) (S : Finset ι)
    (w : ι → E → ℝ) (c : ℝ) (D : ι → E → F) :
    indexedWeightedLpNormSq μ p S w (c • D) = c ^ 2 * indexedWeightedLpNormSq μ p S w D := by
  rw [indexedWeightedLpNormSq_def, indexedWeightedLpNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hsmul : (fun x ↦ w α x • (c • D) α x) = c • (fun x ↦ w α x • D α x) := by
    ext x
    simp only [Pi.smul_apply]
    exact smul_comm (w α x) c (D α x)
  rw [hsmul, lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, mul_pow, sq_abs]

theorem indexedWeightedLpNorm_const_smul (μ : Measure E) (p : ℝ≥0∞) (S : Finset ι)
    (w : ι → E → ℝ) (c : ℝ) (D : ι → E → F) :
    indexedWeightedLpNorm μ p S w (c • D) = |c| * indexedWeightedLpNorm μ p S w D := by
  rw [indexedWeightedLpNorm_def, indexedWeightedLpNormSq_const_smul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, indexedWeightedLpNorm_def]

/-- Minkowski / `ℓ²(L^p(μ))` triangle inequality for `indexedWeightedLpNorm` when `1 ≤ p`. -/
theorem indexedWeightedLpNorm_add_le {μ : Measure E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {S : Finset ι} {w : ι → E → ℝ} {D₁ D₂ : ι → E → F}
    (h₁ : ∀ α ∈ S, MemLp (fun x ↦ w α x • D₁ α x) p μ)
    (h₂ : ∀ α ∈ S, MemLp (fun x ↦ w α x • D₂ α x) p μ) :
    indexedWeightedLpNorm μ p S w (D₁ + D₂) ≤
      indexedWeightedLpNorm μ p S w D₁ + indexedWeightedLpNorm μ p S w D₂ := by
  let a : ι → ℝ := fun α ↦ lpNorm (fun x ↦ w α x • D₁ α x) p μ
  let b : ι → ℝ := fun α ↦ lpNorm (fun x ↦ w α x • D₂ α x) p μ
  have ha_nn : ∀ α, 0 ≤ a α := fun _ ↦ lpNorm_nonneg
  have hb_nn : ∀ α, 0 ≤ b α := fun _ ↦ lpNorm_nonneg
  have hsum_sq :
      indexedWeightedLpNormSq μ p S w (D₁ + D₂) ≤ ∑ α ∈ S, (a α + b α) ^ 2 := by
    rw [indexedWeightedLpNormSq_def]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    have hadd : (fun x ↦ w α x • (D₁ + D₂) α x) =
        (fun x ↦ w α x • D₁ α x) + (fun x ↦ w α x • D₂ α x) := by
      ext x; simp [Pi.add_apply, smul_add]
    have htri : lpNorm (fun x ↦ w α x • (D₁ + D₂) α x) p μ ≤ a α + b α := by
      rw [hadd]
      have help : eLpNorm ((fun x ↦ w α x • D₁ α x) + (fun x ↦ w α x • D₂ α x)) p μ ≤
          eLpNorm (fun x ↦ w α x • D₁ α x) p μ + eLpNorm (fun x ↦ w α x • D₂ α x) p μ :=
        eLpNorm_add_le hp
      have hreal := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(h₁ α hα).eLpNorm_ne_top, (h₂ α hα).eLpNorm_ne_top⟩) help
      rw [toReal_eLpNorm, ENNReal.toReal_add (h₁ α hα).eLpNorm_ne_top (h₂ α hα).eLpNorm_ne_top,
        toReal_eLpNorm, toReal_eLpNorm] at hreal
      exact hreal
    exact pow_le_pow_left₀ lpNorm_nonneg htri 2
  have hcs :
      ∑ α ∈ S, a α * b α ≤
        Real.sqrt (∑ α ∈ S, a α ^ 2) * Real.sqrt (∑ α ∈ S, b α ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun α _ ↦ sq_nonneg (a α))]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq S a b)
  have hexp :
      ∑ α ∈ S, (a α + b α) ^ 2 ≤
        (indexedWeightedLpNorm μ p S w D₁ + indexedWeightedLpNorm μ p S w D₂) ^ 2 := by
    have hident :
        ∑ α ∈ S, (a α + b α) ^ 2 =
          ∑ α ∈ S, a α ^ 2 + 2 * ∑ α ∈ S, a α * b α + ∑ α ∈ S, b α ^ 2 := by
      simp_rw [add_sq, Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      simp_rw [mul_assoc]
    rw [hident, indexedWeightedLpNorm_def, indexedWeightedLpNorm_def, indexedWeightedLpNormSq_def,
      indexedWeightedLpNormSq_def, add_sq,
      Real.sq_sqrt (Finset.sum_nonneg fun α _ ↦ sq_nonneg (a α)),
      Real.sq_sqrt (Finset.sum_nonneg fun α _ ↦ sq_nonneg (b α))]
    linarith
  rw [indexedWeightedLpNorm_def, Real.sqrt_le_left
    (add_nonneg (indexedWeightedLpNorm_nonneg _ _ _ _ _) (indexedWeightedLpNorm_nonneg _ _ _ _ _))]
  exact hsum_sq.trans hexp

/-- Pure Mathlib integral representation of `indexedWeightedLpNormSq` at exponent `p = 2`. -/
theorem indexedWeightedLpNormSq_two_eq_sum_integral {μ : Measure E} {S : Finset ι}
    {w : ι → E → ℝ} {D : ι → E → F}
    (h : ∀ α ∈ S, MemLp (fun x ↦ w α x • D α x) 2 μ) :
    indexedWeightedLpNormSq μ 2 S w D =
      ∑ α ∈ S, ∫ x, ‖w α x • D α x‖ ^ 2 ∂μ := by
  rw [indexedWeightedLpNormSq_def]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hlp : lpNorm (fun x ↦ w α x • D α x) 2 μ =
      (∫ x, ‖w α x • D α x‖ ^ (2 : ℝ≥0∞).toReal ∂μ) ^ (2 : ℝ≥0∞).toReal⁻¹ :=
    lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by norm_num)
      (h α hα).aestronglyMeasurable
  rw [hlp, ENNReal.toReal_ofNat]
  have hint_nn : 0 ≤ ∫ x, ‖w α x • D α x‖ ^ (2 : ℝ) ∂μ :=
    integral_nonneg fun x ↦ by positivity
  calc ((∫ x, ‖w α x • D α x‖ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹) ^ (2 : ℕ)
      = ((∫ x, ‖w α x • D α x‖ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) := by
          rw [← Real.rpow_natCast]; norm_num
    _ = (∫ x, ‖w α x • D α x‖ ^ (2 : ℝ) ∂μ) ^ ((2 : ℝ)⁻¹ * 2) := by
          rw [← Real.rpow_mul hint_nn]
    _ = ∫ x, ‖w α x • D α x‖ ^ 2 ∂μ := by
          norm_num [Real.rpow_two]

theorem indexedWeightedLpNormSq_mono_finset (μ : Measure E) (p : ℝ≥0∞)
    {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) (w : ι → E → ℝ) (D : ι → E → F) :
    indexedWeightedLpNormSq μ p S₁ w D ≤ indexedWeightedLpNormSq μ p S₂ w D :=
  Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ sq_nonneg _

theorem indexedWeightedLpNorm_mono_finset (μ : Measure E) (p : ℝ≥0∞)
    {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) (w : ι → E → ℝ) (D : ι → E → F) :
    indexedWeightedLpNorm μ p S₁ w D ≤ indexedWeightedLpNorm μ p S₂ w D :=
  Real.sqrt_le_sqrt (indexedWeightedLpNormSq_mono_finset μ p hS w D)

/-- Weight-comparison bound: if `|w₁ α x| ≤ C * |w₂ α x|` `μ`-a.e. for all `α ∈ S`, then
`indexedWeightedLpNormSq μ p S w₁ D ≤ C ^ 2 * indexedWeightedLpNormSq μ p S w₂ D`. -/
theorem indexedWeightedLpNormSq_le_mul_of_bound {μ : Measure E} {p : ℝ≥0∞}
    {S : Finset ι} {w₁ w₂ : ι → E → ℝ} {D : ι → E → F} {C : ℝ} (hC : 0 ≤ C)
    (hmeas : ∀ α ∈ S, AEStronglyMeasurable (fun x ↦ w₁ α x • D α x) μ)
    (hbd : ∀ α ∈ S, ∀ᵐ x ∂μ, |w₁ α x| ≤ C * |w₂ α x|)
    (hmem : ∀ α ∈ S, MemLp (fun x ↦ w₂ α x • D α x) p μ) :
    indexedWeightedLpNormSq μ p S w₁ D ≤ C ^ 2 * indexedWeightedLpNormSq μ p S w₂ D := by
  rw [indexedWeightedLpNormSq_def, indexedWeightedLpNormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  have hpt : ∀ᵐ x ∂μ,
      ‖w₁ α x • D α x‖ ≤ ‖(C • (fun x ↦ w₂ α x • D α x)) x‖ := by
    filter_upwards [hbd α hα] with x hx
    rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_of_nonneg hC, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have help : eLpNorm (fun x ↦ w₁ α x • D α x) p μ ≤
      eLpNorm (C • (fun x ↦ w₂ α x • D α x)) p μ :=
    eLpNorm_mono_ae (hmeas α hα) hpt
  have hlp : lpNorm (fun x ↦ w₁ α x • D α x) p μ ≤
      C * lpNorm (fun x ↦ w₂ α x • D α x) p μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm] at *
    have hmono := ENNReal.toReal_mono ((hmem α hα).const_smul C).eLpNorm_ne_top help
    simpa [toReal_eLpNorm, lpNorm_const_smul, Real.norm_of_nonneg hC] using hmono
  calc lpNorm (fun x ↦ w₁ α x • D α x) p μ ^ 2
      ≤ (C * lpNorm (fun x ↦ w₂ α x • D α x) p μ) ^ 2 :=
        pow_le_pow_left₀ lpNorm_nonneg hlp 2
    _ = C ^ 2 * lpNorm (fun x ↦ w₂ α x • D α x) p μ ^ 2 := mul_pow _ _ _

theorem indexedWeightedLpNorm_le_mul_of_bound {μ : Measure E} {p : ℝ≥0∞}
    {S : Finset ι} {w₁ w₂ : ι → E → ℝ} {D : ι → E → F} {C : ℝ} (hC : 0 ≤ C)
    (hmeas : ∀ α ∈ S, AEStronglyMeasurable (fun x ↦ w₁ α x • D α x) μ)
    (hbd : ∀ α ∈ S, ∀ᵐ x ∂μ, |w₁ α x| ≤ C * |w₂ α x|)
    (hmem : ∀ α ∈ S, MemLp (fun x ↦ w₂ α x • D α x) p μ) :
    indexedWeightedLpNorm μ p S w₁ D ≤ C * indexedWeightedLpNorm μ p S w₂ D := by
  rw [indexedWeightedLpNorm_def, indexedWeightedLpNorm_def]
  calc Real.sqrt (indexedWeightedLpNormSq μ p S w₁ D)
      ≤ Real.sqrt (C ^ 2 * indexedWeightedLpNormSq μ p S w₂ D) :=
        Real.sqrt_le_sqrt (indexedWeightedLpNormSq_le_mul_of_bound hC hmeas hbd hmem)
    _ = C * Real.sqrt (indexedWeightedLpNormSq μ p S w₂ D) := by
        rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

theorem indexedWeightedLpNormSq_mono_weight {μ : Measure E} {p : ℝ≥0∞}
    {S : Finset ι} {w₁ w₂ : ι → E → ℝ} {D : ι → E → F}
    (hmeas : ∀ α ∈ S, AEStronglyMeasurable (fun x ↦ w₁ α x • D α x) μ)
    (hbd : ∀ α ∈ S, ∀ᵐ x ∂μ, |w₁ α x| ≤ |w₂ α x|)
    (hmem : ∀ α ∈ S, MemLp (fun x ↦ w₂ α x • D α x) p μ) :
    indexedWeightedLpNormSq μ p S w₁ D ≤ indexedWeightedLpNormSq μ p S w₂ D := by
  simpa using indexedWeightedLpNormSq_le_mul_of_bound zero_le_one hmeas
    (fun α hα ↦ by simpa using hbd α hα) hmem

theorem MemIndexedWeightedLp.mono_finset {μ : Measure E} {p : ℝ≥0∞}
    {S₁ S₂ : Finset ι} {Reg : ι → Prop} {w : ι → E → ℝ} {D : ι → E → F}
    (h : MemIndexedWeightedLp μ p S₂ Reg w D) (hS : S₁ ⊆ S₂) :
    MemIndexedWeightedLp μ p S₁ Reg w D :=
  fun α hα ↦ h α (hS hα)

theorem MemIndexedWeightedLp.mono_reg {μ : Measure E} {p : ℝ≥0∞}
    {S : Finset ι} {Reg₁ Reg₂ : ι → Prop} {w : ι → E → ℝ} {D : ι → E → F}
    (h : MemIndexedWeightedLp μ p S Reg₁ w D) (hR : ∀ α ∈ S, Reg₁ α → Reg₂ α) :
    MemIndexedWeightedLp μ p S Reg₂ w D :=
  fun α hα ↦ ⟨hR α hα (h α hα).1, (h α hα).2⟩

theorem MemIndexedWeightedLp.mono_weight {μ : Measure E} {p : ℝ≥0∞}
    {S : Finset ι} {Reg : ι → Prop} {w₁ w₂ : ι → E → ℝ} {D : ι → E → F} {C : ℝ}
    (h : MemIndexedWeightedLp μ p S Reg w₂ D) (hC : 0 ≤ C)
    (hmeas : ∀ α ∈ S, AEStronglyMeasurable (fun x ↦ w₁ α x • D α x) μ)
    (hbd : ∀ α ∈ S, ∀ᵐ x ∂μ, |w₁ α x| ≤ C * |w₂ α x|) :
    MemIndexedWeightedLp μ p S Reg w₁ D := by
  intro α hα
  refine ⟨(h α hα).1, ?_⟩
  have hmem := (h α hα).2
  have hpt : ∀ᵐ x ∂μ,
      ‖w₁ α x • D α x‖ ≤ ‖(C • (fun x ↦ w₂ α x • D α x)) x‖ := by
    filter_upwards [hbd α hα] with x hx
    rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_of_nonneg hC, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  rw [memLp_iff]
  exact (eLpNorm_mono_ae (hmeas α hα) hpt).trans_lt (hmem.const_smul C).eLpNorm_lt_top

theorem MemIndexedWeightedLp.zero {μ : Measure E} {p : ℝ≥0∞} {S : Finset ι}
    {Reg : ι → Prop} (hReg : ∀ α ∈ S, Reg α) (w : ι → E → ℝ) :
    MemIndexedWeightedLp μ p S Reg w (0 : ι → E → F) := by
  intro α hα
  refine ⟨hReg α hα, ?_⟩
  have hz : (fun x ↦ w α x • (0 : ι → E → F) α x) = 0 := by ext x; simp
  rw [hz]
  exact MemLp.zero

theorem MemIndexedWeightedLp.add {μ : Measure E} {p : ℝ≥0∞} {S : Finset ι}
    {Reg₁ Reg₂ Reg₃ : ι → Prop} {w : ι → E → ℝ} {D₁ D₂ : ι → E → F}
    (h₁ : MemIndexedWeightedLp μ p S Reg₁ w D₁)
    (h₂ : MemIndexedWeightedLp μ p S Reg₂ w D₂)
    (hReg : ∀ α ∈ S, Reg₁ α → Reg₂ α → Reg₃ α) :
    MemIndexedWeightedLp μ p S Reg₃ w (D₁ + D₂) := by
  intro α hα
  refine ⟨hReg α hα (h₁ α hα).1 (h₂ α hα).1, ?_⟩
  have hadd : (fun x ↦ w α x • (D₁ + D₂) α x) =
      (fun x ↦ w α x • D₁ α x) + (fun x ↦ w α x • D₂ α x) := by
    ext x; simp [Pi.add_apply, smul_add]
  rw [hadd]
  exact (h₁ α hα).2.add (h₂ α hα).2

theorem MemIndexedWeightedLp.const_smul {μ : Measure E} {p : ℝ≥0∞} {S : Finset ι}
    {Reg₁ Reg₂ : ι → Prop} {w : ι → E → ℝ} {D : ι → E → F} (c : ℝ)
    (h : MemIndexedWeightedLp μ p S Reg₁ w D)
    (hReg : ∀ α ∈ S, Reg₁ α → Reg₂ α) :
    MemIndexedWeightedLp μ p S Reg₂ w (c • D) := by
  intro α hα
  refine ⟨hReg α hα (h α hα).1, ?_⟩
  have hsmul : (fun x ↦ w α x • (c • D) α x) = c • (fun x ↦ w α x • D α x) := by
    ext x
    simp only [Pi.smul_apply]
    exact smul_comm (w α x) c (D α x)
  rw [hsmul]
  exact (h α hα).2.const_smul c

end IndexedWeightedLp

/-! ### 2. Half-plane measure, spatial `L²` norm, and classical mixed regularity -/

section HalfPlaneAndRegularity

/-- Lebesgue measure restricted to the open coordinate upper half-plane
`PaperLib.Sobolev.coordHalfSpace (1 : Fin 2) = {p : EuclideanSpace ℝ (Fin 2) | 0 < p 1}`. -/
def halfPlaneMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.restrict (coordHalfSpace (1 : Fin 2))

theorem halfPlaneMeasure_def :
    halfPlaneMeasure = volume.restrict (coordHalfSpace (1 : Fin 2)) := by rfl

theorem halfPlaneMeasure_ne_zero : halfPlaneMeasure ≠ 0 := by
  intro h0
  rw [halfPlaneMeasure_def, Measure.restrict_eq_zero] at h0
  have hp : halfPlanePoint 0 1 ∈ coordHalfSpace (1 : Fin 2) := by
    rw [mem_coordHalfSpace, halfPlanePoint_apply_one]
    exact one_pos
  have hpos := (isOpen_coordHalfSpace (1 : Fin 2)).measure_pos volume ⟨halfPlanePoint 0 1, hp⟩
  exact hpos.ne' h0

variable {F : Type*} [NormedAddCommGroup F]

/-- Spatial `L²(ℝ²_+)` norm of `f : EuclideanSpace ℝ (Fin 2) → F`. -/
def spatialL2Norm (f : EuclideanSpace ℝ (Fin 2) → F) : ℝ :=
  lpNorm f 2 halfPlaneMeasure

theorem spatialL2Norm_def (f : EuclideanSpace ℝ (Fin 2) → F) :
    spatialL2Norm f = lpNorm f 2 halfPlaneMeasure := by rfl

theorem spatialL2Norm_sq_eq_integral [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin 2) → F}
    (hf : MemLp f 2 halfPlaneMeasure) :
    spatialL2Norm f ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂halfPlaneMeasure := by
  have h := indexedWeightedLpNormSq_two_eq_sum_integral (ι := Unit)
    (μ := halfPlaneMeasure) (S := {()}) (w := fun _ _ ↦ (1 : ℝ)) (D := fun _ ↦ f)
    (fun _ _ ↦ by simpa using hf)
  simpa [indexedWeightedLpNormSq_def, spatialL2Norm_def] using h

/-- Classical mixed-partial regularity for `mixedPartialDeriv α u t` on `Ω ⊆ ℝ²`:
when `0 < α.1`, `s ↦ u s q` is `C^{α₁}` near `t` for every `q ∈ Ω`; and when `0 < α.2.1 + α.2.2`,
`q ↦ ∂_t^{α₁} u(t, q)` is `C^{α₂ + α₃}` on `Ω`. -/
def HasClassicalMixedDeriv [NormedSpace ℝ F] (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (α : ℕ × ℕ × ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : Prop :=
  (0 < α.1 → ∀ q ∈ Ω, ContDiffAt ℝ (α.1 : WithTop ℕ∞) (fun s ↦ u s q) t) ∧
    (0 < α.2.1 + α.2.2 →
      ContDiffOn ℝ ((α.2.1 + α.2.2 : ℕ) : WithTop ℕ∞)
        (fun q ↦ iteratedDeriv α.1 (fun s ↦ u s q) t) Ω)

theorem hasClassicalMixedDeriv_iff [NormedSpace ℝ F] (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (α : ℕ × ℕ × ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    HasClassicalMixedDeriv Ω α u t ↔
      (0 < α.1 → ∀ q ∈ Ω, ContDiffAt ℝ (α.1 : WithTop ℕ∞) (fun s ↦ u s q) t) ∧
        (0 < α.2.1 + α.2.2 →
          ContDiffOn ℝ ((α.2.1 + α.2.2 : ℕ) : WithTop ℕ∞)
            (fun q ↦ iteratedDeriv α.1 (fun s ↦ u s q) t) Ω) := by rfl

section RegularityLemmas

variable [NormedSpace ℝ F]

theorem hasClassicalMixedDeriv_zero (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (α : ℕ × ℕ × ℕ) (t : ℝ) :
    HasClassicalMixedDeriv Ω α (0 : ℝ → EuclideanSpace ℝ (Fin 2) → F) t := by
  refine ⟨fun _ _ _ ↦ contDiffAt_const, fun _ ↦ ?_⟩
  have hz : (fun q : EuclideanSpace ℝ (Fin 2) ↦
      iteratedDeriv α.1 (fun s ↦ (0 : ℝ → EuclideanSpace ℝ (Fin 2) → F) s q) t) = 0 := by
    ext q
    simp
  rw [hz]
  exact contDiffOn_const

theorem HasClassicalMixedDeriv.add {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {α : ℕ × ℕ × ℕ} {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin 2) → F} {t : ℝ}
    (h₁ : HasClassicalMixedDeriv Ω α u₁ t) (h₂ : HasClassicalMixedDeriv Ω α u₂ t) :
    HasClassicalMixedDeriv Ω α (u₁ + u₂) t := by
  refine ⟨fun hα q hq ↦ (h₁.1 hα q hq).add (h₂.1 hα q hq), fun hsp ↦ ?_⟩
  have hsum : ContDiffOn ℝ ((α.2.1 + α.2.2 : ℕ) : WithTop ℕ∞)
      (fun q ↦ iteratedDeriv α.1 (fun s ↦ u₁ s q) t +
        iteratedDeriv α.1 (fun s ↦ u₂ s q) t) Ω :=
    (h₁.2 hsp).add (h₂.2 hsp)
  refine hsum.congr fun q hq ↦ ?_
  dsimp only [Pi.add_apply]
  rcases Nat.eq_zero_or_pos α.1 with h0 | hpos
  · simp [h0]
  · exact iteratedDeriv_add (h₁.1 hpos q hq) (h₂.1 hpos q hq)

theorem HasClassicalMixedDeriv.const_smul {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {α : ℕ × ℕ × ℕ} {u : ℝ → EuclideanSpace ℝ (Fin 2) → F} {t : ℝ} (c : ℝ)
    (h : HasClassicalMixedDeriv Ω α u t) :
    HasClassicalMixedDeriv Ω α (c • u) t := by
  refine ⟨fun hα q hq ↦ (h.1 hα q hq).const_smul c, fun hsp ↦ ?_⟩
  have hsmul : ContDiffOn ℝ ((α.2.1 + α.2.2 : ℕ) : WithTop ℕ∞)
      (fun q ↦ c • iteratedDeriv α.1 (fun s ↦ u s q) t) Ω :=
    (h.2 hsp).const_smul c
  refine hsmul.congr fun q hq ↦ ?_
  dsimp only [Pi.smul_apply]
  rcases Nat.eq_zero_or_pos α.1 with h0 | hpos
  · simp [h0]
  · exact iteratedDeriv_const_smul (h.1 hpos q hq) c

theorem HasClassicalMixedDeriv.neg {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {α : ℕ × ℕ × ℕ} {u : ℝ → EuclideanSpace ℝ (Fin 2) → F} {t : ℝ}
    (h : HasClassicalMixedDeriv Ω α u t) :
    HasClassicalMixedDeriv Ω α (-u) t := by
  simpa using h.const_smul (-1 : ℝ)

private lemma contDiffOn_iteratedDeriv_fst_aux {k : ℕ} {n : WithTop ℕ∞}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hI : IsOpen I) (hΩ : IsOpen Ω)
    {V : ℝ × EuclideanSpace ℝ (Fin 2) → F}
    (hV : ContDiffOn ℝ n V (I ×ˢ Ω)) :
    ∀ {m : WithTop ℕ∞}, m + (k : WithTop ℕ∞) ≤ n →
      ContDiffOn ℝ m (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        iteratedDeriv k (fun s ↦ V (s, z.2)) z.1) (I ×ˢ Ω) := by
  induction k with
  | zero =>
    intro m hm
    simpa [iteratedDeriv_zero] using hV.of_le hm
  | succ k ih =>
    intro m hm
    have hm1 : m + 1 + (k : WithTop ℕ∞) ≤ n := by
      simpa [Nat.cast_add, add_assoc, add_comm (1 : WithTop ℕ∞)] using hm
    have ihk := ih hm1
    let ev : ((ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] F) →L[ℝ] F :=
      ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
    have hfderiv : ContDiffOn ℝ m (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun w : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          iteratedDeriv k (fun s ↦ V (s, w.2)) w.1) z
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))) (I ×ˢ Ω) :=
      ev.contDiff.comp_contDiffOn
        ((ihk.fderivWithin (hI.prod hΩ).uniqueDiffOn le_rfl).congr
          (fun z hz ↦ by rw [fderivWithin_of_isOpen (hI.prod hΩ) hz]))
    refine hfderiv.congr (fun z hz ↦ ?_)
    rw [iteratedDeriv_succ]
    have hdiff_on : DifferentiableOn ℝ (fun w : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        iteratedDeriv k (fun s ↦ V (s, w.2)) w.1) (I ×ˢ Ω) :=
      (ihk.of_le le_add_self).differentiableOn one_ne_zero
    have hd : HasFDerivAt (fun w : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        iteratedDeriv k (fun s ↦ V (s, w.2)) w.1)
        (fderiv ℝ (fun w : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          iteratedDeriv k (fun s ↦ V (s, w.2)) w.1) z) z :=
      ((hdiff_on z hz).differentiableAt ((hI.prod hΩ).mem_nhds hz)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ (s, z.2))
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    have hcomp : HasDerivAt (iteratedDeriv k (fun s ↦ V (s, z.2)))
        (fderiv ℝ (fun w : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          iteratedDeriv k (fun s ↦ V (s, w.2)) w.1) z
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))) z.1 := by
      simpa [Function.comp_def] using hd.comp_hasDerivAt z.1 hline
    exact hcomp.deriv

/-- Joint `ContDiffOn` regularity of order `n` on `I ×ˢ Ω` implies `HasClassicalMixedDeriv` for
every multi-index `α` with `multiOrder α ≤ n`. -/
theorem HasClassicalMixedDeriv.of_contDiffOn {n : ℕ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hI : IsOpen I) (hΩ : IsOpen Ω) {t : ℝ} (ht : t ∈ I)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → F}
    (hu : ContDiffOn ℝ (n : WithTop ℕ∞) (Function.uncurry u) (I ×ˢ Ω))
    {α : ℕ × ℕ × ℕ} (hα : multiOrder α ≤ n) :
    HasClassicalMixedDeriv Ω α u t := by
  refine ⟨fun hα1 q hq ↦ ?_, fun _ ↦ ?_⟩
  · have ha1 : (α.1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by
      exact_mod_cast (show α.1 ≤ n by rw [multiOrder_def] at hα; omega)
    have hcomp : ContDiffOn ℝ (α.1 : WithTop ℕ∞) (fun s ↦ u s q) I :=
      (hu.of_le ha1).comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun s hs ↦ ⟨hs, hq⟩
    exact hcomp.contDiffAt (hI.mem_nhds ht)
  · have hsum_le : ((α.2.1 + α.2.2 : ℕ) : WithTop ℕ∞) + (α.1 : WithTop ℕ∞) ≤
        (n : WithTop ℕ∞) := by
      exact_mod_cast (show α.2.1 + α.2.2 + α.1 ≤ n by rw [multiOrder_def] at hα; omega)
    have hprod := contDiffOn_iteratedDeriv_fst_aux hI hΩ hu hsum_le
    exact hprod.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun q hq ↦ ⟨ht, hq⟩

end RegularityLemmas

end HalfPlaneAndRegularity

/-! ### 3. Half-plane conormal, time-derivative, anisotropic, spatial, and inner spaces -/

section SpaceDefinitions

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Squared `L^p` conormal Sobolev norm
`‖u(t)‖_{Y_p^{l,m}}² = ∑_{α₁ ≤ l, |α| ≤ m} ‖∂^α u(t)‖_{L^p(ℝ²_+)}²`. -/
def conormalLpNormSq (δ : ℝ) (p : ℝ≥0∞) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : ℝ :=
  indexedWeightedLpNormSq halfPlaneMeasure p (indexFinset l m)
    (fun α q ↦ conormalWeight δ (q 1) ^ α.2.2) (fun α ↦ mixedPartialDeriv α u t)

theorem conormalLpNormSq_def (δ : ℝ) (p : ℝ≥0∞) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    conormalLpNormSq δ p l m u t =
      ∑ α ∈ indexFinset l m, lpNorm (conormalDeriv δ α u t) p halfPlaneMeasure ^ 2 := by
  rw [conormalLpNormSq, indexedWeightedLpNormSq_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  congr 2; ext q; exact (conormalDeriv_def δ α u t q).symm

/-- `L^p` conormal Sobolev norm `‖u(t)‖_{Y_p^{l,m}} = √(conormalLpNormSq δ p l m u t)`. -/
def conormalLpNorm (δ : ℝ) (p : ℝ≥0∞) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : ℝ :=
  indexedWeightedLpNorm halfPlaneMeasure p (indexFinset l m)
    (fun α q ↦ conormalWeight δ (q 1) ^ α.2.2) (fun α ↦ mixedPartialDeriv α u t)

theorem conormalLpNorm_def (δ : ℝ) (p : ℝ≥0∞) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    conormalLpNorm δ p l m u t = Real.sqrt (conormalLpNormSq δ p l m u t) := by rfl

/-- Classical `L^p` conormal Sobolev membership `u(t) ∈ Y_p^{l,m}(ℝ²_+)`. -/
def IsInConormalLp (δ : ℝ) (p : ℝ≥0∞) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : Prop :=
  MemIndexedWeightedLp halfPlaneMeasure p (indexFinset l m)
    (fun α ↦ HasClassicalMixedDeriv (coordHalfSpace (1 : Fin 2)) α u t)
    (fun α q ↦ conormalWeight δ (q 1) ^ α.2.2) (fun α ↦ mixedPartialDeriv α u t)

theorem isInConormalLp_iff (δ : ℝ) (p : ℝ≥0∞) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    IsInConormalLp δ p l m u t ↔
      ∀ α ∈ indexFinset l m,
        HasClassicalMixedDeriv (coordHalfSpace (1 : Fin 2)) α u t ∧
          MemLp (conormalDeriv δ α u t) p halfPlaneMeasure := by
  rw [IsInConormalLp, memIndexedWeightedLp_iff]
  refine forall₂_congr fun α _ ↦ and_congr_right fun _ ↦ ?_
  exact iff_of_eq (congrArg (MemLp · p halfPlaneMeasure)
    (funext fun q ↦ (conormalDeriv_def δ α u t q).symm))

/-- Squared `L²` conormal Sobolev norm `‖u(t)‖_{Y^{l,m}}²`. -/
def conormalL2NormSq (δ : ℝ) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : ℝ :=
  conormalLpNormSq δ 2 l m u t

theorem conormalL2NormSq_def (δ : ℝ) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    conormalL2NormSq δ l m u t =
      ∑ α ∈ indexFinset l m, spatialL2Norm (conormalDeriv δ α u t) ^ 2 := by
  simp_rw [spatialL2Norm_def]
  exact conormalLpNormSq_def δ 2 l m u t

/-- `L²` conormal Sobolev norm `‖u(t)‖_{Y^{l,m}} = √(conormalL2NormSq δ l m u t)`. -/
def conormalL2Norm (δ : ℝ) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : ℝ :=
  conormalLpNorm δ 2 l m u t

theorem conormalL2Norm_def (δ : ℝ) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    conormalL2Norm δ l m u t = Real.sqrt (conormalL2NormSq δ l m u t) := by rfl

/-- Classical `L²` conormal Sobolev membership `u(t) ∈ Y^{l,m}(ℝ²_+)`. -/
def IsInConormalL2 (δ : ℝ) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : Prop :=
  IsInConormalLp δ 2 l m u t

theorem isInConormalL2_iff (δ : ℝ) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    IsInConormalL2 δ l m u t ↔
      ∀ α ∈ indexFinset l m,
        HasClassicalMixedDeriv (coordHalfSpace (1 : Fin 2)) α u t ∧
          MemLp (conormalDeriv δ α u t) 2 halfPlaneMeasure :=
  isInConormalLp_iff δ 2 l m u t

/-- Squared `L^∞` conormal Sobolev norm `‖u(t)‖_{Y_\infty^{l,m}}²`. -/
def conormalLInfNormSq (δ : ℝ) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : ℝ :=
  conormalLpNormSq δ ∞ l m u t

theorem conormalLInfNormSq_def (δ : ℝ) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    conormalLInfNormSq δ l m u t =
      ∑ α ∈ indexFinset l m, lpNorm (conormalDeriv δ α u t) ∞ halfPlaneMeasure ^ 2 :=
  conormalLpNormSq_def δ ∞ l m u t

/-- `L^∞` conormal Sobolev norm `‖u(t)‖_{Y_\infty^{l,m}}`. -/
def conormalLInfNorm (δ : ℝ) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : ℝ :=
  conormalLpNorm δ ∞ l m u t

theorem conormalLInfNorm_def (δ : ℝ) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    conormalLInfNorm δ l m u t = Real.sqrt (conormalLInfNormSq δ l m u t) := by rfl

/-- Classical `L^∞` conormal Sobolev membership `u(t) ∈ Y_\infty^{l,m}(ℝ²_+)`. -/
def IsInConormalLInf (δ : ℝ) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : Prop :=
  IsInConormalLp δ ∞ l m u t

theorem isInConormalLInf_iff (δ : ℝ) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    IsInConormalLInf δ l m u t ↔
      ∀ α ∈ indexFinset l m,
        HasClassicalMixedDeriv (coordHalfSpace (1 : Fin 2)) α u t ∧
          MemLp (conormalDeriv δ α u t) ∞ halfPlaneMeasure :=
  isInConormalLp_iff δ ∞ l m u t

/-- Squared pure-time `L^p` norm `‖u(t)‖_{Y_p^l}² = ∑_{τ ≤ l} ‖∂_t^τ u(t)‖_{L^p(ℝ²_+)}²`. -/
def timeLpNormSq (p : ℝ≥0∞) (l : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : ℝ :=
  indexedWeightedLpNormSq halfPlaneMeasure p (Finset.range (l + 1))
    (fun _ _ ↦ 1) (fun τ ↦ mixedPartialDeriv (τ, 0, 0) u t)

theorem timeLpNormSq_def (p : ℝ≥0∞) (l : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    timeLpNormSq p l u t =
      ∑ τ ∈ Finset.range (l + 1),
        lpNorm (mixedPartialDeriv (τ, 0, 0) u t) p halfPlaneMeasure ^ 2 := by
  simp [timeLpNormSq, indexedWeightedLpNormSq_def]

/-- Pure-time `L^p` norm `‖u(t)‖_{Y_p^l} = √(timeLpNormSq p l u t)`. -/
def timeLpNorm (p : ℝ≥0∞) (l : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : ℝ :=
  indexedWeightedLpNorm halfPlaneMeasure p (Finset.range (l + 1))
    (fun _ _ ↦ 1) (fun τ ↦ mixedPartialDeriv (τ, 0, 0) u t)

theorem timeLpNorm_def (p : ℝ≥0∞) (l : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    timeLpNorm p l u t = Real.sqrt (timeLpNormSq p l u t) := by rfl

/-- Classical pure-time `L^p` membership `u(t) ∈ Y_p^l(ℝ²_+)`. -/
def IsInTimeLp (p : ℝ≥0∞) (l : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : Prop :=
  MemIndexedWeightedLp halfPlaneMeasure p (Finset.range (l + 1))
    (fun τ ↦ HasClassicalMixedDeriv (coordHalfSpace (1 : Fin 2)) (τ, 0, 0) u t)
    (fun _ _ ↦ 1) (fun τ ↦ mixedPartialDeriv (τ, 0, 0) u t)

theorem isInTimeLp_iff (p : ℝ≥0∞) (l : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    IsInTimeLp p l u t ↔
      ∀ τ ∈ Finset.range (l + 1),
        HasClassicalMixedDeriv (coordHalfSpace (1 : Fin 2)) (τ, 0, 0) u t ∧
          MemLp (mixedPartialDeriv (τ, 0, 0) u t) p halfPlaneMeasure := by
  simp [IsInTimeLp, memIndexedWeightedLp_iff]

/-- Squared pure-time `Y^l(ℝ²_+)` norm `‖u(t)‖_{Y^l}²`. -/
def timeL2NormSq (l : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : ℝ :=
  timeLpNormSq 2 l u t

theorem timeL2NormSq_def (l : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    timeL2NormSq l u t =
      ∑ τ ∈ Finset.range (l + 1), spatialL2Norm (mixedPartialDeriv (τ, 0, 0) u t) ^ 2 := by
  simp_rw [spatialL2Norm_def]
  exact timeLpNormSq_def 2 l u t

/-- Pure-time `Y^l(ℝ²_+)` norm `‖u(t)‖_{Y^l}`. -/
def timeL2Norm (l : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : ℝ :=
  timeLpNorm 2 l u t

theorem timeL2Norm_def (l : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    timeL2Norm l u t = Real.sqrt (timeL2NormSq l u t) := by rfl

/-- Classical pure-time membership `u(t) ∈ Y^l(ℝ²_+)`. -/
def IsInTimeL2 (l : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : Prop :=
  IsInTimeLp 2 l u t

theorem isInTimeL2_iff (l : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    IsInTimeL2 l u t ↔
      ∀ τ ∈ Finset.range (l + 1),
        HasClassicalMixedDeriv (coordHalfSpace (1 : Fin 2)) (τ, 0, 0) u t ∧
          MemLp (mixedPartialDeriv (τ, 0, 0) u t) 2 halfPlaneMeasure :=
  isInTimeLp_iff 2 l u t

/-- Squared pure-time `Y_\infty^l(ℝ²_+)` norm `‖u(t)‖_{Y_\infty^l}²`. -/
def timeLInfNormSq (l : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : ℝ :=
  timeLpNormSq ∞ l u t

theorem timeLInfNormSq_def (l : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    timeLInfNormSq l u t =
      ∑ τ ∈ Finset.range (l + 1),
        lpNorm (mixedPartialDeriv (τ, 0, 0) u t) ∞ halfPlaneMeasure ^ 2 :=
  timeLpNormSq_def ∞ l u t

/-- Pure-time `Y_\infty^l(ℝ²_+)` norm `‖u(t)‖_{Y_\infty^l}`. -/
def timeLInfNorm (l : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : ℝ :=
  timeLpNorm ∞ l u t

theorem timeLInfNorm_def (l : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    timeLInfNorm l u t = Real.sqrt (timeLInfNormSq l u t) := by rfl

/-- Classical pure-time membership `u(t) ∈ Y_\infty^l(ℝ²_+)`. -/
def IsInTimeLInf (l : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : Prop :=
  IsInTimeLp ∞ l u t

theorem isInTimeLInf_iff (l : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    IsInTimeLInf l u t ↔
      ∀ τ ∈ Finset.range (l + 1),
        HasClassicalMixedDeriv (coordHalfSpace (1 : Fin 2)) (τ, 0, 0) u t ∧
          MemLp (mixedPartialDeriv (τ, 0, 0) u t) ∞ halfPlaneMeasure :=
  isInTimeLp_iff ∞ l u t

/-- Squared anisotropic Sobolev norm `‖u(t)‖_{\overline{H}^{l,m}}²`. -/
def anisotropicHNormSq (l m : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : ℝ :=
  indexedWeightedLpNormSq halfPlaneMeasure 2 (indexFinset l m)
    (fun _ _ ↦ 1) (fun α ↦ mixedPartialDeriv α u t)

theorem anisotropicHNormSq_def (l m : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    anisotropicHNormSq l m u t =
      ∑ α ∈ indexFinset l m, spatialL2Norm (mixedPartialDeriv α u t) ^ 2 := by
  simp [anisotropicHNormSq, indexedWeightedLpNormSq_def, spatialL2Norm_def]

/-- Anisotropic Sobolev norm `‖u(t)‖_{\overline{H}^{l,m}}`. -/
def anisotropicHNorm (l m : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : ℝ :=
  indexedWeightedLpNorm halfPlaneMeasure 2 (indexFinset l m)
    (fun _ _ ↦ 1) (fun α ↦ mixedPartialDeriv α u t)

theorem anisotropicHNorm_def (l m : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    anisotropicHNorm l m u t = Real.sqrt (anisotropicHNormSq l m u t) := by rfl

/-- Classical anisotropic Sobolev membership `u(t) ∈ \overline{H}^{l,m}(ℝ²_+)`. -/
def IsInAnisotropicH (l m : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : Prop :=
  MemIndexedWeightedLp halfPlaneMeasure 2 (indexFinset l m)
    (fun α ↦ HasClassicalMixedDeriv (coordHalfSpace (1 : Fin 2)) α u t)
    (fun _ _ ↦ 1) (fun α ↦ mixedPartialDeriv α u t)

theorem isInAnisotropicH_iff (l m : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    IsInAnisotropicH l m u t ↔
      ∀ α ∈ indexFinset l m,
        HasClassicalMixedDeriv (coordHalfSpace (1 : Fin 2)) α u t ∧
          MemLp (mixedPartialDeriv α u t) 2 halfPlaneMeasure := by
  simp [IsInAnisotropicH, memIndexedWeightedLp_iff]

/-- Squared classical spatial Sobolev norm
`‖f‖_{H^m}² = ∑_{α₂ + α₃ ≤ m} ‖∂_x^{α₂} ∂_y^{α₃} f‖_2²`. -/
def spatialHNormSq (m : ℕ) (f : EuclideanSpace ℝ (Fin 2) → F) : ℝ :=
  indexedWeightedLpNormSq halfPlaneMeasure 2 (indexFinset 0 m)
    (fun _ _ ↦ 1) (fun α ↦ partialX^[α.2.1] (partialY^[α.2.2] f))

theorem spatialHNormSq_def (m : ℕ) (f : EuclideanSpace ℝ (Fin 2) → F) :
    spatialHNormSq m f =
      ∑ α ∈ indexFinset 0 m, spatialL2Norm (partialX^[α.2.1] (partialY^[α.2.2] f)) ^ 2 := by
  simp [spatialHNormSq, indexedWeightedLpNormSq_def, spatialL2Norm_def]

/-- Classical spatial Sobolev norm `‖f‖_{H^m} = √(spatialHNormSq m f)`. -/
def spatialHNorm (m : ℕ) (f : EuclideanSpace ℝ (Fin 2) → F) : ℝ :=
  indexedWeightedLpNorm halfPlaneMeasure 2 (indexFinset 0 m)
    (fun _ _ ↦ 1) (fun α ↦ partialX^[α.2.1] (partialY^[α.2.2] f))

theorem spatialHNorm_def (m : ℕ) (f : EuclideanSpace ℝ (Fin 2) → F) :
    spatialHNorm m f = Real.sqrt (spatialHNormSq m f) := by rfl

/-- Classical spatial Sobolev membership `f ∈ H^m(ℝ²_+)`: requires `f ∈ C^m(ℝ²_+)` (when
`m ≥ 1`) and `∂_x^{α₂} ∂_y^{α₃} f ∈ L²(ℝ²_+)` for all `α₂ + α₃ ≤ m`. -/
def IsInSpatialH (m : ℕ) (f : EuclideanSpace ℝ (Fin 2) → F) : Prop :=
  MemIndexedWeightedLp halfPlaneMeasure 2 (indexFinset 0 m)
    (fun α ↦ HasClassicalMixedDeriv (coordHalfSpace (1 : Fin 2)) α (fun _ ↦ f) 0)
    (fun _ _ ↦ 1) (fun α ↦ partialX^[α.2.1] (partialY^[α.2.2] f))

theorem isInSpatialH_iff (m : ℕ) (f : EuclideanSpace ℝ (Fin 2) → F) :
    IsInSpatialH m f ↔
      ∀ α ∈ indexFinset 0 m,
        (0 < α.2.1 + α.2.2 →
          ContDiffOn ℝ ((α.2.1 + α.2.2 : ℕ) : WithTop ℕ∞) f (coordHalfSpace (1 : Fin 2))) ∧
          MemLp (partialX^[α.2.1] (partialY^[α.2.2] f)) 2 halfPlaneMeasure := by
  rw [IsInSpatialH, memIndexedWeightedLp_iff]
  refine forall₂_congr fun α hα ↦ ?_
  have ha1 : α.1 = 0 := Nat.eq_zero_of_le_zero (mem_indexFinset_iff.mp hα).1
  simp [HasClassicalMixedDeriv, ha1, iteratedDeriv_zero]

theorem isInSpatialH_zero_iff (f : EuclideanSpace ℝ (Fin 2) → F) :
    IsInSpatialH 0 f ↔ MemLp f 2 halfPlaneMeasure := by
  rw [isInSpatialH_iff, indexFinset_zero_zero]
  simp

theorem isInSpatialH_iff_contDiffOn {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin 2) → F) :
    IsInSpatialH m f ↔
      ContDiffOn ℝ (m : WithTop ℕ∞) f (coordHalfSpace (1 : Fin 2)) ∧
        ∀ α ∈ indexFinset 0 m,
          MemLp (partialX^[α.2.1] (partialY^[α.2.2] f)) 2 halfPlaneMeasure := by
  rw [isInSpatialH_iff]
  constructor
  · intro h
    have hmem : (0, m, 0) ∈ indexFinset 0 m := by
      rw [mem_indexFinset_iff, multiOrder_def]
      exact ⟨le_rfl, by simp⟩
    have hcd := (h (0, m, 0) hmem).1 (by dsimp only; omega)
    exact ⟨by simpa using hcd, fun α hα ↦ (h α hα).2⟩
  · rintro ⟨hcd, hmem⟩ α hα
    refine ⟨fun _ ↦ hcd.of_le ?_, hmem α hα⟩
    have hord := (mem_indexFinset_iff.mp hα).2
    rw [multiOrder_def] at hord
    exact_mod_cast (by omega : α.2.1 + α.2.2 ≤ m)

/-- Squared parabolic tangential norm
`|||u(t)|||_m² = ∑_{2α₁ + α₂ ≤ m} ‖∂_x^{α₂} ∂_t^{α₁} u(t)‖_2²`. -/
def parabolicTangentialNormSq (m : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : ℝ :=
  indexedWeightedLpNormSq halfPlaneMeasure 2 (parabolicIndexFinset m)
    (fun _ _ ↦ 1) (fun α ↦ mixedPartialDeriv α u t)

theorem parabolicTangentialNormSq_def (m : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F)
    (t : ℝ) :
    parabolicTangentialNormSq m u t =
      ∑ α ∈ parabolicIndexFinset m, spatialL2Norm (mixedPartialDeriv α u t) ^ 2 := by
  simp [parabolicTangentialNormSq, indexedWeightedLpNormSq_def, spatialL2Norm_def]

/-- Parabolic tangential norm `|||u(t)|||_m = √(parabolicTangentialNormSq m u t)`. -/
def parabolicTangentialNorm (m : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : ℝ :=
  indexedWeightedLpNorm halfPlaneMeasure 2 (parabolicIndexFinset m)
    (fun _ _ ↦ 1) (fun α ↦ mixedPartialDeriv α u t)

theorem parabolicTangentialNorm_def (m : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    parabolicTangentialNorm m u t = Real.sqrt (parabolicTangentialNormSq m u t) := by rfl

/-- Classical membership predicate for parabolic tangential energy. -/
def IsInParabolicTangential (m : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : Prop :=
  MemIndexedWeightedLp halfPlaneMeasure 2 (parabolicIndexFinset m)
    (fun α ↦ HasClassicalMixedDeriv (coordHalfSpace (1 : Fin 2)) α u t)
    (fun _ _ ↦ 1) (fun α ↦ mixedPartialDeriv α u t)

theorem isInParabolicTangential_iff (m : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    IsInParabolicTangential m u t ↔
      ∀ α ∈ parabolicIndexFinset m,
        HasClassicalMixedDeriv (coordHalfSpace (1 : Fin 2)) α u t ∧
          MemLp (mixedPartialDeriv α u t) 2 halfPlaneMeasure := by
  simp [IsInParabolicTangential, memIndexedWeightedLp_iff]

/-- Squared weighted inner conormal norm
`‖u(t)‖_{Z^{l,m}_s}² = ∑_{α₁ ≤ l, |α| ≤ m} ‖(1 + y)^s \widehat{∂}^α u(t)‖_2²` with `y = p 1`. -/
def innerWeightedConormalL2NormSq (δ s : ℝ) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : ℝ :=
  indexedWeightedLpNormSq halfPlaneMeasure 2 (indexFinset l m)
    (fun α p ↦ (1 + p 1) ^ s * (δ * p 1) ^ α.2.2) (fun α ↦ mixedPartialDeriv α u t)

theorem innerWeightedConormalL2NormSq_def (δ s : ℝ) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    innerWeightedConormalL2NormSq δ s l m u t =
      ∑ α ∈ indexFinset l m,
        spatialL2Norm (fun p ↦ (1 + p 1) ^ s • innerConormalDeriv δ α u t p) ^ 2 := by
  rw [innerWeightedConormalL2NormSq, indexedWeightedLpNormSq_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [spatialL2Norm_def]
  congr 2; ext p; rw [innerConormalDeriv_def, smul_smul]

/-- Weighted inner conormal norm
`‖u(t)‖_{Z^{l,m}_s} = √(innerWeightedConormalL2NormSq δ s l m u t)`. -/
def innerWeightedConormalL2Norm (δ s : ℝ) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) : ℝ :=
  indexedWeightedLpNorm halfPlaneMeasure 2 (indexFinset l m)
    (fun α p ↦ (1 + p 1) ^ s * (δ * p 1) ^ α.2.2) (fun α ↦ mixedPartialDeriv α u t)

theorem innerWeightedConormalL2Norm_def (δ s : ℝ) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    innerWeightedConormalL2Norm δ s l m u t =
      Real.sqrt (innerWeightedConormalL2NormSq δ s l m u t) := by rfl

/-- Classical membership predicate `u(t) ∈ Z^{l,m}_s(ℝ²_+)` requiring mixed classical regularity
and `(1 + y)^s \widehat{∂}^α u(t) ∈ L²(ℝ²_+)` with `y = p 1`. -/
def IsInInnerConormalL2 (δ s : ℝ) (l m : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F)
    (t : ℝ) : Prop :=
  MemIndexedWeightedLp halfPlaneMeasure 2 (indexFinset l m)
    (fun α ↦ HasClassicalMixedDeriv (coordHalfSpace (1 : Fin 2)) α u t)
    (fun α p ↦ (1 + p 1) ^ s * (δ * p 1) ^ α.2.2) (fun α ↦ mixedPartialDeriv α u t)

theorem isInInnerConormalL2_iff (δ s : ℝ) (l m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    IsInInnerConormalL2 δ s l m u t ↔
      ∀ α ∈ indexFinset l m,
        HasClassicalMixedDeriv (coordHalfSpace (1 : Fin 2)) α u t ∧
          MemLp (fun p ↦ (1 + p 1) ^ s • innerConormalDeriv δ α u t p) 2 halfPlaneMeasure := by
  rw [IsInInnerConormalL2, memIndexedWeightedLp_iff]
  refine forall₂_congr fun α _ ↦ and_congr_right fun _ ↦ ?_
  exact iff_of_eq (congrArg (MemLp · 2 halfPlaneMeasure)
    (funext fun p ↦ by rw [innerConormalDeriv_def, smul_smul]))

end SpaceDefinitions

/-! ### 4. Structural relations, monotonicity, and embeddings -/

section EmbeddingsAndMonotonicity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem spatialHNormSq_eq_anisotropicHNormSq_zero (m : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → F) :
    spatialHNormSq m f = anisotropicHNormSq 0 m (fun _ ↦ f) 0 := by
  rw [spatialHNormSq_def, anisotropicHNormSq_def]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have ha1 : α.1 = 0 := Nat.eq_zero_of_le_zero (mem_indexFinset_iff.mp hα).1
  rw [mixedPartialDeriv_def, ha1]
  simp only [iteratedDeriv_zero]

theorem isInSpatialH_iff_isInAnisotropicH_zero (m : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → F) :
    IsInSpatialH m f ↔ IsInAnisotropicH 0 m (fun _ ↦ f) 0 := by
  rw [isInSpatialH_iff, isInAnisotropicH_iff]
  refine forall₂_congr fun α hα ↦ ?_
  have ha1 : α.1 = 0 := Nat.eq_zero_of_le_zero (mem_indexFinset_iff.mp hα).1
  simp [HasClassicalMixedDeriv, mixedPartialDeriv_def, ha1, iteratedDeriv_zero]

theorem conormalLpNormSq_mono {δ : ℝ} {p : ℝ≥0∞} {l₁ l₂ m₁ m₂ : ℕ}
    (hl : l₁ ≤ l₂) (hm : m₁ ≤ m₂) (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    conormalLpNormSq δ p l₁ m₁ u t ≤ conormalLpNormSq δ p l₂ m₂ u t :=
  indexedWeightedLpNormSq_mono_finset halfPlaneMeasure p (indexFinset_mono hl hm) _ _

theorem IsInConormalLp.mono {δ : ℝ} {p : ℝ≥0∞} {l₁ l₂ m₁ m₂ : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → F} {t : ℝ}
    (hu : IsInConormalLp δ p l₂ m₂ u t) (hl : l₁ ≤ l₂) (hm : m₁ ≤ m₂) :
    IsInConormalLp δ p l₁ m₁ u t :=
  hu.mono_finset (indexFinset_mono hl hm)

private lemma timeIndex_mem_indexFinset {τ l m : ℕ} (hτ : τ < l + 1) (hlm : l ≤ m) :
    (τ, 0, 0) ∈ indexFinset l m := by
  rw [mem_indexFinset_iff, multiOrder_def]
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

theorem timeLpNormSq_le_conormalLpNormSq (δ : ℝ) (p : ℝ≥0∞) {l m : ℕ} (hlm : l ≤ m)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    timeLpNormSq p l u t ≤ conormalLpNormSq δ p l m u t := by
  have hsub : (Finset.range (l + 1)).image (fun τ ↦ (τ, 0, 0)) ⊆ indexFinset l m := by
    intro α hα
    rcases Finset.mem_image.mp hα with ⟨τ, hτ, rfl⟩
    exact timeIndex_mem_indexFinset (Finset.mem_range.mp hτ) hlm
  calc timeLpNormSq p l u t
      = ∑ τ ∈ Finset.range (l + 1),
          lpNorm (conormalDeriv δ (τ, 0, 0) u t) p halfPlaneMeasure ^ 2 := by
        rw [timeLpNormSq_def]
        refine Finset.sum_congr rfl fun τ _ ↦ congrArg (lpNorm · p halfPlaneMeasure ^ 2) ?_
        ext q; exact (conormalDeriv_alpha3_zero δ τ 0 u t q).symm
    _ = ∑ α ∈ (Finset.range (l + 1)).image (fun τ ↦ (τ, 0, 0)),
          lpNorm (conormalDeriv δ α u t) p halfPlaneMeasure ^ 2 := by
        rw [Finset.sum_image]; intro τ₁ _ τ₂ _ h; exact congrArg Prod.fst h
    _ ≤ conormalLpNormSq δ p l m u t := by
        rw [conormalLpNormSq_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _

theorem IsInConormalLp.isInTimeLp {δ : ℝ} {p : ℝ≥0∞} {l m : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → F} {t : ℝ}
    (hu : IsInConormalLp δ p l m u t) (hlm : l ≤ m) :
    IsInTimeLp p l u t := by
  rw [isInConormalLp_iff] at hu; rw [isInTimeLp_iff]
  intro τ hτ
  have hα := hu (τ, 0, 0) (timeIndex_mem_indexFinset (Finset.mem_range.mp hτ) hlm)
  have heq : conormalDeriv δ (τ, 0, 0) u t = mixedPartialDeriv (τ, 0, 0) u t := by
    ext q; exact conormalDeriv_alpha3_zero δ τ 0 u t q
  exact ⟨hα.1, by simpa [heq] using hα.2⟩

private lemma parabolicIndexFinset_subset (m : ℕ) :
    parabolicIndexFinset m ⊆ indexFinset m m := by
  intro α hα
  rw [mem_parabolicIndexFinset_iff] at hα
  rw [mem_indexFinset_iff, multiOrder_def]
  omega

theorem parabolicTangentialNormSq_le_anisotropicHNormSq (m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → F) (t : ℝ) :
    parabolicTangentialNormSq m u t ≤ anisotropicHNormSq m m u t :=
  indexedWeightedLpNormSq_mono_finset halfPlaneMeasure 2 (parabolicIndexFinset_subset m) _ _

theorem IsInAnisotropicH.isInParabolicTangential {m : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → F} {t : ℝ}
    (hu : IsInAnisotropicH m m u t) :
    IsInParabolicTangential m u t :=
  hu.mono_finset (parabolicIndexFinset_subset m)

private lemma innerWeight_aestronglyMeasurable {δ s₁ s₂ : ℝ} {α : ℕ × ℕ × ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → F} {t : ℝ}
    (hmem : MemLp (fun p ↦ ((1 + p 1) ^ s₂ * (δ * p 1) ^ α.2.2) • mixedPartialDeriv α u t p)
      2 halfPlaneMeasure) :
    AEStronglyMeasurable
      (fun p ↦ ((1 + p 1) ^ s₁ * (δ * p 1) ^ α.2.2) • mixedPartialDeriv α u t p)
      halfPlaneMeasure := by
  have hsplit : (fun p : EuclideanSpace ℝ (Fin 2) ↦
      ((1 + p 1) ^ s₁ * (δ * p 1) ^ α.2.2) • mixedPartialDeriv α u t p) =ᵐ[halfPlaneMeasure]
      fun p ↦ (1 + p 1) ^ (s₁ - s₂) •
        (((1 + p 1) ^ s₂ * (δ * p 1) ^ α.2.2) • mixedPartialDeriv α u t p) := by
    filter_upwards [ae_restrict_mem (measurableSet_coordHalfSpace (1 : Fin 2))] with p hp
    rw [mem_coordHalfSpace] at hp
    have hpos : 0 < 1 + p 1 := by linarith
    rw [smul_smul, ← mul_assoc, ← Real.rpow_add hpos, sub_add_cancel]
  refine AEStronglyMeasurable.congr ?_ hsplit.symm
  have hm_pow : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ (1 + p 1) ^ (s₁ - s₂)) :=
    (measurable_const.add
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable).pow_const _
  exact hm_pow.aestronglyMeasurable.smul hmem.aestronglyMeasurable

private lemma innerWeight_abs_le {δ s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (α : ℕ × ℕ × ℕ) :
    ∀ᵐ p ∂halfPlaneMeasure,
      |(1 + p 1) ^ s₁ * (δ * p 1) ^ α.2.2| ≤ |(1 + p 1) ^ s₂ * (δ * p 1) ^ α.2.2| := by
  filter_upwards [ae_restrict_mem (measurableSet_coordHalfSpace (1 : Fin 2))] with p hp
  rw [mem_coordHalfSpace] at hp
  have h1le : 1 ≤ 1 + p 1 := by linarith
  have hpow : (1 + p 1) ^ s₁ ≤ (1 + p 1) ^ s₂ := Real.rpow_le_rpow_of_exponent_le h1le hs
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)

theorem innerWeightedConormalL2NormSq_mono {δ s₁ s₂ : ℝ} {l₁ l₂ m₁ m₂ : ℕ}
    (hs : s₁ ≤ s₂) (hl : l₁ ≤ l₂) (hm : m₁ ≤ m₂)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → F} {t : ℝ}
    (hu : IsInInnerConormalL2 δ s₂ l₂ m₂ u t) :
    innerWeightedConormalL2NormSq δ s₁ l₁ m₁ u t ≤
      innerWeightedConormalL2NormSq δ s₂ l₂ m₂ u t := by
  have hsub := hu.mono_finset (indexFinset_mono hl hm)
  have hle_w :
      innerWeightedConormalL2NormSq δ s₁ l₁ m₁ u t ≤
        innerWeightedConormalL2NormSq δ s₂ l₁ m₁ u t :=
    indexedWeightedLpNormSq_mono_weight
      (fun α hα ↦ innerWeight_aestronglyMeasurable (hsub α hα).2)
      (fun α _ ↦ innerWeight_abs_le hs α) (fun α hα ↦ (hsub α hα).2)
  exact hle_w.trans (indexedWeightedLpNormSq_mono_finset halfPlaneMeasure 2
    (indexFinset_mono hl hm) _ _)

theorem IsInInnerConormalL2.mono {δ s₁ s₂ : ℝ} {l₁ l₂ m₁ m₂ : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → F} {t : ℝ}
    (hu : IsInInnerConormalL2 δ s₂ l₂ m₂ u t) (hs : s₁ ≤ s₂) (hl : l₁ ≤ l₂) (hm : m₁ ≤ m₂) :
    IsInInnerConormalL2 δ s₁ l₁ m₁ u t := by
  have hsub := hu.mono_finset (indexFinset_mono hl hm)
  exact hsub.mono_weight zero_le_one
    (fun α hα ↦ innerWeight_aestronglyMeasurable (hsub α hα).2)
    (fun α _ ↦ by simpa using innerWeight_abs_le hs α)

private lemma conormalWeight_aestronglyMeasurable {δ : ℝ} {α : ℕ × ℕ × ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → F} {t : ℝ}
    (huα : MemLp (fun p ↦ (1 : ℝ) • mixedPartialDeriv α u t p) 2 halfPlaneMeasure) :
    AEStronglyMeasurable
      (fun p ↦ (conormalWeight δ (p 1) ^ α.2.2) • mixedPartialDeriv α u t p)
      halfPlaneMeasure := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ conormalWeight δ (p 1) ^ α.2.2) :=
    ((contDiff_conormalWeight δ).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).pow α.2.2
  have hu' : MemLp (mixedPartialDeriv α u t) 2 halfPlaneMeasure := by simpa using huα
  exact hcont.aestronglyMeasurable.smul hu'.aestronglyMeasurable

private lemma conormalWeight_pow_abs_le {δ : ℝ} (hδ : 0 ≤ δ) {l m : ℕ} {α : ℕ × ℕ × ℕ}
    (hα : α ∈ indexFinset l m) :
    ∀ᵐ p ∂halfPlaneMeasure,
      |conormalWeight δ (p 1) ^ α.2.2| ≤ (max 1 δ) ^ m * |(1 : ℝ)| := by
  have hord : α.2.2 ≤ m := by
    have hmem := (mem_indexFinset_iff.mp hα).2; rw [multiOrder_def] at hmem; omega
  filter_upwards [ae_restrict_mem (measurableSet_coordHalfSpace (1 : Fin 2))] with p hp
  rw [mem_coordHalfSpace] at hp
  have hw0 : 0 ≤ conormalWeight δ (p 1) := conormalWeight_nonneg hδ hp.le
  have hwle : conormalWeight δ (p 1) ≤ max 1 δ :=
    (conormalWeight_le_const hδ hp.le).trans (le_max_right 1 δ)
  have hpow : conormalWeight δ (p 1) ^ α.2.2 ≤ (max 1 δ) ^ m :=
    (pow_le_pow_left₀ hw0 hwle α.2.2).trans (pow_le_pow_right₀ (le_max_left 1 δ) hord)
  rw [abs_of_nonneg (pow_nonneg hw0 α.2.2), abs_one, mul_one]
  exact hpow

/-- Embedding `‖u(t)‖_{Y^{l,m}}² ≤ (max 1 δ)^{2m} ‖u(t)‖_{\overline{H}^{l,m}}²` for `δ ≥ 0`. -/
theorem conormalL2NormSq_le_mul_anisotropicHNormSq {δ : ℝ} (hδ : 0 ≤ δ) (l m : ℕ)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → F} {t : ℝ}
    (hu : IsInAnisotropicH l m u t) :
    conormalL2NormSq δ l m u t ≤ (max 1 δ) ^ (2 * m) * anisotropicHNormSq l m u t := by
  have hC : 0 ≤ (max 1 δ) ^ m := pow_nonneg (by positivity) m
  have hle := indexedWeightedLpNormSq_le_mul_of_bound hC
    (fun α hα ↦ conormalWeight_aestronglyMeasurable (hu α hα).2)
    (fun α hα ↦ conormalWeight_pow_abs_le hδ hα) (fun α hα ↦ (hu α hα).2)
  have hpow : ((max 1 δ) ^ m) ^ 2 = (max 1 δ) ^ (2 * m) := by rw [← pow_mul, mul_comm m 2]
  simpa [conormalL2NormSq, conormalLpNormSq, anisotropicHNormSq, hpow] using hle

theorem IsInAnisotropicH.isInConormalL2 {δ : ℝ} (hδ : 0 ≤ δ) {l m : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → F} {t : ℝ}
    (hu : IsInAnisotropicH l m u t) :
    IsInConormalL2 δ l m u t :=
  hu.mono_weight (pow_nonneg (by positivity) m)
    (fun α hα ↦ conormalWeight_aestronglyMeasurable (hu α hα).2)
    (fun α hα ↦ conormalWeight_pow_abs_le hδ hα)

end EmbeddingsAndMonotonicity

/-! ### 5. Bochner time-interval norms `L^∞(0, T)` and `L²(0, T)` -/

section BochnerTime

/-- Time-interval `L^∞(0, T)` norm of a scalar trajectory `φ : ℝ → ℝ`. -/
def timeSupNorm (T : ℝ) (φ : ℝ → ℝ) : ℝ :=
  lpNorm φ ∞ (volume.restrict (Icc 0 T))

theorem timeSupNorm_def (T : ℝ) (φ : ℝ → ℝ) :
    timeSupNorm T φ = lpNorm φ ∞ (volume.restrict (Icc 0 T)) := by rfl

theorem timeSupNorm_mono_right {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) (φ : ℝ → ℝ)
    (hφ : MemLp φ ∞ (volume.restrict (Icc 0 T₂))) :
    timeSupNorm T₁ φ ≤ timeSupNorm T₂ φ := by
  rw [timeSupNorm_def, timeSupNorm_def, ← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hφ.eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono (Icc_subset_Icc_right hT) le_rfl))

/-- Squared time-interval `L²(0, T)` norm of a scalar trajectory `φ : ℝ → ℝ`. -/
def timeL2IntervalNormSq (T : ℝ) (φ : ℝ → ℝ) : ℝ :=
  lpNorm φ 2 (volume.restrict (Icc 0 T)) ^ 2

theorem timeL2IntervalNormSq_def (T : ℝ) (φ : ℝ → ℝ) :
    timeL2IntervalNormSq T φ = lpNorm φ 2 (volume.restrict (Icc 0 T)) ^ 2 := by rfl

/-- Time-interval `L²(0, T)` norm of a scalar trajectory `φ : ℝ → ℝ`. -/
def timeL2IntervalNorm (T : ℝ) (φ : ℝ → ℝ) : ℝ :=
  lpNorm φ 2 (volume.restrict (Icc 0 T))

theorem timeL2IntervalNorm_def (T : ℝ) (φ : ℝ → ℝ) :
    timeL2IntervalNorm T φ = lpNorm φ 2 (volume.restrict (Icc 0 T)) := by rfl

theorem timeL2IntervalNormSq_eq_intervalIntegral {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (Icc 0 T))) :
    timeL2IntervalNormSq T φ = ∫ t in (0 : ℝ)..T, (φ t) ^ 2 := by
  have hsq := indexedWeightedLpNormSq_two_eq_sum_integral (ι := Unit)
    (μ := volume.restrict (Icc 0 T)) (S := {()}) (w := fun _ _ ↦ (1 : ℝ)) (D := fun _ ↦ φ)
    (fun _ _ ↦ by simpa using hφ)
  have hlp : timeL2IntervalNormSq T φ = ∫ t in Icc 0 T, (φ t) ^ 2 := by
    simpa [timeL2IntervalNormSq_def, indexedWeightedLpNormSq_def, Real.norm_eq_abs, sq_abs]
      using hsq
  rw [hlp, intervalIntegral.integral_of_le hT, MeasureTheory.integral_Icc_eq_integral_Ioc]

end BochnerTime

/-! ### 6. Non-degeneracy and classical-Sobolev sharpness witnesses -/

section Witness

private def gaussianHalfPlaneProfile (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-((p 0) ^ 2 + (p 1) ^ 2))

private lemma contDiff_gaussianHalfPlaneProfile :
    ContDiff ℝ (⊤ : ℕ∞) gaussianHalfPlaneProfile := by
  refine Real.contDiff_exp.comp (ContDiff.neg ?_)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)

private lemma memLp_gaussian_base :
    MemLp gaussianHalfPlaneProfile 2 halfPlaneMeasure := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hint1 : Integrable (fun t : ℝ ↦ Real.exp (-2 * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  have hint_prod : Integrable (fun q : ℝ × ℝ ↦
      Real.exp (-2 * q.1 ^ 2) * Real.exp (-2 * q.2 ^ 2)) volume :=
    hint1.mul_prod hint1
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-2 * (p 0) ^ 2) * Real.exp (-2 * (p 1) ^ 2)) volume :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint_prod
  have h_enorm : ∀ p : EuclideanSpace ℝ (Fin 2),
      ‖gaussianHalfPlaneProfile p‖ₑ ^ (2 : ℝ≥0∞).toReal =
        ‖Real.exp (-2 * (p 0) ^ 2) * Real.exp (-2 * (p 1) ^ 2)‖ₑ := by
    intro p
    rw [ENNReal.toReal_ofNat, gaussianHalfPlaneProfile, Real.eNorm_eq_ofReal_abs,
      Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)),
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), Real.rpow_two,
      ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    push_cast
    ring
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    contDiff_gaussianHalfPlaneProfile.continuous.aestronglyMeasurable, halfPlaneMeasure_def]
  have hfin : (∫⁻ p : EuclideanSpace ℝ (Fin 2),
      ‖Real.exp (-2 * (p 0) ^ 2) * Real.exp (-2 * (p 1) ^ 2)‖ₑ
        ∂(volume.restrict (coordHalfSpace (1 : Fin 2)))) < (⊤ : ℝ≥0∞) :=
    hint.integrableOn.2
  simpa only [h_enorm] using hfin

/-- Non-trivial Gaussian test profile showing `spatialL2Norm` is strictly positive on `ℝ²_+`. -/
theorem spatialL2Norm_gaussian_pos :
    0 < spatialL2Norm (fun p : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-((p 0) ^ 2 + (p 1) ^ 2))) := by
  change 0 < spatialL2Norm gaussianHalfPlaneProfile
  rw [spatialL2Norm_def]
  by_contra hle
  push Not at hle
  have h0 : lpNorm gaussianHalfPlaneProfile 2 halfPlaneMeasure = 0 :=
    le_antisymm hle lpNorm_nonneg
  rw [lpNorm_eq_zero memLp_gaussian_base (by norm_num)] at h0
  have h_ae : ∀ᵐ p ∂halfPlaneMeasure, gaussianHalfPlaneProfile p ≠ 0 :=
    Filter.Eventually.of_forall fun p ↦ (Real.exp_pos _).ne'
  have h_false : ∀ᵐ p ∂halfPlaneMeasure, False := by
    filter_upwards [h0, h_ae] with p hp0 hpne
    exact hpne hp0
  have h_univ : halfPlaneMeasure Set.univ = 0 := by
    simpa [ae_iff] using h_false
  exact halfPlaneMeasure_ne_zero (Measure.measure_univ_eq_zero.mp h_univ)

private lemma partial_gaussianHalfPlaneProfile (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    PaperLib.Analysis.PDE.partialDeriv i gaussianHalfPlaneProfile p =
      (-2 * p i) * gaussianHalfPlaneProfile p := by
  have hd : DifferentiableAt ℝ gaussianHalfPlaneProfile p :=
    (contDiff_gaussianHalfPlaneProfile.differentiable (by simp)).differentiableAt
  have hcoord : ∀ j : Fin 2, HasDerivAt
      (fun s : ℝ ↦ (p j : ℝ) + s * (if j = i then (1 : ℝ) else 0))
      (if j = i then (1 : ℝ) else 0) (0 : ℝ) := by
    intro j
    simpa using (hasDerivAt_const (0 : ℝ) (p j : ℝ)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (if j = i then (1 : ℝ) else 0))
  have h0 : HasDerivAt
      (fun s : ℝ ↦ ((p 0 : ℝ) + s * (if (0 : Fin 2) = i then (1 : ℝ) else 0)) ^ 2)
      (2 * p 0 * (if (0 : Fin 2) = i then (1 : ℝ) else 0)) (0 : ℝ) := by
    convert (hcoord 0).fun_pow 2 using 1
    simp
  have h1 : HasDerivAt
      (fun s : ℝ ↦ ((p 1 : ℝ) + s * (if (1 : Fin 2) = i then (1 : ℝ) else 0)) ^ 2)
      (2 * p 1 * (if (1 : Fin 2) = i then (1 : ℝ) else 0)) (0 : ℝ) := by
    convert (hcoord 1).fun_pow 2 using 1
    simp
  have hexp := ((h0.fun_add h1).fun_neg).exp
  have hslice : HasDerivAt
      (fun s : ℝ ↦ gaussianHalfPlaneProfile (p + s • EuclideanSpace.single i (1 : ℝ)))
      ((-2 * p i) * gaussianHalfPlaneProfile p) (0 : ℝ) := by
    convert hexp using 1
    · ext s
      simp [gaussianHalfPlaneProfile, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single,
        PiLp.single_apply]
    · simp only [gaussianHalfPlaneProfile]
      fin_cases i <;> simp <;> ring
  have hline : HasDerivAt (fun s : ℝ ↦ p + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) (0 : ℝ) := by
    simpa using (hasDerivAt_const (0 : ℝ) p).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ)))
  have hf0 : HasFDerivAt gaussianHalfPlaneProfile (fderiv ℝ gaussianHalfPlaneProfile p)
      (p + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa using hd.hasFDerivAt
  have hf := hf0.comp_hasDerivAt (0 : ℝ) hline
  simpa [PaperLib.Analysis.PDE.partialDeriv_apply] using hf.unique hslice

private lemma memLp_coord_mul_gaussian (i : Fin 2) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (-2 * p i) * gaussianHalfPlaneProfile p) 2 halfPlaneMeasure := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hint1 : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have hint2 : Integrable (fun t : ℝ ↦ Real.exp (-2 * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  have hint_sq : Integrable (fun t : ℝ ↦ 4 * t ^ 2 * Real.exp (-2 * t ^ 2)) volume := by
    have hbd : Integrable (fun t : ℝ ↦ 4 * Real.exp (-t ^ 2)) volume := hint1.const_mul 4
    refine hbd.mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
    · exact ((continuous_const.mul (continuous_pow 2)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have hle : t ^ 2 ≤ Real.exp (t ^ 2) := (Real.add_one_le_exp (t ^ 2)).trans' (by linarith)
      calc 4 * t ^ 2 * Real.exp (-2 * t ^ 2)
          ≤ 4 * Real.exp (t ^ 2) * Real.exp (-2 * t ^ 2) := by
            gcongr
        _ = 4 * Real.exp (-t ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint_prod : Integrable (fun q : ℝ × ℝ ↦
      4 * q.1 ^ 2 * Real.exp (-2 * q.1 ^ 2) * Real.exp (-2 * q.2 ^ 2)) volume :=
    hint_sq.mul_prod hint2
  have hint_prod' : Integrable (fun q : ℝ × ℝ ↦
      Real.exp (-2 * q.1 ^ 2) * (4 * q.2 ^ 2 * Real.exp (-2 * q.2 ^ 2))) volume :=
    hint2.mul_prod hint_sq
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦
      4 * (p i) ^ 2 * Real.exp (-2 * (p 0) ^ 2) * Real.exp (-2 * (p 1) ^ 2)) volume := by
    fin_cases i
    · exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint_prod
    · have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint_prod'
      refine hcomp.congr (Filter.Eventually.of_forall fun p ↦ ?_)
      simp [e]
      ring
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (-2 * p i) * gaussianHalfPlaneProfile p) :=
    (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
      contDiff_gaussianHalfPlaneProfile.continuous
  have h_enorm : ∀ p : EuclideanSpace ℝ (Fin 2),
      ‖(-2 * p i) * gaussianHalfPlaneProfile p‖ₑ ^ (2 : ℝ≥0∞).toReal =
        ‖4 * (p i) ^ 2 * Real.exp (-2 * (p 0) ^ 2) * Real.exp (-2 * (p 1) ^ 2)‖ₑ := by
    intro p
    rw [ENNReal.toReal_ofNat, gaussianHalfPlaneProfile, Real.eNorm_eq_ofReal_abs,
      Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      Real.rpow_two, sq_abs, abs_of_nonneg (by positivity)]
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul]
    have hpow : (-2 * p i) ^ 2 = 4 * (p i) ^ 2 := by ring
    have hexp : Real.exp (↑(2 : ℕ) * -((p 0) ^ 2 + (p 1) ^ 2)) =
        Real.exp (-2 * (p 0) ^ 2) * Real.exp (-2 * (p 1) ^ 2) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hpow, hexp]
    ring
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hcont.aestronglyMeasurable, halfPlaneMeasure_def]
  have hfin : (∫⁻ p : EuclideanSpace ℝ (Fin 2),
      ‖4 * (p i) ^ 2 * Real.exp (-2 * (p 0) ^ 2) * Real.exp (-2 * (p 1) ^ 2)‖ₑ
        ∂(volume.restrict (coordHalfSpace (1 : Fin 2)))) < (⊤ : ℝ≥0∞) :=
    hint.integrableOn.2
  simpa only [h_enorm] using hfin

/-- The Gaussian profile `p ↦ exp (-(p₀² + p₁²))` lies in the classical Sobolev space
`H¹(ℝ²_+)`. -/
theorem isInSpatialH_one_gaussian :
    IsInSpatialH 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-((p 0) ^ 2 + (p 1) ^ 2))) := by
  change IsInSpatialH 1 gaussianHalfPlaneProfile
  rw [isInSpatialH_iff_contDiffOn le_rfl]
  refine ⟨contDiff_gaussianHalfPlaneProfile.contDiffOn.of_le (by norm_num), fun α hα ↦ ?_⟩
  rw [mem_indexFinset_iff, multiOrder_def] at hα
  have ha1 : α.1 = 0 := Nat.eq_zero_of_le_zero hα.1
  have hsum : α.2.1 + α.2.2 ≤ 1 := by omega
  rcases α with ⟨a1, a2, a3⟩
  dsimp only at hsum
  have hcases : (a2 = 0 ∧ a3 = 0) ∨ (a2 = 1 ∧ a3 = 0) ∨ (a2 = 0 ∧ a3 = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa using memLp_gaussian_base
  · have heq : partialX gaussianHalfPlaneProfile =
        fun p ↦ (-2 * p 0) * gaussianHalfPlaneProfile p := by
      ext p; rw [partialX_apply]; exact partial_gaussianHalfPlaneProfile 0 p
    simpa [heq] using memLp_coord_mul_gaussian 0
  · have heq : partialY gaussianHalfPlaneProfile =
        fun p ↦ (-2 * p 1) * gaussianHalfPlaneProfile p := by
      ext p; rw [partialY_apply]; exact partial_gaussianHalfPlaneProfile 1 p
    simpa [heq] using memLp_coord_mul_gaussian 1

/-- Sharpness check: discontinuous `L²` indicator functions are excluded from `IsInSpatialH 1`. -/
example :
    ¬ IsInSpatialH 1
      (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℝ))) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℝ))
  intro hf
  rw [isInSpatialH_iff_contDiffOn le_rfl] at hf
  have hcont : ContinuousOn f (coordHalfSpace (1 : Fin 2)) :=
    (hf.1).continuousOn
  let p₀ : EuclideanSpace ℝ (Fin 2) := halfPlanePoint 0 1
  have hp₀ : p₀ ∈ coordHalfSpace (1 : Fin 2) := by
    rw [mem_coordHalfSpace]; simp [p₀]
  have hseq : Tendsto (fun n : ℕ ↦ halfPlanePoint 0 (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 p₀) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have hcomp : Tendsto ((fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∘ fun n : ℕ ↦ n + 1)
            atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine hcomp.congr fun n ↦ ?_
        dsimp [Function.comp_apply]
        push_cast
        ring
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hcont_pt : Continuous (fun y : ℝ ↦ halfPlanePoint 0 y) := by
      have heq : (fun y : ℝ ↦ halfPlanePoint 0 y) =
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ (fun y : ℝ ↦ ![0, y]) := by
        ext y i; simp [halfPlanePoint_def]
      rw [heq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id])
    exact (hcont_pt.tendsto 1).comp h1
  have hmem_s : ∀ n : ℕ, halfPlanePoint 0 (1 - 1 / ((n : ℝ) + 2)) ∈ coordHalfSpace (1 : Fin 2) := by
    intro n
    rw [mem_coordHalfSpace, halfPlanePoint_apply_one]
    have h2 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  have htend :
      Tendsto (fun n : ℕ ↦ f (halfPlanePoint 0 (1 - 1 / ((n : ℝ) + 2)))) atTop (𝓝 (f p₀)) :=
    (hcont p₀ hp₀).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
      (Filter.Eventually.of_forall hmem_s))
  have hf_one : ∀ n : ℕ, f (halfPlanePoint 0 (1 - 1 / ((n : ℝ) + 2))) = 1 := by
    intro n
    have hnorm : ‖halfPlanePoint 0 (1 - 1 / ((n : ℝ) + 2))‖ < 1 := by
      have hsq : ‖halfPlanePoint 0 (1 - 1 / ((n : ℝ) + 2))‖ ^ 2 =
          (1 - 1 / ((n : ℝ) + 2)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
      have hpos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        simpa [mem_coordHalfSpace, halfPlanePoint_apply_one] using hmem_s n
      have hlt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      nlinarith [norm_nonneg (halfPlanePoint 0 (1 - 1 / ((n : ℝ) + 2)))]
    exact Set.indicator_of_mem (mem_ball_zero_iff.mpr hnorm) _
  have hf_zero : f p₀ = 0 := by
    have hnorm : ‖p₀‖ = 1 := by
      have hsq : ‖p₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [p₀, Fin.sum_univ_two]
      nlinarith [norm_nonneg p₀]
    have hp₀_not : p₀ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [hnorm]
    exact Set.indicator_of_notMem hp₀_not _
  simp_rw [hf_one, hf_zero] at htend
  exact one_ne_zero (tendsto_const_nhds_iff.mp htend)

end Witness

end PaperLib.Analysis.Sobolev
