/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.LpStrongConvex
public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Zero-Order Smoothing Kernels, $\ell_p$ Geometry, and Projected Gradient Averaging

This module develops foundational objects and inequalities used in zero-order (derivative-free)
and first-order optimization on Euclidean and Hilbert spaces:

1. **Componentwise sign and $\ell_p$ geometry on `EuclideanSpace ℝ (Fin d)`**:
   the nonvanishing sign map `Optimization.signOne` lifted from `Real.signOne`, dual pairing and
   measurability bridges to `EuclideanSpace.l1Norm`, the $\ell_1$ bridge for `Convex.lpNorm`, and
   the unit $\ell_p$ open ball `Optimization.lpOpenBall` and sphere `Optimization.lpSphere` for
   `p : ℝ≥0∞` (specializing cleanly at `p = 1, 2, ⊤`).
2. **Uniform probability measure on `[-1, 1]`**: vanishing of integrable odd integrals and
   closed-form polynomial moments for `TauCeti.Probability.uniformMeasure (-1) 1`.
3. **Polyak–Tsybakov smoothing kernels**: `Optimization.IsSmoothingKernel`, the absolute
   $\beta$-moment `Optimization.kernelBetaMoment`, the second moment
   `Optimization.kernelL2Moment`, the sharp Cauchy–Schwarz lower bound `3 ≤ kernelL2Moment K`,
   explicit linear-kernel witnesses, and general existence of polynomial and continuous smoothing
   kernels of every order `ℓ : ℕ`.
4. **Projected gradient iterations and linearly weighted averages**:
   `Optimization.projectedGradIter` built on `Optimization.metricProj`, feasibility preservation
   for closed convex constraint sets, and `Optimization.linearWeightedAvg` together with convexity
   preservation and Jensen's inequality.

All results are proved under standard Lean axioms.

## Main declarations

- `Optimization.signOne`, `Optimization.norm_signOne`, `Optimization.measurable_signOne`,
  `Optimization.inner_signOne_eq_l1Norm`, `Optimization.measurable_l1Norm`
- `Optimization.lpNorm_one_eq_l1Norm`, `Optimization.lpOpenBall`, `Optimization.lpSphere`,
  `Optimization.lpOpenBall_one_eq`, `Optimization.lpSphere_one_eq`,
  `Optimization.lpOpenBall_two_eq_ball`, `Optimization.lpSphere_two_eq_sphere`,
  `Optimization.lpOpenBall_top_eq`, `Optimization.lpSphere_top_eq`
- `Optimization.integral_odd_uniformMeasure_neg_one_one`,
  `Optimization.integral_pow_uniformMeasure_neg_one_one`
- `Optimization.IsSmoothingKernel`, `Optimization.kernelBetaMoment`, `Optimization.kernelL2Moment`,
  `Optimization.IsSmoothingKernel.three_le_kernelL2Moment`,
  `Optimization.isSmoothingKernel_three_mul`, `Optimization.exists_isSmoothingKernel`,
  `Optimization.exists_continuous_isSmoothingKernel`
- `Optimization.projectedGradIter`, `Optimization.projectedGradIter_mem`,
  `Optimization.linearWeightedAvg`, `Optimization.linearWeightedAvg_mem_convex`,
  `Optimization.convexOn_linearWeightedAvg_le`
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Optimization

public section

/-! ### Componentwise sign and $\ell_p$ geometry on `EuclideanSpace ℝ (Fin d)` -/

/-- Componentwise `±1` sign map on `EuclideanSpace ℝ (Fin d)`, mapping nonnegative entries to `1`
and negative entries to `-1` via `Real.signOne`. -/
noncomputable def signOne {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ Real.signOne (x.ofLp i))

/-- Definitional unfolding of `signOne`. -/
theorem signOne_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    signOne x = WithLp.toLp 2 (fun i ↦ Real.signOne (x.ofLp i)) := by rfl

/-- Coordinate evaluation of `signOne`. -/
@[simp]
theorem signOne_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (signOne x).ofLp i = Real.signOne (x.ofLp i) := by rfl

/-- On nonnegative coordinates, `signOne` equals `1`. -/
theorem signOne_apply_of_nonneg {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (h : 0 ≤ x.ofLp i) : (signOne x).ofLp i = 1 := by
  rw [signOne_apply, Real.signOne_of_nonneg h]

/-- On negative coordinates, `signOne` equals `-1`. -/
theorem signOne_apply_of_neg {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (h : x.ofLp i < 0) : (signOne x).ofLp i = -1 := by
  rw [signOne_apply, Real.signOne_of_neg h]

/-- Every coordinate of `signOne x` has absolute value `1`. -/
theorem abs_signOne_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |(signOne x).ofLp i| = 1 := by
  rw [signOne_apply, Real.abs_signOne]

/-- Squared Euclidean norm of `signOne x`. -/
theorem norm_signOne_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖signOne x‖ ^ 2 = (d : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

/-- Euclidean norm of `signOne x`. -/
theorem norm_signOne {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖signOne x‖ = Real.sqrt d := by
  rw [← Real.sqrt_sq (norm_nonneg (signOne x)), norm_signOne_sq]

/-- The componentwise sign map `signOne` is Borel measurable. -/
theorem measurable_signOne {d : ℕ} : Measurable (signOne (d := d)) := by
  have hsign : Measurable Real.signOne := by
    rw [show Real.signOne = fun r ↦ if r < 0 then -1 else 1 from funext Real.signOne_def]
    exact measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const
  have heq : (signOne (d := d)) = fun x ↦ WithLp.toLp 2 (fun i ↦ Real.signOne (x.ofLp i)) :=
    funext signOne_def
  rw [heq]
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  exact hsign.comp ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ)))

/-- Dual pairing identity between `x` and `signOne x` in terms of `EuclideanSpace.l1Norm`. -/
theorem inner_signOne_eq_l1Norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, signOne x⟫_ℝ = EuclideanSpace.l1Norm x := by
  rw [PiLp.inner_apply, EuclideanSpace.l1Norm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.inner_apply, signOne_apply, mul_comm]
  exact Real.signOne_mul_self_eq_abs (x.ofLp i)

/-- The $\ell_1$ norm `EuclideanSpace.l1Norm` on `EuclideanSpace ℝ (Fin d)` is Borel
measurable. -/
theorem measurable_l1Norm {d : ℕ} :
    Measurable (EuclideanSpace.l1Norm : EuclideanSpace ℝ (Fin d) → ℝ) :=
  EuclideanSpace.continuous_l1Norm.measurable

/-- For `p = 1`, `Convex.lpNorm 1 x` coincides with `EuclideanSpace.l1Norm x`. -/
theorem lpNorm_one_eq_l1Norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm 1 x = EuclideanSpace.l1Norm x := by
  rw [Convex.lpNorm_one_eq, EuclideanSpace.l1Norm_def]

/-- The open unit $\ell_p$ ball in `EuclideanSpace ℝ (Fin d)` for `p : ℝ≥0∞`. -/
def lpOpenBall (p : ℝ≥0∞) (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | Convex.lpNorm p x < 1}

/-- Definitional unfolding of `lpOpenBall`. -/
theorem lpOpenBall_def (p : ℝ≥0∞) (d : ℕ) :
    lpOpenBall p d = {x | Convex.lpNorm p x < 1} := by rfl

/-- Membership characterization for `lpOpenBall`. -/
@[simp]
theorem mem_lpOpenBall_iff {p : ℝ≥0∞} {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ lpOpenBall p d ↔ Convex.lpNorm p x < 1 := by rfl

/-- The unit $\ell_p$ sphere in `EuclideanSpace ℝ (Fin d)` for `p : ℝ≥0∞`. -/
def lpSphere (p : ℝ≥0∞) (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | Convex.lpNorm p x = 1}

/-- Definitional unfolding of `lpSphere`. -/
theorem lpSphere_def (p : ℝ≥0∞) (d : ℕ) :
    lpSphere p d = {x | Convex.lpNorm p x = 1} := by rfl

/-- Membership characterization for `lpSphere`. -/
@[simp]
theorem mem_lpSphere_iff {p : ℝ≥0∞} {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ lpSphere p d ↔ Convex.lpNorm p x = 1 := by rfl

/-- The open unit $\ell_1$ ball is the sublevel set `{x | EuclideanSpace.l1Norm x < 1}`. -/
theorem lpOpenBall_one_eq (d : ℕ) :
    lpOpenBall 1 d = {x | EuclideanSpace.l1Norm x < 1} := by
  ext x
  simp only [mem_lpOpenBall_iff, lpNorm_one_eq_l1Norm, Set.mem_ofPred_eq]

/-- The unit $\ell_1$ sphere is the level set `{x | EuclideanSpace.l1Norm x = 1}`. -/
theorem lpSphere_one_eq (d : ℕ) :
    lpSphere 1 d = {x | EuclideanSpace.l1Norm x = 1} := by
  ext x
  simp only [mem_lpSphere_iff, lpNorm_one_eq_l1Norm, Set.mem_ofPred_eq]

/-- The open unit $\ell_2$ ball coincides with `Metric.ball 0 1`. -/
theorem lpOpenBall_two_eq_ball (d : ℕ) :
    lpOpenBall 2 d = Metric.ball 0 1 := by
  ext x
  simp

/-- The unit $\ell_2$ sphere coincides with `Metric.sphere 0 1`. -/
theorem lpSphere_two_eq_sphere (d : ℕ) :
    lpSphere 2 d = Metric.sphere 0 1 := by
  ext x
  simp

/-- The open unit $\ell_\infty$ ball is the sublevel set
`{x | (⨆ i : Fin d, |x.ofLp i|) < 1}`. -/
theorem lpOpenBall_top_eq (d : ℕ) :
    lpOpenBall ⊤ d = {x | (⨆ i : Fin d, |x.ofLp i|) < 1} := by
  ext x
  simp only [mem_lpOpenBall_iff, Convex.lpNorm_top_eq, Set.mem_ofPred_eq]

/-- The unit $\ell_\infty$ sphere is the level set
`{x | (⨆ i : Fin d, |x.ofLp i|) = 1}`. -/
theorem lpSphere_top_eq (d : ℕ) :
    lpSphere ⊤ d = {x | (⨆ i : Fin d, |x.ofLp i|) = 1} := by
  ext x
  simp only [mem_lpSphere_iff, Convex.lpNorm_top_eq, Set.mem_ofPred_eq]

/-! ### Uniform probability measure on `[-1, 1]` -/

/-- Every integrable odd real-valued function has zero integral under
`TauCeti.Probability.uniformMeasure (-1) 1`. -/
theorem integral_odd_uniformMeasure_neg_one_one {g : ℝ → ℝ}
    (hg_int : Integrable g (TauCeti.Probability.uniformMeasure (-1) 1))
    (hg : ∀ r, g (-r) = -g r) :
    ∫ r, g r ∂TauCeti.Probability.uniformMeasure (-1) 1 = 0 := by
  have hc0 : (ENNReal.ofReal (1 - (-1 : ℝ)))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (by simp)
  have hct : (ENNReal.ofReal (1 - (-1 : ℝ)))⁻¹ ≠ ∞ := by
    rw [ENNReal.inv_ne_top]
    norm_num
  rw [TauCeti.Probability.uniformMeasure_eq_smul] at hg_int
  have hg_on : IntegrableOn g (Set.Ioc (-1 : ℝ) 1) volume :=
    (integrable_smul_measure hc0 hct).mp hg_int
  have hg_iv : IntervalIntegrable g volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr hg_on
  have hneg_iv : IntervalIntegrable (fun r ↦ g (-r)) volume (-1) 1 := by
    rw [show (fun r ↦ g (-r)) = -g from funext hg]
    exact hg_iv.neg
  have hsum : (∫ r in (-1 : ℝ)..1, g r) + (∫ r in (-1 : ℝ)..1, g (-r)) = 0 := by
    rw [← intervalIntegral.integral_add hg_iv hneg_iv]
    have hz : (fun r ↦ g r + g (-r)) = fun _ ↦ (0 : ℝ) := funext fun r ↦ by
      rw [hg r, add_neg_cancel]
    rw [hz, intervalIntegral.integral_zero]
  have hcomp : ∫ r in (-1 : ℝ)..1, g (-r) = ∫ r in (-1 : ℝ)..1, g r := by
    simp [intervalIntegral.integral_comp_neg]
  rw [hcomp] at hsum
  have hzero : ∫ r in (-1 : ℝ)..1, g r = 0 := by linarith
  rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul,
    hzero, mul_zero]

/-- Closed-form polynomial moments of `TauCeti.Probability.uniformMeasure (-1) 1`. -/
theorem integral_pow_uniformMeasure_neg_one_one (k : ℕ) :
    ∫ r, r ^ k ∂TauCeti.Probability.uniformMeasure (-1) 1 =
      if Even k then ((k + 1 : ℝ)⁻¹) else 0 := by
  rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul,
    integral_pow]
  split_ifs with hk
  · have hodd : Odd (k + 1) := hk.add_one
    rw [hodd.neg_one_pow]
    have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  · have heven : Even (k + 1) := by
      rcases Nat.even_or_odd k with he | ho
      · exact absurd he hk
      · exact ho.add_one
    rw [heven.neg_one_pow]
    ring

/-! ### Polyak–Tsybakov smoothing kernels -/

/-- A square-integrable function `K : ℝ → ℝ` on
`([-1, 1], TauCeti.Probability.uniformMeasure (-1) 1)` is a Polyak–Tsybakov smoothing kernel of
order `ℓ` if it has zero mean, unit first moment, and vanishing moments of orders `2 ≤ j ≤ ℓ`. -/
def IsSmoothingKernel (ℓ : ℕ) (K : ℝ → ℝ) : Prop :=
  MemLp K 2 (TauCeti.Probability.uniformMeasure (-1) 1) ∧
    (∫ r, K r ∂TauCeti.Probability.uniformMeasure (-1) 1 = 0) ∧
    (∫ r, r * K r ∂TauCeti.Probability.uniformMeasure (-1) 1 = 1) ∧
    ∀ j : ℕ, 2 ≤ j → j ≤ ℓ →
      ∫ r, r ^ j * K r ∂TauCeti.Probability.uniformMeasure (-1) 1 = 0

/-- Definitional unfolding of `IsSmoothingKernel`. -/
theorem isSmoothingKernel_def (ℓ : ℕ) (K : ℝ → ℝ) :
    IsSmoothingKernel ℓ K =
      (MemLp K 2 (TauCeti.Probability.uniformMeasure (-1) 1) ∧
        (∫ r, K r ∂TauCeti.Probability.uniformMeasure (-1) 1 = 0) ∧
        (∫ r, r * K r ∂TauCeti.Probability.uniformMeasure (-1) 1 = 1) ∧
        ∀ j : ℕ, 2 ≤ j → j ≤ ℓ →
          ∫ r, r ^ j * K r ∂TauCeti.Probability.uniformMeasure (-1) 1 = 0) := by rfl

/-- Characterization of `IsSmoothingKernel`. -/
@[simp]
theorem isSmoothingKernel_iff {ℓ : ℕ} {K : ℝ → ℝ} :
    IsSmoothingKernel ℓ K ↔
      MemLp K 2 (TauCeti.Probability.uniformMeasure (-1) 1) ∧
        (∫ r, K r ∂TauCeti.Probability.uniformMeasure (-1) 1 = 0) ∧
        (∫ r, r * K r ∂TauCeti.Probability.uniformMeasure (-1) 1 = 1) ∧
        ∀ j : ℕ, 2 ≤ j → j ≤ ℓ →
          ∫ r, r ^ j * K r ∂TauCeti.Probability.uniformMeasure (-1) 1 = 0 := by rfl

/-- The absolute `β`-moment `∫ |r|^β |K(r)|` of a smoothing kernel under
`TauCeti.Probability.uniformMeasure (-1) 1`. -/
noncomputable def kernelBetaMoment (β : ℝ) (K : ℝ → ℝ) : ℝ :=
  ∫ r, |r| ^ β * |K r| ∂TauCeti.Probability.uniformMeasure (-1) 1

/-- Definitional unfolding of `kernelBetaMoment`. -/
theorem kernelBetaMoment_def (β : ℝ) (K : ℝ → ℝ) :
    kernelBetaMoment β K =
      ∫ r, |r| ^ β * |K r| ∂TauCeti.Probability.uniformMeasure (-1) 1 := by rfl

/-- The second moment `∫ K(r)^2` of a smoothing kernel under
`TauCeti.Probability.uniformMeasure (-1) 1`. -/
noncomputable def kernelL2Moment (K : ℝ → ℝ) : ℝ :=
  ∫ r, (K r) ^ 2 ∂TauCeti.Probability.uniformMeasure (-1) 1

/-- Definitional unfolding of `kernelL2Moment`. -/
theorem kernelL2Moment_def (K : ℝ → ℝ) :
    kernelL2Moment K =
      ∫ r, (K r) ^ 2 ∂TauCeti.Probability.uniformMeasure (-1) 1 := by rfl

/-- The absolute `β`-moment is always nonnegative. -/
theorem kernelBetaMoment_nonneg (β : ℝ) (K : ℝ → ℝ) :
    0 ≤ kernelBetaMoment β K :=
  integral_nonneg fun r ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg r) β) (abs_nonneg (K r))

/-- The second moment is always nonnegative. -/
theorem kernelL2Moment_nonneg (K : ℝ → ℝ) :
    0 ≤ kernelL2Moment K :=
  integral_nonneg fun r ↦ sq_nonneg (K r)

/-- Any continuous function on `ℝ` is `L^2`-integrable under
`TauCeti.Probability.uniformMeasure (-1) 1`. -/
private theorem memLp_two_uniformMeasure_neg_one_one_of_continuous {f : ℝ → ℝ}
    (hf : Continuous f) :
    MemLp f 2 (TauCeti.Probability.uniformMeasure (-1) 1) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with r hr
  exact hC r (Set.Ioc_subset_Icc_self hr)

/-- Any smoothing kernel is `L^2`-integrable under
`TauCeti.Probability.uniformMeasure (-1) 1`. -/
theorem IsSmoothingKernel.memLp {ℓ : ℕ} {K : ℝ → ℝ} (hK : IsSmoothingKernel ℓ K) :
    MemLp K 2 (TauCeti.Probability.uniformMeasure (-1) 1) := hK.1

/-- The square of a smoothing kernel is integrable under
`TauCeti.Probability.uniformMeasure (-1) 1`. -/
theorem IsSmoothingKernel.integrable_sq {ℓ : ℕ} {K : ℝ → ℝ} (hK : IsSmoothingKernel ℓ K) :
    Integrable (fun r ↦ (K r) ^ 2) (TauCeti.Probability.uniformMeasure (-1) 1) :=
  hK.1.integrable_sq

/-- Every monomial weighted by a smoothing kernel is integrable under
`TauCeti.Probability.uniformMeasure (-1) 1`. -/
theorem IsSmoothingKernel.integrable_pow_mul {ℓ : ℕ} {K : ℝ → ℝ} (hK : IsSmoothingKernel ℓ K)
    (j : ℕ) :
    Integrable (fun r ↦ r ^ j * K r) (TauCeti.Probability.uniformMeasure (-1) 1) := by
  have hpow : MemLp (fun r : ℝ ↦ r ^ j) 2 (TauCeti.Probability.uniformMeasure (-1) 1) :=
    memLp_two_uniformMeasure_neg_one_one_of_continuous (continuous_pow j)
  exact hpow.integrable_mul hK.1

/-- For `0 ≤ β`, `r ↦ |r|^β * |K r|` is integrable under
`TauCeti.Probability.uniformMeasure (-1) 1`. -/
theorem IsSmoothingKernel.integrable_abs_rpow_mul_abs {ℓ : ℕ} {K : ℝ → ℝ}
    (hK : IsSmoothingKernel ℓ K) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun r ↦ |r| ^ β * |K r|) (TauCeti.Probability.uniformMeasure (-1) 1) := by
  have hcont : Continuous (fun r : ℝ ↦ |r| ^ β) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr hβ
  have hr : MemLp (fun r : ℝ ↦ |r| ^ β) 2 (TauCeti.Probability.uniformMeasure (-1) 1) :=
    memLp_two_uniformMeasure_neg_one_one_of_continuous hcont
  have hKabs : MemLp (fun r ↦ |K r|) 2 (TauCeti.Probability.uniformMeasure (-1) 1) := by
    simpa [Real.norm_eq_abs] using hK.1.norm
  exact hr.integrable_mul hKabs

/-- Monotonicity of `IsSmoothingKernel` in the order `ℓ`. -/
theorem IsSmoothingKernel.mono {ℓ₁ ℓ₂ : ℕ} {K : ℝ → ℝ} (hK : IsSmoothingKernel ℓ₂ K)
    (h : ℓ₁ ≤ ℓ₂) : IsSmoothingKernel ℓ₁ K :=
  ⟨hK.1, hK.2.1, hK.2.2.1, fun j hj2 hj1 ↦ hK.2.2.2 j hj2 (hj1.trans h)⟩

/-- Sharp Cauchy–Schwarz lower bound: every smoothing kernel satisfies `3 ≤ kernelL2Moment K`. -/
theorem IsSmoothingKernel.three_le_kernelL2Moment {ℓ : ℕ} {K : ℝ → ℝ}
    (hK : IsSmoothingKernel ℓ K) : 3 ≤ kernelL2Moment K := by
  have hK2 : Integrable (fun r ↦ (K r) ^ 2) (TauCeti.Probability.uniformMeasure (-1) 1) :=
    hK.integrable_sq
  have hrK : Integrable (fun r ↦ r * K r) (TauCeti.Probability.uniformMeasure (-1) 1) := by
    simpa [pow_one] using hK.integrable_pow_mul 1
  have hr2 : Integrable (fun r : ℝ ↦ r ^ 2) (TauCeti.Probability.uniformMeasure (-1) 1) :=
    (memLp_two_uniformMeasure_neg_one_one_of_continuous (continuous_pow 2)).integrable one_le_two
  have hnonneg : 0 ≤ ∫ r, (K r - 3 * r) ^ 2 ∂TauCeti.Probability.uniformMeasure (-1) 1 :=
    integral_nonneg fun r ↦ sq_nonneg (K r - 3 * r)
  have hexpand : (fun r ↦ (K r - 3 * r) ^ 2) =
      fun r ↦ ((K r) ^ 2 - 6 * (r * K r)) + 9 * r ^ 2 := by
    ext r
    ring
  have hsub_int :
      Integrable (fun r ↦ (K r) ^ 2 - 6 * (r * K r))
        (TauCeti.Probability.uniformMeasure (-1) 1) :=
    hK2.sub (hrK.const_mul 6)
  have hadd :
      ∫ r, (((K r) ^ 2 - 6 * (r * K r)) + 9 * r ^ 2)
          ∂TauCeti.Probability.uniformMeasure (-1) 1 =
        (∫ r, ((K r) ^ 2 - 6 * (r * K r)) ∂TauCeti.Probability.uniformMeasure (-1) 1) +
          ∫ r, 9 * r ^ 2 ∂TauCeti.Probability.uniformMeasure (-1) 1 :=
    integral_add hsub_int (hr2.const_mul 9)
  have hsub :
      ∫ r, ((K r) ^ 2 - 6 * (r * K r)) ∂TauCeti.Probability.uniformMeasure (-1) 1 =
        (∫ r, (K r) ^ 2 ∂TauCeti.Probability.uniformMeasure (-1) 1) -
          ∫ r, 6 * (r * K r) ∂TauCeti.Probability.uniformMeasure (-1) 1 :=
    integral_sub hK2 (hrK.const_mul 6)
  rw [hexpand, hadd, hsub, integral_const_mul, integral_const_mul] at hnonneg
  have hmom2 : ∫ r : ℝ, r ^ 2 ∂TauCeti.Probability.uniformMeasure (-1) 1 = 3⁻¹ := by
    rw [integral_pow_uniformMeasure_neg_one_one 2]
    norm_num
  rw [hK.2.2.1, hmom2, ← kernelL2Moment_def] at hnonneg
  linarith

/-- Every smoothing kernel has strictly positive second moment. -/
theorem IsSmoothingKernel.kernelL2Moment_pos {ℓ : ℕ} {K : ℝ → ℝ}
    (hK : IsSmoothingKernel ℓ K) : 0 < kernelL2Moment K :=
  lt_of_lt_of_le (by norm_num) hK.three_le_kernelL2Moment

/-- The linear kernel `r ↦ 3 * r` is a smoothing kernel of every order `ℓ ≤ 2`. -/
theorem isSmoothingKernel_three_mul {ℓ : ℕ} (hℓ : ℓ ≤ 2) :
    IsSmoothingKernel ℓ (fun r ↦ 3 * r) := by
  refine ⟨memLp_two_uniformMeasure_neg_one_one_of_continuous (by fun_prop), ?_, ?_, ?_⟩
  · exact integral_odd_uniformMeasure_neg_one_one
      ((memLp_two_uniformMeasure_neg_one_one_of_continuous (by fun_prop)).integrable one_le_two)
      fun r ↦ by ring
  · have h : (fun r : ℝ ↦ r * (3 * r)) = fun r ↦ 3 * r ^ 2 := by ext r; ring
    rw [h, integral_const_mul, integral_pow_uniformMeasure_neg_one_one 2]
    norm_num
  · intro j hj2 hjℓ
    have hj : j = 2 := by omega
    subst hj
    exact integral_odd_uniformMeasure_neg_one_one
      ((memLp_two_uniformMeasure_neg_one_one_of_continuous (by fun_prop)).integrable one_le_two)
      fun r ↦ by ring

/-- The linear kernel `r ↦ 3 * r` achieves the sharp lower bound `kernelL2Moment = 3`. -/
theorem kernelL2Moment_three_mul :
    kernelL2Moment (fun r ↦ 3 * r) = 3 := by
  rw [kernelL2Moment_def]
  have h : (fun r : ℝ ↦ (3 * r) ^ 2) = fun r ↦ 9 * r ^ 2 := by ext r; ring
  rw [h, integral_const_mul, integral_pow_uniformMeasure_neg_one_one 2]
  norm_num

/-- Closed-form absolute `β`-moment of the linear kernel `r ↦ 3 * r` for every `0 ≤ β`. -/
theorem kernelBetaMoment_three_mul {β : ℝ} (hβ : 0 ≤ β) :
    kernelBetaMoment β (fun r ↦ 3 * r) = 3 / (β + 2) := by
  rw [kernelBetaMoment_def,
    TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul]
  have hcont : Continuous (fun r : ℝ ↦ |r| ^ β * |3 * r|) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hβ).mul
      (continuous_abs.comp (continuous_const.mul continuous_id))
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1) 0)
    (hcont.intervalIntegrable (μ := volume) 0 1)).symm
  rw [hsplit]
  have hpos_int : ∫ r in (0 : ℝ)..1, |r| ^ β * |3 * r| = 3 / (β + 2) := by
    have heq : Set.EqOn (fun r : ℝ ↦ |r| ^ β * |3 * r|)
        (fun r ↦ 3 * r ^ (β + 1)) (Set.uIcc 0 1) := by
      intro r hr
      dsimp only
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
      have hr0 : 0 ≤ r := hr.1
      rw [abs_of_nonneg hr0, abs_of_nonneg (by linarith), Real.rpow_add_one' hr0 (by linarith)]
      ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < β + 1))]
    rw [Real.one_rpow, Real.zero_rpow (by linarith)]
    ring
  have hneg_int : ∫ r in (-1 : ℝ)..0, |r| ^ β * |3 * r| = 3 / (β + 2) := by
    have hcomp : ∫ r in (-1 : ℝ)..0, |r| ^ β * |3 * r| =
        ∫ r in (0 : ℝ)..1, |-r| ^ β * |3 * (-r)| := by
      simpa using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
        (f := fun r : ℝ ↦ |r| ^ β * |3 * r|)).symm
    rw [hcomp]
    have habs : (fun r : ℝ ↦ |-r| ^ β * |3 * (-r)|) = fun r ↦ |r| ^ β * |3 * r| := by
      ext r
      rw [abs_neg, show 3 * (-r) = -(3 * r) by ring, abs_neg]
    rw [habs, hpos_int]
  rw [hneg_int, hpos_int]
  ring

/-- The absolute `2`-moment of the linear kernel `r ↦ 3 * r` equals `3 / 4`. -/
theorem kernelBetaMoment_two_three_mul :
    kernelBetaMoment 2 (fun r ↦ 3 * r) = 3 / 4 := by
  rw [kernelBetaMoment_three_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Auxiliary moment matrix `M_{i,j} = ∫ r^{i+j} d(uniformMeasure (-1) 1)` of size `n × n`. -/
private noncomputable def momentMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ r, r ^ (i.1 + j.1) ∂TauCeti.Probability.uniformMeasure (-1) 1

/-- If a continuous nonnegative function has zero integral under
`TauCeti.Probability.uniformMeasure (-1) 1`, it vanishes on `(-1, 1)`. -/
private theorem eq_zero_on_Ioo_of_integral_eq_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hnn : ∀ r, 0 ≤ f r)
    (h0 : ∫ r, f r ∂TauCeti.Probability.uniformMeasure (-1) 1 = 0) :
    ∀ r ∈ Set.Ioo (-1 : ℝ) 1, f r = 0 := by
  intro r hr
  by_contra hne
  have hpos : 0 < f r := lt_of_le_of_ne (hnn r) (Ne.symm hne)
  have hopen : IsOpen {x : ℝ | f r / 2 < f x} := isOpen_lt continuous_const hf
  have hmem : r ∈ {x : ℝ | f r / 2 < f x} ∩ Set.Ioo (-1 : ℝ) 1 :=
    ⟨show f r / 2 < f r by linarith, hr⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hopen.inter isOpen_Ioo) r hmem
  have hsub : Set.Ioo (r - ε) (r + ε) ⊆ {x : ℝ | f r / 2 < f x} ∩ Set.Ioc (-1 : ℝ) 1 := by
    intro x hx
    have hxb : x ∈ Metric.ball r ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    exact ⟨(hball hxb).1, Set.Ioo_subset_Ioc_self (hball hxb).2⟩
  have hmeas_pos :
      0 < (TauCeti.Probability.uniformMeasure (-1) 1 (Set.Ioo (r - ε) (r + ε))).toReal := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hinter : Set.Ioo (r - ε) (r + ε) ∩ Set.Ioc (-1 : ℝ) 1 = Set.Ioo (r - ε) (r + ε) :=
      Set.inter_eq_left.mpr fun x hx ↦ (hsub hx).2
    rw [hinter, Real.volume_Ioo]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by linarith)]
    linarith
  have hfi : Integrable f (TauCeti.Probability.uniformMeasure (-1) 1) :=
    (memLp_two_uniformMeasure_neg_one_one_of_continuous hf).integrable one_le_two
  have hbound :
      (f r / 2) * (TauCeti.Probability.uniformMeasure (-1) 1 (Set.Ioo (r - ε) (r + ε))).toReal ≤
        ∫ x, f x ∂TauCeti.Probability.uniformMeasure (-1) 1 := by
    calc (f r / 2) *
          (TauCeti.Probability.uniformMeasure (-1) 1 (Set.Ioo (r - ε) (r + ε))).toReal
        = ∫ _ in Set.Ioo (r - ε) (r + ε),
            (f r / 2) ∂TauCeti.Probability.uniformMeasure (-1) 1 := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      _ ≤ ∫ x in Set.Ioo (r - ε) (r + ε), f x ∂TauCeti.Probability.uniformMeasure (-1) 1 := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) hfi.integrableOn
            measurableSet_Ioo fun x hx ↦ le_of_lt (hsub hx).1
      _ ≤ ∫ x, f x ∂TauCeti.Probability.uniformMeasure (-1) 1 :=
          setIntegral_le_integral hfi (Filter.Eventually.of_forall hnn)
  have hprod_pos :
      0 < (f r / 2) *
        (TauCeti.Probability.uniformMeasure (-1) 1 (Set.Ioo (r - ε) (r + ε))).toReal :=
    mul_pos (by linarith) hmeas_pos
  linarith

/-- The Hankel moment matrix of `TauCeti.Probability.uniformMeasure (-1) 1` has trivial kernel. -/
private theorem momentMatrix_mulVecLin_injective (n : ℕ) :
    Function.Injective (momentMatrix n).mulVecLin := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
  let p : Polynomial ℝ := ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ i.1
  have hp_eval : ∀ r : ℝ, p.eval r = ∑ i : Fin n, c i * r ^ i.1 := by
    intro r
    simp [p, Polynomial.eval_finsetSum]
  have hint_sq : ∫ r, (p.eval r) ^ 2 ∂TauCeti.Probability.uniformMeasure (-1) 1 = 0 := by
    have hexp : (fun r : ℝ ↦ (p.eval r) ^ 2) =
        fun r ↦ ∑ i : Fin n, ∑ j : Fin n, (c i * c j) * r ^ (i.1 + j.1) := by
      ext r
      rw [hp_eval, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]
      ring
    rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      ((memLp_two_uniformMeasure_neg_one_one_of_continuous
        (continuous_pow (i.1 + j.1))).integrable one_le_two).const_mul _]
    have hinner : ∀ i : Fin n,
        ∫ r, (∑ j : Fin n, (c i * c j) * r ^ (i.1 + j.1))
            ∂TauCeti.Probability.uniformMeasure (-1) 1 =
          c i * ((momentMatrix n).mulVec c i) := by
      intro i
      rw [integral_finsetSum _ fun j _ ↦
        ((memLp_two_uniformMeasure_neg_one_one_of_continuous
          (continuous_pow (i.1 + j.1))).integrable one_le_two).const_mul _]
      simp_rw [integral_const_mul, Matrix.mulVec, dotProduct, momentMatrix, Matrix.of_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hinner, hc, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hvanish : ∀ r ∈ Set.Ioo (-1 : ℝ) 1, p.eval r = 0 := by
    intro r hr
    have hsq0 := eq_zero_on_Ioo_of_integral_eq_zero (p.continuous.pow 2)
      (fun x ↦ sq_nonneg _) hint_sq r hr
    exact sq_eq_zero_iff.mp hsq0
  have hp0 : p = 0 := by
    by_contra hpne
    have hinf : (Set.Ioo (-1 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
    have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ (p.roots.toFinset : Set ℝ) := by
      intro r hr
      simp [Polynomial.mem_roots hpne, Polynomial.IsRoot.def, hvanish r hr]
    exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)
  ext i
  have hcoeff : p.coeff i.1 = c i := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
      simp [hne]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp [← hcoeff, hp0]

/-- For every order `ℓ : ℕ`, there exists a polynomial `p : Polynomial ℝ` whose evaluation
function is a Polyak–Tsybakov smoothing kernel of order `ℓ`. -/
theorem exists_isSmoothingKernel (ℓ : ℕ) :
    ∃ p : Polynomial ℝ, IsSmoothingKernel ℓ (fun r ↦ p.eval r) := by
  let n : ℕ := ℓ + 2
  have hsurj : Function.Surjective (momentMatrix n).mulVecLin :=
    LinearMap.injective_iff_surjective.mp (momentMatrix_mulVecLin_injective n)
  let idx1 : Fin n := ⟨1, by omega⟩
  let e1 : Fin n → ℝ := Pi.single idx1 1
  obtain ⟨c, hc⟩ := hsurj e1
  rw [Matrix.mulVecLin_apply] at hc
  let p : Polynomial ℝ := ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ j.1
  have hp_eval : ∀ r : ℝ, p.eval r = ∑ j : Fin n, c j * r ^ j.1 := by
    intro r
    simp [p, Polynomial.eval_finsetSum]
  have hmom :
      ∀ i : Fin n,
        ∫ r, r ^ i.1 * p.eval r ∂TauCeti.Probability.uniformMeasure (-1) 1 = e1 i := by
    intro i
    have hexp : (fun r : ℝ ↦ r ^ i.1 * p.eval r) =
        fun r ↦ ∑ j : Fin n, c j * r ^ (i.1 + j.1) := by
      ext r
      rw [hp_eval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]
      ring
    rw [hexp, integral_finsetSum _ fun j _ ↦
      ((memLp_two_uniformMeasure_neg_one_one_of_continuous
        (continuous_pow (i.1 + j.1))).integrable one_le_two).const_mul _]
    simp_rw [integral_const_mul]
    have hmv :
        ∑ j : Fin n, c j * ∫ r, r ^ (i.1 + j.1) ∂TauCeti.Probability.uniformMeasure (-1) 1 =
          (momentMatrix n).mulVec c i := by
      simp only [Matrix.mulVec, dotProduct, momentMatrix, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hmv, hc]
  refine ⟨p, memLp_two_uniformMeasure_neg_one_one_of_continuous p.continuous, ?_, ?_, ?_⟩
  · have h0 := hmom ⟨0, by omega⟩
    have hne0 : (⟨0, by omega⟩ : Fin n) ≠ idx1 := fun h ↦ by
      have hv : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    have hval0 : e1 ⟨0, by omega⟩ = 0 := Pi.single_eq_of_ne hne0 1
    rw [hval0] at h0
    simpa using h0
  · have h1 := hmom idx1
    have hval1 : e1 idx1 = 1 := Pi.single_eq_same idx1 1
    rw [hval1] at h1
    simpa [idx1] using h1
  · intro j hj2 hjℓ
    have hjlt : j < n := by omega
    have hj := hmom ⟨j, hjlt⟩
    have hnej : (⟨j, hjlt⟩ : Fin n) ≠ idx1 := fun h ↦ by
      have hv : j = 1 := congrArg Fin.val h
      omega
    have hvalj : e1 ⟨j, hjlt⟩ = 0 := Pi.single_eq_of_ne hnej 1
    rw [hvalj] at hj
    simpa using hj

/-- For every order `ℓ : ℕ`, there exists a continuous Polyak–Tsybakov smoothing kernel of
order `ℓ`. -/
theorem exists_continuous_isSmoothingKernel (ℓ : ℕ) :
    ∃ K : ℝ → ℝ, Continuous K ∧ IsSmoothingKernel ℓ K := by
  obtain ⟨p, hp⟩ := exists_isSmoothingKernel ℓ
  exact ⟨fun r ↦ p.eval r, p.continuous, hp⟩

/-! ### Projected gradient iteration and linearly weighted trajectory average -/

section ProjectedGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Projected gradient iteration on a Hilbert space `H` with constraint set `Θ`, stepsize schedule
`η`, update direction sequence `g`, and initial point `x₀`. -/
noncomputable def projectedGradIter (Θ : Set H) (η : ℕ → ℝ) (g : ℕ → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | t + 1 => metricProj Θ (projectedGradIter Θ η g x₀ t - η t • g t)

/-- Base case of `projectedGradIter`. -/
@[simp]
theorem projectedGradIter_zero (Θ : Set H) (η : ℕ → ℝ) (g : ℕ → H) (x₀ : H) :
    projectedGradIter Θ η g x₀ 0 = x₀ := by rfl

/-- Recursive step of `projectedGradIter`. -/
@[simp]
theorem projectedGradIter_succ (Θ : Set H) (η : ℕ → ℝ) (g : ℕ → H) (x₀ : H) (t : ℕ) :
    projectedGradIter Θ η g x₀ (t + 1) =
      metricProj Θ (projectedGradIter Θ η g x₀ t - η t • g t) := by rfl

/-- Definitional recursion form of `projectedGradIter`. -/
theorem projectedGradIter_def (Θ : Set H) (η : ℕ → ℝ) (g : ℕ → H) (x₀ : H) :
    projectedGradIter Θ η g x₀ = Nat.rec x₀ (fun t x ↦ metricProj Θ (x - η t • g t)) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- When `Θ` is closed and convex and `x₀ ∈ Θ`, every iterate of `projectedGradIter` remains in
`Θ`. -/
theorem projectedGradIter_mem {Θ : Set H} {η : ℕ → ℝ} {g : ℕ → H} {x₀ : H}
    (hx₀ : x₀ ∈ Θ) (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ) (t : ℕ) :
    projectedGradIter Θ η g x₀ t ∈ Θ := by
  cases t with
  | zero => exact hx₀
  | succ t => exact metricProj_mem ⟨x₀, hx₀⟩ hclosed hconv _

/-- On the unconstrained space `Set.univ`, `projectedGradIter` reduces to ordinary gradient
steps. -/
theorem projectedGradIter_univ_succ (η : ℕ → ℝ) (g : ℕ → H) (x₀ : H) (t : ℕ) :
    projectedGradIter Set.univ η g x₀ (t + 1) =
      projectedGradIter Set.univ η g x₀ t - η t • g t := by
  rw [projectedGradIter_succ, metricProj_eq_self (Set.mem_univ _)]

end ProjectedGradient

section LinearWeightedAverage

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- Linearly weighted trajectory average `(2 / (T (T + 1))) ∑_{t=1}^T t • x_t`. -/
noncomputable def linearWeightedAvg (x : ℕ → V) (T : ℕ) : V :=
  (2 / ((T : ℝ) * ((T : ℝ) + 1))) • ∑ t ∈ Finset.Icc 1 T, (t : ℝ) • x t

/-- Definitional unfolding of `linearWeightedAvg`. -/
theorem linearWeightedAvg_def (x : ℕ → V) (T : ℕ) :
    linearWeightedAvg x T =
      (2 / ((T : ℝ) * ((T : ℝ) + 1))) • ∑ t ∈ Finset.Icc 1 T, (t : ℝ) • x t := by rfl

/-- Closed-form sum of the first `T` positive integers cast to `ℝ`. -/
private theorem sum_Icc_natCast_eq (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (t : ℝ) = (T : ℝ) * ((T : ℝ) + 1) / 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ T + 1), ih]
    push_cast
    ring

/-- Convex-combination recurrence for `linearWeightedAvg`. -/
private theorem linearWeightedAvg_succ (x : ℕ → V) {T : ℕ} (hT : 1 ≤ T) :
    linearWeightedAvg x (T + 1) =
      ((T : ℝ) / ((T : ℝ) + 2)) • linearWeightedAvg x T +
        (2 / ((T : ℝ) + 2)) • x (T + 1) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [linearWeightedAvg_def, linearWeightedAvg_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ T + 1),
    smul_add, smul_smul, smul_smul]
  have hc1 : (T : ℝ) / ((T : ℝ) + 2) * (2 / ((T : ℝ) * ((T : ℝ) + 1))) =
      2 / ((((T + 1 : ℕ) : ℝ)) * ((((T + 1 : ℕ) : ℝ)) + 1)) := by
    push_cast
    field_simp
    ring
  have hc2 : 2 / ((((T + 1 : ℕ) : ℝ)) * ((((T + 1 : ℕ) : ℝ)) + 1)) * ((T + 1 : ℕ) : ℝ) =
      2 / ((T : ℝ) + 2) := by
    push_cast
    field_simp
    ring
  rw [hc1, hc2]

/-- Base case `T = 1` of `linearWeightedAvg`. -/
theorem linearWeightedAvg_one (x : ℕ → V) : linearWeightedAvg x 1 = x 1 := by
  rw [linearWeightedAvg_def]
  norm_num

/-- The linearly weighted average of points in a convex set lies in that convex set. -/
theorem linearWeightedAvg_mem_convex {Θ : Set V} {x : ℕ → V} {T : ℕ} (hT : 1 ≤ T)
    (hΘ : Convex ℝ Θ) (hx : ∀ t ∈ Finset.Icc 1 T, x t ∈ Θ) :
    linearWeightedAvg x T ∈ Θ := by
  induction T with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      rw [linearWeightedAvg_one]
      exact hx 1 (by simp)
    · have hk1 : 1 ≤ k := by omega
      rw [linearWeightedAvg_succ x hk1]
      have hprev : linearWeightedAvg x k ∈ Θ :=
        ih hk1 fun t ht ↦ hx t (Finset.Icc_subset_Icc_right (Nat.le_succ k) ht)
      have hlast : x (k + 1) ∈ Θ := hx (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      refine hΘ hprev hlast (by positivity) (by positivity) ?_
      field_simp

/-- Jensen's inequality for `linearWeightedAvg` applied to a convex function `f`. -/
theorem convexOn_linearWeightedAvg_le {Θ : Set V} {f : V → ℝ} {x : ℕ → V} {T : ℕ}
    (hT : 1 ≤ T) (hf : ConvexOn ℝ Θ f) (hx : ∀ t ∈ Finset.Icc 1 T, x t ∈ Θ) :
    f (linearWeightedAvg x T) ≤
      (2 / ((T : ℝ) * ((T : ℝ) + 1))) * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) * f (x t) := by
  induction T with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      rw [linearWeightedAvg_one]
      norm_num
    · have hk1 : 1 ≤ k := by omega
      have hprev_mem : linearWeightedAvg x k ∈ Θ :=
        linearWeightedAvg_mem_convex hk1 hf.1 fun t ht ↦
          hx t (Finset.Icc_subset_Icc_right (Nat.le_succ k) ht)
      have hlast_mem : x (k + 1) ∈ Θ := hx (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum_w : (k : ℝ) / ((k : ℝ) + 2) + 2 / ((k : ℝ) + 2) = 1 := by
        field_simp
      have hstep := hf.2 hprev_mem hlast_mem (by positivity) (by positivity) hsum_w
      have hih := ih hk1 fun t ht ↦ hx t (Finset.Icc_subset_Icc_right (Nat.le_succ k) ht)
      rw [linearWeightedAvg_succ x hk1]
      have hle : f (((k : ℝ) / ((k : ℝ) + 2)) • linearWeightedAvg x k +
          (2 / ((k : ℝ) + 2)) • x (k + 1)) ≤
          ((k : ℝ) / ((k : ℝ) + 2)) *
            ((2 / ((k : ℝ) * ((k : ℝ) + 1))) * ∑ t ∈ Finset.Icc 1 k, (t : ℝ) * f (x t)) +
          (2 / ((k : ℝ) + 2)) * f (x (k + 1)) := by
        calc f (((k : ℝ) / ((k : ℝ) + 2)) • linearWeightedAvg x k +
              (2 / ((k : ℝ) + 2)) • x (k + 1))
            ≤ ((k : ℝ) / ((k : ℝ) + 2)) * f (linearWeightedAvg x k) +
              (2 / ((k : ℝ) + 2)) * f (x (k + 1)) := by
                simpa [smul_eq_mul] using hstep
          _ ≤ ((k : ℝ) / ((k : ℝ) + 2)) *
                ((2 / ((k : ℝ) * ((k : ℝ) + 1))) * ∑ t ∈ Finset.Icc 1 k, (t : ℝ) * f (x t)) +
              (2 / ((k : ℝ) + 2)) * f (x (k + 1)) := by
                gcongr
      refine hle.trans_eq ?_
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), mul_add]
      push_cast
      field_simp
      ring

end LinearWeightedAverage

end

end Optimization
