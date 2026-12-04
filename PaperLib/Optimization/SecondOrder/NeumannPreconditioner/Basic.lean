/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Neumann Series Preconditioners and Polyak–Łojasiewicz Convergence

Reusable theory of truncated Neumann power-series matrix preconditioners, diagonal curvature
preconditioning with double-clipped Gauss–Newton–Bartlett (GNB) diagonal estimates, and linear
convergence under quadratic upper smoothness and the Polyak–Łojasiewicz (PL) condition on
`EuclideanSpace ℝ (Fin n)`:

1. **Truncated Neumann series preconditioners**: iterative vector recurrence
   `PaperLib.Optimization.neumannSeriesIter`, explicit partial-sum matrix
   `PaperLib.Optimization.neumannPrecondMatrix`
   (`∑ j ∈ Finset.range (l + 1), (1 - M * H) ^ j * M`), residual-error identity
   `(M * H) * P_l = (1 - (1 - M * H) ^ (l + 1)) * M`, scalar-seeded variant
   `PaperLib.Optimization.scalarNeumannPrecond`, diagonal specialization
   `PaperLib.Optimization.diagNeumannPrecond` with two-sided spectral envelopes, and
   double-clipped GNB diagonal curvature estimator
   `PaperLib.Optimization.doubleClippedGnbDiag`.
2. **Smoothness, PL condition, and preconditioned linear convergence**: diagonal coordinate
   scaling `PaperLib.Optimization.diagScaleVec`, quadratic upper smoothness
   `PaperLib.Optimization.IsQuadraticUpperSmooth` with gradient-Lipschitz bridge
   `PaperLib.Optimization.isQuadraticUpperSmooth_of_lipschitzWith`, PL inequality
   `PaperLib.Optimization.SatisfiesPolyakLojasiewicz`, diagonal-preconditioned descent
   `PaperLib.Optimization.sub_diagScaleVec_descent_le`, one-step PL contraction
   `PaperLib.Optimization.neumann_pl_step_le`, global uniform linear rate
   `PaperLib.Optimization.neumann_pl_uniform_bound`, asymptotic contraction limit
   `PaperLib.Optimization.neumann_pl_tendsto_rate`, and asymptotic `O(ρ ^ k)` convergence
   `PaperLib.Optimization.neumann_pl_isBigO_of_gt`.

## Main declarations

- **Neumann series preconditioners**: `PaperLib.Optimization.neumannSeriesIter`,
  `PaperLib.Optimization.neumannSeriesIter_def`,
  `PaperLib.Optimization.neumannSeriesIter_zero`,
  `PaperLib.Optimization.neumannSeriesIter_succ`,
  `PaperLib.Optimization.neumannSeriesIter_zero_grad`,
  `PaperLib.Optimization.neumannPrecondMatrix`,
  `PaperLib.Optimization.neumannPrecondMatrix_def`,
  `PaperLib.Optimization.neumannPrecondMatrix_zero`,
  `PaperLib.Optimization.neumannPrecondMatrix_succ`,
  `PaperLib.Optimization.neumannSeriesIter_eq_precondMatrix_mulVec`,
  `PaperLib.Optimization.mul_neumannPrecondMatrix_eq`,
  `PaperLib.Optimization.scalarNeumannPrecond`,
  `PaperLib.Optimization.scalarNeumannPrecond_def`,
  `PaperLib.Optimization.scalarNeumannPrecond_zero`,
  `PaperLib.Optimization.scalarNeumannPrecond_succ`,
  `PaperLib.Optimization.scalarNeumannPrecond_eq_one_sub_pow_mul_inv`.
- **Diagonal Neumann & double-clipped GNB**: `PaperLib.Optimization.diagNeumannPrecond`,
  `PaperLib.Optimization.diagNeumannPrecond_def`,
  `PaperLib.Optimization.diagNeumannPrecond_zero`,
  `PaperLib.Optimization.diagNeumannPrecond_succ`,
  `PaperLib.Optimization.scalarNeumannPrecond_diagonal`,
  `PaperLib.Optimization.diagNeumannPrecond_eq_div`,
  `PaperLib.Optimization.diagNeumannPrecond_ge_alpha`,
  `PaperLib.Optimization.diagNeumannPrecond_bounds`,
  `PaperLib.Optimization.doubleClippedGnbDiag`,
  `PaperLib.Optimization.doubleClippedGnbDiag_def`,
  `PaperLib.Optimization.doubleClippedGnbDiag_apply`,
  `PaperLib.Optimization.doubleClippedGnbDiag_mem_Icc`.
- **Smoothness, PL & linear convergence**: `PaperLib.Optimization.diagScaleVec`,
  `PaperLib.Optimization.diagScaleVec_def`, `PaperLib.Optimization.diagScaleVec_apply`,
  `PaperLib.Optimization.diagScaleVec_zero_right`,
  `PaperLib.Optimization.diagScaleVec_zero_left`,
  `PaperLib.Optimization.norm_diagScaleVec_sq`,
  `PaperLib.Optimization.inner_diagScaleVec_self`,
  `PaperLib.Optimization.IsQuadraticUpperSmooth`,
  `PaperLib.Optimization.isQuadraticUpperSmooth_def`,
  `PaperLib.Optimization.isQuadraticUpperSmooth_iff`,
  `PaperLib.Optimization.isQuadraticUpperSmooth_of_lipschitzWith`,
  `PaperLib.Optimization.SatisfiesPolyakLojasiewicz`,
  `PaperLib.Optimization.satisfiesPolyakLojasiewicz_def`,
  `PaperLib.Optimization.satisfiesPolyakLojasiewicz_iff`,
  `PaperLib.Optimization.sub_diagScaleVec_descent_le`,
  `PaperLib.Optimization.neumann_pl_asymp_rate_bounds`,
  `PaperLib.Optimization.neumann_pl_step_le`,
  `PaperLib.Optimization.neumann_pl_uniform_bound`,
  `PaperLib.Optimization.neumann_pl_tendsto_rate`,
  `PaperLib.Optimization.neumann_pl_isBigO_of_gt`.
-/

public section

open Filter Matrix Set
open scoped NNReal Topology

namespace PaperLib.Optimization

/-! ### Truncated Neumann Series Preconditioners -/

section NeumannSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Truncated Neumann series iteration for preconditioner seed `M`, matrix `H`, and vector `g`:
- `neumannSeriesIter M H g 0 = M *ᵥ g`,
- `neumannSeriesIter M H g (l + 1) = M *ᵥ g + (1 - M * H) *ᵥ neumannSeriesIter M H g l`. -/
def neumannSeriesIter (M H : Matrix ι ι ℝ) (g : ι → ℝ) : ℕ → ι → ℝ
  | 0 => M *ᵥ g
  | l + 1 => M *ᵥ g + (1 - M * H) *ᵥ neumannSeriesIter M H g l

/-- Definitional pattern-matching equation for `PaperLib.Optimization.neumannSeriesIter`. -/
theorem neumannSeriesIter_def (M H : Matrix ι ι ℝ) (g : ι → ℝ) (l : ℕ) :
    neumannSeriesIter M H g l =
      match l with
      | 0 => M *ᵥ g
      | j + 1 => M *ᵥ g + (1 - M * H) *ᵥ neumannSeriesIter M H g j := by
  cases l <;> rfl

/-- Base case `l = 0` of `PaperLib.Optimization.neumannSeriesIter`. -/
@[simp, grind =]
theorem neumannSeriesIter_zero (M H : Matrix ι ι ℝ) (g : ι → ℝ) :
    neumannSeriesIter M H g 0 = M *ᵥ g := by rfl

/-- Inductive step `l + 1` of `PaperLib.Optimization.neumannSeriesIter`. -/
@[simp, grind =]
theorem neumannSeriesIter_succ (M H : Matrix ι ι ℝ) (g : ι → ℝ) (l : ℕ) :
    neumannSeriesIter M H g (l + 1) =
      M *ᵥ g + (1 - M * H) *ᵥ neumannSeriesIter M H g l := by rfl

/-- At zero gradient `g = 0`, `PaperLib.Optimization.neumannSeriesIter` vanishes identically. -/
@[simp, grind =]
theorem neumannSeriesIter_zero_grad (M H : Matrix ι ι ℝ) (l : ℕ) :
    neumannSeriesIter M H 0 l = 0 := by
  induction l with
  | zero => simp
  | succ l ih => simp [ih]

/-- Truncated Neumann series preconditioning matrix
`∑ j ∈ Finset.range (l + 1), (1 - M * H) ^ j * M`. -/
def neumannPrecondMatrix (M H : Matrix ι ι ℝ) (l : ℕ) : Matrix ι ι ℝ :=
  ∑ j ∈ Finset.range (l + 1), (1 - M * H) ^ j * M

/-- Definitional unfolding of `PaperLib.Optimization.neumannPrecondMatrix`. -/
theorem neumannPrecondMatrix_def (M H : Matrix ι ι ℝ) (l : ℕ) :
    neumannPrecondMatrix M H l = ∑ j ∈ Finset.range (l + 1), (1 - M * H) ^ j * M := by rfl

/-- Base case `l = 0` of `PaperLib.Optimization.neumannPrecondMatrix`. -/
@[simp, grind =]
theorem neumannPrecondMatrix_zero (M H : Matrix ι ι ℝ) :
    neumannPrecondMatrix M H 0 = M := by simp [neumannPrecondMatrix_def]

/-- Inductive step `l + 1` of `PaperLib.Optimization.neumannPrecondMatrix`. -/
@[simp, grind =]
theorem neumannPrecondMatrix_succ (M H : Matrix ι ι ℝ) (l : ℕ) :
    neumannPrecondMatrix M H (l + 1) =
      neumannPrecondMatrix M H l + (1 - M * H) ^ (l + 1) * M := by
  simp [neumannPrecondMatrix_def, Finset.sum_range_succ]

private lemma neumannPrecondMatrix_succ_left (M H : Matrix ι ι ℝ) (l : ℕ) :
    neumannPrecondMatrix M H (l + 1) = M + (1 - M * H) * neumannPrecondMatrix M H l := by
  rw [neumannPrecondMatrix_def, Finset.sum_range_succ', pow_zero, Matrix.one_mul, add_comm,
    neumannPrecondMatrix_def, Matrix.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ', Matrix.mul_assoc]

/-- The iterative Neumann vector update equals multiplication by `neumannPrecondMatrix`. -/
theorem neumannSeriesIter_eq_precondMatrix_mulVec (M H : Matrix ι ι ℝ) (g : ι → ℝ) (l : ℕ) :
    neumannSeriesIter M H g l = neumannPrecondMatrix M H l *ᵥ g := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [neumannSeriesIter_succ, ih, neumannPrecondMatrix_succ_left, Matrix.add_mulVec,
      Matrix.mulVec_mulVec]

/-- Telescoping matrix identity:
`(M * H) * neumannPrecondMatrix M H l = (1 - (1 - M * H) ^ (l + 1)) * M`. -/
theorem mul_neumannPrecondMatrix_eq (M H : Matrix ι ι ℝ) (l : ℕ) :
    (M * H) * neumannPrecondMatrix M H l = (1 - (1 - M * H) ^ (l + 1)) * M := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hterm : (M * H) * (1 - M * H) ^ (l + 1) =
        (1 - M * H) ^ (l + 1) - (1 - M * H) ^ (l + 2) := by
      calc
        (M * H) * (1 - M * H) ^ (l + 1)
          = (1 - (1 - M * H)) * (1 - M * H) ^ (l + 1) := by rw [sub_sub_cancel]
        _ = (1 - M * H) ^ (l + 1) - (1 - M * H) ^ (l + 2) := by
            rw [Matrix.sub_mul, Matrix.one_mul, ← pow_succ']
    rw [neumannPrecondMatrix_succ, Matrix.mul_add, ih, ← Matrix.mul_assoc, hterm,
      ← Matrix.add_mul, sub_add_sub_cancel]

/-- Scalar-seeded truncated Neumann preconditioner `neumannPrecondMatrix (α • 1) H l`. -/
def scalarNeumannPrecond (α : ℝ) (H : Matrix ι ι ℝ) (l : ℕ) : Matrix ι ι ℝ :=
  neumannPrecondMatrix (α • 1) H l

/-- Definitional unfolding of `PaperLib.Optimization.scalarNeumannPrecond`. -/
theorem scalarNeumannPrecond_def (α : ℝ) (H : Matrix ι ι ℝ) (l : ℕ) :
    scalarNeumannPrecond α H l = neumannPrecondMatrix (α • 1) H l := by rfl

/-- Base case `l = 0` of `PaperLib.Optimization.scalarNeumannPrecond`. -/
@[simp, grind =]
theorem scalarNeumannPrecond_zero (α : ℝ) (H : Matrix ι ι ℝ) :
    scalarNeumannPrecond α H 0 = α • 1 := by simp [scalarNeumannPrecond_def]

/-- Inductive step `l + 1` of `PaperLib.Optimization.scalarNeumannPrecond`. -/
@[simp, grind =]
theorem scalarNeumannPrecond_succ (α : ℝ) (H : Matrix ι ι ℝ) (l : ℕ) :
    scalarNeumannPrecond α H (l + 1) =
      scalarNeumannPrecond α H l + (1 - α • H) ^ (l + 1) * (α • 1) := by
  simp [scalarNeumannPrecond_def]

/-- Closed-form inverse representation for `scalarNeumannPrecond α H l` when `α ≠ 0` and
`IsUnit H.det`. -/
theorem scalarNeumannPrecond_eq_one_sub_pow_mul_inv {α : ℝ} {H : Matrix ι ι ℝ}
    (hα : α ≠ 0) (hH : IsUnit H.det) (l : ℕ) :
    scalarNeumannPrecond α H l = (1 - (1 - α • H) ^ (l + 1)) * H⁻¹ := by
  have hmul := mul_neumannPrecondMatrix_eq (α • (1 : Matrix ι ι ℝ)) H l
  rw [← scalarNeumannPrecond_def] at hmul
  have h1 : (α • (1 : Matrix ι ι ℝ)) * H = α • H := by simp
  have h2 : (1 - (1 - α • H) ^ (l + 1)) * (α • (1 : Matrix ι ι ℝ)) =
      α • (1 - (1 - α • H) ^ (l + 1)) := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [h1] at hmul; rw [h2] at hmul
  have hcomm1 : Commute H⁻¹ (1 - α • H) := by
    rw [Commute, SemiconjBy, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.nonsing_inv_mul H hH,
      Matrix.mul_nonsing_inv H hH]
  have hcomm : Commute H⁻¹ (1 - (1 - α • H) ^ (l + 1)) :=
    (Commute.one_right H⁻¹).sub_right (hcomm1.pow_right (l + 1))
  calc
    scalarNeumannPrecond α H l
      = (H⁻¹ * H) * scalarNeumannPrecond α H l := by
          rw [Matrix.nonsing_inv_mul H hH, Matrix.one_mul]
    _ = H⁻¹ * (α⁻¹ • (α • H)) * scalarNeumannPrecond α H l := by
          rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
    _ = α⁻¹ • (H⁻¹ * ((α • H) * scalarNeumannPrecond α H l)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = α⁻¹ • (H⁻¹ * (α • (1 - (1 - α • H) ^ (l + 1)))) := by rw [hmul]
    _ = H⁻¹ * (1 - (1 - α • H) ^ (l + 1)) := by
          rw [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul]
    _ = (1 - (1 - α • H) ^ (l + 1)) * H⁻¹ := hcomm.eq

end NeumannSeries

/-! ### Diagonal Neumann Preconditioner and Double-Clipped GNB Estimator -/

section DiagonalNeumann

/-- Coordinate-wise diagonal truncated Neumann series preconditioner
`∑ j ∈ Finset.range (l + 1), (1 - α * h i) ^ j * α`. -/
def diagNeumannPrecond {ι : Type*} (α : ℝ) (h : ι → ℝ) (l : ℕ) (i : ι) : ℝ :=
  ∑ j ∈ Finset.range (l + 1), (1 - α * h i) ^ j * α

/-- Definitional unfolding of `PaperLib.Optimization.diagNeumannPrecond`. -/
theorem diagNeumannPrecond_def {ι : Type*} (α : ℝ) (h : ι → ℝ) (l : ℕ) (i : ι) :
    diagNeumannPrecond α h l i = ∑ j ∈ Finset.range (l + 1), (1 - α * h i) ^ j * α := by rfl

/-- Base case `l = 0` of `PaperLib.Optimization.diagNeumannPrecond`. -/
@[simp, grind =]
theorem diagNeumannPrecond_zero {ι : Type*} (α : ℝ) (h : ι → ℝ) (i : ι) :
    diagNeumannPrecond α h 0 i = α := by simp [diagNeumannPrecond_def]

/-- Inductive step `l + 1` of `PaperLib.Optimization.diagNeumannPrecond`. -/
@[simp, grind =]
theorem diagNeumannPrecond_succ {ι : Type*} (α : ℝ) (h : ι → ℝ) (l : ℕ) (i : ι) :
    diagNeumannPrecond α h (l + 1) i =
      diagNeumannPrecond α h l i + (1 - α * h i) ^ (l + 1) * α := by
  simp [diagNeumannPrecond_def, Finset.sum_range_succ]

/-- For a diagonal matrix `Matrix.diagonal h`, `scalarNeumannPrecond α (Matrix.diagonal h) l`
equals `Matrix.diagonal (diagNeumannPrecond α h l)`. -/
theorem scalarNeumannPrecond_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (h : ι → ℝ) (l : ℕ) :
    scalarNeumannPrecond α (Matrix.diagonal h) l = Matrix.diagonal (diagNeumannPrecond α h l) := by
  induction l with
  | zero => ext a b; by_cases hab : a = b <;> simp [hab]
  | succ l ih =>
    rw [scalarNeumannPrecond_succ, ih]
    have hbase : 1 - α • Matrix.diagonal h = Matrix.diagonal (fun i ↦ 1 - α * h i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hbase, Matrix.diagonal_pow, Matrix.mul_smul, Matrix.mul_one]
    ext a b; by_cases hab : a = b <;> simp [hab, diagNeumannPrecond_succ]; ring

/-- Closed-form geometric-series quotient for `diagNeumannPrecond α h l i` when `h i ≠ 0`. -/
theorem diagNeumannPrecond_eq_div {ι : Type*} (α : ℝ) (h : ι → ℝ) (l : ℕ) {i : ι} (hi : h i ≠ 0) :
    diagNeumannPrecond α h l i = (1 - (1 - α * h i) ^ (l + 1)) / h i := by
  refine eq_div_of_mul_eq hi ?_
  rw [diagNeumannPrecond_def, Finset.sum_mul]
  have hterm : ∀ j, (1 - α * h i) ^ j * α * h i =
      (1 - α * h i) ^ j * (1 - (1 - α * h i)) := fun j ↦ by ring
  simp_rw [hterm, ← Finset.sum_mul]
  exact geom_sum_mul_neg (1 - α * h i) (l + 1)

/-- Monotonicity lower bound `α ≤ diagNeumannPrecond α h l i` when `0 ≤ α`, `h i ≤ MH`, and
`α * MH ≤ 1`. -/
theorem diagNeumannPrecond_ge_alpha {ι : Type*} {α MH : ℝ} {h : ι → ℝ} (l : ℕ) {i : ι}
    (hα : 0 ≤ α) (hMH : h i ≤ MH) (hαMH : α * MH ≤ 1) :
    α ≤ diagNeumannPrecond α h l i := by
  have hnonneg : 0 ≤ 1 - α * h i := by nlinarith
  calc
    α = (1 - α * h i) ^ 0 * α := by simp
    _ ≤ ∑ j ∈ Finset.range (l + 1), (1 - α * h i) ^ j * α :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (pow_nonneg hnonneg j) hα)
          (Finset.mem_range.mpr (Nat.zero_lt_succ l))
    _ = diagNeumannPrecond α h l i := rfl

/-- Two-sided spectral bounds on `diagNeumannPrecond α h l i` when `0 < mH ≤ h i ≤ MH`,
`0 < α`, and `α * MH ≤ 1`. -/
theorem diagNeumannPrecond_bounds {ι : Type*} {α mH MH : ℝ} {h : ι → ℝ} (l : ℕ) {i : ι}
    (hmH_pos : 0 < mH) (hmH : mH ≤ h i) (hMH : h i ≤ MH) (hα_pos : 0 < α) (hαMH : α * MH ≤ 1) :
    (1 - (1 - α * mH) ^ (l + 1)) / MH ≤ diagNeumannPrecond α h l i ∧
      diagNeumannPrecond α h l i ≤ 1 / mH := by
  have hi_pos : 0 < h i := lt_of_lt_of_le hmH_pos hmH
  have hMH_pos : 0 < MH := lt_of_lt_of_le hi_pos hMH
  rw [diagNeumannPrecond_eq_div α h l hi_pos.ne']
  have h1 : 0 ≤ 1 - α * h i := by nlinarith
  have h2 : 1 - α * h i ≤ 1 - α * mH := by nlinarith
  have hpow_le : (1 - α * h i) ^ (l + 1) ≤ (1 - α * mH) ^ (l + 1) :=
    pow_le_pow_left₀ h1 h2 (l + 1)
  have hnum_nonneg : 0 ≤ 1 - (1 - α * h i) ^ (l + 1) := by
    linarith [pow_le_one₀ h1 (by nlinarith : 1 - α * h i ≤ 1) (n := l + 1)]
  refine ⟨?_, ?_⟩
  · calc
      (1 - (1 - α * mH) ^ (l + 1)) / MH
        ≤ (1 - (1 - α * h i) ^ (l + 1)) / MH :=
            div_le_div_of_nonneg_right (by linarith) hMH_pos.le
      _ ≤ (1 - (1 - α * h i) ^ (l + 1)) / h i :=
            div_le_div_of_nonneg_left hnum_nonneg hi_pos hMH
  · calc
      (1 - (1 - α * h i) ^ (l + 1)) / h i
        ≤ 1 / h i := div_le_div_of_nonneg_right (by linarith [pow_nonneg h1 (l + 1)]) hi_pos.le
      _ ≤ 1 / mH := one_div_le_one_div_of_le hmH_pos hmH

/-- Double-clipped Gauss–Newton–Bartlett (GNB) diagonal curvature estimator
`min (max (g i ^ 2) mH) MH`. -/
def doubleClippedGnbDiag {ι : Type*} (g : ι → ℝ) (mH MH : ℝ) (i : ι) : ℝ :=
  min (max (g i ^ 2) mH) MH

/-- Definitional unfolding of `PaperLib.Optimization.doubleClippedGnbDiag`. -/
theorem doubleClippedGnbDiag_def {ι : Type*} (g : ι → ℝ) (mH MH : ℝ) (i : ι) :
    doubleClippedGnbDiag g mH MH i = min (max (g i ^ 2) mH) MH := by rfl

/-- Coordinate evaluation of `PaperLib.Optimization.doubleClippedGnbDiag`. -/
@[simp, grind =]
theorem doubleClippedGnbDiag_apply {ι : Type*} (g : ι → ℝ) (mH MH : ℝ) (i : ι) :
    doubleClippedGnbDiag g mH MH i = min (max (g i ^ 2) mH) MH := by rfl

/-- For `mH ≤ MH`, `doubleClippedGnbDiag g mH MH i` lies in `Set.Icc mH MH`. -/
theorem doubleClippedGnbDiag_mem_Icc {ι : Type*} (g : ι → ℝ) {mH MH : ℝ} (hmHMH : mH ≤ MH)
    (i : ι) :
    doubleClippedGnbDiag g mH MH i ∈ Set.Icc mH MH :=
  ⟨le_min (le_max_right (g i ^ 2) mH) hmHMH, min_le_right _ MH⟩

end DiagonalNeumann

/-! ### Smoothness, Polyak–Łojasiewicz Condition, and Preconditioned Linear Convergence -/

section SmoothPLConvergence

/-- Coordinate-wise diagonal scaling on `EuclideanSpace ℝ (Fin n)`:
`(diagScaleVec p v) i = p i * v i`. -/
noncomputable def diagScaleVec {n : ℕ} (p : Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ p i * v i)

/-- Definitional unfolding of `PaperLib.Optimization.diagScaleVec`. -/
theorem diagScaleVec_def {n : ℕ} (p : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    diagScaleVec p v = (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ p i * v i) := by rfl

/-- Coordinate evaluation of `PaperLib.Optimization.diagScaleVec`. -/
@[simp, grind =]
theorem diagScaleVec_apply {n : ℕ} (p : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    diagScaleVec p v i = p i * v i := by rfl

/-- Zero vector right identity for `PaperLib.Optimization.diagScaleVec`. -/
@[simp, grind =]
theorem diagScaleVec_zero_right {n : ℕ} (p : Fin n → ℝ) :
    diagScaleVec p 0 = 0 := by ext i; simp

/-- Zero weights left identity for `PaperLib.Optimization.diagScaleVec`. -/
@[simp, grind =]
theorem diagScaleVec_zero_left {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    diagScaleVec 0 v = 0 := by ext i; simp

/-- Squared Euclidean norm of `diagScaleVec p v`. -/
theorem norm_diagScaleVec_sq {n : ℕ} (p : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖diagScaleVec p v‖ ^ 2 = ∑ i : Fin n, p i ^ 2 * v i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diagScaleVec_apply]; ring

/-- Inner product of `diagScaleVec p v` with `v`. -/
theorem inner_diagScaleVec_self {n : ℕ} (p : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (diagScaleVec p v) v = ∑ i : Fin n, p i * v i ^ 2 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diagScaleVec_apply, RCLike.inner_apply, conj_trivial]; ring

/-- Quadratic upper smoothness (`β`-smoothness) for `(f, grad)` on `EuclideanSpace ℝ (Fin n)`:
`0 < β` and `f y ≤ f x + inner ℝ (grad x) (y - x) + (β / 2) * ‖y - x‖ ^ 2` for all `x, y`. -/
def IsQuadraticUpperSmooth {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β : ℝ) : Prop :=
  0 < β ∧ ∀ x y, f y ≤ f x + inner ℝ (grad x) (y - x) + (β / 2) * ‖y - x‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.IsQuadraticUpperSmooth`. -/
theorem isQuadraticUpperSmooth_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    IsQuadraticUpperSmooth f grad β =
      (0 < β ∧ ∀ x y, f y ≤ f x + inner ℝ (grad x) (y - x) + (β / 2) * ‖y - x‖ ^ 2) := by rfl

/-- Characterization equivalence for `PaperLib.Optimization.IsQuadraticUpperSmooth`. -/
theorem isQuadraticUpperSmooth_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    IsQuadraticUpperSmooth f grad β ↔
      0 < β ∧ ∀ x y, f y ≤ f x + inner ℝ (grad x) (y - x) + (β / 2) * ‖y - x‖ ^ 2 := Iff.rfl

/-- Descent-lemma bridge: a differentiable objective on `EuclideanSpace ℝ (Fin n)` with
`β`-Lipschitz gradient (`0 < β`) satisfies `IsQuadraticUpperSmooth f grad β`. -/
theorem isQuadraticUpperSmooth_of_lipschitzWith {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hf : ∀ x, HasGradientAt f (grad x) x) (hgrad : LipschitzWith β.toNNReal grad)
    (hβ : 0 < β) :
    IsQuadraticUpperSmooth f grad β := by
  refine ⟨hβ, fun x y ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ f (AffineMap.lineMap (k := ℝ) x y t)
  let B : ℝ → ℝ := fun t ↦
    f x + inner ℝ (grad x) (y - x) * t + (β / 2) * ‖y - x‖ ^ 2 * t ^ 2
  have hφ : ∀ t : ℝ, HasDerivAt φ (inner ℝ (grad (AffineMap.lineMap (k := ℝ) x y t)) (y - x)) t :=
    fun t ↦ by
      have hd := (hf (AffineMap.lineMap (k := ℝ) x y t)).hasFDerivAt.comp_hasDerivAt t
        AffineMap.hasDerivAt_lineMap
      rwa [InnerProductSpace.toDual_apply_apply] at hd
  have hB : ∀ t : ℝ, HasDerivAt B (inner ℝ (grad x) (y - x) + β * ‖y - x‖ ^ 2 * t) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ inner ℝ (grad x) (y - x) * s)
          (inner ℝ (grad x) (y - x)) t := by
        simpa using (hasDerivAt_id t).const_mul (inner ℝ (grad x) (y - x))
      have h2 : HasDerivAt (fun s : ℝ ↦ (β / 2) * ‖y - x‖ ^ 2 * s ^ 2)
          (β * ‖y - x‖ ^ 2 * t) t := by
        have hp := (hasDerivAt_pow 2 t).const_mul ((β / 2) * ‖y - x‖ ^ 2)
        convert hp using 1
        ring
      exact (h1.const_add (f x)).add h2
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      inner ℝ (grad (AffineMap.lineMap (k := ℝ) x y t)) (y - x) ≤
        inner ℝ (grad x) (y - x) + β * ‖y - x‖ ^ 2 * t := by
    intro t ht
    have hcs := real_inner_le_norm (grad (AffineMap.lineMap (k := ℝ) x y t) - grad x) (y - x)
    rw [inner_sub_left] at hcs
    have hlip : ‖grad (AffineMap.lineMap (k := ℝ) x y t) - grad x‖ ≤
        β * ‖AffineMap.lineMap (k := ℝ) x y t - x‖ := by
      have hd := hgrad.dist_le_mul (AffineMap.lineMap (k := ℝ) x y t) x
      rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal β hβ.le] at hd
    have hsub : AffineMap.lineMap (k := ℝ) x y t - x = t • (y - x) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlip
    nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - x))]
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hφ t).hasDerivWithinAt)
    (by simp [φ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt)
    hbound
    (Set.right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = f y := by simp [φ]
  have hB1 : B 1 = f x + inner ℝ (grad x) (y - x) + (β / 2) * ‖y - x‖ ^ 2 := by
    simp [B]
  rwa [hφ1, hB1] at hle

/-- Polyak–Łojasiewicz (PL) condition with lower bound `fStar` and constant `μ > 0`:
`0 < μ`, `∀ x, fStar ≤ f x`, and `∀ x, (1 / 2 : ℝ) * ‖grad x‖ ^ 2 ≥ μ * (f x - fStar)`. -/
def SatisfiesPolyakLojasiewicz {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (fStar μ : ℝ) : Prop :=
  0 < μ ∧ (∀ x, fStar ≤ f x) ∧ ∀ x, (1 / 2 : ℝ) * ‖grad x‖ ^ 2 ≥ μ * (f x - fStar)

/-- Definitional unfolding of `PaperLib.Optimization.SatisfiesPolyakLojasiewicz`. -/
theorem satisfiesPolyakLojasiewicz_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (fStar μ : ℝ) :
    SatisfiesPolyakLojasiewicz f grad fStar μ =
      (0 < μ ∧ (∀ x, fStar ≤ f x) ∧ ∀ x, (1 / 2 : ℝ) * ‖grad x‖ ^ 2 ≥ μ * (f x - fStar)) := by rfl

/-- Characterization equivalence for `PaperLib.Optimization.SatisfiesPolyakLojasiewicz`. -/
theorem satisfiesPolyakLojasiewicz_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (fStar μ : ℝ) :
    SatisfiesPolyakLojasiewicz f grad fStar μ ↔
      0 < μ ∧ (∀ x, fStar ≤ f x) ∧ ∀ x, (1 / 2 : ℝ) * ‖grad x‖ ^ 2 ≥ μ * (f x - fStar) :=
  Iff.rfl

/-- Sufficient decrease for a diagonally preconditioned gradient step `x - diagScaleVec p (grad x)`
when `0 ≤ pmin ≤ p i ≤ pmax` and `β * pmax ≤ 2`. -/
theorem sub_diagScaleVec_descent_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {β pmin pmax : ℝ} {p : Fin n → ℝ}
    (hf : IsQuadraticUpperSmooth f grad β) (hpmin : 0 ≤ pmin) (hpmax : β * pmax ≤ 2)
    (hp : ∀ i, pmin ≤ p i ∧ p i ≤ pmax) (x : EuclideanSpace ℝ (Fin n)) :
    f (x - diagScaleVec p (grad x)) ≤ f x - pmin * (1 - (β / 2) * pmax) * ‖grad x‖ ^ 2 := by
  have hsmooth := hf.2 x (x - diagScaleVec p (grad x))
  have hsub : (x - diagScaleVec p (grad x)) - x = -diagScaleVec p (grad x) := by abel
  rw [hsub, inner_neg_right, real_inner_comm, inner_diagScaleVec_self, norm_neg,
    norm_diagScaleVec_sq] at hsmooth
  have hcoeff : ∀ i : Fin n,
      pmin * (1 - (β / 2) * pmax) * (grad x i) ^ 2 ≤
        (p i - (β / 2) * p i ^ 2) * (grad x i) ^ 2 := by
    intro i
    have hpi := hp i
    have h1 : 0 ≤ 1 - (β / 2) * pmax := by linarith
    have h2 : 1 - (β / 2) * pmax ≤ 1 - (β / 2) * p i := by
      nlinarith [hf.1]
    have h3 : pmin * (1 - (β / 2) * pmax) ≤ p i * (1 - (β / 2) * p i) :=
      mul_le_mul hpi.1 h2 h1 (le_trans hpmin hpi.1)
    have h4 : p i * (1 - (β / 2) * p i) = p i - (β / 2) * p i ^ 2 := by ring
    rw [h4] at h3
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg (grad x i))
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoeff i
  have hnorm : pmin * (1 - (β / 2) * pmax) * ‖grad x‖ ^ 2 =
      ∑ i : Fin n, pmin * (1 - (β / 2) * pmax) * (grad x i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  have hrhs : ∑ i : Fin n, (p i - (β / 2) * p i ^ 2) * (grad x i) ^ 2 =
      (∑ i : Fin n, p i * (grad x i) ^ 2) - (β / 2) * ∑ i : Fin n, p i ^ 2 * (grad x i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

/-- Bounds `0 ≤ ρInf ∧ ρInf < 1` for the asymptotic contraction factor
`ρInf = 1 - μ * (2 * mH - β) / (mH * MH)`. -/
theorem neumann_pl_asymp_rate_bounds {μ mH MH β : ℝ}
    (hμ_pos : 0 < μ) (hmH_pos : 0 < mH) (hmHMH : mH ≤ MH) (hβmH : β < 2 * mH)
    (hμ : μ ≤ (mH * MH) / (2 * mH - β)) :
    0 ≤ 1 - μ * (2 * mH - β) / (mH * MH) ∧ 1 - μ * (2 * mH - β) / (mH * MH) < 1 := by
  have hMH_pos : 0 < MH := lt_of_lt_of_le hmH_pos hmHMH
  have hden_pos : 0 < 2 * mH - β := sub_pos.mpr hβmH
  have hmHMH_pos : 0 < mH * MH := mul_pos hmH_pos hMH_pos
  have hc_pos : 0 < μ * (2 * mH - β) / (mH * MH) :=
    div_pos (mul_pos hμ_pos hden_pos) hmHMH_pos
  have hc_le : μ * (2 * mH - β) / (mH * MH) ≤ 1 := by
    rw [div_le_one hmHMH_pos]
    have hmul := mul_le_mul_of_nonneg_right hμ hden_pos.le
    rwa [div_mul_cancel₀ _ hden_pos.ne'] at hmul
  exact ⟨sub_nonneg.mpr hc_le, sub_lt_self 1 hc_pos⟩

/-- One-step PL contraction for the `k`-step diagonal Neumann preconditioner
`diagNeumannPrecond α h k`. -/
theorem neumann_pl_step_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {β fStar μ mH MH α : ℝ} {h : Fin n → ℝ}
    (hf : IsQuadraticUpperSmooth f grad β)
    (hpl : SatisfiesPolyakLojasiewicz f grad fStar μ)
    (hmH_pos : 0 < mH) (hmHMH : mH ≤ MH) (hβmH : β < 2 * mH)
    (hμ : μ ≤ (mH * MH) / (2 * mH - β)) (hα_pos : 0 < α) (hαMH : α * MH ≤ 1)
    (hh : ∀ i, mH ≤ h i ∧ h i ≤ MH) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ 1 - (μ * (2 * mH - β) / (mH * MH)) * (1 - (1 - α * mH) ^ (k + 1)) ∧
      1 - (μ * (2 * mH - β) / (mH * MH)) * (1 - (1 - α * mH) ^ (k + 1)) < 1 ∧
      f (x - diagScaleVec (diagNeumannPrecond α h k) (grad x)) - fStar ≤
        (1 - (μ * (2 * mH - β) / (mH * MH)) * (1 - (1 - α * mH) ^ (k + 1))) *
          (f x - fStar) := by
  have hMH_pos : 0 < MH := lt_of_lt_of_le hmH_pos hmHMH
  have hbounds := neumann_pl_asymp_rate_bounds hpl.1 hmH_pos hmHMH hβmH hμ
  have hc_pos : 0 < μ * (2 * mH - β) / (mH * MH) := by linarith [hbounds.2]
  have hc_le : μ * (2 * mH - β) / (mH * MH) ≤ 1 := sub_nonneg.mp hbounds.1
  have hbase_nonneg : 0 ≤ 1 - α * mH := by nlinarith
  have hbase_lt : 1 - α * mH < 1 := by linarith [mul_pos hα_pos hmH_pos]
  have hpow_lt : (1 - α * mH) ^ (k + 1) < 1 :=
    pow_lt_one₀ hbase_nonneg hbase_lt (Nat.succ_ne_zero k)
  have hq_pos : 0 < 1 - (1 - α * mH) ^ (k + 1) := sub_pos.mpr hpow_lt
  have hq_le : 1 - (1 - α * mH) ^ (k + 1) ≤ 1 := by linarith [pow_nonneg hbase_nonneg (k + 1)]
  refine ⟨sub_nonneg.mpr (by nlinarith), sub_lt_self 1 (mul_pos hc_pos hq_pos), ?_⟩
  set pmin : ℝ := (1 - (1 - α * mH) ^ (k + 1)) / MH
  set pmax : ℝ := 1 / mH
  have hpmin : 0 ≤ pmin := div_nonneg hq_pos.le hMH_pos.le
  have hpmax : β * pmax ≤ 2 := by
    rw [show β * (1 / mH) = β / mH by ring, div_le_iff₀ hmH_pos]
    linarith
  have hp : ∀ i, pmin ≤ diagNeumannPrecond α h k i ∧ diagNeumannPrecond α h k i ≤ pmax :=
    fun i ↦ diagNeumannPrecond_bounds k hmH_pos (hh i).1 (hh i).2 hα_pos hαMH
  have hdesc := sub_diagScaleVec_descent_le hf hpmin hpmax hp x
  have hcoeff_nonneg : 0 ≤ pmin * (1 - (β / 2) * pmax) := mul_nonneg hpmin (by linarith)
  have hpl_x : 2 * μ * (f x - fStar) ≤ ‖grad x‖ ^ 2 := by linarith [hpl.2.2 x]
  have hmul_pl := mul_le_mul_of_nonneg_left hpl_x hcoeff_nonneg
  have hid : pmin * (1 - (β / 2) * pmax) * (2 * μ * (f x - fStar)) =
      (μ * (2 * mH - β) / (mH * MH)) * (1 - (1 - α * mH) ^ (k + 1)) * (f x - fStar) := by
    simp only [pmin, pmax]
    field_simp [hmH_pos.ne', hMH_pos.ne']
  linarith

/-- Global uniform geometric decay bound for diagonal Neumann-preconditioned gradient descent
under smoothness and the PL condition. -/
theorem neumann_pl_uniform_bound {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {β fStar μ mH MH α : ℝ} {h : ℕ → Fin n → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsQuadraticUpperSmooth f grad β)
    (hpl : SatisfiesPolyakLojasiewicz f grad fStar μ)
    (hmH_pos : 0 < mH) (hmHMH : mH ≤ MH) (hβmH : β < 2 * mH)
    (hμ : μ ≤ (mH * MH) / (2 * mH - β)) (hα_pos : 0 < α) (hαMH : α * MH ≤ 1)
    (hh : ∀ k i, mH ≤ h k i ∧ h k i ≤ MH)
    (hx : ∀ k, x (k + 1) =
      x k - diagScaleVec (diagNeumannPrecond α (h k) k) (grad (x k))) :
    ∀ k, f (x k) - fStar ≤
      (1 - (μ * (2 * mH - β) / (mH * MH)) * (1 - (1 - α * mH))) ^ k * (f (x 0) - fStar) := by
  set ρ₀ : ℝ := 1 - (μ * (2 * mH - β) / (mH * MH)) * (1 - (1 - α * mH))
  have hc_pos : 0 < μ * (2 * mH - β) / (mH * MH) := by
    linarith [(neumann_pl_asymp_rate_bounds hpl.1 hmH_pos hmHMH hβmH hμ).2]
  have hbase_nonneg : 0 ≤ 1 - α * mH := by nlinarith
  have hbase_lt : 1 - α * mH < 1 := by linarith [mul_pos hα_pos hmH_pos]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := neumann_pl_step_le hf hpl hmH_pos hmHMH hβmH hμ hα_pos hαMH (hh k) k (x k)
    rw [← hx k] at hstep
    have hpow_le : (1 - α * mH) ^ (k + 1) ≤ 1 - α * mH := by
      simpa using pow_le_pow_of_le_one hbase_nonneg hbase_lt.le (Nat.succ_pos k)
    have hρ_le : 1 - (μ * (2 * mH - β) / (mH * MH)) * (1 - (1 - α * mH) ^ (k + 1)) ≤ ρ₀ := by
      dsimp only [ρ₀]
      nlinarith
    have hρ₀_nonneg : 0 ≤ ρ₀ := le_trans hstep.1 hρ_le
    have hgap_nonneg : 0 ≤ f (x k) - fStar := sub_nonneg.mpr (hpl.2.1 (x k))
    calc
      f (x (k + 1)) - fStar
        ≤ (1 - (μ * (2 * mH - β) / (mH * MH)) * (1 - (1 - α * mH) ^ (k + 1))) *
            (f (x k) - fStar) := hstep.2.2
      _ ≤ ρ₀ * (f (x k) - fStar) := mul_le_mul_of_nonneg_right hρ_le hgap_nonneg
      _ ≤ ρ₀ * (ρ₀ ^ k * (f (x 0) - fStar)) := mul_le_mul_of_nonneg_left ih hρ₀_nonneg
      _ = ρ₀ ^ (k + 1) * (f (x 0) - fStar) := by ring

/-- Asymptotic contraction rate bounds `0 ≤ ρInf < 1` and convergence `ρ_k → ρInf` as `k → ∞`. -/
theorem neumann_pl_tendsto_rate {μ mH MH β α : ℝ}
    (hμ_pos : 0 < μ) (hmH_pos : 0 < mH) (hmHMH : mH ≤ MH) (hβmH : β < 2 * mH)
    (hμ : μ ≤ (mH * MH) / (2 * mH - β)) (hα_pos : 0 < α) (hαMH : α * MH ≤ 1) :
    0 ≤ 1 - μ * (2 * mH - β) / (mH * MH) ∧
      1 - μ * (2 * mH - β) / (mH * MH) < 1 ∧
      Filter.Tendsto
        (fun k ↦ 1 - (μ * (2 * mH - β) / (mH * MH)) * (1 - (1 - α * mH) ^ (k + 1)))
        Filter.atTop
        (nhds (1 - μ * (2 * mH - β) / (mH * MH))) := by
  have hbounds := neumann_pl_asymp_rate_bounds hμ_pos hmH_pos hmHMH hβmH hμ
  refine ⟨hbounds.1, hbounds.2, ?_⟩
  have hbase_nonneg : 0 ≤ 1 - α * mH := by nlinarith
  have hbase_lt : 1 - α * mH < 1 := by linarith [mul_pos hα_pos hmH_pos]
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (1 - α * mH) ^ (k + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nonneg hbase_lt).comp
      (Filter.tendsto_add_atTop_nat 1)
  have hlim :
      Filter.Tendsto
        (fun k : ℕ ↦ 1 - (μ * (2 * mH - β) / (mH * MH)) * (1 - (1 - α * mH) ^ (k + 1)))
        Filter.atTop
        (nhds (1 - (μ * (2 * mH - β) / (mH * MH)) * (1 - (0 : ℝ)))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow))
  simpa using hlim

/-- Asymptotic `O(ρ ^ k)` convergence for every `ρ > 1 - μ * (2 * mH - β) / (mH * MH)`. -/
theorem neumann_pl_isBigO_of_gt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {β fStar μ mH MH α : ℝ} {h : ℕ → Fin n → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsQuadraticUpperSmooth f grad β)
    (hpl : SatisfiesPolyakLojasiewicz f grad fStar μ)
    (hmH_pos : 0 < mH) (hmHMH : mH ≤ MH) (hβmH : β < 2 * mH)
    (hμ : μ ≤ (mH * MH) / (2 * mH - β)) (hα_pos : 0 < α) (hαMH : α * MH ≤ 1)
    (hh : ∀ k i, mH ≤ h k i ∧ h k i ≤ MH)
    (hx : ∀ k, x (k + 1) =
      x k - diagScaleVec (diagNeumannPrecond α (h k) k) (grad (x k))) :
    ∀ ρ, 1 - μ * (2 * mH - β) / (mH * MH) < ρ →
      (fun k ↦ f (x k) - fStar) =O[Filter.atTop] (fun k ↦ ρ ^ k) := by
  intro ρ hρ
  obtain ⟨hρInf_nonneg, _, htend⟩ :=
    neumann_pl_tendsto_rate hpl.1 hmH_pos hmHMH hβmH hμ hα_pos hαMH
  have hρ_pos : 0 < ρ := lt_of_le_of_lt hρInf_nonneg hρ
  have hev : ∀ᶠ k in Filter.atTop,
      1 - (μ * (2 * mH - β) / (mH * MH)) * (1 - (1 - α * mH) ^ (k + 1)) < ρ :=
    htend.eventually (Iio_mem_nhds hρ)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  have htail : ∀ m : ℕ, f (x (K + m)) - fStar ≤ ρ ^ m * (f (x K) - fStar) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := neumann_pl_step_le hf hpl hmH_pos hmHMH hβmH hμ hα_pos hαMH
        (hh (K + m)) (K + m) (x (K + m))
      rw [← hx (K + m), show K + m + 1 = K + (m + 1) by ring] at hstep
      have hrate_le :
          1 - (μ * (2 * mH - β) / (mH * MH)) * (1 - (1 - α * mH) ^ (K + m + 1)) ≤ ρ :=
        (hK (K + m) (Nat.le_add_right K m)).le
      have hgap_nonneg : 0 ≤ f (x (K + m)) - fStar := sub_nonneg.mpr (hpl.2.1 (x (K + m)))
      calc
        f (x (K + (m + 1))) - fStar
          ≤ (1 - (μ * (2 * mH - β) / (mH * MH)) * (1 - (1 - α * mH) ^ (K + m + 1))) *
              (f (x (K + m)) - fStar) := hstep.2.2
        _ ≤ ρ * (f (x (K + m)) - fStar) := mul_le_mul_of_nonneg_right hrate_le hgap_nonneg
        _ ≤ ρ * (ρ ^ m * (f (x K) - fStar)) := mul_le_mul_of_nonneg_left ih hρ_pos.le
        _ = ρ ^ (m + 1) * (f (x K) - fStar) := by ring
  refine Asymptotics.isBigO_iff.mpr ⟨(f (x K) - fStar) / ρ ^ K, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hgap_nonneg : 0 ≤ f (x (K + m)) - fStar := sub_nonneg.mpr (hpl.2.1 (x (K + m)))
  have hpow_pos : 0 < ρ ^ (K + m) := pow_pos hρ_pos (K + m)
  rw [Real.norm_of_nonneg hgap_nonneg, Real.norm_of_nonneg hpow_pos.le]
  have hbound := htail m
  have hdiv : ((f (x K) - fStar) / ρ ^ K) * ρ ^ (K + m) = ρ ^ m * (f (x K) - fStar) := by
    rw [pow_add]
    field_simp [(pow_pos hρ_pos K).ne']
  linarith

end SmoothPLConvergence

end PaperLib.Optimization
