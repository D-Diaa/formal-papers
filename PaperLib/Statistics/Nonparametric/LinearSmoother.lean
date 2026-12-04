/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.Regression
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Order.Chebyshev

/-!
# Affine Linear Smoothers, Mass Preservation, and Empirical Variance Decompositions

Finite-sample matrix and vector representations for affine linear smoothers
$\widehat{m}(x) = \sum_{j \in \iota} s_j(x) y_j + b(x)$ over an arbitrary finite labeled index
type $\iota$ and unlabeled index type $\kappa$, together with finite-sample empirical variance and
covariance inequalities. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `ProbabilityTheory.affineLinearSmoother`: affine linear smoother extending
  `ProbabilityTheory.linearSmoother` with a covariate-only offset `b`.
- `ProbabilityTheory.IsMassPreserving`: mass preservation $\sum_{j \in \iota} s_j(x) = 1$ for all
  $x$.
- `ProbabilityTheory.smootherHatMatrix`, `ProbabilityTheory.smootherWeightMatrix`:
  the labeled hat matrix $H$ and unlabeled weight matrix $S_U$.
- `ProbabilityTheory.smootherMeanWeight`, `ProbabilityTheory.smootherHatColMean`,
  `ProbabilityTheory.smootherCenteringVec`, `ProbabilityTheory.smootherAvgSqNorm`:
  averaged weight vectors $a, \bar{h}$, centering vector
  $c = a + |\iota|^{-1}\mathbf{1} - \bar{h}$, and average squared leverage norm
  $\overline{\|s(X)\|_2^2} = |\kappa|^{-1}\mathrm{tr}(S_U^\top S_U)$.
- `ProbabilityTheory.empiricalVar`, `ProbabilityTheory.empiricalCov`: finite-sample empirical
  variance and covariance.

## Main results

- `ProbabilityTheory.avg_affineLinearSmoother_unlabeled`,
  `ProbabilityTheory.avg_affineLinearSmoother_labeled`,
  `ProbabilityTheory.avg_residual_affineLinearSmoother`,
  `ProbabilityTheory.avg_ppi_affineLinearSmoother`: sample-average and prediction-powered
  mean identities for affine linear smoothers.
- `ProbabilityTheory.sum_smootherMeanWeight`, `ProbabilityTheory.sum_smootherHatColMean`,
  `ProbabilityTheory.sum_smootherCenteringVec`,
  `ProbabilityTheory.dotProduct_self_smootherCenteringVec`,
  `ProbabilityTheory.smootherAvgSqNorm_eq_trace`,
  `ProbabilityTheory.dotProduct_self_smootherMeanWeight_le`: mass-preservation sum identities,
  centering-vector norm decomposition, trace identity, and Jensen leverage bound.
- `ProbabilityTheory.empiricalVar_eq_sub_sq`, `ProbabilityTheory.empiricalVar_le_avg_sq`,
  `ProbabilityTheory.empiricalVar_add`, `ProbabilityTheory.empiricalCov_add_right`,
  `ProbabilityTheory.empiricalCov_add_left`, `ProbabilityTheory.empiricalCov_smul_right`,
  `ProbabilityTheory.empiricalCov_smul_left`, `ProbabilityTheory.empiricalCov_sq_le`,
  `ProbabilityTheory.abs_empiricalCov_le`: empirical variance identities, bilinearity, and
  Cauchy--Schwarz covariance bounds.

## References

- S. N. Wood, *Generalized Additive Models*, Chapman and Hall/CRC, 2006,
  doi:10.1201/9781420010404.
- L. Wasserman, *All of Nonparametric Statistics*, Springer, 2006,
  doi:10.1007/0-387-30623-4.
- A. N. Angelopoulos, S. Bates, C. Fannjiang, M. I. Jordan, and T. Zrnic,
  *Prediction-powered inference*, Science 382 (2023), doi:10.1126/science.adi6000.
-/

public section

open scoped BigOperators Matrix

namespace ProbabilityTheory

section AffineSmootherDefs

variable {α ι : Type*} [Fintype ι]

/-- Finite-sample affine linear smoother $\widehat{m}(x) = \sum_{j \in \iota} s_j(x) y_j + b(x)$
extending `ProbabilityTheory.linearSmoother` with an offset $b : \alpha \to \mathbb{R}$. -/
@[expose] def affineLinearSmoother (s : α → ι → ℝ) (b : α → ℝ) (y : ι → ℝ) (x : α) : ℝ :=
  linearSmoother (s x) y + b x

/-- Unfolding lemma for `affineLinearSmoother`. -/
lemma affineLinearSmoother_def (s : α → ι → ℝ) (b : α → ℝ) (y : ι → ℝ) :
    affineLinearSmoother s b y = fun x ↦ linearSmoother (s x) y + b x := rfl

/-- Pointwise evaluation of `affineLinearSmoother`. -/
@[simp, grind =]
lemma affineLinearSmoother_apply (s : α → ι → ℝ) (b : α → ℝ) (y : ι → ℝ) (x : α) :
    affineLinearSmoother s b y x = ∑ j : ι, s x j * y j + b x := by
  simp [affineLinearSmoother]

/-- When the offset vanishes, `affineLinearSmoother` reduces to `linearSmoother`. -/
lemma affineLinearSmoother_zero_offset (s : α → ι → ℝ) (y : ι → ℝ) (x : α) :
    affineLinearSmoother s 0 y x = linearSmoother (s x) y := by
  simp [affineLinearSmoother]

/-- Mass preservation of a smoothing weight family: $\sum_{j \in \iota} s_j(x) = 1$ for every
$x \in \alpha$. -/
@[expose] def IsMassPreserving (s : α → ι → ℝ) : Prop :=
  ∀ x : α, ∑ j : ι, s x j = 1

/-- Definitional equality for `IsMassPreserving`. -/
lemma isMassPreserving_def (s : α → ι → ℝ) :
    IsMassPreserving s = ∀ x : α, ∑ j : ι, s x j = 1 := rfl

/-- Unfolding equivalence for `IsMassPreserving`. -/
theorem isMassPreserving_iff {s : α → ι → ℝ} :
    IsMassPreserving s ↔ ∀ x : α, ∑ j : ι, s x j = 1 := Iff.rfl

/-- Mass preservation is equivalent to `s x ⬝ᵥ 1 = 1` for all $x$. -/
lemma isMassPreserving_iff_dotProduct {s : α → ι → ℝ} :
    IsMassPreserving s ↔ ∀ x : α, s x ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 := by
  simp [IsMassPreserving, dotProduct]

/-- Adding a constant $c$ to all responses shifts a mass-preserving affine smoother by $c$. -/
lemma affineLinearSmoother_add_const {s : α → ι → ℝ} (hs : IsMassPreserving s) (b : α → ℝ)
    (y : ι → ℝ) (c : ℝ) (x : α) :
    affineLinearSmoother s b (fun j ↦ y j + c) x = affineLinearSmoother s b y x + c := by
  simp only [affineLinearSmoother_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs x,
    one_mul]
  ring

end AffineSmootherDefs

section SmootherMatrices

section BasicMatrices

variable {α ι κ : Type*}

/-- The labeled hat matrix $H \in \mathbb{R}^{\iota \times \iota}$ with entries
$H_{ij} = s_j(x_{S,i})$. -/
@[expose] def smootherHatMatrix (s : α → ι → ℝ) (xS : ι → α) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ s (xS i) j

/-- Unfolding lemma for `smootherHatMatrix`. -/
lemma smootherHatMatrix_def (s : α → ι → ℝ) (xS : ι → α) :
    smootherHatMatrix s xS = Matrix.of fun i j ↦ s (xS i) j := rfl

/-- Entrywise evaluation of `smootherHatMatrix`. -/
@[simp, grind =]
lemma smootherHatMatrix_apply (s : α → ι → ℝ) (xS : ι → α) (i j : ι) :
    smootherHatMatrix s xS i j = s (xS i) j := rfl

/-- The unlabeled weight matrix $S_U \in \mathbb{R}^{\kappa \times \iota}$ with entries
$(S_U)_{ij} = s_j(x_{U,i})$. -/
@[expose] def smootherWeightMatrix (s : α → ι → ℝ) (xU : κ → α) : Matrix κ ι ℝ :=
  Matrix.of fun i j ↦ s (xU i) j

/-- Unfolding lemma for `smootherWeightMatrix`. -/
lemma smootherWeightMatrix_def (s : α → ι → ℝ) (xU : κ → α) :
    smootherWeightMatrix s xU = Matrix.of fun i j ↦ s (xU i) j := rfl

/-- Entrywise evaluation of `smootherWeightMatrix`. -/
@[simp, grind =]
lemma smootherWeightMatrix_apply (s : α → ι → ℝ) (xU : κ → α) (i : κ) (j : ι) :
    smootherWeightMatrix s xU i j = s (xU i) j := rfl

end BasicMatrices

section WeightVectors

variable {α ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
/-- The unlabeled column-mean weight vector
$a = |\kappa|^{-1} S_U^\top \mathbf{1}_\kappa = |\kappa|^{-1} \sum_{i \in \kappa} s(x_{U,i})$. -/
@[expose] noncomputable def smootherMeanWeight (s : α → ι → ℝ) (xU : κ → α) : ι → ℝ :=
  ((Fintype.card κ : ℝ)⁻¹) • ((smootherWeightMatrix s xU)ᵀ *ᵥ fun _ ↦ 1)

omit [Fintype ι] in
/-- Unfolding lemma for `smootherMeanWeight`. -/
lemma smootherMeanWeight_def (s : α → ι → ℝ) (xU : κ → α) :
    smootherMeanWeight s xU =
      ((Fintype.card κ : ℝ)⁻¹) • ((smootherWeightMatrix s xU)ᵀ *ᵥ fun _ ↦ 1) := rfl

omit [Fintype ι] in
/-- Coordinatewise formula for `smootherMeanWeight`. -/
@[simp, grind =]
lemma smootherMeanWeight_apply (s : α → ι → ℝ) (xU : κ → α) (j : ι) :
    smootherMeanWeight s xU j = (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, s (xU i) j := by
  simp [smootherMeanWeight, Matrix.mulVec, dotProduct]

omit [Fintype κ] in
/-- The labeled hat-matrix column-mean vector
$\bar{h} = |\iota|^{-1} H^\top \mathbf{1}_\iota = |\iota|^{-1} \sum_{i \in \iota} s(x_{S,i})$. -/
@[expose] noncomputable def smootherHatColMean (s : α → ι → ℝ) (xS : ι → α) : ι → ℝ :=
  ((Fintype.card ι : ℝ)⁻¹) • ((smootherHatMatrix s xS)ᵀ *ᵥ fun _ ↦ 1)

omit [Fintype κ] in
/-- Unfolding lemma for `smootherHatColMean`. -/
lemma smootherHatColMean_def (s : α → ι → ℝ) (xS : ι → α) :
    smootherHatColMean s xS =
      ((Fintype.card ι : ℝ)⁻¹) • ((smootherHatMatrix s xS)ᵀ *ᵥ fun _ ↦ 1) := rfl

omit [Fintype κ] in
/-- Coordinatewise formula for `smootherHatColMean`. -/
@[simp, grind =]
lemma smootherHatColMean_apply (s : α → ι → ℝ) (xS : ι → α) (j : ι) :
    smootherHatColMean s xS j = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, s (xS i) j := by
  simp [smootherHatColMean, Matrix.mulVec, dotProduct]

/-- The centering weight vector
$c = a + |\iota|^{-1} \mathbf{1}_\iota - \bar{h} \in \mathbb{R}^\iota$. -/
@[expose] noncomputable def smootherCenteringVec (s : α → ι → ℝ) (xU : κ → α) (xS : ι → α) :
    ι → ℝ :=
  smootherMeanWeight s xU + ((Fintype.card ι : ℝ)⁻¹) • (fun _ ↦ 1) - smootherHatColMean s xS

/-- Unfolding lemma for `smootherCenteringVec`. -/
lemma smootherCenteringVec_def (s : α → ι → ℝ) (xU : κ → α) (xS : ι → α) :
    smootherCenteringVec s xU xS =
      smootherMeanWeight s xU + ((Fintype.card ι : ℝ)⁻¹) • (fun _ ↦ 1) -
        smootherHatColMean s xS := rfl

/-- Coordinatewise formula for `smootherCenteringVec`. -/
@[simp, grind =]
lemma smootherCenteringVec_apply (s : α → ι → ℝ) (xU : κ → α) (xS : ι → α) (j : ι) :
    smootherCenteringVec s xU xS j =
      smootherMeanWeight s xU j + (Fintype.card ι : ℝ)⁻¹ - smootherHatColMean s xS j := by
  simp [smootherCenteringVec_def]

/-- Average squared Euclidean norm of smoothing weights over the unlabeled covariates:
$\overline{\|s(X)\|_2^2} = |\kappa|^{-1} \sum_{i \in \kappa} \|s(x_{U,i})\|_2^2$. -/
@[expose] noncomputable def smootherAvgSqNorm (s : α → ι → ℝ) (xU : κ → α) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ∑ j : ι, s (xU i) j ^ 2

/-- Unfolding lemma for `smootherAvgSqNorm`. -/
lemma smootherAvgSqNorm_def (s : α → ι → ℝ) (xU : κ → α) :
    smootherAvgSqNorm s xU = (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ∑ j : ι, s (xU i) j ^ 2 := rfl

/-- `smootherAvgSqNorm` is always nonnegative. -/
lemma smootherAvgSqNorm_nonneg (s : α → ι → ℝ) (xU : κ → α) :
    0 ≤ smootherAvgSqNorm s xU := by
  rw [smootherAvgSqNorm_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Matrix trace representation:
$\overline{\|s(X)\|_2^2} = |\kappa|^{-1} \mathrm{tr}(S_U^\top S_U)$. -/
theorem smootherAvgSqNorm_eq_trace (s : α → ι → ℝ) (xU : κ → α) :
    smootherAvgSqNorm s xU =
      (Fintype.card κ : ℝ)⁻¹ *
        ((smootherWeightMatrix s xU)ᵀ * smootherWeightMatrix s xU).trace := by
  rw [smootherAvgSqNorm_def, Matrix.trace]
  congr 1
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    smootherWeightMatrix_apply, ← sq]
  exact Finset.sum_comm

/-- Jensen bound: $\|a\|_2^2 \le \overline{\|s(X)\|_2^2}$ when $|\kappa| \ge 1$. -/
theorem dotProduct_self_smootherMeanWeight_le [Nonempty κ] (s : α → ι → ℝ) (xU : κ → α) :
    smootherMeanWeight s xU ⬝ᵥ smootherMeanWeight s xU ≤ smootherAvgSqNorm s xU := by
  have hκ : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hcs : ∀ j : ι, (∑ i : κ, s (xU i) j) ^ 2 ≤
      (Fintype.card κ : ℝ) * ∑ i : κ, s (xU i) j ^ 2 := fun j ↦ by
    simpa [Finset.card_univ] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset κ)) (f := fun i ↦ s (xU i) j)
  rw [dotProduct, smootherAvgSqNorm_def]
  have hsum : ∑ j : ι, smootherMeanWeight s xU j * smootherMeanWeight s xU j =
      ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ∑ j : ι, (∑ i : κ, s (xU i) j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smootherMeanWeight_apply]
    ring
  rw [hsum]
  calc ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ∑ j : ι, (∑ i : κ, s (xU i) j) ^ 2
      ≤ ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
          ∑ j : ι, (Fintype.card κ : ℝ) * ∑ i : κ, s (xU i) j ^ 2 := by
        gcongr
        exact hcs _
    _ = (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ∑ j : ι, s (xU i) j ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        field_simp [hκ.ne']

/-- Average of $\widehat{m}$ over the unlabeled sample: $P_N \widehat{m} = a^\top Y_S + P_N b$. -/
theorem avg_affineLinearSmoother_unlabeled (s : α → ι → ℝ) (b : α → ℝ) (y : ι → ℝ)
    (xU : κ → α) :
    (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, affineLinearSmoother s b y (xU i) =
      smootherMeanWeight s xU ⬝ᵥ y + (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, b (xU i) := by
  simp only [affineLinearSmoother_apply, Finset.sum_add_distrib, mul_add, dotProduct,
    smootherMeanWeight_apply]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

omit [Fintype κ] in
/-- Average of $\widehat{m}$ over the labeled sample:
$P_n \widehat{m} = \bar{h}^\top Y_S + P_n b$. -/
theorem avg_affineLinearSmoother_labeled (s : α → ι → ℝ) (b : α → ℝ) (y : ι → ℝ)
    (xS : ι → α) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, affineLinearSmoother s b y (xS j) =
      smootherHatColMean s xS ⬝ᵥ y + (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, b (xS j) := by
  simp only [affineLinearSmoother_apply, Finset.sum_add_distrib, mul_add, dotProduct,
    smootherHatColMean_apply]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

omit [Fintype κ] in
/-- Average labeled residual:
$P_n(Y - \widehat{m}) = \big(|\iota|^{-1}\mathbf{1}_\iota - \bar{h}\big)^\top Y_S - P_n b$. -/
theorem avg_residual_affineLinearSmoother (s : α → ι → ℝ) (b : α → ℝ) (y : ι → ℝ)
    (xS : ι → α) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (y j - affineLinearSmoother s b y (xS j)) =
      (((Fintype.card ι : ℝ)⁻¹) • (fun _ ↦ (1 : ℝ)) - smootherHatColMean s xS) ⬝ᵥ y -
        (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, b (xS j) := by
  rw [Finset.sum_sub_distrib, mul_sub, avg_affineLinearSmoother_labeled]
  simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum]
  ring

/-- Single-fit PPI estimator identity for an affine linear smoother:
$P_N \widehat{m} + P_n(Y - \widehat{m}) = c^\top Y_S + (P_N - P_n) b$. -/
theorem avg_ppi_affineLinearSmoother (s : α → ι → ℝ) (b : α → ℝ) (y : ι → ℝ)
    (xU : κ → α) (xS : ι → α) :
    (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, affineLinearSmoother s b y (xU i) +
      (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (y j - affineLinearSmoother s b y (xS j)) =
      smootherCenteringVec s xU xS ⬝ᵥ y +
        ((Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, b (xU i) -
          (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, b (xS j)) := by
  rw [avg_affineLinearSmoother_unlabeled, avg_residual_affineLinearSmoother,
    smootherCenteringVec_def, sub_eq_add_neg (smootherMeanWeight s xU + _), add_dotProduct,
    add_dotProduct, neg_dotProduct, ← sub_eq_add_neg]
  simp only [sub_dotProduct]
  ring

/-- Under mass preservation and nonempty unlabeled sample, $\mathbf{1}_\iota^\top a = 1$. -/
theorem sum_smootherMeanWeight [Nonempty κ] {s : α → ι → ℝ} (hs : IsMassPreserving s)
    (xU : κ → α) :
    ∑ j : ι, smootherMeanWeight s xU j = 1 := by
  have hκ : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [smootherMeanWeight_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [hs _, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hκ

omit [Fintype κ] in
/-- Under mass preservation and nonempty labeled sample, $\mathbf{1}_\iota^\top \bar{h} = 1$. -/
theorem sum_smootherHatColMean [Nonempty ι] {s : α → ι → ℝ} (hs : IsMassPreserving s)
    (xS : ι → α) :
    ∑ j : ι, smootherHatColMean s xS j = 1 := by
  have hι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [smootherHatColMean_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [hs _, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hι

/-- Under mass preservation, the centering vector sums to $1$: $\mathbf{1}_\iota^\top c = 1$. -/
theorem sum_smootherCenteringVec [Nonempty κ] [Nonempty ι] {s : α → ι → ℝ}
    (hs : IsMassPreserving s) (xU : κ → α) (xS : ι → α) :
    ∑ j : ι, smootherCenteringVec s xU xS j = 1 := by
  simp_rw [smootherCenteringVec_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_smootherMeanWeight hs, sum_smootherHatColMean hs, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hι]
  ring

/-- **Mass-preservation norm decomposition**: whenever $\sum_j s_j(x) = 1$,
$$\|c\|_2^2 = \frac{1}{n} + \|a - \bar{h}\|_2^2.$$ -/
theorem dotProduct_self_smootherCenteringVec [Nonempty κ] [Nonempty ι] {s : α → ι → ℝ}
    (hs : IsMassPreserving s) (xU : κ → α) (xS : ι → α) :
    smootherCenteringVec s xU xS ⬝ᵥ smootherCenteringVec s xU xS =
      (Fintype.card ι : ℝ)⁻¹ +
        (smootherMeanWeight s xU - smootherHatColMean s xS) ⬝ᵥ
          (smootherMeanWeight s xU - smootherHatColMean s xS) := by
  have hι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h_orth : ∑ j : ι, (smootherMeanWeight s xU j - smootherHatColMean s xS j) = 0 := by
    rw [Finset.sum_sub_distrib, sum_smootherMeanWeight hs, sum_smootherHatColMean hs, sub_self]
  have h_one : (∑ _j : ι, (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ)⁻¹) =
      (Fintype.card ι : ℝ)⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hι]
  simp only [dotProduct, smootherCenteringVec_apply, Pi.sub_apply]
  have h_exp : ∑ j : ι, (smootherMeanWeight s xU j + (Fintype.card ι : ℝ)⁻¹ -
        smootherHatColMean s xS j) *
      (smootherMeanWeight s xU j + (Fintype.card ι : ℝ)⁻¹ - smootherHatColMean s xS j) =
      ∑ j : ι, ((Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ)⁻¹ +
        2 * (Fintype.card ι : ℝ)⁻¹ * (smootherMeanWeight s xU j - smootherHatColMean s xS j) +
        (smootherMeanWeight s xU j - smootherHatColMean s xS j) *
          (smootherMeanWeight s xU j - smootherHatColMean s xS j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h_exp, Finset.sum_add_distrib, Finset.sum_add_distrib, h_one, ← Finset.mul_sum, h_orth,
    mul_zero, add_zero]

end WeightVectors

end SmootherMatrices

section EmpiricalVariance

variable {κ : Type*} [Fintype κ]

/-- Finite-sample empirical variance
$\mathrm{Var}_N(z) = |\kappa|^{-1} \sum_{i \in \kappa} (z_i - \bar{z})^2$. -/
@[expose] noncomputable def empiricalVar (z : κ → ℝ) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, (z i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, z k) ^ 2

/-- Unfolding lemma for `empiricalVar`. -/
lemma empiricalVar_def (z : κ → ℝ) :
    empiricalVar z =
      (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, (z i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, z k) ^ 2 :=
  rfl

/-- Finite-sample empirical covariance
$\mathrm{Cov}_N(u, v) = |\kappa|^{-1} \sum_{i \in \kappa} (u_i - \bar{u})(v_i - \bar{v})$. -/
@[expose] noncomputable def empiricalCov (u v : κ → ℝ) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ *
    ∑ i : κ,
      (u i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, u k) *
        (v i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, v k)

/-- Unfolding lemma for `empiricalCov`. -/
lemma empiricalCov_def (u v : κ → ℝ) :
    empiricalCov u v =
      (Fintype.card κ : ℝ)⁻¹ *
        ∑ i : κ,
          (u i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, u k) *
            (v i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, v k) := rfl

/-- `empiricalCov u u = empiricalVar u`. -/
@[simp]
lemma empiricalCov_self (u : κ → ℝ) : empiricalCov u u = empiricalVar u := by
  simp [empiricalCov_def, empiricalVar_def, sq]

/-- Symmetry of `empiricalCov`. -/
lemma empiricalCov_comm (u v : κ → ℝ) : empiricalCov u v = empiricalCov v u := by
  simp only [empiricalCov_def, mul_comm]

/-- `empiricalVar z` is nonnegative. -/
lemma empiricalVar_nonneg (z : κ → ℝ) : 0 ≤ empiricalVar z := by
  rw [empiricalVar_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Variance-as-second-moment-minus-square-mean identity:
$\mathrm{Var}_N(z) = |\kappa|^{-1} \sum_i z_i^2 - \bar{z}^2$. -/
theorem empiricalVar_eq_sub_sq [Nonempty κ] (z : κ → ℝ) :
    empiricalVar z =
      (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, z i ^ 2 -
        ((Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, z i) ^ 2 := by
  have hκ : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set m : ℝ := (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, z i
  have hm : ∑ i : κ, z i = (Fintype.card κ : ℝ) * m := by
    simp only [m]
    field_simp [hκ]
  rw [empiricalVar_def]
  have hsum : ∑ i : κ, (z i - m) ^ 2 =
      ∑ i : κ, z i ^ 2 - 2 * m * ∑ i : κ, z i + (Fintype.card κ : ℝ) * m ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have : ∑ x : κ, 2 * z x * m = 2 * m * ∑ x : κ, z x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [this]
  rw [hsum, hm]
  field_simp [hκ]
  ring

/-- `empiricalVar z ≤ |\kappa|^{-1} \sum_i z_i^2`. -/
theorem empiricalVar_le_avg_sq [Nonempty κ] (z : κ → ℝ) :
    empiricalVar z ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, z i ^ 2 := by
  rw [empiricalVar_eq_sub_sq]
  linarith [sq_nonneg ((Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, z i)]

/-- Empirical variance of a sum:
$\mathrm{Var}_N(u + v) = \mathrm{Var}_N(u) + \mathrm{Var}_N(v) + 2\,\mathrm{Cov}_N(u, v)$. -/
theorem empiricalVar_add (u v : κ → ℝ) :
    empiricalVar (u + v) = empiricalVar u + empiricalVar v + 2 * empiricalCov u v := by
  simp only [empiricalVar_def, empiricalCov_def, Pi.add_apply, Finset.sum_add_distrib, mul_add]
  set mu := (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, u k
  set mv := (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, v k
  have hsum : ∑ i : κ, (u i + v i - (mu + mv)) ^ 2 =
      ∑ i : κ, ((u i - mu) ^ 2 + (v i - mv) ^ 2 + 2 * ((u i - mu) * (v i - mv))) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Additivity of `empiricalCov` in the right argument. -/
theorem empiricalCov_add_right (u v w : κ → ℝ) :
    empiricalCov u (v + w) = empiricalCov u v + empiricalCov u w := by
  simp only [empiricalCov_def, Pi.add_apply, Finset.sum_add_distrib, mul_add]
  have hsum : ∑ i : κ, (u i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, u k) *
      (v i + w i - ((Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, v k +
        (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, w k)) =
      ∑ i : κ, (u i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, u k) *
        (v i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, v k) +
      ∑ i : κ, (u i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, u k) *
        (w i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, w k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

/-- Additivity of `empiricalCov` in the left argument. -/
theorem empiricalCov_add_left (u v w : κ → ℝ) :
    empiricalCov (u + v) w = empiricalCov u w + empiricalCov v w := by
  rw [empiricalCov_comm, empiricalCov_add_right, empiricalCov_comm u w, empiricalCov_comm v w]

/-- Scalar homogeneity of `empiricalCov` in the right argument. -/
theorem empiricalCov_smul_right (u : κ → ℝ) (c : ℝ) (v : κ → ℝ) :
    empiricalCov u (c • v) = c * empiricalCov u v := by
  simp only [empiricalCov_def, Pi.smul_apply, smul_eq_mul]
  have hc : ∑ k : κ, c * v k = c * ∑ k : κ, v k := by rw [Finset.mul_sum]
  rw [hc]
  have hsum :
      ∑ i : κ, (u i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, u k) *
        (c * v i - (Fintype.card κ : ℝ)⁻¹ * (c * ∑ k : κ, v k)) =
      ∑ i : κ, c * ((u i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, u k) *
        (v i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, v k)) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, ← Finset.mul_sum]
  ring

/-- Scalar homogeneity of `empiricalCov` in the left argument. -/
theorem empiricalCov_smul_left (c : ℝ) (u v : κ → ℝ) :
    empiricalCov (c • u) v = c * empiricalCov u v := by
  rw [empiricalCov_comm, empiricalCov_smul_right, empiricalCov_comm]

/-- Empirical Cauchy--Schwarz inequality:
$\mathrm{Cov}_N(u, v)^2 \le \mathrm{Var}_N(u)\,\mathrm{Var}_N(v)$. -/
theorem empiricalCov_sq_le (u v : κ → ℝ) :
    empiricalCov u v ^ 2 ≤ empiricalVar u * empiricalVar v := by
  simp only [empiricalCov_def, empiricalVar_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
    (fun i ↦ u i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, u k)
    (fun i ↦ v i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, v k)
  rw [mul_pow]
  calc ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
        (∑ i : κ, (u i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, u k) *
          (v i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, v k)) ^ 2
      ≤ ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
          ((∑ i : κ, (u i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, u k) ^ 2) *
            (∑ i : κ, (v i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, v k) ^ 2)) := by
        gcongr
    _ = ((Fintype.card κ : ℝ)⁻¹ *
          ∑ i : κ, (u i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, u k) ^ 2) *
        ((Fintype.card κ : ℝ)⁻¹ *
          ∑ i : κ, (v i - (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, v k) ^ 2) := by ring

/-- Square-root empirical Cauchy--Schwarz inequality:
$|\mathrm{Cov}_N(u, v)| \le \sqrt{\mathrm{Var}_N(u)}\,\sqrt{\mathrm{Var}_N(v)}$. -/
theorem abs_empiricalCov_le (u v : κ → ℝ) :
    |empiricalCov u v| ≤ Real.sqrt (empiricalVar u) * Real.sqrt (empiricalVar v) := by
  rw [← Real.sqrt_mul (empiricalVar_nonneg u), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (empiricalCov_sq_le u v)

end EmpiricalVariance

end ProbabilityTheory
