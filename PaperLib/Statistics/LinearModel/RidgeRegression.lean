module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Analysis.Matrix.Interlacing
import PaperLib.Statistics.Clustering.KMeans
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multivariate Ridge Regression with Unpenalized Intercept

Finite-dimensional multivariate ridge regression with an unpenalized intercept term for a real
design matrix `X : Matrix ι κ ℝ`, response vector `y : ι → ℝ`, and ridge regularization parameter
`lam : ℝ` over arbitrary finite observation and predictor index types `[Fintype ι]` and
`[Fintype κ]`, proved under standard Lean axioms.

Centering both the columns of `X` and the response vector `y` around their empirical sample means
separates the objective into an unpenalized intercept quadratic and a centered Tikhonov
least-squares problem `Matrix.tikhonovObjective (centerMatrixCols X) _ ((Fintype.card ι : ℝ) *
lam) w`. This yields the exact closed-form ridge estimator `(ridgeInterceptWeights X y lam,
ridgeInterceptBias X y lam)`, variational and first-order stationarity equivalences, unconditional
and smallest-singular-value $\ell_2$ operator-norm bounds (via the singular value decomposition),
Weyl monotonicity under row augmentation, and concrete low-dimensional examples.

## Main definitions

- `PaperLib.ProbabilityTheory.colMeans`, `PaperLib.ProbabilityTheory.centerMatrixCols`:
  columnwise empirical means and column-centered design matrix `X - 1 * colMeans(X)ᵀ`.
- `PaperLib.ProbabilityTheory.ridgeInterceptObjective`,
  `PaperLib.ProbabilityTheory.IsRidgeInterceptStationary`: mean-squared-error plus
  $\ell_2$-penalized ridge objective with unpenalized intercept and its first-order stationarity
  system.
- `PaperLib.ProbabilityTheory.ridgeInterceptWeights`,
  `PaperLib.ProbabilityTheory.ridgeInterceptBias`: closed-form ridge weight vector and intercept
  via `Matrix.tikhonovMatrix` on the centered design matrix.

## Main results

- `PaperLib.ProbabilityTheory.ridgeInterceptObjective_eq_tikhonovObjective_add_sq`,
  `PaperLib.ProbabilityTheory.isMinOn_ridgeInterceptObjective_iff_eq`,
  `PaperLib.ProbabilityTheory.isRidgeInterceptStationary_iff_eq`,
  `PaperLib.ProbabilityTheory.isMinOn_ridgeInterceptObjective_iff_isRidgeInterceptStationary`:
  exact centering decomposition, global optimality characterization, and KKT stationarity
  equivalence.
- `PaperLib.ProbabilityTheory.norm_ridgeInterceptWeights_le_centerVec`,
  `PaperLib.ProbabilityTheory.norm_ridgeInterceptWeights_le_raw`,
  `PaperLib.ProbabilityTheory.abs_ridgeInterceptBias_sub_sampleMean_le`: unconditional $\ell_2$
  norm bound for the ridge weights and Cauchy--Schwarz deviation bound for the unpenalized
  intercept.
- `PaperLib.Matrix.l2_opNorm_tikhonovMatrix_le_of_sqrt_le_min_singularValue`,
  `PaperLib.ProbabilityTheory.norm_ridgeInterceptWeights_le_of_sqrt_le_min_singularValue`:
  singular-value decomposition (SVD) operator-norm bound
  $\sigma_{\min} / (\sigma_{\min}^2 + \mu)$ when $\sqrt{\mu} \le \sigma_{\min}$.
- `PaperLib.ProbabilityTheory.dotProduct_gramMatrix_centerMatrixCols_fromRows_le`,
  `PaperLib.ProbabilityTheory.singularValue_last_centerMatrixCols_le_fromRows`: Loewner
  quadratic-form monotonicity and Weyl smallest-singular-value monotonicity under row augmentation.
- `PaperLib.ProbabilityTheory.exists_ridgeIntercept_uncentered_witness_fin2`,
  `PaperLib.ProbabilityTheory.exists_ridgeIntercept_small_singularValue_sharpness_fin1`:
  concrete low-dimensional examples illustrating the uncentered intercept shift and the
  $\sqrt{\mu} \le \sigma_{\min}$ regime.

## References

- A. E. Hoerl and R. W. Kennard, "Ridge Regression: Biased Estimation for Nonorthogonal Problems",
  *Technometrics* **12** (1970), 55--67, `doi:10.1080/00401706.1970.10488634`.
- D. W. Marquardt, "Generalized Inverses, Ridge Regression, Biased Linear Estimation, and
  Nonlinear Estimation", *Technometrics* **12** (1970), 591--612,
  `doi:10.1080/00401706.1970.10488699`.
- T. Hastie, R. Tibshirani, and J. Friedman, *The Elements of Statistical Learning* (2nd ed.),
  Springer, 2009, `doi:10.1007/978-0-387-84858-7`.
- G. A. F. Seber and A. J. Lee, *Linear Regression Analysis* (2nd ed.), John Wiley & Sons, 2003,
  `doi:10.1002/9780471722199`.
-/

public section

open scoped BigOperators Matrix ComplexOrder InnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Column Means and Column-Centered Design Matrices -/

section ColumnCentering

variable {ι κ : Type*} [Fintype ι]

/-- Empirical column means $\bar{x}_j = |\iota|^{-1} \sum_{i \in \iota} X_{ij}$ of a real design
matrix `X : Matrix ι κ ℝ`. -/
@[expose]
noncomputable def colMeans (X : Matrix ι κ ℝ) : κ → ℝ :=
  fun j ↦ _root_.Statistics.sampleMean (fun i ↦ X i j)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.colMeans`. -/
lemma colMeans_def (X : Matrix ι κ ℝ) :
    colMeans X = fun j ↦ _root_.Statistics.sampleMean (fun i ↦ X i j) := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.colMeans`. -/
lemma colMeans_apply (X : Matrix ι κ ℝ) (j : κ) :
    colMeans X j = _root_.Statistics.sampleMean (fun i ↦ X i j) := rfl

/-- Column-centered design matrix $\tilde{X}_{ij} = X_{ij} - \bar{x}_j$. -/
@[expose]
noncomputable def centerMatrixCols (X : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ X i j - colMeans X j

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.centerMatrixCols`. -/
lemma centerMatrixCols_def (X : Matrix ι κ ℝ) :
    centerMatrixCols X = Matrix.of fun i j ↦ X i j - colMeans X j := rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.centerMatrixCols`. -/
lemma centerMatrixCols_apply (X : Matrix ι κ ℝ) (i : ι) (j : κ) :
    centerMatrixCols X i j = X i j - colMeans X j := rfl

/-- Every column of `centerMatrixCols X` sums unconditionally to zero. -/
theorem sum_centerMatrixCols_col (X : Matrix ι κ ℝ) (j : κ) :
    ∑ i : ι, centerMatrixCols X i j = 0 :=
  _root_.Statistics.sum_sub_sampleMean_eq_zero (fun i ↦ X i j)

/-- Row-wise linear action of `centerMatrixCols X`:
$(\tilde{X} w)_i = (X w)_i - \langle \bar{x}, w \rangle$. -/
theorem mulVec_centerMatrixCols [Fintype κ] (X : Matrix ι κ ℝ) (w : κ → ℝ) (i : ι) :
    (centerMatrixCols X *ᵥ w) i = dotProduct (X i) w - dotProduct (colMeans X) w := by
  simp only [Matrix.mulVec, dotProduct, centerMatrixCols_apply, sub_mul, Finset.sum_sub_distrib]

/-- When all column means of `X` vanish, `centerMatrixCols X` coincides with `X`. -/
theorem centerMatrixCols_eq_self_of_colMeans_eq_zero {X : Matrix ι κ ℝ}
    (hX : ∀ j, colMeans X j = 0) : centerMatrixCols X = X := by
  ext i j
  rw [centerMatrixCols_apply, hX j, sub_zero]

/-- Column means of the zero design matrix vanish. -/
@[simp]
theorem colMeans_zero : colMeans (0 : Matrix ι κ ℝ) = 0 := by
  ext j
  simp [colMeans_apply, _root_.Statistics.sampleMean_def]

/-- Column-centering the zero design matrix yields zero. -/
@[simp]
theorem centerMatrixCols_zero : centerMatrixCols (0 : Matrix ι κ ℝ) = 0 :=
  centerMatrixCols_eq_self_of_colMeans_eq_zero fun j ↦ by simp

end ColumnCentering

/-! ### 2. Ridge Regression Objective, Centering Decomposition, and Stationarity -/

section RidgeObjective

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Mean-squared-error ridge regression objective with unpenalized intercept:
$$L(w, c) = \frac{1}{|\iota|} \sum_{i \in \iota} (\langle X_i, w \rangle + c - y_i)^2
+ \lambda \|w\|_2^2.$$ -/
@[expose]
noncomputable def ridgeInterceptObjective (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ)
    (w : EuclideanSpace ℝ κ) (c : ℝ) : ℝ :=
  (∑ i : ι, (dotProduct (X i) w.ofLp + c - y i) ^ 2) / (Fintype.card ι : ℝ) + lam * ‖w‖ ^ 2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ridgeInterceptObjective`. -/
lemma ridgeInterceptObjective_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ)
    (w : EuclideanSpace ℝ κ) (c : ℝ) :
    ridgeInterceptObjective X y lam w c =
      (∑ i : ι, (dotProduct (X i) w.ofLp + c - y i) ^ 2) / (Fintype.card ι : ℝ) +
        lam * ‖w‖ ^ 2 := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.ridgeInterceptObjective`. -/
lemma ridgeInterceptObjective_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ)
    (w : EuclideanSpace ℝ κ) (c : ℝ) :
    ridgeInterceptObjective X y lam w c =
      (∑ i : ι, (dotProduct (X i) w.ofLp + c - y i) ^ 2) / (Fintype.card ι : ℝ) +
        lam * ‖w‖ ^ 2 := rfl

/-- `ridgeInterceptObjective` is nonnegative whenever `0 ≤ lam`. -/
theorem ridgeInterceptObjective_nonneg (X : Matrix ι κ ℝ) (y : ι → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (w : EuclideanSpace ℝ κ) (c : ℝ) : 0 ≤ ridgeInterceptObjective X y lam w c :=
  add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg hlam (sq_nonneg _))

/-- First-order stationarity (KKT) conditions for `ridgeInterceptObjective X y lam` at `(w, c)`:
partial derivatives with respect to every weight coordinate $w_r$ and the intercept $c$ vanish. -/
@[expose]
def IsRidgeInterceptStationary (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ)
    (w : EuclideanSpace ℝ κ) (c : ℝ) : Prop :=
  (∀ r : κ, (2 / (Fintype.card ι : ℝ)) *
      (∑ i : ι, (dotProduct (X i) w.ofLp + c - y i) * X i r) + 2 * lam * w.ofLp r = 0) ∧
    (2 / (Fintype.card ι : ℝ)) * (∑ i : ι, (dotProduct (X i) w.ofLp + c - y i)) = 0

/-- Characterization of `PaperLib.ProbabilityTheory.IsRidgeInterceptStationary`. -/
lemma isRidgeInterceptStationary_iff (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ)
    (w : EuclideanSpace ℝ κ) (c : ℝ) :
    IsRidgeInterceptStationary X y lam w c ↔
      (∀ r : κ, (2 / (Fintype.card ι : ℝ)) *
          (∑ i : ι, (dotProduct (X i) w.ofLp + c - y i) * X i r) + 2 * lam * w.ofLp r = 0) ∧
        (2 / (Fintype.card ι : ℝ)) * (∑ i : ι, (dotProduct (X i) w.ofLp + c - y i)) = 0 :=
  Iff.rfl

/-- Closed-form ridge regression weight vector via `Matrix.tikhonovMatrix` on the column-centered
design matrix $\tilde{X}$ and centered response vector $\tilde{y}$ with scaled penalty
$|\iota|\lambda$. -/
@[expose]
noncomputable def ridgeInterceptWeights [DecidableEq κ] (X : Matrix ι κ ℝ)
    (y : ι → ℝ) (lam : ℝ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (((centerMatrixCols X).tikhonovMatrix ((Fintype.card ι : ℝ) * lam)) *ᵥ
    (fun i ↦ y i - _root_.Statistics.sampleMean y))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ridgeInterceptWeights`. -/
lemma ridgeInterceptWeights_def [DecidableEq κ] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (lam : ℝ) :
    ridgeInterceptWeights X y lam =
      WithLp.toLp 2 (((centerMatrixCols X).tikhonovMatrix ((Fintype.card ι : ℝ) * lam)) *ᵥ
        (fun i ↦ y i - _root_.Statistics.sampleMean y)) := rfl

/-- Closed-form ridge regression intercept
$\hat{c} = \bar{y} - \langle \bar{x}, \hat{w} \rangle$. -/
@[expose]
noncomputable def ridgeInterceptBias [DecidableEq κ] (X : Matrix ι κ ℝ)
    (y : ι → ℝ) (lam : ℝ) : ℝ :=
  _root_.Statistics.sampleMean y - dotProduct (colMeans X) (ridgeInterceptWeights X y lam).ofLp

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ridgeInterceptBias`. -/
lemma ridgeInterceptBias_def [DecidableEq κ] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (lam : ℝ) :
    ridgeInterceptBias X y lam =
      _root_.Statistics.sampleMean y -
        dotProduct (colMeans X) (ridgeInterceptWeights X y lam).ofLp := rfl

/-- When all column means of `X` vanish, `ridgeInterceptBias X y lam` equals `sampleMean y`. -/
theorem ridgeInterceptBias_eq_sampleMean_of_colMeans_eq_zero [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : ∀ j, colMeans X j = 0) (y : ι → ℝ) (lam : ℝ) :
    ridgeInterceptBias X y lam = _root_.Statistics.sampleMean y := by
  rw [ridgeInterceptBias_def]
  simp only [dotProduct, hX, zero_mul, Finset.sum_const_zero, sub_zero]

/-- On a zero response vector, `ridgeInterceptWeights X 0 lam` vanishes. -/
@[simp]
theorem ridgeInterceptWeights_zero_response [DecidableEq κ] (X : Matrix ι κ ℝ) (lam : ℝ) :
    ridgeInterceptWeights X 0 lam = 0 := by
  ext r
  simp [ridgeInterceptWeights_def, show (fun _ : ι ↦ (0 : ℝ)) = 0 from rfl]

/-- On a zero response vector, `ridgeInterceptBias X 0 lam` vanishes. -/
@[simp]
theorem ridgeInterceptBias_zero_response [DecidableEq κ] (X : Matrix ι κ ℝ) (lam : ℝ) :
    ridgeInterceptBias X 0 lam = 0 := by
  simp [ridgeInterceptBias_def]

/-- On the zero design matrix, `ridgeInterceptWeights 0 y lam` vanishes. -/
@[simp]
theorem ridgeInterceptWeights_zero_matrix [DecidableEq κ] (y : ι → ℝ) (lam : ℝ) :
    ridgeInterceptWeights (0 : Matrix ι κ ℝ) y lam = 0 := by
  ext r
  simp [ridgeInterceptWeights_def]

/-- On the zero design matrix, `ridgeInterceptBias 0 y lam` equals `sampleMean y`. -/
@[simp]
theorem ridgeInterceptBias_zero_matrix [DecidableEq κ] (y : ι → ℝ) (lam : ℝ) :
    ridgeInterceptBias (0 : Matrix ι κ ℝ) y lam = _root_.Statistics.sampleMean y := by
  simp [ridgeInterceptBias_def]

private lemma toEuclideanLin_ridgeInterceptWeights [DecidableEq ι] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) :
    ((centerMatrixCols X).tikhonovMatrix ((Fintype.card ι : ℝ) * lam)).toEuclideanLin
        (WithLp.toLp 2 (fun i ↦ y i - _root_.Statistics.sampleMean y)) =
      ridgeInterceptWeights X y lam := by
  ext r
  simp [ridgeInterceptWeights_def]

private lemma sum_centered_residual_sq [DecidableEq κ] (X : Matrix ι κ ℝ)
    (y : ι → ℝ) (w : EuclideanSpace ℝ κ) (c : ℝ) :
    ∑ i : ι, (dotProduct (X i) w.ofLp + c - y i) ^ 2 =
      ‖(centerMatrixCols X).toEuclideanLin w -
        WithLp.toLp 2 (fun i ↦ y i - _root_.Statistics.sampleMean y)‖ ^ 2 +
        (Fintype.card ι : ℝ) *
          (c - (_root_.Statistics.sampleMean y - dotProduct (colMeans X) w.ofLp)) ^ 2 := by
  set ybar := _root_.Statistics.sampleMean y
  set xbar := colMeans X
  set d := c - (ybar - dotProduct xbar w.ofLp)
  have hpoint (i : ι) :
      dotProduct (X i) w.ofLp + c - y i =
        (((centerMatrixCols X).toEuclideanLin w - WithLp.toLp 2 (fun i ↦ y i - ybar)).ofLp i) +
          d := by
    have hmul : ((centerMatrixCols X).toEuclideanLin w).ofLp i =
        dotProduct (X i) w.ofLp - dotProduct xbar w.ofLp := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        mulVec_centerMatrixCols X w.ofLp i
    simp only [WithLp.ofLp_sub]
    rw [Pi.sub_apply, hmul]
    dsimp only [d]
    ring
  have hsum_zero :
      ∑ i : ι, ((centerMatrixCols X).toEuclideanLin w -
        WithLp.toLp 2 (fun i ↦ y i - ybar)).ofLp i = 0 := by
    have h1 : ∑ i : ι, ((centerMatrixCols X).toEuclideanLin w).ofLp i = 0 := by
      have hmul : ∀ i : ι, ((centerMatrixCols X).toEuclideanLin w).ofLp i =
          ∑ j : κ, centerMatrixCols X i j * w.ofLp j := fun i ↦ by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      simp_rw [hmul]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [← Finset.sum_mul, sum_centerMatrixCols_col, zero_mul]
    have h2 : ∑ i : ι, (y i - ybar) = 0 := _root_.Statistics.sum_sub_sampleMean_eq_zero y
    have h3 : ∀ i : ι, ((centerMatrixCols X).toEuclideanLin w -
        WithLp.toLp 2 (fun i ↦ y i - ybar)).ofLp i =
        ((centerMatrixCols X).toEuclideanLin w).ofLp i - (y i - ybar) := fun i ↦ rfl
    rw [Finset.sum_congr rfl fun i _ ↦ h3 i, Finset.sum_sub_distrib, h1, h2, sub_zero]
  have hnorm :
      ‖(centerMatrixCols X).toEuclideanLin w - WithLp.toLp 2 (fun i ↦ y i - ybar)‖ ^ 2 =
        ∑ i : ι, (((centerMatrixCols X).toEuclideanLin w -
          WithLp.toLp 2 (fun i ↦ y i - ybar)).ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hcross : ∑ i : ι, 2 * (((centerMatrixCols X).toEuclideanLin w -
      WithLp.toLp 2 (fun i ↦ y i - ybar)).ofLp i) * d = 0 := by
    have hrw : (fun i : ι ↦ 2 * (((centerMatrixCols X).toEuclideanLin w -
        WithLp.toLp 2 (fun i ↦ y i - ybar)).ofLp i) * d) =
        fun i : ι ↦ (2 * d) * (((centerMatrixCols X).toEuclideanLin w -
          WithLp.toLp 2 (fun i ↦ y i - ybar)).ofLp i) := by
      ext i; ring
    rw [hrw, ← Finset.mul_sum, hsum_zero, mul_zero]
  calc ∑ i : ι, (dotProduct (X i) w.ofLp + c - y i) ^ 2
      = ∑ i : ι, ((((centerMatrixCols X).toEuclideanLin w -
          WithLp.toLp 2 (fun i ↦ y i - ybar)).ofLp i) + d) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (hpoint i)
    _ = (∑ i : ι, (((centerMatrixCols X).toEuclideanLin w -
          WithLp.toLp 2 (fun i ↦ y i - ybar)).ofLp i) ^ 2) +
          (∑ i : ι, 2 * (((centerMatrixCols X).toEuclideanLin w -
            WithLp.toLp 2 (fun i ↦ y i - ybar)).ofLp i) * d) +
          ∑ _i : ι, d ^ 2 := by
        simp_rw [add_sq, Finset.sum_add_distrib]
    _ = ‖(centerMatrixCols X).toEuclideanLin w -
          WithLp.toLp 2 (fun i ↦ y i - ybar)‖ ^ 2 +
          (Fintype.card ι : ℝ) * d ^ 2 := by
        rw [hnorm, hcross, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Centering decomposition of `ridgeInterceptObjective`**: for any nonempty sample index type
`ι`, `ridgeInterceptObjective X y lam w c` decomposes orthogonally into `Matrix.tikhonovObjective`
on the centered design matrix and centered response vector (with scaled penalty `|ι| * lam`) plus
the squared intercept deviation from `sampleMean y - dotProduct (colMeans X) w.ofLp`. -/
theorem ridgeInterceptObjective_eq_tikhonovObjective_add_sq [Nonempty ι] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) (w : EuclideanSpace ℝ κ) (c : ℝ) :
    ridgeInterceptObjective X y lam w c =
      (centerMatrixCols X).tikhonovObjective
        (WithLp.toLp 2 (fun i ↦ y i - _root_.Statistics.sampleMean y))
        ((Fintype.card ι : ℝ) * lam) w / (Fintype.card ι : ℝ) +
        (c - (_root_.Statistics.sampleMean y - dotProduct (colMeans X) w.ofLp)) ^ 2 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ridgeInterceptObjective_def, sum_centered_residual_sq, Matrix.tikhonovObjective_def]
  field_simp [hcard]
  ring

private lemma ridgeInterceptObjective_eq_tikhonov_at_opt_bias [Nonempty ι] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) (w : EuclideanSpace ℝ κ) :
    ridgeInterceptObjective X y lam w
        (_root_.Statistics.sampleMean y - dotProduct (colMeans X) w.ofLp) =
      (centerMatrixCols X).tikhonovObjective
        (WithLp.toLp 2 (fun i ↦ y i - _root_.Statistics.sampleMean y))
        ((Fintype.card ι : ℝ) * lam) w / (Fintype.card ι : ℝ) := by
  rw [ridgeInterceptObjective_eq_tikhonovObjective_add_sq, sub_self, sq, zero_mul, add_zero]

/-- Global optimality characterization for `ridgeInterceptObjective`: when `Nonempty ι` and
`0 < lam`, `(w, c)` minimizes `ridgeInterceptObjective X y lam` over `EuclideanSpace ℝ κ × ℝ` if
and only if `w = ridgeInterceptWeights X y lam` and `c = ridgeInterceptBias X y lam`. -/
theorem isMinOn_ridgeInterceptObjective_iff_eq [Nonempty ι] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (w : EuclideanSpace ℝ κ) (c : ℝ) :
    IsMinOn (fun θ : EuclideanSpace ℝ κ × ℝ ↦ ridgeInterceptObjective X y lam θ.1 θ.2)
      Set.univ (w, c) ↔
      w = ridgeInterceptWeights X y lam ∧ c = ridgeInterceptBias X y lam := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmu : 0 < (Fintype.card ι : ℝ) * lam := mul_pos hcard_pos hlam
  set Xc := centerMatrixCols X
  set yc : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ y i - _root_.Statistics.sampleMean y)
  set mu := (Fintype.card ι : ℝ) * lam
  set wStar := ridgeInterceptWeights X y lam
  set cStar := ridgeInterceptBias X y lam
  have hwStar : wStar = (Xc.tikhonovMatrix mu).toEuclideanLin yc :=
    (toEuclideanLin_ridgeInterceptWeights X y lam).symm
  have hcStar_eq : cStar = _root_.Statistics.sampleMean y - dotProduct (colMeans X) wStar.ofLp :=
    ridgeInterceptBias_def X y lam
  constructor
  · intro hmin
    have hmin_all := (isMinOn_univ_iff).mp hmin
    have hle_bias : ridgeInterceptObjective X y lam w c ≤
        ridgeInterceptObjective X y lam w
          (_root_.Statistics.sampleMean y - dotProduct (colMeans X) w.ofLp) :=
      hmin_all (w, _root_.Statistics.sampleMean y - dotProduct (colMeans X) w.ofLp)
    have hsq_zero :
        (c - (_root_.Statistics.sampleMean y - dotProduct (colMeans X) w.ofLp)) ^ 2 = 0 := by
      have h1 := ridgeInterceptObjective_eq_tikhonovObjective_add_sq X y lam w c
      have h2 := ridgeInterceptObjective_eq_tikhonov_at_opt_bias X y lam w
      rw [h1, h2] at hle_bias
      exact le_antisymm (sub_nonpos.mp (by linarith)) (sq_nonneg _)
    have hc_w : c = _root_.Statistics.sampleMean y - dotProduct (colMeans X) w.ofLp :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
    have hle_w : ridgeInterceptObjective X y lam w c ≤
        ridgeInterceptObjective X y lam wStar cStar := hmin_all (wStar, cStar)
    have hw1 : ridgeInterceptObjective X y lam w c =
        Xc.tikhonovObjective yc mu w / (Fintype.card ι : ℝ) := by
      rw [hc_w]; exact ridgeInterceptObjective_eq_tikhonov_at_opt_bias X y lam w
    have hw2 : ridgeInterceptObjective X y lam wStar cStar =
        Xc.tikhonovObjective yc mu wStar / (Fintype.card ι : ℝ) := by
      rw [hcStar_eq]; exact ridgeInterceptObjective_eq_tikhonov_at_opt_bias X y lam wStar
    have hdiv_le : Xc.tikhonovObjective yc mu w / (Fintype.card ι : ℝ) ≤
        Xc.tikhonovObjective yc mu wStar / (Fintype.card ι : ℝ) := by
      rw [← hw1, ← hw2]
      exact hle_w
    have htik_le : Xc.tikhonovObjective yc mu w ≤ Xc.tikhonovObjective yc mu wStar :=
      (div_le_div_iff_of_pos_right hcard_pos).mp hdiv_le
    have htik_ge : Xc.tikhonovObjective yc mu wStar ≤ Xc.tikhonovObjective yc mu w := by
      rw [hwStar]
      exact (Xc.isLeast_tikhonovObjective yc hmu).2 ⟨w, rfl⟩
    have hw_eq : w = wStar := by
      have heq := le_antisymm htik_le htik_ge
      rw [hwStar] at heq ⊢
      exact (Xc.tikhonovObjective_eq_iff yc hmu w).mp heq
    refine ⟨hw_eq, ?_⟩
    rw [hc_w, hw_eq]
    exact hcStar_eq.symm
  · rintro ⟨rfl, rfl⟩
    refine isMinOn_univ_iff.mpr fun ⟨w', c'⟩ ↦ ?_
    have hw2 : ridgeInterceptObjective X y lam wStar cStar =
        Xc.tikhonovObjective yc mu wStar / (Fintype.card ι : ℝ) := by
      rw [hcStar_eq]; exact ridgeInterceptObjective_eq_tikhonov_at_opt_bias X y lam wStar
    have htik : Xc.tikhonovObjective yc mu wStar ≤ Xc.tikhonovObjective yc mu w' := by
      rw [hwStar]
      exact (Xc.isLeast_tikhonovObjective yc hmu).2 ⟨w', rfl⟩
    rw [hw2, ridgeInterceptObjective_eq_tikhonovObjective_add_sq X y lam w' c']
    exact le_add_of_le_of_nonneg ((div_le_div_iff_of_pos_right hcard_pos).mpr htik) (sq_nonneg _)

private lemma sum_centered_residual_mul_eq (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (u : EuclideanSpace ℝ κ) {c : ℝ}
    (hc : c = _root_.Statistics.sampleMean y - dotProduct (colMeans X) u.ofLp)
    (hsum0 : ∑ i : ι, (dotProduct (X i) u.ofLp + c - y i) = 0) (r : κ) :
    ∑ i : ι, (dotProduct (X i) u.ofLp + c - y i) * X i r =
      ∑ i : ι, ((centerMatrixCols X *ᵥ u.ofLp) i - (y i - _root_.Statistics.sampleMean y)) *
        centerMatrixCols X i r := by
  have hres (i : ι) : dotProduct (X i) u.ofLp + c - y i =
      (centerMatrixCols X *ᵥ u.ofLp) i - (y i - _root_.Statistics.sampleMean y) := by
    rw [mulVec_centerMatrixCols, hc]
    ring
  have hsum_xbar : ∑ i : ι, (dotProduct (X i) u.ofLp + c - y i) * colMeans X r = 0 := by
    rw [← Finset.sum_mul, hsum0, zero_mul]
  calc ∑ i : ι, (dotProduct (X i) u.ofLp + c - y i) * X i r
      = (∑ i : ι, (dotProduct (X i) u.ofLp + c - y i) * X i r) -
          ∑ i : ι, (dotProduct (X i) u.ofLp + c - y i) * colMeans X r := by
        rw [hsum_xbar, sub_zero]
    _ = ∑ i : ι, (dotProduct (X i) u.ofLp + c - y i) * (X i r - colMeans X r) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : ι, ((centerMatrixCols X *ᵥ u.ofLp) i -
          (y i - _root_.Statistics.sampleMean y)) * centerMatrixCols X i r := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hres i, centerMatrixCols_apply]

/-- Exact characterization of the first-order stationarity system `IsRidgeInterceptStationary`:
for `Nonempty ι` and `0 < lam`, `(w, c)` is stationary if and only if
`w = ridgeInterceptWeights X y lam` and `c = ridgeInterceptBias X y lam`. -/
theorem isRidgeInterceptStationary_iff_eq [Nonempty ι] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (w : EuclideanSpace ℝ κ) (c : ℝ) :
    IsRidgeInterceptStationary X y lam w c ↔
      w = ridgeInterceptWeights X y lam ∧ c = ridgeInterceptBias X y lam := by
  classical
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmu : 0 < (Fintype.card ι : ℝ) * lam :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hlam
  set Xc := centerMatrixCols X
  set yc : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ y i - _root_.Statistics.sampleMean y)
  set mu := (Fintype.card ι : ℝ) * lam
  have hbias_iff :
      (2 / (Fintype.card ι : ℝ)) * (∑ i : ι, (dotProduct (X i) w.ofLp + c - y i)) = 0 ↔
        c = _root_.Statistics.sampleMean y - dotProduct (colMeans X) w.ofLp := by
    have h2 : (2 / (Fintype.card ι : ℝ)) ≠ 0 := div_ne_zero two_ne_zero hcard
    rw [mul_eq_zero, or_iff_right h2]
    have hsum : ∑ i : ι, (dotProduct (X i) w.ofLp + c - y i) =
        (Fintype.card ι : ℝ) *
          (c - (_root_.Statistics.sampleMean y - dotProduct (colMeans X) w.ofLp)) := by
      have hx : ∑ i : ι, dotProduct (X i) w.ofLp =
          (Fintype.card ι : ℝ) * dotProduct (colMeans X) w.ofLp := by
        simp only [dotProduct, colMeans_apply, _root_.Statistics.sampleMean_def]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [div_mul_eq_mul_div, ← Finset.sum_mul, mul_div_cancel₀ _ hcard]
      have hy : ∑ i : ι, y i = (Fintype.card ι : ℝ) * _root_.Statistics.sampleMean y := by
        simp only [_root_.Statistics.sampleMean_def]
        rw [mul_div_cancel₀ _ hcard]
      calc ∑ i : ι, (dotProduct (X i) w.ofLp + c - y i)
          = ((∑ i : ι, dotProduct (X i) w.ofLp) + ∑ _i : ι, c) - ∑ i : ι, y i := by
            simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = (Fintype.card ι : ℝ) * dotProduct (colMeans X) w.ofLp +
              (Fintype.card ι : ℝ) * c - (Fintype.card ι : ℝ) * _root_.Statistics.sampleMean y := by
            rw [hx, hy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (Fintype.card ι : ℝ) *
              (c - (_root_.Statistics.sampleMean y - dotProduct (colMeans X) w.ofLp)) := by ring
    rw [hsum, mul_eq_zero, or_iff_right hcard, sub_eq_zero]
  have hstat_ident (u : EuclideanSpace ℝ κ) (r : κ) :
      (2 / (Fintype.card ι : ℝ)) *
          (∑ i : ι, ((Xc *ᵥ u.ofLp) i - yc.ofLp i) * Xc i r) + 2 * lam * u.ofLp r =
        (2 / (Fintype.card ι : ℝ)) *
          ((((Xcᵀ * Xc + mu • (1 : Matrix κ κ ℝ)) *ᵥ u.ofLp - Xcᵀ *ᵥ yc.ofLp)) r) := by
    have hassoc : ∑ i : ι, ((Xc *ᵥ u.ofLp) i - yc.ofLp i) * Xc i r =
        (∑ j : κ, (∑ i : ι, Xc i r * Xc i j) * u.ofLp j) - ∑ i : ι, Xc i r * yc.ofLp i := by
      calc ∑ i : ι, ((Xc *ᵥ u.ofLp) i - yc.ofLp i) * Xc i r
          = (∑ i : ι, ∑ j : κ, (Xc i j * u.ofLp j) * Xc i r) -
              ∑ i : ι, yc.ofLp i * Xc i r := by
            simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = (∑ j : κ, ∑ i : ι, (Xc i r * Xc i j) * u.ofLp j) -
              ∑ i : ι, Xc i r * yc.ofLp i := by
            rw [Finset.sum_comm]
            refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun i _ ↦ by ring)
              (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
        _ = (∑ j : κ, (∑ i : ι, Xc i r * Xc i j) * u.ofLp j) - ∑ i : ι, Xc i r * yc.ofLp i := by
            simp_rw [← Finset.sum_mul]
    have hrhs : ((((Xcᵀ * Xc + mu • (1 : Matrix κ κ ℝ)) *ᵥ u.ofLp - Xcᵀ *ᵥ yc.ofLp)) r) =
        (∑ j : κ, (∑ i : ι, Xc i r * Xc i j) * u.ofLp j) + mu * u.ofLp r -
          ∑ i : ι, Xc i r * yc.ofLp i := by
      rw [Pi.sub_apply, Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply,
        Matrix.one_mulVec, smul_eq_mul, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      have hmul' : (∑ i : ι, Xc i r * ∑ j : κ, Xc i j * u.ofLp j) =
          ∑ j : κ, (∑ i : ι, Xc i r * Xc i j) * u.ofLp j := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hmul']
    rw [hassoc, hrhs]
    dsimp only [mu]
    field_simp [hcard]
    ring
  have hconj : Xcᴴ = Xcᵀ := by ext a b; simp [Matrix.conjTranspose_apply]
  constructor
  · rintro ⟨hw_stat, hc_stat⟩
    have hc_eq : c = _root_.Statistics.sampleMean y - dotProduct (colMeans X) w.ofLp :=
      hbias_iff.mp hc_stat
    have hsum0 : ∑ i : ι, (dotProduct (X i) w.ofLp + c - y i) = 0 :=
      (mul_eq_zero.mp hc_stat).resolve_left (div_ne_zero two_ne_zero hcard)
    have hnorm_eq : (Xcᵀ * Xc + mu • 1) *ᵥ w.ofLp = Xcᵀ *ᵥ yc.ofLp := by
      ext r
      have hdot := sum_centered_residual_mul_eq X y w hc_eq hsum0 r
      have hr_stat := hw_stat r
      rw [hdot, hstat_ident w r, mul_eq_zero,
        or_iff_right (div_ne_zero two_ne_zero hcard)] at hr_stat
      exact sub_eq_zero.mp hr_stat
    have hunit : IsUnit (Xcᵀ * Xc + mu • (1 : Matrix κ κ ℝ)).det := by
      have hu := Xc.isUnit_conjTranspose_mul_self_add_smul_one hmu
      rw [hconj] at hu
      exact (Matrix.isUnit_iff_isUnit_det _).mp hu
    have hw_eq : w = ridgeInterceptWeights X y lam := by
      ext r
      have hsol : w.ofLp = ((Xcᵀ * Xc + mu • 1)⁻¹ * Xcᵀ) *ᵥ yc.ofLp := by
        calc w.ofLp
            = ((Xcᵀ * Xc + mu • 1)⁻¹ * (Xcᵀ * Xc + mu • 1)) *ᵥ w.ofLp := by
              rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
          _ = (Xcᵀ * Xc + mu • 1)⁻¹ *ᵥ ((Xcᵀ * Xc + mu • 1) *ᵥ w.ofLp) := by
              rw [Matrix.mulVec_mulVec]
          _ = (Xcᵀ * Xc + mu • 1)⁻¹ *ᵥ (Xcᵀ *ᵥ yc.ofLp) := by rw [hnorm_eq]
          _ = ((Xcᵀ * Xc + mu • 1)⁻¹ * Xcᵀ) *ᵥ yc.ofLp := by rw [Matrix.mulVec_mulVec]
      have hw_rhs : (ridgeInterceptWeights X y lam).ofLp r =
          (((Xcᵀ * Xc + mu • 1)⁻¹ * Xcᵀ) *ᵥ yc.ofLp) r := by
        rw [ridgeInterceptWeights_def]
        simp only [Matrix.tikhonovMatrix_def]
        rw [hconj]
        rfl
      rw [hw_rhs]
      exact congrFun hsol r
    exact ⟨hw_eq, by rw [hc_eq, hw_eq, ridgeInterceptBias_def]⟩
  · rintro ⟨rfl, rfl⟩
    let wStar := ridgeInterceptWeights X y lam
    let cStar := ridgeInterceptBias X y lam
    have hc_eq : cStar = _root_.Statistics.sampleMean y - dotProduct (colMeans X) wStar.ofLp := rfl
    have hc_stat : (2 / (Fintype.card ι : ℝ)) *
        (∑ i : ι, (dotProduct (X i) wStar.ofLp + cStar - y i)) = 0 :=
      hbias_iff.mpr hc_eq
    have hsum0 : ∑ i : ι, (dotProduct (X i) wStar.ofLp + cStar - y i) = 0 :=
      (mul_eq_zero.mp hc_stat).resolve_left (div_ne_zero two_ne_zero hcard)
    have hstat := Xc.tikhonovMatrix_stationary_eq yc hmu
    have hnorm_eq : (Xcᵀ * Xc + mu • (1 : Matrix κ κ ℝ)) *ᵥ wStar.ofLp = Xcᵀ *ᵥ yc.ofLp := by
      rw [toEuclideanLin_ridgeInterceptWeights X y lam] at hstat
      have h1 := congrArg WithLp.ofLp hstat
      rw [hconj] at h1
      ext r
      have hr := congrFun h1 r
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
        WithLp.ofLp_zero, Pi.zero_apply, Matrix.toLpLin_apply, WithLp.ofLp_sub,
        RCLike.ofReal_real_eq_id, id_eq] at hr
      have hr' : ((Xcᵀ * Xc) *ᵥ wStar.ofLp) r - (Xcᵀ *ᵥ yc.ofLp) r +
          mu * wStar.ofLp r = 0 := by
        have hmv : (Xcᵀ *ᵥ (Xc *ᵥ wStar.ofLp - yc.ofLp)) r =
            ((Xcᵀ * Xc) *ᵥ wStar.ofLp) r - (Xcᵀ *ᵥ yc.ofLp) r := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Pi.sub_apply]
        simpa only [hmv, smul_eq_mul, wStar] using hr
      simp only [Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply,
        Matrix.one_mulVec, smul_eq_mul]
      linarith
    refine ⟨fun r ↦ ?_, hc_stat⟩
    have hdot := sum_centered_residual_mul_eq X y wStar hc_eq hsum0 r
    have hr_zero :
        (((Xcᵀ * Xc + mu • (1 : Matrix κ κ ℝ)) *ᵥ wStar.ofLp - Xcᵀ *ᵥ yc.ofLp)) r = 0 := by
      rw [Pi.sub_apply, hnorm_eq, sub_self]
    rw [hdot, hstat_ident wStar r, hr_zero, mul_zero]

/-- Equivalence between global minimization of `ridgeInterceptObjective X y lam` and the
first-order KKT stationarity system `IsRidgeInterceptStationary`. -/
theorem isMinOn_ridgeInterceptObjective_iff_isRidgeInterceptStationary [Nonempty ι]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (w : EuclideanSpace ℝ κ) (c : ℝ) :
    IsMinOn (fun θ : EuclideanSpace ℝ κ × ℝ ↦ ridgeInterceptObjective X y lam θ.1 θ.2)
      Set.univ (w, c) ↔ IsRidgeInterceptStationary X y lam w c := by
  classical
  exact (isMinOn_ridgeInterceptObjective_iff_eq X y hlam w c).trans
    (isRidgeInterceptStationary_iff_eq X y hlam w c).symm

end RidgeObjective

/-! ### 3. Unconditional Norm Bounds and Intercept Deviation -/

section UnconditionalBounds

private lemma centroid_univ_eq_sampleMean {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (Finset.univ : Finset ι).centroid ℝ f = _root_.Statistics.sampleMean f := by
  have hsum :
      ∑ i ∈ (Finset.univ : Finset ι), Finset.centroidWeights ℝ (Finset.univ : Finset ι) i =
        1 := by
    simp [Finset.centroidWeights_apply]
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _ hsum]
  simp [Finset.centroidWeights_apply, _root_.Statistics.sampleMean_def, div_eq_inv_mul,
    Finset.mul_sum]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Orthogonal centering contracts the Euclidean $\ell_2$ norm:
$\|y - \bar{y}\mathbf{1}\|_2 \le \|y\|_2$. -/
theorem norm_centerVec_le_norm (y : ι → ℝ) :
    ‖WithLp.toLp 2 (fun i ↦ y i - _root_.Statistics.sampleMean y)‖ ≤ ‖WithLp.toLp 2 y‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h1 : WithLp.toLp 2 (fun i : ι ↦ y i - _root_.Statistics.sampleMean y) = 0 := by
      ext i; exact isEmptyElim i
    have h2 : WithLp.toLp 2 y = 0 := by
      ext i; exact isEmptyElim i
    rw [h1, h2]
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hpyth :=
      _root_.ProbabilityTheory.clusterWCSS_eq_centroid_add (Finset.univ_nonempty (α := ι)) y 0
    rw [centroid_univ_eq_sampleMean] at hpyth
    have h1 : ‖WithLp.toLp 2 (fun i ↦ y i - _root_.Statistics.sampleMean y)‖ ^ 2 =
        _root_.ProbabilityTheory.clusterWCSS Finset.univ y (_root_.Statistics.sampleMean y) := by
      rw [EuclideanSpace.norm_sq_eq, _root_.ProbabilityTheory.clusterWCSS_apply]
    have h2 : ‖WithLp.toLp 2 y‖ ^ 2 = _root_.ProbabilityTheory.clusterWCSS Finset.univ y 0 := by
      rw [EuclideanSpace.norm_sq_eq, _root_.ProbabilityTheory.clusterWCSS_apply]
      simp [Real.norm_eq_abs, sq_abs]
    rw [h1, h2, hpyth]
    have hnn :
        0 ≤ ((Finset.univ : Finset ι).card : ℝ) * ‖_root_.Statistics.sampleMean y - 0‖ ^ 2 := by
      positivity
    linarith

/-- Unconditional $\ell_2$ norm bound for `ridgeInterceptWeights`: for `Nonempty ι` and `0 < lam`,
$$\|\hat{w}\|_2 \le \frac{\|y - \bar{y}\mathbf{1}\|_2}{2\sqrt{|\iota|\lambda}}.$$ -/
theorem norm_ridgeInterceptWeights_le_centerVec [Nonempty ι] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ‖ridgeInterceptWeights X y lam‖ ≤
      ‖WithLp.toLp 2 (fun i ↦ y i - _root_.Statistics.sampleMean y)‖ /
        (2 * Real.sqrt ((Fintype.card ι : ℝ) * lam)) := by
  classical
  have hmu : 0 < (Fintype.card ι : ℝ) * lam :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hlam
  set Xc := centerMatrixCols X
  set yc : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ y i - _root_.Statistics.sampleMean y)
  set mu := (Fintype.card ι : ℝ) * lam
  have hop : ‖(Xc.tikhonovMatrix mu).toEuclideanLin yc‖ ≤
      ‖(Xc.tikhonovMatrix mu).toEuclideanLin.toContinuousLinearMap‖ * ‖yc‖ :=
    (Xc.tikhonovMatrix mu).toEuclideanLin.toContinuousLinearMap.le_opNorm yc
  open scoped Matrix.Norms.L2Operator in
  have hnorm : ‖(Xc.tikhonovMatrix mu).toEuclideanLin.toContinuousLinearMap‖ ≤
      1 / (2 * Real.sqrt mu) :=
    Xc.l2_opNorm_tikhonovMatrix_le hmu
  calc ‖ridgeInterceptWeights X y lam‖
      = ‖(Xc.tikhonovMatrix mu).toEuclideanLin yc‖ := by
        rw [toEuclideanLin_ridgeInterceptWeights]
    _ ≤ ‖(Xc.tikhonovMatrix mu).toEuclideanLin.toContinuousLinearMap‖ * ‖yc‖ := hop
    _ ≤ (1 / (2 * Real.sqrt mu)) * ‖yc‖ :=
        mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = ‖yc‖ / (2 * Real.sqrt mu) := by ring

/-- Unconditional $\ell_2$ norm bound for `ridgeInterceptWeights` in terms of the raw response norm
$\|y\|_2$. -/
theorem norm_ridgeInterceptWeights_le_raw [Nonempty ι] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ‖ridgeInterceptWeights X y lam‖ ≤
      ‖WithLp.toLp 2 y‖ / (2 * Real.sqrt ((Fintype.card ι : ℝ) * lam)) :=
  (norm_ridgeInterceptWeights_le_centerVec X y hlam).trans
    (div_le_div_of_nonneg_right (norm_centerVec_le_norm y) (by positivity))

/-- Every coordinate of `ridgeInterceptWeights X y lam` is bounded in absolute value by its
$\ell_2$ norm. -/
theorem abs_ridgeInterceptWeights_apply_le_norm [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) (r : κ) :
    |(ridgeInterceptWeights X y lam).ofLp r| ≤ ‖ridgeInterceptWeights X y lam‖ := by
  simpa [Real.norm_eq_abs] using
    PiLp.norm_apply_le (ridgeInterceptWeights X y lam) r

/-- Cauchy--Schwarz deviation bound for the unpenalized intercept:
$$|\hat{c} - \bar{y}| \le \|\bar{x}\|_2 \, \|\hat{w}\|_2.$$ -/
theorem abs_ridgeInterceptBias_sub_sampleMean_le [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) :
    |ridgeInterceptBias X y lam - _root_.Statistics.sampleMean y| ≤
      ‖WithLp.toLp 2 (colMeans X)‖ * ‖ridgeInterceptWeights X y lam‖ := by
  rw [ridgeInterceptBias_def, sub_sub_cancel_left, abs_neg]
  have hinner : dotProduct (colMeans X) (ridgeInterceptWeights X y lam).ofLp =
      ⟪WithLp.toLp 2 (colMeans X), ridgeInterceptWeights X y lam⟫_ℝ := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  rw [hinner]
  exact abs_real_inner_le_norm _ _

end UnconditionalBounds

/-! ### 4. SVD Spectral Bound for Tikhonov Regularization -/

private lemma singularValue_last_sq_eq_eigenvaluesInc_zero {ι : Type*} [Fintype ι]
    {p : ℕ} (hp : 0 < p) (A : Matrix ι (Fin p) ℝ) :
    (Matrix.toEuclideanLin A).singularValues (p - 1) ^ 2 =
      (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvaluesInc
        ⟨0, by simp [hp]⟩ := by
  classical
  set B : Matrix (Fin p) (Fin p) ℝ := Aᴴ * A
  have hB : B.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hB_herm : B.IsHermitian := hB.isHermitian
  have hadj : (Matrix.toEuclideanLin A).adjoint = Matrix.toEuclideanLin Aᴴ :=
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
  have hcomp : (Matrix.toEuclideanLin A).adjoint ∘ₗ Matrix.toEuclideanLin A =
      Matrix.toEuclideanLin B := by
    rw [hadj]
    ext x i
    simp [B, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB_herm
  let e : Fin (Fintype.card (Fin p)) ≃ Fin p := finCongr (Fintype.card_fin p)
  let b : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
    (hT.eigenvectorBasis finrank_euclideanSpace).reindex e
  let μ : Fin p → ℝ := fun k ↦ hT.eigenvalues finrank_euclideanSpace (e.symm k)
  have he : ∀ k : Fin p,
      ((Matrix.toEuclideanLin A).adjoint ∘ₗ Matrix.toEuclideanLin A) (b k) =
        (μ k : ℝ) • b k := fun k ↦ by
    rw [hcomp]
    simp [b, μ]
  have hanti : Antitone μ := fun a b hab ↦ hB_herm.eigenvalues₀_antitone hab
  have hsq := (Matrix.toEuclideanLin A).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    b hanti he ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩
  rw [hsq]
  dsimp only [μ]
  change hB_herm.eigenvalues₀ (e.symm ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩) =
    hB_herm.eigenvaluesInc ⟨0, by simp [hp]⟩
  have hrev : e.symm ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ =
      (⟨0, by simp [hp]⟩ : Fin (Fintype.card (Fin p))).rev := by
    ext
    simp [e, Fin.rev, Fintype.card_fin]
  rw [hrev]
  exact (hB_herm.eigenvaluesInc_def ⟨0, by simp [hp]⟩).symm

end PaperLib.ProbabilityTheory

namespace PaperLib.Matrix

open scoped Matrix.Norms.L2Operator in
/-- **Smallest-singular-value Tikhonov operator-norm bound**: for $A \in \mathbb{R}^{n \times p}$
with $p > 0$, $\mu > 0$, and smallest singular value
$\sigma_{\min} = \sigma_{p-1}(A) \ge \sqrt{\mu}$,
$$\|(A^\top A + \mu I)^{-1} A^\top\|_2 \le \frac{\sigma_{\min}}{\sigma_{\min}^2 + \mu}.$$ -/
theorem l2_opNorm_tikhonovMatrix_le_of_sqrt_le_min_singularValue {n p : ℕ}
    (hp : 0 < p) (A : Matrix (Fin n) (Fin p) ℝ) {mu : ℝ} (hmu : 0 < mu)
    (hgap : Real.sqrt mu ≤ (Matrix.toEuclideanLin A).singularValues (p - 1)) :
    ‖A.tikhonovMatrix mu‖ ≤
      (Matrix.toEuclideanLin A).singularValues (p - 1) /
        ((Matrix.toEuclideanLin A).singularValues (p - 1) ^ 2 + mu) := by
  have hne : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  set B : Matrix (Fin p) (Fin p) ℝ := Aᴴ * A
  have hB : B.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hB_herm : B.IsHermitian := hB.isHermitian
  set smin : ℝ := (Matrix.toEuclideanLin A).singularValues (p - 1)
  have hsmin_nn : 0 ≤ smin := (Matrix.toEuclideanLin A).singularValues_nonneg _
  have hmu_le_sq : mu ≤ smin ^ 2 := by
    calc mu = Real.sqrt mu ^ 2 := (Real.sq_sqrt hmu.le).symm
      _ ≤ smin ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hgap 2
  have hsmin_sq_eq : smin ^ 2 = hB_herm.eigenvaluesInc ⟨0, by simp [hp]⟩ :=
    PaperLib.ProbabilityTheory.singularValue_last_sq_eq_eigenvaluesInc_zero hp A
  have hinv_diag : (B + (mu : ℝ) • 1)⁻¹ =
      Unitary.conjStarAlgAut ℝ _ hB_herm.eigenvectorUnitary
        (Matrix.diagonal fun j ↦ (hB_herm.eigenvalues j + mu)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    have hshift : B + (mu : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) =
        Unitary.conjStarAlgAut ℝ _ hB_herm.eigenvectorUnitary
          (Matrix.diagonal fun j ↦ hB_herm.eigenvalues j + mu) := by
      have hdiag : (Matrix.diagonal fun j : Fin p ↦ hB_herm.eigenvalues j + mu) =
          Matrix.diagonal hB_herm.eigenvalues + (mu : ℝ) • 1 := by
        ext i j
        rcases eq_or_ne i j with rfl | hne_ij
        · simp
        · simp [hne_ij]
      have hspec : B = Unitary.conjStarAlgAut ℝ _ hB_herm.eigenvectorUnitary
          (Matrix.diagonal hB_herm.eigenvalues) := by
        simpa using hB_herm.spectral_theorem
      rw [hdiag, map_add, map_smul, map_one, ← hspec]
    rw [hshift, ← map_mul, Matrix.diagonal_mul_diagonal]
    have hmul : (Matrix.diagonal fun j : Fin p ↦
        (hB_herm.eigenvalues j + mu) * (hB_herm.eigenvalues j + mu)⁻¹) = 1 := by
      rw [← Matrix.diagonal_one]
      refine congrArg Matrix.diagonal (funext fun j ↦ mul_inv_cancel₀ ?_)
      exact (add_pos_of_nonneg_of_pos (hB.eigenvalues_nonneg j) hmu).ne'
    rw [hmul, map_one]
  have hTh : (B + (mu : ℝ) • 1).IsHermitian :=
    (Matrix.posDef_conjTranspose_mul_self_add_smul_one A hmu).isHermitian
  have hgram : A.tikhonovMatrix mu * (A.tikhonovMatrix mu)ᴴ =
      (B + (mu : ℝ) • 1)⁻¹ * B * (B + (mu : ℝ) • 1)⁻¹ := by
    rw [Matrix.tikhonovMatrix_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_nonsing_inv]
    have hTh' : (Aᴴ * A + (mu : ℝ) • 1)ᴴ = Aᴴ * A + (mu : ℝ) • 1 := hTh.eq
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hTh' ⊢
    rw [hTh']
    simp only [B, Matrix.mul_assoc]
  have hdiag : (B + (mu : ℝ) • 1)⁻¹ * B * (B + (mu : ℝ) • 1)⁻¹ =
      Unitary.conjStarAlgAut ℝ _ hB_herm.eigenvectorUnitary
        (Matrix.diagonal fun j ↦
          (hB_herm.eigenvalues j + mu)⁻¹ *
            hB_herm.eigenvalues j *
            (hB_herm.eigenvalues j + mu)⁻¹) := by
    rw [hinv_diag]
    have hspec : B = Unitary.conjStarAlgAut ℝ _ hB_herm.eigenvectorUnitary
        (Matrix.diagonal hB_herm.eigenvalues) := by
      simpa using hB_herm.spectral_theorem
    conv_lhs => enter [1, 2]; rw [hspec]
    rw [← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have hsq : ‖A.tikhonovMatrix mu‖ ^ 2 = ‖A.tikhonovMatrix mu * (A.tikhonovMatrix mu)ᴴ‖ := by
    simpa only [Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_conjTranspose, sq] using
      (Matrix.l2_opNorm_conjTranspose_mul_self (A.tikhonovMatrix mu)ᴴ).symm
  have hbound : ‖A.tikhonovMatrix mu * (A.tikhonovMatrix mu)ᴴ‖ ≤
      (smin / (smin ^ 2 + mu)) ^ 2 := by
    rw [hgram, hdiag, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (sq_nonneg _)).2 fun j ↦ ?_
    set lamJ := hB_herm.eigenvalues j
    have hlamJ_ge : smin ^ 2 ≤ lamJ := by
      rw [hsmin_sq_eq]
      set idx := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))).symm j
      exact (hB_herm.eigenvaluesInc_mono (Fin.zero_le idx.rev)).trans_eq
        (hB_herm.eigenvaluesInc_rev_eq_eigenvalues₀ idx)
    have hlamJ_nn : 0 ≤ lamJ := hB.eigenvalues_nonneg j
    have hposJ : 0 < lamJ + mu := add_pos_of_nonneg_of_pos hlamJ_nn hmu
    have hposS : 0 < smin ^ 2 + mu := add_pos_of_nonneg_of_pos (sq_nonneg _) hmu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (lamJ + mu)⁻¹ * lamJ * (lamJ + mu)⁻¹
        = lamJ / (lamJ + mu) ^ 2 := by field_simp [hposJ.ne']
      _ ≤ smin ^ 2 / (smin ^ 2 + mu) ^ 2 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hposJ) (sq_pos_of_pos hposS)]
          have h1 : 0 ≤ lamJ - smin ^ 2 := sub_nonneg.mpr hlamJ_ge
          have h2 : 0 ≤ lamJ * smin ^ 2 - mu ^ 2 :=
            sub_nonneg.mpr (by nlinarith [hlamJ_ge, hmu_le_sq])
          nlinarith [mul_nonneg h1 h2]
      _ = (smin / (smin ^ 2 + mu)) ^ 2 := by
          rw [div_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (div_nonneg hsmin_nn (by positivity))).mp
    (hsq.trans_le hbound)

end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory

section SpectralSVDBound

/-- Conditional smallest-singular-value $\ell_2$ norm bound for `ridgeInterceptWeights`: when
$n, p > 0$, $\lambda > 0$, and $\sqrt{n\lambda} \le \sigma_{p-1}(\tilde{X})$,
$$\|\hat{w}\|_2 \le \frac{\sigma_{p-1}(\tilde{X})}{\sigma_{p-1}(\tilde{X})^2 + n\lambda}
\|y - \bar{y}\mathbf{1}\|_2.$$ -/
theorem norm_ridgeInterceptWeights_le_of_sqrt_le_min_singularValue {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hgap : Real.sqrt ((n : ℝ) * lam) ≤
      (Matrix.toEuclideanLin (centerMatrixCols X)).singularValues (p - 1)) :
    ‖ridgeInterceptWeights X y lam‖ ≤
      ((Matrix.toEuclideanLin (centerMatrixCols X)).singularValues (p - 1) /
        ((Matrix.toEuclideanLin (centerMatrixCols X)).singularValues (p - 1) ^ 2 +
          (n : ℝ) * lam)) *
        ‖WithLp.toLp 2 (fun i ↦ y i - _root_.Statistics.sampleMean y)‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmu : 0 < (n : ℝ) * lam := mul_pos hn_pos hlam
  set Xc := centerMatrixCols X
  set yc : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i ↦ y i - _root_.Statistics.sampleMean y)
  have hop : ‖(Xc.tikhonovMatrix ((n : ℝ) * lam)).toEuclideanLin yc‖ ≤
      ‖(Xc.tikhonovMatrix ((n : ℝ) * lam)).toEuclideanLin.toContinuousLinearMap‖ * ‖yc‖ :=
    (Xc.tikhonovMatrix ((n : ℝ) * lam)).toEuclideanLin.toContinuousLinearMap.le_opNorm yc
  open scoped Matrix.Norms.L2Operator in
  have hnorm : ‖Xc.tikhonovMatrix ((n : ℝ) * lam)‖ ≤
      (Matrix.toEuclideanLin Xc).singularValues (p - 1) /
        ((Matrix.toEuclideanLin Xc).singularValues (p - 1) ^ 2 + (n : ℝ) * lam) :=
    PaperLib.Matrix.l2_opNorm_tikhonovMatrix_le_of_sqrt_le_min_singularValue hp Xc hmu
      (by simpa [Xc] using hgap)
  have hnorm' : ‖(Xc.tikhonovMatrix ((n : ℝ) * lam)).toEuclideanLin.toContinuousLinearMap‖ ≤
      (Matrix.toEuclideanLin Xc).singularValues (p - 1) /
        ((Matrix.toEuclideanLin Xc).singularValues (p - 1) ^ 2 + (n : ℝ) * lam) := hnorm
  rw [← toEuclideanLin_ridgeInterceptWeights X y lam]
  simpa only [Fintype.card_fin] using hop.trans (mul_le_mul_of_nonneg_right hnorm' (norm_nonneg _))

end SpectralSVDBound

/-! ### 5. Row-Augmentation Monotonicity and Weyl Singular-Value Bound -/

section RowAugmentation

private lemma dotProduct_colMeans {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (v : κ → ℝ) :
    dotProduct (colMeans X) v = _root_.Statistics.sampleMean (fun i ↦ dotProduct (X i) v) := by
  simp only [dotProduct, colMeans_apply, _root_.Statistics.sampleMean_def]
  calc ∑ j : κ, ((∑ i : ι, X i j) / (Fintype.card ι : ℝ)) * v j
      = (∑ j : κ, ∑ i : ι, X i j * v j) / (Fintype.card ι : ℝ) := by
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_mul, ← Finset.sum_div]
    _ = (∑ i : ι, ∑ j : κ, X i j * v j) / (Fintype.card ι : ℝ) := by rw [Finset.sum_comm]

private lemma dotProduct_gramMatrix_centerMatrixCols {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (v : κ → ℝ) :
    dotProduct v (((centerMatrixCols X)ᵀ * centerMatrixCols X) *ᵥ v) =
      ∑ i : ι,
        (dotProduct (X i) v -
          _root_.Statistics.sampleMean (fun i' ↦ dotProduct (X i') v)) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hdot : dotProduct (centerMatrixCols X *ᵥ v) (centerMatrixCols X *ᵥ v) =
      ∑ i : ι, (centerMatrixCols X *ᵥ v) i ^ 2 := by
    simp only [dotProduct, sq]
  rw [hdot]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_centerMatrixCols, dotProduct_colMeans]

private lemma singularValue_last_eq_sqrt_eigenvaluesInc_zero {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : 0 < p) (A : Matrix ι (Fin p) ℝ) {G : Matrix (Fin p) (Fin p) ℝ}
    (hGeq : Aᴴ * A = G) (hG : G.IsHermitian) :
    (Matrix.toEuclideanLin A).singularValues (p - 1) =
      Real.sqrt (hG.eigenvaluesInc ⟨0, by simp [hp]⟩) := by
  have hsq := singularValue_last_sq_eq_eigenvaluesInc_zero hp A
  have hsq' : (Matrix.toEuclideanLin A).singularValues (p - 1) ^ 2 =
      hG.eigenvaluesInc ⟨0, by simp [hp]⟩ := by
    simpa only [Matrix.IsHermitian.eigenvaluesInc_congr hGeq _ hG] using hsq
  rw [← hsq', Real.sqrt_sq ((Matrix.toEuclideanLin A).singularValues_nonneg _)]

/-- **Loewner monotonicity of centered Gram matrices under row augmentation**: for design matrices
$X_0 \in \mathbb{R}^{\iota_1 \times \kappa}$ and $Z \in \mathbb{R}^{\iota_2 \times \kappa}$,
$$v^\top (\tilde{X}_0^\top \tilde{X}_0) v \le v^\top (\tilde{X}^\top \tilde{X}) v$$
where $X = \begin{bmatrix} X_0 \\ Z \end{bmatrix}$. -/
theorem dotProduct_gramMatrix_centerMatrixCols_fromRows_le {ι₁ ι₂ κ : Type*} [Fintype ι₁]
    [Fintype ι₂] [Fintype κ] (X₀ : Matrix ι₁ κ ℝ) (Z : Matrix ι₂ κ ℝ) (v : κ → ℝ) :
    dotProduct v (((centerMatrixCols X₀)ᵀ * centerMatrixCols X₀) *ᵥ v) ≤
      dotProduct v (((centerMatrixCols (Matrix.fromRows X₀ Z))ᵀ *
        centerMatrixCols (Matrix.fromRows X₀ Z)) *ᵥ v) := by
  set X := Matrix.fromRows X₀ Z
  rw [dotProduct_gramMatrix_centerMatrixCols X₀ v, dotProduct_gramMatrix_centerMatrixCols X v,
    Fintype.sum_sum_type]
  set μ₀ := _root_.Statistics.sampleMean (fun i' ↦ dotProduct (X₀ i') v)
  set μAll := _root_.Statistics.sampleMean (fun r' ↦ dotProduct (X r') v)
  have hmin : ∑ i : ι₁, (dotProduct (X₀ i) v - μ₀) ^ 2 ≤
      ∑ i : ι₁, (dotProduct (X₀ i) v - μAll) ^ 2 := by
    rcases isEmpty_or_nonempty ι₁ with hι₁ | hι₁
    · simp
    · have hpyth := _root_.ProbabilityTheory.clusterWCSS_eq_centroid_add
        (Finset.univ_nonempty (α := ι₁)) (fun i : ι₁ ↦ dotProduct (X₀ i) v) μAll
      rw [centroid_univ_eq_sampleMean] at hpyth
      have h1 :
          _root_.ProbabilityTheory.clusterWCSS Finset.univ (fun i ↦ dotProduct (X₀ i) v) μ₀ =
            ∑ i : ι₁, (dotProduct (X₀ i) v - μ₀) ^ 2 := by
        rw [_root_.ProbabilityTheory.clusterWCSS_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      have h2 :
          _root_.ProbabilityTheory.clusterWCSS Finset.univ (fun i ↦ dotProduct (X₀ i) v) μAll =
            ∑ i : ι₁, (dotProduct (X₀ i) v - μAll) ^ 2 := by
        rw [_root_.ProbabilityTheory.clusterWCSS_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      rw [← h1, ← h2, hpyth]
      have hnn : 0 ≤ ((Finset.univ : Finset ι₁).card : ℝ) * ‖μ₀ - μAll‖ ^ 2 := by positivity
      linarith
  have hleft : ∑ i : ι₁, (dotProduct (X (Sum.inl i)) v - μAll) ^ 2 =
      ∑ i : ι₁, (dotProduct (X₀ i) v - μAll) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : X (Sum.inl i) = X₀ i := funext fun j ↦ Matrix.fromRows_apply_inl X₀ Z i j
    rw [hrow]
  rw [hleft]
  have hright : 0 ≤ ∑ k : ι₂, (dotProduct (X (Sum.inr k)) v - μAll) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  linarith

/-- **Weyl smallest-singular-value monotonicity under row augmentation**: appending rows `Z` to
`X₀` cannot decrease the smallest singular value of the column-centered design matrix:
$$\sigma_{p-1}(\tilde{X}_0) \le \sigma_{p-1}(\tilde{X}).$$ -/
theorem singularValue_last_centerMatrixCols_le_fromRows {n q p : ℕ} (hp : 0 < p)
    (X₀ : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin q) (Fin p) ℝ) :
    (Matrix.toEuclideanLin (centerMatrixCols X₀)).singularValues (p - 1) ≤
      (Matrix.toEuclideanLin (centerMatrixCols (Matrix.fromRows X₀ Z))).singularValues (p - 1) := by
  classical
  have hne : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  set Xc₀ := centerMatrixCols X₀
  set Xc := centerMatrixCols (Matrix.fromRows X₀ Z)
  set G₀ : Matrix (Fin p) (Fin p) ℝ := Xc₀ᵀ * Xc₀
  set G : Matrix (Fin p) (Fin p) ℝ := Xcᵀ * Xc
  have hconj₀ : Xc₀ᴴ = Xc₀ᵀ := by ext a b; simp [Matrix.conjTranspose_apply]
  have hconj : Xcᴴ = Xcᵀ := by ext a b; simp [Matrix.conjTranspose_apply]
  have hG₀_psd : G₀.PosSemidef := by
    simpa [G₀, hconj₀] using Matrix.posSemidef_conjTranspose_mul_self Xc₀
  have hG_psd : G.PosSemidef := by
    simpa [G, hconj] using Matrix.posSemidef_conjTranspose_mul_self Xc
  have hG₀ : G₀.IsHermitian := hG₀_psd.isHermitian
  have hG : G.IsHermitian := hG_psd.isHermitian
  have hloew : ∀ v : Fin p → ℝ, dotProduct v (G₀ *ᵥ v) ≤ dotProduct v (G *ᵥ v) :=
    dotProduct_gramMatrix_centerMatrixCols_fromRows_le X₀ Z
  have heig_le : hG₀.eigenvaluesInc ⟨0, by simp [hp]⟩ ≤ hG.eigenvaluesInc ⟨0, by simp [hp]⟩ := by
    let idx0 : Fin (Fintype.card (Fin p)) := ⟨0, by simp [hp]⟩
    let jidx : Fin p := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))) idx0.rev
    set w : EuclideanSpace ℝ (Fin p) := hG.eigenvectorBasis jidx
    have hw_ne : w.ofLp ≠ 0 := by
      intro hzero
      have hnorm := hG.eigenvectorBasis.orthonormal.1 jidx
      have hw0 : w = 0 := WithLp.toLp_injective 2 (by simpa using hzero)
      change ‖w‖ = 1 at hnorm
      rw [hw0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hray₀ := hG₀.eigenvaluesInc_zero_le_rayleighQuotient hw_ne
    have hray_le : Matrix.rayleighQuotient G₀ w.ofLp ≤ Matrix.rayleighQuotient G w.ofLp := by
      rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def]
      have hpos : 0 < dotProduct w.ofLp w.ofLp := by
        have h1 : dotProduct w.ofLp w.ofLp = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, dotProduct]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq]
        rw [h1]
        exact sq_pos_of_ne_zero fun h0 ↦ hw_ne (by
          have hw0 : w = 0 := norm_eq_zero.mp h0
          simp [hw0])
      exact div_le_div_of_nonneg_right (hloew w.ofLp) hpos.le
    have hw_eig : G *ᵥ w.ofLp = (hG.eigenvaluesInc idx0) • w.ofLp := by
      have happ := hG.mulVec_eigenvectorBasis jidx
      have heig_val : hG.eigenvalues jidx = hG.eigenvaluesInc idx0 := by
        rw [Matrix.IsHermitian.eigenvalues]
        simp only [jidx, Equiv.symm_apply_apply]
        exact (hG.eigenvaluesInc_def idx0).symm
      simpa [w, heig_val] using happ
    have hrayG : Matrix.rayleighQuotient G w.ofLp = hG.eigenvaluesInc ⟨0, by simp [hp]⟩ := by
      rw [Matrix.rayleighQuotient_def, hw_eig, dotProduct_smul, smul_eq_mul]
      have hne0 : dotProduct w.ofLp w.ofLp ≠ 0 := by
        intro h0
        have h1 : ‖w‖ ^ 2 = 0 := by
          rw [EuclideanSpace.norm_sq_eq, dotProduct] at *
          simpa [Real.norm_eq_abs, sq_abs, sq] using h0
        have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
        exact hw_ne (by simp [hw0])
      exact mul_div_cancel_right₀ _ hne0
    exact hray₀.trans (hray_le.trans_eq hrayG)
  rw [singularValue_last_eq_sqrt_eigenvaluesInc_zero hp Xc₀ (by simp [G₀]) hG₀,
    singularValue_last_eq_sqrt_eigenvaluesInc_zero hp Xc (by simp [G]) hG]
  exact Real.sqrt_le_sqrt heig_le

end RowAugmentation

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma singularValue_smul_one_fin1 {a : ℝ} (ha : 0 ≤ a) :
    (Matrix.toEuclideanLin (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))).singularValues 0 = a := by
  classical
  let T := Matrix.toEuclideanLin (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  let b := EuclideanSpace.basisFun (Fin 1) ℝ
  have he : ∀ k : Fin 1, (T.adjoint ∘ₗ T) (b k) = (fun _ : Fin 1 ↦ a ^ 2) k • b k := by
    intro k
    ext j
    simp [T]
    ring
  have hsq := T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b (fun _ _ _ ↦ le_rfl) he 0
  exact (sq_eq_sq₀ (T.singularValues_nonneg 0) ha).mp hsq

private lemma tikhonovMatrix_smul_one_fin1 {a mu : ℝ} (hden : a ^ 2 + mu ≠ 0) :
    (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)).tikhonovMatrix mu =
      (a / (a ^ 2 + mu)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := a • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hsum : Aᴴ * A + (mu : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (a ^ 2 + mu) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [A, sq]
  have hinv : ((a ^ 2 + mu) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (a ^ 2 + mu)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp [inv_mul_cancel₀ hden]
  rw [Matrix.tikhonovMatrix_def, RCLike.ofReal_real_eq_id, id_eq, hsum, hinv]
  ext i j
  fin_cases i; fin_cases j
  simp
  ring

/-- **Uncentered intercept shift witness (`Fin 2`, `Fin 1`)**: for $X = [1, 0]^\top$,
$y = [1, 0]^\top$, and $\lambda = 1$, the unique minimizer of `ridgeInterceptObjective X y 1`
is $(w^*, c^*) = (1/5, 2/5)$, demonstrating both strict joint optimality and that $c^* = 2/5 \neq
1/2 = \bar{y}$ whenever the design matrix is not column-centered. -/
theorem exists_ridgeIntercept_uncentered_witness_fin2 :
    ∃ (X : Matrix (Fin 2) (Fin 1) ℝ) (y : Fin 2 → ℝ),
      let wStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 5]
      let cStar : ℝ := 2 / 5
      IsRidgeInterceptStationary X y 1 wStar cStar ∧
        IsMinOn (fun θ : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ridgeInterceptObjective X y 1 θ.1 θ.2)
          Set.univ (wStar, cStar) ∧
        cStar < _root_.Statistics.sampleMean y := by
  let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let y : Fin 2 → ℝ := ![1, 0]
  refine ⟨X, y, ?_⟩
  dsimp only
  have hstat : IsRidgeInterceptStationary X y 1 (WithLp.toLp 2 ![1 / 5]) (2 / 5) := by
    rw [isRidgeInterceptStationary_iff]
    refine ⟨fun r ↦ ?_, ?_⟩
    · fin_cases r
      simp [X, y, dotProduct]
      norm_num
    · simp [X, y, dotProduct]
      norm_num
  have hmin := (isMinOn_ridgeInterceptObjective_iff_isRidgeInterceptStationary X y
    zero_lt_one (WithLp.toLp 2 ![1 / 5]) (2 / 5)).mpr hstat
  have hmean : _root_.Statistics.sampleMean y = 1 / 2 := by
    simp [y, _root_.Statistics.sampleMean_def]
  exact ⟨hstat, hmin, by linarith⟩

/-- **Small-singular-value sharpness witness (`Fin 1`, `Fin 1`)**: when $\sigma_{\min}(A) <
\sqrt{\mu}$ (here $A = [1]$ with $\sigma_0(A) = 1 < \sqrt{4} = 2$ and $\mu = 4$), increasing
the singular value to $\sigma_0(A') = 2$ (via $A' = [2]$) raises the Tikhonov operator norm from
$\|A.\mathrm{tikhonovMatrix}\ 4\| = \sigma_0(A)/(\sigma_0(A)^2 + 4) = 1/5$ to
$\|A'.\mathrm{tikhonovMatrix}\ 4\| = 1/4 > 1/5$, demonstrating sharpness of the hypothesis
$\sqrt{\mu} \le \sigma_{\min}$ in
`PaperLib.Matrix.l2_opNorm_tikhonovMatrix_le_of_sqrt_le_min_singularValue`. -/
theorem exists_ridgeIntercept_small_singularValue_sharpness_fin1 :
    ∃ (A A' : Matrix (Fin 1) (Fin 1) ℝ),
      let σA := (Matrix.toEuclideanLin A).singularValues 0
      let σA' := (Matrix.toEuclideanLin A').singularValues 0
      open scoped Matrix.Norms.L2Operator in
      σA = 1 ∧ σA < Real.sqrt 4 ∧ σA' = 2 ∧ σA < σA' ∧
        ‖A.tikhonovMatrix 4‖ = 1 / 5 ∧
        ‖A'.tikhonovMatrix 4‖ = 1 / 4 ∧
        σA / (σA ^ 2 + 4) < ‖A'.tikhonovMatrix 4‖ ∧
        ‖A.tikhonovMatrix 4‖ < ‖A'.tikhonovMatrix 4‖ := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let A' : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hσA : (Matrix.toEuclideanLin A).singularValues 0 = 1 :=
    singularValue_smul_one_fin1 zero_le_one
  have hσA' : (Matrix.toEuclideanLin A').singularValues 0 = 2 :=
    singularValue_smul_one_fin1 zero_le_two
  have hsqrt4 : (1 : ℝ) < Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num
  open scoped Matrix.Norms.L2Operator in
  refine ⟨A, A', ?_⟩
  have hA : A.tikhonovMatrix 4 = (1 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have h := tikhonovMatrix_smul_one_fin1 (a := 1) (mu := 4) (by norm_num)
    norm_num at h
    simpa [A] using h
  have hA' : A'.tikhonovMatrix 4 = (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have h := tikhonovMatrix_smul_one_fin1 (a := 2) (mu := 4) (by norm_num)
    norm_num at h
    exact h
  have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [h1, Matrix.l2_opNorm_diagonal]
    simp
  have hnormA : ‖A.tikhonovMatrix 4‖ = 1 / 5 := by
    rw [hA, norm_smul, hnorm1, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hnormA' : ‖A'.tikhonovMatrix 4‖ = 1 / 4 := by
    rw [hA', norm_smul, hnorm1, mul_one, Real.norm_of_nonneg (by norm_num)]
  refine ⟨hσA, hσA.symm ▸ hsqrt4, hσA', by linarith, hnormA, hnormA', ?_, by linarith⟩
  rw [hσA, hnormA']
  norm_num

end Witnesses

end PaperLib.ProbabilityTheory
