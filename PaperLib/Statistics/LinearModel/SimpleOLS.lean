module

public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor
public import PaperLib.Statistics.Estimation.IntervalRegression.BandLoss
public import PaperLib.Statistics.Nonparametric.HigherMoments

/-!
# Simple Ordinary Least Squares, One-Way Fixed Effects, and Forecast Error Metrics

Finite-sample simple ordinary least squares (OLS), one-way group fixed-effects OLS via the
Frisch--Waugh--Lovell within-group demeaning theorem, and finite-sample forecast accuracy metrics
over arbitrary finite index types `[Fintype ι]`, built directly on top of
`ProbabilityTheory.sampleMean`, `ProbabilityTheory.centerVec`, `ProbabilityTheory.sampleVariance`,
`ProbabilityTheory.sampleCovariance`, `ProbabilityTheory.empiricalCorrelation`,
`PaperLib.Statistics.sampleRMSE`, `Statistics.residualSumSquares`, `Statistics.totalSumSquares`,
and `Statistics.varianceAccountedFor`.

Totalized real division (`a / 0 = 0`) keeps all definitions well-typed on empty or constant
samples; all algebraic identities, normal equations, optimality characterizations, and sign
equivalences carry explicit non-degeneracy hypotheses (`0 < sampleVariance x`,
`0 < sampleVariance y`, `0 < ∑ i, withinGroupDemean g x i ^ 2`, `[Nonempty ι]`).

## Main declarations

- `ProbabilityTheory.olsSlope`, `ProbabilityTheory.olsIntercept`, `ProbabilityTheory.olsPredict`,
  `ProbabilityTheory.olsFitted`, `ProbabilityTheory.olsResidual`, `ProbabilityTheory.olsRSS`,
  `ProbabilityTheory.olsTSS`, `ProbabilityTheory.olsR2`: simple OLS estimator, fitted values,
  residuals, residual/total sums of squares, and coefficient of determination, with exact bridges
  to `Statistics.residualSumSquares`, `Statistics.totalSumSquares`, and
  `Statistics.varianceAccountedFor`.
- `ProbabilityTheory.sum_olsResidual`, `ProbabilityTheory.sum_mul_olsResidual`,
  `ProbabilityTheory.sum_olsFitted_mul_olsResidual`,
  `ProbabilityTheory.olsTSS_eq_sum_sq_fitted_add_olsRSS`: OLS normal equations and Pythagorean
  $\mathrm{TSS} = \mathrm{SSR} + \mathrm{SSE}$ decomposition.
- `ProbabilityTheory.olsRSS_le_sum_sq_affine`, `ProbabilityTheory.olsRSS_eq_sum_sq_affine_iff`:
  global least-squares optimality of `(olsIntercept x y, olsSlope x y)` with exact uniqueness
  characterization under `0 < sampleVariance x`.
- `ProbabilityTheory.olsR2_eq_sq_empiricalCorrelation`, `ProbabilityTheory.olsR2_nonneg`,
  `ProbabilityTheory.olsR2_le_one`, `ProbabilityTheory.olsSlope_neg_iff_empiricalCorrelation_neg`:
  exact $R^2 = r^2$ identity, $[0, 1]$ bounds, and slope--correlation sign equivalence.
- `ProbabilityTheory.olsSlope_affine_predictor`, `ProbabilityTheory.olsFitted_affine_predictor`,
  `ProbabilityTheory.olsResidual_affine_predictor`, `ProbabilityTheory.olsRSS_affine_predictor`,
  `ProbabilityTheory.olsR2_affine_predictor`, `ProbabilityTheory.olsPredict_affine_predictor`:
  affine predictor-rescaling equivariance and invariance.
- `ProbabilityTheory.olsResidualVar`, `ProbabilityTheory.olsSlopeSE`,
  `ProbabilityTheory.olsPredSE`, `ProbabilityTheory.olsPredSE_affine_predictor`: unbiased-df
  residual variance, slope standard error, prediction standard error, and affine invariance.
- `ProbabilityTheory.groupMean`, `ProbabilityTheory.withinGroupDemean`,
  `ProbabilityTheory.fixedEffectsSlope`, `ProbabilityTheory.fixedEffectsIntercept`,
  `ProbabilityTheory.fixedEffectsFitted`, `ProbabilityTheory.fixedEffectsResidual`,
  `ProbabilityTheory.fixedEffectsRSS`, `ProbabilityTheory.fixedEffectsR2`: one-way group
  fixed-effects OLS, Frisch--Waugh--Lovell normal equations, global least-squares optimality
  (`ProbabilityTheory.fixedEffectsRSS_le_sum_sq`), and pooled-OLS dominance
  (`ProbabilityTheory.fixedEffectsRSS_le_olsRSS`, `ProbabilityTheory.olsR2_le_fixedEffectsR2`).
- `ProbabilityTheory.sampleMAE`, `ProbabilityTheory.sampleMAE_le_sampleRMSE`,
  `ProbabilityTheory.sampleMAE_eq_zero_iff`, `ProbabilityTheory.relativeMAEReduction`: finite-sample
  mean absolute error, Cauchy--Schwarz $\mathrm{MAE} \le \mathrm{RMSE}$, and relative MAE
  reduction.
- `ProbabilityTheory.ols_fin_three_perfect_fit`, `ProbabilityTheory.ols_fin_three_zero_slope`,
  `ProbabilityTheory.ols_fin_three_noisy_fit`,
  `ProbabilityTheory.exists_fixedEffectsR2_gt_olsR2`: concrete `[Nontrivial]` witnesses.
-/

@[expose] public section

namespace ProbabilityTheory

open PaperLib.Statistics (sampleRMSE sampleRMSE_apply sampleRMSE_sq sampleRMSE_nonneg)

/-! ### Simple Ordinary Least Squares (OLS) -/

section SimpleOLSDefs

variable {ι : Type*} [Fintype ι]

/-- Simple OLS slope $\hat{\beta}_1 = \mathrm{Cov}_n(x, y) / \mathrm{Var}_n(x)$ for predictor
`x` and response `y` over a finite index type `ι`. -/
noncomputable def olsSlope (x y : ι → ℝ) : ℝ :=
  sampleCovariance x y / sampleVariance x

lemma olsSlope_def (x y : ι → ℝ) :
    olsSlope x y = sampleCovariance x y / sampleVariance x := rfl

/-- Simple OLS intercept $\hat{\beta}_0 = \bar{y} - \hat{\beta}_1 \bar{x}$. -/
noncomputable def olsIntercept (x y : ι → ℝ) : ℝ :=
  sampleMean y - olsSlope x y * sampleMean x

lemma olsIntercept_def (x y : ι → ℝ) :
    olsIntercept x y = sampleMean y - olsSlope x y * sampleMean x := rfl

/-- Simple OLS affine prediction $\hat{y}(t) = \hat{\beta}_0 + \hat{\beta}_1 t$ at a query
predictor value `t : ℝ`. -/
noncomputable def olsPredict (x y : ι → ℝ) (t : ℝ) : ℝ :=
  olsIntercept x y + olsSlope x y * t

lemma olsPredict_def (x y : ι → ℝ) :
    olsPredict x y = fun t ↦ olsIntercept x y + olsSlope x y * t := rfl

@[simp, grind =]
lemma olsPredict_apply (x y : ι → ℝ) (t : ℝ) :
    olsPredict x y t = olsIntercept x y + olsSlope x y * t := rfl

/-- In-sample OLS fitted value $\hat{y}_i = \hat{\beta}_0 + \hat{\beta}_1 x_i$. -/
noncomputable def olsFitted (x y : ι → ℝ) (i : ι) : ℝ :=
  olsPredict x y (x i)

lemma olsFitted_def (x y : ι → ℝ) :
    olsFitted x y = fun i ↦ olsPredict x y (x i) := rfl

@[simp, grind =]
lemma olsFitted_apply (x y : ι → ℝ) (i : ι) :
    olsFitted x y i = olsPredict x y (x i) := rfl

/-- In-sample OLS residual $e_i = y_i - \hat{y}_i$. -/
noncomputable def olsResidual (x y : ι → ℝ) (i : ι) : ℝ :=
  y i - olsFitted x y i

lemma olsResidual_def (x y : ι → ℝ) :
    olsResidual x y = fun i ↦ y i - olsFitted x y i := rfl

@[simp, grind =]
lemma olsResidual_apply (x y : ι → ℝ) (i : ι) :
    olsResidual x y i = y i - olsFitted x y i := rfl

/-- OLS residual sum of squares $\mathrm{RSS}(x, y) = \sum_{i \in \iota} e_i^2$. -/
noncomputable def olsRSS (x y : ι → ℝ) : ℝ :=
  ∑ i : ι, olsResidual x y i ^ 2

lemma olsRSS_def (x y : ι → ℝ) :
    olsRSS x y = ∑ i : ι, olsResidual x y i ^ 2 := rfl

/-- Bridge connecting `olsRSS` to `Statistics.residualSumSquares`. -/
lemma olsRSS_eq_residualSumSquares (x y : ι → ℝ) :
    olsRSS x y = Statistics.residualSumSquares y (olsFitted x y) := rfl

lemma olsRSS_nonneg (x y : ι → ℝ) : 0 ≤ olsRSS x y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Total sum of squares $\mathrm{TSS}(y) = \sum_{i \in \iota} (y_i - \bar{y})^2$. -/
noncomputable def olsTSS (y : ι → ℝ) : ℝ :=
  ∑ i : ι, (y i - sampleMean y) ^ 2

lemma olsTSS_def (y : ι → ℝ) :
    olsTSS y = ∑ i : ι, (y i - sampleMean y) ^ 2 := rfl

/-- Bridge connecting `olsTSS` to `Statistics.totalSumSquares`. -/
lemma olsTSS_eq_totalSumSquares (y : ι → ℝ) :
    olsTSS y = Statistics.totalSumSquares y := by
  simp only [olsTSS_def, Statistics.totalSumSquares_def, sampleMean_apply,
    Statistics.sampleMean_def]

/-- Exact relation $\mathrm{TSS}(y) = |\iota| \cdot \mathrm{Var}_n(y)$. -/
lemma olsTSS_eq_card_mul_sampleVariance (y : ι → ℝ) :
    olsTSS y = (Fintype.card ι : ℝ) * sampleVariance y := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [olsTSS_def]
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [olsTSS_def, sampleVariance_def, sampleCentralMoment_def, mul_div_cancel₀ _ hcard]

lemma olsTSS_nonneg (y : ι → ℝ) : 0 ≤ olsTSS y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `0 < olsTSS y` holds if and only if `0 < sampleVariance y`. -/
lemma olsTSS_pos_iff_sampleVariance_pos (y : ι → ℝ) :
    0 < olsTSS y ↔ 0 < sampleVariance y := by
  rw [olsTSS_eq_card_mul_sampleVariance]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact mul_pos_iff_of_pos_left (Nat.cast_pos.mpr Fintype.card_pos)

/-- OLS coefficient of determination $R^2(x, y) = 1 - \mathrm{RSS}(x, y) / \mathrm{TSS}(y)$. -/
noncomputable def olsR2 (x y : ι → ℝ) : ℝ :=
  1 - olsRSS x y / olsTSS y

lemma olsR2_def (x y : ι → ℝ) :
    olsR2 x y = 1 - olsRSS x y / olsTSS y := rfl

/-- Bridge connecting `olsR2` to `Statistics.varianceAccountedFor`. -/
lemma olsR2_eq_varianceAccountedFor (x y : ι → ℝ) :
    olsR2 x y = Statistics.varianceAccountedFor (olsFitted x y) y := by
  rw [olsR2_def, Statistics.varianceAccountedFor_def, olsTSS_eq_totalSumSquares,
    olsRSS_eq_residualSumSquares, Statistics.residualSumSquares_symm]

/-- Centered fitted deviation identity $\hat{y}_i - \bar{y} = \hat{\beta}_1 (x_i - \bar{x})$. -/
lemma olsFitted_sub_sampleMean (x y : ι → ℝ) (i : ι) :
    olsFitted x y i - sampleMean y = olsSlope x y * centerVec x i := by
  rw [olsFitted_apply, olsPredict_apply, olsIntercept_def, centerVec_apply]
  ring

/-- Centered residual identity $e_i = (y_i - \bar{y}) - \hat{\beta}_1 (x_i - \bar{x})$. -/
lemma olsResidual_eq_centerVec_sub (x y : ι → ℝ) (i : ι) :
    olsResidual x y i = centerVec y i - olsSlope x y * centerVec x i := by
  rw [olsResidual_apply, olsFitted_apply, olsPredict_apply, olsIntercept_def,
    centerVec_apply, centerVec_apply]
  ring

/-- Sum-of-products formula for `olsSlope` in terms of centered coordinates. -/
lemma olsSlope_eq_sum_centerVec_div (x y : ι → ℝ) :
    olsSlope x y = (∑ i : ι, centerVec x i * centerVec y i) / (∑ i : ι, centerVec x i ^ 2) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [olsSlope_def]
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [olsSlope_def, sampleCovariance_eq_sum_centerVec, sampleVariance_def,
      sampleCentralMoment_eq_sum_centerVec, div_div_div_cancel_right₀ hcard]

end SimpleOLSDefs

/-! ### Normal Equations, Pythagorean Decomposition, and Global Optimality -/

section SimpleOLSOptimality

variable {ι : Type*} [Fintype ι]

private lemma sum_centerVec_mul_eq_card_mul (x y : ι → ℝ) :
    ∑ i : ι, centerVec x i * centerVec y i = (Fintype.card ι : ℝ) * sampleCovariance x y := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [sampleCovariance_eq_sum_centerVec, mul_div_cancel₀ _ hcard]

private lemma sum_sq_centerVec_eq_card_mul (x : ι → ℝ) :
    ∑ i : ι, centerVec x i ^ 2 = (Fintype.card ι : ℝ) * sampleVariance x := by
  simpa [olsTSS_def, centerVec_apply] using olsTSS_eq_card_mul_sampleVariance x

/-- First OLS normal equation: the residuals unconditionally sum to zero. -/
theorem sum_olsResidual (x y : ι → ℝ) : ∑ i : ι, olsResidual x y i = 0 := by
  simp_rw [olsResidual_eq_centerVec_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_centerVec, mul_zero, sub_self]

/-- Centered orthogonality of predictor deviations and OLS residuals under `0 < sampleVariance x`.
-/
theorem sum_centerVec_mul_olsResidual {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ) :
    ∑ i : ι, centerVec x i * olsResidual x y i = 0 := by
  have hden : ∑ i : ι, centerVec x i ^ 2 ≠ 0 := by
    rw [sum_sq_centerVec_eq_card_mul]
    have : Nonempty ι := nonempty_of_sampleVariance_pos hx
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hx.ne'
  have hexp : ∀ i : ι, centerVec x i * olsResidual x y i =
      centerVec x i * centerVec y i - olsSlope x y * centerVec x i ^ 2 := fun i ↦ by
    rw [olsResidual_eq_centerVec_sub]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, olsSlope_eq_sum_centerVec_div]
  rw [div_mul_cancel₀ _ hden, sub_self]

/-- Second OLS normal equation: $\sum_{i \in \iota} x_i e_i = 0$ whenever `0 < sampleVariance x`. -/
theorem sum_mul_olsResidual {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ) :
    ∑ i : ι, x i * olsResidual x y i = 0 := by
  have hexp : ∀ i : ι, x i * olsResidual x y i =
      centerVec x i * olsResidual x y i + sampleMean x * olsResidual x y i := fun i ↦ by
    rw [centerVec_apply]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_centerVec_mul_olsResidual hx y, sum_olsResidual x y, mul_zero, add_zero]

/-- Orthogonality of OLS fitted values and residuals: $\sum_{i \in \iota} \hat{y}_i e_i = 0$
whenever `0 < sampleVariance x`. -/
theorem sum_olsFitted_mul_olsResidual {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ) :
    ∑ i : ι, olsFitted x y i * olsResidual x y i = 0 := by
  have hexp : ∀ i : ι, olsFitted x y i * olsResidual x y i =
      olsIntercept x y * olsResidual x y i + olsSlope x y * (x i * olsResidual x y i) := fun i ↦ by
    rw [olsFitted_apply, olsPredict_apply]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_olsResidual x y, sum_mul_olsResidual hx y, mul_zero, mul_zero, add_zero]

/-- Pythagorean decomposition $\mathrm{TSS}(y) = \mathrm{SSR}(x, y) + \mathrm{RSS}(x, y)$:
$\sum_i (y_i - \bar{y})^2 = \sum_i (\hat{y}_i - \bar{y})^2 + \sum_i (y_i - \hat{y}_i)^2$ whenever
`0 < sampleVariance x`. -/
theorem olsTSS_eq_sum_sq_fitted_add_olsRSS {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ) :
    olsTSS y = (∑ i : ι, (olsFitted x y i - sampleMean y) ^ 2) + olsRSS x y := by
  have hcross : ∑ i : ι, (olsFitted x y i - sampleMean y) * olsResidual x y i = 0 := by
    have hsplit : ∀ i : ι, (olsFitted x y i - sampleMean y) * olsResidual x y i =
        olsFitted x y i * olsResidual x y i - sampleMean y * olsResidual x y i := fun _ ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_olsFitted_mul_olsResidual hx y, sum_olsResidual x y, mul_zero, sub_self]
  have hexp : ∀ i : ι, (y i - sampleMean y) ^ 2 =
      (olsFitted x y i - sampleMean y) ^ 2 + olsResidual x y i ^ 2 +
        2 * ((olsFitted x y i - sampleMean y) * olsResidual x y i) := fun i ↦ by
    rw [olsResidual_apply]; ring
  rw [olsTSS_def, olsRSS_def]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]

/-- Exact quadratic excess identity for any candidate affine predictor $a + b x_i$ under
`0 < sampleVariance x`. -/
theorem sum_sq_affine_eq_olsRSS_add {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ)
    (a b : ℝ) :
    ∑ i : ι, (y i - (a + b * x i)) ^ 2 =
      olsRSS x y + ∑ i : ι, (olsFitted x y i - (a + b * x i)) ^ 2 := by
  have hcross : ∑ i : ι, olsResidual x y i * (olsFitted x y i - (a + b * x i)) = 0 := by
    have hsplit : ∀ i : ι, olsResidual x y i * (olsFitted x y i - (a + b * x i)) =
        olsFitted x y i * olsResidual x y i - a * olsResidual x y i -
          b * (x i * olsResidual x y i) := fun _ ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_olsFitted_mul_olsResidual hx y, sum_olsResidual x y, sum_mul_olsResidual hx y]
    ring
  have hexp : ∀ i : ι, (y i - (a + b * x i)) ^ 2 =
      olsResidual x y i ^ 2 + (olsFitted x y i - (a + b * x i)) ^ 2 +
        2 * (olsResidual x y i * (olsFitted x y i - (a + b * x i))) := fun i ↦ by
    rw [olsResidual_apply]; ring
  rw [olsRSS_def]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]

/-- Global least-squares optimality: `(olsIntercept x y, olsSlope x y)` minimizes the sum of
squared errors over all affine predictors $a + b x_i$ whenever `0 < sampleVariance x`. -/
theorem olsRSS_le_sum_sq_affine {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ) (a b : ℝ) :
    olsRSS x y ≤ ∑ i : ι, (y i - (a + b * x i)) ^ 2 := by
  rw [sum_sq_affine_eq_olsRSS_add hx y a b]
  linarith [Finset.sum_nonneg (s := Finset.univ)
    fun i _ ↦ sq_nonneg (olsFitted x y i - (a + b * x i))]

/-- Exact uniqueness of the OLS minimizer: under `0 < sampleVariance x`, an affine predictor
$a + b x_i$ achieves `olsRSS x y` if and only if $a = \hat{\beta}_0$ and $b = \hat{\beta}_1$. -/
theorem olsRSS_eq_sum_sq_affine_iff {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ)
    (a b : ℝ) :
    olsRSS x y = ∑ i : ι, (y i - (a + b * x i)) ^ 2 ↔
      a = olsIntercept x y ∧ b = olsSlope x y := by
  rw [sum_sq_affine_eq_olsRSS_add hx y a b]
  constructor
  · intro h
    have hsum0 : ∑ i : ι, (olsFitted x y i - (a + b * x i)) ^ 2 = 0 := by linarith
    have hpt : ∀ i : ι, olsIntercept x y + olsSlope x y * x i = a + b * x i := fun i ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum0 i
        (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
    obtain ⟨i, j, hij⟩ := (sampleVariance_pos_iff x).mp hx
    have hdiff : (olsSlope x y - b) * (x i - x j) = 0 := by
      have hi := hpt i; have hj := hpt j; linarith
    have hb : b = olsSlope x y := by
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · linarith
      · exact absurd (sub_eq_zero.mp h2) hij
    have ha : a = olsIntercept x y := by
      have hi := hpt i; rw [hb] at hi; linarith
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    simp [olsFitted_apply, olsPredict_apply]

end SimpleOLSOptimality

/-! ### Coefficient of Determination, Correlation, and Sign Equivalence -/

section SimpleOLSR2AndSign

variable {ι : Type*} [Fintype ι]

/-- Exact identity $R^2(x, y) = \rho(x, y)^2$ whenever `0 < sampleVariance x` and
`0 < sampleVariance y`. -/
theorem olsR2_eq_sq_empiricalCorrelation {x y : ι → ℝ}
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    olsR2 x y = empiricalCorrelation x y ^ 2 := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htss : 0 < olsTSS y := (olsTSS_pos_iff_sampleVariance_pos y).mpr hy
  have hssr : ∑ i : ι, (olsFitted x y i - sampleMean y) ^ 2 =
      olsSlope x y ^ 2 * ((Fintype.card ι : ℝ) * sampleVariance x) := by
    simp_rw [olsFitted_sub_sampleMean, mul_pow, ← Finset.mul_sum, sum_sq_centerVec_eq_card_mul]
  have hpyth := olsTSS_eq_sum_sq_fitted_add_olsRSS hx y
  have hr2 : olsR2 x y = (∑ i : ι, (olsFitted x y i - sampleMean y) ^ 2) / olsTSS y := by
    rw [olsR2_def]
    have : olsRSS x y = olsTSS y - ∑ i : ι, (olsFitted x y i - sampleMean y) ^ 2 := by linarith
    rw [this, sub_div, div_self htss.ne']
    ring
  rw [hr2, hssr, olsTSS_eq_card_mul_sampleVariance, olsSlope_def, empiricalCorrelation_def,
    div_pow, div_pow, mul_pow, sampleStdDev_sq, sampleStdDev_sq]
  have hx' : sampleVariance x ≠ 0 := hx.ne'
  have hy' : sampleVariance y ≠ 0 := hy.ne'
  field_simp

/-- Nonnegativity of $R^2(x, y)$ whenever `0 < sampleVariance x`. -/
theorem olsR2_nonneg {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ) :
    0 ≤ olsR2 x y := by
  rcases eq_or_lt_of_le (olsTSS_nonneg y) with htss0 | htss
  · rw [olsR2_def, ← htss0, div_zero, sub_zero]; exact zero_le_one
  · rw [olsR2_def, sub_nonneg, div_le_one htss]
    have hpyth := olsTSS_eq_sum_sq_fitted_add_olsRSS hx y
    have hnn : 0 ≤ ∑ i : ι, (olsFitted x y i - sampleMean y) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-- Unconditional upper bound $R^2(x, y) \le 1$. -/
theorem olsR2_le_one (x y : ι → ℝ) : olsR2 x y ≤ 1 := by
  rw [olsR2_eq_varianceAccountedFor]
  exact Statistics.varianceAccountedFor_le_one _ _

/-- Exact negative-sign equivalence: $\hat{\beta}_1 < 0 \iff \rho(x, y) < 0$ whenever
`0 < sampleVariance x` and `0 < sampleVariance y`. -/
theorem olsSlope_neg_iff_empiricalCorrelation_neg {x y : ι → ℝ}
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    olsSlope x y < 0 ↔ empiricalCorrelation x y < 0 := by
  have hsdx : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  have hsdy : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy
  rw [olsSlope_def, empiricalCorrelation_def, div_neg_iff, div_neg_iff]
  have hprod : 0 < sampleStdDev x * sampleStdDev y := mul_pos hsdx hsdy
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact absurd h2 hx.not_gt
    · exact Or.inr ⟨h1, hprod⟩
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact absurd h2 hprod.not_gt
    · exact Or.inr ⟨h1, hx⟩

/-- Exact positive-sign equivalence: $0 < \hat{\beta}_1 \iff 0 < \rho(x, y)$ whenever
`0 < sampleVariance x` and `0 < sampleVariance y`. -/
theorem olsSlope_pos_iff_empiricalCorrelation_pos {x y : ι → ℝ}
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    0 < olsSlope x y ↔ 0 < empiricalCorrelation x y := by
  have hsdx : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  have hsdy : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy
  rw [olsSlope_def, empiricalCorrelation_def, div_pos_iff_of_pos_right hx,
    div_pos_iff_of_pos_right (mul_pos hsdx hsdy)]

/-- Exact zero equivalence: $\hat{\beta}_1 = 0 \iff \rho(x, y) = 0$ whenever
`0 < sampleVariance x` and `0 < sampleVariance y`. -/
theorem olsSlope_eq_zero_iff_empiricalCorrelation_eq_zero {x y : ι → ℝ}
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    olsSlope x y = 0 ↔ empiricalCorrelation x y = 0 := by
  have hsdx : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  have hsdy : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy
  rw [olsSlope_def, empiricalCorrelation_def, div_eq_zero_iff, div_eq_zero_iff]
  simp [hx.ne', (mul_pos hsdx hsdy).ne']

end SimpleOLSR2AndSign

/-! ### Affine Predictor-Rescaling Invariance and Standard Errors -/

section SimpleOLSAffineAndSE

variable {ι : Type*} [Fintype ι]

/-- Affine predictor rescaling divides `olsSlope` by `c` for any `c ≠ 0` and shift `d`. -/
theorem olsSlope_affine_predictor {c : ℝ} (hc : c ≠ 0) (d : ℝ) (x y : ι → ℝ) :
    olsSlope (fun i ↦ c * x i + d) y = olsSlope x y / c := by
  rw [olsSlope_def, sampleCovariance_add_const_left, sampleVariance_add_const,
    sampleCovariance_const_mul_left, sampleVariance_const_mul, olsSlope_def]
  field_simp

/-- Affine predictor rescaling transforms `olsIntercept` by subtracting
`(olsSlope x y / c) * d` on nonempty finite index types. -/
theorem olsIntercept_affine_predictor [Nonempty ι] {c : ℝ} (hc : c ≠ 0) (d : ℝ) (x y : ι → ℝ) :
    olsIntercept (fun i ↦ c * x i + d) y = olsIntercept x y - olsSlope x y / c * d := by
  rw [olsIntercept_def, olsSlope_affine_predictor hc, sampleMean_add_const, sampleMean_const_mul,
    olsIntercept_def]
  field_simp
  ring

/-- Affine predictor-rescaling invariance of out-of-sample `olsPredict`:
predicting at $c t + d$ under predictor $c x + d$ recovers the original prediction at $t$. -/
theorem olsPredict_affine_predictor {c : ℝ} (hc : c ≠ 0) (d : ℝ) (x y : ι → ℝ) (t : ℝ) :
    olsPredict (fun i ↦ c * x i + d) y (c * t + d) = olsPredict x y t := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [olsPredict_apply, olsIntercept_def, olsSlope_def]
  · rw [olsPredict_apply, olsIntercept_affine_predictor hc, olsSlope_affine_predictor hc,
      olsPredict_apply]
    field_simp
    ring

/-- Affine predictor-rescaling invariance of in-sample fitted values `olsFitted`. -/
theorem olsFitted_affine_predictor {c : ℝ} (hc : c ≠ 0) (d : ℝ) (x y : ι → ℝ) :
    olsFitted (fun i ↦ c * x i + d) y = olsFitted x y :=
  funext fun i ↦ olsPredict_affine_predictor hc d x y (x i)

/-- Affine predictor-rescaling invariance of in-sample residuals `olsResidual`. -/
theorem olsResidual_affine_predictor {c : ℝ} (hc : c ≠ 0) (d : ℝ) (x y : ι → ℝ) :
    olsResidual (fun i ↦ c * x i + d) y = olsResidual x y := by
  ext i
  rw [olsResidual_apply, olsResidual_apply, olsFitted_affine_predictor hc d x y]

/-- Affine predictor-rescaling invariance of `olsRSS`. -/
theorem olsRSS_affine_predictor {c : ℝ} (hc : c ≠ 0) (d : ℝ) (x y : ι → ℝ) :
    olsRSS (fun i ↦ c * x i + d) y = olsRSS x y := by
  rw [olsRSS_def, olsRSS_def, olsResidual_affine_predictor hc d x y]

/-- Affine predictor-rescaling invariance of `olsR2`. -/
theorem olsR2_affine_predictor {c : ℝ} (hc : c ≠ 0) (d : ℝ) (x y : ι → ℝ) :
    olsR2 (fun i ↦ c * x i + d) y = olsR2 x y := by
  rw [olsR2_def, olsR2_def, olsRSS_affine_predictor hc d x y]

/-- Unbiased-degrees-of-freedom OLS residual variance estimate
$s^2 = \mathrm{RSS}(x, y) / (|\iota| - 2)$. -/
noncomputable def olsResidualVar (x y : ι → ℝ) : ℝ :=
  olsRSS x y / ((Fintype.card ι : ℝ) - 2)

lemma olsResidualVar_def (x y : ι → ℝ) :
    olsResidualVar x y = olsRSS x y / ((Fintype.card ι : ℝ) - 2) := rfl

lemma olsResidualVar_nonneg (hcard : 2 < Fintype.card ι) (x y : ι → ℝ) :
    0 ≤ olsResidualVar x y := by
  rw [olsResidualVar_def]
  have h2 : (0 : ℝ) < (Fintype.card ι : ℝ) - 2 := by
    have : (2 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  exact div_nonneg (olsRSS_nonneg x y) h2.le

/-- Standard error of the simple OLS slope estimator
$\mathrm{SE}(\hat{\beta}_1) = \sqrt{s^2 / (|\iota| \cdot \mathrm{Var}_n(x))}$. -/
noncomputable def olsSlopeSE (x y : ι → ℝ) : ℝ :=
  √(olsResidualVar x y / ((Fintype.card ι : ℝ) * sampleVariance x))

lemma olsSlopeSE_def (x y : ι → ℝ) :
    olsSlopeSE x y = √(olsResidualVar x y / ((Fintype.card ι : ℝ) * sampleVariance x)) := rfl

lemma olsSlopeSE_nonneg (x y : ι → ℝ) : 0 ≤ olsSlopeSE x y := Real.sqrt_nonneg _

/-- Future-observation prediction standard error at predictor value `t`:
$\mathrm{SE}_{\mathrm{pred}}(t) =
\sqrt{s^2 (1 + |\iota|^{-1} + (t - \bar{x})^2 / (|\iota| \cdot \mathrm{Var}_n(x)))}$. -/
noncomputable def olsPredSE (x y : ι → ℝ) (t : ℝ) : ℝ :=
  √(olsResidualVar x y *
      (1 + 1 / (Fintype.card ι : ℝ) +
        (t - sampleMean x) ^ 2 / ((Fintype.card ι : ℝ) * sampleVariance x)))

lemma olsPredSE_def (x y : ι → ℝ) :
    olsPredSE x y = fun t ↦
      √(olsResidualVar x y *
        (1 + 1 / (Fintype.card ι : ℝ) +
          (t - sampleMean x) ^ 2 / ((Fintype.card ι : ℝ) * sampleVariance x))) := rfl

@[simp, grind =]
lemma olsPredSE_apply (x y : ι → ℝ) (t : ℝ) :
    olsPredSE x y t =
      √(olsResidualVar x y *
        (1 + 1 / (Fintype.card ι : ℝ) +
          (t - sampleMean x) ^ 2 / ((Fintype.card ι : ℝ) * sampleVariance x))) := rfl

lemma olsPredSE_nonneg (x y : ι → ℝ) (t : ℝ) : 0 ≤ olsPredSE x y t := Real.sqrt_nonneg _

/-- Affine predictor-rescaling invariance of `olsResidualVar`. -/
theorem olsResidualVar_affine_predictor {c : ℝ} (hc : c ≠ 0) (d : ℝ) (x y : ι → ℝ) :
    olsResidualVar (fun i ↦ c * x i + d) y = olsResidualVar x y := by
  rw [olsResidualVar_def, olsResidualVar_def, olsRSS_affine_predictor hc d x y]

/-- Affine predictor-rescaling equivariance of `olsSlopeSE`: rescaling predictor `x` by `c ≠ 0`
scales `olsSlopeSE` by `|c|⁻¹`. -/
theorem olsSlopeSE_affine_predictor {c : ℝ} (hc : c ≠ 0) (d : ℝ) (x y : ι → ℝ) :
    olsSlopeSE (fun i ↦ c * x i + d) y = olsSlopeSE x y / |c| := by
  rw [olsSlopeSE_def, olsSlopeSE_def, olsResidualVar_affine_predictor hc, sampleVariance_add_const,
    sampleVariance_const_mul]
  have hrew : olsResidualVar x y / ((Fintype.card ι : ℝ) * (c ^ 2 * sampleVariance x)) =
      (olsResidualVar x y / ((Fintype.card ι : ℝ) * sampleVariance x)) / c ^ 2 := by
    ring
  rw [hrew, Real.sqrt_div' _ (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Affine predictor-rescaling invariance of the prediction standard error `olsPredSE`:
evaluating at $c t + d$ under predictor $c x + d$ leaves `olsPredSE` unchanged. -/
theorem olsPredSE_affine_predictor {c : ℝ} (hc : c ≠ 0) (d : ℝ) (x y : ι → ℝ) (t : ℝ) :
    olsPredSE (fun i ↦ c * x i + d) y (c * t + d) = olsPredSE x y t := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [olsPredSE_apply, olsResidualVar_def, olsRSS_def]
  · rw [olsPredSE_apply, olsPredSE_apply, olsResidualVar_affine_predictor hc,
      sampleMean_add_const, sampleMean_const_mul, sampleVariance_add_const,
      sampleVariance_const_mul]
    congr 2
    have hnum : (c * t + d - (c * sampleMean x + d)) ^ 2 = c ^ 2 * (t - sampleMean x) ^ 2 := by
      ring
    rw [hnum]
    have hden : (Fintype.card ι : ℝ) * (c ^ 2 * sampleVariance x) =
        c ^ 2 * ((Fintype.card ι : ℝ) * sampleVariance x) := by ring
    rw [hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

end SimpleOLSAffineAndSE

/-! ### One-Way Group Fixed-Effects OLS (Frisch--Waugh--Lovell) -/

section FixedEffectsOLS

variable {ι γ : Type*} [Fintype ι] [DecidableEq γ]

/-- Empirical mean of `z` within group `c` under group assignment `g : ι → γ` (totalized to `0`
if group `c` is empty). -/
noncomputable def groupMean (g : ι → γ) (z : ι → ℝ) (c : γ) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i ↦ g i = c), z i) /
    ((Finset.univ.filter (fun i ↦ g i = c)).card : ℝ)

lemma groupMean_def (g : ι → γ) (z : ι → ℝ) :
    groupMean g z = fun c ↦
      (∑ i ∈ Finset.univ.filter (fun i ↦ g i = c), z i) /
        ((Finset.univ.filter (fun i ↦ g i = c)).card : ℝ) := rfl

@[simp, grind =]
lemma groupMean_apply (g : ι → γ) (z : ι → ℝ) (c : γ) :
    groupMean g z c =
      (∑ i ∈ Finset.univ.filter (fun i ↦ g i = c), z i) /
        ((Finset.univ.filter (fun i ↦ g i = c)).card : ℝ) := rfl

/-- Bridge expressing `groupMean` via `ProbabilityTheory.finsetSampleMean`. -/
lemma groupMean_eq_finsetSampleMean (g : ι → γ) (z : ι → ℝ) (c : γ) :
    groupMean g z c = finsetSampleMean (Finset.univ.filter fun i ↦ g i = c) z := rfl

/-- Within-group demeaned vector $i \mapsto z_i - \bar{z}_{g(i)}$. -/
noncomputable def withinGroupDemean (g : ι → γ) (z : ι → ℝ) (i : ι) : ℝ :=
  z i - groupMean g z (g i)

lemma withinGroupDemean_def (g : ι → γ) (z : ι → ℝ) :
    withinGroupDemean g z = fun i ↦ z i - groupMean g z (g i) := rfl

@[simp, grind =]
lemma withinGroupDemean_apply (g : ι → γ) (z : ι → ℝ) (i : ι) :
    withinGroupDemean g z i = z i - groupMean g z (g i) := rfl

/-- Within every group `c`, the demeaned coordinates sum to zero. -/
theorem sum_withinGroupDemean_filter (g : ι → γ) (z : ι → ℝ) (c : γ) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ g i = c), withinGroupDemean g z i = 0 := by
  set s := Finset.univ.filter (fun i : ι ↦ g i = c)
  have hcongr : ∑ i ∈ s, withinGroupDemean g z i = ∑ i ∈ s, (z i - groupMean g z c) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [withinGroupDemean_apply, (Finset.mem_filter.mp hi).2]
  rw [hcongr]
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  · have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, groupMean_apply]
    change (∑ i ∈ s, z i) - (s.card : ℝ) * ((∑ i ∈ s, z i) / (s.card : ℝ)) = 0
    rw [mul_div_cancel₀ _ hcard, sub_self]

/-- Group-constant vectors are orthogonal to every within-group demeaned vector. -/
theorem sum_groupConst_mul_withinGroupDemean (g : ι → γ) (α : γ → ℝ) (z : ι → ℝ) :
    ∑ i : ι, α (g i) * withinGroupDemean g z i = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image g)
    (fun i _ ↦ Finset.mem_image_of_mem g (Finset.mem_univ i))]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hcongr : ∑ i ∈ Finset.univ.filter (fun i ↦ g i = c), α (g i) * withinGroupDemean g z i =
      ∑ i ∈ Finset.univ.filter (fun i ↦ g i = c), α c * withinGroupDemean g z i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hcongr, ← Finset.mul_sum, sum_withinGroupDemean_filter, mul_zero]

/-- Within-group demeaned coordinates sum unconditionally to zero across all observations. -/
theorem sum_withinGroupDemean (g : ι → γ) (z : ι → ℝ) :
    ∑ i : ι, withinGroupDemean g z i = 0 := by
  simpa using sum_groupConst_mul_withinGroupDemean g (fun _ ↦ 1) z

/-- The global sample mean of a within-group demeaned vector vanishes unconditionally. -/
theorem sampleMean_withinGroupDemean (g : ι → γ) (z : ι → ℝ) :
    sampleMean (withinGroupDemean g z) = 0 := by
  rw [sampleMean_apply, sum_withinGroupDemean, zero_div]

/-- Centering a within-group demeaned vector is a no-op. -/
lemma centerVec_withinGroupDemean (g : ι → γ) (z : ι → ℝ) :
    centerVec (withinGroupDemean g z) = withinGroupDemean g z := by
  ext i
  rw [centerVec_apply, sampleMean_withinGroupDemean, sub_zero]

/-- One-way fixed-effects OLS slope, defined via Frisch--Waugh--Lovell as the simple OLS slope
on within-group demeaned predictor and response. -/
noncomputable def fixedEffectsSlope (g : ι → γ) (x y : ι → ℝ) : ℝ :=
  olsSlope (withinGroupDemean g x) (withinGroupDemean g y)

lemma fixedEffectsSlope_def (g : ι → γ) (x y : ι → ℝ) :
    fixedEffectsSlope g x y = olsSlope (withinGroupDemean g x) (withinGroupDemean g y) := rfl

/-- Explicit within-group sum-of-products formula for `fixedEffectsSlope`. -/
theorem fixedEffectsSlope_eq_sum_div (g : ι → γ) (x y : ι → ℝ) :
    fixedEffectsSlope g x y =
      (∑ i : ι, withinGroupDemean g x i * withinGroupDemean g y i) /
        (∑ i : ι, withinGroupDemean g x i ^ 2) := by
  rw [fixedEffectsSlope_def, olsSlope_eq_sum_centerVec_div, centerVec_withinGroupDemean,
    centerVec_withinGroupDemean]

/-- Group-specific fixed-effects intercept $\hat{\alpha}_c = \bar{y}_c - \hat{\beta}_{\mathrm{FE}}
\bar{x}_c$. -/
noncomputable def fixedEffectsIntercept (g : ι → γ) (x y : ι → ℝ) (c : γ) : ℝ :=
  groupMean g y c - fixedEffectsSlope g x y * groupMean g x c

lemma fixedEffectsIntercept_def (g : ι → γ) (x y : ι → ℝ) :
    fixedEffectsIntercept g x y = fun c ↦
      groupMean g y c - fixedEffectsSlope g x y * groupMean g x c := rfl

@[simp, grind =]
lemma fixedEffectsIntercept_apply (g : ι → γ) (x y : ι → ℝ) (c : γ) :
    fixedEffectsIntercept g x y c =
      groupMean g y c - fixedEffectsSlope g x y * groupMean g x c := rfl

/-- Fixed-effects fitted value $\hat{y}^{\mathrm{FE}}_i = \hat{\alpha}_{g(i)} +
\hat{\beta}_{\mathrm{FE}} x_i$. -/
noncomputable def fixedEffectsFitted (g : ι → γ) (x y : ι → ℝ) (i : ι) : ℝ :=
  fixedEffectsIntercept g x y (g i) + fixedEffectsSlope g x y * x i

lemma fixedEffectsFitted_def (g : ι → γ) (x y : ι → ℝ) :
    fixedEffectsFitted g x y = fun i ↦
      fixedEffectsIntercept g x y (g i) + fixedEffectsSlope g x y * x i := rfl

@[simp, grind =]
lemma fixedEffectsFitted_apply (g : ι → γ) (x y : ι → ℝ) (i : ι) :
    fixedEffectsFitted g x y i =
      fixedEffectsIntercept g x y (g i) + fixedEffectsSlope g x y * x i := rfl

/-- Fixed-effects residual $e^{\mathrm{FE}}_i = y_i - \hat{y}^{\mathrm{FE}}_i$. -/
noncomputable def fixedEffectsResidual (g : ι → γ) (x y : ι → ℝ) (i : ι) : ℝ :=
  y i - fixedEffectsFitted g x y i

lemma fixedEffectsResidual_def (g : ι → γ) (x y : ι → ℝ) :
    fixedEffectsResidual g x y = fun i ↦ y i - fixedEffectsFitted g x y i := rfl

@[simp, grind =]
lemma fixedEffectsResidual_apply (g : ι → γ) (x y : ι → ℝ) (i : ι) :
    fixedEffectsResidual g x y i = y i - fixedEffectsFitted g x y i := rfl

/-- Frisch--Waugh--Lovell residual identity: fixed-effects residuals coincide pointwise with the
simple OLS residuals on the within-group demeaned variables. -/
theorem fixedEffectsResidual_eq_olsResidual_withinGroupDemean (g : ι → γ) (x y : ι → ℝ) (i : ι) :
    fixedEffectsResidual g x y i =
      olsResidual (withinGroupDemean g x) (withinGroupDemean g y) i := by
  rw [fixedEffectsResidual_apply, fixedEffectsFitted_apply, fixedEffectsIntercept_apply,
    olsResidual_eq_centerVec_sub, centerVec_withinGroupDemean, centerVec_withinGroupDemean,
    withinGroupDemean_apply, withinGroupDemean_apply, fixedEffectsSlope_def]
  ring

/-- Fixed-effects residual sum of squares
$\mathrm{RSS}_{\mathrm{FE}} = \sum_i (e^{\mathrm{FE}}_i)^2$. -/
noncomputable def fixedEffectsRSS (g : ι → γ) (x y : ι → ℝ) : ℝ :=
  ∑ i : ι, fixedEffectsResidual g x y i ^ 2

lemma fixedEffectsRSS_def (g : ι → γ) (x y : ι → ℝ) :
    fixedEffectsRSS g x y = ∑ i : ι, fixedEffectsResidual g x y i ^ 2 := rfl

/-- Bridge connecting `fixedEffectsRSS` to `olsRSS` on within-group demeaned data. -/
lemma fixedEffectsRSS_eq_olsRSS_withinGroupDemean (g : ι → γ) (x y : ι → ℝ) :
    fixedEffectsRSS g x y = olsRSS (withinGroupDemean g x) (withinGroupDemean g y) := by
  simp_rw [fixedEffectsRSS_def, olsRSS_def, fixedEffectsResidual_eq_olsResidual_withinGroupDemean]

/-- Bridge connecting `fixedEffectsRSS` to `Statistics.residualSumSquares`. -/
lemma fixedEffectsRSS_eq_residualSumSquares (g : ι → γ) (x y : ι → ℝ) :
    fixedEffectsRSS g x y = Statistics.residualSumSquares y (fixedEffectsFitted g x y) := rfl

lemma fixedEffectsRSS_nonneg (g : ι → γ) (x y : ι → ℝ) : 0 ≤ fixedEffectsRSS g x y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Fixed-effects coefficient of determination $R^2_{\mathrm{FE}} = 1 - \mathrm{RSS}_{\mathrm{FE}}
/ \mathrm{TSS}(y)$. -/
noncomputable def fixedEffectsR2 (g : ι → γ) (x y : ι → ℝ) : ℝ :=
  1 - fixedEffectsRSS g x y / olsTSS y

lemma fixedEffectsR2_def (g : ι → γ) (x y : ι → ℝ) :
    fixedEffectsR2 g x y = 1 - fixedEffectsRSS g x y / olsTSS y := rfl

/-- Bridge connecting `fixedEffectsR2` to `Statistics.varianceAccountedFor`. -/
lemma fixedEffectsR2_eq_varianceAccountedFor (g : ι → γ) (x y : ι → ℝ) :
    fixedEffectsR2 g x y = Statistics.varianceAccountedFor (fixedEffectsFitted g x y) y := by
  rw [fixedEffectsR2_def, Statistics.varianceAccountedFor_def, olsTSS_eq_totalSumSquares,
    fixedEffectsRSS_eq_residualSumSquares, Statistics.residualSumSquares_symm]

/-- First Frisch--Waugh--Lovell normal equation: fixed-effects residuals sum to zero within every
group `c`. -/
theorem sum_fixedEffectsResidual_filter (g : ι → γ) (x y : ι → ℝ) (c : γ) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ g i = c), fixedEffectsResidual g x y i = 0 := by
  have hexp : ∀ i : ι, fixedEffectsResidual g x y i =
      withinGroupDemean g y i - fixedEffectsSlope g x y * withinGroupDemean g x i := fun i ↦ by
    rw [fixedEffectsResidual_eq_olsResidual_withinGroupDemean, olsResidual_eq_centerVec_sub,
      centerVec_withinGroupDemean, centerVec_withinGroupDemean, fixedEffectsSlope_def]
  simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_withinGroupDemean_filter,
    mul_zero, sub_self]

/-- Group-constant vectors are orthogonal to the fixed-effects residual vector. -/
theorem sum_groupConst_mul_fixedEffectsResidual (g : ι → γ) (α : γ → ℝ) (x y : ι → ℝ) :
    ∑ i : ι, α (g i) * fixedEffectsResidual g x y i = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image g)
    (fun i _ ↦ Finset.mem_image_of_mem g (Finset.mem_univ i))]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hcongr : ∑ i ∈ Finset.univ.filter (fun i ↦ g i = c), α (g i) * fixedEffectsResidual g x y i =
      ∑ i ∈ Finset.univ.filter (fun i ↦ g i = c), α c * fixedEffectsResidual g x y i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hcongr, ← Finset.mul_sum, sum_fixedEffectsResidual_filter, mul_zero]

/-- Fixed-effects residuals sum unconditionally to zero across all observations. -/
theorem sum_fixedEffectsResidual (g : ι → γ) (x y : ι → ℝ) :
    ∑ i : ι, fixedEffectsResidual g x y i = 0 := by
  simpa using sum_groupConst_mul_fixedEffectsResidual g (fun _ ↦ 1) x y

/-- Second Frisch--Waugh--Lovell normal equation: $\sum_{i \in \iota} x_i e^{\mathrm{FE}}_i = 0$
whenever the within-group predictor variation `∑ i, withinGroupDemean g x i ^ 2` is positive. -/
theorem sum_mul_fixedEffectsResidual (g : ι → γ) {x : ι → ℝ}
    (hdx : 0 < ∑ i : ι, withinGroupDemean g x i ^ 2) (y : ι → ℝ) :
    ∑ i : ι, x i * fixedEffectsResidual g x y i = 0 := by
  have hvar : 0 < sampleVariance (withinGroupDemean g x) := by
    rw [← olsTSS_pos_iff_sampleVariance_pos, olsTSS_def, sampleMean_withinGroupDemean]
    simpa only [sub_zero] using hdx
  have hdx_orth : ∑ i : ι, withinGroupDemean g x i * fixedEffectsResidual g x y i = 0 := by
    have h := sum_centerVec_mul_olsResidual hvar (withinGroupDemean g y)
    rw [centerVec_withinGroupDemean] at h
    simp_rw [fixedEffectsResidual_eq_olsResidual_withinGroupDemean]
    exact h
  have hexp : ∀ i : ι, x i * fixedEffectsResidual g x y i =
      withinGroupDemean g x i * fixedEffectsResidual g x y i +
        groupMean g x (g i) * fixedEffectsResidual g x y i := fun i ↦ by
    rw [withinGroupDemean_apply]; ring
  simp_rw [hexp, Finset.sum_add_distrib]
  rw [hdx_orth, sum_groupConst_mul_fixedEffectsResidual g (groupMean g x) x y, add_zero]

/-- Global least-squares optimality of one-way fixed-effects OLS: for any group intercepts
`α : γ → ℝ` and shared slope `β : ℝ`, `fixedEffectsRSS g x y` minimizes
$\sum_i (y_i - (\alpha_{g(i)} + \beta x_i))^2$ whenever `0 < ∑ i, withinGroupDemean g x i ^ 2`. -/
theorem fixedEffectsRSS_le_sum_sq (g : ι → γ) {x : ι → ℝ}
    (hdx : 0 < ∑ i : ι, withinGroupDemean g x i ^ 2) (y : ι → ℝ) (α : γ → ℝ) (β : ℝ) :
    fixedEffectsRSS g x y ≤ ∑ i : ι, (y i - (α (g i) + β * x i)) ^ 2 := by
  have hcross : ∑ i : ι, fixedEffectsResidual g x y i *
      (fixedEffectsFitted g x y i - (α (g i) + β * x i)) = 0 := by
    have hsplit : ∀ i : ι, fixedEffectsResidual g x y i *
        (fixedEffectsFitted g x y i - (α (g i) + β * x i)) =
        (fixedEffectsIntercept g x y (g i) - α (g i)) * fixedEffectsResidual g x y i +
          (fixedEffectsSlope g x y - β) * (x i * fixedEffectsResidual g x y i) := fun i ↦ by
      rw [fixedEffectsFitted_apply]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_groupConst_mul_fixedEffectsResidual g (fun c ↦ fixedEffectsIntercept g x y c - α c) x y,
      sum_mul_fixedEffectsResidual g hdx y, mul_zero, add_zero]
  have hexp : ∀ i : ι, (y i - (α (g i) + β * x i)) ^ 2 =
      fixedEffectsResidual g x y i ^ 2 +
        (fixedEffectsFitted g x y i - (α (g i) + β * x i)) ^ 2 +
        2 * (fixedEffectsResidual g x y i *
          (fixedEffectsFitted g x y i - (α (g i) + β * x i))) := fun i ↦ by
    rw [fixedEffectsResidual_apply]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  rw [fixedEffectsRSS_def]
  linarith [Finset.sum_nonneg (s := Finset.univ)
    fun i _ ↦ sq_nonneg (fixedEffectsFitted g x y i - (α (g i) + β * x i))]

/-- Adding one-way group fixed effects cannot increase the residual sum of squares relative to
pooled simple OLS whenever `0 < ∑ i, withinGroupDemean g x i ^ 2`. -/
theorem fixedEffectsRSS_le_olsRSS (g : ι → γ) {x : ι → ℝ}
    (hdx : 0 < ∑ i : ι, withinGroupDemean g x i ^ 2) (y : ι → ℝ) :
    fixedEffectsRSS g x y ≤ olsRSS x y := by
  simpa [olsRSS_def, olsResidual_apply, olsFitted_apply, olsPredict_apply] using
    fixedEffectsRSS_le_sum_sq g hdx y (fun _ ↦ olsIntercept x y) (olsSlope x y)

/-- Adding one-way group fixed effects cannot decrease $R^2$ relative to pooled simple OLS whenever
`0 < ∑ i, withinGroupDemean g x i ^ 2` and `0 < olsTSS y`. -/
theorem olsR2_le_fixedEffectsR2 (g : ι → γ) {x y : ι → ℝ}
    (hdx : 0 < ∑ i : ι, withinGroupDemean g x i ^ 2) (htss : 0 < olsTSS y) :
    olsR2 x y ≤ fixedEffectsR2 g x y := by
  rw [olsR2_def, fixedEffectsR2_def]
  have hdiv := div_le_div_of_nonneg_right (fixedEffectsRSS_le_olsRSS g hdx y) htss.le
  linarith

end FixedEffectsOLS

/-! ### Finite-Sample Forecast Evaluation Metrics -/

section ForecastMetrics

variable {ι : Type*} [Fintype ι]

/-- Finite-sample mean absolute error
$\mathrm{MAE}(y, \hat{y}) = |\iota|^{-1} \sum_i |y_i - \hat{y}_i|$
(totalized to $0$ when $\iota$ is empty). -/
noncomputable def sampleMAE (y yhat : ι → ℝ) : ℝ :=
  (∑ i : ι, |y i - yhat i|) / (Fintype.card ι : ℝ)

lemma sampleMAE_def (y yhat : ι → ℝ) :
    sampleMAE y yhat = (∑ i : ι, |y i - yhat i|) / (Fintype.card ι : ℝ) := rfl

lemma sampleMAE_of_isEmpty [IsEmpty ι] (y yhat : ι → ℝ) : sampleMAE y yhat = 0 := by
  simp [sampleMAE_def]

/-- Nonnegativity of `sampleMAE`. -/
theorem sampleMAE_nonneg (y yhat : ι → ℝ) : 0 ≤ sampleMAE y yhat :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

@[simp, grind =]
lemma sampleMAE_self (y : ι → ℝ) : sampleMAE y y = 0 := by
  simp [sampleMAE_def]

/-- Cauchy--Schwarz inequality: $\mathrm{MAE}(y, \hat{y}) \le \mathrm{RMSE}(y - \hat{y})$. -/
theorem sampleMAE_le_sampleRMSE (y yhat : ι → ℝ) :
    sampleMAE y yhat ≤ sampleRMSE Finset.univ (fun i ↦ y i - yhat i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [sampleMAE_of_isEmpty, sampleRMSE_apply]
  · have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i ↦ |y i - yhat i|) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
    have hsq : sampleMAE y yhat ^ 2 ≤ sampleRMSE Finset.univ (fun i ↦ y i - yhat i) ^ 2 := by
      rw [sampleMAE_def, sampleRMSE_sq, Finset.card_univ, div_pow]
      rw [div_le_div_iff₀ (pow_pos hn_pos 2) hn_pos]
      nlinarith
    exact le_of_sq_le_sq hsq (sampleRMSE_nonneg _ _)

/-- On any nonempty finite index type, `sampleMAE y yhat = 0` holds if and only if `y = yhat`. -/
theorem sampleMAE_eq_zero_iff [Nonempty ι] (y yhat : ι → ℝ) :
    sampleMAE y yhat = 0 ↔ y = yhat := by
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sampleMAE_def, div_eq_zero_iff]
  simp only [hn_ne, or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  constructor
  · intro h
    ext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (h i (Finset.mem_univ i)))
  · intro h i _
    rw [h, sub_self, abs_zero]

/-- Percentage relative MAE reduction
$100 (1 - \mathrm{MAE}(y, \hat{y}) / \mathrm{MAE}(y, y_{\mathrm{ref}}))$ of forecast `yhat`
against reference forecast `yref`. -/
noncomputable def relativeMAEReduction (y yhat yref : ι → ℝ) : ℝ :=
  100 * (1 - sampleMAE y yhat / sampleMAE y yref)

lemma relativeMAEReduction_def (y yhat yref : ι → ℝ) :
    relativeMAEReduction y yhat yref = 100 * (1 - sampleMAE y yhat / sampleMAE y yref) := rfl

/-- Comparing the reference forecast against itself gives $0\%$ relative MAE reduction when
`0 < sampleMAE y yref`. -/
theorem relativeMAEReduction_self {y yref : ι → ℝ} (href : 0 < sampleMAE y yref) :
    relativeMAEReduction y yref yref = 0 := by
  rw [relativeMAEReduction_def, div_self href.ne', sub_self, mul_zero]

/-- An exact forecast unconditionally achieves $100\%$ relative MAE reduction. -/
theorem relativeMAEReduction_exact (y yref : ι → ℝ) :
    relativeMAEReduction y y yref = 100 := by
  rw [relativeMAEReduction_def, sampleMAE_self, zero_div, sub_zero, mul_one]

/-- Difference-quotient form of `relativeMAEReduction` when `0 < sampleMAE y yref`. -/
theorem relativeMAEReduction_eq_sub_div {y yref : ι → ℝ} (href : 0 < sampleMAE y yref)
    (yhat : ι → ℝ) :
    relativeMAEReduction y yhat yref =
      100 * (sampleMAE y yref - sampleMAE y yhat) / sampleMAE y yref := by
  rw [relativeMAEReduction_def]
  have href' : sampleMAE y yref ≠ 0 := href.ne'
  field_simp

/-- When `0 < sampleMAE y yref`, `relativeMAEReduction y yhat yref` is nonnegative if and only if
`sampleMAE y yhat ≤ sampleMAE y yref`. -/
theorem relativeMAEReduction_nonneg_iff {y yref : ι → ℝ} (href : 0 < sampleMAE y yref)
    (yhat : ι → ℝ) :
    0 ≤ relativeMAEReduction y yhat yref ↔ sampleMAE y yhat ≤ sampleMAE y yref := by
  rw [relativeMAEReduction_eq_sub_div href yhat, div_nonneg_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inl ⟨by linarith, href.le⟩

/-- Unconditional upper bound: `relativeMAEReduction y yhat yref ≤ 100`. -/
theorem relativeMAEReduction_le_hundred (y yhat yref : ι → ℝ) :
    relativeMAEReduction y yhat yref ≤ 100 := by
  rw [relativeMAEReduction_def]
  have hdiv : 0 ≤ sampleMAE y yhat / sampleMAE y yref :=
    div_nonneg (sampleMAE_nonneg y yhat) (sampleMAE_nonneg y yref)
  linarith

end ForecastMetrics

/-! ### Concrete `[Nontrivial]` Witnesses -/

section SimpleOLSWitnesses

private lemma sampleMean_fin_three (a b c : ℝ) :
    sampleMean (![a, b, c] : Fin 3 → ℝ) = (a + b + c) / 3 := by
  rw [sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]
  norm_num

private lemma sampleVariance_fin_three (a b c m : ℝ) (hm : (a + b + c) / 3 = m) :
    sampleVariance (![a, b, c] : Fin 3 → ℝ) =
      ((a - m) ^ 2 + (b - m) ^ 2 + (c - m) ^ 2) / 3 := by
  rw [sampleVariance_def, sampleCentralMoment_def, sampleMean_fin_three, hm, Fin.sum_univ_three,
    Fintype.card_fin]
  norm_num

private lemma sampleCovariance_fin_three (x₀ x₁ x₂ y₀ y₁ y₂ mx my : ℝ)
    (hmx : (x₀ + x₁ + x₂) / 3 = mx) (hmy : (y₀ + y₁ + y₂) / 3 = my) :
    sampleCovariance (![x₀, x₁, x₂] : Fin 3 → ℝ) (![y₀, y₁, y₂] : Fin 3 → ℝ) =
      ((x₀ - mx) * (y₀ - my) + (x₁ - mx) * (y₁ - my) + (x₂ - mx) * (y₂ - my)) / 3 := by
  rw [sampleCovariance_def, sampleMean_fin_three, sampleMean_fin_three, hmx, hmy,
    Fin.sum_univ_three, Fintype.card_fin]
  norm_num

/-- Concrete `Fin 3` perfect-fit witness: `x = ![0, 1, 2]` and `y = ![1, 3, 5]` satisfy
`olsSlope = 2`, `olsIntercept = 1`, `olsRSS = 0`, and `olsR2 = 1`. -/
theorem ols_fin_three_perfect_fit :
    let x : Fin 3 → ℝ := ![0, 1, 2]
    let y : Fin 3 → ℝ := ![1, 3, 5]
    0 < sampleVariance x ∧ 0 < sampleVariance y ∧
      olsSlope x y = 2 ∧ olsIntercept x y = 1 ∧ olsRSS x y = 0 ∧ olsR2 x y = 1 := by
  intro x y
  have hxm : sampleMean x = 1 := by rw [sampleMean_fin_three]; norm_num
  have hym : sampleMean y = 3 := by rw [sampleMean_fin_three]; norm_num
  have hxv : sampleVariance x = 2 / 3 := by
    rw [sampleVariance_fin_three 0 1 2 1 (by norm_num)]; norm_num
  have hyv : sampleVariance y = 8 / 3 := by
    rw [sampleVariance_fin_three 1 3 5 3 (by norm_num)]; norm_num
  have hcov : sampleCovariance x y = 4 / 3 := by
    rw [sampleCovariance_fin_three 0 1 2 1 3 5 1 3 (by norm_num) (by norm_num)]; norm_num
  have hslope : olsSlope x y = 2 := by rw [olsSlope_def, hcov, hxv]; norm_num
  have hint : olsIntercept x y = 1 := by rw [olsIntercept_def, hym, hxm, hslope]; norm_num
  have hrss : olsRSS x y = 0 := by
    rw [olsRSS_def, Fin.sum_univ_three]
    simp only [olsResidual_apply, olsFitted_apply, olsPredict_apply, hint, hslope]
    norm_num [x, y]
  have htss : olsTSS y = 8 := by
    rw [olsTSS_eq_card_mul_sampleVariance, hyv, Fintype.card_fin]; norm_num
  refine ⟨by linarith, by linarith, hslope, hint, hrss, ?_⟩
  rw [olsR2_def, hrss, htss]; norm_num

/-- Concrete `Fin 3` zero-slope witness: `x = ![0, 1, 2]` and `y = ![1, 2, 1]` have positive
variances, `olsSlope = 0`, and `olsR2 = 0`. -/
theorem ols_fin_three_zero_slope :
    let x : Fin 3 → ℝ := ![0, 1, 2]
    let y : Fin 3 → ℝ := ![1, 2, 1]
    0 < sampleVariance x ∧ 0 < sampleVariance y ∧ olsSlope x y = 0 ∧ olsR2 x y = 0 := by
  intro x y
  have hxm : sampleMean x = 1 := by rw [sampleMean_fin_three]; norm_num
  have hym : sampleMean y = 4 / 3 := by rw [sampleMean_fin_three]; norm_num
  have hxv : sampleVariance x = 2 / 3 := by
    rw [sampleVariance_fin_three 0 1 2 1 (by norm_num)]; norm_num
  have hyv : sampleVariance y = 2 / 9 := by
    rw [sampleVariance_fin_three 1 2 1 (4 / 3) (by norm_num)]; norm_num
  have hcov : sampleCovariance x y = 0 := by
    rw [sampleCovariance_fin_three 0 1 2 1 2 1 1 (4 / 3) (by norm_num) (by norm_num)]; norm_num
  have hslope : olsSlope x y = 0 := by rw [olsSlope_def, hcov, zero_div]
  have hint : olsIntercept x y = 4 / 3 := by rw [olsIntercept_def, hym, hxm, hslope]; norm_num
  have hrss : olsRSS x y = 2 / 3 := by
    rw [olsRSS_def, Fin.sum_univ_three]
    simp only [olsResidual_apply, olsFitted_apply, olsPredict_apply, hint, hslope]
    norm_num [x, y]
  have htss : olsTSS y = 2 / 3 := by
    rw [olsTSS_eq_card_mul_sampleVariance, hyv, Fintype.card_fin]; norm_num
  refine ⟨by linarith, by linarith, hslope, ?_⟩
  rw [olsR2_def, hrss, htss]; norm_num

/-- Concrete `Fin 3` noisy witness: `x = ![0, 1, 2]` and `y = ![0, 2, 2]` satisfy
`olsR2 x y = 3 / 4`, strictly between `0` and `1`. -/
theorem ols_fin_three_noisy_fit :
    let x : Fin 3 → ℝ := ![0, 1, 2]
    let y : Fin 3 → ℝ := ![0, 2, 2]
    0 < sampleVariance x ∧ 0 < sampleVariance y ∧ 0 < olsR2 x y ∧ olsR2 x y < 1 := by
  intro x y
  have hxm : sampleMean x = 1 := by rw [sampleMean_fin_three]; norm_num
  have hym : sampleMean y = 4 / 3 := by rw [sampleMean_fin_three]; norm_num
  have hxv : sampleVariance x = 2 / 3 := by
    rw [sampleVariance_fin_three 0 1 2 1 (by norm_num)]; norm_num
  have hyv : sampleVariance y = 8 / 9 := by
    rw [sampleVariance_fin_three 0 2 2 (4 / 3) (by norm_num)]; norm_num
  have hcov : sampleCovariance x y = 2 / 3 := by
    rw [sampleCovariance_fin_three 0 1 2 0 2 2 1 (4 / 3) (by norm_num) (by norm_num)]; norm_num
  have hslope : olsSlope x y = 1 := by rw [olsSlope_def, hcov, hxv]; norm_num
  have hint : olsIntercept x y = 1 / 3 := by rw [olsIntercept_def, hym, hxm, hslope]; norm_num
  have hrss : olsRSS x y = 2 / 3 := by
    rw [olsRSS_def, Fin.sum_univ_three]
    simp only [olsResidual_apply, olsFitted_apply, olsPredict_apply, hint, hslope]
    norm_num [x, y]
  have htss : olsTSS y = 8 / 3 := by
    rw [olsTSS_eq_card_mul_sampleVariance, hyv, Fintype.card_fin]; norm_num
  have hr2 : olsR2 x y = 3 / 4 := by rw [olsR2_def, hrss, htss]; norm_num
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Concrete 2-group fixed-effects separation witness on `Fin 4`: with `g = ![0, 0, 1, 1]`,
`x = ![0, 2, 0, 2]`, and `y = ![0, 2, 10, 12]`, group fixed effects strictly improve fit over
pooled OLS (`olsR2 = 1 / 26 < 1 = fixedEffectsR2`). -/
theorem exists_fixedEffectsR2_gt_olsR2 :
    ∃ (g : Fin 4 → Fin 2) (x y : Fin 4 → ℝ),
      0 < ∑ i : Fin 4, withinGroupDemean g x i ^ 2 ∧
      0 < olsTSS y ∧
      olsR2 x y < fixedEffectsR2 g x y := by
  let g : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  let x : Fin 4 → ℝ := ![0, 2, 0, 2]
  let y : Fin 4 → ℝ := ![0, 2, 10, 12]
  have hf0 : Finset.univ.filter (fun i : Fin 4 ↦ g i = 0) = {0, 1} := by decide
  have hf1 : Finset.univ.filter (fun i : Fin 4 ↦ g i = 1) = {2, 3} := by decide
  have hgx0 : groupMean g x 0 = 1 := by
    rw [groupMean_apply, hf0]; norm_num [x]
  have hgx1 : groupMean g x 1 = 1 := by
    rw [groupMean_apply, hf1]; norm_num [x]
  have hgy0 : groupMean g y 0 = 1 := by
    rw [groupMean_apply, hf0]; norm_num [y]
  have hgy1 : groupMean g y 1 = 11 := by
    rw [groupMean_apply, hf1]; norm_num [y]
  have hdx_val : ∀ i : Fin 4, withinGroupDemean g x i = (![-1, 1, -1, 1] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i <;> dsimp only
    · rw [withinGroupDemean_apply, show g ⟨0, by decide⟩ = 0 from rfl, hgx0]; norm_num [x]
    · rw [withinGroupDemean_apply, show g ⟨1, by decide⟩ = 0 from rfl, hgx0]; norm_num [x]
    · rw [withinGroupDemean_apply, show g ⟨2, by decide⟩ = 1 from rfl, hgx1]; norm_num [x]
    · rw [withinGroupDemean_apply, show g ⟨3, by decide⟩ = 1 from rfl, hgx1]; norm_num [x]
  have hdy_val : ∀ i : Fin 4, withinGroupDemean g y i = (![-1, 1, -1, 1] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i <;> dsimp only
    · rw [withinGroupDemean_apply, show g ⟨0, by decide⟩ = 0 from rfl, hgy0]; norm_num [y]
    · rw [withinGroupDemean_apply, show g ⟨1, by decide⟩ = 0 from rfl, hgy0]; norm_num [y]
    · rw [withinGroupDemean_apply, show g ⟨2, by decide⟩ = 1 from rfl, hgy1]; norm_num [y]
    · rw [withinGroupDemean_apply, show g ⟨3, by decide⟩ = 1 from rfl, hgy1]; norm_num [y]
  have hdx_sq : ∑ i : Fin 4, withinGroupDemean g x i ^ 2 = 4 := by
    simp_rw [hdx_val]; rw [Fin.sum_univ_four]; norm_num
  have hdx_dy : ∑ i : Fin 4, withinGroupDemean g x i * withinGroupDemean g y i = 4 := by
    simp_rw [hdx_val, hdy_val]; rw [Fin.sum_univ_four]; norm_num
  have hfe_slope : fixedEffectsSlope g x y = 1 := by
    rw [fixedEffectsSlope_eq_sum_div, hdx_dy, hdx_sq]; norm_num
  have hfe_rss : fixedEffectsRSS g x y = 0 := by
    rw [fixedEffectsRSS_def, Fin.sum_univ_four]
    simp only [fixedEffectsResidual_apply, fixedEffectsFitted_apply, fixedEffectsIntercept_apply,
      hfe_slope, show g 0 = 0 from rfl, show g 1 = 0 from rfl, show g 2 = 1 from rfl,
      show g 3 = 1 from rfl, hgx0, hgx1, hgy0, hgy1]
    norm_num [x, y]
  have hxm : sampleMean x = 1 := by
    rw [sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]; norm_num [x]
  have hym : sampleMean y = 6 := by
    rw [sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]; norm_num [y]
  have htss : olsTSS y = 104 := by
    rw [olsTSS_def, hym, Fin.sum_univ_four]; norm_num [y]
  have hxv : sampleVariance x = 1 := by
    rw [sampleVariance_def, sampleCentralMoment_def, hxm, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [x]
  have hcov : sampleCovariance x y = 1 := by
    rw [sampleCovariance_def, hxm, hym, Fin.sum_univ_four, Fintype.card_fin]; norm_num [x, y]
  have hsl : olsSlope x y = 1 := by rw [olsSlope_def, hcov, hxv]; norm_num
  have hint : olsIntercept x y = 5 := by rw [olsIntercept_def, hym, hxm, hsl]; norm_num
  have hrss : olsRSS x y = 100 := by
    rw [olsRSS_def, Fin.sum_univ_four]
    simp only [olsResidual_apply, olsFitted_apply, olsPredict_apply, hint, hsl]
    norm_num [x, y]
  refine ⟨g, x, y, by linarith, by linarith, ?_⟩
  rw [olsR2_def, fixedEffectsR2_def, hrss, hfe_rss, htss]
  norm_num

end SimpleOLSWitnesses

end ProbabilityTheory
