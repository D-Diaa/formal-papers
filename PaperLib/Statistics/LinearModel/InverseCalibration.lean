module

public import PaperLib.Statistics.LinearModel.SimpleOLS

/-!
# Adjusted Coefficient of Determination and Fieller Inverse Calibration

Degrees-of-freedom adjusted coefficient of determination ($\bar{R}^2$), OLS zero-prediction
calibration point, mean-response prediction variance, and Fieller's exact inverse-calibration
confidence sets over arbitrary finite index types `[Fintype ι]`, extending
`PaperLib.Statistics.LinearModel.SimpleOLS` in `ProbabilityTheory`.

Under totalized real division (`a / 0 = 0`) and square root (`√x = 0` for `x ≤ 0`), all definitions
remain everywhere well-typed, while every monotonicity, variance nonnegativity, quadratic
decomposition, and Fieller confidence-set equivalence carries explicit non-degeneracy hypotheses
(`p + 1 < n`, `2 < Fintype.card ι`, `0 < sampleVariance x`, `olsSlope x y ≠ 0`, `0 ≤ t`, and
`fiellerG x y t < 1` or `1 < fiellerG x y t`).

## Main declarations

- `ProbabilityTheory.adjustedR2`, `ProbabilityTheory.olsAdjustedR2`: degrees-of-freedom adjusted
  coefficient of determination, with antitone monotonicity in predictor count `p`
  (`ProbabilityTheory.adjustedR2_le_of_le`, `ProbabilityTheory.adjustedR2_lt_of_lt`,
  `ProbabilityTheory.olsAdjustedR2_le_of_le`), dominance `ProbabilityTheory.olsAdjustedR2_le_olsR2`,
  affine predictor invariance (`ProbabilityTheory.olsAdjustedR2_affine_predictor`), and the
  unbiased-variance ratio identity (`ProbabilityTheory.olsAdjustedR2_one_eq_sub_div`).
- `ProbabilityTheory.olsZeroPredict`: OLS zero-prediction point $\hat{x}_0 = -\hat{\beta}_0 /
  \hat{\beta}_1$, with exact root equivalence `ProbabilityTheory.olsPredict_eq_zero_iff`,
  centered linear factorization `ProbabilityTheory.olsPredict_eq_olsSlope_mul_sub_olsZeroPredict`,
  and affine predictor equivariance `ProbabilityTheory.olsZeroPredict_affine_predictor`.
- `ProbabilityTheory.olsMeanPredVar`: mean-response prediction variance
  $s^2 (|\iota|^{-1} + (z - \bar{x})^2 / (|\iota| \cdot \mathrm{Var}_n(x)))$, with nonnegativity
  (`ProbabilityTheory.olsMeanPredVar_nonneg`), affine predictor invariance
  (`ProbabilityTheory.olsMeanPredVar_affine_predictor`), and exact relation to
  `ProbabilityTheory.olsPredSE`
  (`ProbabilityTheory.olsPredSE_sq_eq_olsResidualVar_add_olsMeanPredVar`).
- `ProbabilityTheory.fiellerG`, `ProbabilityTheory.fiellerRadicand`,
  `ProbabilityTheory.fiellerCenter`, `ProbabilityTheory.fiellerHalfWidth`: Fieller's slope
  significance ratio $g$, leverage radicand, interval center, and half-width, with exact
  affine predictor invariance/equivariance.
- `ProbabilityTheory.fieller_quadratic_decomp`,
  `ProbabilityTheory.abs_olsPredict_le_iff_sq_sub_nonpos`,
  `ProbabilityTheory.fieller_bounded_iff`, `ProbabilityTheory.fieller_unbounded_iff`,
  `ProbabilityTheory.fieller_univ_of_radicand_nonpos`,
  `ProbabilityTheory.fiellerHalfWidth_pos_of_one_lt_fiellerG`: exact Fieller quadratic
  decomposition and complete characterization of the inverse-calibration confidence set across the
  bounded (`g < 1`), proper unbounded exterior (`1 < g`, positive radicand), and entire-line
  (`1 < g`, nonpositive radicand) regimes.
- `ProbabilityTheory.fiellerCenter_of_sampleMean_eq_zero`,
  `ProbabilityTheory.fiellerRadicand_of_sampleMean_eq_zero`,
  `ProbabilityTheory.fiellerHalfWidth_of_sampleMean_eq_zero`,
  `ProbabilityTheory.fieller_bounded_iff_of_sampleMean_eq_zero`: centered predictor
  (`sampleMean x = 0`) specializations.
- `ProbabilityTheory.olsAdjustedR2_fin_four_witness`,
  `ProbabilityTheory.fieller_fin_three_bounded_witness`,
  `ProbabilityTheory.fieller_fin_three_unbounded_witness`,
  `ProbabilityTheory.fieller_fin_three_univ_witness`: concrete `[Nontrivial]` witnesses.
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### Adjusted Coefficient of Determination -/

section AdjustedR2

/-- Degrees-of-freedom adjusted coefficient of determination
$\bar{R}^2(n, p, R^2) = 1 - (1 - R^2) \frac{n - 1}{n - p - 1}$ for sample size `n`, predictor count
`p`, and unadjusted coefficient of determination `r2`. -/
noncomputable def adjustedR2 (n p : ℕ) (r2 : ℝ) : ℝ :=
  1 - (1 - r2) * (((n : ℝ) - 1) / ((n : ℝ) - (p : ℝ) - 1))

lemma adjustedR2_def (n p : ℕ) (r2 : ℝ) :
    adjustedR2 n p r2 = 1 - (1 - r2) * (((n : ℝ) - 1) / ((n : ℝ) - (p : ℝ) - 1)) := rfl

@[simp, grind =]
lemma adjustedR2_one_right (n p : ℕ) : adjustedR2 n p 1 = 1 := by
  simp [adjustedR2_def]

/-- With zero predictors (`p = 0`) and sample size `1 < n`, `adjustedR2` reduces to `r2`. -/
theorem adjustedR2_zero {n : ℕ} (hn : 1 < n) (r2 : ℝ) : adjustedR2 n 0 r2 = r2 := by
  have h1 : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [adjustedR2_def]
  simp only [Nat.cast_zero, sub_zero, div_self h1, mul_one]
  ring

/-- Adjusted $R^2$ is antitone in the predictor count `p` whenever `p₂ + 1 < n` and `r2 ≤ 1`. -/
theorem adjustedR2_le_of_le {n p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) (hn : p₂ + 1 < n) {r2 : ℝ}
    (hr2 : r2 ≤ 1) :
    adjustedR2 n p₂ r2 ≤ adjustedR2 n p₁ r2 := by
  have hp' : (p₁ : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp
  have hn' : (p₂ : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hn
  have hden2 : (0 : ℝ) < (n : ℝ) - (p₂ : ℝ) - 1 := by linarith
  have hden_le : (n : ℝ) - (p₂ : ℝ) - 1 ≤ (n : ℝ) - (p₁ : ℝ) - 1 := by linarith
  have hnum_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (0 : ℝ) ≤ (p₂ : ℝ) := Nat.cast_nonneg p₂
    linarith
  have hratio : ((n : ℝ) - 1) / ((n : ℝ) - (p₁ : ℝ) - 1) ≤
      ((n : ℝ) - 1) / ((n : ℝ) - (p₂ : ℝ) - 1) :=
    div_le_div_of_nonneg_left hnum_nonneg hden2 hden_le
  have hmul : (1 - r2) * (((n : ℝ) - 1) / ((n : ℝ) - (p₁ : ℝ) - 1)) ≤
      (1 - r2) * (((n : ℝ) - 1) / ((n : ℝ) - (p₂ : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hratio (sub_nonneg.mpr hr2)
  rw [adjustedR2_def, adjustedR2_def]
  linarith

/-- Adjusted $R^2$ is strictly antitone in the predictor count `p` whenever `p₁ < p₂`, `p₂ + 1 < n`,
and `r2 < 1`. -/
theorem adjustedR2_lt_of_lt {n p₁ p₂ : ℕ} (hp : p₁ < p₂) (hn : p₂ + 1 < n) {r2 : ℝ}
    (hr2 : r2 < 1) :
    adjustedR2 n p₂ r2 < adjustedR2 n p₁ r2 := by
  have hp' : (p₁ : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp
  have hn' : (p₂ : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hn
  have hden2 : (0 : ℝ) < (n : ℝ) - (p₂ : ℝ) - 1 := by linarith
  have hden_lt : (n : ℝ) - (p₂ : ℝ) - 1 < (n : ℝ) - (p₁ : ℝ) - 1 := by linarith
  have hnum_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (0 : ℝ) ≤ (p₂ : ℝ) := Nat.cast_nonneg p₂
    linarith
  have hratio : ((n : ℝ) - 1) / ((n : ℝ) - (p₁ : ℝ) - 1) <
      ((n : ℝ) - 1) / ((n : ℝ) - (p₂ : ℝ) - 1) :=
    div_lt_div_of_pos_left hnum_pos hden2 hden_lt
  have hmul : (1 - r2) * (((n : ℝ) - 1) / ((n : ℝ) - (p₁ : ℝ) - 1)) <
      (1 - r2) * (((n : ℝ) - 1) / ((n : ℝ) - (p₂ : ℝ) - 1)) :=
    mul_lt_mul_of_pos_left hratio (sub_pos.mpr hr2)
  rw [adjustedR2_def, adjustedR2_def]
  linarith

/-- Whenever `p + 1 < n` and `r2 ≤ 1`, adjusted $R^2$ cannot exceed `r2`. -/
theorem adjustedR2_le {n p : ℕ} (hn : p + 1 < n) {r2 : ℝ} (hr2 : r2 ≤ 1) :
    adjustedR2 n p r2 ≤ r2 := by
  have h1 : 1 < n := lt_of_le_of_lt (Nat.le_add_left 1 p) hn
  calc
    adjustedR2 n p r2 ≤ adjustedR2 n 0 r2 := adjustedR2_le_of_le (Nat.zero_le p) hn hr2
    _ = r2 := adjustedR2_zero h1 r2

/-- Whenever `p + 1 < n` and `r2 ≤ 1`, adjusted $R^2$ is at most `1`. -/
theorem adjustedR2_le_one {n p : ℕ} (hn : p + 1 < n) {r2 : ℝ} (hr2 : r2 ≤ 1) :
    adjustedR2 n p r2 ≤ 1 :=
  (adjustedR2_le hn hr2).trans hr2

variable {ι : Type*} [Fintype ι]

/-- Simple-OLS adjusted coefficient of determination with `p` predictors over finite index type
`ι`. -/
noncomputable def olsAdjustedR2 (x y : ι → ℝ) (p : ℕ) : ℝ :=
  adjustedR2 (Fintype.card ι) p (olsR2 x y)

lemma olsAdjustedR2_def (x y : ι → ℝ) (p : ℕ) :
    olsAdjustedR2 x y p = adjustedR2 (Fintype.card ι) p (olsR2 x y) := rfl

/-- Simple-OLS adjusted $R^2$ cannot exceed unadjusted `olsR2` whenever `p + 1 < Fintype.card ι`.
-/
theorem olsAdjustedR2_le_olsR2 {p : ℕ} (hcard : p + 1 < Fintype.card ι) (x y : ι → ℝ) :
    olsAdjustedR2 x y p ≤ olsR2 x y :=
  adjustedR2_le hcard (olsR2_le_one x y)

/-- Simple-OLS adjusted $R^2$ is antitone in the predictor count `p` whenever
`p₂ + 1 < Fintype.card ι`. -/
theorem olsAdjustedR2_le_of_le {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) (hcard : p₂ + 1 < Fintype.card ι)
    (x y : ι → ℝ) :
    olsAdjustedR2 x y p₂ ≤ olsAdjustedR2 x y p₁ :=
  adjustedR2_le_of_le hp hcard (olsR2_le_one x y)

/-- Affine predictor-rescaling invariance of `olsAdjustedR2`. -/
theorem olsAdjustedR2_affine_predictor {c : ℝ} (hc : c ≠ 0) (d : ℝ) (x y : ι → ℝ) (p : ℕ) :
    olsAdjustedR2 (fun i ↦ c * x i + d) y p = olsAdjustedR2 x y p := by
  rw [olsAdjustedR2_def, olsAdjustedR2_def, olsR2_affine_predictor hc d x y]

/-- For simple linear regression (`p = 1`) with `2 < Fintype.card ι` and `0 < olsTSS y`, adjusted
$R^2$ equals $1 - s^2 / (\mathrm{TSS}(y) / (|\iota| - 1))$. -/
theorem olsAdjustedR2_one_eq_sub_div (hcard : 2 < Fintype.card ι) {x y : ι → ℝ}
    (htss : 0 < olsTSS y) :
    olsAdjustedR2 x y 1 = 1 - olsResidualVar x y / (olsTSS y / ((Fintype.card ι : ℝ) - 1)) := by
  have hn : (2 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have h1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (Fintype.card ι : ℝ) - 2 ≠ 0 := by linarith
  have htss' : olsTSS y ≠ 0 := htss.ne'
  rw [olsAdjustedR2_def, adjustedR2_def, olsR2_def, olsResidualVar_def]
  simp only [Nat.cast_one]
  have hsub : (Fintype.card ι : ℝ) - 1 - 1 = (Fintype.card ι : ℝ) - 2 := by ring
  rw [hsub]
  field_simp
  ring

end AdjustedR2

/-! ### Zero-Prediction Point and Mean-Response Prediction Variance -/

section ZeroPredictAndMeanPredVar

variable {ι : Type*} [Fintype ι]

/-- Simple OLS zero-prediction calibration point $\hat{x}_0 = -\hat{\beta}_0 / \hat{\beta}_1$
where the fitted regression line crosses zero. -/
noncomputable def olsZeroPredict (x y : ι → ℝ) : ℝ :=
  -olsIntercept x y / olsSlope x y

lemma olsZeroPredict_def (x y : ι → ℝ) :
    olsZeroPredict x y = -olsIntercept x y / olsSlope x y := rfl

/-- When `olsSlope x y ≠ 0`, the OLS prediction `olsPredict x y z` vanishes if and only if
`z = olsZeroPredict x y`. -/
theorem olsPredict_eq_zero_iff {x y : ι → ℝ} (hβ : olsSlope x y ≠ 0) (z : ℝ) :
    olsPredict x y z = 0 ↔ z = olsZeroPredict x y := by
  rw [olsPredict_apply, olsZeroPredict_def]
  constructor
  · intro h
    have hmul : olsSlope x y * z = -olsIntercept x y := by linarith
    exact (eq_div_iff_mul_eq hβ).mpr (by linarith)
  · rintro rfl
    rw [mul_div_cancel₀ _ hβ, add_neg_cancel]

/-- When `olsSlope x y ≠ 0`, evaluating `olsPredict` at `olsZeroPredict` yields zero. -/
theorem olsPredict_olsZeroPredict {x y : ι → ℝ} (hβ : olsSlope x y ≠ 0) :
    olsPredict x y (olsZeroPredict x y) = 0 :=
  (olsPredict_eq_zero_iff hβ _).mpr rfl

/-- Linear factorization $\hat{y}(z) = \hat{\beta}_1 (z - \hat{x}_0)$ whenever
`olsSlope x y ≠ 0`. -/
theorem olsPredict_eq_olsSlope_mul_sub_olsZeroPredict {x y : ι → ℝ} (hβ : olsSlope x y ≠ 0)
    (z : ℝ) :
    olsPredict x y z = olsSlope x y * (z - olsZeroPredict x y) := by
  rw [olsPredict_apply, olsZeroPredict_def]
  field_simp
  ring

/-- Affine predictor-rescaling equivariance of `olsZeroPredict` when `olsSlope x y ≠ 0`. -/
theorem olsZeroPredict_affine_predictor {c : ℝ} (hc : c ≠ 0) (d : ℝ)
    {x y : ι → ℝ} (hβ : olsSlope x y ≠ 0) :
    olsZeroPredict (fun i ↦ c * x i + d) y = c * olsZeroPredict x y + d := by
  have hβ' : olsSlope (fun i ↦ c * x i + d) y ≠ 0 := by
    rw [olsSlope_affine_predictor hc]
    exact div_ne_zero hβ hc
  have hzero : olsPredict (fun i ↦ c * x i + d) y (c * olsZeroPredict x y + d) = 0 := by
    rw [olsPredict_affine_predictor hc d x y, olsPredict_olsZeroPredict hβ]
  exact ((olsPredict_eq_zero_iff hβ' _).mp hzero).symm

/-- Variance estimate of the OLS mean-response prediction $\hat{y}(z)$ at query predictor `z`:
$s^2 (|\iota|^{-1} + (z - \bar{x})^2 / (|\iota| \cdot \mathrm{Var}_n(x)))$. -/
noncomputable def olsMeanPredVar (x y : ι → ℝ) (z : ℝ) : ℝ :=
  olsResidualVar x y *
    (1 / (Fintype.card ι : ℝ) +
      (z - sampleMean x) ^ 2 / ((Fintype.card ι : ℝ) * sampleVariance x))

lemma olsMeanPredVar_def (x y : ι → ℝ) :
    olsMeanPredVar x y = fun z ↦
      olsResidualVar x y *
        (1 / (Fintype.card ι : ℝ) +
          (z - sampleMean x) ^ 2 / ((Fintype.card ι : ℝ) * sampleVariance x)) := rfl

@[simp, grind =]
lemma olsMeanPredVar_apply (x y : ι → ℝ) (z : ℝ) :
    olsMeanPredVar x y z =
      olsResidualVar x y *
        (1 / (Fintype.card ι : ℝ) +
          (z - sampleMean x) ^ 2 / ((Fintype.card ι : ℝ) * sampleVariance x)) := rfl

/-- Nonnegativity of `olsMeanPredVar` whenever `2 < Fintype.card ι`. -/
theorem olsMeanPredVar_nonneg (hcard : 2 < Fintype.card ι) (x y : ι → ℝ) (z : ℝ) :
    0 ≤ olsMeanPredVar x y z := by
  rw [olsMeanPredVar_apply]
  refine mul_nonneg (olsResidualVar_nonneg hcard x y) ?_
  refine add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) ?_
  exact div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sampleVariance_nonneg x))

/-- Affine predictor-rescaling invariance of `olsMeanPredVar`: evaluating at `c * z + d` under
predictor `c * x + d` leaves the mean-response prediction variance unchanged. -/
theorem olsMeanPredVar_affine_predictor {c : ℝ} (hc : c ≠ 0) (d : ℝ) (x y : ι → ℝ) (z : ℝ) :
    olsMeanPredVar (fun i ↦ c * x i + d) y (c * z + d) = olsMeanPredVar x y z := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [olsMeanPredVar_apply, olsResidualVar_def, olsRSS_def]
  · rw [olsMeanPredVar_apply, olsMeanPredVar_apply, olsResidualVar_affine_predictor hc,
      sampleMean_add_const, sampleMean_const_mul, sampleVariance_add_const,
      sampleVariance_const_mul]
    congr 2
    have hnum : (c * z + d - (c * sampleMean x + d)) ^ 2 = c ^ 2 * (z - sampleMean x) ^ 2 := by
      ring
    have hden : (Fintype.card ι : ℝ) * (c ^ 2 * sampleVariance x) =
        c ^ 2 * ((Fintype.card ι : ℝ) * sampleVariance x) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Decomposition of squared future-observation prediction standard error into residual variance
plus mean-response prediction variance whenever `2 < Fintype.card ι`. -/
theorem olsPredSE_sq_eq_olsResidualVar_add_olsMeanPredVar (hcard : 2 < Fintype.card ι)
    (x y : ι → ℝ) (z : ℝ) :
    olsPredSE x y z ^ 2 = olsResidualVar x y + olsMeanPredVar x y z := by
  rw [olsPredSE_apply, olsMeanPredVar_apply]
  have hrad : 0 ≤ olsResidualVar x y *
      (1 + 1 / (Fintype.card ι : ℝ) +
        (z - sampleMean x) ^ 2 / ((Fintype.card ι : ℝ) * sampleVariance x)) := by
    refine mul_nonneg (olsResidualVar_nonneg hcard x y) ?_
    refine add_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one (Nat.cast_nonneg _))) ?_
    exact div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sampleVariance_nonneg x))
  rw [Real.sq_sqrt hrad]
  ring

end ZeroPredictAndMeanPredVar

/-! ### Fieller Inverse-Calibration Confidence Sets -/

section FiellerInverseCalibration

variable {ι : Type*} [Fintype ι]

/-- Fieller's slope significance ratio
$g(x, y, t) = t^2 s^2 / (\hat{\beta}_1^2 \cdot |\iota| \cdot \mathrm{Var}_n(x))$.
Bounded calibration intervals arise when $g < 1$, and unbounded sets arise when $g > 1$. -/
noncomputable def fiellerG (x y : ι → ℝ) (t : ℝ) : ℝ :=
  t ^ 2 * olsResidualVar x y /
    (olsSlope x y ^ 2 * ((Fintype.card ι : ℝ) * sampleVariance x))

lemma fiellerG_def (x y : ι → ℝ) (t : ℝ) :
    fiellerG x y t =
      t ^ 2 * olsResidualVar x y /
        (olsSlope x y ^ 2 * ((Fintype.card ι : ℝ) * sampleVariance x)) := rfl

/-- Nonnegativity of `fiellerG` whenever `2 < Fintype.card ι`. -/
theorem fiellerG_nonneg (hcard : 2 < Fintype.card ι) (x y : ι → ℝ) (t : ℝ) :
    0 ≤ fiellerG x y t := by
  rw [fiellerG_def]
  exact div_nonneg (mul_nonneg (sq_nonneg t) (olsResidualVar_nonneg hcard x y))
    (mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sampleVariance_nonneg x)))

/-- Affine predictor-rescaling invariance of `fiellerG`. -/
theorem fiellerG_affine_predictor {c : ℝ} (hc : c ≠ 0) (d : ℝ) (x y : ι → ℝ) (t : ℝ) :
    fiellerG (fun i ↦ c * x i + d) y t = fiellerG x y t := by
  rw [fiellerG_def, fiellerG_def, olsResidualVar_affine_predictor hc, olsSlope_affine_predictor hc,
    sampleVariance_add_const, sampleVariance_const_mul]
  congr 1
  field_simp

/-- Dimensionless Fieller leverage radicand
$R(x, y, t) = (1 - g) / |\iota| + (\hat{x}_0 - \bar{x})^2 / (|\iota| \cdot \mathrm{Var}_n(x))$. -/
noncomputable def fiellerRadicand (x y : ι → ℝ) (t : ℝ) : ℝ :=
  (1 - fiellerG x y t) / (Fintype.card ι : ℝ) +
    (olsZeroPredict x y - sampleMean x) ^ 2 / ((Fintype.card ι : ℝ) * sampleVariance x)

lemma fiellerRadicand_def (x y : ι → ℝ) (t : ℝ) :
    fiellerRadicand x y t =
      (1 - fiellerG x y t) / (Fintype.card ι : ℝ) +
        (olsZeroPredict x y - sampleMean x) ^ 2 / ((Fintype.card ι : ℝ) * sampleVariance x) := rfl

/-- Strict positivity of `fiellerRadicand` whenever `0 < sampleVariance x` and `fiellerG x y t < 1`.
-/
theorem fiellerRadicand_pos {x y : ι → ℝ} (hx : 0 < sampleVariance x) {t : ℝ}
    (hg : fiellerG x y t < 1) :
    0 < fiellerRadicand x y t := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [fiellerRadicand_def]
  exact add_pos_of_pos_of_nonneg (div_pos (sub_pos.mpr hg) hn)
    (div_nonneg (sq_nonneg _) (mul_pos hn hx).le)

/-- Affine predictor-rescaling invariance of `fiellerRadicand` on nonempty finite index types when
`olsSlope x y ≠ 0`. -/
theorem fiellerRadicand_affine_predictor [Nonempty ι] {c : ℝ} (hc : c ≠ 0) (d : ℝ)
    {x y : ι → ℝ} (hβ : olsSlope x y ≠ 0) (t : ℝ) :
    fiellerRadicand (fun i ↦ c * x i + d) y t = fiellerRadicand x y t := by
  rw [fiellerRadicand_def, fiellerRadicand_def, fiellerG_affine_predictor hc,
    olsZeroPredict_affine_predictor hc d hβ, sampleMean_add_const, sampleMean_const_mul,
    sampleVariance_add_const, sampleVariance_const_mul]
  congr 1
  have hnum : (c * olsZeroPredict x y + d - (c * sampleMean x + d)) ^ 2 =
      c ^ 2 * (olsZeroPredict x y - sampleMean x) ^ 2 := by ring
  have hden : (Fintype.card ι : ℝ) * (c ^ 2 * sampleVariance x) =
      c ^ 2 * ((Fintype.card ι : ℝ) * sampleVariance x) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Center of Fieller's inverse-calibration confidence set:
$c(x, y, t) = \bar{x} + (\hat{x}_0 - \bar{x}) / (1 - g)$. -/
noncomputable def fiellerCenter (x y : ι → ℝ) (t : ℝ) : ℝ :=
  sampleMean x + (olsZeroPredict x y - sampleMean x) / (1 - fiellerG x y t)

lemma fiellerCenter_def (x y : ι → ℝ) (t : ℝ) :
    fiellerCenter x y t =
      sampleMean x + (olsZeroPredict x y - sampleMean x) / (1 - fiellerG x y t) := rfl

/-- Affine predictor-rescaling equivariance of `fiellerCenter` on nonempty finite index types when
`olsSlope x y ≠ 0`. -/
theorem fiellerCenter_affine_predictor [Nonempty ι] {c : ℝ} (hc : c ≠ 0) (d : ℝ)
    {x y : ι → ℝ} (hβ : olsSlope x y ≠ 0) (t : ℝ) :
    fiellerCenter (fun i ↦ c * x i + d) y t = c * fiellerCenter x y t + d := by
  rw [fiellerCenter_def, fiellerCenter_def, fiellerG_affine_predictor hc,
    olsZeroPredict_affine_predictor hc d hβ, sampleMean_add_const, sampleMean_const_mul]
  ring

/-- Nonnegative half-width of Fieller's inverse-calibration confidence set:
$h(x, y, t) = t \sqrt{s^2} \sqrt{R(x, y, t)} / (|\hat{\beta}_1| \cdot |1 - g|)$. -/
noncomputable def fiellerHalfWidth (x y : ι → ℝ) (t : ℝ) : ℝ :=
  t * √(olsResidualVar x y) * √(fiellerRadicand x y t) /
    (|olsSlope x y| * |1 - fiellerG x y t|)

lemma fiellerHalfWidth_def (x y : ι → ℝ) (t : ℝ) :
    fiellerHalfWidth x y t =
      t * √(olsResidualVar x y) * √(fiellerRadicand x y t) /
        (|olsSlope x y| * |1 - fiellerG x y t|) := rfl

/-- Nonnegativity of `fiellerHalfWidth` whenever `0 ≤ t`. -/
theorem fiellerHalfWidth_nonneg (x y : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ fiellerHalfWidth x y t := by
  rw [fiellerHalfWidth_def]
  exact div_nonneg (mul_nonneg (mul_nonneg ht (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Exact squared half-width identity whenever `2 < Fintype.card ι` and `0 ≤ fiellerRadicand x y t`.
-/
theorem fiellerHalfWidth_sq (hcard : 2 < Fintype.card ι) {x y : ι → ℝ} {t : ℝ}
    (hR : 0 ≤ fiellerRadicand x y t) :
    fiellerHalfWidth x y t ^ 2 =
      t ^ 2 * olsResidualVar x y * fiellerRadicand x y t /
        (olsSlope x y ^ 2 * (1 - fiellerG x y t) ^ 2) := by
  rw [fiellerHalfWidth_def, div_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (olsResidualVar_nonneg hcard x y), Real.sq_sqrt hR, sq_abs, sq_abs]

/-- Affine predictor-rescaling equivariance of `fiellerHalfWidth` on nonempty finite index types
when `olsSlope x y ≠ 0`. -/
theorem fiellerHalfWidth_affine_predictor [Nonempty ι] {c : ℝ} (hc : c ≠ 0) (d : ℝ)
    {x y : ι → ℝ} (hβ : olsSlope x y ≠ 0) (t : ℝ) :
    fiellerHalfWidth (fun i ↦ c * x i + d) y t = |c| * fiellerHalfWidth x y t := by
  rw [fiellerHalfWidth_def, fiellerHalfWidth_def, olsResidualVar_affine_predictor hc,
    fiellerRadicand_affine_predictor hc d hβ, olsSlope_affine_predictor hc,
    fiellerG_affine_predictor hc, abs_div]
  have habsc : |c| ≠ 0 := abs_ne_zero.mpr hc
  field_simp

/-- Exact completed-square quadratic decomposition of the Fieller discriminant function
$\hat{y}(z)^2 - t^2 \widehat{\mathrm{Var}}(\hat{y}(z))$ whenever `0 < sampleVariance x`,
`olsSlope x y ≠ 0`, and `fiellerG x y t ≠ 1`. -/
theorem fieller_quadratic_decomp {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hβ : olsSlope x y ≠ 0) {t : ℝ} (hg : fiellerG x y t ≠ 1) (z : ℝ) :
    olsPredict x y z ^ 2 - t ^ 2 * olsMeanPredVar x y z =
      olsSlope x y ^ 2 * (1 - fiellerG x y t) * (z - fiellerCenter x y t) ^ 2 -
        t ^ 2 * olsResidualVar x y * fiellerRadicand x y t / (1 - fiellerG x y t) := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hvx : sampleVariance x ≠ 0 := hx.ne'
  have h1g : 1 - fiellerG x y t ≠ 0 := sub_ne_zero.mpr hg.symm
  have hg_mul : t ^ 2 * olsResidualVar x y =
      olsSlope x y ^ 2 * ((Fintype.card ι : ℝ) * sampleVariance x) * fiellerG x y t := by
    rw [fiellerG_def]
    have hden : olsSlope x y ^ 2 * ((Fintype.card ι : ℝ) * sampleVariance x) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hβ) (mul_ne_zero hn hvx)
    exact (mul_div_cancel₀ _ hden).symm
  rw [olsPredict_eq_olsSlope_mul_sub_olsZeroPredict hβ z, olsMeanPredVar_apply,
    fiellerCenter_def, fiellerRadicand_def, ← mul_assoc (t ^ 2), hg_mul]
  field_simp
  ring

/-- Squaring equivalence between the Fieller confidence-band inequality and nonpositivity of the
Fieller quadratic whenever `2 < Fintype.card ι` and `0 ≤ t`. -/
theorem abs_olsPredict_le_iff_sq_sub_nonpos (hcard : 2 < Fintype.card ι) (x y : ι → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    |olsPredict x y z| ≤ t * √(olsMeanPredVar x y z) ↔
      olsPredict x y z ^ 2 - t ^ 2 * olsMeanPredVar x y z ≤ 0 := by
  have hv : 0 ≤ olsMeanPredVar x y z := olsMeanPredVar_nonneg hcard x y z
  have hrhs : 0 ≤ t * √(olsMeanPredVar x y z) := mul_nonneg ht (Real.sqrt_nonneg _)
  have hsq : |olsPredict x y z| ≤ t * √(olsMeanPredVar x y z) ↔
      |olsPredict x y z| ^ 2 ≤ (t * √(olsMeanPredVar x y z)) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) hrhs).symm
  rw [hsq, sq_abs, mul_pow, Real.sq_sqrt hv, sub_nonpos]

/-- Bounded Fieller inverse-calibration interval theorem: whenever `2 < Fintype.card ι`,
`0 < sampleVariance x`, `olsSlope x y ≠ 0`, `0 ≤ t`, and `fiellerG x y t < 1`, the set of
predictor values `z` whose OLS prediction lies within `t` mean-response standard errors of zero is
precisely the closed interval `[fiellerCenter x y t - fiellerHalfWidth x y t,
fiellerCenter x y t + fiellerHalfWidth x y t]`. -/
theorem fieller_bounded_iff (hcard : 2 < Fintype.card ι) {x y : ι → ℝ}
    (hx : 0 < sampleVariance x) (hβ : olsSlope x y ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (hg : fiellerG x y t < 1) (z : ℝ) :
    |olsPredict x y z| ≤ t * √(olsMeanPredVar x y z) ↔
      z ∈ Set.Icc (fiellerCenter x y t - fiellerHalfWidth x y t)
        (fiellerCenter x y t + fiellerHalfWidth x y t) := by
  have h1g : 0 < 1 - fiellerG x y t := sub_pos.mpr hg
  have hR : 0 ≤ fiellerRadicand x y t := (fiellerRadicand_pos hx hg).le
  have ha : 0 < olsSlope x y ^ 2 * (1 - fiellerG x y t) := mul_pos (sq_pos_of_ne_zero hβ) h1g
  have hhw : 0 ≤ fiellerHalfWidth x y t := fiellerHalfWidth_nonneg x y ht
  rw [abs_olsPredict_le_iff_sq_sub_nonpos hcard x y ht z,
    fieller_quadratic_decomp hx hβ hg.ne z, sub_nonpos]
  have hdiv : olsSlope x y ^ 2 * (1 - fiellerG x y t) * (z - fiellerCenter x y t) ^ 2 ≤
      t ^ 2 * olsResidualVar x y * fiellerRadicand x y t / (1 - fiellerG x y t) ↔
      (z - fiellerCenter x y t) ^ 2 ≤ fiellerHalfWidth x y t ^ 2 := by
    rw [fiellerHalfWidth_sq hcard hR]
    have hrew : t ^ 2 * olsResidualVar x y * fiellerRadicand x y t /
        (olsSlope x y ^ 2 * (1 - fiellerG x y t) ^ 2) =
        (t ^ 2 * olsResidualVar x y * fiellerRadicand x y t / (1 - fiellerG x y t)) /
          (olsSlope x y ^ 2 * (1 - fiellerG x y t)) := by
      have h1g' : 1 - fiellerG x y t ≠ 0 := h1g.ne'
      field_simp
    rw [hrew, le_div_iff₀' ha]
  rw [hdiv, ← sq_abs (z - fiellerCenter x y t), sq_le_sq₀ (abs_nonneg _) hhw, abs_sub_le_iff,
    Set.mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Entire-line Fieller regime: whenever `2 < Fintype.card ι`, `0 < sampleVariance x`,
`olsSlope x y ≠ 0`, `0 ≤ t`, `1 < fiellerG x y t`, and `fiellerRadicand x y t ≤ 0`, every real `z`
satisfies the Fieller inverse-calibration inequality. -/
theorem fieller_univ_of_radicand_nonpos (hcard : 2 < Fintype.card ι) {x y : ι → ℝ}
    (hx : 0 < sampleVariance x) (hβ : olsSlope x y ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (hg : 1 < fiellerG x y t) (hR : fiellerRadicand x y t ≤ 0) (z : ℝ) :
    |olsPredict x y z| ≤ t * √(olsMeanPredVar x y z) := by
  have h1g : 1 - fiellerG x y t < 0 := sub_neg.mpr hg
  rw [abs_olsPredict_le_iff_sq_sub_nonpos hcard x y ht z,
    fieller_quadratic_decomp hx hβ hg.ne' z]
  have hterm1 : olsSlope x y ^ 2 * (1 - fiellerG x y t) * (z - fiellerCenter x y t) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h1g.le) (sq_nonneg _)
  have hnum : t ^ 2 * olsResidualVar x y * fiellerRadicand x y t ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sq_nonneg t) (olsResidualVar_nonneg hcard x y)) hR
  have hterm2 : 0 ≤ t ^ 2 * olsResidualVar x y * fiellerRadicand x y t / (1 - fiellerG x y t) :=
    div_nonneg_of_nonpos hnum h1g.le
  linarith

/-- Strict positivity of `fiellerHalfWidth` in the proper unbounded exterior regime (`1 < fiellerG`
and `0 < fiellerRadicand`), ensuring the excluded open interval `(c - h, c + h)` is nonempty. -/
theorem fiellerHalfWidth_pos_of_one_lt_fiellerG {x y : ι → ℝ}
    (hx : 0 < sampleVariance x) (hβ : olsSlope x y ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (hg : 1 < fiellerG x y t) (hR : 0 < fiellerRadicand x y t) :
    0 < fiellerHalfWidth x y t := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hden_g : 0 < olsSlope x y ^ 2 * ((Fintype.card ι : ℝ) * sampleVariance x) :=
    mul_pos (sq_pos_of_ne_zero hβ) (mul_pos hn hx)
  have hg_pos : 0 < fiellerG x y t := lt_trans zero_lt_one hg
  have hprod_pos : 0 < t ^ 2 * olsResidualVar x y := by
    rw [fiellerG_def] at hg_pos
    exact (div_pos_iff_of_pos_right hden_g).mp hg_pos
  have ht_pos : 0 < t := by
    rcases lt_or_eq_of_le ht with h | rfl
    · exact h
    · simp at hprod_pos
  have hs2_pos : 0 < olsResidualVar x y :=
    (mul_pos_iff_of_pos_left (sq_pos_of_pos ht_pos)).mp hprod_pos
  rw [fiellerHalfWidth_def]
  exact div_pos
    (mul_pos (mul_pos ht_pos (Real.sqrt_pos.mpr hs2_pos)) (Real.sqrt_pos.mpr hR))
    (mul_pos (abs_pos.mpr hβ) (abs_pos.mpr (sub_ne_zero.mpr hg.ne)))

/-- Unbounded exterior Fieller inverse-calibration theorem: whenever `2 < Fintype.card ι`,
`0 < sampleVariance x`, `olsSlope x y ≠ 0`, `0 ≤ t`, and `1 < fiellerG x y t`, the confidence set
is the exterior union `Set.Iic (c - h) ∪ Set.Ici (c + h)` (which is the complement of the nonempty
open interval `(c - h, c + h)` when `0 < fiellerRadicand x y t`, and the entire real line when
`fiellerRadicand x y t ≤ 0`). -/
theorem fieller_unbounded_iff (hcard : 2 < Fintype.card ι) {x y : ι → ℝ}
    (hx : 0 < sampleVariance x) (hβ : olsSlope x y ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (hg : 1 < fiellerG x y t) (z : ℝ) :
    |olsPredict x y z| ≤ t * √(olsMeanPredVar x y z) ↔
      z ∈ Set.Iic (fiellerCenter x y t - fiellerHalfWidth x y t) ∪
        Set.Ici (fiellerCenter x y t + fiellerHalfWidth x y t) := by
  by_cases hR : 0 ≤ fiellerRadicand x y t
  · have h1g : 1 - fiellerG x y t < 0 := sub_neg.mpr hg
    have ha_neg : olsSlope x y ^ 2 * (1 - fiellerG x y t) < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hβ) h1g
    have ha_pos : 0 < -(olsSlope x y ^ 2 * (1 - fiellerG x y t)) := neg_pos.mpr ha_neg
    have hhw : 0 ≤ fiellerHalfWidth x y t := fiellerHalfWidth_nonneg x y ht
    rw [abs_olsPredict_le_iff_sq_sub_nonpos hcard x y ht z,
      fieller_quadratic_decomp hx hβ hg.ne' z, sub_nonpos]
    have hdiv : olsSlope x y ^ 2 * (1 - fiellerG x y t) * (z - fiellerCenter x y t) ^ 2 ≤
        t ^ 2 * olsResidualVar x y * fiellerRadicand x y t / (1 - fiellerG x y t) ↔
        fiellerHalfWidth x y t ^ 2 ≤ (z - fiellerCenter x y t) ^ 2 := by
      rw [fiellerHalfWidth_sq hcard hR]
      have hrew : t ^ 2 * olsResidualVar x y * fiellerRadicand x y t /
          (olsSlope x y ^ 2 * (1 - fiellerG x y t) ^ 2) =
          (-(t ^ 2 * olsResidualVar x y * fiellerRadicand x y t / (1 - fiellerG x y t))) /
            (-(olsSlope x y ^ 2 * (1 - fiellerG x y t))) := by
        have h1g' : 1 - fiellerG x y t ≠ 0 := h1g.ne
        field_simp
      rw [hrew, div_le_iff₀' ha_pos]
      constructor <;> intro h <;> linarith
    rw [hdiv, ← sq_abs (z - fiellerCenter x y t), sq_le_sq₀ hhw (abs_nonneg _),
      le_abs, Set.mem_union, Set.mem_Iic, Set.mem_Ici]
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  · push Not at hR
    have hhw0 : fiellerHalfWidth x y t = 0 := by
      rw [fiellerHalfWidth_def, Real.sqrt_eq_zero_of_nonpos hR.le, mul_zero, zero_div]
    constructor
    · intro _
      rw [hhw0, sub_zero, add_zero, Set.mem_union, Set.mem_Iic, Set.mem_Ici]
      exact le_total z (fiellerCenter x y t)
    · intro _
      exact fieller_univ_of_radicand_nonpos hcard hx hβ ht hg hR.le z

/-- Centered-predictor specialization of `fiellerCenter`: when `sampleMean x = 0`,
$c(x, y, t) = \hat{x}_0 / (1 - g)$. -/
theorem fiellerCenter_of_sampleMean_eq_zero {x : ι → ℝ} (hxm : sampleMean x = 0)
    (y : ι → ℝ) (t : ℝ) :
    fiellerCenter x y t = olsZeroPredict x y / (1 - fiellerG x y t) := by
  rw [fiellerCenter_def, hxm, zero_add, sub_zero]

/-- Centered-predictor specialization of `fiellerRadicand`: when `sampleMean x = 0`,
$R(x, y, t) = |\iota|^{-1} + \hat{x}_0^2 / (|\iota| \cdot \mathrm{Var}_n(x)) - g / |\iota|$. -/
theorem fiellerRadicand_of_sampleMean_eq_zero {x : ι → ℝ} (hxm : sampleMean x = 0)
    (y : ι → ℝ) (t : ℝ) :
    fiellerRadicand x y t =
      1 / (Fintype.card ι : ℝ) +
        olsZeroPredict x y ^ 2 / ((Fintype.card ι : ℝ) * sampleVariance x) -
        fiellerG x y t / (Fintype.card ι : ℝ) := by
  rw [fiellerRadicand_def, hxm, sub_zero, sub_div]
  ring

/-- Centered-predictor specialization of `fiellerHalfWidth` in the bounded regime
`fiellerG x y t < 1`. -/
theorem fiellerHalfWidth_of_sampleMean_eq_zero {x : ι → ℝ} (hxm : sampleMean x = 0)
    (y : ι → ℝ) {t : ℝ} (hg : fiellerG x y t < 1) :
    fiellerHalfWidth x y t =
      t * √(olsResidualVar x y) *
        √(1 / (Fintype.card ι : ℝ) +
          olsZeroPredict x y ^ 2 / ((Fintype.card ι : ℝ) * sampleVariance x) -
          fiellerG x y t / (Fintype.card ι : ℝ)) /
        (|olsSlope x y| * (1 - fiellerG x y t)) := by
  rw [fiellerHalfWidth_def, fiellerRadicand_of_sampleMean_eq_zero hxm,
    abs_of_pos (sub_pos.mpr hg)]

/-- Centered-predictor specialization of the bounded Fieller inverse-calibration interval theorem
when `sampleMean x = 0`. -/
theorem fieller_bounded_iff_of_sampleMean_eq_zero (hcard : 2 < Fintype.card ι) {x y : ι → ℝ}
    (hxm : sampleMean x = 0) (hx : 0 < sampleVariance x) (hβ : olsSlope x y ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (hg : fiellerG x y t < 1) (z : ℝ) :
    |olsPredict x y z| ≤ t * √(olsMeanPredVar x y z) ↔
      z ∈ Set.Icc (olsZeroPredict x y / (1 - fiellerG x y t) - fiellerHalfWidth x y t)
        (olsZeroPredict x y / (1 - fiellerG x y t) + fiellerHalfWidth x y t) := by
  rw [fieller_bounded_iff hcard hx hβ ht hg z, fiellerCenter_of_sampleMean_eq_zero hxm]

end FiellerInverseCalibration

/-! ### Concrete `[Nontrivial]` Witnesses -/

section InverseCalibrationWitnesses

private lemma fin_three_centered_stats :
    let x : Fin 3 → ℝ := ![-1, 0, 1]
    let y : Fin 3 → ℝ := ![0, 2, 2]
    sampleMean x = 0 ∧ sampleVariance x = 2 / 3 ∧ olsSlope x y = 1 ∧
      olsIntercept x y = 4 / 3 ∧ olsZeroPredict x y = -4 / 3 ∧
      olsResidualVar x y = 2 / 3 ∧ olsR2 x y = 3 / 4 := by
  intro x y
  have hxm : sampleMean x = 0 := by
    rw [sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]; norm_num [x]
  have hym : sampleMean y = 4 / 3 := by
    rw [sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]; norm_num [y]
  have hxv : sampleVariance x = 2 / 3 := by
    rw [sampleVariance_def, sampleCentralMoment_def, hxm, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [x]
  have hcov : sampleCovariance x y = 2 / 3 := by
    rw [sampleCovariance_def, hxm, hym, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [x, y]
  have hslope : olsSlope x y = 1 := by rw [olsSlope_def, hcov, hxv]; norm_num
  have hint : olsIntercept x y = 4 / 3 := by rw [olsIntercept_def, hym, hxm, hslope]; norm_num
  have hzp : olsZeroPredict x y = -4 / 3 := by rw [olsZeroPredict_def, hint, hslope]; norm_num
  have hrss : olsRSS x y = 2 / 3 := by
    rw [olsRSS_def, Fin.sum_univ_three]
    simp only [olsResidual_apply, olsFitted_apply, olsPredict_apply, hint, hslope]
    norm_num [x, y]
  have hs2 : olsResidualVar x y = 2 / 3 := by
    rw [olsResidualVar_def, hrss, Fintype.card_fin]; norm_num
  have htss : olsTSS y = 8 / 3 := by
    rw [olsTSS_def, hym, Fin.sum_univ_three]; norm_num [y]
  have hr2 : olsR2 x y = 3 / 4 := by rw [olsR2_def, hrss, htss]; norm_num
  exact ⟨hxm, hxv, hslope, hint, hzp, hs2, hr2⟩

/-- Concrete `Fin 4` adjusted-$R^2$ witness: for `x = ![-3, -1, 1, 3]` and `y = ![0, 2, 2, 4]`,
`olsR2 = 9 / 10`, `olsAdjustedR2 x y 1 = 17 / 20`, and `olsAdjustedR2 x y 2 = 7 / 10`, strictly
decreasing in predictor count `p`. -/
theorem olsAdjustedR2_fin_four_witness :
    let x : Fin 4 → ℝ := ![-3, -1, 1, 3]
    let y : Fin 4 → ℝ := ![0, 2, 2, 4]
    olsR2 x y = 9 / 10 ∧ olsAdjustedR2 x y 1 = 17 / 20 ∧ olsAdjustedR2 x y 2 = 7 / 10 ∧
      olsAdjustedR2 x y 2 < olsAdjustedR2 x y 1 ∧ olsAdjustedR2 x y 1 < olsR2 x y := by
  intro x y
  have hxm : sampleMean x = 0 := by
    rw [sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]; norm_num [x]
  have hym : sampleMean y = 2 := by
    rw [sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]; norm_num [y]
  have hxv : sampleVariance x = 5 := by
    rw [sampleVariance_def, sampleCentralMoment_def, hxm, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [x]
  have hcov : sampleCovariance x y = 3 := by
    rw [sampleCovariance_def, hxm, hym, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [x, y]
  have hslope : olsSlope x y = 3 / 5 := by rw [olsSlope_def, hcov, hxv]
  have hint : olsIntercept x y = 2 := by rw [olsIntercept_def, hym, hxm, hslope]; norm_num
  have hrss : olsRSS x y = 4 / 5 := by
    rw [olsRSS_def, Fin.sum_univ_four]
    simp only [olsResidual_apply, olsFitted_apply, olsPredict_apply, hint, hslope]
    norm_num [x, y]
  have htss : olsTSS y = 8 := by
    rw [olsTSS_def, hym, Fin.sum_univ_four]; norm_num [y]
  have hr2 : olsR2 x y = 9 / 10 := by rw [olsR2_def, hrss, htss]; norm_num
  have hadj1 : olsAdjustedR2 x y 1 = 17 / 20 := by
    rw [olsAdjustedR2_def, adjustedR2_def, hr2, Fintype.card_fin]; norm_num
  have hadj2 : olsAdjustedR2 x y 2 = 7 / 10 := by
    rw [olsAdjustedR2_def, adjustedR2_def, hr2, Fintype.card_fin]; norm_num
  exact ⟨hr2, hadj1, hadj2, by linarith, by linarith⟩

/-- Concrete `Fin 3` bounded Fieller witness (`g < 1`): for centered `x = ![-1, 0, 1]`,
`y = ![0, 2, 2]`, and `t = 1`, we have `fiellerG = 1 / 3 < 1`, `fiellerCenter = -2`,
`fiellerRadicand = 10 / 9`, `olsAdjustedR2 x y 1 = 1 / 2`, and the Fieller center `-2` lies inside
the bounded calibration interval. -/
theorem fieller_fin_three_bounded_witness :
    let x : Fin 3 → ℝ := ![-1, 0, 1]
    let y : Fin 3 → ℝ := ![0, 2, 2]
    sampleMean x = 0 ∧ 0 < sampleVariance x ∧ olsSlope x y ≠ 0 ∧
      olsAdjustedR2 x y 1 = 1 / 2 ∧ fiellerG x y 1 = 1 / 3 ∧ fiellerG x y 1 < 1 ∧
      fiellerCenter x y 1 = -2 ∧ fiellerRadicand x y 1 = 10 / 9 ∧
      |olsPredict x y (-2)| ≤ 1 * √(olsMeanPredVar x y (-2)) := by
  intro x y
  obtain ⟨hxm, hxv, hslope, _, hzp, hs2, hr2⟩ := fin_three_centered_stats
  have hadj : olsAdjustedR2 x y 1 = 1 / 2 := by
    rw [olsAdjustedR2_def, adjustedR2_def, hr2, Fintype.card_fin]; norm_num
  have hg : fiellerG x y 1 = 1 / 3 := by
    rw [fiellerG_def, hs2, hslope, hxv, Fintype.card_fin]; norm_num
  have hc : fiellerCenter x y 1 = -2 := by
    rw [fiellerCenter_of_sampleMean_eq_zero hxm, hzp, hg]; norm_num
  have hR : fiellerRadicand x y 1 = 10 / 9 := by
    rw [fiellerRadicand_of_sampleMean_eq_zero hxm, hzp, hxv, hg, Fintype.card_fin]; norm_num
  have hcard : 2 < Fintype.card (Fin 3) := by decide
  have hmem : |olsPredict x y (-2)| ≤ 1 * √(olsMeanPredVar x y (-2)) := by
    rw [fieller_bounded_iff hcard (by linarith) (by linarith) zero_le_one (by linarith), hc]
    have hhw : 0 ≤ fiellerHalfWidth x y 1 := fiellerHalfWidth_nonneg x y zero_le_one
    exact ⟨by linarith, by linarith⟩
  exact ⟨hxm, by linarith, by linarith, hadj, hg, by linarith, hc, hR, hmem⟩

/-- Concrete `Fin 3` proper unbounded exterior Fieller witness (`1 < g`, `0 < R`): for
`x = ![-1, 0, 1]`, `y = ![0, 2, 2]`, and `t = 2`, we have `fiellerG = 4 / 3 > 1`,
`fiellerCenter = 4`, `fiellerRadicand = 7 / 9 > 0`, `0 < fiellerHalfWidth`, so the center `4` is
strictly excluded from the confidence set while `olsZeroPredict = -4 / 3` is included. -/
theorem fieller_fin_three_unbounded_witness :
    let x : Fin 3 → ℝ := ![-1, 0, 1]
    let y : Fin 3 → ℝ := ![0, 2, 2]
    1 < fiellerG x y 2 ∧ fiellerCenter x y 2 = 4 ∧ 0 < fiellerRadicand x y 2 ∧
      0 < fiellerHalfWidth x y 2 ∧
      ¬ (|olsPredict x y 4| ≤ 2 * √(olsMeanPredVar x y 4)) ∧
      |olsPredict x y (-4 / 3)| ≤ 2 * √(olsMeanPredVar x y (-4 / 3)) := by
  intro x y
  obtain ⟨hxm, hxv, hslope, _, hzp, hs2, _⟩ := fin_three_centered_stats
  have hg : fiellerG x y 2 = 4 / 3 := by
    rw [fiellerG_def, hs2, hslope, hxv, Fintype.card_fin]; norm_num
  have hc : fiellerCenter x y 2 = 4 := by
    rw [fiellerCenter_of_sampleMean_eq_zero hxm, hzp, hg]; norm_num
  have hR : fiellerRadicand x y 2 = 7 / 9 := by
    rw [fiellerRadicand_of_sampleMean_eq_zero hxm, hzp, hxv, hg, Fintype.card_fin]; norm_num
  have hcard : 2 < Fintype.card (Fin 3) := by decide
  have hhw_pos : 0 < fiellerHalfWidth x y 2 :=
    fiellerHalfWidth_pos_of_one_lt_fiellerG (by linarith) (by linarith) (by norm_num)
      (by linarith) (by linarith)
  have hnot : ¬ (|olsPredict x y 4| ≤ 2 * √(olsMeanPredVar x y 4)) := by
    rw [fieller_unbounded_iff hcard (by linarith) (by linarith) (by norm_num) (by linarith), hc,
      Set.mem_union, Set.mem_Iic, Set.mem_Ici]
    rintro (h | h) <;> linarith
  have hin : |olsPredict x y (-4 / 3)| ≤ 2 * √(olsMeanPredVar x y (-4 / 3)) := by
    rw [← hzp, olsPredict_olsZeroPredict (by linarith), abs_zero]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  exact ⟨by linarith, hc, by linarith, hhw_pos, hnot, hin⟩

/-- Concrete `Fin 3` entire-line Fieller witness (`1 < g`, `R < 0`): for `x = ![-1, 0, 1]`,
`y = ![0, 2, 2]`, and `t = 4`, we have `fiellerG = 16 / 3 > 1`, `fiellerRadicand = -5 / 9 < 0`, and
every `z : ℝ` belongs to the Fieller confidence set. -/
theorem fieller_fin_three_univ_witness :
    let x : Fin 3 → ℝ := ![-1, 0, 1]
    let y : Fin 3 → ℝ := ![0, 2, 2]
    1 < fiellerG x y 4 ∧ fiellerRadicand x y 4 < 0 ∧
      ∀ z : ℝ, |olsPredict x y z| ≤ 4 * √(olsMeanPredVar x y z) := by
  intro x y
  obtain ⟨hxm, hxv, hslope, _, hzp, hs2, _⟩ := fin_three_centered_stats
  have hg : fiellerG x y 4 = 16 / 3 := by
    rw [fiellerG_def, hs2, hslope, hxv, Fintype.card_fin]; norm_num
  have hR : fiellerRadicand x y 4 = -5 / 9 := by
    rw [fiellerRadicand_of_sampleMean_eq_zero hxm, hzp, hxv, hg, Fintype.card_fin]; norm_num
  have hcard : 2 < Fintype.card (Fin 3) := by decide
  refine ⟨by linarith, by linarith, fun z ↦ ?_⟩
  exact fieller_univ_of_radicand_nonpos hcard (by linarith) (by linarith) (by norm_num)
    (by linarith) (by linarith) z

end InverseCalibrationWitnesses

end ProbabilityTheory
