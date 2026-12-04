module

public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linear Correlation, Independent-Copy Symmetrization, and Monotone Association

This module develops the foundational second-moment and order-theoretic dependence theory for
real-valued and preordered random variables:

1. **Covariance Cauchy–Schwarz and Pearson Correlation**: The variance-discriminant proof of
   `cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ]`, the normalized Pearson correlation coefficient
   `ProbabilityTheory.pearsonCorr`, its algebraic and affine invariance laws, independence
   vanishing, `[-1, 1]` range bounds, and the exact almost-everywhere affine characterizations of
   `pearsonCorr X Y μ = 1` and `pearsonCorr X Y μ = -1`.
2. **Independent-Copy Symmetrization and Chebyshev's Monotone Covariance Inequality**: Integrability
   and exact product-space expectation identity
   `∫ p, (X p.1 - X p.2) * (Y p.1 - Y p.2) ∂(μ.prod μ) = 2 * cov[X, Y; μ]`, implying
   nonnegativity (resp. nonpositivity) of covariance for monovarying (resp. antivarying) pairs and
   for comonotonic (resp. countermonotonic) compositions with a linearly ordered random variable.
3. **Positive Association and the Harris–Esary–Proschan–Walkup Product Theorem**: The predicate
   `ProbabilityTheory.IsAssociated` testing covariance nonnegativity over all square-integrable
   monotone measurable functionals, pushforward and monotone-map functoriality, automatic
   association on linear orders, preservation under product measures via conditional expectation and
   bounded monotone truncation, association of independent pairs, finite product measures, and
   mutually independent tuples on `Fin n → ℝ`, and concrete two-point Rademacher positive and
   negative witnesses on `Bool`.

## Main declarations

* `ProbabilityTheory.covariance_sq_le_variance_mul`,
  `ProbabilityTheory.abs_covariance_le_sqrt_variance_mul`: covariance Cauchy–Schwarz inequalities.
* `ProbabilityTheory.pearsonCorr`: Pearson linear correlation coefficient
  `cov[X, Y; μ] / (√Var[X; μ] * √Var[Y; μ])`.
* `ProbabilityTheory.pearsonCorr_congr`, `ProbabilityTheory.pearsonCorr_affine`,
  `ProbabilityTheory.pearsonCorr_affine_pos`: almost-everywhere congruence and affine invariance of
  Pearson correlation.
* `ProbabilityTheory.abs_pearsonCorr_le_one`, `ProbabilityTheory.pearsonCorr_mem_Icc`: unit-interval
  bounds for Pearson correlation.
* `ProbabilityTheory.pearsonCorr_eq_one_iff`, `ProbabilityTheory.pearsonCorr_eq_neg_one_iff`:
  characterizations of extremal correlation `±1` by almost-everywhere affine dependence.
* `ProbabilityTheory.integrable_sub_mul_sub_prod`,
  `ProbabilityTheory.integral_sub_mul_sub_prod_eq_two_mul_covariance`: independent-copy
  symmetrization of covariance on `μ.prod μ`.
* `ProbabilityTheory.covariance_nonneg_of_monovary`,
  `ProbabilityTheory.covariance_nonpos_of_antivary`,
  `ProbabilityTheory.covariance_comp_nonneg_of_monotone`,
  `ProbabilityTheory.covariance_comp_nonpos_of_monotone_antitone`: Chebyshev monotone and
  countermonotonic covariance inequalities.
* `ProbabilityTheory.IsAssociated`: positive association of a preordered random element.
* `ProbabilityTheory.isAssociated_of_linearOrder`, `ProbabilityTheory.isAssociated_id_prod`,
  `ProbabilityTheory.isAssociated_id_prod_real`,
  `ProbabilityTheory.IndepFun.isAssociated_prodMk`,
  `ProbabilityTheory.isAssociated_id_pi_of_linearOrder`, `ProbabilityTheory.isAssociated_id_pi`,
  `ProbabilityTheory.iIndepFun.isAssociated_pi_of_linearOrder`,
  `ProbabilityTheory.iIndepFun.isAssociated_pi`: association on linear orders, product measures,
  and mutually independent tuples (Harris–Esary–Proschan–Walkup theorems).
* `ProbabilityTheory.fairBoolMeasure`, `ProbabilityTheory.rademacherBool`,
  `ProbabilityTheory.isAssociated_rademacherBool_self`,
  `ProbabilityTheory.not_isAssociated_rademacherBool_neg`: nontrivial two-point positive and
  negative witnesses for association and extremal correlation.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped MeasureTheory ProbabilityTheory ENNReal

namespace ProbabilityTheory

/-! ### 1. Covariance Cauchy–Schwarz and Pearson Correlation -/

section PearsonCorrelation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {X X' Y Y' : Ω → ℝ} {μ : Measure Ω}

private lemma covariance_congr (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    cov[X, Y; μ] = cov[X', Y'; μ] := by
  rw [covariance, covariance, integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω hωX hωY
  rw [hωX, hωY]

/-- **Covariance Cauchy–Schwarz inequality**: for square-integrable real random variables `X` and
`Y` under a finite measure `μ`, the squared covariance is at most the product of the variances. -/
theorem covariance_sq_le_variance_mul [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by
  by_cases hVX : Var[X; μ] = 0
  · have hcov : cov[X, Y; μ] = 0 := by
      rw [covariance]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_eq_integral_of_variance_eq_zero hX hVX] with ω hω
      simp [hω]
    simp [hcov, hVX]
  · have hVX_pos : 0 < Var[X; μ] := (variance_nonneg X μ).lt_of_ne' hVX
    set c := cov[X, Y; μ]
    set v := Var[X; μ]
    have hZ : 0 ≤ Var[c • X - v • Y; μ] := variance_nonneg _ μ
    rw [variance_sub (hX.const_smul c) (hY.const_smul v), variance_smul, variance_smul,
      covariance_smul_left, covariance_smul_right] at hZ
    nlinarith

/-- Absolute-value form of the covariance Cauchy–Schwarz inequality:
`|cov[X, Y; μ]| ≤ √Var[X; μ] * √Var[Y; μ]`. -/
theorem abs_covariance_le_sqrt_variance_mul [IsFiniteMeasure μ] (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤ √Var[X; μ] * √Var[Y; μ] := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (variance_nonneg X μ)]
  exact Real.sqrt_le_sqrt (covariance_sq_le_variance_mul hX hY)

/-- The Pearson linear correlation coefficient of two real-valued random variables `X` and `Y`
with respect to `μ`, defined as `cov[X, Y; μ] / (√Var[X; μ] * √Var[Y; μ])`. When either random
variable has zero or infinite variance, division by `0` evaluates to `0`. -/
def pearsonCorr (X Y : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  cov[X, Y; μ] / (√Var[X; μ] * √Var[Y; μ])

/-- Definitional unfolding of `ProbabilityTheory.pearsonCorr`. -/
theorem pearsonCorr_def (X Y : Ω → ℝ) (μ : Measure Ω) :
    pearsonCorr X Y μ = cov[X, Y; μ] / (√Var[X; μ] * √Var[Y; μ]) := by
  rfl

/-- Almost-everywhere congruence for `ProbabilityTheory.pearsonCorr`. -/
theorem pearsonCorr_congr (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    pearsonCorr X Y μ = pearsonCorr X' Y' μ := by
  rw [pearsonCorr, pearsonCorr, covariance_congr hX hY, variance_congr hX, variance_congr hY]

/-- The zero random variable on the left has zero Pearson correlation with any function. -/
@[simp, grind =]
theorem pearsonCorr_zero_left (Y : Ω → ℝ) (μ : Measure Ω) :
    pearsonCorr 0 Y μ = 0 := by
  simp [pearsonCorr]

/-- The zero random variable on the right has zero Pearson correlation with any function. -/
@[simp, grind =]
theorem pearsonCorr_zero_right (X : Ω → ℝ) (μ : Measure Ω) :
    pearsonCorr X 0 μ = 0 := by
  simp [pearsonCorr]

/-- Under the zero measure, Pearson correlation vanishes for any pair of functions. -/
@[simp, grind =]
theorem pearsonCorr_zero_measure (X Y : Ω → ℝ) :
    pearsonCorr X Y (0 : Measure Ω) = 0 := by
  simp [pearsonCorr]

/-- Under a probability measure, a constant random variable on the left has zero Pearson
correlation with any real-valued function. -/
@[simp]
theorem pearsonCorr_const_left [IsProbabilityMeasure μ] (c : ℝ) (Y : Ω → ℝ) :
    pearsonCorr (fun _ ↦ c) Y μ = 0 := by
  simp [pearsonCorr]

/-- Under a probability measure, a constant random variable on the right has zero Pearson
correlation with any real-valued function. -/
@[simp]
theorem pearsonCorr_const_right [IsProbabilityMeasure μ] (X : Ω → ℝ) (c : ℝ) :
    pearsonCorr X (fun _ ↦ c) μ = 0 := by
  simp [pearsonCorr]

/-- Pearson correlation is symmetric in its two random-variable arguments. -/
theorem pearsonCorr_comm (X Y : Ω → ℝ) (μ : Measure Ω) :
    pearsonCorr X Y μ = pearsonCorr Y X μ := by
  rw [pearsonCorr, pearsonCorr, covariance_comm, mul_comm]

/-- Negating the left random variable negates Pearson correlation. -/
@[simp, grind =]
theorem pearsonCorr_neg_left (X Y : Ω → ℝ) (μ : Measure Ω) :
    pearsonCorr (-X) Y μ = -pearsonCorr X Y μ := by
  rw [pearsonCorr, pearsonCorr, covariance_neg_left, variance_neg, neg_div]

/-- Negating the right random variable negates Pearson correlation. -/
@[simp, grind =]
theorem pearsonCorr_neg_right (X Y : Ω → ℝ) (μ : Measure Ω) :
    pearsonCorr X (-Y) μ = -pearsonCorr X Y μ := by
  rw [pearsonCorr, pearsonCorr, covariance_neg_right, variance_neg, neg_div]

/-- Negating both random variables leaves Pearson correlation unchanged. -/
theorem pearsonCorr_neg_neg (X Y : Ω → ℝ) (μ : Measure Ω) :
    pearsonCorr (-X) (-Y) μ = pearsonCorr X Y μ := by
  simp

/-- Adding a deterministic constant to a square-integrable left argument under a probability
measure leaves Pearson correlation unchanged. -/
@[simp]
theorem pearsonCorr_add_const_left [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) (c : ℝ) :
    pearsonCorr (fun ω ↦ X ω + c) Y μ = pearsonCorr X Y μ := by
  rw [pearsonCorr, pearsonCorr, covariance_add_const_left (hX.integrable one_le_two),
    variance_add_const hX.aestronglyMeasurable]

/-- Adding a deterministic constant to a square-integrable right argument under a probability
measure leaves Pearson correlation unchanged. -/
@[simp]
theorem pearsonCorr_add_const_right [IsProbabilityMeasure μ] (hY : MemLp Y 2 μ) (c : ℝ) :
    pearsonCorr X (fun ω ↦ Y ω + c) μ = pearsonCorr X Y μ := by
  rw [pearsonCorr, pearsonCorr, covariance_add_const_right (hY.integrable one_le_two),
    variance_add_const hY.aestronglyMeasurable]

/-- Independent square-integrable real random variables have zero Pearson correlation. -/
theorem IndepFun.pearsonCorr_eq_zero (h : X ⟂ᵢ[μ] Y) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    pearsonCorr X Y μ = 0 := by
  rw [pearsonCorr, h.covariance_eq_zero hX hY, zero_div]

/-- A square-integrable random variable with strictly positive variance has correlation `1` with
itself. -/
theorem pearsonCorr_self (hX : MemLp X 2 μ) (hVX : 0 < Var[X; μ]) :
    pearsonCorr X X μ = 1 := by
  rw [pearsonCorr, covariance_self hX.aemeasurable, Real.mul_self_sqrt hVX.le, div_self hVX.ne']

/-- A square-integrable random variable with strictly positive variance has correlation `-1` with
its negation. -/
theorem pearsonCorr_neg_self (hX : MemLp X 2 μ) (hVX : 0 < Var[X; μ]) :
    pearsonCorr X (-X) μ = -1 := by
  rw [pearsonCorr_neg_right, pearsonCorr_self hX hVX]

/-- Under nonzero affine rescalings `a * X + c` and `b * Y + d`, Pearson correlation transforms by
`Real.sign (a * b)`. -/
theorem pearsonCorr_affine [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c d : ℝ) :
    pearsonCorr (fun ω ↦ a * X ω + c) (fun ω ↦ b * Y ω + d) μ =
      Real.sign (a * b) * pearsonCorr X Y μ := by
  rw [pearsonCorr_add_const_left (hX.const_mul a) c,
    pearsonCorr_add_const_right (hY.const_mul b) d, pearsonCorr, pearsonCorr,
    covariance_const_mul_left, covariance_const_mul_right, ← mul_assoc,
    variance_const_mul, variance_const_mul, Real.sqrt_mul (sq_nonneg a),
    Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  have hab_denom : (|a| * √Var[X; μ]) * (|b| * √Var[Y; μ]) =
      |a * b| * (√Var[X; μ] * √Var[Y; μ]) := by
    calc
      (|a| * √Var[X; μ]) * (|b| * √Var[Y; μ])
        = (|a| * |b|) * (√Var[X; μ] * √Var[Y; μ]) := by ring
      _ = |a * b| * (√Var[X; μ] * √Var[Y; μ]) := by rw [abs_mul]
  rw [hab_denom, mul_div_mul_comm]
  congr 1
  rcases lt_or_gt_of_ne (mul_ne_zero ha hb) with hneg | hpos
  · rw [abs_of_neg hneg, Real.sign_of_neg hneg, div_neg, div_self hneg.ne]
  · rw [abs_of_pos hpos, Real.sign_of_pos hpos, div_self hpos.ne']

/-- Strictly increasing affine transformations preserve Pearson correlation. -/
theorem pearsonCorr_affine_pos [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c d : ℝ) :
    pearsonCorr (fun ω ↦ a * X ω + c) (fun ω ↦ b * Y ω + d) μ = pearsonCorr X Y μ := by
  rw [pearsonCorr_affine hX hY ha.ne' hb.ne' c d, Real.sign_of_pos (mul_pos ha hb), one_mul]

/-- The Pearson correlation of square-integrable random variables has absolute value at most `1`. -/
theorem abs_pearsonCorr_le_one [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |pearsonCorr X Y μ| ≤ 1 := by
  rw [pearsonCorr, abs_div]
  set d := √Var[X; μ] * √Var[Y; μ]
  have hd_nonneg : 0 ≤ d := by positivity
  rw [abs_of_nonneg hd_nonneg]
  by_cases hd : d = 0
  · simp [hd]
  · rw [div_le_one (hd_nonneg.lt_of_ne' hd)]
    exact abs_covariance_le_sqrt_variance_mul hX hY

/-- The Pearson correlation of square-integrable random variables lies in `[-1, 1]`. -/
theorem pearsonCorr_mem_Icc [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    pearsonCorr X Y μ ∈ Set.Icc (-1) 1 :=
  abs_le.mp (abs_pearsonCorr_le_one hX hY)

/-- Extremal correlation `+1` holds if and only if `Y` is almost everywhere a strictly positively
scaled affine function of `X`. -/
theorem pearsonCorr_eq_one_iff [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hVX : 0 < Var[X; μ]) (hVY : 0 < Var[Y; μ]) :
    pearsonCorr X Y μ = 1 ↔ ∃ a > 0, ∃ b : ℝ, Y =ᵐ[μ] fun ω ↦ a * X ω + b := by
  constructor
  · intro hcorr
    set sX := √Var[X; μ]
    set sY := √Var[Y; μ]
    have hsX : 0 < sX := Real.sqrt_pos.mpr hVX
    have hsY : 0 < sY := Real.sqrt_pos.mpr hVY
    have hcov : cov[X, Y; μ] = sX * sY := by
      rw [pearsonCorr] at hcorr
      exact (div_eq_one_iff_eq (mul_ne_zero hsX.ne' hsY.ne')).mp hcorr
    set a := sY / sX
    have ha : 0 < a := div_pos hsY hsX
    have ha_mul : a * sX = sY := div_mul_cancel₀ sY hsX.ne'
    have hVZ : Var[Y - a • X; μ] = 0 := by
      rw [variance_sub hY (hX.const_smul a), variance_smul, covariance_smul_right,
        covariance_comm Y X, hcov, ← Real.sq_sqrt hVX.le, ← Real.sq_sqrt hVY.le]
      calc
        sY ^ 2 - 2 * (a * (sX * sY)) + a ^ 2 * sX ^ 2
          = sY ^ 2 - 2 * ((a * sX) * sY) + (a * sX) ^ 2 := by ring
        _ = 0 := by rw [ha_mul]; ring
    set b := μ[Y - a • X]
    have hae : ∀ᵐ ω ∂μ, (Y - a • X) ω = b :=
      ae_eq_integral_of_variance_eq_zero (hY.sub (hX.const_smul a)) hVZ
    refine ⟨a, ha, b, ?_⟩
    filter_upwards [hae] with ω hω
    change Y ω - a * X ω = b at hω
    linarith
  · rintro ⟨a, ha, b, hY_ae⟩
    have hX_ae : X =ᵐ[μ] fun ω ↦ 1 * X ω + 0 := .of_forall fun ω ↦ by ring
    rw [pearsonCorr_congr hX_ae hY_ae, pearsonCorr_affine_pos hX hX zero_lt_one ha 0 b,
      pearsonCorr_self hX hVX]

/-- Extremal correlation `-1` holds if and only if `Y` is almost everywhere a strictly negatively
scaled affine function of `X`. -/
theorem pearsonCorr_eq_neg_one_iff [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hVX : 0 < Var[X; μ]) (hVY : 0 < Var[Y; μ]) :
    pearsonCorr X Y μ = -1 ↔ ∃ a < 0, ∃ b : ℝ, Y =ᵐ[μ] fun ω ↦ a * X ω + b := by
  have hneg : pearsonCorr X Y μ = -1 ↔ pearsonCorr (-X) Y μ = 1 := by
    rw [pearsonCorr_neg_left]
    constructor <;> intro h <;> linarith
  rw [hneg, pearsonCorr_eq_one_iff hX.neg hY (by rwa [variance_neg]) hVY]
  constructor
  · rintro ⟨a, ha, b, hY_ae⟩
    refine ⟨-a, neg_lt_zero.mpr ha, b, ?_⟩
    filter_upwards [hY_ae] with ω hω
    simpa [Pi.neg_apply] using hω
  · rintro ⟨a, ha, b, hY_ae⟩
    refine ⟨-a, neg_pos.mpr ha, b, ?_⟩
    filter_upwards [hY_ae] with ω hω
    simpa [Pi.neg_apply] using hω

end PearsonCorrelation

/-! ### 2. Independent-Copy Symmetrization and Chebyshev Monotone Covariance -/

section MonotoneCovariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {X Y : Ω → ℝ} {μ : Measure Ω}

/-- On the product space `μ.prod μ`, the symmetrized kernel `(X p.1 - X p.2) * (Y p.1 - Y p.2)` is
integrable whenever `X` and `Y` belong to `L²(μ)`. -/
theorem integrable_sub_mul_sub_prod [IsProbabilityMeasure μ] (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) :
    Integrable (fun p : Ω × Ω ↦ (X p.1 - X p.2) * (Y p.1 - Y p.2)) (μ.prod μ) :=
  ((hX.comp_fst μ).sub (hX.comp_snd μ)).integrable_mul ((hY.comp_fst μ).sub (hY.comp_snd μ))

/-- **Independent-copy covariance identity**: integrating `(X p.1 - X p.2) * (Y p.1 - Y p.2)` over
two independent draws from `μ` yields `2 * cov[X, Y; μ]`. -/
theorem integral_sub_mul_sub_prod_eq_two_mul_covariance [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∫ p, (X p.1 - X p.2) * (Y p.1 - Y p.2) ∂(μ.prod μ) = 2 * cov[X, Y; μ] := by
  have hXY : Integrable (fun ω ↦ X ω * Y ω) μ := hX.integrable_mul hY
  have h11 : Integrable (fun p : Ω × Ω ↦ X p.1 * Y p.1) (μ.prod μ) := hXY.comp_fst μ
  have h12 : Integrable (fun p : Ω × Ω ↦ X p.1 * Y p.2) (μ.prod μ) :=
    (hX.comp_fst μ).integrable_mul (hY.comp_snd μ)
  have h21 : Integrable (fun p : Ω × Ω ↦ X p.2 * Y p.1) (μ.prod μ) :=
    (hX.comp_snd μ).integrable_mul (hY.comp_fst μ)
  have h22 : Integrable (fun p : Ω × Ω ↦ X p.2 * Y p.2) (μ.prod μ) := hXY.comp_snd μ
  have hsub1 : Integrable (fun p : Ω × Ω ↦ X p.1 * Y p.1 - X p.1 * Y p.2) (μ.prod μ) :=
    h11.sub h12
  have hsub2 : Integrable (fun p : Ω × Ω ↦ X p.2 * Y p.2 - X p.2 * Y p.1) (μ.prod μ) :=
    h22.sub h21
  have hexpand : (fun p : Ω × Ω ↦ (X p.1 - X p.2) * (Y p.1 - Y p.2)) =
      fun p : Ω × Ω ↦ (X p.1 * Y p.1 - X p.1 * Y p.2) + (X p.2 * Y p.2 - X p.2 * Y p.1) := by
    ext p
    ring
  have h21_eq : ∫ p, X p.2 * Y p.1 ∂(μ.prod μ) = μ[X] * μ[Y] := by
    calc
      ∫ p, X p.2 * Y p.1 ∂(μ.prod μ) = ∫ p, Y p.1 * X p.2 ∂(μ.prod μ) := by
        congr with p; ring
      _ = μ[Y] * μ[X] := integral_prod_mul Y X
      _ = μ[X] * μ[Y] := mul_comm _ _
  rw [hexpand, integral_add hsub1 hsub2, integral_sub h11 h12, integral_sub h22 h21,
    integral_fun_fst (fun ω ↦ X ω * Y ω), integral_fun_snd (fun ω ↦ X ω * Y ω),
    integral_prod_mul X Y, h21_eq, probReal_univ, one_smul, covariance_eq_sub hX hY]
  change (μ[X * Y] - μ[X] * μ[Y]) + (μ[X * Y] - μ[X] * μ[Y]) = 2 * (μ[X * Y] - μ[X] * μ[Y])
  ring

/-- **Chebyshev's monotone covariance inequality** for monovarying random variables: if `X`
monovaries with `Y` and both belong to `L²(μ)`, then `0 ≤ cov[X, Y; μ]`. -/
theorem covariance_nonneg_of_monovary [IsProbabilityMeasure μ] (hXY : Monovary X Y)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    0 ≤ cov[X, Y; μ] := by
  have hprod : 0 ≤ ∫ p, (X p.1 - X p.2) * (Y p.1 - Y p.2) ∂(μ.prod μ) := by
    refine integral_nonneg fun p ↦ ?_
    rcases lt_trichotomy (Y p.1) (Y p.2) with hlt | heq | hgt
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hXY hlt)) (sub_nonpos.mpr hlt.le)
    · simp [heq]
    · exact mul_nonneg (sub_nonneg.mpr (hXY hgt)) (sub_nonneg.mpr hgt.le)
  rw [integral_sub_mul_sub_prod_eq_two_mul_covariance hX hY] at hprod
  linarith

/-- Antivarying square-integrable random variables have nonpositive covariance. -/
theorem covariance_nonpos_of_antivary [IsProbabilityMeasure μ] (hXY : Antivary X Y)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] ≤ 0 := by
  have hmono : Monovary (-X) Y := fun _ _ hij ↦ neg_le_neg (hXY hij)
  have hcov := covariance_nonneg_of_monovary hmono hX.neg hY
  rw [covariance_neg_left] at hcov
  linarith

/-- **Chebyshev's monotone covariance inequality**: monotone real-valued functions of a random
element valued in a linear order have nonnegative covariance whenever square-integrable. -/
theorem covariance_comp_nonneg_of_monotone {α : Type*} [LinearOrder α] [IsProbabilityMeasure μ]
    (Z : Ω → α) {f g : α → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfZ : MemLp (f ∘ Z) 2 μ) (hgZ : MemLp (g ∘ Z) 2 μ) :
    0 ≤ cov[f ∘ Z, g ∘ Z; μ] :=
  covariance_nonneg_of_monovary ((hf.monovary hg).comp_right Z) hfZ hgZ

/-- **Chebyshev's countermonotonic covariance inequality**: composing a monotone real-valued
function `f` and an antitone real-valued function `g` with a random element valued in a linear
order yields nonpositive covariance whenever both compositions are square-integrable. -/
theorem covariance_comp_nonpos_of_monotone_antitone {α : Type*} [LinearOrder α]
    [IsProbabilityMeasure μ] (Z : Ω → α) {f g : α → ℝ} (hf : Monotone f) (hg : Antitone g)
    (hfZ : MemLp (f ∘ Z) 2 μ) (hgZ : MemLp (g ∘ Z) 2 μ) :
    cov[f ∘ Z, g ∘ Z; μ] ≤ 0 :=
  covariance_nonpos_of_antivary ((hf.antivary hg).comp_right Z) hfZ hgZ

end MonotoneCovariance

/-! ### 3. Positive Association and the Harris–Esary–Proschan–Walkup Product Theorem -/

section PositiveAssociation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A random element `Z : Ω → α` valued in a measurable preordered space is **positively
associated** under `μ` (in the sense of Esary, Proschan, and Walkup) if every pair of monotone
measurable functions `f, g : α → ℝ` with `f ∘ Z, g ∘ Z ∈ L²(μ)` satisfies
`0 ≤ cov[f ∘ Z, g ∘ Z; μ]`. -/
def IsAssociated {α : Type*} [Preorder α] [MeasurableSpace α] (Z : Ω → α)
    (μ : Measure Ω) : Prop :=
  ∀ ⦃f g : α → ℝ⦄, Monotone f → Monotone g → Measurable f → Measurable g →
    MemLp (f ∘ Z) 2 μ → MemLp (g ∘ Z) 2 μ → 0 ≤ cov[f ∘ Z, g ∘ Z; μ]

/-- Characterization of `ProbabilityTheory.IsAssociated` by nonnegativity of covariance under
monotone measurable square-integrable compositions. -/
@[simp, grind =]
theorem isAssociated_iff {α : Type*} [Preorder α] [MeasurableSpace α] {Z : Ω → α}
    {μ : Measure Ω} :
    IsAssociated Z μ ↔
      ∀ ⦃f g : α → ℝ⦄, Monotone f → Monotone g → Measurable f → Measurable g →
        MemLp (f ∘ Z) 2 μ → MemLp (g ∘ Z) 2 μ → 0 ≤ cov[f ∘ Z, g ∘ Z; μ] := by
  rfl

/-- Applying a positively associated random element to monotone measurable square-integrable test
functions yields nonnegative covariance. -/
theorem IsAssociated.covariance_comp_nonneg {α : Type*} [Preorder α] [MeasurableSpace α]
    {Z : Ω → α} {μ : Measure Ω} (hZ : IsAssociated Z μ) {f g : α → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hfm : Measurable f) (hgm : Measurable g)
    (hfZ : MemLp (f ∘ Z) 2 μ) (hgZ : MemLp (g ∘ Z) 2 μ) :
    0 ≤ cov[f ∘ Z, g ∘ Z; μ] :=
  hZ hf hg hfm hgm hfZ hgZ

/-- Positive association is preserved under post-composition with any monotone measurable map
between preordered measurable spaces. -/
theorem IsAssociated.comp_monotone {α β : Type*} [Preorder α] [MeasurableSpace α]
    [Preorder β] [MeasurableSpace β] {Z : Ω → α} {μ : Measure Ω} (hZ : IsAssociated Z μ)
    {φ : α → β} (hφ : Monotone φ) (hφm : Measurable φ) :
    IsAssociated (φ ∘ Z) μ :=
  fun _ _ hf hg hfm hgm hfZ hgZ ↦
    hZ (hf.comp hφ) (hg.comp hφ) (hfm.comp hφm) (hgm.comp hφm) hfZ hgZ

/-- Positive association is invariant under almost-everywhere equality of random elements. -/
theorem IsAssociated.congr_ae {α : Type*} [Preorder α] [MeasurableSpace α]
    {Z₁ Z₂ : Ω → α} {μ : Measure Ω} (hZ : IsAssociated Z₁ μ) (h : Z₁ =ᵐ[μ] Z₂) :
    IsAssociated Z₂ μ := by
  intro f g hf hg hfm hgm hfZ hgZ
  have hf_ae : f ∘ Z₁ =ᵐ[μ] f ∘ Z₂ := h.fun_comp f
  have hg_ae : g ∘ Z₁ =ᵐ[μ] g ∘ Z₂ := h.fun_comp g
  rw [← covariance_congr hf_ae hg_ae]
  exact hZ hf hg hfm hgm (hfZ.ae_eq hf_ae.symm) (hgZ.ae_eq hg_ae.symm)

/-- Every constant map into a preordered measurable space is positively associated under any
probability measure. -/
theorem isAssociated_const {α : Type*} [Preorder α] [MeasurableSpace α] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (c : α) :
    IsAssociated (fun _ : Ω ↦ c) μ :=
  fun f g _ _ _ _ _ _ ↦ by
    change 0 ≤ cov[fun _ : Ω ↦ f c, fun _ : Ω ↦ g c; μ]
    simp

/-- Every random element taking values in a linearly ordered measurable space is positively
associated under any probability measure. -/
theorem isAssociated_of_linearOrder {α : Type*} [LinearOrder α] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Z : Ω → α) :
    IsAssociated Z μ :=
  fun _ _ hf hg _ _ hfZ hgZ ↦ covariance_comp_nonneg_of_monotone Z hf hg hfZ hgZ

/-- Positive association of an `AEMeasurable` random element `Z` under `μ` is equivalent to
positive association of the identity map under the pushforward law `μ.map Z`. -/
theorem isAssociated_map_iff {α : Type*} [Preorder α] [MeasurableSpace α]
    {Z : Ω → α} {μ : Measure Ω} (hZ : AEMeasurable Z μ) :
    IsAssociated Z μ ↔ IsAssociated (id : α → α) (μ.map Z) := by
  constructor
  · intro h f g hf hg hfm hgm hf_id hg_id
    have hfZ : MemLp (f ∘ Z) 2 μ :=
      (memLp_map_measure_iff hfm.aestronglyMeasurable hZ).mp hf_id
    have hgZ : MemLp (g ∘ Z) 2 μ :=
      (memLp_map_measure_iff hgm.aestronglyMeasurable hZ).mp hg_id
    change 0 ≤ cov[f, g; μ.map Z]
    rw [covariance_map hfm.aestronglyMeasurable hgm.aestronglyMeasurable hZ]
    exact h hf hg hfm hgm hfZ hgZ
  · intro h f g hf hg hfm hgm hfZ hgZ
    have hf_map : MemLp (f ∘ id) 2 (μ.map Z) :=
      (memLp_map_measure_iff hfm.aestronglyMeasurable hZ).mpr hfZ
    have hg_map : MemLp (g ∘ id) 2 (μ.map Z) :=
      (memLp_map_measure_iff hgm.aestronglyMeasurable hZ).mpr hgZ
    have hcov := h hf hg hfm hgm hf_map hg_map
    change 0 ≤ cov[f, g; μ.map Z] at hcov
    rwa [covariance_map hfm.aestronglyMeasurable hgm.aestronglyMeasurable hZ] at hcov

private def clampNat (n : ℕ) (r : ℝ) : ℝ :=
  max (-(n : ℝ)) (min (n : ℝ) r)

private lemma clampNat_measurable (n : ℕ) : Measurable (clampNat n) :=
  (continuous_const.max (continuous_const.min continuous_id)).measurable

private lemma abs_clampNat_le_nat (n : ℕ) (r : ℝ) : |clampNat n r| ≤ n :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg' (α := ℝ) n]) (min_le_left _ _)⟩

private lemma abs_clampNat_le_abs (n : ℕ) (r : ℝ) : |clampNat n r| ≤ |r| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact le_trans (le_min (by linarith [abs_nonneg r, Nat.cast_nonneg' (α := ℝ) n])
      (neg_abs_le r)) (le_max_right _ _)
  · exact max_le (by linarith [abs_nonneg r, Nat.cast_nonneg' (α := ℝ) n])
      (le_trans (min_le_right _ _) (le_abs_self r))

private lemma tendsto_clampNat (r : ℝ) :
    Tendsto (fun n ↦ clampNat n r) atTop (nhds r) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |r|
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hr : |r| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  obtain ⟨hr1, hr2⟩ := abs_le.mp hr
  rw [clampNat, min_eq_right hr2, max_eq_right hr1]

private lemma covariance_id_prod_nonneg_of_bdd {α β : Type*} [Preorder α] [MeasurableSpace α]
    [LinearOrder β] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : IsAssociated (id : α → α) μ)
    {f g : α × β → ℝ} (hf : Monotone f) (hg : Monotone g) (hfm : Measurable f)
    (hgm : Measurable g) {M : ℝ} (hfM : ∀ z, |f z| ≤ M) (hgM : ∀ z, |g z| ≤ M) :
    0 ≤ cov[f, g; μ.prod ν] := by
  have hf_Lp : MemLp f 2 (μ.prod ν) :=
    MemLp.of_bound hfm.aestronglyMeasurable M (.of_forall fun z ↦ by simpa using hfM z)
  have hg_Lp : MemLp g 2 (μ.prod ν) :=
    MemLp.of_bound hgm.aestronglyMeasurable M (.of_forall fun z ↦ by simpa using hgM z)
  have hfg_int : Integrable (fun z ↦ f z * g z) (μ.prod ν) := hf_Lp.integrable_mul hg_Lp
  have hf_slice_Lp (x : α) : MemLp (fun y ↦ f (x, y)) 2 ν :=
    MemLp.of_bound (hfm.comp measurable_prodMk_left).aestronglyMeasurable M
      (.of_forall fun y ↦ by simpa using hfM (x, y))
  have hg_slice_Lp (x : α) : MemLp (fun y ↦ g (x, y)) 2 ν :=
    MemLp.of_bound (hgm.comp measurable_prodMk_left).aestronglyMeasurable M
      (.of_forall fun y ↦ by simpa using hgM (x, y))
  set F : α → ℝ := fun x ↦ ∫ y, f (x, y) ∂ν
  set G : α → ℝ := fun x ↦ ∫ y, g (x, y) ∂ν
  have hF_mono : Monotone F := fun x₁ x₂ hx ↦
    integral_mono ((hf_slice_Lp x₁).integrable one_le_two)
      ((hf_slice_Lp x₂).integrable one_le_two) fun y ↦ hf (Prod.mk_le_mk.mpr ⟨hx, le_rfl⟩)
  have hG_mono : Monotone G := fun x₁ x₂ hx ↦
    integral_mono ((hg_slice_Lp x₁).integrable one_le_two)
      ((hg_slice_Lp x₂).integrable one_le_two) fun y ↦ hg (Prod.mk_le_mk.mpr ⟨hx, le_rfl⟩)
  have hF_meas : Measurable F := hfm.stronglyMeasurable.integral_prod_right'.measurable
  have hG_meas : Measurable G := hgm.stronglyMeasurable.integral_prod_right'.measurable
  have hF_Lp : MemLp F 2 μ := by
    refine MemLp.of_bound hF_meas.aestronglyMeasurable M (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · simpa using integral_mono (integrable_const (-M)) ((hf_slice_Lp x).integrable one_le_two)
        fun y ↦ (abs_le.mp (hfM (x, y))).1
    · simpa using integral_mono ((hf_slice_Lp x).integrable one_le_two) (integrable_const M)
        fun y ↦ (abs_le.mp (hfM (x, y))).2
  have hG_Lp : MemLp G 2 μ := by
    refine MemLp.of_bound hG_meas.aestronglyMeasurable M (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · simpa using integral_mono (integrable_const (-M)) ((hg_slice_Lp x).integrable one_le_two)
        fun y ↦ (abs_le.mp (hgM (x, y))).1
    · simpa using integral_mono ((hg_slice_Lp x).integrable one_le_two) (integrable_const M)
        fun y ↦ (abs_le.mp (hgM (x, y))).2
  have hFG_int : Integrable (fun x ↦ F x * G x) μ := hF_Lp.integrable_mul hG_Lp
  have hcond_nonneg : 0 ≤ ∫ x, ((∫ y, f (x, y) * g (x, y) ∂ν) - F x * G x) ∂μ := by
    refine integral_nonneg fun x ↦ ?_
    have hslice_cov : 0 ≤ cov[fun y ↦ f (x, y), fun y ↦ g (x, y); ν] :=
      covariance_comp_nonneg_of_monotone (id : β → β) (f := fun y ↦ f (x, y))
        (g := fun y ↦ g (x, y))
        (fun y₁ y₂ hy ↦ hf (Prod.mk_le_mk.mpr ⟨le_rfl, hy⟩))
        (fun y₁ y₂ hy ↦ hg (Prod.mk_le_mk.mpr ⟨le_rfl, hy⟩))
        (hf_slice_Lp x) (hg_slice_Lp x)
    rw [covariance_eq_sub (hf_slice_Lp x) (hg_slice_Lp x)] at hslice_cov
    exact hslice_cov
  rw [integral_sub hfg_int.integral_prod_left hFG_int, ← integral_prod _ hfg_int] at hcond_nonneg
  have hFG_cov : 0 ≤ cov[F, G; μ] :=
    hμ hF_mono hG_mono hF_meas hG_meas hF_Lp hG_Lp
  rw [covariance_eq_sub hF_Lp hG_Lp, ← integral_prod f (hf_Lp.integrable one_le_two),
    ← integral_prod g (hg_Lp.integrable one_le_two)] at hFG_cov
  rw [covariance_eq_sub hf_Lp hg_Lp]
  change 0 ≤ (∫ z, f z * g z ∂(μ.prod ν)) - (∫ z, f z ∂(μ.prod ν)) * ∫ z, g z ∂(μ.prod ν)
  change 0 ≤ (∫ x, F x * G x ∂μ) - (∫ z, f z ∂(μ.prod ν)) * ∫ z, g z ∂(μ.prod ν) at hFG_cov
  linarith

/-- **Harris–Esary–Proschan–Walkup product theorem**: if the identity on a preordered measurable
space `α` is positively associated under a probability measure `μ`, and `ν` is any probability
measure on a linearly ordered measurable space `β`, then the identity on `α × β` is positively
associated under `μ.prod ν`. -/
theorem isAssociated_id_prod {α β : Type*} [Preorder α] [MeasurableSpace α]
    [LinearOrder β] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : IsAssociated (id : α → α) μ) :
    IsAssociated (id : α × β → α × β) (μ.prod ν) := by
  intro f g hf hg hfm hgm hf_Lp hg_Lp
  change 0 ≤ cov[f, g; μ.prod ν]
  change MemLp f 2 (μ.prod ν) at hf_Lp
  change MemLp g 2 (μ.prod ν) at hg_Lp
  set fn : ℕ → α × β → ℝ := fun n z ↦ clampNat n (f z)
  set gn : ℕ → α × β → ℝ := fun n z ↦ clampNat n (g z)
  have hfn_meas (n : ℕ) : Measurable (fn n) := (clampNat_measurable n).comp hfm
  have hgn_meas (n : ℕ) : Measurable (gn n) := (clampNat_measurable n).comp hgm
  have hclamp_mono (n : ℕ) : Monotone (clampNat n) :=
    fun _ _ h ↦ max_le_max le_rfl (min_le_min le_rfl h)
  have hcov_n (n : ℕ) : 0 ≤ cov[fn n, gn n; μ.prod ν] :=
    covariance_id_prod_nonneg_of_bdd hμ ((hclamp_mono n).comp hf)
      ((hclamp_mono n).comp hg) (hfn_meas n) (hgn_meas n)
      (fun z ↦ abs_clampNat_le_nat n (f z)) (fun z ↦ abs_clampNat_le_nat n (g z))
  have hfn_Lp (n : ℕ) : MemLp (fn n) 2 (μ.prod ν) :=
    MemLp.of_bound (hfn_meas n).aestronglyMeasurable n
      (.of_forall fun z ↦ by simpa using abs_clampNat_le_nat n (f z))
  have hgn_Lp (n : ℕ) : MemLp (gn n) 2 (μ.prod ν) :=
    MemLp.of_bound (hgn_meas n).aestronglyMeasurable n
      (.of_forall fun z ↦ by simpa using abs_clampNat_le_nat n (g z))
  have hlim_f : Tendsto (fun n ↦ ∫ z, fn n z ∂(μ.prod ν)) atTop
      (nhds (∫ z, f z ∂(μ.prod ν))) :=
    tendsto_integral_of_dominated_convergence (fun z ↦ ‖f z‖)
      (fun n ↦ (hfn_meas n).aestronglyMeasurable) (hf_Lp.integrable one_le_two).norm
      (fun n ↦ .of_forall fun z ↦ by simpa using abs_clampNat_le_abs n (f z))
      (.of_forall fun z ↦ tendsto_clampNat (f z))
  have hlim_g : Tendsto (fun n ↦ ∫ z, gn n z ∂(μ.prod ν)) atTop
      (nhds (∫ z, g z ∂(μ.prod ν))) :=
    tendsto_integral_of_dominated_convergence (fun z ↦ ‖g z‖)
      (fun n ↦ (hgn_meas n).aestronglyMeasurable) (hg_Lp.integrable one_le_two).norm
      (fun n ↦ .of_forall fun z ↦ by simpa using abs_clampNat_le_abs n (g z))
      (.of_forall fun z ↦ tendsto_clampNat (g z))
  have hlim_fg : Tendsto (fun n ↦ ∫ z, fn n z * gn n z ∂(μ.prod ν)) atTop
      (nhds (∫ z, f z * g z ∂(μ.prod ν))) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖f z * g z‖)
      (fun n ↦ ((hfn_meas n).mul (hgn_meas n)).aestronglyMeasurable)
      (hf_Lp.integrable_mul hg_Lp).norm (fun n ↦ .of_forall fun z ↦ ?_)
      (.of_forall fun z ↦ (tendsto_clampNat (f z)).mul (tendsto_clampNat (g z)))
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_clampNat_le_abs n (f z)) (abs_clampNat_le_abs n (g z))
      (abs_nonneg _) (abs_nonneg _)
  have hlim_cov : Tendsto (fun n ↦ cov[fn n, gn n; μ.prod ν]) atTop
      (nhds cov[f, g; μ.prod ν]) := by
    have heq : (fun n ↦ cov[fn n, gn n; μ.prod ν]) =
        fun n ↦ (∫ z, fn n z * gn n z ∂(μ.prod ν)) -
          (∫ z, fn n z ∂(μ.prod ν)) * ∫ z, gn n z ∂(μ.prod ν) := by
      ext n
      exact covariance_eq_sub (hfn_Lp n) (hgn_Lp n)
    rw [heq, covariance_eq_sub hf_Lp hg_Lp]
    exact hlim_fg.sub (hlim_f.mul hlim_g)
  exact ge_of_tendsto' hlim_cov hcov_n

/-- Any product of two probability measures on `ℝ` is positively associated on `ℝ × ℝ`. -/
theorem isAssociated_id_prod_real {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsAssociated (id : ℝ × ℝ → ℝ × ℝ) (μ.prod ν) :=
  isAssociated_id_prod (isAssociated_of_linearOrder id)

/-- Two independent `AEMeasurable` random variables taking values in linearly ordered measurable
spaces form a positively associated pair `(X, Y)`. -/
theorem IndepFun.isAssociated_prodMk {α β : Type*} [LinearOrder α] [MeasurableSpace α]
    [LinearOrder β] [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hXY : X ⟂ᵢ[μ] Y) (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) :
    IsAssociated (fun ω ↦ (X ω, Y ω)) μ := by
  rw [isAssociated_map_iff (hX.prodMk hY), hXY.map_prod_eq_prod_map_map hX hY]
  exact isAssociated_id_prod (isAssociated_of_linearOrder id)

/-- Any finite product of probability measures on a linearly ordered measurable space `α` is
positively associated on `Fin n → α` with the coordinatewise order. -/
theorem isAssociated_id_pi_of_linearOrder {α : Type*} [LinearOrder α] [MeasurableSpace α]
    {n : ℕ} (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)] :
    IsAssociated (id : (Fin n → α) → (Fin n → α)) (Measure.pi μ) := by
  induction n with
  | zero =>
    have hid : (id : (Fin 0 → α) → (Fin 0 → α)) = fun _ ↦ Fin.elim0 := by
      ext x i
      exact i.elim0
    rw [hid]
    exact isAssociated_const Fin.elim0
  | succ n ih =>
    let μ' : Fin n → Measure α := fun j ↦ μ j.succ
    have hprod : IsAssociated (id : (Fin n → α) × α → (Fin n → α) × α)
        ((Measure.pi μ').prod (μ 0)) :=
      isAssociated_id_prod (ih μ')
    let Φ : (Fin n → α) × α → Fin (n + 1) → α :=
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0).symm) ∘ Prod.swap
    have hΦ_meas : Measurable Φ :=
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0).symm.measurable).comp
        measurable_swap
    have hΦ_mono : Monotone Φ := by
      intro p q hpq k
      simp only [Φ, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply]
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simpa using hpq.2
      · simpa using hpq.1 j
    have hmp : MeasurePreserving Φ ((Measure.pi μ').prod (μ 0)) (Measure.pi μ) :=
      ((measurePreserving_piFinSuccAbove μ 0).symm).comp Measure.measurePreserving_swap
    have hΦ_assoc : IsAssociated Φ ((Measure.pi μ').prod (μ 0)) :=
      hprod.comp_monotone hΦ_mono hΦ_meas
    rwa [isAssociated_map_iff hmp.aemeasurable, hmp.map_eq] at hΦ_assoc

/-- **Esary–Proschan–Walkup theorem**: the coordinatewise product measure `Measure.pi μ` of `n`
independent real-valued probability distributions is positively associated on `Fin n → ℝ`. -/
theorem isAssociated_id_pi {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    IsAssociated (id : (Fin n → ℝ) → (Fin n → ℝ)) (Measure.pi μ) :=
  isAssociated_id_pi_of_linearOrder μ

/-- Mutually independent `AEMeasurable` random variables indexed by `Fin n` and valued in a
linearly ordered measurable space `α` form a positively associated random tuple. -/
theorem iIndepFun.isAssociated_pi_of_linearOrder {α : Type*} [LinearOrder α]
    [MeasurableSpace α] {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → α} (hX_indep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ) :
    IsAssociated (fun ω i ↦ X i ω) μ := by
  rw [isAssociated_map_iff (.of_eval hX), hX_indep.map_fun_eq_pi_map hX]
  exact isAssociated_id_pi_of_linearOrder (fun i ↦ μ.map (X i))

/-- Mutually independent `AEMeasurable` real-valued random variables indexed by `Fin n` form a
positively associated random vector in `Fin n → ℝ`. -/
theorem iIndepFun.isAssociated_pi {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ) :
    IsAssociated (fun ω i ↦ X i ω) μ :=
  hX_indep.isAssociated_pi_of_linearOrder hX

end PositiveAssociation

/-! ### 4. Nontrivial Two-Point Witnesses -/

section Witnesses

/-- The uniform probability measure `(2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)` on
`Bool`. -/
def fairBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

/-- Definitional unfolding of `ProbabilityTheory.fairBoolMeasure`. -/
theorem fairBoolMeasure_def :
    fairBoolMeasure = (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true) := by
  rfl

/-- `fairBoolMeasure` is a probability measure on `Bool`. -/
scoped instance instIsProbabilityMeasureFairBoolMeasure :
    IsProbabilityMeasure fairBoolMeasure where
  measure_univ := by
    rw [fairBoolMeasure, smul_apply, add_apply, Measure.dirac_apply_of_mem trivial,
      Measure.dirac_apply_of_mem trivial, smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- Integration against `fairBoolMeasure` averages a function over `false` and `true`. -/
@[simp, grind =]
theorem integral_fairBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairBoolMeasure = (f false + f true) / 2 := by
  rw [fairBoolMeasure, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Symmetric Rademacher random variable on `Bool`, mapping `false ↦ -1` and `true ↦ 1`. -/
def rademacherBool : Bool → ℝ
  | false => -1
  | true => 1

/-- Definitional formula for `ProbabilityTheory.rademacherBool` via `Bool.cond`. -/
theorem rademacherBool_def (b : Bool) :
    rademacherBool b = _root_.cond b 1 (-1) := by
  cases b <;> rfl

/-- Value of `rademacherBool` at `false`. -/
@[simp, grind =]
theorem rademacherBool_false : rademacherBool false = -1 := by
  rfl

/-- Value of `rademacherBool` at `true`. -/
@[simp, grind =]
theorem rademacherBool_true : rademacherBool true = 1 := by
  rfl

/-- `rademacherBool` is square-integrable under `fairBoolMeasure`. -/
theorem memLp_rademacherBool : MemLp rademacherBool 2 fairBoolMeasure := by
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall fun b ↦ ?_)
  cases b <;> simp

/-- `rademacherBool` is centered under `fairBoolMeasure`. -/
theorem integral_rademacherBool : ∫ b, rademacherBool b ∂fairBoolMeasure = 0 := by
  simp

/-- The Rademacher random variable on `Bool` has unit variance under `fairBoolMeasure`. -/
@[simp, grind =]
theorem variance_rademacherBool : Var[rademacherBool; fairBoolMeasure] = 1 := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable]
  simp

/-- The Rademacher random variable on `Bool` has strictly positive variance `1`. -/
theorem variance_rademacherBool_pos : 0 < Var[rademacherBool; fairBoolMeasure] := by
  simp

/-- Comonotonic Rademacher pair `(rademacherBool, rademacherBool)` is positively associated on
`Bool`. -/
theorem isAssociated_rademacherBool_self :
    IsAssociated (fun b ↦ (rademacherBool b, rademacherBool b)) fairBoolMeasure :=
  (isAssociated_of_linearOrder rademacherBool).comp_monotone (φ := fun x : ℝ ↦ (x, x))
    (fun _ _ h ↦ Prod.mk_le_mk.mpr ⟨h, h⟩) (measurable_id.prodMk measurable_id)

/-- The comonotonic Rademacher pair attains extremal Pearson correlation `+1`. -/
theorem pearsonCorr_rademacherBool_self :
    pearsonCorr rademacherBool rademacherBool fairBoolMeasure = 1 :=
  pearsonCorr_self memLp_rademacherBool variance_rademacherBool_pos

/-- Countermonotonic Rademacher pair `(rademacherBool, -rademacherBool)` is not positively
associated on `Bool`. -/
theorem not_isAssociated_rademacherBool_neg :
    ¬ IsAssociated (fun b ↦ (rademacherBool b, -rademacherBool b)) fairBoolMeasure := by
  intro h
  have hcov := h monotone_fst monotone_snd measurable_fst measurable_snd
    memLp_rademacherBool memLp_rademacherBool.neg
  change 0 ≤ cov[rademacherBool, -rademacherBool; fairBoolMeasure] at hcov
  rw [covariance_neg_right, covariance_self Measurable.of_discrete.aemeasurable,
    variance_rademacherBool] at hcov
  linarith

/-- The countermonotonic Rademacher pair attains extremal Pearson correlation `-1`. -/
theorem pearsonCorr_rademacherBool_neg :
    pearsonCorr rademacherBool (-rademacherBool) fairBoolMeasure = -1 :=
  pearsonCorr_neg_self memLp_rademacherBool variance_rademacherBool_pos

/-- Non-vacuity witness: there exists a positively associated `ℝ × ℝ`-valued random vector on the
nontrivial probability space `(Bool, fairBoolMeasure)`. -/
theorem exists_isAssociated_bool :
    ∃ Z : Bool → ℝ × ℝ, IsAssociated Z fairBoolMeasure :=
  ⟨fun b ↦ (rademacherBool b, rademacherBool b), isAssociated_rademacherBool_self⟩

/-- Non-tautology witness: there exists a non-associated `ℝ × ℝ`-valued random vector on the
nontrivial probability space `(Bool, fairBoolMeasure)`. -/
theorem exists_not_isAssociated_bool :
    ∃ Z : Bool → ℝ × ℝ, ¬ IsAssociated Z fairBoolMeasure :=
  ⟨fun b ↦ (rademacherBool b, -rademacherBool b), not_isAssociated_rademacherBool_neg⟩

end Witnesses

end ProbabilityTheory

end

end
