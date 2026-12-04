module

public import PaperLib.Statistics.HighDimensional.SparseRegression

import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Population Best Linear Prediction, Stacked Normal Equations, and Hilbert-Space Linear Innovations

This module develops two complementary layers of linear prediction theory for finite-dimensional
random vectors and two-sided $L^2(\mu)$ observation processes:

1. **Population best linear predictors, stacked normal equations, and empirical Gram risk**:
   extended-real Lebesgue mean-squared prediction risk
   (`ProbabilityTheory.populationPredictionRisk`), population best linear predictors
   (`ProbabilityTheory.IsBestLinearPredictor`) with coordinatewise $L^2(\mu)$ residuals,
   first-order orthogonality / normal equations
   (`ProbabilityTheory.IsBestLinearPredictor.integral_mul_residual_eq_zero`), stacked sample data
   and residual matrices (`ProbabilityTheory.stackedMatrix`,
   `ProbabilityTheory.stackedResidualMatrix`), stacked normal equations, joint concatenated
   processes (`ProbabilityTheory.jointProcess`), and stacked-matrix identities for
   `PaperLib.Matrix.empiricalGram` (`ProbabilityTheory.smul_empiricalGram_stackedMatrix`,
   `ProbabilityTheory.empiricalGram_stackedMatrix`, `ProbabilityTheory.empiricalGram_const_row`,
   `ProbabilityTheory.dotProduct_empiricalGram_stackedMatrix_mulVec_eq_norm_sq`).
2. **Hilbert-space past-observation subspaces and linear innovations in $L^2(\mu)$**:
   algebraic and closed past-observation subspaces (`ProbabilityTheory.pastObservationSubmodule`,
   `ProbabilityTheory.closedPastObservationSubmodule`), coordinatewise orthogonal-projection best
   linear predictors (`ProbabilityTheory.hilbertLinearPredictorLp`) and linear innovations
   (`ProbabilityTheory.hilbertLinearInnovationLp`), past orthogonality, mutual uncorrelatedness
   across distinct integer times (`ProbabilityTheory.hilbertLinearInnovationLp_inner_ne_eq_zero`),
   uniqueness characterizations (`ProbabilityTheory.eq_hilbertLinearPredictorLp_of_mem_of_orthog`,
   `ProbabilityTheory.eq_hilbertLinearInnovationLp_of_mem_of_orthog`), and nontrivial witnesses in
   `Lp ℝ 2 μ`.

## Main declarations

- `ProbabilityTheory.stackedMatrix`, `ProbabilityTheory.stackedResidualMatrix`,
  `ProbabilityTheory.jointProcess`.
- `ProbabilityTheory.smul_empiricalGram_stackedMatrix`,
  `ProbabilityTheory.empiricalGram_stackedMatrix`, `ProbabilityTheory.empiricalGram_const_row`,
  `ProbabilityTheory.dotProduct_empiricalGram_stackedMatrix_mulVec_eq_norm_sq`.
- `ProbabilityTheory.populationPredictionRisk`, `ProbabilityTheory.IsBestLinearPredictor`,
  `ProbabilityTheory.isBestLinearPredictor_iff`,
  `ProbabilityTheory.IsBestLinearPredictor.memLp_residual`,
  `ProbabilityTheory.IsBestLinearPredictor.risk_le`,
  `ProbabilityTheory.IsBestLinearPredictor.risk_lt_top`,
  `ProbabilityTheory.IsBestLinearPredictor.memLp_response`.
- `ProbabilityTheory.isBestLinearPredictor_one_of_eq`,
  `ProbabilityTheory.exists_isBestLinearPredictor_fin_two`,
  `ProbabilityTheory.exists_not_isBestLinearPredictor_fin_two`.
- `ProbabilityTheory.IsBestLinearPredictor.integral_mul_residual_eq_zero`,
  `ProbabilityTheory.integral_stackedMatrix_col_dotProduct_stackedResidualMatrix_col_eq_zero`,
  `ProbabilityTheory.integral_stackedMatrix_col_vecMul_sub_eq_zero`.
- `ProbabilityTheory.pastObservationSubmodule`, `ProbabilityTheory.closedPastObservationSubmodule`,
  `ProbabilityTheory.hilbertLinearPredictorLp`, `ProbabilityTheory.hilbertLinearInnovationLp`.
- `ProbabilityTheory.hilbertLinearPredictorLp_mem`,
  `ProbabilityTheory.hilbertLinearPredictorLp_add_innovation`,
  `ProbabilityTheory.hilbertLinearInnovationLp_mem_curr`,
  `ProbabilityTheory.hilbertLinearInnovationLp_inner_mem_eq_zero`,
  `ProbabilityTheory.hilbertLinearInnovationLp_inner_past_eq_zero`,
  `ProbabilityTheory.hilbertLinearInnovationLp_inner_ne_eq_zero`,
  `ProbabilityTheory.eq_hilbertLinearPredictorLp_of_mem_of_orthog`,
  `ProbabilityTheory.eq_hilbertLinearInnovationLp_of_mem_of_orthog`.
- `ProbabilityTheory.exists_hilbertLinearInnovationLp_ne_zero`,
  `ProbabilityTheory.exists_hilbertLinearInnovationLp_eq_zero`.
-/

@[expose] public section

section MatrixEmpiricalGramAndEuclideanNorm

open WithLp
open scoped Matrix

namespace Matrix

open PaperLib.Matrix (vecL2NormSq vecL2NormSq_def)

variable {p q : Type*}

/-- The coordinate squared $\ell_2$ norm `PaperLib.Matrix.vecL2NormSq v` agrees with the squared
Euclidean `PiLp 2` norm `‖toLp 2 v‖ ^ 2`. -/
lemma vecL2NormSq_eq_norm_toLp_sq [Fintype p] (v : p → ℝ) :
    vecL2NormSq v = ‖toLp 2 v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, vecL2NormSq_def]
  simp [Real.norm_eq_abs, sq_abs]

/-- Pointwise expansion of the residual squared Euclidean norm under a single-entry perturbation
$\Theta + t E_{i,j}$. -/
lemma norm_toLp_sq_perturb_single [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (x : p → ℝ) (y : q → ℝ) (Θ : Matrix p q ℝ) (i : p) (j : q) (t : ℝ) :
    ‖toLp 2 (y - (Θ + t • Matrix.single i j 1)ᵀ *ᵥ x)‖ ^ 2 =
      ‖toLp 2 (y - Θᵀ *ᵥ x)‖ ^ 2 +
        (-2 * t * (x i * (y - Θᵀ *ᵥ x) j) + t ^ 2 * (x i) ^ 2) := by
  rw [← vecL2NormSq_eq_norm_toLp_sq, vecL2NormSq_def,
    ← vecL2NormSq_eq_norm_toLp_sq, vecL2NormSq_def]
  have h_coord : ∀ j' : q,
      (y j' - ((Θ + t • Matrix.single i j 1)ᵀ *ᵥ x) j') ^ 2 =
        (y j' - (Θᵀ *ᵥ x) j') ^ 2 +
          if j' = j then -2 * t * (x i * (y j - (Θᵀ *ᵥ x) j)) + t ^ 2 * (x i) ^ 2 else 0 := by
    intro j'
    have h_mul : ((Θ + t • Matrix.single i j 1)ᵀ *ᵥ x) j' =
        (Θᵀ *ᵥ x) j' + if j' = j then t * x i else 0 := by
      simp only [transpose_add, add_mulVec, Pi.add_apply, transpose_smul, smul_mulVec,
        Pi.smul_apply, smul_eq_mul]
      congr 1
      split_ifs with hj
      · subst hj; simp [mulVec, dotProduct, Matrix.single]
      · simp [mulVec, dotProduct, Matrix.single, Ne.symm hj]
    rw [h_mul]
    split_ifs with hj
    · subst hj; ring
    · ring
  simp only [Pi.sub_apply]
  simp_rw [h_coord, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Matrix

end MatrixEmpiricalGramAndEuclideanNorm

section BestLinearPredictorAndStackedMatrices

open MeasureTheory WithLp
open scoped Matrix ENNReal

namespace ProbabilityTheory

variable {Ω ι τ p q : Type*}

private lemma eq_zero_of_forall_quad_nonneg {a b : ℝ}
    (h : ∀ t : ℝ, 0 ≤ -2 * t * a + t ^ 2 * b) : a = 0 := by
  by_cases hb : b ≤ 0
  · have h1 := h a
    have h2 : a ^ 2 * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hb
    nlinarith
  · push Not at hb
    have h2 : 0 ≤ b * (-2 * (a / b) * a + (a / b) ^ 2 * b) := mul_nonneg hb.le (h (a / b))
    have h3 : b * (-2 * (a / b) * a + (a / b) ^ 2 * b) = -(a ^ 2) := by field_simp; ring
    nlinarith

/-- The stacked data matrix $\mathbf{X}(\omega) \in \mathbb{R}^{\tau \times p}$ whose $(t, i)$ entry
is $X_t(\omega)_i$. -/
def stackedMatrix (X : τ → Ω → p → ℝ) (ω : Ω) : Matrix τ p ℝ :=
  Matrix.of fun t i ↦ X t ω i

/-- Definitional unfolding of `stackedMatrix` as `Matrix.of fun t i ↦ X t ω i`. -/
lemma stackedMatrix_def (X : τ → Ω → p → ℝ) (ω : Ω) :
    stackedMatrix X ω = Matrix.of fun t i ↦ X t ω i := rfl

/-- The `(t, i)` entry of `stackedMatrix X ω` is `X t ω i`. -/
@[simp, grind =] lemma stackedMatrix_apply (X : τ → Ω → p → ℝ) (ω : Ω) (t : τ) (i : p) :
    stackedMatrix X ω t i = X t ω i := rfl

/-- Row `t` of `stackedMatrix X ω` is the sample vector `X t ω`. -/
@[simp, grind =] lemma stackedMatrix_row (X : τ → Ω → p → ℝ) (ω : Ω) (t : τ) :
    (stackedMatrix X ω).row t = X t ω := rfl

/-- Column `i` of `stackedMatrix X ω` is the coordinate trajectory `t ↦ X t ω i`. -/
@[simp, grind =] lemma stackedMatrix_col (X : τ → Ω → p → ℝ) (ω : Ω) (i : p) :
    (stackedMatrix X ω).col i = fun t ↦ X t ω i := rfl

/-- Entry `t` of `stackedMatrix X ω *ᵥ v` is the dot product `X t ω ⬝ᵥ v`. -/
@[simp, grind =] lemma stackedMatrix_mulVec_apply [Fintype p]
    (X : τ → Ω → p → ℝ) (ω : Ω) (v : p → ℝ) (t : τ) :
    (stackedMatrix X ω *ᵥ v) t = X t ω ⬝ᵥ v := rfl

/-- The stacked matrix of residuals $\mathbf{W}(\omega) := \mathbf{Y}(\omega) -
\mathbf{X}(\omega)\Theta^\star \in \mathbb{R}^{\tau \times q}$. -/
def stackedResidualMatrix [Fintype p]
    (X : τ → Ω → p → ℝ) (Y : τ → Ω → q → ℝ) (Θ_star : Matrix p q ℝ) (ω : Ω) : Matrix τ q ℝ :=
  stackedMatrix Y ω - stackedMatrix X ω * Θ_star

/-- Definitional unfolding of `stackedResidualMatrix` as
`stackedMatrix Y ω - stackedMatrix X ω * Θ_star`. -/
lemma stackedResidualMatrix_def [Fintype p]
    (X : τ → Ω → p → ℝ) (Y : τ → Ω → q → ℝ) (Θ_star : Matrix p q ℝ) (ω : Ω) :
    stackedResidualMatrix X Y Θ_star ω = stackedMatrix Y ω - stackedMatrix X ω * Θ_star := rfl

/-- Entry `(t, j)` of `stackedResidualMatrix X Y Θ_star ω` is `(Y t ω - Θ_starᵀ *ᵥ X t ω) j`. -/
@[simp, grind =] lemma stackedResidualMatrix_apply [Fintype p]
    (X : τ → Ω → p → ℝ) (Y : τ → Ω → q → ℝ) (Θ_star : Matrix p q ℝ) (ω : Ω) (t : τ) (j : q) :
    stackedResidualMatrix X Y Θ_star ω t j = (Y t ω - Θ_starᵀ *ᵥ X t ω) j := by
  simp only [stackedResidualMatrix, Matrix.sub_apply, stackedMatrix_apply, Matrix.mul_apply,
    Pi.sub_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_comm]

/-- Row `t` of `stackedResidualMatrix X Y Θ_star ω` is the residual `Y t ω - Θ_starᵀ *ᵥ X t ω`. -/
@[simp, grind =] lemma stackedResidualMatrix_row [Fintype p]
    (X : τ → Ω → p → ℝ) (Y : τ → Ω → q → ℝ) (Θ_star : Matrix p q ℝ) (ω : Ω) (t : τ) :
    (stackedResidualMatrix X Y Θ_star ω).row t = Y t ω - Θ_starᵀ *ᵥ X t ω := by
  ext j; exact stackedResidualMatrix_apply X Y Θ_star ω t j

/-- Column $j$ of the stacked residual matrix $\mathbf{W}(\omega)$ equals
$\mathbf{Y}(\omega)_{:j} - \mathbf{X}(\omega) \Theta^\star_{:j}$. -/
lemma stackedResidualMatrix_col [Fintype p]
    (X : τ → Ω → p → ℝ) (Y : τ → Ω → q → ℝ) (Θ_star : Matrix p q ℝ) (ω : Ω) (j : q) :
    (stackedResidualMatrix X Y Θ_star ω).col j =
      (stackedMatrix Y ω).col j - stackedMatrix X ω *ᵥ Θ_star.col j := by
  ext t; simp [stackedResidualMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- The joint vector process $(X_t; Y_t) : \iota \to \Omega \to (p \oplus q) \to \mathbb{R}$
obtained by concatenating $X_t(\omega) \in \mathbb{R}^p$ and $Y_t(\omega) \in \mathbb{R}^q$. -/
def jointProcess (X : ι → Ω → p → ℝ) (Y : ι → Ω → q → ℝ) : ι → Ω → p ⊕ q → ℝ :=
  fun t ω ↦ Sum.elim (X t ω) (Y t ω)

/-- Definitional unfolding of `jointProcess` via `Sum.elim`. -/
lemma jointProcess_def (X : ι → Ω → p → ℝ) (Y : ι → Ω → q → ℝ) :
    jointProcess X Y = fun t ω ↦ Sum.elim (X t ω) (Y t ω) := rfl

/-- Left-block evaluation of `jointProcess X Y` recovers `X`. -/
@[simp, grind =] lemma jointProcess_inl (X : ι → Ω → p → ℝ) (Y : ι → Ω → q → ℝ)
    (t : ι) (ω : Ω) (i : p) : jointProcess X Y t ω (Sum.inl i) = X t ω i := rfl

/-- Right-block evaluation of `jointProcess X Y` recovers `Y`. -/
@[simp, grind =] lemma jointProcess_inr (X : ι → Ω → p → ℝ) (Y : ι → Ω → q → ℝ)
    (t : ι) (ω : Ω) (j : q) : jointProcess X Y t ω (Sum.inr j) = Y t ω j := rfl

/-- Over a nonempty finite sample index type $\tau$, clearing $|\tau|$ in
`PaperLib.Matrix.empiricalGram (stackedMatrix X ω)` yields
$\mathbf{X}(\omega)^\top \mathbf{X}(\omega)$. -/
theorem smul_empiricalGram_stackedMatrix [Fintype τ] [Nonempty τ]
    (X : τ → Ω → p → ℝ) (ω : Ω) :
    (Fintype.card τ : ℝ) • PaperLib.Matrix.empiricalGram (stackedMatrix X ω) =
      (stackedMatrix X ω)ᵀ * stackedMatrix X ω := by
  have hcard : (Fintype.card τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [PaperLib.Matrix.empiricalGram_def, one_div, smul_inv_smul₀ hcard]

/-- Over a finite sample index type $\tau$, the empirical Gram matrix of `stackedMatrix X ω` equals
$|\tau|^{-1} \mathbf{X}(\omega)^\top \mathbf{X}(\omega)$. -/
theorem empiricalGram_stackedMatrix [Fintype τ] (X : τ → Ω → p → ℝ) (ω : Ω) :
    PaperLib.Matrix.empiricalGram (stackedMatrix X ω) =
      (Fintype.card τ : ℝ)⁻¹ • ((stackedMatrix X ω)ᵀ * stackedMatrix X ω) := by
  rw [PaperLib.Matrix.empiricalGram_def, one_div]

/-- Over a nonempty finite sample index type $\tau$, the empirical Gram matrix of a matrix with
constant row $c \in \mathbb{R}^p$ equals the rank-one outer product $c c^\top$. -/
theorem empiricalGram_const_row [Fintype τ] [Nonempty τ] (c : p → ℝ) :
    PaperLib.Matrix.empiricalGram (Matrix.of fun (_ : τ) (i : p) ↦ c i) = Matrix.vecMulVec c c := by
  have hcard : (Fintype.card τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i j
  rw [PaperLib.Matrix.empiricalGram_apply, Matrix.vecMulVec_apply]
  simp only [Matrix.of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Over a finite sample index type $\tau$, the empirical Gram quadratic form of
`stackedMatrix X ω` at $v \in \mathbb{R}^p$ equals $|\tau|^{-1} \|\mathbf{X}(\omega) v\|_2^2$. -/
theorem dotProduct_empiricalGram_stackedMatrix_mulVec_eq_norm_sq [Fintype τ] [Fintype p]
    (X : τ → Ω → p → ℝ) (ω : Ω) (v : p → ℝ) :
    v ⬝ᵥ (PaperLib.Matrix.empiricalGram (stackedMatrix X ω) *ᵥ v) =
      (Fintype.card τ : ℝ)⁻¹ * ‖toLp 2 (stackedMatrix X ω *ᵥ v)‖ ^ 2 := by
  rw [← PaperLib.Matrix.designNormSq_eq_dotProduct_empiricalGram, PaperLib.Matrix.designNormSq_def,
    one_div, ← Matrix.vecL2NormSq_eq_norm_toLp_sq, PaperLib.Matrix.vecL2NormSq_def]

variable [MeasurableSpace Ω]

/-- Extended Lebesgue population prediction risk
$\mathcal{R}_{X,Y,\mu}(\Theta) := \int_\Omega \|Y(\omega) - \Theta^\top X(\omega)\|_2^2\,d\mu \in
[0, \infty]$ of a parameter matrix $\Theta \in \mathbb{R}^{p \times q}$. -/
noncomputable def populationPredictionRisk [Fintype p] [Fintype q]
    (X : Ω → p → ℝ) (Y : Ω → q → ℝ) (μ : Measure Ω) (Θ : Matrix p q ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (‖toLp 2 (Y ω - Θᵀ *ᵥ X ω)‖ ^ 2) ∂μ

/-- Evaluation of `populationPredictionRisk` as the extended Lebesgue integral of
$\|Y(\omega) - \Theta^\top X(\omega)\|_2^2$. -/
@[simp, grind =] lemma populationPredictionRisk_apply [Fintype p] [Fintype q]
    (X : Ω → p → ℝ) (Y : Ω → q → ℝ) (μ : Measure Ω) (Θ : Matrix p q ℝ) :
    populationPredictionRisk X Y μ Θ =
      ∫⁻ ω, ENNReal.ofReal (‖toLp 2 (Y ω - Θᵀ *ᵥ X ω)‖ ^ 2) ∂μ := rfl

/-- The population prediction risk equals the extended Lebesgue integral of the sum of squared
coordinate residuals $\sum_{j \in q} (Y(\omega)_j - (\Theta^\top X(\omega))_j)^2$. -/
lemma populationPredictionRisk_eq_lintegral_sum_sq [Fintype p] [Fintype q]
    (X : Ω → p → ℝ) (Y : Ω → q → ℝ) (μ : Measure Ω) (Θ : Matrix p q ℝ) :
    populationPredictionRisk X Y μ Θ =
      ∫⁻ ω, ENNReal.ofReal (∑ j : q, (Y ω j - (Θᵀ *ᵥ X ω) j) ^ 2) ∂μ := by
  rw [populationPredictionRisk_apply]
  congr 1 with ω
  rw [← Matrix.vecL2NormSq_eq_norm_toLp_sq, PaperLib.Matrix.vecL2NormSq_def]
  rfl

/-- If all coordinates of $X$ and $Y$ belong to $L^2(\mu)$, then each coordinate of the residual
$Y - \Theta^\top X$ belongs to $L^2(\mu)$. -/
lemma memLp_two_residual_coord [Fintype p] {X : Ω → p → ℝ} {Y : Ω → q → ℝ} {μ : Measure Ω}
    (hX : ∀ i : p, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j : q, MemLp (fun ω ↦ Y ω j) 2 μ)
    (Θ : Matrix p q ℝ) (j : q) :
    MemLp (fun ω ↦ (Y ω - Θᵀ *ᵥ X ω) j) 2 μ :=
  (hY j).sub (by
    simpa [Matrix.mulVec, dotProduct] using
      memLp_finsetSum Finset.univ fun i _ ↦ (hX i).const_mul (Θᵀ j i))

/-- If every coordinate of $R : \Omega \to \mathbb{R}^q$ belongs to $L^2(\mu)$, then the squared
Euclidean norm $\omega \mapsto \|R(\omega)\|_2^2$ is Bochner integrable. -/
lemma integrable_norm_toLp_two_sq_of_memLp [Fintype q] {R : Ω → q → ℝ} {μ : Measure Ω}
    (hR : ∀ j : q, MemLp (fun ω ↦ R ω j) 2 μ) :
    Integrable (fun ω ↦ ‖toLp 2 (R ω)‖ ^ 2) μ := by
  simp_rw [← Matrix.vecL2NormSq_eq_norm_toLp_sq, PaperLib.Matrix.vecL2NormSq_def]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    (memLp_two_iff_integrable_sq (hR j).aestronglyMeasurable).mp (hR j)

/-- When every coordinate of the residual $Y - \Theta^\top X$ belongs to $L^2(\mu)$, the extended
population prediction risk equals `ENNReal.ofReal` of the Bochner integral
$\int_\Omega \|Y(\omega) - \Theta^\top X(\omega)\|_2^2\,d\mu(\omega)$. -/
lemma populationPredictionRisk_eq_ofReal_integral [Fintype p] [Fintype q]
    {X : Ω → p → ℝ} {Y : Ω → q → ℝ} {μ : Measure Ω} {Θ : Matrix p q ℝ}
    (hR : ∀ j : q, MemLp (fun ω ↦ (Y ω - Θᵀ *ᵥ X ω) j) 2 μ) :
    populationPredictionRisk X Y μ Θ =
      ENNReal.ofReal (∫ ω, ‖toLp 2 (Y ω - Θᵀ *ᵥ X ω)‖ ^ 2 ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_norm_toLp_two_sq_of_memLp hR)
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm

/-- When every coordinate of the residual $Y - \Theta^\top X$ belongs to $L^2(\mu)$, the population
prediction risk is strictly less than $\infty$. -/
lemma populationPredictionRisk_lt_top [Fintype p] [Fintype q]
    {X : Ω → p → ℝ} {Y : Ω → q → ℝ} {μ : Measure Ω} {Θ : Matrix p q ℝ}
    (hR : ∀ j : q, MemLp (fun ω ↦ (Y ω - Θᵀ *ᵥ X ω) j) 2 μ) :
    populationPredictionRisk X Y μ Θ < ⊤ := by
  rw [populationPredictionRisk_eq_ofReal_integral hR]
  exact ENNReal.ofReal_lt_top

/-- When every coordinate of the residual $Y - \Theta^\top X$ belongs to $L^2(\mu)$, the real
projection `(populationPredictionRisk X Y μ Θ).toReal` equals the Bochner integral
$\int_\Omega \|Y(\omega) - \Theta^\top X(\omega)\|_2^2\,d\mu(\omega)$. -/
lemma toReal_populationPredictionRisk [Fintype p] [Fintype q]
    {X : Ω → p → ℝ} {Y : Ω → q → ℝ} {μ : Measure Ω} {Θ : Matrix p q ℝ}
    (hR : ∀ j : q, MemLp (fun ω ↦ (Y ω - Θᵀ *ᵥ X ω) j) 2 μ) :
    (populationPredictionRisk X Y μ Θ).toReal = ∫ ω, ‖toLp 2 (Y ω - Θᵀ *ᵥ X ω)‖ ^ 2 ∂μ := by
  rw [populationPredictionRisk_eq_ofReal_integral hR,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- The real projection `(populationPredictionRisk X Y μ Θ).toReal` is always nonnegative. -/
lemma toReal_populationPredictionRisk_nonneg [Fintype p] [Fintype q]
    (X : Ω → p → ℝ) (Y : Ω → q → ℝ) (μ : Measure Ω) (Θ : Matrix p q ℝ) :
    0 ≤ (populationPredictionRisk X Y μ Θ).toReal :=
  ENNReal.toReal_nonneg

/-- A parameter matrix $\Theta^\star \in \mathbb{R}^{p \times q}$ is a population best linear
predictor of $Y$ given $X$ under $\mu$ if every coordinate of the residual
$Y - (\Theta^\star)^\top X$ belongs to $L^2(\mu)$ and $\Theta^\star$ minimizes
`populationPredictionRisk X Y μ`. -/
def IsBestLinearPredictor [Fintype p] [Fintype q]
    (X : Ω → p → ℝ) (Y : Ω → q → ℝ) (μ : Measure Ω) (Θ_star : Matrix p q ℝ) : Prop :=
  (∀ j : q, MemLp (fun ω ↦ (Y ω - Θ_starᵀ *ᵥ X ω) j) 2 μ) ∧
    ∀ Θ : Matrix p q ℝ, populationPredictionRisk X Y μ Θ_star ≤ populationPredictionRisk X Y μ Θ

/-- Definitional characterization of `IsBestLinearPredictor`: coordinatewise $L^2(\mu)$ residuals
and global minimization of `populationPredictionRisk`. -/
@[simp, grind =] lemma isBestLinearPredictor_iff [Fintype p] [Fintype q]
    {X : Ω → p → ℝ} {Y : Ω → q → ℝ} {μ : Measure Ω} {Θ_star : Matrix p q ℝ} :
    IsBestLinearPredictor X Y μ Θ_star ↔
      (∀ j : q, MemLp (fun ω ↦ (Y ω - Θ_starᵀ *ᵥ X ω) j) 2 μ) ∧
        ∀ Θ : Matrix p q ℝ,
          populationPredictionRisk X Y μ Θ_star ≤ populationPredictionRisk X Y μ Θ := Iff.rfl

/-- Coordinatewise $L^2(\mu)$ integrability of the optimal residual $Y - (\Theta^\star)^\top X$. -/
lemma IsBestLinearPredictor.memLp_residual [Fintype p] [Fintype q]
    {X : Ω → p → ℝ} {Y : Ω → q → ℝ} {μ : Measure Ω} {Θ_star : Matrix p q ℝ}
    (hΘ : IsBestLinearPredictor X Y μ Θ_star) (j : q) :
    MemLp (fun ω ↦ (Y ω - Θ_starᵀ *ᵥ X ω) j) 2 μ :=
  hΘ.1 j

/-- Global risk optimality of a population best linear predictor $\Theta^\star$. -/
lemma IsBestLinearPredictor.risk_le [Fintype p] [Fintype q]
    {X : Ω → p → ℝ} {Y : Ω → q → ℝ} {μ : Measure Ω} {Θ_star : Matrix p q ℝ}
    (hΘ : IsBestLinearPredictor X Y μ Θ_star) (Θ : Matrix p q ℝ) :
    populationPredictionRisk X Y μ Θ_star ≤ populationPredictionRisk X Y μ Θ :=
  hΘ.2 Θ

/-- Every population best linear predictor achieves finite prediction risk ($< \infty$). -/
lemma IsBestLinearPredictor.risk_lt_top [Fintype p] [Fintype q]
    {X : Ω → p → ℝ} {Y : Ω → q → ℝ} {μ : Measure Ω} {Θ_star : Matrix p q ℝ}
    (hΘ : IsBestLinearPredictor X Y μ Θ_star) :
    populationPredictionRisk X Y μ Θ_star < ⊤ :=
  populationPredictionRisk_lt_top hΘ.memLp_residual

/-- If $\Theta^\star$ is a population best linear predictor of $Y$ from $X$ and all coordinates of
$X$ belong to $L^2(\mu)$, then all coordinates of $Y$ belong to $L^2(\mu)$. -/
lemma IsBestLinearPredictor.memLp_response [Fintype p] [Fintype q]
    {X : Ω → p → ℝ} {Y : Ω → q → ℝ} {μ : Measure Ω} {Θ_star : Matrix p q ℝ}
    (hΘ : IsBestLinearPredictor X Y μ Θ_star)
    (hX : ∀ i : p, MemLp (fun ω ↦ X ω i) 2 μ) (j : q) :
    MemLp (fun ω ↦ Y ω j) 2 μ := by
  have h_eq : (fun ω ↦ Y ω j) =
      fun ω ↦ (Y ω - Θ_starᵀ *ᵥ X ω) j + ((fun i ↦ Θ_star i j) ⬝ᵥ X ω) := by
    ext ω; simp [Matrix.mulVec]
  rw [h_eq]
  exact (hΘ.memLp_residual j).add (by
    simpa [dotProduct] using memLp_finsetSum Finset.univ fun i _ ↦ (hX i).const_mul (Θ_star i j))

/-- Whenever $Y = X$, the identity matrix $I_p$ achieves zero prediction risk with identically zero
residual and is therefore a population best linear predictor. -/
lemma isBestLinearPredictor_one_of_eq [Fintype p] [DecidableEq p]
    (X : Ω → p → ℝ) (μ : Measure Ω) :
    IsBestLinearPredictor X X μ 1 := by
  refine ⟨fun j ↦ ?_, fun Θ ↦ ?_⟩ <;> simp [populationPredictionRisk]

private lemma hres_fin_two (b : Bool) :
    (fun _ : Fin 2 ↦ if b then (2 : ℝ) else -2) -
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *ᵥ
        (fun _ : Fin 2 ↦ if b then (1 : ℝ) else -1) = 0 := by
  ext j
  simp only [Pi.sub_apply, Pi.zero_apply, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Non-vacuity witness: `IsBestLinearPredictor` is satisfiable on the nontrivial sample space
`Bool` and nontrivial dimension `Fin 2` with non-constant random vectors and non-identity optimal
predictor $\Theta^\star = 2 I_2$. -/
theorem exists_isBestLinearPredictor_fin_two :
    ∃ Θ_star : Matrix (Fin 2) (Fin 2) ℝ,
      IsBestLinearPredictor (fun b : Bool ↦ fun _ : Fin 2 ↦ if b then (1 : ℝ) else -1)
        (fun b : Bool ↦ fun _ : Fin 2 ↦ if b then (2 : ℝ) else -2)
        (Measure.dirac true + Measure.dirac false) Θ_star := by
  refine ⟨(2 : ℝ) • 1, fun j ↦ ?_, fun Θ ↦ ?_⟩
  · simp_rw [hres_fin_two, Pi.zero_apply]; exact MemLp.zero
  · simp_rw [populationPredictionRisk_apply, hres_fin_two]; simp

/-- Non-tautology witness: `IsBestLinearPredictor` does not hold for every parameter matrix
$\Theta^\star$ on `Bool` and `Fin 2`. -/
theorem exists_not_isBestLinearPredictor_fin_two :
    ∃ Θ_star : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ IsBestLinearPredictor (fun b : Bool ↦ fun _ : Fin 2 ↦ if b then (1 : ℝ) else -1)
        (fun b : Bool ↦ fun _ : Fin 2 ↦ if b then (2 : ℝ) else -2)
        (Measure.dirac true + Measure.dirac false) Θ_star := by
  refine ⟨0, fun h0_blp ↦ ?_⟩
  have hle := h0_blp.risk_le ((2 : ℝ) • 1)
  have h2 : populationPredictionRisk
      (fun b : Bool ↦ fun _ : Fin 2 ↦ if b then (1 : ℝ) else -1)
      (fun b : Bool ↦ fun _ : Fin 2 ↦ if b then (2 : ℝ) else -2)
      (Measure.dirac true + Measure.dirac false) ((2 : ℝ) • 1) = 0 := by
    simp_rw [populationPredictionRisk_apply, hres_fin_two]; simp
  have hnorm : ∀ b : Bool,
      ‖toLp 2 ((fun _ : Fin 2 ↦ if b then (2 : ℝ) else -2) -
        (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ
          (fun _ : Fin 2 ↦ if b then (1 : ℝ) else -1))‖ ^ 2 = 8 := by
    intro b
    rw [Matrix.transpose_zero, Matrix.zero_mulVec, sub_zero,
      ← Matrix.vecL2NormSq_eq_norm_toLp_sq, PaperLib.Matrix.vecL2NormSq_def]
    cases b <;> norm_num
  have h0 : populationPredictionRisk
      (fun b : Bool ↦ fun _ : Fin 2 ↦ if b then (1 : ℝ) else -1)
      (fun b : Bool ↦ fun _ : Fin 2 ↦ if b then (2 : ℝ) else -2)
      (Measure.dirac true + Measure.dirac false) 0 = 16 := by
    simp_rw [populationPredictionRisk_apply, hnorm]
    norm_num [lintegral_add_right_eq_self]
  rw [h0, h2] at hle
  norm_num at hle

/-- First-order optimality (normal equations) for a population best linear predictor: if
$\Theta^\star$ is a population best linear predictor of $Y$ from $X$ under $\mu$ and every
coordinate of $X$ belongs to $L^2(\mu)$, then for every $i \in p$ and $j \in q$,
$\int_\Omega X(\omega)_i (Y(\omega) - (\Theta^\star)^\top X(\omega))_j\,d\mu(\omega) = 0$. -/
theorem IsBestLinearPredictor.integral_mul_residual_eq_zero [Fintype p] [Fintype q]
    {X : Ω → p → ℝ} {Y : Ω → q → ℝ} {μ : Measure Ω} {Θ_star : Matrix p q ℝ}
    (hΘ : IsBestLinearPredictor X Y μ Θ_star)
    (hX : ∀ i : p, MemLp (fun ω ↦ X ω i) 2 μ) (i : p) (j : q) :
    ∫ ω, X ω i * (Y ω - Θ_starᵀ *ᵥ X ω) j ∂μ = 0 := by
  classical
  have hY : ∀ j' : q, MemLp (fun ω ↦ Y ω j') 2 μ := hΘ.memLp_response hX
  have hR_int : Integrable (fun ω ↦ ‖toLp 2 (Y ω - Θ_starᵀ *ᵥ X ω)‖ ^ 2) μ :=
    integrable_norm_toLp_two_sq_of_memLp hΘ.memLp_residual
  have hXR_int : Integrable (fun ω ↦ X ω i * (Y ω - Θ_starᵀ *ᵥ X ω) j) μ :=
    (hX i).integrable_mul (hΘ.memLp_residual j)
  have hX2_int : Integrable (fun ω ↦ (X ω i) ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hX i).aestronglyMeasurable).mp (hX i)
  refine eq_zero_of_forall_quad_nonneg (b := ∫ ω, (X ω i) ^ 2 ∂μ) fun t ↦ ?_
  set Θ_t := Θ_star + t • Matrix.single i j (1 : ℝ)
  have hle_enn := hΘ.risk_le Θ_t
  rw [populationPredictionRisk_eq_ofReal_integral hΘ.memLp_residual,
    populationPredictionRisk_eq_ofReal_integral (memLp_two_residual_coord hX hY Θ_t)] at hle_enn
  have hle : (∫ ω, ‖toLp 2 (Y ω - Θ_starᵀ *ᵥ X ω)‖ ^ 2 ∂μ) ≤
      ∫ ω, ‖toLp 2 (Y ω - Θ_tᵀ *ᵥ X ω)‖ ^ 2 ∂μ :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hle_enn
  simp_rw [Θ_t, Matrix.norm_toLp_sq_perturb_single] at hle
  have h_pert_int : Integrable
      (fun ω ↦ -2 * t * (X ω i * (Y ω - Θ_starᵀ *ᵥ X ω) j) + t ^ 2 * (X ω i) ^ 2) μ :=
    (hXR_int.const_mul (-2 * t)).add (hX2_int.const_mul (t ^ 2))
  rw [integral_add hR_int h_pert_int,
    integral_add (hXR_int.const_mul (-2 * t)) (hX2_int.const_mul (t ^ 2)),
    integral_const_mul, integral_const_mul] at hle
  linarith

/-- Stacked normal equations (column inner-product form): if $\Theta^\star$ is a population best
linear predictor of $Y_t$ given $X_t$ at every sample index $t \in \tau$ and each coordinate of
$X_t$ belongs to $L^2(\mu)$, then for all $i \in p$ and $j \in q$,
$\int_\Omega (\mathbf{X}(\omega)_{:i})^\top \mathbf{W}(\omega)_{:j}\,d\mu(\omega) = 0$. -/
theorem integral_stackedMatrix_col_dotProduct_stackedResidualMatrix_col_eq_zero
    [Fintype τ] [Fintype p] [Fintype q]
    {X : τ → Ω → p → ℝ} {Y : τ → Ω → q → ℝ} {μ : Measure Ω} {Θ_star : Matrix p q ℝ}
    (hΘ : ∀ t : τ, IsBestLinearPredictor (X t) (Y t) μ Θ_star)
    (hX : ∀ (t : τ) (i : p), MemLp (fun ω ↦ X t ω i) 2 μ) (i : p) (j : q) :
    ∫ ω, (stackedMatrix X ω).col i ⬝ᵥ (stackedResidualMatrix X Y Θ_star ω).col j ∂μ = 0 := by
  have h_int : ∀ t : τ, Integrable (fun ω ↦ X t ω i * (Y t ω - Θ_starᵀ *ᵥ X t ω) j) μ :=
    fun t ↦ (hX t i).integrable_mul ((hΘ t).memLp_residual j)
  have h_eq : (fun ω ↦ (stackedMatrix X ω).col i ⬝ᵥ (stackedResidualMatrix X Y Θ_star ω).col j) =
      fun ω ↦ ∑ t : τ, X t ω i * (Y t ω - Θ_starᵀ *ᵥ X t ω) j := by ext ω; simp [dotProduct]
  rw [h_eq, integral_finsetSum Finset.univ fun t _ ↦ h_int t]
  exact Finset.sum_eq_zero fun t _ ↦ (hΘ t).integral_mul_residual_eq_zero (hX t) i j

/-- Stacked normal equations (row-vector form): if $\Theta^\star$ is a population best linear
predictor of $Y_t$ given $X_t$ at every sample index $t \in \tau$ and each coordinate of $X_t$
belongs to $L^2(\mu)$, then for every $i \in p$,
$\int_\Omega (\mathbf{X}(\omega)_{:i})^\top (\mathbf{Y}(\omega) - \mathbf{X}(\omega)\Theta^\star)\,
d\mu(\omega) = 0$. -/
theorem integral_stackedMatrix_col_vecMul_sub_eq_zero
    [Fintype τ] [Fintype p] [Fintype q]
    {X : τ → Ω → p → ℝ} {Y : τ → Ω → q → ℝ} {μ : Measure Ω} {Θ_star : Matrix p q ℝ}
    (hΘ : ∀ t : τ, IsBestLinearPredictor (X t) (Y t) μ Θ_star)
    (hX : ∀ (t : τ) (i : p), MemLp (fun ω ↦ X t ω i) 2 μ) (i : p) :
    ∫ ω, (stackedMatrix X ω).col i ᵥ*
      (stackedMatrix Y ω - stackedMatrix X ω * Θ_star) ∂μ = 0 := by
  have h_col : ∀ (ω : Ω) (j : q),
      ((stackedMatrix X ω).col i ᵥ*
        (stackedMatrix Y ω - stackedMatrix X ω * Θ_star)) j =
        (stackedMatrix X ω).col i ⬝ᵥ (stackedResidualMatrix X Y Θ_star ω).col j :=
    fun _ _ ↦ rfl
  have h_int_t : ∀ (t : τ) (j : q),
      Integrable (fun ω ↦ X t ω i * (Y t ω - Θ_starᵀ *ᵥ X t ω) j) μ :=
    fun t j ↦ (hX t i).integrable_mul ((hΘ t).memLp_residual j)
  have h_int : ∀ j : q, Integrable
      (fun ω ↦ ((stackedMatrix X ω).col i ᵥ*
        (stackedMatrix Y ω - stackedMatrix X ω * Θ_star)) j) μ := by
    intro j
    have h_eq : (fun ω ↦ ((stackedMatrix X ω).col i ᵥ*
        (stackedMatrix Y ω - stackedMatrix X ω * Θ_star)) j) =
        fun ω ↦ ∑ t : τ, X t ω i * (Y t ω - Θ_starᵀ *ᵥ X t ω) j := by
      ext ω; rw [h_col]; simp [dotProduct]
    rw [h_eq]
    exact integrable_finsetSum Finset.univ fun t _ ↦ h_int_t t j
  ext j
  rw [eval_integral h_int j]
  simp_rw [h_col]
  exact integral_stackedMatrix_col_dotProduct_stackedResidualMatrix_col_eq_zero hΘ hX i j

end ProbabilityTheory

end BestLinearPredictorAndStackedMatrices

section HilbertSpaceLinearInnovations

open MeasureTheory Submodule
open scoped InnerProductSpace

namespace ProbabilityTheory

variable {Ω d : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Algebraic past-observation subspace
$\mathcal{S}_n^Y := \mathrm{span}_{\mathbb{R}}\{Y_k(j) : k \le n,\; j \in d\} \subseteq L^2(\mu)$
generated by the coordinates of a two-sided $L^2(\mu)$ observation process up to time
$n \in \mathbb{Z}$. -/
noncomputable def pastObservationSubmodule (Y : ℤ → d → Lp ℝ 2 μ) (n : ℤ) :
    Submodule ℝ (Lp ℝ 2 μ) :=
  span ℝ {f : Lp ℝ 2 μ | ∃ k : ℤ, k ≤ n ∧ ∃ j : d, f = Y k j}

/-- Definitional unfolding of `pastObservationSubmodule` as the $\mathbb{R}$-linear span of
coordinates $Y_k(j)$ with $k \le n$. -/
lemma pastObservationSubmodule_def (Y : ℤ → d → Lp ℝ 2 μ) (n : ℤ) :
    pastObservationSubmodule Y n =
      span ℝ {f : Lp ℝ 2 μ | ∃ k : ℤ, k ≤ n ∧ ∃ j : d, f = Y k j} := rfl

/-- The algebraic past-observation subspace of the identically zero process is `⊥`. -/
@[simp, grind =] lemma pastObservationSubmodule_zero (n : ℤ) :
    pastObservationSubmodule (0 : ℤ → d → Lp ℝ 2 μ) n = ⊥ := by
  rw [pastObservationSubmodule_def, span_eq_bot]; rintro f ⟨_, _, _, rfl⟩; rfl

/-- Every observation coordinate $Y_k(j)$ with $k \le n$ belongs to
`ProbabilityTheory.pastObservationSubmodule Y n`. -/
lemma mem_pastObservationSubmodule_self (Y : ℤ → d → Lp ℝ 2 μ) {k n : ℤ} (hkn : k ≤ n) (j : d) :
    Y k j ∈ pastObservationSubmodule Y n :=
  subset_span ⟨k, hkn, j, rfl⟩

/-- Closed past-observation subspace
$\mathcal{H}_n^Y := \overline{\mathcal{S}_n^Y} \subseteq L^2(\mu)$ up to time $n \in \mathbb{Z}$. -/
noncomputable def closedPastObservationSubmodule (Y : ℤ → d → Lp ℝ 2 μ) (n : ℤ) :
    Submodule ℝ (Lp ℝ 2 μ) :=
  (pastObservationSubmodule Y n).topologicalClosure

/-- Definitional unfolding of `closedPastObservationSubmodule` as the topological closure of
`pastObservationSubmodule Y n`. -/
lemma closedPastObservationSubmodule_def (Y : ℤ → d → Lp ℝ 2 μ) (n : ℤ) :
    closedPastObservationSubmodule Y n = (pastObservationSubmodule Y n).topologicalClosure := rfl

/-- The closed past-observation subspace of the identically zero process is `⊥`. -/
@[simp, grind =] lemma closedPastObservationSubmodule_zero (n : ℤ) :
    closedPastObservationSubmodule (0 : ℤ → d → Lp ℝ 2 μ) n = ⊥ := by
  rw [closedPastObservationSubmodule_def, pastObservationSubmodule_zero]
  exact le_bot_iff.mp (topologicalClosure_minimal _ le_rfl isClosed_singleton)

/-- Every closed past-observation subspace `closedPastObservationSubmodule Y n` is complete inside
the Hilbert space `Lp ℝ 2 μ` and therefore admits an orthogonal projection. -/
instance instHasOrthogonalProjectionClosedPast (Y : ℤ → d → Lp ℝ 2 μ) (n : ℤ) :
    (closedPastObservationSubmodule Y n).HasOrthogonalProjection := by
  have hc : IsComplete (closedPastObservationSubmodule Y n : Set (Lp ℝ 2 μ)) :=
    (Submodule.isClosed_topologicalClosure _).isComplete
  have : CompleteSpace (closedPastObservationSubmodule Y n) :=
    completeSpace_coe_iff_isComplete.mpr hc
  infer_instance

/-- Every observation coordinate $Y_k(j)$ with $k \le n$ belongs to
`ProbabilityTheory.closedPastObservationSubmodule Y n`. -/
lemma mem_closedPastObservationSubmodule_self (Y : ℤ → d → Lp ℝ 2 μ) {k n : ℤ} (hkn : k ≤ n)
    (j : d) :
    Y k j ∈ closedPastObservationSubmodule Y n :=
  le_topologicalClosure _ (mem_pastObservationSubmodule_self Y hkn j)

/-- Monotonicity of `ProbabilityTheory.pastObservationSubmodule` in the horizon index $n$. -/
lemma pastObservationSubmodule_mono (Y : ℤ → d → Lp ℝ 2 μ) {m n : ℤ} (hmn : m ≤ n) :
    pastObservationSubmodule Y m ≤ pastObservationSubmodule Y n :=
  span_mono fun _ ⟨k, hkm, j, hf⟩ ↦ ⟨k, hkm.trans hmn, j, hf⟩

/-- Monotonicity of `ProbabilityTheory.closedPastObservationSubmodule` in the horizon index $n$. -/
lemma closedPastObservationSubmodule_mono (Y : ℤ → d → Lp ℝ 2 μ) {m n : ℤ} (hmn : m ≤ n) :
    closedPastObservationSubmodule Y m ≤ closedPastObservationSubmodule Y n :=
  topologicalClosure_mono (pastObservationSubmodule_mono Y hmn)

/-- Coordinatewise Hilbert-space best linear one-step predictor
$\widehat{Y}_n(i) := P_{n-1}(Y_n(i)) \in \mathcal{H}_{n-1}^Y \subseteq L^2(\mu)$ obtained by
projecting $Y_n(i)$ orthogonally onto `closedPastObservationSubmodule Y (n - 1)`. -/
noncomputable def hilbertLinearPredictorLp (Y : ℤ → d → Lp ℝ 2 μ) (n : ℤ) (i : d) :
    Lp ℝ 2 μ :=
  (closedPastObservationSubmodule Y (n - 1)).starProjection (Y n i)

/-- Definitional unfolding of `hilbertLinearPredictorLp` as the coordinatewise orthogonal
projection onto `closedPastObservationSubmodule Y (n - 1)`. -/
lemma hilbertLinearPredictorLp_def (Y : ℤ → d → Lp ℝ 2 μ) (n : ℤ) :
    hilbertLinearPredictorLp Y n =
      fun i ↦ (closedPastObservationSubmodule Y (n - 1)).starProjection (Y n i) := rfl

/-- Evaluation of `hilbertLinearPredictorLp Y n i` as the orthogonal projection of `Y n i` onto
`closedPastObservationSubmodule Y (n - 1)`. -/
@[simp, grind =] lemma hilbertLinearPredictorLp_apply (Y : ℤ → d → Lp ℝ 2 μ) (n : ℤ) (i : d) :
    hilbertLinearPredictorLp Y n i =
      (closedPastObservationSubmodule Y (n - 1)).starProjection (Y n i) := rfl

/-- Coordinatewise Hilbert-space linear innovation
$\varepsilon_n(i) := Y_n(i) - P_{n-1}(Y_n(i)) \in L^2(\mu)$ of a two-sided $L^2(\mu)$ observation
process $Y$. -/
noncomputable def hilbertLinearInnovationLp (Y : ℤ → d → Lp ℝ 2 μ) (n : ℤ) (i : d) :
    Lp ℝ 2 μ :=
  Y n i - hilbertLinearPredictorLp Y n i

/-- Definitional unfolding of `hilbertLinearInnovationLp` as
`Y n - hilbertLinearPredictorLp Y n`. -/
lemma hilbertLinearInnovationLp_def (Y : ℤ → d → Lp ℝ 2 μ) (n : ℤ) :
    hilbertLinearInnovationLp Y n = fun i ↦ Y n i - hilbertLinearPredictorLp Y n i := rfl

/-- Evaluation of `hilbertLinearInnovationLp Y n i` as `Y n i` minus its orthogonal projection onto
`closedPastObservationSubmodule Y (n - 1)`. -/
@[simp, grind =] lemma hilbertLinearInnovationLp_apply (Y : ℤ → d → Lp ℝ 2 μ) (n : ℤ) (i : d) :
    hilbertLinearInnovationLp Y n i =
      Y n i - (closedPastObservationSubmodule Y (n - 1)).starProjection (Y n i) := rfl

/-- Each coordinate of `hilbertLinearPredictorLp Y n` belongs to
`closedPastObservationSubmodule Y (n - 1)`. -/
theorem hilbertLinearPredictorLp_mem (Y : ℤ → d → Lp ℝ 2 μ) (n : ℤ) (i : d) :
    hilbertLinearPredictorLp Y n i ∈ closedPastObservationSubmodule Y (n - 1) :=
  starProjection_apply_mem _ (Y n i)

/-- Orthogonal decomposition $\widehat{Y}_n(i) + \varepsilon_n(i) = Y_n(i)$ in $L^2(\mu)$. -/
theorem hilbertLinearPredictorLp_add_innovation (Y : ℤ → d → Lp ℝ 2 μ) (n : ℤ) (i : d) :
    hilbertLinearPredictorLp Y n i + hilbertLinearInnovationLp Y n i = Y n i :=
  add_sub_cancel _ _

/-- Each linear innovation coordinate $\varepsilon_n(i)$ belongs to
`closedPastObservationSubmodule Y n`. -/
theorem hilbertLinearInnovationLp_mem_curr (Y : ℤ → d → Lp ℝ 2 μ) (n : ℤ) (i : d) :
    hilbertLinearInnovationLp Y n i ∈ closedPastObservationSubmodule Y n := by
  refine Submodule.sub_mem _ (mem_closedPastObservationSubmodule_self Y le_rfl i) ?_
  exact closedPastObservationSubmodule_mono Y (by omega) (hilbertLinearPredictorLp_mem Y n i)

/-- Orthogonality of the linear innovation $\varepsilon_n(i)$ to every element $w$ of the closed
past-observation subspace $\mathcal{H}_{n-1}^Y$. -/
theorem hilbertLinearInnovationLp_inner_mem_eq_zero (Y : ℤ → d → Lp ℝ 2 μ) (n : ℤ) (i : d)
    {w : Lp ℝ 2 μ} (hw : w ∈ closedPastObservationSubmodule Y (n - 1)) :
    ⟪hilbertLinearInnovationLp Y n i, w⟫_ℝ = 0 :=
  starProjection_inner_eq_zero (Y n i) w hw

/-- Orthogonality of $\varepsilon_n(i)$ to every past observation coordinate $Y_k(j)$ for
$k \le n - 1$: $\langle \varepsilon_n(i), Y_k(j) \rangle_{L^2(\mu)} = 0$. -/
theorem hilbertLinearInnovationLp_inner_past_eq_zero (Y : ℤ → d → Lp ℝ 2 μ) {k n : ℤ}
    (hkn : k ≤ n - 1) (i j : d) :
    ⟪hilbertLinearInnovationLp Y n i, Y k j⟫_ℝ = 0 :=
  hilbertLinearInnovationLp_inner_mem_eq_zero Y n i
    (mem_closedPastObservationSubmodule_self Y hkn j)

/-- Mutual $L^2(\mu)$ orthogonality of the linear innovation sequence across distinct time indices:
for all $n \neq m$ in $\mathbb{Z}$ and all coordinates $i, j \in d$,
$\langle \varepsilon_n(i), \varepsilon_m(j) \rangle_{L^2(\mu)} = 0$. -/
theorem hilbertLinearInnovationLp_inner_ne_eq_zero (Y : ℤ → d → Lp ℝ 2 μ) {n m : ℤ}
    (hnm : n ≠ m) (i j : d) :
    ⟪hilbertLinearInnovationLp Y n i, hilbertLinearInnovationLp Y m j⟫_ℝ = 0 := by
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · rw [real_inner_comm]
    exact hilbertLinearInnovationLp_inner_mem_eq_zero Y m j
      (closedPastObservationSubmodule_mono Y (by omega)
        (hilbertLinearInnovationLp_mem_curr Y n i))
  · exact hilbertLinearInnovationLp_inner_mem_eq_zero Y n i
      (closedPastObservationSubmodule_mono Y (by omega)
        (hilbertLinearInnovationLp_mem_curr Y m j))

/-- Uniqueness characterization of the Hilbert-space best linear predictor: if
$\widetilde{Y} \in \mathcal{H}_{n-1}^Y$ satisfies $\langle Y_n(i) - \widetilde{Y}, Y_k(j) \rangle =
0$ in $L^2(\mu)$ for all $k \le n - 1$ and $j \in d$, then $\widetilde{Y} = \widehat{Y}_n(i)$. -/
theorem eq_hilbertLinearPredictorLp_of_mem_of_orthog (Y : ℤ → d → Lp ℝ 2 μ) (n : ℤ) (i : d)
    {Yhat : Lp ℝ 2 μ} (hmem : Yhat ∈ closedPastObservationSubmodule Y (n - 1))
    (horth : ∀ k : ℤ, k ≤ n - 1 → ∀ j : d, ⟪Y n i - Yhat, Y k j⟫_ℝ = 0) :
    Yhat = hilbertLinearPredictorLp Y n i := by
  symm
  refine eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
  let z := Y n i - Yhat
  have hker : pastObservationSubmodule Y (n - 1) ≤
      LinearMap.ker (innerSL ℝ z).toLinearMap := by
    rw [pastObservationSubmodule, span_le]
    rintro _ ⟨k, hk, j, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply]
    exact horth k hk j
  have hclosed : IsClosed (LinearMap.ker (innerSL ℝ z).toLinearMap : Set (Lp ℝ 2 μ)) :=
    isClosed_eq (innerSL ℝ z).continuous continuous_const
  have hclos : closedPastObservationSubmodule Y (n - 1) ≤
      LinearMap.ker (innerSL ℝ z).toLinearMap :=
    topologicalClosure_minimal _ hker hclosed
  have hmem_ker : w ∈ LinearMap.ker (innerSL ℝ z).toLinearMap := hclos hw
  simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply, z]
    using hmem_ker

/-- Uniqueness characterization of the Hilbert-space linear innovation: if
$Y_n(i) - \widetilde{\varepsilon} \in \mathcal{H}_{n-1}^Y$ and
$\langle \widetilde{\varepsilon}, Y_k(j) \rangle_{L^2(\mu)} = 0$ for all $k \le n - 1$ and
$j \in d$, then $\widetilde{\varepsilon} = \varepsilon_n(i)$. -/
theorem eq_hilbertLinearInnovationLp_of_mem_of_orthog (Y : ℤ → d → Lp ℝ 2 μ) (n : ℤ) (i : d)
    {eps : Lp ℝ 2 μ} (hmem : Y n i - eps ∈ closedPastObservationSubmodule Y (n - 1))
    (horth : ∀ k : ℤ, k ≤ n - 1 → ∀ j : d, ⟪eps, Y k j⟫_ℝ = 0) :
    eps = hilbertLinearInnovationLp Y n i := by
  have hpred : Y n i - eps = hilbertLinearPredictorLp Y n i :=
    eq_hilbertLinearPredictorLp_of_mem_of_orthog Y n i hmem fun k hk j ↦ by
      rw [sub_sub_cancel]; exact horth k hk j
  rw [hilbertLinearInnovationLp_apply, ← hilbertLinearPredictorLp_apply, ← hpred, sub_sub_cancel]

private lemma memLp_rademacherBool :
    MemLp (fun b : Bool ↦ if b then (1 : ℝ) else -1) 2
      (Measure.dirac true + Measure.dirac false) :=
  MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun b ↦ by cases b <;> norm_num)

private noncomputable def rademacherLpBool :
    Lp ℝ 2 (Measure.dirac true + Measure.dirac false) :=
  memLp_rademacherBool.toLp _

private lemma rademacherLpBool_ne_zero : rademacherLpBool ≠ 0 := fun h0 ↦ by
  have h_ae := (memLp_rademacherBool.coeFn_toLp.symm.trans
    (h0 ▸ Lp.coeFn_zero ℝ 2 _))
  have hle : (Measure.dirac true + Measure.dirac false) {true} ≤ 0 :=
    (ae_iff.mp h_ae) ▸ measure_mono (by simp : ({true} : Set Bool) ⊆ _)
  exact absurd ((by simp : (1 : ENNReal) ≤ _) |>.trans hle) (by norm_num)

/-- Non-vacuity witness in `Lp ℝ 2 μ`: on the nontrivial carrier `Bool` with observation dimension
`Fin 2`, there exists a two-sided $L^2(\mu)$ observation process whose linear innovation at time
$0$ is nonzero. -/
theorem exists_hilbertLinearInnovationLp_ne_zero :
    ∃ Y : ℤ → Fin 2 → Lp ℝ 2 (Measure.dirac true + Measure.dirac false),
      hilbertLinearInnovationLp Y 0 0 ≠ 0 := by
  let Y : ℤ → Fin 2 → Lp ℝ 2 (Measure.dirac true + Measure.dirac false) :=
    fun k _ ↦ if k = 0 then rademacherLpBool else 0
  refine ⟨Y, ?_⟩
  have hS : pastObservationSubmodule Y (0 - 1) ≤ ⊥ := by
    rw [pastObservationSubmodule_def, span_le]
    rintro f ⟨k, hk, j, rfl⟩
    have hk0 : k ≠ 0 := by omega
    simp [Y, hk0]
  have hH : closedPastObservationSubmodule Y (0 - 1) ≤ ⊥ :=
    topologicalClosure_minimal _ hS isClosed_singleton
  have hP : hilbertLinearPredictorLp Y 0 0 = 0 :=
    (mem_bot ℝ).mp (hH (hilbertLinearPredictorLp_mem Y 0 0))
  rw [hilbertLinearInnovationLp_apply, ← hilbertLinearPredictorLp_apply, hP, sub_zero]
  simpa [Y] using rademacherLpBool_ne_zero

/-- Non-tautology witness in `Lp ℝ 2 μ`: on `Bool` with observation dimension `Fin 2`, a nonzero
time-invariant observation process has zero linear innovation because $Y_0(0)$ already lies in
`closedPastObservationSubmodule Y (-1)`. -/
theorem exists_hilbertLinearInnovationLp_eq_zero :
    ∃ Y : ℤ → Fin 2 → Lp ℝ 2 (Measure.dirac true + Measure.dirac false),
      Y 0 0 ≠ 0 ∧ hilbertLinearInnovationLp Y 0 0 = 0 := by
  let Y : ℤ → Fin 2 → Lp ℝ 2 (Measure.dirac true + Measure.dirac false) :=
    fun _ _ ↦ rademacherLpBool
  refine ⟨Y, rademacherLpBool_ne_zero, ?_⟩
  symm
  refine eq_hilbertLinearInnovationLp_of_mem_of_orthog Y 0 0 ?_ fun _ _ _ ↦ inner_zero_left _
  simpa [Y] using mem_closedPastObservationSubmodule_self Y (k := -1) (n := 0 - 1) le_rfl 0

end ProbabilityTheory

end HilbertSpaceLinearInnovations
