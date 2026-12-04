module

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.UniformOn

/-!
# Batch and Recursive Instrumental-Variables Linear Estimation

Batch and recursive instrumental-variables (IV) linear estimation over arbitrary finite parameter
index types `d` and sample index types `ι` (or sequential horizons `Fin N`), together with
errors-in-variables moment decompositions, population IV identification versus ordinary
least-squares endogeneity bias, single-stage Sherman--Morrison--Woodbury rank-one updates,
multi-step recursive normal-equation equivalence, multi-batch continuation associativity, and the
unconditional positive-definite symmetric recursive least-squares (RLS) specialization.

## Main declarations

- `ProbabilityTheory.ivCrossMatrix`, `ProbabilityTheory.ivRhsVec`,
  `ProbabilityTheory.ivBatchEstimate`: empirical IV cross-matrix
  $\sum_{i \in \iota} g_i a_i^{\mathsf{T}}$, moment vector $\sum_{i \in \iota} b_i g_i$, and batch
  IV estimator $G_{\mathrm{IV}}(g, a)^{-1} r_{\mathrm{IV}}(g, b)$, with exact reduction to
  `ProbabilityTheory.gramMatrix` and `ProbabilityTheory.multipleOlsEstimate` when `g = a`.
- `ProbabilityTheory.sum_smul_sub_eq_zero_iff_ivCrossMatrix`,
  `ProbabilityTheory.ivCrossMatrix_mulVec_eq_ivRhsVec_iff`,
  `ProbabilityTheory.ivRhsVec_eq_add_of_errorsInVariables`,
  `ProbabilityTheory.ivBatchEstimate_eq_add_of_errorsInVariables`,
  `ProbabilityTheory.ivBatchEstimate_eq_of_errorsInVariables_orthog`: batch IV normal-equation
  characterization, uniqueness under `IsUnit (ivCrossMatrix g a)`, and finite-sample
  errors-in-variables decomposition and recovery.
- `ProbabilityTheory.integral_errorsInVariables_smul`,
  `ProbabilityTheory.population_iv_eq_of_errorsInVariables`,
  `ProbabilityTheory.population_ols_eq_add_bias_of_errorsInVariables`,
  `ProbabilityTheory.exists_population_iv_consistent_ols_inconsistent`: measure-theoretic
  population IV identification under $\int g e^{\mathsf{T}}\,\mathrm{d}\mu = 0$ and concrete
  probability-space separation witness where population IV recovers $\theta^{\star}$ while
  population OLS is strictly biased.
- `ProbabilityTheory.ivGainVec`, `ProbabilityTheory.ivCovStep`, `ProbabilityTheory.ivParamStep`,
  `ProbabilityTheory.isUnit_inv_add_vecMulVec_of_ne_zero`,
  `ProbabilityTheory.inv_add_vecMulVec_eq_ivCovStep`, `ProbabilityTheory.ivCovStep_mulVec_self`,
  `ProbabilityTheory.inv_add_vecMulVec_mulVec_eq_ivParamStep`,
  `ProbabilityTheory.iv_single_stage_residual_reg_eq`,
  `ProbabilityTheory.iv_single_stage_residual_reg_eq_zero_iff`: single-stage recursive IV gain,
  confidence update, parameter update, Sherman--Morrison precision identity, gain push-through, and
  exact residual-regularization equivalence.
- `ProbabilityTheory.ivRecCov`, `ProbabilityTheory.ivRecParam`,
  `ProbabilityTheory.IsWellPosedIVStream`, `ProbabilityTheory.inv_ivRecCov_last`,
  `ProbabilityTheory.iv_multi_step_residual_reg_eq`,
  `ProbabilityTheory.ivRecParam_last_eq_batch`,
  `ProbabilityTheory.ivRecCov_append_last`, `ProbabilityTheory.ivRecParam_append_last`,
  `ProbabilityTheory.isWellPosedIVStream_append_iff`: multi-step recursive IV trajectory on `Fin N`,
  exact $N$-sample regularized IV normal-equation equivalence, and multi-batch continuation
  associativity across `Fin.append`.
- `ProbabilityTheory.rlsObjective`, `ProbabilityTheory.posDef_ivRecCov_self`,
  `ProbabilityTheory.isWellPosedIVStream_self_of_posDef`,
  `ProbabilityTheory.rlsObjective_eq_add_quad`,
  `ProbabilityTheory.rlsObjective_ivRecParam_last_le`,
  `ProbabilityTheory.isMinOn_rlsObjective_iff_eq_ivRecParam_last`: unconditional well-posedness and
  strict global quadratic optimality of symmetric positive-definite RLS (`g = a`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise ENNReal

namespace ProbabilityTheory

/-! ### 1. Batch Instrumental-Variables Normal Equations, OLS Specialization, and Identification -/

section BatchIVDefs

variable {ι d : Type*} [Fintype ι]

/-- Empirical instrumental-variables cross-matrix
$G_{\mathrm{IV}}(g, a) = \sum_{i \in \iota} g_i a_i^{\mathsf{T}} \in \mathbb{R}^{d \times d}$ for
instruments `g : ι → d → ℝ` and regressors `a : ι → d → ℝ`. -/
def ivCrossMatrix (g a : ι → d → ℝ) : Matrix d d ℝ :=
  ∑ i : ι, Matrix.vecMulVec (g i) (a i)

lemma ivCrossMatrix_def (g a : ι → d → ℝ) :
    ivCrossMatrix g a = ∑ i : ι, Matrix.vecMulVec (g i) (a i) := rfl

@[simp, grind =]
lemma ivCrossMatrix_apply (g a : ι → d → ℝ) (j k : d) :
    ivCrossMatrix g a j k = ∑ i : ι, g i j * a i k := by
  simp [ivCrossMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Empirical instrumental-variables right-hand moment vector
$r_{\mathrm{IV}}(g, b) = \sum_{i \in \iota} b_i g_i \in \mathbb{R}^d$. -/
def ivRhsVec (g : ι → d → ℝ) (b : ι → ℝ) : d → ℝ :=
  ∑ i : ι, b i • g i

lemma ivRhsVec_def (g : ι → d → ℝ) (b : ι → ℝ) :
    ivRhsVec g b = ∑ i : ι, b i • g i := rfl

@[simp, grind =]
lemma ivRhsVec_apply (g : ι → d → ℝ) (b : ι → ℝ) (j : d) :
    ivRhsVec g b j = ∑ i : ι, b i * g i j := by
  simp [ivRhsVec_def]

section BatchEstimator

variable [Fintype d] [DecidableEq d]

/-- Closed-form batch instrumental-variables parameter estimator
$\hat{\theta}_{\mathrm{IV}}(g, a, b) = G_{\mathrm{IV}}(g, a)^{-1} r_{\mathrm{IV}}(g, b)$, totalized
via Mathlib's nonsingular matrix inverse on `Matrix d d ℝ`. -/
noncomputable def ivBatchEstimate (g a : ι → d → ℝ) (b : ι → ℝ) : d → ℝ :=
  (ivCrossMatrix g a)⁻¹ *ᵥ ivRhsVec g b

lemma ivBatchEstimate_def (g a : ι → d → ℝ) (b : ι → ℝ) :
    ivBatchEstimate g a b = (ivCrossMatrix g a)⁻¹ *ᵥ ivRhsVec g b := rfl

@[simp, grind =]
lemma ivBatchEstimate_apply (g a : ι → d → ℝ) (b : ι → ℝ) (j : d) :
    ivBatchEstimate g a b j = ((ivCrossMatrix g a)⁻¹ *ᵥ ivRhsVec g b) j := rfl

end BatchEstimator

end BatchIVDefs

section BatchIVMatrixBridge

variable {ι d : Type*} [Fintype ι]

/-- `ivCrossMatrix g a` equals the matrix product `(Matrix.of g)ᵀ * Matrix.of a`. -/
theorem ivCrossMatrix_eq_transpose_mul (g a : ι → d → ℝ) :
    ivCrossMatrix g a = (Matrix.of g)ᵀ * Matrix.of a := by
  ext j k
  simp [Matrix.mul_apply]

/-- When `g = a`, `ivCrossMatrix a a` coincides with `gramMatrix (Matrix.of a)`. -/
theorem ivCrossMatrix_self_eq_gramMatrix (a : ι → d → ℝ) :
    ivCrossMatrix a a = gramMatrix (Matrix.of a) := by
  ext j k
  simp [gramMatrix_apply]

/-- When `g = a`, `ivCrossMatrix a a` is symmetric. -/
theorem ivCrossMatrix_self_isSymm (a : ι → d → ℝ) :
    (ivCrossMatrix a a).IsSymm := by
  rw [ivCrossMatrix_self_eq_gramMatrix]
  exact gramMatrix_isSymm (Matrix.of a)

/-- `ivRhsVec g b` equals `(Matrix.of g)ᵀ *ᵥ b`. -/
theorem ivRhsVec_eq_transpose_mulVec (g : ι → d → ℝ) (b : ι → ℝ) :
    ivRhsVec g b = (Matrix.of g)ᵀ *ᵥ b := by
  ext j
  simp [Matrix.mulVec, dotProduct, mul_comm]

end BatchIVMatrixBridge

section BatchIVPosSemidef

variable {ι d : Type*} [Fintype ι] [Finite d]

/-- When `g = a`, `ivCrossMatrix a a` is positive semidefinite. -/
theorem ivCrossMatrix_self_posSemidef (a : ι → d → ℝ) :
    (ivCrossMatrix a a).PosSemidef := by
  rw [ivCrossMatrix_self_eq_gramMatrix]
  exact gramMatrix_posSemidef (Matrix.of a)

end BatchIVPosSemidef

section BatchIVProperties

variable {ι d : Type*} [Fintype ι] [Fintype d]

/-- Matrix--vector product of `ivCrossMatrix g a` with `θ`:
`ivCrossMatrix g a *ᵥ θ = ∑ i, (a i ⬝ᵥ θ) • g i`. -/
@[simp, grind =]
theorem ivCrossMatrix_mulVec (g a : ι → d → ℝ) (θ : d → ℝ) :
    ivCrossMatrix g a *ᵥ θ = ∑ i : ι, (a i ⬝ᵥ θ) • g i := by
  ext j
  simp only [Matrix.mulVec, dotProduct, ivCrossMatrix_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Difference between `ivCrossMatrix g a *ᵥ θ` and `ivRhsVec g b` equals the empirical IV residual
moment `∑ i, (a i ⬝ᵥ θ - b i) • g i`. -/
theorem sum_smul_sub_eq_ivCrossMatrix_mulVec_sub (g a : ι → d → ℝ) (b : ι → ℝ) (θ : d → ℝ) :
    (∑ i : ι, (a i ⬝ᵥ θ - b i) • g i) = ivCrossMatrix g a *ᵥ θ - ivRhsVec g b := by
  rw [ivCrossMatrix_mulVec, ivRhsVec_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ sub_smul (a i ⬝ᵥ θ) (b i) (g i)

/-- Batch IV normal-equation characterization: the empirical orthogonality condition
`∑ i, (a i ⬝ᵥ θ - b i) • g i = 0` holds if and only if `ivCrossMatrix g a *ᵥ θ = ivRhsVec g b`. -/
theorem sum_smul_sub_eq_zero_iff_ivCrossMatrix (g a : ι → d → ℝ) (b : ι → ℝ) (θ : d → ℝ) :
    (∑ i : ι, (a i ⬝ᵥ θ - b i) • g i) = 0 ↔ ivCrossMatrix g a *ᵥ θ = ivRhsVec g b := by
  rw [sum_smul_sub_eq_ivCrossMatrix_mulVec_sub, sub_eq_zero]

/-- Errors-in-variables decomposition of the IV moment vector: if `b i = (a i + e i) ⬝ᵥ θ_true` for
all `i : ι`, then `ivRhsVec g b = ivCrossMatrix g a *ᵥ θ_true + ∑ i, (e i ⬝ᵥ θ_true) • g i`. -/
theorem ivRhsVec_eq_add_of_errorsInVariables (g a e : ι → d → ℝ) {b : ι → ℝ} {θ_true : d → ℝ}
    (hb : ∀ i : ι, b i = (a i + e i) ⬝ᵥ θ_true) :
    ivRhsVec g b = ivCrossMatrix g a *ᵥ θ_true + ∑ i : ι, (e i ⬝ᵥ θ_true) • g i := by
  rw [ivRhsVec_def, ivCrossMatrix_mulVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hb i, add_dotProduct, add_smul]

section InvertibleBatchIV

variable [DecidableEq d]

/-- When `g = a`, the batch IV estimator `ivBatchEstimate a a b` equals
`multipleOlsEstimate (Matrix.of a) b`. -/
theorem ivBatchEstimate_self_eq_multipleOlsEstimate (a : ι → d → ℝ) (b : ι → ℝ) :
    ivBatchEstimate a a b = multipleOlsEstimate (Matrix.of a) b := by
  rw [ivBatchEstimate_def, multipleOlsEstimate_def, ivCrossMatrix_self_eq_gramMatrix,
    ivRhsVec_eq_transpose_mulVec]

/-- Under `IsUnit (ivCrossMatrix g a)`, `ivBatchEstimate g a b` solves the IV normal equations. -/
theorem ivCrossMatrix_mulVec_ivBatchEstimate {g a : ι → d → ℝ}
    (hGA : IsUnit (ivCrossMatrix g a)) (b : ι → ℝ) :
    ivCrossMatrix g a *ᵥ ivBatchEstimate g a b = ivRhsVec g b := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hGA
  rw [ivBatchEstimate_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Under `IsUnit (ivCrossMatrix g a)`, `θ` solves `ivCrossMatrix g a *ᵥ θ = ivRhsVec g b` if and
only if `θ = ivBatchEstimate g a b`. -/
theorem ivCrossMatrix_mulVec_eq_ivRhsVec_iff {g a : ι → d → ℝ}
    (hGA : IsUnit (ivCrossMatrix g a)) (b : ι → ℝ) (θ : d → ℝ) :
    ivCrossMatrix g a *ᵥ θ = ivRhsVec g b ↔ θ = ivBatchEstimate g a b := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hGA
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ivCrossMatrix_mulVec_ivBatchEstimate hGA b⟩
  rw [ivBatchEstimate_def, ← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- Under `IsUnit (ivCrossMatrix g a)`, `θ` satisfies the empirical IV orthogonality condition
`∑ i, (a i ⬝ᵥ θ - b i) • g i = 0` if and only if `θ = ivBatchEstimate g a b`. -/
theorem sum_smul_sub_eq_zero_iff_eq_ivBatchEstimate {g a : ι → d → ℝ}
    (hGA : IsUnit (ivCrossMatrix g a)) (b : ι → ℝ) (θ : d → ℝ) :
    (∑ i : ι, (a i ⬝ᵥ θ - b i) • g i) = 0 ↔ θ = ivBatchEstimate g a b := by
  rw [sum_smul_sub_eq_zero_iff_ivCrossMatrix, ivCrossMatrix_mulVec_eq_ivRhsVec_iff hGA]

/-- Errors-in-variables estimation error decomposition: when `IsUnit (ivCrossMatrix g a)` and
`b i = (a i + e i) ⬝ᵥ θ_true` for all `i`,
`ivBatchEstimate g a b = θ_true + (ivCrossMatrix g a)⁻¹ *ᵥ ∑ i, (e i ⬝ᵥ θ_true) • g i`. -/
theorem ivBatchEstimate_eq_add_of_errorsInVariables {g a : ι → d → ℝ} (e : ι → d → ℝ)
    {b : ι → ℝ} {θ_true : d → ℝ} (hGA : IsUnit (ivCrossMatrix g a))
    (hb : ∀ i : ι, b i = (a i + e i) ⬝ᵥ θ_true) :
    ivBatchEstimate g a b =
      θ_true + (ivCrossMatrix g a)⁻¹ *ᵥ ∑ i : ι, (e i ⬝ᵥ θ_true) • g i := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hGA
  rw [ivBatchEstimate_def, ivRhsVec_eq_add_of_errorsInVariables g a e hb, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Exact finite-sample IV recovery under sample orthogonality `∑ i, (e i ⬝ᵥ θ_true) • g i = 0`. -/
theorem ivBatchEstimate_eq_of_errorsInVariables_orthog {g a e : ι → d → ℝ}
    {b : ι → ℝ} {θ_true : d → ℝ} (hGA : IsUnit (ivCrossMatrix g a))
    (hb : ∀ i : ι, b i = (a i + e i) ⬝ᵥ θ_true)
    (horth : (∑ i : ι, (e i ⬝ᵥ θ_true) • g i) = 0) :
    ivBatchEstimate g a b = θ_true := by
  rw [ivBatchEstimate_eq_add_of_errorsInVariables e hGA hb, horth, Matrix.mulVec_zero, add_zero]

/-- Exact finite-sample IV recovery under matrix orthogonality `ivCrossMatrix g e = 0`. -/
theorem ivBatchEstimate_eq_of_ivCrossMatrix_eq_zero {g a e : ι → d → ℝ}
    {b : ι → ℝ} {θ_true : d → ℝ} (hGA : IsUnit (ivCrossMatrix g a))
    (hb : ∀ i : ι, b i = (a i + e i) ⬝ᵥ θ_true)
    (horth : ivCrossMatrix g e = 0) :
    ivBatchEstimate g a b = θ_true := by
  refine ivBatchEstimate_eq_of_errorsInVariables_orthog hGA hb ?_
  rw [← ivCrossMatrix_mulVec, horth, Matrix.zero_mulVec]

end InvertibleBatchIV

end BatchIVProperties

/-! ### 2. Population Errors-in-Variables Identification versus OLS Endogeneity Bias -/

/-- Scoped `ContinuousENorm` instance on `Matrix m n ℝ` under `Matrix.Norms.Elementwise`, bridging
the definitional diamond between `instTopologicalSpaceMatrix` and the metric topology of
`Matrix.normedAddCommGroup`. -/
scoped instance instContinuousENormMatrix {m n : Type*} [Fintype m] [Fintype n] :
    ContinuousENorm (Matrix m n ℝ) :=
  inferInstanceAs <| ContinuousENorm (m → n → ℝ)

/-- Scoped `CompleteSpace` instance on `Matrix m n ℝ` under `Matrix.Norms.Elementwise`. -/
scoped instance instCompleteSpaceMatrix {m n : Type*} [Fintype m] [Fintype n] :
    CompleteSpace (Matrix m n ℝ) :=
  inferInstanceAs <| CompleteSpace (m → n → ℝ)

private lemma errorsInVariables_smul_eq_add_mulVec {Ω d : Type*} [Fintype d]
    {g a e : Ω → d → ℝ} {b : Ω → ℝ} {θ_true : d → ℝ}
    (hb : ∀ ω, b ω = (a ω + e ω) ⬝ᵥ θ_true) :
    (fun ω ↦ b ω • g ω) =
      fun ω ↦ Matrix.vecMulVec (g ω) (a ω) *ᵥ θ_true +
        Matrix.vecMulVec (g ω) (e ω) *ᵥ θ_true := by
  ext ω j
  simp only [hb ω, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

section PopulationIV

variable {Ω d : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype d]

private lemma integrable_matrix_entry {M : Ω → Matrix d d ℝ} (hM : Integrable M μ) (j k : d) :
    Integrable (fun ω ↦ M ω j k) μ := by
  have hfun : Integrable (fun ω : Ω ↦ (M ω : d → d → ℝ)) μ := hM
  exact (hfun.eval j).eval k

private lemma integral_matrix_entry {M : Ω → Matrix d d ℝ} (hM : Integrable M μ) (j k : d) :
    (∫ ω, M ω ∂μ) j k = ∫ ω, M ω j k ∂μ := by
  have hfun : Integrable (fun ω : Ω ↦ (M ω : d → d → ℝ)) μ := hM
  have h1 : (∫ ω, (M ω : d → d → ℝ) ∂μ) j = ∫ ω, M ω j ∂μ :=
    MeasureTheory.eval_integral (fun i ↦ hfun.eval i) j
  have h2 : (∫ ω, M ω j ∂μ) k = ∫ ω, M ω j k ∂μ :=
    MeasureTheory.eval_integral (fun l ↦ (hfun.eval j).eval l) k
  exact (congrFun h1 k).trans h2

private lemma integrable_mulVec_of_integrable {M : Ω → Matrix d d ℝ} (hM : Integrable M μ)
    (θ : d → ℝ) :
    Integrable (fun ω ↦ M ω *ᵥ θ) μ := by
  refine Integrable.of_eval fun j ↦ ?_
  have heq : (fun ω ↦ (M ω *ᵥ θ) j) = fun ω ↦ ∑ k : d, M ω j k * θ k := rfl
  rw [heq]
  exact integrable_finsetSum Finset.univ fun k _ ↦ (integrable_matrix_entry hM j k).mul_const (θ k)

private lemma integral_mulVec_of_integrable {M : Ω → Matrix d d ℝ} (hM : Integrable M μ)
    (θ : d → ℝ) :
    ∫ ω, M ω *ᵥ θ ∂μ = (∫ ω, M ω ∂μ) *ᵥ θ := by
  ext j
  rw [MeasureTheory.eval_integral (fun i ↦ (integrable_mulVec_of_integrable hM θ).eval i) j]
  change (∫ ω, ∑ k : d, M ω j k * θ k ∂μ) = ∑ k : d, (∫ ω, M ω ∂μ) j k * θ k
  rw [integral_finsetSum Finset.univ fun k _ ↦ (integrable_matrix_entry hM j k).mul_const (θ k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_matrix_entry hM j k, integral_mul_const]

/-- Bochner integrability of the population IV moment `ω ↦ b ω • g ω` under errors in variables
`b ω = (a ω + e ω) ⬝ᵥ θ_true` when `vecMulVec (g ω) (a ω)` and `vecMulVec (g ω) (e ω)` are
`μ`-integrable. -/
theorem integrable_errorsInVariables_smul {g a e : Ω → d → ℝ} {b : Ω → ℝ} {θ_true : d → ℝ}
    (hb : ∀ ω, b ω = (a ω + e ω) ⬝ᵥ θ_true)
    (hga : Integrable (fun ω ↦ Matrix.vecMulVec (g ω) (a ω)) μ)
    (hge : Integrable (fun ω ↦ Matrix.vecMulVec (g ω) (e ω)) μ) :
    Integrable (fun ω ↦ b ω • g ω) μ := by
  rw [errorsInVariables_smul_eq_add_mulVec hb]
  exact (integrable_mulVec_of_integrable hga θ_true).add
    (integrable_mulVec_of_integrable hge θ_true)

/-- Population errors-in-variables moment decomposition:
`∫ b ω • g ω ∂μ = (∫ vecMulVec (g ω) (a ω) ∂μ) *ᵥ θ_true +
  (∫ vecMulVec (g ω) (e ω) ∂μ) *ᵥ θ_true`. -/
theorem integral_errorsInVariables_smul {g a e : Ω → d → ℝ} {b : Ω → ℝ} {θ_true : d → ℝ}
    (hb : ∀ ω, b ω = (a ω + e ω) ⬝ᵥ θ_true)
    (hga : Integrable (fun ω ↦ Matrix.vecMulVec (g ω) (a ω)) μ)
    (hge : Integrable (fun ω ↦ Matrix.vecMulVec (g ω) (e ω)) μ) :
    ∫ ω, b ω • g ω ∂μ =
      (∫ ω, Matrix.vecMulVec (g ω) (a ω) ∂μ) *ᵥ θ_true +
        (∫ ω, Matrix.vecMulVec (g ω) (e ω) ∂μ) *ᵥ θ_true := by
  rw [errorsInVariables_smul_eq_add_mulVec hb,
    integral_add (integrable_mulVec_of_integrable hga θ_true)
      (integrable_mulVec_of_integrable hge θ_true),
    integral_mulVec_of_integrable hga θ_true, integral_mulVec_of_integrable hge θ_true]

/-- **Population IV identification under errors in variables**: if `b ω = (a ω + e ω) ⬝ᵥ θ_true`,
`vecMulVec (g ω) (a ω)` and `vecMulVec (g ω) (e ω)` are `μ`-integrable,
`∫ ω, vecMulVec (g ω) (e ω) ∂μ = 0`, and `IsUnit (∫ ω, vecMulVec (g ω) (a ω) ∂μ)`, then
`(∫ ω, vecMulVec (g ω) (a ω) ∂μ)⁻¹ *ᵥ (∫ ω, b ω • g ω ∂μ) = θ_true`. -/
theorem population_iv_eq_of_errorsInVariables [DecidableEq d] {g a e : Ω → d → ℝ} {b : Ω → ℝ}
    {θ_true : d → ℝ} (hb : ∀ ω, b ω = (a ω + e ω) ⬝ᵥ θ_true)
    (hga : Integrable (fun ω ↦ Matrix.vecMulVec (g ω) (a ω)) μ)
    (hge : Integrable (fun ω ↦ Matrix.vecMulVec (g ω) (e ω)) μ)
    (horth : ∫ ω, Matrix.vecMulVec (g ω) (e ω) ∂μ = 0)
    (hunit : IsUnit (∫ ω, Matrix.vecMulVec (g ω) (a ω) ∂μ)) :
    (∫ ω, Matrix.vecMulVec (g ω) (a ω) ∂μ)⁻¹ *ᵥ (∫ ω, b ω • g ω ∂μ) = θ_true := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [integral_errorsInVariables_smul hb hga hge, horth, Matrix.zero_mulVec, add_zero,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- **Population OLS endogeneity bias formula**: if `b ω = (a ω + e ω) ⬝ᵥ θ_true`,
`vecMulVec (a ω) (a ω)` and `vecMulVec (a ω) (e ω)` are `μ`-integrable, and
`IsUnit (∫ ω, vecMulVec (a ω) (a ω) ∂μ)`, then population OLS equals `θ_true` plus the endogeneity
bias `(∫ vecMulVec (a ω) (a ω) ∂μ)⁻¹ *ᵥ ((∫ vecMulVec (a ω) (e ω) ∂μ) *ᵥ θ_true)`. -/
theorem population_ols_eq_add_bias_of_errorsInVariables [DecidableEq d] {a e : Ω → d → ℝ}
    {b : Ω → ℝ} {θ_true : d → ℝ} (hb : ∀ ω, b ω = (a ω + e ω) ⬝ᵥ θ_true)
    (haa : Integrable (fun ω ↦ Matrix.vecMulVec (a ω) (a ω)) μ)
    (hae : Integrable (fun ω ↦ Matrix.vecMulVec (a ω) (e ω)) μ)
    (hunit : IsUnit (∫ ω, Matrix.vecMulVec (a ω) (a ω) ∂μ)) :
    (∫ ω, Matrix.vecMulVec (a ω) (a ω) ∂μ)⁻¹ *ᵥ (∫ ω, b ω • a ω ∂μ) =
      θ_true + (∫ ω, Matrix.vecMulVec (a ω) (a ω) ∂μ)⁻¹ *ᵥ
        ((∫ ω, Matrix.vecMulVec (a ω) (e ω) ∂μ) *ᵥ θ_true) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [integral_errorsInVariables_smul hb haa hae, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

end PopulationIV

section PopulationWitness

private lemma integral_fin_two_uniformOn_matrix (f : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) :
    ∫ ω, f ω ∂(uniformOn (Set.univ : Set (Fin 2))) = (1 / 2 : ℝ) • (f 0 + f 1) := by
  ext j k
  rw [Subsingleton.elim j 0, Subsingleton.elim k 0]
  have hf : Integrable f (uniformOn (Set.univ : Set (Fin 2))) := Integrable.of_finite
  rw [integral_matrix_entry hf 0 0, integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  have h0 : (uniformOn (Set.univ : Set (Fin 2))).real {(0 : Fin 2)} = 1 / 2 := by
    rw [measureReal_def, uniformOn_univ]
    simp
  have h1 : (uniformOn (Set.univ : Set (Fin 2))).real {(1 : Fin 2)} = 1 / 2 := by
    rw [measureReal_def, uniformOn_univ]
    simp
  simp only [h0, h1, smul_eq_mul, Matrix.smul_apply, Matrix.add_apply]
  ring

/-- **Concrete probability-space errors-in-variables inconsistency witness**: on `Fin 2`, there
exist a probability measure `μ` and explicit `g, a, e, b, θ_true` satisfying
`b ω = (a ω + e ω) ⬝ᵥ θ_true` such that `∫ vecMulVec (g ω) (e ω) ∂μ = 0` and population IV recovers
`θ_true` exactly, while `∫ vecMulVec (a ω) (e ω) ∂μ ≠ 0` and population OLS is strictly
inconsistent (`≠ θ_true`). -/
theorem exists_population_iv_consistent_ols_inconsistent :
    ∃ (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ) (g a e : Fin 2 → Fin 1 → ℝ)
      (b : Fin 2 → ℝ) (θ_true : Fin 1 → ℝ),
      (∀ ω, b ω = (a ω + e ω) ⬝ᵥ θ_true) ∧
      ∫ ω, Matrix.vecMulVec (g ω) (e ω) ∂μ = 0 ∧
      IsUnit (∫ ω, Matrix.vecMulVec (g ω) (a ω) ∂μ) ∧
      (∫ ω, Matrix.vecMulVec (g ω) (a ω) ∂μ)⁻¹ *ᵥ (∫ ω, b ω • g ω ∂μ) = θ_true ∧
      ∫ ω, Matrix.vecMulVec (a ω) (e ω) ∂μ ≠ 0 ∧
      IsUnit (∫ ω, Matrix.vecMulVec (a ω) (a ω) ∂μ) ∧
      (∫ ω, Matrix.vecMulVec (a ω) (a ω) ∂μ)⁻¹ *ᵥ (∫ ω, b ω • a ω ∂μ) ≠ θ_true := by
  let μ : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))
  let θ_true : Fin 1 → ℝ := fun _ ↦ 1
  let g : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let e : Fin 2 → Fin 1 → ℝ := fun ω _ ↦ if ω = 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)
  let a : Fin 2 → Fin 1 → ℝ := fun ω _ ↦ if ω = 0 then (3 / 2 : ℝ) else (1 / 2 : ℝ)
  let b : Fin 2 → ℝ := fun ω ↦ (a ω + e ω) ⬝ᵥ θ_true
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hge : ∫ ω, Matrix.vecMulVec (g ω) (e ω) ∂μ = 0 := by
    rw [integral_fin_two_uniformOn_matrix]
    ext j k
    rw [Subsingleton.elim j 0, Subsingleton.elim k 0]
    simp [g, e, Matrix.vecMulVec_apply]
  have hga_eq : ∫ ω, Matrix.vecMulVec (g ω) (a ω) ∂μ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [integral_fin_two_uniformOn_matrix]
    ext j k
    rw [Subsingleton.elim j 0, Subsingleton.elim k 0]
    simp [g, a, Matrix.vecMulVec_apply]
    norm_num
  have hga_unit : IsUnit (∫ ω, Matrix.vecMulVec (g ω) (a ω) ∂μ) := by
    rw [hga_eq]
    exact isUnit_one
  have hiv : (∫ ω, Matrix.vecMulVec (g ω) (a ω) ∂μ)⁻¹ *ᵥ (∫ ω, b ω • g ω ∂μ) = θ_true :=
    population_iv_eq_of_errorsInVariables (fun _ ↦ rfl) Integrable.of_finite Integrable.of_finite
      hge hga_unit
  have hae_eq : ∫ ω, Matrix.vecMulVec (a ω) (e ω) ∂μ =
      (-(1 / 4 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [integral_fin_two_uniformOn_matrix]
    ext j k
    rw [Subsingleton.elim j 0, Subsingleton.elim k 0]
    simp [a, e, Matrix.vecMulVec_apply]
    norm_num
  have hae_ne : ∫ ω, Matrix.vecMulVec (a ω) (e ω) ∂μ ≠ 0 := by
    intro h0
    have hval := congrFun (congrFun h0 0) 0
    rw [hae_eq] at hval
    simp at hval
  have haa_eq : ∫ ω, Matrix.vecMulVec (a ω) (a ω) ∂μ =
      (5 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [integral_fin_two_uniformOn_matrix]
    ext j k
    rw [Subsingleton.elim j 0, Subsingleton.elim k 0]
    simp [a, Matrix.vecMulVec_apply]
    norm_num
  have haa_unit : IsUnit (∫ ω, Matrix.vecMulVec (a ω) (a ω) ∂μ) := by
    rw [haa_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
    simp [isUnit_iff_ne_zero]
  have hols_ne : (∫ ω, Matrix.vecMulVec (a ω) (a ω) ∂μ)⁻¹ *ᵥ (∫ ω, b ω • a ω ∂μ) ≠ θ_true := by
    rw [population_ols_eq_add_bias_of_errorsInVariables (fun _ ↦ rfl) Integrable.of_finite
      Integrable.of_finite haa_unit]
    intro heq
    have h0 := congrFun heq 0
    have hinv : ((5 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
        (4 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext j k
      rw [Subsingleton.elim j 0, Subsingleton.elim k 0]
      simp
    rw [haa_eq, hae_eq, hinv] at h0
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, θ_true] at h0
    norm_num at h0
  exact ⟨μ, hprob, g, a, e, b, θ_true, fun _ ↦ rfl, hge, hga_unit, hiv, hae_ne, haa_unit, hols_ne⟩

end PopulationWitness

/-! ### 3. Regularized Single-Stage IV Update and Sherman–Morrison Algebra -/

section SingleStageDefs

variable {d : Type*} [Fintype d]

/-- Single-stage instrumental-variables gain vector
$L(S, g, a) = (1 + a^{\mathsf{T}} S g)^{-1} S g \in \mathbb{R}^d$. -/
noncomputable def ivGainVec (S : Matrix d d ℝ) (g a : d → ℝ) : d → ℝ :=
  (1 + a ⬝ᵥ (S *ᵥ g))⁻¹ • (S *ᵥ g)

lemma ivGainVec_def (S : Matrix d d ℝ) (g a : d → ℝ) :
    ivGainVec S g a = (1 + a ⬝ᵥ (S *ᵥ g))⁻¹ • (S *ᵥ g) := rfl

@[simp, grind =]
lemma ivGainVec_apply (S : Matrix d d ℝ) (g a : d → ℝ) (j : d) :
    ivGainVec S g a j = (1 + a ⬝ᵥ (S *ᵥ g))⁻¹ * (S *ᵥ g) j := rfl

/-- Single-stage recursive instrumental-variables confidence matrix update
$S_{+}(S, g, a) = S - (L(S, g, a)\,a^{\mathsf{T}}) S \in \mathbb{R}^{d \times d}$. -/
noncomputable def ivCovStep (S : Matrix d d ℝ) (g a : d → ℝ) : Matrix d d ℝ :=
  S - Matrix.vecMulVec (ivGainVec S g a) a * S

lemma ivCovStep_def (S : Matrix d d ℝ) (g a : d → ℝ) :
    ivCovStep S g a = S - Matrix.vecMulVec (ivGainVec S g a) a * S := rfl

@[simp, grind =]
lemma ivCovStep_apply (S : Matrix d d ℝ) (g a : d → ℝ) (j k : d) :
    ivCovStep S g a j k = S j k - (Matrix.vecMulVec (ivGainVec S g a) a * S) j k := rfl

/-- Single-stage recursive instrumental-variables parameter update
$\theta_{+}(\theta, S, g, a, b) =
  \theta + (b - a^{\mathsf{T}} \theta)\,L(S, g, a) \in \mathbb{R}^d$. -/
noncomputable def ivParamStep (θ : d → ℝ) (S : Matrix d d ℝ) (g a : d → ℝ) (b : ℝ) : d → ℝ :=
  θ + (b - a ⬝ᵥ θ) • ivGainVec S g a

lemma ivParamStep_def (θ : d → ℝ) (S : Matrix d d ℝ) (g a : d → ℝ) (b : ℝ) :
    ivParamStep θ S g a b = θ + (b - a ⬝ᵥ θ) • ivGainVec S g a := rfl

@[simp, grind =]
lemma ivParamStep_apply (θ : d → ℝ) (S : Matrix d d ℝ) (g a : d → ℝ) (b : ℝ) (j : d) :
    ivParamStep θ S g a b j = θ j + (b - a ⬝ᵥ θ) * ivGainVec S g a j := rfl

private lemma vecMulVec_mulVec_eq_dotProduct_smul (u v w : d → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma vecMulVec_gain_mul_eq (S : Matrix d d ℝ) (g a : d → ℝ) :
    Matrix.vecMulVec (ivGainVec S g a) a * S =
      (1 + a ⬝ᵥ (S *ᵥ g))⁻¹ • Matrix.vecMulVec (S *ᵥ g) (a ᵥ* S) := by
  ext j k
  simp only [ivGainVec_def, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.smul_apply, Matrix.vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Gain push-through identity: under `1 + a ⬝ᵥ (S *ᵥ g) ≠ 0`,
`ivCovStep S g a *ᵥ g = ivGainVec S g a`. -/
theorem ivCovStep_mulVec_self {S : Matrix d d ℝ} {g a : d → ℝ}
    (hd : 1 + a ⬝ᵥ (S *ᵥ g) ≠ 0) :
    ivCovStep S g a *ᵥ g = ivGainVec S g a := by
  rw [ivCovStep_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    vecMulVec_mulVec_eq_dotProduct_smul, ivGainVec_def, smul_smul]
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hd]
  ring

end SingleStageDefs

section SingleStageAlgebra

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Under `IsUnit S` and `1 + a ⬝ᵥ (S *ᵥ g) ≠ 0`, the updated precision matrix
`S⁻¹ + Matrix.vecMulVec g a` is invertible. -/
theorem isUnit_inv_add_vecMulVec_of_ne_zero {S : Matrix d d ℝ} {g a : d → ℝ}
    (hS : IsUnit S) (hd : 1 + a ⬝ᵥ (S *ᵥ g) ≠ 0) :
    IsUnit (S⁻¹ + Matrix.vecMulVec g a) := by
  have hSdet := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hSinv : IsUnit S⁻¹ := (Matrix.isUnit_nonsing_inv_det_iff.mpr hSdet) |>
    (Matrix.isUnit_iff_isUnit_det S⁻¹).mpr
  rw [Matrix.sherman_morrison_isUnit_iff hSinv g a, Matrix.nonsing_inv_nonsing_inv S hSdet]
  exact hd

/-- Sherman--Morrison precision-to-confidence identity: under `IsUnit S` and
`1 + a ⬝ᵥ (S *ᵥ g) ≠ 0`, `(S⁻¹ + Matrix.vecMulVec g a)⁻¹ = ivCovStep S g a`. -/
theorem inv_add_vecMulVec_eq_ivCovStep {S : Matrix d d ℝ} {g a : d → ℝ}
    (hS : IsUnit S) (hd : 1 + a ⬝ᵥ (S *ᵥ g) ≠ 0) :
    (S⁻¹ + Matrix.vecMulVec g a)⁻¹ = ivCovStep S g a := by
  have hSdet := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hSinv : IsUnit S⁻¹ := (Matrix.isUnit_iff_isUnit_det S⁻¹).mpr
    (Matrix.isUnit_nonsing_inv_det_iff.mpr hSdet)
  have hd' : 1 + a ⬝ᵥ ((S⁻¹)⁻¹ *ᵥ g) ≠ 0 := by
    rwa [Matrix.nonsing_inv_nonsing_inv S hSdet]
  rw [Matrix.sherman_morrison_inv hSinv hd', Matrix.nonsing_inv_nonsing_inv S hSdet,
    ivCovStep_def, vecMulVec_gain_mul_eq]

/-- Under `IsUnit S` and `1 + a ⬝ᵥ (S *ᵥ g) ≠ 0`, the updated confidence matrix `ivCovStep S g a` is
invertible. -/
theorem isUnit_ivCovStep {S : Matrix d d ℝ} {g a : d → ℝ}
    (hS : IsUnit S) (hd : 1 + a ⬝ᵥ (S *ᵥ g) ≠ 0) :
    IsUnit (ivCovStep S g a) := by
  rw [← inv_add_vecMulVec_eq_ivCovStep hS hd]
  have hU := isUnit_inv_add_vecMulVec_of_ne_zero hS hd
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_nonsing_inv_det_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hU))

/-- Inverse of `ivCovStep S g a` equals `S⁻¹ + Matrix.vecMulVec g a` when `IsUnit S` and
`1 + a ⬝ᵥ (S *ᵥ g) ≠ 0`. -/
theorem inv_ivCovStep {S : Matrix d d ℝ} {g a : d → ℝ}
    (hS : IsUnit S) (hd : 1 + a ⬝ᵥ (S *ᵥ g) ≠ 0) :
    (ivCovStep S g a)⁻¹ = S⁻¹ + Matrix.vecMulVec g a := by
  have hU := isUnit_inv_add_vecMulVec_of_ne_zero hS hd
  rw [← inv_add_vecMulVec_eq_ivCovStep hS hd,
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)]

/-- Equivalence of the single-stage batch-inverse formula and `ivParamStep`: under `IsUnit S` and
`1 + a ⬝ᵥ (S *ᵥ g) ≠ 0`,
`(S⁻¹ + Matrix.vecMulVec g a)⁻¹ *ᵥ (S⁻¹ *ᵥ θ_prev + b • g) = ivParamStep θ_prev S g a b`. -/
theorem inv_add_vecMulVec_mulVec_eq_ivParamStep {S : Matrix d d ℝ} {g a : d → ℝ}
    (hS : IsUnit S) (hd : 1 + a ⬝ᵥ (S *ᵥ g) ≠ 0) (θ_prev : d → ℝ) (b : ℝ) :
    (S⁻¹ + Matrix.vecMulVec g a)⁻¹ *ᵥ (S⁻¹ *ᵥ θ_prev + b • g) = ivParamStep θ_prev S g a b := by
  have hSdet := (Matrix.isUnit_iff_isUnit_det S).mp hS
  rw [inv_add_vecMulVec_eq_ivCovStep hS hd, Matrix.mulVec_add, Matrix.mulVec_smul,
    ivCovStep_mulVec_self hd, Matrix.mulVec_mulVec, ivCovStep_def, Matrix.sub_mul,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv S hSdet, Matrix.mul_one, Matrix.sub_mulVec,
    Matrix.one_mulVec, vecMulVec_mulVec_eq_dotProduct_smul, ivParamStep_def, sub_smul]
  abel

/-- **Exact single-stage residual-regularization identity**: under `IsUnit S` and
`1 + a ⬝ᵥ (S *ᵥ g) ≠ 0`, for every `θ, θ_prev : d → ℝ` and `b : ℝ`,
`(a ⬝ᵥ θ - b) • g + S⁻¹ *ᵥ (θ - θ_prev) =
  (ivCovStep S g a)⁻¹ *ᵥ (θ - ivParamStep θ_prev S g a b)`. -/
theorem iv_single_stage_residual_reg_eq {S : Matrix d d ℝ} {g a : d → ℝ}
    (hS : IsUnit S) (hd : 1 + a ⬝ᵥ (S *ᵥ g) ≠ 0) (θ_prev : d → ℝ) (b : ℝ) (θ : d → ℝ) :
    (a ⬝ᵥ θ - b) • g + S⁻¹ *ᵥ (θ - θ_prev) =
      (ivCovStep S g a)⁻¹ *ᵥ (θ - ivParamStep θ_prev S g a b) := by
  have hU := isUnit_inv_add_vecMulVec_of_ne_zero hS hd
  have hUdet := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hstep : (S⁻¹ + Matrix.vecMulVec g a) *ᵥ ivParamStep θ_prev S g a b =
      S⁻¹ *ᵥ θ_prev + b • g := by
    rw [← inv_add_vecMulVec_mulVec_eq_ivParamStep hS hd θ_prev b, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hUdet, Matrix.one_mulVec]
  symm
  rw [inv_ivCovStep hS hd, Matrix.mulVec_sub, hstep, Matrix.add_mulVec,
    vecMulVec_mulVec_eq_dotProduct_smul, Matrix.mulVec_sub, sub_smul]
  abel

/-- Under `IsUnit S` and `1 + a ⬝ᵥ (S *ᵥ g) ≠ 0`, `(ivCovStep S g a)⁻¹ *ᵥ (θ - ivParamStep ...) = 0`
holds if and only if `θ = ivParamStep θ_prev S g a b`. -/
theorem inv_ivCovStep_mulVec_sub_eq_zero_iff {S : Matrix d d ℝ} {g a : d → ℝ}
    (hS : IsUnit S) (hd : 1 + a ⬝ᵥ (S *ᵥ g) ≠ 0) (θ_prev : d → ℝ) (b : ℝ) (θ : d → ℝ) :
    (ivCovStep S g a)⁻¹ *ᵥ (θ - ivParamStep θ_prev S g a b) = 0 ↔
      θ = ivParamStep θ_prev S g a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, sub_self, Matrix.mulVec_zero]⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_ivCovStep hS hd)
  have hmul : ivCovStep S g a *ᵥ ((ivCovStep S g a)⁻¹ *ᵥ (θ - ivParamStep θ_prev S g a b)) = 0 := by
    rw [h, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, sub_eq_zero] at hmul
  exact hmul

/-- Single-stage regularized IV normal-equation uniqueness: under `IsUnit S` and
`1 + a ⬝ᵥ (S *ᵥ g) ≠ 0`, `(a ⬝ᵥ θ - b) • g + S⁻¹ *ᵥ (θ - θ_prev) = 0` holds if and only if
`θ = ivParamStep θ_prev S g a b`. -/
theorem iv_single_stage_residual_reg_eq_zero_iff {S : Matrix d d ℝ} {g a : d → ℝ}
    (hS : IsUnit S) (hd : 1 + a ⬝ᵥ (S *ᵥ g) ≠ 0) (θ_prev : d → ℝ) (b : ℝ) (θ : d → ℝ) :
    (a ⬝ᵥ θ - b) • g + S⁻¹ *ᵥ (θ - θ_prev) = 0 ↔ θ = ivParamStep θ_prev S g a b := by
  rw [iv_single_stage_residual_reg_eq hS hd θ_prev b θ,
    inv_ivCovStep_mulVec_sub_eq_zero_iff hS hd θ_prev b θ]

end SingleStageAlgebra

/-! ### 4. Multi-Step Recursive IV Equivalence Over `Fin N` and Multi-Batch Continuation -/

section MultiStepTrajectories

variable {d : Type*} [Fintype d]

/-- Multi-step recursive instrumental-variables confidence matrix trajectory
`ivRecCov S₀ g a : Fin (N + 1) → Matrix d d ℝ` initialized at `S₀` and updated along `(g, a)`. -/
noncomputable def ivRecCov {N : ℕ} (S₀ : Matrix d d ℝ) (g a : Fin N → d → ℝ) :
    Fin (N + 1) → Matrix d d ℝ :=
  Fin.induction S₀ (fun i S ↦ ivCovStep S (g i) (a i))

lemma ivRecCov_def {N : ℕ} (S₀ : Matrix d d ℝ) (g a : Fin N → d → ℝ) :
    ivRecCov S₀ g a = Fin.induction S₀ (fun i S ↦ ivCovStep S (g i) (a i)) := rfl

@[simp, grind =]
lemma ivRecCov_zero {N : ℕ} (S₀ : Matrix d d ℝ) (g a : Fin N → d → ℝ) :
    ivRecCov S₀ g a 0 = S₀ :=
  Fin.induction_zero _ _

@[simp, grind =]
lemma ivRecCov_succ {N : ℕ} (S₀ : Matrix d d ℝ) (g a : Fin N → d → ℝ) (i : Fin N) :
    ivRecCov S₀ g a i.succ = ivCovStep (ivRecCov S₀ g a i.castSucc) (g i) (a i) :=
  Fin.induction_succ _ _ i

/-- Multi-step recursive instrumental-variables parameter trajectory
`ivRecParam θ₀ S₀ g a b : Fin (N + 1) → d → ℝ` initialized at `θ₀` and updated along
`(ivRecCov S₀ g a, g, a, b)`. -/
noncomputable def ivRecParam {N : ℕ} (θ₀ : d → ℝ) (S₀ : Matrix d d ℝ) (g a : Fin N → d → ℝ)
    (b : Fin N → ℝ) : Fin (N + 1) → d → ℝ :=
  Fin.induction θ₀
    (fun i θ ↦ ivParamStep θ (ivRecCov S₀ g a i.castSucc) (g i) (a i) (b i))

lemma ivRecParam_def {N : ℕ} (θ₀ : d → ℝ) (S₀ : Matrix d d ℝ) (g a : Fin N → d → ℝ)
    (b : Fin N → ℝ) :
    ivRecParam θ₀ S₀ g a b =
      Fin.induction θ₀
        (fun i θ ↦ ivParamStep θ (ivRecCov S₀ g a i.castSucc) (g i) (a i) (b i)) := rfl

@[simp, grind =]
lemma ivRecParam_zero {N : ℕ} (θ₀ : d → ℝ) (S₀ : Matrix d d ℝ) (g a : Fin N → d → ℝ)
    (b : Fin N → ℝ) :
    ivRecParam θ₀ S₀ g a b 0 = θ₀ :=
  Fin.induction_zero _ _

@[simp, grind =]
lemma ivRecParam_succ {N : ℕ} (θ₀ : d → ℝ) (S₀ : Matrix d d ℝ) (g a : Fin N → d → ℝ)
    (b : Fin N → ℝ) (i : Fin N) :
    ivRecParam θ₀ S₀ g a b i.succ =
      ivParamStep (ivRecParam θ₀ S₀ g a b i.castSucc) (ivRecCov S₀ g a i.castSucc)
        (g i) (a i) (b i) :=
  Fin.induction_succ _ _ i

private lemma ivRecCov_init {N : ℕ} (S₀ : Matrix d d ℝ) (g a : Fin (N + 1) → d → ℝ)
    (k : Fin (N + 1)) :
    ivRecCov S₀ (Fin.init g) (Fin.init a) k = ivRecCov S₀ g a k.castSucc := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hcs : i.succ.castSucc = i.castSucc.succ := by ext; simp
    rw [ivRecCov_succ, hcs, ivRecCov_succ, ih, Fin.init_def, Fin.init_def]

private lemma ivRecParam_init {N : ℕ} (θ₀ : d → ℝ) (S₀ : Matrix d d ℝ)
    (g a : Fin (N + 1) → d → ℝ) (b : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    ivRecParam θ₀ S₀ (Fin.init g) (Fin.init a) (Fin.init b) k =
      ivRecParam θ₀ S₀ g a b k.castSucc := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hcs : i.succ.castSucc = i.castSucc.succ := by ext; simp
    rw [ivRecParam_succ, hcs, ivRecParam_succ, ih, ivRecCov_init,
      Fin.init_def, Fin.init_def, Fin.init_def]

/-! ### 5. Multi-Batch Continuation Associativity (`Fin.append`) -/

private lemma ivRecCov_append_castAdd {N₁ N₂ : ℕ} (S₀ : Matrix d d ℝ)
    (g₁ a₁ : Fin N₁ → d → ℝ) (g₂ a₂ : Fin N₂ → d → ℝ) (k : Fin (N₁ + 1)) :
    ivRecCov S₀ (Fin.append g₁ g₂) (Fin.append a₁ a₂) (Fin.castLE (Nat.add_le_add_right
      (Nat.le_add_right N₁ N₂) 1) k) = ivRecCov S₀ g₁ a₁ k := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hsucc : Fin.castLE (Nat.add_le_add_right (Nat.le_add_right N₁ N₂) 1) i.succ =
        (Fin.castAdd N₂ i).succ := by ext; simp
    have hcast : (Fin.castAdd N₂ i).castSucc =
        Fin.castLE (Nat.add_le_add_right (Nat.le_add_right N₁ N₂) 1) i.castSucc := by ext; simp
    rw [hsucc, ivRecCov_succ, hcast, ih, Fin.append_left, Fin.append_left, ivRecCov_succ]

private lemma ivRecCov_append_natAdd {N₁ N₂ : ℕ} (S₀ : Matrix d d ℝ)
    (g₁ a₁ : Fin N₁ → d → ℝ) (g₂ a₂ : Fin N₂ → d → ℝ) (k : Fin (N₂ + 1)) :
    ivRecCov S₀ (Fin.append g₁ g₂) (Fin.append a₁ a₂) (Fin.natAdd N₁ k) =
      ivRecCov (ivRecCov S₀ g₁ a₁ (Fin.last N₁)) g₂ a₂ k := by
  induction k using Fin.induction with
  | zero =>
    have h0 : Fin.natAdd N₁ (0 : Fin (N₂ + 1)) =
        Fin.castLE (Nat.add_le_add_right (Nat.le_add_right N₁ N₂) 1) (Fin.last N₁) := by
      ext; simp
    rw [h0, ivRecCov_append_castAdd, ivRecCov_zero]
  | succ i ih =>
    have hsucc : Fin.natAdd N₁ i.succ = (Fin.natAdd N₁ i).succ := by
      ext; simp [Nat.add_assoc]
    have hcast : (Fin.natAdd N₁ i).castSucc = Fin.natAdd N₁ i.castSucc := by ext; simp
    rw [hsucc, ivRecCov_succ, hcast, ih, Fin.append_right, Fin.append_right, ivRecCov_succ]

private lemma ivRecParam_append_castAdd {N₁ N₂ : ℕ} (θ₀ : d → ℝ) (S₀ : Matrix d d ℝ)
    (g₁ a₁ : Fin N₁ → d → ℝ) (b₁ : Fin N₁ → ℝ)
    (g₂ a₂ : Fin N₂ → d → ℝ) (b₂ : Fin N₂ → ℝ) (k : Fin (N₁ + 1)) :
    ivRecParam θ₀ S₀ (Fin.append g₁ g₂) (Fin.append a₁ a₂) (Fin.append b₁ b₂)
      (Fin.castLE (Nat.add_le_add_right (Nat.le_add_right N₁ N₂) 1) k) =
      ivRecParam θ₀ S₀ g₁ a₁ b₁ k := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hsucc : Fin.castLE (Nat.add_le_add_right (Nat.le_add_right N₁ N₂) 1) i.succ =
        (Fin.castAdd N₂ i).succ := by ext; simp
    have hcast : (Fin.castAdd N₂ i).castSucc =
        Fin.castLE (Nat.add_le_add_right (Nat.le_add_right N₁ N₂) 1) i.castSucc := by ext; simp
    rw [hsucc, ivRecParam_succ, hcast, ih, ivRecCov_append_castAdd, Fin.append_left,
      Fin.append_left, Fin.append_left, ivRecParam_succ]

private lemma ivRecParam_append_natAdd {N₁ N₂ : ℕ} (θ₀ : d → ℝ) (S₀ : Matrix d d ℝ)
    (g₁ a₁ : Fin N₁ → d → ℝ) (b₁ : Fin N₁ → ℝ)
    (g₂ a₂ : Fin N₂ → d → ℝ) (b₂ : Fin N₂ → ℝ) (k : Fin (N₂ + 1)) :
    ivRecParam θ₀ S₀ (Fin.append g₁ g₂) (Fin.append a₁ a₂) (Fin.append b₁ b₂)
      (Fin.natAdd N₁ k) =
      ivRecParam (ivRecParam θ₀ S₀ g₁ a₁ b₁ (Fin.last N₁))
        (ivRecCov S₀ g₁ a₁ (Fin.last N₁)) g₂ a₂ b₂ k := by
  induction k using Fin.induction with
  | zero =>
    have h0 : Fin.natAdd N₁ (0 : Fin (N₂ + 1)) =
        Fin.castLE (Nat.add_le_add_right (Nat.le_add_right N₁ N₂) 1) (Fin.last N₁) := by
      ext; simp
    rw [h0, ivRecParam_append_castAdd, ivRecParam_zero]
  | succ i ih =>
    have hsucc : Fin.natAdd N₁ i.succ = (Fin.natAdd N₁ i).succ := by
      ext; simp [Nat.add_assoc]
    have hcast : (Fin.natAdd N₁ i).castSucc = Fin.natAdd N₁ i.castSucc := by ext; simp
    rw [hsucc, ivRecParam_succ, hcast, ih, ivRecCov_append_natAdd, Fin.append_right,
      Fin.append_right, Fin.append_right, ivRecParam_succ]

/-- **Multi-batch confidence continuation associativity**: running `ivRecCov` on `(g₁, a₁)` from
`S₀` and feeding its terminal state `ivRecCov S₀ g₁ a₁ (Fin.last N₁)` into `(g₂, a₂)` produces the
exact same terminal matrix as running `ivRecCov` on `(Fin.append g₁ g₂, Fin.append a₁ a₂)` from
`S₀`. -/
theorem ivRecCov_append_last {N₁ N₂ : ℕ} (S₀ : Matrix d d ℝ)
    (g₁ a₁ : Fin N₁ → d → ℝ) (g₂ a₂ : Fin N₂ → d → ℝ) :
    ivRecCov S₀ (Fin.append g₁ g₂) (Fin.append a₁ a₂) (Fin.last (N₁ + N₂)) =
      ivRecCov (ivRecCov S₀ g₁ a₁ (Fin.last N₁)) g₂ a₂ (Fin.last N₂) := by
  have hlast : Fin.last (N₁ + N₂) = Fin.natAdd N₁ (Fin.last N₂) := by ext; simp
  rw [hlast, ivRecCov_append_natAdd]

/-- **Multi-batch parameter continuation associativity**: carrying `(θ₁, S₁)` at `Fin.last N₁` into
a second batch `(g₂, a₂, b₂)` yields the exact same terminal parameter estimate at `Fin.last N₂` as
running `ivRecParam` on `(Fin.append g₁ g₂, Fin.append a₁ a₂, Fin.append b₁ b₂)` from `(θ₀, S₀)`. -/
theorem ivRecParam_append_last {N₁ N₂ : ℕ} (θ₀ : d → ℝ) (S₀ : Matrix d d ℝ)
    (g₁ a₁ : Fin N₁ → d → ℝ) (b₁ : Fin N₁ → ℝ)
    (g₂ a₂ : Fin N₂ → d → ℝ) (b₂ : Fin N₂ → ℝ) :
    ivRecParam θ₀ S₀ (Fin.append g₁ g₂) (Fin.append a₁ a₂) (Fin.append b₁ b₂)
      (Fin.last (N₁ + N₂)) =
      ivRecParam (ivRecParam θ₀ S₀ g₁ a₁ b₁ (Fin.last N₁))
        (ivRecCov S₀ g₁ a₁ (Fin.last N₁)) g₂ a₂ b₂ (Fin.last N₂) := by
  have hlast : Fin.last (N₁ + N₂) = Fin.natAdd N₁ (Fin.last N₂) := by ext; simp
  rw [hlast, ivRecParam_append_natAdd]

end MultiStepTrajectories

section MultiStepInvertible

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Well-posedness predicate for a finite IV stream `(g, a)` from initial confidence matrix `S₀`:
`S₀` is invertible and every single-stage capacitance scalar
`1 + a i ⬝ᵥ (ivRecCov S₀ g a i.castSucc *ᵥ g i)` is nonzero. -/
def IsWellPosedIVStream {N : ℕ} (S₀ : Matrix d d ℝ) (g a : Fin N → d → ℝ) : Prop :=
  IsUnit S₀ ∧ ∀ i : Fin N, 1 + a i ⬝ᵥ (ivRecCov S₀ g a i.castSucc *ᵥ g i) ≠ 0

lemma isWellPosedIVStream_def {N : ℕ} (S₀ : Matrix d d ℝ) (g a : Fin N → d → ℝ) :
    IsWellPosedIVStream S₀ g a =
      (IsUnit S₀ ∧ ∀ i : Fin N, 1 + a i ⬝ᵥ (ivRecCov S₀ g a i.castSucc *ᵥ g i) ≠ 0) := rfl

@[simp, grind =]
lemma isWellPosedIVStream_iff {N : ℕ} {S₀ : Matrix d d ℝ} {g a : Fin N → d → ℝ} :
    IsWellPosedIVStream S₀ g a ↔
      IsUnit S₀ ∧ ∀ i : Fin N, 1 + a i ⬝ᵥ (ivRecCov S₀ g a i.castSucc *ᵥ g i) ≠ 0 := Iff.rfl

private lemma isWellPosedIVStream_init {N : ℕ} {S₀ : Matrix d d ℝ}
    {g a : Fin (N + 1) → d → ℝ} (hw : IsWellPosedIVStream S₀ g a) :
    IsWellPosedIVStream S₀ (Fin.init g) (Fin.init a) := by
  refine ⟨hw.1, fun i ↦ ?_⟩
  rw [ivRecCov_init, Fin.init_def, Fin.init_def]
  exact hw.2 i.castSucc

/-- Under `IsWellPosedIVStream S₀ g a`, the terminal confidence matrix
`ivRecCov S₀ g a (Fin.last N)` is invertible and its inverse equals `S₀⁻¹ + ivCrossMatrix g a`. -/
theorem isUnit_and_inv_ivRecCov_last {N : ℕ} {S₀ : Matrix d d ℝ} {g a : Fin N → d → ℝ}
    (hw : IsWellPosedIVStream S₀ g a) :
    IsUnit (ivRecCov S₀ g a (Fin.last N)) ∧
      (ivRecCov S₀ g a (Fin.last N))⁻¹ = S₀⁻¹ + ivCrossMatrix g a := by
  induction N with
  | zero =>
    have h0 : (Fin.last 0) = 0 := rfl
    have hcross : ivCrossMatrix g a = 0 := by simp [ivCrossMatrix_def]
    rw [h0, ivRecCov_zero, hcross, add_zero]
    exact ⟨hw.1, rfl⟩
  | succ N ih =>
    obtain ⟨hU_prev, hinv_prev⟩ := ih (isWellPosedIVStream_init hw)
    rw [ivRecCov_init] at hU_prev hinv_prev
    have hlast_eq : (Fin.last (N + 1)) = (Fin.last N).succ := (Fin.succ_last N).symm
    have hd_last : 1 + a (Fin.last N) ⬝ᵥ
        (ivRecCov S₀ g a (Fin.last N).castSucc *ᵥ g (Fin.last N)) ≠ 0 := hw.2 (Fin.last N)
    rw [hlast_eq, ivRecCov_succ]
    refine ⟨isUnit_ivCovStep hU_prev hd_last, ?_⟩
    rw [inv_ivCovStep hU_prev hd_last, hinv_prev, ivCrossMatrix_def, ivCrossMatrix_def,
      Fin.sum_univ_castSucc, add_assoc]
    rfl

/-- Under `IsWellPosedIVStream S₀ g a`, `ivRecCov S₀ g a (Fin.last N)` is invertible. -/
theorem isUnit_ivRecCov_last {N : ℕ} {S₀ : Matrix d d ℝ} {g a : Fin N → d → ℝ}
    (hw : IsWellPosedIVStream S₀ g a) :
    IsUnit (ivRecCov S₀ g a (Fin.last N)) :=
  (isUnit_and_inv_ivRecCov_last hw).1

/-- Under `IsWellPosedIVStream S₀ g a`,
`(ivRecCov S₀ g a (Fin.last N))⁻¹ = S₀⁻¹ + ivCrossMatrix g a`. -/
theorem inv_ivRecCov_last {N : ℕ} {S₀ : Matrix d d ℝ} {g a : Fin N → d → ℝ}
    (hw : IsWellPosedIVStream S₀ g a) :
    (ivRecCov S₀ g a (Fin.last N))⁻¹ = S₀⁻¹ + ivCrossMatrix g a :=
  (isUnit_and_inv_ivRecCov_last hw).2

/-- Under `IsWellPosedIVStream S₀ g a`, the regularized batch precision matrix
`S₀⁻¹ + ivCrossMatrix g a` is invertible. -/
theorem isUnit_inv_add_ivCrossMatrix {N : ℕ} {S₀ : Matrix d d ℝ} {g a : Fin N → d → ℝ}
    (hw : IsWellPosedIVStream S₀ g a) :
    IsUnit (S₀⁻¹ + ivCrossMatrix g a) := by
  rw [← inv_ivRecCov_last hw]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det_iff.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_ivRecCov_last hw)))

/-- Under `IsWellPosedIVStream S₀ g a`,
`(S₀⁻¹ + ivCrossMatrix g a)⁻¹ = ivRecCov S₀ g a (Fin.last N)`. -/
theorem inv_inv_add_ivCrossMatrix {N : ℕ} {S₀ : Matrix d d ℝ} {g a : Fin N → d → ℝ}
    (hw : IsWellPosedIVStream S₀ g a) :
    (S₀⁻¹ + ivCrossMatrix g a)⁻¹ = ivRecCov S₀ g a (Fin.last N) := by
  rw [← inv_ivRecCov_last hw, Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_ivRecCov_last hw))]

/-- **Exact multi-step regularized IV normal-equation identity**: under
`IsWellPosedIVStream S₀ g a`, for all `θ : d → ℝ`,
`(ivRecCov S₀ g a (Fin.last N))⁻¹ *ᵥ (θ - ivRecParam θ₀ S₀ g a b (Fin.last N)) =
  S₀⁻¹ *ᵥ (θ - θ₀) + ∑ i : Fin N, (a i ⬝ᵥ θ - b i) • g i`. -/
theorem iv_multi_step_residual_reg_eq {N : ℕ} {S₀ : Matrix d d ℝ} {g a : Fin N → d → ℝ}
    (hw : IsWellPosedIVStream S₀ g a) (θ₀ : d → ℝ) (b : Fin N → ℝ) (θ : d → ℝ) :
    (ivRecCov S₀ g a (Fin.last N))⁻¹ *ᵥ (θ - ivRecParam θ₀ S₀ g a b (Fin.last N)) =
      S₀⁻¹ *ᵥ (θ - θ₀) + ∑ i : Fin N, (a i ⬝ᵥ θ - b i) • g i := by
  induction N with
  | zero =>
    simp [Fin.last]
  | succ N ih =>
    have hw_init := isWellPosedIVStream_init hw
    have hU_prev := isUnit_ivRecCov_last hw_init
    rw [ivRecCov_init] at hU_prev
    have ih' := ih hw_init (Fin.init b)
    rw [ivRecCov_init, ivRecParam_init] at ih'
    have hlast_eq : (Fin.last (N + 1)) = (Fin.last N).succ := (Fin.succ_last N).symm
    have hd_last : 1 + a (Fin.last N) ⬝ᵥ
        (ivRecCov S₀ g a (Fin.last N).castSucc *ᵥ g (Fin.last N)) ≠ 0 := hw.2 (Fin.last N)
    rw [hlast_eq, ivRecCov_succ, ivRecParam_succ,
      ← iv_single_stage_residual_reg_eq hU_prev hd_last, ih', Fin.sum_univ_castSucc]
    simp only [Fin.init_def]
    abel

/-- Under `IsWellPosedIVStream S₀ g a`, `θ` solves the regularized $N$-sample IV normal equation
`(S₀⁻¹ + ivCrossMatrix g a) *ᵥ θ = S₀⁻¹ *ᵥ θ₀ + ivRhsVec g b` if and only if
`θ = ivRecParam θ₀ S₀ g a b (Fin.last N)`. -/
theorem reg_iv_normal_eq_iff_eq_ivRecParam_last {N : ℕ} {S₀ : Matrix d d ℝ} {g a : Fin N → d → ℝ}
    (hw : IsWellPosedIVStream S₀ g a) (θ₀ : d → ℝ) (b : Fin N → ℝ) (θ : d → ℝ) :
    (S₀⁻¹ + ivCrossMatrix g a) *ᵥ θ = S₀⁻¹ *ᵥ θ₀ + ivRhsVec g b ↔
      θ = ivRecParam θ₀ S₀ g a b (Fin.last N) := by
  have hrhs : S₀⁻¹ *ᵥ (θ - θ₀) + (∑ i : Fin N, (a i ⬝ᵥ θ - b i) • g i) =
      (S₀⁻¹ + ivCrossMatrix g a) *ᵥ θ - (S₀⁻¹ *ᵥ θ₀ + ivRhsVec g b) := by
    rw [sum_smul_sub_eq_ivCrossMatrix_mulVec_sub, Matrix.add_mulVec, Matrix.mulVec_sub]
    abel
  rw [← sub_eq_zero, ← hrhs, ← iv_multi_step_residual_reg_eq hw θ₀ b θ]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, sub_self, Matrix.mulVec_zero]⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_ivRecCov_last hw)
  have hmul : ivRecCov S₀ g a (Fin.last N) *ᵥ
      ((ivRecCov S₀ g a (Fin.last N))⁻¹ *ᵥ (θ - ivRecParam θ₀ S₀ g a b (Fin.last N))) = 0 := by
    rw [h, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
    sub_eq_zero] at hmul
  exact hmul

/-- **Multi-step recursive IV equivalence with regularized batch inversion**: under
`IsWellPosedIVStream S₀ g a`,
`ivRecParam θ₀ S₀ g a b (Fin.last N) =
  (S₀⁻¹ + ivCrossMatrix g a)⁻¹ *ᵥ (S₀⁻¹ *ᵥ θ₀ + ivRhsVec g b)`. -/
theorem ivRecParam_last_eq_batch {N : ℕ} {S₀ : Matrix d d ℝ} {g a : Fin N → d → ℝ}
    (hw : IsWellPosedIVStream S₀ g a) (θ₀ : d → ℝ) (b : Fin N → ℝ) :
    ivRecParam θ₀ S₀ g a b (Fin.last N) =
      (S₀⁻¹ + ivCrossMatrix g a)⁻¹ *ᵥ (S₀⁻¹ *ᵥ θ₀ + ivRhsVec g b) := by
  have hnorm : (S₀⁻¹ + ivCrossMatrix g a) *ᵥ ivRecParam θ₀ S₀ g a b (Fin.last N) =
      S₀⁻¹ *ᵥ θ₀ + ivRhsVec g b :=
    (reg_iv_normal_eq_iff_eq_ivRecParam_last hw θ₀ b _).mpr rfl
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_inv_add_ivCrossMatrix hw)
  rw [← hnorm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Well-posedness of a concatenated stream `(Fin.append g₁ g₂, Fin.append a₁ a₂)` from `S₀` is
equivalent to well-posedness of `(g₁, a₁)` from `S₀` together with well-posedness of `(g₂, a₂)` from
`ivRecCov S₀ g₁ a₁ (Fin.last N₁)`. -/
theorem isWellPosedIVStream_append_iff {N₁ N₂ : ℕ} (S₀ : Matrix d d ℝ)
    (g₁ a₁ : Fin N₁ → d → ℝ) (g₂ a₂ : Fin N₂ → d → ℝ) :
    IsWellPosedIVStream S₀ (Fin.append g₁ g₂) (Fin.append a₁ a₂) ↔
      IsWellPosedIVStream S₀ g₁ a₁ ∧
        IsWellPosedIVStream (ivRecCov S₀ g₁ a₁ (Fin.last N₁)) g₂ a₂ := by
  refine ⟨fun hw ↦ ?_, fun ⟨hw₁, hw₂⟩ ↦ ?_⟩
  · have hw₁ : IsWellPosedIVStream S₀ g₁ a₁ := by
      refine ⟨hw.1, fun i ↦ ?_⟩
      have hi := hw.2 (Fin.castAdd N₂ i)
      have hcast : (Fin.castAdd N₂ i).castSucc =
          Fin.castLE (Nat.add_le_add_right (Nat.le_add_right N₁ N₂) 1) i.castSucc := by ext; simp
      rw [hcast, ivRecCov_append_castAdd, Fin.append_left, Fin.append_left] at hi
      exact hi
    refine ⟨hw₁, isUnit_ivRecCov_last hw₁, fun j ↦ ?_⟩
    have hj := hw.2 (Fin.natAdd N₁ j)
    have hcast : (Fin.natAdd N₁ j).castSucc = Fin.natAdd N₁ j.castSucc := by ext; simp
    rw [hcast, ivRecCov_append_natAdd, Fin.append_right, Fin.append_right] at hj
    exact hj
  · refine ⟨hw₁.1, fun k ↦ ?_⟩
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have hcast : (Fin.castAdd N₂ i).castSucc =
          Fin.castLE (Nat.add_le_add_right (Nat.le_add_right N₁ N₂) 1) i.castSucc := by ext; simp
      rw [hcast, ivRecCov_append_castAdd, Fin.append_left, Fin.append_left]
      exact hw₁.2 i
    · have hcast : (Fin.natAdd N₁ j).castSucc = Fin.natAdd N₁ j.castSucc := by ext; simp
      rw [hcast, ivRecCov_append_natAdd, Fin.append_right, Fin.append_right]
      exact hw₂.2 j

end MultiStepInvertible

/-! ### 6. Symmetric Positive-Definite Recursive Least Squares (`g = a`) Specialization -/

section SymmetricRLS

variable {d : Type*} [Fintype d]

/-- Regularized least-squares quadratic objective
$\mathcal{J}_{\mathrm{RLS}}(\theta) = \sum_{i = 0}^{N - 1} (b_i - a_i^{\mathsf{T}} \theta)^2 +
  (\theta - \theta_0)^{\mathsf{T}} S_0^{-1} (\theta - \theta_0)$. -/
noncomputable def rlsObjective {N : ℕ} [DecidableEq d] (θ₀ : d → ℝ) (S₀ : Matrix d d ℝ)
    (a : Fin N → d → ℝ) (b : Fin N → ℝ) (θ : d → ℝ) : ℝ :=
  (∑ i : Fin N, (b i - a i ⬝ᵥ θ) ^ 2) + (θ - θ₀) ⬝ᵥ (S₀⁻¹ *ᵥ (θ - θ₀))

lemma rlsObjective_def {N : ℕ} [DecidableEq d] (θ₀ : d → ℝ) (S₀ : Matrix d d ℝ)
    (a : Fin N → d → ℝ) (b : Fin N → ℝ) (θ : d → ℝ) :
    rlsObjective θ₀ S₀ a b θ =
      (∑ i : Fin N, (b i - a i ⬝ᵥ θ) ^ 2) + (θ - θ₀) ⬝ᵥ (S₀⁻¹ *ᵥ (θ - θ₀)) := rfl

@[simp, grind =]
lemma rlsObjective_apply {N : ℕ} [DecidableEq d] (θ₀ : d → ℝ) (S₀ : Matrix d d ℝ)
    (a : Fin N → d → ℝ) (b : Fin N → ℝ) (θ : d → ℝ) :
    rlsObjective θ₀ S₀ a b θ =
      (∑ i : Fin N, (b i - a i ⬝ᵥ θ) ^ 2) + (θ - θ₀) ⬝ᵥ (S₀⁻¹ *ᵥ (θ - θ₀)) := rfl

private lemma posDef_ivCovStep_self {S : Matrix d d ℝ} (hS : S.PosDef) (u : d → ℝ) :
    (ivCovStep S u u).PosDef ∧ 1 + u ⬝ᵥ (S *ᵥ u) ≠ 0 := by
  classical
  have hnonneg : 0 ≤ u ⬝ᵥ (S *ᵥ u) := by
    simpa [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg u
  have hd_pos : 0 < 1 + u ⬝ᵥ (S *ᵥ u) := by linarith
  have hd : 1 + u ⬝ᵥ (S *ᵥ u) ≠ 0 := hd_pos.ne'
  have hprec : (S⁻¹ + Matrix.vecMulVec u u).PosDef := by
    simpa [star_trivial] using hS.inv.add_vecMulVec_self_star u
  rw [← inv_add_vecMulVec_eq_ivCovStep hS.isUnit hd]
  exact ⟨hprec.inv, hd⟩

/-- When `S₀.PosDef`, every recursive confidence matrix `ivRecCov S₀ a a k` (`k : Fin (N + 1)`) in
the self-instrumented (`g = a`) RLS trajectory is symmetric positive definite. -/
theorem posDef_ivRecCov_self {N : ℕ} {S₀ : Matrix d d ℝ} (hS₀ : S₀.PosDef) (a : Fin N → d → ℝ)
    (k : Fin (N + 1)) :
    (ivRecCov S₀ a a k).PosDef := by
  induction k using Fin.induction with
  | zero => simpa using hS₀
  | succ i ih =>
    rw [ivRecCov_succ]
    exact (posDef_ivCovStep_self ih (a i)).1

section SymmetricRLSPosDef

variable [DecidableEq d]

/-- **Unconditional well-posedness of symmetric RLS**: when `S₀.PosDef`,
`IsWellPosedIVStream S₀ a a` holds unconditionally for every regressor sequence
`a : Fin N → d → ℝ`. -/
theorem isWellPosedIVStream_self_of_posDef {N : ℕ} {S₀ : Matrix d d ℝ} (hS₀ : S₀.PosDef)
    (a : Fin N → d → ℝ) :
    IsWellPosedIVStream S₀ a a :=
  ⟨hS₀.isUnit, fun i ↦ (posDef_ivCovStep_self (posDef_ivRecCov_self hS₀ a i.castSucc) (a i)).2⟩

/-- **Exact quadratic completion of the square for symmetric RLS**: when `S₀.PosDef`, for every
`θ : d → ℝ`,
`rlsObjective θ₀ S₀ a b θ = rlsObjective θ₀ S₀ a b θ_N + (θ - θ_N) ⬝ᵥ (S_N⁻¹ *ᵥ (θ - θ_N))`, where
`θ_N = ivRecParam θ₀ S₀ a a b (Fin.last N)` and `S_N = ivRecCov S₀ a a (Fin.last N)`. -/
theorem rlsObjective_eq_add_quad {N : ℕ} {S₀ : Matrix d d ℝ} (hS₀ : S₀.PosDef)
    (θ₀ : d → ℝ) (a : Fin N → d → ℝ) (b : Fin N → ℝ) (θ : d → ℝ) :
    rlsObjective θ₀ S₀ a b θ =
      rlsObjective θ₀ S₀ a b (ivRecParam θ₀ S₀ a a b (Fin.last N)) +
        (θ - ivRecParam θ₀ S₀ a a b (Fin.last N)) ⬝ᵥ
          ((ivRecCov S₀ a a (Fin.last N))⁻¹ *ᵥ (θ - ivRecParam θ₀ S₀ a a b (Fin.last N))) := by
  have hw := isWellPosedIVStream_self_of_posDef hS₀ a
  set θN := ivRecParam θ₀ S₀ a a b (Fin.last N)
  set SN := ivRecCov S₀ a a (Fin.last N)
  set δ := θ - θN
  have hθ : θ = θN + δ := (add_sub_cancel θN θ).symm
  have hgrad : S₀⁻¹ *ᵥ (θN - θ₀) + (∑ i : Fin N, (a i ⬝ᵥ θN - b i) • a i) = 0 := by
    rw [← iv_multi_step_residual_reg_eq hw θ₀ b θN, sub_self, Matrix.mulVec_zero]
  have hS₀_symm : (S₀⁻¹)ᵀ = S₀⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS₀.inv.isHermitian.eq
  have hquad_S₀ : (θ - θ₀) ⬝ᵥ (S₀⁻¹ *ᵥ (θ - θ₀)) =
      (θN - θ₀) ⬝ᵥ (S₀⁻¹ *ᵥ (θN - θ₀)) + δ ⬝ᵥ (S₀⁻¹ *ᵥ δ) +
        2 * (δ ⬝ᵥ (S₀⁻¹ *ᵥ (θN - θ₀))) := by
    have hsplit : θ - θ₀ = (θN - θ₀) + δ := by dsimp [δ]; abel
    have hcomm : (θN - θ₀) ⬝ᵥ (S₀⁻¹ *ᵥ δ) = δ ⬝ᵥ (S₀⁻¹ *ᵥ (θN - θ₀)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS₀_symm, dotProduct_comm]
    rw [hsplit, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcomm]
    ring
  have hsum_sq : (∑ i : Fin N, (b i - a i ⬝ᵥ θ) ^ 2) =
      (∑ i : Fin N, (b i - a i ⬝ᵥ θN) ^ 2) + (∑ i : Fin N, (a i ⬝ᵥ δ) ^ 2) +
        2 * (δ ⬝ᵥ ∑ i : Fin N, (a i ⬝ᵥ θN - b i) • a i) := by
    have hterm : ∀ i : Fin N, (b i - a i ⬝ᵥ θ) ^ 2 =
        (b i - a i ⬝ᵥ θN) ^ 2 + (a i ⬝ᵥ δ) ^ 2 + 2 * ((a i ⬝ᵥ θN - b i) * (a i ⬝ᵥ δ)) :=
      fun i ↦ by
        rw [hθ, dotProduct_add]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1; congr 1
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm δ (a i), mul_comm]
  have hSN_quad : δ ⬝ᵥ (SN⁻¹ *ᵥ δ) =
      δ ⬝ᵥ (S₀⁻¹ *ᵥ δ) + ∑ i : Fin N, (a i ⬝ᵥ δ) ^ 2 := by
    rw [inv_ivRecCov_last hw, Matrix.add_mulVec, dotProduct_add, ivCrossMatrix_mulVec,
      dotProduct_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm δ (a i), sq]
  have hlin_zero : δ ⬝ᵥ (S₀⁻¹ *ᵥ (θN - θ₀)) + δ ⬝ᵥ (∑ i : Fin N, (a i ⬝ᵥ θN - b i) • a i) = 0 := by
    rw [← dotProduct_add, hgrad, dotProduct_zero]
  rw [rlsObjective_def, rlsObjective_def, hsum_sq, hquad_S₀, hSN_quad]
  linarith

/-- Global optimality of `ivRecParam θ₀ S₀ a a b (Fin.last N)` for `rlsObjective` when
`S₀.PosDef`. -/
theorem rlsObjective_ivRecParam_last_le {N : ℕ} {S₀ : Matrix d d ℝ} (hS₀ : S₀.PosDef)
    (θ₀ : d → ℝ) (a : Fin N → d → ℝ) (b : Fin N → ℝ) (θ : d → ℝ) :
    rlsObjective θ₀ S₀ a b (ivRecParam θ₀ S₀ a a b (Fin.last N)) ≤
      rlsObjective θ₀ S₀ a b θ := by
  rw [rlsObjective_eq_add_quad hS₀ θ₀ a b θ]
  have hSN_inv : ((ivRecCov S₀ a a (Fin.last N))⁻¹).PosDef :=
    (posDef_ivRecCov_self hS₀ a (Fin.last N)).inv
  set δ := θ - ivRecParam θ₀ S₀ a a b (Fin.last N)
  have hnonneg : 0 ≤ δ ⬝ᵥ ((ivRecCov S₀ a a (Fin.last N))⁻¹ *ᵥ δ) := by
    simpa [star_trivial] using hSN_inv.posSemidef.dotProduct_mulVec_nonneg δ
  linarith

/-- Equality in `rlsObjective` holds if and only if `θ = ivRecParam θ₀ S₀ a a b (Fin.last N)` when
`S₀.PosDef`. -/
theorem rlsObjective_eq_ivRecParam_last_iff {N : ℕ} {S₀ : Matrix d d ℝ} (hS₀ : S₀.PosDef)
    (θ₀ : d → ℝ) (a : Fin N → d → ℝ) (b : Fin N → ℝ) (θ : d → ℝ) :
    rlsObjective θ₀ S₀ a b θ = rlsObjective θ₀ S₀ a b (ivRecParam θ₀ S₀ a a b (Fin.last N)) ↔
      θ = ivRecParam θ₀ S₀ a a b (Fin.last N) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [rlsObjective_eq_add_quad hS₀ θ₀ a b θ] at heq
  set δ := θ - ivRecParam θ₀ S₀ a a b (Fin.last N)
  have hzero : δ ⬝ᵥ ((ivRecCov S₀ a a (Fin.last N))⁻¹ *ᵥ δ) = 0 := by linarith
  have hSN_inv : ((ivRecCov S₀ a a (Fin.last N))⁻¹).PosDef :=
    (posDef_ivRecCov_self hS₀ a (Fin.last N)).inv
  by_contra hne
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < δ ⬝ᵥ ((ivRecCov S₀ a a (Fin.last N))⁻¹ *ᵥ δ) := by
    simpa [star_trivial] using hSN_inv.dotProduct_mulVec_pos hδ
  linarith

/-- **Strict global uniqueness of the symmetric RLS minimizer**: when `S₀.PosDef`, `θ` minimizes
`rlsObjective θ₀ S₀ a b` on `Set.univ` if and only if `θ = ivRecParam θ₀ S₀ a a b (Fin.last N)`. -/
theorem isMinOn_rlsObjective_iff_eq_ivRecParam_last {N : ℕ} {S₀ : Matrix d d ℝ} (hS₀ : S₀.PosDef)
    (θ₀ : d → ℝ) (a : Fin N → d → ℝ) (b : Fin N → ℝ) (θ : d → ℝ) :
    IsMinOn (rlsObjective θ₀ S₀ a b) Set.univ θ ↔
      θ = ivRecParam θ₀ S₀ a a b (Fin.last N) := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ ?_⟩
  · have hle : rlsObjective θ₀ S₀ a b θ ≤
        rlsObjective θ₀ S₀ a b (ivRecParam θ₀ S₀ a a b (Fin.last N)) :=
      hmin (Set.mem_univ _)
    have hge := rlsObjective_ivRecParam_last_le hS₀ θ₀ a b θ
    exact (rlsObjective_eq_ivRecParam_last_iff hS₀ θ₀ a b θ).mp (le_antisymm hle hge)
  · rw [h]
    intro θ' _
    exact rlsObjective_ivRecParam_last_le hS₀ θ₀ a b θ'

end SymmetricRLSPosDef

end SymmetricRLS

section StreamWitnesses

/-- Concrete non-vacuity witness on `Fin 2` (`d = Fin 2`, `N = 2`): an asymmetric instrument
stream `g ≠ a` from `S₀ = 1` satisfies `IsWellPosedIVStream` and matches the regularized batch
estimate. -/
theorem exists_isWellPosedIVStream_asymmetric_fin_two :
    ∃ (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (g a : Fin 2 → Fin 2 → ℝ) (b : Fin 2 → ℝ)
      (θ₀ : Fin 2 → ℝ),
      g ≠ a ∧ IsWellPosedIVStream S₀ g a ∧
      ivRecParam θ₀ S₀ g a b (Fin.last 2) =
        (S₀⁻¹ + ivCrossMatrix g a)⁻¹ *ᵥ (S₀⁻¹ *ᵥ θ₀ + ivRhsVec g b) := by
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let g : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then ![1, 0] else ![0, 1]
  let a : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then ![2, 0] else ![0, 3]
  let b : Fin 2 → ℝ := ![4, 9]
  let θ₀ : Fin 2 → ℝ := ![0, 0]
  have hga_ne : g ≠ a := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    norm_num [g, a] at h0
  have hw : IsWellPosedIVStream S₀ g a := by
    refine ⟨isUnit_one, fun i ↦ ?_⟩
    fin_cases i
    · change 1 + a 0 ⬝ᵥ (ivRecCov S₀ g a (Fin.castSucc 0) *ᵥ g 0) ≠ 0
      simp only [Fin.castSucc_zero, ivRecCov_zero, S₀, Matrix.one_mulVec, g, a, ↓reduceIte,
        dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · change 1 + a 1 ⬝ᵥ (ivRecCov S₀ g a (Fin.castSucc 1) *ᵥ g 1) ≠ 0
      have hS1 : ivRecCov S₀ g a (Fin.castSucc 1) = ivCovStep S₀ (g 0) (a 0) := by
        change ivRecCov S₀ g a (Fin.succ 0) = _
        rw [ivRecCov_succ, Fin.castSucc_zero, ivRecCov_zero]
      rw [hS1]
      simp only [ivCovStep_def, ivGainVec_def, S₀, Matrix.one_mulVec, Matrix.mul_one, g, a,
        ↓reduceIte, Fin.one_eq_zero_iff, Matrix.sub_mulVec, vecMulVec_mulVec_eq_dotProduct_smul,
        dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      norm_num
  exact ⟨S₀, g, a, b, θ₀, hga_ne, hw, ivRecParam_last_eq_batch hw θ₀ b⟩

/-- Negative sharpness witness on `Fin 2`: even when `S₀ = 1` is positive definite, an asymmetric
instrument--regressor pair `(g, a)` with `a 0 ⬝ᵥ g 0 = -1` violates `IsWellPosedIVStream` and
produces a singular precision update `S₀⁻¹ + Matrix.vecMulVec (g 0) (a 0)`. -/
theorem exists_posDef_not_isWellPosedIVStream_fin_two :
    ∃ (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (g a : Fin 1 → Fin 2 → ℝ),
      S₀.PosDef ∧ ¬ IsWellPosedIVStream S₀ g a ∧
      ¬ IsUnit (S₀⁻¹ + ivCrossMatrix g a) := by
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let g : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let a : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![-1, 0]
  have hS₀ : S₀.PosDef := Matrix.PosDef.one
  have hnot_wp : ¬ IsWellPosedIVStream S₀ g a := by
    intro hw
    have h0 := hw.2 0
    simp [S₀, g, a, dotProduct, Fin.sum_univ_two] at h0
  have hnot_unit : ¬ IsUnit (S₀⁻¹ + ivCrossMatrix g a) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [S₀, ivCrossMatrix_apply, g, a, isUnit_iff_ne_zero]
  exact ⟨S₀, g, a, hS₀, hnot_wp, hnot_unit⟩

end StreamWitnesses

end ProbabilityTheory
