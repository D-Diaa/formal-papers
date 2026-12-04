/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SchurLoewner
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.CondDistrib

import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Statistics.Bayesian.MeanSquareError
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Conditional Multivariate Gaussian Distributions

For finite index types `ι` and `κ`, this module develops multivariate Gaussian conditioning in
explicit block-matrix form via Schur complements (`Matrix.schurComplement`), affine Gaussian
pushforwards, and orthogonal residual factorization:

1. **Conditional Gaussian parameters and Markov kernel**:
   - `PaperLib.ProbabilityTheory.condGaussianGain`:
     regression gain $K = \Sigma_{AB} \Sigma_{BB}^{-1}$.
   - `PaperLib.ProbabilityTheory.condGaussianMean`: conditional mean
     $b \mapsto \mu_A + K (b - \mu_B)$.
   - `PaperLib.ProbabilityTheory.condGaussianCov`: conditional covariance
     $\Sigma_{AA} - \Sigma_{AB} \Sigma_{BB}^{-1} \Sigma_{AB}^{\mathrm{T}}$ defined via
     `Matrix.schurComplement`, together with symmetry and block Schur positivity.
   - `PaperLib.ProbabilityTheory.condGaussianKernel`: the conditional Gaussian Markov kernel
     $b \mapsto \mathcal{N}(\mu_{A \mid B}(b), \Sigma_{A \mid B})$.
2. **Orthogonal residual factorization, `HasCondDistrib`, `condDistrib`, and MMSE**:
   - `PaperLib.ProbabilityTheory.map_residual_snd_multivariateGaussian` and
     `PaperLib.ProbabilityTheory.indepFun_residual_snd_multivariateGaussian`: the residual
     $R = A - K B$ and observed block $B$ are jointly Gaussian with block-diagonal covariance and
     therefore independent.
   - `PaperLib.ProbabilityTheory.hasCondDistrib_multivariateGaussian`,
     `PaperLib.ProbabilityTheory.condDistrib_multivariateGaussian`, and their `HasLaw`
     counterparts: the conditional distribution of $A$ given $B$ equals `condGaussianKernel`.
   - `PaperLib.ProbabilityTheory.condExp_ae_eq_integral_condGaussianKernel`,
     `PaperLib.ProbabilityTheory.condExp_ae_eq_condGaussianMean`,
     `PaperLib.ProbabilityTheory.integral_norm_sub_condGaussianMean_sq_eq_trace`, and
     `PaperLib.ProbabilityTheory.integral_norm_sub_condGaussianMean_sq_le`: conditional expectation
     representation, trace identity for the mean-square error, and $L^2$ Bayes optimality.
3. **Positive-definite Woodbury specialization**:
   - `PaperLib.Matrix.PosDef.woodbury_sub_eq_inv_add`: for $C \succ 0$,
     $(I + A^{\mathrm{T}} C^{-1} A) \succ 0$ and
     $I - A^{\mathrm{T}} (A A^{\mathrm{T}} + C)^{-1} A = (I + A^{\mathrm{T}} C^{-1} A)^{-1}$, plus
     `PaperLib.ProbabilityTheory.condGaussianCov_one_eq_inv_add`.

## Main definitions

- `PaperLib.ProbabilityTheory.condGaussianGain`
- `PaperLib.ProbabilityTheory.condGaussianCov`
- `PaperLib.ProbabilityTheory.condGaussianMean`
- `PaperLib.ProbabilityTheory.condGaussianKernel`

## Main results

- `PaperLib.ProbabilityTheory.posSemidef_condGaussianCov`,
  `PaperLib.ProbabilityTheory.posDef_condGaussianCov`: Schur-complement positivity of the
  conditional covariance.
- `PaperLib.ProbabilityTheory.map_residual_snd_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.indepFun_residual_snd_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.indepFun_centeredResidual_snd_multivariateGaussian`: orthogonal
  residual factorization and independence.
- `PaperLib.ProbabilityTheory.hasCondDistrib_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.HasLaw.hasCondDistrib_condGaussianKernel`,
  `PaperLib.ProbabilityTheory.condDistrib_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.HasLaw.condDistrib_eq_condGaussianKernel`: conditional Gaussian
  regular conditional distribution formulas.
- `PaperLib.ProbabilityTheory.condExp_ae_eq_integral_condGaussianKernel`,
  `PaperLib.ProbabilityTheory.HasLaw.condExp_ae_eq_integral_condGaussianKernel`,
  `PaperLib.ProbabilityTheory.condExp_ae_eq_condGaussianMean`,
  `PaperLib.ProbabilityTheory.HasLaw.condExp_ae_eq_condGaussianMean`,
  `PaperLib.ProbabilityTheory.integral_norm_sub_condGaussianMean_sq_eq_trace`,
`PaperLib.ProbabilityTheory.integral_norm_sub_sq_eq_trace_add_integral_norm_condGaussianMean_sub_sq`
  and `PaperLib.ProbabilityTheory.integral_norm_sub_condGaussianMean_sq_le`: conditional
  expectation representation, trace MSE identity, and $L^2$ Bayes optimality.
- `PaperLib.Matrix.PosDef.woodbury_sub_eq_inv_add`,
  `PaperLib.ProbabilityTheory.condGaussianCov_one_eq_inv_add`: positive-definite Woodbury
  specialization.

## References

- Robb J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982,
  doi:10.1002/9780470316559.
- Fuzhen Zhang (ed.), *The Schur Complement and Its Applications*, Springer, 2005,
  doi:10.1007/b105056.
- Diane Valérie Ouellette, "Schur complements and statistics", *Linear Algebra and its
  Applications*, 36 (1981), 187–295, doi:10.1016/0024-3795(81)90232-9.
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped MatrixOrder RealInnerProductSpace

namespace PaperLib

namespace ProbabilityTheory

/-! ### 1. Conditional Gaussian Parameters and Kernel -/

section Parameters

variable {ι κ : Type*}

section GainAndCov

variable [Fintype κ] [DecidableEq κ]

/-- The conditional Gaussian regression gain matrix $K = \Sigma_{AB} \Sigma_{BB}^{-1}$ for
cross-covariance `S_AB : Matrix ι κ ℝ` and observed covariance `S_BB : Matrix κ κ ℝ`. -/
@[expose] noncomputable def condGaussianGain (S_AB : Matrix ι κ ℝ) (S_BB : Matrix κ κ ℝ) :
    Matrix ι κ ℝ :=
  S_AB * S_BB⁻¹

/-- Definitional expansion of `PaperLib.ProbabilityTheory.condGaussianGain`. -/
lemma condGaussianGain_def (S_AB : Matrix ι κ ℝ) (S_BB : Matrix κ κ ℝ) :
    condGaussianGain S_AB S_BB = S_AB * S_BB⁻¹ := rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.condGaussianGain`. -/
@[grind =]
lemma condGaussianGain_apply (S_AB : Matrix ι κ ℝ) (S_BB : Matrix κ κ ℝ) (i : ι) (j : κ) :
    condGaussianGain S_AB S_BB i j = (S_AB * S_BB⁻¹) i j := rfl

/-- When the cross-covariance block vanishes, `condGaussianGain` vanishes. -/
@[simp, grind =]
lemma condGaussianGain_zero_left (S_BB : Matrix κ κ ℝ) :
    condGaussianGain (0 : Matrix ι κ ℝ) S_BB = 0 := by
  simp [condGaussianGain_def]

/-- When the observed covariance block vanishes, `condGaussianGain` vanishes. -/
@[simp, grind =]
lemma condGaussianGain_zero_right (S_AB : Matrix ι κ ℝ) :
    condGaussianGain S_AB (0 : Matrix κ κ ℝ) = 0 := by
  simp [condGaussianGain_def]

/-- Right-multiplying `condGaussianGain S_AB S_BB` by an invertible `S_BB` recovers `S_AB`. -/
lemma condGaussianGain_mul_of_isUnit (S_AB : Matrix ι κ ℝ) {S_BB : Matrix κ κ ℝ}
    (hBB : IsUnit S_BB) :
    condGaussianGain S_AB S_BB * S_BB = S_AB := by
  rw [condGaussianGain_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul S_BB ((Matrix.isUnit_iff_isUnit_det S_BB).mp hBB), Matrix.mul_one]

/-- Right-multiplying `condGaussianGain S_AB S_BB` by a positive-definite `S_BB` recovers
`S_AB`. -/
lemma condGaussianGain_mul_of_posDef (S_AB : Matrix ι κ ℝ) {S_BB : Matrix κ κ ℝ}
    (hBB : S_BB.PosDef) :
    condGaussianGain S_AB S_BB * S_BB = S_AB :=
  condGaussianGain_mul_of_isUnit S_AB hBB.isUnit

/-- The conditional Gaussian covariance matrix
$\Sigma_{AA} - \Sigma_{AB} \Sigma_{BB}^{-1} \Sigma_{AB}^{\mathrm{T}}$, expressed via
`Matrix.schurComplement`. -/
@[expose] noncomputable def condGaussianCov (S_AA : Matrix ι ι ℝ) (S_AB : Matrix ι κ ℝ)
    (S_BB : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  Matrix.schurComplement S_AA S_AB S_BB

/-- Definitional expansion of `PaperLib.ProbabilityTheory.condGaussianCov`. -/
lemma condGaussianCov_def (S_AA : Matrix ι ι ℝ) (S_AB : Matrix ι κ ℝ) (S_BB : Matrix κ κ ℝ) :
    condGaussianCov S_AA S_AB S_BB = Matrix.schurComplement S_AA S_AB S_BB := rfl

/-- Explicit real-transpose form of `PaperLib.ProbabilityTheory.condGaussianCov`:
`condGaussianCov S_AA S_AB S_BB = S_AA - S_AB * S_BB⁻¹ * S_ABᵀ`. -/
lemma condGaussianCov_eq_sub_transpose (S_AA : Matrix ι ι ℝ) (S_AB : Matrix ι κ ℝ)
    (S_BB : Matrix κ κ ℝ) :
    condGaussianCov S_AA S_AB S_BB = S_AA - S_AB * S_BB⁻¹ * S_ABᵀ :=
  Matrix.schurComplement_eq_sub_transpose S_AA S_AB S_BB

/-- Expression of `PaperLib.ProbabilityTheory.condGaussianCov` in terms of `condGaussianGain`:
`condGaussianCov S_AA S_AB S_BB = S_AA - condGaussianGain S_AB S_BB * S_ABᵀ`. -/
lemma condGaussianCov_eq_sub_gain_mul (S_AA : Matrix ι ι ℝ) (S_AB : Matrix ι κ ℝ)
    (S_BB : Matrix κ κ ℝ) :
    condGaussianCov S_AA S_AB S_BB = S_AA - condGaussianGain S_AB S_BB * S_ABᵀ := by
  rw [condGaussianCov_eq_sub_transpose, condGaussianGain_def]

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.condGaussianCov`. -/
@[grind =]
lemma condGaussianCov_apply (S_AA : Matrix ι ι ℝ) (S_AB : Matrix ι κ ℝ) (S_BB : Matrix κ κ ℝ)
    (i j : ι) :
    condGaussianCov S_AA S_AB S_BB i j = S_AA i j - (S_AB * S_BB⁻¹ * S_ABᵀ) i j := by
  rw [condGaussianCov_eq_sub_transpose, Matrix.sub_apply]

/-- When the cross-covariance block `S_AB` is `0`, `condGaussianCov` reduces to `S_AA`. -/
@[simp, grind =]
lemma condGaussianCov_zero_left (S_AA : Matrix ι ι ℝ) (S_BB : Matrix κ κ ℝ) :
    condGaussianCov S_AA (0 : Matrix ι κ ℝ) S_BB = S_AA := by
  simp [condGaussianCov_def]

/-- When the observed covariance block `S_BB` is `0`, `condGaussianCov` reduces to `S_AA`. -/
@[simp, grind =]
lemma condGaussianCov_zero_right (S_AA : Matrix ι ι ℝ) (S_AB : Matrix ι κ ℝ) :
    condGaussianCov S_AA S_AB (0 : Matrix κ κ ℝ) = S_AA := by
  simp [condGaussianCov_def]

/-- The conditional Gaussian covariance of Hermitian diagonal blocks `S_AA` and `S_BB` is
Hermitian. -/
theorem isHermitian_condGaussianCov {S_AA : Matrix ι ι ℝ} (hAA : S_AA.IsHermitian)
    (S_AB : Matrix ι κ ℝ) {S_BB : Matrix κ κ ℝ} (hBB : S_BB.IsHermitian) :
    (condGaussianCov S_AA S_AB S_BB).IsHermitian :=
  Matrix.isHermitian_schurComplement hAA S_AB hBB

/-- The conditional Gaussian covariance of symmetric diagonal blocks `S_AA` and `S_BB` is
symmetric. -/
theorem isSymm_condGaussianCov {S_AA : Matrix ι ι ℝ} (hAA : S_AA.IsSymm) (S_AB : Matrix ι κ ℝ)
    {S_BB : Matrix κ κ ℝ} (hBB : S_BB.IsSymm) :
    (condGaussianCov S_AA S_AB S_BB).IsSymm :=
  Matrix.isSymm_schurComplement hAA S_AB hBB

/-- If the block covariance matrix `Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB` is positive
semidefinite and `S_BB` is positive definite, then `condGaussianCov S_AA S_AB S_BB` is positive
semidefinite. -/
theorem posSemidef_condGaussianCov [Finite ι] {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ}
    {S_BB : Matrix κ κ ℝ} (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef)
    (hBB : S_BB.PosDef) :
    (condGaussianCov S_AA S_AB S_BB).PosSemidef := by
  have hS' : (Matrix.fromBlocks S_AA S_AB S_ABᴴ S_BB).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS
  exact Matrix.posSemidef_schurComplement_of_fromBlocks hS' hBB

/-- If the block covariance matrix `Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB` is positive definite,
then `condGaussianCov S_AA S_AB S_BB` is positive definite. -/
theorem posDef_condGaussianCov [Finite ι] {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ}
    {S_BB : Matrix κ κ ℝ} (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosDef) :
    (condGaussianCov S_AA S_AB S_BB).PosDef := by
  have hS' : (Matrix.fromBlocks S_AA S_AB S_ABᴴ S_BB).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS
  exact Matrix.posDef_schurComplement_of_fromBlocks hS'

end GainAndCov

section MeanAndKernel

variable [Fintype κ] [DecidableEq κ]

/-- The affine conditional Gaussian mean map
$b \mapsto \mu_A + (\Sigma_{AB} \Sigma_{BB}^{-1})(b - \mu_B)$. -/
@[expose] noncomputable def condGaussianMean (μ_A : EuclideanSpace ℝ ι)
    (μ_B : EuclideanSpace ℝ κ) (S_AB : Matrix ι κ ℝ) (S_BB : Matrix κ κ ℝ)
    (b : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ ι :=
  μ_A + (condGaussianGain S_AB S_BB).toEuclideanLin (b - μ_B)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.condGaussianMean`. -/
lemma condGaussianMean_def (μ_A : EuclideanSpace ℝ ι) (μ_B : EuclideanSpace ℝ κ)
    (S_AB : Matrix ι κ ℝ) (S_BB : Matrix κ κ ℝ) (b : EuclideanSpace ℝ κ) :
    condGaussianMean μ_A μ_B S_AB S_BB b =
      μ_A + (condGaussianGain S_AB S_BB).toEuclideanLin (b - μ_B) := rfl

/-- Evaluating the conditional Gaussian mean at the prior mean `μ_B` returns `μ_A`. -/
@[simp, grind =]
lemma condGaussianMean_apply_mean (μ_A : EuclideanSpace ℝ ι) (μ_B : EuclideanSpace ℝ κ)
    (S_AB : Matrix ι κ ℝ) (S_BB : Matrix κ κ ℝ) :
    condGaussianMean μ_A μ_B S_AB S_BB μ_B = μ_A := by
  simp [condGaussianMean_def]

/-- When the cross-covariance block `S_AB` is `0`, `condGaussianMean` reduces to the prior mean
`μ_A`. -/
@[simp, grind =]
lemma condGaussianMean_zero_left (μ_A : EuclideanSpace ℝ ι) (μ_B : EuclideanSpace ℝ κ)
    (S_BB : Matrix κ κ ℝ) (b : EuclideanSpace ℝ κ) :
    condGaussianMean μ_A μ_B (0 : Matrix ι κ ℝ) S_BB b = μ_A := by
  simp [condGaussianMean_def]

/-- Continuity of `PaperLib.ProbabilityTheory.condGaussianMean` in the conditioning vector `b`. -/
@[fun_prop]
theorem continuous_condGaussianMean [Finite ι] (μ_A : EuclideanSpace ℝ ι)
    (μ_B : EuclideanSpace ℝ κ) (S_AB : Matrix ι κ ℝ) (S_BB : Matrix κ κ ℝ) :
    Continuous (condGaussianMean μ_A μ_B S_AB S_BB) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hfun : condGaussianMean μ_A μ_B S_AB S_BB =
      fun b ↦ μ_A + (condGaussianGain S_AB S_BB).toEuclideanLin.toContinuousLinearMap (b - μ_B) :=
    funext fun _ ↦ rfl
  rw [hfun]
  fun_prop

/-- Measurability of `PaperLib.ProbabilityTheory.condGaussianMean` in the conditioning vector
`b`. -/
@[fun_prop]
theorem measurable_condGaussianMean [Finite ι] (μ_A : EuclideanSpace ℝ ι)
    (μ_B : EuclideanSpace ℝ κ) (S_AB : Matrix ι κ ℝ) (S_BB : Matrix κ κ ℝ) :
    Measurable (condGaussianMean μ_A μ_B S_AB S_BB) :=
  (continuous_condGaussianMean μ_A μ_B S_AB S_BB).measurable

variable [Fintype ι] [DecidableEq ι]

/-- The conditional Gaussian Markov kernel sending `b : EuclideanSpace ℝ κ` to the multivariate
Gaussian measure $\mathcal{N}(\mu_{A \mid B}(b), \Sigma_{A \mid B})$ on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def condGaussianKernel (μ_A : EuclideanSpace ℝ ι)
    (μ_B : EuclideanSpace ℝ κ) (S_AA : Matrix ι ι ℝ) (S_AB : Matrix ι κ ℝ)
    (S_BB : Matrix κ κ ℝ) :
    Kernel (EuclideanSpace ℝ κ) (EuclideanSpace ℝ ι) where
  toFun b := multivariateGaussian (condGaussianMean μ_A μ_B S_AB S_BB b)
    (condGaussianCov S_AA S_AB S_BB)
  measurable' := measurable_multivariateGaussian.comp
    ((measurable_condGaussianMean μ_A μ_B S_AB S_BB).prodMk measurable_const)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.condGaussianKernel`. -/
@[simp, grind =]
lemma condGaussianKernel_apply (μ_A : EuclideanSpace ℝ ι) (μ_B : EuclideanSpace ℝ κ)
    (S_AA : Matrix ι ι ℝ) (S_AB : Matrix ι κ ℝ) (S_BB : Matrix κ κ ℝ)
    (b : EuclideanSpace ℝ κ) :
    condGaussianKernel μ_A μ_B S_AA S_AB S_BB b =
      multivariateGaussian (condGaussianMean μ_A μ_B S_AB S_BB b)
        (condGaussianCov S_AA S_AB S_BB) := rfl

/-- `condGaussianKernel` is a Markov kernel. -/
instance instIsMarkovKernelCondGaussianKernel (μ_A : EuclideanSpace ℝ ι)
    (μ_B : EuclideanSpace ℝ κ) (S_AA : Matrix ι ι ℝ) (S_AB : Matrix ι κ ℝ)
    (S_BB : Matrix κ κ ℝ) :
    IsMarkovKernel (condGaussianKernel μ_A μ_B S_AA S_AB S_BB) where
  isProbabilityMeasure b := by
    rw [condGaussianKernel_apply]
    infer_instance

/-- Measurability of `PaperLib.ProbabilityTheory.condGaussianKernel` as a measure-valued map. -/
@[fun_prop]
theorem measurable_condGaussianKernel (μ_A : EuclideanSpace ℝ ι) (μ_B : EuclideanSpace ℝ κ)
    (S_AA : Matrix ι ι ℝ) (S_AB : Matrix ι κ ℝ) (S_BB : Matrix κ κ ℝ) :
    Measurable (condGaussianKernel μ_A μ_B S_AA S_AB S_BB) :=
  Kernel.measurable _

/-- When the cross-covariance block `S_AB` is `0`, `condGaussianKernel` evaluates at every `b`
to the marginal Gaussian `multivariateGaussian μ_A S_AA`. -/
lemma condGaussianKernel_zero_left (μ_A : EuclideanSpace ℝ ι) (μ_B : EuclideanSpace ℝ κ)
    (S_AA : Matrix ι ι ℝ) (S_BB : Matrix κ κ ℝ) (b : EuclideanSpace ℝ κ) :
    condGaussianKernel μ_A μ_B S_AA 0 S_BB b = multivariateGaussian μ_A S_AA := by
  simp [condGaussianKernel_apply]

/-- The Bochner mean of `condGaussianKernel μ_A μ_B S_AA S_AB S_BB b` is
`condGaussianMean μ_A μ_B S_AB S_BB b`. -/
lemma integral_id_condGaussianKernel (μ_A : EuclideanSpace ℝ ι) (μ_B : EuclideanSpace ℝ κ)
    (S_AA : Matrix ι ι ℝ) (S_AB : Matrix ι κ ℝ) (S_BB : Matrix κ κ ℝ)
    (b : EuclideanSpace ℝ κ) :
    ∫ x, x ∂(condGaussianKernel μ_A μ_B S_AA S_AB S_BB b) =
      condGaussianMean μ_A μ_B S_AB S_BB b := by
  rw [condGaussianKernel_apply, integral_id_multivariateGaussian]

/-- When `Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB` is positive semidefinite and `S_BB` is positive
definite, the covariance bilinear form of `condGaussianKernel μ_A μ_B S_AA S_AB S_BB b` is
represented by `condGaussianCov S_AA S_AB S_BB`. -/
lemma covarianceBilin_condGaussianKernel (μ_A : EuclideanSpace ℝ ι) (μ_B : EuclideanSpace ℝ κ)
    {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ} {S_BB : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef) (hBB : S_BB.PosDef)
    (b : EuclideanSpace ℝ κ) (x y : EuclideanSpace ℝ ι) :
    covarianceBilin (condGaussianKernel μ_A μ_B S_AA S_AB S_BB b) x y =
      x ⬝ᵥ condGaussianCov S_AA S_AB S_BB *ᵥ y := by
  rw [condGaussianKernel_apply, covarianceBilin_multivariateGaussian
    (posSemidef_condGaussianCov hS hBB)]

end MeanAndKernel

end Parameters

/-! ### 2. Orthogonal Residual Factorization and Independence -/

section Residual

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private noncomputable def residualBlockMatrix (K : Matrix ι κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks 1 (-K) 0 1

private lemma sumEquivProd_residualBlockMatrix_toEuclideanLin (K : Matrix ι κ ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ κ)) :
    EuclideanSpace.sumEquivProd ((residualBlockMatrix K).toEuclideanLin z) =
      ((EuclideanSpace.sumEquivProd z).1 - K.toEuclideanLin (EuclideanSpace.sumEquivProd z).2,
       (EuclideanSpace.sumEquivProd z).2) := by
  ext i
  · have hl : ((residualBlockMatrix K).toEuclideanLin z).ofLp (Sum.inl i) =
        ∑ x : ι ⊕ κ, residualBlockMatrix K (Sum.inl i) x * z x := by
      rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    have hsum : (∑ x : ι ⊕ κ, residualBlockMatrix K (Sum.inl i) x * z x) =
        (∑ j : ι, (1 : Matrix ι ι ℝ) i j * z (Sum.inl j)) +
          ∑ k : κ, (-K i k) * z (Sum.inr k) := by
      rw [Fintype.sum_sum_type]
      rfl
    have hK : (K.toEuclideanLin (EuclideanSpace.sumEquivProd z).2).ofLp i =
        ∑ k : κ, K i k * z (Sum.inr k) := by
      rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      rfl
    change ((residualBlockMatrix K).toEuclideanLin z).ofLp (Sum.inl i) =
      (EuclideanSpace.sumEquivProd z).1.ofLp i -
        (K.toEuclideanLin (EuclideanSpace.sumEquivProd z).2).ofLp i
    rw [hl, hsum, hK]
    simp [Matrix.one_apply, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  · have hr : ((residualBlockMatrix K).toEuclideanLin z).ofLp (Sum.inr i) =
        ∑ x : ι ⊕ κ, residualBlockMatrix K (Sum.inr i) x * z x := by
      rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    have hsum : (∑ x : ι ⊕ κ, residualBlockMatrix K (Sum.inr i) x * z x) =
        (∑ j : ι, (0 : Matrix κ ι ℝ) i j * z (Sum.inl j)) +
          ∑ k : κ, (1 : Matrix κ κ ℝ) i k * z (Sum.inr k) := by
      rw [Fintype.sum_sum_type]
      rfl
    change ((residualBlockMatrix K).toEuclideanLin z).ofLp (Sum.inr i) =
      (EuclideanSpace.sumEquivProd z).2.ofLp i
    rw [hr, hsum]
    simp [Matrix.one_apply]

private lemma residualBlockMatrix_toEuclideanLin_eq (K : Matrix ι κ ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ κ)) :
    (residualBlockMatrix K).toEuclideanLin z =
      EuclideanSpace.sumEquivProd.symm
        ((EuclideanSpace.sumEquivProd z).1 - K.toEuclideanLin (EuclideanSpace.sumEquivProd z).2,
         (EuclideanSpace.sumEquivProd z).2) := by
  apply EuclideanSpace.sumEquivProd.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact sumEquivProd_residualBlockMatrix_toEuclideanLin K z

private lemma residualBlockMatrix_mul_cov_mul_transpose
    (S_AA : Matrix ι ι ℝ) (S_AB : Matrix ι κ ℝ) {S_BB : Matrix κ κ ℝ} (hBB : S_BB.PosDef) :
    residualBlockMatrix (condGaussianGain S_AB S_BB) *
        Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB *
        (residualBlockMatrix (condGaussianGain S_AB S_BB))ᵀ =
      Matrix.fromBlocks (condGaussianCov S_AA S_AB S_BB) 0 0 S_BB := by
  let K := condGaussianGain S_AB S_BB
  have hKmul : K * S_BB = S_AB := condGaussianGain_mul_of_posDef S_AB hBB
  have hBBsym : S_BBᵀ = S_BB := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hBB.isHermitian.eq
  have hBBK : S_BB * Kᵀ = S_ABᵀ := by
    calc S_BB * Kᵀ = S_BBᵀ * Kᵀ := by rw [hBBsym]
      _ = (K * S_BB)ᵀ := (Matrix.transpose_mul K S_BB).symm
      _ = S_ABᵀ := by rw [hKmul]
  change Matrix.fromBlocks 1 (-K) 0 1 * Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB *
      (Matrix.fromBlocks 1 (-K) 0 1)ᵀ =
    Matrix.fromBlocks (condGaussianCov S_AA S_AB S_BB) 0 0 S_BB
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_neg,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg]
  rw [hKmul, hBBK]
  simp only [add_neg_cancel, Matrix.zero_mul, neg_zero, add_zero]
  rw [← sub_eq_add_neg, condGaussianCov_eq_sub_gain_mul]

/-- **Orthogonal residual joint Gaussian law**: for $Z = (A, B) \sim \mathcal{N}(\mu, \Sigma)$
with $\Sigma = \begin{pmatrix} \Sigma_{AA} & \Sigma_{AB} \\ \Sigma_{AB}^{\mathrm{T}} &
\Sigma_{BB} \end{pmatrix} \succeq 0$ and $\Sigma_{BB} \succ 0$, setting
$K = \Sigma_{AB} \Sigma_{BB}^{-1}$, the pair $(A - K B, B)$ is jointly Gaussian with
block-diagonal covariance `Matrix.fromBlocks (condGaussianCov S_AA S_AB S_BB) 0 0 S_BB`. -/
theorem map_residual_snd_multivariateGaussian
    (μ : EuclideanSpace ℝ (ι ⊕ κ)) {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ}
    {S_BB : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef) (hBB : S_BB.PosDef) :
    (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)).map
        (fun z ↦ EuclideanSpace.sumEquivProd.symm
          ((EuclideanSpace.sumEquivProd z).1 -
            (condGaussianGain S_AB S_BB).toEuclideanLin (EuclideanSpace.sumEquivProd z).2,
           (EuclideanSpace.sumEquivProd z).2)) =
      multivariateGaussian
        (EuclideanSpace.sumEquivProd.symm
          ((EuclideanSpace.sumEquivProd μ).1 -
            (condGaussianGain S_AB S_BB).toEuclideanLin (EuclideanSpace.sumEquivProd μ).2,
           (EuclideanSpace.sumEquivProd μ).2))
        (Matrix.fromBlocks (condGaussianCov S_AA S_AB S_BB) 0 0 S_BB) := by
  let L := residualBlockMatrix (condGaussianGain S_AB S_BB)
  have hfun : (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ EuclideanSpace.sumEquivProd.symm
      ((EuclideanSpace.sumEquivProd z).1 -
        (condGaussianGain S_AB S_BB).toEuclideanLin (EuclideanSpace.sumEquivProd z).2,
       (EuclideanSpace.sumEquivProd z).2)) = fun z ↦ L.toEuclideanLin z + 0 := by
    funext z
    rw [add_zero, residualBlockMatrix_toEuclideanLin_eq]
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian μ hS L 0,
    add_zero, residualBlockMatrix_toEuclideanLin_eq,
    residualBlockMatrix_mul_cov_mul_transpose S_AA S_AB hBB]

/-- **Independence of regression residual and observed block**: under
$\mathcal{N}(\mu, \Sigma)$ with $\Sigma_{BB} \succ 0$, the uncentered residual
$A - \Sigma_{AB} \Sigma_{BB}^{-1} B$ is independent of $B$. -/
theorem indepFun_residual_snd_multivariateGaussian
    (μ : EuclideanSpace ℝ (ι ⊕ κ)) {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ}
    {S_BB : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef) (hBB : S_BB.PosDef) :
    IndepFun
      (fun z ↦ (EuclideanSpace.sumEquivProd z).1 -
        (condGaussianGain S_AB S_BB).toEuclideanLin (EuclideanSpace.sumEquivProd z).2)
      (fun z ↦ (EuclideanSpace.sumEquivProd z).2)
      (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) := by
  let L := residualBlockMatrix (condGaussianGain S_AB S_BB)
  let S_diag : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
    Matrix.fromBlocks (condGaussianCov S_AA S_AB S_BB) 0 0 S_BB
  let m_diag : EuclideanSpace ℝ (ι ⊕ κ) :=
    EuclideanSpace.sumEquivProd.symm
      ((EuclideanSpace.sumEquivProd μ).1 -
        (condGaussianGain S_AB S_BB).toEuclideanLin (EuclideanSpace.sumEquivProd μ).2,
       (EuclideanSpace.sumEquivProd μ).2)
  have hS_diag : S_diag.PosSemidef := by
    have hL : (L * Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB * Lᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS.mul_mul_conjTranspose_same L
    rwa [residualBlockMatrix_mul_cov_mul_transpose S_AA S_AB hBB] at hL
  have hsub : S_diag.submatrix Sum.inl Sum.inr = 0 := rfl
  have hind := (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff m_diag
    hS_diag).mpr hsub
  rw [← map_residual_snd_multivariateGaussian μ hS hBB] at hind
  let φ : EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ (ι ⊕ κ) :=
    fun z ↦ EuclideanSpace.sumEquivProd.symm
      ((EuclideanSpace.sumEquivProd z).1 -
        (condGaussianGain S_AB S_BB).toEuclideanLin (EuclideanSpace.sumEquivProd z).2,
       (EuclideanSpace.sumEquivProd z).2)
  have hφ_meas : Measurable φ := by
    have heq : φ = L.toEuclideanLin.toContinuousLinearMap := by
      funext z
      exact (residualBlockMatrix_toEuclideanLin_eq (condGaussianGain S_AB S_BB) z).symm
    rw [heq]
    fun_prop
  have hind' := (indepFun_iff_map_prod_eq_prod_map_map
    (Measurable.aemeasurable (by fun_prop)) (Measurable.aemeasurable (by fun_prop))).mp hind
  have hind_comp := (indepFun_iff_map_prod_eq_prod_map_map
    (μ := multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB))
    (f := fun z ↦ (EuclideanSpace.sumEquivProd (φ z)).1)
    (g := fun z ↦ (EuclideanSpace.sumEquivProd (φ z)).2)
    (Measurable.aemeasurable (by fun_prop)) (Measurable.aemeasurable (by fun_prop))).mpr ?_
  · convert hind_comp using 1 <;> funext z <;> simp [φ]
  · change (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)).map
        ((fun y ↦ ((EuclideanSpace.sumEquivProd y).1, (EuclideanSpace.sumEquivProd y).2)) ∘ φ) =
      ((multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)).map
        ((fun y ↦ (EuclideanSpace.sumEquivProd y).1) ∘ φ)).prod
        ((multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)).map
          ((fun y ↦ (EuclideanSpace.sumEquivProd y).2) ∘ φ))
    rw [← Measure.map_map (by fun_prop) hφ_meas,
      ← Measure.map_map (by fun_prop) hφ_meas,
      ← Measure.map_map (by fun_prop) hφ_meas]
    exact hind'

/-- **Independence of centered regression residual and observed block**: under
$\mathcal{N}(\mu, \Sigma)$ with $\Sigma_{BB} \succ 0$, the centered residual
$A - \mu_{A \mid B}(B)$ is independent of $B$. -/
theorem indepFun_centeredResidual_snd_multivariateGaussian
    (μ : EuclideanSpace ℝ (ι ⊕ κ)) {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ}
    {S_BB : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef) (hBB : S_BB.PosDef) :
    IndepFun
      (fun z ↦ (EuclideanSpace.sumEquivProd z).1 -
        condGaussianMean (EuclideanSpace.sumEquivProd μ).1 (EuclideanSpace.sumEquivProd μ).2
          S_AB S_BB (EuclideanSpace.sumEquivProd z).2)
      (fun z ↦ (EuclideanSpace.sumEquivProd z).2)
      (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) := by
  let c : EuclideanSpace ℝ ι :=
    (EuclideanSpace.sumEquivProd μ).1 -
      (condGaussianGain S_AB S_BB).toEuclideanLin (EuclideanSpace.sumEquivProd μ).2
  have hcomp := (indepFun_residual_snd_multivariateGaussian μ hS hBB).comp
    (measurable_id.sub_const c) measurable_id
  convert hcomp using 1
  · funext z
    simp only [Function.comp_apply, id_eq, condGaussianMean_def, map_sub, c]
    abel
  · rfl

end Residual

/-! ### 3. Conditional Distribution (`HasCondDistrib` and `condDistrib`) -/

section CondDistribSection

private lemma measurable_sumEquivProd_fst {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Measurable (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd z).1) := by
  fun_prop

private lemma measurable_sumEquivProd_snd {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Measurable (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd z).2) := by
  fun_prop

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private lemma compProd_condGaussianKernel_eq_map_prod
    (μ_A : EuclideanSpace ℝ ι) (μ_B : EuclideanSpace ℝ κ)
    {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ} {S_BB : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef) (hBB : S_BB.PosDef) :
    multivariateGaussian μ_B S_BB ⊗ₘ condGaussianKernel μ_A μ_B S_AA S_AB S_BB =
      ((multivariateGaussian μ_B S_BB).prod
          (multivariateGaussian
            (μ_A - (condGaussianGain S_AB S_BB).toEuclideanLin μ_B)
            (condGaussianCov S_AA S_AB S_BB))).map
        (fun p ↦ (p.1, p.2 + (condGaussianGain S_AB S_BB).toEuclideanLin p.1)) := by
  have hcov : (condGaussianCov S_AA S_AB S_BB).PosSemidef := posSemidef_condGaussianCov hS hBB
  have hmap (b : EuclideanSpace ℝ κ) :
      condGaussianKernel μ_A μ_B S_AA S_AB S_BB b =
        (multivariateGaussian (μ_A - (condGaussianGain S_AB S_BB).toEuclideanLin μ_B)
          (condGaussianCov S_AA S_AB S_BB)).map
            (fun r ↦ r + (condGaussianGain S_AB S_BB).toEuclideanLin b) := by
    have hlin : (fun r : EuclideanSpace ℝ ι ↦
        r + (condGaussianGain S_AB S_BB).toEuclideanLin b) =
        fun r ↦ (1 : Matrix ι ι ℝ).toEuclideanLin r +
          (condGaussianGain S_AB S_BB).toEuclideanLin b := by
      funext r
      simp
    rw [condGaussianKernel_apply, hlin,
      TauCeti.Probability.map_affine_multivariateGaussian _ hcov 1]
    simp only [Matrix.toLpLin_one, LinearMap.id_coe, id_eq, Matrix.one_mul, Matrix.transpose_one,
      Matrix.mul_one, condGaussianMean_def, map_sub]
    congr 1
    abel
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply (hs.preimage (by fun_prop))]
  congr with b
  rw [hmap b, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

private lemma residual_hasLaw_multivariateGaussian
    (μ : EuclideanSpace ℝ (ι ⊕ κ)) {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ}
    {S_BB : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef) (hBB : S_BB.PosDef) :
    HasLaw
      (fun z ↦ (EuclideanSpace.sumEquivProd z).1 -
        (condGaussianGain S_AB S_BB).toEuclideanLin (EuclideanSpace.sumEquivProd z).2)
      (multivariateGaussian
        ((EuclideanSpace.sumEquivProd μ).1 -
          (condGaussianGain S_AB S_BB).toEuclideanLin (EuclideanSpace.sumEquivProd μ).2)
        (condGaussianCov S_AA S_AB S_BB))
      (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) := by
  refine ⟨by fun_prop, ?_⟩
  let L_res : Matrix ι (ι ⊕ κ) ℝ := Matrix.fromCols 1 (-condGaussianGain S_AB S_BB)
  have hL_res (z : EuclideanSpace ℝ (ι ⊕ κ)) :
      L_res.toEuclideanLin z =
        (EuclideanSpace.sumEquivProd z).1 -
          (condGaussianGain S_AB S_BB).toEuclideanLin (EuclideanSpace.sumEquivProd z).2 := by
    ext i
    have hl : (L_res.toEuclideanLin z).ofLp i = ∑ x : ι ⊕ κ, L_res i x * z x := by
      rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    have hK : ((condGaussianGain S_AB S_BB).toEuclideanLin
        (EuclideanSpace.sumEquivProd z).2).ofLp i =
        ∑ k : κ, condGaussianGain S_AB S_BB i k * z (Sum.inr k) := by
      rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      rfl
    change (L_res.toEuclideanLin z).ofLp i =
      (EuclideanSpace.sumEquivProd z).1.ofLp i -
        ((condGaussianGain S_AB S_BB).toEuclideanLin (EuclideanSpace.sumEquivProd z).2).ofLp i
    rw [hl, Fintype.sum_sum_type, hK]
    simp [L_res, Matrix.one_apply, sub_eq_add_neg]
  have hcov : L_res * Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB * L_resᵀ =
      condGaussianCov S_AA S_AB S_BB := by
    let K := condGaussianGain S_AB S_BB
    have hKmul : K * S_BB = S_AB := condGaussianGain_mul_of_posDef S_AB hBB
    change Matrix.fromCols 1 (-K) * Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB *
        (Matrix.fromCols 1 (-K))ᵀ =
      condGaussianCov S_AA S_AB S_BB
    rw [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.neg_mul,
      Matrix.transpose_neg, Matrix.mul_neg]
    rw [hKmul, add_neg_cancel, Matrix.zero_mul, neg_zero, add_zero, ← sub_eq_add_neg,
      condGaussianCov_eq_sub_gain_mul]
  have haff := TauCeti.Probability.map_affine_multivariateGaussian μ hS L_res 0
  simpa only [add_zero, hL_res, hcov] using haff

private lemma snd_hasLaw_multivariateGaussian
    (μ : EuclideanSpace ℝ (ι ⊕ κ)) {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ}
    {S_BB : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef) :
    HasLaw (fun z ↦ (EuclideanSpace.sumEquivProd z).2)
      (multivariateGaussian (EuclideanSpace.sumEquivProd μ).2 S_BB)
      (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) := by
  refine ⟨by fun_prop, ?_⟩
  let L_snd : Matrix κ (ι ⊕ κ) ℝ := Matrix.fromCols 0 1
  have hL_snd (z : EuclideanSpace ℝ (ι ⊕ κ)) :
      L_snd.toEuclideanLin z = (EuclideanSpace.sumEquivProd z).2 := by
    ext i
    have hl : (L_snd.toEuclideanLin z).ofLp i = ∑ x : ι ⊕ κ, L_snd i x * z x := by
      rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    change (L_snd.toEuclideanLin z).ofLp i = (EuclideanSpace.sumEquivProd z).2.ofLp i
    rw [hl, Fintype.sum_sum_type]
    simp [L_snd, Matrix.one_apply]
  have hcov : L_snd * Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB * L_sndᵀ = S_BB := by
    change Matrix.fromCols (0 : Matrix κ ι ℝ) (1 : Matrix κ κ ℝ) *
        Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB *
        (Matrix.fromCols (0 : Matrix κ ι ℝ) (1 : Matrix κ κ ℝ))ᵀ = S_BB
    rw [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
    simp
  have haff := TauCeti.Probability.map_affine_multivariateGaussian μ hS L_snd 0
  simpa only [add_zero, hL_snd, hcov] using haff

/-- **Conditional Gaussian distribution (`HasCondDistrib`)**: for a jointly Gaussian measure
$\mathcal{N}(\mu, \Sigma)$ on `EuclideanSpace ℝ (ι ⊕ κ)` with $\Sigma_{BB} \succ 0$, the regular
conditional law of the first block given the second is `condGaussianKernel`. -/
theorem hasCondDistrib_multivariateGaussian
    (μ : EuclideanSpace ℝ (ι ⊕ κ)) {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ}
    {S_BB : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef) (hBB : S_BB.PosDef) :
    HasCondDistrib
      (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
      (fun z ↦ (EuclideanSpace.sumEquivProd z).2)
      (condGaussianKernel (EuclideanSpace.sumEquivProd μ).1 (EuclideanSpace.sumEquivProd μ).2
        S_AA S_AB S_BB)
      (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) := by
  let P := multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)
  let B : EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ κ :=
    fun z ↦ (EuclideanSpace.sumEquivProd z).2
  let R : EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ ι :=
    fun z ↦ (EuclideanSpace.sumEquivProd z).1 -
      (condGaussianGain S_AB S_BB).toEuclideanLin (EuclideanSpace.sumEquivProd z).2
  have hB : HasLaw B (multivariateGaussian (EuclideanSpace.sumEquivProd μ).2 S_BB) P :=
    snd_hasLaw_multivariateGaussian μ hS
  have hR : HasLaw R
      (multivariateGaussian
        ((EuclideanSpace.sumEquivProd μ).1 -
          (condGaussianGain S_AB S_BB).toEuclideanLin (EuclideanSpace.sumEquivProd μ).2)
        (condGaussianCov S_AA S_AB S_BB)) P :=
    residual_hasLaw_multivariateGaussian μ hS hBB
  have hind : IndepFun B R P := (indepFun_residual_snd_multivariateGaussian μ hS hBB).symm
  have hprod := hind.hasLaw_prod hB hR
  refine ⟨by fun_prop, ?_⟩
  rw [hB.map_eq, compProd_condGaussianKernel_eq_map_prod _ _ hS hBB, ← hprod.map_eq,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp [B, R]

/-- **Conditional Gaussian distribution (`HasCondDistrib`) under `HasLaw`**: if a random vector
`X : Ω → EuclideanSpace ℝ (ι ⊕ κ)` has law $\mathcal{N}(\mu, \Sigma)$ with $\Sigma_{BB} \succ 0$,
then the conditional distribution of its first block given its second block is
`condGaussianKernel`. -/
theorem HasLaw.hasCondDistrib_condGaussianKernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (ι ⊕ κ)} {μ : EuclideanSpace ℝ (ι ⊕ κ)}
    {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ} {S_BB : Matrix κ κ ℝ}
    (hX : HasLaw X (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) P)
    (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef) (hBB : S_BB.PosDef) :
    HasCondDistrib
      (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1)
      (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2)
      (condGaussianKernel (EuclideanSpace.sumEquivProd μ).1 (EuclideanSpace.sumEquivProd μ).2
        S_AA S_AB S_BB)
      P := by
  have hbase := hasCondDistrib_multivariateGaussian μ hS hBB
  have hX_meas : AEMeasurable X P := hX.aemeasurable
  refine ⟨(measurable_sumEquivProd_snd.prodMk
      measurable_sumEquivProd_fst).aemeasurable.comp_aemeasurable hX_meas, ?_⟩
  have hB : P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) =
      (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)).map
        (fun z ↦ (EuclideanSpace.sumEquivProd z).2) := by
    rw [← hX.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX_meas]
    rfl
  rw [hB, ← hbase.map_eq, ← hX.map_eq,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX_meas]
  rfl

/-- **Almost-everywhere `condDistrib` formula for a multivariate Gaussian measure**: the Mathlib
regular conditional distribution `condDistrib` agrees almost everywhere under the marginal of $B$
with `condGaussianKernel`. -/
theorem condDistrib_multivariateGaussian
    (μ : EuclideanSpace ℝ (ι ⊕ κ)) {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ}
    {S_BB : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef) (hBB : S_BB.PosDef) :
    condDistrib
        (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
        (fun z ↦ (EuclideanSpace.sumEquivProd z).2)
        (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) =ᵐ[
      (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)).map
        (fun z ↦ (EuclideanSpace.sumEquivProd z).2)]
      condGaussianKernel (EuclideanSpace.sumEquivProd μ).1 (EuclideanSpace.sumEquivProd μ).2
        S_AA S_AB S_BB :=
  condDistrib_ae_eq_of_measure_eq_compProd (by fun_prop) (by fun_prop)
    (hasCondDistrib_multivariateGaussian μ hS hBB).map_eq

/-- **Almost-everywhere `condDistrib` formula under `HasLaw`**: if
`X : Ω → EuclideanSpace ℝ (ι ⊕ κ)` has law $\mathcal{N}(\mu, \Sigma)$ with $\Sigma_{BB} \succ 0$,
then `condDistrib` of its first block given its second block equals `condGaussianKernel`
almost everywhere under the law of the second block. -/
theorem HasLaw.condDistrib_eq_condGaussianKernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ (ι ⊕ κ)} {μ : EuclideanSpace ℝ (ι ⊕ κ)}
    {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ} {S_BB : Matrix κ κ ℝ}
    (hX : HasLaw X (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) P)
    (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef) (hBB : S_BB.PosDef) :
    condDistrib
        (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) P =ᵐ[
      P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2)]
      condGaussianKernel (EuclideanSpace.sumEquivProd μ).1 (EuclideanSpace.sumEquivProd μ).2
        S_AA S_AB S_BB :=
  condDistrib_ae_eq_of_measure_eq_compProd
    (measurable_sumEquivProd_snd.aemeasurable.comp_aemeasurable hX.aemeasurable)
    (measurable_sumEquivProd_fst.aemeasurable.comp_aemeasurable hX.aemeasurable)
    (HasLaw.hasCondDistrib_condGaussianKernel hX hS hBB).map_eq

end CondDistribSection

/-! ### 4. Conditional Expectation, Trace Identity, and MMSE Optimality -/

section CondExpAndMMSE

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Conditional expectation of a strongly measurable integrable function $f(A)$ given the
second block $B$ under a multivariate Gaussian measure equals the integral of $f$ against
`condGaussianKernel`. -/
theorem condExp_ae_eq_integral_condGaussianKernel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : EuclideanSpace ℝ (ι ⊕ κ)) {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ}
    {S_BB : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef) (hBB : S_BB.PosDef)
    {f : EuclideanSpace ℝ ι → E} (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun z ↦ f (EuclideanSpace.sumEquivProd z).1)
      (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB))) :
    (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB))[
        fun z ↦ f (EuclideanSpace.sumEquivProd z).1 |
        MeasurableSpace.comap (fun z ↦ (EuclideanSpace.sumEquivProd z).2) inferInstance] =ᵐ[
      multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)]
      fun z ↦ ∫ a, f a ∂condGaussianKernel
        (EuclideanSpace.sumEquivProd μ).1 (EuclideanSpace.sumEquivProd μ).2
        S_AA S_AB S_BB (EuclideanSpace.sumEquivProd z).2 := by
  let P := multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)
  let A : EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ ι :=
    fun z ↦ (EuclideanSpace.sumEquivProd z).1
  let B : EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ κ :=
    fun z ↦ (EuclideanSpace.sumEquivProd z).2
  have h1 := condExp_ae_eq_integral_condDistrib (μ := P) (X := B) (Y := A)
    (by fun_prop) (Measurable.aemeasurable (by fun_prop)) hf hf_int
  have hcd := condDistrib_multivariateGaussian μ hS hBB
  have h2 : (fun z ↦ condDistrib A B P (B z)) =ᵐ[P]
      fun z ↦ condGaussianKernel (EuclideanSpace.sumEquivProd μ).1
        (EuclideanSpace.sumEquivProd μ).2 S_AA S_AB S_BB (B z) :=
    ae_of_ae_map (by fun_prop) hcd
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1, hz2]

/-- Conditional expectation of a strongly measurable integrable function $f(A(\omega))$ given a
measurable second block $B(\omega)$ under `HasLaw X (multivariateGaussian μ S) P`. -/
theorem HasLaw.condExp_ae_eq_integral_condGaussianKernel
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : Ω → EuclideanSpace ℝ (ι ⊕ κ)} {μ : EuclideanSpace ℝ (ι ⊕ κ)}
    {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ} {S_BB : Matrix κ κ ℝ}
    (hX : HasLaw X (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) P)
    (hB : Measurable (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2))
    (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef) (hBB : S_BB.PosDef)
    {f : EuclideanSpace ℝ ι → E} (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun ω ↦ f (EuclideanSpace.sumEquivProd (X ω)).1) P) :
    P[fun ω ↦ f (EuclideanSpace.sumEquivProd (X ω)).1 |
        MeasurableSpace.comap (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) inferInstance] =ᵐ[P]
      fun ω ↦ ∫ a, f a ∂condGaussianKernel
        (EuclideanSpace.sumEquivProd μ).1 (EuclideanSpace.sumEquivProd μ).2
        S_AA S_AB S_BB (EuclideanSpace.sumEquivProd (X ω)).2 := by
  let A : Ω → EuclideanSpace ℝ ι := fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1
  let B : Ω → EuclideanSpace ℝ κ := fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2
  have hA : AEMeasurable A P :=
    measurable_sumEquivProd_fst.aemeasurable.comp_aemeasurable hX.aemeasurable
  have h1 := condExp_ae_eq_integral_condDistrib (μ := P) (X := B) (Y := A) hB hA hf hf_int
  have hcd := HasLaw.condDistrib_eq_condGaussianKernel hX hS hBB
  have h2 : (fun ω ↦ condDistrib A B P (B ω)) =ᵐ[P]
      fun ω ↦ condGaussianKernel (EuclideanSpace.sumEquivProd μ).1
        (EuclideanSpace.sumEquivProd μ).2 S_AA S_AB S_BB (B ω) :=
    ae_of_ae_map hB.aemeasurable hcd
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [hω1, hω2]

/-- The conditional expectation of the first coordinate block $A$ given the second coordinate
block $B$ under a multivariate Gaussian measure equals `condGaussianMean ... B` almost
everywhere. -/
theorem condExp_ae_eq_condGaussianMean
    (μ : EuclideanSpace ℝ (ι ⊕ κ)) {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ}
    {S_BB : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef) (hBB : S_BB.PosDef) :
    (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB))[
        fun z ↦ (EuclideanSpace.sumEquivProd z).1 |
        MeasurableSpace.comap (fun z ↦ (EuclideanSpace.sumEquivProd z).2) inferInstance] =ᵐ[
      multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)]
      fun z ↦ condGaussianMean
        (EuclideanSpace.sumEquivProd μ).1 (EuclideanSpace.sumEquivProd μ).2
        S_AB S_BB (EuclideanSpace.sumEquivProd z).2 := by
  have hint : Integrable (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
      (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) ∘L
      EuclideanSpace.sumEquivProd.toContinuousLinearMap).integrable_comp
      IsGaussian.integrable_id
  have h := condExp_ae_eq_integral_condGaussianKernel μ hS hBB
    (f := id) stronglyMeasurable_id hint
  filter_upwards [h] with z hz
  simpa only [id_eq, integral_id_condGaussianKernel] using hz

/-- The conditional expectation of the first block given a measurable second block under
`HasLaw X (multivariateGaussian μ S) P` equals `condGaussianMean ... B` almost everywhere. -/
theorem HasLaw.condExp_ae_eq_condGaussianMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ (ι ⊕ κ)} {μ : EuclideanSpace ℝ (ι ⊕ κ)}
    {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ} {S_BB : Matrix κ κ ℝ}
    (hX : HasLaw X (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) P)
    (hB : Measurable (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2))
    (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef) (hBB : S_BB.PosDef) :
    P[fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1 |
        MeasurableSpace.comap (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) inferInstance] =ᵐ[P]
      fun ω ↦ condGaussianMean
        (EuclideanSpace.sumEquivProd μ).1 (EuclideanSpace.sumEquivProd μ).2
        S_AB S_BB (EuclideanSpace.sumEquivProd (X ω)).2 := by
  have hint_law : Integrable (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
      (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) ∘L
      EuclideanSpace.sumEquivProd.toContinuousLinearMap).integrable_comp
      IsGaussian.integrable_id
  have hint : Integrable (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1) P := by
    rw [← hX.map_eq] at hint_law
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).mp hint_law
  have h := HasLaw.condExp_ae_eq_integral_condGaussianKernel hX hB hS hBB
    (f := id) stronglyMeasurable_id hint
  filter_upwards [h] with ω hω
  simpa only [id_eq, integral_id_condGaussianKernel] using hω

/-- **Trace identity for conditional Gaussian MMSE**: the expected squared Euclidean estimation
error of `condGaussianMean` equals the trace of `condGaussianCov`. -/
theorem integral_norm_sub_condGaussianMean_sq_eq_trace
    (μ : EuclideanSpace ℝ (ι ⊕ κ)) {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ}
    {S_BB : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef) (hBB : S_BB.PosDef) :
    ∫ z, ‖(EuclideanSpace.sumEquivProd z).1 -
        condGaussianMean (EuclideanSpace.sumEquivProd μ).1 (EuclideanSpace.sumEquivProd μ).2
          S_AB S_BB (EuclideanSpace.sumEquivProd z).2‖ ^ 2 ∂
        (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) =
      (condGaussianCov S_AA S_AB S_BB).trace := by
  let P := multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)
  let c : EuclideanSpace ℝ ι :=
    (EuclideanSpace.sumEquivProd μ).1 -
      (condGaussianGain S_AB S_BB).toEuclideanLin (EuclideanSpace.sumEquivProd μ).2
  let ν := multivariateGaussian c (condGaussianCov S_AA S_AB S_BB)
  have hR := residual_hasLaw_multivariateGaussian μ hS hBB
  have hpt (z : EuclideanSpace ℝ (ι ⊕ κ)) :
      ‖(EuclideanSpace.sumEquivProd z).1 -
          condGaussianMean (EuclideanSpace.sumEquivProd μ).1 (EuclideanSpace.sumEquivProd μ).2
            S_AB S_BB (EuclideanSpace.sumEquivProd z).2‖ ^ 2 =
        ‖((EuclideanSpace.sumEquivProd z).1 -
          (condGaussianGain S_AB S_BB).toEuclideanLin (EuclideanSpace.sumEquivProd z).2) -
          c‖ ^ 2 := by
    congr 2
    simp only [condGaussianMean_def, map_sub, c]
    abel
  simp_rw [hpt]
  have hint_map : ∫ z, ‖((EuclideanSpace.sumEquivProd z).1 -
        (condGaussianGain S_AB S_BB).toEuclideanLin (EuclideanSpace.sumEquivProd z).2) -
        c‖ ^ 2 ∂P =
      ∫ r, ‖r - c‖ ^ 2 ∂ν := by
    dsimp only [ν]
    rw [← hR.map_eq, integral_map (by fun_prop) (by fun_prop)]
  rw [hint_map,
    TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix ν
      IsGaussian.memLp_two_id c,
    integral_id_multivariateGaussian, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  exact congrArg Matrix.trace
    (TauCeti.Probability.covMatrix_multivariateGaussian c (posSemidef_condGaussianCov hS hBB))

/-- **Pythagorean decomposition for Gaussian estimation**: for any measurable $L^2$-estimator
$g(B)$ of $A$, the expected squared error splits as the conditional Gaussian MMSE trace plus the
expected squared deviation from `condGaussianMean`. -/
theorem integral_norm_sub_sq_eq_trace_add_integral_norm_condGaussianMean_sub_sq
    (μ : EuclideanSpace ℝ (ι ⊕ κ)) {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ}
    {S_BB : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef) (hBB : S_BB.PosDef)
    {g : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι} (hg : Measurable g)
    (hg_mem : MemLp (fun z ↦ g (EuclideanSpace.sumEquivProd z).2) 2
      (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB))) :
    ∫ z, ‖(EuclideanSpace.sumEquivProd z).1 - g (EuclideanSpace.sumEquivProd z).2‖ ^ 2 ∂
        (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) =
      (condGaussianCov S_AA S_AB S_BB).trace +
        ∫ z, ‖condGaussianMean (EuclideanSpace.sumEquivProd μ).1
          (EuclideanSpace.sumEquivProd μ).2 S_AB S_BB (EuclideanSpace.sumEquivProd z).2 -
          g (EuclideanSpace.sumEquivProd z).2‖ ^ 2 ∂
          (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) := by
  let P := multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)
  let A : EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ ι :=
    fun z ↦ (EuclideanSpace.sumEquivProd z).1
  let B : EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ κ :=
    fun z ↦ (EuclideanSpace.sumEquivProd z).2
  have hA_mem : MemLp A 2 P :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) ∘L
      EuclideanSpace.sumEquivProd.toContinuousLinearMap).comp_memLp' IsGaussian.memLp_two_id
  have hg_m : AEStronglyMeasurable[MeasurableSpace.comap B inferInstance] (fun z ↦ g (B z)) P :=
    (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable
  have hpyth := integral_norm_sub_sq_eq_add_norm_condExp_sub_sq
    (m := MeasurableSpace.comap B inferInstance) (μ := P) (by fun_prop : Measurable B).comap_le
    hA_mem hg_m hg_mem
  have hce := condExp_ae_eq_condGaussianMean μ hS hBB
  have hres_eq : ∫ z, ‖A z - P[A | MeasurableSpace.comap B inferInstance] z‖ ^ 2 ∂P =
      (condGaussianCov S_AA S_AB S_BB).trace := by
    rw [← integral_norm_sub_condGaussianMean_sq_eq_trace μ hS hBB]
    refine integral_congr_ae ?_
    filter_upwards [hce] with z hz
    rw [hz]
  have hdiff_eq : ∫ z, ‖P[A | MeasurableSpace.comap B inferInstance] z - g (B z)‖ ^ 2 ∂P =
      ∫ z, ‖condGaussianMean (EuclideanSpace.sumEquivProd μ).1 (EuclideanSpace.sumEquivProd μ).2
        S_AB S_BB (B z) - g (B z)‖ ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hce] with z hz
    rw [hz]
  rw [hpyth, hres_eq, hdiff_eq]

/-- **$L^2$ MMSE optimality of conditional Gaussian mean**: `condGaussianMean` minimizes the
mean-square estimation error over all measurable $L^2$ estimators $g(B)$ of $A$. -/
theorem integral_norm_sub_condGaussianMean_sq_le
    (μ : EuclideanSpace ℝ (ι ⊕ κ)) {S_AA : Matrix ι ι ℝ} {S_AB : Matrix ι κ ℝ}
    {S_BB : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosSemidef) (hBB : S_BB.PosDef)
    {g : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι} (hg : Measurable g)
    (hg_mem : MemLp (fun z ↦ g (EuclideanSpace.sumEquivProd z).2) 2
      (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB))) :
    ∫ z, ‖(EuclideanSpace.sumEquivProd z).1 -
        condGaussianMean (EuclideanSpace.sumEquivProd μ).1 (EuclideanSpace.sumEquivProd μ).2
          S_AB S_BB (EuclideanSpace.sumEquivProd z).2‖ ^ 2 ∂
        (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) ≤
      ∫ z, ‖(EuclideanSpace.sumEquivProd z).1 - g (EuclideanSpace.sumEquivProd z).2‖ ^ 2 ∂
        (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) := by
  rw [integral_norm_sub_condGaussianMean_sq_eq_trace μ hS hBB,
    integral_norm_sub_sq_eq_trace_add_integral_norm_condGaussianMean_sub_sq μ hS hBB hg hg_mem]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

end CondExpAndMMSE

end ProbabilityTheory

/-! ### 5. Positive-Definite Woodbury Specialization -/

namespace Matrix.PosDef

/-- **Positive-definite Woodbury specialization**: for a real positive-definite matrix
`C : Matrix ι ι ℝ` and any matrix `A : Matrix ι κ ℝ`, the matrix `1 + Aᵀ * C⁻¹ * A` is positive
definite and satisfies $I - A^{\mathrm{T}} (A A^{\mathrm{T}} + C)^{-1} A =
(I + A^{\mathrm{T}} C^{-1} A)^{-1}$. -/
theorem woodbury_sub_eq_inv_add {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {C : Matrix ι ι ℝ} (hC : C.PosDef) (A : Matrix ι κ ℝ) :
    (1 + Aᵀ * C⁻¹ * A).PosDef ∧
      (1 : Matrix κ κ ℝ) - Aᵀ * (A * Aᵀ + C)⁻¹ * A = (1 + Aᵀ * C⁻¹ * A)⁻¹ := by
  have h1 : (1 : Matrix κ κ ℝ).PosDef := Matrix.PosDef.one
  have hCinv : C⁻¹.PosDef := hC.inv
  have hpos : (1 + Aᵀ * C⁻¹ * A).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h1.woodbury_posDef hCinv A
  have hwood := h1.woodbury_inv_eq_sub hCinv A
  let _ : Invertible C := hC.isUnit.invertible
  have hCC : (C⁻¹)⁻¹ = C := by simp [Matrix.inv_inv_of_invertible]
  have heq : (1 : Matrix κ κ ℝ) - Aᵀ * (A * Aᵀ + C)⁻¹ * A = (1 + Aᵀ * C⁻¹ * A)⁻¹ := by
    symm
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, inv_one, Matrix.one_mul,
      Matrix.mul_one, hCC, add_comm C (A * Aᵀ)] using hwood
  exact ⟨hpos, heq⟩

end Matrix.PosDef

namespace ProbabilityTheory

/-- Under prior covariance $I$ and additive Gaussian noise covariance $C \succ 0$ on observations
$W = A Z + \xi$, the conditional covariance of $Z$ given $W$ equals
$(I + A^{\mathrm{T}} C^{-1} A)^{-1}$. -/
theorem condGaussianCov_one_eq_inv_add {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {C : Matrix ι ι ℝ} (hC : C.PosDef) (A : Matrix ι κ ℝ) :
    condGaussianCov (1 : Matrix κ κ ℝ) Aᵀ (A * Aᵀ + C) = (1 + Aᵀ * C⁻¹ * A)⁻¹ := by
  rw [condGaussianCov_eq_sub_transpose, Matrix.transpose_transpose]
  exact (Matrix.PosDef.woodbury_sub_eq_inv_add hC A).2

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

-- Correlated `Fin 1 ⊕ Fin 1` conditional Gaussian witness: for `μ = (1, 2)` and
-- `Σ = [[2, 1], [1, 2]]`, the regression gain is `[1/2]`, the conditional covariance is `[3/2]`,
-- `condGaussianMean ... [4] = [2]`, `HasCondDistrib` holds for `condGaussianKernel`, and the
-- mean-square estimation error equals `3/2`.
private theorem exists_condGaussian_fin_one_witness :
    let S_AA : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let S_AB : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let S_BB : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let μ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      EuclideanSpace.sumEquivProd.symm (WithLp.toLp 2 ![1], WithLp.toLp 2 ![2])
    (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosDef ∧
      S_BB.PosDef ∧
      condGaussianGain S_AB S_BB ≠ 0 ∧
      condGaussianGain S_AB S_BB = Matrix.of ![![(1 / 2 : ℝ)]] ∧
      condGaussianCov S_AA S_AB S_BB = Matrix.of ![![(3 / 2 : ℝ)]] ∧
      condGaussianMean (EuclideanSpace.sumEquivProd μ).1 (EuclideanSpace.sumEquivProd μ).2
        S_AB S_BB (WithLp.toLp 2 ![4]) = WithLp.toLp 2 ![2] ∧
      HasCondDistrib
        (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
        (fun z ↦ (EuclideanSpace.sumEquivProd z).2)
        (condGaussianKernel (EuclideanSpace.sumEquivProd μ).1 (EuclideanSpace.sumEquivProd μ).2
          S_AA S_AB S_BB)
        (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) ∧
      ∫ z, ‖(EuclideanSpace.sumEquivProd z).1 -
          condGaussianMean (EuclideanSpace.sumEquivProd μ).1 (EuclideanSpace.sumEquivProd μ).2
            S_AB S_BB (EuclideanSpace.sumEquivProd z).2‖ ^ 2 ∂
          (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) = (3 / 2 : ℝ) := by
  let S_AA : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  let S_AB : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let S_BB : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  let μ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    EuclideanSpace.sumEquivProd.symm (WithLp.toLp 2 ![1], WithLp.toLp 2 ![2])
  have hBB_inv : S_BB⁻¹ = Matrix.of ![![(1 / 2 : ℝ)]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp [S_BB, Matrix.mul_apply]
  have hBB_pos : S_BB.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; fin_cases i; fin_cases j; simp [S_BB]) fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    have hq : star x ⬝ᵥ (S_BB *ᵥ x) = 2 * (x 0) ^ 2 := by
      simp [S_BB, dotProduct, mulVec]
      ring
    rw [hq]
    positivity
  have hgain : condGaussianGain S_AB S_BB = Matrix.of ![![(1 / 2 : ℝ)]] := by
    rw [condGaussianGain_def, hBB_inv]
    ext i j
    fin_cases i; fin_cases j
    simp [S_AB, Matrix.mul_apply]
  have hgain_ne : condGaussianGain S_AB S_BB ≠ 0 := by
    intro h0
    have h00 := congrFun₂ h0 0 0
    rw [hgain] at h00
    norm_num at h00
  have hcov : condGaussianCov S_AA S_AB S_BB = Matrix.of ![![(3 / 2 : ℝ)]] := by
    rw [condGaussianCov_eq_sub_gain_mul, hgain]
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.sub_apply, Matrix.mul_apply]
    simp [S_AA, S_AB]
    norm_num
  have hS_pos : (condGaussianCov S_AA S_AB S_BB).PosDef := by
    rw [hcov]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i; fin_cases j; simp)
      fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    have hq : star x ⬝ᵥ (Matrix.of ![![(3 / 2 : ℝ)]] *ᵥ x) = (3 / 2 : ℝ) * (x 0) ^ 2 := by
      simp [dotProduct, mulVec]
      ring
    rw [hq]
    positivity
  have hS_block : (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosDef := by
    have hS' : (Matrix.schurComplement S_AA S_AB S_BB).PosDef := hS_pos
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.fromBlocks_posDef_iff_posDef_schurComplement S_AA S_AB S_BB).mpr ⟨hBB_pos, hS'⟩
  have hmean : condGaussianMean (EuclideanSpace.sumEquivProd μ).1
      (EuclideanSpace.sumEquivProd μ).2 S_AB S_BB (WithLp.toLp 2 ![4]) = WithLp.toLp 2 ![2] := by
    ext i
    fin_cases i
    simp only [condGaussianMean_def, μ, ContinuousLinearEquiv.apply_symm_apply, hgain]
    rw [WithLp.ofLp_add, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    simp
    norm_num
  have hmmse : ∫ z, ‖(EuclideanSpace.sumEquivProd z).1 -
        condGaussianMean (EuclideanSpace.sumEquivProd μ).1 (EuclideanSpace.sumEquivProd μ).2
          S_AB S_BB (EuclideanSpace.sumEquivProd z).2‖ ^ 2 ∂
        (multivariateGaussian μ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB)) = (3 / 2 : ℝ) := by
    rw [integral_norm_sub_condGaussianMean_sq_eq_trace μ hS_block.posSemidef hBB_pos, hcov]
    simp [Matrix.trace]
  exact ⟨hS_block, hBB_pos, hgain_ne, hgain, hcov, hmean,
    hasCondDistrib_multivariateGaussian μ hS_block.posSemidef hBB_pos, hmmse⟩

-- Concrete `2 × 1` positive-definite Woodbury witness: with `C = I_2` and nonzero column matrix
-- `A = [1, 2]ᵀ`, `(I_1 + Aᵀ C⁻¹ A) ≻ 0` and both sides of `woodbury_sub_eq_inv_add` evaluate to
-- `[1/6]`.
private theorem exists_woodbury_sub_eq_inv_add_fin_two_witness :
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![2]]
    C.PosDef ∧
      A ≠ 0 ∧
      (1 + Aᵀ * C⁻¹ * A).PosDef ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ) - Aᵀ * (A * Aᵀ + C)⁻¹ * A = Matrix.of ![![(1 / 6 : ℝ)]] ∧
      (1 + Aᵀ * C⁻¹ * A)⁻¹ = Matrix.of ![![(1 / 6 : ℝ)]] := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![2]]
  have hC : C.PosDef := Matrix.PosDef.one
  have hAne : A ≠ 0 := by
    intro h0
    have h00 := congrFun₂ h0 0 0
    simp [A] at h00
  have hw := Matrix.PosDef.woodbury_sub_eq_inv_add hC A
  have hadd : (1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * C⁻¹ * A = Matrix.of ![![(6 : ℝ)]] := by
    ext i j
    fin_cases i; fin_cases j
    simp [C, A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hinv : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * C⁻¹ * A)⁻¹ =
      Matrix.of ![![(1 / 6 : ℝ)]] := by
    rw [hadd]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  exact ⟨hC, hAne, hw.1, hw.2.trans hinv, hinv⟩

-- Negative sharpness witness for singular joint covariance: taking `1 × 1` blocks
-- `S_AA = S_AB = S_BB = [1]`, `S_BB ≻ 0` holds, yet `S_{A|B} = [0]` is not positive definite, so
-- the joint matrix `[[1, 1], [1, 1]]` fails `PosDef`.
private theorem not_posDef_condGaussianCov_rankOne_witness :
    let S_AA : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S_AB : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S_BB : Matrix (Fin 1) (Fin 1) ℝ := 1
    S_BB.PosDef ∧
      condGaussianCov S_AA S_AB S_BB = 0 ∧
      ¬ (condGaussianCov S_AA S_AB S_BB).PosDef ∧
      ¬ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosDef := by
  let S_AA : Matrix (Fin 1) (Fin 1) ℝ := 1
  let S_AB : Matrix (Fin 1) (Fin 1) ℝ := 1
  let S_BB : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hBB : S_BB.PosDef := Matrix.PosDef.one
  have hcov : condGaussianCov S_AA S_AB S_BB = 0 := by
    simp [condGaussianCov_eq_sub_transpose, S_AA, S_AB, S_BB]
  have hnot_cov : ¬ (condGaussianCov S_AA S_AB S_BB).PosDef := by
    rw [hcov]
    intro hpos
    have h0 : (0 : ℝ) < (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := hpos.diag_pos
    simp at h0
  have hnot_block : ¬ (Matrix.fromBlocks S_AA S_AB S_ABᵀ S_BB).PosDef :=
    fun hblock ↦ hnot_cov (posDef_condGaussianCov hblock)
  exact ⟨hBB, hcov, hnot_cov, hnot_block⟩

end Witnesses

end ProbabilityTheory

end PaperLib
