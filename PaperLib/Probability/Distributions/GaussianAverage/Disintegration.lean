/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Posterior
public import PaperLib.Probability.Distributions.GaussianAverage.CorrelationSchur

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Gaussian Conditional Laws Given the Empirical Coordinate Average

This module develops the Gaussian conditional Markov kernel
`ProbabilityTheory.gaussianAvgCondKernel` on `EuclideanSpace ℝ ι` given the empirical coordinate
average `ProbabilityTheory.avgMap`, together with exact measure-theoretic disintegration,
posterior and `condDistrib` identifications, law of total expectation, almost-sure hyperplane
support, coordinatewise conditional moments, spectral condition-number conditional variance lower
bounds, and a concrete `2 × 2` witness. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ProbabilityTheory.avgWeightVec`: uniform averaging vector `((1 : ℝ) / Fintype.card ι)` in
  `EuclideanSpace ℝ ι`.
* `ProbabilityTheory.avgMap`: empirical coordinate average `(1 / n) * ∑ i, x i` on
  `EuclideanSpace ℝ ι`.
* `ProbabilityTheory.avgVar`: sample-mean variance `(1 / n ^ 2) * ∑ i, ∑ j, S i j` for matrix `S`.
* `ProbabilityTheory.avgCondMean`: conditional mean vector given the empirical average `t`.
* `ProbabilityTheory.avgCondCov`: rank-one Schur-complement conditional covariance matrix.
* `ProbabilityTheory.gaussianAvgCondKernel`: Gaussian conditional Markov kernel given `t : ℝ`.

## Main results

* `ProbabilityTheory.avgWeightVec_ne_zero`, `ProbabilityTheory.avgVar_nonneg_of_posSemidef`,
  `ProbabilityTheory.avgVar_pos_of_posDef`, `ProbabilityTheory.posSemidef_avgCondCov`,
  `ProbabilityTheory.instIsMarkovKernelGaussianAvgCondKernel`: non-vanishing of the averaging
  vector, nonnegativity/positivity of sample-mean variance, positive semidefiniteness of the
  conditional covariance, and the Markov-kernel instance.
* `ProbabilityTheory.hasLaw_avgMap_multivariateGaussian`,
  `ProbabilityTheory.compProd_gaussianAvgCondKernel_eq`,
  `ProbabilityTheory.compProd_deterministic_avgMap_eq`: marginal Gaussian law of the sample mean
  and exact joint Bayes disintegration.
* `ProbabilityTheory.gaussianAvgCondKernel_ae_eq_posterior`,
  `ProbabilityTheory.condDistrib_avgMap_ae_eq_gaussianAvgCondKernel`,
  `ProbabilityTheory.integral_gaussianReal_integral_gaussianAvgCondKernel`,
  `ProbabilityTheory.ae_avgMap_eq_gaussianAvgCondKernel`: posterior and `condDistrib`
  identifications, law of total expectation, and almost-sure hyperplane concentration.
* `ProbabilityTheory.memLp_eval_gaussianAvgCondKernel`,
  `ProbabilityTheory.integral_eval_gaussianAvgCondKernel`,
  `ProbabilityTheory.integral_eval_gaussianAvgCondKernel_eq_covCorrMatrix`,
  `ProbabilityTheory.covariance_eval_gaussianAvgCondKernel`,
  `ProbabilityTheory.variance_eval_gaussianAvgCondKernel`,
  `ProbabilityTheory.variance_eval_gaussianAvgCondKernel_eq_covCorrMatrix`,
  `ProbabilityTheory.map_eval_gaussianAvgCondKernel`,
  `ProbabilityTheory.variance_eval_gaussianAvgCondKernel_pos`,
  `ProbabilityTheory.inv_l2CondNumber_covCorrMatrix_mul_le_variance_eval_div`: coordinatewise
  conditional moments, marginal laws, strict variance positivity, and condition-number lower bound.
* `ProbabilityTheory.gaussianAvgCond_twoByTwo_witness`: concrete `2 × 2` evaluation and separation
  witness.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, John Wiley & Sons, 1982,
  `doi:10.1002/9780470316559`.
* V. I. Bogachev, *Gaussian Measures*, Mathematical Surveys and Monographs **62**, American
  Mathematical Society, 1998, `doi:10.1090/surv/062`.
* D. V. Ouellette, *Schur complements and statistics*, Linear Algebra Appl. **36** (1981),
  187–295, `doi:10.1016/0024-3795(81)90232-9`.

## Tags

multivariate Gaussian, conditional distribution, disintegration, Markov kernel, Schur complement,
condition number
-/

public section

namespace ProbabilityTheory

open MeasureTheory Matrix
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder NNReal
open scoped ProbabilityTheory

/-! ### Private matrix and vector helpers -/

section PrivateHelpers

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    star_trivial, dotProduct_comm]

end PrivateHelpers

/-! ### 1. Sample-Mean Kernel Definitions -/

section AvgWeightVecDefs

/-- Uniform averaging vector `((1 : ℝ) / Fintype.card ι)` in `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def avgWeightVec (ι : Type*) [Fintype ι] : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ) / Fintype.card ι

/-- Definitional formula for `ProbabilityTheory.avgWeightVec`. -/
theorem avgWeightVec_def (ι : Type*) [Fintype ι] :
    avgWeightVec ι = WithLp.toLp 2 fun _ ↦ (1 : ℝ) / Fintype.card ι := rfl

/-- Coordinate evaluation of `ProbabilityTheory.avgWeightVec`. -/
@[simp, grind =] theorem avgWeightVec_apply {ι : Type*} [Fintype ι] (i : ι) :
    avgWeightVec ι i = (1 : ℝ) / Fintype.card ι := rfl

/-- On a nonempty finite index type, the underlying vector of `avgWeightVec ι` is nonzero. -/
theorem avgWeightVec_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι] :
    (avgWeightVec ι).ofLp ≠ 0 := fun h0 ↦ by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; have hval := congrFun h0 i₀
  simp only [avgWeightVec_apply, Pi.zero_apply, one_div, inv_eq_zero, Nat.cast_eq_zero] at hval
  exact Fintype.card_ne_zero hval

end AvgWeightVecDefs

section GaussianAvgCondDefs
variable {ι : Type*} [Fintype ι]

/-- Empirical coordinate average `(1 / Fintype.card ι) * ∑ i, x i` on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def avgMap (x : EuclideanSpace ℝ ι) : ℝ :=
  ((1 : ℝ) / Fintype.card ι) * ∑ i, x i

/-- Definitional formula for `ProbabilityTheory.avgMap`. -/
theorem avgMap_def (x : EuclideanSpace ℝ ι) :
    avgMap x = ((1 : ℝ) / Fintype.card ι) * ∑ i, x i := rfl

/-- Inner-product representation `avgMap x = ⟪avgWeightVec ι, x⟫_ℝ`. -/
theorem avgMap_eq_inner (x : EuclideanSpace ℝ ι) : avgMap x = ⟪avgWeightVec ι, x⟫_ℝ := by
  rw [avgMap_def, PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, avgWeightVec_apply]; ring

/-- Measurability of `ProbabilityTheory.avgMap`. -/
@[fun_prop] theorem measurable_avgMap : Measurable (avgMap (ι := ι)) := by
  rw [show (avgMap (ι := ι)) = fun x ↦ ⟪avgWeightVec ι, x⟫_ℝ from funext avgMap_eq_inner]; fun_prop

/-- `avgMap` vanishes at `0`. -/
@[simp, grind =] theorem avgMap_zero : avgMap (0 : EuclideanSpace ℝ ι) = 0 := by
  rw [avgMap_eq_inner, inner_zero_right]

/-- `avgMap` preserves addition. -/
@[simp, grind =] theorem avgMap_add (x y : EuclideanSpace ℝ ι) :
    avgMap (x + y) = avgMap x + avgMap y := by simp [avgMap_eq_inner, inner_add_right]

/-- `avgMap` preserves subtraction. -/
@[simp, grind =] theorem avgMap_sub (x y : EuclideanSpace ℝ ι) :
    avgMap (x - y) = avgMap x - avgMap y := by simp [avgMap_eq_inner, inner_sub_right]

/-- `avgMap` preserves real scalar multiplication. -/
@[simp, grind =] theorem avgMap_smul (c : ℝ) (x : EuclideanSpace ℝ ι) :
    avgMap (c • x) = c * avgMap x := by simp [avgMap_eq_inner, real_inner_smul_right]

/-- Variance of the empirical average `(1 / n ^ 2) * ∑ i, ∑ j, S i j` for covariance `S`. -/
@[expose] noncomputable def avgVar (S : Matrix ι ι ℝ) : ℝ :=
  ((1 : ℝ) / (Fintype.card ι : ℝ) ^ 2) * ∑ i, ∑ j, S i j

/-- Definitional formula for `ProbabilityTheory.avgVar`. -/
theorem avgVar_def (S : Matrix ι ι ℝ) :
    avgVar S = ((1 : ℝ) / (Fintype.card ι : ℝ) ^ 2) * ∑ i, ∑ j, S i j := rfl

/-- Quadratic-form identity `avgVar S = (avgWeightVec ι).ofLp ⬝ᵥ S *ᵥ (avgWeightVec ι).ofLp`. -/
theorem avgVar_eq_dotProduct (S : Matrix ι ι ℝ) :
    avgVar S = (avgWeightVec ι).ofLp ⬝ᵥ S *ᵥ (avgWeightVec ι).ofLp := by
  rw [avgVar_def, dotProduct]; simp only [mulVec, dotProduct, avgWeightVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma avgWeight_inner_toLp_mulVec (S : Matrix ι ι ℝ) :
    ⟪avgWeightVec ι, WithLp.toLp 2 (S *ᵥ (avgWeightVec ι).ofLp)⟫_ℝ = avgVar S := by
  rw [avgVar_eq_dotProduct, PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- `avgVar S` is nonnegative for every positive-semidefinite covariance matrix `S`. -/
theorem avgVar_nonneg_of_posSemidef {S : Matrix ι ι ℝ} (hS : S.PosSemidef) : 0 ≤ avgVar S := by
  rw [avgVar_eq_dotProduct]; simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg _

/-- On nonempty `ι`, `avgVar S` is strictly positive for positive-definite `S`. -/
theorem avgVar_pos_of_posDef [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) : 0 < avgVar S := by
  rw [avgVar_eq_dotProduct]
  simpa only [star_trivial] using hS.dotProduct_mulVec_pos avgWeightVec_ne_zero

private lemma avgVar_corr_bridges {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    ((1 : ℝ) / (Fintype.card ι : ℝ) ^ 2) * (σVec S ⬝ᵥ (covCorrMatrix S).mulVec (σVec S)) =
        avgVar S ∧
      σVec S i * (((1 : ℝ) / Fintype.card ι) * ∑ j, covCorrMatrix S i j * σVec S j) =
        (S *ᵥ (avgWeightVec ι).ofLp) i := by
  refine ⟨by rw [σVec_dotProduct_covCorrMatrix_mulVec hS, avgVar_def], ?_⟩
  rw [mulVec, dotProduct]
  simp_rw [avgWeightVec_apply, ← Finset.sum_mul, mul_comm _ ((1 : ℝ) / Fintype.card ι)]
  rw [← covCorrMatrix_mul_σVec_eq_rowSum hS i]; ring

/-- Conditional mean vector `μ + ((t - avgMap μ) / avgVar S) • (S u)` given sample mean `t`. -/
@[expose] noncomputable def avgCondMean (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (t : ℝ) :
    EuclideanSpace ℝ ι :=
  μ + ((t - avgMap μ) / avgVar S) • WithLp.toLp 2 (S *ᵥ (avgWeightVec ι).ofLp)

/-- Definitional formula for `ProbabilityTheory.avgCondMean`. -/
theorem avgCondMean_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (t : ℝ) :
    avgCondMean μ S t =
      μ + ((t - avgMap μ) / avgVar S) • WithLp.toLp 2 (S *ᵥ (avgWeightVec ι).ofLp) := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.avgCondMean`. -/
@[simp, grind =] theorem avgCondMean_apply (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (t : ℝ)
    (i : ι) :
    avgCondMean μ S t i =
      μ i + ((t - avgMap μ) / avgVar S) * (S *ᵥ (avgWeightVec ι).ofLp) i := rfl

/-- Measurability of `avgCondMean μ S` in the conditioned average `t : ℝ`. -/
@[fun_prop] theorem measurable_avgCondMean (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measurable (avgCondMean μ S) := by
  rw [show avgCondMean μ S = fun t ↦ μ + ((t - avgMap μ) / avgVar S) •
      WithLp.toLp 2 (S *ᵥ (avgWeightVec ι).ofLp) from funext (avgCondMean_def μ S)]
  fun_prop

/-- Correlation-matrix expansion of `(avgCondMean μ S t) i` for positive-definite `S`. -/
theorem avgCondMean_apply_eq_covCorrMatrix (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (t : ℝ) (i : ι) :
    let v : ι → ℝ := fun k ↦ ((1 : ℝ) / Fintype.card ι) * ∑ j, covCorrMatrix S k j * σVec S j
    let vTot : ℝ := ((1 : ℝ) / (Fintype.card ι : ℝ) ^ 2) *
      (σVec S ⬝ᵥ (covCorrMatrix S).mulVec (σVec S))
    avgCondMean μ S t i = μ i + σVec S i * (v i / vTot) * (t - avgMap μ) := by
  dsimp only; obtain ⟨hvTot, hvi⟩ := avgVar_corr_bridges hS i
  rw [avgCondMean_apply, hvTot, ← hvi]; ring

/-- Conditional covariance matrix `S - (avgVar S)⁻¹ • vecMulVec (S u) (S u)`. -/
@[expose] noncomputable def avgCondCov (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  S - (avgVar S)⁻¹ • Matrix.vecMulVec (S *ᵥ (avgWeightVec ι).ofLp) (S *ᵥ (avgWeightVec ι).ofLp)

/-- Definitional formula for `ProbabilityTheory.avgCondCov`. -/
theorem avgCondCov_def (S : Matrix ι ι ℝ) :
    avgCondCov S =
      S - (avgVar S)⁻¹ •
        Matrix.vecMulVec (S *ᵥ (avgWeightVec ι).ofLp) (S *ᵥ (avgWeightVec ι).ofLp) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.avgCondCov`. -/
@[simp, grind =] theorem avgCondCov_apply (S : Matrix ι ι ℝ) (i j : ι) :
    avgCondCov S i j =
      S i j - (avgVar S)⁻¹ *
        ((S *ᵥ (avgWeightVec ι).ofLp) i * (S *ᵥ (avgWeightVec ι).ofLp) j) := by
  simp [avgCondCov_def, Matrix.vecMulVec_apply]

/-- Correlation-matrix expansion of `(avgCondCov S) i i` for positive-definite `S`. -/
theorem avgCondCov_diag_eq_covCorrMatrix {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    let v : ι → ℝ := fun k ↦ ((1 : ℝ) / Fintype.card ι) * ∑ j, covCorrMatrix S k j * σVec S j
    let vTot : ℝ := ((1 : ℝ) / (Fintype.card ι : ℝ) ^ 2) *
      (σVec S ⬝ᵥ (covCorrMatrix S).mulVec (σVec S))
    avgCondCov S i i = σVec S i ^ 2 * (1 - v i ^ 2 / vTot) := by
  dsimp only; obtain ⟨hvTot, hvi⟩ := avgVar_corr_bridges hS i
  rw [avgCondCov_apply, hvTot, ← σVec_sq_of_posDef hS i, ← hvi]; ring

/-- `avgCondCov S` is positive semidefinite for every positive-semidefinite matrix `S`. -/
theorem posSemidef_avgCondCov {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (avgCondCov S).PosSemidef := by
  set u : ι → ℝ := (avgWeightVec ι).ofLp; set s : ι → ℝ := S *ᵥ u; set b : ℝ := avgVar S
  -- Step 1: Verify Hermitian symmetry from symmetry of `S` and `s sᵀ`.
  have hsymm : (avgCondCov S).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]; intro i j
    have hji : S j i = S i j := by simpa only [star_trivial] using hS.isHermitian.apply i j
    rw [avgCondCov_apply, avgCondCov_apply, hji]; ring
  -- Step 2: Check `0 ≤ w ⬝ᵥ avgCondCov S *ᵥ w` by Schur square completion (`b = 0` or `b ≠ 0`).
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun w ↦ ?_
  simp only [star_trivial]
  have hw_quad : w ⬝ᵥ (avgCondCov S) *ᵥ w = w ⬝ᵥ S *ᵥ w - b⁻¹ * (w ⬝ᵥ s) ^ 2 := by
    rw [avgCondCov_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm s w, sq]
  rw [hw_quad]
  by_cases hb : b = 0
  · rw [hb, _root_.inv_zero, zero_mul, sub_zero]
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg w
  · set c : ℝ := (w ⬝ᵥ s) / b; have hS_sym : Sᵀ = S := hS.isHermitian
    have hu_w : u ⬝ᵥ S *ᵥ w = w ⬝ᵥ s := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_sym, dotProduct_comm]
    have hquad_nonneg : 0 ≤ (w - c • u) ⬝ᵥ S *ᵥ (w - c • u) := by
      simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg (w - c • u)
    have hcalc : (w - c • u) ⬝ᵥ S *ᵥ (w - c • u) = w ⬝ᵥ S *ᵥ w - b⁻¹ * (w ⬝ᵥ s) ^ 2 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hu_w,
        ← avgVar_eq_dotProduct]
      change w ⬝ᵥ S *ᵥ w - c * (w ⬝ᵥ s) - (c * (w ⬝ᵥ s) - c * (c * b)) = _
      dsimp only [c]; field_simp [hb]; ring
    linarith

/-- Gaussian conditional Markov kernel given the empirical average `t`. -/
@[expose] noncomputable def gaussianAvgCondKernel [DecidableEq ι] (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) : Kernel ℝ (EuclideanSpace ℝ ι) where
  toFun t := multivariateGaussian (avgCondMean μ S t) (avgCondCov S)
  measurable' :=
    measurable_multivariateGaussian.comp ((measurable_avgCondMean μ S).prodMk measurable_const)

/-- Definitional kernel equality for `ProbabilityTheory.gaussianAvgCondKernel`. -/
theorem gaussianAvgCondKernel_def [DecidableEq ι] (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    gaussianAvgCondKernel μ S =
      ⟨fun t ↦ multivariateGaussian (avgCondMean μ S t) (avgCondCov S),
        measurable_multivariateGaussian.comp
          ((measurable_avgCondMean μ S).prodMk measurable_const)⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gaussianAvgCondKernel` at sample mean `t`. -/
@[simp, grind =] theorem gaussianAvgCondKernel_apply [DecidableEq ι] (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (t : ℝ) :
    gaussianAvgCondKernel μ S t = multivariateGaussian (avgCondMean μ S t) (avgCondCov S) := rfl

/-- `gaussianAvgCondKernel μ S` is always a Markov kernel. -/
instance instIsMarkovKernelGaussianAvgCondKernel [DecidableEq ι] (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) : IsMarkovKernel (gaussianAvgCondKernel μ S) where
  isProbabilityMeasure t := by rw [gaussianAvgCondKernel_apply]; infer_instance

end GaussianAvgCondDefs

/-! ### 2. Joint Factorization, Posterior Identification, and Conditional Moments -/

section GaussianAvgCondDisintegration
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def avgResidualMatrix (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - (avgVar S)⁻¹ • Matrix.vecMulVec (S *ᵥ (avgWeightVec ι).ofLp) (avgWeightVec ι).ofLp

private lemma avgResidualMatrix_toEuclideanLin (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (avgResidualMatrix S).toEuclideanLin x =
      x - (avgMap x / avgVar S) • WithLp.toLp 2 (S *ᵥ (avgWeightVec ι).ofLp) := by
  apply WithLp.ofLp_injective 2
  have happly : ((avgResidualMatrix S).toEuclideanLin x).ofLp =
      (avgResidualMatrix S) *ᵥ x.ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (avgResidualMatrix S) x
  rw [happly, avgResidualMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, WithLp.ofLp_sub, WithLp.ofLp_smul]
  have hdot : (avgWeightVec ι).ofLp ⬝ᵥ x.ofLp = avgMap x := by
    rw [avgMap_eq_inner, PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hdot, smul_smul, ← div_eq_inv_mul]

private lemma avgResidualMatrix_mul_cov_mul_transpose {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    avgResidualMatrix S * S * (avgResidualMatrix S).transpose = avgCondCov S := by
  set u : ι → ℝ := (avgWeightVec ι).ofLp; set s : ι → ℝ := S *ᵥ u; set b : ℝ := avgVar S
  have hSsym : Sᵀ = S := hS.isHermitian
  by_cases hb : b = 0
  · have hR : avgResidualMatrix S = 1 := by simp [avgResidualMatrix, b, hb]
    rw [hR, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, avgCondCov_def]
    change S = S - b⁻¹ • Matrix.vecMulVec s s; rw [hb, _root_.inv_zero, zero_smul, sub_zero]
  · have hleft : avgResidualMatrix S * S = S - b⁻¹ • Matrix.vecMulVec s s := by
      rw [avgResidualMatrix, Matrix.sub_mul, Matrix.one_mul, smul_mul_assoc, Matrix.vecMulVec_mul]
      have hvec : Matrix.vecMul u S = s := by rw [← hSsym, Matrix.vecMul_transpose]
      rw [hvec]
    have hRt : (avgResidualMatrix S).transpose = 1 - b⁻¹ • Matrix.vecMulVec u s := by
      rw [avgResidualMatrix, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.transpose_vecMulVec]
    have hsu : s ⬝ᵥ u = b := by rw [dotProduct_comm, ← avgVar_eq_dotProduct]
    rw [hleft, hRt, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_vecMulVec, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.vecMulVec_mul_vecMulVec, hsu, Matrix.vecMulVec_smul, smul_smul, smul_smul,
      avgCondCov_def]
    have hcoeff : b⁻¹ * b⁻¹ * b = b⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
    rw [hcoeff]
    change S - b⁻¹ • Matrix.vecMulVec s s -
        (b⁻¹ • Matrix.vecMulVec s s - b⁻¹ • Matrix.vecMulVec s s) =
      S - b⁻¹ • Matrix.vecMulVec s s
    abel

private lemma avgWeight_dotProduct_cov_mul_residual_transpose {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (y : ι → ℝ) :
    (avgWeightVec ι).ofLp ⬝ᵥ (1 * S * (avgResidualMatrix S).transpose) *ᵥ y = 0 := by
  set u : ι → ℝ := (avgWeightVec ι).ofLp; set s : ι → ℝ := S *ᵥ u; set b : ℝ := avgVar S
  have hSsym : Sᵀ = S := hS.isHermitian
  have hmat : (1 * S * (avgResidualMatrix S).transpose) = S - b⁻¹ • Matrix.vecMulVec s s := by
    rw [Matrix.one_mul, avgResidualMatrix, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_vecMulVec]
  rw [hmat, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hus : u ⬝ᵥ S *ᵥ y = s ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSsym]
  have hu_s : u ⬝ᵥ s = b := (avgVar_eq_dotProduct S).symm
  rw [hus, hu_s]
  by_cases hb : b = 0
  · have hs0 : s = 0 :=
      hS.dotProduct_mulVec_zero_iff.mp (by rw [star_trivial, ← avgVar_eq_dotProduct]; exact hb)
    simp [hs0, hb]
  · have hfac : s ⬝ᵥ y - b⁻¹ * (s ⬝ᵥ y * b) = s ⬝ᵥ y * (1 - b⁻¹ * b) := by ring
    rw [hfac, inv_mul_cancel₀ hb, sub_self, mul_zero]

private lemma map_avgMap_multivariateGaussian (m : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) :
    (multivariateGaussian m M).map avgMap =
      gaussianReal (avgMap m) ((avgWeightVec ι).ofLp ⬝ᵥ M *ᵥ (avgWeightVec ι).ofLp).toNNReal := by
  have hmap := TauCeti.Probability.map_inner_multivariateGaussian m (avgWeightVec ι) hM
  have hfun : (fun x : EuclideanSpace ℝ ι ↦ ⟪avgWeightVec ι, x⟫_ℝ) = avgMap :=
    funext fun x ↦ (avgMap_eq_inner x).symm
  rwa [hfun, ← avgMap_eq_inner m, inner_toEuclideanLin_eq_dotProduct] at hmap

/-- Marginal law of the empirical average `avgMap` under `multivariateGaussian μ S`. -/
theorem hasLaw_avgMap_multivariateGaussian (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    HasLaw avgMap (gaussianReal (avgMap μ) (avgVar S).toNNReal) (multivariateGaussian μ S) :=
  ⟨measurable_avgMap.aemeasurable, by
    rw [map_avgMap_multivariateGaussian μ hS, ← avgVar_eq_dotProduct S]⟩

private lemma indepFun_avgMap_residual (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    IndepFun (avgMap (ι := ι)) (fun x ↦ (avgResidualMatrix S).toEuclideanLin x)
      (multivariateGaussian μ S) := by
  let T : EuclideanSpace ℝ ι →L[ℝ] ℝ × EuclideanSpace ℝ ι :=
    (innerSL ℝ (avgWeightVec ι)).prod (avgResidualMatrix S).toEuclideanLin.toContinuousLinearMap
  have hpair : HasGaussianLaw (fun x ↦ (avgMap x, (avgResidualMatrix S).toEuclideanLin x))
      (multivariateGaussian μ S) := by
    refine ⟨by fun_prop, ?_⟩
    have hgauss : IsGaussian ((multivariateGaussian μ S).map T) :=
      isGaussian_map_of_measurable (by fun_prop)
    have hfun : (fun x ↦ (avgMap x, (avgResidualMatrix S).toEuclideanLin x)) = T :=
      funext fun x ↦ by
        simp only [T, ContinuousLinearMap.prod_apply, coe_innerSL_apply,
          LinearMap.coe_toContinuousLinearMap', avgMap_eq_inner]
    rwa [hfun]
  refine hpair.indepFun_of_covariance_inner fun a y ↦ ?_
  have h1 : (fun z : EuclideanSpace ℝ ι ↦ ⟪a, avgMap z⟫_ℝ) =
      fun z ↦ ⟪a • avgWeightVec ι, (1 : Matrix ι ι ℝ).toEuclideanLin z⟫_ℝ := funext fun z ↦ by
    simp only [RCLike.inner_apply, conj_trivial, avgMap_eq_inner, Matrix.toLpLin_one,
      LinearMap.id_apply, real_inner_smul_left]; ring
  rw [h1, TauCeti.Probability.covariance_inner_matrix_multivariateGaussian μ hS]
  simp only [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul,
    avgWeight_dotProduct_cov_mul_residual_transpose hS y.ofLp, mul_zero]

private lemma gaussianAvgCondKernel_eq_map_residual (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (t : ℝ) :
    gaussianAvgCondKernel μ S t =
      (multivariateGaussian ((avgResidualMatrix S).toEuclideanLin μ) (avgCondCov S)).map
        (fun r ↦ r + (t / avgVar S) • WithLp.toLp 2 (S *ᵥ (avgWeightVec ι).ofLp)) := by
  rw [gaussianAvgCondKernel_apply]; symm
  have hfun : (fun r : EuclideanSpace ℝ ι ↦
      r + (t / avgVar S) • WithLp.toLp 2 (S *ᵥ (avgWeightVec ι).ofLp)) =
      fun r ↦ (1 : Matrix ι ι ℝ).toEuclideanLin r +
        (t / avgVar S) • WithLp.toLp 2 (S *ᵥ (avgWeightVec ι).ofLp) := funext fun r ↦ by
    simp only [Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian _ (posSemidef_avgCondCov hS) 1]
  congr 1
  · rw [avgCondMean_def, avgResidualMatrix_toEuclideanLin]
    simp only [Matrix.toLpLin_one, LinearMap.id_apply]; ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]

/-- **Exact joint factorization (Bayes disintegration) of `multivariateGaussian μ S` given the
empirical average**: `gaussianReal (avgMap μ) (avgVar S).toNNReal ⊗ₘ gaussianAvgCondKernel μ S =
(multivariateGaussian μ S).map (fun x ↦ (avgMap x, x))`. -/
theorem compProd_gaussianAvgCondKernel_eq (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    gaussianReal (avgMap μ) (avgVar S).toNNReal ⊗ₘ gaussianAvgCondKernel μ S =
      (multivariateGaussian μ S).map (fun x ↦ (avgMap x, x)) := by
  set ν₁ : Measure ℝ := gaussianReal (avgMap μ) (avgVar S).toNNReal
  set ν₂ : Measure (EuclideanSpace ℝ ι) :=
    multivariateGaussian ((avgResidualMatrix S).toEuclideanLin μ) (avgCondCov S)
  set w : EuclideanSpace ℝ ι := WithLp.toLp 2 (S *ᵥ (avgWeightVec ι).ofLp)
  -- Step 1: Identify the Gaussian law of the residual `R X` and its independence from `avgMap X`.
  have hR_law : HasLaw (fun x ↦ (avgResidualMatrix S).toEuclideanLin x) ν₂
      (multivariateGaussian μ S) := by
    have h := HasLaw.comp (Y := fun x ↦ (avgResidualMatrix S).toEuclideanLin x + 0)
      ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian μ hS
        (avgResidualMatrix S) 0⟩ HasLaw.id
    rw [avgResidualMatrix_mul_cov_mul_transpose hS] at h
    simpa only [Function.comp_id, add_zero] using h
  have hprod := (indepFun_avgMap_residual μ hS).hasLaw_prod
    (hasLaw_avgMap_multivariateGaussian μ hS) hR_law
  -- Step 2: Express `ν₁ ⊗ₘ gaussianAvgCondKernel μ S` as the affine pushforward of `ν₁.prod ν₂`.
  have hcomp : ν₁ ⊗ₘ gaussianAvgCondKernel μ S =
      (ν₁.prod ν₂).map (fun z ↦ (z.1, z.2 + (z.1 / avgVar S) • w)) := by
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply (by fun_prop) hs,
      Measure.prod_apply (hs.preimage (by fun_prop))]
    congr with t
    rw [gaussianAvgCondKernel_eq_map_residual μ hS t,
      Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]; rfl
  -- Step 3: Cancel `R x + (avgMap x / avgVar S) • w = x` to recover the joint pushforward.
  rw [hcomp, ← hprod.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext x; simp only [Function.comp_apply, avgResidualMatrix_toEuclideanLin, w]
  exact Prod.ext rfl (sub_add_cancel _ _)

/-- Reversed `compProd` disintegration form with `Kernel.deterministic avgMap`. -/
theorem compProd_deterministic_avgMap_eq (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    ((Kernel.deterministic (avgMap (ι := ι)) measurable_avgMap) ∘ₘ multivariateGaussian μ S) ⊗ₘ
        gaussianAvgCondKernel μ S =
      ((multivariateGaussian μ S) ⊗ₘ
        Kernel.deterministic (avgMap (ι := ι)) measurable_avgMap).map Prod.swap := by
  rw [Measure.deterministic_comp_eq_map, (hasLaw_avgMap_multivariateGaussian μ hS).map_eq,
    Measure.compProd_deterministic, Measure.map_map measurable_swap (by fun_prop)]
  exact compProd_gaussianAvgCondKernel_eq μ hS

/-- Identification of `gaussianAvgCondKernel μ S` with `ProbabilityTheory.posterior` for
`Kernel.deterministic avgMap`. -/
theorem gaussianAvgCondKernel_ae_eq_posterior (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    gaussianAvgCondKernel μ S =ᵐ[gaussianReal (avgMap μ) (avgVar S).toNNReal]
      (Kernel.deterministic (avgMap (ι := ι)) measurable_avgMap)†(multivariateGaussian μ S) := by
  have hlaw : (Kernel.deterministic (avgMap (ι := ι)) measurable_avgMap) ∘ₘ
      multivariateGaussian μ S = gaussianReal (avgMap μ) (avgVar S).toNNReal := by
    rw [Measure.deterministic_comp_eq_map, (hasLaw_avgMap_multivariateGaussian μ hS).map_eq]
  have hae := ae_eq_posterior_of_compProd_eq (η := gaussianAvgCondKernel μ S)
    (compProd_deterministic_avgMap_eq μ hS)
  rwa [hlaw] at hae

/-- Regular conditional distribution identification: if `HasLaw X (multivariateGaussian μ S) P`
(`hS : S.PosSemidef`), then `condDistrib X (fun ω ↦ avgMap (X ω)) P` agrees a.e. with
`gaussianAvgCondKernel μ S`. -/
theorem condDistrib_avgMap_ae_eq_gaussianAvgCondKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ ι} (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hX : HasLaw X (multivariateGaussian μ S) P) (hS : S.PosSemidef) :
    condDistrib X (fun ω ↦ avgMap (X ω)) P =ᵐ[gaussianReal (avgMap μ) (avgVar S).toNNReal]
      gaussianAvgCondKernel μ S := by
  have hT_law : HasLaw (fun ω ↦ avgMap (X ω)) (gaussianReal (avgMap μ) (avgVar S).toNNReal) P :=
    (hasLaw_avgMap_multivariateGaussian μ hS).comp hX
  have hcomp : P.map (fun ω ↦ (avgMap (X ω), X ω)) =
      P.map (fun ω ↦ avgMap (X ω)) ⊗ₘ gaussianAvgCondKernel μ S := by
    have hpair : P.map (fun ω ↦ (avgMap (X ω), X ω)) =
        (multivariateGaussian μ S).map (fun x ↦ (avgMap x, x)) := by
      rw [← hX.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable]; rfl
    rw [hT_law.map_eq, hpair, compProd_gaussianAvgCondKernel_eq μ hS]
  have hae := condDistrib_ae_eq_of_measure_eq_compProd (μ := P)
    (measurable_avgMap.comp_aemeasurable hX.aemeasurable) hX.aemeasurable hcomp
  change condDistrib X (fun ω ↦ avgMap (X ω)) P =ᵐ[P.map (fun ω ↦ avgMap (X ω))]
    gaussianAvgCondKernel μ S at hae
  rwa [hT_law.map_eq] at hae

/-- Law of total expectation for `gaussianAvgCondKernel μ S`. -/
theorem integral_gaussianReal_integral_gaussianAvgCondKernel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {f : EuclideanSpace ℝ ι → E} (hf : Integrable f (multivariateGaussian μ S)) :
    ∫ t, (∫ x, f x ∂gaussianAvgCondKernel μ S t)
        ∂gaussianReal (avgMap μ) (avgVar S).toNNReal =
      ∫ x, f x ∂multivariateGaussian μ S := by
  have hsnd : (Measure.map (fun x ↦ (avgMap x, x)) (multivariateGaussian μ S)).snd =
      multivariateGaussian μ S := by
    rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]; exact Measure.map_id
  have hf_snd : AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ ι ↦ f z.2)
      (Measure.map (fun x ↦ (avgMap x, x)) (multivariateGaussian μ S)) :=
    (hsnd.symm ▸ hf.aestronglyMeasurable).comp_measurable measurable_snd
  have hcomp_int : Integrable (fun z : ℝ × EuclideanSpace ℝ ι ↦ f z.2)
      (gaussianReal (avgMap μ) (avgVar S).toNNReal ⊗ₘ gaussianAvgCondKernel μ S) := by
    rw [compProd_gaussianAvgCondKernel_eq μ hS, integrable_map_measure hf_snd (by fun_prop)]
    exact hf
  rw [← Measure.integral_compProd hcomp_int, compProd_gaussianAvgCondKernel_eq μ hS,
    integral_map (by fun_prop) hf_snd]

/-- Almost-sure hyperplane support: whenever `avgVar S ≠ 0`, `avgMap x = t` holds
`(gaussianAvgCondKernel μ S t)`-almost everywhere. -/
theorem ae_avgMap_eq_gaussianAvgCondKernel (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hb : avgVar S ≠ 0) (t : ℝ) :
    ∀ᵐ x ∂gaussianAvgCondKernel μ S t, avgMap x = t := by
  have hcond_cov : (avgWeightVec ι).ofLp ⬝ᵥ (avgCondCov S) *ᵥ (avgWeightVec ι).ofLp = 0 := by
    have hdot : (avgWeightVec ι).ofLp ⬝ᵥ S *ᵥ (avgWeightVec ι).ofLp = avgVar S :=
      (avgVar_eq_dotProduct S).symm
    rw [avgCondCov_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm _ (avgWeightVec ι).ofLp, hdot, ← mul_assoc, inv_mul_cancel₀ hb, one_mul,
      sub_self]
  have hcond_mean : avgMap (avgCondMean μ S t) = t := by
    rw [avgCondMean_def, avgMap_add, avgMap_smul,
      show avgMap (WithLp.toLp 2 (S *ᵥ (avgWeightVec ι).ofLp)) = avgVar S from
        (avgMap_eq_inner _).trans (avgWeight_inner_toLp_mulVec S)]
    field_simp [hb]; ring
  have hmap : (gaussianAvgCondKernel μ S t).map avgMap = Measure.dirac t := by
    rw [gaussianAvgCondKernel_apply,
      map_avgMap_multivariateGaussian (avgCondMean μ S t) (posSemidef_avgCondCov hS),
      hcond_mean, hcond_cov, Real.toNNReal_zero, gaussianReal_zero_var]
  exact (⟨measurable_avgMap.aemeasurable, hmap⟩ :
    HasLaw avgMap (Measure.dirac t) (gaussianAvgCondKernel μ S t)).ae_eq_of_dirac

end GaussianAvgCondDisintegration

section GaussianAvgCondMoments
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every coordinate projection `x ↦ x i` belongs to `L²(gaussianAvgCondKernel μ S t)`. -/
theorem memLp_eval_gaussianAvgCondKernel (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (t : ℝ) (i : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 (gaussianAvgCondKernel μ S t) := by
  rw [gaussianAvgCondKernel_apply]
  simpa only [EuclideanSpace.coe_proj, id_eq] using
    (IsGaussian.memLp_two_id (μ := multivariateGaussian (avgCondMean μ S t) (avgCondCov S)))
      |>.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)

/-- Coordinatewise conditional expectation under `gaussianAvgCondKernel μ S t`. -/
theorem integral_eval_gaussianAvgCondKernel (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (t : ℝ) (i : ι) : ∫ x, x i ∂gaussianAvgCondKernel μ S t = avgCondMean μ S t i := by
  rw [gaussianAvgCondKernel_apply]
  exact TauCeti.Probability.integral_eval_multivariateGaussian (avgCondMean μ S t) (avgCondCov S) i

/-- Correlation-matrix form of the coordinatewise conditional expectation under
`gaussianAvgCondKernel μ S t`. -/
theorem integral_eval_gaussianAvgCondKernel_eq_covCorrMatrix (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (t : ℝ) (i : ι) :
    let v : ι → ℝ := fun k ↦ ((1 : ℝ) / Fintype.card ι) * ∑ j, covCorrMatrix S k j * σVec S j
    let vTot : ℝ := ((1 : ℝ) / (Fintype.card ι : ℝ) ^ 2) *
      (σVec S ⬝ᵥ (covCorrMatrix S).mulVec (σVec S))
    ∫ x, x i ∂gaussianAvgCondKernel μ S t = μ i + σVec S i * (v i / vTot) * (t - avgMap μ) := by
  rw [integral_eval_gaussianAvgCondKernel]; exact avgCondMean_apply_eq_covCorrMatrix μ hS t i

/-- Coordinatewise conditional covariance under `gaussianAvgCondKernel μ S t`. -/
theorem covariance_eval_gaussianAvgCondKernel (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (t : ℝ) (i j : ι) :
    cov[fun x ↦ x i, fun x ↦ x j; gaussianAvgCondKernel μ S t] = avgCondCov S i j := by
  rw [gaussianAvgCondKernel_apply]
  exact covariance_eval_multivariateGaussian (posSemidef_avgCondCov hS) i j

/-- Coordinatewise conditional variance under `gaussianAvgCondKernel μ S t`. -/
theorem variance_eval_gaussianAvgCondKernel (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (t : ℝ) (i : ι) :
    Var[fun x ↦ x i; gaussianAvgCondKernel μ S t] = avgCondCov S i i := by
  rw [gaussianAvgCondKernel_apply]
  exact variance_eval_multivariateGaussian (posSemidef_avgCondCov hS) i

/-- Correlation-matrix form of the coordinatewise conditional variance under
`gaussianAvgCondKernel μ S t`. -/
theorem variance_eval_gaussianAvgCondKernel_eq_covCorrMatrix (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (t : ℝ) (i : ι) :
    let v : ι → ℝ := fun k ↦ ((1 : ℝ) / Fintype.card ι) * ∑ j, covCorrMatrix S k j * σVec S j
    let vTot : ℝ := ((1 : ℝ) / (Fintype.card ι : ℝ) ^ 2) *
      (σVec S ⬝ᵥ (covCorrMatrix S).mulVec (σVec S))
    Var[fun x ↦ x i; gaussianAvgCondKernel μ S t] = σVec S i ^ 2 * (1 - v i ^ 2 / vTot) := by
  rw [variance_eval_gaussianAvgCondKernel μ hS.posSemidef t i]
  exact avgCondCov_diag_eq_covCorrMatrix hS i

/-- Coordinatewise marginal law of `gaussianAvgCondKernel μ S t`. -/
theorem map_eval_gaussianAvgCondKernel (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (t : ℝ) (i : ι) :
    (gaussianAvgCondKernel μ S t).map (fun x ↦ x i) =
      gaussianReal (avgCondMean μ S t i) (avgCondCov S i i).toNNReal := by
  rw [gaussianAvgCondKernel_apply]
  exact (measurePreserving_eval_multivariateGaussian (posSemidef_avgCondCov hS)).map_eq

/-- Strict positivity of the conditional coordinate variance when `Nontrivial ι` and `S.PosDef`. -/
theorem variance_eval_gaussianAvgCondKernel_pos [Nontrivial ι] (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (t : ℝ) (i : ι) :
    0 < Var[fun x ↦ x i; gaussianAvgCondKernel μ S t] := by
  rw [variance_eval_gaussianAvgCondKernel_eq_covCorrMatrix μ hS t i]
  have hschur := one_sub_sq_div_le_inv_cond_mul (posDef_covCorrMatrix hS) (covCorrMatrix_diag hS)
    (σVec_pos_of_posDef hS) i
  exact mul_pos (sq_pos_of_pos (σVec_pos_of_posDef hS i)) hschur.2.1

/-- Condition-number lower bound on `Var[x i | avg] / S i i`:
`(covCorrMatrix S).l2CondNumber⁻¹ * (1 - σVec S i ^ 2 / ∑ j, σVec S j ^ 2) ≤
Var[fun x ↦ x i; gaussianAvgCondKernel μ S t] / S i i`. -/
theorem inv_l2CondNumber_covCorrMatrix_mul_le_variance_eval_div [Nontrivial ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (t : ℝ) (i : ι) :
    (covCorrMatrix S).l2CondNumber⁻¹ * (1 - σVec S i ^ 2 / ∑ j, σVec S j ^ 2) ≤
      Var[fun x ↦ x i; gaussianAvgCondKernel μ S t] / S i i := by
  have hvar := variance_eval_gaussianAvgCondKernel_eq_covCorrMatrix μ hS t i; dsimp only at hvar
  have hschur := one_sub_sq_div_le_inv_cond_mul (posDef_covCorrMatrix hS) (covCorrMatrix_diag hS)
    (σVec_pos_of_posDef hS) i
  dsimp only at hschur
  have hσ_sq : σVec S i ^ 2 = S i i := σVec_sq_of_posDef hS i
  rw [hvar, ← hσ_sq, mul_div_cancel_left₀ _ (sq_pos_of_pos (σVec_pos_of_posDef hS i)).ne']
  exact hschur.2.2

end GaussianAvgCondMoments

/-! ### 3. Concrete `2 × 2` Non-Vacuity Witness -/

section Witnesses

/-- Concrete `2 × 2` non-vacuity witness on `S = Matrix.of fun i j ↦ if i = j then 1 else 1 / 2`:
verifies `S.PosDef`, `covCorrMatrix S = S`, `(covCorrMatrix S).l2CondNumber = 3`,
`avgVar S = 3 / 4`, conditional means/variances, strict separation `1 / 6 < 1 / 4`, and exact
disintegration. -/
theorem gaussianAvgCond_twoByTwo_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else 1 / 2
    S.PosDef ∧
      covCorrMatrix S = S ∧ (covCorrMatrix S).l2CondNumber = 3 ∧ avgVar S = 3 / 4 ∧
      (∀ t : ℝ, ∀ i : Fin 2, avgCondMean 0 S t i = t) ∧
      avgCondCov S 0 0 = 1 / 4 ∧ avgCondCov S 1 1 = 1 / 4 ∧ avgCondCov S 0 1 = -1 / 4 ∧
      (∀ t : ℝ, ∀ i : Fin 2, ∫ x, x i ∂gaussianAvgCondKernel 0 S t = t) ∧
      (∀ t : ℝ, ∀ i : Fin 2, Var[fun x ↦ x i; gaussianAvgCondKernel 0 S t] = 1 / 4) ∧
      (∀ i : Fin 2,
        (covCorrMatrix S).l2CondNumber⁻¹ * (1 - σVec S i ^ 2 / ∑ j, σVec S j ^ 2) = 1 / 6 ∧
          (1 / 6 : ℝ) < 1 / 4) ∧
      gaussianReal (avgMap (0 : EuclideanSpace ℝ (Fin 2))) (avgVar S).toNNReal ⊗ₘ
          gaussianAvgCondKernel 0 S =
        (multivariateGaussian 0 S).map (fun x ↦ (avgMap x, x)) := by
  dsimp only
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else 1 / 2
  -- Step 1: Verify positive definiteness of `S`, unit correlation `Φ(S) = S`, and `κ₂(S) = 3`.
  have hsym : S.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j; fin_cases i <;> fin_cases j <;> simp [S]
  have htr : S.trace = 2 := by rw [Matrix.trace, Fin.sum_univ_two]; simp [S]; norm_num
  have hdet : S.det = 3 / 4 := by rw [Matrix.det_fin_two]; simp [S]; norm_num
  have hS : S.PosDef :=
    hsym.posDef_fin_two_iff_trace_pos_and_det_pos.mpr (by rw [htr, hdet]; constructor <;> norm_num)
  have hcorr : covCorrMatrix S = S := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [covCorrMatrix_apply, σVec_apply, S]
  have hcond : (covCorrMatrix S).l2CondNumber = 3 := by
    rw [hcorr, l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hS,
      hS.isHermitian.maxEigenvalue_fin_two, hS.isHermitian.minEigenvalue_fin_two]
    simp only [RCLike.re_to_real, htr, hdet]
    rw [show Real.sqrt (2 ^ 2 - 4 * (3 / 4 : ℝ)) = 1 by norm_num]; norm_num
  -- Step 2: Evaluate `avgVar S`, `avgCondMean 0 S t`, `avgCondCov S`, and conditional moments.
  have havg : avgVar S = 3 / 4 := by
    rw [avgVar_def, Fintype.card_fin]; simp [Fin.sum_univ_two, S]; norm_num
  have hmul : ∀ i : Fin 2, (S *ᵥ (avgWeightVec (Fin 2)).ofLp) i = 3 / 4 := fun i ↦ by
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, S, avgWeightVec_apply] <;> norm_num
  have hmean : ∀ t : ℝ, ∀ i : Fin 2, avgCondMean 0 S t i = t := fun t i ↦ by
    rw [avgCondMean_apply, avgMap_zero, sub_zero, havg, hmul i]
    simp only [PiLp.zero_apply, zero_add]; ring
  have hcov00 : avgCondCov S 0 0 = 1 / 4 := by
    rw [avgCondCov_apply, havg, hmul 0]; simp [S]; norm_num
  have hcov11 : avgCondCov S 1 1 = 1 / 4 := by
    rw [avgCondCov_apply, havg, hmul 1]; simp [S]; norm_num
  have hcov01 : avgCondCov S 0 1 = -1 / 4 := by
    rw [avgCondCov_apply, havg, hmul 0, hmul 1]; simp [S]; norm_num
  have hint : ∀ t : ℝ, ∀ i : Fin 2, ∫ x, x i ∂gaussianAvgCondKernel 0 S t = t := fun t i ↦ by
    rw [integral_eval_gaussianAvgCondKernel, hmean t i]
  have hvar : ∀ t : ℝ, ∀ i : Fin 2, Var[fun x ↦ x i; gaussianAvgCondKernel 0 S t] = 1 / 4 :=
    fun t i ↦ by
      rw [variance_eval_gaussianAvgCondKernel 0 hS.posSemidef t i]
      fin_cases i <;> [exact hcov00; exact hcov11]
  -- Step 3: Check the strict variance floor separation `1 / 6 < 1 / 4` and exact disintegration.
  have hineq : ∀ i : Fin 2,
      (covCorrMatrix S).l2CondNumber⁻¹ * (1 - σVec S i ^ 2 / ∑ j, σVec S j ^ 2) = 1 / 6 ∧
        (1 / 6 : ℝ) < 1 / 4 := fun i ↦ by
    have hsumσ : ∑ j : Fin 2, σVec S j ^ 2 = 2 := by
      rw [Fin.sum_univ_two]; simp [σVec_apply, S]; norm_num
    have hσi : σVec S i ^ 2 = 1 := by fin_cases i <;> simp [σVec_apply, S]
    rw [hcond, hsumσ, hσi]; constructor <;> norm_num
  exact ⟨hS, hcorr, hcond, havg, hmean, hcov00, hcov11, hcov01, hint, hvar, hineq,
    compProd_gaussianAvgCondKernel_eq 0 hS.posSemidef⟩

end Witnesses

end ProbabilityTheory
