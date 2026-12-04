module

public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import PaperLib.Probability.CentralLimitTheorem.RandomWeightLyapunov
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import PaperLib.Statistics.LinearModel.MultipleOLS

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Independence.InfinitePi

/-!
# Population Best Linear Prediction, Sample OLS Consistency, and White's Sandwich Asymptotics

This module develops population best linear prediction in `EuclideanSpace ℝ ι`, strong consistency
and Bahadur linearization of sample multivariate OLS on i.i.d. sequences, White's (1980)
heteroskedasticity-consistent sandwich central limit theorem, and reusable multivariate Slutsky and
independent Gaussian addition helpers across varying probability spaces:

1. **Population best linear prediction**: `ProbabilityTheory.popCrossMomentVec`,
   `ProbabilityTheory.bestLinearPredictor`, `ProbabilityTheory.bestLinearResidual`, and
   `ProbabilityTheory.bestLinearObj`, together with positive-definiteness vs. determinant-unit
   equivalence (`ProbabilityTheory.popSecondMomentMatrix_posDef_iff_isUnit_det`), population normal
   equations, residual orthogonality, global mean-squared-error optimality and uniqueness
   (`ProbabilityTheory.isMinOn_bestLinearObj_iff_eq_bestLinearPredictor`), and linearity/invariance
   (`ProbabilityTheory.bestLinearPredictor_add`, `ProbabilityTheory.bestLinearPredictor_smul`,
   `ProbabilityTheory.bestLinearPredictor_inner_add`).
2. **Sample OLS on i.i.d. sequences & White's (1980) sandwich asymptotics**:
   `ProbabilityTheory.sampleDesignMatrix`, `ProbabilityTheory.sampleGramAvg`,
   `ProbabilityTheory.sampleCrossAvg`, and `ProbabilityTheory.sampleOlsEstimate`, strong laws
   for the empirical Gram and cross-moment averages, strong consistency of sample OLS
   (`ProbabilityTheory.ae_tendsto_sampleOlsEstimate`), Bahadur asymptotic linearity
   (`ProbabilityTheory.tendsto_prob_bahadur_sampleOlsEstimate`), and White's sandwich CLT
   (`ProbabilityTheory.tendstoInDistribution_sampleOlsEstimate_multivariateGaussian`).
3. **Reusable multivariate asymptotic helpers**: characteristic-function addition of independent
   asymptotically Gaussian sequences
   (`ProbabilityTheory.tendstoInDistribution_add_of_indepFun_multivariateGaussian`),
   product-to-zero in probability
   (`ProbabilityTheory.tendsto_prob_norm_smul_tendstoInDistribution_zero`,
   `ProbabilityTheory.tendsto_prob_toEuclideanLin_sub_zero`), and matrix-inversion Slutsky
   transfer in probability (`ProbabilityTheory.tendsto_prob_matrix_inv_of_tendsto_prob`).
4. **Non-vacuity witness**: `ProbabilityTheory.exists_whiteSandwich_witness` on
   `EuclideanSpace ℝ (Fin 2)` using a non-diagonal regressor second-moment matrix and a nonlinear,
   heteroskedastic response distribution.

## Main declarations

- `ProbabilityTheory.popCrossMomentVec`, `ProbabilityTheory.bestLinearPredictor`,
  `ProbabilityTheory.bestLinearResidual`, `ProbabilityTheory.bestLinearObj`,
  `ProbabilityTheory.popSecondMomentMatrix_posDef_iff_isUnit_det`,
  `ProbabilityTheory.secondMomentMatrix_mulVec_bestLinearPredictor`,
  `ProbabilityTheory.integral_mul_bestLinearResidual_eq_zero`,
  `ProbabilityTheory.integral_inner_bestLinearResidual_eq_zero`,
  `ProbabilityTheory.integral_bestLinearResidual_smul_eq_zero`,
  `ProbabilityTheory.bestLinearObj_eq_add_of_normalEq`,
  `ProbabilityTheory.isMinOn_bestLinearObj_iff_eq_bestLinearPredictor`,
  `ProbabilityTheory.bestLinearPredictor_add`, `ProbabilityTheory.bestLinearPredictor_smul`,
  `ProbabilityTheory.bestLinearPredictor_inner_add`.
- `ProbabilityTheory.sampleDesignMatrix`, `ProbabilityTheory.sampleGramAvg`,
  `ProbabilityTheory.sampleCrossAvg`, `ProbabilityTheory.sampleOlsEstimate`,
  `ProbabilityTheory.ae_tendsto_sampleGramAvg`, `ProbabilityTheory.ae_tendsto_sampleCrossAvg`,
  `ProbabilityTheory.ae_tendsto_sampleOlsEstimate`,
  `ProbabilityTheory.tendsto_prob_bahadur_sampleOlsEstimate`,
  `ProbabilityTheory.tendstoInDistribution_sampleOlsEstimate_multivariateGaussian`.
- `ProbabilityTheory.tendstoInDistribution_add_of_indepFun_multivariateGaussian`,
  `ProbabilityTheory.tendsto_prob_norm_smul_tendstoInDistribution_zero`,
  `ProbabilityTheory.tendsto_prob_toEuclideanLin_sub_zero`,
  `ProbabilityTheory.tendsto_prob_matrix_inv_of_tendsto_prob`.
- `ProbabilityTheory.exists_whiteSandwich_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Part 1: Population Best Linear Predictor -/

section PopulationBestLinearDefs

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Population cross-second-moment vector $j \mapsto \int U_j W \, \mathrm{d}P$ in
`EuclideanSpace ℝ ι`. -/
def popCrossMomentVec (P : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (W : Ω → ℝ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ ∫ ω, U ω j * W ω ∂P)

theorem popCrossMomentVec_def (P : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (W : Ω → ℝ) :
    popCrossMomentVec P U W = WithLp.toLp 2 (fun j ↦ ∫ ω, U ω j * W ω ∂P) := rfl

@[simp, grind =]
theorem popCrossMomentVec_apply (P : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (W : Ω → ℝ)
    (j : ι) :
    popCrossMomentVec P U W j = ∫ ω, U ω j * W ω ∂P := rfl

section PredictorDefs

variable [Fintype ι] [DecidableEq ι]

/-- Population best linear predictor
$\theta_0 = (\mathbb{E}[U U^{\mathsf{T}}])^{-1} \mathbb{E}[U W]$, totalized via Mathlib's
nonsingular matrix inverse on `Matrix ι ι ℝ`. -/
def bestLinearPredictor (P : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (W : Ω → ℝ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 ((secondMomentMatrix P U)⁻¹ *ᵥ (popCrossMomentVec P U W).ofLp)

theorem bestLinearPredictor_def (P : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (W : Ω → ℝ) :
    bestLinearPredictor P U W =
      WithLp.toLp 2 ((secondMomentMatrix P U)⁻¹ *ᵥ (popCrossMomentVec P U W).ofLp) := rfl

@[simp, grind =]
theorem bestLinearPredictor_apply (P : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (W : Ω → ℝ)
    (j : ι) :
    bestLinearPredictor P U W j =
      ((secondMomentMatrix P U)⁻¹ *ᵥ (popCrossMomentVec P U W).ofLp) j := rfl

/-- Population best linear prediction residual $W(\omega) - \langle U(\omega), \theta_0 \rangle$.
-/
def bestLinearResidual (P : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (W : Ω → ℝ) (ω : Ω) : ℝ :=
  W ω - ⟪U ω, bestLinearPredictor P U W⟫

theorem bestLinearResidual_def (P : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (W : Ω → ℝ) :
    bestLinearResidual P U W = fun ω ↦ W ω - ⟪U ω, bestLinearPredictor P U W⟫ := rfl

@[simp, grind =]
theorem bestLinearResidual_apply (P : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (W : Ω → ℝ)
    (ω : Ω) :
    bestLinearResidual P U W ω = W ω - ⟪U ω, bestLinearPredictor P U W⟫ := rfl

end PredictorDefs

variable [Fintype ι]

/-- Population mean-squared-error objective $\theta \mapsto \int (W - \langle U, \theta \rangle)^2
\, \mathrm{d}P$. -/
def bestLinearObj (P : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (W : Ω → ℝ)
    (θ : EuclideanSpace ℝ ι) : ℝ :=
  ∫ ω, (W ω - ⟪U ω, θ⟫) ^ 2 ∂P

theorem bestLinearObj_def (P : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (W : Ω → ℝ)
    (θ : EuclideanSpace ℝ ι) :
    bestLinearObj P U W θ = ∫ ω, (W ω - ⟪U ω, θ⟫) ^ 2 ∂P := rfl

@[simp, grind =]
theorem bestLinearObj_apply (P : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (W : Ω → ℝ)
    (θ : EuclideanSpace ℝ ι) :
    bestLinearObj P U W θ = ∫ ω, (W ω - ⟪U ω, θ⟫) ^ 2 ∂P := rfl

theorem bestLinearObj_nonneg (P : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (W : Ω → ℝ)
    (θ : EuclideanSpace ℝ ι) :
    0 ≤ bestLinearObj P U W θ :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem bestLinearObj_bestLinearPredictor [DecidableEq ι] (P : Measure Ω)
    (U : Ω → EuclideanSpace ℝ ι) (W : Ω → ℝ) :
    bestLinearObj P U W (bestLinearPredictor P U W) =
      ∫ ω, bestLinearResidual P U W ω ^ 2 ∂P := rfl

end PopulationBestLinearDefs

section PopulationBestLinearTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]

private lemma memLp_coord_euclidean {U : Ω → EuclideanSpace ℝ ι} (hU : MemLp U 2 P) (j : ι) :
    MemLp (fun ω ↦ U ω j) 2 P := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hU

private lemma memLp_inner_right {U : Ω → EuclideanSpace ℝ ι} (hU : MemLp U 2 P)
    (θ : EuclideanSpace ℝ ι) : MemLp (fun ω ↦ ⟪U ω, θ⟫) 2 P := by
  have h1 : (fun ω ↦ ⟪U ω, θ⟫) = ⇑(innerSL ℝ θ) ∘ U := funext fun ω ↦ real_inner_comm θ (U ω)
  rw [h1]
  exact (innerSL ℝ θ).comp_memLp' hU

private lemma integrable_coord_mul_scalar {U : Ω → EuclideanSpace ℝ ι} {W : Ω → ℝ}
    (hU : MemLp U 2 P) (hW : MemLp W 2 P) (j : ι) :
    Integrable (fun ω ↦ U ω j * W ω) P :=
  (memLp_coord_euclidean hU j).integrable_mul hW

private lemma integrable_coord_mul_coord {U : Ω → EuclideanSpace ℝ ι}
    (hU : MemLp U 2 P) (j k : ι) :
    Integrable (fun ω ↦ U ω j * U ω k) P :=
  (memLp_coord_euclidean hU j).integrable_mul (memLp_coord_euclidean hU k)

private lemma inner_eq_dotProduct_ofLp (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma dotProduct_ofLp_eq_inner (u v : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫ :=
  (inner_eq_dotProduct_ofLp u v).symm

/-- For a square-integrable regressor `U : Ω → EuclideanSpace ℝ ι`, positive definiteness of
`secondMomentMatrix P U` is equivalent to invertibility of its determinant. -/
theorem popSecondMomentMatrix_posDef_iff_isUnit_det [DecidableEq ι]
    {U : Ω → EuclideanSpace ℝ ι} (hU : MemLp U 2 P) :
    (secondMomentMatrix P U).PosDef ↔ IsUnit (secondMomentMatrix P U).det := by
  rw [(posSemidef_secondMomentMatrix hU).posDef_iff_isUnit, Matrix.isUnit_iff_isUnit_det]

section NormalEqExcess

private lemma integral_mul_eq_zero_of_normalEq {U : Ω → EuclideanSpace ℝ ι} {W : Ω → ℝ}
    {θ₀ : EuclideanSpace ℝ ι} (hU : MemLp U 2 P) (hW : MemLp W 2 P)
    (hθ₀ : secondMomentMatrix P U *ᵥ θ₀.ofLp = (popCrossMomentVec P U W).ofLp) (j : ι) :
    ∫ ω, U ω j * (W ω - ⟪U ω, θ₀⟫) ∂P = 0 := by
  have hintW : Integrable (fun ω ↦ U ω j * W ω) P := integrable_coord_mul_scalar hU hW j
  have hintU (k : ι) : Integrable (fun ω ↦ θ₀ k * (U ω j * U ω k)) P :=
    (integrable_coord_mul_coord hU j k).const_mul _
  have hpt (ω : Ω) : U ω j * (W ω - ⟪U ω, θ₀⟫) =
      U ω j * W ω - ∑ k : ι, θ₀ k * (U ω j * U ω k) := by
    rw [inner_eq_dotProduct_ofLp, dotProduct, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_sub hintW (integrable_finsetSum Finset.univ fun k _ ↦ hintU k),
    integral_finsetSum Finset.univ fun k _ ↦ hintU k]
  simp_rw [integral_const_mul]
  have hnorm : (secondMomentMatrix P U *ᵥ θ₀.ofLp) j = popCrossMomentVec P U W j :=
    congrFun hθ₀ j
  rw [popCrossMomentVec_apply, Matrix.mulVec, dotProduct] at hnorm
  have hsum : (∑ k : ι, θ₀ k * ∫ ω, U ω j * U ω k ∂P) =
      ∑ k : ι, secondMomentMatrix P U j k * θ₀.ofLp k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [secondMomentMatrix_apply]; ring
  rw [hsum, hnorm, sub_self]

/-- Exact quadratic excess identity around any solution `θ₀` of the population normal equations
`secondMomentMatrix P U *ᵥ θ₀.ofLp = (popCrossMomentVec P U W).ofLp`. -/
theorem bestLinearObj_eq_add_of_normalEq {U : Ω → EuclideanSpace ℝ ι} {W : Ω → ℝ}
    {θ₀ : EuclideanSpace ℝ ι} (hU : MemLp U 2 P) (hW : MemLp W 2 P)
    (hθ₀ : secondMomentMatrix P U *ᵥ θ₀.ofLp = (popCrossMomentVec P U W).ofLp)
    (θ : EuclideanSpace ℝ ι) :
    bestLinearObj P U W θ =
      bestLinearObj P U W θ₀ + (θ - θ₀).ofLp ⬝ᵥ (secondMomentMatrix P U *ᵥ (θ - θ₀).ofLp) := by
  set r₀ : Ω → ℝ := fun ω ↦ W ω - ⟪U ω, θ₀⟫
  set δ : EuclideanSpace ℝ ι := θ - θ₀
  have hr₀ : MemLp r₀ 2 P := hW.sub (memLp_inner_right hU θ₀)
  have hUδ : MemLp (fun ω ↦ ⟪U ω, δ⟫) 2 P := memLp_inner_right hU δ
  have h1 : Integrable (fun ω ↦ r₀ ω ^ 2) P := hr₀.integrable_sq
  have h2 : Integrable (fun ω ↦ ⟪U ω, δ⟫ ^ 2) P := hUδ.integrable_sq
  have hcross_int : Integrable (fun ω ↦ 2 * (r₀ ω * ⟪U ω, δ⟫)) P :=
    (hr₀.integrable_mul hUδ).const_mul 2
  have hcross_zero : ∫ ω, r₀ ω * ⟪U ω, δ⟫ ∂P = 0 := by
    have hterm (j : ι) : Integrable (fun ω ↦ δ j * (U ω j * r₀ ω)) P :=
      ((memLp_coord_euclidean hU j).integrable_mul hr₀).const_mul _
    have hpt (ω : Ω) : r₀ ω * ⟪U ω, δ⟫ = ∑ j : ι, δ j * (U ω j * r₀ ω) := by
      rw [inner_eq_dotProduct_ofLp, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [integral_congr_ae (Eventually.of_forall hpt),
      integral_finsetSum Finset.univ fun j _ ↦ hterm j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul, integral_mul_eq_zero_of_normalEq hU hW hθ₀ j, mul_zero]
  have hpt (ω : Ω) : (W ω - ⟪U ω, θ⟫) ^ 2 =
      (r₀ ω ^ 2 - 2 * (r₀ ω * ⟪U ω, δ⟫)) + ⟪U ω, δ⟫ ^ 2 := by
    have hsub : W ω - ⟪U ω, θ⟫ = r₀ ω - ⟪U ω, δ⟫ := by
      dsimp [r₀, δ]
      rw [inner_sub_right]
      ring
    rw [hsub]
    ring
  rw [bestLinearObj_def, integral_congr_ae (Eventually.of_forall hpt),
    integral_add (f := fun ω ↦ r₀ ω ^ 2 - 2 * (r₀ ω * ⟪U ω, δ⟫)) (h1.sub hcross_int) h2,
    integral_sub h1 hcross_int, integral_const_mul, hcross_zero, mul_zero, sub_zero,
    ← bestLinearObj_def, dotProduct_secondMomentMatrix_mulVec hU δ.ofLp]
  simp only [dotProduct_ofLp_eq_inner, real_inner_comm]

end NormalEqExcess

section PredictorTheory

variable [DecidableEq ι]

/-- Population normal equation: when `(secondMomentMatrix P U).PosDef`, `bestLinearPredictor P U W`
solves `(secondMomentMatrix P U) *ᵥ θ.ofLp = (popCrossMomentVec P U W).ofLp`. -/
theorem secondMomentMatrix_mulVec_bestLinearPredictor {U : Ω → EuclideanSpace ℝ ι}
    (hQ : (secondMomentMatrix P U).PosDef) (W : Ω → ℝ) :
    secondMomentMatrix P U *ᵥ (bestLinearPredictor P U W).ofLp =
      (popCrossMomentVec P U W).ofLp := by
  have hunit : IsUnit (secondMomentMatrix P U).det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  rw [bestLinearPredictor_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Coordinatewise orthogonality of the population best linear residual against the regressors:
$\int U_j(\omega) r(\omega) \, \mathrm{d}P(\omega) = 0$. -/
theorem integral_mul_bestLinearResidual_eq_zero {U : Ω → EuclideanSpace ℝ ι} {W : Ω → ℝ}
    (hU : MemLp U 2 P) (hW : MemLp W 2 P) (hQ : (secondMomentMatrix P U).PosDef) (j : ι) :
    ∫ ω, U ω j * bestLinearResidual P U W ω ∂P = 0 :=
  integral_mul_eq_zero_of_normalEq hU hW (secondMomentMatrix_mulVec_bestLinearPredictor hQ W) j

/-- Inner-product orthogonality of the population best linear residual against every linear
combination `ω ↦ ⟪U ω, θ⟫`. -/
theorem integral_inner_bestLinearResidual_eq_zero {U : Ω → EuclideanSpace ℝ ι} {W : Ω → ℝ}
    (hU : MemLp U 2 P) (hW : MemLp W 2 P) (hQ : (secondMomentMatrix P U).PosDef)
    (θ : EuclideanSpace ℝ ι) :
    ∫ ω, ⟪U ω, θ⟫ * bestLinearResidual P U W ω ∂P = 0 := by
  have hr : MemLp (bestLinearResidual P U W) 2 P :=
    hW.sub (memLp_inner_right hU (bestLinearPredictor P U W))
  have hint (j : ι) : Integrable (fun ω ↦ θ j * (U ω j * bestLinearResidual P U W ω)) P :=
    ((memLp_coord_euclidean hU j).integrable_mul hr).const_mul _
  have hpt (ω : Ω) : ⟪U ω, θ⟫ * bestLinearResidual P U W ω =
      ∑ j : ι, θ j * (U ω j * bestLinearResidual P U W ω) := by
    rw [inner_eq_dotProduct_ofLp, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_finsetSum Finset.univ fun j _ ↦ hint j]
  simp_rw [integral_const_mul, integral_mul_bestLinearResidual_eq_zero hU hW hQ, mul_zero,
    Finset.sum_const_zero]

/-- Vector orthogonality of the score $r(\omega) U(\omega)$: $\int r(\omega) U(\omega) \,
\mathrm{d}P(\omega) = 0$. -/
theorem integral_bestLinearResidual_smul_eq_zero {U : Ω → EuclideanSpace ℝ ι} {W : Ω → ℝ}
    (hU : MemLp U 2 P) (hW : MemLp W 2 P) (hQ : (secondMomentMatrix P U).PosDef) :
    ∫ ω, bestLinearResidual P U W ω • U ω ∂P = 0 := by
  have hr : MemLp (bestLinearResidual P U W) 2 P :=
    hW.sub (memLp_inner_right hU (bestLinearPredictor P U W))
  have hint : Integrable (fun ω ↦ bestLinearResidual P U W ω • U ω) P := by
    refine (hr.norm.integrable_mul hU.norm).mono'
      (hr.aestronglyMeasurable.smul hU.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, Pi.mul_apply, Real.norm_eq_abs]
  ext j
  rw [show (∫ ω, bestLinearResidual P U W ω • U ω ∂P) j =
      ∫ ω, (bestLinearResidual P U W ω • U ω) j ∂P from
      ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hint).symm]
  simpa only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mul_comm (bestLinearResidual P U W _)]
    using integral_mul_bestLinearResidual_eq_zero hU hW hQ j

/-- Global optimality and strict uniqueness of `bestLinearPredictor P U W` for `bestLinearObj`:
when `U, W ∈ L²(P)` and `(secondMomentMatrix P U).PosDef`, `θ` minimizes `bestLinearObj P U W` on
`Set.univ` if and only if `θ = bestLinearPredictor P U W`. -/
theorem isMinOn_bestLinearObj_iff_eq_bestLinearPredictor {U : Ω → EuclideanSpace ℝ ι} {W : Ω → ℝ}
    (hU : MemLp U 2 P) (hW : MemLp W 2 P) (hQ : (secondMomentMatrix P U).PosDef)
    (θ : EuclideanSpace ℝ ι) :
    IsMinOn (bestLinearObj P U W) Set.univ θ ↔ θ = bestLinearPredictor P U W := by
  set θ₀ := bestLinearPredictor P U W
  have hnorm : secondMomentMatrix P U *ᵥ θ₀.ofLp = (popCrossMomentVec P U W).ofLp :=
    secondMomentMatrix_mulVec_bestLinearPredictor hQ W
  refine ⟨fun hmin ↦ ?_, fun hθ θ' _ ↦ ?_⟩
  · have hle : bestLinearObj P U W θ ≤ bestLinearObj P U W θ₀ := hmin (Set.mem_univ θ₀)
    have hexcess := bestLinearObj_eq_add_of_normalEq hU hW hnorm θ
    have hnn : 0 ≤ (θ - θ₀).ofLp ⬝ᵥ (secondMomentMatrix P U *ᵥ (θ - θ₀).ofLp) := by
      simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg (θ - θ₀).ofLp
    have hzero : (θ - θ₀).ofLp ⬝ᵥ (secondMomentMatrix P U *ᵥ (θ - θ₀).ofLp) = 0 := by linarith
    by_contra hne
    have hsub_ne : (θ - θ₀).ofLp ≠ 0 := fun h0 ↦
      hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
    have hpos : 0 < (θ - θ₀).ofLp ⬝ᵥ (secondMomentMatrix P U *ᵥ (θ - θ₀).ofLp) := by
      simpa only [RCLike.re_to_real, star_trivial] using hQ.re_dotProduct_pos hsub_ne
    linarith
  · change bestLinearObj P U W θ ≤ bestLinearObj P U W θ'
    rw [hθ, bestLinearObj_eq_add_of_normalEq hU hW hnorm θ']
    have hnn : 0 ≤ (θ' - θ₀).ofLp ⬝ᵥ (secondMomentMatrix P U *ᵥ (θ' - θ₀).ofLp) := by
      simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg (θ' - θ₀).ofLp
    linarith

/-- Additivity of `bestLinearPredictor P U` in square-integrable responses `W₁, W₂`. -/
theorem bestLinearPredictor_add {U : Ω → EuclideanSpace ℝ ι} {W₁ W₂ : Ω → ℝ}
    (hU : MemLp U 2 P) (hW₁ : MemLp W₁ 2 P) (hW₂ : MemLp W₂ 2 P) :
    bestLinearPredictor P U (W₁ + W₂) =
      bestLinearPredictor P U W₁ + bestLinearPredictor P U W₂ := by
  have hcross : (popCrossMomentVec P U (W₁ + W₂)).ofLp =
      (popCrossMomentVec P U W₁).ofLp + (popCrossMomentVec P U W₂).ofLp := by
    ext j
    simp only [WithLp.ofLp_toLp, Pi.add_apply, popCrossMomentVec_def, mul_add]
    exact integral_add (integrable_coord_mul_scalar hU hW₁ j)
      (integrable_coord_mul_scalar hU hW₂ j)
  ext j
  simp only [bestLinearPredictor_apply, PiLp.add_apply, hcross, Matrix.mulVec_add, Pi.add_apply]

/-- Scalar homogeneity of `bestLinearPredictor P U` in the response `W`. -/
theorem bestLinearPredictor_smul (P : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (c : ℝ)
    (W : Ω → ℝ) :
    bestLinearPredictor P U (c • W) = c • bestLinearPredictor P U W := by
  have hcross : (popCrossMomentVec P U (c • W)).ofLp = c • (popCrossMomentVec P U W).ofLp := by
    ext j
    simp only [WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul, popCrossMomentVec_def]
    rw [show (fun ω ↦ U ω j * (c * W ω)) = fun ω ↦ c * (U ω j * W ω) by ext ω; ring,
      integral_const_mul]
  ext j
  simp only [bestLinearPredictor_apply, PiLp.smul_apply, smul_eq_mul, hcross, Matrix.mulVec_smul,
    Pi.smul_apply]

/-- Linear-plus-error shift equivariance:
`bestLinearPredictor P U (fun ω ↦ ⟪U ω, θ₀⟫ + E ω) = θ₀ + bestLinearPredictor P U E`. -/
theorem bestLinearPredictor_inner_add {U : Ω → EuclideanSpace ℝ ι} {E : Ω → ℝ}
    (hU : MemLp U 2 P) (hE : MemLp E 2 P) (hQ : (secondMomentMatrix P U).PosDef)
    (θ₀ : EuclideanSpace ℝ ι) :
    bestLinearPredictor P U (fun ω ↦ ⟪U ω, θ₀⟫ + E ω) = θ₀ + bestLinearPredictor P U E := by
  have hlin_lp : MemLp (fun ω ↦ ⟪U ω, θ₀⟫) 2 P := memLp_inner_right hU θ₀
  have hadd := bestLinearPredictor_add hU hlin_lp hE
  have hlin_exact : bestLinearPredictor P U (fun ω ↦ ⟪U ω, θ₀⟫) = θ₀ := by
    have hcross : (popCrossMomentVec P U (fun ω ↦ ⟪U ω, θ₀⟫)).ofLp =
        secondMomentMatrix P U *ᵥ θ₀.ofLp := by
      ext j
      simp only [popCrossMomentVec_def, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        secondMomentMatrix_apply]
      have hint (k : ι) : Integrable (fun ω ↦ θ₀ k * (U ω j * U ω k)) P :=
        (integrable_coord_mul_coord hU j k).const_mul _
      have hpt (ω : Ω) : U ω j * ⟪U ω, θ₀⟫ = ∑ k : ι, θ₀ k * (U ω j * U ω k) := by
        rw [inner_eq_dotProduct_ofLp, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [integral_congr_ae (Eventually.of_forall hpt),
        integral_finsetSum Finset.univ fun k _ ↦ hint k]
      simp_rw [integral_const_mul]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hunit : IsUnit (secondMomentMatrix P U).det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
    ext j
    rw [bestLinearPredictor_apply, hcross, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
      Matrix.one_mulVec]
  change bestLinearPredictor P U ((fun ω ↦ ⟪U ω, θ₀⟫) + E) = θ₀ + bestLinearPredictor P U E
  rw [hadd, hlin_exact]

end PredictorTheory

end PopulationBestLinearTheory

/-! ### Part 3: Reusable Multivariate Asymptotic Helpers -/

section MultivariateAsymptoticHelpers

/-- **Gaussian addition under independence across varying probability spaces**: if `A i` and `B i`
are independent under `P i` for all `i`, `A i →ᵈ multivariateGaussian 0 S₁`, and
`B i →ᵈ multivariateGaussian 0 S₂` along a countably generated filter `l`, then `A i + B i`
converges in distribution to `multivariateGaussian 0 (S₁ + S₂)`. -/
theorem tendstoInDistribution_add_of_indepFun_multivariateGaussian
    {J ι Ω₁ Ω₂ Ω' : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter J} [l.IsCountablyGenerated]
    {A B : (i : J) → Ω i → EuclideanSpace ℝ ι}
    {Z₁ : Ω₁ → EuclideanSpace ℝ ι} {Z₂ : Ω₂ → EuclideanSpace ℝ ι}
    {Z : Ω' → EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hIndep : ∀ i, IndepFun (A i) (B i) (P i))
    (hA : TendstoInDistribution A l Z₁ P P₁)
    (hZ₁ : HasLaw Z₁ (multivariateGaussian 0 S₁) P₁)
    (hB : TendstoInDistribution B l Z₂ P P₂)
    (hZ₂ : HasLaw Z₂ (multivariateGaussian 0 S₂) P₂)
    (hZ : HasLaw Z (multivariateGaussian 0 (S₁ + S₂)) P') :
    TendstoInDistribution (fun i ω ↦ A i ω + B i ω) l Z P P' := by
  have hsum_aem (i : J) : AEMeasurable (fun ω ↦ A i ω + B i ω) (P i) :=
    (hA.forall_aemeasurable i).add (hB.forall_aemeasurable i)
  refine ⟨hsum_aem, hZ.aemeasurable, ?_⟩
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hA_cf : ∀ t : EuclideanSpace ℝ ι,
      Tendsto (fun n ↦ charFun ((P (ns n)).map (A (ns n))) t) atTop
        (𝓝 (charFun (multivariateGaussian 0 S₁) t)) := fun t ↦ by
    rw [← hZ₁.map_eq]
    exact (hA.comp_tendsto hns).tendsto_charFun t
  have hB_cf : ∀ t : EuclideanSpace ℝ ι,
      Tendsto (fun n ↦ charFun ((P (ns n)).map (B (ns n))) t) atTop
        (𝓝 (charFun (multivariateGaussian 0 S₂) t)) := fun t ↦ by
    rw [← hZ₂.map_eq]
    exact (hB.comp_tendsto hns).tendsto_charFun t
  have hsum_cf : ∀ t : EuclideanSpace ℝ ι,
      Tendsto (fun n ↦ charFun ((P (ns n)).map (fun ω ↦ A (ns n) ω + B (ns n) ω)) t) atTop
        (𝓝 (charFun (P'.map Z) t)) := fun t ↦ by
    have hprod_cf :
        charFun (multivariateGaussian 0 S₁) t * charFun (multivariateGaussian 0 S₂) t =
          charFun (P'.map Z) t := by
      rw [hZ.map_eq, charFun_multivariateGaussian hS₁ t, charFun_multivariateGaussian hS₂ t,
        charFun_multivariateGaussian (hS₁.add hS₂) t, ← Complex.exp_add]
      congr 1
      simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.add_mulVec,
        dotProduct_add]
      push_cast
      ring
    have hstep :
        (fun n ↦ charFun ((P (ns n)).map (fun ω ↦ A (ns n) ω + B (ns n) ω)) t) =
          fun n ↦ charFun ((P (ns n)).map (A (ns n))) t *
            charFun ((P (ns n)).map (B (ns n))) t := by
      ext n
      have hmul := (hIndep (ns n)).charFun_map_fun_add_eq_mul (hA.forall_aemeasurable (ns n))
        (hB.forall_aemeasurable (ns n))
      exact congrFun hmul t
    rw [hstep, ← hprod_cf]
    exact (hA_cf t).mul (hB_cf t)
  refine ⟨id, ?_⟩
  exact (TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ hsum_aem (ns n)) hZ.aemeasurable hsum_cf).tendsto

private lemma exists_eventually_prob_norm_ge_lt {J E Ω' : Type*} {Ω : J → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {l : Filter J} {X : (i : J) → Ω i → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X l Z P P') {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ i in l, P i {ω | R ≤ ‖X i ω‖} < ENNReal.ofReal η := by
  have _ : AEMeasurable Z P' := hXZ.aemeasurable_limit
  let μZ : ProbabilityMeasure E := ⟨P'.map Z, inferInstance⟩
  let C : ℕ → Set E := fun M ↦ {x : E | ((M : ℝ) + 1) ≤ ‖x‖}
  have hC_closed (M : ℕ) : IsClosed (C M) := isClosed_le continuous_const continuous_norm
  have hC_anti : Antitone C := fun a b hab x hx ↦ by
    change ((a : ℝ) + 1) ≤ ‖x‖
    have hbx : ((b : ℝ) + 1) ≤ ‖x‖ := hx
    have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  have hC_inter : (⋂ M : ℕ, C M) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, C,
      Set.mem_ofPred_eq, not_le]
    obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
    exact ⟨M, by linarith⟩
  have htend : Tendsto (fun M : ℕ ↦ (μZ : Measure E) (C M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop (fun M ↦ (hC_closed M).nullMeasurableSet) hC_anti
        ⟨0, measure_ne_top (μZ : Measure E) _⟩
  have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.mpr (half_pos hη)
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds hη2)).exists
  let R : ℝ := (M : ℝ) + 1
  have hR1 : 1 ≤ R := le_add_of_nonneg_left (Nat.cast_nonneg M)
  have hlimsup :
      (l.limsup fun i ↦ ((⟨(P i).map (X i), inferInstance⟩ : ProbabilityMeasure E) :
        Measure E) (C M)) ≤ (μZ : Measure E) (C M) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hXZ.tendsto (hC_closed M)
  have hlt : (l.limsup fun i ↦ ((P i).map (X i)) (C M)) < ENNReal.ofReal η :=
    hlimsup.trans_lt (hM.trans ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)))
  refine ⟨R, hR1, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with i hi
  have hmap : ((P i).map (X i)) (C M) = P i {ω | R ≤ ‖X i ω‖} :=
    Measure.map_apply_of_aemeasurable (hXZ.forall_aemeasurable i) (hC_closed M).measurableSet
  rwa [← hmap]

/-- If `c i → 0` in `P i`-probability and `X i →ᵈ Z`, then `c i • X i →ᵖ 0`. -/
theorem tendsto_prob_norm_smul_tendstoInDistribution_zero
    {J E Ω' : Type*} {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {l : Filter J}
    {c : (i : J) → Ω i → ℝ} {X : (i : J) → Ω i → E} {Z : Ω' → E}
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |c i ω|}) l (𝓝 0))
    (hXZ : TendstoInDistribution X l Z P P') :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < ‖c i ω • X i ω‖}) l (𝓝 0) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  rcases eq_or_ne η ⊤ with rfl | hη_top
  · exact Eventually.of_forall fun i ↦ le_top
  have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
  obtain ⟨R, hR1, hev_X⟩ := exists_eventually_prob_norm_ge_lt hXZ (half_pos hη_pos)
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hev_c : ∀ᶠ i in l, P i {ω | ε / R < |c i ω|} < ENNReal.ofReal (η.toReal / 2) :=
    (hc (ε / R) (div_pos hε hR_pos)).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη_pos)))
  filter_upwards [hev_X, hev_c] with i hiX hic
  have hsub : {ω : Ω i | ε < ‖c i ω • X i ω‖} ⊆
      {ω : Ω i | R ≤ ‖X i ω‖} ∪ {ω : Ω i | ε / R < |c i ω|} := fun ω hω ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hnot
    have h1 : ‖c i ω • X i ω‖ ≤ (ε / R) * R := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hnot.2 hnot.1.le (norm_nonneg _) (by positivity)
    have h2 : (ε / R) * R = ε := div_mul_cancel₀ ε hR_pos.ne'
    linarith
  have hle : P i {ω | ε < ‖c i ω • X i ω‖} ≤
      P i {ω | R ≤ ‖X i ω‖} + P i {ω | ε / R < |c i ω|} :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have hsum_lt : ENNReal.ofReal (η.toReal / 2) + ENNReal.ofReal (η.toReal / 2) ≤ η := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
      ENNReal.ofReal_toReal hη_top]
  exact (hle.trans_lt (ENNReal.add_lt_add hiX hic)).le.trans hsum_lt

private lemma norm_toEuclideanLin_le_sum_abs_mul_norm {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] (M : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖M.toEuclideanLin x‖ ≤ (∑ r : κ, ∑ c : ι, |M r c|) * ‖x‖ := by
  classical
  have hpt : ∀ r : κ, |(M.toEuclideanLin x) r| ≤ (∑ c : ι, |M r c|) * ‖x‖ := fun r ↦ by
    have hr : (M.toEuclideanLin x) r = ∑ c : ι, M r c * x c := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hr, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x c) (abs_nonneg _)
  have hnorm_sum (y : EuclideanSpace ℝ κ) : ‖y‖ ≤ ∑ r : κ, |y r| := by
    have hsq : ‖y‖ ^ 2 ≤ (∑ r : κ, |y r|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [Real.norm_eq_abs] using
        Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun r ↦ |y r|)
          (fun _ _ ↦ abs_nonneg _)
    have hnn : 0 ≤ ∑ r : κ, |y r| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [norm_nonneg y]
  calc ‖M.toEuclideanLin x‖ ≤ ∑ r : κ, |(M.toEuclideanLin x) r| := hnorm_sum _
    _ ≤ ∑ r : κ, (∑ c : ι, |M r c|) * ‖x‖ := Finset.sum_le_sum fun r _ ↦ hpt r
    _ = (∑ r : κ, ∑ c : ι, |M r c|) * ‖x‖ := (Finset.sum_mul _ _ _).symm

/-- If random matrices `A i : Ω i → Matrix κ ι ℝ` converge entrywise in `P i`-probability to
`A₀` and `X i →ᵈ Z` in `EuclideanSpace ℝ ι`, then `(A i ω).toEuclideanLin (X i ω) -
A₀.toEuclideanLin (X i ω) →ᵖ 0`. -/
theorem tendsto_prob_toEuclideanLin_sub_zero
    {J κ ι Ω' : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter J}
    {A : (i : J) → Ω i → Matrix κ ι ℝ} {A₀ : Matrix κ ι ℝ}
    {X : (i : J) → Ω i → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι}
    (hA : ∀ r : κ, ∀ c : ι, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P i {ω | ε < |A i ω r c - A₀ r c|}) l (𝓝 0))
    (hXZ : TendstoInDistribution X l Z P P') :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦
        P i {ω | ε < ‖(A i ω).toEuclideanLin (X i ω) - A₀.toEuclideanLin (X i ω)‖})
        l (𝓝 0) := by
  let c : (i : J) → Ω i → ℝ := fun i ω ↦ ∑ r : κ, ∑ j : ι, |A i ω r j - A₀ r j|
  have hc_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |c i ω|}) l (𝓝 0) := by
    intro ε hε
    have hcard_pos : (0 : ℝ) < (Fintype.card (κ × ι) : ℝ) + 1 := by positivity
    have hδ : 0 < ε / ((Fintype.card (κ × ι) : ℝ) + 1) := div_pos hε hcard_pos
    have hsub (i : J) : {ω : Ω i | ε < |c i ω|} ⊆
        ⋃ p : κ × ι, {ω : Ω i | ε / ((Fintype.card (κ × ι) : ℝ) + 1) <
          |A i ω p.1 p.2 - A₀ p.1 p.2|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
      by_contra! hlt
      have hc_nn : 0 ≤ c i ω :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hc_le : |c i ω| ≤
          (Fintype.card (κ × ι) : ℝ) * (ε / ((Fintype.card (κ × ι) : ℝ) + 1)) := by
        rw [abs_of_nonneg hc_nn]
        dsimp [c]
        rw [← Fintype.sum_prod_type']
        calc ∑ p : κ × ι, |A i ω p.1 p.2 - A₀ p.1 p.2|
            ≤ ∑ _ : κ × ι, ε / ((Fintype.card (κ × ι) : ℝ) + 1) :=
              Finset.sum_le_sum fun p _ ↦ hlt p
          _ = (Fintype.card (κ × ι) : ℝ) * (ε / ((Fintype.card (κ × ι) : ℝ) + 1)) := by
              simp [nsmul_eq_mul]
      have hlt_eps : (Fintype.card (κ × ι) : ℝ) * (ε / ((Fintype.card (κ × ι) : ℝ) + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hcard_pos]
        nlinarith
      linarith
    have hsum_lim : Tendsto (fun i ↦ ∑ p : κ × ι,
        P i {ω | ε / ((Fintype.card (κ × ι) : ℝ) + 1) < |A i ω p.1 p.2 - A₀ p.1 p.2|})
        l (𝓝 0) := by
      simpa only [Finset.sum_const, nsmul_zero] using
        tendsto_finsetSum (Finset.univ : Finset (κ × ι)) fun p _ ↦ hA p.1 p.2 _ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim (fun _ ↦ bot_le)
      fun i ↦ (measure_mono (hsub i)).trans ?_
    simpa only [tsum_fintype] using measure_iUnion_le (μ := P i)
      (fun p : κ × ι ↦ {ω : Ω i | ε / ((Fintype.card (κ × ι) : ℝ) + 1) <
        |A i ω p.1 p.2 - A₀ p.1 p.2|})
  have hsmul := tendsto_prob_norm_smul_tendstoInDistribution_zero hc_prob hXZ
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsmul ε hε) (fun _ ↦ bot_le)
    fun i ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hdiff : (A i ω).toEuclideanLin (X i ω) - A₀.toEuclideanLin (X i ω) =
      (A i ω - A₀).toEuclideanLin (X i ω) := by
    ext k
    simp only [PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hbound : ‖(A i ω).toEuclideanLin (X i ω) - A₀.toEuclideanLin (X i ω)‖ ≤
      ‖c i ω • X i ω‖ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    exact norm_toEuclideanLin_le_sum_abs_mul_norm (A i ω - A₀) (X i ω)
  exact hω.trans_le hbound

/-- **Matrix inversion in probability**: if `C i : Ω i → Matrix ι ι ℝ` converges entrywise in
`P i`-probability to a positive-definite matrix `M`, then `(C i ω)⁻¹` converges entrywise in
`P i`-probability to `M⁻¹`. -/
theorem tendsto_prob_matrix_inv_of_tendsto_prob
    {J ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : J) → Measure (Ω i)} {l : Filter J}
    {C : (i : J) → Ω i → Matrix ι ι ℝ} {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hC : ∀ r c : ι, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P i {ω | ε < |C i ω r c - M r c|}) l (𝓝 0)) :
    ∀ r c : ι, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P i {ω | ε < |(C i ω)⁻¹ r c - M⁻¹ r c|}) l (𝓝 0) := by
  let φ : Matrix ι ι ℝ → EuclideanSpace ℝ (ι × ι) := fun A ↦
    WithLp.toLp 2 (fun p : ι × ι ↦ A p.1 p.2)
  let ψ : EuclideanSpace ℝ (ι × ι) → Matrix ι ι ℝ := fun v ↦
    Matrix.of fun r c ↦ v (r, c)
  have hψ_cont : Continuous ψ :=
    continuous_pi fun r ↦ continuous_pi fun c ↦
      (continuous_apply (r, c)).comp (PiLp.continuous_ofLp 2 (fun _ : ι × ι ↦ ℝ))
  have hinv_cont : ContinuousAt (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) M := by
    apply continuousAt_matrix_inv M
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hM.det_pos.ne'
  have hφC : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < dist (φ (C i ω)) (φ M)}) l (𝓝 0) := by
    intro ε hε
    have hN_pos : (0 : ℝ) < (Fintype.card (ι × ι) : ℝ) + 1 := by positivity
    have hδ : 0 < ε / Real.sqrt ((Fintype.card (ι × ι) : ℝ) + 1) :=
      div_pos hε (Real.sqrt_pos.mpr hN_pos)
    have hsub (i : J) : {ω : Ω i | ε < dist (φ (C i ω)) (φ M)} ⊆
        ⋃ p : ι × ι, {ω : Ω i | ε / Real.sqrt ((Fintype.card (ι × ι) : ℝ) + 1) <
          |C i ω p.1 p.2 - M p.1 p.2|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
      by_contra! hlt
      have hsq : dist (φ (C i ω)) (φ M) ^ 2 < ε ^ 2 := by
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        have hsum : ∑ p : ι × ι, dist (C i ω p.1 p.2) (M p.1 p.2) ^ 2 ≤
            (Fintype.card (ι × ι) : ℝ) *
              (ε / Real.sqrt ((Fintype.card (ι × ι) : ℝ) + 1)) ^ 2 := by
          calc ∑ p : ι × ι, dist (C i ω p.1 p.2) (M p.1 p.2) ^ 2
              ≤ ∑ _ : ι × ι, (ε / Real.sqrt ((Fintype.card (ι × ι) : ℝ) + 1)) ^ 2 := by
                refine Finset.sum_le_sum fun p _ ↦ ?_
                have hp : dist (C i ω p.1 p.2) (M p.1 p.2) ≤
                    ε / Real.sqrt ((Fintype.card (ι × ι) : ℝ) + 1) := by
                  simpa only [Real.dist_eq] using hlt p
                exact pow_le_pow_left₀ dist_nonneg hp 2
            _ = (Fintype.card (ι × ι) : ℝ) *
                  (ε / Real.sqrt ((Fintype.card (ι × ι) : ℝ) + 1)) ^ 2 := by
                simp [nsmul_eq_mul]
        have hstrict : (Fintype.card (ι × ι) : ℝ) *
            (ε / Real.sqrt ((Fintype.card (ι × ι) : ℝ) + 1)) ^ 2 < ε ^ 2 := by
          rw [div_pow, Real.sq_sqrt hN_pos.le, mul_div_assoc', div_lt_iff₀ hN_pos]
          nlinarith [sq_pos_of_pos hε]
        exact hsum.trans_lt hstrict
      have hlt_dist : dist (φ (C i ω)) (φ M) < ε := by
        nlinarith [dist_nonneg (x := φ (C i ω)) (y := φ M)]
      exact not_lt_of_gt hlt_dist hω
    have hsum_lim : Tendsto (fun i ↦ ∑ p : ι × ι,
        P i {ω | ε / Real.sqrt ((Fintype.card (ι × ι) : ℝ) + 1) < |C i ω p.1 p.2 - M p.1 p.2|})
        l (𝓝 0) := by
      simpa only [Finset.sum_const, nsmul_zero] using
        tendsto_finsetSum (Finset.univ : Finset (ι × ι)) fun p _ ↦ hC p.1 p.2 _ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim (fun _ ↦ bot_le)
      fun i ↦ (measure_mono (hsub i)).trans ?_
    simpa only [tsum_fintype] using measure_iUnion_le (μ := P i)
      (fun p : ι × ι ↦ {ω : Ω i | ε / Real.sqrt ((Fintype.card (ι × ι) : ℝ) + 1) <
        |C i ω p.1 p.2 - M p.1 p.2|})
  intro r c ε hε
  let g : EuclideanSpace ℝ (ι × ι) → ℝ := fun v ↦ (ψ v)⁻¹ r c
  have hg_cont : ContinuousAt g (φ M) := by
    have hψφ : ψ (φ M) = M := by ext a b; rfl
    have helem : ContinuousAt (fun A : Matrix ι ι ℝ ↦ A r c) M⁻¹ :=
      (Continuous.matrix_elem continuous_id r c).continuousAt
    have hinv' : ContinuousAt (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) (ψ (φ M)) := by
      rwa [hψφ]
    have helem' : ContinuousAt (fun A : Matrix ι ι ℝ ↦ A r c) (ψ (φ M))⁻¹ := by
      rwa [hψφ]
    exact (helem'.comp hinv').comp hψ_cont.continuousAt
  simpa only [g, Real.dist_eq, show ∀ A : Matrix ι ι ℝ, ψ (φ A) = A from fun _ ↦ by ext _ _; rfl]
    using tendsto_prob_continuousAt hφC hg_cont ε hε

end MultivariateAsymptoticHelpers

/-! ### Part 2: Sample OLS on i.i.d. Sequences & White's Sandwich Asymptotics -/

section SampleOLSDefs

variable {Ω ι : Type*}

/-- Empirical `n × ι` design matrix assembling observations `U 0 ω, ..., U (n - 1) ω` as rows. -/
def sampleDesignMatrix (U : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) : Matrix (Fin n) ι ℝ :=
  Matrix.of fun i j ↦ U i.1 ω j

theorem sampleDesignMatrix_def (U : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    sampleDesignMatrix U n ω = Matrix.of fun i j ↦ U i.1 ω j := rfl

@[simp, grind =]
theorem sampleDesignMatrix_apply (U : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω)
    (i : Fin n) (j : ι) :
    sampleDesignMatrix U n ω i j = U i.1 ω j := rfl

/-- Sample average Gram matrix $n^{-1} \sum_{k=0}^{n-1} U_k(\omega) U_k(\omega)^{\mathsf{T}}$. -/
def sampleGramAvg (U : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) : Matrix ι ι ℝ :=
  (n : ℝ)⁻¹ • gramMatrix (sampleDesignMatrix U n ω)

theorem sampleGramAvg_def (U : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    sampleGramAvg U n ω = (n : ℝ)⁻¹ • gramMatrix (sampleDesignMatrix U n ω) := rfl

@[simp, grind =]
theorem sampleGramAvg_apply (U : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) (j k : ι) :
    sampleGramAvg U n ω j k = (n : ℝ)⁻¹ * ∑ i : Fin n, U i.1 ω j * U i.1 ω k := by
  simp [sampleGramAvg_def, gramMatrix_apply]

theorem sampleGramAvg_eq_inv_mul_sum (U : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) (j k : ι) :
    sampleGramAvg U n ω j k = (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, U m ω j * U m ω k := by
  rw [sampleGramAvg_apply]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun m ↦ U m ω j * U m ω k) n

/-- Sample average cross-moment vector $n^{-1} \sum_{k=0}^{n-1} U_k(\omega) W_k(\omega)$ in
`EuclideanSpace ℝ ι`. -/
def sampleCrossAvg (U : ℕ → Ω → EuclideanSpace ℝ ι) (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 ((n : ℝ)⁻¹ • ((sampleDesignMatrix U n ω)ᵀ *ᵥ fun i : Fin n ↦ W i.1 ω))

theorem sampleCrossAvg_def (U : ℕ → Ω → EuclideanSpace ℝ ι) (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleCrossAvg U W n ω =
      WithLp.toLp 2 ((n : ℝ)⁻¹ • ((sampleDesignMatrix U n ω)ᵀ *ᵥ fun i : Fin n ↦ W i.1 ω)) := rfl

@[simp, grind =]
theorem sampleCrossAvg_apply (U : ℕ → Ω → EuclideanSpace ℝ ι) (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (j : ι) :
    sampleCrossAvg U W n ω j = (n : ℝ)⁻¹ * ∑ i : Fin n, U i.1 ω j * W i.1 ω := by
  simp [sampleCrossAvg_def, Matrix.mulVec, dotProduct]

theorem sampleCrossAvg_eq_inv_mul_sum (U : ℕ → Ω → EuclideanSpace ℝ ι) (W : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (j : ι) :
    sampleCrossAvg U W n ω j = (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, U m ω j * W m ω := by
  rw [sampleCrossAvg_apply]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun m ↦ U m ω j * W m ω) n

/-- Sample multivariate OLS estimator on the first `n` observations `(U_k(ω), W_k(ω))`, wrapped in
`EuclideanSpace ℝ ι`. -/
def sampleOlsEstimate [Fintype ι] [DecidableEq ι] (U : ℕ → Ω → EuclideanSpace ℝ ι)
    (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (multipleOlsEstimate (sampleDesignMatrix U n ω) (fun i : Fin n ↦ W i.1 ω))

theorem sampleOlsEstimate_def [Fintype ι] [DecidableEq ι] (U : ℕ → Ω → EuclideanSpace ℝ ι)
    (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleOlsEstimate U W n ω =
      WithLp.toLp 2
        (multipleOlsEstimate (sampleDesignMatrix U n ω) (fun i : Fin n ↦ W i.1 ω)) := rfl

@[simp, grind =]
theorem sampleOlsEstimate_apply [Fintype ι] [DecidableEq ι] (U : ℕ → Ω → EuclideanSpace ℝ ι)
    (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (j : ι) :
    sampleOlsEstimate U W n ω j =
      multipleOlsEstimate (sampleDesignMatrix U n ω) (fun i : Fin n ↦ W i.1 ω) j := rfl

end SampleOLSDefs

section SampleOLSAlgebraAndMeasurability

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isUnit_det_gramMatrix_of_sampleGramAvg {U : ℕ → Ω → EuclideanSpace ℝ ι}
    {n : ℕ} {ω : Ω} (hn : 0 < n) (hunit : IsUnit (sampleGramAvg U n ω).det) :
    IsUnit (gramMatrix (sampleDesignMatrix U n ω)).det := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hgram : gramMatrix (sampleDesignMatrix U n ω) = (n : ℝ) • sampleGramAvg U n ω := by
    rw [sampleGramAvg_def, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
  rw [hgram, Matrix.det_smul, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ hn_ne) (isUnit_iff_ne_zero.mp hunit)

private lemma sampleGramAvg_mulVec_sampleOlsEstimate {U : ℕ → Ω → EuclideanSpace ℝ ι}
    {W : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} (hn : 0 < n) (hunit : IsUnit (sampleGramAvg U n ω).det) :
    sampleGramAvg U n ω *ᵥ (sampleOlsEstimate U W n ω).ofLp = (sampleCrossAvg U W n ω).ofLp := by
  have hgram_unit := isUnit_det_gramMatrix_of_sampleGramAvg hn hunit
  have hnorm := gramMatrix_mulVec_multipleOlsEstimate hgram_unit (fun i : Fin n ↦ W i.1 ω)
  rw [sampleGramAvg_def, Matrix.smul_mulVec, sampleOlsEstimate_def, WithLp.ofLp_toLp, hnorm,
    sampleCrossAvg_def, WithLp.ofLp_toLp]

private lemma sampleOlsEstimate_eq_inv_mulVec_sampleCrossAvg {U : ℕ → Ω → EuclideanSpace ℝ ι}
    {W : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} (hn : 0 < n) (hunit : IsUnit (sampleGramAvg U n ω).det) :
    sampleOlsEstimate U W n ω =
      WithLp.toLp 2 ((sampleGramAvg U n ω)⁻¹ *ᵥ (sampleCrossAvg U W n ω).ofLp) := by
  have hnorm := sampleGramAvg_mulVec_sampleOlsEstimate (U := U) (W := W) hn hunit
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_toLp, ← hnorm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
    Matrix.one_mulVec]

private lemma sampleGramAvg_toEuclideanLin_sampleOlsEstimate_sub {U : ℕ → Ω → EuclideanSpace ℝ ι}
    {W : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} (hn : 0 < n) (hunit : IsUnit (sampleGramAvg U n ω).det)
    (θ₀ : EuclideanSpace ℝ ι) :
    (sampleGramAvg U n ω).toEuclideanLin (sampleOlsEstimate U W n ω - θ₀) =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (W k ω - ⟪U k ω, θ₀⟫) • U k ω := by
  have hnorm := sampleGramAvg_mulVec_sampleOlsEstimate (U := U) (W := W) hn hunit
  ext j
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_sub, Matrix.mulVec_sub, hnorm,
    Pi.sub_apply, sampleCrossAvg_eq_inv_mul_sum, PiLp.smul_apply, smul_eq_mul]
  rw [Matrix.mulVec, dotProduct]
  change (n : ℝ)⁻¹ * ∑ x ∈ Finset.range n, U x ω j * W x ω -
      ∑ i : ι, sampleGramAvg U n ω j i * θ₀ i =
    (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, (W k ω - ⟪U k ω, θ₀⟫) • U k ω) j
  have hsum_apply :
      (∑ k ∈ Finset.range n, (W k ω - ⟪U k ω, θ₀⟫) • U k ω) j =
        ∑ k ∈ Finset.range n, (W k ω - ⟪U k ω, θ₀⟫) * U k ω j := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have h2 : (∑ l : ι, sampleGramAvg U n ω j l * θ₀ l) =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, U k ω j * ⟪U k ω, θ₀⟫ := by
    have h2' : (∑ l : ι, sampleGramAvg U n ω j l * θ₀ l) =
        ∑ l : ι, (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (U k ω j * U k ω l) * θ₀ l :=
      Finset.sum_congr rfl fun l _ ↦ by
        rw [sampleGramAvg_eq_inv_mul_sum, mul_assoc, Finset.sum_mul]
    rw [h2', ← Finset.mul_sum, Finset.sum_comm]
    refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hinner : U k ω j * ⟪U k ω, θ₀⟫ = ∑ l : ι, U k ω j * U k ω l * θ₀ l := by
      rw [inner_eq_dotProduct_ofLp, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    exact hinner.symm
  rw [hsum_apply, h2, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  ring

section Measurability

variable [MeasurableSpace Ω] {P : Measure Ω}

private lemma aemeasurable_sampleDesignMatrix {Ω' ι' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [Finite ι'] {U : ℕ → Ω' → EuclideanSpace ℝ ι'}
    (hU : ∀ k, AEMeasurable (U k) P') (n : ℕ) :
    AEMeasurable (sampleDesignMatrix U n) P' := by
  have _ : Countable ι' := Finite.to_countable
  change AEMeasurable (fun ω (i : Fin n) (j : ι') ↦ U i.1 ω j) P'
  rw [aemeasurable_pi_iff]
  intro i
  rw [aemeasurable_pi_iff]
  intro j
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp_aemeasurable (hU i.1)

private lemma aemeasurable_gramMatrix_sampleDesignMatrix {Ω' ι' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [Finite ι'] {U : ℕ → Ω' → EuclideanSpace ℝ ι'}
    (hU : ∀ k, AEMeasurable (U k) P') (n : ℕ) :
    AEMeasurable (fun ω ↦ gramMatrix (sampleDesignMatrix U n ω)) P' := by
  have hX := aemeasurable_sampleDesignMatrix hU n
  have hmul : Measurable (fun q : Matrix ι' (Fin n) ℝ × Matrix (Fin n) ι' ℝ ↦ q.1 * q.2) :=
    TauCeti.measurable_matrix_mul
  have _ : Countable ι' := Finite.to_countable
  have htr : AEMeasurable (fun ω ↦ (sampleDesignMatrix U n ω)ᵀ) P' := by
    change AEMeasurable (fun ω (j : ι') (i : Fin n) ↦ sampleDesignMatrix U n ω i j) P'
    rw [aemeasurable_pi_iff]
    intro j
    rw [aemeasurable_pi_iff]
    intro i
    exact (Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable hX
  exact hmul.comp_aemeasurable (htr.prodMk hX)

private lemma aemeasurable_sampleGramAvg {Ω' ι' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [Finite ι'] {U : ℕ → Ω' → EuclideanSpace ℝ ι'}
    (hU : ∀ k, AEMeasurable (U k) P') (n : ℕ) :
    AEMeasurable (sampleGramAvg U n) P' :=
  (continuous_const_smul (n : ℝ)⁻¹).measurable.comp_aemeasurable
    (aemeasurable_gramMatrix_sampleDesignMatrix hU n)

private lemma aemeasurable_sampleOlsEstimate {U : ℕ → Ω → EuclideanSpace ℝ ι} {W : ℕ → Ω → ℝ}
    (hU : ∀ k, AEMeasurable (U k) P) (hW : ∀ k, AEMeasurable (W k) P) (n : ℕ) :
    AEMeasurable (sampleOlsEstimate U W n) P := by
  have _ : Countable ι := Finite.to_countable
  have hgram := aemeasurable_gramMatrix_sampleDesignMatrix hU n
  have hinv : AEMeasurable (fun ω ↦ (gramMatrix (sampleDesignMatrix U n ω))⁻¹) P :=
    TauCeti.measurable_matrix_inv.comp_aemeasurable hgram
  have hxy : AEMeasurable (fun ω ↦ (sampleDesignMatrix U n ω)ᵀ *ᵥ fun i : Fin n ↦ W i.1 ω) P := by
    rw [aemeasurable_pi_iff]
    intro j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp_aemeasurable (hU i.1)).mul
        (hW i.1)
  have hmul : AEMeasurable
      (fun ω ↦ multipleOlsEstimate (sampleDesignMatrix U n ω) (fun i : Fin n ↦ W i.1 ω)) P := by
    rw [aemeasurable_pi_iff]
    intro j
    simp only [multipleOlsEstimate_apply, Matrix.mulVec, dotProduct]
    exact Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
      ((Matrix.measurable_apply (i := j) (j := k)).comp_aemeasurable hinv).mul
        ((measurable_pi_apply k).comp_aemeasurable hxy)
  exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp_aemeasurable hmul

end Measurability

end SampleOLSAlgebraAndMeasurability

section SampleOLSAsymptotics

private lemma iIndepFun_fst {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → EuclideanSpace ℝ ι} {W : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun k ω ↦ (U k ω, W k ω)) P) :
    iIndepFun U P :=
  hindep.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)

private lemma identDistrib_fst {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → EuclideanSpace ℝ ι} {W : ℕ → Ω → ℝ}
    (hident : ∀ k, IdentDistrib (fun ω ↦ (U k ω, W k ω)) (fun ω ↦ (U 0 ω, W 0 ω)) P P)
    (k : ℕ) :
    IdentDistrib (U k) (U 0) P P :=
  (hident k).comp measurable_fst

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]

/-- **Strong law for the empirical Gram matrix**: for i.i.d. square-integrable regressors `U k`,
`sampleGramAvg U n ω → secondMomentMatrix P (U 0)` almost surely. -/
theorem ae_tendsto_sampleGramAvg {U : ℕ → Ω → EuclideanSpace ℝ ι}
    (hindep : iIndepFun U P) (hident : ∀ k, IdentDistrib (U k) (U 0) P P)
    (hU_lp : MemLp (U 0) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ sampleGramAvg U n ω) atTop (𝓝 (secondMomentMatrix P (U 0))) := by
  have hsl (j l : ι) : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ sampleGramAvg U n ω j l) atTop (𝓝 (secondMomentMatrix P (U 0) j l)) := by
    let Y : ℕ → Ω → ℝ := fun k ω ↦ U k ω j * U k ω l
    have hproj (a : ι) : Measurable (fun v : EuclideanSpace ℝ ι ↦ v a) :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable
    have hY_meas : Measurable (fun v : EuclideanSpace ℝ ι ↦ v j * v l) :=
      (hproj j).mul (hproj l)
    have hY_indep : Pairwise (fun i₁ i₂ ↦ Y i₁ ⟂ᵢ[P] Y i₂) := fun _ _ hij ↦
      (hindep.comp (fun _ v ↦ v j * v l) (fun _ ↦ hY_meas)).indepFun hij
    have hY_ident (k : ℕ) : IdentDistrib (Y k) (Y 0) P P := (hident k).comp hY_meas
    have hY_int : Integrable (Y 0) P := integrable_coord_mul_coord hU_lp j l
    have hsl_raw := strong_law_ae Y hY_int hY_indep hY_ident
    filter_upwards [hsl_raw] with ω hω
    simpa only [Y, sampleGramAvg_eq_inv_mul_sum, smul_eq_mul, secondMomentMatrix_apply] using hω
  have hsl_all : ∀ᵐ ω ∂P, ∀ p : ι × ι,
      Tendsto (fun n ↦ sampleGramAvg U n ω p.1 p.2) atTop
        (𝓝 (secondMomentMatrix P (U 0) p.1 p.2)) :=
    ae_all_iff.mpr fun p ↦ hsl p.1 p.2
  filter_upwards [hsl_all] with ω hω
  have hcont : Continuous (Matrix.of : (ι → ι → ℝ) → Matrix ι ι ℝ) :=
    continuous_matrixOf.mpr continuous_id
  exact hcont.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun l ↦ hω (j, l))

/-- **Strong law for the empirical cross-moment vector**: for i.i.d. square-integrable pairs
`(U k, W k)`, `sampleCrossAvg U W n ω → popCrossMomentVec P (U 0) (W 0)` almost surely. -/
theorem ae_tendsto_sampleCrossAvg {U : ℕ → Ω → EuclideanSpace ℝ ι} {W : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun k ω ↦ (U k ω, W k ω)) P)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (U k ω, W k ω)) (fun ω ↦ (U 0 ω, W 0 ω)) P P)
    (hU_lp : MemLp (U 0) 2 P) (hW_lp : MemLp (W 0) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ sampleCrossAvg U W n ω) atTop
      (𝓝 (popCrossMomentVec P (U 0) (W 0))) := by
  have hsl (j : ι) : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ sampleCrossAvg U W n ω j) atTop
        (𝓝 (popCrossMomentVec P (U 0) (W 0) j)) := by
    let Y : ℕ → Ω → ℝ := fun k ω ↦ U k ω j * W k ω
    have hY_meas : Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦ p.1 j * p.2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp measurable_fst).mul
        measurable_snd
    have hY_indep : Pairwise (fun i₁ i₂ ↦ Y i₁ ⟂ᵢ[P] Y i₂) := fun _ _ hij ↦
      (hindep.comp (fun _ p ↦ p.1 j * p.2) (fun _ ↦ hY_meas)).indepFun hij
    have hY_ident (k : ℕ) : IdentDistrib (Y k) (Y 0) P P := (hident k).comp hY_meas
    have hY_int : Integrable (Y 0) P := integrable_coord_mul_scalar hU_lp hW_lp j
    have hsl_raw := strong_law_ae Y hY_int hY_indep hY_ident
    filter_upwards [hsl_raw] with ω hω
    simpa only [Y, sampleCrossAvg_eq_inv_mul_sum, smul_eq_mul, popCrossMomentVec_apply] using hω
  filter_upwards [ae_all_iff.mpr hsl] with ω hω
  have hpi : Tendsto (fun n ↦ (sampleCrossAvg U W n ω).ofLp) atTop
      (𝓝 (popCrossMomentVec P (U 0) (W 0)).ofLp) := tendsto_pi_nhds.mpr hω
  exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).continuousAt.tendsto.comp hpi

section OLSAsymptoticsDecidable

variable [DecidableEq ι]

/-- **Strong consistency of sample OLS**: for i.i.d. square-integrable pairs `(U k, W k)` with
positive-definite population second-moment matrix `secondMomentMatrix P (U 0)`,
`sampleOlsEstimate U W n ω → bestLinearPredictor P (U 0) (W 0)` almost surely. -/
theorem ae_tendsto_sampleOlsEstimate {U : ℕ → Ω → EuclideanSpace ℝ ι} {W : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun k ω ↦ (U k ω, W k ω)) P)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (U k ω, W k ω)) (fun ω ↦ (U 0 ω, W 0 ω)) P P)
    (hU_lp : MemLp (U 0) 2 P) (hW_lp : MemLp (W 0) 2 P)
    (hQ : (secondMomentMatrix P (U 0)).PosDef) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ sampleOlsEstimate U W n ω) atTop
      (𝓝 (bestLinearPredictor P (U 0) (W 0))) := by
  have hgram_ae := ae_tendsto_sampleGramAvg (iIndepFun_fst hindep) (identDistrib_fst hident) hU_lp
  have hcross_ae := ae_tendsto_sampleCrossAvg hindep hident hU_lp hW_lp
  let mult : Matrix ι ι ℝ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun p ↦
    WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp)
  have hmult_cont : Continuous mult := by
    refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
    exact ((Continuous.matrix_elem continuous_fst j k)).mul
      ((continuous_apply k).comp ((PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).comp continuous_snd))
  filter_upwards [hgram_ae, hcross_ae] with ω hgram hcross
  have hinv : Tendsto (fun n ↦ (sampleGramAvg U n ω)⁻¹) atTop
      (𝓝 (secondMomentMatrix P (U 0))⁻¹) := hQ.tendsto_inv hgram
  have hprod : Tendsto (fun n ↦ mult ((sampleGramAvg U n ω)⁻¹, sampleCrossAvg U W n ω)) atTop
      (𝓝 (bestLinearPredictor P (U 0) (W 0))) :=
    (hmult_cont.continuousAt.tendsto.comp (hinv.prodMk_nhds hcross))
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hQ.eventually_isUnit hgram] with n hn hunit
  have hdet : IsUnit (sampleGramAvg U n ω).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  exact (sampleOlsEstimate_eq_inv_mulVec_sampleCrossAvg (U := U) (W := W) hn hdet).symm

variable [IsProbabilityMeasure P]

/-- **Bahadur asymptotic linearity of sample OLS**: for i.i.d. square-integrable pairs `(U k, W k)`
with positive-definite `Q = secondMomentMatrix P (U 0)` and `MemLp (r 0 • U 0) 2 P`,
`√n • (sampleOlsEstimate U W n - θ₀) - Q⁻¹.toEuclideanLin ((√n)⁻¹ • ∑ k < n, r k • U k) →ᵖ 0`. -/
theorem tendsto_prob_bahadur_sampleOlsEstimate {U : ℕ → Ω → EuclideanSpace ℝ ι} {W : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun k ω ↦ (U k ω, W k ω)) P)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (U k ω, W k ω)) (fun ω ↦ (U 0 ω, W 0 ω)) P P)
    (hU_lp : MemLp (U 0) 2 P) (hW_lp : MemLp (W 0) 2 P)
    (hQ : (secondMomentMatrix P (U 0)).PosDef)
    (hr_lp : MemLp (fun ω ↦ bestLinearResidual P (U 0) (W 0) ω • U 0 ω) 2 P) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun (n : ℕ) ↦ P {ω | ε < ‖√(n : ℝ) •
        (sampleOlsEstimate U W n ω - bestLinearPredictor P (U 0) (W 0)) -
        (secondMomentMatrix P (U 0))⁻¹.toEuclideanLin
          ((√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n,
            (W k ω - ⟪U k ω, bestLinearPredictor P (U 0) (W 0)⟫) • U k ω)‖})
        atTop (𝓝 0) := by
  set θ₀ := bestLinearPredictor P (U 0) (W 0)
  set Q := secondMomentMatrix P (U 0)
  let r : ℕ → Ω → ℝ := fun k ω ↦ W k ω - ⟪U k ω, θ₀⟫
  let Zk : ℕ → Ω → EuclideanSpace ℝ ι := fun k ω ↦ r k ω • U k ω
  let Sn : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, Zk k ω
  let Vn : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦ √(n : ℝ) • (sampleOlsEstimate U W n ω - θ₀)
  let Cin : ℕ → Ω → Matrix ι ι ℝ := fun n ω ↦ (sampleGramAvg U n ω)⁻¹
  have hscore_meas : Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦ (p.2 - ⟪p.1, θ₀⟫) • p.1) :=
    (measurable_snd.sub ((continuous_id.inner continuous_const).measurable.comp
      measurable_fst)).smul measurable_fst
  have hZ_indep : iIndepFun Zk P :=
    hindep.comp (fun _ p ↦ (p.2 - ⟪p.1, θ₀⟫) • p.1) (fun _ ↦ hscore_meas)
  have hZ_ident (k : ℕ) : IdentDistrib (Zk k) (Zk 0) P P := (hident k).comp hscore_meas
  have hZ_mean : ∫ ω, Zk 0 ω ∂P = 0 := integral_bestLinearResidual_smul_eq_zero hU_lp hW_lp hQ
  have hSn_clt : TendstoInDistribution Sn atTop
      (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ ↦ P)
      (multivariateGaussian 0 (TauCeti.covMatrix (P.map (Zk 0)))) := by
    have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      hZ_indep hZ_ident hr_lp
      (HasLaw.id (μ := multivariateGaussian 0 (TauCeti.covMatrix (P.map (Zk 0)))))
    simpa only [Sn, hZ_mean, smul_zero, sub_zero] using hclt
  have hgram_ae := ae_tendsto_sampleGramAvg (iIndepFun_fst hindep) (identDistrib_fst hident) hU_lp
  have hU_aem (k : ℕ) : AEMeasurable (U k) P :=
    measurable_fst.comp_aemeasurable (hident k).aemeasurable_fst
  have hW_aem (k : ℕ) : AEMeasurable (W k) P :=
    measurable_snd.comp_aemeasurable (hident k).aemeasurable_fst
  have hgram_aem (n : ℕ) : AEMeasurable (sampleGramAvg U n) P :=
    aemeasurable_sampleGramAvg hU_aem n
  have hCin_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Cin n ω) atTop (𝓝 Q⁻¹) := by
    filter_upwards [hgram_ae] with ω hω
    exact hQ.tendsto_inv hω
  have hCin_prob : ∀ a b : ι, ∀ ε' : ℝ, 0 < ε' →
      Tendsto (fun n ↦ P {ω | ε' < |Cin n ω a b - Q⁻¹ a b|}) atTop (𝓝 0) := by
    intro a b ε' hε'
    have hCin_aem (n : ℕ) : AEMeasurable (fun ω ↦ Cin n ω a b) P :=
      (Matrix.measurable_apply (i := a) (j := b)).comp_aemeasurable
        (TauCeti.measurable_matrix_inv.comp_aemeasurable (hgram_aem n))
    have hCin_ae_ab : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Cin n ω a b) atTop (𝓝 (Q⁻¹ a b)) :=
      hCin_ae.mono fun ω hω ↦
        (Continuous.matrix_elem continuous_id a b).continuousAt.tendsto.comp hω
    exact tendsto_prob_lt_iff_le.mpr
      (fun δ hδ ↦ tendsto_measure_zero_iff_tendsto_measureReal_zero.mpr <| by
        have h := tendsto_measureReal_dist_ge_of_tendsto_ae hCin_aem hCin_ae_ab hδ
        simpa only [Real.dist_eq] using h) ε' hε'
  have hlin_prob := tendsto_prob_toEuclideanLin_sub_zero hCin_prob hSn_clt
  have hVn_eq_ae : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      Vn n ω = (Cin n ω).toEuclideanLin (Sn n ω) := by
    filter_upwards [hgram_ae] with ω hω
    filter_upwards [eventually_ge_atTop 1, hQ.eventually_isUnit hω] with n hn hunit
    have hdet : IsUnit (sampleGramAvg U n ω).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have heq := sampleGramAvg_toEuclideanLin_sampleOlsEstimate_sub (W := W) hn hdet θ₀
    have hscale : √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Zk k ω) = Sn n ω := by
      dsimp [Sn]
      rw [smul_smul]
      congr 1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
      field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      linarith [hsq]
    have hlin_eq : (sampleGramAvg U n ω).toEuclideanLin (Vn n ω) = Sn n ω := by
      dsimp [Vn]
      rw [map_smul, heq, hscale]
    apply WithLp.ofLp_injective 2
    dsimp [Cin]
    have hlin' : ((sampleGramAvg U n ω).toEuclideanLin (Vn n ω)).ofLp = (Sn n ω).ofLp :=
      congrArg WithLp.ofLp hlin_eq
    change (Vn n ω).ofLp = (sampleGramAvg U n ω)⁻¹ *ᵥ (Sn n ω).ofLp
    rw [← hlin', Matrix.ofLp_toLpLin]
    change (Vn n ω).ofLp = (sampleGramAvg U n ω)⁻¹ *ᵥ (sampleGramAvg U n ω *ᵥ (Vn n ω).ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hVn_aem (n : ℕ) : AEMeasurable (Vn n) P :=
    (measurable_const_smul √(n : ℝ)).comp_aemeasurable
      ((aemeasurable_sampleOlsEstimate hU_aem hW_aem n).sub_const θ₀)
  have hSn_aem (n : ℕ) : AEMeasurable (Sn n) P :=
    (measurable_const_smul (√(n : ℝ))⁻¹).comp_aemeasurable
      (Finset.aemeasurable_fun_sum _ fun k _ ↦
        hscore_meas.comp_aemeasurable (hident k).aemeasurable_fst)
  have hCinSn_aem (n : ℕ) : AEMeasurable (fun ω ↦ (Cin n ω).toEuclideanLin (Sn n ω)) P := by
    have _ : Countable ι := Finite.to_countable
    have hCin_aem' : AEMeasurable (Cin n) P :=
      TauCeti.measurable_matrix_inv.comp_aemeasurable (hgram_aem n)
    refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp_aemeasurable ?_
    change AEMeasurable (fun ω j ↦ ((Cin n ω) *ᵥ (Sn n ω).ofLp) j) P
    rw [aemeasurable_pi_iff]
    intro j
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
      ((Matrix.measurable_apply (i := j) (j := k)).comp_aemeasurable hCin_aem').mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp_aemeasurable (hSn_aem n))
  have hne_prob : Tendsto (fun n ↦ P {ω | Vn n ω ≠ (Cin n ω).toEuclideanLin (Sn n ω)})
      atTop (𝓝 0) :=
    tendsto_measure_zero_iff_tendsto_measureReal_zero.mpr
      (tendsto_measureReal_ne_of_ae_eventually_eq hVn_aem hCinSn_aem hVn_eq_ae)
  intro ε hε
  have hsum_prob : Tendsto (fun n ↦
      P {ω | Vn n ω ≠ (Cin n ω).toEuclideanLin (Sn n ω)} +
        P {ω | ε < ‖(Cin n ω).toEuclideanLin (Sn n ω) - Q⁻¹.toEuclideanLin (Sn n ω)‖})
      atTop (𝓝 0) := by
    simpa only [add_zero] using hne_prob.add (hlin_prob ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_prob (fun _ ↦ bot_le)
    fun n ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  by_cases heq : Vn n ω = (Cin n ω).toEuclideanLin (Sn n ω)
  · right; rwa [← heq]
  · left; exact heq

/-- **White's (1980) heteroskedasticity-consistent sandwich CLT**: for i.i.d. square-integrable
pairs `(U k, W k)` with positive-definite `Q = secondMomentMatrix P (U 0)` and
`MemLp (r 0 • U 0) 2 P`,
`√n • (sampleOlsEstimate U W n - θ₀) →ᵈ multivariateGaussian 0 (Q⁻¹ * S * Q⁻¹)`, where
`S = secondMomentMatrix P (fun ω ↦ r 0 ω • U 0 ω)` and `r 0 = bestLinearResidual P (U 0) (W 0)`. -/
theorem tendstoInDistribution_sampleOlsEstimate_multivariateGaussian
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {U : ℕ → Ω → EuclideanSpace ℝ ι} {W : ℕ → Ω → ℝ} {Z : Ω' → EuclideanSpace ℝ ι}
    (hindep : iIndepFun (fun k ω ↦ (U k ω, W k ω)) P)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (U k ω, W k ω)) (fun ω ↦ (U 0 ω, W 0 ω)) P P)
    (hU_lp : MemLp (U 0) 2 P) (hW_lp : MemLp (W 0) 2 P)
    (hQ : (secondMomentMatrix P (U 0)).PosDef)
    (hr_lp : MemLp (fun ω ↦ bestLinearResidual P (U 0) (W 0) ω • U 0 ω) 2 P)
    (hZ : HasLaw Z (multivariateGaussian 0
      ((secondMomentMatrix P (U 0))⁻¹ *
        secondMomentMatrix P (fun ω ↦ bestLinearResidual P (U 0) (W 0) ω • U 0 ω) *
        (secondMomentMatrix P (U 0))⁻¹)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (sampleOlsEstimate U W n ω - bestLinearPredictor P (U 0) (W 0)))
      atTop Z (fun _ ↦ P) P' := by
  set θ₀ := bestLinearPredictor P (U 0) (W 0)
  set Q := secondMomentMatrix P (U 0)
  let r : ℕ → Ω → ℝ := fun k ω ↦ W k ω - ⟪U k ω, θ₀⟫
  let Zk : ℕ → Ω → EuclideanSpace ℝ ι := fun k ω ↦ r k ω • U k ω
  let Sn : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, Zk k ω
  let Vn : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦ √(n : ℝ) • (sampleOlsEstimate U W n ω - θ₀)
  have hscore_meas : Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦ (p.2 - ⟪p.1, θ₀⟫) • p.1) :=
    (measurable_snd.sub ((continuous_id.inner continuous_const).measurable.comp
      measurable_fst)).smul measurable_fst
  have hZ_indep : iIndepFun Zk P :=
    hindep.comp (fun _ p ↦ (p.2 - ⟪p.1, θ₀⟫) • p.1) (fun _ ↦ hscore_meas)
  have hZ_ident (k : ℕ) : IdentDistrib (Zk k) (Zk 0) P P := (hident k).comp hscore_meas
  have hZ_mean : ∫ ω, Zk 0 ω ∂P = 0 := integral_bestLinearResidual_smul_eq_zero hU_lp hW_lp hQ
  have hcov_eq : TauCeti.covMatrix (P.map (Zk 0)) = secondMomentMatrix P (Zk 0) := by
    have hst := secondMomentMatrix_eq_covMatrix_add_outer (μ := P) hr_lp
    have hmean_map : (∫ ω, bestLinearResidual P (U 0) (W 0) ω • U 0 ω ∂P).ofLp = 0 := by
      change (∫ ω, Zk 0 ω ∂P).ofLp = 0
      rw [hZ_mean]
      rfl
    rw [hmean_map, Matrix.zero_vecMulVec, add_zero] at hst
    exact hst.symm
  have hS_psd : (secondMomentMatrix P (Zk 0)).PosSemidef := posSemidef_secondMomentMatrix hr_lp
  have hSn_clt : TendstoInDistribution Sn atTop
      (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ ↦ P)
      (multivariateGaussian 0 (secondMomentMatrix P (Zk 0))) := by
    have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      hZ_indep hZ_ident hr_lp
      (HasLaw.id (μ := multivariateGaussian 0 (TauCeti.covMatrix (P.map (Zk 0)))))
    rw [hcov_eq] at hclt
    simpa only [Sn, hZ_mean, smul_zero, sub_zero] using hclt
  have hQ_inv_symm : (Q⁻¹)ᵀ = Q⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.inv.isHermitian.eq
  have hQ_clt : TendstoInDistribution (fun n ω ↦ Q⁻¹.toEuclideanLin (Sn n ω)) atTop Z
      (fun _ ↦ P) P' :=
    tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
      hS_psd hSn_clt HasLaw.id (A := fun _ _ ↦ Q⁻¹) (fun _ ↦ aemeasurable_const)
      (ae_of_all _ fun _ ↦ tendsto_const_nhds) (by
        have hZ' : HasLaw Z (multivariateGaussian 0 (Q⁻¹ * secondMomentMatrix P (Zk 0) * Q⁻¹)) P' :=
          hZ
        change HasLaw Z (multivariateGaussian 0 (Q⁻¹ * secondMomentMatrix P (Zk 0) * Q⁻¹ᵀ)) P'
        simpa only [hQ_inv_symm] using hZ')
  have hU_aem (k : ℕ) : AEMeasurable (U k) P :=
    measurable_fst.comp_aemeasurable (hident k).aemeasurable_fst
  have hW_aem (k : ℕ) : AEMeasurable (W k) P :=
    measurable_snd.comp_aemeasurable (hident k).aemeasurable_fst
  have hVn_aem (n : ℕ) : AEMeasurable (Vn n) P :=
    (measurable_const_smul √(n : ℝ)).comp_aemeasurable
      ((aemeasurable_sampleOlsEstimate hU_aem hW_aem n).sub_const θ₀)
  have hbahadur := tendsto_prob_bahadur_sampleOlsEstimate hindep hident hU_lp hW_lp hQ hr_lp
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hQ_clt hVn_aem fun ε hε ↦ ?_
  have hreal := tendsto_measure_zero_iff_tendsto_measureReal_zero.mp
    ((tendsto_prob_lt_iff_le.mp hbahadur) ε hε)
  simpa only [dist_eq_norm] using hreal

end OLSAsymptoticsDecidable

end SampleOLSAsymptotics

/-! ### Part 4: Concrete Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section WhiteSandwichWitness

private def uniformFinFour : Measure (Fin 4) :=
  Measure.sum fun a : Fin 4 ↦ (4⁻¹ : ℝ≥0∞) • Measure.dirac a

private instance isProbabilityMeasure_uniformFinFour :
    IsProbabilityMeasure uniformFinFour where
  measure_univ := by
    rw [uniformFinFour, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by positivity) ENNReal.ofNat_ne_top

private lemma integral_uniformFinFour (f : Fin 4 → ℝ) :
    ∫ a, f a ∂uniformFinFour = (4 : ℝ)⁻¹ * ∑ a : Fin 4, f a := by
  have hsum : Integrable f uniformFinFour := Integrable.of_finite
  rw [uniformFinFour, integral_sum_measure hsum, tsum_fintype]
  simp_rw [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul, ← Finset.mul_sum]

private def witnessU0 : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![1, 1]
  | 2 => WithLp.toLp 2 ![-1, 0]
  | 3 => WithLp.toLp 2 ![-1, -1]

private def witnessW0 : Fin 4 → ℝ
  | 0 => 2
  | 1 => 5
  | 2 => 0
  | 3 => -1

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` over `ℕ → Fin 4` equipped with the
infinite product of the uniform distribution on `Fin 4`: exhibits i.i.d. pairs `(U k, W k)` whose
population second-moment matrix `Q = [[1, 1/2], [1/2, 1/2]]` is positive definite and non-diagonal,
whose best linear predictor `θ₀ = (1, 2)` is nonzero, whose residual `r₀ = (1, 2, 1, 2)` is
non-constant and heteroskedastic, and whose sample OLS estimator satisfies White's sandwich CLT with
limit covariance `Q⁻¹ * S * Q⁻¹ = [[2, -2], [-2, 10]] ≠ 1`. -/
theorem exists_whiteSandwich_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (U : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (W : ℕ → Ω → ℝ),
        iIndepFun (fun k ω ↦ (U k ω, W k ω)) P ∧
        (∀ k, IdentDistrib (fun ω ↦ (U k ω, W k ω)) (fun ω ↦ (U 0 ω, W 0 ω)) P P) ∧
        MemLp (U 0) 2 P ∧ MemLp (W 0) 2 P ∧ (secondMomentMatrix P (U 0)).PosDef ∧
        MemLp (fun ω ↦ bestLinearResidual P (U 0) (W 0) ω • U 0 ω) 2 P ∧
        bestLinearPredictor P (U 0) (W 0) ≠ 0 ∧ secondMomentMatrix P (U 0) 0 1 ≠ 0 ∧
        0 < bestLinearObj P (U 0) (W 0) (bestLinearPredictor P (U 0) (W 0)) ∧
        (let Q := secondMomentMatrix P (U 0)
         let S := secondMomentMatrix P (fun ω ↦ bestLinearResidual P (U 0) (W 0) ω • U 0 ω)
         Q⁻¹ * S * Q⁻¹ ≠ 1 ∧
         TendstoInDistribution
           (fun (n : ℕ) ω ↦ √(n : ℝ) •
             (sampleOlsEstimate U W n ω - bestLinearPredictor P (U 0) (W 0)))
           atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
           (fun _ ↦ P) (multivariateGaussian 0 (Q⁻¹ * S * Q⁻¹))) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, WithLp.toLp 2 ![1, 0], fun h ↦
      zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩
  let Ω := ℕ → Fin 4
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ uniformFinFour
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ witnessU0 (ω k)
  let W : ℕ → Ω → ℝ := fun k ω ↦ witnessW0 (ω k)
  have hmp (k : ℕ) : MeasurePreserving (fun ω : Ω ↦ ω k) P uniformFinFour :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformFinFour) k
  have hpair_meas : Measurable (fun a : Fin 4 ↦ (witnessU0 a, witnessW0 a)) :=
    measurable_of_countable _
  have hindep : iIndepFun (fun k ω ↦ (U k ω, W k ω)) P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ uniformFinFour)).comp
      (fun _ a ↦ (witnessU0 a, witnessW0 a)) (fun _ ↦ hpair_meas)
  have hident (k : ℕ) :
      IdentDistrib (fun ω ↦ (U k ω, W k ω)) (fun ω ↦ (U 0 ω, W 0 ω)) P P :=
    (uniformFinFour.identDistrib_eval_infinitePi k 0).comp hpair_meas
  have hU_lp : MemLp (U 0) 2 P := by
    have hfin : MemLp witnessU0 2 uniformFinFour := MemLp.of_discrete
    rw [← (hmp 0).map_eq] at hfin
    exact (memLp_map_measure_iff (measurable_of_countable witnessU0).aestronglyMeasurable
      (hmp 0).measurable.aemeasurable).mp hfin
  have hW_lp : MemLp (W 0) 2 P := by
    have hfin : MemLp witnessW0 2 uniformFinFour := MemLp.of_discrete
    rw [← (hmp 0).map_eq] at hfin
    exact (memLp_map_measure_iff (measurable_of_countable witnessW0).aestronglyMeasurable
      (hmp 0).measurable.aemeasurable).mp hfin
  have hint_eval (f : Fin 4 → ℝ) : ∫ ω, f (ω 0) ∂P = (4 : ℝ)⁻¹ * ∑ a : Fin 4, f a := by
    change ∫ ω, f ((fun ω : Ω ↦ ω 0) ω) ∂P = _
    rw [← integral_map (hmp 0).measurable.aemeasurable
      (measurable_of_countable f).aestronglyMeasurable, (hmp 0).map_eq, integral_uniformFinFour]
  let Qmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | _, _ => 2⁻¹
  have hQ_eq : secondMomentMatrix P (U 0) = Qmat := by
    ext i j; rw [secondMomentMatrix_apply]
    change ∫ ω, witnessU0 (ω 0) i * witnessU0 (ω 0) j ∂P = _
    rw [hint_eval (fun a ↦ witnessU0 a i * witnessU0 a j), Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> norm_num [witnessU0, Qmat]
  have hQ : (secondMomentMatrix P (U 0)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_secondMomentMatrix P (U 0))
      fun x hx ↦ ?_
    rw [hQ_eq]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Qmat]
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0; push Not at h0; exact hx (funext fun i ↦ by fin_cases i <;> tauto)
    have hquad : x 0 * (1 * x 0 + 2⁻¹ * x 1) + x 1 * (2⁻¹ * x 0 + 2⁻¹ * x 1) =
        2⁻¹ * (x 0 ^ 2 + (x 0 + x 1) ^ 2) := by ring
    rw [hquad]
    rcases hx_ne with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      linarith [sq_nonneg (x 0 + x 1)]
    · have hpos : 0 < x 0 ^ 2 + (x 0 + x 1) ^ 2 := by
        by_cases hx0 : x 0 = 0
        · rw [hx0, zero_pow two_ne_zero, zero_add, zero_add]; exact sq_pos_of_ne_zero h1
        · linarith [sq_pos_of_ne_zero hx0, sq_nonneg (x 0 + x 1)]
      linarith
  let QinvMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2
    | 1, 1 => 4
    | _, _ => -2
  have hQinv_eq : (secondMomentMatrix P (U 0))⁻¹ = QinvMat := by
    have hmul : secondMomentMatrix P (U 0) * QinvMat = 1 := by
      rw [hQ_eq]; ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Qmat, QinvMat]
    exact Matrix.inv_eq_right_inv hmul
  have hcross_eq : popCrossMomentVec P (U 0) (W 0) = WithLp.toLp 2 ![2, 3 / 2] := by
    ext j; rw [popCrossMomentVec_apply]
    change ∫ ω, witnessU0 (ω 0) j * witnessW0 (ω 0) ∂P = _
    rw [hint_eval (fun a ↦ witnessU0 a j * witnessW0 a), Fin.sum_univ_four]
    fin_cases j <;> norm_num [witnessU0, witnessW0]
  have hθ_eq : bestLinearPredictor P (U 0) (W 0) = WithLp.toLp 2 ![1, 2] := by
    ext j; rw [bestLinearPredictor_apply, hQinv_eq, hcross_eq]
    fin_cases j <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, QinvMat]
  have hθ_ne : bestLinearPredictor P (U 0) (W 0) ≠ 0 := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [hθ_eq] at h0; norm_num at h0
  have hQ01 : secondMomentMatrix P (U 0) 0 1 ≠ 0 := by rw [hQ_eq]; norm_num [Qmat]
  have hr_eq : ∀ ω, bestLinearResidual P (U 0) (W 0) ω =
      (witnessW0 (ω 0) - ⟪witnessU0 (ω 0), WithLp.toLp 2 ![1, 2]⟫) := fun ω ↦ by
    rw [bestLinearResidual_apply, hθ_eq]
  have hr_lp : MemLp (fun ω ↦ bestLinearResidual P (U 0) (W 0) ω • U 0 ω) 2 P := by
    let g : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun a ↦
      (witnessW0 a - ⟪witnessU0 a, WithLp.toLp 2 ![1, 2]⟫) • witnessU0 a
    have heq : (fun ω ↦ bestLinearResidual P (U 0) (W 0) ω • U 0 ω) = fun ω ↦ g (ω 0) :=
      funext fun ω ↦ by rw [hr_eq ω]
    rw [heq]
    have hfin : MemLp g 2 uniformFinFour := MemLp.of_discrete
    rw [← (hmp 0).map_eq] at hfin
    exact (memLp_map_measure_iff (measurable_of_countable g).aestronglyMeasurable
      (hmp 0).measurable.aemeasurable).mp hfin
  have hobj_pos : 0 < bestLinearObj P (U 0) (W 0) (bestLinearPredictor P (U 0) (W 0)) := by
    rw [bestLinearObj_bestLinearPredictor]
    have heq : (fun ω ↦ bestLinearResidual P (U 0) (W 0) ω ^ 2) =
        fun ω ↦ (witnessW0 (ω 0) - ⟪witnessU0 (ω 0), WithLp.toLp 2 ![1, 2]⟫) ^ 2 :=
      funext fun ω ↦ by rw [hr_eq ω]
    rw [heq, hint_eval (fun a ↦ (witnessW0 a - ⟪witnessU0 a, WithLp.toLp 2 ![1, 2]⟫) ^ 2),
      Fin.sum_univ_four]
    norm_num [witnessU0, witnessW0, PiLp.inner_apply, Fin.sum_univ_two]
  let Smat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 5 / 2
    | _, _ => 2
  have hS_eq : secondMomentMatrix P (fun ω ↦ bestLinearResidual P (U 0) (W 0) ω • U 0 ω) =
      Smat := by
    ext i j; rw [secondMomentMatrix_apply]
    let g : Fin 4 → ℝ := fun a ↦
      ((witnessW0 a - ⟪witnessU0 a, WithLp.toLp 2 ![1, 2]⟫) * witnessU0 a i) *
        ((witnessW0 a - ⟪witnessU0 a, WithLp.toLp 2 ![1, 2]⟫) * witnessU0 a j)
    have heq : (fun ω ↦ (bestLinearResidual P (U 0) (W 0) ω • U 0 ω) i *
          (bestLinearResidual P (U 0) (W 0) ω • U 0 ω) j) = fun ω ↦ g (ω 0) :=
      funext fun ω ↦ by
        change (bestLinearResidual P (U 0) (W 0) ω * U 0 ω i) *
            (bestLinearResidual P (U 0) (W 0) ω * U 0 ω j) = _
        rw [hr_eq ω]
    rw [heq, hint_eval g, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      norm_num [g, witnessU0, witnessW0, PiLp.inner_apply, Fin.sum_univ_two, Smat]
  have hV_ne_one : (secondMomentMatrix P (U 0))⁻¹ *
      secondMomentMatrix P (fun ω ↦ bestLinearResidual P (U 0) (W 0) ω • U 0 ω) *
      (secondMomentMatrix P (U 0))⁻¹ ≠ 1 := by
    intro h; have h00 := congrFun (congrFun h 0) 0; rw [hQinv_eq, hS_eq] at h00
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, QinvMat, Smat] at h00
  have hclt := tendstoInDistribution_sampleOlsEstimate_multivariateGaussian
    hindep hident hU_lp hW_lp hQ hr_lp
    (HasLaw.id (μ := multivariateGaussian 0 ((secondMomentMatrix P (U 0))⁻¹ *
      secondMomentMatrix P (fun ω ↦ bestLinearResidual P (U 0) (W 0) ω • U 0 ω) *
      (secondMomentMatrix P (U 0))⁻¹)))
  exact ⟨hnt, Ω, inferInstance, P, inferInstance, U, W, hindep, hident, hU_lp, hW_lp, hQ, hr_lp,
    hθ_ne, hQ01, hobj_pos, hV_ne_one, hclt⟩

end WhiteSandwichWitness

end ProbabilityTheory
