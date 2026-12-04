module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Quasimatrix
public import PaperLib.Probability.Distributions.HilbertGaussian
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Gaussian Covariance Trace-Class API, Separable Concentration, and Schur-Complement Splitting

This module supplies the Gaussian Hilbert-space covariance, concentration, and Schur-complement
infrastructure underlying the Boullé–Townsend Continuous Randomized Range Finder tail bounds:

1. **Trace-class Gaussian covariance operators**: every Borel Gaussian measure `μ` on a separable
   complete real Hilbert space `H` has a positive trace-class uncentered covariance operator
   `K := covarianceOperator μ` with `K.operatorTrace = ∫ z, ‖z‖ ^ 2 ∂μ` and
   `‖K‖ ≤ K.operatorTrace`; whenever `K_V := (⟪V i, K (V j)⟫_ℝ)` is positive definite on an
   orthonormal family `V : Fin k → H` (`1 ≤ k`), `0 < ‖K‖`, `0 < K_V⁻¹.trace`, and
   `1 ≤ ‖K‖ * K_V⁻¹.trace`.
2. **Separable Gaussian Lipschitz concentration**: lifting finite-dimensional Gaussian Lipschitz
   concentration along a Karhunen–Loève eigenbasis of `centeredCovarianceOperator ν` yields
   `ν.real {x | ε ≤ f x - ∫ y, f y ∂ν} ≤ exp (-ε² / (2 * K² * ‖centeredCovarianceOperator ν‖))`
   for every `K`-Lipschitz `f : E → ℝ` on a separable real Hilbert space `E`.
3. **Positive-operator inequalities and Gaussian Schur-complement decomposition**: Cauchy–Schwarz
   and operator-norm bounds for positive bounded operators, Schur regression and residual operators
   `schurRegressionCLM` and `schurResidualCLM`, second-moment bounds under the Schur residual,
   whitening of `m` i.i.d. Gaussian samples into `stdGaussianMatrix k m`, independence from the
   Schur residual `schurResidualPiCLM`, and the centered covariance operator-norm contraction
   `‖centeredCovarianceOperator ν₂‖ ≤ ‖covarianceOperator μ‖`.

## Main declarations

- `ProbabilityTheory.covarianceOperator_nuclearENorm_lt_top_and_operatorTrace_eq`,
  `ProbabilityTheory.covarianceOperator_nuclearENorm_lt_top`,
  `ProbabilityTheory.operatorTrace_covarianceOperator`,
  `ProbabilityTheory.opNorm_covarianceOperator_le_operatorTrace`,
  `ProbabilityTheory.opNorm_covarianceOperator_pos_of_posDef_gramMatrix`,
  `ProbabilityTheory.one_le_norm_mul_trace_inv_gramMatrix`.
- `ProbabilityTheory.measureReal_sub_integral_ge_le_of_lipschitzWith_isGaussian`.
- `ContinuousLinearMap.IsPositive.inner_sq_le`,
  `ContinuousLinearMap.IsPositive.opNorm_le_of_inner_le`,
  `ContinuousLinearMap.IsPositive.norm_apply_sq_le`.
- `ProbabilityTheory.schurRegressionCLM`, `ProbabilityTheory.schurResidualCLM`,
  `ProbabilityTheory.whitenedSketchMap`, `ProbabilityTheory.schurResidualPiCLM`,
  `ProbabilityTheory.integral_sq_inner_schurResidualCLM_le`,
  `ProbabilityTheory.integral_sq_norm_comp_schurResidualCLM_le`,
  `ProbabilityTheory.map_whitenedSketchMap_eq_stdGaussianMatrix`,
  `ProbabilityTheory.indepFun_whitenedSketchMap_schurResidualPiCLM`,
  `ProbabilityTheory.opNorm_centeredCovarianceOperator_map_schurResidualPiCLM_le`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal Topology

/-! ### 1. Positive-Operator Inequalities -/

namespace ContinuousLinearMap

section PositiveInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cauchy–Schwarz inequality for the positive semidefinite bilinear form `(u, w) ↦ ⟪u, K w⟫_ℝ`. -/
theorem IsPositive.inner_sq_le {K : H →L[ℝ] H} (hK : K.IsPositive) (u w : H) :
    ⟪u, K w⟫_ℝ ^ 2 ≤ ⟪u, K u⟫_ℝ * ⟪w, K w⟫_ℝ := by
  have hs (a b : H) : ⟪K a, b⟫_ℝ = ⟪a, K b⟫_ℝ := hK.isSymmetric a b
  by_cases hw : ⟪w, K w⟫_ℝ = 0
  · have hle (t : ℝ) : 0 ≤ t ^ 2 * ⟪u, K u⟫_ℝ + 2 * t * ⟪u, K w⟫_ℝ := by
      have h := hK.inner_nonneg_left (t • u + w)
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, hs, hw] at h
      have hwu : ⟪w, K u⟫_ℝ = ⟪u, K w⟫_ℝ := (real_inner_comm (K u) w).trans (hs u w)
      rw [hwu] at h
      nlinarith
    have h0 : ⟪u, K w⟫_ℝ = 0 := by
      by_contra hne
      have hpos : 0 < ⟪u, K u⟫_ℝ + 1 := by linarith [hK.inner_nonneg_right u]
      have hmul := mul_nonneg (sq_nonneg (⟪u, K u⟫_ℝ + 1))
        (hle (-⟪u, K w⟫_ℝ / (⟪u, K u⟫_ℝ + 1)))
      have heq : (⟪u, K u⟫_ℝ + 1) ^ 2 * ((-⟪u, K w⟫_ℝ / (⟪u, K u⟫_ℝ + 1)) ^ 2 * ⟪u, K u⟫_ℝ +
          2 * (-⟪u, K w⟫_ℝ / (⟪u, K u⟫_ℝ + 1)) * ⟪u, K w⟫_ℝ) =
          -⟪u, K w⟫_ℝ ^ 2 * (⟪u, K u⟫_ℝ + 2) := by field_simp [hpos.ne']; ring
      rw [heq] at hmul; nlinarith [hK.inner_nonneg_right u, sq_pos_iff.2 hne]
    simp [h0, hw]
  · have hw_pos : 0 < ⟪w, K w⟫_ℝ := lt_of_le_of_ne (hK.inner_nonneg_right w) (Ne.symm hw)
    have h := hK.inner_nonneg_left (⟪w, K w⟫_ℝ • u - ⟪u, K w⟫_ℝ • w)
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hs] at h
    have hwu : ⟪w, K u⟫_ℝ = ⟪u, K w⟫_ℝ := (real_inner_comm (K u) w).trans (hs u w)
    rw [hwu] at h
    nlinarith

/-- A positive bounded operator whose quadratic form is bounded by `M * ‖x‖ ^ 2` has operator norm
at most `M`. -/
theorem IsPositive.opNorm_le_of_inner_le {K : H →L[ℝ] H} (hK : K.IsPositive) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ x : H, ⟪x, K x⟫_ℝ ≤ M * ‖x‖ ^ 2) : ‖K‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
  by_cases hx : K x = 0
  · simp [hx, mul_nonneg hM (norm_nonneg x)]
  · have hcs := hK.inner_sq_le (K x) x
    rw [real_inner_self_eq_norm_sq] at hcs
    have h2 : (‖K x‖ ^ 2) ^ 2 ≤ (M * ‖K x‖ ^ 2) * (M * ‖x‖ ^ 2) :=
      hcs.trans (mul_le_mul (hle (K x)) (hle x) (hK.inner_nonneg_right x) (by positivity))
    have hpos : 0 < ‖K x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx)
    have hsq : ‖K x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by nlinarith
    nlinarith [norm_nonneg (K x), mul_nonneg hM (norm_nonneg x)]

/-- Reid's inequality `‖K x‖ ^ 2 ≤ ‖K‖ * ⟪x, K x⟫_ℝ` for a positive bounded operator `K`. -/
theorem IsPositive.norm_apply_sq_le {K : H →L[ℝ] H} (hK : K.IsPositive) (x : H) :
    ‖K x‖ ^ 2 ≤ ‖K‖ * ⟪x, K x⟫_ℝ := by
  by_cases hx : K x = 0
  · simp [hx]
  · have hcs := hK.inner_sq_le (K x) x
    rw [real_inner_self_eq_norm_sq] at hcs
    have h2 : ⟪K x, K (K x)⟫_ℝ ≤ ‖K‖ * ‖K x‖ ^ 2 := by
      calc ⟪K x, K (K x)⟫_ℝ ≤ ‖K x‖ * ‖K (K x)‖ := real_inner_le_norm _ _
        _ ≤ ‖K x‖ * (‖K‖ * ‖K x‖) := mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _)
        _ = ‖K‖ * ‖K x‖ ^ 2 := by ring
    have h3 := hcs.trans (mul_le_mul_of_nonneg_right h2 (hK.inner_nonneg_right x))
    have hpos : 0 < ‖K x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx)
    nlinarith

end PositiveInequalities

end ContinuousLinearMap

/-! ### 2. Gaussian Covariance Trace-Class API -/

namespace ProbabilityTheory

section CovarianceTraceClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] in
/-- Every Hilbert basis of a second-countable Hilbert space has a countable index type. -/
private lemma countable_of_hilbertBasis [SecondCountableTopology H] {ι : Type*}
    (b : HilbertBasis ι ℝ H) : Countable ι := by
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set ι) fun i ↦ Metric.ball (b i) (1 / 2) := by
    intro i _ j _ hij
    refine Metric.ball_disjoint_ball ?_
    have hdist : dist (b i) (b j) = √2 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, b.orthonormal.1 i,
        b.orthonormal.1 j, b.orthonormal.2 hij]
      norm_num
    rw [hdist]
    have h1 : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have hc := hdisj.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
    (fun i _ ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  exact Set.countable_univ_iff.1 hc

/-- **Trace-class property and exact nuclear trace of a Gaussian covariance operator.**
Every Gaussian measure `μ` on a separable Hilbert space `H` has a positive trace-class covariance
operator `K := covarianceOperator μ` (`K.IsPositive`, `K.nuclearENorm < ⊤`), with
`K.operatorTrace = ∫ z, ‖z‖ ^ 2 ∂μ`. -/
theorem covarianceOperator_nuclearENorm_lt_top_and_operatorTrace_eq
    [SecondCountableTopology H] (μ : Measure H) [IsGaussian μ] :
    (covarianceOperator μ).IsPositive ∧
      (covarianceOperator μ).nuclearENorm < ⊤ ∧
      (covarianceOperator μ).operatorTrace = ∫ z : H, ‖z‖ ^ 2 ∂μ := by
  have hμ2 : MemLp id 2 μ := IsGaussian.memLp_two_id
  have hμ1 : Integrable id μ := IsGaussian.integrable_id
  have hK_pos : (covarianceOperator μ).IsPositive := by
    simpa [ContinuousLinearMap.isPositive_toLinearMap_iff] using
      isPositive_covarianceOperator (μ := μ)
  have hsub2 : MemLp (fun z : H ↦ z - μ[id]) 2 μ := hμ2.sub (memLp_const _)
  have hzero (u : H) : ∫ z : H, ⟪u, z - μ[id]⟫_ℝ ∂μ = 0 := by
    have hpt (z : H) : ⟪u, z - μ[id]⟫_ℝ = (innerSL ℝ u) z - ⟪u, μ[id]⟫_ℝ :=
      inner_sub_right _ _ _
    simp_rw [hpt]
    rw [integral_sub (by simpa using (innerSL ℝ u).integrable_comp hμ1) (integrable_const _),
      (innerSL ℝ u).integral_comp_id_comm hμ1, integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hint_sub (u : H) : Integrable (fun z : H ↦ ⟪u, z - μ[id]⟫_ℝ) μ :=
    ((innerSL ℝ u).comp_memLp' hsub2).integrable one_le_two
  have hint_mul (u v : H) : Integrable (fun z : H ↦ ⟪u, z - μ[id]⟫_ℝ * ⟪v, z - μ[id]⟫_ℝ) μ :=
    ((innerSL ℝ u).comp_memLp' hsub2).integrable_mul ((innerSL ℝ v).comp_memLp' hsub2)
  have h_eq : covarianceOperator μ =
      centeredCovarianceOperator μ + InnerProductSpace.rankOne ℝ (μ[id]) (μ[id]) := by
    ext x; refine ext_inner_right ℝ fun y ↦ ?_
    rw [covarianceOperator_inner hμ2, add_apply, inner_add_left,
      inner_centeredCovarianceOperator_eq_integral hμ2, InnerProductSpace.rankOne_apply,
      inner_smul_left, RCLike.conj_to_real]
    have hpt (z : H) : ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ = ⟪z - μ[id], x⟫_ℝ * ⟪z - μ[id], y⟫_ℝ +
        ⟪y, μ[id]⟫_ℝ * ⟪x, z - μ[id]⟫_ℝ + ⟪x, μ[id]⟫_ℝ * ⟪y, z - μ[id]⟫_ℝ +
        ⟪x, μ[id]⟫_ℝ * ⟪y, μ[id]⟫_ℝ := by
      have hx : ⟪x, z⟫_ℝ = ⟪x, z - μ[id]⟫_ℝ + ⟪x, μ[id]⟫_ℝ := by
        rw [← inner_add_right, sub_add_cancel]
      have hy : ⟪y, z⟫_ℝ = ⟪y, z - μ[id]⟫_ℝ + ⟪y, μ[id]⟫_ℝ := by
        rw [← inner_add_right, sub_add_cancel]
      rw [hx, hy, real_inner_comm x (z - μ[id]), real_inner_comm y (z - μ[id])]; ring
    rw [show (fun z : H ↦ ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) = _ from funext hpt]
    have hint_c : Integrable (fun z : H ↦ ⟪z - μ[id], x⟫_ℝ * ⟪z - μ[id], y⟫_ℝ) μ := by
      simpa only [real_inner_comm _ x, real_inner_comm _ y] using hint_mul x y
    have hint1 : Integrable (fun z : H ↦ ⟪z - μ[id], x⟫_ℝ * ⟪z - μ[id], y⟫_ℝ +
        ⟪y, μ[id]⟫_ℝ * ⟪x, z - μ[id]⟫_ℝ) μ :=
      hint_c.add ((hint_sub x).const_mul _)
    have hint2 : Integrable (fun z : H ↦ ⟪z - μ[id], x⟫_ℝ * ⟪z - μ[id], y⟫_ℝ +
        ⟪y, μ[id]⟫_ℝ * ⟪x, z - μ[id]⟫_ℝ + ⟪x, μ[id]⟫_ℝ * ⟪y, z - μ[id]⟫_ℝ) μ :=
      hint1.add ((hint_sub y).const_mul _)
    rw [integral_add hint2 (integrable_const _), integral_add hint1 ((hint_sub y).const_mul _),
      integral_add hint_c ((hint_sub x).const_mul _),
      integral_const_mul, integral_const_mul, hzero x, hzero y, integral_const, probReal_univ,
      mul_zero, mul_zero, add_zero, add_zero, one_smul,
      real_inner_comm (μ[id]) x, real_inner_comm (μ[id]) y]
  have hC_mem := centeredCovarianceOperator_mem_traceClass hμ2
  have hR_mem := ContinuousLinearMap.rankOne_mem_traceClass (𝕜 := ℝ) (μ[id]) (μ[id])
  have hK_mem : covarianceOperator μ ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
    h_eq ▸ Submodule.add_mem _ hC_mem hR_mem
  have hK_fin : (covarianceOperator μ).nuclearENorm < ⊤ := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at hK_mem
  have hK_tr : (covarianceOperator μ).operatorTrace = ∫ z : H, ‖z‖ ^ 2 ∂μ := by
    rw [h_eq, ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hC_mem hR_mem,
      operatorTrace_centeredCovarianceOperator hμ2, ContinuousLinearMap.operatorTrace_rankOne,
      real_inner_self_eq_norm_sq]
    have hsq_pt (z : H) : ‖z‖ ^ 2 = ‖z - μ[id]‖ ^ 2 + 2 * ⟪μ[id], z - μ[id]⟫_ℝ + ‖μ[id]‖ ^ 2 := by
      have h1 := @norm_add_sq_real H _ _ (z - μ[id]) (μ[id])
      rw [sub_add_cancel] at h1
      rw [h1, real_inner_comm (z - μ[id]) (μ[id])]
    have hint_n : Integrable (fun z : H ↦ ‖z - μ[id]‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm hsub2.aestronglyMeasurable).1 hsub2
    rw [show (fun z : H ↦ ‖z‖ ^ 2) = _ from funext hsq_pt,
      integral_add _ (integrable_const _), integral_add hint_n ((hint_sub _).const_mul _),
      integral_const_mul, hzero, integral_const, probReal_univ, mul_zero, add_zero, one_smul]
    exact hint_n.add ((hint_sub _).const_mul _)
  exact ⟨hK_pos, hK_fin, hK_tr⟩

/-- The uncentered covariance operator of any Gaussian measure on a separable real Hilbert space
is trace-class. -/
theorem covarianceOperator_nuclearENorm_lt_top [SecondCountableTopology H]
    (μ : Measure H) [IsGaussian μ] :
    (covarianceOperator μ).nuclearENorm < ⊤ :=
  (covarianceOperator_nuclearENorm_lt_top_and_operatorTrace_eq μ).2.1

/-- The operator trace of `covarianceOperator μ` equals the second moment `∫ z, ‖z‖ ^ 2 ∂μ`. -/
theorem operatorTrace_covarianceOperator [SecondCountableTopology H]
    (μ : Measure H) [IsGaussian μ] :
    (covarianceOperator μ).operatorTrace = ∫ z : H, ‖z‖ ^ 2 ∂μ :=
  (covarianceOperator_nuclearENorm_lt_top_and_operatorTrace_eq μ).2.2

/-- For every Gaussian measure `μ` on a separable Hilbert space `H`,
`‖covarianceOperator μ‖ ≤ (covarianceOperator μ).operatorTrace`. -/
theorem opNorm_covarianceOperator_le_operatorTrace [SecondCountableTopology H]
    (μ : Measure H) [IsGaussian μ] :
    ‖covarianceOperator μ‖ ≤ (covarianceOperator μ).operatorTrace := by
  have hμ2 : MemLp id 2 μ := IsGaussian.memLp_two_id
  have hint_sq : Integrable (fun z : H ↦ ‖z‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hμ2.aestronglyMeasurable).1 hμ2
  rw [operatorTrace_covarianceOperator μ]
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ sq_nonneg _) fun x ↦ ?_
  have hx_inner (y : H) :
      |⟪covarianceOperator μ x, y⟫_ℝ| ≤ (∫ z : H, ‖z‖ ^ 2 ∂μ) * ‖x‖ * ‖y‖ := by
    rw [covarianceOperator_inner hμ2]
    have hint_xy : Integrable (fun z : H ↦ ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) μ :=
      ((innerSL ℝ x).comp_memLp' hμ2).integrable_mul ((innerSL ℝ y).comp_memLp' hμ2)
    calc |∫ z : H, ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ ∂μ|
        ≤ ∫ z : H, |⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ z : H, (‖x‖ * ‖y‖) * ‖z‖ ^ 2 ∂μ :=
          integral_mono hint_xy.abs (hint_sq.const_mul _) fun z ↦ by
            rw [abs_mul]
            calc |⟪x, z⟫_ℝ| * |⟪y, z⟫_ℝ|
                ≤ (‖x‖ * ‖z‖) * (‖y‖ * ‖z‖) :=
                  mul_le_mul (abs_real_inner_le_norm x z) (abs_real_inner_le_norm y z)
                    (abs_nonneg _) (mul_nonneg (norm_nonneg x) (norm_nonneg z))
              _ = (‖x‖ * ‖y‖) * ‖z‖ ^ 2 := by ring
      _ = (∫ z : H, ‖z‖ ^ 2 ∂μ) * ‖x‖ * ‖y‖ := by rw [integral_const_mul]; ring
  by_cases hKx : covarianceOperator μ x = 0
  · simp [hKx, mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (norm_nonneg x)]
  · have hpos : 0 < ‖covarianceOperator μ x‖ := norm_pos_iff.2 hKx
    have hself := hx_inner (covarianceOperator μ x)
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at hself
    exact le_of_mul_le_mul_right hself hpos

/-- Positivity of `‖covarianceOperator μ‖` and `K_V⁻¹.trace` whenever `K_V` is positive definite
on a nonempty orthonormal family `V : Fin k → H`. -/
theorem opNorm_covarianceOperator_pos_of_posDef_gramMatrix {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure H) {V : Fin k → H}
    (hV_orth : Orthonormal ℝ V)
    (hKV : (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ).PosDef) :
    0 < ‖covarianceOperator μ‖ ∧
      0 < (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ)⁻¹.trace := by
  let i0 : Fin k := ⟨0, hk⟩
  have hKV_ii : 0 < ⟪V i0, covarianceOperator μ (V i0)⟫_ℝ := hKV.diag_pos
  have hle : ⟪V i0, covarianceOperator μ (V i0)⟫_ℝ ≤ ‖covarianceOperator μ‖ := by
    calc ⟪V i0, covarianceOperator μ (V i0)⟫_ℝ
        ≤ ‖V i0‖ * ‖covarianceOperator μ (V i0)‖ := real_inner_le_norm _ _
      _ ≤ ‖V i0‖ * (‖covarianceOperator μ‖ * ‖V i0‖) :=
          mul_le_mul_of_nonneg_left ((covarianceOperator μ).le_opNorm _) (norm_nonneg _)
      _ = ‖covarianceOperator μ‖ := by simp [hV_orth.1 i0]
  have : Nonempty (Fin k) := ⟨i0⟩
  exact ⟨lt_of_lt_of_le hKV_ii hle, hKV.inv.trace_pos⟩

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] in
/-- For any bounded operator `K : H →L[ℝ] H` and nonempty orthonormal family `V : Fin k → H` whose
projected matrix `K_V := (⟪V i, K (V j)⟫_ℝ)` is positive definite, `1 ≤ ‖K‖ * K_V⁻¹.trace`. -/
theorem one_le_norm_mul_trace_inv_gramMatrix {k : ℕ} (hk : 1 ≤ k) {V : Fin k → H}
    (hV : Orthonormal ℝ V) {K : H →L[ℝ] H} {K_V : Matrix (Fin k) (Fin k) ℝ}
    (hKV_eq : K_V = Matrix.of fun i j ↦ ⟪V i, K (V j)⟫_ℝ) (hKV : K_V.PosDef) :
    1 ≤ ‖K‖ * K_V⁻¹.trace := by
  let i0 : Fin k := ⟨0, hk⟩
  let e0 : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i0 1
  let R := CFC.sqrt K_V
  let R_inv := R⁻¹
  have hRK_mul : R * R = K_V := CFC.sqrt_mul_sqrt_self K_V hKV.posSemidef.nonneg
  have hRK_det : IsUnit R.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_of_mul_isUnit_left (hRK_mul.symm ▸ hKV.isUnit))
  have hRK_inv : R * R_inv = 1 := Matrix.mul_nonsing_inv R hRK_det
  have hR_inv_sq : R_inv * R_inv = K_V⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc K_V * (R_inv * R_inv) = (R * R) * (R_inv * R_inv) := by rw [hRK_mul]
      _ = R * ((R * R_inv) * R_inv) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRK_inv, Matrix.one_mul, hRK_inv]
  have hR_symm : Rᵀ = R := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg K_V)).isHermitian.isSymm
  have hR_inv_symm : R_invᵀ = R_inv := by rw [Matrix.transpose_nonsing_inv, hR_symm]
  let u1 := Matrix.toEuclideanCLM (𝕜 := ℝ) R e0
  let u2 := Matrix.toEuclideanCLM (𝕜 := ℝ) R_inv e0
  have hcs : 1 ≤ ‖u1‖ ^ 2 * ‖u2‖ ^ 2 := by
    have h1 : (1 : ℝ) = ⟪u1, u2⟫_ℝ := by
      have hid : (Matrix.toEuclideanCLM (𝕜 := ℝ) R).adjoint ∘L
          Matrix.toEuclideanCLM (𝕜 := ℝ) R_inv =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) := by
        rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hR_symm]
        ext c r
        simp [Matrix.mulVec_mulVec, hRK_inv]
      dsimp only [u1, u2]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hid,
        ContinuousLinearMap.id_apply, EuclideanSpace.inner_single_left]
      simp [e0]
    have hle : (1 : ℝ) ≤ ‖u1‖ * ‖u2‖ := by
      simpa [← h1] using abs_real_inner_le_norm u1 u2
    have hsq := pow_le_pow_left₀ zero_le_one hle 2
    simpa [mul_pow] using hsq
  have hu1_sq : ‖u1‖ ^ 2 = K_V i0 i0 := by
    dsimp only [u1]
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right]
    have hm : (Matrix.toEuclideanCLM (𝕜 := ℝ) R).adjoint ∘L
        Matrix.toEuclideanCLM (𝕜 := ℝ) R = Matrix.toEuclideanCLM (𝕜 := ℝ) K_V := by
      rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hR_symm]
      ext c r; simp [Matrix.mulVec_mulVec, hRK_mul]
    rw [← ContinuousLinearMap.comp_apply, hm, EuclideanSpace.inner_single_left]
    simp [e0, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hu2_sq : ‖u2‖ ^ 2 = K_V⁻¹ i0 i0 := by
    dsimp only [u2]
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right]
    have hm : (Matrix.toEuclideanCLM (𝕜 := ℝ) R_inv).adjoint ∘L
        Matrix.toEuclideanCLM (𝕜 := ℝ) R_inv = Matrix.toEuclideanCLM (𝕜 := ℝ) K_V⁻¹ := by
      rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hR_inv_symm]
      ext c r; simp [Matrix.mulVec_mulVec, hR_inv_sq]
    rw [← ContinuousLinearMap.comp_apply, hm, EuclideanSpace.inner_single_left]
    simp [e0, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hKV_i0 : K_V i0 i0 ≤ ‖K‖ := by
    rw [hKV_eq, Matrix.of_apply]
    calc ⟪V i0, K (V i0)⟫_ℝ ≤ ‖V i0‖ * ‖K (V i0)‖ := real_inner_le_norm _ _
      _ ≤ ‖V i0‖ * (‖K‖ * ‖V i0‖) := mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _)
      _ = ‖K‖ := by simp [hV.1 i0]
  have hKV_inv_i0 : K_V⁻¹ i0 i0 ≤ K_V⁻¹.trace := by
    simpa only [Matrix.trace, Matrix.diag_apply] using
      Finset.single_le_sum (f := fun i : Fin k ↦ K_V⁻¹ i i)
        (fun i _ ↦ (hKV.inv.diag_pos (i := i)).le) (Finset.mem_univ i0)
  rw [hu1_sq, hu2_sq] at hcs
  exact hcs.trans (mul_le_mul hKV_i0 hKV_inv_i0 (hKV.inv.diag_pos (i := i0)).le (norm_nonneg K))

end CovarianceTraceClass

/-! ### 3. Separable Gaussian Lipschitz Concentration -/

section SeparableGaussianConcentration

private lemma centeredCovarianceOperator_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    centeredCovarianceOperator (stdGaussian E) = ContinuousLinearMap.id ℝ E := by
  ext x; refine ext_inner_right ℝ fun y ↦ ?_
  rw [inner_centeredCovarianceOperator, covarianceBilin_stdGaussian, innerSL_apply_apply,
    ContinuousLinearMap.id_apply]

/-- **Gaussian Lipschitz concentration on separable real Hilbert spaces.** For any Gaussian
Borel measure `ν` on a second-countable complete real Hilbert space `E` with centered covariance
operator `C := centeredCovarianceOperator ν`, every `K`-Lipschitz function `f : E → ℝ` satisfies
`ν.real {x | ε ≤ f x - ∫ y, f y ∂ν} ≤ exp (-ε ^ 2 / (2 * K ^ 2 * ‖C‖))` for all `0 ≤ ε`. -/
theorem measureReal_sub_integral_ge_le_of_lipschitzWith_isGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [IsGaussian ν] {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ν.real {x | ε ≤ f x - ∫ y, f y ∂ν} ≤
      Real.exp (-ε ^ 2 / (2 * (K : ℝ) ^ 2 * ‖centeredCovarianceOperator ν‖)) := by
  let C : E →L[ℝ] E := centeredCovarianceOperator ν
  change ν.real {x | ε ≤ f x - ∫ y, f y ∂ν} ≤ Real.exp (-ε ^ 2 / (2 * (K : ℝ) ^ 2 * ‖C‖))
  by_cases hzero : ε = 0 ∨ (K : ℝ) = 0 ∨ ‖C‖ = 0
  · rcases hzero with rfl | hK0 | hC0
    · exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
    · exact (measureReal_mono (Set.subset_univ _)).trans (by simp [hK0])
    · exact (measureReal_mono (Set.subset_univ _)).trans (by simp [hC0])
  push Not at hzero
  rcases hzero with ⟨hε0, _, hC0⟩
  have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
  have hC_pos : 0 < ‖C‖ := lt_of_le_of_ne (norm_nonneg C) (Ne.symm hC0)
  have hC_posOp : C.IsPositive := isPositive_centeredCovarianceOperator (μ := ν)
  have hC_mem := centeredCovarianceOperator_mem_traceClass (IsGaussian.memLp_two_id (μ := ν))
  have hC_fin : C.nuclearENorm < ⊤ := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at hC_mem
  obtain ⟨s, b, lam, hb_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
      (C.isCompactOperator_of_nuclearENorm_ne_top hC_fin.ne) hC_posOp.isSymmetric
  have hC_apply (i : s) : C (b i) = lam i • b i := hb_coe ▸ (hev i).apply_eq_smul
  have hlam_nn (i : s) : 0 ≤ lam i := by
    have hi := hC_posOp.inner_nonneg_right (b i)
    rwa [hC_apply i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
      one_pow, mul_one] at hi
  have hlam_le (i : s) : lam i ≤ ‖C‖ := by
    simpa [hC_apply i, norm_smul, b.orthonormal.1 i, Real.norm_of_nonneg (hlam_nn i)] using
      C.le_opNorm (b i)
  have : Countable s := countable_of_hilbertBasis b
  let J := {i : s // 0 < lam i}
  classical
  obtain ⟨g_surj, hg_surj⟩ := exists_surjective_nat (Option J)
  let F_seq : ℕ → Finset J := fun n ↦ (Finset.range n).biUnion fun k ↦ (g_surj k).toFinset
  have hF_mono : Monotone F_seq := fun _ _ hmn ↦
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hmn)
  have hF_cov (i : J) : ∃ n, i ∈ F_seq n := by
    obtain ⟨k, hk⟩ := hg_surj (some i)
    exact ⟨k + 1, Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k), by simp [hk]⟩⟩
  let L_map (F : Finset J) : E →L[ℝ] EuclideanSpace ℝ F :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : F ↦ ℝ)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i : F ↦ (√(lam i.1))⁻¹ • innerSL ℝ (b i.1)
  let S_map (F : Finset J) (x : EuclideanSpace ℝ F) : E :=
    ν[id] + ∑ i : F, (√(lam i.1) * x i) • b i.1
  let g_F (F : Finset J) (z : E) : E := S_map F (L_map F (z - ν[id]))
  have h_law (F : Finset J) :
      ν.map (fun z ↦ L_map F (z - ν[id])) = stdGaussian (EuclideanSpace ℝ F) := by
    let ν₀ := ν.map (fun z ↦ z - ν[id])
    have hmap_eq : ν.map (fun z ↦ L_map F (z - ν[id])) = ν₀.map (L_map F) := by
      rw [Measure.map_map (L_map F).continuous.measurable (by fun_prop)]; rfl
    have hG : IsGaussian (ν₀.map (L_map F)) :=
      ((IsGaussian.hasGaussianLaw_id (μ := ν₀)).map_fun (L_map F)).isGaussian_map
    have hmean0 : (ν₀.map (L_map F))[id] = 0 := by
      rw [← hmap_eq, integral_map (by fun_prop) aestronglyMeasurable_id]
      have hpt (z : E) : id (L_map F (z - ν[id])) = L_map F (id z) - L_map F (ν[id]) :=
        map_sub _ _ _
      simp_rw [hpt]
      rw [integral_sub ((L_map F).integrable_comp IsGaussian.integrable_id)
          (integrable_const _)]
      simp only [id_eq]
      rw [(L_map F).integral_comp_id_comm IsGaussian.integrable_id, integral_const, probReal_univ,
        one_smul, sub_self]
    rw [hmap_eq]
    refine IsGaussian.ext_centeredCovarianceOperator (hmean0.trans integral_id_stdGaussian.symm) ?_
    rw [centeredCovarianceOperator_stdGaussian]
    ext x : 1; refine ext_inner_right ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.id_apply,
      inner_centeredCovarianceOperator_eq_integral IsGaussian.memLp_two_id, hmean0, ← hmap_eq,
      integral_map (by fun_prop) (by fun_prop)]
    simp only [sub_zero]
    have hL_in (u : EuclideanSpace ℝ F) (w : E) :
        ⟪L_map F w, u⟫_ℝ = ∑ i : F, (√(lam i.1)⁻¹ * u i) * ⟪b i.1, w⟫_ℝ := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [L_map, smul_eq_mul, RCLike.inner_apply]; ring
    simp_rw [hL_in x, hL_in y, Finset.sum_mul, Finset.mul_sum]
    have hm2 : MemLp (fun z : E ↦ z - ν[id]) 2 ν := IsGaussian.memLp_two_id.sub (memLp_const _)
    have hint_ij (i j : F) : Integrable (fun z ↦
        ((√(lam i.1)⁻¹ * x i) * ⟪b i.1, z - ν[id]⟫_ℝ) *
          ((√(lam j.1)⁻¹ * y j) * ⟪b j.1, z - ν[id]⟫_ℝ)) ν :=
      (((innerSL ℝ (b i.1)).comp_memLp' hm2).const_mul _).integrable_mul
        (((innerSL ℝ (b j.1)).comp_memLp' hm2).const_mul _)
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j,
      Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_ij i j]
    have hterm (i j : F) : ∫ z, ((√(lam i.1)⁻¹ * x i) * ⟪b i.1, z - ν[id]⟫_ℝ) *
        ((√(lam j.1)⁻¹ * y j) * ⟪b j.1, z - ν[id]⟫_ℝ) ∂ν = if i = j then x i * y j else 0 := by
      have hmul : (fun z : E ↦ ((√(lam i.1)⁻¹ * x i) * ⟪b i.1, z - ν[id]⟫_ℝ) *
          ((√(lam j.1)⁻¹ * y j) * ⟪b j.1, z - ν[id]⟫_ℝ)) = fun z ↦
            (√(lam i.1)⁻¹ * x i * (√(lam j.1)⁻¹ * y j)) *
              (⟪z - ν[id], b i.1⟫_ℝ * ⟪z - ν[id], b j.1⟫_ℝ) := by
        ext z; rw [real_inner_comm (b i.1), real_inner_comm (b j.1)]; ring
      rw [hmul, integral_const_mul,
        ← inner_centeredCovarianceOperator_eq_integral IsGaussian.memLp_two_id,
        hC_apply i.1, inner_smul_left, RCLike.conj_to_real]
      by_cases hij : i = j
      · subst hij
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i.1, one_pow, mul_one]
        simp only [↓reduceIte]
        have hsq : √(lam i.1)⁻¹ * √(lam i.1)⁻¹ * lam i.1 = 1 := by
          rw [Real.mul_self_sqrt (inv_nonneg.2 i.1.2.le), inv_mul_cancel₀ i.1.2.ne']
        calc √(lam i.1)⁻¹ * x i * (√(lam i.1)⁻¹ * y i) * lam i.1
            = (√(lam i.1)⁻¹ * √(lam i.1)⁻¹ * lam i.1) * (x i * y i) := by ring
          _ = x i * y i := by rw [hsq, one_mul]
      · rw [b.orthonormal.2 (fun h ↦ hij (Subtype.ext (Subtype.ext h))), mul_zero, mul_zero]
        simp only [hij, ↓reduceIte]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
  let M_lip : ℝ≥0 := Real.toNNReal √‖C‖
  have hM_coe : (M_lip : ℝ) = √‖C‖ := Real.coe_toNNReal _ (Real.sqrt_nonneg _)
  have hS_lip (F : Finset J) : LipschitzWith M_lip (S_map F) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hM_coe]
    have hdiff : S_map F x - S_map F y = ∑ i : F, (√(lam i.1) * (x i - y i)) • b i.1 := by
      simp only [S_map, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_smul, ← mul_sub]
    have horth : Orthonormal ℝ (fun i : F ↦ b i.1) :=
      b.orthonormal.comp _ fun _ _ h ↦ Subtype.ext (Subtype.ext h)
    have hnorm_sum (c : F → ℝ) : ‖∑ i : F, c i • b i.1‖ ^ 2 = ∑ i : F, c i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      simp_rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [horth.2 hj.symm])
        (fun h ↦ (h (Finset.mem_univ i)).elim), real_inner_self_eq_norm_sq, horth.1 i]
      ring
    have hsq : ‖S_map F x - S_map F y‖ ^ 2 ≤ ‖C‖ * ‖x - y‖ ^ 2 := by
      rw [hdiff, hnorm_sum, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hlam_nn i.1)]
      exact mul_le_mul_of_nonneg_right (hlam_le i.1) (sq_nonneg _)
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (x - y)),
      ← Real.sqrt_mul hC_pos.le]
    exact Real.sqrt_le_sqrt hsq
  have hg_eq (F : Finset J) (z : E) :
      g_F F z = ν[id] + ∑ i ∈ F, ⟪b i.1, z - ν[id]⟫_ℝ • b i.1 := by
    simp only [g_F, S_map, L_map, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply,
      smul_apply, innerSL_apply_apply, smul_eq_mul]
    congr 1; rw [← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 i.1.2).ne', one_mul]
  have hg_norm_le (F : Finset J) (z : E) : ‖g_F F z - ν[id]‖ ≤ ‖z - ν[id]‖ := by
    rw [hg_eq F z, add_sub_cancel_left, ← Finset.sum_coe_sort F]
    have horth : Orthonormal ℝ (fun i : F ↦ b i.1) :=
      b.orthonormal.comp _ fun _ _ h ↦ Subtype.ext (Subtype.ext h)
    have hnorm_sum (c : F → ℝ) : ‖∑ i : F, c i • b i.1‖ ^ 2 = ∑ i : F, c i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      simp_rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [horth.2 hj.symm])
        (fun h ↦ (h (Finset.mem_univ i)).elim), real_inner_self_eq_norm_sq, horth.1 i]
      ring
    have hsq : ‖∑ i : F, ⟪b i.1, z - ν[id]⟫_ℝ • b i.1‖ ^ 2 ≤ ‖z - ν[id]‖ ^ 2 := by
      let u := z - ν[id]
      let p := ∑ i : F, ⟪b i.1, u⟫_ℝ • b i.1
      have hsub_nn : 0 ≤ ‖u - p‖ ^ 2 := sq_nonneg _
      have hp_norm : ‖p‖ ^ 2 = ∑ i : F, ⟪b i.1, u⟫_ℝ ^ 2 := hnorm_sum _
      have hup : ⟪u, p⟫_ℝ = ∑ i : F, ⟪b i.1, u⟫_ℝ ^ 2 := by
        dsimp only [p]
        rw [inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right, real_inner_comm (b i.1) u, sq]
      rw [norm_sub_sq_real, hup, hp_norm] at hsub_nn
      dsimp only [p, u] at hp_norm hsub_nn
      linarith
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (z - ν[id]))]
    exact Real.sqrt_le_sqrt hsq
  have hae_conv : ∀ᵐ z ∂ν, Tendsto (fun n ↦ g_F (F_seq n) z) atTop (𝓝 z) := by
    have hae_all : ∀ᵐ z ∂ν, ∀ i : s, lam i ≤ 0 → ⟪b i, z - ν[id]⟫_ℝ = 0 := by
      refine ae_all_iff.2 fun i ↦ by_cases (fun hi : lam i ≤ 0 ↦ ?_)
        (fun hi ↦ ae_of_all _ fun _ h ↦ absurd h hi)
      have h0 : ∫ z : E, ⟪b i, z - ν[id]⟫_ℝ ^ 2 ∂ν = 0 := by
        have hi_int := inner_centeredCovarianceOperator_eq_integral
          (IsGaussian.memLp_two_id (μ := ν)) (b i) (b i)
        have hsq : (fun z : E ↦ ⟪b i, z - ν[id]⟫_ℝ ^ 2) =
            fun z ↦ ⟪z - ν[id], b i⟫_ℝ * ⟪z - ν[id], b i⟫_ℝ := by
          ext z; rw [real_inner_comm (b i), sq]
        rw [hsq, ← hi_int, hC_apply i, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
        exact le_antisymm hi (hlam_nn i)
      have hm_sub : MemLp (fun z : E ↦ ⟪b i, z - ν[id]⟫_ℝ) 2 ν :=
        (innerSL ℝ (b i)).comp_memLp'
          ((IsGaussian.memLp_two_id (μ := ν)).sub (memLp_const (ν[id])))
      have hint_sq : Integrable (fun z : E ↦ ⟪b i, z - ν[id]⟫_ℝ ^ 2) ν :=
        (hm_sub.integrable_mul hm_sub).congr (.of_forall fun _ ↦ (sq _).symm)
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).1 h0] with
        z hz
      exact fun _ ↦ sq_eq_zero_iff.1 hz
    filter_upwards [hae_all] with z hz
    have hsupp :
        Function.support (fun i : s ↦ ⟪b i, z - ν[id]⟫_ℝ • b i) ⊆ {i : s | 0 < lam i} := by
      intro i hi
      by_contra hle
      apply hi
      change ⟪b i, z - ν[id]⟫_ℝ • b i = 0
      rw [hz i (not_lt.1 hle), zero_smul]
    have hhas_s : HasSum (fun i : s ↦ ⟪b i, z - ν[id]⟫_ℝ • b i) (z - ν[id]) :=
      (b.hasSum_repr (z - ν[id])).congr_fun fun i ↦ by rw [b.repr_apply_apply]
    have hsum_J : HasSum (fun i : J ↦ ⟪b i.1, z - ν[id]⟫_ℝ • b i.1) (z - ν[id]) :=
      (hasSum_subtype_iff_of_support_subset hsupp).2 hhas_s
    have htend : Tendsto F_seq atTop atTop := Filter.tendsto_atTop.2 fun s₀ ↦ by
      choose N hN using fun i : s₀ ↦ hF_cov i.1
      exact Filter.eventually_atTop.2 ⟨s₀.attach.sup N, fun n hn i hi ↦
        hF_mono (le_trans (Finset.le_sup (Finset.mem_attach _ ⟨i, hi⟩)) hn) (hN ⟨i, hi⟩)⟩
    simpa [hg_eq] using (tendsto_const_nhds (x := ν[id])).add (hsum_J.comp htend)
  have hint_conv : Tendsto (fun n ↦ ∫ y, f (g_F (F_seq n) y) ∂ν) atTop (𝓝 (∫ y, f y ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ ‖f (ν[id])‖ + (K : ℝ) * ‖z - ν[id]‖)
      (fun n ↦ (hf.continuous.comp (by fun_prop : Continuous (g_F (F_seq n)))).aestronglyMeasurable)
      ((integrable_const _).add
        ((IsGaussian.integrable_id.sub (integrable_const _)).norm.const_mul _))
      (fun n ↦ ae_of_all _ fun z ↦ ?_)
      (hae_conv.mono fun z hz ↦ hf.continuous.continuousAt.tendsto.comp hz)
    calc ‖f (g_F (F_seq n) z)‖
        = ‖(f (g_F (F_seq n) z) - f (ν[id])) + f (ν[id])‖ := by ring_nf
      _ ≤ ‖f (g_F (F_seq n) z) - f (ν[id])‖ + ‖f (ν[id])‖ := norm_add_le _ _
      _ ≤ (K : ℝ) * ‖g_F (F_seq n) z - ν[id]‖ + ‖f (ν[id])‖ := by
          gcongr; simpa [dist_eq_norm] using hf.dist_le_mul (g_F (F_seq n) z) (ν[id])
      _ ≤ ‖f (ν[id])‖ + (K : ℝ) * ‖z - ν[id]‖ := by
          rw [add_comm]; gcongr; exact hg_norm_le _ _
  have hfin_bound (n : ℕ) (η : ℝ) (hη : 0 ≤ η) :
      ν.real {z | η ≤ f (g_F (F_seq n) z) - ∫ y, f (g_F (F_seq n) y) ∂ν} ≤
        Real.exp (-η ^ 2 / (2 * (K : ℝ) ^ 2 * ‖C‖)) := by
    let F := F_seq n
    have hstd := measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith (hf.comp (hS_lip F)) hη
    have hint_map : ∫ y, (f ∘ S_map F) y ∂stdGaussian (EuclideanSpace ℝ F) =
        ∫ y, f (g_F F y) ∂ν := by
      rw [← h_law F, integral_map (by fun_prop)
        (hf.continuous.comp (by fun_prop : Continuous (S_map F))).aestronglyMeasurable]; rfl
    have hmeas_set : MeasurableSet {x : EuclideanSpace ℝ F |
        η ≤ (f ∘ S_map F) x - ∫ y, f (g_F F y) ∂ν} :=
      measurableSet_le measurable_const
        ((hf.continuous.comp (by fun_prop)).measurable.sub measurable_const)
    have hmeas_L : Measurable fun z : E ↦ L_map F (z - ν[id]) := by fun_prop
    rw [hint_map, ← h_law F, Measure.real, Measure.map_apply hmeas_L hmeas_set] at hstd
    have hpre : (fun z ↦ L_map F (z - ν[id])) ⁻¹' {x |
        η ≤ (f ∘ S_map F) x - ∫ y, f (g_F F y) ∂ν} =
        {z | η ≤ f (g_F F z) - ∫ y, f (g_F F y) ∂ν} := by ext z; simp [g_F]
    have hden : 2 * ((K * M_lip : ℝ≥0) : ℝ) ^ 2 = 2 * (K : ℝ) ^ 2 * ‖C‖ := by
      rw [NNReal.coe_mul, hM_coe, mul_pow, Real.sq_sqrt hC_pos.le]; ring
    rwa [hpre, hden] at hstd
  have hdelta (δ : ℝ) (_ : 0 < δ) (hδε : δ < ε) :
      ν.real {x | ε ≤ f x - ∫ y, f y ∂ν} ≤ Real.exp (-(ε - δ) ^ 2 / (2 * (K : ℝ) ^ 2 * ‖C‖)) := by
    let A : Set E := {x | ε ≤ f x - ∫ y, f y ∂ν}
    let B (n : ℕ) : Set E := {z | ε - δ ≤ f (g_F (F_seq n) z) - ∫ y, f (g_F (F_seq n) y) ∂ν}
    let U (N : ℕ) : Set E := ⋂ n ≥ N, B n
    have hae_sub : ∀ᵐ z ∂ν, z ∈ A → z ∈ ⋃ N : ℕ, U N := by
      filter_upwards [hae_conv] with z hz hzA
      have hlt : ε - δ < f z - ∫ y, f y ∂ν := by
        have : ε ≤ f z - ∫ y, f y ∂ν := hzA; linarith
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (((hf.continuous.continuousAt.tendsto.comp hz).sub hint_conv).eventually (Ioi_mem_nhds hlt))
      exact Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 fun n hn ↦ (hN n hn).le⟩
    have hU_mono : Monotone U := fun _ _ hN _ hz ↦
      Set.mem_iInter₂.2 fun n hn ↦ Set.mem_iInter₂.1 hz n (hN.trans hn)
    have h_meas_le :
        ν A ≤ ENNReal.ofReal (Real.exp (-(ε - δ) ^ 2 / (2 * (K : ℝ) ^ 2 * ‖C‖))) :=
      calc ν A ≤ ν (⋃ N, U N) := measure_mono_ae hae_sub
        _ = ⨆ N, ν (U N) := hU_mono.measure_iUnion
        _ ≤ ENNReal.ofReal (Real.exp (-(ε - δ) ^ 2 / (2 * (K : ℝ) ^ 2 * ‖C‖))) := iSup_le fun N ↦
            (measure_mono (Set.iInter₂_subset N le_rfl)).trans <| by
              rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
              exact ENNReal.ofReal_le_ofReal (hfin_bound N (ε - δ) (sub_pos.2 hδε).le)
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h_meas_le
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds (f := 𝓝[>] (0 : ℝ)))
    (by simpa only [sub_zero] using ((by fun_prop : Continuous fun δ : ℝ ↦
      Real.exp (-(ε - δ) ^ 2 / (2 * (K : ℝ) ^ 2 * ‖C‖))).tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT hε_pos] with δ hδ
  exact hdelta δ hδ.1 hδ.2

end SeparableGaussianConcentration

/-! ### 4. Schur-Complement Regression, Whitening, and Residual Decomposition -/

section SchurComplement

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Schur-complement regression operator `M_V := K ∘L S_V ∘L K_V⁻¹` associated to an operator
`K : H →L[ℝ] H` and column family `V : Fin k → H`. -/
noncomputable def schurRegressionCLM {k : ℕ} (K : H →L[ℝ] H) (V : Fin k → H) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] H :=
  K ∘L HilbertQuasimatrix.synthesisCLM V ∘L
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i j ↦ ⟪V i, K (V j)⟫_ℝ)⁻¹

theorem schurRegressionCLM_def {k : ℕ} (K : H →L[ℝ] H) (V : Fin k → H) :
    schurRegressionCLM K V =
      K ∘L HilbertQuasimatrix.synthesisCLM V ∘L
        Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i j ↦ ⟪V i, K (V j)⟫_ℝ)⁻¹ := rfl

@[simp, grind =]
theorem schurRegressionCLM_apply {k : ℕ} (K : H →L[ℝ] H) (V : Fin k → H)
    (c : EuclideanSpace ℝ (Fin k)) :
    schurRegressionCLM K V c =
      K (HilbertQuasimatrix.synthesisCLM V
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i j ↦ ⟪V i, K (V j)⟫_ℝ)⁻¹ c)) := rfl

/-- Schur-complement residual operator `L₂ := id - M_V ∘L A_V : H →L[ℝ] H` projecting out the
`K`-correlated component along `V`. -/
noncomputable def schurResidualCLM {k : ℕ} (K : H →L[ℝ] H) (V : Fin k → H) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - schurRegressionCLM K V ∘L HilbertQuasimatrix.analysisCLM V

theorem schurResidualCLM_def {k : ℕ} (K : H →L[ℝ] H) (V : Fin k → H) :
    schurResidualCLM K V =
      ContinuousLinearMap.id ℝ H - schurRegressionCLM K V ∘L HilbertQuasimatrix.analysisCLM V := rfl

@[simp, grind =]
theorem schurResidualCLM_apply {k : ℕ} (K : H →L[ℝ] H) (V : Fin k → H) (z : H) :
    schurResidualCLM K V z = z - schurRegressionCLM K V (HilbertQuasimatrix.analysisCLM V z) := rfl

/-- Whitened `k × m` sketch matrix `(K_V⁻¹/² A_V (g j))_i` of `m` samples `g : Fin m → H`. -/
noncomputable def whitenedSketchMap {k m : ℕ} (K : H →L[ℝ] H) (V : Fin k → H)
    (g : Fin m → H) : Matrix (Fin k) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (Matrix.of fun a b ↦ ⟪V a, K (V b)⟫_ℝ))⁻¹
      (HilbertQuasimatrix.analysisCLM V (g j))) i

theorem whitenedSketchMap_def {k m : ℕ} (K : H →L[ℝ] H) (V : Fin k → H) (g : Fin m → H) :
    whitenedSketchMap K V g =
      Matrix.of fun i j ↦
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (Matrix.of fun a b ↦ ⟪V a, K (V b)⟫_ℝ))⁻¹
          (HilbertQuasimatrix.analysisCLM V (g j))) i := rfl

@[simp, grind =]
theorem whitenedSketchMap_apply {k m : ℕ} (K : H →L[ℝ] H) (V : Fin k → H)
    (g : Fin m → H) (i : Fin k) (j : Fin m) :
    whitenedSketchMap K V g i j =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (Matrix.of fun a b ↦ ⟪V a, K (V b)⟫_ℝ))⁻¹
        (HilbertQuasimatrix.analysisCLM V (g j))) i := rfl

/-- Continuous linear map assembling the `m` Schur-complement residuals
`(L₂ (g 0), …, L₂ (g (m - 1)))` in the Hilbert space `PiLp 2 (fun _ : Fin m ↦ H)`. -/
noncomputable def schurResidualPiCLM {k : ℕ} (K : H →L[ℝ] H) (V : Fin k → H) (m : ℕ) :
    (Fin m → H) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun j ↦ schurResidualCLM K V ∘L ContinuousLinearMap.proj j

theorem schurResidualPiCLM_def {k : ℕ} (K : H →L[ℝ] H) (V : Fin k → H) (m : ℕ) :
    schurResidualPiCLM K V m =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ H)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun j ↦ schurResidualCLM K V ∘L ContinuousLinearMap.proj j := rfl

@[simp, grind =]
theorem schurResidualPiCLM_apply {k m : ℕ} (K : H →L[ℝ] H) (V : Fin k → H)
    (g : Fin m → H) (j : Fin m) :
    schurResidualPiCLM K V m g j = schurResidualCLM K V (g j) := rfl

theorem measurable_whitenedSketchMap {k m : ℕ} [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (K : H →L[ℝ] H) (V : Fin k → H) :
    Measurable (whitenedSketchMap K V (m := m)) := by
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
  have hclm : Continuous fun g : Fin m → H ↦
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∘L
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (Matrix.of fun a b ↦ ⟪V a, K (V b)⟫_ℝ))⁻¹ ∘L
        HilbertQuasimatrix.analysisCLM V ∘L ContinuousLinearMap.proj j) g :=
    ContinuousLinearMap.continuous _
  exact hclm.measurable

/-- Second-moment bound along any direction `u` for the Schur-complement residual `L₂ z` of a
centered Gaussian vector `z ~ μ`: `∫ ⟪u, L₂ z⟫² ∂μ ≤ ‖K‖ * ‖u‖²`. -/
theorem integral_sq_inner_schurResidualCLM_le
    (μ : Measure H₁) [IsGaussian μ] (hμ_mean : μ[id] = 0)
    {k : ℕ} {V : Fin k → H₁}
    (hKV : (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ).PosDef) (u : H₁) :
    ∫ z : H₁, ⟪u, schurResidualCLM (covarianceOperator μ) V z⟫_ℝ ^ 2 ∂μ ≤
      ‖covarianceOperator μ‖ * ‖u‖ ^ 2 := by
  let K := covarianceOperator μ
  let K_V : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ ⟪V i, K (V j)⟫_ℝ
  let A_V := HilbertQuasimatrix.analysisCLM V
  let S_V := HilbertQuasimatrix.synthesisCLM V
  let M_V := schurRegressionCLM K V
  let L₂ := schurResidualCLM K V
  have hK_eq_c : K = centeredCovarianceOperator μ := by
    ext x; refine ext_inner_right ℝ fun y ↦ ?_
    rw [covarianceOperator_inner IsGaussian.memLp_two_id,
      inner_centeredCovarianceOperator_eq_integral IsGaussian.memLp_two_id, hμ_mean]
    simp [real_inner_comm]
  have hK_posOp : K.IsPositive := hK_eq_c ▸ isPositive_centeredCovarianceOperator (μ := μ)
  have hKV_unit : IsUnit K_V.det := (Matrix.isUnit_iff_isUnit_det _).1 hKV.isUnit
  have hKV_inv_symm : K_V⁻¹ᵀ = K_V⁻¹ := by rw [Matrix.transpose_nonsing_inv, hKV.isHermitian.isSymm]
  have hAK : A_V ∘L K ∘L S_V = Matrix.toEuclideanCLM (𝕜 := ℝ) K_V := by
    ext c r; dsimp only [K, K_V]; simp [A_V, S_V, Matrix.mulVec, dotProduct, mul_comm]
  let w : H₁ := S_V (Matrix.toEuclideanCLM (𝕜 := ℝ) K_V⁻¹ (A_V (K u)))
  have hinner_eq (z : H₁) : ⟪u, L₂ z⟫_ℝ = ⟪u - w, z⟫_ℝ := by
    have hM : ⟪u, M_V (A_V z)⟫_ℝ = ⟪w, z⟫_ℝ := by
      calc ⟪u, K (S_V (Matrix.toEuclideanCLM (𝕜 := ℝ) K_V⁻¹ (A_V z)))⟫_ℝ
          = ⟪K u, S_V (Matrix.toEuclideanCLM (𝕜 := ℝ) K_V⁻¹ (A_V z))⟫_ℝ :=
            (hK_posOp.isSymmetric u _).symm
        _ = ⟪A_V (K u), Matrix.toEuclideanCLM (𝕜 := ℝ) K_V⁻¹ (A_V z)⟫_ℝ :=
            HilbertQuasimatrix.inner_synthesisCLM_right _ _ _
        _ = ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) K_V⁻¹).adjoint (A_V (K u)), A_V z⟫_ℝ := by
            rw [ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) K_V⁻¹ (A_V (K u)), A_V z⟫_ℝ := by
            rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial,
              hKV_inv_symm]
        _ = ⟪w, z⟫_ℝ := (HilbertQuasimatrix.inner_synthesisCLM_left _ _ _).symm
    change ⟪u, z - M_V (A_V z)⟫_ℝ = ⟪u - w, z⟫_ℝ
    rw [inner_sub_right, inner_sub_left, hM]
  have hfn_sq : (fun z : H₁ ↦ ⟪u, L₂ z⟫_ℝ ^ 2) = fun z ↦ ⟪u - w, z⟫_ℝ * ⟪u - w, z⟫_ℝ := by
    ext z; rw [hinner_eq, sq]
  rw [hfn_sq, ← covarianceOperator_inner IsGaussian.memLp_two_id (u - w) (u - w)]
  have horth : ⟪w, K (u - w)⟫_ℝ = 0 := by
    rw [HilbertQuasimatrix.inner_synthesisCLM_left, map_sub, map_sub]
    change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) K_V⁻¹ (A_V (K u)),
      A_V (K u) - (A_V ∘L K ∘L S_V) (Matrix.toEuclideanCLM (𝕜 := ℝ) K_V⁻¹ (A_V (K u)))⟫_ℝ = 0
    rw [hAK]
    have heq : Matrix.toEuclideanCLM (𝕜 := ℝ) K_V
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K_V⁻¹ (A_V (K u))) = A_V (K u) := by
      ext i; simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K_V hKV_unit]
    rw [heq, sub_self, inner_zero_right]
  have hsplit : ⟪u, K u⟫_ℝ = ⟪u - w, K (u - w)⟫_ℝ + ⟪w, K w⟫_ℝ := by
    have h1 : u = (u - w) + w := (sub_add_cancel u w).symm
    conv_lhs => rw [h1, map_add, inner_add_left, inner_add_right, inner_add_right]
    have hsym : ⟪u - w, K w⟫_ℝ = ⟪w, K (u - w)⟫_ℝ :=
      (hK_posOp.isSymmetric (u - w) w).symm.trans (real_inner_comm w (K (u - w)))
    linarith [hsym, horth]
  have hle_K : ⟪u - w, K (u - w)⟫_ℝ ≤ ⟪u, K u⟫_ℝ := by linarith [hK_posOp.inner_nonneg_right w]
  rw [real_inner_comm (u - w)]
  calc ⟪u - w, K (u - w)⟫_ℝ ≤ ⟪u, K u⟫_ℝ := hle_K
    _ = ⟪K u, u⟫_ℝ := real_inner_comm _ _
    _ ≤ ‖K u‖ * ‖u‖ := real_inner_le_norm _ _
    _ ≤ (‖K‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (K.le_opNorm u) (norm_nonneg u)
    _ = ‖K‖ * ‖u‖ ^ 2 := by ring

/-- Second-moment Hilbert–Schmidt bound `∫ ‖T (L₂ z)‖² ∂μ ≤ ‖K‖ * ‖T‖_HS²` for a Hilbert–Schmidt
operator `T : H₁ →L[ℝ] H₂` composed with the Schur-complement residual `L₂`. -/
theorem integral_sq_norm_comp_schurResidualCLM_le
    (μ : Measure H₁) [IsGaussian μ] (hμ_mean : μ[id] = 0)
    {k : ℕ} {V : Fin k → H₁}
    (hKV : (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ).PosDef)
    {T : H₁ →L[ℝ] H₂} (hT : T.IsHilbertSchmidt) :
    ∫ z : H₁, ‖T (schurResidualCLM (covarianceOperator μ) V z)‖ ^ 2 ∂μ ≤
      ‖covarianceOperator μ‖ * T.hilbertSchmidtNorm ^ 2 := by
  let L₂ := schurResidualCLM (covarianceOperator μ) V
  let A := ContinuousLinearMap.adjoint T ∘L T
  have hA_pos : A.IsPositive := ContinuousLinearMap.isPositive_adjoint_comp_self T
  have hA_fin : A.nuclearENorm < ⊤ := hT.adjoint.nuclearENorm_comp_lt_top hT
  have hA_mem : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H₁ H₁).finiteSubmodule
      := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  obtain ⟨s, e, lam, he_coe, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    (A.isCompactOperator_of_nuclearENorm_ne_top hA_fin.ne) hA_pos.isSymmetric
  have : Countable s := countable_of_hilbertBasis e
  have hA_apply (i : s) : A (e i) = lam i • e i := he_coe ▸ (hev i).apply_eq_smul
  have hlam_nn (i : s) : 0 ≤ lam i := by
    have hi := hA_pos.inner_nonneg_right (e i)
    rwa [hA_apply i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i,
      one_pow, mul_one] at hi
  have hA_symm (u v : H₁) : ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ := hA_pos.isSymmetric u v
  have hT_sq (x : H₁) : ‖T x‖ ^ 2 = ∑' i : s, lam i * ⟪e i, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left]
    change ⟪A x, x⟫_ℝ = _
    rw [← (e.hasSum_inner_mul_inner (A x) x).tsum_eq]
    refine tsum_congr fun i ↦ ?_
    rw [hA_symm x (e i), hA_apply i, inner_smul_right, real_inner_comm (e i) x]; ring
  have hsum_lam : Summable lam :=
    (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hA_mem e).congr fun i ↦ by
      rw [hA_apply i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i,
        one_pow, mul_one, Real.norm_of_nonneg (hlam_nn i)]
  have htsum_lam : ∑' i : s, lam i = T.hilbertSchmidtNorm ^ 2 := by
    have hdiag (i : s) : lam i = ‖T (e i)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left]
      change lam i = ⟪A (e i), e i⟫_ℝ
      rw [hA_apply i, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        e.orthonormal.1 i, one_pow, mul_one]
    simp_rw [hdiag]
    rw [T.sq_hilbertSchmidtNorm e, ContinuousLinearMap.hilbertSchmidtEnergy_def,
      ENNReal.tsum_toReal_eq fun _ ↦ (ENNReal.pow_lt_top eNorm_lt_top).ne]
    refine tsum_congr fun i ↦ ?_
    rw [ENNReal.toReal_pow, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hint_L2 : Integrable (fun z : H₁ ↦ ‖T (L₂ z)‖ ^ 2) μ :=
    have hm := (T ∘L L₂).comp_memLp' (IsGaussian.memLp_two_id (μ := μ))
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have hint_inner (i : s) : Integrable (fun z : H₁ ↦ ⟪e i, L₂ z⟫_ℝ ^ 2) μ := by
    have hm := ((innerSL ℝ (e i)).comp L₂).comp_memLp' (IsGaussian.memLp_two_id (μ := μ))
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have hofReal_eq (z : H₁) :
      ENNReal.ofReal (‖T (L₂ z)‖ ^ 2) = ∑' i : s, ENNReal.ofReal (lam i * ⟪e i, L₂ z⟫_ℝ ^ 2) := by
    have hsumm : Summable fun i : s ↦ lam i * ⟪e i, L₂ z⟫_ℝ ^ 2 := by
      have h1 : Summable fun i : s ↦ ‖e.repr (A (L₂ z)) i * e.repr (L₂ z) i‖ := by
        simpa [e.repr_apply_apply] using e.summable_norm_inner_mul_norm (e.repr (L₂ z)) (A (L₂ z))
      refine h1.congr fun i ↦ ?_
      rw [e.repr_apply_apply, e.repr_apply_apply, real_inner_comm (A (L₂ z)) (e i),
        hA_symm (L₂ z) (e i), hA_apply i, inner_smul_right, real_inner_comm (e i) (L₂ z)]
      have hnn : 0 ≤ lam i * ⟪e i, L₂ z⟫_ℝ * ⟪e i, L₂ z⟫_ℝ := by
        rw [mul_assoc, ← sq]; exact mul_nonneg (hlam_nn i) (sq_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      ring
    rw [hT_sq (L₂ z), ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hlam_nn i) (sq_nonneg _))
      hsumm]
  have hl_le : ∫⁻ z : H₁, ENNReal.ofReal (‖T (L₂ z)‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (‖covarianceOperator μ‖ * T.hilbertSchmidtNorm ^ 2) := by
    simp_rw [hofReal_eq]
    rw [lintegral_tsum fun i ↦ (by fun_prop : Measurable fun z : H₁ ↦
        ENNReal.ofReal (lam i * ⟪e i, L₂ z⟫_ℝ ^ 2)).aemeasurable]
    calc ∑' i : s, ∫⁻ z : H₁, ENNReal.ofReal (lam i * ⟪e i, L₂ z⟫_ℝ ^ 2) ∂μ
        = ∑' i : s, ENNReal.ofReal (lam i) * ∫⁻ z : H₁, ENNReal.ofReal (⟪e i, L₂ z⟫_ℝ ^ 2) ∂μ := by
            refine tsum_congr fun i ↦ ?_
            simp_rw [ENNReal.ofReal_mul (hlam_nn i)]
            exact lintegral_const_mul _ (by fun_prop)
      _ ≤ ∑' i : s, ENNReal.ofReal (lam i) *
            ENNReal.ofReal (‖covarianceOperator μ‖ * ‖e i‖ ^ 2) := by
            refine tsum_le_tsum fun i ↦ mul_le_mul_right (by
              rw [← ofReal_integral_eq_lintegral_ofReal (hint_inner i)
                (.of_forall fun _ ↦ sq_nonneg _)]
              exact ENNReal.ofReal_le_ofReal
                (integral_sq_inner_schurResidualCLM_le μ hμ_mean hKV (e i))) _
      _ = ENNReal.ofReal (‖covarianceOperator μ‖ * T.hilbertSchmidtNorm ^ 2) := by
            have hnorm1 (i : s) : ‖e i‖ ^ 2 = 1 := by rw [e.orthonormal.1 i, one_pow]
            simp_rw [hnorm1, mul_one, ← ENNReal.ofReal_mul (hlam_nn _),
              mul_comm (lam _) ‖covarianceOperator μ‖]
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (norm_nonneg _) (hlam_nn i))
              (hsum_lam.mul_left _), tsum_mul_left, htsum_lam]
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hint_L2 (.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hl_le

omit [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [SecondCountableTopology H₁] [BorelSpace H₁] in
private lemma map_eval_pi_const (μ : Measure H₁) [IsProbabilityMeasure μ] {m : ℕ} (j : Fin m) :
    (Measure.pi fun _ : Fin m ↦ μ).map (fun g ↦ g j) = μ :=
  (measurePreserving_eval (fun _ : Fin m ↦ μ) j).map_eq

omit [CompleteSpace H₁] [SecondCountableTopology H₁] [BorelSpace H₁] in
private lemma hasGaussianLaw_pi_eval (μ : Measure H₁) [IsGaussian μ] {m : ℕ} (j : Fin m) :
    HasGaussianLaw (fun g : Fin m → H₁ ↦ g j) (Measure.pi fun _ : Fin m ↦ μ) :=
  { aemeasurable := (measurable_pi_apply j).aemeasurable
    isGaussian_map := by rw [map_eval_pi_const μ j]; infer_instance }

private lemma hasGaussianLaw_pi_id (μ : Measure H₁) [IsGaussian μ] {m : ℕ} :
    HasGaussianLaw (id : (Fin m → H₁) → Fin m → H₁) (Measure.pi fun _ : Fin m ↦ μ) :=
  (iIndepFun_pi (X := fun _ : Fin m ↦ id) fun _ ↦ aemeasurable_id).hasGaussianLaw
    (hasGaussianLaw_pi_eval μ)

private lemma integral_pi_id_eq_zero (μ : Measure H₁) [IsGaussian μ] (hμ_mean : μ[id] = 0)
    {m : ℕ} : ∫ g, g ∂(Measure.pi fun _ : Fin m ↦ μ) = 0 := by
  ext j
  change (ContinuousLinearMap.proj (R := ℝ) j) (∫ g, g ∂(Measure.pi fun _ : Fin m ↦ μ)) = 0
  rw [← (ContinuousLinearMap.proj (R := ℝ) j).integral_comp_id_comm
    (hasGaussianLaw_pi_id μ).integrable]
  change ∫ g, id (g j) ∂(Measure.pi fun _ : Fin m ↦ μ) = 0
  rw [← integral_map (measurable_pi_apply j).aemeasurable
    (aestronglyMeasurable_id (μ := (Measure.pi fun _ : Fin m ↦ μ).map fun g ↦ g j)),
    map_eval_pi_const μ j, hμ_mean]

/-- Pushing `m` i.i.d. centered Gaussian samples `g ~ μ^⊗m` forward by the whitened sketch map
`whitenedSketchMap (covarianceOperator μ) V` produces the standard Gaussian matrix law
`stdGaussianMatrix k m`. -/
theorem map_whitenedSketchMap_eq_stdGaussianMatrix
    (μ : Measure H₁) [IsGaussian μ] (hμ_mean : μ[id] = 0)
    {k m : ℕ} {V : Fin k → H₁}
    (hKV : (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ).PosDef) :
    (Measure.pi fun _ : Fin m ↦ μ).map (whitenedSketchMap (covarianceOperator μ) V) =
      TauCeti.Probability.stdGaussianMatrix k m := by
  let K := covarianceOperator μ
  let K_V : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ ⟪V i, K (V j)⟫_ℝ
  let A_V := HilbertQuasimatrix.analysisCLM V
  let S_V := HilbertQuasimatrix.synthesisCLM V
  let R_K := CFC.sqrt K_V
  let R_K_inv := R_K⁻¹
  let W_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) R_K_inv ∘L A_V
  have hRK_mul : R_K * R_K = K_V := CFC.sqrt_mul_sqrt_self K_V hKV.posSemidef.nonneg
  have hKV_isUnit : IsUnit K_V := hKV.isUnit
  have hRK_det : IsUnit R_K.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_of_mul_isUnit_left (hRK_mul.symm ▸ hKV_isUnit))
  have hinv_RK : R_K_inv * R_K = 1 := Matrix.nonsing_inv_mul R_K hRK_det
  have hRK_symm : R_Kᵀ = R_K :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg K_V)).isHermitian.isSymm
  have hRK_inv_symm : R_K_invᵀ = R_K_inv := by rw [Matrix.transpose_nonsing_inv, hRK_symm]
  have hAK : A_V ∘L K ∘L S_V = Matrix.toEuclideanCLM (𝕜 := ℝ) K_V := by
    ext c r; simp [A_V, S_V, K_V, Matrix.mulVec, dotProduct, mul_comm]
  let P_gp : Measure (Fin m → H₁) := Measure.pi fun _ ↦ μ
  have hP_eval_map (j : Fin m) : P_gp.map (fun g ↦ g j) = μ := map_eval_pi_const μ j
  have hP_eval_gauss (j : Fin m) := hasGaussianLaw_pi_eval μ j
  have hP_gauss : HasGaussianLaw id P_gp := hasGaussianLaw_pi_id μ
  have hP_mean0 : ∫ g, g ∂P_gp = 0 := integral_pi_id_eq_zero μ hμ_mean
  let Ω₁_clm : (Fin m → H₁) →L[ℝ] EuclideanSpace ℝ (Fin k × Fin m) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun q : Fin k × Fin m ↦
        (EuclideanSpace.proj q.1 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∘L W_clm ∘L
          ContinuousLinearMap.proj q.2
  let e_w (i : Fin k) : H₁ :=
    S_V (Matrix.toEuclideanCLM (𝕜 := ℝ) R_K_inv (EuclideanSpace.single i 1))
  have hW_in (i : Fin k) (u : H₁) : (W_clm u) i = ⟪e_w i, u⟫_ℝ := by
    simp only [W_clm, ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply_apply,
      A_V, HilbertQuasimatrix.analysisCLM_apply, e_w, S_V,
      HilbertQuasimatrix.synthesisCLM_apply, sum_inner, inner_smul_left, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsym : R_K_inv r i = R_K_inv i r := by
      rw [← Matrix.transpose_apply R_K_inv i r, hRK_inv_symm]
    simp [hsym]
  have hΩ₁_eucl : P_gp.map Ω₁_clm = stdGaussian (EuclideanSpace ℝ (Fin k × Fin m)) := by
    have hG_eucl : IsGaussian (P_gp.map Ω₁_clm) := (hP_gauss.map_fun Ω₁_clm).isGaussian_map
    have hmean : (P_gp.map Ω₁_clm)[id] = 0 := by
      rw [integral_map Ω₁_clm.continuous.aemeasurable aestronglyMeasurable_id]
      change ∫ g, Ω₁_clm g ∂P_gp = 0
      rw [Ω₁_clm.integral_comp_id_comm hP_gauss.integrable, hP_mean0, map_zero]
    refine IsGaussian.ext_centeredCovarianceOperator (hmean.trans integral_id_stdGaussian.symm) ?_
    rw [centeredCovarianceOperator_stdGaussian]
    ext x : 1; refine ext_inner_right ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.id_apply,
      inner_centeredCovarianceOperator_eq_integral IsGaussian.memLp_two_id, hmean,
      integral_map Ω₁_clm.continuous.aemeasurable (by fun_prop)]
    simp only [sub_zero]
    have hcov_e (i₁ i₂ : Fin k) (j₁ j₂ : Fin m) :
        ∫ g, (W_clm (g j₁)) i₁ * (W_clm (g j₂)) i₂ ∂P_gp =
          if (i₁, j₁) = (i₂, j₂) then 1 else 0 := by
      by_cases hj : j₁ = j₂
      · subst hj
        have hmap : ∫ g, (W_clm (g j₁)) i₁ * (W_clm (g j₁)) i₂ ∂P_gp =
            ∫ u, (W_clm u) i₁ * (W_clm u) i₂ ∂μ := by
          rw [← hP_eval_map j₁, integral_map (measurable_pi_apply j₁).aemeasurable
            (((EuclideanSpace.proj i₁ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).comp W_clm).continuous.mul
              ((EuclideanSpace.proj i₂ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).comp
                W_clm).continuous).aestronglyMeasurable]
        have hcomp : ∫ u, (W_clm u) i₁ * (W_clm u) i₂ ∂μ = ⟪K (e_w i₁), e_w i₂⟫_ℝ := by
          simp_rw [hW_in]
          rw [← covarianceOperator_inner IsGaussian.memLp_two_id]
        rw [hmap, hcomp]
        have h1 : ⟪K (e_w i₁), e_w i₂⟫_ℝ = if i₁ = i₂ then 1 else 0 := by
          rw [real_inner_comm]
          dsimp only [e_w]
          rw [HilbertQuasimatrix.inner_synthesisCLM_left]
          change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) R_K_inv (EuclideanSpace.single i₂ 1),
            (A_V ∘L K ∘L S_V)
              (Matrix.toEuclideanCLM (𝕜 := ℝ) R_K_inv (EuclideanSpace.single i₁ 1))⟫_ℝ = _
          rw [hAK]
          have hmul_id : (Matrix.toEuclideanCLM (𝕜 := ℝ) R_K_inv).adjoint ∘L
              Matrix.toEuclideanCLM (𝕜 := ℝ) K_V ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) R_K_inv =
              ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) := by
            rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial,
              hRK_inv_symm]
            ext c r
            have h11 : R_K_inv * (K_V * R_K_inv) = 1 := by
              rw [← hRK_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv_RK,
                Matrix.one_mul, Matrix.mul_nonsing_inv _ hRK_det]
            simp [Matrix.mulVec_mulVec, h11]
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
            ← ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_assoc, hmul_id,
            ContinuousLinearMap.id_apply, EuclideanSpace.inner_single_left]
          simp [eq_comm]
        rw [h1]; by_cases hi : i₁ = i₂ <;> simp [hi]
      · let φ₁ := (EuclideanSpace.proj i₁ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∘L W_clm
        let φ₂ := (EuclideanSpace.proj i₂ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∘L W_clm
        have hind : IndepFun (fun g : Fin m → H₁ ↦ φ₁ (g j₁))
            (fun g : Fin m → H₁ ↦ φ₂ (g j₂)) P_gp :=
          ((iIndepFun_pi (X := fun _ : Fin m ↦ id) fun _ ↦ aemeasurable_id).indepFun
            hj).comp φ₁.continuous.measurable φ₂.continuous.measurable
        have hG₁ := (hP_eval_gauss j₁).map_fun φ₁
        have hG₂ := (hP_eval_gauss j₂).map_fun φ₂
        have hm0 : ∫ g, φ₁ (g j₁) ∂P_gp = 0 := by
          have hmap : ∫ g, φ₁ (g j₁) ∂P_gp = ∫ u, φ₁ u ∂μ := by
            rw [← hP_eval_map j₁, integral_map (measurable_pi_apply j₁).aemeasurable
              φ₁.continuous.aestronglyMeasurable]
          rw [hmap, φ₁.integral_comp_id_comm IsGaussian.integrable_id]
          change φ₁ (μ[id]) = 0
          rw [hμ_mean, map_zero]
        change ∫ g, φ₁ (g j₁) * φ₂ (g j₂) ∂P_gp = _
        rw [hind.integral_fun_mul_eq_mul_integral hG₁.integrable.aestronglyMeasurable
          hG₂.integrable.aestronglyMeasurable, hm0, zero_mul]
        simp [hj]
    simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hL_sum (u : EuclideanSpace ℝ (Fin k × Fin m)) (g : Fin m → H₁) :
        ∑ q : Fin k × Fin m, u q * Ω₁_clm g q =
          ∑ q : Fin k × Fin m, u q * (W_clm (g q.2)) q.1 :=
      Finset.sum_congr rfl fun q _ ↦ by simp [Ω₁_clm]
    simp_rw [hL_sum x, hL_sum y, Finset.sum_mul, Finset.mul_sum]
    have hint_q (q₁ q₂ : Fin k × Fin m) : Integrable (fun g ↦
        (x q₁ * (W_clm (g q₁.2)) q₁.1) * (y q₂ * (W_clm (g q₂.2)) q₂.1)) P_gp :=
      (((hP_eval_gauss q₁.2).map_fun ((EuclideanSpace.proj q₁.1 :
        EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∘L W_clm)).memLp_two.const_mul _).integrable_mul
        (((hP_eval_gauss q₂.2).map_fun ((EuclideanSpace.proj q₂.1 :
          EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∘L W_clm)).memLp_two.const_mul _)
    rw [integral_finsetSum _ fun q₁ _ ↦ integrable_finsetSum _ fun q₂ _ ↦ hint_q q₁ q₂,
      Finset.sum_congr rfl fun q₁ _ ↦ integral_finsetSum _ fun q₂ _ ↦ hint_q q₁ q₂]
    have hterm_q (q₁ q₂ : Fin k × Fin m) :
        ∫ g, (x q₁ * (W_clm (g q₁.2)) q₁.1) * (y q₂ * (W_clm (g q₂.2)) q₂.1) ∂P_gp =
          if q₁ = q₂ then x q₁ * y q₂ else 0 := by
      have hmul : (fun g : Fin m → H₁ ↦
          (x q₁ * (W_clm (g q₁.2)) q₁.1) * (y q₂ * (W_clm (g q₂.2)) q₂.1)) =
          fun g ↦ (x q₁ * y q₂) * ((W_clm (g q₁.2)) q₁.1 * (W_clm (g q₂.2)) q₂.1) := by
        ext g; ring
      rw [hmul, integral_const_mul, hcov_e q₁.1 q₂.1 q₁.2 q₂.2]
      by_cases hq : q₁ = q₂
      · subst hq; simp
      · simp [hq]
    simp only [hterm_q, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
  let inv_eucl : EuclideanSpace ℝ (Fin k × Fin m) → Matrix (Fin k) (Fin m) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ x (i, j)
  have hΩ₁_comp : whitenedSketchMap K V (m := m) = inv_eucl ∘ Ω₁_clm := by
    ext g i j; simp [inv_eucl, Ω₁_clm, W_clm, A_V, R_K_inv, R_K, K_V]
  let e_eucl := TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix k m
  change P_gp.map (whitenedSketchMap K V) = _
  rw [hΩ₁_comp, ← Measure.map_map (by fun_prop) Ω₁_clm.continuous.measurable, hΩ₁_eucl,
    ← e_eucl.map_eq, Measure.map_map (by fun_prop) e_eucl.measurable]
  convert Measure.map_id
  ext M i j; rfl

/-- Under `g ~ μ^⊗m` with centered Gaussian `μ`, the whitened sketch matrix
`whitenedSketchMap (covarianceOperator μ) V g` and the Schur-complement residual vector
`schurResidualPiCLM (covarianceOperator μ) V m g` are independent. -/
theorem indepFun_whitenedSketchMap_schurResidualPiCLM
    (μ : Measure H₁) [IsGaussian μ] (hμ_mean : μ[id] = 0)
    {k m : ℕ} {V : Fin k → H₁}
    (hKV : (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ).PosDef) :
    IndepFun (whitenedSketchMap (covarianceOperator μ) V (m := m))
      (schurResidualPiCLM (covarianceOperator μ) V m) (Measure.pi fun _ : Fin m ↦ μ) := by
  let K := covarianceOperator μ
  let K_V : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ ⟪V i, K (V j)⟫_ℝ
  let A_V := HilbertQuasimatrix.analysisCLM V
  let S_V := HilbertQuasimatrix.synthesisCLM V
  let L₂ := schurResidualCLM K V
  let R_K := CFC.sqrt K_V
  let R_K_inv := R_K⁻¹
  let W_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) R_K_inv ∘L A_V
  have hRK_symm : R_Kᵀ = R_K :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg K_V)).isHermitian.isSymm
  have hRK_inv_symm : R_K_invᵀ = R_K_inv := by rw [Matrix.transpose_nonsing_inv, hRK_symm]
  have hKV_unit : IsUnit K_V.det := (Matrix.isUnit_iff_isUnit_det _).1 hKV.isUnit
  have hAK : A_V ∘L K ∘L S_V = Matrix.toEuclideanCLM (𝕜 := ℝ) K_V := by
    ext c r; simp [A_V, S_V, K_V, Matrix.mulVec, dotProduct, mul_comm]
  have hL₂_comp : L₂ ∘L K ∘L S_V = 0 := by
    ext c
    simp only [L₂, schurResidualCLM_def, schurRegressionCLM_def, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc, sub_apply,
      ContinuousLinearMap.comp_apply, zero_apply]
    change K (S_V c) - K (S_V (Matrix.toEuclideanCLM (𝕜 := ℝ) K_V⁻¹ ((A_V ∘L K ∘L S_V) c))) = 0
    rw [hAK]
    have heq : Matrix.toEuclideanCLM (𝕜 := ℝ) K_V⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) K_V c) = c := by
      ext i; simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul K_V hKV_unit]
    rw [heq, sub_self]
  let P_gp : Measure (Fin m → H₁) := Measure.pi fun _ ↦ μ
  have hP_eval_map (j : Fin m) : P_gp.map (fun g ↦ g j) = μ := map_eval_pi_const μ j
  have hP_eval_gauss (j : Fin m) := hasGaussianLaw_pi_eval μ j
  have hP_gauss : HasGaussianLaw id P_gp := hasGaussianLaw_pi_id μ
  have hP_mean0 : ∫ g, g ∂P_gp = 0 := integral_pi_id_eq_zero μ hμ_mean
  let Ω₁_clm : (Fin m → H₁) →L[ℝ] EuclideanSpace ℝ (Fin k × Fin m) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun q : Fin k × Fin m ↦
        (EuclideanSpace.proj q.1 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∘L W_clm ∘L
          ContinuousLinearMap.proj q.2
  let X₂_clm := schurResidualPiCLM K V m
  let e_w (i : Fin k) : H₁ :=
    S_V (Matrix.toEuclideanCLM (𝕜 := ℝ) R_K_inv (EuclideanSpace.single i 1))
  have hW_in (i : Fin k) (u : H₁) : (W_clm u) i = ⟪e_w i, u⟫_ℝ := by
    simp only [W_clm, ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply_apply,
      A_V, HilbertQuasimatrix.analysisCLM_apply, e_w, S_V,
      HilbertQuasimatrix.synthesisCLM_apply, sum_inner, inner_smul_left, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsym : R_K_inv r i = R_K_inv i r := by
      rw [← Matrix.transpose_apply R_K_inv i r, hRK_inv_symm]
    simp [hsym]
  have h_eucl_ind : IndepFun Ω₁_clm X₂_clm P_gp := by
    refine (hP_gauss.map_fun (Ω₁_clm.prod X₂_clm)).indepFun_of_covariance_inner fun x y ↦ ?_
    have hG₁ : HasGaussianLaw (fun g ↦ ⟪x, Ω₁_clm g⟫_ℝ) P_gp :=
      (hP_gauss.map_fun Ω₁_clm).map_fun (innerSL ℝ x)
    have hG₂ : HasGaussianLaw (fun g ↦ ⟪y, X₂_clm g⟫_ℝ) P_gp :=
      (hP_gauss.map_fun X₂_clm).map_fun (innerSL ℝ y)
    have hm1 : ∫ g, ⟪x, Ω₁_clm g⟫_ℝ ∂P_gp = 0 := by
      change ∫ g, ((innerSL ℝ x).comp Ω₁_clm) g ∂P_gp = 0
      rw [((innerSL ℝ x).comp Ω₁_clm).integral_comp_id_comm hP_gauss.integrable, hP_mean0, map_zero]
    have hm2 : ∫ g, ⟪y, X₂_clm g⟫_ℝ ∂P_gp = 0 := by
      change ∫ g, ((innerSL ℝ y).comp X₂_clm) g ∂P_gp = 0
      rw [((innerSL ℝ y).comp X₂_clm).integral_comp_id_comm hP_gauss.integrable, hP_mean0, map_zero]
    change cov[fun g ↦ ⟪x, Ω₁_clm g⟫_ℝ, fun g ↦ ⟪y, X₂_clm g⟫_ℝ; P_gp] = 0
    rw [covariance_eq_sub hG₁.memLp_two hG₂.memLp_two, hm1, hm2]
    simp only [mul_zero, sub_zero]
    have hL1 (g : Fin m → H₁) :
        ⟪x, Ω₁_clm g⟫_ℝ = ∑ q : Fin k × Fin m, x q * ⟪e_w q.1, g q.2⟫_ℝ := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, Ω₁_clm, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply, WithLp.ofLp_toLp,
        ContinuousLinearMap.pi_apply, PiLp.proj_apply, ContinuousLinearMap.proj_apply, hW_in]
      ring
    have hL2 (g : Fin m → H₁) :
        ⟪y, X₂_clm g⟫_ℝ = ∑ j : Fin m, ⟪ContinuousLinearMap.adjoint L₂ (y j), g j⟫_ℝ := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [X₂_clm, schurResidualPiCLM_apply]
      rw [← ContinuousLinearMap.adjoint_inner_left]
    simp_rw [Pi.mul_apply, hL1, hL2, Finset.sum_mul, Finset.mul_sum]
    have hint_qj (q : Fin k × Fin m) (j : Fin m) : Integrable (fun g ↦
        (x q * ⟪e_w q.1, g q.2⟫_ℝ) * ⟪ContinuousLinearMap.adjoint L₂ (y j), g j⟫_ℝ) P_gp :=
      (((hP_eval_gauss q.2).map_fun (innerSL ℝ (e_w q.1))).memLp_two.const_mul _).integrable_mul
        (((hP_eval_gauss j).map_fun (innerSL ℝ (ContinuousLinearMap.adjoint L₂ (y j)))).memLp_two)
    rw [integral_finsetSum _ fun q _ ↦ integrable_finsetSum _ fun j _ ↦ hint_qj q j]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_qj q j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmul : (fun g : Fin m → H₁ ↦ (x q * ⟪e_w q.1, g q.2⟫_ℝ) *
        ⟪ContinuousLinearMap.adjoint L₂ (y j), g j⟫_ℝ) =
        fun g : Fin m → H₁ ↦
          x q * (⟪e_w q.1, g q.2⟫_ℝ * ⟪ContinuousLinearMap.adjoint L₂ (y j), g j⟫_ℝ) := by
      ext g; ring
    rw [hmul, integral_const_mul]
    by_cases hqj : q.2 = j
    · subst hqj
      have hmap : ∫ g, ⟪e_w q.1, g q.2⟫_ℝ *
          ⟪ContinuousLinearMap.adjoint L₂ (y q.2), g q.2⟫_ℝ ∂P_gp =
          ∫ z, ⟪e_w q.1, z⟫_ℝ * ⟪ContinuousLinearMap.adjoint L₂ (y q.2), z⟫_ℝ ∂μ := by
        rw [← hP_eval_map q.2, integral_map (measurable_pi_apply q.2).aemeasurable
          ((innerSL ℝ (e_w q.1)).continuous.mul
            (innerSL ℝ (ContinuousLinearMap.adjoint L₂ (y q.2))).continuous).aestronglyMeasurable]
      have hcomp : ∫ z : H₁, ⟪e_w q.1, z⟫_ℝ * ⟪ContinuousLinearMap.adjoint L₂ (y q.2), z⟫_ℝ ∂μ =
          ⟪K (e_w q.1), ContinuousLinearMap.adjoint L₂ (y q.2)⟫_ℝ := by
        rw [← covarianceOperator_inner IsGaussian.memLp_two_id]
      rw [hmap, hcomp, ContinuousLinearMap.adjoint_inner_right]
      have h0 : L₂ (K (e_w q.1)) = 0 := by
        change (L₂ ∘L K ∘L S_V)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) R_K_inv (EuclideanSpace.single q.1 1)) = 0
        rw [hL₂_comp, zero_apply]
      rw [h0, inner_zero_left, mul_zero]
    · have hind : IndepFun (fun g : Fin m → H₁ ↦ ⟪e_w q.1, g q.2⟫_ℝ)
          (fun g : Fin m → H₁ ↦ ⟪ContinuousLinearMap.adjoint L₂ (y j), g j⟫_ℝ) P_gp :=
        ((iIndepFun_pi (X := fun _ : Fin m ↦ id) fun _ ↦ aemeasurable_id).indepFun
          hqj).comp (innerSL ℝ (e_w q.1)).continuous.measurable
          (innerSL ℝ (ContinuousLinearMap.adjoint L₂ (y j))).continuous.measurable
      have hA := (hP_eval_gauss q.2).map_fun (innerSL ℝ (e_w q.1))
      have hB := (hP_eval_gauss j).map_fun (innerSL ℝ (ContinuousLinearMap.adjoint L₂ (y j)))
      have h0A : ∫ g, ⟪e_w q.1, g q.2⟫_ℝ ∂P_gp = 0 := by
        have hmap : ∫ g, ⟪e_w q.1, g q.2⟫_ℝ ∂P_gp = ∫ z, ⟪e_w q.1, z⟫_ℝ ∂μ := by
          rw [← hP_eval_map q.2, integral_map (measurable_pi_apply q.2).aemeasurable
            (innerSL ℝ (e_w q.1)).continuous.aestronglyMeasurable]
        rw [hmap]
        change ∫ z : H₁, (innerSL ℝ (e_w q.1)) z ∂μ = 0
        rw [(innerSL ℝ (e_w q.1)).integral_comp_id_comm IsGaussian.integrable_id]
        change (innerSL ℝ (e_w q.1)) (μ[id]) = 0
        rw [hμ_mean, map_zero]
      rw [hind.integral_fun_mul_eq_mul_integral hA.integrable.aestronglyMeasurable
        hB.integrable.aestronglyMeasurable, h0A, zero_mul, mul_zero]
  let inv_eucl : EuclideanSpace ℝ (Fin k × Fin m) → Matrix (Fin k) (Fin m) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ x (i, j)
  have hΩ₁_comp : whitenedSketchMap K V (m := m) = inv_eucl ∘ Ω₁_clm := by
    ext g i j; simp [inv_eucl, Ω₁_clm, W_clm, A_V, R_K_inv, R_K, K_V]
  change IndepFun (whitenedSketchMap K V) X₂_clm P_gp
  rw [hΩ₁_comp]
  exact h_eucl_ind.comp (by fun_prop : Measurable inv_eucl) measurable_id

/-- The law `ν₂` of the `m`-tuple Schur-complement residual
`schurResidualPiCLM (covarianceOperator μ) V m` under `μ^⊗m` is a centered Gaussian measure on
`PiLp 2 (fun _ : Fin m ↦ H₁)` whose centered covariance operator has norm at most
`‖covarianceOperator μ‖`. -/
theorem opNorm_centeredCovarianceOperator_map_schurResidualPiCLM_le
    (μ : Measure H₁) [IsGaussian μ] (hμ_mean : μ[id] = 0)
    {k m : ℕ} {V : Fin k → H₁}
    (hKV : (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ).PosDef) :
    let ν₂ := (Measure.pi fun _ : Fin m ↦ μ).map (schurResidualPiCLM (covarianceOperator μ) V m)
    IsGaussian ν₂ ∧ ν₂[id] = 0 ∧ ‖centeredCovarianceOperator ν₂‖ ≤ ‖covarianceOperator μ‖ := by
  let K := covarianceOperator μ
  let L₂ := schurResidualCLM K V
  let X₂_clm := schurResidualPiCLM K V m
  let P_gp : Measure (Fin m → H₁) := Measure.pi fun _ ↦ μ
  let ν₂ := P_gp.map X₂_clm
  have hP_eval_map (j : Fin m) : P_gp.map (fun g ↦ g j) = μ := map_eval_pi_const μ j
  have hP_eval_gauss (j : Fin m) := hasGaussianLaw_pi_eval μ j
  have hP_gauss : HasGaussianLaw id P_gp := hasGaussianLaw_pi_id μ
  have hP_mean0 : ∫ g, g ∂P_gp = 0 := integral_pi_id_eq_zero μ hμ_mean
  have hν₂_gauss : IsGaussian ν₂ := (hP_gauss.map_fun X₂_clm).isGaussian_map
  have hν₂_mean : ν₂[id] = 0 := by
    rw [integral_map X₂_clm.continuous.aemeasurable aestronglyMeasurable_id]
    change ∫ g, X₂_clm g ∂P_gp = 0
    rw [X₂_clm.integral_comp_id_comm hP_gauss.integrable, hP_mean0, map_zero]
  refine ⟨hν₂_gauss, hν₂_mean, ?_⟩
  refine (isPositive_centeredCovarianceOperator (μ := ν₂)).opNorm_le_of_inner_le (norm_nonneg K)
    fun v ↦ ?_
  rw [real_inner_comm (centeredCovarianceOperator ν₂ v) v,
    inner_centeredCovarianceOperator_eq_integral IsGaussian.memLp_two_id, hν₂_mean,
    integral_map X₂_clm.continuous.aemeasurable (by fun_prop)]
  simp only [sub_zero]
  have hsum (g : Fin m → H₁) : ⟪X₂_clm g, v⟫_ℝ = ∑ j : Fin m, ⟪v j, L₂ (g j)⟫_ℝ := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ⟪L₂ (g j), v j⟫_ℝ = ⟪v j, L₂ (g j)⟫_ℝ
    exact real_inner_comm (v j) (L₂ (g j))
  have hsq_eq : (fun g : Fin m → H₁ ↦ ⟪X₂_clm g, v⟫_ℝ * ⟪X₂_clm g, v⟫_ℝ) =
      fun g ↦ ∑ j₁ : Fin m, ∑ j₂ : Fin m, ⟪v j₁, L₂ (g j₁)⟫_ℝ * ⟪v j₂, L₂ (g j₂)⟫_ℝ := by
    ext g; rw [hsum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [hsq_eq]
  have hint_jj (j₁ j₂ : Fin m) :
      Integrable (fun g ↦ ⟪v j₁, L₂ (g j₁)⟫_ℝ * ⟪v j₂, L₂ (g j₂)⟫_ℝ) P_gp :=
    ((hP_eval_gauss j₁).map_fun ((innerSL ℝ (v j₁)).comp L₂)).memLp_two.integrable_mul
      ((hP_eval_gauss j₂).map_fun ((innerSL ℝ (v j₂)).comp L₂)).memLp_two
  rw [integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ hint_jj j₁ j₂]
  have hdiag (j₁ j₂ : Fin m) :
      ∫ g, ⟪v j₁, L₂ (g j₁)⟫_ℝ * ⟪v j₂, L₂ (g j₂)⟫_ℝ ∂P_gp ≤
        if j₁ = j₂ then ‖K‖ * ‖v j₁‖ ^ 2 else 0 := by
    by_cases hj : j₁ = j₂
    · subst hj; simp only [↓reduceIte]
      have hmap : ∫ g, ⟪v j₁, L₂ (g j₁)⟫_ℝ * ⟪v j₁, L₂ (g j₁)⟫_ℝ ∂P_gp =
          ∫ z, ⟪v j₁, L₂ z⟫_ℝ * ⟪v j₁, L₂ z⟫_ℝ ∂μ := by
        rw [← hP_eval_map j₁, integral_map (measurable_pi_apply j₁).aemeasurable
          (((innerSL ℝ (v j₁)).comp L₂).continuous.mul
            ((innerSL ℝ (v j₁)).comp L₂).continuous).aestronglyMeasurable]
      rw [hmap]; simp_rw [← sq]
      exact integral_sq_inner_schurResidualCLM_le μ hμ_mean hKV (v j₁)
    · simp only [hj, ↓reduceIte]
      let ψ₁ : H₁ →L[ℝ] ℝ := (innerSL ℝ (v j₁)).comp L₂
      let ψ₂ : H₁ →L[ℝ] ℝ := (innerSL ℝ (v j₂)).comp L₂
      have hind : IndepFun (fun g : Fin m → H₁ ↦ ψ₁ (g j₁))
          (fun g : Fin m → H₁ ↦ ψ₂ (g j₂)) P_gp :=
        ((iIndepFun_pi (X := fun _ : Fin m ↦ id) fun _ ↦ aemeasurable_id).indepFun
          hj).comp ψ₁.continuous.measurable ψ₂.continuous.measurable
      have hA := (hP_eval_gauss j₁).map_fun ψ₁
      have hB := (hP_eval_gauss j₂).map_fun ψ₂
      have h0A : ∫ g, ψ₁ (g j₁) ∂P_gp = 0 := by
        have hmap : ∫ g, ψ₁ (g j₁) ∂P_gp = ∫ z, ψ₁ z ∂μ := by
          rw [← hP_eval_map j₁, integral_map (measurable_pi_apply j₁).aemeasurable
            ψ₁.continuous.aestronglyMeasurable]
        rw [hmap, ψ₁.integral_comp_id_comm IsGaussian.integrable_id]
        change ψ₁ (μ[id]) = 0
        rw [hμ_mean, map_zero]
      change ∫ g, ψ₁ (g j₁) * ψ₂ (g j₂) ∂P_gp ≤ 0
      rw [hind.integral_fun_mul_eq_mul_integral hA.integrable.aestronglyMeasurable
        hB.integrable.aestronglyMeasurable, h0A, zero_mul]
  calc ∑ j₁ : Fin m, ∫ g, ∑ j₂ : Fin m, ⟪v j₁, L₂ (g j₁)⟫_ℝ * ⟪v j₂, L₂ (g j₂)⟫_ℝ ∂P_gp
      = ∑ j₁ : Fin m, ∑ j₂ : Fin m,
          ∫ g, ⟪v j₁, L₂ (g j₁)⟫_ℝ * ⟪v j₂, L₂ (g j₂)⟫_ℝ ∂P_gp :=
        Finset.sum_congr rfl fun j₁ _ ↦ integral_finsetSum _ fun j₂ _ ↦ hint_jj j₁ j₂
    _ ≤ ∑ j₁ : Fin m, ∑ j₂ : Fin m, if j₁ = j₂ then ‖K‖ * ‖v j₁‖ ^ 2 else 0 :=
        Finset.sum_le_sum fun j₁ _ ↦ Finset.sum_le_sum fun j₂ _ ↦ hdiag j₁ j₂
    _ = ∑ j : Fin m, ‖K‖ * ‖v j‖ ^ 2 := by simp
    _ = ‖K‖ * ‖v‖ ^ 2 := by rw [← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]

end SchurComplement

end ProbabilityTheory
