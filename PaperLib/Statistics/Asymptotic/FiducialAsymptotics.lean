module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Distributions.GaussianLikelihoodRatio
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Multivariate Differentiability in Quadratic Mean

This module formalizes multivariate differentiability in quadratic mean (DQM) for parametric
families of probability measures on a measurable space (van der Vaart, *Asymptotic Statistics*,
1998, Chapter 7), together with a cubic Taylor-remainder sufficiency criterion and a proof that
every nondegenerate multivariate Gaussian location family is differentiable in quadratic mean.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Statistics.QuadraticMeanDifferentiableAt`: structure bundling the conditions for a
  parametric family `P : EuclideanSpace ℝ I₀ → Measure Ω` to be differentiable in quadratic mean
  at `θ₀` with score `score : Ω → EuclideanSpace ℝ I₀` and positive-definite Fisher information
  matrix `I₀_mat : Matrix I₀ I₀ ℝ`.

## Main results

* `PaperLib.Statistics.quadraticMeanDifferentiableAt_of_taylor_remainder`: sufficiency criterion
  deriving `QuadraticMeanDifferentiableAt` from a cubic `L²(P θ₀)` square-root Radon–Nikodym
  remainder bound near `0`.
* `PaperLib.Statistics.multivariateGaussian_quadraticMeanDifferentiableAt`: every nondegenerate
  multivariate Gaussian location family `θ ↦ ProbabilityTheory.multivariateGaussian θ S` with
  positive-definite covariance `S` is differentiable in quadratic mean at every `θ₀` with
  score `ω ↦ S⁻¹.toEuclideanLin (ω - θ₀)` and Fisher information matrix `S⁻¹`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge Series in Statistical and Probabilistic
  Mathematics, vol. 3, Cambridge University Press, 1998, Chapter 7. ISBN 978-0-521-78450-4.
  DOI: `10.1017/CBO9780511802256`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.Statistics

/-! ### 1. Multivariate Differentiability in Quadratic Mean -/

section QuadraticMeanDifferentiable

/-- A parametric family of probability measures `P : EuclideanSpace ℝ I₀ → Measure Ω` is
**differentiable in quadratic mean** at `θ₀` with score `score : Ω → EuclideanSpace ℝ I₀` and
Fisher information matrix `I₀_mat : Matrix I₀ I₀ ℝ` if `I₀_mat` is positive definite, each `P θ`
is a probability measure, `P θ ≪ P θ₀` in a neighborhood of `θ₀`, every score coordinate lies in
`L²(P θ₀)` with zero mean and covariance matrix `I₀_mat`, and the `L²(P θ₀)` remainder of the
first-order square-root Radon–Nikodym expansion around `θ₀` is `o(‖h‖²)` as `h → 0`. -/
structure QuadraticMeanDifferentiableAt {I₀ Ω : Type*} [Fintype I₀] [MeasurableSpace Ω]
    (P : EuclideanSpace ℝ I₀ → Measure Ω) (θ₀ : EuclideanSpace ℝ I₀)
    (score : Ω → EuclideanSpace ℝ I₀) (I₀_mat : Matrix I₀ I₀ ℝ) : Prop where
  /-- The Fisher information matrix `I₀_mat` is positive definite. -/
  posDef : I₀_mat.PosDef
  /-- Every measure `P θ` in a DQM family is a probability measure. -/
  isProbabilityMeasure : ∀ θ, IsProbabilityMeasure (P θ)
  /-- Local absolute continuity `P θ ≪ P θ₀` near `θ₀`. -/
  eventually_ac : ∀ᶠ θ in 𝓝 θ₀, P θ ≪ P θ₀
  /-- Each coordinate `score · i` belongs to `L²(P θ₀)`. -/
  memLp_score : ∀ i, MemLp (fun ω ↦ score ω i) 2 (P θ₀)
  /-- The score vector has zero expectation under `P θ₀`. -/
  integral_score_eq_zero : ∫ ω, score ω ∂(P θ₀) = 0
  /-- The second-moment matrix of `score` under `P θ₀` equals `I₀_mat`. -/
  integral_score_mul_eq : ∀ i j, ∫ ω, score ω i * score ω j ∂(P θ₀) = I₀_mat i j
  /-- The normalized quadratic-mean remainder converges to `0` along `𝓝[≠] 0`. -/
  tendsto_remainder : Tendsto
    (fun h : EuclideanSpace ℝ I₀ ↦
      (∫ ω, (Real.sqrt (((P (θ₀ + h)).rnDeriv (P θ₀) ω).toReal) -
        1 - (1 / 2) * inner ℝ h (score ω)) ^ 2 ∂(P θ₀)) / ‖h‖ ^ 2)
    (𝓝[≠] 0) (𝓝 0)

/-- Sufficiency criterion for multivariate differentiability in quadratic mean: if `I₀_mat` is
positive definite, each `P θ` is a probability measure with `P θ ≪ P θ₀` near `θ₀`, `score` is
centered in `L²(P θ₀)` with covariance `I₀_mat`, and the `L²(P θ₀)` square-root Radon–Nikodym
expansion remainder is bounded by `C * ‖h‖ ^ 3` near `0`, then
`QuadraticMeanDifferentiableAt P θ₀ score I₀_mat` holds. -/
theorem quadraticMeanDifferentiableAt_of_taylor_remainder
    {I₀ Ω : Type*} [Fintype I₀] [MeasurableSpace Ω]
    {P : EuclideanSpace ℝ I₀ → Measure Ω} {θ₀ : EuclideanSpace ℝ I₀}
    {score : Ω → EuclideanSpace ℝ I₀} {I₀_mat : Matrix I₀ I₀ ℝ}
    (hI₀ : I₀_mat.PosDef)
    (hP : ∀ θ, IsProbabilityMeasure (P θ))
    (hac : ∀ᶠ θ in 𝓝 θ₀, P θ ≪ P θ₀)
    (hmem : ∀ i, MemLp (fun ω ↦ score ω i) 2 (P θ₀))
    (hzero : ∫ ω, score ω ∂(P θ₀) = 0)
    (hcov : ∀ i j, ∫ ω, score ω i * score ω j ∂(P θ₀) = I₀_mat i j)
    (htaylor : ∃ C : ℝ, ∀ᶠ h in 𝓝[≠] 0,
      (∫ ω, (Real.sqrt (((P (θ₀ + h)).rnDeriv (P θ₀) ω).toReal) -
        1 - (1 / 2) * inner ℝ h (score ω)) ^ 2 ∂(P θ₀)) ≤ C * ‖h‖ ^ 3) :
    QuadraticMeanDifferentiableAt P θ₀ score I₀_mat := by
  refine
    { posDef := hI₀
      isProbabilityMeasure := hP
      eventually_ac := hac
      memLp_score := hmem
      integral_score_eq_zero := hzero
      integral_score_mul_eq := hcov
      tendsto_remainder := ?_ }
  rcases htaylor with ⟨C, hC⟩
  have hupper : Tendsto (fun h : EuclideanSpace ℝ I₀ ↦ C * ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
    have hnorm : Tendsto (fun h : EuclideanSpace ℝ I₀ ↦ ‖h‖) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ I₀))
    simpa using tendsto_const_nhds.mul hnorm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun h ↦
      div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)) ?_
  filter_upwards [self_mem_nhdsWithin, hC] with h hh hle
  have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hsq_pos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos hnorm_pos
  calc
    (∫ ω, (Real.sqrt (((P (θ₀ + h)).rnDeriv (P θ₀) ω).toReal) -
        1 - (1 / 2) * inner ℝ h (score ω)) ^ 2 ∂(P θ₀)) / ‖h‖ ^ 2
      ≤ (C * ‖h‖ ^ 3) / ‖h‖ ^ 2 := div_le_div_of_nonneg_right hle hsq_pos.le
    _ = C * ‖h‖ := by
        have hne : ‖h‖ ^ 2 ≠ 0 := hsq_pos.ne'
        calc
          (C * ‖h‖ ^ 3) / ‖h‖ ^ 2 = (C * ‖h‖ * ‖h‖ ^ 2) / ‖h‖ ^ 2 := by ring
          _ = C * ‖h‖ := mul_div_cancel_right₀ _ hne

end QuadraticMeanDifferentiable

/-! ### 2. Multivariate Gaussian Location Family -/

section MultivariateGaussianLocation

private lemma integral_exp_gaussianReal_neg_half_var (v : ℝ≥0) :
    ∫ x, Real.exp x ∂gaussianReal (-(v : ℝ) / 2) v = 1 := by
  have hmgf := congrFun (mgf_id_gaussianReal (μ := -(v : ℝ) / 2) (v := v)) 1
  simp only [mgf, id_eq, one_mul, mul_one, one_pow] at hmgf
  have hexp : -(v : ℝ) / 2 + (v : ℝ) / 2 = 0 := by ring
  rw [hexp, Real.exp_zero] at hmgf
  exact hmgf

private lemma integral_mul_exp_gaussianReal_neg_var (v : ℝ≥0) :
    ∫ x, x * Real.exp x ∂gaussianReal (-(v : ℝ)) v = 0 := by
  by_cases hv : v = 0
  · subst hv
    simp [gaussianReal_zero_var]
  · rw [integral_gaussianReal_eq_integral_smul hv]
    have hodd : ∀ x : ℝ,
        gaussianPDFReal (-(v : ℝ)) v (-x) • ((-x) * Real.exp (-x)) =
          -(gaussianPDFReal (-(v : ℝ)) v x • (x * Real.exp x)) := by
      intro x
      simp only [gaussianPDFReal_def, smul_eq_mul]
      have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
      have hexp :
          Real.exp (-(-x - -(v : ℝ)) ^ 2 / (2 * (v : ℝ))) * ((-x) * Real.exp (-x)) =
            -(Real.exp (-(x - -(v : ℝ)) ^ 2 / (2 * (v : ℝ))) * (x * Real.exp x)) := by
        calc
          Real.exp (-(-x - -(v : ℝ)) ^ 2 / (2 * (v : ℝ))) * ((-x) * Real.exp (-x))
            = (-x) * (Real.exp (-(-x - -(v : ℝ)) ^ 2 / (2 * (v : ℝ))) * Real.exp (-x)) := by ring
          _ = (-x) * Real.exp (-(-x - -(v : ℝ)) ^ 2 / (2 * (v : ℝ)) + -x) := by
              rw [← Real.exp_add]
          _ = (-x) * Real.exp (-(x - -(v : ℝ)) ^ 2 / (2 * (v : ℝ)) + x) := by
              congr 2
              field_simp [hv_ne]
              ring
          _ = (-x) * (Real.exp (-(x - -(v : ℝ)) ^ 2 / (2 * (v : ℝ))) * Real.exp x) := by
              rw [Real.exp_add]
          _ = -(Real.exp (-(x - -(v : ℝ)) ^ 2 / (2 * (v : ℝ))) * (x * Real.exp x)) := by ring
      calc
        (√(2 * Real.pi * (v : ℝ)))⁻¹ *
            Real.exp (-(-x - -(v : ℝ)) ^ 2 / (2 * (v : ℝ))) * ((-x) * Real.exp (-x))
          = (√(2 * Real.pi * (v : ℝ)))⁻¹ *
              (Real.exp (-(-x - -(v : ℝ)) ^ 2 / (2 * (v : ℝ))) * ((-x) * Real.exp (-x))) := by ring
        _ = (√(2 * Real.pi * (v : ℝ)))⁻¹ *
              (-(Real.exp (-(x - -(v : ℝ)) ^ 2 / (2 * (v : ℝ))) * (x * Real.exp x))) := by
              rw [hexp]
        _ = -((√(2 * Real.pi * (v : ℝ)))⁻¹ *
              Real.exp (-(x - -(v : ℝ)) ^ 2 / (2 * (v : ℝ))) * (x * Real.exp x)) := by ring
    let f : ℝ → ℝ := fun x ↦ gaussianPDFReal (-(v : ℝ)) v x • (x * Real.exp x)
    have hf_meas : AEStronglyMeasurable f (volume.map Neg.neg) := by
      rw [(Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq]
      dsimp [f]
      fun_prop
    have hneg : ∫ x, f (-x) = ∫ x, f x := by
      calc
        ∫ x, f (-x) = ∫ y, f y ∂(volume.map Neg.neg) :=
          (integral_map measurable_neg.aemeasurable hf_meas).symm
        _ = ∫ y, f y := by rw [(Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq]
    have hodd' : (fun x ↦ f (-x)) = fun x ↦ -f x := funext hodd
    rw [hodd', integral_neg] at hneg
    dsimp [f] at hneg
    simp only [smul_eq_mul]
    linarith

private lemma integral_exp_sub_gaussianReal_le (v : ℝ≥0) :
    ∫ y : ℝ, (Real.exp y - (1 + (v : ℝ)) - y) ^ 2 ∂gaussianReal (-(v : ℝ)) v ≤ (v : ℝ) ^ 2 := by
  let c : ℝ := v
  let μY : Measure ℝ := gaussianReal (-c) v
  have hv_coe : (v : ℝ) = c := rfl
  have hc_nonneg : 0 ≤ c := NNReal.coe_nonneg v
  have hint_exp2 : Integrable (fun y : ℝ ↦ Real.exp (2 * y)) μY :=
    integrable_exp_mul_gaussianReal 2
  have hint_exp1 : Integrable (fun y : ℝ ↦ Real.exp y) μY := by
    simpa [one_mul] using integrable_exp_mul_gaussianReal (μ := -c) (v := v) 1
  have hint_id : Integrable (fun y : ℝ ↦ y) μY :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hint_sq : Integrable (fun y : ℝ ↦ y ^ 2) μY := by
    simpa using (memLp_id_gaussianReal (μ := -c) (v := v) 2).integrable_norm_rpow
      (by norm_num) (by norm_num)
  have hint_yexp : Integrable (fun y : ℝ ↦ y * Real.exp y) μY := by
    have h2 : Integrable (fun y : ℝ ↦ y ^ 2 + Real.exp (2 * y)) μY := hint_sq.add hint_exp2
    refine h2.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos y)]
    have hsq : 0 ≤ (|y| - Real.exp y) ^ 2 := sq_nonneg _
    have hexp2 : Real.exp y ^ 2 = Real.exp (2 * y) := by rw [← Real.exp_nat_mul]; ring_nf
    nlinarith [sq_abs y]
  have hexp_expand : (fun y : ℝ ↦ (Real.exp y - (1 + c) - y) ^ 2) =
      fun y : ℝ ↦ Real.exp (2 * y) + (1 + c) ^ 2 + y ^ 2 -
        2 * (1 + c) * Real.exp y - 2 * (y * Real.exp y) + 2 * (1 + c) * y := by
    funext y
    have hexp2 : Real.exp y ^ 2 = Real.exp (2 * y) := by rw [← Real.exp_nat_mul]; ring_nf
    linarith [show (Real.exp y - (1 + c) - y) ^ 2 =
      Real.exp y ^ 2 + (1 + c) ^ 2 + y ^ 2 -
        2 * (1 + c) * Real.exp y - 2 * (y * Real.exp y) + 2 * (1 + c) * y by ring]
  change ∫ y : ℝ, (Real.exp y - (1 + c) - y) ^ 2 ∂μY ≤ c ^ 2
  rw [hexp_expand]
  have hint_12 : Integrable (fun y : ℝ ↦ Real.exp (2 * y) + (1 + c) ^ 2) μY :=
    hint_exp2.add (integrable_const _)
  have hint_123 : Integrable (fun y : ℝ ↦ Real.exp (2 * y) + (1 + c) ^ 2 + y ^ 2) μY :=
    hint_12.add hint_sq
  have hint_1234 : Integrable
      (fun y : ℝ ↦ Real.exp (2 * y) + (1 + c) ^ 2 + y ^ 2 - 2 * (1 + c) * Real.exp y) μY :=
    hint_123.sub (hint_exp1.const_mul _)
  have hint_12345 : Integrable
      (fun y : ℝ ↦ Real.exp (2 * y) + (1 + c) ^ 2 + y ^ 2 -
        2 * (1 + c) * Real.exp y - 2 * (y * Real.exp y)) μY :=
    hint_1234.sub (hint_yexp.const_mul _)
  rw [integral_add hint_12345 (hint_id.const_mul _),
    integral_sub hint_1234 (hint_yexp.const_mul _),
    integral_sub hint_123 (hint_exp1.const_mul _),
    integral_add hint_12 hint_sq,
    integral_add hint_exp2 (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
  have hI_exp2 : ∫ y : ℝ, Real.exp (2 * y) ∂μY = 1 := by
    have hmp2 : MeasurePreserving (fun y : ℝ ↦ 2 * y) μY
        (gaussianReal (-((4 * v : ℝ≥0) : ℝ) / 2) (4 * v)) := by
      refine ⟨measurable_const_mul _, ?_⟩
      dsimp [μY]
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp [hv_coe]; ring
      · apply Subtype.ext; change (2 : ℝ) ^ 2 * c = 4 * c; ring
    calc
      ∫ y : ℝ, Real.exp (2 * y) ∂μY
        = ∫ z : ℝ, Real.exp z ∂(μY.map (fun y : ℝ ↦ 2 * y)) :=
          (integral_map hmp2.measurable.aemeasurable
            Real.continuous_exp.aestronglyMeasurable).symm
      _ = ∫ z : ℝ, Real.exp z ∂gaussianReal (-((4 * v : ℝ≥0) : ℝ) / 2) (4 * v) := by
          rw [hmp2.map_eq]
      _ = 1 := integral_exp_gaussianReal_neg_half_var (4 * v)
  have hI_exp1 : ∫ y : ℝ, Real.exp y ∂μY = Real.exp (-c / 2) := by
    have hmp1 : MeasurePreserving (fun y : ℝ ↦ y + c / 2) μY (gaussianReal (-(v : ℝ) / 2) v) := by
      refine ⟨measurable_add_const _, ?_⟩
      dsimp [μY]
      rw [gaussianReal_map_add_const]
      congr 1
      simp [hv_coe]; ring
    have h1 : ∫ y : ℝ, Real.exp (y + c / 2) ∂μY = 1 := by
      calc
        ∫ y : ℝ, Real.exp (y + c / 2) ∂μY
          = ∫ z : ℝ, Real.exp z ∂(μY.map (fun y : ℝ ↦ y + c / 2)) :=
            (integral_map hmp1.measurable.aemeasurable
              Real.continuous_exp.aestronglyMeasurable).symm
        _ = ∫ z : ℝ, Real.exp z ∂gaussianReal (-(v : ℝ) / 2) v := by rw [hmp1.map_eq]
        _ = 1 := integral_exp_gaussianReal_neg_half_var v
    have hfactor : (fun y : ℝ ↦ Real.exp (y + c / 2)) =
        fun y : ℝ ↦ Real.exp (c / 2) * Real.exp y := by
      funext y
      rw [Real.exp_add]
      ring
    rw [hfactor, integral_const_mul] at h1
    calc
      ∫ y : ℝ, Real.exp y ∂μY
        = Real.exp (-c / 2) * (Real.exp (c / 2) * ∫ y : ℝ, Real.exp y ∂μY) := by
        rw [← mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (-c / 2) * 1 := by rw [h1]
      _ = Real.exp (-c / 2) := mul_one _
  have hI_id : ∫ y : ℝ, y ∂μY = -c := integral_id_gaussianReal
  have hI_sq : ∫ y : ℝ, y ^ 2 ∂μY = c + c ^ 2 := by
    have hvar : Var[id; μY] = (v : ℝ) := variance_id_gaussianReal
    rw [variance_eq_integral (memLp_id_gaussianReal 2).aemeasurable] at hvar
    simp only [id_eq] at hvar
    rw [integral_id_gaussianReal] at hvar
    simp only [sub_neg_eq_add, hv_coe] at hvar
    change ∫ y : ℝ, (y + c) ^ 2 ∂μY = c at hvar
    have hexp_sq : (fun y : ℝ ↦ (y + c) ^ 2) = fun y : ℝ ↦ y ^ 2 + 2 * c * y + c ^ 2 := by
      funext y; ring
    rw [hexp_sq,
      integral_add (f := fun y ↦ y ^ 2 + 2 * c * y) (g := fun _ ↦ c ^ 2)
        (hint_sq.add (hint_id.const_mul _)) (integrable_const _),
      integral_add (f := fun y ↦ y ^ 2) (g := fun y ↦ 2 * c * y) hint_sq (hint_id.const_mul _),
      integral_const_mul, integral_const, hI_id] at hvar
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hvar
    linarith
  have hI_yexp : ∫ y : ℝ, y * Real.exp y ∂μY = 0 := by
    dsimp [μY, c]
    exact integral_mul_exp_gaussianReal_neg_var v
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hI_exp2, hI_sq, hI_exp1, hI_yexp, hI_id]
  have hexp_bound : 1 - c / 2 ≤ Real.exp (-c / 2) := by
    linarith [Real.add_one_le_exp (-c / 2)]
  have hprod : 2 * (1 + c) * (1 - c / 2) ≤ 2 * (1 + c) * Real.exp (-c / 2) :=
    mul_le_mul_of_nonneg_left hexp_bound (by linarith)
  linarith

private lemma inner_toEuclideanLin_symm {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {A : Matrix I₀ I₀ ℝ} (hA : A.IsHermitian) (u v : EuclideanSpace ℝ I₀) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin u⟫ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA u v).symm.trans (real_inner_comm _ _)

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {A : Matrix I₀ I₀ ℝ} (hA : A.PosSemidef) (v : EuclideanSpace ℝ I₀) :
    0 ≤ ⟪v, A.toEuclideanLin v⟫ := by
  have hmul : (A.toEuclideanLin v).ofLp = A.mulVec v.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v
  have heq : ⟪v, A.toEuclideanLin v⟫ = star v.ofLp ⬝ᵥ A.mulVec v.ofLp := by
    rw [PiLp.inner_apply, dotProduct_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (A.toEuclideanLin v).ofLp i * v.ofLp i = (A.mulVec v.ofLp) i * star (v.ofLp i)
    rw [hmul, star_trivial]
  rw [heq]
  exact hA.dotProduct_mulVec_nonneg v.ofLp

private lemma map_inner_multivariateGaussian_zero {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {S : Matrix I₀ I₀ ℝ} (hS : S.PosSemidef) (u : EuclideanSpace ℝ I₀) :
    (multivariateGaussian 0 S).map (fun x ↦ ⟪u, x⟫) =
      gaussianReal 0 ⟪u, S.toEuclideanLin u⟫.toNNReal := by
  let L : Matrix (Fin 1) I₀ ℝ := Matrix.of fun _ i ↦ u i
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ I₀) hS L (0 : EuclideanSpace ℝ (Fin 1))
  simp only [map_zero, add_zero] at haff
  have hLSL : (L * S * Lᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same L
  have heval := (measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 1))) hLSL (i := (0 : Fin 1))).map_eq
  have hcomp : ((fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) ∘ L.toEuclideanLin) =
      fun x ↦ ⟪u, x⟫ := by
    funext x
    simp only [Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hmul : (L.toEuclideanLin x).ofLp = L.mulVec x.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) L x
    rw [hmul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [L, mul_comm]
  have hentry : (L * S * Lᵀ) 0 0 = ⟪u, S.toEuclideanLin u⟫ := by
    have hmul : (S.toEuclideanLin u).ofLp = S.mulVec u.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) S u
    rw [Matrix.mul_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, L]
    calc
      ∑ j : I₀, (∑ k : I₀, u.ofLp k * S k j) * u.ofLp j
        = ∑ k : I₀, (∑ j : I₀, S k j * u.ofLp j) * u.ofLp k := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ k : I₀, (S.toEuclideanLin u).ofLp k * u.ofLp k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hmul, Matrix.mulVec, dotProduct]
  calc
    (multivariateGaussian 0 S).map (fun x ↦ ⟪u, x⟫)
      = (multivariateGaussian 0 S).map ((fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) ∘
          L.toEuclideanLin) := by rw [hcomp]
    _ = ((multivariateGaussian 0 S).map L.toEuclideanLin).map
          (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) :=
        (Measure.map_map (by fun_prop)
          L.toEuclideanLin.continuous_of_finiteDimensional.measurable).symm
    _ = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (L * S * Lᵀ)).map
          (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) := by rw [haff]
    _ = gaussianReal ((0 : EuclideanSpace ℝ (Fin 1)).ofLp 0) ((L * S * Lᵀ) 0 0).toNNReal := heval
    _ = gaussianReal 0 ⟪u, S.toEuclideanLin u⟫.toNNReal := by simp [hentry]

/-- Any nondegenerate multivariate Gaussian location family `θ ↦ multivariateGaussian θ S`
with positive-definite covariance `S` is differentiable in quadratic mean at every `θ₀` with
score `ω ↦ S⁻¹.toEuclideanLin (ω - θ₀)` and Fisher information matrix `S⁻¹`. -/
theorem multivariateGaussian_quadraticMeanDifferentiableAt
    {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (θ₀ : EuclideanSpace ℝ I₀) {S : Matrix I₀ I₀ ℝ} (hS : S.PosDef) :
    QuadraticMeanDifferentiableAt
      (fun θ ↦ ProbabilityTheory.multivariateGaussian θ S)
      θ₀
      (fun ω ↦ S⁻¹.toEuclideanLin (ω - θ₀))
      S⁻¹ := by
  let P₀ : Measure (EuclideanSpace ℝ I₀) := multivariateGaussian θ₀ S
  let score : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀ :=
    fun ω ↦ S⁻¹.toEuclideanLin (ω - θ₀)
  let Q : Measure (EuclideanSpace ℝ I₀) := multivariateGaussian 0 S⁻¹
  have hS_inv : S⁻¹.PosDef := hS.inv
  have hscore_cont : Continuous score :=
    S⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have hscore_meas : Measurable score := hscore_cont.measurable
  have hmap_score : P₀.map score = Q := by
    have hscore_aff : score =
        fun ω ↦ S⁻¹.toEuclideanLin ω + (-S⁻¹.toEuclideanLin θ₀) := by
      funext ω
      dsimp [score]
      rw [map_sub, sub_eq_add_neg]
    have hcov_eq : S⁻¹ * S * (S⁻¹)ᵀ = S⁻¹ := by
      have hmul : S⁻¹ * S = 1 :=
        Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
      have htrans : (S⁻¹)ᵀ = S⁻¹ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_inv.isHermitian.eq
      rw [hmul, one_mul, htrans]
    rw [hscore_aff]
    simpa [P₀, Q, add_neg_cancel, hcov_eq] using
      TauCeti.Probability.map_affine_multivariateGaussian
        θ₀ hS.posSemidef S⁻¹ (-S⁻¹.toEuclideanLin θ₀)
  have hmem_Q : ∀ i : I₀, MemLp (fun x : EuclideanSpace ℝ I₀ ↦ x i) 2 Q := fun i ↦ by
    have hmp := measurePreserving_eval_multivariateGaussian hS_inv.posSemidef
      (μ := (0 : EuclideanSpace ℝ I₀)) (i := i)
    have h2 : MemLp id 2 (gaussianReal ((0 : EuclideanSpace ℝ I₀).ofLp i)
        (S⁻¹ i i).toNNReal) := memLp_id_gaussianReal 2
    rw [← hmp.map_eq] at h2
    exact (memLp_map_measure_iff h2.aestronglyMeasurable hmp.measurable.aemeasurable).mp h2
  have hmean_Q : ∀ i : I₀, ∫ x : EuclideanSpace ℝ I₀, x i ∂Q = 0 := fun i ↦ by
    have hmp := measurePreserving_eval_multivariateGaussian hS_inv.posSemidef
      (μ := (0 : EuclideanSpace ℝ I₀)) (i := i)
    calc
      ∫ x : EuclideanSpace ℝ I₀, x i ∂Q
        = ∫ t : ℝ, t ∂(Q.map fun x : EuclideanSpace ℝ I₀ ↦ x i) :=
          (integral_map hmp.measurable.aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ t : ℝ, t ∂gaussianReal ((0 : EuclideanSpace ℝ I₀).ofLp i)
            (S⁻¹ i i).toNNReal := by rw [hmp.map_eq]
      _ = 0 := by simp
  refine quadraticMeanDifferentiableAt_of_taylor_remainder hS_inv (fun _ ↦ inferInstance)
    (Eventually.of_forall fun θ ↦ absolutelyContinuous_multivariateGaussian hS hS) ?_ ?_ ?_ ?_
  · intro i
    have h2 := hmem_Q i
    rw [← hmap_score] at h2
    exact (memLp_map_measure_iff h2.aestronglyMeasurable hscore_meas.aemeasurable).mp h2
  · calc
      ∫ ω, score ω ∂P₀ = ∫ x, x ∂(P₀.map score) :=
        (integral_map hscore_meas.aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ x, x ∂Q := by rw [hmap_score]
      _ = 0 := integral_id_multivariateGaussian
  · intro i j
    have hcov_Q : ∫ x : EuclideanSpace ℝ I₀, x i * x j ∂Q = S⁻¹ i j := by
      have hc := covariance_eval_multivariateGaussian hS_inv.posSemidef
        (μ := (0 : EuclideanSpace ℝ I₀)) i j
      rw [covariance_eq_sub (hmem_Q i) (hmem_Q j)] at hc
      change ∫ x : EuclideanSpace ℝ I₀, x i * x j ∂Q -
        (∫ x : EuclideanSpace ℝ I₀, x i ∂Q) * (∫ x : EuclideanSpace ℝ I₀, x j ∂Q) =
        S⁻¹ i j at hc
      rw [hmean_Q i, hmean_Q j] at hc
      linarith
    have hprod_meas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ I₀ ↦ x i * x j)
        (P₀.map score) := by
      rw [hmap_score]
      exact (hmem_Q i).aestronglyMeasurable.mul (hmem_Q j).aestronglyMeasurable
    calc
      ∫ ω, score ω i * score ω j ∂P₀
        = ∫ x, x i * x j ∂(P₀.map score) :=
          (integral_map hscore_meas.aemeasurable hprod_meas).symm
      _ = ∫ x, x i * x j ∂Q := by rw [hmap_score]
      _ = S⁻¹ i j := hcov_Q
  · let T : EuclideanSpace ℝ I₀ →L[ℝ] EuclideanSpace ℝ I₀ :=
      S⁻¹.toEuclideanLin.toContinuousLinearMap
    refine ⟨((1 / 4 : ℝ) * ‖T‖) ^ 2, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ I₀)
      zero_lt_one)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    let c : ℝ := (1 / 4 : ℝ) * ⟪h, S⁻¹.toEuclideanLin h⟫
    have hc_nonneg : 0 ≤ c :=
      mul_nonneg (by positivity) (inner_toEuclideanLin_nonneg_of_posSemidef hS_inv.posSemidef h)
    let v : ℝ≥0 := ⟨c, hc_nonneg⟩
    let Y : EuclideanSpace ℝ I₀ → ℝ := fun ω ↦ (1 / 2 : ℝ) * ⟪h, score ω⟫ - c
    have hY_meas : Measurable Y :=
      ((continuous_const.mul (continuous_const.inner hscore_cont)).sub continuous_const).measurable
    have hae :
        (fun ω ↦ (Real.sqrt (((multivariateGaussian (θ₀ + h) S).rnDeriv P₀ ω).toReal) -
          1 - (1 / 2) * ⟪h, score ω⟫) ^ 2) =ᵐ[P₀]
        (fun ω ↦ (Real.exp (Y ω) - (1 + c) - Y ω) ^ 2) := by
      filter_upwards [rnDeriv_multivariateGaussian_eq_likelihoodRatio
        (μ := θ₀ + h) (μHat := θ₀) hS hS] with ω hω
      rw [hω, multivariateGaussianLikelihoodRatio_eq hS hS ω, div_self hS.det_pos.ne',
        Real.sqrt_one, one_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ← Real.exp_half]
      have hquad :
          -(1 / 2 : ℝ) *
              (⟪ω - (θ₀ + h), S⁻¹.toEuclideanLin (ω - (θ₀ + h))⟫ -
                ⟪ω - θ₀, S⁻¹.toEuclideanLin (ω - θ₀)⟫) / 2 = Y ω := by
        have hsub : ω - (θ₀ + h) = (ω - θ₀) - h := by abel
        have hsym := inner_toEuclideanLin_symm hS_inv.isHermitian (ω - θ₀) h
        rw [hsub, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym]
        dsimp [Y, score, c]
        ring
      rw [hquad]
      have hlin : (1 / 2 : ℝ) * ⟪h, score ω⟫ = Y ω + c := by dsimp [Y]; ring
      rw [hlin]
      ring
    have hmap_Y : P₀.map Y = gaussianReal (-c) v := by
      have hcomp_Y : Y = ((fun t : ℝ ↦ t - c) ∘
          (fun x : EuclideanSpace ℝ I₀ ↦ ⟪(1 / 2 : ℝ) • h, x⟫)) ∘ score := by
        funext ω
        simp only [Function.comp_apply, Y, real_inner_smul_left]
      have hq : ⟪(1 / 2 : ℝ) • h, S⁻¹.toEuclideanLin ((1 / 2 : ℝ) • h)⟫ = c := by
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]
        dsimp [c]
        ring
      have hq_nn : ⟪(1 / 2 : ℝ) • h, S⁻¹.toEuclideanLin ((1 / 2 : ℝ) • h)⟫.toNNReal = v := by
        apply NNReal.eq
        rw [hq, Real.coe_toNNReal c hc_nonneg]
        rfl
      have hinner_meas : Measurable (fun x : EuclideanSpace ℝ I₀ ↦ ⟪(1 / 2 : ℝ) • h, x⟫) :=
        (continuous_const.inner continuous_id).measurable
      calc
        P₀.map Y
          = ((P₀.map score).map (fun x : EuclideanSpace ℝ I₀ ↦ ⟪(1 / 2 : ℝ) • h, x⟫)).map
              (fun t : ℝ ↦ t - c) := by
            rw [hcomp_Y,
              ← Measure.map_map ((measurable_sub_const c).comp hinner_meas) hscore_meas,
              ← Measure.map_map (measurable_sub_const c) hinner_meas]
        _ = (Q.map (fun x : EuclideanSpace ℝ I₀ ↦ ⟪(1 / 2 : ℝ) • h, x⟫)).map
              (fun t : ℝ ↦ t - c) := by rw [hmap_score]
        _ = (gaussianReal 0 v).map (fun t : ℝ ↦ t - c) := by
            rw [map_inner_multivariateGaussian_zero hS_inv.posSemidef ((1 / 2 : ℝ) • h), hq_nn]
        _ = gaussianReal (-c) v := by rw [gaussianReal_map_sub_const, zero_sub]
    have hg_meas : AEStronglyMeasurable (fun y : ℝ ↦ (Real.exp y - (1 + c) - y) ^ 2)
        (P₀.map Y) := by
      rw [hmap_Y]
      fun_prop
    have hint_le :
        ∫ ω, (Real.sqrt (((multivariateGaussian (θ₀ + h) S).rnDeriv P₀ ω).toReal) -
          1 - (1 / 2) * ⟪h, score ω⟫) ^ 2 ∂P₀ ≤ c ^ 2 := by
      calc
        ∫ ω, (Real.sqrt (((multivariateGaussian (θ₀ + h) S).rnDeriv P₀ ω).toReal) -
            1 - (1 / 2) * ⟪h, score ω⟫) ^ 2 ∂P₀
          = ∫ ω, (Real.exp (Y ω) - (1 + c) - Y ω) ^ 2 ∂P₀ := integral_congr_ae hae
        _ = ∫ y : ℝ, (Real.exp y - (1 + c) - y) ^ 2 ∂(P₀.map Y) :=
            (integral_map hY_meas.aemeasurable hg_meas).symm
        _ = ∫ y : ℝ, (Real.exp y - (1 + (v : ℝ)) - y) ^ 2 ∂gaussianReal (-(v : ℝ)) v := by
            rw [hmap_Y]; rfl
        _ ≤ (v : ℝ) ^ 2 := integral_exp_sub_gaussianReal_le v
        _ = c ^ 2 := rfl
    have hc_le : c ≤ (1 / 4 : ℝ) * ‖T‖ * ‖h‖ ^ 2 := by
      have hcs : ⟪h, S⁻¹.toEuclideanLin h⟫ ≤ ‖h‖ * ‖S⁻¹.toEuclideanLin h‖ :=
        real_inner_le_norm h _
      have hop : ‖S⁻¹.toEuclideanLin h‖ ≤ ‖T‖ * ‖h‖ := T.le_opNorm h
      have hquad_le : ⟪h, S⁻¹.toEuclideanLin h⟫ ≤ ‖T‖ * ‖h‖ ^ 2 := by
        calc
          ⟪h, S⁻¹.toEuclideanLin h⟫
            ≤ ‖h‖ * ‖S⁻¹.toEuclideanLin h‖ := hcs
          _ ≤ ‖h‖ * (‖T‖ * ‖h‖) :=
              mul_le_mul_of_nonneg_left hop (norm_nonneg h)
          _ = ‖T‖ * ‖h‖ ^ 2 := by ring
      dsimp [c]
      linarith
    have hpow : ‖h‖ ^ 4 ≤ ‖h‖ ^ 3 := by
      calc
        ‖h‖ ^ 4 = ‖h‖ ^ 3 * ‖h‖ := by ring
        _ ≤ ‖h‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hh.le (by positivity)
        _ = ‖h‖ ^ 3 := mul_one _
    calc
      ∫ ω, (Real.sqrt (((multivariateGaussian (θ₀ + h) S).rnDeriv P₀ ω).toReal) -
          1 - (1 / 2) * ⟪h, score ω⟫) ^ 2 ∂P₀
        ≤ c ^ 2 := hint_le
      _ ≤ ((1 / 4 : ℝ) * ‖T‖ * ‖h‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ hc_nonneg hc_le 2
      _ = ((1 / 4 : ℝ) * ‖T‖) ^ 2 * ‖h‖ ^ 4 := by ring
      _ ≤ ((1 / 4 : ℝ) * ‖T‖) ^ 2 * ‖h‖ ^ 3 :=
          mul_le_mul_of_nonneg_left hpow (sq_nonneg _)

end MultivariateGaussianLocation

end PaperLib.Statistics

end
