/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.InfinitePi

/-!
# Hilbert-Space Gaussian Quadratic Norms and Infinite-Rank Covariance Criteria

This module develops the distribution theory of squared norms of centered Gaussian random elements
in separable real Hilbert spaces and provides analytical criteria for verifying Gaussianity and
infinite covariance rank in empirical-process and kernel-discrepancy asymptotics:

1. **Standard Gaussian sequence measure and weighted chi-square series**
   (`ProbabilityTheory.stdNormalSeqMeasure`): the countable product measure
   `Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` on `ℕ → ℝ`, whose coordinate projections
   are mutually independent standard normal variables. For any summable nonnegative weight sequence
   `lam : ℕ → ℝ`, the series `∑' i : ℕ, lam i * (z i) ^ 2` is Borel measurable, converges almost
   surely under `stdNormalSeqMeasure`, is Bochner integrable, and has expectation `∑' i : ℕ, lam i`.
2. **Karhunen–Loève chi-square series for infinite-rank centered Hilbert Gaussians**
   (`ProbabilityTheory.IsGaussian.exists_pos_summable_map_norm_sq_eq`): for any centered Gaussian
   Borel probability measure `μ` on a second-countable complete real Hilbert space `H` whose
   centered covariance operator `centeredCovarianceOperator μ` does not have finite-dimensional
   range, there exists a sequence `lam : ℕ → ℝ` of **strictly positive** summable eigenvalues
   summing to `(centeredCovarianceOperator μ).operatorTrace` such that the law of `‖x‖ ^ 2` (and
   of `c * ‖x‖ ^ 2` for every `c > 0`) under `μ` equals the law of `∑' i, lam i * (z i) ^ 2` (and
   `∑' i, (c * lam i) * (z i) ^ 2`) under `stdNormalSeqMeasure`. We complement this with a negative
   sharpness witness on `Measure.dirac 0` and a nontrivial infinite-dimensional witness on
   `ℓ^2(ℕ, ℝ)`.
3. **Gaussian pushforward and Gram-matrix infinite-rank criteria**
   (`ProbabilityTheory.isGaussian_map_of_forall_inner_tendsto_l2`,
   `ProbabilityTheory.not_finiteDimensional_range_centeredCovarianceOperator`,
   `ProbabilityTheory.not_finiteDimensional_range_of_integral_gram_isUnit_det`):
   (a) if a centered square-integrable Hilbert-space random element `X` has all inner products
   `ω ↦ ⟪X ω, h⟫_ℝ` equal to `L^2(P)`-limits of centered Gaussian real random variables, then
   `P.map X` is a centered Gaussian Borel measure on `H`;
   (b) if for every `N : ℕ` there exist `N` test vectors whose covariance Gram matrix is
   invertible (in particular, strictly diagonally dominant via
   `ProbabilityTheory.isUnit_det_of_strictDiagDom`), then `centeredCovarianceOperator μ` has
   infinite-dimensional range.

## Main declarations

- `ProbabilityTheory.stdNormalSeqMeasure`, `ProbabilityTheory.stdNormalSeqMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureStdNormalSeqMeasure`,
  `ProbabilityTheory.iIndepFun_eval_stdNormalSeqMeasure`,
  `ProbabilityTheory.map_eval_stdNormalSeqMeasure`,
  `ProbabilityTheory.hasLaw_eval_stdNormalSeqMeasure`,
  `ProbabilityTheory.integral_eval_stdNormalSeqMeasure`,
  `ProbabilityTheory.integral_sq_eval_stdNormalSeqMeasure`.
- `ProbabilityTheory.measurable_tsum_mul_sq`,
  `ProbabilityTheory.ae_summable_mul_sq_stdNormalSeqMeasure`,
  `ProbabilityTheory.integrable_tsum_mul_sq_stdNormalSeqMeasure`,
  `ProbabilityTheory.integral_tsum_mul_sq_stdNormalSeqMeasure`.
- `ProbabilityTheory.IsGaussian.exists_pos_summable_map_norm_sq_eq`,
  `ProbabilityTheory.IsGaussian.exists_pos_summable_map_const_mul_norm_sq_eq`,
  `ProbabilityTheory.not_exists_pos_summable_dirac_zero_map_norm_sq_eq`,
  `ProbabilityTheory.exists_hilbertGaussian_l2Nat_norm_sq_series`.
- `ProbabilityTheory.isGaussian_map_of_forall_inner_tendsto_l2`,
  `ProbabilityTheory.isUnit_det_of_strictDiagDom`,
  `ProbabilityTheory.inner_centeredCovarianceOperator_of_integral_eq_zero`,
  `ProbabilityTheory.not_finiteDimensional_range_of_gram_isUnit_det`,
  `ProbabilityTheory.not_finiteDimensional_range_centeredCovarianceOperator`,
  `ProbabilityTheory.not_finiteDimensional_range_of_integral_gram_isUnit_det`,
  `ProbabilityTheory.not_finiteDimensional_range_of_gram_strictDiagDom`,
  `ProbabilityTheory.exists_pos_summable_map_norm_sq_eq_of_tendsto_l2_of_gram`.
-/

public section

open Filter Finset MeasureTheory InnerProductSpace ContinuousLinearMap Complex
open scoped ENNReal NNReal Topology RealInnerProductSpace lp ProbabilityTheory Matrix

namespace ProbabilityTheory

/-! ### 1. Standard Gaussian sequence law and weighted chi-square series -/

section StdNormalSeqMeasure

/-- **Countable i.i.d. standard Gaussian product law on `ℕ → ℝ`.** Under `stdNormalSeqMeasure`,
the coordinate evaluations `z ↦ z i` form a sequence of mutually independent `𝒩(0, 1)` random
variables. -/
noncomputable def stdNormalSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1

theorem stdNormalSeqMeasure_def :
    stdNormalSeqMeasure = Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1 := (rfl)

/-- `stdNormalSeqMeasure` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureStdNormalSeqMeasure :
    IsProbabilityMeasure stdNormalSeqMeasure := by
  rw [stdNormalSeqMeasure_def]; infer_instance

/-- The coordinate evaluations `z ↦ z i` are mutually independent under `stdNormalSeqMeasure`. -/
theorem iIndepFun_eval_stdNormalSeqMeasure :
    iIndepFun (fun i (z : ℕ → ℝ) ↦ z i) stdNormalSeqMeasure := by
  rw [stdNormalSeqMeasure_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ gaussianReal 0 1

/-- Each coordinate evaluation `z ↦ z i` pushes `stdNormalSeqMeasure` forward to
`gaussianReal 0 1`. -/
@[simp]
theorem map_eval_stdNormalSeqMeasure (i : ℕ) :
    stdNormalSeqMeasure.map (fun z : ℕ → ℝ ↦ z i) = gaussianReal 0 1 := by
  rw [stdNormalSeqMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) i

/-- Each coordinate evaluation `z ↦ z i` has law `gaussianReal 0 1` under
`stdNormalSeqMeasure`. -/
theorem hasLaw_eval_stdNormalSeqMeasure (i : ℕ) :
    HasLaw (fun z : ℕ → ℝ ↦ z i) (gaussianReal 0 1) stdNormalSeqMeasure :=
  ⟨(measurable_pi_apply i).aemeasurable, map_eval_stdNormalSeqMeasure i⟩

private lemma integrable_sq_eval_stdNormalSeqMeasure (i : ℕ) :
    Integrable (fun z : ℕ → ℝ ↦ (z i) ^ 2) stdNormalSeqMeasure := by
  have hid : Integrable (fun u : ℝ ↦ u ^ 2) (stdNormalSeqMeasure.map fun z : ℕ → ℝ ↦ z i) := by
    rw [map_eval_stdNormalSeqMeasure]
    exact (memLp_id_gaussianReal 2).integrable_sq
  exact (integrable_map_measure (f := fun z : ℕ → ℝ ↦ z i) (g := fun u : ℝ ↦ u ^ 2)
    (by fun_prop) (measurable_pi_apply i).aemeasurable).1 hid

@[simp]
theorem integral_eval_stdNormalSeqMeasure (i : ℕ) :
    ∫ z, z i ∂stdNormalSeqMeasure = 0 := by
  have heq := integral_map (μ := stdNormalSeqMeasure) (φ := fun z : ℕ → ℝ ↦ z i)
    (measurable_pi_apply i).aemeasurable (f := fun u : ℝ ↦ u) (by fun_prop)
  rw [← heq, map_eval_stdNormalSeqMeasure]
  exact integral_id_gaussianReal

@[simp]
theorem integral_sq_eval_stdNormalSeqMeasure (i : ℕ) :
    ∫ z, (z i) ^ 2 ∂stdNormalSeqMeasure = 1 := by
  have heq := integral_map (μ := stdNormalSeqMeasure) (φ := fun z : ℕ → ℝ ↦ z i)
    (measurable_pi_apply i).aemeasurable (f := fun u : ℝ ↦ u ^ 2) (by fun_prop)
  rw [← heq, map_eval_stdNormalSeqMeasure]
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1

/-- For any real weight sequence `lam : ℕ → ℝ`, the weighted quadratic series
`z ↦ ∑' i : ℕ, lam i * (z i) ^ 2` is Borel measurable on `ℕ → ℝ`. -/
theorem measurable_tsum_mul_sq (lam : ℕ → ℝ) :
    Measurable fun z : ℕ → ℝ ↦ ∑' i : ℕ, lam i * (z i) ^ 2 := by
  have hsm : StronglyMeasurable fun z : ℕ → ℝ ↦ ∑' i : ℕ, lam i * (z i) ^ 2 :=
    StronglyMeasurable.tsum fun i ↦
      (measurable_const.mul ((measurable_pi_apply i).pow_const 2)).stronglyMeasurable
  exact hsm.measurable

private lemma lintegral_tsum_enorm_mul_sq_eq {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : Summable lam) :
    (∫⁻ z, ∑' i : ℕ, ‖lam i * (z i) ^ 2‖ₑ ∂stdNormalSeqMeasure) =
      ENNReal.ofReal (∑' i : ℕ, lam i) := by
  have hmeas (i : ℕ) : AEMeasurable (fun z : ℕ → ℝ ↦ ‖lam i * (z i) ^ 2‖ₑ) stdNormalSeqMeasure :=
    ((measurable_const.mul ((measurable_pi_apply i).pow_const 2)).eNorm).aemeasurable
  rw [lintegral_tsum hmeas, ENNReal.ofReal_tsum_of_nonneg hlam hsum]
  refine tsum_congr fun i ↦ ?_
  have hint : Integrable (fun z : ℕ → ℝ ↦ lam i * (z i) ^ 2) stdNormalSeqMeasure :=
    (integrable_sq_eval_stdNormalSeqMeasure i).const_mul (lam i)
  have hnn (z : ℕ → ℝ) : 0 ≤ lam i * (z i) ^ 2 := mul_nonneg (hlam i) (sq_nonneg _)
  have heq : (∫⁻ z, ‖lam i * (z i) ^ 2‖ₑ ∂stdNormalSeqMeasure) =
      ENNReal.ofReal (∫ z, lam i * (z i) ^ 2 ∂stdNormalSeqMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
    exact lintegral_congr fun z ↦ by
      rw [Real.eNorm_eq_ofReal (hnn z)]
  rw [heq, integral_const_mul, integral_sq_eval_stdNormalSeqMeasure, mul_one]

/-- **Almost-sure convergence of weighted chi-square series.** For any nonnegative summable weight
sequence `lam : ℕ → ℝ`, `fun i : ℕ ↦ lam i * (z i) ^ 2` is summable for
`stdNormalSeqMeasure`-almost every `z : ℕ → ℝ`. -/
theorem ae_summable_mul_sq_stdNormalSeqMeasure {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : Summable lam) :
    ∀ᵐ z ∂stdNormalSeqMeasure, Summable fun i : ℕ ↦ lam i * (z i) ^ 2 := by
  have hmeas : AEMeasurable (fun z : ℕ → ℝ ↦ ∑' i : ℕ, ‖lam i * (z i) ^ 2‖ₑ)
      stdNormalSeqMeasure :=
    (StronglyMeasurable.tsum fun i ↦
      ((measurable_const.mul ((measurable_pi_apply i).pow_const 2)).eNorm).stronglyMeasurable
        ).aemeasurable
  have hlt : (∫⁻ z, ∑' i : ℕ, ‖lam i * (z i) ^ 2‖ₑ ∂stdNormalSeqMeasure) ≠ ∞ := by
    rw [lintegral_tsum_enorm_mul_sq_eq hlam hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' hmeas hlt] with z hz
  exact tsum_eNorm_ne_top_iff_summable_norm.1 hz.ne |>.of_norm

/-- **Bochner integrability of weighted chi-square series.** For any nonnegative summable weight
sequence `lam : ℕ → ℝ`, `z ↦ ∑' i : ℕ, lam i * (z i) ^ 2` is integrable under
`stdNormalSeqMeasure`. -/
theorem integrable_tsum_mul_sq_stdNormalSeqMeasure {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : Summable lam) :
    Integrable (fun z : ℕ → ℝ ↦ ∑' i : ℕ, lam i * (z i) ^ 2) stdNormalSeqMeasure := by
  refine ⟨(measurable_tsum_mul_sq lam).aestronglyMeasurable, ?_⟩
  refine (lintegral_mono fun z ↦ eNorm_tsum_le_tsum_eNorm).trans_lt ?_
  rw [lintegral_tsum_enorm_mul_sq_eq hlam hsum]
  exact ENNReal.ofReal_lt_top

/-- **Expectation of weighted chi-square series.** For any nonnegative summable weight sequence
`lam : ℕ → ℝ`, `∫ z, (∑' i : ℕ, lam i * (z i) ^ 2) ∂stdNormalSeqMeasure = ∑' i : ℕ, lam i`. -/
theorem integral_tsum_mul_sq_stdNormalSeqMeasure {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : Summable lam) :
    ∫ z, (∑' i : ℕ, lam i * (z i) ^ 2) ∂stdNormalSeqMeasure = ∑' i : ℕ, lam i := by
  have hF_int (i : ℕ) : Integrable (fun z : ℕ → ℝ ↦ lam i * (z i) ^ 2) stdNormalSeqMeasure :=
    (integrable_sq_eval_stdNormalSeqMeasure i).const_mul (lam i)
  have hnorm_eq (i : ℕ) :
      (∫ z, ‖lam i * (z i) ^ 2‖ ∂stdNormalSeqMeasure) = lam i := by
    have hpt (z : ℕ → ℝ) : ‖lam i * (z i) ^ 2‖ = lam i * (z i) ^ 2 :=
      Real.norm_of_nonneg (mul_nonneg (hlam i) (sq_nonneg _))
    simp_rw [hpt]
    rw [integral_const_mul, integral_sq_eval_stdNormalSeqMeasure, mul_one]
  have hF_sum : Summable fun i : ℕ ↦ ∫ z, ‖lam i * (z i) ^ 2‖ ∂stdNormalSeqMeasure :=
    hsum.congr fun i ↦ (hnorm_eq i).symm
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun i ↦ ?_
  rw [integral_const_mul, integral_sq_eval_stdNormalSeqMeasure, mul_one]

end StdNormalSeqMeasure

/-! ### 2. Karhunen–Loève chi-square series for centered Hilbert-space Gaussians -/

section KarhunenLoeveNormSqSeries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] in
private lemma countable_of_hilbertBasis' {ι : Type*} (b : HilbertBasis ι ℝ H) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (b i) (2⁻¹ : ℝ)) ?_
    (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  refine Metric.ball_disjoint_ball ?_
  have hsq : dist (b i) (b j) ^ 2 = 2 := by
    rw [dist_eq_norm, @norm_sub_sq ℝ, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
    norm_num
  nlinarith [dist_nonneg (x := b i) (y := b j)]

omit [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private lemma infinite_pos_eigenvalues_of_not_finiteDimensional_range {K : H →L[ℝ] H}
    (hrange : ¬ FiniteDimensional ℝ (LinearMap.range (K : H →ₗ[ℝ] H)))
    {s : Type*} (e : HilbertBasis s ℝ H) {nu : s → ℝ}
    (hKe : ∀ i : s, K (e i) = nu i • e i) (hnu_nn : ∀ i : s, 0 ≤ nu i) :
    Infinite {i : s // 0 < nu i} := by
  by_contra hnot_inf
  rw [not_infinite_iff_finite] at hnot_inf
  let W : Submodule ℝ H := Submodule.span ℝ (Set.range fun p : {i : s // 0 < nu i} ↦ e p.1)
  have hW_fin : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hW_closed : IsClosed (W : Set H) := W.isClosed_of_finiteDimensional
  have hle : LinearMap.range (K : H →ₗ[ℝ] H) ≤ W := by
    rintro _ ⟨x, rfl⟩
    have hhas : HasSum (fun i : s ↦ nu i • e.repr x i • e i) (K x) :=
      K.hasSum_smul_repr_of_apply_eq_smul e nu hKe x
    have hterm (i : s) : nu i • e.repr x i • e i ∈ W := by
      by_cases hpos : 0 < nu i
      · exact W.smul_mem _ (W.smul_mem _ (Submodule.subset_span ⟨⟨i, hpos⟩, rfl⟩))
      · have h0 : nu i = 0 := le_antisymm (not_lt.1 hpos) (hnu_nn i)
        simp [h0]
    rw [HasSum, SummationFilter.unconditional_filter] at hhas
    exact hW_closed.mem_of_tendsto hhas
      (Eventually.of_forall fun F ↦ W.sum_mem fun i _ ↦ hterm i)
  exact hrange (Submodule.finiteDimensional_of_le hle)

/-- **Karhunen–Loève chi-square series theorem for centered Hilbert-space Gaussians.**
Let `μ` be a centered (`∫ x, x ∂μ = 0`) Gaussian Borel probability measure on a second-countable
complete real Hilbert space `H`. Whenever `centeredCovarianceOperator μ` does not have
finite-dimensional range, there exists a sequence `lam : ℕ → ℝ` of **strictly positive** constants
(`∀ i : ℕ, 0 < lam i`) such that:
1. `Summable lam` and `∑' i : ℕ, lam i = (centeredCovarianceOperator μ).operatorTrace`,
2. `μ.map (fun x : H ↦ ‖x‖ ^ 2)` equals the pushforward of `stdNormalSeqMeasure` under
   `z ↦ ∑' i : ℕ, lam i * (z i) ^ 2`, and
3. for every positive scaling `c > 0`, `∀ i : ℕ, 0 < c * lam i` and
   `μ.map (fun x : H ↦ c * ‖x‖ ^ 2)` equals the pushforward of `stdNormalSeqMeasure` under
   `z ↦ ∑' i : ℕ, (c * lam i) * (z i) ^ 2`. -/
theorem IsGaussian.exists_pos_summable_map_norm_sq_eq {μ : Measure H} [IsGaussian μ]
    (h0 : ∫ x, x ∂μ = 0)
    (hrange : ¬ FiniteDimensional ℝ (LinearMap.range (centeredCovarianceOperator μ : H →ₗ[ℝ] H))) :
    ∃ lam : ℕ → ℝ,
      (∀ i : ℕ, 0 < lam i) ∧
      Summable lam ∧
      (∑' i : ℕ, lam i) = (centeredCovarianceOperator μ).operatorTrace ∧
      μ.map (fun x : H ↦ ‖x‖ ^ 2) =
        stdNormalSeqMeasure.map (fun z : ℕ → ℝ ↦ ∑' i : ℕ, lam i * (z i) ^ 2) ∧
      ∀ {c : ℝ}, 0 < c →
        (∀ i : ℕ, 0 < c * lam i) ∧
        μ.map (fun x : H ↦ c * ‖x‖ ^ 2) =
          stdNormalSeqMeasure.map (fun z : ℕ → ℝ ↦ ∑' i : ℕ, (c * lam i) * (z i) ^ 2) := by
  let K : H →L[ℝ] H := centeredCovarianceOperator μ
  have hLp : MemLp id 2 μ := IsGaussian.memLp_two_id (μ := μ)
  have hmean : μ[id] = 0 := h0
  have hK_pos : K.IsPositive := isPositive_centeredCovarianceOperator μ
  have hK_fin : K.nuclearENorm < ∞ := nuclearENorm_centeredCovarianceOperator_lt_top hLp
  have hK_tc := centeredCovarianceOperator_mem_traceClass hLp
  obtain ⟨s, e, nu, he_coe, hev⟩ := exists_hilbertBasis_forall_hasEigenvector
    (K.isCompactOperator_of_nuclearENorm_ne_top hK_fin.ne) hK_pos.isSymmetric
  have hKe (i : s) : K (e i) = nu i • e i := by
    rw [congrFun he_coe i]; exact (hev i).apply_eq_smul
  have hdiag (i : s) : ⟪e i, K (e i)⟫_ℝ = nu i := by
    rw [hKe i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
  have hnu_nn (i : s) : 0 ≤ nu i := by
    have h := hK_pos.re_inner_nonneg_right (e i)
    rw [RCLike.re_to_real, hdiag i] at h; exact h
  have hnu_sum : Summable nu :=
    .of_norm <| (summable_norm_inner_apply_of_mem_traceClass hK_tc e).congr fun i ↦ by
      rw [hdiag i]
  have hnu_trace : (∑' i : s, nu i) = K.operatorTrace := by
    rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hK_tc e]
    exact tsum_congr fun i ↦ (hdiag i).symm
  have : Countable s := countable_of_hilbertBasis' e
  let S_pos := {i : s // 0 < nu i}
  have : Countable S_pos := Subtype.countable
  have : Infinite S_pos :=
    infinite_pos_eigenvalues_of_not_finiteDimensional_range hrange e hKe hnu_nn
  obtain ⟨σ⟩ : Nonempty (ℕ ≃ S_pos) := nonempty_equiv_of_countable
  let lam : ℕ → ℝ := fun k ↦ nu (σ k).1
  have hlam_pos (k : ℕ) : 0 < lam k := (σ k).2
  have hlam_sum : Summable lam :=
    (σ.summable_iff (f := fun p : S_pos ↦ nu p.1)).2
      (hnu_sum.comp_injective Subtype.val_injective)
  have hlam_trace : (∑' k : ℕ, lam k) = K.operatorTrace := by
    rw [σ.tsum_eq (fun p : S_pos ↦ nu p.1), ← hnu_trace]
    change (∑' p : ↑{i : s | 0 < nu i}, nu p.1) = ∑' i : s, nu i
    rw [_root_.tsum_subtype]
    refine tsum_congr fun i ↦ ?_
    by_cases hi : i ∈ {i : s | 0 < nu i}
    · exact Set.indicator_of_mem hi nu
    · rw [Set.indicator_of_notMem hi]
      exact (le_antisymm (not_lt.1 hi) (hnu_nn i)).symm
  let v : ℕ → H := fun k ↦ e (σ k).1
  let Z : ℕ → H → ℝ := fun k x ↦ (√(lam k))⁻¹ * ⟪x, v k⟫_ℝ
  have hv_eig (k : ℕ) : K (v k) = lam k • v k := hKe (σ k).1
  have hv_ortho : Pairwise fun k l ↦ ⟪v k, v l⟫_ℝ = 0 := fun k l hkl ↦
    e.orthonormal.2 (Subtype.val_injective.ne (σ.injective.ne hkl))
  have hZ_meas (k : ℕ) : Measurable (Z k) := by fun_prop
  have hZ_indep : iIndepFun Z μ := by
    have hind0 := IsGaussian.iIndepFun_inner_sub_mean_of_pairwise_ortho (μ := μ) hv_eig hv_ortho
    simp_rw [hmean, sub_zero] at hind0
    exact hind0.comp (fun k (u : ℝ) ↦ (√(lam k))⁻¹ * u) (fun _ ↦ by fun_prop)
  have hZ_map (k : ℕ) : μ.map (Z k) = gaussianReal 0 1 := by
    have hlaw := IsGaussian.hasLaw_inv_sqrt_mul_inner_sub_mean_of_eigenvector (μ := μ)
      (e.orthonormal.1 (σ k).1) (hlam_pos k) (hv_eig k)
    simp_rw [hmean, sub_zero] at hlaw
    exact hlaw.map_eq
  have hZ_law_seq : μ.map (fun x k ↦ Z k x) = stdNormalSeqMeasure := by
    rw [hZ_indep.map_fun_eq_infinitePi_map hZ_meas, stdNormalSeqMeasure_def]
    simp_rw [hZ_map]
  have hae_zero : ∀ᵐ x ∂μ, ∀ j : s, ¬ 0 < nu j → ⟪x, e j⟫_ℝ ^ 2 = 0 := by
    rw [ae_all_iff]; intro j
    by_cases hj : 0 < nu j
    · exact ae_of_all _ fun _ h ↦ (h hj).elim
    · have hnu0 : nu j = 0 := le_antisymm (not_lt.1 hj) (hnu_nn j)
      have hLp' : MemLp (fun x : H ↦ x) 2 μ := hLp
      have hint_j : Integrable (fun x : H ↦ ⟪x, e j⟫_ℝ ^ 2) μ := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (hLp'.inner_const (𝕜 := ℝ) (e j)).integrable_norm_pow (p := 2) (by norm_num)
      have hint_eq0 : ∫ x, ⟪x, e j⟫_ℝ ^ 2 ∂μ = 0 := by
        have hcov := inner_centeredCovarianceOperator_eq_integral hLp (e j) (e j)
        simp_rw [hmean, sub_zero, ← sq] at hcov
        rw [← hcov, real_inner_comm, hdiag j, hnu0]
      have hae_j := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ sq_nonneg _) hint_j).1 hint_eq0
      filter_upwards [hae_j] with x hx _ using hx
  have hae_series : (fun x : H ↦ ∑' k : ℕ, lam k * (Z k x) ^ 2) =ᵐ[μ] fun x : H ↦ ‖x‖ ^ 2 := by
    filter_upwards [hae_zero] with x hx
    have hterm (k : ℕ) : lam k * (Z k x) ^ 2 = ⟪x, e (σ k).1⟫_ℝ ^ 2 := by
      dsimp only [Z, v]
      rw [mul_pow, inv_pow, Real.sq_sqrt (hlam_pos k).le, ← mul_assoc,
        mul_inv_cancel₀ (hlam_pos k).ne', one_mul]
    simp_rw [hterm]
    rw [σ.tsum_eq (fun p : S_pos ↦ ⟪x, e p.1⟫_ℝ ^ 2)]
    change (∑' p : ↑{i : s | 0 < nu i}, (fun i : s ↦ ⟪x, e i⟫_ℝ ^ 2) p.1) = ‖x‖ ^ 2
    rw [_root_.tsum_subtype {i : s | 0 < nu i} (fun i : s ↦ ⟪x, e i⟫_ℝ ^ 2)]
    have hind_eq : (∑' i : s, ({i : s | 0 < nu i}).indicator (fun i ↦ ⟪x, e i⟫_ℝ ^ 2) i) =
        ∑' i : s, ⟪x, e i⟫_ℝ ^ 2 := by
      refine tsum_congr fun i ↦ ?_
      by_cases hi : i ∈ {i : s | 0 < nu i}
      · exact Set.indicator_of_mem hi _
      · rw [Set.indicator_of_notMem hi, hx i hi]
    rw [hind_eq, ← real_inner_self_eq_norm_sq x, ← e.tsum_inner_mul_inner x x]
    exact tsum_congr fun i ↦ by rw [real_inner_comm (e i) x, sq]
  have hmap_norm : μ.map (fun x : H ↦ ‖x‖ ^ 2) =
      stdNormalSeqMeasure.map (fun z : ℕ → ℝ ↦ ∑' i : ℕ, lam i * (z i) ^ 2) := by
    rw [← hZ_law_seq,
      Measure.map_map (measurable_tsum_mul_sq lam) (measurable_pi_iff.2 hZ_meas)]
    exact Measure.map_congr hae_series.symm
  refine ⟨lam, hlam_pos, hlam_sum, hlam_trace, hmap_norm, fun {c} hc ↦
    ⟨fun i ↦ mul_pos hc (hlam_pos i), ?_⟩⟩
  have h1 : μ.map (fun x : H ↦ c * ‖x‖ ^ 2) =
      (μ.map (fun x : H ↦ ‖x‖ ^ 2)).map (fun u : ℝ ↦ c * u) :=
    (Measure.map_map (by fun_prop) (by fun_prop)).symm
  rw [h1, hmap_norm, Measure.map_map (by fun_prop) (measurable_tsum_mul_sq lam)]
  congr 1; ext z
  simp only [Function.comp_apply, mul_assoc, ← tsum_mul_left]

/-- **Positive-scaling Karhunen–Loève chi-square series corollary.** Under the hypotheses of
`IsGaussian.exists_pos_summable_map_norm_sq_eq`, for any `0 < c`, the law of `x ↦ c * ‖x‖ ^ 2`
under `μ` is represented by a strictly positive summable weight sequence summing to
`c * (centeredCovarianceOperator μ).operatorTrace`. -/
theorem IsGaussian.exists_pos_summable_map_const_mul_norm_sq_eq {μ : Measure H} [IsGaussian μ]
    (h0 : ∫ x, x ∂μ = 0)
    (hrange : ¬ FiniteDimensional ℝ (LinearMap.range (centeredCovarianceOperator μ : H →ₗ[ℝ] H)))
    {c : ℝ} (hc : 0 < c) :
    ∃ lam : ℕ → ℝ,
      (∀ i : ℕ, 0 < lam i) ∧
      Summable lam ∧
      (∑' i : ℕ, lam i) = c * (centeredCovarianceOperator μ).operatorTrace ∧
      μ.map (fun x : H ↦ c * ‖x‖ ^ 2) =
        stdNormalSeqMeasure.map (fun z : ℕ → ℝ ↦ ∑' i : ℕ, lam i * (z i) ^ 2) := by
  obtain ⟨lam₀, hpos₀, hsum₀, htr₀, -, hscale⟩ :=
    IsGaussian.exists_pos_summable_map_norm_sq_eq h0 hrange
  obtain ⟨hpos_c, hmap_c⟩ := hscale hc
  exact ⟨fun i ↦ c * lam₀ i, hpos_c, hsum₀.mul_left c, by rw [tsum_mul_left, htr₀], hmap_c⟩

omit [SecondCountableTopology H] in
/-- **Sharpness / negative witness on `Measure.dirac 0`.** The degenerate centered Gaussian measure
`Measure.dirac (0 : H)` has finite-dimensional covariance range (of rank `0`), and its squared-norm
law **cannot** be represented as `stdNormalSeqMeasure.map (fun z ↦ ∑' i, lam i * (z i) ^ 2)` for
any summable sequence `lam : ℕ → ℝ` of strictly positive weights. -/
theorem not_exists_pos_summable_dirac_zero_map_norm_sq_eq :
    FiniteDimensional ℝ
      (LinearMap.range (centeredCovarianceOperator (Measure.dirac (0 : H)) : H →ₗ[ℝ] H)) ∧
    ¬ ∃ lam : ℕ → ℝ, (∀ i, 0 < lam i) ∧ Summable lam ∧
      (Measure.dirac (0 : H)).map (fun x : H ↦ ‖x‖ ^ 2) =
        stdNormalSeqMeasure.map (fun z : ℕ → ℝ ↦ ∑' i : ℕ, lam i * (z i) ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [centeredCovarianceOperator_dirac]
    have hbot : LinearMap.range ((0 : H →L[ℝ] H) : H →ₗ[ℝ] H) = (⊥ : Submodule ℝ H) :=
      LinearMap.range_zero
    rw [hbot]; infer_instance
  · rintro ⟨lam, hpos, hsum, hmap⟩
    have hdirac : (Measure.dirac (0 : H)).map (fun x : H ↦ ‖x‖ ^ 2) = Measure.dirac (0 : ℝ) := by
      rw [Measure.map_dirac' (f := fun x : H ↦ ‖x‖ ^ 2) (by fun_prop)]; simp
    rw [hdirac] at hmap
    have hint_lhs : ∫ u : ℝ, u ∂(Measure.dirac (0 : ℝ)) = 0 := integral_dirac id 0
    have hint_rhs :
        ∫ u : ℝ, u ∂(stdNormalSeqMeasure.map fun z : ℕ → ℝ ↦ ∑' i : ℕ, lam i * (z i) ^ 2) =
          ∑' i : ℕ, lam i := by
      rw [integral_map (measurable_tsum_mul_sq lam).aemeasurable (f := fun u : ℝ ↦ u)
        aestronglyMeasurable_id]
      exact integral_tsum_mul_sq_stdNormalSeqMeasure (fun i ↦ (hpos i).le) hsum
    have htsum0 : (∑' i : ℕ, lam i) = 0 := by rw [← hint_rhs, ← hmap, hint_lhs]
    have hle : lam 0 ≤ ∑' i : ℕ, lam i := hsum.le_tsum 0 fun i _ ↦ (hpos i).le
    linarith [hpos 0]

/-- **Nontrivial infinite-dimensional positive witness on `ℓ^2(ℕ, ℝ)`.** Equipping `ℓ^2(ℕ, ℝ)`
with its Borel σ-algebra, there exist a centered full-support Gaussian Borel probability measure
`μ` on `ℓ^2(ℕ, ℝ)` with infinite-dimensional covariance range and a strictly positive summable
sequence `lam : ℕ → ℝ` representing `μ.map (fun x ↦ ‖x‖ ^ 2)` via `stdNormalSeqMeasure`. -/
theorem exists_hilbertGaussian_l2Nat_norm_sq_series :
    let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    ∃ (μ : Measure ℓ^2(ℕ, ℝ)) (lam : ℕ → ℝ),
      IsGaussian μ ∧
      ∫ x, x ∂μ = 0 ∧
      μ.support = Set.univ ∧
      ¬ FiniteDimensional ℝ
          (LinearMap.range (centeredCovarianceOperator μ : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ))) ∧
      (∀ i : ℕ, 0 < lam i) ∧
      Summable lam ∧
      (∑' i : ℕ, lam i) = (centeredCovarianceOperator μ).operatorTrace ∧
      μ.map (fun x : ℓ^2(ℕ, ℝ) ↦ ‖x‖ ^ 2) =
        stdNormalSeqMeasure.map (fun z : ℕ → ℝ ↦ ∑' i : ℕ, lam i * (z i) ^ 2) := by
  let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
  have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
  have : SecondCountableTopology ℓ^2(ℕ, ℝ) :=
    UniformSpace.secondCountable_of_separable ℓ^2(ℕ, ℝ)
  obtain ⟨C, hpos, htc, hker, hsupp, -⟩ := exists_hilbertGaussian_support_eq_univ_l2Nat
  let μ : Measure ℓ^2(ℕ, ℝ) := hilbertGaussian 0 C
  have hcov : centeredCovarianceOperator μ = C :=
    centeredCovarianceOperator_hilbertGaussian 0 hpos htc
  have h0 : ∫ x, x ∂μ = 0 := integral_hilbertGaussian 0 C
  have hrange :
      ¬ FiniteDimensional ℝ
          (LinearMap.range (centeredCovarianceOperator μ : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ))) := by
    rw [hcov]
    intro hfd
    let e_inj : ℓ^2(ℕ, ℝ) ≃ₗ[ℝ] LinearMap.range (C : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) :=
      LinearEquiv.ofInjective (C : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) (LinearMap.ker_eq_bot.1 hker)
    have : FiniteDimensional ℝ ℓ^2(ℕ, ℝ) := e_inj.symm.finiteDimensional
    let b : HilbertBasis ℕ ℝ ℓ^2(ℕ, ℝ) :=
      HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ^2(ℕ, ℝ))
    let r := Module.finrank ℝ ℓ^2(ℕ, ℝ)
    have hli : LinearIndependent ℝ (fun k : Fin (r + 1) ↦ b k.1) :=
      (b.orthonormal.comp _ Fin.val_injective).linearIndependent
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  obtain ⟨lam, hlam_pos, hlam_sum, hlam_tr, hmap, -⟩ :=
    IsGaussian.exists_pos_summable_map_norm_sq_eq h0 hrange
  exact ⟨μ, lam, inferInstance, h0, hsupp, hrange, hlam_pos, hlam_sum, hlam_tr, hmap⟩

end KarhunenLoeveNormSqSeries

/-! ### 3. Gaussian pushforward and Gram-matrix infinite-rank criteria -/

section GaussianPushforwardAndGramCriterion

private lemma norm_cexp_ofReal_mul_I_sub_le' (a b : ℝ) :
    ‖exp ((a : ℂ) * I) - exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  rw [show exp ((a : ℂ) * I) - exp ((b : ℂ) * I) =
      exp ((b : ℂ) * I) * (exp (((a - b : ℝ) : ℂ) * I) - 1) by
    rw [mul_sub, mul_one, ← Complex.exp_add, ← add_mul, ← ofReal_add, add_sub_cancel],
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let u : ℝ := a - b
  have hsq : ‖exp ((u : ℂ) * I) - 1‖ ^ 2 = 4 * Real.sin (u / 2) ^ 2 := by
    rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, add_re, cos_ofReal_re, mul_re, sin_ofReal_re, I_re, mul_zero,
      sin_ofReal_im, I_im, mul_one, sub_zero, add_zero, one_re, sub_im, add_im, cos_ofReal_im,
      mul_im, zero_add, one_im]
    have h2 := Real.cos_two_mul (u / 2)
    have hsc := Real.sin_sq_add_cos_sq (u / 2)
    ring_nf at h2 hsc ⊢; nlinarith [Real.sin_sq_add_cos_sq u]
  have h1 : |Real.sin (u / 2)| ^ 2 ≤ |u / 2| ^ 2 := sq_le_sq.2 (by simpa using Real.abs_sin_le_abs)
  have h2 : 4 * |u / 2| ^ 2 = |u| ^ 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  rw [← sq_abs (Real.sin (u / 2))] at hsq
  nlinarith [norm_nonneg (exp ((u : ℂ) * I) - 1), abs_nonneg u]

private lemma tendsto_integral_sq_of_tendsto_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {U : Ω → ℝ}
    (hY : ∀ m, MemLp (Y m) 2 P) (hU : MemLp U 2 P)
    (htend : Tendsto (fun m ↦ ∫ ω, (Y m ω - U ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ ω, (Y m ω) ^ 2 ∂P) atTop (𝓝 (∫ ω, (U ω) ^ 2 ∂P)) := by
  have hU2_int : Integrable (fun ω ↦ (U ω) ^ 2) P := hU.integrable_sq
  have hU2_nn : 0 ≤ ∫ ω, (U ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  let M : ℝ := (∫ ω, (U ω) ^ 2 ∂P) + 1; have hM_pos : 0 < M := by positivity
  let α : ℝ := (ε / 2) / M; have hα_pos : 0 < α := by positivity
  let K : ℝ := 1 + α⁻¹; have hK_pos : 0 < K := by positivity
  filter_upwards [htend.eventually (gt_mem_nhds (div_pos (half_pos hε) hK_pos))] with m hm
  have hYm2_int : Integrable (fun ω ↦ (Y m ω) ^ 2) P := (hY m).integrable_sq
  have hDm2_int : Integrable (fun ω ↦ (Y m ω - U ω) ^ 2) P := ((hY m).sub hU).integrable_sq
  rw [Real.dist_eq, ← integral_sub hYm2_int hU2_int]
  have hle : |∫ ω, ((Y m ω) ^ 2 - (U ω) ^ 2) ∂P| ≤
      α * ∫ ω, (U ω) ^ 2 ∂P + K * ∫ ω, (Y m ω - U ω) ^ 2 ∂P := by
    refine (abs_integral_le_integral_abs).trans ((integral_mono (hYm2_int.sub hU2_int).abs
      ((hU2_int.const_mul α).add (hDm2_int.const_mul K)) fun ω ↦ ?_).trans ?_)
    · dsimp only [Pi.abs_apply, Pi.sub_apply, Pi.add_apply]
      let u := U ω; let d := Y m ω - U ω
      rw [show (Y m ω) ^ 2 - (U ω) ^ 2 = d ^ 2 + 2 * u * d by dsimp only [u, d]; ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_of_nonneg (sq_nonneg d)]
      have hyoung : |2 * u * d| ≤ α * u ^ 2 + α⁻¹ * d ^ 2 := by
        have hmul : 0 ≤ α * (α * u ^ 2 + α⁻¹ * d ^ 2 - |2 * u * d|) := by
          have hid2 : α * (α * u ^ 2 + α⁻¹ * d ^ 2 - |2 * u * d|) = (α * |u| - |d|) ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos, ← sq_abs u, ← sq_abs d]
            calc α * (α * |u| ^ 2 + α⁻¹ * |d| ^ 2 - 2 * |u| * |d|)
                = α ^ 2 * |u| ^ 2 + (α * α⁻¹) * |d| ^ 2 - 2 * α * |u| * |d| := by ring
              _ = (α * |u| - |d|) ^ 2 := by rw [mul_inv_cancel₀ hα_pos.ne']; ring
          rw [hid2]; exact sq_nonneg _
        exact sub_nonneg.1 (nonneg_of_mul_nonneg_right hmul hα_pos)
      dsimp only [K]; linarith
    · dsimp only [Pi.add_apply]
      rw [integral_add (hU2_int.const_mul α) (hDm2_int.const_mul K),
        integral_const_mul, integral_const_mul]
  have hαU : α * ∫ ω, (U ω) ^ 2 ∂P < ε / 2 := by
    have h1 : α * M = ε / 2 := div_mul_cancel₀ (ε / 2) hM_pos.ne'
    have h2 : ∫ ω, (U ω) ^ 2 ∂P < M := by dsimp only [M]; linarith
    nlinarith
  have hKD : K * ∫ ω, (Y m ω - U ω) ^ 2 ∂P < ε / 2 :=
    (mul_lt_mul_of_pos_left hm hK_pos).trans_eq (mul_div_cancel₀ _ hK_pos.ne')
  linarith

/-- **Gaussian pushforward criterion via `L^2`-limits of centered Gaussian linear forms.**
Let `(Ω, P)` be a probability space, `H` a complete real Hilbert space equipped with its Borel
σ-algebra, and `X : Ω → H` a centered (`∫ ω, X ω ∂P = 0`) square-integrable (`MemLp X 2 P`) random
element. Suppose that for every `h : H` there exists a sequence `Y : ℕ → Ω → ℝ` of centered
Gaussian random variables (`∀ m, HasGaussianLaw (Y m) P` and `∀ m, ∫ ω, Y m ω ∂P = 0`) converging
in `L^2(P)` to `ω ↦ ⟪X ω, h⟫_ℝ`. Then `P.map X` is a centered Gaussian Borel probability measure on
`H` (`IsGaussian (P.map X)` and `∫ z, z ∂(P.map X) = 0`). -/
theorem isGaussian_map_of_forall_inner_tendsto_l2 {Ω H : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] {X : Ω → H}
    (hX_lp : MemLp X 2 P) (hX0 : ∫ ω, X ω ∂P = 0)
    (hL2 : ∀ h : H, ∃ Y : ℕ → Ω → ℝ, (∀ m, HasGaussianLaw (Y m) P) ∧
      (∀ m, ∫ ω, Y m ω ∂P = 0) ∧
      Tendsto (fun m ↦ ∫ ω, (Y m ω - ⟪X ω, h⟫_ℝ) ^ 2 ∂P) atTop (𝓝 0)) :
    IsGaussian (P.map X) ∧ ∫ z, z ∂(P.map X) = 0 := by
  have hX_ae : AEMeasurable X P := hX_lp.aemeasurable
  have hmean_map : ∫ z, z ∂(P.map X) = 0 := by
    rw [integral_map hX_ae (f := fun z : H ↦ z)
      hX_lp.aestronglyMeasurable.aestronglyMeasurable_id_map]
    exact hX0
  refine ⟨isGaussian_iff_charFun_eq.2 fun t ↦ ?_, hmean_map⟩
  obtain ⟨Y, hYg, hY0, hYt⟩ := hL2 t
  let U : Ω → ℝ := fun ω ↦ ⟪X ω, t⟫_ℝ
  have hU_lp : MemLp U 2 P := hX_lp.inner_const t
  have hchar_X : charFun (P.map X) t = ∫ ω, exp ((U ω : ℂ) * I) ∂P := by
    rw [charFun_apply, integral_map hX_ae (by fun_prop)]
  have hmean_t : (P.map X)[fun z ↦ ⟪t, z⟫_ℝ] = 0 := by
    rw [integral_map hX_ae (by fun_prop), integral_inner (hX_lp.integrable one_le_two),
      hX0, inner_zero_right]
  have hvar_t : Var[fun z ↦ ⟪t, z⟫_ℝ; P.map X] = ∫ ω, (U ω) ^ 2 ∂P := by
    have hUt_mean : P[fun ω ↦ ⟪t, X ω⟫_ℝ] = 0 := by
      rw [integral_inner (hX_lp.integrable one_le_two), hX0, inner_zero_right]
    rw [variance_map (by fun_prop) hX_ae]
    dsimp only [Function.comp_def]
    rw [variance_eq_integral (hX_lp.const_inner t).aemeasurable]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only [U]; rw [hUt_mean, sub_zero, real_inner_comm])
  have hY_cf (m : ℕ) :
      ∫ ω, exp ((Y m ω : ℂ) * I) ∂P = exp (-(((∫ ω, (Y m ω) ^ 2 ∂P : ℝ) : ℂ) / 2)) := by
    have hYm_lp : MemLp (Y m) 2 P := (hYg m).memLp_two
    have hYm_var : Var[Y m; P] = ∫ ω, (Y m ω) ^ 2 ∂P := by
      rw [variance_eq_integral hYm_lp.aemeasurable]; simp_rw [hY0 m, sub_zero]
    have hcf : ∫ ω, exp ((Y m ω : ℂ) * I) ∂P = charFun (P.map (Y m)) 1 := by
      rw [charFun_apply_real, integral_map hYm_lp.aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; congr 1; push_cast; ring)
    rw [hcf, (hYg m).map_eq_gaussianReal, charFun_gaussianReal]
    have hm0 : P[Y m] = 0 := hY0 m
    rw [hm0, hYm_var, Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _)]
    congr 1; push_cast; ring
  have hlim_lhs : Tendsto (fun m ↦ ∫ ω, exp ((Y m ω : ℂ) * I) ∂P) atTop
      (𝓝 (∫ ω, exp ((U ω : ℂ) * I) ∂P)) := by
    have hint_U : Integrable (fun ω ↦ exp ((U ω : ℂ) * I)) P :=
      Integrable.of_bound
        (((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal).mul continuous_const)).measurable.comp_aemeasurable
          hU_lp.aemeasurable).aestronglyMeasurable) 1
        (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    let K : ℝ := 1 / ε
    have hK_pos : 0 < K := by positivity
    filter_upwards [hYt.eventually (gt_mem_nhds (div_pos (half_pos hε) hK_pos))] with m hm
    have hYm_lp : MemLp (Y m) 2 P := (hYg m).memLp_two
    have hint_Ym : Integrable (fun ω ↦ exp ((Y m ω : ℂ) * I)) P :=
      Integrable.of_bound
        (((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal).mul continuous_const)).measurable.comp_aemeasurable
          hYm_lp.aemeasurable).aestronglyMeasurable) 1
        (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    have hDm2_int : Integrable (fun ω ↦ (Y m ω - U ω) ^ 2) P := (hYm_lp.sub hU_lp).integrable_sq
    rw [dist_eq_norm, ← integral_sub hint_Ym hint_U]
    have hle : ‖∫ ω, (exp ((Y m ω : ℂ) * I) - exp ((U ω : ℂ) * I)) ∂P‖ ≤
        ε / 2 + K * ∫ ω, (Y m ω - U ω) ^ 2 ∂P := by
      refine (norm_integral_le_integral_norm _).trans ((integral_mono (hint_Ym.sub hint_U).norm
        ((integrable_const (ε / 2)).add (hDm2_int.const_mul K)) fun ω ↦ ?_).trans ?_)
      · refine (norm_cexp_ofReal_mul_I_sub_le' _ _).trans (le_of_mul_le_mul_left ?_ hε)
        dsimp only [Pi.add_apply]
        have hK_mul : ε * K = 1 := mul_one_div_cancel hε.ne'
        let d := Y m ω - U ω
        nlinarith [sq_nonneg (|d| - ε / 2), sq_abs d]
      · dsimp only [Pi.add_apply]
        rw [integral_add (integrable_const _) (hDm2_int.const_mul K), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    have hKD : K * ∫ ω, (Y m ω - U ω) ^ 2 ∂P < ε / 2 :=
      (mul_lt_mul_of_pos_left hm hK_pos).trans_eq (mul_div_cancel₀ _ hK_pos.ne')
    linarith
  have hlim_rhs : Tendsto (fun m ↦ ∫ ω, exp ((Y m ω : ℂ) * I) ∂P) atTop
      (𝓝 (exp (-(((∫ ω, (U ω) ^ 2 ∂P : ℝ) : ℂ) / 2)))) := by
    simp_rw [hY_cf]
    have hsq_lim := tendsto_integral_sq_of_tendsto_sub_sq (fun m ↦ (hYg m).memLp_two) hU_lp hYt
    exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.div_const 2).neg)).tendsto _).comp hsq_lim
  rw [hchar_X, integral_complex_ofReal, hmean_t, hvar_t, ofReal_zero, zero_mul, zero_sub]
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- **Strict row diagonal dominance implies matrix invertibility (`IsUnit M.det`).**
If `∑ b ∈ Finset.univ.erase a, |M a b| < M a a` for every row `a`, then `IsUnit M.det`. -/
theorem isUnit_det_of_strictDiagDom {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (h : ∀ a : n, ∑ b ∈ Finset.univ.erase a, |M a b| < M a a) :
    IsUnit M.det := by
  refine isUnit_iff_ne_zero.2 (det_ne_zero_of_sum_row_lt_diag fun a ↦ ?_)
  have hsum_nn : 0 ≤ ∑ b ∈ Finset.univ.erase a, |M a b| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hdiag_pos : 0 < M a a := hsum_nn.trans_lt (h a)
  simpa only [Real.norm_eq_abs, abs_of_pos hdiag_pos] using h a

/-- For a centered (`∫ x, x ∂μ = 0`) square-integrable (`MemLp id 2 μ`) finite Borel measure `μ` on
a complete real Hilbert space `H`, `⟪centeredCovarianceOperator μ u, v⟫_ℝ` equals the uncentered
second-moment inner-product integral `∫ x, ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ ∂μ`. -/
theorem inner_centeredCovarianceOperator_of_integral_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [IsFiniteMeasure μ] (hLp : MemLp id 2 μ) (h0 : ∫ x, x ∂μ = 0) (u v : H) :
    ⟪centeredCovarianceOperator μ u, v⟫_ℝ = ∫ x, ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ ∂μ := by
  have hmean : μ[id] = 0 := h0
  simpa only [hmean, sub_zero] using inner_centeredCovarianceOperator_eq_integral hLp u v

/-- **General Gram-matrix nonsingularity criterion for infinite operator rank.**
If for every `N : ℕ` there exist `f : Fin N → H` such that the `N × N` bilinear matrix
`Matrix.of (fun a b ↦ ⟪T (f a), f b⟫_ℝ)` has invertible determinant, then `LinearMap.range T` is
not finite-dimensional. -/
theorem not_finiteDimensional_range_of_gram_isUnit_det {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H →L[ℝ] H)
    (hgram : ∀ N : ℕ, ∃ f : Fin N → H,
      IsUnit (Matrix.of fun a b : Fin N ↦ ⟪T (f a), f b⟫_ℝ).det) :
    ¬ FiniteDimensional ℝ (LinearMap.range (T : H →ₗ[ℝ] H)) := by
  intro hfd
  let d := Module.finrank ℝ (LinearMap.range (T : H →ₗ[ℝ] H))
  obtain ⟨f, hdet⟩ := hgram (d + 1)
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun a b : Fin (d + 1) ↦ ⟪T (f a), f b⟫_ℝ
  let g : Fin (d + 1) → LinearMap.range (T : H →ₗ[ℝ] H) :=
    fun a ↦ ⟨T (f a), LinearMap.mem_range_self (T : H →ₗ[ℝ] H) (f a)⟩
  have hli : LinearIndependent ℝ g := Fintype.linearIndependent_iff.2 fun c hc ↦ by
    have hcH : ∑ a : Fin (d + 1), c a • T (f a) = 0 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero, g] using
        congrArg (Subtype.val : LinearMap.range (T : H →ₗ[ℝ] H) → H) hc
    have hmul : Mᵀ.mulVec c = 0 := by
      ext b
      have hb : ⟪∑ a : Fin (d + 1), c a • T (f a), f b⟫_ℝ = 0 := by rw [hcH, inner_zero_left]
      rw [sum_inner] at hb
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
        inner_smul_left, RCLike.conj_to_real, mul_comm (c _), Pi.zero_apply] using hb
    have hMT_det : IsUnit Mᵀ.det := by rw [Matrix.det_transpose]; exact hdet
    have hc_zero : c = 0 := by
      have hinv := congrArg Mᵀ⁻¹.mulVec hmul
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMT_det, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
    exact fun a ↦ congrFun hc_zero a
  have hcard := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at hcard; omega

/-- **Covariance Gram-matrix nonsingularity criterion for infinite covariance rank.**
If for every `N : ℕ` there exist test vectors `f : Fin N → H` whose `N × N` covariance Gram matrix
`Matrix.of (fun a b ↦ ⟪centeredCovarianceOperator μ (f a), f b⟫_ℝ)` has invertible determinant,
then `centeredCovarianceOperator μ` does not have finite-dimensional range. -/
theorem not_finiteDimensional_range_centeredCovarianceOperator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] {μ : Measure H}
    (hgram : ∀ N : ℕ, ∃ f : Fin N → H,
      IsUnit (Matrix.of fun a b : Fin N ↦ ⟪centeredCovarianceOperator μ (f a), f b⟫_ℝ).det) :
    ¬ FiniteDimensional ℝ (LinearMap.range (centeredCovarianceOperator μ : H →ₗ[ℝ] H)) :=
  not_finiteDimensional_range_of_gram_isUnit_det (centeredCovarianceOperator μ) hgram

/-- **Centered second-moment Gram-matrix nonsingularity criterion for infinite covariance rank.**
Let `μ` be a centered (`∫ x, x ∂μ = 0`) square-integrable (`MemLp id 2 μ`) finite Borel measure on
a complete real Hilbert space `H`. If for every `N : ℕ` there exist `f : Fin N → H` such that the
second-moment Gram matrix `Matrix.of (fun a b ↦ ∫ x, ⟪x, f a⟫_ℝ * ⟪x, f b⟫_ℝ ∂μ)` has invertible
determinant, then `centeredCovarianceOperator μ` does not have finite-dimensional range. -/
theorem not_finiteDimensional_range_of_integral_gram_isUnit_det {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] {μ : Measure H}
    [IsFiniteMeasure μ] (hLp : MemLp id 2 μ) (h0 : ∫ x, x ∂μ = 0)
    (hgram : ∀ N : ℕ, ∃ f : Fin N → H,
      IsUnit (Matrix.of fun a b : Fin N ↦ ∫ x, ⟪x, f a⟫_ℝ * ⟪x, f b⟫_ℝ ∂μ).det) :
    ¬ FiniteDimensional ℝ (LinearMap.range (centeredCovarianceOperator μ : H →ₗ[ℝ] H)) := by
  refine not_finiteDimensional_range_centeredCovarianceOperator fun N ↦ ?_
  obtain ⟨f, hf⟩ := hgram N; refine ⟨f, ?_⟩
  simp_rw [inner_centeredCovarianceOperator_of_integral_eq_zero hLp h0]; exact hf

/-- **Strict-diagonal-dominance covariance Gram criterion for infinite covariance rank.**
If for every `N : ℕ` there exist `f : Fin N → H` whose covariance Gram matrix
`M := Matrix.of (fun a b ↦ ⟪centeredCovarianceOperator μ (f a), f b⟫_ℝ)` is strictly row
diagonally dominant (`∀ a, ∑ b ∈ Finset.univ.erase a, |M a b| < M a a`), then
`centeredCovarianceOperator μ` does not have finite-dimensional range. -/
theorem not_finiteDimensional_range_of_gram_strictDiagDom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] {μ : Measure H}
    (hdom : ∀ N : ℕ, ∃ f : Fin N → H,
      let M := Matrix.of fun a b : Fin N ↦ ⟪centeredCovarianceOperator μ (f a), f b⟫_ℝ
      ∀ a : Fin N, ∑ b ∈ Finset.univ.erase a, |M a b| < M a a) :
    ¬ FiniteDimensional ℝ (LinearMap.range (centeredCovarianceOperator μ : H →ₗ[ℝ] H)) :=
  not_finiteDimensional_range_centeredCovarianceOperator fun N ↦
    let ⟨f, hf⟩ := hdom N; ⟨f, isUnit_det_of_strictDiagDom hf⟩

/-- **End-to-end synthesis: `L^2`-Gaussian linear forms plus nonsingular second-moment Gram
matrices yield a strictly positive chi-square series law for `‖X ω‖ ^ 2`.**
Let `(Ω, P)` be a probability space, `H` a second-countable complete real Hilbert space with Borel
σ-algebra, and `X : Ω → H` a centered square-integrable random element such that:
1. every inner product `ω ↦ ⟪X ω, h⟫_ℝ` is an `L^2(P)`-limit of centered Gaussian random variables,
   and
2. for every `N : ℕ` there exist `f : Fin N → H` whose second-moment Gram matrix
   `Matrix.of (fun a b ↦ ∫ ω, ⟪X ω, f a⟫_ℝ * ⟪X ω, f b⟫_ℝ ∂P)` has invertible determinant.
Then there exists a strictly positive summable sequence `lam : ℕ → ℝ` with
`∑' i, lam i = ∫ ω, ‖X ω‖ ^ 2 ∂P` such that `P.map (fun ω ↦ ‖X ω‖ ^ 2)` (and `P.map (fun ω ↦ c *
‖X ω‖ ^ 2)` for every `c > 0`) equals the corresponding weighted chi-square series pushforward of
`stdNormalSeqMeasure`. -/
theorem exists_pos_summable_map_norm_sq_eq_of_tendsto_l2_of_gram {Ω H : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {X : Ω → H}
    (hX_lp : MemLp X 2 P) (hX0 : ∫ ω, X ω ∂P = 0)
    (hL2 : ∀ h : H, ∃ Y : ℕ → Ω → ℝ, (∀ m, HasGaussianLaw (Y m) P) ∧
      (∀ m, ∫ ω, Y m ω ∂P = 0) ∧
      Tendsto (fun m ↦ ∫ ω, (Y m ω - ⟪X ω, h⟫_ℝ) ^ 2 ∂P) atTop (𝓝 0))
    (hgram : ∀ N : ℕ, ∃ f : Fin N → H,
      IsUnit (Matrix.of fun a b : Fin N ↦ ∫ ω, ⟪X ω, f a⟫_ℝ * ⟪X ω, f b⟫_ℝ ∂P).det) :
    ∃ lam : ℕ → ℝ, (∀ i : ℕ, 0 < lam i) ∧ Summable lam ∧
      (∑' i : ℕ, lam i) = ∫ ω, ‖X ω‖ ^ 2 ∂P ∧
      P.map (fun ω ↦ ‖X ω‖ ^ 2) =
        stdNormalSeqMeasure.map (fun z : ℕ → ℝ ↦ ∑' i : ℕ, lam i * (z i) ^ 2) ∧
      ∀ {c : ℝ}, 0 < c → (∀ i : ℕ, 0 < c * lam i) ∧
        P.map (fun ω ↦ c * ‖X ω‖ ^ 2) =
          stdNormalSeqMeasure.map (fun z : ℕ → ℝ ↦ ∑' i : ℕ, (c * lam i) * (z i) ^ 2) := by
  obtain ⟨hμ_gauss, hμ0⟩ := isGaussian_map_of_forall_inner_tendsto_l2 hX_lp hX0 hL2
  let μ : Measure H := P.map X; have : IsGaussian μ := hμ_gauss
  have hLp_id : MemLp id 2 μ := IsGaussian.memLp_two_id (μ := μ)
  have hX_ae : AEMeasurable X P := hX_lp.aemeasurable
  have hrange :
      ¬ FiniteDimensional ℝ (LinearMap.range (centeredCovarianceOperator μ : H →ₗ[ℝ] H)) := by
    refine not_finiteDimensional_range_of_integral_gram_isUnit_det hLp_id hμ0 fun N ↦ ?_
    obtain ⟨f, hf⟩ := hgram N; refine ⟨f, ?_⟩
    have hentry (a b : Fin N) :
        (∫ x, ⟪x, f a⟫_ℝ * ⟪x, f b⟫_ℝ ∂μ) = ∫ ω, ⟪X ω, f a⟫_ℝ * ⟪X ω, f b⟫_ℝ ∂P :=
      integral_map hX_ae (by fun_prop)
    simp_rw [hentry]; exact hf
  obtain ⟨lam, hpos, hsum, htr, hmap, hscale⟩ :=
    IsGaussian.exists_pos_summable_map_norm_sq_eq (μ := μ) hμ0 hrange
  have htr_eq : (centeredCovarianceOperator μ).operatorTrace = ∫ ω, ‖X ω‖ ^ 2 ∂P := by
    have hμ_id : μ[id] = 0 := hμ0
    rw [operatorTrace_centeredCovarianceOperator hLp_id]; simp_rw [hμ_id, sub_zero]
    exact integral_map hX_ae (by fun_prop)
  have hmap_X : P.map (fun ω ↦ ‖X ω‖ ^ 2) = μ.map (fun x : H ↦ ‖x‖ ^ 2) :=
    (AEMeasurable.map_map_of_aemeasurable (g := fun x : H ↦ ‖x‖ ^ 2) (by fun_prop) hX_ae).symm
  refine ⟨lam, hpos, hsum, htr.trans htr_eq, hmap_X.trans hmap, fun {c} hc ↦ ?_⟩
  obtain ⟨hpos_c, hmap_c⟩ := hscale hc
  exact ⟨hpos_c, hmap_c ▸ (AEMeasurable.map_map_of_aemeasurable
    (g := fun x : H ↦ c * ‖x‖ ^ 2) (by fun_prop) hX_ae).symm⟩

end GaussianPushforwardAndGramCriterion

end ProbabilityTheory
