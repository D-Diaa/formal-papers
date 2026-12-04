module

public import PaperLib.Probability.MonteCarlo.ExcursionImportance.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Moments.Variance

/-!
# Chebyshev Replica Efficiency and Gaussian Excursion Importance Sampling

This module develops general Chebyshev strong-efficiency replica bounds, their specialization to
Adler–Blanchet–Liu excursion estimators, and threshold-uniform Gaussian excursion importance
sampling:

1. **Chebyshev replica concentration and strong efficiency**: pairwise-independent replica tail
   bounds accounting for discretization relative bias $\beta_{\mathrm{rel}}(w, w_T)$, sample-size
   guarantees, and strict $<\alpha$ bounds under strict variance domination.
2. **Adler–Blanchet–Liu replica concentration**: specialization to identically distributed
   Adler–Blanchet–Liu replicas and measurable pushforwards of $\mathbb{Q}_T(b)$-distributed draws.
3. **Gaussian excursion importance sampling**: strict positivity of upper Gaussian tails
   `ProbabilityTheory.gaussianReal_real_Ioi_pos` and positive-variance Gaussian marginal
   excursion probabilities, threshold-uniform unbiasedness, relative variance $\le |T|^2 - 1$,
   and replica concentration for marginal Gaussian families and
   `ProbabilityTheory.IsGaussianProcess`, together with the linear Gaussian process family
   $X_j(x) = c_j x$ on $(\mathbb{R}, \mathcal{N}(m, v))$.

## Main declarations

* `ProbabilityTheory.measureReal_abs_replicaMean_div_sub_one_gt_le_of_variance_le`,
  `ProbabilityTheory.measureReal_abs_replicaMean_div_sub_one_gt_le_alpha_of_variance_le`,
  `ProbabilityTheory.measureReal_abs_replicaMean_div_sub_one_gt_lt_of_variance_lt`,
  `ProbabilityTheory.measureReal_abs_replicaMean_div_sub_one_gt_le`,
  `ProbabilityTheory.measureReal_abs_replicaMean_div_sub_one_gt_le_alpha`,
  `ProbabilityTheory.measureReal_abs_replicaMean_div_sub_one_gt_lt`.
* `ProbabilityTheory.measureReal_abs_excursionReplicaMean_div_sub_one_gt_le`,
  `ProbabilityTheory.measureReal_abs_excursionReplicaMean_div_sub_one_gt_lt`,
  `ProbabilityTheory.measureReal_abs_excursionDrawMean_div_sub_one_gt_lt`.
* `ProbabilityTheory.gaussianReal_real_Ioi_pos`,
  `ProbabilityTheory.marginalExcursionProb_pos_of_hasGaussianLaw`,
  `ProbabilityTheory.excursionMarginalSum_pos_of_hasGaussianLaw`,
  `ProbabilityTheory.gridExcursionProb_pos_of_hasGaussianLaw`,
  `ProbabilityTheory.isProbabilityMeasure_excursionImportanceMeasure_of_hasGaussianLaw`,
  `ProbabilityTheory.integral_excursionEstimator_of_hasGaussianLaw`,
  `ProbabilityTheory.variance_excursionEstimator_div_sq_le_of_hasGaussianLaw`,
  `ProbabilityTheory.measureReal_abs_excursionReplicaMean_lt_of_hasGaussianLaw`,
  `ProbabilityTheory.excursionMarginalSum_pos_of_isGaussianProcess`,
  `ProbabilityTheory.gridExcursionProb_pos_of_isGaussianProcess`,
  `ProbabilityTheory.isProbabilityMeasure_excursionImportanceMeasure_of_isGaussianProcess`,
  `ProbabilityTheory.integral_excursionEstimator_of_isGaussianProcess`,
  `ProbabilityTheory.variance_excursionEstimator_div_sq_le_of_isGaussianProcess`,
  `ProbabilityTheory.gaussianProcess_excursion_unbiased_variance`,
  `ProbabilityTheory.measureReal_abs_excursionReplicaMean_lt_of_isGaussianProcess`,
  `ProbabilityTheory.isGaussianProcess_linear_gaussianReal`.
-/

public section

open Finset MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

section ChebyshevReplicaEfficiency

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype I]

private lemma measureReal_replicaMean_gt_le_sum_variance [IsProbabilityMeasure μ] [Nonempty I]
    {W : I → Ω → ℝ} (hL2 : ∀ i : I, MemLp (W i) 2 μ)
    (hindep : Pairwise fun i j ↦ W i ⟂ᵢ[μ] W j) {wT w : ℝ}
    (hmean : ∀ i : I, ∫ ω, W i ω ∂μ = wT) (hwT_le : wT ≤ w) (hw : 0 < w)
    {ε : ℝ} (hε : relativeBias w wT < ε) :
    μ.real {ω | ε < |((Fintype.card I : ℝ)⁻¹ * ∑ i : I, W i ω) / w - 1|} ≤
      (∑ i : I, variance (W i) μ) /
        ((Fintype.card I : ℝ) ^ 2 * (ε - relativeBias w wT) ^ 2 * w ^ 2) := by
  set βT := relativeBias w wT
  set wHat : Ω → ℝ := fun ω ↦ (Fintype.card I : ℝ)⁻¹ * ∑ i : I, W i ω
  have hβ_nonneg : 0 ≤ βT := relativeBias_nonneg hwT_le hw
  have hε_sub : 0 < ε - βT := sub_pos.mpr hε
  have hδ : 0 < (ε - βT) * w := mul_pos hε_sub hw
  have hcard_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : {ω | ε < |wHat ω / w - 1|} ⊆ {ω | (ε - βT) * w ≤ |wHat ω - wT|} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    have hdecomp : wHat ω / w - 1 = (wHat ω - wT) / w - βT := by
      simp only [βT, relativeBias_apply]; field_simp [hw.ne']; ring
    have htri : |wHat ω / w - 1| ≤ |wHat ω - wT| / w + βT := by
      rw [hdecomp]
      calc |(wHat ω - wT) / w - βT|
        _ ≤ |(wHat ω - wT) / w| + |βT| := abs_sub _ _
        _ = |wHat ω - wT| / w + βT := by
            rw [abs_div, abs_of_pos hw, abs_of_nonneg hβ_nonneg]
    have hlt : ε - βT < |wHat ω - wT| / w := by linarith
    exact le_of_lt ((lt_div_iff₀ hw).mp hlt)
  have hmem : MemLp wHat 2 μ := by
    have h := (memLp_finsetSum' (univ : Finset I) fun i _ ↦ hL2 i).const_mul (Fintype.card I : ℝ)⁻¹
    convert h using 1
    ext ω
    simp [wHat]
  have hExp : ∫ ω, wHat ω ∂μ = wT := by
    simp only [wHat]
    rw [integral_const_mul, integral_finsetSum univ fun i _ ↦ (hL2 i).integrable one_le_two]
    simp [hmean, hcard_pos.ne']
  have hvar_eq : variance wHat μ = ((Fintype.card I : ℝ)⁻¹) ^ 2 * ∑ i : I, variance (W i) μ := by
    have hrew : wHat = fun ω ↦ ∑ i : I, (Fintype.card I : ℝ)⁻¹ * W i ω := by
      ext ω; simp [wHat, mul_sum]
    rw [hrew, TauCeti.Probability.variance_weighted_coordinate_sum _ hL2 hindep, ← mul_sum]
  have hcheb := meas_ge_le_variance_div_sq hmem hδ
  rw [hExp] at hcheb
  have hcheb_real : μ.real {ω | (ε - βT) * w ≤ |wHat ω - wT|} ≤
      variance wHat μ / ((ε - βT) * w) ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb
  have hrat : variance wHat μ / ((ε - βT) * w) ^ 2 =
      (∑ i : I, variance (W i) μ) / ((Fintype.card I : ℝ) ^ 2 * (ε - βT) ^ 2 * w ^ 2) := by
    rw [hvar_eq]
    field_simp [hcard_pos.ne', hε_sub.ne', hw.ne']
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans (hcheb_real.trans_eq hrat)

/-- **Chebyshev replica concentration bound**: for pairwise independent $L^2(\mu)$ replicas
$(W_i)_{i \in I}$ with common mean $0 \le w_T \le w$ ($w > 0$) and variance at most $n^2 w_T^2$,
the relative-error tail probability satisfies
$\mu_{\mathbb{R}}(|\widehat{w}_I / w - 1| > \varepsilon) \le
n^2 / (|I|\,(\varepsilon - \beta_{\mathrm{rel}}(w, w_T))^2)$. -/
theorem measureReal_abs_replicaMean_div_sub_one_gt_le [IsProbabilityMeasure μ] [Nonempty I]
    {W : I → Ω → ℝ} (hL2 : ∀ i : I, MemLp (W i) 2 μ)
    (hindep : Pairwise fun i j ↦ W i ⟂ᵢ[μ] W j) {wT w : ℝ}
    (hmean : ∀ i : I, ∫ ω, W i ω ∂μ = wT) (hwT : 0 ≤ wT) (hwT_le : wT ≤ w) (hw : 0 < w)
    {ε : ℝ} (hε : relativeBias w wT < ε) {n : ℕ}
    (hvar : ∀ i : I, variance (W i) μ ≤ (n : ℝ) ^ 2 * wT ^ 2) :
    μ.real {ω | ε < |((Fintype.card I : ℝ)⁻¹ * ∑ i : I, W i ω) / w - 1|} ≤
      (n : ℝ) ^ 2 / ((Fintype.card I : ℝ) * (ε - relativeBias w wT) ^ 2) := by
  have hε_sub : 0 < ε - relativeBias w wT := sub_pos.mpr hε
  have hcard_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hw_sq : wT ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hwT hwT_le 2
  have hsum : ∑ i : I, variance (W i) μ ≤ (Fintype.card I : ℝ) * ((n : ℝ) ^ 2 * w ^ 2) := by
    calc ∑ i : I, variance (W i) μ
      _ ≤ ∑ _i : I, (n : ℝ) ^ 2 * w ^ 2 := sum_le_sum fun i _ ↦
          (hvar i).trans (mul_le_mul_of_nonneg_left hw_sq (sq_nonneg _))
      _ = (Fintype.card I : ℝ) * ((n : ℝ) ^ 2 * w ^ 2) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
  calc μ.real {ω | ε < |((Fintype.card I : ℝ)⁻¹ * ∑ i : I, W i ω) / w - 1|}
    _ ≤ (∑ i : I, variance (W i) μ) /
          ((Fintype.card I : ℝ) ^ 2 * (ε - relativeBias w wT) ^ 2 * w ^ 2) :=
        measureReal_replicaMean_gt_le_sum_variance hL2 hindep hmean hwT_le hw hε
    _ ≤ ((Fintype.card I : ℝ) * ((n : ℝ) ^ 2 * w ^ 2)) /
          ((Fintype.card I : ℝ) ^ 2 * (ε - relativeBias w wT) ^ 2 * w ^ 2) :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = (n : ℝ) ^ 2 / ((Fintype.card I : ℝ) * (ε - relativeBias w wT) ^ 2) := by
        field_simp [hcard_pos.ne', hε_sub.ne', hw.ne']

/-- Sample-size Chebyshev confidence guarantee: whenever $\alpha > 0$ and
$|I| \ge n^2 / (\alpha\,(\varepsilon - \beta_{\mathrm{rel}}(w, w_T))^2)$, the relative-error tail
probability is at most $\alpha$. -/
theorem measureReal_abs_replicaMean_div_sub_one_gt_le_alpha [IsProbabilityMeasure μ] [Nonempty I]
    {W : I → Ω → ℝ} (hL2 : ∀ i : I, MemLp (W i) 2 μ)
    (hindep : Pairwise fun i j ↦ W i ⟂ᵢ[μ] W j) {wT w : ℝ}
    (hmean : ∀ i : I, ∫ ω, W i ω ∂μ = wT) (hwT : 0 ≤ wT) (hwT_le : wT ≤ w) (hw : 0 < w)
    {ε : ℝ} (hε : relativeBias w wT < ε) {n : ℕ}
    (hvar : ∀ i : I, variance (W i) μ ≤ (n : ℝ) ^ 2 * wT ^ 2)
    {α : ℝ} (hα : 0 < α)
    (hI : (n : ℝ) ^ 2 / (α * (ε - relativeBias w wT) ^ 2) ≤ Fintype.card I) :
    μ.real {ω | ε < |((Fintype.card I : ℝ)⁻¹ * ∑ i : I, W i ω) / w - 1|} ≤ α := by
  have hε_sub : 0 < ε - relativeBias w wT := sub_pos.mpr hε
  have hcard_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hbound : (n : ℝ) ^ 2 / ((Fintype.card I : ℝ) * (ε - relativeBias w wT) ^ 2) ≤ α := by
    rw [div_le_iff₀ (mul_pos hcard_pos (sq_pos_of_pos hε_sub))]
    have hmul := (div_le_iff₀ (mul_pos hα (sq_pos_of_pos hε_sub))).mp hI
    nlinarith
  exact (measureReal_abs_replicaMean_div_sub_one_gt_le hL2 hindep hmean hwT hwT_le hw hε hvar).trans
    hbound

/-- **Strict Chebyshev strong-efficiency bound**: whenever $\alpha > 0$,
$|I| \ge n^2 / (\alpha\,(\varepsilon - \beta_{\mathrm{rel}}(w, w_T))^2)$, and
$\mathrm{Var}_\mu(W_i) < n^2 w^2$ for all $i \in I$, the relative-error tail probability is
strictly less than $\alpha$. -/
theorem measureReal_abs_replicaMean_div_sub_one_gt_lt [IsProbabilityMeasure μ] [Nonempty I]
    {W : I → Ω → ℝ} (hL2 : ∀ i : I, MemLp (W i) 2 μ)
    (hindep : Pairwise fun i j ↦ W i ⟂ᵢ[μ] W j) {wT w : ℝ}
    (hmean : ∀ i : I, ∫ ω, W i ω ∂μ = wT) (hwT_le : wT ≤ w) (hw : 0 < w)
    {ε : ℝ} (hε : relativeBias w wT < ε) {n : ℕ}
    (hvar : ∀ i : I, variance (W i) μ < (n : ℝ) ^ 2 * w ^ 2)
    {α : ℝ} (hα : 0 < α)
    (hI : (n : ℝ) ^ 2 / (α * (ε - relativeBias w wT) ^ 2) ≤ Fintype.card I) :
    μ.real {ω | ε < |((Fintype.card I : ℝ)⁻¹ * ∑ i : I, W i ω) / w - 1|} < α := by
  have hε_sub : 0 < ε - relativeBias w wT := sub_pos.mpr hε
  have hcard_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hdenom_pos : 0 < (Fintype.card I : ℝ) ^ 2 * (ε - relativeBias w wT) ^ 2 * w ^ 2 := by
    positivity
  have hsum_lt : ∑ i : I, variance (W i) μ < (Fintype.card I : ℝ) * ((n : ℝ) ^ 2 * w ^ 2) := by
    calc ∑ i : I, variance (W i) μ
      _ < ∑ _i : I, (n : ℝ) ^ 2 * w ^ 2 :=
          sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ hvar i
      _ = (Fintype.card I : ℝ) * ((n : ℝ) ^ 2 * w ^ 2) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
  have hbound : (n : ℝ) ^ 2 / ((Fintype.card I : ℝ) * (ε - relativeBias w wT) ^ 2) ≤ α := by
    rw [div_le_iff₀ (mul_pos hcard_pos (sq_pos_of_pos hε_sub))]
    have hmul := (div_le_iff₀ (mul_pos hα (sq_pos_of_pos hε_sub))).mp hI
    nlinarith
  calc μ.real {ω | ε < |((Fintype.card I : ℝ)⁻¹ * ∑ i : I, W i ω) / w - 1|}
    _ ≤ (∑ i : I, variance (W i) μ) /
          ((Fintype.card I : ℝ) ^ 2 * (ε - relativeBias w wT) ^ 2 * w ^ 2) :=
        measureReal_replicaMean_gt_le_sum_variance hL2 hindep hmean hwT_le hw hε
    _ < ((Fintype.card I : ℝ) * ((n : ℝ) ^ 2 * w ^ 2)) /
          ((Fintype.card I : ℝ) ^ 2 * (ε - relativeBias w wT) ^ 2 * w ^ 2) :=
        div_lt_div_of_pos_right hsum_lt hdenom_pos
    _ = (n : ℝ) ^ 2 / ((Fintype.card I : ℝ) * (ε - relativeBias w wT) ^ 2) := by
        field_simp [hcard_pos.ne', hε_sub.ne', hw.ne']
    _ ≤ α := hbound

end ChebyshevReplicaEfficiency

section BlanchetReplicaConcentration

variable {Ω Ω' ι I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {P : Measure Ω'} [Fintype I]

/-- **Replica Chebyshev concentration for Adler–Blanchet–Liu estimators**: for pairwise
$P$-independent replicas $(W_i)_{i \in I}$ each identically distributed to $\widehat{w}_T(b)$
under $\mathbb{Q}_T(b)$ (with $S_T(b) > 0$), any $w \ge w_T(b)$ ($w > 0$), and
$\varepsilon > \beta_{\mathrm{rel}}(w, w_T(b))$,
$P_{\mathbb{R}}(|\widehat{w}_I / w - 1| > \varepsilon) \le
|T|^2 / (|I|\,(\varepsilon - \beta_{\mathrm{rel}}(w, w_T(b)))^2)$. -/
theorem measureReal_abs_excursionReplicaMean_div_sub_one_gt_le [IsFiniteMeasure μ]
    [IsProbabilityMeasure P] [Nonempty I] {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, AEMeasurable (X j) μ) {b : ℝ} (hS : 0 < excursionMarginalSum μ T X b)
    {W : I → Ω' → ℝ} (hindep : Pairwise fun i j ↦ W i ⟂ᵢ[P] W j)
    (hident : ∀ i : I,
      IdentDistrib (W i) (excursionEstimator μ T X b) P (excursionImportanceMeasure μ T X b))
    {w : ℝ} (hw_ge : gridExcursionProb μ T X b ≤ w) (hw : 0 < w)
    {ε : ℝ} (hε : relativeBias w (gridExcursionProb μ T X b) < ε) :
    P.real {ω' | ε < |((Fintype.card I : ℝ)⁻¹ * ∑ i : I, W i ω') / w - 1|} ≤
      (#T : ℝ) ^ 2 /
        ((Fintype.card I : ℝ) * (ε - relativeBias w (gridExcursionProb μ T X b)) ^ 2) := by
  have hT : T.Nonempty := nonempty_of_excursionMarginalSum_pos hS
  have hQ_mem := memLp_excursionEstimator_excursionImportanceMeasure hX b
  have hL2 : ∀ i : I, MemLp (W i) 2 P := fun i ↦ (hident i).memLp_iff.mpr hQ_mem
  have hmean : ∀ i : I, ∫ ω', W i ω' ∂P = gridExcursionProb μ T X b := fun i ↦
    (hident i).integral_eq.trans (integral_excursionEstimator_excursionImportanceMeasure hX hS)
  have hvar : ∀ i : I, variance (W i) P ≤ (#T : ℝ) ^ 2 * (gridExcursionProb μ T X b) ^ 2 := by
    intro i
    rw [(hident i).variance_eq]
    exact (variance_excursionEstimator_le_card_sq_sub_one_mul hT hX b).trans
      (by nlinarith [sq_nonneg (gridExcursionProb μ T X b)])
  exact measureReal_abs_replicaMean_div_sub_one_gt_le hL2 hindep hmean
    (gridExcursionProb_nonneg μ T X b) hw_ge hw hε hvar

/-- **Strict replica concentration for Adler–Blanchet–Liu estimators**: when $\alpha > 0$ and
$|I| \ge |T|^2 / (\alpha\,(\varepsilon - \beta_{\mathrm{rel}}(w, w_T(b)))^2)$,
$P_{\mathbb{R}}(|\widehat{w}_I / w - 1| > \varepsilon) < \alpha$. -/
theorem measureReal_abs_excursionReplicaMean_div_sub_one_gt_lt [IsFiniteMeasure μ]
    [IsProbabilityMeasure P] [Nonempty I] {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, AEMeasurable (X j) μ) {b : ℝ} (hS : 0 < excursionMarginalSum μ T X b)
    {W : I → Ω' → ℝ} (hindep : Pairwise fun i j ↦ W i ⟂ᵢ[P] W j)
    (hident : ∀ i : I,
      IdentDistrib (W i) (excursionEstimator μ T X b) P (excursionImportanceMeasure μ T X b))
    {w : ℝ} (hw_ge : gridExcursionProb μ T X b ≤ w) (hw : 0 < w)
    {ε : ℝ} (hε : relativeBias w (gridExcursionProb μ T X b) < ε) {α : ℝ} (hα : 0 < α)
    (hI : (#T : ℝ) ^ 2 / (α * (ε - relativeBias w (gridExcursionProb μ T X b)) ^ 2) ≤
      Fintype.card I) :
    P.real {ω' | ε < |((Fintype.card I : ℝ)⁻¹ * ∑ i : I, W i ω') / w - 1|} < α := by
  have hT : T.Nonempty := nonempty_of_excursionMarginalSum_pos hS
  have hcard1 : (1 : ℝ) ≤ #T := by exact_mod_cast hT.card_pos
  have hQ_mem := memLp_excursionEstimator_excursionImportanceMeasure hX b
  have hL2 : ∀ i : I, MemLp (W i) 2 P := fun i ↦ (hident i).memLp_iff.mpr hQ_mem
  have hmean : ∀ i : I, ∫ ω', W i ω' ∂P = gridExcursionProb μ T X b := fun i ↦
    (hident i).integral_eq.trans (integral_excursionEstimator_excursionImportanceMeasure hX hS)
  have hvar : ∀ i : I, variance (W i) P < (#T : ℝ) ^ 2 * w ^ 2 := by
    intro i
    rw [(hident i).variance_eq]
    have h1 := variance_excursionEstimator_le_card_sq_sub_one_mul hT hX b
    have hw_sq : (gridExcursionProb μ T X b) ^ 2 ≤ w ^ 2 :=
      pow_le_pow_left₀ (gridExcursionProb_nonneg μ T X b) hw_ge 2
    have hcoeff : (0 : ℝ) ≤ (#T : ℝ) ^ 2 - 1 := by nlinarith
    have h2 : ((#T : ℝ) ^ 2 - 1) * (gridExcursionProb μ T X b) ^ 2 ≤
        ((#T : ℝ) ^ 2 - 1) * w ^ 2 :=
      mul_le_mul_of_nonneg_left hw_sq hcoeff
    have h3 : ((#T : ℝ) ^ 2 - 1) * w ^ 2 < (#T : ℝ) ^ 2 * w ^ 2 := by
      nlinarith [sq_pos_of_pos hw]
    exact (h1.trans h2).trans_lt h3
  exact measureReal_abs_replicaMean_div_sub_one_gt_lt hL2 hindep hmean hw_ge hw hε hvar hα hI

/-- Specialization of strict Adler–Blanchet–Liu replica concentration to compositions
$W_i = \widehat{w}_T(b) \circ \xi_i$ for pairwise $P$-independent draws $\xi_i$ with law
$\mathbb{Q}_T(b)$, when each $X_j$ ($j \in T$) is measurable. -/
theorem measureReal_abs_excursionDrawMean_div_sub_one_gt_lt [IsFiniteMeasure μ]
    [IsProbabilityMeasure P] [Nonempty I] {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, Measurable (X j)) {b : ℝ} (hS : 0 < excursionMarginalSum μ T X b)
    {ξ : I → Ω' → Ω} (hindep : Pairwise fun i j ↦ ξ i ⟂ᵢ[P] ξ j)
    (hlaw : ∀ i : I, HasLaw (ξ i) (excursionImportanceMeasure μ T X b) P)
    {w : ℝ} (hw_ge : gridExcursionProb μ T X b ≤ w) (hw : 0 < w)
    {ε : ℝ} (hε : relativeBias w (gridExcursionProb μ T X b) < ε) {α : ℝ} (hα : 0 < α)
    (hI : (#T : ℝ) ^ 2 / (α * (ε - relativeBias w (gridExcursionProb μ T X b)) ^ 2) ≤
      Fintype.card I) :
    P.real {ω' | ε < |((Fintype.card I : ℝ)⁻¹ *
        ∑ i : I, excursionEstimator μ T X b (ξ i ω')) / w - 1|} < α := by
  have hm : Measurable (excursionEstimator μ T X b) := measurable_excursionEstimator μ hX b
  have hindep' : Pairwise fun i j ↦
      (fun ω' ↦ excursionEstimator μ T X b (ξ i ω')) ⟂ᵢ[P]
        (fun ω' ↦ excursionEstimator μ T X b (ξ j ω')) := fun i j hij ↦
    (hindep hij).comp hm hm
  have hident' : ∀ i : I,
      IdentDistrib (fun ω' ↦ excursionEstimator μ T X b (ξ i ω'))
        (excursionEstimator μ T X b) P (excursionImportanceMeasure μ T X b) := by
    intro i
    refine ⟨hm.comp_aemeasurable (hlaw i).aemeasurable, hm.aemeasurable, ?_⟩
    rw [show (fun ω' ↦ excursionEstimator μ T X b (ξ i ω')) =
        excursionEstimator μ T X b ∘ ξ i from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hlaw i).aemeasurable,
      (hlaw i).map_eq]
  exact measureReal_abs_excursionReplicaMean_div_sub_one_gt_lt
    (fun j hj ↦ (hX j hj).aemeasurable) hS hindep' hident' hw_ge hw hε hα hI

end BlanchetReplicaConcentration

section GaussianExcursionImportanceSampling

variable {Ω Ω' ι I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}

/-- Strict positivity of upper tails for any nondegenerate real Gaussian law:
$\mathcal{N}(m, v)_{\mathbb{R}}((b, \infty)) > 0$ whenever $v \neq 0$. -/
theorem gaussianReal_real_Ioi_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (b : ℝ) :
    0 < (gaussianReal m v).real (Ioi b) := by
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m hv b]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _

/-- Every real Gaussian random variable $X$ with strictly positive variance has strictly positive
marginal excursion probability $p(X, b) > 0$ at every threshold $b \in \mathbb{R}$. -/
theorem marginalExcursionProb_pos_of_hasGaussianLaw {X : Ω → ℝ} (hX : HasGaussianLaw X μ)
    (hvar : 0 < variance X μ) (b : ℝ) :
    0 < marginalExcursionProb μ X b := by
  have hv_ne : (variance X μ).toNNReal ≠ 0 := by
    simp [Real.toNNReal_eq_zero, not_le.mpr hvar]
  have hmap : marginalExcursionProb μ X b =
      (gaussianReal (∫ ω, X ω ∂μ) (variance X μ).toNNReal).real (Ioi b) := by
    rw [marginalExcursionProb_apply, marginalExcursionEvent_eq_preimage_Ioi,
      ← map_measureReal_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi,
      hX.map_eq_gaussianReal]
  rw [hmap]
  exact gaussianReal_real_Ioi_pos _ hv_ne b

/-- Under marginal Gaussianity on $T$ with at least one positive-variance coordinate, $S_T(b) > 0$
for every threshold $b \in \mathbb{R}$. -/
theorem excursionMarginalSum_pos_of_hasGaussianLaw {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, HasGaussianLaw (X j) μ) (hj₀ : ∃ j₀ ∈ T, 0 < variance (X j₀) μ) (b : ℝ) :
    0 < excursionMarginalSum μ T X b := by
  obtain ⟨j₀, hj₀, hvar⟩ := hj₀
  exact (marginalExcursionProb_pos_of_hasGaussianLaw (hX j₀ hj₀) hvar b).trans_le
    (marginalExcursionProb_le_excursionMarginalSum μ X b hj₀)

/-- Under marginal Gaussianity on $T$ with at least one positive-variance coordinate, $w_T(b) > 0$
for every threshold $b \in \mathbb{R}$. -/
theorem gridExcursionProb_pos_of_hasGaussianLaw {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, HasGaussianLaw (X j) μ) (hj₀ : ∃ j₀ ∈ T, 0 < variance (X j₀) μ) (b : ℝ) :
    0 < gridExcursionProb μ T X b := by
  obtain ⟨j₀, hj₀, hvar⟩ := hj₀
  have : IsProbabilityMeasure μ := (hX j₀ hj₀).isProbabilityMeasure
  exact (marginalExcursionProb_pos_of_hasGaussianLaw (hX j₀ hj₀) hvar b).trans_le
    (marginalExcursionProb_le_gridExcursionProb μ X b hj₀)

/-- Under marginal Gaussianity on $T$ with at least one positive-variance coordinate,
$\mathbb{Q}_T(b)$ is a probability measure for every threshold $b \in \mathbb{R}$. -/
theorem isProbabilityMeasure_excursionImportanceMeasure_of_hasGaussianLaw {T : Finset ι}
    {X : ι → Ω → ℝ} (hX : ∀ j ∈ T, HasGaussianLaw (X j) μ)
    (hj₀ : ∃ j₀ ∈ T, 0 < variance (X j₀) μ) (b : ℝ) :
    IsProbabilityMeasure (excursionImportanceMeasure μ T X b) := by
  have ⟨j₀, hj₀_mem, _⟩ := hj₀
  have : IsProbabilityMeasure μ := (hX j₀ hj₀_mem).isProbabilityMeasure
  exact isProbabilityMeasure_excursionImportanceMeasure
    (excursionMarginalSum_pos_of_hasGaussianLaw hX hj₀ b)

/-- Threshold-uniform unbiasedness for marginal Gaussian families with at least one
positive-variance coordinate:
$\int_\Omega \widehat{w}_T(b)\,\mathrm{d}\mathbb{Q}_T(b) = w_T(b)$ for every $b \in \mathbb{R}$. -/
theorem integral_excursionEstimator_of_hasGaussianLaw {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, HasGaussianLaw (X j) μ) (hj₀ : ∃ j₀ ∈ T, 0 < variance (X j₀) μ) (b : ℝ) :
    ∫ ω, excursionEstimator μ T X b ω ∂(excursionImportanceMeasure μ T X b) =
      gridExcursionProb μ T X b := by
  have ⟨j₀, hj₀_mem, _⟩ := hj₀
  have : IsProbabilityMeasure μ := (hX j₀ hj₀_mem).isProbabilityMeasure
  exact integral_excursionEstimator_excursionImportanceMeasure
    (fun j hj ↦ (hX j hj).aemeasurable) (excursionMarginalSum_pos_of_hasGaussianLaw hX hj₀ b)

/-- Threshold-uniform relative variance bound for marginal Gaussian families with at least one
positive-variance coordinate:
$\mathrm{Var}_{\mathbb{Q}_T(b)}(\widehat{w}_T(b)) / w_T(b)^2 \le |T|^2 - 1$ for every
$b \in \mathbb{R}$. -/
theorem variance_excursionEstimator_div_sq_le_of_hasGaussianLaw {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, HasGaussianLaw (X j) μ) (hj₀ : ∃ j₀ ∈ T, 0 < variance (X j₀) μ) (b : ℝ) :
    variance (excursionEstimator μ T X b) (excursionImportanceMeasure μ T X b) /
        (gridExcursionProb μ T X b) ^ 2 ≤ (#T : ℝ) ^ 2 - 1 := by
  have ⟨j₀, hj₀_mem, _⟩ := hj₀
  have : IsProbabilityMeasure μ := (hX j₀ hj₀_mem).isProbabilityMeasure
  exact variance_excursionEstimator_div_sq_le_card_sq_sub_one ⟨j₀, hj₀_mem⟩
    (fun j hj ↦ (hX j hj).aemeasurable) b

/-- **Threshold-uniform replica concentration for marginal Gaussian families**: for every
$b \in \mathbb{R}$, $\varepsilon > 0$, $\alpha > 0$, and pairwise $P$-independent replicas
$(W_i)_{i \in I}$ identically distributed to $\widehat{w}_T(b)$ under $\mathbb{Q}_T(b)$ with
$|I| \ge |T|^2 / (\alpha\,\varepsilon^2)$, one has
$P_{\mathbb{R}}(|\widehat{w}_I / w_T(b) - 1| > \varepsilon) < \alpha$. -/
theorem measureReal_abs_excursionReplicaMean_lt_of_hasGaussianLaw {P : Measure Ω'}
    [IsProbabilityMeasure P] [Fintype I] [Nonempty I] {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, HasGaussianLaw (X j) μ) (hj₀ : ∃ j₀ ∈ T, 0 < variance (X j₀) μ) (b : ℝ)
    {W : I → Ω' → ℝ} (hindep : Pairwise fun i j ↦ W i ⟂ᵢ[P] W j)
    (hident : ∀ i : I,
      IdentDistrib (W i) (excursionEstimator μ T X b) P (excursionImportanceMeasure μ T X b))
    {ε : ℝ} (hε : 0 < ε) {α : ℝ} (hα : 0 < α)
    (hI : (#T : ℝ) ^ 2 / (α * ε ^ 2) ≤ Fintype.card I) :
    P.real {ω' | ε < |((Fintype.card I : ℝ)⁻¹ * ∑ i : I, W i ω') /
        gridExcursionProb μ T X b - 1|} < α := by
  have ⟨j₀, hj₀_mem, _⟩ := hj₀
  have : IsProbabilityMeasure μ := (hX j₀ hj₀_mem).isProbabilityMeasure
  have hS := excursionMarginalSum_pos_of_hasGaussianLaw hX hj₀ b
  have hw := gridExcursionProb_pos_of_hasGaussianLaw hX hj₀ b
  refine measureReal_abs_excursionReplicaMean_div_sub_one_gt_lt
    (fun j hj ↦ (hX j hj).aemeasurable) hS hindep hident le_rfl hw ?_ hα ?_
  · rwa [relativeBias_self]
  · simpa [relativeBias_self] using hI

/-- Specialization of Gaussian excursion positivity, unbiasedness, and relative variance bounds to
any `ProbabilityTheory.IsGaussianProcess` with a positive-variance coordinate on $T$. -/
theorem gaussianProcess_excursion_unbiased_variance {T : Finset ι} {X : ι → Ω → ℝ}
    (hGP : IsGaussianProcess X μ) (hj₀ : ∃ j₀ ∈ T, 0 < variance (X j₀) μ) (b : ℝ) :
    0 < excursionMarginalSum μ T X b ∧
      0 < gridExcursionProb μ T X b ∧
      IsProbabilityMeasure (excursionImportanceMeasure μ T X b) ∧
      ∫ ω, excursionEstimator μ T X b ω ∂(excursionImportanceMeasure μ T X b) =
        gridExcursionProb μ T X b ∧
      variance (excursionEstimator μ T X b) (excursionImportanceMeasure μ T X b) /
        (gridExcursionProb μ T X b) ^ 2 ≤ (#T : ℝ) ^ 2 - 1 := by
  have hX : ∀ j ∈ T, HasGaussianLaw (X j) μ := fun j _ ↦ hGP.hasGaussianLaw_eval j
  exact ⟨excursionMarginalSum_pos_of_hasGaussianLaw hX hj₀ b,
    gridExcursionProb_pos_of_hasGaussianLaw hX hj₀ b,
    isProbabilityMeasure_excursionImportanceMeasure_of_hasGaussianLaw hX hj₀ b,
    integral_excursionEstimator_of_hasGaussianLaw hX hj₀ b,
    variance_excursionEstimator_div_sq_le_of_hasGaussianLaw hX hj₀ b⟩

/-- Threshold-uniform replica concentration for any `ProbabilityTheory.IsGaussianProcess` with a
positive-variance coordinate on $T$. -/
theorem measureReal_abs_excursionReplicaMean_lt_of_isGaussianProcess {P : Measure Ω'}
    [IsProbabilityMeasure P] [Fintype I] [Nonempty I] {T : Finset ι} {X : ι → Ω → ℝ}
    (hGP : IsGaussianProcess X μ) (hj₀ : ∃ j₀ ∈ T, 0 < variance (X j₀) μ) (b : ℝ)
    {W : I → Ω' → ℝ} (hindep : Pairwise fun i j ↦ W i ⟂ᵢ[P] W j)
    (hident : ∀ i : I,
      IdentDistrib (W i) (excursionEstimator μ T X b) P (excursionImportanceMeasure μ T X b))
    {ε : ℝ} (hε : 0 < ε) {α : ℝ} (hα : 0 < α)
    (hI : (#T : ℝ) ^ 2 / (α * ε ^ 2) ≤ Fintype.card I) :
    P.real {ω' | ε < |((Fintype.card I : ℝ)⁻¹ * ∑ i : I, W i ω') /
        gridExcursionProb μ T X b - 1|} < α :=
  measureReal_abs_excursionReplicaMean_lt_of_hasGaussianLaw
    (fun j _ ↦ hGP.hasGaussianLaw_eval j) hj₀ b hindep hident hε hα hI

/-- Every linear scaling family $X_j(x) = c_j x$ on $(\mathbb{R}, \mathcal{N}(m, v))$ is a
Gaussian process. -/
theorem isGaussianProcess_linear_gaussianReal (m : ℝ) (v : ℝ≥0) (c : ι → ℝ) :
    IsGaussianProcess (fun j (x : ℝ) ↦ c j * x) (gaussianReal m v) := by
  have hconst : IsGaussianProcess (fun (_ : ι) (x : ℝ) ↦ x) (gaussianReal m v) := by
    refine ⟨fun J ↦ ?_⟩
    have hid : HasGaussianLaw (id : ℝ → ℝ) (gaussianReal m v) := IsGaussian.hasGaussianLaw_id
    exact hid.map (ContinuousLinearMap.pi fun _ : J ↦ ContinuousLinearMap.id ℝ ℝ)
  simpa only [smul_eq_mul] using hconst.smul c

/-- Concrete non-vacuity witness on $(\mathbb{R}, \mathcal{N}(m, v))$: for $v \neq 0$, a finite
grid $T$, and linear coordinates $X_j(x) = c_j x$ with $c_{j_0} \neq 0$ for some $j_0 \in T$,
all Gaussian excursion importance-sampling hypotheses and conclusions hold for every threshold
$b \in \mathbb{R}$. -/
theorem linear_gaussianReal_excursion_witness (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {T : Finset ι}
    {c : ι → ℝ} {j₀ : ι} (hj₀ : j₀ ∈ T) (hc : c j₀ ≠ 0) (b : ℝ) :
    let X : ι → ℝ → ℝ := fun j x ↦ c j * x
    let μ := gaussianReal m v
    IsGaussianProcess X μ ∧
      0 < variance (X j₀) μ ∧
      0 < excursionMarginalSum μ T X b ∧
      0 < gridExcursionProb μ T X b ∧
      IsProbabilityMeasure (excursionImportanceMeasure μ T X b) ∧
      ∫ ω, excursionEstimator μ T X b ω ∂(excursionImportanceMeasure μ T X b) =
        gridExcursionProb μ T X b ∧
      variance (excursionEstimator μ T X b) (excursionImportanceMeasure μ T X b) /
        (gridExcursionProb μ T X b) ^ 2 ≤ (#T : ℝ) ^ 2 - 1 := by
  intro X μ
  have hGP : IsGaussianProcess X μ := isGaussianProcess_linear_gaussianReal m v c
  have hvar : 0 < variance (X j₀) μ := by
    have hveq : variance (X j₀) μ = (c j₀) ^ 2 * (v : ℝ) := by
      change variance (fun x : ℝ ↦ c j₀ * id x) (gaussianReal m v) = (c j₀) ^ 2 * (v : ℝ)
      rw [variance_const_mul, variance_id_gaussianReal]
    rw [hveq]
    exact mul_pos (sq_pos_of_ne_zero hc) (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  obtain ⟨hS, hw, hQ, hint, hrv⟩ :=
    gaussianProcess_excursion_unbiased_variance hGP ⟨j₀, hj₀, hvar⟩ b
  exact ⟨hGP, hvar, hS, hw, hQ, hint, hrv⟩

end GaussianExcursionImportanceSampling

end ProbabilityTheory
