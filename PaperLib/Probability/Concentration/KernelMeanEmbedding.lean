module

public import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
public import PaperLib.Probability.Concentration.BoundedDifferences

import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Finite-Sample Concentration for Empirical Kernel Mean Embeddings

This module establishes the dimension-free finite-sample concentration bound for the maximum mean
discrepancy $\mathrm{MMD}(\mathcal{H}, \hat{P}_N, P)$ between an empirical measure
$\hat{P}_N = \frac{1}{N} \sum_{i=1}^N \delta_{\xi_i}$ of $N$ independent samples from $P$ and
the population distribution $P$ in a real reproducing kernel Hilbert space $\mathcal{H}$.

## Main declarations

* `RKHS.hasBoundedDifferences_mmd_empirical`: coordinatewise bounded differences with constant
  `2 * √C / N` when `RKHS.kernel H x x 1 ≤ C` for all `x`.
* `RKHS.integral_mmd_empirical_sq_le`: second-moment bound
  `∫ ξ, RKHS.mmd H (empiricalFiniteMeasure ξ) P ^ 2 ∂Measure.pi (fun _ : Fin N ↦ P) ≤ C / N`.
* `RKHS.integral_mmd_empirical_le`: expectation bound
  `∫ ξ, RKHS.mmd H (empiricalFiniteMeasure ξ) P ∂Measure.pi (fun _ : Fin N ↦ P) ≤ √(C / N)`.
* `RKHS.measureReal_mmd_empirical_gt_le`: upper deviation tail bound for empirical MMD.
* `RKHS.measureReal_mmd_empirical_le_ge`: high-probability finite-sample MMD bound.
* `RKHS.measureReal_mmd_empirical_le_ge_of_diag_le_one`: specialization to unit-diagonal kernels
  (`C = 1`), such as the Gaussian kernel.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace RKHS

section Concentration

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- **Bounded differences for empirical MMD.** If `RKHS.kernel H x x 1 ≤ C` for all `x : X`
with `0 < N`, then the empirical MMD map
`ξ ↦ RKHS.mmd H (empiricalFiniteMeasure ξ) P` satisfies `ProbabilityTheory.HasBoundedDifferences`
with coordinatewise constant `2 * Real.sqrt C / N`. -/
theorem hasBoundedDifferences_mmd_empirical (P : Measure X) {N : ℕ} (hN : 0 < N) {C : ℝ}
    (hk : ∀ x : X, RKHS.kernel H x x 1 ≤ C) :
    ProbabilityTheory.HasBoundedDifferences
      (fun ξ : Fin N → X ↦
        RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) P)
      (fun _ : Fin N ↦ 2 * Real.sqrt C / (N : ℝ)) := by
  rw [ProbabilityTheory.hasBoundedDifferences_iff]
  intro i ξ ξ' hξ
  have hdiff_emb :
      RKHS.meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) -
        RKHS.meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure ξ' : Measure X) =
        ((N : ℝ)⁻¹) • (RKHS.featureMap H (ξ i) - RKHS.featureMap H (ξ' i)) := by
    rw [RKHS.meanEmbedding_empirical, RKHS.meanEmbedding_empirical, ← smul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hji
      rw [hξ j hji, sub_self]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have htri :
      |RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) P -
        RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ' : Measure X) P| ≤
        ‖RKHS.meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) -
          RKHS.meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure ξ' : Measure X)‖ := by
    rw [RKHS.mmd_def, RKHS.mmd_def]
    calc |‖RKHS.meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) -
            RKHS.meanEmbedding H P‖ -
          ‖RKHS.meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure ξ' : Measure X) -
            RKHS.meanEmbedding H P‖|
      _ ≤ ‖(RKHS.meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) -
            RKHS.meanEmbedding H P) -
          (RKHS.meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure ξ' : Measure X) -
            RKHS.meanEmbedding H P)‖ := abs_norm_sub_norm_le _ _
      _ = ‖RKHS.meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) -
            RKHS.meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure ξ' : Measure X)‖ := by
          rw [sub_sub_sub_cancel_right]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  calc |RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) P -
        RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ' : Measure X) P|
    _ ≤ ‖RKHS.meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) -
          RKHS.meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure ξ' : Measure X)‖ := htri
    _ = ((N : ℝ)⁻¹) * ‖RKHS.featureMap H (ξ i) - RKHS.featureMap H (ξ' i)‖ := by
          rw [hdiff_emb, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
    _ ≤ ((N : ℝ)⁻¹) * (‖RKHS.featureMap H (ξ i)‖ + ‖RKHS.featureMap H (ξ' i)‖) := by
          gcongr
          exact norm_sub_le _ _
    _ ≤ ((N : ℝ)⁻¹) * (Real.sqrt C + Real.sqrt C) := by
          gcongr
          · exact RKHS.norm_featureMap_le_sqrt (hk (ξ i))
          · exact RKHS.norm_featureMap_le_sqrt (hk (ξ' i))
    _ = 2 * Real.sqrt C / (N : ℝ) := by ring

private lemma measurable_mmd_empirical (P : Measure X) {N : ℕ}
    (hmeas : StronglyMeasurable (RKHS.featureMap H)) :
    Measurable (fun ξ : Fin N → X ↦
      RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) P) := by
  have hsum : StronglyMeasurable (fun ξ : Fin N → X ↦
      ((N : ℝ)⁻¹) • ∑ i : Fin N, RKHS.featureMap H (ξ i)) := by
    refine StronglyMeasurable.const_smul ?_ _
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    exact hmeas.comp_measurable (measurable_pi_apply i)
  have heq : (fun ξ : Fin N → X ↦
      RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) P) =
      fun ξ : Fin N → X ↦
        ‖((N : ℝ)⁻¹) • ∑ i : Fin N, RKHS.featureMap H (ξ i) - RKHS.meanEmbedding H P‖ := by
    funext ξ
    rw [RKHS.mmd_def, RKHS.meanEmbedding_empirical]
  rw [heq]
  exact (hsum.sub stronglyMeasurable_const).norm.measurable

omit [MeasurableSingletonClass X] in
private lemma integral_norm_featureMap_sub_meanEmbedding_sq_le (P : Measure X)
    [IsProbabilityMeasure P] {C : ℝ} (hk : ∀ x : X, RKHS.kernel H x x 1 ≤ C)
    (hint : Integrable (RKHS.featureMap H) P) :
    ∫ x, ‖RKHS.featureMap H x - RKHS.meanEmbedding H P‖ ^ 2 ∂P ≤ C := by
  have hint_norm_sq : Integrable (fun x ↦ ‖RKHS.featureMap H x‖ ^ 2) P := by
    refine Integrable.of_bound ((hint.norm.aestronglyMeasurable).pow 2) C (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), RKHS.norm_featureMap_sq]
    exact hk x
  have hint_inner : Integrable (fun x ↦ ⟪RKHS.featureMap H x, RKHS.meanEmbedding H P⟫_ℝ) P := by
    have h1 := (innerSL ℝ (RKHS.meanEmbedding H P)).integrable_comp hint
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using h1
  have hsub_int : Integrable
      (fun x ↦ ‖RKHS.featureMap H x‖ ^ 2 - 2 * ⟪RKHS.featureMap H x, RKHS.meanEmbedding H P⟫_ℝ)
      P := hint_norm_sq.sub (hint_inner.const_mul 2)
  have hsq_exp : (fun x ↦ ‖RKHS.featureMap H x - RKHS.meanEmbedding H P‖ ^ 2) =
      fun x ↦ (‖RKHS.featureMap H x‖ ^ 2 -
        2 * ⟪RKHS.featureMap H x, RKHS.meanEmbedding H P⟫_ℝ) + ‖RKHS.meanEmbedding H P‖ ^ 2 := by
    funext x
    exact norm_sub_sq_real (RKHS.featureMap H x) (RKHS.meanEmbedding H P)
  rw [hsq_exp, integral_add hsub_int (integrable_const _),
    integral_sub hint_norm_sq (hint_inner.const_mul 2), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  have hcross : ∫ x, ⟪RKHS.featureMap H x, RKHS.meanEmbedding H P⟫_ℝ ∂P =
      ‖RKHS.meanEmbedding H P‖ ^ 2 := by
    have hcomm_inner : (fun x ↦ ⟪RKHS.featureMap H x, RKHS.meanEmbedding H P⟫_ℝ) =
        fun x ↦ ⟪RKHS.meanEmbedding H P, RKHS.featureMap H x⟫_ℝ :=
      funext fun x ↦ real_inner_comm _ _
    simp only [hcomm_inner, RKHS.inner_featureMap]
    rw [← RKHS.inner_meanEmbedding (RKHS.meanEmbedding H P) hint, real_inner_self_eq_norm_sq]
  rw [hcross]
  have hfirst : ∫ x, ‖RKHS.featureMap H x‖ ^ 2 ∂P ≤ C := by
    calc ∫ x, ‖RKHS.featureMap H x‖ ^ 2 ∂P ≤ ∫ _ : X, C ∂P := by
          refine integral_mono hint_norm_sq (integrable_const C) fun x ↦ ?_
          rw [RKHS.norm_featureMap_sq]
          exact hk x
      _ = C := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  nlinarith [sq_nonneg ‖RKHS.meanEmbedding H P‖]

private lemma integrable_finset_sum_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} (s : Finset ι) (g : ι → Ω → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : (fun ω : Ω ↦ ∑ i ∈ (∅ : Finset ι), g i ω) = fun _ ↦ (0 : ℝ) := by
      funext ω
      simp
    rw [hz]
    exact integrable_zero Ω ℝ μ
  | @insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, g i ω) =
        fun ω ↦ g a ω + ∑ i ∈ s, g i ω := by
      funext ω
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} (s : Finset ι) (g : ι → Ω → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ ω, ∑ i ∈ s, g i ω ∂μ = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (g a) μ := hg a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (g i) μ := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, g i ω) =
        fun ω ↦ g a ω + ∑ i ∈ s, g i ω := by
      funext ω
      exact Finset.sum_insert ha
    rw [hsum, integral_add ha_int (integrable_finset_sum_real μ s g hs_int),
      Finset.sum_insert ha, ih hs_int]

/-- **Second-moment bound for empirical MMD.** Under `N` i.i.d. samples from `P`,
`𝔼[MMD(H, P̂_N, P)^2] ≤ C / N`. -/
theorem integral_mmd_empirical_sq_le (P : Measure X) [IsProbabilityMeasure P] {N : ℕ}
    (hN : 0 < N) {C : ℝ} (hk : ∀ x : X, RKHS.kernel H x x 1 ≤ C)
    (hint : Integrable (RKHS.featureMap H) P) :
    ∫ ξ : Fin N → X,
      RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) P ^ 2
        ∂Measure.pi (fun _ : Fin N ↦ P) ≤ C / (N : ℝ) := by
  set μ : Measure (Fin N → X) := Measure.pi (fun _ : Fin N ↦ P)
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  set Y : Fin N → (Fin N → X) → H := fun i ξ ↦ RKHS.featureMap H (ξ i) - RKHS.meanEmbedding H P
  have hint_Y : ∀ i, Integrable (Y i) μ := fun i ↦ by
    have hcomp : Integrable (fun ξ : Fin N → X ↦ RKHS.featureMap H (ξ i)) μ :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ P) i).integrable_comp_of_integrable
        hint
    exact hcomp.sub (integrable_const _)
  have hbdd_Y : ∀ i ξ, ‖Y i ξ‖ ≤ 2 * Real.sqrt C := fun i ξ ↦ by
    have h1 : ‖RKHS.featureMap H (ξ i)‖ ≤ Real.sqrt C := RKHS.norm_featureMap_le_sqrt (hk (ξ i))
    have h2 : ‖RKHS.meanEmbedding H P‖ ≤ Real.sqrt C := by
      calc ‖∫ x, RKHS.featureMap H x ∂P‖ ≤ ∫ x, ‖RKHS.featureMap H x‖ ∂P :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : X, Real.sqrt C ∂P :=
            integral_mono hint.norm (integrable_const _) fun x ↦
              RKHS.norm_featureMap_le_sqrt (hk x)
        _ = Real.sqrt C := by simp [probReal_univ]
    calc ‖RKHS.featureMap H (ξ i) - RKHS.meanEmbedding H P‖
      _ ≤ ‖RKHS.featureMap H (ξ i)‖ + ‖RKHS.meanEmbedding H P‖ := norm_sub_le _ _
      _ ≤ Real.sqrt C + Real.sqrt C := add_le_add h1 h2
      _ = 2 * Real.sqrt C := by ring
  have hint_inner_Y : ∀ i j, Integrable (fun ξ ↦ ⟪Y i ξ, Y j ξ⟫_ℝ) μ := fun i j ↦ by
    refine Integrable.of_bound
      ((hint_Y i).aestronglyMeasurable.inner (hint_Y j).aestronglyMeasurable)
      ((2 * Real.sqrt C) ^ 2) (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |⟪Y i ξ, Y j ξ⟫_ℝ| ≤ ‖Y i ξ‖ * ‖Y j ξ‖ := abs_real_inner_le_norm _ _
      _ ≤ (2 * Real.sqrt C) * (2 * Real.sqrt C) :=
          mul_le_mul (hbdd_Y i ξ) (hbdd_Y j ξ) (norm_nonneg _) (by positivity)
      _ = (2 * Real.sqrt C) ^ 2 := by ring
  have h_rewrite : (fun ξ : Fin N → X ↦
      RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) P ^ 2) =
      fun ξ ↦ ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ⟪Y i ξ, Y j ξ⟫_ℝ := by
    funext ξ
    have havg : RKHS.meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) -
        RKHS.meanEmbedding H P = ((N : ℝ)⁻¹) • ∑ i : Fin N, Y i ξ := by
      rw [RKHS.meanEmbedding_empirical]
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hNne, one_smul]
    rw [RKHS.mmd_def, havg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  have hint_row : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun ξ ↦ ∑ j : Fin N, ⟪Y i ξ, Y j ξ⟫_ℝ) μ := fun i _ ↦
    integrable_finset_sum_real μ Finset.univ _ fun j _ ↦ hint_inner_Y i j
  rw [h_rewrite, integral_const_mul, integral_finset_sum_real μ Finset.univ _ hint_row]
  simp_rw [integral_finset_sum_real μ Finset.univ _ fun j _ ↦ hint_inner_Y _ j]
  have hterm : ∀ i j : Fin N, ∫ ξ, ⟪Y i ξ, Y j ξ⟫_ℝ ∂μ = if i = j then
      ∫ x, ‖RKHS.featureMap H x - RKHS.meanEmbedding H P‖ ^ 2 ∂P else 0 := by
    intro i j
    change ∫ ξ, ⟪Y i ξ, Y j ξ⟫_ℝ ∂Measure.pi (fun _ : Fin N ↦ P) = _
    rw [← TauCeti.integral_integral_update_pi (fun _ : Fin N ↦ P) i (hint_inner_Y i j)]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, Y, Function.update_self, real_inner_self_eq_norm_sq, integral_const,
        probReal_univ, one_smul]
    · simp only [hij, ite_false]
      have hconst : ∀ z : Fin N → X,
          ∫ y, ⟪Y i (Function.update z i y), Y j (Function.update z i y)⟫_ℝ ∂P = 0 := by
        intro z
        have hYj : ∀ y, Y j (Function.update z i y) = Y j z := fun y ↦ by
          simp [Y, Function.update_of_ne (Ne.symm hij)]
        simp_rw [hYj]
        have hcomm := (innerSL ℝ (Y j z)).integral_comp_comm
          (hint.sub (integrable_const (RKHS.meanEmbedding H P)))
        simp only [innerSL_apply_apply, Pi.sub_apply] at hcomm
        have hcomm_inner : (fun y ↦ ⟪Y i (Function.update z i y), Y j z⟫_ℝ) =
            fun y ↦ ⟪Y j z, Y i (Function.update z i y)⟫_ℝ :=
          funext fun y ↦ real_inner_comm _ _
        rw [hcomm_inner]
        have hYi : ∀ y, Y i (Function.update z i y) =
            RKHS.featureMap H y - RKHS.meanEmbedding H P := fun y ↦ by
          simp [Y]
        simp_rw [hYi]
        rw [hcomm, integral_sub hint (integrable_const _), integral_const, probReal_univ,
          one_smul, ← RKHS.meanEmbedding_def, sub_self, inner_zero_right]
      simp_rw [hconst, integral_zero]
  have hdiag : ∀ i : Fin N,
      (∑ j : Fin N,
        if i = j then ∫ x, ‖RKHS.featureMap H x - RKHS.meanEmbedding H P‖ ^ 2 ∂P else 0) =
      ∫ x, ‖RKHS.featureMap H x - RKHS.meanEmbedding H P‖ ^ 2 ∂P := fun i ↦ by simp
  have hsum_term : (∑ i : Fin N, ∑ j : Fin N, ∫ ξ, ⟪Y i ξ, Y j ξ⟫_ℝ ∂μ) =
      ∑ _i : Fin N, ∫ x, ‖RKHS.featureMap H x - RKHS.meanEmbedding H P‖ ^ 2 ∂P :=
    Finset.sum_congr rfl fun i _ ↦ (Finset.sum_congr rfl fun j _ ↦ hterm i j).trans (hdiag i)
  rw [hsum_term]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * ∫ x, ‖RKHS.featureMap H x - RKHS.meanEmbedding H P‖ ^ 2 ∂P)
    _ ≤ ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * C) := by
          gcongr
          exact integral_norm_featureMap_sub_meanEmbedding_sq_le H P hk hint
    _ = C / (N : ℝ) := by field_simp [hNne]

/-- **Expectation bound for empirical MMD.** Under `N` i.i.d. samples from `P`,
`𝔼[MMD(H, P̂_N, P)] ≤ Real.sqrt (C / N)`. -/
theorem integral_mmd_empirical_le (P : Measure X) [IsProbabilityMeasure P] {N : ℕ}
    (hN : 0 < N) {C : ℝ} (hk : ∀ x : X, RKHS.kernel H x x 1 ≤ C)
    (hmeas : StronglyMeasurable (RKHS.featureMap H))
    (hint : Integrable (RKHS.featureMap H) P) :
    ∫ ξ : Fin N → X,
      RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) P
        ∂Measure.pi (fun _ : Fin N ↦ P) ≤ Real.sqrt (C / (N : ℝ)) := by
  set μ : Measure (Fin N → X) := Measure.pi (fun _ : Fin N ↦ P)
  set f : (Fin N → X) → ℝ := fun ξ ↦
    RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) P
  have hf_meas : Measurable f := measurable_mmd_empirical H P hmeas
  have hf_bdd : ∀ ξ, ‖f ξ‖ ≤ 2 * Real.sqrt C := fun ξ ↦ by
    rw [Real.norm_of_nonneg (RKHS.mmd_nonneg _ _)]
    have h1 : ‖RKHS.meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X)‖ ≤
        Real.sqrt C := by
      rw [RKHS.meanEmbedding_empirical]
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      calc ‖((N : ℝ)⁻¹) • ∑ i : Fin N, RKHS.featureMap H (ξ i)‖
        _ = ((N : ℝ)⁻¹) * ‖∑ i : Fin N, RKHS.featureMap H (ξ i)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
        _ ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖RKHS.featureMap H (ξ i)‖ := by
            gcongr
            exact norm_sum_le _ _
        _ ≤ ((N : ℝ)⁻¹) * ∑ _i : Fin N, Real.sqrt C := by
            gcongr with i
            exact RKHS.norm_featureMap_le_sqrt (hk (ξ i))
        _ = Real.sqrt C := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)]
    have h2 : ‖RKHS.meanEmbedding H P‖ ≤ Real.sqrt C := by
      calc ‖∫ x, RKHS.featureMap H x ∂P‖ ≤ ∫ x, ‖RKHS.featureMap H x‖ ∂P :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : X, Real.sqrt C ∂P :=
            integral_mono hint.norm (integrable_const _) fun x ↦
              RKHS.norm_featureMap_le_sqrt (hk x)
        _ = Real.sqrt C := by simp [probReal_univ]
    calc ‖RKHS.meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) -
          RKHS.meanEmbedding H P‖
      _ ≤ ‖RKHS.meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X)‖ +
            ‖RKHS.meanEmbedding H P‖ := norm_sub_le _ _
      _ ≤ Real.sqrt C + Real.sqrt C := add_le_add h1 h2
      _ = 2 * Real.sqrt C := by ring
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (2 * Real.sqrt C) (ae_of_all _ hf_bdd)
  have hf_sq_int : Integrable (fun ξ ↦ f ξ ^ 2) μ :=
    Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable ((2 * Real.sqrt C) ^ 2)
      (ae_of_all _ fun ξ ↦ by
        have hnonneg : 0 ≤ f ξ := RKHS.mmd_nonneg _ _
        have hle : f ξ ≤ 2 * Real.sqrt C := by
          simpa [Real.norm_of_nonneg hnonneg] using hf_bdd ξ
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ hnonneg hle 2)
  have hjensen : (∫ ξ, f ξ ∂μ) ^ 2 ≤ ∫ ξ, f ξ ^ 2 ∂μ :=
    (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
      (ae_of_all _ fun _ ↦ Set.mem_Ici.mpr (RKHS.mmd_nonneg _ _)) hf_int hf_sq_int
  rw [← Real.sqrt_sq (integral_nonneg fun ξ ↦ RKHS.mmd_nonneg _ _)]
  exact Real.sqrt_le_sqrt (hjensen.trans (integral_mmd_empirical_sq_le H P hN hk hint))

/-- **Finite-sample MMD upper tail bound (Tolstikhin et al., 2017, Proposition A.1).**
For `N ≥ 1`, `α ∈ (0, 1]`, and `0 < C` with `RKHS.kernel H x x 1 ≤ C` for all `x`, the event
`MMD(H, P̂_N, P) > √(C / N) + √(2 * C * log (1 / α) / N)` has product probability at most `α`. -/
theorem measureReal_mmd_empirical_gt_le (P : Measure X) [IsProbabilityMeasure P] {N : ℕ}
    (hN : 0 < N) {C α : ℝ} (hC : 0 < C) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hk : ∀ x : X, RKHS.kernel H x x 1 ≤ C)
    (hmeas : StronglyMeasurable (RKHS.featureMap H))
    (hint : Integrable (RKHS.featureMap H) P) :
    (Measure.pi (fun _ : Fin N ↦ P)).real
      {ξ : Fin N → X |
        Real.sqrt (C / (N : ℝ)) + Real.sqrt (2 * C * Real.log (1 / α) / (N : ℝ)) <
          RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) P} ≤ α := by
  set μ : Measure (Fin N → X) := Measure.pi (fun _ : Fin N ↦ P)
  set f : (Fin N → X) → ℝ := fun ξ ↦
    RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) P
  set ε : ℝ := Real.sqrt (2 * C * Real.log (1 / α) / (N : ℝ))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hlog_nonneg : 0 ≤ Real.log (1 / α) := Real.log_nonneg (one_le_one_div hα0 hα1)
  have hε_nonneg : 0 ≤ ε := Real.sqrt_nonneg _
  have hsub : {ξ : Fin N → X | Real.sqrt (C / (N : ℝ)) + ε < f ξ} ⊆
      {ξ : Fin N → X | ε ≤ f ξ - ∫ η, f η ∂μ} := by
    intro ξ hξ
    rw [Set.mem_ofPred_eq] at hξ ⊢
    have hmean := integral_mmd_empirical_le H P hN hk hmeas hint
    linarith
  have hbd := hasBoundedDifferences_mmd_empirical H P hN hk
  have hf_meas : Measurable f := measurable_mmd_empirical H P hmeas
  have htail := hbd.measureReal_sub_integral_ge_le (fun _ : Fin N ↦ P) hf_meas hε_nonneg
  have hsum_c : (∑ _ : Fin N, (2 * Real.sqrt C / (N : ℝ)) ^ 2) = 4 * C / (N : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_pow, mul_pow, Real.sq_sqrt hC.le]
    norm_num
    field_simp [hNne]
  have hexp_eq : Real.exp (-2 * ε ^ 2 / ∑ _ : Fin N, (2 * Real.sqrt C / (N : ℝ)) ^ 2) = α := by
    rw [hsum_c, Real.sq_sqrt (by positivity)]
    have harg : -2 * (2 * C * Real.log (1 / α) / (N : ℝ)) / (4 * C / (N : ℝ)) = Real.log α := by
      rw [one_div, Real.log_inv]
      field_simp [hNne, hC.ne']
      ring
    rw [harg, Real.exp_log hα0]
  exact (measureReal_mono hsub).trans (htail.trans_eq hexp_eq)

/-- **High-probability finite-sample MMD guarantee (Tolstikhin et al., 2017, Proposition A.1).**
With probability at least `1 - α` under `N` i.i.d. draws from `P`,
`MMD(H, P̂_N, P) ≤ √(C / N) + √(2 * C * log (1 / α) / N)`. -/
theorem measureReal_mmd_empirical_le_ge (P : Measure X) [IsProbabilityMeasure P] {N : ℕ}
    (hN : 0 < N) {C α : ℝ} (hC : 0 < C) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hk : ∀ x : X, RKHS.kernel H x x 1 ≤ C)
    (hmeas : StronglyMeasurable (RKHS.featureMap H))
    (hint : Integrable (RKHS.featureMap H) P) :
    1 - α ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {ξ : Fin N → X |
        RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) P ≤
          Real.sqrt (C / (N : ℝ)) + Real.sqrt (2 * C * Real.log (1 / α) / (N : ℝ))} := by
  set μ : Measure (Fin N → X) := Measure.pi (fun _ : Fin N ↦ P)
  set r : ℝ := Real.sqrt (C / (N : ℝ)) + Real.sqrt (2 * C * Real.log (1 / α) / (N : ℝ))
  have hgt := measureReal_mmd_empirical_gt_le H P hN hC hα0 hα1 hk hmeas hint
  have hcompl :
      {ξ : Fin N → X |
        RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) P ≤ r} =
      {ξ : Fin N → X |
        r < RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) P}ᶜ := by
    ext ξ
    simp [not_lt]
  have hf_meas : Measurable (fun ξ : Fin N → X ↦
      RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) P) :=
    measurable_mmd_empirical H P hmeas
  have hmeas_gt : MeasurableSet
      {ξ : Fin N → X |
        r < RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) P} :=
    measurableSet_lt measurable_const hf_meas
  rw [hcompl, Measure.real, measure_compl hmeas_gt (measure_ne_top μ _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  change 1 - α ≤ 1 - μ.real _
  linarith

/-- **Unit-diagonal kernel specialization (e.g., Gaussian RKHS).** When `RKHS.kernel H x x 1 ≤ 1`
for all `x`, with probability at least `1 - α`,
`MMD(H, P̂_N, P) ≤ √(1 / N) + √(2 * log (1 / α) / N)`. -/
theorem measureReal_mmd_empirical_le_ge_of_diag_le_one (P : Measure X) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hk : ∀ x : X, RKHS.kernel H x x 1 ≤ 1)
    (hmeas : StronglyMeasurable (RKHS.featureMap H))
    (hint : Integrable (RKHS.featureMap H) P) :
    1 - α ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {ξ : Fin N → X |
        RKHS.mmd H (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) P ≤
          Real.sqrt (1 / (N : ℝ)) + Real.sqrt (2 * Real.log (1 / α) / (N : ℝ))} := by
  simpa using measureReal_mmd_empirical_le_ge H P hN zero_lt_one hα0 hα1 hk hmeas hint

end Concentration

end RKHS
