/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.DeterminantalGapEngine
public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeConvergence.AiryStepFredholm
public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeConvergence.CauchyInterlacingParity

import all PaperLib.Probability.RandomMatrixUniversality.DeterminantalGapEngine

/-!
# Even-Size GOE Soft-Edge Gap Convergence and Uniform Boundary Anti-Concentration

This module converts the soft-edge GOE step-weight Fredholm determinant bounds and limits of
`GoeEdgeConvergence.AiryStepFredholm` into the two even-size inputs required by
`GoeEdgeConvergence.CauchyInterlacingParity`:

1. Exact product-to-occupation-count identities expressing `∏ i, (1 - goeStepFunc γ u v (x i))`
   as a product of `(1 - γ r) ^ C_r` over pairwise disjoint step intervals.
2. Uniform upper-edge tightness `P(M ≤ upperCount (goeEdgeEig (2 * (m + 1)) g) a) ≤ K / M`
   via the small-weight Fredholm perturbation bound and the Bernoulli tail lower bound.
3. Uniform boundary anti-concentration `goe_edgeGapProb_anticonc_even` along even matrix sizes
   `2 * (m + 1)` via shrinking-interval continuity of `goeAiryStepLimit`.
4. Joint `k`-point upper-edge gap convergence `exists_tendsto_goe_edgeGapProb_even` along even
   matrix sizes via multivariate dyadic Lagrange interpolation and completeness of `ℝ`.

## Main declarations

* `ProbabilityTheory.antitone_goeEdgeEig`,
  `ProbabilityTheory.goeEdgeGapProb_eq_measureReal_upperCount`: order monotonicity of soft-edge
  GOE eigenvalues and upper-tail count representation of `goeEdgeGapProb`.
* `ProbabilityTheory.prod_one_sub_goeStepFunc_eq`,
  `ProbabilityTheory.prod_one_sub_goeStepFunc_singleRay`,
  `ProbabilityTheory.prod_one_sub_goeStepFunc_singleIoc`: product-step occupation count bridge
  for pairwise disjoint step intervals, single upper rays, and single half-open intervals.
* `ProbabilityTheory.exists_prob_upperCount_goeEdgeEig_ge_le`: uniform `O(M⁻¹)` upper-edge tail
  tightness bound for even-size GOE eigenvalues above `a`.
* `ProbabilityTheory.goe_edgeGapProb_anticonc_even`: uniform boundary anti-concentration for
  even-size GOE `k`-point edge gap probabilities.
* `ProbabilityTheory.exists_tendsto_goe_edgeGapProb_even`: convergence of even-size GOE joint
  `k`-point soft-edge gap probabilities for every `k ≥ 1` and `s : Fin k → ℝ`.

## Source correspondence

Under standard Lean axioms, even-size GOE soft-edge tightness, boundary anti-concentration, and
joint `k`-point gap
convergence from Airy step-weight Fredholm limits.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set TauCeti.Probability Topology

namespace ProbabilityTheory

/-! ### Private count, measurability, and Markov utilities -/

private lemma upperCount_eq_card {N : ℕ} (x : Fin N → ℝ) (t : ℝ) :
    upperCount x t = (Finset.univ.filter fun i : Fin N ↦ t < x i).card := rfl

private lemma card_filter_eq_sum_indicator {N : ℕ} (S : Set ℝ) [DecidablePred (· ∈ S)]
    (x : Fin N → ℝ) :
    ((Finset.univ.filter fun i : Fin N ↦ x i ∈ S).card : ℝ) =
      ∑ i : Fin N, S.indicator (1 : ℝ → ℝ) (x i) := by
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ x i ∈ S)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ x i ∈ S),
      S.indicator (1 : ℝ → ℝ) (x i) =
      ((Finset.univ.filter fun i : Fin N ↦ x i ∈ S).card : ℝ) := by
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ x i ∈ S),
        S.indicator (1 : ℝ → ℝ) (x i) = 1 := fun i hi ↦ by
      simp [Set.indicator_of_mem (Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ x i ∉ S),
      S.indicator (1 : ℝ → ℝ) (x i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hi).2 _
  rw [h1, h0, add_zero]

private lemma measurable_card_filter_goeEdgeEig (N : ℕ) {S : Set ℝ} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) :
    Measurable (fun g : Fin N × Fin N → ℝ ↦
      ((Finset.univ.filter fun i : Fin N ↦ goeEdgeEig N g i ∈ S).card : ℝ)) := by
  simp_rw [card_filter_eq_sum_indicator]
  exact Finset.measurable_sum _ fun i _ ↦
    (measurable_const.indicator hS).comp (measurable_goeEdgeEig N i)

private lemma measurableSet_card_filter_goeEdgeEig_ge (N : ℕ) {S : Set ℝ} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) (c : ℕ) :
    MeasurableSet {g : Fin N × Fin N → ℝ |
      c ≤ (Finset.univ.filter fun i : Fin N ↦ goeEdgeEig N g i ∈ S).card} := by
  have hset : {g : Fin N × Fin N → ℝ |
      c ≤ (Finset.univ.filter fun i : Fin N ↦ goeEdgeEig N g i ∈ S).card} =
      (fun g : Fin N × Fin N → ℝ ↦
        ((Finset.univ.filter fun i : Fin N ↦ goeEdgeEig N g i ∈ S).card : ℝ)) ⁻¹'
        Set.Ici (c : ℝ) := by
    ext g; simp [Nat.cast_le]
  rw [hset]
  exact (measurable_card_filter_goeEdgeEig N hS) measurableSet_Ici

private lemma measurableSet_card_filter_goeEdgeEig_le (N : ℕ) {S : Set ℝ} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) (c : ℕ) :
    MeasurableSet {g : Fin N × Fin N → ℝ |
      (Finset.univ.filter fun i : Fin N ↦ goeEdgeEig N g i ∈ S).card ≤ c} := by
  have hset : {g : Fin N × Fin N → ℝ |
      (Finset.univ.filter fun i : Fin N ↦ goeEdgeEig N g i ∈ S).card ≤ c} =
      (fun g : Fin N × Fin N → ℝ ↦
        ((Finset.univ.filter fun i : Fin N ↦ goeEdgeEig N g i ∈ S).card : ℝ)) ⁻¹'
        Set.Iic (c : ℝ) := by
    ext g; simp [Nat.cast_le]
  rw [hset]
  exact (measurable_card_filter_goeEdgeEig N hS) measurableSet_Iic

private lemma measurableSet_card_filter_goeEdgeEig_eq (N : ℕ) {S : Set ℝ} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) (c : ℕ) :
    MeasurableSet {g : Fin N × Fin N → ℝ |
      (Finset.univ.filter fun i : Fin N ↦ goeEdgeEig N g i ∈ S).card = c} := by
  have hset : {g : Fin N × Fin N → ℝ |
      (Finset.univ.filter fun i : Fin N ↦ goeEdgeEig N g i ∈ S).card = c} =
      (fun g : Fin N × Fin N → ℝ ↦
        ((Finset.univ.filter fun i : Fin N ↦ goeEdgeEig N g i ∈ S).card : ℝ)) ⁻¹'
        {(c : ℝ)} := by
    ext g; simp [Nat.cast_inj]
  rw [hset]
  exact (measurable_card_filter_goeEdgeEig N hS) (MeasurableSet.singleton _)

private lemma measureReal_le_two_mul_one_sub_integral (N : ℕ) {E : Set (Fin N × Fin N → ℝ)}
    (hE : MeasurableSet E) {w : (Fin N × Fin N → ℝ) → ℝ}
    (hw_int : Integrable w (gaussianMatrixMeasure N))
    (hw_le : ∀ g, w g ≤ 1) (hw_on : ∀ g ∈ E, w g ≤ 1 / 2) :
    (gaussianMatrixMeasure N).real E ≤
      2 * (1 - ∫ g, w g ∂(gaussianMatrixMeasure N)) := by
  have hf_int : Integrable (fun g ↦ 1 - w g) (gaussianMatrixMeasure N) :=
    (integrable_const (1 : ℝ)).sub hw_int
  have hhalf : (1 / 2 : ℝ) * (gaussianMatrixMeasure N).real E ≤
      ∫ g, (1 - w g) ∂(gaussianMatrixMeasure N) := by
    calc (1 / 2 : ℝ) * (gaussianMatrixMeasure N).real E
        = ∫ _g in E, (1 / 2 : ℝ) ∂(gaussianMatrixMeasure N) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ g in E, (1 - w g) ∂(gaussianMatrixMeasure N) :=
          setIntegral_mono_on (integrable_const _).integrableOn hf_int.integrableOn hE
            fun g hg ↦ by linarith [hw_on g hg]
      _ ≤ ∫ g, (1 - w g) ∂(gaussianMatrixMeasure N) :=
          setIntegral_le_integral hf_int (Eventually.of_forall fun g ↦ sub_nonneg.mpr (hw_le g))
  have hint : ∫ g, (1 - w g) ∂(gaussianMatrixMeasure N) =
      1 - ∫ g, w g ∂(gaussianMatrixMeasure N) := by
    rw [integral_sub (integrable_const (1 : ℝ)) hw_int, integral_const, smul_eq_mul, mul_one,
      Measure.real_def, measure_univ, ENNReal.toReal_one]
  linarith

/-! ### Order monotonicity, gap-event count bridge, and product-step identity -/

/-- The soft-edge rescaled GOE eigenvalues `goeEdgeEig N g` are ordered antitonically. -/
theorem antitone_goeEdgeEig (N : ℕ) (g : Fin N × Fin N → ℝ) :
    Antitone (goeEdgeEig N g) := by
  intro i j hij
  rw [goeEdgeEig_def, goeEdgeEig_def]
  have hle : (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
      (finCongr (Fintype.card_fin N).symm j) ≤
      (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
        (finCongr (Fintype.card_fin N).symm i) :=
    (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀_antitone
      (show finCongr (Fintype.card_fin N).symm i ≤ finCongr (Fintype.card_fin N).symm j from hij)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hle 2) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-- For `k ≤ n + 1`, `goeEdgeGapProb s n` equals the GOE probability that `upperCount` of
`goeEdgeEig (n + 1) g` above `s r` is at most `r.val` for every `r : Fin k`. -/
theorem goeEdgeGapProb_eq_measureReal_upperCount {k n : ℕ} (hkn : k ≤ n + 1) (s : Fin k → ℝ) :
    goeEdgeGapProb s n =
      (gaussianMatrixMeasure (n + 1)).real
        {g | ∀ r : Fin k, upperCount (goeEdgeEig (n + 1) g) (s r) ≤ r.val} := by
  rw [goeEdgeGapProb_def]
  refine congrArg (gaussianMatrixMeasure (n + 1)).real (Set.ext fun g ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun r ↦ ?_
  have hr : r.val < n + 1 := lt_of_lt_of_le r.isLt hkn
  simp only [hr, ↓reduceDIte]
  have heig : ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
      ((isHermitian_gaussianEnsemble 1 (n + 1) g).eigenvalues₀
        ⟨r.val, by simpa [Fintype.card_fin] using hr⟩ - 2) =
      goeEdgeEig (n + 1) g ⟨r.val, hr⟩ := by
    rw [goeEdgeEig_def, Nat.cast_add, Nat.cast_one]
    rfl
  rw [heig]
  exact antitone_le_iff_upperCount_le (antitone_goeEdgeEig (n + 1) g) ⟨r.val, hr⟩ (s r)

/-- **Product-step occupation count bridge**: for pairwise disjoint step intervals
`goeStepSet (u r) (v r)`, the multiplicative step weight `∏ i, (1 - goeStepFunc γ u v (x i))`
factors into the product of `(1 - γ r) ^ C_r`, where `C_r` is the number of coordinates of `x`
falling in `goeStepSet (u r) (v r)`. -/
theorem prod_one_sub_goeStepFunc_eq {N p : ℕ} {γ : Fin p → ℝ} {u : Fin p → ℝ}
    {v : Fin p → Option ℝ} [∀ r, DecidablePred (· ∈ goeStepSet (u r) (v r))]
    (hdisj : Pairwise (fun r s ↦ Disjoint (goeStepSet (u r) (v r)) (goeStepSet (u s) (v s))))
    (x : Fin N → ℝ) :
    ∏ i : Fin N, (1 - goeStepFunc γ u v (x i)) =
      ∏ r : Fin p,
        (1 - γ r) ^ (Finset.univ.filter fun i : Fin N ↦ x i ∈ goeStepSet (u r) (v r)).card := by
  let S : Fin p → Finset (Fin N) := fun r ↦
    Finset.univ.filter fun i : Fin N ↦ x i ∈ goeStepSet (u r) (v r)
  have hSdisj : ∀ r ∈ (Finset.univ : Finset (Fin p)), ∀ s ∈ (Finset.univ : Finset (Fin p)),
      r ≠ s → Disjoint (S r) (S s) := by
    intro r _ s _ hne
    rw [Finset.disjoint_left]
    intro i hir his
    exact Set.disjoint_left.mp (hdisj hne)
      (Finset.mem_filter.mp hir).2 (Finset.mem_filter.mp his).2
  have hval_mem : ∀ r : Fin p, ∀ i ∈ S r, 1 - goeStepFunc γ u v (x i) = 1 - γ r := by
    intro r i hi
    have hmem : x i ∈ goeStepSet (u r) (v r) := (Finset.mem_filter.mp hi).2
    rw [goeStepFunc_def, Finset.sum_eq_single r
      (fun s _ hne ↦ by
        simp [Set.indicator_of_notMem fun hms ↦ Set.disjoint_left.mp (hdisj hne) hms hmem])
      (fun h ↦ absurd (Finset.mem_univ r) h)]
    simp [Set.indicator_of_mem hmem]
  have hval_out : ∀ i ∈ (Finset.univ : Finset (Fin N)), i ∉ Finset.univ.biUnion S →
      1 - goeStepFunc γ u v (x i) = 1 := by
    intro i _ hnot
    have hno : ∀ r : Fin p, x i ∉ goeStepSet (u r) (v r) := fun r hr ↦
      hnot (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hr⟩⟩)
    rw [goeStepFunc_def,
      Finset.sum_eq_zero fun r _ ↦ by simp [Set.indicator_of_notMem (hno r)], sub_zero]
  calc ∏ i : Fin N, (1 - goeStepFunc γ u v (x i))
      = ∏ i ∈ Finset.univ.biUnion S, (1 - goeStepFunc γ u v (x i)) :=
        (Finset.prod_subset (Finset.subset_univ _) hval_out).symm
    _ = ∏ r : Fin p, ∏ i ∈ S r, (1 - goeStepFunc γ u v (x i)) := Finset.prod_biUnion hSdisj
    _ = ∏ r : Fin p, ∏ _i ∈ S r, (1 - γ r) :=
        Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl (hval_mem r)
    _ = ∏ r : Fin p, (1 - γ r) ^ (S r).card :=
        Finset.prod_congr rfl fun r _ ↦ Finset.prod_const (1 - γ r)

/-- Single-ray specialization of `prod_one_sub_goeStepFunc_eq` for `(u₀, ∞)`. -/
theorem prod_one_sub_goeStepFunc_singleRay {N : ℕ} (η u₀ : ℝ) (x : Fin N → ℝ) :
    ∏ i : Fin N, (1 - goeStepFunc (fun _ : Fin 1 ↦ η) (fun _ ↦ u₀) (fun _ ↦ none) (x i)) =
      (1 - η) ^ upperCount x u₀ := by
  classical
  have h := prod_one_sub_goeStepFunc_eq (γ := fun _ : Fin 1 ↦ η) (u := fun _ ↦ u₀)
    (v := fun _ ↦ none) (fun r s hne ↦ absurd (Subsingleton.elim r s) hne) x
  simpa only [Fin.prod_univ_one, goeStepSet_none, Set.mem_Ioi, upperCount_eq_card] using h

/-- Single half-open interval specialization of `prod_one_sub_goeStepFunc_eq` for `(u₀, v₀]`. -/
theorem prod_one_sub_goeStepFunc_singleIoc {N : ℕ} (γ₀ u₀ v₀ : ℝ) (x : Fin N → ℝ) :
    ∏ i : Fin N,
        (1 - goeStepFunc (fun _ : Fin 1 ↦ γ₀) (fun _ ↦ u₀) (fun _ ↦ some v₀) (x i)) =
      (1 - γ₀) ^ (Finset.univ.filter fun i : Fin N ↦ x i ∈ Set.Ioc u₀ v₀).card := by
  classical
  have h := prod_one_sub_goeStepFunc_eq (γ := fun _ : Fin 1 ↦ γ₀) (u := fun _ ↦ u₀)
    (v := fun _ ↦ some v₀) (fun r s hne ↦ absurd (Subsingleton.elim r s) hne) x
  simpa only [Fin.prod_univ_one, goeStepSet_some] using h

/-! ### Even-`N` upper-edge tightness -/

/-- **Uniform even-`N` GOE upper-edge tightness**: for every threshold `a : ℝ`, there exist
`K > 0` and `M₀ : ℕ` such that for all `m ≥ M₀` and all `M ≥ 1`, the GOE probability that at least
`M` soft-edge eigenvalues exceed `a` is at most `K / M`. -/
theorem exists_prob_upperCount_goeEdgeEig_ge_le (a : ℝ) :
    ∃ K > 0, ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ M ≥ 1,
      (gaussianMatrixMeasure (2 * (m + 1))).real
        {g | M ≤ upperCount (goeEdgeEig (2 * (m + 1)) g) a} ≤ K / (M : ℝ) := by
  obtain ⟨K₁, hK₁, M₀, hstep⟩ := exists_one_sub_integral_goe_edge_stepWeight_le a 1
  refine ⟨max (2 * K₁) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), M₀, fun m hm M hM ↦ ?_⟩
  set N := 2 * (m + 1)
  rcases eq_or_lt_of_le hM with rfl | hM2
  · calc (gaussianMatrixMeasure N).real {g | 1 ≤ upperCount (goeEdgeEig N g) a}
        ≤ (gaussianMatrixMeasure N).real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
      _ ≤ max (2 * K₁) 1 / ((1 : ℕ) : ℝ) := by simp
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    set η : ℝ := (M : ℝ)⁻¹
    have hη_pos : 0 < η := inv_pos.mpr hM_pos
    have hη_lt1 : η < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hM2)
    have hdisj : Pairwise (fun r s : Fin 1 ↦
        Disjoint (goeStepSet a none) (goeStepSet a none)) :=
      fun r s hne ↦ absurd (Subsingleton.elim r s) hne
    have hγ : ∀ _r : Fin 1, η ∈ Set.Ico (0 : ℝ) 1 := fun _ ↦ ⟨hη_pos.le, hη_lt1⟩
    have hbd := hstep m hm η ⟨hη_pos.le, hη_lt1.le⟩ (fun _ : Fin 1 ↦ η) (fun _ ↦ a) (fun _ ↦ none)
      hdisj hγ (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    have hint_eq : (fun g : Fin N × Fin N → ℝ ↦
        ∏ i : Fin N,
          (1 - goeStepFunc (fun _ : Fin 1 ↦ η) (fun _ ↦ a) (fun _ ↦ none) (goeEdgeEig N g i))) =
        fun g ↦ (1 - η) ^ upperCount (goeEdgeEig N g) a :=
      funext fun g ↦ prod_one_sub_goeStepFunc_singleRay η a (goeEdgeEig N g)
    have hw_int : Integrable (fun g : Fin N × Fin N → ℝ ↦
        (1 - η) ^ upperCount (goeEdgeEig N g) a) (gaussianMatrixMeasure N) := by
      rw [← hint_eq]
      exact integrable_goe_edge_stepWeight N hdisj hγ
    have hE_meas : MeasurableSet {g : Fin N × Fin N → ℝ | M ≤ upperCount (goeEdgeEig N g) a} := by
      simpa only [upperCount_eq_card, Set.mem_Ioi] using
        measurableSet_card_filter_goeEdgeEig_ge N measurableSet_Ioi M
    have hmarkov := measureReal_le_two_mul_one_sub_integral N hE_meas hw_int
      (fun g ↦ pow_le_one₀ (by linarith) (by linarith))
      (fun g hg ↦ by
        have h1 : (1 - η) ^ upperCount (goeEdgeEig N g) a ≤ (1 - η) ^ M :=
          pow_le_pow_of_le_one (by linarith) (by linarith) hg
        have h2 := one_sub_one_sub_inv_pow_ge hM
        linarith)
    have hstep' : 1 - ∫ g, (1 - η) ^ upperCount (goeEdgeEig N g) a ∂(gaussianMatrixMeasure N) ≤
        η * K₁ := by
      simpa only [N, hint_eq] using hbd
    have hK_le : 2 * K₁ ≤ max (2 * K₁) 1 := le_max_left _ _
    calc (gaussianMatrixMeasure N).real {g | M ≤ upperCount (goeEdgeEig N g) a}
        ≤ 2 * (1 - ∫ g, (1 - η) ^ upperCount (goeEdgeEig N g) a ∂(gaussianMatrixMeasure N)) :=
          hmarkov
      _ ≤ 2 * (η * K₁) := by linarith
      _ = (2 * K₁) / (M : ℝ) := by dsimp only [η]; ring
      _ ≤ max (2 * K₁) 1 / (M : ℝ) := div_le_div_of_nonneg_right hK_le hM_pos.le

/-! ### Even-`N` uniform boundary anti-concentration -/

private lemma exists_delta_prob_goeEdgeEig_Ioc_le {a c ε₀ : ℝ} (hac : a + 1 ≤ c) (hε₀ : 0 < ε₀) :
    ∃ δ > 0, ∀ᶠ m : ℕ in atTop,
      (gaussianMatrixMeasure (2 * (m + 1))).real
        {g | 1 ≤ (Finset.univ.filter fun i : Fin (2 * (m + 1)) ↦
          goeEdgeEig (2 * (m + 1)) g i ∈ Set.Ioc (c - 2 * δ) (c + 2 * δ)).card} ≤ ε₀ := by
  let δ_j : ℕ → ℝ := fun j ↦ 1 / (2 * ((j + 2 : ℕ) : ℝ))
  have hδ_pos : ∀ j : ℕ, 0 < δ_j j := fun j ↦ by dsimp only [δ_j]; positivity
  have h2δ_le : ∀ j : ℕ, 2 * δ_j j ≤ 1 / 2 := fun j ↦ by
    dsimp only [δ_j]
    have hge : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ j + 2 by omega)
    rw [show 2 * (1 / (2 * ((j + 2 : ℕ) : ℝ))) = 1 / ((j + 2 : ℕ) : ℝ) by field_simp]
    exact one_div_le_one_div_of_le two_pos hge
  have h2δ_lim : Tendsto (fun j : ℕ ↦ 2 * δ_j j) atTop (𝓝 0) := by
    have hnat : Tendsto (fun j : ℕ ↦ ((j + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnat |>.congr fun j ↦ by
      dsimp only [δ_j]; field_simp
  have hu_lim : Tendsto (fun j : ℕ ↦ c - 2 * δ_j j) atTop (𝓝 c) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub h2δ_lim
  have hv_lim : Tendsto (fun j : ℕ ↦ c + 2 * δ_j j) atTop (𝓝 c) := by
    simpa only [add_zero] using tendsto_const_nhds.add h2δ_lim
  have hshrink := tendsto_goeAiryStepLimit_singleton_shrink a c (1 / 2 : ℝ) (by norm_num)
    hu_lim hv_lim (fun j ↦ by linarith [h2δ_le j]) (fun j ↦ by linarith [hδ_pos j])
  have h2sub : Tendsto (fun j : ℕ ↦
      2 * (1 - goeAiryStepLimit (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
        (fun _ ↦ c - 2 * δ_j j) (fun _ ↦ some (c + 2 * δ_j j)) a)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hshrink).const_mul 2
  obtain ⟨j, hj⟩ := (h2sub.eventually (Iio_mem_nhds hε₀)).exists
  set δ := δ_j j
  refine ⟨δ, hδ_pos j, ?_⟩
  have hdisj : Pairwise (fun r s : Fin 1 ↦
      Disjoint (goeStepSet (c - 2 * δ) (some (c + 2 * δ)))
        (goeStepSet (c - 2 * δ) (some (c + 2 * δ)))) :=
    fun r s hne ↦ absurd (Subsingleton.elim r s) hne
  have hγ : ∀ _r : Fin 1, (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := fun _ ↦ by norm_num
  have hlim := tendsto_integral_goe_edge_stepWeight a (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
    (fun _ ↦ c - 2 * δ) (fun _ ↦ some (c + 2 * δ)) hdisj hγ (fun _ ↦ by linarith [h2δ_le j])
  have hlim2 : Tendsto (fun m : ℕ ↦
      2 * (1 - ∫ g, (∏ i : Fin (2 * (m + 1)),
        (1 - goeStepFunc (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (fun _ ↦ c - 2 * δ)
          (fun _ ↦ some (c + 2 * δ)) (goeEdgeEig (2 * (m + 1)) g i)))
        ∂(gaussianMatrixMeasure (2 * (m + 1))))) atTop
      (𝓝 (2 * (1 - goeAiryStepLimit (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
        (fun _ ↦ c - 2 * δ) (fun _ ↦ some (c + 2 * δ)) a))) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).const_mul 2
  filter_upwards [hlim2.eventually (Iio_mem_nhds hj)] with m hm
  set N := 2 * (m + 1)
  have hint_eq : (fun g : Fin N × Fin N → ℝ ↦
      ∏ i : Fin N,
        (1 - goeStepFunc (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (fun _ ↦ c - 2 * δ)
          (fun _ ↦ some (c + 2 * δ)) (goeEdgeEig N g i))) =
      fun g ↦ (1 / 2 : ℝ) ^ (Finset.univ.filter fun i : Fin N ↦
        goeEdgeEig N g i ∈ Set.Ioc (c - 2 * δ) (c + 2 * δ)).card :=
    funext fun g ↦ by
      simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
        prod_one_sub_goeStepFunc_singleIoc (1 / 2 : ℝ) (c - 2 * δ) (c + 2 * δ) (goeEdgeEig N g)
  have hw_int : Integrable (fun g : Fin N × Fin N → ℝ ↦
      (1 / 2 : ℝ) ^ (Finset.univ.filter fun i : Fin N ↦
        goeEdgeEig N g i ∈ Set.Ioc (c - 2 * δ) (c + 2 * δ)).card) (gaussianMatrixMeasure N) := by
    rw [← hint_eq]
    exact integrable_goe_edge_stepWeight N hdisj hγ
  have hE_meas : MeasurableSet {g : Fin N × Fin N → ℝ |
      1 ≤ (Finset.univ.filter fun i : Fin N ↦
        goeEdgeEig N g i ∈ Set.Ioc (c - 2 * δ) (c + 2 * δ)).card} :=
    measurableSet_card_filter_goeEdgeEig_ge N measurableSet_Ioc 1
  have hmarkov := measureReal_le_two_mul_one_sub_integral N hE_meas hw_int
    (fun g ↦ pow_le_one₀ (by norm_num) (by norm_num))
    (fun g hg ↦ (pow_le_pow_of_le_one (by norm_num) (by norm_num) hg).trans_eq (pow_one _))
  rw [show 2 * (1 - ∫ g, (1 / 2 : ℝ) ^ (Finset.univ.filter fun i : Fin N ↦
      goeEdgeEig N g i ∈ Set.Ioc (c - 2 * δ) (c + 2 * δ)).card ∂(gaussianMatrixMeasure N)) =
      2 * (1 - ∫ g, (∏ i : Fin N, (1 - goeStepFunc (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
        (fun _ ↦ c - 2 * δ) (fun _ ↦ some (c + 2 * δ)) (goeEdgeEig N g i)))
        ∂(gaussianMatrixMeasure N)) by rw [hint_eq]] at hmarkov
  exact hmarkov.trans hm.le

/-- **Even-`N` uniform boundary anti-concentration** for GOE soft-edge `k`-point gap
probabilities: for every `k ≥ 1`, `s : Fin k → ℝ`, and `ε > 0`, there exists `δ > 0` such that
eventually along even sizes `2 * (m + 1)`, `goeEdgeGapProb (s + 2δ) - goeEdgeGapProb (s - 2δ) ≤ ε`.
-/
theorem goe_edgeGapProb_anticonc_even {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ m : ℕ in atTop,
      goeEdgeGapProb (fun r ↦ s r + 2 * δ) (2 * m + 1) -
        goeEdgeGapProb (fun r ↦ s r - 2 * δ) (2 * m + 1) ≤ ε := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let a : ℝ := Finset.univ.inf' hne s - 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcoord : ∀ r : Fin k, ∃ δr > 0, ∀ᶠ m : ℕ in atTop,
      (gaussianMatrixMeasure (2 * (m + 1))).real
        {g | 1 ≤ (Finset.univ.filter fun i : Fin (2 * (m + 1)) ↦
          goeEdgeEig (2 * (m + 1)) g i ∈ Set.Ioc (s r - 2 * δr) (s r + 2 * δr)).card} ≤
        ε / (k : ℝ) := fun r ↦
    exists_delta_prob_goeEdgeEig_Ioc_le (a := a)
      (by linarith [Finset.inf'_le s (Finset.mem_univ r)]) (div_pos hε hk_pos)
  choose δ_r hδ_r_pos hδ_r_ev using hcoord
  let δ : ℝ := Finset.univ.inf' hne δ_r
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun r _ ↦ hδ_r_pos r
  have hδ_le : ∀ r : Fin k, δ ≤ δ_r r := fun r ↦ Finset.inf'_le δ_r (Finset.mem_univ r)
  refine ⟨δ, hδ_pos, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hδ_r_ev, Filter.eventually_ge_atTop k] with m hm hmk
  set N := 2 * (m + 1)
  have hkN : k ≤ (2 * m + 1) + 1 := by omega
  let E_hi : Set (Fin N × Fin N → ℝ) :=
    {g | ∀ r : Fin k, upperCount (goeEdgeEig N g) (s r + 2 * δ) ≤ r.val}
  let E_lo : Set (Fin N × Fin N → ℝ) :=
    {g | ∀ r : Fin k, upperCount (goeEdgeEig N g) (s r - 2 * δ) ≤ r.val}
  have hsub : E_lo ⊆ E_hi := fun g hg r ↦ by
    refine le_trans ?_ (hg r)
    rw [upperCount_eq_card, upperCount_eq_card]
    exact Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      linarith
  have hE_lo_meas : MeasurableSet E_lo := by
    have heq : E_lo = ⋂ r : Fin k,
        {g : Fin N × Fin N → ℝ | upperCount (goeEdgeEig N g) (s r - 2 * δ) ≤ r.val} := by
      ext g; simp [E_lo]
    rw [heq]
    exact MeasurableSet.iInter fun r ↦ by
      simpa only [upperCount_eq_card, Set.mem_Ioi] using
        measurableSet_card_filter_goeEdgeEig_le N measurableSet_Ioi r.val
  have hdiff_sub : E_hi \ E_lo ⊆
      ⋃ r : Fin k, {g : Fin N × Fin N → ℝ |
        1 ≤ (Finset.univ.filter fun i : Fin N ↦
          goeEdgeEig N g i ∈ Set.Ioc (s r - 2 * δ_r r) (s r + 2 * δ_r r)).card} := by
    intro g ⟨hhi, hlo⟩
    have hnot : ¬ ∀ r : Fin k, upperCount (goeEdgeEig N g) (s r - 2 * δ) ≤ r.val := hlo
    push Not at hnot
    obtain ⟨r, hr⟩ := hnot
    have hlt : upperCount (goeEdgeEig N g) (s r + 2 * δ) <
        upperCount (goeEdgeEig N g) (s r - 2 * δ) := lt_of_le_of_lt (hhi r) hr
    have hex : ∃ i : Fin N, s r - 2 * δ < goeEdgeEig N g i ∧ goeEdgeEig N g i ≤ s r + 2 * δ := by
      by_contra hall; push Not at hall
      have hcard : upperCount (goeEdgeEig N g) (s r - 2 * δ) ≤
          upperCount (goeEdgeEig N g) (s r + 2 * δ) := by
        rw [upperCount_eq_card, upperCount_eq_card]
        exact Finset.card_le_card fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hall i hi
      exact not_le_of_gt hlt hcard
    obtain ⟨i, hi1, hi2⟩ := hex
    refine Set.mem_iUnion.mpr ⟨r, Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, ⟨by linarith [hδ_le r], by linarith [hδ_le r]⟩⟩⟩⟩
  rw [goeEdgeGapProb_eq_measureReal_upperCount hkN, goeEdgeGapProb_eq_measureReal_upperCount hkN]
  change (gaussianMatrixMeasure N).real E_hi - (gaussianMatrixMeasure N).real E_lo ≤ ε
  rw [← measureReal_sdiff hsub hE_lo_meas]
  calc (gaussianMatrixMeasure N).real (E_hi \ E_lo)
      ≤ (gaussianMatrixMeasure N).real (⋃ r : Fin k, {g : Fin N × Fin N → ℝ |
          1 ≤ (Finset.univ.filter fun i : Fin N ↦
            goeEdgeEig N g i ∈ Set.Ioc (s r - 2 * δ_r r) (s r + 2 * δ_r r)).card}) :=
        measureReal_mono hdiff_sub
    _ ≤ ∑ r : Fin k, (gaussianMatrixMeasure N).real {g : Fin N × Fin N → ℝ |
          1 ≤ (Finset.univ.filter fun i : Fin N ↦
            goeEdgeEig N g i ∈ Set.Ioc (s r - 2 * δ_r r) (s r + 2 * δ_r r)).card} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _r : Fin k, (ε / (k : ℝ)) := Finset.sum_le_sum fun r _ ↦ hm r
    _ = ε := by simp [mul_div_cancel₀ _ hk_pos.ne']

/-! ### Even-`N` joint `k`-point gap convergence -/

/-- **Even-`N` GOE joint `k`-point soft-edge gap convergence**: for every `k ≥ 1` and threshold
vector `s : Fin k → ℝ`, the sequence `m ↦ goeEdgeGapProb s (2 * m + 1)` converges in `ℝ`. -/
theorem exists_tendsto_goe_edgeGapProb_even {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ) :
    ∃ L : ℝ, Tendsto (fun m : ℕ ↦ goeEdgeGapProb s (2 * m + 1)) atTop (𝓝 L) := by
  classical
  let S : Finset ℝ := Finset.univ.image s
  have hS_ne : S.Nonempty := ⟨s ⟨0, hk⟩, Finset.mem_image_of_mem s (Finset.mem_univ _)⟩
  let p : ℕ := S.card
  have hp : 0 < p := Finset.card_pos.mpr hS_ne
  let t : Fin p ↪o ℝ := S.orderEmbOfFin rfl
  let u : Fin p → ℝ := fun j ↦ t j
  let v : Fin p → Option ℝ := fun j ↦
    if h : j.val + 1 < p then some (t ⟨j.val + 1, h⟩) else none
  let a : ℝ := t ⟨0, hp⟩ - 1
  have hu : ∀ j : Fin p, a ≤ u j := fun j ↦ by
    have h0 : t ⟨0, hp⟩ ≤ t j := t.monotone (Nat.zero_le _)
    dsimp only [a, u]; linarith
  have hdisj : Pairwise fun j₁ j₂ : Fin p ↦
      Disjoint (goeStepSet (u j₁) (v j₁)) (goeStepSet (u j₂) (v j₂)) := by
    intro j₁ j₂ hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    have h1 : j₁.val + 1 < p := lt_of_le_of_lt hlt j₂.isLt
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    dsimp only [u, v] at hy₁ hy₂
    rw [dite_eq_left h1, goeStepSet_some] at hy₁
    have hle : t ⟨j₁.val + 1, h1⟩ ≤ t j₂ :=
      t.monotone (show (⟨j₁.val + 1, h1⟩ : Fin p) ≤ j₂ from hlt)
    have hgt : t j₂ < y := by
      split_ifs at hy₂
      · rw [goeStepSet_some] at hy₂; exact hy₂.1
      · rw [goeStepSet_none] at hy₂; exact hy₂
    linarith [hy₁.2]
  have hIoi_eq : ∀ l : Fin p, Set.Ioi (t l) =
      ⋃ j ∈ Finset.univ.filter (fun j : Fin p ↦ l ≤ j), goeStepSet (u j) (v j) := by
    intro l; ext y
    simp only [Set.mem_Ioi, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hy
      let A := Finset.univ.filter fun j : Fin p ↦ t j < y
      have hA : A.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
      let j := A.max' hA
      have hty : t j < y := (Finset.mem_filter.mp (Finset.max'_mem A hA)).2
      refine ⟨j, Finset.le_max' A l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩), ?_⟩
      dsimp only [u, v]
      split_ifs with h
      · rw [goeStepSet_some]
        refine ⟨hty, ?_⟩
        by_contra hgt; push Not at hgt
        have hle := Finset.le_max' A ⟨j.val + 1, h⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        exact not_lt_of_ge hle (Nat.lt_succ_self j.val)
      · rw [goeStepSet_none]; exact hty
    · rintro ⟨j, hlj, hyj⟩
      have hty : t j < y := by
        dsimp only [u, v] at hyj
        split_ifs at hyj
        · rw [goeStepSet_some] at hyj; exact hyj.1
        · rw [goeStepSet_none] at hyj; exact hyj
      exact lt_of_le_of_lt (t.monotone hlj) hty
  let idx : Fin k → Fin p := fun r ↦
    (S.orderIsoOfFin rfl).symm ⟨s r, Finset.mem_image_of_mem s (Finset.mem_univ r)⟩
  have hidx : ∀ r : Fin k, t (idx r) = s r := fun r ↦
    congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply
      ⟨s r, Finset.mem_image_of_mem s (Finset.mem_univ r)⟩)
  let occ : ∀ N : ℕ, (Fin N × Fin N → ℝ) → Fin p → ℕ := fun N g j ↦
    (Finset.univ.filter fun i : Fin N ↦ goeEdgeEig N g i ∈ goeStepSet (u j) (v j)).card
  have hcount : ∀ (N : ℕ) (g : Fin N × Fin N → ℝ) (r : Fin k),
      upperCount (goeEdgeEig N g) (s r) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ idx r ≤ j), occ N g j := by
    intro N g r
    rw [upperCount_eq_card]
    have hset : (Finset.univ.filter fun i : Fin N ↦ s r < goeEdgeEig N g i) =
        (Finset.univ.filter fun j : Fin p ↦ idx r ≤ j).biUnion
          (fun j ↦ Finset.univ.filter fun i : Fin N ↦
            goeEdgeEig N g i ∈ goeStepSet (u j) (v j)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      rw [← hidx r]
      have h := Set.ext_iff.mp (hIoi_eq (idx r)) (goeEdgeEig N g i)
      simpa only [Set.mem_Ioi, Set.mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ,
        true_and] using h
    rw [hset, Finset.card_biUnion]
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact Set.disjoint_left.mp (hdisj hne)
      (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
  let validOcc : Finset (Fin p → ℕ) :=
    (Fintype.piFinset fun _ : Fin p ↦ Finset.range k).filter
      (fun m_occ ↦ ∀ r : Fin k,
        ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ idx r ≤ j), m_occ j ≤ r.val)
  obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S rfl ⟨0, hp⟩)
  have hidx_r₀ : idx r₀ = ⟨0, hp⟩ := t.injective (by rw [hidx r₀, hr₀])
  have hevent_eq : ∀ (N : ℕ) (g : Fin N × Fin N → ℝ),
      (∀ r : Fin k, upperCount (goeEdgeEig N g) (s r) ≤ r.val) ↔ occ N g ∈ validOcc := by
    intro N g
    simp only [validOcc, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, hcount N g]
    refine ⟨fun h ↦ ⟨fun j ↦ ?_, h⟩, fun h ↦ h.2⟩
    have h0 := h r₀
    rw [hidx_r₀] at h0
    have hfilt : (Finset.univ.filter fun j : Fin p ↦ (⟨0, hp⟩ : Fin p) ≤ j) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ ↦ Nat.zero_le _
    rw [hfilt] at h0
    exact lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)).trans h0) r₀.isLt
  have hmeas_occ : ∀ (N : ℕ) (m_occ : Fin p → ℕ),
      MeasurableSet {g : Fin N × Fin N → ℝ | occ N g = m_occ} := fun N m_occ ↦ by
    have hset : {g : Fin N × Fin N → ℝ | occ N g = m_occ} =
        ⋂ j : Fin p, {g : Fin N × Fin N → ℝ | occ N g j = m_occ j} := by
      ext g; simp [funext_iff]
    rw [hset]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_card_filter_goeEdgeEig_eq N (measurableSet_goeStepSet (u j) (v j)) (m_occ j)
  have hgap_sum : ∀ m : ℕ, k ≤ 2 * (m + 1) →
      goeEdgeGapProb s (2 * m + 1) =
        ∑ m_occ ∈ validOcc,
          (gaussianMatrixMeasure (2 * (m + 1))).real
            {g | occ (2 * (m + 1)) g = m_occ} := by
    intro m hkm
    set N := 2 * (m + 1)
    rw [goeEdgeGapProb_eq_measureReal_upperCount (n := 2 * m + 1) (by omega)]
    have huni : {g : Fin N × Fin N → ℝ |
        ∀ r : Fin k, upperCount (goeEdgeEig N g) (s r) ≤ r.val} =
        ⋃ m_occ ∈ validOcc, {g : Fin N × Fin N → ℝ | occ N g = m_occ} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, hevent_eq N g]
      exact ⟨fun h ↦ ⟨occ N g, h, rfl⟩, fun ⟨_, hm, heq⟩ ↦ heq ▸ hm⟩
    change (gaussianMatrixMeasure N).real
        {g : Fin N × Fin N → ℝ | ∀ r : Fin k, upperCount (goeEdgeEig N g) (s r) ≤ r.val} = _
    rw [huni]
    exact measureReal_biUnion_finset (fun m₁ _ m₂ _ hne ↦ Set.disjoint_left.mpr fun g h1 h2 ↦
      hne (h1.symm.trans h2)) (fun m_occ _ ↦ hmeas_occ N m_occ)
  obtain ⟨K, hK, M₀, htight⟩ := exists_prob_upperCount_goeEdgeEig_ge_le a
  have hconv_occ : ∀ m_occ : Fin p → ℕ, ∃ L_m : ℝ,
      Tendsto (fun m : ℕ ↦
        (gaussianMatrixMeasure (2 * (m + 1))).real {g | occ (2 * (m + 1)) g = m_occ})
        atTop (𝓝 L_m) := by
    intro m_occ
    let P : ℕ → ℝ := fun m ↦
      (gaussianMatrixMeasure (2 * (m + 1))).real {g | occ (2 * (m + 1)) g = m_occ}
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    let B_occ : ℝ := 1 + ∏ j : Fin p, (2 : ℝ) ^ (m_occ j)
    have hB_pos : 0 < B_occ := by dsimp only [B_occ]; positivity
    let m_max : ℕ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ m_occ
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt (B_occ * K / (ε / 3))
    let M : ℕ := max m_max M₁
    have hm_le : ∀ j : Fin p, m_occ j ≤ M := fun j ↦
      (Finset.le_sup' m_occ (Finset.mem_univ j)).trans (le_max_left _ _)
    have htail_lt : B_occ * (K / ((M + 1 : ℕ) : ℝ)) < ε / 3 := by
      have hM_gt : B_occ * K / (ε / 3) < ((M + 1 : ℕ) : ℝ) := by
        have h1 : (M₁ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right m_max M₁
        push_cast; linarith
      have hM_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 3)] at hM_gt
      rw [mul_div_assoc', div_lt_iff₀ hM_pos]
      linarith
    let D : Finset (Fin p → ℕ) := Fintype.piFinset fun _ : Fin p ↦ Finset.range (M + 1)
    let coeff : (Fin p → ℕ) → ℝ := fun d ↦
      ∏ j : Fin p, (lagrangeDyadicPoly (m_occ j) M).coeff (d j)
    let γ_of : (Fin p → ℕ) → Fin p → ℝ := fun d j ↦ 1 - (2 : ℝ) ^ (-(d j : ℤ))
    have hγ_of : ∀ d : Fin p → ℕ, ∀ j : Fin p, γ_of d j ∈ Set.Ico (0 : ℝ) 1 := fun d j ↦ by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(d j : ℤ)) := by positivity
      have hle1 : (2 : ℝ) ^ (-(d j : ℤ)) ≤ 1 := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(d j : ℤ) ≤ 0)
      exact ⟨by dsimp only [γ_of]; linarith, by dsimp only [γ_of]; linarith⟩
    let approx : ℕ → ℝ := fun m ↦
      ∫ g, (∏ j : Fin p,
        lagrangeDyadic (m_occ j) M ((2 : ℝ) ^ (-(occ (2 * (m + 1)) g j : ℤ))))
        ∂(gaussianMatrixMeasure (2 * (m + 1)))
    have hL_expand : ∀ (N : ℕ) (g : Fin N × Fin N → ℝ),
        (∏ j : Fin p, lagrangeDyadic (m_occ j) M ((2 : ℝ) ^ (-(occ N g j : ℤ)))) =
          ∑ d ∈ D, coeff d *
            ∏ i : Fin N, (1 - goeStepFunc (γ_of d) u v (goeEdgeEig N g i)) := fun N g ↦ by
      rw [prod_lagrangeDyadic_eq_sum hm_le (occ N g)]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      congr 1
      rw [prod_one_sub_goeStepFunc_eq hdisj (goeEdgeEig N g)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [γ_of, occ]
    have hL_int : ∀ N : ℕ, Integrable (fun g : Fin N × Fin N → ℝ ↦
        ∏ j : Fin p, lagrangeDyadic (m_occ j) M ((2 : ℝ) ^ (-(occ N g j : ℤ))))
        (gaussianMatrixMeasure N) := fun N ↦ by
      simp_rw [hL_expand N]
      exact integrable_finsetSum D fun d _ ↦
        (integrable_goe_edge_stepWeight N hdisj (hγ_of d)).const_mul (coeff d)
    have happrox_eq : ∀ m : ℕ, approx m =
        ∑ d ∈ D, coeff d *
          ∫ g, (∏ i : Fin (2 * (m + 1)),
            (1 - goeStepFunc (γ_of d) u v (goeEdgeEig (2 * (m + 1)) g i)))
            ∂(gaussianMatrixMeasure (2 * (m + 1))) := fun m ↦ by
      dsimp only [approx]
      simp_rw [hL_expand (2 * (m + 1))]
      rw [integral_finsetSum D fun d _ ↦
        (integrable_goe_edge_stepWeight (2 * (m + 1)) hdisj (hγ_of d)).const_mul (coeff d)]
      exact Finset.sum_congr rfl fun d _ ↦ integral_const_mul _ _
    have happrox_lim : Tendsto approx atTop
        (𝓝 (∑ d ∈ D, coeff d * goeAiryStepLimit (γ_of d) u v a)) :=
      (tendsto_finsetSum D fun d _ ↦
        (tendsto_integral_goe_edge_stepWeight a (γ_of d) u v hdisj (hγ_of d) hu).const_mul
          (coeff d)).congr fun m ↦ (happrox_eq m).symm
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp happrox_lim.cauchySeq (ε / 3) (by linarith)
    have hdiff_lt : ∀ m ≥ M₀, |P m - approx m| < ε / 3 := by
      intro m hm
      set N := 2 * (m + 1)
      let A : Set (Fin N × Fin N → ℝ) := {g | occ N g = m_occ}
      let Bad : Set (Fin N × Fin N → ℝ) := {g | M + 1 ≤ upperCount (goeEdgeEig N g) a}
      let Lfun : (Fin N × Fin N → ℝ) → ℝ := fun g ↦
        ∏ j : Fin p, lagrangeDyadic (m_occ j) M ((2 : ℝ) ^ (-(occ N g j : ℤ)))
      have hA_meas : MeasurableSet A := hmeas_occ N m_occ
      have hBad_meas : MeasurableSet Bad := by
        simpa only [Bad, upperCount_eq_card, Set.mem_Ioi] using
          measurableSet_card_filter_goeEdgeEig_ge N measurableSet_Ioi (M + 1)
      have hP_int : P m = ∫ g, A.indicator (1 : (Fin N × Fin N → ℝ) → ℝ) g
          ∂(gaussianMatrixMeasure N) := by
        dsimp only [P, A]
        rw [integral_indicator_one hA_meas]
      have hpw : ∀ g : Fin N × Fin N → ℝ,
          |A.indicator (1 : (Fin N × Fin N → ℝ) → ℝ) g - Lfun g| ≤
            Bad.indicator (fun _ ↦ B_occ) g := by
        intro g
        by_cases hg : g ∈ Bad
        · rw [Set.indicator_of_mem hg]
          have h1 : |A.indicator (1 : (Fin N × Fin N → ℝ) → ℝ) g| ≤ 1 := by
            by_cases hA : g ∈ A <;> simp [hA]
          have h2 : |Lfun g| ≤ ∏ j : Fin p, (2 : ℝ) ^ (m_occ j) := by
            dsimp only [Lfun]
            rw [Finset.abs_prod]
            exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
              abs_lagrangeDyadic_pow_neg_le (hm_le j) (occ N g j)
          linarith [abs_sub (A.indicator (1 : (Fin N × Fin N → ℝ) → ℝ) g) (Lfun g)]
        · rw [Set.indicator_of_notMem hg]
          have hup : upperCount (goeEdgeEig N g) a ≤ M := by
            simp only [Bad, Set.mem_ofPred_eq, not_le] at hg
            exact Nat.lt_succ_iff.mp hg
          have hocc_le : ∀ j : Fin p, occ N g j ≤ M := fun j ↦ by
            have hle : occ N g j ≤ upperCount (goeEdgeEig N g) a := by
              rw [upperCount_eq_card]
              exact Finset.card_le_card fun i hi ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact goeStepSet_subset_Ioi (hu j) hi
            exact hle.trans hup
          by_cases hA : g ∈ A
          · have heq : occ N g = m_occ := hA
            have hL1 : Lfun g = 1 := by
              dsimp only [Lfun]
              rw [heq]
              exact Finset.prod_eq_one fun j _ ↦ lagrangeDyadic_self (m_occ j) M
            simp [Set.indicator_of_mem hA, hL1]
          · have hne : occ N g ≠ m_occ := hA
            have hex : ∃ j : Fin p, occ N g j ≠ m_occ j := by
              by_contra hall; push Not at hall; exact hne (funext hall)
            obtain ⟨j₀, hj₀⟩ := hex
            have hL0 : Lfun g = 0 := Finset.prod_eq_zero (Finset.mem_univ j₀)
              (lagrangeDyadic_eq_zero_of_ne (hocc_le j₀) hj₀)
            simp [Set.indicator_of_notMem hA, hL0]
      have hsub_int : Integrable (fun g ↦ A.indicator (1 : (Fin N × Fin N → ℝ) → ℝ) g - Lfun g)
          (gaussianMatrixMeasure N) :=
        ((integrable_const (1 : ℝ)).indicator hA_meas).sub (hL_int N)
      have hbad_int : Integrable (Bad.indicator fun _ : Fin N × Fin N → ℝ ↦ B_occ)
          (gaussianMatrixMeasure N) :=
        (integrable_const B_occ).indicator hBad_meas
      have hsub_eq : P m - approx m =
          ∫ g, (A.indicator (1 : (Fin N × Fin N → ℝ) → ℝ) g - Lfun g)
            ∂(gaussianMatrixMeasure N) := by
        rw [hP_int]
        exact (integral_sub ((integrable_const (1 : ℝ)).indicator hA_meas) (hL_int N)).symm
      calc |P m - approx m|
          = |∫ g, (A.indicator (1 : (Fin N × Fin N → ℝ) → ℝ) g - Lfun g)
              ∂(gaussianMatrixMeasure N)| := congrArg abs hsub_eq
        _ ≤ ∫ g, |A.indicator (1 : (Fin N × Fin N → ℝ) → ℝ) g - Lfun g|
              ∂(gaussianMatrixMeasure N) := abs_integral_le_integral_abs
        _ ≤ ∫ g, Bad.indicator (fun _ ↦ B_occ) g ∂(gaussianMatrixMeasure N) :=
            integral_mono hsub_int.abs hbad_int hpw
        _ = B_occ * (gaussianMatrixMeasure N).real Bad := by
            rw [integral_indicator_const _ hBad_meas, smul_eq_mul, mul_comm]
        _ ≤ B_occ * (K / ((M + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (htight m hm (M + 1) (Nat.succ_pos M)) hB_pos.le
        _ < ε / 3 := htail_lt
    refine ⟨max M₀ N₁, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    have hd1 := hdiff_lt m₁ ((le_max_left M₀ N₁).trans hm₁)
    have hd2 := hdiff_lt m₂ ((le_max_left M₀ N₁).trans hm₂)
    have hda := hN₁ m₁ ((le_max_right M₀ N₁).trans hm₁) m₂ ((le_max_right M₀ N₁).trans hm₂)
    rw [Real.dist_eq] at hda ⊢
    have htri1 := abs_sub_le (P m₁) (approx m₁) (P m₂)
    have htri2 := abs_sub_le (approx m₁) (approx m₂) (P m₂)
    rw [abs_sub_comm (approx m₂) (P m₂)] at htri2
    linarith
  choose L_m hL_m using hconv_occ
  refine ⟨∑ m_occ ∈ validOcc, L_m m_occ, ?_⟩
  refine (tendsto_finsetSum validOcc fun m_occ _ ↦ hL_m m_occ).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop k] with m hm
  exact (hgap_sum m (by omega)).symm

end ProbabilityTheory
