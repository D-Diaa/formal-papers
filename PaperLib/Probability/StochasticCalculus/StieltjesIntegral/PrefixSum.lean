module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.Pathwise

/-!
# Deterministic Föllmer Prefix-Sum Equivalences and Bounded-Variation Integration by Parts

This module develops the deterministic real-analysis prefix-sum and bounded-variation calculus
for Föllmer's pathwise quadratic variation on compact intervals `[a, b]`:

1. **Prefix-sum equivalences**: forward convergence of both left-endpoint (`τ k i.castSucc ≤ t`)
   and right-endpoint (`τ k i.succ ≤ t`) quadratic prefix sums from
   `ProbabilityTheory.HasPathwiseQuadVarAlong`, together with full `↔` characterizations against
   continuous-test-function quadratic variation.
2. **Pathwise quadratic self-integration and bounded-variation integration by parts**: convergence
   of `leftItoSum X X (τ k)` to `(X b ^ 2 - X a ^ 2 - (V b - V a)) / 2`, vanishing of pathwise
   quadratic variation for continuous bounded-variation trajectories, and discrete integration by
   parts `leftItoSum Y A (τ k) + leftItoSum A Y (τ k) → Y b * A b - Y a * A a`.

## Main declarations

* `ProbabilityTheory.HasPathwiseQuadVarAlong.tendsto_prefix_sum_castSucc`,
  `ProbabilityTheory.HasPathwiseQuadVarAlong.tendsto_prefix_sum`,
  `ProbabilityTheory.hasPathwiseQuadVarAlong_of_tendsto_prefix_sum_castSucc`,
  `ProbabilityTheory.hasPathwiseQuadVarAlong_iff_tendsto_prefix_sum`,
  `ProbabilityTheory.hasPathwiseQuadVarAlong_iff_tendsto_prefix_sum_castSucc`,
  `ProbabilityTheory.HasPathwiseQuadVarAlong.tendsto_leftItoSum_self`.
* `ProbabilityTheory.hasPathwiseQuadVarAlong_const_zero_of_boundedVariationOn`,
  `ProbabilityTheory.tendsto_leftItoSum_add_leftItoSum_of_boundedVariationOn_right`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Deterministic Föllmer prefix-sum equivalences and bounded-variation calculus -/

section PrefixSumAndBoundedVariation

private def linearCutoff (c η s : ℝ) : ℝ := min 1 (max 0 ((c + η - s) / η))

private lemma continuous_linearCutoff (c η : ℝ) : Continuous (linearCutoff c η) :=
  continuous_const.min (continuous_const.max ((continuous_const.sub continuous_id).div_const η))

private lemma linearCutoff_nonneg (c η s : ℝ) : 0 ≤ linearCutoff c η s :=
  le_min zero_le_one (le_max_left 0 _)

private lemma linearCutoff_le_one (c η s : ℝ) : linearCutoff c η s ≤ 1 := min_le_left 1 _

private lemma linearCutoff_eq_one {c η s : ℝ} (hη : 0 < η) (hs : s ≤ c) :
    linearCutoff c η s = 1 :=
  min_eq_left (((le_div_iff₀ hη).mpr (by linarith)).trans (le_max_right 0 _))

private lemma linearCutoff_eq_zero {c η s : ℝ} (hη : 0 < η) (hs : c + η ≤ s) :
    linearCutoff c η s = 0 := by
  rw [linearCutoff, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le),
    min_eq_right zero_le_one]

private lemma integral_linearCutoff_bounds (V : StieltjesFunction ℝ) {a b c η : ℝ}
    (hac : a ≤ c) (hcb : c + η ≤ b) (hη : 0 < η) :
    V c - V a ≤ ∫ s in Ioc a b, linearCutoff c η s ∂V.measure ∧
      ∫ s in Ioc a b, linearCutoff c η s ∂V.measure ≤ V (c + η) - V a := by
  have : IsFiniteMeasure (V.measure.restrict (Ioc a b)) := ⟨by simp [StieltjesFunction.measure_Ioc]⟩
  have hcont : ContinuousOn (linearCutoff c η) (Icc a b) :=
    (continuous_linearCutoff c η).continuousOn
  have hint_cut : IntegrableOn (linearCutoff c η) (Ioc a b) V.measure :=
    (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint_ind (u : ℝ) : IntegrableOn ((Ioc a u).indicator (fun _ ↦ (1 : ℝ))) (Ioc a b)
      V.measure := (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have heval_ind {u : ℝ} (hau : a ≤ u) (hub : u ≤ b) :
      ∫ s in Ioc a b, (Ioc a u).indicator (fun _ ↦ (1 : ℝ)) s ∂V.measure = V u - V a := by
    have : IsFiniteMeasure (V.measure.restrict (Ioc a u)) :=
      ⟨by simp [StieltjesFunction.measure_Ioc]⟩
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hub), setIntegral_const, smul_eq_mul,
      mul_one, Measure.real, StieltjesFunction.measure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (V.mono hau))]
  refine ⟨?_, ?_⟩
  · rw [← heval_ind hac ((lt_add_of_pos_right c hη).le.trans hcb)]
    refine setIntegral_mono_on (hint_ind c) hint_cut measurableSet_Ioc fun s _ ↦ ?_
    by_cases hs : s ∈ Ioc a c
    · rw [indicator_of_mem hs, linearCutoff_eq_one hη hs.2]
    · rw [indicator_of_notMem hs]; exact linearCutoff_nonneg c η s
  · rw [← heval_ind (hac.trans (lt_add_of_pos_right c hη).le) hcb]
    refine setIntegral_mono_on hint_cut (hint_ind (c + η)) measurableSet_Ioc fun s hs ↦ ?_
    by_cases hs' : s ≤ c + η
    · have hmem : s ∈ Ioc a (c + η) := ⟨hs.1, hs'⟩
      rw [indicator_of_mem hmem]; exact linearCutoff_le_one c η s
    · have hnot : s ∉ Ioc a (c + η) := fun hc ↦ hs' hc.2
      rw [indicator_of_notMem hnot, linearCutoff_eq_zero hη (le_of_not_ge hs')]

private lemma tendsto_sum_prefix_castSucc_sub_succ {X : ℝ → ℝ} {a b : ℝ}
    (hX_cont : ContinuousOn X (Icc a b)) {κ : Type*} {l : Filter κ} {N : κ → ℕ}
    {τ : ∀ k, Fin (N k + 1) → ℝ} (hτ_mono : ∀ k, Monotone (τ k))
    (hτ_zero : ∀ k, τ k 0 = a) (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) (t : ℝ) :
    Tendsto (fun k ↦
      (∑ i : Fin (N k),
          if τ k i.castSucc ≤ t then (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0) -
        ∑ i : Fin (N k),
          if τ k i.succ ≤ t then (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0)
      l (𝓝 0) := by
  classical
  have hmem (k : κ) (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  have hstraddle (k : κ) :
      (∑ i : Fin (N k),
          if τ k i.castSucc ≤ t then (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0) -
        (∑ i : Fin (N k),
          if τ k i.succ ≤ t then (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0) =
      ∑ i : Fin (N k),
        if τ k i.castSucc ≤ t ∧ t < τ k i.succ then
          (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0 := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ ↦ ?_
    have hle : τ k i.castSucc ≤ τ k i.succ := hτ_mono k (Fin.castSucc_le_succ i)
    by_cases h1 : τ k i.succ ≤ t
    · simp [h1, hle.trans h1]
    · by_cases h2 : τ k i.castSucc ≤ t <;> simp [h1, h2, lt_of_not_ge h1]
  simp_rw [hstraddle]; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hX_cont)
    (Real.sqrt (ε / 2)) (Real.sqrt_pos.mpr (half_pos hε))
  filter_upwards [hδ.eventually (Iio_mem_nhds hη)] with k hk
  let S := univ.filter (fun i : Fin (N k) ↦ τ k i.castSucc ≤ t ∧ t < τ k i.succ)
  have hcard : (S.card : ℝ) ≤ 1 := by
    exact_mod_cast Finset.card_le_one.mpr fun i hi j hj ↦ by
      simp only [S, mem_filter] at hi hj; by_contra hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · linarith [hτ_mono k (Fin.succ_le_castSucc_iff.mpr hlt), hi.2.2, hj.2.1]
      · linarith [hτ_mono k (Fin.succ_le_castSucc_iff.mpr hgt), hj.2.2, hi.2.1]
  have hterm_le (i : Fin (N k)) : (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 ≤ ε / 2 := by
    have hdist : dist (τ k i.succ) (τ k i.castSucc) ≤ η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hτ_mono k (Fin.castSucc_le_succ i)))]
      exact (hmesh k i).trans (le_of_lt hk)
    have hX_le : |X (τ k i.succ) - X (τ k i.castSucc)| ≤ Real.sqrt (ε / 2) := by
      simpa [Real.dist_eq] using huc _ (hmem k i.succ) _ (hmem k i.castSucc) hdist
    exact (sq_abs _).symm.trans_le
      ((pow_le_pow_left₀ (abs_nonneg _) hX_le 2).trans_eq (Real.sq_sqrt (half_pos hε).le))
  have hnn : 0 ≤ ∑ i : Fin (N k), if τ k i.castSucc ≤ t ∧ t < τ k i.succ then
      (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0 :=
    sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hle_half : (∑ i : Fin (N k), if τ k i.castSucc ≤ t ∧ t < τ k i.succ then
      (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0) ≤ ε / 2 := by
    rw [← sum_filter]
    exact (sum_le_sum fun i _ ↦ hterm_le i).trans
      (by simpa using mul_le_mul_of_nonneg_right hcard (half_pos hε).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hle_half.trans_lt (half_lt_self hε)

/-- **Forward left-endpoint prefix-sum convergence from Föllmer pathwise quadratic variation**:
if `HasPathwiseQuadVarAlong X V a b l τ` holds, then for every `t ∈ [a, b]` the left-endpoint
thresholded quadratic sum `∑_{τ_{k,i} ≤ t} (X(τ_{k,i+1}) - X(τ_{k,i}))²` converges along `l` to
`V t - V a`. -/
theorem HasPathwiseQuadVarAlong.tendsto_prefix_sum_castSucc
    {X : ℝ → ℝ} {V : StieltjesFunction ℝ} {a b : ℝ} {κ : Type*} {l : Filter κ}
    {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hX : HasPathwiseQuadVarAlong X V a b l τ) {t : ℝ} (ht : t ∈ Icc a b) :
    Tendsto (fun k ↦ ∑ i : Fin (N k),
      if τ k i.castSucc ≤ t then (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0)
      l (𝓝 (V t - V a)) := by
  have hab : a ≤ b := ht.1.trans ht.2
  have htot := hX.tendsto_covariationSum_self hab
  obtain ⟨_, hV_cont, ⟨hτ_mono, hτ_zero, hτ_last⟩, _, hqv⟩ := hasPathwiseQuadVarAlong_iff.mp hX
  rcases eq_or_lt_of_le hab with hab_eq | hab_lt
  · have hta : t = a := le_antisymm (ht.2.trans_eq hab_eq.symm) ht.1
    rw [hta, sub_self]
    refine tendsto_const_nhds.congr fun k ↦ (sum_eq_zero fun i _ ↦ ?_).symm
    have hconst (j : Fin (N k + 1)) : τ k j = a :=
      le_antisymm ((hτ_last k ▸ hτ_mono k (Fin.le_last j)).trans_eq hab_eq.symm)
        (hτ_zero k ▸ hτ_mono k (Fin.zero_le j))
    simp [hconst i.succ, hconst i.castSucc]
  · rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ_V, hδ_V, hV_osc⟩ := Metric.continuousWithinAt_iff.mp (hV_cont t ht) (ε / 2)
      (half_pos hε)
    have hup : ∀ᶠ k in l, (∑ i : Fin (N k),
        if τ k i.castSucc ≤ t then (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0) <
          (V t - V a) + ε := by
      rcases eq_or_lt_of_le ht.2 with htb_eq | htb_lt
      · rw [htb_eq]
        have heq (k : κ) : (∑ i : Fin (N k),
            if τ k i.castSucc ≤ b then (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0) =
            covariationSum X X (τ k) := by
          rw [covariationSum_self]
          exact sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun hc ↦
            absurd (hτ_last k ▸ hτ_mono k (Fin.le_last i.castSucc)) hc
        simp_rw [heq]
        exact htot.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))
      · let η : ℝ := min (b - t) (δ_V / 2)
        have hη : 0 < η := lt_min (sub_pos.mpr htb_lt) (half_pos hδ_V)
        have htη_le : t + η ≤ b := by linarith [min_le_left (b - t) (δ_V / 2)]
        have hV_lt : V (t + η) - V t < ε / 2 := by
          have hd : dist (t + η) t < δ_V := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη]
            linarith [min_le_right (b - t) (δ_V / 2)]
          have hv := hV_osc ⟨ht.1.trans (lt_add_of_pos_right t hη).le, htη_le⟩ hd
          rw [Real.dist_eq] at hv; exact (abs_lt.mp hv).2
        have hint_le := (integral_linearCutoff_bounds V ht.1 htη_le hη).2
        have hlim := hqv (linearCutoff t η) (continuous_linearCutoff t η).continuousOn
        filter_upwards [hlim.eventually (Iio_mem_nhds
          (lt_add_of_pos_right (∫ s in Ioc a b, linearCutoff t η s ∂V.measure)
            (half_pos hε)))] with k hk
        have hdom : (∑ i : Fin (N k),
            if τ k i.castSucc ≤ t then (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0) ≤
            ∑ i : Fin (N k),
              linearCutoff t η (τ k i.castSucc) * (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 :=
          sum_le_sum fun i _ ↦ by
            by_cases hi : τ k i.castSucc ≤ t
            · rw [ite_eq_left hi, linearCutoff_eq_one hη hi, one_mul]
            · rw [ite_eq_right hi]; exact mul_nonneg (linearCutoff_nonneg t η _) (sq_nonneg _)
        linarith
    have hlo : ∀ᶠ k in l, (V t - V a) - ε < ∑ i : Fin (N k),
        if τ k i.castSucc ≤ t then (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0 := by
      rcases eq_or_lt_of_le ht.1 with hat_eq | hat_lt
      · refine .of_forall fun k ↦ ?_
        have hnn : 0 ≤ ∑ i : Fin (N k),
            if τ k i.castSucc ≤ t then (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0 :=
          sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        have hvt : (V t : ℝ) - V a = 0 := by rw [← hat_eq, sub_self]
        linarith
      · let η : ℝ := min (t - a) (δ_V / 2)
        have hη : 0 < η := lt_min (sub_pos.mpr hat_lt) (half_pos hδ_V)
        have haη_le : a ≤ t - η := by linarith [min_le_left (t - a) (δ_V / 2)]
        have hV_lt : V t - V (t - η) < ε / 2 := by
          have hd : dist (t - η) t < δ_V := by
            rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hη]
            linarith [min_le_right (t - a) (δ_V / 2)]
          have hv := hV_osc ⟨haη_le, (sub_lt_self t hη).le.trans ht.2⟩ hd
          rw [Real.dist_eq] at hv; linarith [(abs_lt.mp hv).1]
        have hint_ge := (integral_linearCutoff_bounds V haη_le
          (by linarith [ht.2] : (t - η) + η ≤ b) hη).1
        have hlim := hqv (linearCutoff (t - η) η)
          (continuous_linearCutoff (t - η) η).continuousOn
        filter_upwards [hlim.eventually (Ioi_mem_nhds
          (sub_lt_self (∫ s in Ioc a b, linearCutoff (t - η) η s ∂V.measure)
            (half_pos hε)))] with k hk
        have hdom : (∑ i : Fin (N k),
            linearCutoff (t - η) η (τ k i.castSucc) *
              (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2) ≤
            ∑ i : Fin (N k),
              if τ k i.castSucc ≤ t then (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0 :=
          sum_le_sum fun i _ ↦ by
            by_cases hi : τ k i.castSucc ≤ t
            · rw [ite_eq_left hi]
              simpa only [one_mul] using
                mul_le_mul_of_nonneg_right (linearCutoff_le_one (t - η) η _) (sq_nonneg _)
            · rw [ite_eq_right hi, linearCutoff_eq_zero hη (by linarith [lt_of_not_ge hi]),
                zero_mul]
        linarith
    filter_upwards [hlo, hup] with k hk_lo hk_up
    exact Real.dist_eq _ _ ▸ abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Forward right-endpoint prefix-sum convergence from Föllmer pathwise quadratic variation**:
if `HasPathwiseQuadVarAlong X V a b l τ` holds, then for every `t ∈ [a, b]` the right-endpoint
thresholded quadratic sum `∑_{τ_{k,i+1} ≤ t} (X(τ_{k,i+1}) - X(τ_{k,i}))²` converges along `l` to
`V t - V a`. -/
theorem HasPathwiseQuadVarAlong.tendsto_prefix_sum
    {X : ℝ → ℝ} {V : StieltjesFunction ℝ} {a b : ℝ} {κ : Type*} {l : Filter κ}
    {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hX : HasPathwiseQuadVarAlong X V a b l τ) {t : ℝ} (ht : t ∈ Icc a b) :
    Tendsto (fun k ↦ ∑ i : Fin (N k),
      if τ k i.succ ≤ t then (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0)
      l (𝓝 (V t - V a)) := by
  have hc := hX.tendsto_prefix_sum_castSucc ht
  obtain ⟨hX_cont, _, ⟨hτ_mono, hτ_zero, hτ_last⟩, ⟨δ, hmesh, hδ⟩, _⟩ :=
    hasPathwiseQuadVarAlong_iff.mp hX
  have hdiff := tendsto_sum_prefix_castSucc_sub_succ hX_cont hτ_mono hτ_zero hτ_last hmesh hδ t
  simpa only [sub_sub_cancel, sub_zero] using hc.sub hdiff

/-- Left-endpoint prefix-sum criterion for `HasPathwiseQuadVarAlong`: if `X` and `V` are continuous
on `[a, b]` (`a ≤ b`), `τ` is a vanishing-mesh family of monotone partitions of `[a, b]`, and for
every `t ∈ [a, b]` the left-endpoint prefix sum `∑_{τ_{k,i} ≤ t} (Δ_{k,i} X)²` converges along `l`
to `V t - V a`, then `HasPathwiseQuadVarAlong X V a b l τ` holds. -/
theorem hasPathwiseQuadVarAlong_of_tendsto_prefix_sum_castSucc
    {X : ℝ → ℝ} {V : StieltjesFunction ℝ} {a b : ℝ} (hab : a ≤ b)
    (hX_cont : ContinuousOn X (Icc a b)) (hV_cont : ContinuousOn V (Icc a b))
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0))
    (hprefix : ∀ t ∈ Icc a b,
      Tendsto (fun k ↦ ∑ i : Fin (N k),
        if τ k i.castSucc ≤ t then (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0)
        l (𝓝 (V t - V a))) :
    HasPathwiseQuadVarAlong X V a b l τ := by
  refine hasPathwiseQuadVarAlong_of_tendsto_prefix_sum hab hX_cont hV_cont
    hτ_mono hτ_zero hτ_last hmesh hδ fun t ht ↦ ?_
  have hdiff := tendsto_sum_prefix_castSucc_sub_succ hX_cont hτ_mono hτ_zero hτ_last hmesh hδ t
  simpa only [sub_sub_cancel, sub_zero] using (hprefix t ht).sub hdiff

/-- **Equivalence of continuous-test-function and right-endpoint prefix-sum quadratic variation**:
under continuity of `X, V` on `[a, b]` (`a ≤ b`) and vanishing mesh of monotone partitions `τ` of
`[a, b]`, `HasPathwiseQuadVarAlong X V a b l τ` holds if and only if for every `t ∈ [a, b]` the
prefix quadratic sum `∑_{τ_{k,i+1} ≤ t} (Δ_{k,i} X)²` converges along `l` to `V t - V a`. -/
theorem hasPathwiseQuadVarAlong_iff_tendsto_prefix_sum
    {X : ℝ → ℝ} {V : StieltjesFunction ℝ} {a b : ℝ} (hab : a ≤ b)
    (hX_cont : ContinuousOn X (Icc a b)) (hV_cont : ContinuousOn V (Icc a b))
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    HasPathwiseQuadVarAlong X V a b l τ ↔
      ∀ t ∈ Icc a b, Tendsto (fun k ↦ ∑ i : Fin (N k),
        if τ k i.succ ≤ t then (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0)
        l (𝓝 (V t - V a)) :=
  ⟨fun hX _ ht ↦ hX.tendsto_prefix_sum ht,
    hasPathwiseQuadVarAlong_of_tendsto_prefix_sum hab hX_cont hV_cont
      hτ_mono hτ_zero hτ_last hmesh hδ⟩

/-- **Equivalence of continuous-test-function and left-endpoint prefix-sum quadratic variation**:
under continuity of `X, V` on `[a, b]` (`a ≤ b`) and vanishing mesh of monotone partitions `τ` of
`[a, b]`, `HasPathwiseQuadVarAlong X V a b l τ` holds if and only if for every `t ∈ [a, b]` the
left-endpoint prefix quadratic sum `∑_{τ_{k,i} ≤ t} (Δ_{k,i} X)²` converges along `l` to
`V t - V a`. -/
theorem hasPathwiseQuadVarAlong_iff_tendsto_prefix_sum_castSucc
    {X : ℝ → ℝ} {V : StieltjesFunction ℝ} {a b : ℝ} (hab : a ≤ b)
    (hX_cont : ContinuousOn X (Icc a b)) (hV_cont : ContinuousOn V (Icc a b))
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    HasPathwiseQuadVarAlong X V a b l τ ↔
      ∀ t ∈ Icc a b, Tendsto (fun k ↦ ∑ i : Fin (N k),
        if τ k i.castSucc ≤ t then (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0)
        l (𝓝 (V t - V a)) :=
  ⟨fun hX _ ht ↦ hX.tendsto_prefix_sum_castSucc ht,
    hasPathwiseQuadVarAlong_of_tendsto_prefix_sum_castSucc hab hX_cont hV_cont
      hτ_mono hτ_zero hτ_last hmesh hδ⟩

/-- **Pathwise quadratic self-integration identity**: if `HasPathwiseQuadVarAlong X V a b l τ`
(`a ≤ b`), then `leftItoSum X X (τ k)` converges along `l` to
`(X b ^ 2 - X a ^ 2 - (V b - V a)) / 2`. -/
theorem HasPathwiseQuadVarAlong.tendsto_leftItoSum_self
    {X : ℝ → ℝ} {V : StieltjesFunction ℝ} {a b : ℝ} {κ : Type*} {l : Filter κ}
    {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hX : HasPathwiseQuadVarAlong X V a b l τ) (hab : a ≤ b) :
    Tendsto (fun k ↦ leftItoSum X X (τ k)) l (𝓝 ((X b ^ 2 - X a ^ 2 - (V b - V a)) / 2)) := by
  have htot := hX.tendsto_covariationSum_self hab
  obtain ⟨_, _, ⟨_, hτ_zero, hτ_last⟩, _, _⟩ := hasPathwiseQuadVarAlong_iff.mp hX
  refine ((tendsto_const_nhds.sub htot).div_const 2).congr fun k ↦ ?_
  rw [leftItoSum_self, hτ_last k, hτ_zero k]

/-- **Continuous bounded-variation trajectories have zero pathwise quadratic variation**: if `A` is
continuous and of bounded variation on `[a, b]` and `τ` is a vanishing-mesh monotone partition
family of `[a, b]`, then `HasPathwiseQuadVarAlong A (StieltjesFunction.const ℝ 0) a b l τ` holds. -/
theorem hasPathwiseQuadVarAlong_const_zero_of_boundedVariationOn
    {A : ℝ → ℝ} {a b : ℝ}
    (hA_cont : ContinuousOn A (Icc a b)) (hA_bv : BoundedVariationOn A (Icc a b))
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    HasPathwiseQuadVarAlong A (StieltjesFunction.const ℝ 0) a b l τ := by
  have hAA := tendsto_covariationSum_self_of_boundedVariationOn hA_cont hA_bv
    hτ_mono hτ_zero hτ_last hmesh hδ
  refine hasPathwiseQuadVarAlong_iff.mpr
    ⟨hA_cont, continuousOn_const, ⟨hτ_mono, hτ_zero, hτ_last⟩, ⟨δ, hmesh, hδ⟩, fun h hh ↦ ?_⟩
  rw [StieltjesFunction.measure_const, Measure.restrict_zero, integral_zero_measure]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) (by simpa using hAA.const_mul (max C 0))
  have hmem (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  rw [Real.norm_eq_abs, covariationSum_self, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg (A (τ k i.succ) - A (τ k i.castSucc)))]
  have hCi : |h (τ k i.castSucc)| ≤ C := by
    simpa [Real.norm_eq_abs] using hC _ (hmem i.castSucc)
  exact mul_le_mul_of_nonneg_right (hCi.trans (le_max_left _ _)) (sq_nonneg _)

/-- **Deterministic Föllmer integration by parts along partitions**: whenever `A` is continuous and
of bounded variation on `[a, b]`, `τ` is a vanishing-mesh monotone partition family of `[a, b]`,
and `covariationSum Y Y (τ k)` is eventually bounded along `l`, the sum of left Riemann–Itô sums
`leftItoSum Y A (τ k) + leftItoSum A Y (τ k)` converges along `l` to `Y b * A b - Y a * A a`. -/
theorem tendsto_leftItoSum_add_leftItoSum_of_boundedVariationOn_right
    {Y A : ℝ → ℝ} {a b : ℝ}
    (hA_cont : ContinuousOn A (Icc a b)) (hA_bv : BoundedVariationOn A (Icc a b))
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0))
    (hY_bdd : ∃ M : ℝ, ∀ᶠ k in l, covariationSum Y Y (τ k) ≤ M) :
    Tendsto (fun k ↦ leftItoSum Y A (τ k) + leftItoSum A Y (τ k))
      l (𝓝 (Y b * A b - Y a * A a)) := by
  have hcov := tendsto_covariationSum_of_boundedVariationOn_right hA_cont hA_bv
    hτ_mono hτ_zero hτ_last hmesh hδ hY_bdd
  have hlim : Tendsto (fun k ↦ (Y b * A b - Y a * A a) - covariationSum Y A (τ k))
      l (𝓝 (Y b * A b - Y a * A a)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := Y b * A b - Y a * A a)).sub hcov
  refine hlim.congr fun k ↦ ?_
  have hprod := mul_sub_mul_eq_leftItoSum_add_covariationSum Y A (τ k)
  rw [hτ_last k, hτ_zero k] at hprod
  linarith

end PrefixSumAndBoundedVariation

end ProbabilityTheory

end
