module

public import PaperLib.Probability.Control.Inventory.Newsvendor
public import PaperLib.Probability.Control.Inventory.SingleSupplier.Basic

/-!
# Single-Supplier Backlogged Inventory Optimality and Non-Degeneracy

This module develops exact steady-state evaluation, global policy optimality, monotonicity, and
non-degeneracy for the discrete-time single-supplier backlogged inventory model with nonnegative
integrable i.i.d. demand `μ` and lead time `l : ℕ`:

1. **Convolutional moments, support nonnegativity, and non-degeneracy**:
   `PaperLib.ProbabilityTheory.integrable_id_convolutionPower`,
   `PaperLib.ProbabilityTheory.integral_id_convolutionPower`,
   `PaperLib.ProbabilityTheory.convolutionPower_Iio_zero_eq_zero`, and
   `PaperLib.ProbabilityTheory.not_dirac_convolutionPower`.
2. **Exact evaluation of order-up-to policies**:
   `PaperLib.ProbabilityTheory.integrable_backloggedPeriodCost_orderUpToPolicy`,
   `PaperLib.ProbabilityTheory.integral_backloggedPeriodCost_orderUpToPolicy`,
   `PaperLib.ProbabilityTheory.backloggedAvgCostENNReal_orderUpToPolicy`, and
   `PaperLib.ProbabilityTheory.backloggedAvgCost_orderUpToPolicy`.
3. **Global backlogged optimality, monotonicity, and positivity**:
   `PaperLib.ProbabilityTheory.newsvendorOptCost_le_lintegral_backloggedPeriodCost`,
   `PaperLib.ProbabilityTheory.newsvendorOptCost_le_backloggedAvgCostENNReal`,
   `PaperLib.ProbabilityTheory.backloggedOptCostENNReal_eq`,
   `PaperLib.ProbabilityTheory.backloggedOptCost_eq_newsvendorOptCost`,
   `PaperLib.ProbabilityTheory.backloggedAvgCost_orderUpToPolicy_optLevel`,
   `PaperLib.ProbabilityTheory.backloggedOptCostENNReal_mono_left`,
   `PaperLib.ProbabilityTheory.backloggedOptCostENNReal_mono_right`,
   `PaperLib.ProbabilityTheory.backloggedOptCost_mono_left`,
   `PaperLib.ProbabilityTheory.backloggedOptCost_mono_right`,
   `PaperLib.ProbabilityTheory.backloggedOptCost_dirac`,
   `PaperLib.ProbabilityTheory.backloggedOptCost_pos_of_not_dirac`, and
   `PaperLib.ProbabilityTheory.backloggedOptCost_pos_iff_not_dirac`.
4. **Non-vacuity and degenerate witnesses**:
   `PaperLib.ProbabilityTheory.exists_backloggedOptCost_pos` on fair Bernoulli demand and
   `PaperLib.ProbabilityTheory.exists_backloggedOptCost_dirac_zero` on deterministic
   `Measure.dirac 1`.

## Main declarations

* `PaperLib.ProbabilityTheory.integrable_id_convolutionPower`,
  `PaperLib.ProbabilityTheory.integral_id_convolutionPower`,
  `PaperLib.ProbabilityTheory.convolutionPower_Iio_zero_eq_zero`,
  `PaperLib.ProbabilityTheory.not_dirac_convolutionPower`
* `PaperLib.ProbabilityTheory.integrable_backloggedPeriodCost_orderUpToPolicy`,
  `PaperLib.ProbabilityTheory.integral_backloggedPeriodCost_orderUpToPolicy`,
  `PaperLib.ProbabilityTheory.backloggedAvgCostENNReal_orderUpToPolicy`,
  `PaperLib.ProbabilityTheory.backloggedAvgCost_orderUpToPolicy`
* `PaperLib.ProbabilityTheory.newsvendorOptCost_le_lintegral_backloggedPeriodCost`,
  `PaperLib.ProbabilityTheory.newsvendorOptCost_le_backloggedAvgCostENNReal`,
  `PaperLib.ProbabilityTheory.backloggedOptCostENNReal_eq`,
  `PaperLib.ProbabilityTheory.backloggedOptCost_eq_newsvendorOptCost`,
  `PaperLib.ProbabilityTheory.backloggedAvgCost_orderUpToPolicy_optLevel`,
  `PaperLib.ProbabilityTheory.backloggedOptCostENNReal_mono_left`,
  `PaperLib.ProbabilityTheory.backloggedOptCostENNReal_mono_right`,
  `PaperLib.ProbabilityTheory.backloggedOptCost_mono_left`,
  `PaperLib.ProbabilityTheory.backloggedOptCost_mono_right`,
  `PaperLib.ProbabilityTheory.backloggedOptCost_dirac`,
  `PaperLib.ProbabilityTheory.backloggedOptCost_pos_of_not_dirac`,
  `PaperLib.ProbabilityTheory.backloggedOptCost_pos_iff_not_dirac`
* `PaperLib.ProbabilityTheory.exists_backloggedOptCost_pos`,
  `PaperLib.ProbabilityTheory.exists_backloggedOptCost_dirac_zero`
-/

public section

open Filter MeasureTheory _root_.ProbabilityTheory Set
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Convolutional Moments, Support Nonnegativity, and Non-Degeneracy -/

section ConvolutionProperties

private lemma ae_nonneg_iidDemandMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) :
    ∀ᵐ ω ∂iidDemandMeasure μ, ∀ t : ℕ, 0 ≤ ω t := by
  rw [ae_all_iff]
  intro t
  refine ae_of_ae_map (p := fun x : ℝ ↦ 0 ≤ x) (hasLaw_eval_iidDemandMeasure μ t).aemeasurable ?_
  rwa [(hasLaw_eval_iidDemandMeasure μ t).map_eq]

/-- Under a probability demand law `μ` with integrable identity, every convolution power
`μ.convolutionPower k` has integrable identity. -/
theorem integrable_id_convolutionPower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (k : ℕ) :
    Integrable id (μ.convolutionPower k) := by
  rw [← (hasLaw_demandWindowSum_convolutionPower μ 0 k).map_eq,
    integrable_map_measure aestronglyMeasurable_id (measurable_demandWindowSum 0 k).aemeasurable]
  exact integrable_demandWindowSum hμ 0 k

/-- Mean linearity for convolution powers: `∫ x, x ∂(μ.convolutionPower k) = k * ∫ x, x ∂μ`
under any probability measure `μ` on `ℝ` with integrable identity. -/
theorem integral_id_convolutionPower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (k : ℕ) :
    ∫ x, x ∂(μ.convolutionPower k) = (k : ℝ) * ∫ x, x ∂μ := by
  rw [← (hasLaw_demandWindowSum_convolutionPower μ 0 k).integral_eq]
  simp_rw [demandWindowSum_apply]
  rw [integral_finsetSum _ fun i _ ↦ integrable_eval_iidDemandMeasure hμ (0 + i)]
  have hterm : ∀ i ∈ Finset.range k,
      ∫ ω, ω (0 + i) ∂iidDemandMeasure μ = ∫ x, x ∂μ := fun i _ ↦
    (hasLaw_eval_iidDemandMeasure μ (0 + i)).integral_eq
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Every convolution power of an almost surely nonnegative probability law on `ℝ` puts zero
mass on `(-∞, 0)`. -/
theorem convolutionPower_Iio_zero_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (k : ℕ) :
    (μ.convolutionPower k) (Set.Iio 0) = 0 := by
  have hae : ∀ᵐ ω ∂iidDemandMeasure μ, 0 ≤ demandWindowSum ω 0 k := by
    filter_upwards [ae_nonneg_iidDemandMeasure hμ_nn] with ω hω
    rw [demandWindowSum_apply]
    exact Finset.sum_nonneg fun i _ ↦ hω (0 + i)
  have hmem : ∀ᵐ x ∂(μ.convolutionPower k), x ∈ Set.Ici (0 : ℝ) := by
    rw [← (hasLaw_demandWindowSum_convolutionPower μ 0 k).map_eq]
    exact (ae_map_iff (measurable_demandWindowSum 0 k).aemeasurable measurableSet_Ici).mpr hae
  simpa [Set.Iio] using ae_iff.mp hmem

/-- **Convolutional non-degeneracy**: if a probability measure `μ` on `ℝ` is not a Dirac mass,
then no positive convolution power `μ.convolutionPower k` (`1 ≤ k`) is a Dirac mass. -/
theorem not_dirac_convolutionPower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnd : ∀ c : ℝ, μ ≠ Measure.dirac c) {k : ℕ} (hk : 1 ≤ k) :
    ∀ c : ℝ, μ.convolutionPower k ≠ Measure.dirac c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  intro c hc
  rw [Measure.convolutionPower_succ] at hc
  have hnull : (μ.convolutionPower m ∗ μ) ({c}ᶜ) = 0 := by rw [hc]; simp
  rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton c).compl] at hnull
  have hae : ∀ᵐ p ∂((μ.convolutionPower m).prod μ), p.1 + p.2 = c := by
    rw [ae_iff]
    simpa [Set.preimage] using hnull
  obtain ⟨x₀, hx₀⟩ := (Measure.ae_ae_of_ae_prod hae).exists
  have hy : ∀ᵐ y ∂μ, y = c - x₀ := hx₀.mono fun y hy ↦ by linarith
  have hny : μ {y | y ≠ c - x₀} = 0 := ae_iff.mp hy
  refine hnd (c - x₀) ?_
  ext s hs
  by_cases hmem : c - x₀ ∈ s
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hmem, Pi.one_apply]
    have hcompl : μ sᶜ = 0 :=
      measure_mono_null (t := {y | y ≠ c - x₀}) (fun y hy' heq ↦ hy' (heq ▸ hmem)) hny
    rw [measure_of_measure_compl_eq_zero hcompl, measure_univ]
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hmem]
    exact measure_mono_null (t := {y | y ≠ c - x₀}) (fun y hys heq ↦ hmem (heq ▸ hys)) hny

end ConvolutionProperties

/-! ### 2. Exact Evaluation of Order-Up-To Policies -/

section OrderUpToEvaluation

private lemma backloggedPeriodCost_orderUpToPolicy_ae_of_ge {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (p h : ℝ) (l : ℕ)
    {S : ℝ} (hS : 0 ≤ S) {t : ℕ} (ht : l ≤ t) :
    (fun ω ↦ backloggedPeriodCost p h l (orderUpToPolicy S) ω t) =ᵐ[iidDemandMeasure μ]
      fun ω ↦ h * max (S - demandWindowSum ω (t - l) (l + 1)) 0 +
        p * max (demandWindowSum ω (t - l) (l + 1) - S) 0 := by
  filter_upwards [ae_nonneg_iidDemandMeasure hμ_nn] with ω hω
  let k : ℕ := t - l
  have hkt : k + l = t := Nat.sub_add_cancel ht
  have hav : backloggedAvailLevel l (orderUpToPolicy S) ω t = S - demandWindowSum ω k l := by
    rw [← hkt, backloggedAvailLevel_add_leadTime,
      backloggedInvPos_add_orderAt_orderUpToPolicy hS fun s _ ↦ hω s]
  have hwin : demandWindowSum ω k (l + 1) = demandWindowSum ω k l + ω t := by
    simp only [demandWindowSum_apply, Finset.sum_range_succ, hkt]
  have h1 : backloggedAvailLevel l (orderUpToPolicy S) ω t - ω t =
      S - demandWindowSum ω k (l + 1) := by
    rw [hav, hwin]; ring
  have h2 : ω t - backloggedAvailLevel l (orderUpToPolicy S) ω t =
      demandWindowSum ω k (l + 1) - S := by
    rw [hav, hwin]; ring
  rw [backloggedPeriodCost_def, h1, h2]

private lemma backloggedPeriodCost_orderUpToPolicy_ae_of_lt {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (p h : ℝ) (l : ℕ)
    (S : ℝ) {t : ℕ} (ht : t < l) :
    (fun ω ↦ backloggedPeriodCost p h l (orderUpToPolicy S) ω t) =ᵐ[iidDemandMeasure μ]
      fun ω ↦ p * demandWindowSum ω 0 (t + 1) := by
  filter_upwards [ae_nonneg_iidDemandMeasure hμ_nn] with ω hω
  have hav : backloggedAvailLevel l (orderUpToPolicy S) ω t = -∑ i ∈ Finset.range t, ω i := by
    rw [backloggedAvailLevel_eq_sum_sub_sum, show t + 1 - l = 0 by omega,
      Finset.range_zero, Finset.sum_empty, zero_sub]
  have hwin : demandWindowSum ω 0 (t + 1) = ∑ i ∈ Finset.range (t + 1), ω i := by
    simp [demandWindowSum_apply]
  have hpos : 0 ≤ demandWindowSum ω 0 (t + 1) := by
    rw [hwin]
    exact Finset.sum_nonneg fun i _ ↦ hω i
  have hdiff : backloggedAvailLevel l (orderUpToPolicy S) ω t - ω t =
      -demandWindowSum ω 0 (t + 1) := by
    rw [hav, hwin, Finset.sum_range_succ]
    ring
  have hsub : ω t - backloggedAvailLevel l (orderUpToPolicy S) ω t =
      demandWindowSum ω 0 (t + 1) := by
    linarith
  rw [backloggedPeriodCost_def, hdiff, hsub, max_eq_right (neg_nonpos.mpr hpos),
    max_eq_left hpos, mul_zero, zero_add]

/-- Integrability of the period-`t` backlogged cost under any nonnegative order-up-to policy
when demand is nonnegative and integrable. -/
theorem integrable_backloggedPeriodCost_orderUpToPolicy {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : Integrable id μ) (p h : ℝ) (l : ℕ)
    {S : ℝ} (hS : 0 ≤ S) (t : ℕ) :
    Integrable (fun ω ↦ backloggedPeriodCost p h l (orderUpToPolicy S) ω t)
      (iidDemandMeasure μ) := by
  rcases lt_or_ge t l with hlt | hle
  · refine ((integrable_demandWindowSum hμ 0 (t + 1)).const_mul p).congr ?_
    exact (backloggedPeriodCost_orderUpToPolicy_ae_of_lt hμ_nn p h l S hlt).symm
  · have hint_pow := integrable_id_convolutionPower hμ (l + 1)
    have hint_comp : Integrable
        (fun ω ↦ h * max (S - demandWindowSum ω (t - l) (l + 1)) 0 +
          p * max (demandWindowSum ω (t - l) (l + 1) - S) 0) (iidDemandMeasure μ) :=
      (hasLaw_demandWindowSum_convolutionPower μ (t - l) (l + 1)).integrable_comp
        (integrable_newsvendorIntegrand hint_pow p h S)
    exact hint_comp.congr (backloggedPeriodCost_orderUpToPolicy_ae_of_ge hμ_nn p h l hS hle).symm

/-- **Steady-state period-cost identity**: for any `t ≥ l`, the expected backlogged period-`t`
cost under `orderUpToPolicy S` (`0 ≤ S`) equals `newsvendorCost (μ.convolutionPower (l + 1)) p h S`.
-/
theorem integral_backloggedPeriodCost_orderUpToPolicy {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (p h : ℝ) (l : ℕ) {S : ℝ} (hS : 0 ≤ S) {t : ℕ} (ht : l ≤ t) :
    ∫ ω, backloggedPeriodCost p h l (orderUpToPolicy S) ω t ∂iidDemandMeasure μ =
      newsvendorCost (μ.convolutionPower (l + 1)) p h S := by
  rw [integral_congr_ae (backloggedPeriodCost_orderUpToPolicy_ae_of_ge hμ_nn p h l hS ht)]
  let f : ℝ → ℝ := fun x ↦ h * max (S - x) 0 + p * max (x - S) 0
  have hf_meas : AEStronglyMeasurable f (μ.convolutionPower (l + 1)) := by fun_prop
  rw [newsvendorCost_apply,
    ← (hasLaw_demandWindowSum_convolutionPower μ (t - l) (l + 1)).integral_comp hf_meas]
  rfl

private lemma tendsto_natCast_sub_div_self (m : ℕ) :
    Tendsto (fun T : ℕ ↦ ((T + 1 - m : ℕ) : ℝ) / (T : ℝ)) Filter.atTop (𝓝 1) := by
  have h1_div : Tendsto (fun T : ℕ ↦ ((1 : ℝ) - (m : ℝ)) / (T : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hadd : Tendsto (fun T : ℕ ↦ (1 : ℝ) + ((1 : ℝ) - (m : ℝ)) / (T : ℝ))
      Filter.atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h1_div
  refine hadd.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max m 1)] with T hT
  have hT0 : T ≠ 0 := by omega
  have hmT : m ≤ T + 1 := by omega
  have hTpos : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT0
  rw [Nat.cast_sub hmT, Nat.cast_add, Nat.cast_one]
  field_simp [hTpos]
  ring

private lemma limsup_Icc_div_eq_of_eventually_eq {a : ℕ → ℝ≥0∞} (l : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hfin : ∀ t < l, a t ≠ ⊤) (heq : ∀ t ≥ l, a t = ENNReal.ofReal C) :
    Filter.limsup (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T, a t) / (T : ℝ≥0∞)) Filter.atTop =
      ENNReal.ofReal C := by
  let m : ℕ := max l 1
  let K : ℝ≥0∞ := ∑ t ∈ Finset.Ico 1 m, a t
  have hK : K ≠ ⊤ := by
    refine ne_top_of_lt (ENNReal.sum_lt_top.mpr fun t ht ↦ ?_)
    have ht' := Finset.mem_Ico.mp ht
    exact (hfin t (by omega)).lt_top
  have hm1 : 1 ≤ m := le_max_right l 1
  have h_tendsto :
      Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T, a t) / (T : ℝ≥0∞)) Filter.atTop
        (𝓝 (ENNReal.ofReal C)) := by
    have h_real :
        Tendsto (fun T : ℕ ↦ (K.toReal + ((T + 1 - m : ℕ) : ℝ) * C) / (T : ℝ))
          Filter.atTop (𝓝 C) := by
      have hK_div : Tendsto (fun T : ℕ ↦ K.toReal / (T : ℝ)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h_comb := hK_div.add ((tendsto_natCast_sub_div_self m).mul_const C)
      simp only [zero_add, one_mul] at h_comb
      refine h_comb.congr' (Filter.eventually_atTop.2 ⟨1, fun T _ ↦ ?_⟩)
      ring
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_real).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop m] with T hT
    have hsum : ∑ t ∈ Finset.Icc 1 T, a t = K + ((T + 1 - m : ℕ) : ℝ≥0∞) * ENNReal.ofReal C := by
      rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
        ← Finset.sum_Ico_consecutive a hm1 (by omega : m ≤ T + 1)]
      congr 1
      have hcongr : ∑ t ∈ Finset.Ico m (T + 1), a t =
          ∑ _t ∈ Finset.Ico m (T + 1), ENNReal.ofReal C :=
        Finset.sum_congr rfl fun t ht ↦ heq t ((le_max_left l 1).trans (Finset.mem_Ico.mp ht).1)
      rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [Function.comp_def]
    rw [hsum, ENNReal.ofReal_div_of_pos hTpos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg (Nat.cast_nonneg _) hC),
      ENNReal.ofReal_toReal hK, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact h_tendsto.limsup_eq

/-- Exact extended-nonnegative long-run average cost of an order-up-to policy `orderUpToPolicy S`
(`0 ≤ S`) in the backlogged system. -/
theorem backloggedAvgCostENNReal_orderUpToPolicy {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : Integrable id μ) {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h)
    (l : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    backloggedAvgCostENNReal μ p h l (orderUpToPolicy S) =
      ENNReal.ofReal (newsvendorCost (μ.convolutionPower (l + 1)) p h S) := by
  rw [backloggedAvgCostENNReal_def]
  have h_eq_ofReal : ∀ t : ℕ,
      ∫⁻ ω, ENNReal.ofReal (backloggedPeriodCost p h l (orderUpToPolicy S) ω t)
          ∂iidDemandMeasure μ =
        ENNReal.ofReal (∫ ω, backloggedPeriodCost p h l (orderUpToPolicy S) ω t
          ∂iidDemandMeasure μ) := fun t ↦
    (ofReal_integral_eq_lintegral_ofReal
      (integrable_backloggedPeriodCost_orderUpToPolicy hμ_nn hμ p h l hS t)
      (Filter.Eventually.of_forall fun ω ↦
        backloggedPeriodCost_nonneg hp hh l (orderUpToPolicy S) ω t)).symm
  refine limsup_Icc_div_eq_of_eventually_eq l (newsvendorCost_nonneg _ hp hh S)
    (fun t _ ↦ by rw [h_eq_ofReal t]; exact ENNReal.ofReal_ne_top) (fun t ht ↦ ?_)
  rw [h_eq_ofReal t, integral_backloggedPeriodCost_orderUpToPolicy hμ_nn p h l hS ht]

/-- Exact real-valued long-run average cost of an order-up-to policy `orderUpToPolicy S`
(`0 ≤ S`) in the backlogged system. -/
theorem backloggedAvgCost_orderUpToPolicy {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : Integrable id μ) {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h)
    (l : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    backloggedAvgCost μ p h l (orderUpToPolicy S) =
      newsvendorCost (μ.convolutionPower (l + 1)) p h S := by
  rw [backloggedAvgCost_def,
    backloggedAvgCostENNReal_orderUpToPolicy hμ_nn hμ hp hh l hS,
    ENNReal.toReal_ofReal (newsvendorCost_nonneg _ hp hh S)]

end OrderUpToEvaluation

/-! ### 3. Global Optimality Lower Bound, Equivalence, Monotonicity, and Positivity -/

section BackloggedOptimality

private def invPosOrderPrefix (π : SingleSupplierPolicy) (k : ℕ) (u : Fin k → ℝ) : ℝ :=
  (∑ s : Fin k, π.order s.1 (fun i : Fin s.1 ↦ u ⟨i.1, i.2.trans_le s.2.le⟩)) -
    (∑ s : Fin k, u s) + π.order k u

private lemma measurable_invPosOrderPrefix {π : SingleSupplierPolicy}
    (hπ : IsAdmissibleSingleSupplierPolicy π) (k : ℕ) :
    Measurable (invPosOrderPrefix π k) :=
  ((Finset.measurable_sum Finset.univ fun (s : Fin k) _ ↦
    (hπ.measurable s.1).comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)).sub
    (Finset.measurable_sum Finset.univ fun (s : Fin k) _ ↦ measurable_pi_apply s)).add
    (hπ.measurable k)

private lemma invPosOrderPrefix_demandPrefix (π : SingleSupplierPolicy) (k : ℕ) (ω : ℕ → ℝ) :
    invPosOrderPrefix π k (demandPrefix k ω) = backloggedInvPos π ω k + π.orderAt k ω := by
  simp only [invPosOrderPrefix, backloggedInvPos_def, SingleSupplierPolicy.orderAt_apply]
  have hsum1 : ∑ s : Fin k, π.order s.1
      (fun i : Fin s.1 ↦ demandPrefix k ω ⟨i.1, i.2.trans_le s.2.le⟩) =
      ∑ s ∈ Finset.range k, π.order s (demandPrefix s ω) := by
    simp_rw [demandPrefix_def]
    exact Fin.sum_univ_eq_sum_range (fun s ↦ π.order s (fun i : Fin s ↦ ω i.1)) k
  have hsum2 : ∑ s : Fin k, demandPrefix k ω s = ∑ s ∈ Finset.range k, ω s := by
    simp_rw [demandPrefix_apply]
    exact Fin.sum_univ_eq_sum_range ω k
  rw [hsum1, hsum2]

private lemma backloggedPeriodCost_eq_prefix_window (p h : ℝ) (l : ℕ) (π : SingleSupplierPolicy)
    {t : ℕ} (ht : l ≤ t) (ω : ℕ → ℝ) :
    backloggedPeriodCost p h l π ω t =
      h * max (invPosOrderPrefix π (t - l) (demandPrefix (t - l) ω) -
        demandWindowSum ω (t - l) (l + 1)) 0 +
      p * max (demandWindowSum ω (t - l) (l + 1) -
        invPosOrderPrefix π (t - l) (demandPrefix (t - l) ω)) 0 := by
  let k : ℕ := t - l
  have hkt : k + l = t := Nat.sub_add_cancel ht
  have hav : backloggedAvailLevel l π ω t =
      invPosOrderPrefix π k (demandPrefix k ω) - demandWindowSum ω k l := by
    rw [← hkt, backloggedAvailLevel_add_leadTime, invPosOrderPrefix_demandPrefix]
  have hwin : demandWindowSum ω k (l + 1) = demandWindowSum ω k l + ω t := by
    simp only [demandWindowSum_apply, Finset.sum_range_succ, hkt]
  have h1 : backloggedAvailLevel l π ω t - ω t =
      invPosOrderPrefix π k (demandPrefix k ω) - demandWindowSum ω k (l + 1) := by
    rw [hav, hwin]; ring
  have h2 : ω t - backloggedAvailLevel l π ω t =
      demandWindowSum ω k (l + 1) - invPosOrderPrefix π k (demandPrefix k ω) := by
    rw [hav, hwin]; ring
  rw [backloggedPeriodCost_def, h1, h2]

/-- **Pathwise period lower bound without order integrability**: for any admissible policy `π` and
`t ≥ l`, the `ENNReal` expected backlogged period-`t` cost is at least
`ENNReal.ofReal (newsvendorOptCost (μ.convolutionPower (l + 1)) p h)`. -/
theorem newsvendorOptCost_le_lintegral_backloggedPeriodCost {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {p h : ℝ} (hp : 0 < p) (hh : 0 < h)
    (l : ℕ) {π : SingleSupplierPolicy} (hπ : IsAdmissibleSingleSupplierPolicy π)
    {t : ℕ} (ht : l ≤ t) :
    ENNReal.ofReal (newsvendorOptCost (μ.convolutionPower (l + 1)) p h) ≤
      ∫⁻ ω, ENNReal.ofReal (backloggedPeriodCost p h l π ω t) ∂iidDemandMeasure μ := by
  let k : ℕ := t - l
  let g : (Fin k → ℝ) → ℝ := invPosOrderPrefix π k
  have hg_meas : Measurable g := measurable_invPosOrderPrefix hπ k
  let F : (Fin k → ℝ) × ℝ → ℝ := fun q ↦ h * max (g q.1 - q.2) 0 + p * max (q.2 - g q.1) 0
  have hF_meas : Measurable F :=
    (measurable_const.mul ((hg_meas.comp measurable_fst |>.sub measurable_snd).max
      measurable_const)).add
      (measurable_const.mul ((measurable_snd.sub (hg_meas.comp measurable_fst)).max
        measurable_const))
  let U : (ℕ → ℝ) → Fin k → ℝ := demandPrefix k
  let W : (ℕ → ℝ) → ℝ := fun ω ↦ demandWindowSum ω k (l + 1)
  have hU_meas : Measurable U := measurable_demandPrefix k
  have hW_meas : Measurable W := measurable_demandWindowSum k (l + 1)
  have hprod_law : (iidDemandMeasure μ).map (fun ω ↦ (U ω, W ω)) =
      ((iidDemandMeasure μ).map U).prod (μ.convolutionPower (l + 1)) := by
    rw [(indepFun_demandPrefix_demandWindowSum μ k (l + 1)).map_prod_eq_prod_map_map
      hU_meas.aemeasurable hW_meas.aemeasurable,
      (hasLaw_demandWindowSum_convolutionPower μ k (l + 1)).map_eq]
  have hU_prob : IsProbabilityMeasure ((iidDemandMeasure μ).map U) :=
    ⟨by rw [Measure.map_apply hU_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hint_pow : Integrable id (μ.convolutionPower (l + 1)) :=
    integrable_id_convolutionPower hμ (l + 1)
  calc ENNReal.ofReal (newsvendorOptCost (μ.convolutionPower (l + 1)) p h)
      = ∫⁻ _u, ENNReal.ofReal (newsvendorOptCost (μ.convolutionPower (l + 1)) p h)
          ∂((iidDemandMeasure μ).map U) := by simp
    _ ≤ ∫⁻ u, ∫⁻ x, ENNReal.ofReal (F (u, x)) ∂(μ.convolutionPower (l + 1))
          ∂((iidDemandMeasure μ).map U) := by
        refine lintegral_mono fun u ↦ ?_
        have hle := newsvendorOptCost_le hint_pow hp hh (g u)
        have hnn : 0 ≤ᵐ[μ.convolutionPower (l + 1)] fun x ↦ F (u, x) :=
          Filter.Eventually.of_forall fun x ↦
            add_nonneg (mul_nonneg hh.le (le_max_right _ _)) (mul_nonneg hp.le (le_max_right _ _))
        have hint_u : Integrable (fun x ↦ F (u, x)) (μ.convolutionPower (l + 1)) :=
          integrable_newsvendorIntegrand hint_pow p h (g u)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_u hnn]
        exact ENNReal.ofReal_le_ofReal (hle.trans_eq (newsvendorCost_apply _ _ _ _))
    _ = ∫⁻ q, ENNReal.ofReal (F q)
          ∂(((iidDemandMeasure μ).map U).prod (μ.convolutionPower (l + 1))) :=
        (lintegral_prod _ (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable).symm
    _ = ∫⁻ ω, ENNReal.ofReal (F (U ω, W ω)) ∂iidDemandMeasure μ := by
        rw [← hprod_law, lintegral_map (f := fun q ↦ ENNReal.ofReal (F q))
          (ENNReal.measurable_ofReal.comp hF_meas) (hU_meas.prodMk hW_meas)]
    _ = ∫⁻ ω, ENNReal.ofReal (backloggedPeriodCost p h l π ω t) ∂iidDemandMeasure μ :=
        lintegral_congr fun ω ↦
          congrArg ENNReal.ofReal (backloggedPeriodCost_eq_prefix_window p h l π ht ω).symm

private lemma le_limsup_Icc_div_of_eventually_ge {a : ℕ → ℝ≥0∞} (l : ℕ) {C : ℝ}
    (hle : ∀ t ≥ l, ENNReal.ofReal C ≤ a t) :
    ENNReal.ofReal C ≤
      Filter.limsup (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T, a t) / (T : ℝ≥0∞)) Filter.atTop := by
  let m : ℕ := max l 1
  have hm1 : 1 ≤ m := le_max_right l 1
  have h_tendsto :
      Tendsto (fun T : ℕ ↦ ENNReal.ofReal (((T + 1 - m : ℕ) : ℝ) * C / (T : ℝ)))
        Filter.atTop (𝓝 (ENNReal.ofReal C)) := by
    have h_real :
        Tendsto (fun T : ℕ ↦ ((T + 1 - m : ℕ) : ℝ) * C / (T : ℝ)) Filter.atTop (𝓝 C) := by
      have h_comb := (tendsto_natCast_sub_div_self m).mul_const C
      simp only [one_mul] at h_comb
      refine h_comb.congr' (Filter.eventually_atTop.2 ⟨1, fun T _ ↦ ?_⟩)
      ring
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_real
  refine h_tendsto.liminf_eq.symm.le.trans
    ((Filter.liminf_le_liminf ?_).trans Filter.liminf_le_limsup)
  filter_upwards [Filter.eventually_ge_atTop m] with T hT
  have hsum : ((T + 1 - m : ℕ) : ℝ≥0∞) * ENNReal.ofReal C ≤ ∑ t ∈ Finset.Icc 1 T, a t := by
    rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
      ← Finset.sum_Ico_consecutive a hm1 (by omega : m ≤ T + 1)]
    refine le_add_of_nonneg_of_le bot_le ?_
    calc ((T + 1 - m : ℕ) : ℝ≥0∞) * ENNReal.ofReal C
        = ∑ _t ∈ Finset.Ico m (T + 1), ENNReal.ofReal C := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.Ico m (T + 1), a t :=
          Finset.sum_le_sum fun t ht ↦ hle t ((le_max_left l 1).trans (Finset.mem_Ico.mp ht).1)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_lhs : ENNReal.ofReal (((T + 1 - m : ℕ) : ℝ) * C / (T : ℝ)) ≤
      (((T + 1 - m : ℕ) : ℝ≥0∞) * ENNReal.ofReal C) / (T : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos hTpos, ENNReal.ofReal_natCast]
    exact ENNReal.div_le_div_right (by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]) _
  exact h_lhs.trans (ENNReal.div_le_div_right hsum _)

/-- **Long-run average lower bound**: every admissible policy `π` incurs extended-nonnegative
long-run average backlogged cost at least `ENNReal.ofReal (newsvendorOptCost (μ.convolutionPower
(l + 1)) p h)`. -/
theorem newsvendorOptCost_le_backloggedAvgCostENNReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p h : ℝ} (hp : 0 < p) (hh : 0 < h) (l : ℕ)
    {π : SingleSupplierPolicy} (hπ : IsAdmissibleSingleSupplierPolicy π) :
    ENNReal.ofReal (newsvendorOptCost (μ.convolutionPower (l + 1)) p h) ≤
      backloggedAvgCostENNReal μ p h l π := by
  rw [backloggedAvgCostENNReal_def]
  exact le_limsup_Icc_div_of_eventually_ge l fun t ht ↦
    newsvendorOptCost_le_lintegral_backloggedPeriodCost hμ hp hh l hπ ht

/-- Exact `ℝ≥0∞` backlogged optimality: under nonnegative integrable demand and `0 < p`, `0 < h`,
`backloggedOptCostENNReal μ p h l = ENNReal.ofReal (newsvendorOptCost (μ.convolutionPower (l + 1))
p h)`. -/
theorem backloggedOptCostENNReal_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : Integrable id μ) {p h : ℝ} (hp : 0 < p) (hh : 0 < h)
    (l : ℕ) :
    backloggedOptCostENNReal μ p h l =
      ENNReal.ofReal (newsvendorOptCost (μ.convolutionPower (l + 1)) p h) := by
  refine le_antisymm ?_ ?_
  · let S : ℝ := newsvendorOptLevel (μ.convolutionPower (l + 1)) p h
    have hS : 0 ≤ S :=
      newsvendorOptLevel_nonneg (convolutionPower_Iio_zero_eq_zero hμ_nn (l + 1)) hp hh
    exact (backloggedOptCostENNReal_le μ p h l
      (isAdmissibleSingleSupplierPolicy_orderUpToPolicy S)).trans_eq
      ((backloggedAvgCostENNReal_orderUpToPolicy hμ_nn hμ hp.le hh.le l hS).trans
        (congrArg ENNReal.ofReal (newsvendorOptCost_def _ _ _).symm))
  · rw [backloggedOptCostENNReal_def]
    exact le_iInf fun ⟨π, hπ⟩ ↦ newsvendorOptCost_le_backloggedAvgCostENNReal hμ hp hh l hπ

/-- **Backlogged optimality theorem**: under nonnegative integrable demand and `0 < p`, `0 < h`,
the optimal long-run average backlogged cost equals the newsvendor optimal cost of the
`(l + 1)`-fold lead-time-plus-one demand convolution. -/
theorem backloggedOptCost_eq_newsvendorOptCost {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : Integrable id μ) {p h : ℝ} (hp : 0 < p) (hh : 0 < h)
    (l : ℕ) :
    backloggedOptCost μ p h l = newsvendorOptCost (μ.convolutionPower (l + 1)) p h := by
  rw [backloggedOptCost_def, backloggedOptCostENNReal_eq hμ_nn hμ hp hh l,
    ENNReal.toReal_ofReal (newsvendorOptCost_nonneg _ hp.le hh.le)]

/-- The order-up-to policy at the critical-fractile quantile
`newsvendorOptLevel (μ.convolutionPower (l + 1)) p h` attains the global backlogged optimum
`backloggedOptCost μ p h l`. -/
theorem backloggedAvgCost_orderUpToPolicy_optLevel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : Integrable id μ) {p h : ℝ} (hp : 0 < p) (hh : 0 < h)
    (l : ℕ) :
    backloggedAvgCost μ p h l
        (orderUpToPolicy (newsvendorOptLevel (μ.convolutionPower (l + 1)) p h)) =
      backloggedOptCost μ p h l := by
  have hS : 0 ≤ newsvendorOptLevel (μ.convolutionPower (l + 1)) p h :=
    newsvendorOptLevel_nonneg (convolutionPower_Iio_zero_eq_zero hμ_nn (l + 1)) hp hh
  rw [backloggedAvgCost_orderUpToPolicy hμ_nn hμ hp.le hh.le l hS,
    backloggedOptCost_eq_newsvendorOptCost hμ_nn hμ hp hh l, newsvendorOptCost_def]

private lemma backloggedOptCostENNReal_mono_of_period {μ : Measure ℝ} {p₁ p₂ h₁ h₂ : ℝ}
    {l : ℕ}
    (hpt : ∀ π ω t, backloggedPeriodCost p₁ h₁ l π ω t ≤ backloggedPeriodCost p₂ h₂ l π ω t) :
    backloggedOptCostENNReal μ p₁ h₁ l ≤ backloggedOptCostENNReal μ p₂ h₂ l := by
  simp only [backloggedOptCostENNReal_def]
  refine iInf_mono fun ⟨π, _⟩ ↦ ?_
  simp only [backloggedAvgCostENNReal_def]
  exact Filter.limsup_le_limsup (Filter.Eventually.of_forall fun T ↦
    ENNReal.div_le_div_right (Finset.sum_le_sum fun t _ ↦ lintegral_mono fun ω ↦
      ENNReal.ofReal_le_ofReal (hpt π ω t)) _)

/-- Monotonicity of `backloggedOptCostENNReal` in the shortage penalty `p`. -/
theorem backloggedOptCostENNReal_mono_left {μ : Measure ℝ} {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂)
    (h : ℝ) (l : ℕ) :
    backloggedOptCostENNReal μ p₁ h l ≤ backloggedOptCostENNReal μ p₂ h l :=
  backloggedOptCostENNReal_mono_of_period fun π ω t ↦ by
    simp only [backloggedPeriodCost_def]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hp (le_max_right _ _)) _

/-- Monotonicity of `backloggedOptCostENNReal` in the holding cost `h`. -/
theorem backloggedOptCostENNReal_mono_right {μ : Measure ℝ} (p : ℝ) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂)
    (l : ℕ) :
    backloggedOptCostENNReal μ p h₁ l ≤ backloggedOptCostENNReal μ p h₂ l :=
  backloggedOptCostENNReal_mono_of_period fun π ω t ↦ by
    simp only [backloggedPeriodCost_def]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hh (le_max_right _ _)) _

/-- Monotonicity of `backloggedOptCost` in the shortage penalty `p` under nonnegative integrable
demand. -/
theorem backloggedOptCost_mono_left {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : Integrable id μ) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂)
    (h : ℝ) (l : ℕ) :
    backloggedOptCost μ p₁ h l ≤ backloggedOptCost μ p₂ h l := by
  rw [backloggedOptCost_def, backloggedOptCost_def]
  exact ENNReal.toReal_mono (backloggedOptCostENNReal_ne_top hμ_nn hμ p₂ h l)
    (backloggedOptCostENNReal_mono_left hp h l)

/-- Monotonicity of `backloggedOptCost` in the holding cost `h` under nonnegative integrable
demand. -/
theorem backloggedOptCost_mono_right {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : Integrable id μ) (p : ℝ) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂)
    (l : ℕ) :
    backloggedOptCost μ p h₁ l ≤ backloggedOptCost μ p h₂ l := by
  rw [backloggedOptCost_def, backloggedOptCost_def]
  exact ENNReal.toReal_mono (backloggedOptCostENNReal_ne_top hμ_nn hμ p h₂ l)
    (backloggedOptCostENNReal_mono_right p hh l)

/-- Deterministic nonnegative demand `Measure.dirac c` (`0 ≤ c`) incurs zero optimal backlogged
average cost for every lead time `l` when `0 < p` and `0 < h`. -/
theorem backloggedOptCost_dirac {c p h : ℝ} (hc : 0 ≤ c) (hp : 0 < p) (hh : 0 < h) (l : ℕ) :
    backloggedOptCost (Measure.dirac c) p h l = 0 := by
  have hnn : ∀ᵐ x ∂Measure.dirac c, 0 ≤ x := (ae_dirac_iff measurableSet_Ici).mpr hc
  have hint : Integrable id (Measure.dirac c) := integrable_dirac (by simp)
  rw [backloggedOptCost_eq_newsvendorOptCost hnn hint hp hh l,
    Measure.convolutionPower_dirac, newsvendorOptCost_dirac _ hp hh]

/-- **Positivity under non-degenerate demand**: if a nonnegative integrable probability law `μ` is
not a Dirac mass and `0 < p`, `0 < h`, then `0 < backloggedOptCost μ p h l` for every `l : ℕ`. -/
theorem backloggedOptCost_pos_of_not_dirac {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : Integrable id μ) {p h : ℝ} (hp : 0 < p) (hh : 0 < h)
    (l : ℕ) (hnd : ∀ c : ℝ, μ ≠ Measure.dirac c) :
    0 < backloggedOptCost μ p h l := by
  rw [backloggedOptCost_eq_newsvendorOptCost hμ_nn hμ hp hh l]
  exact newsvendorOptCost_pos_of_not_dirac (integrable_id_convolutionPower hμ (l + 1)) hp hh
    (not_dirac_convolutionPower hnd (Nat.succ_pos l))

/-- Characterization of strictly positive optimal backlogged cost: for nonnegative integrable
probability demand `μ` and `0 < p`, `0 < h`, `0 < backloggedOptCost μ p h l` if and only if `μ`
is not a Dirac mass. -/
theorem backloggedOptCost_pos_iff_not_dirac {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : Integrable id μ) {p h : ℝ} (hp : 0 < p) (hh : 0 < h)
    (l : ℕ) :
    0 < backloggedOptCost μ p h l ↔ ∀ c : ℝ, μ ≠ Measure.dirac c := by
  rw [backloggedOptCost_eq_newsvendorOptCost hμ_nn hμ hp hh l,
    newsvendorOptCost_pos_iff_not_dirac (integrable_id_convolutionPower hμ (l + 1)) hp hh]
  refine ⟨fun hnd_pow c hc ↦ ?_, fun hnd ↦ not_dirac_convolutionPower hnd (Nat.succ_pos l)⟩
  subst hc
  exact hnd_pow ((l + 1) • c) (Measure.convolutionPower_dirac c (l + 1))

end BackloggedOptimality

/-! ### 4. Non-Vacuity and Degenerate Witnesses -/

section Witnesses

/-- Non-vacuity witness: the fair Bernoulli demand law `(1 / 2) • dirac 0 + (1 / 2) • dirac 1`
with `p = h = 1` has strictly positive optimal backlogged average cost for every lead time `l`. -/
theorem exists_backloggedOptCost_pos (l : ℕ) :
    ∃ (μ : Measure ℝ) (p h : ℝ), IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 ≤ x) ∧
      Integrable id μ ∧ 0 < p ∧ 0 < h ∧ 0 < backloggedOptCost μ p h l := by
  let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hnn : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]
    simp [μ]
  have hint : Integrable id μ :=
    ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  refine ⟨μ, 1, 1, hprob, hnn, hint, zero_lt_one, zero_lt_one, ?_⟩
  refine backloggedOptCost_pos_of_not_dirac hnn hint zero_lt_one zero_lt_one l fun c hc ↦ ?_
  by_cases hc0 : c = 0
  · subst hc0
    have h1 := congrArg (fun ν : Measure ℝ ↦ ν {(1 : ℝ)}) hc
    simp [μ] at h1
  · have h0 := congrArg (fun ν : Measure ℝ ↦ ν {(0 : ℝ)}) hc
    simp [μ, Ne.symm hc0] at h0

/-- Degenerate deterministic witness: unit demand `Measure.dirac 1` with `p = h = 1` achieves
optimal backlogged average cost `0` for every lead time `l`. -/
theorem exists_backloggedOptCost_dirac_zero (l : ℕ) :
    ∃ (μ : Measure ℝ) (p h : ℝ), IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 ≤ x) ∧
      Integrable id μ ∧ 0 < p ∧ 0 < h ∧ backloggedOptCost μ p h l = 0 :=
  ⟨Measure.dirac 1, 1, 1, inferInstance, (ae_dirac_iff measurableSet_Ici).mpr zero_le_one,
    integrable_dirac (by simp), zero_lt_one, zero_lt_one,
    backloggedOptCost_dirac zero_le_one zero_lt_one zero_lt_one l⟩

end Witnesses

end PaperLib.ProbabilityTheory
