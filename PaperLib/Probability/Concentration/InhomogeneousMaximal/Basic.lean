module

public import PaperLib.Probability.Concentration.SubGamma

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Inhomogeneous Sub-Gaussian Maximal Inequalities

Maximal inequalities for countable (and arbitrary-subset) families of possibly dependent,
non-identically distributed sub-Gaussian random variables on probability spaces, without any a
priori `BddAbove` assumption on sample paths:

1. **Sub-Gaussian maximal constant and series bounds**: `ProbabilityTheory.inhomSubgaussianConst`
   (`2 + 3 / (8 * Real.log 2) < 4`), integral-test comparison for `(i + 2) ^ (-u ^ 2 / 2)`,
   monotone finite-truncation `ℝ≥0∞` layer-cake envelope
   (`lintegral_iSup_ofReal_le_of_tail_envelope`), and unconditional `ℝ≥0∞`-to-Bochner supremum
   bridge (`integrable_and_integral_iSup_posPart_le_of_lintegral_le`).
2. **Sub-Gaussian inhomogeneous maximal inequalities**: `ℝ≥0∞`, integrability, and Bochner
   expectation bounds for `⨆ i ∈ I, max (Y i ω) 0` and `⨆ i ∈ I, |Y i ω|` under guarded
   sub-Gaussian tails, positive `σ : ℕ → ℝ` tails, `Set.univ` specializations, and
   `ProbabilityTheory.HasSubgaussianMGF` (handling `v i = 0` via
   `PaperLib.Probability.Concentration.SubGamma`).

## Main declarations

* `ProbabilityTheory.inhomSubgaussianConst`, `ProbabilityTheory.inhomSubgaussianConst_def`,
  `ProbabilityTheory.inhomSubgaussianConst_pos`, `ProbabilityTheory.inhomSubgaussianConst_lt_four`
* `ProbabilityTheory.lintegral_iSup_ofReal_eq_zero_of_ae_le_zero`,
  `ProbabilityTheory.lintegral_iSup_ofReal_le_of_tail_envelope`,
  `ProbabilityTheory.integrable_and_integral_iSup_posPart_le_of_lintegral_le`,
  `ProbabilityTheory.lintegral_iSup_abs_ofReal_le_add`,
  `ProbabilityTheory.HasSubgaussianMGF.measureReal_ge_le_guarded`
* `ProbabilityTheory.lintegral_iSup_ofReal_le_inhomSubgaussianConst_of_tail`,
  `ProbabilityTheory.lintegral_iSup_ofReal_le_inhomSubgaussianConst_of_tail_univ`,
  `ProbabilityTheory.integrable_iSup_posPart_of_tail`,
  `ProbabilityTheory.integrable_iSup_posPart_of_tail_univ`,
  `ProbabilityTheory.integral_iSup_posPart_le_inhomSubgaussianConst_of_tail`,
  `ProbabilityTheory.integral_iSup_posPart_le_inhomSubgaussianConst_of_tail_univ`,
  `ProbabilityTheory.integral_iSup_posPart_le_four_mul_sqrt_of_tail`,
  `ProbabilityTheory.integral_iSup_posPart_le_four_mul_sqrt_of_tail_univ`,
  `ProbabilityTheory.integral_iSup_posPart_le_four_mul_sqrt_of_pos`,
  `ProbabilityTheory.integral_iSup_posPart_le_four_mul_sqrt_of_pos_univ`
* `ProbabilityTheory.integrable_iSup_posPart_of_hasSubgaussianMGF`,
  `ProbabilityTheory.integrable_iSup_posPart_of_hasSubgaussianMGF_univ`,
  `ProbabilityTheory.integral_iSup_posPart_le_inhomSubgaussianConst_of_hasSubgaussianMGF`,
  `ProbabilityTheory.integral_iSup_posPart_le_inhomSubgaussianConst_of_hasSubgaussianMGF_univ`,
  `ProbabilityTheory.integral_iSup_posPart_le_four_mul_sqrt_of_hasSubgaussianMGF`,
  `ProbabilityTheory.integral_iSup_posPart_le_four_mul_sqrt_of_hasSubgaussianMGF_univ`,
  `ProbabilityTheory.integrable_iSup_abs_of_tail`,
  `ProbabilityTheory.integrable_iSup_abs_of_tail_univ`,
  `ProbabilityTheory.integral_iSup_abs_le_two_mul_inhomSubgaussianConst_of_tail`,
  `ProbabilityTheory.integral_iSup_abs_le_two_mul_inhomSubgaussianConst_of_tail_univ`,
  `ProbabilityTheory.integrable_iSup_abs_of_hasSubgaussianMGF`,
  `ProbabilityTheory.integrable_iSup_abs_of_hasSubgaussianMGF_univ`,
  `ProbabilityTheory.integral_iSup_abs_le_two_mul_inhomSubgaussianConst_of_hasSubgaussianMGF`,
  `ProbabilityTheory.integral_iSup_abs_le_two_mul_inhomSubgaussianConst_of_hasSubgaussianMGF_univ`
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Constants, series bounds, and layer-cake supremum bridges -/

/-- Explicit constant `2 + 3 / (8 * log 2) < 4` in the inhomogeneous sub-Gaussian maximal
inequality. -/
noncomputable def inhomSubgaussianConst : ℝ := 2 + 3 / (8 * Real.log 2)

/-- Definitional unfolding of `inhomSubgaussianConst`. -/
lemma inhomSubgaussianConst_def :
    inhomSubgaussianConst = 2 + 3 / (8 * Real.log 2) := by rfl

/-- Positivity of `inhomSubgaussianConst`. -/
lemma inhomSubgaussianConst_pos : 0 < inhomSubgaussianConst := by
  rw [inhomSubgaussianConst_def]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

/-- Sharp numerical upper bound `inhomSubgaussianConst < 4`. -/
theorem inhomSubgaussianConst_lt_four : inhomSubgaussianConst < 4 := by
  rw [inhomSubgaussianConst_def]
  have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hdiv : 3 / (8 * Real.log 2) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  linarith

private lemma log_nat_add_two_pos (i : ℕ) : 0 < Real.log ((i : ℝ) + 2) :=
  (Real.log_pos one_lt_two).trans_le
    (Real.log_le_log zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) i]))

private lemma integral_comp_add_right_Ioi_local (f : ℝ → ℝ) (a d : ℝ) :
    ∫ x in Ioi a, f (x + d) = ∫ x in Ioi (a + d), f x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have hrew : (Ioi a).indicator (fun x ↦ f (x + d)) =
      fun x ↦ (Ioi (a + d)).indicator f (x + d) := by
    ext x; simp only [Set.indicator, mem_Ioi]; split_ifs <;> first | rfl | linarith
  rw [hrew]; exact MeasureTheory.integral_add_right_eq_self _ d

private lemma tsum_nat_add_two_rpow_le {u : ℝ} (hu : 2 ≤ u) :
    Summable (fun i : ℕ ↦ ((i : ℝ) + 2) ^ (-(u ^ 2 / 2))) ∧
      ∑' i : ℕ, ((i : ℝ) + 2) ^ (-(u ^ 2 / 2)) ≤
        (3 / 4 : ℝ) * Real.exp (-2 * Real.log 2 * (u - 2)) := by
  set p : ℝ := u ^ 2 / 2
  have hp_ge : 2 ≤ p := by dsimp [p]; nlinarith
  have hp_neg_lt : -p < -1 := by linarith
  let f : ℝ → ℝ := fun x ↦ (x + 2) ^ (-p)
  have hf_anti : AntitoneOn f (Ici (0 : ℝ)) := fun x hx y hy hxy ↦
    Real.rpow_le_rpow_of_nonpos (by linarith [mem_Ici.mp hx]) (by linarith) (by linarith)
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) :=
    integrableOn_add_rpow_Ioi_of_lt hp_neg_lt (by norm_num)
  have hf_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t := fun t ht ↦
    Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _
  have hint_eq : ∫ x in Ioi (0 : ℝ), f x = 2 * (2 : ℝ) ^ (-p) / (p - 1) := by
    dsimp [f]
    rw [show (fun x : ℝ ↦ (x + 2) ^ (-p)) = (fun x : ℝ ↦ (fun y : ℝ ↦ y ^ (-p)) (x + 2))
        from rfl,
      integral_comp_add_right_Ioi_local (fun y : ℝ ↦ y ^ (-p)) 0 2, zero_add,
      integral_Ioi_rpow_of_lt hp_neg_lt zero_lt_two,
      show (2 : ℝ) ^ (-p + 1) = (2 : ℝ) ^ (-p) * 2 by
        rw [Real.rpow_add zero_lt_two, Real.rpow_one]]
    rw [show -((2 : ℝ) ^ (-p) * 2) / (-p + 1) = (2 * (2 : ℝ) ^ (-p)) / (p - 1) by
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring]
  have hint_le : ∫ x in Ioi (0 : ℝ), f x ≤ 2 * (2 : ℝ) ^ (-p) := by
    rw [hint_eq]; exact div_le_self (by positivity) (by linarith)
  have h3 : ∑' i : ℕ, ((i : ℝ) + 2) ^ (-p) ≤ 3 * (2 : ℝ) ^ (-p) := by
    calc ∑' i : ℕ, ((i : ℝ) + 2) ^ (-p) ≤ f 0 + ∫ x in Ioi (0 : ℝ), f x :=
          hf_anti.tsum_le_integral hf_int hf_nn
      _ ≤ (2 : ℝ) ^ (-p) + 2 * (2 : ℝ) ^ (-p) := by simp only [f, zero_add]; linarith [hint_le]
      _ = 3 * (2 : ℝ) ^ (-p) := by ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrpow_le : (2 : ℝ) ^ (-p) ≤ (1 / 4 : ℝ) * Real.exp (-2 * Real.log 2 * (u - 2)) := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    have hexp : -p ≤ -2 - 2 * (u - 2) := by dsimp [p]; nlinarith [sq_nonneg (u - 2)]
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hexp hlog2_pos.le)).trans_eq ?_
    rw [show Real.log 2 * (-2 - 2 * (u - 2)) =
        -(2 * Real.log 2) + (-2 * Real.log 2 * (u - 2)) by ring, Real.exp_add, Real.exp_neg,
      show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num, ← Real.log_pow,
      Real.exp_log (by positivity)]
    norm_num
  exact ⟨hf_anti.summable_of_integrableOn_Ioi_zero hf_int hf_nn, h3.trans (by linarith)⟩

private noncomputable def truncPosMax {Ω : Type*} (Y : ℕ → Ω → ℝ) (I : Set ℕ) :
    ℕ → Ω → ℝ
  | 0 => fun _ ↦ 0
  | n + 1 => fun ω ↦ max (truncPosMax Y I n ω) (I.indicator (fun k ↦ max (Y k ω) 0) n)

private lemma truncPosMax_nonneg {Ω : Type*} (Y : ℕ → Ω → ℝ) (I : Set ℕ) (n : ℕ) (ω : Ω) :
    0 ≤ truncPosMax Y I n ω := by
  induction n with
  | zero => simp [truncPosMax]
  | succ n ih => exact le_max_of_le_left ih

private lemma measurable_truncPosMax {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (I : Set ℕ) (n : ℕ) :
    Measurable (truncPosMax Y I n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    by_cases hn : n ∈ I
    · simpa only [truncPosMax, Set.indicator_of_mem hn] using ih.max ((hY n).max measurable_const)
    · simpa only [truncPosMax, Set.indicator_of_notMem hn] using ih.max measurable_const

private lemma iSup_ofReal_truncPosMax_eq {Ω : Type*} (Y : ℕ → Ω → ℝ) (I : Set ℕ) (ω : Ω) :
    (⨆ n : ℕ, ENNReal.ofReal (truncPosMax Y I n ω)) = ⨆ i ∈ I, ENNReal.ofReal (Y i ω) := by
  refine le_antisymm (iSup_le fun n ↦ ?_) (iSup₂_le fun i hi ↦ le_iSup_of_le (i + 1) ?_)
  · induction n with
    | zero => simp [truncPosMax]
    | succ n ih =>
      simp only [truncPosMax, ENNReal.ofReal_max]
      refine max_le ih ?_
      by_cases hn : n ∈ I
      · simp only [Set.indicator_of_mem hn, ENNReal.ofReal_max, ENNReal.ofReal_zero]
        exact max_le (le_iSup₂_of_le n hn le_rfl) bot_le
      · simp [hn]
  · refine ENNReal.ofReal_le_ofReal ?_
    calc Y i ω ≤ max (Y i ω) 0 := le_max_left _ _
      _ = I.indicator (fun k ↦ max (Y k ω) 0) i :=
          (Set.indicator_of_mem hi (fun k ↦ max (Y k ω) 0)).symm
      _ ≤ truncPosMax Y I (i + 1) ω := le_max_right _ _

private lemma measure_truncPosMax_gt_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    {Y : ℕ → Ω → ℝ} (I : Set ℕ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    μ {ω | t < truncPosMax Y I n ω} ≤ ∑' i : I, μ {ω | t ≤ Y i.1 ω} := by
  have hsub : {ω | t < truncPosMax Y I n ω} ⊆ ⋃ i : I, {ω | t ≤ Y i.1 ω} := by
    intro ω hω
    induction n with
    | zero => exact absurd hω ht.not_gt
    | succ n ih =>
      simp only [Set.mem_ofPred_eq, truncPosMax, lt_sup_iff] at hω
      rcases hω with hlt | hlt
      · exact ih hlt
      · by_cases hn : n ∈ I
        · simp only [Set.indicator_of_mem hn, lt_sup_iff] at hlt
          exact mem_iUnion.mpr ⟨⟨n, hn⟩, hlt.elim le_of_lt (fun h0 ↦ absurd h0 ht.not_gt)⟩
        · simp only [Set.indicator_of_notMem hn] at hlt
          exact absurd hlt ht.not_gt
  exact (measure_mono hsub).trans (measure_iUnion_le _)

/-- If every variable `Y i` (`i ∈ I`) has vanishing positive tail under a finite measure `μ`, then
`∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal (Y i ω)) ∂μ = 0`. -/
theorem lintegral_iSup_ofReal_eq_zero_of_ae_le_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ} {I : Set ℕ}
    (h_zero : ∀ i ∈ I, ∀ t : ℝ, 0 < t → μ.real {ω | t ≤ Y i ω} ≤ 0) :
    ∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal (Y i ω)) ∂μ = 0 := by
  have hae_each : ∀ i : ℕ, ∀ᵐ ω ∂μ, i ∈ I → Y i ω ≤ 0 := by
    intro i
    by_cases hi : i ∈ I
    · have hs : {ω | 0 < Y i ω} = ⋃ q : {q : ℚ // 0 < q}, {ω | (q.1 : ℝ) ≤ Y i ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, mem_iUnion, Subtype.exists]
        exact ⟨fun hx ↦ let ⟨q, hq0, hqx⟩ := exists_rat_btwn hx; ⟨q, Rat.cast_pos.mp hq0, hqx.le⟩,
          fun ⟨q, hq, hqx⟩ ↦ (Rat.cast_pos.mpr hq).trans_le hqx⟩
      have hnull : μ {ω | 0 < Y i ω} = 0 := by
        rw [hs, measure_iUnion_null_iff]
        rintro ⟨q, hq⟩
        rw [← measureReal_eq_zero_iff]
        exact le_antisymm (h_zero i hi q (Rat.cast_pos.mpr hq)) measureReal_nonneg
      exact (ae_iff.mpr (by simpa using hnull)).mono fun _ hω _ ↦ hω
    · exact Eventually.of_forall fun _ hmem ↦ absurd hmem hi
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_all_iff.mpr hae_each] with ω hω
  exact iSup₂_eq_bot.mpr fun i hi ↦ ENNReal.ofReal_eq_zero.mpr (hω i hi)

/-- Layer-cake envelope bound for `⨆ i ∈ I, ENNReal.ofReal (Y i ω)` via monotone finite
truncations: if the union-bound sum over `i : I` is bounded on `(C₀, ∞)` by an integrable envelope
`g` with integral at most `B`, then the `ℝ≥0∞` supremum has integral at most
`ENNReal.ofReal (C₀ + B)`. -/
theorem lintegral_iSup_ofReal_le_of_tail_envelope
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {I : Set ℕ}
    {C₀ B : ℝ} (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B)
    {g : ℝ → ℝ} (hg_nn : ∀ t, C₀ < t → 0 ≤ g t)
    (hg_int : IntegrableOn g (Ioi C₀)) (hg_le : ∫ t in Ioi C₀, g t ≤ B)
    (htail : ∀ t : ℝ, C₀ < t → (∑' i : I, μ {ω | t ≤ Y i.1 ω}) ≤ ENNReal.ofReal (g t)) :
    ∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal (Y i ω)) ∂μ ≤ ENNReal.ofReal (C₀ + B) := by
  have hsup_eq :
      ∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal (Y i ω)) ∂μ =
        ⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (truncPosMax Y I n ω) ∂μ := by
    have hmono : Monotone (fun n ω ↦ ENNReal.ofReal (truncPosMax Y I n ω)) :=
      monotone_nat_of_le_succ fun n ω ↦ ENNReal.ofReal_le_ofReal (le_max_left _ _)
    rw [← lintegral_iSup (fun n ↦ (measurable_truncPosMax hY I n).ennreal_ofReal) hmono]
    exact lintegral_congr fun ω ↦ (iSup_ofReal_truncPosMax_eq Y I ω).symm
  rw [hsup_eq]
  refine iSup_le fun n ↦ ?_
  rw [lintegral_eq_lintegral_meas_lt μ
    (Eventually.of_forall fun ω ↦ truncPosMax_nonneg Y I n ω)
    (measurable_truncPosMax hY I n).aemeasurable,
    ← Ioc_union_Ioi_eq_Ioi hC₀, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have hleft : ∫⁻ t in Ioc (0 : ℝ) C₀, μ {ω | t < truncPosMax Y I n ω} ≤ ENNReal.ofReal C₀ := by
    calc ∫⁻ t in Ioc (0 : ℝ) C₀, μ {ω | t < truncPosMax Y I n ω}
        ≤ ∫⁻ _t in Ioc (0 : ℝ) C₀, (1 : ℝ≥0∞) :=
          setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ (measure_mono (subset_univ _)).trans
            measure_univ.le
      _ = ENNReal.ofReal C₀ := by simp [Real.volume_Ioc, sub_zero]
  have hright : ∫⁻ t in Ioi C₀, μ {ω | t < truncPosMax Y I n ω} ≤ ENNReal.ofReal B := by
    calc ∫⁻ t in Ioi C₀, μ {ω | t < truncPosMax Y I n ω}
        ≤ ∫⁻ t in Ioi C₀, ENNReal.ofReal (g t) :=
          setLIntegral_mono' measurableSet_Ioi fun t ht ↦
            (measure_truncPosMax_gt_le μ I n (hC₀.trans_lt (mem_Ioi.mp ht))).trans
              (htail t (mem_Ioi.mp ht))
      _ = ENNReal.ofReal (∫ t in Ioi C₀, g t) := by
          rw [ofReal_integral_eq_lintegral_ofReal hg_int]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hg_nn t (mem_Ioi.mp ht)
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hg_le
  exact (add_le_add hleft hright).trans_eq (ENNReal.ofReal_add hC₀ hB).symm

/-- Unconditional `ℝ≥0∞`-to-Bochner supremum bridge: any finite `ENNReal.ofReal B` bound on
`∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal (Y i ω)) ∂μ` forces the `ℝ`-valued supremum `⨆ i ∈ I, max (Y i ω) 0`
to be `Integrable` (with no a priori `BddAbove` assumption), satisfy `∫ ≤ B`, and match the `ℝ≥0∞`
integral via `ENNReal.ofReal`. -/
theorem integrable_and_integral_iSup_posPart_le_of_lintegral_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {I : Set ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hlint : ∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal (Y i ω)) ∂μ ≤ ENNReal.ofReal B) :
    Integrable (fun ω ↦ ⨆ i ∈ I, max (Y i ω) 0) μ ∧
      ∫ ω, (⨆ i ∈ I, max (Y i ω) 0) ∂μ ≤ B ∧
      ∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal (Y i ω)) ∂μ =
        ENNReal.ofReal (∫ ω, (⨆ i ∈ I, max (Y i ω) 0) ∂μ) := by
  classical
  let F : Ω → ℝ≥0∞ := fun ω ↦ ⨆ i ∈ I, ENNReal.ofReal (Y i ω)
  let G : Ω → ℝ := fun ω ↦ ⨆ i ∈ I, max (Y i ω) 0
  have hF_meas : Measurable F :=
    Measurable.biSup I (Set.to_countable I) fun i _ ↦ (hY i).ennreal_ofReal
  have hae_lt_top : ∀ᵐ ω ∂μ, F ω < ⊤ :=
    ae_lt_top hF_meas (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint)
  have h_ae_eq : G =ᵐ[μ] fun ω ↦ (F ω).toReal := by
    filter_upwards [hae_lt_top] with ω hω
    by_cases hI : I.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hI
      have hterm_le : ∀ i : ℕ, (⨆ (_ : i ∈ I), max (Y i ω) 0) ≤ (F ω).toReal := fun i ↦ by
        by_cases hi : i ∈ I
        · have hpos_i : (⨆ (_ : i ∈ I), max (Y i ω) 0) = max (Y i ω) 0 := ciSup_pos hi
          rw [hpos_i]
          have hof : ENNReal.ofReal (max (Y i ω) 0) ≤ ENNReal.ofReal (F ω).toReal := by
            rw [ENNReal.ofReal_toReal hω.ne]
            simpa using (le_iSup₂_of_le i hi le_rfl : ENNReal.ofReal (Y i ω) ≤ F ω)
          exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hof
        · simp [ciSup_neg hi, ENNReal.toReal_nonneg]
      have hbdd : BddAbove (Set.range fun i : ℕ ↦ ⨆ (_ : i ∈ I), max (Y i ω) 0) :=
        ⟨(F ω).toReal, Set.forall_mem_range.mpr hterm_le⟩
      have hG_nn : 0 ≤ G ω := by
        have hpos₀ : (⨆ (_ : i₀ ∈ I), max (Y i₀ ω) 0) = max (Y i₀ ω) 0 := ciSup_pos hi₀
        exact (le_max_right _ _).trans (hpos₀ ▸ le_ciSup hbdd i₀)
      have hF_le : (F ω).toReal ≤ G ω := by
        refine ENNReal.toReal_le_of_le_ofReal hG_nn ?_
        refine iSup₂_le fun i hi ↦ ENNReal.ofReal_le_ofReal ?_
        have hpos_i : (⨆ (_ : i ∈ I), max (Y i ω) 0) = max (Y i ω) 0 := ciSup_pos hi
        exact (le_max_left _ _).trans (hpos_i ▸ le_ciSup hbdd i)
      exact le_antisymm (ciSup_le hterm_le) hF_le
    · have hI_empty : I = ∅ := Set.not_nonempty_iff_eq_empty.mp hI
      simp [G, F, hI_empty]
  have hG_asm : AEStronglyMeasurable G μ :=
    hF_meas.ennreal_toReal.aestronglyMeasurable.congr h_ae_eq.symm
  have hG_fin : HasFiniteIntegral G μ := by
    rw [hasFiniteIntegral_def]
    have hnorm : ∫⁻ ω, ‖G ω‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (F ω).toReal ∂μ := by
      refine lintegral_congr_ae (h_ae_eq.mono fun ω hω ↦ ?_)
      dsimp only; rw [hω, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    rw [hnorm]
    exact (lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le).trans_lt
      (lt_of_le_of_lt hlint ENNReal.ofReal_lt_top)
  have hG_int : Integrable G μ := ⟨hG_asm, hG_fin⟩
  have hF_eq_ofReal : F =ᵐ[μ] fun ω ↦ ENNReal.ofReal (G ω) := by
    filter_upwards [hae_lt_top, h_ae_eq] with ω hω hGω
    rw [hGω, ENNReal.ofReal_toReal hω.ne]
  have heq : ∫⁻ ω, F ω ∂μ = ENNReal.ofReal (∫ ω, G ω ∂μ) := by
    rw [lintegral_congr_ae hF_eq_ofReal, ← ofReal_integral_eq_lintegral_ofReal hG_int
      (h_ae_eq.mono fun _ hω ↦ hω.symm ▸ ENNReal.toReal_nonneg)]
  have hint_le : ∫ ω, G ω ∂μ ≤ B := by
    rw [integral_congr_ae h_ae_eq,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        hF_meas.ennreal_toReal.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hB
      ((lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le).trans hlint)
  exact ⟨hG_int, hint_le, heq⟩

/-- Two-sided `ℝ≥0∞` supremum split:
`∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal |Y i ω|) ∂μ` is bounded by the sum of the upper and lower
`ENNReal.ofReal` supremum integrals. -/
theorem lintegral_iSup_abs_ofReal_le_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (I : Set ℕ) :
    ∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal |Y i ω|) ∂μ ≤
      (∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal (Y i ω)) ∂μ) +
        ∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal (-Y i ω)) ∂μ := by
  have hpt : ∀ ω, (⨆ i ∈ I, ENNReal.ofReal |Y i ω|) ≤
      (⨆ i ∈ I, ENNReal.ofReal (Y i ω)) + (⨆ i ∈ I, ENNReal.ofReal (-Y i ω)) := fun ω ↦
    iSup₂_le fun i hi ↦ by
      rw [abs_eq_max_neg, ENNReal.ofReal_max]
      exact max_le (le_add_right (le_iSup₂_of_le i hi le_rfl))
        (le_add_left (le_iSup₂_of_le i hi le_rfl))
  have hmeas1 : Measurable (fun ω ↦ ⨆ i ∈ I, ENNReal.ofReal (Y i ω)) :=
    Measurable.biSup I (Set.to_countable I) fun i _ ↦ (hY i).ennreal_ofReal
  exact (lintegral_mono hpt).trans_eq (lintegral_add_left hmeas1 _)

/-- Guarded right-tail inequality from `HasSubgaussianMGF` handling `v = 0` via `SubGamma`. -/
theorem HasSubgaussianMGF.measureReal_ge_le_guarded
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} {v : ℝ≥0} (hsg : HasSubgaussianMGF Y v μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ Y ω} ≤
      if NNReal.sqrt v = 0 then (if t = 0 then 1 else 0)
      else Real.exp (-t ^ 2 / (2 * (NNReal.sqrt v : ℝ) ^ 2)) := by
  by_cases hv : v = 0
  · have hrt : NNReal.sqrt v = 0 := by simp [hv]
    simp only [hrt, ↓reduceIte]
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [(measureReal_mono (μ := μ) (subset_univ _)).trans_eq probReal_univ]
    · simp only [ht_pos.ne', ↓reduceIte]
      exact ((hv ▸ hsg.hasSubGammaMGF).measureReal_ge_eq_zero_of_zero_of_pos ht_pos).le
  · have hrt : NNReal.sqrt v ≠ 0 := by simpa using hv
    simp only [hrt, ↓reduceIte, show (NNReal.sqrt v : ℝ) ^ 2 = (v : ℝ) by
      rw [← NNReal.coe_pow, NNReal.sq_sqrt]]
    exact hsg.measure_ge_le ht

/-! ### 2. Sub-Gaussian inhomogeneous maximal inequalities -/

section SubGaussianMaximal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- **`ℝ≥0∞` sub-Gaussian inhomogeneous maximal inequality**: for any index subset `I : Set ℕ`
and measurable variables `(Y i)` obeying sub-Gaussian tails with `(σ i : ℝ) ^ 2 * log (i + 2) ≤ T`,
`∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal (Y i ω)) ∂μ ≤ ENNReal.ofReal (inhomSubgaussianConst * √T)`. -/
theorem lintegral_iSup_ofReal_le_inhomSubgaussianConst_of_tail
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {σ : ℕ → ℝ≥0} {I : Set ℕ} {T : ℝ}
    (hT : 0 ≤ T) (hσ : ∀ i ∈ I, (σ i : ℝ) ^ 2 * Real.log ((i : ℝ) + 2) ≤ T)
    (htail : ∀ i ∈ I, ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ Y i ω} ≤
      if σ i = 0 then (if t = 0 then 1 else 0) else Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2))) :
    ∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal (Y i ω)) ∂μ ≤
      ENNReal.ofReal (inhomSubgaussianConst * Real.sqrt T) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · have h_zero : ∀ i ∈ I, ∀ t : ℝ, 0 < t → μ.real {ω | t ≤ Y i ω} ≤ 0 := by
      intro i hi t ht
      have hsq_le : (σ i : ℝ) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left (hσ i hi) (log_nat_add_two_pos i)
      have hσ0 : σ i = 0 := NNReal.coe_eq_zero.mp (by nlinarith [sq_nonneg (σ i : ℝ)])
      simpa [hσ0, ht.ne'] using htail i hi t ht.le
    rw [lintegral_iSup_ofReal_eq_zero_of_ae_le_zero μ h_zero]; exact bot_le
  · set sqrtT : ℝ := Real.sqrt T
    have hsqrtT_pos : 0 < sqrtT := Real.sqrt_pos.mpr hT_pos
    set C₀ : ℝ := 2 * sqrtT
    set B : ℝ := (3 / (8 * Real.log 2)) * sqrtT
    have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hB : 0 ≤ B := by dsimp [B]; positivity
    let g : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) * Real.exp (-2 * Real.log 2 * (t / sqrtT - 2))
    set c : ℝ := 2 * Real.log 2 / sqrtT
    have hg_eq : g = fun t ↦ ((3 / 4 : ℝ) * Real.exp (4 * Real.log 2)) * Real.exp ((-c) * t) := by
      ext t; dsimp [g, c]
      rw [show -2 * Real.log 2 * (t / sqrtT - 2) = 4 * Real.log 2 + -(2 * Real.log 2 / sqrtT) * t
        by field_simp; ring, Real.exp_add, mul_assoc]
    have hg_int : IntegrableOn g (Ioi C₀) := by
      rw [hg_eq]
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by dsimp [c]; positivity)) C₀).const_mul _
    have hg_le : ∫ t in Ioi C₀, g t ≤ B := by
      rw [hg_eq, integral_const_mul,
        integral_exp_mul_Ioi (neg_lt_zero.mpr (by dsimp [c]; positivity)) C₀,
        show (-c) * C₀ = -(4 * Real.log 2) by dsimp [c, C₀]; field_simp; ring, Real.exp_neg]
      have hexp_pos : 0 < Real.exp (4 * Real.log 2) := Real.exp_pos _
      exact le_of_eq (by dsimp [c, B]; field_simp; ring)
    have htail_env : ∀ t : ℝ, C₀ < t →
        (∑' i : I, μ {ω | t ≤ Y i.1 ω}) ≤ ENNReal.ofReal (g t) := by
      intro t ht
      set u : ℝ := t / sqrtT
      have hu_ge : 2 ≤ u := by dsimp [u]; rw [le_div_iff₀ hsqrtT_pos]; exact ht.le
      have ht_pos : 0 < t := hC₀.trans_lt ht
      have hterm : ∀ i : I, μ {ω | t ≤ Y i.1 ω} ≤
          ENNReal.ofReal (((i.1 : ℝ) + 2) ^ (-(u ^ 2 / 2))) := by
        rintro ⟨i, hi⟩
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        refine ENNReal.ofReal_le_ofReal ?_
        change μ.real {ω | t ≤ Y i ω} ≤ ((i : ℝ) + 2) ^ (-(u ^ 2 / 2))
        by_cases hσ0 : σ i = 0
        · exact (by simpa [hσ0, ht_pos.ne'] using htail i hi t ht_pos.le :
            μ.real {ω | t ≤ Y i ω} ≤ 0).trans (Real.rpow_nonneg (by positivity) _)
        · have hσ_pos : 0 < (σ i : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ0)
          refine (by simpa [hσ0] using htail i hi t ht_pos.le :
            μ.real {ω | t ≤ Y i ω} ≤ Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2))).trans ?_
          rw [Real.rpow_def_of_pos (by positivity)]
          refine Real.exp_le_exp.mpr ?_
          have ht2 : t ^ 2 = u ^ 2 * T := by
            rw [show t = u * sqrtT by dsimp [u]; field_simp, mul_pow, Real.sq_sqrt hT_pos.le]
          have hmul : (u ^ 2 / 2) * Real.log ((i : ℝ) + 2) ≤ t ^ 2 / (2 * (σ i : ℝ) ^ 2) := by
            rw [le_div_iff₀ (by positivity), ht2]; nlinarith [hσ i hi, sq_nonneg u]
          rw [neg_div]; linarith
      obtain ⟨hsum_u, htsum_u⟩ := tsum_nat_add_two_rpow_le hu_ge
      let b : ℕ → ℝ := fun i ↦ ((i : ℝ) + 2) ^ (-(u ^ 2 / 2))
      have htsum_sub : (∑' i : I, ENNReal.ofReal (b i.1)) ≤ ∑' i : ℕ, ENNReal.ofReal (b i) := by
        rw [tsum_subtype I (fun i ↦ ENNReal.ofReal (b i))]
        exact tsum_le_tsum fun i ↦ by by_cases hi : i ∈ I <;> simp [hi]
      calc (∑' i : I, μ {ω | t ≤ Y i.1 ω})
          ≤ ∑' i : I, ENNReal.ofReal (b i.1) := tsum_le_tsum hterm
        _ ≤ ∑' i : ℕ, ENNReal.ofReal (b i) := htsum_sub
        _ = ENNReal.ofReal (∑' i : ℕ, b i) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (by positivity) _)
              hsum_u).symm
        _ ≤ ENNReal.ofReal (g t) := ENNReal.ofReal_le_ofReal (by simpa [b, g, u] using htsum_u)
    refine (lintegral_iSup_ofReal_le_of_tail_envelope μ hY hC₀ hB
      (fun _ _ ↦ by dsimp [g]; positivity) hg_int hg_le htail_env).trans_eq ?_
    congr 1; dsimp [C₀, B, sqrtT]; rw [inhomSubgaussianConst_def]; ring

/-- **`ℝ≥0∞` sub-Gaussian inhomogeneous maximal inequality** over all indices `ℕ`. -/
theorem lintegral_iSup_ofReal_le_inhomSubgaussianConst_of_tail_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {σ : ℕ → ℝ≥0} {T : ℝ}
    (hT : 0 ≤ T) (hσ : ∀ i, (σ i : ℝ) ^ 2 * Real.log ((i : ℝ) + 2) ≤ T)
    (htail : ∀ i, ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ Y i ω} ≤
      if σ i = 0 then (if t = 0 then 1 else 0) else Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2))) :
    ∫⁻ ω, (⨆ i, ENNReal.ofReal (Y i ω)) ∂μ ≤
      ENNReal.ofReal (inhomSubgaussianConst * Real.sqrt T) := by
  simpa only [Set.mem_univ, ciSup_pos] using
    lintegral_iSup_ofReal_le_inhomSubgaussianConst_of_tail μ hY (I := Set.univ) hT
      (fun i _ ↦ hσ i) (fun i _ ↦ htail i)

/-- **Integrability** of `⨆ i ∈ I, max (Y i ω) 0` under inhomogeneous sub-Gaussian tails. -/
theorem integrable_iSup_posPart_of_tail
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {σ : ℕ → ℝ≥0} {I : Set ℕ} {T : ℝ}
    (hT : 0 ≤ T) (hσ : ∀ i ∈ I, (σ i : ℝ) ^ 2 * Real.log ((i : ℝ) + 2) ≤ T)
    (htail : ∀ i ∈ I, ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ Y i ω} ≤
      if σ i = 0 then (if t = 0 then 1 else 0) else Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2))) :
    Integrable (fun ω ↦ ⨆ i ∈ I, max (Y i ω) 0) μ :=
  (integrable_and_integral_iSup_posPart_le_of_lintegral_le hY
    (mul_nonneg inhomSubgaussianConst_pos.le (Real.sqrt_nonneg T))
    (lintegral_iSup_ofReal_le_inhomSubgaussianConst_of_tail μ hY hT hσ htail)).1

/-- **Integrability** of `⨆ i, max (Y i ω) 0` under inhomogeneous sub-Gaussian tails. -/
theorem integrable_iSup_posPart_of_tail_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {σ : ℕ → ℝ≥0} {T : ℝ}
    (hT : 0 ≤ T) (hσ : ∀ i, (σ i : ℝ) ^ 2 * Real.log ((i : ℝ) + 2) ≤ T)
    (htail : ∀ i, ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ Y i ω} ≤
      if σ i = 0 then (if t = 0 then 1 else 0) else Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2))) :
    Integrable (fun ω ↦ ⨆ i, max (Y i ω) 0) μ := by
  simpa only [Set.mem_univ, ciSup_pos] using
    integrable_iSup_posPart_of_tail μ hY (I := Set.univ) hT (fun i _ ↦ hσ i) (fun i _ ↦ htail i)

/-- **Inhomogeneous sub-Gaussian maximal inequality** with sharp constant
`inhomSubgaussianConst`: `∫ ω, (⨆ i ∈ I, max (Y i ω) 0) ∂μ ≤ inhomSubgaussianConst * √T`. -/
theorem integral_iSup_posPart_le_inhomSubgaussianConst_of_tail
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {σ : ℕ → ℝ≥0} {I : Set ℕ} {T : ℝ}
    (hT : 0 ≤ T) (hσ : ∀ i ∈ I, (σ i : ℝ) ^ 2 * Real.log ((i : ℝ) + 2) ≤ T)
    (htail : ∀ i ∈ I, ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ Y i ω} ≤
      if σ i = 0 then (if t = 0 then 1 else 0) else Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2))) :
    ∫ ω, (⨆ i ∈ I, max (Y i ω) 0) ∂μ ≤ inhomSubgaussianConst * Real.sqrt T :=
  (integrable_and_integral_iSup_posPart_le_of_lintegral_le hY
    (mul_nonneg inhomSubgaussianConst_pos.le (Real.sqrt_nonneg T))
    (lintegral_iSup_ofReal_le_inhomSubgaussianConst_of_tail μ hY hT hσ htail)).2.1

/-- **Inhomogeneous sub-Gaussian maximal inequality** over `ℕ` with sharp constant
`inhomSubgaussianConst`. -/
theorem integral_iSup_posPart_le_inhomSubgaussianConst_of_tail_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {σ : ℕ → ℝ≥0} {T : ℝ}
    (hT : 0 ≤ T) (hσ : ∀ i, (σ i : ℝ) ^ 2 * Real.log ((i : ℝ) + 2) ≤ T)
    (htail : ∀ i, ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ Y i ω} ≤
      if σ i = 0 then (if t = 0 then 1 else 0) else Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2))) :
    ∫ ω, (⨆ i, max (Y i ω) 0) ∂μ ≤ inhomSubgaussianConst * Real.sqrt T := by
  simpa only [Set.mem_univ, ciSup_pos] using
    integral_iSup_posPart_le_inhomSubgaussianConst_of_tail μ hY (I := Set.univ) hT
      (fun i _ ↦ hσ i) (fun i _ ↦ htail i)

/-- **Clean constant-4 inhomogeneous sub-Gaussian maximal inequality**:
`∫ ω, (⨆ i ∈ I, max (Y i ω) 0) ∂μ ≤ 4 * Real.sqrt T`. -/
theorem integral_iSup_posPart_le_four_mul_sqrt_of_tail
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {σ : ℕ → ℝ≥0} {I : Set ℕ} {T : ℝ}
    (hT : 0 ≤ T) (hσ : ∀ i ∈ I, (σ i : ℝ) ^ 2 * Real.log ((i : ℝ) + 2) ≤ T)
    (htail : ∀ i ∈ I, ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ Y i ω} ≤
      if σ i = 0 then (if t = 0 then 1 else 0) else Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2))) :
    ∫ ω, (⨆ i ∈ I, max (Y i ω) 0) ∂μ ≤ 4 * Real.sqrt T :=
  (integral_iSup_posPart_le_inhomSubgaussianConst_of_tail μ hY hT hσ htail).trans
    (mul_le_mul_of_nonneg_right inhomSubgaussianConst_lt_four.le (Real.sqrt_nonneg T))

/-- **Clean constant-4 inhomogeneous sub-Gaussian maximal inequality** over `ℕ`. -/
theorem integral_iSup_posPart_le_four_mul_sqrt_of_tail_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {σ : ℕ → ℝ≥0} {T : ℝ}
    (hT : 0 ≤ T) (hσ : ∀ i, (σ i : ℝ) ^ 2 * Real.log ((i : ℝ) + 2) ≤ T)
    (htail : ∀ i, ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ Y i ω} ≤
      if σ i = 0 then (if t = 0 then 1 else 0) else Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2))) :
    ∫ ω, (⨆ i, max (Y i ω) 0) ∂μ ≤ 4 * Real.sqrt T := by
  simpa only [Set.mem_univ, ciSup_pos] using
    integral_iSup_posPart_le_four_mul_sqrt_of_tail μ hY (I := Set.univ) hT
      (fun i _ ↦ hσ i) (fun i _ ↦ htail i)

/-- **Positive-scale inhomogeneous sub-Gaussian maximal inequality** for `σ : ℕ → ℝ` (`0 < σ i`
on `I`) with raw tail `exp (-t ^ 2 / (2 * σ i ^ 2))`. -/
theorem integral_iSup_posPart_le_four_mul_sqrt_of_pos
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {σ : ℕ → ℝ} {I : Set ℕ} {T : ℝ}
    (hT : 0 ≤ T) (hσ_pos : ∀ i ∈ I, 0 < σ i)
    (hσ : ∀ i ∈ I, σ i ^ 2 * Real.log ((i : ℝ) + 2) ≤ T)
    (htail : ∀ i ∈ I, ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | t ≤ Y i ω} ≤ Real.exp (-t ^ 2 / (2 * σ i ^ 2))) :
    ∫ ω, (⨆ i ∈ I, max (Y i ω) 0) ∂μ ≤ 4 * Real.sqrt T := by
  let σ' : ℕ → ℝ≥0 := fun i ↦ Real.toNNReal (σ i)
  have hσ'_coe : ∀ i ∈ I, (σ' i : ℝ) = σ i := fun i hi ↦ Real.coe_toNNReal _ (hσ_pos i hi).le
  have hσ'_ne : ∀ i ∈ I, σ' i ≠ 0 := fun i hi ↦ by
    rw [← NNReal.coe_ne_zero, hσ'_coe i hi]; exact (hσ_pos i hi).ne'
  refine integral_iSup_posPart_le_four_mul_sqrt_of_tail μ hY hT (σ := σ')
    (fun i hi ↦ by simpa [hσ'_coe i hi] using hσ i hi) (fun i hi t ht ↦ ?_)
  simpa [hσ'_ne i hi, hσ'_coe i hi] using htail i hi t ht

/-- **Positive-scale inhomogeneous sub-Gaussian maximal inequality** over `ℕ`. -/
theorem integral_iSup_posPart_le_four_mul_sqrt_of_pos_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {σ : ℕ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hσ_pos : ∀ i, 0 < σ i) (hσ : ∀ i, σ i ^ 2 * Real.log ((i : ℝ) + 2) ≤ T)
    (htail : ∀ i, ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | t ≤ Y i ω} ≤ Real.exp (-t ^ 2 / (2 * σ i ^ 2))) :
    ∫ ω, (⨆ i, max (Y i ω) 0) ∂μ ≤ 4 * Real.sqrt T := by
  simpa only [Set.mem_univ, ciSup_pos] using
    integral_iSup_posPart_le_four_mul_sqrt_of_pos μ hY (I := Set.univ) hT
      (fun i _ ↦ hσ_pos i) (fun i _ ↦ hσ i) (fun i _ ↦ htail i)

/-- **Integrability** of `⨆ i ∈ I, max (Y i ω) 0` for inhomogeneous `HasSubgaussianMGF`
variables (including `v i = 0`). -/
theorem integrable_iSup_posPart_of_hasSubgaussianMGF
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v : ℕ → ℝ≥0} {I : Set ℕ} {T : ℝ}
    (hT : 0 ≤ T) (hsg : ∀ i ∈ I, HasSubgaussianMGF (Y i) (v i) μ)
    (hv : ∀ i ∈ I, (v i : ℝ) * Real.log ((i : ℝ) + 2) ≤ T) :
    Integrable (fun ω ↦ ⨆ i ∈ I, max (Y i ω) 0) μ :=
  integrable_iSup_posPart_of_tail μ hY hT (σ := fun i ↦ NNReal.sqrt (v i))
    (fun i hi ↦ by rw [← NNReal.coe_pow, NNReal.sq_sqrt]; exact hv i hi)
    (fun i hi _ ht ↦ (hsg i hi).measureReal_ge_le_guarded ht)

/-- **Integrability** of `⨆ i, max (Y i ω) 0` under `HasSubgaussianMGF` over `ℕ`. -/
theorem integrable_iSup_posPart_of_hasSubgaussianMGF_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v : ℕ → ℝ≥0} {T : ℝ} (hT : 0 ≤ T)
    (hsg : ∀ i, HasSubgaussianMGF (Y i) (v i) μ)
    (hv : ∀ i, (v i : ℝ) * Real.log ((i : ℝ) + 2) ≤ T) :
    Integrable (fun ω ↦ ⨆ i, max (Y i ω) 0) μ := by
  simpa only [Set.mem_univ, ciSup_pos] using
    integrable_iSup_posPart_of_hasSubgaussianMGF μ hY (I := Set.univ) hT
      (fun i _ ↦ hsg i) (fun i _ ↦ hv i)

/-- **Inhomogeneous sub-Gaussian maximal inequality under `HasSubgaussianMGF`**:
`∫ ω, (⨆ i ∈ I, max (Y i ω) 0) ∂μ ≤ inhomSubgaussianConst * Real.sqrt T`. -/
theorem integral_iSup_posPart_le_inhomSubgaussianConst_of_hasSubgaussianMGF
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v : ℕ → ℝ≥0} {I : Set ℕ} {T : ℝ}
    (hT : 0 ≤ T) (hsg : ∀ i ∈ I, HasSubgaussianMGF (Y i) (v i) μ)
    (hv : ∀ i ∈ I, (v i : ℝ) * Real.log ((i : ℝ) + 2) ≤ T) :
    ∫ ω, (⨆ i ∈ I, max (Y i ω) 0) ∂μ ≤ inhomSubgaussianConst * Real.sqrt T :=
  integral_iSup_posPart_le_inhomSubgaussianConst_of_tail μ hY hT
    (σ := fun i ↦ NNReal.sqrt (v i))
    (fun i hi ↦ by rw [← NNReal.coe_pow, NNReal.sq_sqrt]; exact hv i hi)
    (fun i hi _ ht ↦ (hsg i hi).measureReal_ge_le_guarded ht)

/-- **Inhomogeneous sub-Gaussian maximal inequality under `HasSubgaussianMGF`** over `ℕ`. -/
theorem integral_iSup_posPart_le_inhomSubgaussianConst_of_hasSubgaussianMGF_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v : ℕ → ℝ≥0} {T : ℝ} (hT : 0 ≤ T)
    (hsg : ∀ i, HasSubgaussianMGF (Y i) (v i) μ)
    (hv : ∀ i, (v i : ℝ) * Real.log ((i : ℝ) + 2) ≤ T) :
    ∫ ω, (⨆ i, max (Y i ω) 0) ∂μ ≤ inhomSubgaussianConst * Real.sqrt T := by
  simpa only [Set.mem_univ, ciSup_pos] using
    integral_iSup_posPart_le_inhomSubgaussianConst_of_hasSubgaussianMGF μ hY (I := Set.univ) hT
      (fun i _ ↦ hsg i) (fun i _ ↦ hv i)

/-- **Clean constant-4 inhomogeneous sub-Gaussian maximal inequality under `HasSubgaussianMGF`**:
`∫ ω, (⨆ i ∈ I, max (Y i ω) 0) ∂μ ≤ 4 * Real.sqrt T`. -/
theorem integral_iSup_posPart_le_four_mul_sqrt_of_hasSubgaussianMGF
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v : ℕ → ℝ≥0} {I : Set ℕ} {T : ℝ}
    (hT : 0 ≤ T) (hsg : ∀ i ∈ I, HasSubgaussianMGF (Y i) (v i) μ)
    (hv : ∀ i ∈ I, (v i : ℝ) * Real.log ((i : ℝ) + 2) ≤ T) :
    ∫ ω, (⨆ i ∈ I, max (Y i ω) 0) ∂μ ≤ 4 * Real.sqrt T :=
  (integral_iSup_posPart_le_inhomSubgaussianConst_of_hasSubgaussianMGF μ hY hT hsg hv).trans
    (mul_le_mul_of_nonneg_right inhomSubgaussianConst_lt_four.le (Real.sqrt_nonneg T))

/-- **Clean constant-4 inhomogeneous sub-Gaussian maximal inequality under `HasSubgaussianMGF`**
over `ℕ`. -/
theorem integral_iSup_posPart_le_four_mul_sqrt_of_hasSubgaussianMGF_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v : ℕ → ℝ≥0} {T : ℝ} (hT : 0 ≤ T)
    (hsg : ∀ i, HasSubgaussianMGF (Y i) (v i) μ)
    (hv : ∀ i, (v i : ℝ) * Real.log ((i : ℝ) + 2) ≤ T) :
    ∫ ω, (⨆ i, max (Y i ω) 0) ∂μ ≤ 4 * Real.sqrt T := by
  simpa only [Set.mem_univ, ciSup_pos] using
    integral_iSup_posPart_le_four_mul_sqrt_of_hasSubgaussianMGF μ hY (I := Set.univ) hT
      (fun i _ ↦ hsg i) (fun i _ ↦ hv i)

private lemma lintegral_iSup_abs_le_two_mul_inhomSubgaussianConst_of_tail
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {σ : ℕ → ℝ≥0} {I : Set ℕ} {T : ℝ}
    (hT : 0 ≤ T) (hσ : ∀ i ∈ I, (σ i : ℝ) ^ 2 * Real.log ((i : ℝ) + 2) ≤ T)
    (htail_pos : ∀ i ∈ I, ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ Y i ω} ≤
      if σ i = 0 then (if t = 0 then 1 else 0) else Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2)))
    (htail_neg : ∀ i ∈ I, ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ -Y i ω} ≤
      if σ i = 0 then (if t = 0 then 1 else 0) else Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2))) :
    ∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal |Y i ω|) ∂μ ≤
      ENNReal.ofReal (2 * inhomSubgaussianConst * Real.sqrt T) := by
  have h1 := lintegral_iSup_ofReal_le_inhomSubgaussianConst_of_tail μ hY hT hσ htail_pos
  have h2 := lintegral_iSup_ofReal_le_inhomSubgaussianConst_of_tail μ (fun i ↦ (hY i).neg)
    hT hσ htail_neg
  have hB : 0 ≤ inhomSubgaussianConst * Real.sqrt T :=
    mul_nonneg inhomSubgaussianConst_pos.le (Real.sqrt_nonneg T)
  calc ∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal |Y i ω|) ∂μ
      ≤ (∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal (Y i ω)) ∂μ) +
          ∫⁻ ω, (⨆ i ∈ I, ENNReal.ofReal (-Y i ω)) ∂μ := lintegral_iSup_abs_ofReal_le_add μ hY I
    _ ≤ ENNReal.ofReal (inhomSubgaussianConst * Real.sqrt T) +
          ENNReal.ofReal (inhomSubgaussianConst * Real.sqrt T) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * inhomSubgaussianConst * Real.sqrt T) := by
          rw [← ENNReal.ofReal_add hB hB]; congr 1; ring

/-- **Integrability of two-sided supremum** `⨆ i ∈ I, |Y i ω|` under inhomogeneous sub-Gaussian
upper and lower tail bounds. -/
theorem integrable_iSup_abs_of_tail
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {σ : ℕ → ℝ≥0} {I : Set ℕ} {T : ℝ}
    (hT : 0 ≤ T) (hσ : ∀ i ∈ I, (σ i : ℝ) ^ 2 * Real.log ((i : ℝ) + 2) ≤ T)
    (htail_pos : ∀ i ∈ I, ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ Y i ω} ≤
      if σ i = 0 then (if t = 0 then 1 else 0) else Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2)))
    (htail_neg : ∀ i ∈ I, ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ -Y i ω} ≤
      if σ i = 0 then (if t = 0 then 1 else 0) else Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2))) :
    Integrable (fun ω ↦ ⨆ i ∈ I, |Y i ω|) μ := by
  have h := (integrable_and_integral_iSup_posPart_le_of_lintegral_le
    (Y := fun i ω ↦ |Y i ω|) (fun i ↦ continuous_abs.measurable.comp (hY i))
    (mul_nonneg (mul_nonneg zero_le_two inhomSubgaussianConst_pos.le) (Real.sqrt_nonneg T))
    (lintegral_iSup_abs_le_two_mul_inhomSubgaussianConst_of_tail μ hY hT hσ
      htail_pos htail_neg)).1
  simpa only [abs_nonneg, max_eq_left] using h

/-- **Integrability of two-sided supremum** `⨆ i, |Y i ω|` under sub-Gaussian tails over `ℕ`. -/
theorem integrable_iSup_abs_of_tail_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {σ : ℕ → ℝ≥0} {T : ℝ}
    (hT : 0 ≤ T) (hσ : ∀ i, (σ i : ℝ) ^ 2 * Real.log ((i : ℝ) + 2) ≤ T)
    (htail_pos : ∀ i, ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ Y i ω} ≤
      if σ i = 0 then (if t = 0 then 1 else 0) else Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2)))
    (htail_neg : ∀ i, ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ -Y i ω} ≤
      if σ i = 0 then (if t = 0 then 1 else 0) else Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2))) :
    Integrable (fun ω ↦ ⨆ i, |Y i ω|) μ := by
  simpa only [Set.mem_univ, ciSup_pos] using
    integrable_iSup_abs_of_tail μ hY (I := Set.univ) hT (fun i _ ↦ hσ i)
      (fun i _ ↦ htail_pos i) (fun i _ ↦ htail_neg i)

/-- **Two-sided inhomogeneous sub-Gaussian maximal inequality**:
`∫ ω, (⨆ i ∈ I, |Y i ω|) ∂μ ≤ 2 * inhomSubgaussianConst * Real.sqrt T`. -/
theorem integral_iSup_abs_le_two_mul_inhomSubgaussianConst_of_tail
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {σ : ℕ → ℝ≥0} {I : Set ℕ} {T : ℝ}
    (hT : 0 ≤ T) (hσ : ∀ i ∈ I, (σ i : ℝ) ^ 2 * Real.log ((i : ℝ) + 2) ≤ T)
    (htail_pos : ∀ i ∈ I, ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ Y i ω} ≤
      if σ i = 0 then (if t = 0 then 1 else 0) else Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2)))
    (htail_neg : ∀ i ∈ I, ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ -Y i ω} ≤
      if σ i = 0 then (if t = 0 then 1 else 0) else Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2))) :
    ∫ ω, (⨆ i ∈ I, |Y i ω|) ∂μ ≤ 2 * inhomSubgaussianConst * Real.sqrt T := by
  have h := (integrable_and_integral_iSup_posPart_le_of_lintegral_le
    (Y := fun i ω ↦ |Y i ω|) (fun i ↦ continuous_abs.measurable.comp (hY i))
    (mul_nonneg (mul_nonneg zero_le_two inhomSubgaussianConst_pos.le) (Real.sqrt_nonneg T))
    (lintegral_iSup_abs_le_two_mul_inhomSubgaussianConst_of_tail μ hY hT hσ
      htail_pos htail_neg)).2.1
  simpa only [abs_nonneg, max_eq_left] using h

/-- **Two-sided inhomogeneous sub-Gaussian maximal inequality** over `ℕ`. -/
theorem integral_iSup_abs_le_two_mul_inhomSubgaussianConst_of_tail_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {σ : ℕ → ℝ≥0} {T : ℝ}
    (hT : 0 ≤ T) (hσ : ∀ i, (σ i : ℝ) ^ 2 * Real.log ((i : ℝ) + 2) ≤ T)
    (htail_pos : ∀ i, ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ Y i ω} ≤
      if σ i = 0 then (if t = 0 then 1 else 0) else Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2)))
    (htail_neg : ∀ i, ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ -Y i ω} ≤
      if σ i = 0 then (if t = 0 then 1 else 0) else Real.exp (-t ^ 2 / (2 * (σ i : ℝ) ^ 2))) :
    ∫ ω, (⨆ i, |Y i ω|) ∂μ ≤ 2 * inhomSubgaussianConst * Real.sqrt T := by
  simpa only [Set.mem_univ, ciSup_pos] using
    integral_iSup_abs_le_two_mul_inhomSubgaussianConst_of_tail μ hY (I := Set.univ) hT
      (fun i _ ↦ hσ i) (fun i _ ↦ htail_pos i) (fun i _ ↦ htail_neg i)

/-- **Integrability of two-sided supremum** `⨆ i ∈ I, |Y i ω|` under `HasSubgaussianMGF`. -/
theorem integrable_iSup_abs_of_hasSubgaussianMGF
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v : ℕ → ℝ≥0} {I : Set ℕ} {T : ℝ}
    (hT : 0 ≤ T) (hsg : ∀ i ∈ I, HasSubgaussianMGF (Y i) (v i) μ)
    (hv : ∀ i ∈ I, (v i : ℝ) * Real.log ((i : ℝ) + 2) ≤ T) :
    Integrable (fun ω ↦ ⨆ i ∈ I, |Y i ω|) μ :=
  integrable_iSup_abs_of_tail μ hY hT (σ := fun i ↦ NNReal.sqrt (v i))
    (fun i hi ↦ by rw [← NNReal.coe_pow, NNReal.sq_sqrt]; exact hv i hi)
    (fun i hi _ ht ↦ (hsg i hi).measureReal_ge_le_guarded ht)
    (fun i hi _ ht ↦ (hsg i hi).neg.measureReal_ge_le_guarded ht)

/-- **Integrability of two-sided supremum** `⨆ i, |Y i ω|` under `HasSubgaussianMGF`. -/
theorem integrable_iSup_abs_of_hasSubgaussianMGF_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v : ℕ → ℝ≥0} {T : ℝ} (hT : 0 ≤ T)
    (hsg : ∀ i, HasSubgaussianMGF (Y i) (v i) μ)
    (hv : ∀ i, (v i : ℝ) * Real.log ((i : ℝ) + 2) ≤ T) :
    Integrable (fun ω ↦ ⨆ i, |Y i ω|) μ := by
  simpa only [Set.mem_univ, ciSup_pos] using
    integrable_iSup_abs_of_hasSubgaussianMGF μ hY (I := Set.univ) hT
      (fun i _ ↦ hsg i) (fun i _ ↦ hv i)

/-- **Two-sided inhomogeneous sub-Gaussian maximal inequality under `HasSubgaussianMGF`**:
`∫ ω, (⨆ i ∈ I, |Y i ω|) ∂μ ≤ 2 * inhomSubgaussianConst * Real.sqrt T`. -/
theorem integral_iSup_abs_le_two_mul_inhomSubgaussianConst_of_hasSubgaussianMGF
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v : ℕ → ℝ≥0} {I : Set ℕ} {T : ℝ}
    (hT : 0 ≤ T) (hsg : ∀ i ∈ I, HasSubgaussianMGF (Y i) (v i) μ)
    (hv : ∀ i ∈ I, (v i : ℝ) * Real.log ((i : ℝ) + 2) ≤ T) :
    ∫ ω, (⨆ i ∈ I, |Y i ω|) ∂μ ≤ 2 * inhomSubgaussianConst * Real.sqrt T :=
  integral_iSup_abs_le_two_mul_inhomSubgaussianConst_of_tail μ hY hT
    (σ := fun i ↦ NNReal.sqrt (v i))
    (fun i hi ↦ by rw [← NNReal.coe_pow, NNReal.sq_sqrt]; exact hv i hi)
    (fun i hi _ ht ↦ (hsg i hi).measureReal_ge_le_guarded ht)
    (fun i hi _ ht ↦ (hsg i hi).neg.measureReal_ge_le_guarded ht)

/-- **Two-sided inhomogeneous sub-Gaussian maximal inequality under `HasSubgaussianMGF`**
over `ℕ`. -/
theorem integral_iSup_abs_le_two_mul_inhomSubgaussianConst_of_hasSubgaussianMGF_univ
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {v : ℕ → ℝ≥0} {T : ℝ} (hT : 0 ≤ T)
    (hsg : ∀ i, HasSubgaussianMGF (Y i) (v i) μ)
    (hv : ∀ i, (v i : ℝ) * Real.log ((i : ℝ) + 2) ≤ T) :
    ∫ ω, (⨆ i, |Y i ω|) ∂μ ≤ 2 * inhomSubgaussianConst * Real.sqrt T := by
  simpa only [Set.mem_univ, ciSup_pos] using
    integral_iSup_abs_le_two_mul_inhomSubgaussianConst_of_hasSubgaussianMGF μ hY (I := Set.univ) hT
      (fun i _ ↦ hsg i) (fun i _ ↦ hv i)

end SubGaussianMaximal

end ProbabilityTheory
