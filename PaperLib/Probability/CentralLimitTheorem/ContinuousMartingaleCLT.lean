module

public import PaperLib.Probability.Martingale.ContinuousMartingaleAsymptotics
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.CentralLimitTheorem.SequentialMartingaleLLN
import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LevyCharacterization.StoppedEstimate
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StoppedValue

/-!
# Mixed-Normal and Self-Normalized Gaussian Central Limit Theorems for Continuous Martingales

This module develops mixed-normal and self-normalized Gaussian central limit theorems for
continuous square-integrable real martingales `M` equipped with a continuous nondecreasing adapted
quadratic variation bracket `A` (`ProbabilityTheory.IsContinuousBracketMartingale`):

1. **Bounded-bracket complex exponential martingale**:
   - `ProbabilityTheory.IsContinuousBracketMartingale.martingale_cexp_bracket`: whenever `A ≤ K`
     uniformly, `t ↦ exp (i θ M_t + ½ θ² A_t)` is an `ℱ`-martingale for every `θ : ℝ`.
2. **Mixed-normal and Gaussian central limit theorems**:
   - Joint convergence in distribution
     `ProbabilityTheory.tendstoInDistribution_martingale_and_bracket` (and its initial-filtration
     form `ProbabilityTheory.tendstoInDistribution_martingale_and_bracket_of_iSup_zero`) showing
     `(M_n(T_n), A_n(T_n)) →^ℒ (η Z, η²)` when `A_n(T_n) → η²` in probability and `Z ~ N(0, 1)`.
   - Self-normalized mixed-normal ratio convergence
     `ProbabilityTheory.tendstoInDistribution_martingale_mixedNormal_ratio` (and
     `ProbabilityTheory.tendstoInDistribution_martingale_mixedNormal_ratio_of_ne_zero`), together
     with the Gaussian specializations
     `ProbabilityTheory.tendstoInDistribution_martingale_gaussian_ratio` and
     `ProbabilityTheory.tendstoInDistribution_martingale_stdNormal_ratio`.
3. **Non-vacuity witness on canonical Wiener space**:
   - `ProbabilityTheory.exists_continuousMartingaleCLT_nontrivial`.

## Main declarations

* `ProbabilityTheory.IsContinuousBracketMartingale.martingale_cexp_bracket`.
* `ProbabilityTheory.tendstoInDistribution_martingale_and_bracket`,
  `ProbabilityTheory.tendstoInDistribution_martingale_and_bracket_of_iSup_zero`,
  `ProbabilityTheory.tendstoInDistribution_martingale_mixedNormal_ratio`,
  `ProbabilityTheory.tendstoInDistribution_martingale_mixedNormal_ratio_of_ne_zero`,
  `ProbabilityTheory.tendstoInDistribution_martingale_gaussian_ratio`,
  `ProbabilityTheory.tendstoInDistribution_martingale_stdNormal_ratio`.
* `ProbabilityTheory.exists_continuousMartingaleCLT_nontrivial`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Private Grid Oscillation, Stopping, and Characteristic-Function Helpers -/

section PrivateHelpers

private def gridPt (s t : ℝ≥0) (n j : ℕ) : ℝ≥0 :=
  s + (j : ℝ≥0) * (t - s) / ((n + 1 : ℕ) : ℝ≥0)

private def gridOsc {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (n + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
    (fun j ↦ |X (gridPt s t n (j + 1)) ω - X (gridPt s t n j) ω|)

private def gridSumSq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (X (gridPt s t n (j + 1)) ω - X (gridPt s t n j) ω) ^ 2

private lemma gridPt_zero (s t : ℝ≥0) (n : ℕ) : gridPt s t n 0 = s := by simp [gridPt]

private lemma le_gridPt (s t : ℝ≥0) (n j : ℕ) : s ≤ gridPt s t n j := by
  rw [gridPt]; exact le_self_add

private lemma gridPt_top {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) : gridPt s t n (n + 1) = t := by
  rw [gridPt, mul_div_cancel_left₀ (t - s) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),
    add_tsub_cancel_of_le hst]

private lemma gridPt_mono (s t : ℝ≥0) (n : ℕ) : Monotone (gridPt s t n) :=
  fun _ _ hij ↦ by dsimp only [gridPt]; gcongr

private lemma tendsto_gridOsc_zero {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hf : Continuous (fun r ↦ X r ω)) {s t : ℝ≥0} (hst : s < t) :
    Tendsto (fun n : ℕ ↦ gridOsc X s t n ω) atTop (𝓝 0) := by
  have huc : UniformContinuousOn (fun r ↦ X r ω) (Set.Icc s t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) :
      Tendsto (fun n : ℕ ↦ ((t : ℝ) - s) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0)) δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hne_range : (Finset.range (n + 1)).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n)
  have hnonneg : 0 ≤ gridOsc X s t n ω :=
    (abs_nonneg _).trans (Finset.le_sup'
      (fun j ↦ |X (gridPt s t n (j + 1)) ω - X (gridPt s t n j) ω|)
      (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, gridOsc]
  refine (Finset.sup'_lt_iff hne_range).mpr fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have huj_mem : ∀ k ≤ n + 1, gridPt s t n k ∈ Set.Icc s t := fun k hk ↦
    ⟨le_gridPt s t n k, (gridPt_mono s t n hk).trans_eq (gridPt_top hst.le n)⟩
  have hdist : dist (gridPt s t n (j + 1)) (gridPt s t n j) < δ := by
    have hle : gridPt s t n j ≤ gridPt s t n (j + 1) := gridPt_mono s t n (Nat.le_succ j)
    have hdiff : ((gridPt s t n (j + 1) : ℝ) - (gridPt s t n j : ℝ)) =
        ((t : ℝ) - s) / ((n + 1 : ℕ) : ℝ) := by
      dsimp only [gridPt]; push_cast [NNReal.coe_sub hst.le]; ring
    have hn_dist := hN n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_pos (div_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)) (by positivity))] at hn_dist
    rwa [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)), hdiff]
  simpa only [Real.dist_eq] using hosc (gridPt s t n (j + 1)) (huj_mem (j + 1) hj)
    (gridPt s t n j) (huj_mem j (Nat.le_of_lt hj)) hdist

private lemma gridOsc_bounds {Ω : Type*} {Y : ℝ≥0 → Ω → ℝ} {B : ℝ}
    (hYb : ∀ r ω, |Y r ω| ≤ B) (s t : ℝ≥0) (n : ℕ) (ω : Ω) :
    0 ≤ gridOsc Y s t n ω ∧ gridOsc Y s t n ω ≤ 2 * B :=
  ⟨(abs_nonneg _).trans (Finset.le_sup'
      (fun j ↦ |Y (gridPt s t n (j + 1)) ω - Y (gridPt s t n j) ω|)
      (Finset.mem_range.mpr (Nat.zero_lt_succ n))),
    Finset.sup'_le _ _ fun j _ ↦
      (abs_sub _ _).trans (by linarith [hYb (gridPt s t n (j + 1)) ω, hYb (gridPt s t n j) ω])⟩

private lemma tendsto_integral_gridOsc_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (hadpY : StronglyAdapted ℱ Y) (hcY : ∀ ω, Continuous (fun r ↦ Y r ω))
    {B : ℝ} (hYb : ∀ r ω, |Y r ω| ≤ B) {s t : ℝ≥0} (hst : s < t) :
    Tendsto (fun n ↦ ∫ ω, gridOsc Y s t n ω ∂P) atTop (𝓝 0) ∧
      (∀ n, Integrable (gridOsc Y s t n) P) ∧
      (∀ n, Integrable (fun ω ↦ gridOsc Y s t n ω ^ 2) P) ∧
      Tendsto (fun n ↦ ∫ ω, gridOsc Y s t n ω ^ 2 ∂P) atTop (𝓝 0) := by
  have hosc_meas : ∀ n, Measurable (gridOsc Y s t n) := fun n ↦ by
    have heq : gridOsc Y s t n = (Finset.range (n + 1)).sup'
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
        (fun j ω ↦ |Y (gridPt s t n (j + 1)) ω - Y (gridPt s t n j) ω|) := by
      ext ω; rw [gridOsc, Finset.sup'_apply]
    have hY_meas : ∀ k, Measurable (Y (gridPt s t n k)) := fun k ↦
      ((hadpY (gridPt s t n k)).mono (ℱ.le (gridPt s t n k))).measurable
    rw [heq]
    exact Finset.measurable_sup' _ fun j _ ↦
      continuous_abs.measurable.comp ((hY_meas (j + 1)).sub (hY_meas j))
  have hosc_norm : ∀ n ω, ‖gridOsc Y s t n ω‖ ≤ 2 * B := fun n ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (gridOsc_bounds hYb s t n ω).1]
    exact (gridOsc_bounds hYb s t n ω).2
  have hosc_sq_bnd : ∀ n ω, ‖gridOsc Y s t n ω ^ 2‖ ≤ 4 * B ^ 2 := fun n ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : |gridOsc Y s t n ω| ≤ |2 * B| := by
      rw [abs_of_nonneg (gridOsc_bounds hYb s t n ω).1]
      exact (gridOsc_bounds hYb s t n ω).2.trans (le_abs_self _)
    exact (sq_le_sq.mpr h1).trans_eq (by ring)
  refine ⟨?_, fun n ↦ Integrable.of_bound (hosc_meas n).aestronglyMeasurable (2 * B)
      (.of_forall (hosc_norm n)),
    fun n ↦ Integrable.of_bound ((hosc_meas n).pow_const 2).aestronglyMeasurable (4 * B ^ 2)
      (.of_forall (hosc_sq_bnd n)), ?_⟩
  · simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (μ := P) (fun _ ↦ 2 * B)
        (fun n ↦ (hosc_meas n).aestronglyMeasurable) (integrable_const _)
        (fun n ↦ .of_forall (hosc_norm n)) (.of_forall fun ω ↦ tendsto_gridOsc_zero (hcY ω) hst)
  · have hraw := tendsto_integral_of_dominated_convergence (μ := P) (fun _ ↦ 4 * B ^ 2)
      (fun n ↦ ((hosc_meas n).pow_const 2).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall (hosc_sq_bnd n))
      (.of_forall fun ω ↦ by simpa using (tendsto_gridOsc_zero (hcY ω) hst).pow 2)
    simpa only [integral_const, smul_zero] using hraw

private lemma tendsto_integral_osc_mul_sumSq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hMX : Martingale X ℱ P) (hcX : ∀ ω, Continuous (fun r ↦ X r ω))
    {R : ℝ} (hXb : ∀ r ω, |X r ω| ≤ R) {s t : ℝ≥0} (hst : s < t) :
    Tendsto (fun n ↦ ∫ ω, gridOsc X s t n ω * gridSumSq X s t n ω ∂P) atTop (𝓝 0) ∧
      (∀ n, Integrable (fun ω ↦ gridOsc X s t n ω * gridSumSq X s t n ω) P) := by
  obtain ⟨_, hint_osc, hint_osc2, hosc_sq_tendsto⟩ :=
    tendsto_integral_gridOsc_zero (P := P) hMX.stronglyAdapted hcX hXb hst
  have hsumSq_meas : ∀ n, Measurable (gridSumSq X s t n) := fun n ↦
    Finset.measurable_sum _ fun j _ ↦
      ((((hMX.stronglyMeasurable _).mono (ℱ.le _)).sub
        ((hMX.stronglyMeasurable _).mono (ℱ.le _))).measurable.pow_const 2)
  have hsumSq_bnd : ∀ n ω, 0 ≤ gridSumSq X s t n ω ∧
      gridSumSq X s t n ω ≤ (n + 1 : ℝ) * (4 * R ^ 2) := fun n ω ↦ by
    refine ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩
    calc ∑ j ∈ Finset.range (n + 1), (X (gridPt s t n (j + 1)) ω - X (gridPt s t n j) ω) ^ 2
        ≤ ∑ _ ∈ Finset.range (n + 1), (4 * R ^ 2 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          have hjb : |X (gridPt s t n (j + 1)) ω - X (gridPt s t n j) ω| ≤ 2 * R :=
            (abs_sub _ _).trans (by linarith [hXb (gridPt s t n (j + 1)) ω, hXb (gridPt s t n j) ω])
          linarith [sq_le_sq.mpr (hjb.trans (le_abs_self _))]
      _ = (n + 1 : ℝ) * (4 * R ^ 2) := by simp
  have hint_prod : ∀ n, Integrable (fun ω ↦ gridOsc X s t n ω * gridSumSq X s t n ω) P := fun n ↦
    Integrable.of_bound ((hint_osc n).aestronglyMeasurable.mul (hsumSq_meas n).aestronglyMeasurable)
      (2 * R * ((n + 1 : ℝ) * (4 * R ^ 2))) (.of_forall fun ω ↦ by
        have hb := gridOsc_bounds hXb s t n ω
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 (hsumSq_bnd n ω).1)]
        exact mul_le_mul hb.2 (hsumSq_bnd n ω).2 (hsumSq_bnd n ω).1 (by linarith [hb.1, hb.2]))
  refine ⟨?_, hint_prod⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := ε / (2 * (6 * R ^ 4 + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (by simpa using hosc_sq_tendsto.const_mul (4 * δ)⁻¹ :
      Tendsto (fun n ↦ (4 * δ)⁻¹ * ∫ ω, gridOsc X s t n ω ^ 2 ∂P) atTop (𝓝 0))
    (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hint_sumSq2 : Integrable (fun ω ↦ gridSumSq X s t n ω ^ 2) P :=
    Integrable.of_bound ((hsumSq_meas n).pow_const 2).aestronglyMeasurable
      (((n + 1 : ℝ) * (4 * R ^ 2)) ^ 2) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hsumSq_bnd n ω).1 (hsumSq_bnd n ω).2 2)
  have hyoung : ∫ ω, gridOsc X s t n ω * gridSumSq X s t n ω ∂P ≤
      (4 * δ)⁻¹ * (∫ ω, gridOsc X s t n ω ^ 2 ∂P) + δ * (∫ ω, gridSumSq X s t n ω ^ 2 ∂P) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint_osc2 n).const_mul _) (hint_sumSq2.const_mul _)]
    refine integral_mono (hint_prod n) (((hint_osc2 n).const_mul _).add (hint_sumSq2.const_mul _))
      fun ω ↦ ?_
    have h4δ : 4 * δ ≠ 0 := by positivity
    have halg : (4 * δ)⁻¹ * gridOsc X s t n ω ^ 2 + δ * gridSumSq X s t n ω ^ 2 -
        gridOsc X s t n ω * gridSumSq X s t n ω =
        (4 * δ)⁻¹ * (gridOsc X s t n ω - 2 * δ * gridSumSq X s t n ω) ^ 2 := by
      have h1 : (4 * δ)⁻¹ * ((4 * δ) * δ * gridSumSq X s t n ω ^ 2) =
          δ * gridSumSq X s t n ω ^ 2 := by
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h4δ, one_mul]
      have h2 : (4 * δ)⁻¹ * ((4 * δ) * (gridOsc X s t n ω * gridSumSq X s t n ω)) =
          gridOsc X s t n ω * gridSumSq X s t n ω := by
        rw [← mul_assoc, inv_mul_cancel₀ h4δ, one_mul]
      calc (4 * δ)⁻¹ * gridOsc X s t n ω ^ 2 + δ * gridSumSq X s t n ω ^ 2 -
            gridOsc X s t n ω * gridSumSq X s t n ω
          = (4 * δ)⁻¹ * (gridOsc X s t n ω ^ 2 + (4 * δ) * δ * gridSumSq X s t n ω ^ 2 -
              (4 * δ) * (gridOsc X s t n ω * gridSumSq X s t n ω)) := by
            rw [mul_sub, mul_add, h1, h2]
        _ = (4 * δ)⁻¹ * (gridOsc X s t n ω - 2 * δ * gridSumSq X s t n ω) ^ 2 := by ring
    linarith [show 0 ≤ (4 * δ)⁻¹ * (gridOsc X s t n ω - 2 * δ * gridSumSq X s t n ω) ^ 2 by
      positivity]
  have hterm1 : (4 * δ)⁻¹ * ∫ ω, gridOsc X s t n ω ^ 2 ∂P < ε / 2 := by
    have hn' := hN n hn
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))] at hn'
  have hterm2 : δ * ∫ ω, gridSumSq X s t n ω ^ 2 ∂P < ε / 2 :=
    (mul_le_mul_of_nonneg_left (integral_sq_sum_sub_sq_le hMX hXb (gridPt_mono s t n) n)
      hδ.le).trans_lt (by
      have : δ * (6 * R ^ 4 + 1) = ε / 2 := by
        dsimp only [δ]; rw [← div_div, div_mul_cancel₀ _ (by positivity)]
      nlinarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (integral_nonneg fun ω ↦ mul_nonneg (gridOsc_bounds hXb s t n ω).1 (hsumSq_bnd n ω).1)]
  linarith

private lemma norm_cexp_bracket_le (θ x a K : ℝ) (haK : a ≤ K) :
    ‖Complex.exp (Complex.I * θ * x + (1 / 2 : ℂ) * θ ^ 2 * a)‖ ≤ Real.exp (θ ^ 2 * K / 2) := by
  have heq : Complex.I * θ * x + (1 / 2 : ℂ) * θ ^ 2 * a =
      Complex.I * ((θ * x : ℝ) : ℂ) + ((θ ^ 2 * a / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [heq, Complex.norm_exp]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.ofReal_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_add]
  exact Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left haK (sq_nonneg θ)) zero_le_two)

private lemma stronglyAdapted_stoppedProcess_of_continuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    (hadpY : StronglyAdapted ℱ Y) (hcY : ∀ ω, Continuous (fun r ↦ Y r ω))
    (hτ : IsStoppingTime ℱ τ) :
    StronglyAdapted ℱ (stoppedProcess Y τ) :=
  ((StronglyAdapted.isStronglyPredictable_of_continuous hadpY hcY
    ).isStronglyProgressive.stoppedProcess hτ).stronglyAdapted

private lemma le_hittingAfter_Ici_of_lt {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (fun r ↦ A r ω)) (hmono : Monotone (fun r ↦ A r ω))
    {T : ℝ≥0} {L : ℝ} (hLT : A T ω < L) :
    (T : WithTop ℝ≥0) ≤ hittingAfter A (Set.Ici L) 0 ω := by
  by_contra! hlt
  cases hτ : hittingAfter A (Set.Ici L) 0 ω with
  | top => rw [hτ] at hlt; exact not_top_lt hlt
  | coe c =>
    have hc_le : hittingAfter A (Set.Ici L) 0 ω ≤ (c : WithTop ℝ≥0) := hτ.le
    rw [IsClosed.hittingAfter_le_iff isClosed_Ici hcont] at hc_le
    obtain ⟨u, huc, huk⟩ := hc_le
    exact not_lt_of_ge
      (huk.trans (hmono (huc.2.trans (WithTop.coe_le_coe.mp ((hτ ▸ hlt).le))))) hLT

private lemma setIntegral_stopped_cexp_bracket_sub_eq_zero_of_le_start
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P) {s t : ℝ≥0} (hst : s < t)
    (hAs : ∀ r ω, A r ω ≤ (s : ℝ))
    (θ : ℝ) {R : ℝ} (hR : 0 < R) {E : Set Ω} (hE : MeasurableSet[ℱ s] E) :
    let τ : Ω → WithTop ℝ≥0 := hittingAfter (fun r ω ↦ |M r ω|) (Set.Ici R) 0
    let X : ℝ≥0 → Ω → ℝ := stoppedProcess M τ
    let AK : ℝ≥0 → Ω → ℝ := stoppedProcess A τ
    let Z : ℝ≥0 → Ω → ℂ := fun r ω ↦
      Complex.exp (Complex.I * θ * X r ω + (1 / 2 : ℂ) * θ ^ 2 * AK r ω)
    ∫ ω in E, (Z t ω - Z s ω) ∂P = 0 := by
  intro τ X AK Z
  have hτ : IsStoppingTime ℱ τ :=
    Adapted.isStoppingTime_hittingAfter_of_isClosed
      (fun r ↦ continuous_abs.measurable.comp (h.martingale.stronglyAdapted r).measurable)
      (fun ω ↦ (h.continuous_left ω).abs) isClosed_Ici 0
  have hMX : Martingale X ℱ P :=
    Martingale.stoppedProcess_of_continuous h.martingale h.continuous_left hτ
  have hMXsq : Martingale (fun r ω ↦ X r ω ^ 2 - AK r ω) ℱ P :=
    Martingale.stoppedProcess_of_continuous h.martingale_sq_sub
      (fun ω ↦ ((h.continuous_left ω).pow 2).sub (h.continuous_right ω)) hτ
  have hadpAK : StronglyAdapted ℱ AK :=
    stronglyAdapted_stoppedProcess_of_continuous
      (fun r ↦ (h.adapted_right r).stronglyMeasurable) h.continuous_right hτ
  have hcX : ∀ ω, Continuous (fun r ↦ X r ω) :=
    fun ω ↦ continuous_stoppedProcess (h.continuous_left ω) τ
  have hcAK : ∀ ω, Continuous (fun r ↦ AK r ω) :=
    fun ω ↦ continuous_stoppedProcess (h.continuous_right ω) τ
  have hXb : ∀ r ω, |X r ω| ≤ R :=
    abs_stoppedProcess_hittingAfter_Ici_le h.continuous_left h.eval_zero_left hR
  have hAK_abs : ∀ r ω, |AK r ω| ≤ (s : ℝ) := fun r ω ↦ by
    have hnonneg : 0 ≤ AK r ω := h.nonneg_right _ ω
    rw [abs_of_nonneg hnonneg]; exact hAs _ ω
  have hadpZ : StronglyAdapted ℱ Z := fun r ↦
    Continuous.comp_stronglyMeasurable (g := fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * θ * p.1 + (1 / 2 : ℂ) * θ ^ 2 * p.2)) (by fun_prop)
      ((hMX.stronglyMeasurable r).prodMk (hadpAK r))
  let B₀ : ℝ := θ ^ 2 * (s : ℝ) / 2
  let C : ℝ := Real.exp B₀
  have hCpos : 0 < C := Real.exp_pos B₀
  have hZb : ∀ r ω, ‖Z r ω‖ ≤ C :=
    fun r ω ↦ norm_cexp_bracket_le θ (X r ω) (AK r ω) (s : ℝ) (hAs _ ω)
  obtain ⟨hoscX_tendsto, hint_oscX, _, _⟩ :=
    tendsto_integral_gridOsc_zero (P := P) hMX.stronglyAdapted hcX hXb hst
  obtain ⟨hoscA_tendsto, hint_oscA, _, _⟩ :=
    tendsto_integral_gridOsc_zero (P := P) hadpAK hcAK hAK_abs hst
  obtain ⟨hprod_osc_tendsto, hint_prod⟩ := tendsto_integral_osc_mul_sumSq hMX hcX hXb hst
  let E₀ : ℝ := Real.exp (2 * |θ| * R)
  let c₁ : ℝ := C * (|θ| ^ 3 * E₀)
  let c₂ : ℝ := (C ^ 2 * (θ ^ 4 / 4)) * (s : ℝ)
  let c₃ : ℝ := (C ^ 2 * |θ| ^ 3 * E₀ / 2) * (s : ℝ)
  have hmain_le : ∀ n : ℕ, ‖∫ ω in E, (Z t ω - Z s ω) ∂P‖ ≤
      c₁ * (∫ ω, gridOsc X s t n ω * gridSumSq X s t n ω ∂P) +
        c₂ * (∫ ω, gridOsc AK s t n ω ∂P) + c₃ * (∫ ω, gridOsc X s t n ω ∂P) := by
    intro n
    let Δ : ℕ → Ω → ℝ := fun j ω ↦ X (gridPt s t n (j + 1)) ω - X (gridPt s t n j) ω
    let η : ℕ → Ω → ℝ := fun j ω ↦ AK (gridPt s t n (j + 1)) ω - AK (gridPt s t n j) ω
    let Mterm : ℕ → Ω → ℂ := fun j ω ↦
      Z (gridPt s t n j) ω * (Complex.I * θ * (Δ j ω : ℂ) -
        (1 / 2 : ℂ) * θ ^ 2 * ((Δ j ω ^ 2 - η j ω : ℝ) : ℂ))
    let Rterm : ℕ → Ω → ℂ := fun j ω ↦
      Z (gridPt s t n (j + 1)) ω - Z (gridPt s t n j) ω - Mterm j ω
    have hZ_int : ∀ k, Integrable (Z (gridPt s t n k)) P := fun k ↦
      Integrable.of_bound ((hadpZ _).mono (ℱ.le _)).aestronglyMeasurable C (.of_forall (hZb _))
    have hM_int : ∀ j ∈ Finset.range (n + 1), Integrable (Mterm j) P := fun j _ ↦ by
      have hΔ_sm : StronglyMeasurable (Δ j) :=
        ((hMX.stronglyMeasurable _).mono (ℱ.le _)).sub ((hMX.stronglyMeasurable _).mono (ℱ.le _))
      have hη_sm : StronglyMeasurable (η j) :=
        ((hadpAK _).mono (ℱ.le _)).sub ((hadpAK _).mono (ℱ.le _))
      refine Integrable.of_bound
        (((hadpZ _).mono (ℱ.le _)).mul ((stronglyMeasurable_const.mul
          (Complex.continuous_ofReal.comp_stronglyMeasurable hΔ_sm)).sub
            (stronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_stronglyMeasurable
              ((hΔ_sm.pow 2).sub hη_sm))))).aestronglyMeasurable
        (C * (|θ| * (2 * R) + (1 / 2 : ℝ) * θ ^ 2 * (4 * R ^ 2 + 2 * (s : ℝ))))
        (.of_forall fun ω ↦ ?_)
      have hΔb : |Δ j ω| ≤ 2 * R :=
        (abs_sub _ _).trans (by linarith [hXb (gridPt s t n (j + 1)) ω, hXb (gridPt s t n j) ω])
      have hηb : |η j ω| ≤ 2 * (s : ℝ) := (abs_sub _ _).trans
        (by linarith [hAK_abs (gridPt s t n (j + 1)) ω, hAK_abs (gridPt s t n j) ω])
      refine (norm_mul_le _ _).trans (mul_le_mul (hZb _ ω)
        ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hCpos.le)
      · simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hΔb (abs_nonneg θ)
      · simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_ofNat, sq_abs]
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
        rw [abs_of_nonneg (sq_nonneg _)]; linarith [sq_le_sq.mpr (hΔb.trans (le_abs_self _))]
    have hR_int : ∀ j ∈ Finset.range (n + 1), Integrable (Rterm j) P := fun j hj ↦
      ((hZ_int (j + 1)).sub (hZ_int j)).sub (hM_int j hj)
    have hint_Rsum : ∫ ω in E, (Z t ω - Z s ω) ∂P =
        ∫ ω in E, (∑ j ∈ Finset.range (n + 1), Rterm j ω) ∂P := by
      have htel : ∀ ω, Z t ω - Z s ω = ∑ j ∈ Finset.range (n + 1), (Mterm j ω + Rterm j ω) := by
        intro ω
        have hMR : ∀ j, Mterm j ω + Rterm j ω = Z (gridPt s t n (j + 1)) ω - Z (gridPt s t n j) ω :=
          fun _ ↦ by dsimp only [Rterm]; ring
        simp_rw [hMR, Finset.sum_range_sub (fun j ↦ Z (gridPt s t n j) ω)]
        rw [gridPt_top hst.le n, gridPt_zero s t n]
      have hMR_int : ∀ j ∈ Finset.range (n + 1),
          Integrable (fun ω ↦ Mterm j ω + Rterm j ω) (P.restrict E) :=
        fun j hj ↦ ((hM_int j hj).add (hR_int j hj)).integrableOn
      simp_rw [htel]
      rw [integral_finsetSum (Finset.range (n + 1)) hMR_int,
        integral_finsetSum (Finset.range (n + 1)) fun j hj ↦ (hR_int j hj).integrableOn]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [integral_add (hM_int j hj).integrableOn (hR_int j hj).integrableOn,
          setIntegral_stopped_step_martingale_eq_zero hMX hMXsq hadpAK hadpZ hCpos hXb
            (gridPt_mono s t n (Nat.le_succ j))
            (fun r _ ω ↦ (hAK_abs r ω).trans (NNReal.coe_le_coe.mpr (le_gridPt s t n (j + 1))))
            (hZb _) θ (ℱ.le s E hE) (ℱ.mono (le_gridPt s t n j) E hE), zero_add]
    have hη_nonneg : ∀ j ω, 0 ≤ η j ω := fun j ω ↦ by
      have hle : (min (gridPt s t n j : WithTop ℝ≥0) (τ ω)).untopA ≤
          (min (gridPt s t n (j + 1) : WithTop ℝ≥0) (τ ω)).untopA := by
        have hm := min_le_min_right (τ ω)
          (WithTop.coe_le_coe.mpr (gridPt_mono s t n (Nat.le_succ j)))
        cases h1 : min (gridPt s t n j : WithTop ℝ≥0) (τ ω) with
        | top => rw [h1] at hm; rw [top_le_iff.mp hm]
        | coe r₁ =>
          cases h2 : min (gridPt s t n (j + 1) : WithTop ℝ≥0) (τ ω) with
          | top =>
            have hleT : min (gridPt s t n (j + 1) : WithTop ℝ≥0) (τ ω) ≤
                (gridPt s t n (j + 1) : WithTop ℝ≥0) := min_le_left _ _
            rw [h2] at hleT; exact absurd hleT (WithTop.not_top_le_coe _)
          | coe r₂ => rw [h1, h2] at hm; exact WithTop.coe_le_coe.mp hm
      exact sub_nonneg.mpr (h.monotone_right ω hle)
    have hR_bnd : ∀ j ∈ Finset.range (n + 1), ∀ ω,
        ‖Rterm j ω‖ ≤ c₁ * (gridOsc X s t n ω * Δ j ω ^ 2) +
          (C ^ 2 * (θ ^ 4 / 4)) * (η j ω ^ 2) +
          (C ^ 2 * |θ| ^ 3 * E₀ / 2) * (gridOsc X s t n ω * η j ω) := fun j hj ω ↦ by
      have hR_eq : Rterm j ω = Z (gridPt s t n j) ω *
          (Complex.exp (Complex.I * θ * Δ j ω + (1 / 2 : ℂ) * θ ^ 2 * η j ω) - 1 -
            (Complex.I * θ * Δ j ω - (1 / 2 : ℂ) * θ ^ 2 * (Δ j ω ^ 2 - η j ω))) := by
        have hZstep : Z (gridPt s t n (j + 1)) ω = Z (gridPt s t n j) ω *
            Complex.exp (Complex.I * θ * Δ j ω + (1 / 2 : ℂ) * θ ^ 2 * η j ω) := by
          simp only [Z, Δ, η, ← Complex.exp_add]; congr 1; push_cast; ring
        dsimp only [Rterm, Mterm]; rw [hZstep]; push_cast; ring
      have hyB : (1 / 2 : ℝ) * θ ^ 2 * η j ω ≤ B₀ := by
        have hηs : η j ω ≤ (s : ℝ) := by
          dsimp only [η, AK, stoppedProcess]
          linarith [hAs (min (gridPt s t n (j + 1) : WithTop ℝ≥0) (τ ω)).untopA ω,
            h.nonneg_right (min (gridPt s t n j : WithTop ℝ≥0) (τ ω)).untopA ω]
        dsimp only [B₀]; nlinarith [sq_nonneg θ]
      rw [hR_eq]
      exact norm_stopped_exp_remainder_le (K := R) (osc := gridOsc X s t n ω)
        (mesh := η j ω) (hZb _ ω)
        ((abs_sub _ _).trans (by linarith [hXb (gridPt s t n (j + 1)) ω, hXb (gridPt s t n j) ω]))
        (Finset.le_sup' (fun k ↦ |Δ k ω|) hj) (hη_nonneg j ω) le_rfl hyB
    have hsum_R_le : ∀ ω, ‖∑ j ∈ Finset.range (n + 1), Rterm j ω‖ ≤
        c₁ * (gridOsc X s t n ω * gridSumSq X s t n ω) +
          c₂ * gridOsc AK s t n ω + c₃ * gridOsc X s t n ω := fun ω ↦ by
      have hη_sum : ∑ j ∈ Finset.range (n + 1), η j ω ≤ (s : ℝ) := by
        dsimp only [η, AK, stoppedProcess]
        rw [Finset.sum_range_sub (fun j ↦ A (min (gridPt s t n j : WithTop ℝ≥0) (τ ω)).untopA ω),
          gridPt_top hst.le n, gridPt_zero s t n]
        linarith [hAs (min (t : WithTop ℝ≥0) (τ ω)).untopA ω,
          h.nonneg_right (min (s : WithTop ℝ≥0) (τ ω)).untopA ω]
      have hη_sq_sum : ∑ j ∈ Finset.range (n + 1), η j ω ^ 2 ≤ (s : ℝ) * gridOsc AK s t n ω :=
        (Finset.sum_le_sum fun j hj ↦ (sq (η j ω)).trans_le (mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (Finset.le_sup' (fun k ↦ |η k ω|) hj)) (hη_nonneg j ω))).trans
          ((Finset.mul_sum _ _ _).symm.le.trans ((mul_le_mul_of_nonneg_left hη_sum
            (gridOsc_bounds hAK_abs s t n ω).1).trans_eq (mul_comm _ _)))
      calc ‖∑ j ∈ Finset.range (n + 1), Rterm j ω‖
          ≤ ∑ j ∈ Finset.range (n + 1), ‖Rterm j ω‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (n + 1), (c₁ * (gridOsc X s t n ω * Δ j ω ^ 2) +
              (C ^ 2 * (θ ^ 4 / 4)) * (η j ω ^ 2) +
              (C ^ 2 * |θ| ^ 3 * E₀ / 2) * (gridOsc X s t n ω * η j ω)) :=
            Finset.sum_le_sum fun j hj ↦ hR_bnd j hj ω
        _ = c₁ * (gridOsc X s t n ω * gridSumSq X s t n ω) +
              (C ^ 2 * (θ ^ 4 / 4)) * (∑ j ∈ Finset.range (n + 1), η j ω ^ 2) +
              (C ^ 2 * |θ| ^ 3 * E₀ / 2) * gridOsc X s t n ω *
                (∑ j ∈ Finset.range (n + 1), η j ω) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, gridSumSq, Δ]; ring
        _ ≤ c₁ * (gridOsc X s t n ω * gridSumSq X s t n ω) +
              c₂ * gridOsc AK s t n ω + c₃ * gridOsc X s t n ω := by
            have h1 := mul_le_mul_of_nonneg_left hη_sq_sum
              (by positivity : 0 ≤ C ^ 2 * (θ ^ 4 / 4))
            have h2 := mul_le_mul_of_nonneg_left hη_sum
              (mul_nonneg (by positivity : 0 ≤ C ^ 2 * |θ| ^ 3 * E₀ / 2)
                (gridOsc_bounds hXb s t n ω).1)
            dsimp only [c₂, c₃]; linarith
    have hint1 : Integrable (fun ω ↦ c₁ * (gridOsc X s t n ω * gridSumSq X s t n ω) +
        c₂ * gridOsc AK s t n ω) P :=
      ((hint_prod n).const_mul c₁).add ((hint_oscA n).const_mul c₂)
    rw [hint_Rsum]
    calc ‖∫ ω in E, (∑ j ∈ Finset.range (n + 1), Rterm j ω) ∂P‖
        ≤ ∫ ω in E, ‖∑ j ∈ Finset.range (n + 1), Rterm j ω‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ‖∑ j ∈ Finset.range (n + 1), Rterm j ω‖ ∂P :=
          setIntegral_le_integral ((integrable_finsetSum _ fun j hj ↦ hR_int j hj).norm)
            (.of_forall fun _ ↦ norm_nonneg _)
      _ ≤ ∫ ω, (c₁ * (gridOsc X s t n ω * gridSumSq X s t n ω) +
            c₂ * gridOsc AK s t n ω + c₃ * gridOsc X s t n ω) ∂P :=
          integral_mono ((integrable_finsetSum _ fun j hj ↦ hR_int j hj).norm)
            (hint1.add ((hint_oscX n).const_mul c₃)) hsum_R_le
      _ = c₁ * (∫ ω, gridOsc X s t n ω * gridSumSq X s t n ω ∂P) +
            c₂ * (∫ ω, gridOsc AK s t n ω ∂P) + c₃ * (∫ ω, gridOsc X s t n ω ∂P) := by
          rw [integral_add hint1 ((hint_oscX n).const_mul c₃),
            integral_add ((hint_prod n).const_mul c₁) ((hint_oscA n).const_mul c₂),
            integral_const_mul, integral_const_mul, integral_const_mul]
  have hlim_rhs : Tendsto (fun n ↦
      c₁ * (∫ ω, gridOsc X s t n ω * gridSumSq X s t n ω ∂P) +
        c₂ * (∫ ω, gridOsc AK s t n ω ∂P) + c₃ * (∫ ω, gridOsc X s t n ω ∂P))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((hprod_osc_tendsto.const_mul c₁).add (hoscA_tendsto.const_mul c₂)).add
        (hoscX_tendsto.const_mul c₃)
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto'
    (tendsto_const_nhds (x := ‖∫ ω in E, (Z t ω - Z s ω) ∂P‖)) hlim_rhs hmain_le)

private lemma setIntegral_cexp_bracket_eq_of_pos_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P) {K : ℝ} (hAK : ∀ r ω, A r ω ≤ K)
    (θ : ℝ) {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) {E : Set Ω} (hE : MeasurableSet[ℱ s] E) :
    ∫ ω in E, Complex.exp (Complex.I * θ * M t ω + (1 / 2 : ℂ) * θ ^ 2 * A t ω) ∂P =
      ∫ ω in E, Complex.exp (Complex.I * θ * M s ω + (1 / 2 : ℂ) * θ ^ 2 * A s ω) ∂P := by
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · rfl
  let K₀ : ℝ := max K 0
  have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  let c : ℝ := max 1 (K₀ / (s : ℝ))
  have hc_pos : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  let M' : ℝ≥0 → Ω → ℝ := fun r ω ↦ (√c)⁻¹ * M r ω
  let A' : ℝ≥0 → Ω → ℝ := fun r ω ↦ c⁻¹ * A r ω
  let θ' : ℝ := θ * √c
  have h' : IsContinuousBracketMartingale ℱ M' A' P := by
    have hsq_inv : ((√c)⁻¹) ^ 2 = c⁻¹ := by rw [inv_pow, Real.sq_sqrt hc_pos.le]
    simpa only [M', A', hsq_inv] using h.smul (√c)⁻¹
  have hA'_le_s : ∀ r ω, A' r ω ≤ (s : ℝ) := fun r ω ↦ by
    have h1 : A r ω ≤ K₀ := (hAK r ω).trans (le_max_left K 0)
    have h2 : K₀ ≤ c * (s : ℝ) := (div_le_iff₀ hs_pos).mp (le_max_right _ _)
    dsimp only [A']; rw [inv_mul_eq_div, div_le_iff₀ hc_pos]; linarith
  have hZ_eq : ∀ r ω,
      Complex.exp (Complex.I * θ * M r ω + (1 / 2 : ℂ) * θ ^ 2 * A r ω) =
        Complex.exp (Complex.I * θ' * M' r ω + (1 / 2 : ℂ) * θ' ^ 2 * A' r ω) := fun r ω ↦ by
    congr 1; dsimp only [M', A', θ']; push_cast
    have hsqrt_ne : (√c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc_pos).ne'
    have hsq_c : (√c : ℂ) ^ 2 = (c : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hc_pos.le]
    have h1 : (√c : ℂ) * (√c : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hsqrt_ne
    have h2 : (√c : ℂ) ^ 2 * (c : ℂ)⁻¹ = 1 := by
      rw [hsq_c]; exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne')
    linear_combination (-Complex.I * (θ : ℂ) * (M r ω : ℂ)) * h1 +
      (-(1 / 2 : ℂ) * (θ : ℂ) ^ 2 * (A r ω : ℂ)) * h2
  let Z : ℝ≥0 → Ω → ℂ := fun r ω ↦
    Complex.exp (Complex.I * θ' * M' r ω + (1 / 2 : ℂ) * θ' ^ 2 * A' r ω)
  let C : ℝ := Real.exp (θ' ^ 2 * (s : ℝ) / 2)
  have hadpZ : StronglyAdapted ℱ Z := fun r ↦
    Continuous.comp_stronglyMeasurable (g := fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * θ' * p.1 + (1 / 2 : ℂ) * θ' ^ 2 * p.2)) (by fun_prop)
      ((h'.martingale.stronglyAdapted r).prodMk (h'.adapted_right r).stronglyMeasurable)
  have hZb : ∀ r ω, ‖Z r ω‖ ≤ C := fun r ω ↦
    norm_cexp_bracket_le θ' (M' r ω) (A' r ω) (s : ℝ) (hA'_le_s r ω)
  have hintZ : ∀ r, Integrable (Z r) P := fun r ↦
    Integrable.of_bound ((hadpZ r).mono (ℱ.le r)).aestronglyMeasurable C (.of_forall (hZb r))
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun k ↦
    hittingAfter (fun r ω ↦ |M' r ω|) (Set.Ici ((k + 1 : ℕ) : ℝ)) 0
  let Zk : ℕ → ℝ≥0 → Ω → ℂ := fun k r ω ↦
    Complex.exp (Complex.I * θ' * stoppedProcess M' (τ k) r ω +
      (1 / 2 : ℂ) * θ' ^ 2 * stoppedProcess A' (τ k) r ω)
  have hZk_meas : ∀ (k : ℕ) {r : ℝ≥0}, StronglyMeasurable (Zk k r) := fun k {r} ↦ by
    have hτk : IsStoppingTime ℱ (τ k) :=
      Adapted.isStoppingTime_hittingAfter_of_isClosed
        (fun u ↦ continuous_abs.measurable.comp (h'.martingale.stronglyAdapted u).measurable)
        (fun ω ↦ (h'.continuous_left ω).abs) isClosed_Ici 0
    have hMm := ((StronglyAdapted.isStronglyPredictable_of_continuous
      h'.martingale.stronglyAdapted h'.continuous_left).isStronglyProgressive.stoppedProcess hτk
      ).stronglyAdapted r
    have hAm := ((StronglyAdapted.isStronglyPredictable_of_continuous
      (fun u ↦ (h'.adapted_right u).stronglyMeasurable) h'.continuous_right).isStronglyProgressive
      ).stoppedProcess hτk |>.stronglyAdapted r
    exact (Continuous.comp_stronglyMeasurable (g := fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * θ' * p.1 + (1 / 2 : ℂ) * θ' ^ 2 * p.2)) (by fun_prop)
      (hMm.prodMk hAm)).mono (ℱ.le r)
  have hZk_tendsto : ∀ (r : ℝ≥0) (ω : Ω), Tendsto (fun k ↦ Zk k r ω) atTop (𝓝 (Z r ω)) := by
    intro r ω
    obtain ⟨B, hB_ub⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := r)).bddAbove_image
      (h'.continuous_left ω).abs.continuousOn
    obtain ⟨N, hN⟩ := exists_nat_gt B
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hnot_le : ¬ (τ k ω ≤ (r : WithTop ℝ≥0)) := by
      rw [IsClosed.hittingAfter_le_iff isClosed_Ici (h'.continuous_left ω).abs]
      rintro ⟨u, huIcc, huK⟩
      exact not_lt_of_ge huK
        ((hB_ub ⟨u, huIcc, rfl⟩).trans_lt (hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)))
    have hmin : min (r : WithTop ℝ≥0) (τ k ω) = (r : WithTop ℝ≥0) :=
      min_eq_left (not_le.mp hnot_le).le
    simp only [Zk, Z, stoppedProcess_eq_stoppedValue_apply, stoppedValue, hmin]; rfl
  have hlim_sub : Tendsto (fun k ↦ ∫ ω in E, (Zk k t ω - Zk k s ω) ∂P) atTop
      (𝓝 (∫ ω in E, (Z t ω - Z s ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * C)
      (fun k ↦ ((hZk_meas k).sub (hZk_meas k)).aestronglyMeasurable) (integrable_const _)
      (fun k ↦ .of_forall fun ω ↦ (norm_sub_le _ _).trans (by
        linarith [norm_cexp_bracket_le θ' (stoppedProcess M' (τ k) t ω)
          (stoppedProcess A' (τ k) t ω) (s : ℝ) (hA'_le_s _ ω),
          norm_cexp_bracket_le θ' (stoppedProcess M' (τ k) s ω)
          (stoppedProcess A' (τ k) s ω) (s : ℝ) (hA'_le_s _ ω)]))
      (.of_forall fun ω ↦ (hZk_tendsto t ω).sub (hZk_tendsto s ω))
  have hconst_zero : (fun k ↦ ∫ ω in E, (Zk k t ω - Zk k s ω) ∂P) = fun _ ↦ (0 : ℂ) :=
    funext fun k ↦ setIntegral_stopped_cexp_bracket_sub_eq_zero_of_le_start h' hst_lt
      hA'_le_s θ' (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hE
  have hint_sub_zero : ∫ ω in E, (Z t ω - Z s ω) ∂P = 0 := by
    rw [hconst_zero] at hlim_sub
    exact tendsto_nhds_unique hlim_sub tendsto_const_nhds
  simp_rw [hZ_eq]
  rw [integral_sub (hintZ t).integrableOn (hintZ s).integrableOn] at hint_sub_zero
  exact sub_eq_zero.mp hint_sub_zero

private lemma norm_one_sub_cexp_ofReal_le (y : ℝ) :
    ‖1 - Complex.exp (y : ℂ)‖ ≤ |y| * Real.exp |y| := by
  rw [← norm_neg, neg_sub]
  have hz : ‖(y : ℂ)‖ = |y| := by simp [Real.norm_eq_abs]
  calc ‖Complex.exp (y : ℂ) - 1‖
      = ‖Complex.exp (y : ℂ) - ∑ m ∈ Finset.range 1, (y : ℂ) ^ m / (m.factorial : ℂ)‖ := by simp
    _ ≤ ‖(y : ℂ)‖ ^ 1 * Real.exp ‖(y : ℂ)‖ := Complex.norm_exp_sub_sum_le_norm_mul_exp (y : ℂ) 1
    _ = |y| * Real.exp |y| := by rw [pow_one, hz]

private lemma charFun_prod_mixedNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Ω → ℝ} (hη : Measurable η) (t a b : ℝ) :
    charFun (((gaussianReal 0 1).prod P).map (fun p : ℝ × Ω ↦ a * (η p.2 * p.1) + b * η p.2)) t =
      ∫ ω, Complex.exp (Complex.I * (t * b) * η ω - (1 / 2 : ℂ) * (t * a) ^ 2 * η ω ^ 2) ∂P := by
  have hmeas_prod : Measurable (fun p : ℝ × Ω ↦ a * (η p.2 * p.1) + b * η p.2) :=
    (measurable_const.mul ((hη.comp measurable_snd).mul measurable_fst)).add
      (measurable_const.mul (hη.comp measurable_snd))
  rw [charFun_apply_real, integral_map hmeas_prod.aemeasurable (by fun_prop)]
  have hsplit : (fun p : ℝ × Ω ↦
      Complex.exp ((t : ℂ) * ((a * (η p.2 * p.1) + b * η p.2 : ℝ) : ℂ) * Complex.I)) =
      fun p : ℝ × Ω ↦ Complex.exp (Complex.I * (t * b) * η p.2) *
        Complex.exp (((t * a * η p.2 : ℝ) : ℂ) * (p.1 : ℂ) * Complex.I) := by
    ext p; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hint_prod : Integrable (fun p : ℝ × Ω ↦
      Complex.exp (Complex.I * (t * b) * η p.2) *
        Complex.exp (((t * a * η p.2 : ℝ) : ℂ) * (p.1 : ℂ) * Complex.I))
      ((gaussianReal 0 1).prod P) := by
    have hmeas_cexp : Measurable (fun p : ℝ × Ω ↦
        Complex.exp ((t : ℂ) * ((a * (η p.2 * p.1) + b * η p.2 : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.measurable.comp
        (((measurable_const (a := (t : ℂ))).mul
          (Complex.continuous_ofReal.measurable.comp hmeas_prod)).mul
          (measurable_const (a := Complex.I)))
    rw [← hsplit]
    refine Integrable.of_bound hmeas_cexp.aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  rw [hsplit, integral_prod_symm _ hint_prod]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [integral_const_mul]
  have hcf : ∫ z, Complex.exp (((t * a * η ω : ℝ) : ℂ) * (z : ℂ) * Complex.I) ∂(gaussianReal 0 1) =
      charFun (gaussianReal 0 1) (t * a * η ω) := by
    rw [charFun_apply_real]
  rw [hcf, charFun_gaussianReal]
  simp only [NNReal.coe_one, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma exists_large_abs_le_measureReal_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Ω → ℝ} (hη : Measurable η) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ P.real {ω | M₀ < |η ω|} < δ := by
  let C : ℕ → Set Ω := fun k ↦ {ω | ((k : ℝ) + 1) < |η ω|}
  have hC_meas (k : ℕ) : NullMeasurableSet (C k) P :=
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hη)).nullMeasurableSet
  have hC_anti : Antitone C := fun a b hab ω hω ↦ by
    change ((a : ℝ) + 1) < |η ω|
    have hbx : ((b : ℝ) + 1) < |η ω| := hω
    have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  have hC_inter : (⋂ k : ℕ, C k) = ∅ := by
    ext ω; simp only [C, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall,
      Set.mem_ofPred_eq, not_lt]
    obtain ⟨k, hk⟩ := exists_nat_gt |η ω|
    exact ⟨k, by linarith⟩
  have htend : Tendsto (fun k : ℕ ↦ P (C k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop hC_meas hC_anti ⟨0, measure_ne_top P _⟩
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))).exists
  exact ⟨(k : ℝ) + 1, by positivity, ENNReal.toReal_lt_of_lt_ofReal hk⟩

private lemma integral_F_sub_clamped_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {U' V' : α → ℝ} (hU' : AEMeasurable U' μ) (hV' : AEMeasurable V' μ)
    {F : ℝ → ℝ} (hF_cont : Continuous F) {M M₁ : ℝ}
    (hF_bdd : ∀ x y, dist (F x) (F y) ≤ M) (hM₁ : M ≤ M₁)
    {δ : ℝ} (hδ_pos : 0 < δ) :
    |∫ x, F x ∂(μ.map (fun a ↦ U' a / V' a)) -
      ∫ x, F x ∂(μ.map (fun a ↦ U' a / max (δ ^ 2) (V' a)))| ≤
      M₁ * μ.real {a | V' a ≤ δ ^ 2} := by
  let g : ℝ × ℝ → ℝ := fun q ↦ q.1 / max (δ ^ 2) q.2
  have hg_cont : Continuous g :=
    continuous_fst.div (continuous_const.max continuous_snd)
      fun _ ↦ (lt_of_lt_of_le (sq_pos_of_pos hδ_pos) (le_max_left _ _)).ne'
  have hF_int {X : α → ℝ} (hX : AEMeasurable X μ) : Integrable (fun a ↦ F (X a)) μ :=
    Integrable.of_bound (hF_cont.measurable.comp_aemeasurable hX).aestronglyMeasurable
      (‖F 0‖ + M) (ae_of_all _ fun a ↦ by
        simp only [Real.norm_eq_abs]
        linarith [Real.dist_eq (F (X a)) (F 0) ▸ hF_bdd (X a) 0,
          abs_sub_abs_le_abs_sub (F (X a)) (F 0)])
  have hdiv : AEMeasurable (fun a ↦ U' a / V' a) μ := hU'.div hV'
  have hclamp : AEMeasurable (fun a ↦ g (U' a, V' a)) μ :=
    hg_cont.measurable.comp_aemeasurable (hU'.prodMk hV')
  rw [integral_map hdiv hF_cont.aestronglyMeasurable,
      integral_map hclamp hF_cont.aestronglyMeasurable,
      ← integral_sub (hF_int hdiv) (hF_int hclamp), ← Real.norm_eq_abs]
  let B : Set α := {a | V' a ≤ δ ^ 2}
  have hB_meas : NullMeasurableSet B μ := nullMeasurableSet_le hV' aemeasurable_const
  calc ‖∫ a, (F (U' a / V' a) - F (g (U' a, V' a))) ∂μ‖
      ≤ ∫ a, ‖F (U' a / V' a) - F (g (U' a, V' a))‖ ∂μ := norm_integral_le_integral_norm _
    _ = (∫ a in B, ‖F (U' a / V' a) - F (g (U' a, V' a))‖ ∂μ) +
          ∫ a in Bᶜ, ‖F (U' a / V' a) - F (g (U' a, V' a))‖ ∂μ :=
        (integral_add_compl₀ hB_meas ((hF_int hdiv).sub (hF_int hclamp)).norm).symm
    _ ≤ (∫ _ in B, M₁ ∂μ) + 0 := by
        refine add_le_add ?_ (le_of_eq ?_)
        · refine setIntegral_mono ((hF_int hdiv).sub (hF_int hclamp)).norm.integrableOn
            integrableOn_const fun a ↦ ?_
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact (hF_bdd _ _).trans hM₁
        · refine setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ ?_
          simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at ha
          have hg_eq : g (U' a, V' a) = U' a / V' a := by dsimp only [g]; rw [max_eq_right ha.le]
          rw [hg_eq, sub_self, norm_zero]
    _ = M₁ * μ.real B := by
        simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
          Set.univ_inter, smul_eq_mul, add_zero]; ring

private lemma tendstoInDistribution_div_of_joint_pair
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : ℕ → Ω → ℝ} {η : Ω → ℝ}
    (hU : ∀ n, AEMeasurable (U n) P) (hV : ∀ n, AEMeasurable (V n) P) (hη : Measurable η)
    (hη_pos : P.real {ω | η ω ≤ 0} = 0)
    (hjoint : TendstoInDistribution (fun n ω ↦ (U n ω, V n ω)) atTop
      (fun p : ℝ × Ω ↦ (η p.2 * p.1, η p.2 ^ 2)) (fun _ ↦ P) ((gaussianReal 0 1).prod P)) :
    TendstoInDistribution (fun n ω ↦ U n ω / V n ω) atTop
      (fun p : ℝ × Ω ↦ p.1 / η p.2) (fun _ ↦ P) ((gaussianReal 0 1).prod P) := by
  let Q : Measure (ℝ × Ω) := (gaussianReal 0 1).prod P
  have : IsProbabilityMeasure Q := Measure.prod.instIsProbabilityMeasure (gaussianReal 0 1) P
  have hdiv_meas : ∀ n, AEMeasurable (fun ω ↦ U n ω / V n ω) P := fun n ↦ (hU n).div (hV n)
  have hlim_meas : AEMeasurable (fun p : ℝ × Ω ↦ p.1 / η p.2) Q :=
    (measurable_fst.div (hη.comp measurable_snd)).aemeasurable
  refine ⟨hdiv_meas, hlim_meas, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  have hV_conv : TendstoInDistribution V atTop (fun p : ℝ × Ω ↦ η p.2 ^ 2) (fun _ ↦ P) Q :=
    hjoint.continuous_comp continuous_snd
  have hη_sq_zero : P.real {ω | η ω ^ 2 ≤ 0} = 0 :=
    le_antisymm (hη_pos ▸ measureReal_mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢; nlinarith [sq_nonneg (η ω)]) measureReal_nonneg
  have h_shrink : Tendsto (fun k : ℕ ↦ P.real {ω | η ω ^ 2 ≤ (1 / ((k : ℝ) + 1)) ^ 2})
      atTop (𝓝 0) := by
    let D : ℕ → Set Ω := fun k ↦ {ω | η ω ^ 2 ≤ (1 / ((k : ℝ) + 1)) ^ 2}
    have hD_inter : (⋂ k : ℕ, D k) = {ω | η ω ^ 2 ≤ 0} := by
      ext ω; simp only [D, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun hall ↦ ?_, fun hle k ↦ hle.trans (sq_nonneg _)⟩
      by_contra! hpos
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / √(η ω ^ 2))
      have h1 := hall k
      have hsqrt_pos : 0 < √(η ω ^ 2) := Real.sqrt_pos.mpr hpos
      have h2 : 1 / ((k : ℝ) + 1) < √(η ω ^ 2) := by
        rw [div_lt_iff₀ (by positivity), ← div_lt_iff₀' hsqrt_pos]; linarith
      have h3 : (1 / ((k : ℝ) + 1)) ^ 2 < η ω ^ 2 :=
        (pow_lt_pow_left₀ h2 (by positivity) two_ne_zero).trans_eq (Real.sq_sqrt hpos.le)
      linarith
    have htendP : Tendsto (fun k : ℕ ↦ P (D k)) atTop (𝓝 (P {ω | η ω ^ 2 ≤ 0})) := by
      rw [← hD_inter]
      exact tendsto_measure_iInter_atTop
        (fun _ ↦ (measurableSet_le (hη.pow_const 2) measurable_const).nullMeasurableSet)
        (fun a b hab ω hω ↦ by
          change η ω ^ 2 ≤ (1 / ((b : ℝ) + 1)) ^ 2 at hω
          change η ω ^ 2 ≤ (1 / ((a : ℝ) + 1)) ^ 2
          exact hω.trans (pow_le_pow_left₀ (by positivity)
            (one_div_le_one_div_of_le (by positivity) (by gcongr)) 2))
        ⟨0, measure_ne_top P _⟩
    have hP0 : P {ω | η ω ^ 2 ≤ 0} = 0 := by
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hη_sq_zero
      exact hη_sq_zero.resolve_right (measure_ne_top P _)
    rw [hP0] at htendP
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htendP
  rw [Metric.tendsto_nhds]; intro ε hε
  let M₁ : ℝ := max M 0 + 1
  have hM₁_pos : 0 < M₁ := by positivity
  have hM_le_M₁ : M ≤ M₁ := (le_max_left M 0).trans (by dsimp only [M₁]; linarith)
  obtain ⟨k, hk⟩ := (h_shrink.eventually (gt_mem_nhds (show 0 < ε / (8 * M₁) by positivity))).exists
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  let g : ℝ × ℝ → ℝ := fun q ↦ q.1 / max (δ ^ 2) q.2
  have hg_cont : Continuous g :=
    continuous_fst.div (continuous_const.max continuous_snd)
      fun _ ↦ (lt_of_lt_of_le (sq_pos_of_pos hδ_pos) (le_max_left _ _)).ne'
  have hg_int : Tendsto (fun n ↦ ∫ x, F x ∂(P.map (fun ω ↦ g (U n ω, V n ω)))) atTop
      (𝓝 (∫ x, F x ∂(Q.map (fun p : ℝ × Ω ↦ g (η p.2 * p.1, η p.2 ^ 2))))) :=
    (tendsto_iff_forall_lipschitz_integral_tendsto.mp
      (hjoint.continuous_comp hg_cont).tendsto) F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
  have hlimsup_V :
      (atTop.limsup fun n ↦ ((⟨P.map (V n), inferInstance⟩ : ProbabilityMeasure ℝ) :
        Measure ℝ) (Set.Iic (δ ^ 2))) ≤ (Q.map (fun p : ℝ × Ω ↦ η p.2 ^ 2)) (Set.Iic (δ ^ 2)) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hV_conv.tendsto isClosed_Iic
  have hQ_Iic : Q {p : ℝ × Ω | η p.2 ^ 2 ≤ δ ^ 2} = P {ω | η ω ^ 2 ≤ δ ^ 2} := by
    rw [show {p : ℝ × Ω | η p.2 ^ 2 ≤ δ ^ 2} = Set.univ ×ˢ {ω | η ω ^ 2 ≤ δ ^ 2} by ext p; simp,
      Measure.prod_prod, measure_univ, one_mul]
  have hQ_map_Iic : (Q.map (fun p : ℝ × Ω ↦ η p.2 ^ 2)) (Set.Iic (δ ^ 2)) <
      ENNReal.ofReal (ε / (4 * M₁)) := by
    have hmeas_eta2 : Measurable (fun p : ℝ × Ω ↦ η p.2 ^ 2) := (hη.comp measurable_snd).pow_const 2
    rw [Measure.map_apply hmeas_eta2 measurableSet_Iic]
    change Q {p : ℝ × Ω | η p.2 ^ 2 ≤ δ ^ 2} < _
    rw [hQ_Iic, ← MeasureTheory.ofReal_measureReal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (hk.trans (div_lt_div_of_pos_left hε (by positivity) (by linarith)))
  have hev_V : ∀ᶠ n in atTop, P.real {ω | V n ω ≤ δ ^ 2} < ε / (4 * M₁) := by
    filter_upwards [eventually_lt_of_limsup_lt (hlimsup_V.trans_lt hQ_map_Iic)] with n hn
    rw [Measure.map_apply_of_aemeasurable (hV n) measurableSet_Iic] at hn
    exact ENNReal.toReal_lt_of_lt_ofReal hn
  have hlim_diff :
      |∫ x, F x ∂(Q.map (fun p : ℝ × Ω ↦ g (η p.2 * p.1, η p.2 ^ 2))) -
        ∫ x, F x ∂(Q.map (fun p : ℝ × Ω ↦ p.1 / η p.2))| ≤ ε / 4 := by
    have hmap_eq : Q.map (fun p : ℝ × Ω ↦ p.1 / η p.2) =
        Q.map (fun p : ℝ × Ω ↦ (η p.2 * p.1) / η p.2 ^ 2) := by
      refine Measure.map_congr (ae_of_all _ fun p ↦ ?_)
      by_cases h0 : η p.2 = 0
      · simp [h0]
      · dsimp only; rw [pow_two, mul_div_mul_left _ _ h0]
    rw [hmap_eq, abs_sub_comm]
    have h1 := integral_F_sub_clamped_le (μ := Q)
      (((hη.comp measurable_snd).mul measurable_fst).aemeasurable)
      (((hη.comp measurable_snd).pow_const 2).aemeasurable)
      hF_cont hF_bdd hM_le_M₁ hδ_pos
    have hQreal : Q.real {p : ℝ × Ω | η p.2 ^ 2 ≤ δ ^ 2} = P.real {ω | η ω ^ 2 ≤ δ ^ 2} := by
      simp only [Measure.real, hQ_Iic]
    change _ ≤ M₁ * Q.real {p : ℝ × Ω | η p.2 ^ 2 ≤ δ ^ 2} at h1
    rw [hQreal] at h1
    calc _ ≤ M₁ * P.real {ω | η ω ^ 2 ≤ δ ^ 2} := h1
      _ ≤ M₁ * (ε / (8 * M₁)) := mul_le_mul_of_nonneg_left hk.le hM₁_pos.le
      _ = ε / 8 := by
          rw [mul_comm, mul_comm 8, ← div_div, div_right_comm, div_mul_cancel₀ _ hM₁_pos.ne']
      _ ≤ ε / 4 := by linarith
  filter_upwards [hev_V, hg_int.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity))]
    with n hnV hng
  have hstep_n :
      |∫ x, F x ∂(P.map (fun ω ↦ U n ω / V n ω)) -
        ∫ x, F x ∂(P.map (fun ω ↦ g (U n ω, V n ω)))| ≤ ε / 4 :=
    (integral_F_sub_clamped_le (hU n) (hV n) hF_cont hF_bdd hM_le_M₁ hδ_pos).trans
      ((mul_le_mul_of_nonneg_left hnV.le hM₁_pos.le).trans_eq
        (by rw [mul_comm, mul_comm 4, ← div_div, div_right_comm, div_mul_cancel₀ _ hM₁_pos.ne']))
  dsimp only [ProbabilityMeasure.coe_mk]
  rw [Real.dist_eq] at hng ⊢
  have htri1 := abs_sub_le (∫ x, F x ∂(P.map (fun ω ↦ U n ω / V n ω)))
    (∫ x, F x ∂(P.map (fun ω ↦ g (U n ω, V n ω))))
    (∫ x, F x ∂(Q.map (fun p : ℝ × Ω ↦ p.1 / η p.2)))
  have htri2 := abs_sub_le (∫ x, F x ∂(P.map (fun ω ↦ g (U n ω, V n ω))))
    (∫ x, F x ∂(Q.map (fun p : ℝ × Ω ↦ g (η p.2 * p.1, η p.2 ^ 2))))
    (∫ x, F x ∂(Q.map (fun p : ℝ × Ω ↦ p.1 / η p.2)))
  linarith

private lemma tendstoInDistribution_div_cancel_left
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → Filtration ℝ≥0 mΩ} {M A : ℕ → ℝ≥0 → Ω → ℝ} {T : ℕ → ℝ≥0} {I : ℕ → ℝ}
    {β : Type*} [MeasurableSpace β] {Z : β → ℝ} {Q : Measure β} [IsProbabilityMeasure Q]
    (h : ∀ n, IsContinuousBracketMartingale (ℱ n) (M n) (A n) P) (hI : ∀ n, I n ≠ 0)
    (ht : TendstoInDistribution (fun n ω ↦ (I n * M n (T n) ω) / (I n ^ 2 * A n (T n) ω)) atTop
      Z (fun _ ↦ P) Q) :
    TendstoInDistribution (fun n ω ↦ M n (T n) ω / (I n * A n (T n) ω)) atTop
      Z (fun _ ↦ P) Q := by
  refine ht.congr'
    (fun n ↦ ((((h n).martingale.stronglyAdapted (T n)).measurable.mono ((ℱ n).le (T n)) le_rfl).div
      (measurable_const.mul
        (((h n).adapted_right (T n)).mono ((ℱ n).le (T n)) le_rfl))).aemeasurable)
    (.of_forall fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun _ ↦ rfl)
  dsimp only
  rw [pow_two, mul_assoc, mul_div_mul_left _ _ (hI n)]

end PrivateHelpers

/-! ### Bounded-Bracket Complex Exponential Martingale -/

namespace ProbabilityTheory

section ExponentialMartingale

/-- **Bounded-bracket complex exponential martingale**: if `(M, A)` is a continuous bracket
martingale on a probability space `(Ω, ℱ, P)` whose bracket `A` is uniformly bounded above by `K`,
then for every `θ : ℝ`, `t ↦ exp (i θ M_t + ½ θ² A_t)` is an `ℱ`-martingale. -/
theorem IsContinuousBracketMartingale.martingale_cexp_bracket
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P) {K : ℝ} (hAK : ∀ t ω, A t ω ≤ K) (θ : ℝ) :
    Martingale (fun t ω ↦ Complex.exp (Complex.I * θ * M t ω + (1 / 2 : ℂ) * θ ^ 2 * A t ω))
      ℱ P := by
  let Z : ℝ≥0 → Ω → ℂ := fun t ω ↦
    Complex.exp (Complex.I * θ * M t ω + (1 / 2 : ℂ) * θ ^ 2 * A t ω)
  let K₀ : ℝ := max K 0
  let C : ℝ := Real.exp (θ ^ 2 * K₀ / 2)
  have hadpZ : StronglyAdapted ℱ Z := fun r ↦
    Continuous.comp_stronglyMeasurable (g := fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * θ * p.1 + (1 / 2 : ℂ) * θ ^ 2 * p.2)) (by fun_prop)
      ((h.martingale.stronglyAdapted r).prodMk (h.adapted_right r).stronglyMeasurable)
  have hZb : ∀ r ω, ‖Z r ω‖ ≤ C := fun r ω ↦
    norm_cexp_bracket_le θ (M r ω) (A r ω) K₀ ((hAK r ω).trans (le_max_left K 0))
  have hintZ : ∀ r, Integrable (Z r) P := fun r ↦
    Integrable.of_bound ((hadpZ r).mono (ℱ.le r)).aestronglyMeasurable C (.of_forall (hZb r))
  refine ⟨hadpZ, fun s t hst ↦ ?_⟩
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · exact (condExp_of_stronglyMeasurable (ℱ.le s) (hadpZ s) (hintZ s)).eventuallyEq
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hintZ t)
    (fun E _ _ ↦ (hintZ s).integrableOn) (fun E hE _ ↦ ?_)
    (hadpZ s).aestronglyMeasurable).symm
  by_cases hs0 : s = 0
  · subst hs0
    let u : ℕ → ℝ≥0 := fun k ↦ t / ((k + 2 : ℕ) : ℝ≥0)
    have hu_pos : ∀ k, 0 < u k := fun k ↦
      div_pos hst_lt (Nat.cast_pos.mpr (Nat.succ_pos _))
    have hu_le_t : ∀ k, u k ≤ t := fun k ↦
      div_le_self (zero_le : (0 : ℝ≥0) ≤ t) (by exact_mod_cast Nat.le_add_left 1 (k + 1))
    have hu_tendsto : Tendsto u atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      simpa only [u, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_zero, Function.comp_apply] using
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
    have hZ_cont : ∀ ω, Continuous (fun r ↦ Z r ω) := fun ω ↦
      Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp (h.continuous_left ω))).add
          (continuous_const.mul (Complex.continuous_ofReal.comp (h.continuous_right ω))))
    have hlim : Tendsto (fun k ↦ ∫ ω in E, Z (u k) ω ∂P) atTop (𝓝 (∫ ω in E, Z 0 ω ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ C)
        (fun k ↦ (hintZ (u k)).integrableOn.aestronglyMeasurable) (integrable_const _)
        (fun k ↦ .of_forall (hZb (u k)))
        (.of_forall fun ω ↦ ((hZ_cont ω).continuousAt.tendsto).comp hu_tendsto)
    have hconst : ∀ k, ∫ ω in E, Z (u k) ω ∂P = ∫ ω in E, Z t ω ∂P := fun k ↦
      (setIntegral_cexp_bracket_eq_of_pos_le h hAK θ (hu_pos k) (hu_le_t k)
        (ℱ.mono bot_le E hE)).symm
    exact tendsto_nhds_unique (hlim.congr hconst) tendsto_const_nhds
  · exact (setIntegral_cexp_bracket_eq_of_pos_le h hAK θ
      (pos_iff_ne_zero.mpr hs0) hst_lt.le hE).symm

end ExponentialMartingale

/-! ### Mixed-Normal and Gaussian Central Limit Theorems for Continuous Martingales -/

section ContinuousMartingaleCLT

/-- **Mixed-normal joint central limit theorem for continuous bracket martingales**: if
`(M n, A n)` are continuous bracket martingales on `(Ω, ℱ n, P)` evaluated at horizons
`T n : ℝ≥0`, `η : Ω → ℝ` is `ℱ n 0`-measurable for every `n`, and `A n (T n) → η ^ 2` in
probability, then `(M n (T n), A n (T n))` converges in distribution to `(η Z, η ^ 2)` where
`Z ~ N(0, 1)` is independent of `Ω` on `(gaussianReal 0 1).prod P`. -/
theorem tendstoInDistribution_martingale_and_bracket
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → Filtration ℝ≥0 mΩ} {M A : ℕ → ℝ≥0 → Ω → ℝ} {T : ℕ → ℝ≥0} {η : Ω → ℝ}
    (h : ∀ n, IsContinuousBracketMartingale (ℱ n) (M n) (A n) P)
    (hη_meas : ∀ n, Measurable[ℱ n 0] η)
    (hA_conv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |A n (T n) ω - η ω ^ 2|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ (M n (T n) ω, A n (T n) ω)) atTop
      (fun p : ℝ × Ω ↦ (η p.2 * p.1, η p.2 ^ 2)) (fun _ ↦ P) ((gaussianReal 0 1).prod P) := by
  have hη : Measurable η := (hη_meas 0).mono ((ℱ 0).le 0) le_rfl
  have hM_meas (n : ℕ) : Measurable (M n (T n)) :=
    ((h n).martingale.stronglyAdapted (T n)).measurable.mono ((ℱ n).le (T n)) le_rfl
  have hA_meas (n : ℕ) : Measurable (A n (T n)) :=
    ((h n).adapted_right (T n)).mono ((ℱ n).le (T n)) le_rfl
  let Q : Measure (ℝ × Ω) := (gaussianReal 0 1).prod P
  have : IsProbabilityMeasure Q := Measure.prod.instIsProbabilityMeasure (gaussianReal 0 1) P
  have hcf_lin (α β : ℝ) :
      Tendsto (fun n ↦ ∫ ω, Complex.exp (Complex.I * (α * M n (T n) ω + β * η ω)) ∂P) atTop
        (𝓝 (∫ ω, Complex.exp (Complex.I * β * η ω - (1 / 2 : ℂ) * α ^ 2 * η ω ^ 2) ∂P)) := by
    let W : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * β * η ω - (1 / 2 : ℂ) * α ^ 2 * η ω ^ 2)
    have hW_meas (n : ℕ) : StronglyMeasurable[ℱ n 0] W :=
      Continuous.comp_stronglyMeasurable (g := fun y : ℝ ↦
        Complex.exp (Complex.I * β * y - (1 / 2 : ℂ) * α ^ 2 * y ^ 2)) (by fun_prop)
        (hη_meas n).stronglyMeasurable
    have hW_bnd : ∀ ω, ‖W ω‖ ≤ 1 := fun ω ↦ by
      have heq : Complex.I * β * η ω - (1 / 2 : ℂ) * α ^ 2 * η ω ^ 2 =
          Complex.I * ((β * η ω : ℝ) : ℂ) + ((-((1 / 2 : ℝ) * α ^ 2 * η ω ^ 2) : ℝ) : ℂ) := by
        push_cast; ring
      change ‖Complex.exp (Complex.I * β * η ω - (1 / 2 : ℂ) * α ^ 2 * η ω ^ 2)‖ ≤ 1
      rw [heq, Complex.norm_exp]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.ofReal_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_add]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg α, sq_nonneg (η ω)])
    have hW_int : Integrable W P :=
      Integrable.of_bound ((hW_meas 0).mono ((ℱ 0).le 0)).aestronglyMeasurable 1 (.of_forall hW_bnd)
    rw [Metric.tendsto_nhds]; intro ε hε
    let C₀ : ℝ := 1 + Real.exp ((1 / 2 : ℝ) * α ^ 2)
    have hC₀_pos : 0 < C₀ := by positivity
    obtain ⟨M₀, hM₀_pos, hM₀_tail⟩ :=
      exists_large_abs_le_measureReal_lt (P := P) hη (show 0 < ε / (8 * C₀) by positivity)
    let L : ℝ := M₀ ^ 2 + 1
    have hL_pos : 0 < L := by positivity
    let C_L : ℝ := 1 + Real.exp (α ^ 2 * L / 2)
    have hCL_pos : 0 < C_L := by positivity
    let K_exp : ℝ := (1 / 2 : ℝ) * α ^ 2 * Real.exp ((1 / 2 : ℝ) * α ^ 2)
    let δ : ℝ := min 1 (ε / (4 * (K_exp + 1)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    have hδ_bound : δ * K_exp ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (by
        have h1 : (ε / (4 * (K_exp + 1))) * (K_exp + 1) = ε / 4 := by
          rw [← div_div, div_mul_cancel₀ _ (by positivity)]
        nlinarith [show 0 ≤ ε / (4 * (K_exp + 1)) by positivity])
    filter_upwards
      [(hA_conv δ hδ_pos).eventually (gt_mem_nhds (show 0 < ε / (2 * C_L) by positivity))]
      with n hnδ
    let τ : Ω → WithTop ℝ≥0 := hittingAfter (A n) (Set.Ici L) 0
    let M' : ℝ≥0 → Ω → ℝ := stoppedProcess (M n) τ
    let A' : ℝ≥0 → Ω → ℝ := stoppedProcess (A n) τ
    have hstop := (h n).stoppedProcess_hittingAfter_Ici hL_pos.le
    have hA'_le : ∀ t ω, A' t ω ≤ L := fun t ω ↦ ((h n).stoppedProcess_bracket_le hL_pos.le t ω).2
    have hmartZ := hstop.martingale_cexp_bracket hA'_le α
    let Z' : ℝ≥0 → Ω → ℂ := fun t ω ↦
      Complex.exp (Complex.I * α * M' t ω + (1 / 2 : ℂ) * α ^ 2 * A' t ω)
    have hZ'_bnd : ∀ t ω, ‖Z' t ω‖ ≤ Real.exp (α ^ 2 * L / 2) := fun t ω ↦
      norm_cexp_bracket_le α (M' t ω) (A' t ω) L (hA'_le t ω)
    have hZ'_int : ∀ t, Integrable (Z' t) P := fun t ↦
      Integrable.of_bound ((hmartZ.stronglyAdapted t).mono ((ℱ n).le t)).aestronglyMeasurable
        (Real.exp (α ^ 2 * L / 2)) (.of_forall (hZ'_bnd t))
    have hWZ'_int : Integrable (W * Z' (T n)) P :=
      Integrable.of_bound (((hW_meas n).mono ((ℱ n).le 0)).aestronglyMeasurable.mul
        ((hmartZ.stronglyAdapted (T n)).mono ((ℱ n).le (T n))).aestronglyMeasurable)
        (Real.exp (α ^ 2 * L / 2)) (.of_forall fun ω ↦
          (norm_mul_le _ _).trans (by
            have h1 := mul_le_mul (hW_bnd ω) (hZ'_bnd (T n) ω) (norm_nonneg _) zero_le_one
            linarith))
    have h_exact : ∫ ω, W ω * Z' (T n) ω ∂P = ∫ ω, W ω ∂P := by
      have hce : P[W * Z' (T n) | ℱ n 0] =ᵐ[P] W := by
        filter_upwards [condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
          (hW_meas n).aestronglyMeasurable (hWZ'_int : Integrable (fun ω ↦ W ω * Z' (T n) ω) P)
          (hZ'_int (T n)),
          hmartZ.condExp_ae_eq (zero_le : (0 : ℝ≥0) ≤ T n)] with ω h1 h2
        simp only [ContinuousLinearMap.mul_apply'] at h1
        have hz0 : Z' 0 ω = 1 := by
          dsimp only [Z', M', A']
          rw [hstop.eval_zero_left, hstop.eval_zero_right]
          simp
        change P[fun ω ↦ W ω * Z' (T n) ω | ℱ n 0] ω = W ω
        rw [h1, h2]
        exact (congrArg (W ω * ·) hz0).trans (mul_one _)
      change ∫ ω, (W * Z' (T n)) ω ∂P = ∫ ω, W ω ∂P
      rw [← integral_condExp ((ℱ n).le 0), integral_congr_ae hce]
    let Φ : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * (α * M n (T n) ω + β * η ω))
    have hΦ_bnd : ∀ ω, ‖Φ ω‖ ≤ 1 := fun ω ↦ by
      have heq : Complex.I * (α * M n (T n) ω + β * η ω) =
          Complex.I * ((α * M n (T n) ω + β * η ω : ℝ) : ℂ) := by push_cast; ring
      change ‖Complex.exp (Complex.I * (α * M n (T n) ω + β * η ω))‖ ≤ 1
      rw [heq, Complex.norm_exp]; simp [Complex.mul_re]
    have hΦ_meas : Measurable Φ :=
      Complex.continuous_exp.measurable.comp
        ((measurable_const (a := Complex.I)).mul
          (((measurable_const (a := (α : ℂ))).mul
            (Complex.continuous_ofReal.measurable.comp (hM_meas n))).add
            ((measurable_const (a := (β : ℂ))).mul
              (Complex.continuous_ofReal.measurable.comp hη))))
    have hΦ_int : Integrable Φ P :=
      Integrable.of_bound hΦ_meas.aestronglyMeasurable 1 (.of_forall hΦ_bnd)
    let E₁ : Set Ω := {ω | M₀ < |η ω|}
    let E₂ : Set Ω := E₁ᶜ ∩ {ω | δ ≤ |A n (T n) ω - η ω ^ 2|}
    let E₃ : Set Ω := E₁ᶜ ∩ {ω | |A n (T n) ω - η ω ^ 2| < δ}
    have hE₁_meas : MeasurableSet E₁ :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hη)
    have h_diff_meas : Measurable (fun ω ↦ |A n (T n) ω - η ω ^ 2|) :=
      continuous_abs.measurable.comp ((hA_meas n).sub (hη.pow_const 2))
    have hE₃_meas : MeasurableSet E₃ :=
      hE₁_meas.compl.inter (measurableSet_lt h_diff_meas measurable_const)
    have hdiff_le_C₀_on_E₁ : ∀ ω ∈ E₁, ‖Φ ω - W ω * Z' (T n) ω‖ ≤ C₀ := by
      intro ω hω; simp only [E₁, Set.mem_ofPred_eq] at hω
      have hη2_gt : M₀ ^ 2 < η ω ^ 2 :=
        (pow_lt_pow_left₀ hω hM₀_pos.le two_ne_zero).trans_eq (sq_abs _)
      have hWZ_norm : ‖W ω * Z' (T n) ω‖ ≤ Real.exp ((1 / 2 : ℝ) * α ^ 2) := by
        have hexp : W ω * Z' (T n) ω =
            Complex.exp (Complex.I * ((α * M' (T n) ω + β * η ω : ℝ) : ℂ) +
              (((1 / 2 : ℝ) * α ^ 2 * (A' (T n) ω - η ω ^ 2) : ℝ) : ℂ)) := by
          simp only [W, Z', ← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp, Complex.norm_exp]
        simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.ofReal_re,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_add]
        refine Real.exp_le_exp.mpr ?_
        have hdiff_le : A' (T n) ω - η ω ^ 2 ≤ 1 := by
          have := hA'_le (T n) ω; dsimp only [L] at this; linarith
        nlinarith [sq_nonneg α]
      exact (norm_sub_le _ _).trans (by dsimp only [C₀]; linarith [hΦ_bnd ω])
    have hdiff_le_CL : ∀ ω, ‖Φ ω - W ω * Z' (T n) ω‖ ≤ C_L := fun ω ↦
      (norm_sub_le _ _).trans (by
        have h1 := mul_le_mul (hW_bnd ω) (hZ'_bnd (T n) ω) (norm_nonneg _) zero_le_one
        have h2 := (norm_mul_le _ _).trans h1
        dsimp only [C_L]; linarith [hΦ_bnd ω])
    have h_on_E₃ : ∀ ω ∈ E₃, ‖Φ ω - W ω * Z' (T n) ω‖ ≤ ε / 4 := by
      intro ω hω
      simp only [E₁, E₃, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
      rcases hω with ⟨hη_le, hA_diff_δ⟩
      have hA_diff : |A n (T n) ω - η ω ^ 2| < 1 := hA_diff_δ.trans_le (min_le_left _ _)
      have hη2_le : η ω ^ 2 ≤ M₀ ^ 2 :=
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hη_le 2)
      have hAT_lt_L : A n (T n) ω < L := by dsimp only [L]; linarith [(abs_lt.mp hA_diff).2]
      have hT_le_τ : (T n : WithTop ℝ≥0) ≤ τ ω :=
        le_hittingAfter_Ici_of_lt ((h n).continuous_right ω) ((h n).monotone_right ω) hAT_lt_L
      let y : ℝ := (1 / 2 : ℝ) * α ^ 2 * (A n (T n) ω - η ω ^ 2)
      have hy_abs : |y| ≤ (1 / 2 : ℝ) * α ^ 2 := by
        dsimp only [y]; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * α ^ 2)]
        exact mul_le_of_le_one_right (by positivity) hA_diff.le
      have hWZ_eq : W ω * Z' (T n) ω = Φ ω * Complex.exp (y : ℂ) := by
        simp only [W, Z', Φ, M', A', stoppedProcess_eq_of_le hT_le_τ, ← Complex.exp_add]
        congr 1; dsimp only [y]; push_cast; ring
      rw [hWZ_eq, show Φ ω - Φ ω * Complex.exp (y : ℂ) = Φ ω * (1 - Complex.exp (y : ℂ)) by ring,
        norm_mul]
      have hgood : ‖Φ ω‖ * ‖1 - Complex.exp (y : ℂ)‖ ≤ K_exp * |A n (T n) ω - η ω ^ 2| := by
        calc ‖Φ ω‖ * ‖1 - Complex.exp (y : ℂ)‖
            ≤ 1 * (|y| * Real.exp |y|) :=
              mul_le_mul (hΦ_bnd ω) (norm_one_sub_cexp_ofReal_le y) (norm_nonneg _) zero_le_one
          _ ≤ 1 * (((1 / 2 : ℝ) * α ^ 2 * |A n (T n) ω - η ω ^ 2|) *
                Real.exp ((1 / 2 : ℝ) * α ^ 2)) := by
              rw [one_mul, one_mul]
              refine mul_le_mul ?_ (Real.exp_le_exp.mpr hy_abs) (by positivity) (by positivity)
              dsimp only [y]; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * α ^ 2)]
          _ = K_exp * |A n (T n) ω - η ω ^ 2| := by dsimp only [K_exp]; ring
      exact hgood.trans
        ((mul_le_mul_of_nonneg_left hA_diff_δ.le (by positivity)).trans
          ((mul_comm K_exp δ).le.trans hδ_bound))
    have hE₁_compl : E₁ᶜ = E₂ ∪ E₃ := by
      ext ω; simp only [E₂, E₃, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun hω ↦ (lt_or_ge _ δ).elim (fun hlt ↦ Or.inr ⟨hω, hlt⟩) (fun hge ↦ Or.inl ⟨hω, hge⟩),
        fun hω ↦ hω.elim And.left And.left⟩
    have hdiff_int_univ : Integrable (fun ω ↦ ‖Φ ω - W ω * Z' (T n) ω‖) P :=
      (hΦ_int.sub hWZ'_int).norm
    have hdiff_int {s : Set Ω} : IntegrableOn (fun ω ↦ ‖Φ ω - W ω * Z' (T n) ω‖) s P :=
      hdiff_int_univ.integrableOn (s := s)
    rw [dist_eq_norm, ← h_exact]
    change ‖∫ ω, Φ ω ∂P - ∫ ω, (W * Z' (T n)) ω ∂P‖ < ε
    rw [← integral_sub hΦ_int hWZ'_int]
    calc ‖∫ ω, (Φ ω - W ω * Z' (T n) ω) ∂P‖
        ≤ ∫ ω, ‖Φ ω - W ω * Z' (T n) ω‖ ∂P := norm_integral_le_integral_norm _
      _ = (∫ ω in E₁, ‖Φ ω - W ω * Z' (T n) ω‖ ∂P) +
            ((∫ ω in E₂, ‖Φ ω - W ω * Z' (T n) ω‖ ∂P) +
              ∫ ω in E₃, ‖Φ ω - W ω * Z' (T n) ω‖ ∂P) := by
          rw [← integral_add_compl hE₁_meas hdiff_int_univ,
            hE₁_compl,
            setIntegral_union
              (Set.disjoint_left.mpr fun ω (h1 : ω ∈ E₂) (h2 : ω ∈ E₃) ↦
                not_lt_of_ge (show δ ≤ |A n (T n) ω - η ω ^ 2| from h1.2)
                  (show |A n (T n) ω - η ω ^ 2| < δ from h2.2))
              hE₃_meas hdiff_int hdiff_int]
      _ ≤ (∫ _ in E₁, C₀ ∂P) + ((∫ _ in E₂, C_L ∂P) + ∫ _ in E₃, (ε / 4) ∂P) :=
          add_le_add (setIntegral_mono_on hdiff_int integrableOn_const hE₁_meas hdiff_le_C₀_on_E₁)
            (add_le_add (setIntegral_mono hdiff_int integrableOn_const hdiff_le_CL)
              (setIntegral_mono_on hdiff_int integrableOn_const hE₃_meas h_on_E₃))
      _ = C₀ * P.real E₁ + C_L * P.real E₂ + (ε / 4) * P.real E₃ := by
          simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
            Set.univ_inter, smul_eq_mul]; ring
      _ < ε / 8 + ε / 2 + ε / 4 := by
          have ht1 : C₀ * P.real E₁ < ε / 8 :=
            (mul_lt_mul_of_pos_left hM₀_tail hC₀_pos).trans_eq
              (by
                rw [mul_comm, mul_comm 8, ← div_div, div_right_comm, div_mul_cancel₀ _ hC₀_pos.ne'])
          have ht2 : C_L * P.real E₂ < ε / 2 :=
            ((mul_le_mul_of_nonneg_left (measureReal_mono fun _ (hω : _ ∈ E₂) ↦ hω.2)
              hCL_pos.le).trans_lt (mul_lt_mul_of_pos_left hnδ hCL_pos)).trans_eq
              (by
                rw [mul_comm, mul_comm 2, ← div_div, div_right_comm, div_mul_cancel₀ _ hCL_pos.ne'])
          have ht3 : (ε / 4) * P.real E₃ ≤ ε / 4 :=
            mul_le_of_le_one_right (by positivity) measureReal_le_one
          linarith
      _ < ε := by linarith
  let toE2 : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ WithLp.toLp 2 ![q.1, q.2]
  have htoE2_cont : Continuous toE2 :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  have hpair_eta : TendstoInDistribution (fun n ω ↦ (M n (T n) ω, η ω)) atTop
      (fun p : ℝ × Ω ↦ (η p.2 * p.1, η p.2)) (fun _ ↦ P) Q := by
    have hE2 : TendstoInDistribution (fun n ω ↦ toE2 (M n (T n) ω, η ω)) atTop
        (fun p : ℝ × Ω ↦ toE2 (η p.2 * p.1, η p.2)) (fun _ ↦ P) Q := by
      have hX_ae : ∀ n, AEMeasurable (fun ω ↦ toE2 (M n (T n) ω, η ω)) P :=
        fun n ↦ (htoE2_cont.measurable.comp ((hM_meas n).prodMk hη)).aemeasurable
      have hZ_ae : AEMeasurable (fun p : ℝ × Ω ↦ toE2 (η p.2 * p.1, η p.2)) Q :=
        (htoE2_cont.measurable.comp (((hη.comp measurable_snd).mul measurable_fst).prodMk
          (hη.comp measurable_snd))).aemeasurable
      rw [tendstoInDistribution_iff_forall_inner hX_ae hZ_ae]
      intro u
      have hproj_n : ∀ n ω, ⟪toE2 (M n (T n) ω, η ω), u⟫ = u 0 * M n (T n) ω + u 1 * η ω :=
        fun n ω ↦ by simp [toE2, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
      have hproj_lim : ∀ p : ℝ × Ω,
          ⟪toE2 (η p.2 * p.1, η p.2), u⟫ = u 0 * (η p.2 * p.1) + u 1 * η p.2 := fun p ↦ by
        simp [toE2, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
      simp_rw [hproj_n, hproj_lim]
      refine TendstoInDistribution.of_tendsto_charFun
        (fun n ↦ ((measurable_const.mul (hM_meas n)).add (measurable_const.mul hη)).aemeasurable)
        ((measurable_const.mul ((hη.comp measurable_snd).mul measurable_fst)).add
          (measurable_const.mul (hη.comp measurable_snd))).aemeasurable fun t ↦ ?_
      rw [charFun_prod_mixedNormal hη t (u 0) (u 1)]
      have hcf_u := hcf_lin (t * u 0) (t * u 1)
      push_cast at hcf_u
      refine hcf_u.congr fun n ↦ ?_
      rw [charFun_apply_real,
        integral_map
          (φ := fun ω ↦ u 0 * M n (T n) ω + u 1 * η ω)
          (f := fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
          ((measurable_const.mul (hM_meas n)).add (measurable_const.mul hη)).aemeasurable
          (by fun_prop)]
      congr 1; ext ω; congr 1; push_cast; ring
    have hproj :=
      hE2.continuous_comp ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1))
    have h1 : (fun n ω ↦ (M n (T n) ω, η ω)) =
        fun n ↦ (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0, q 1)) ∘
          fun ω ↦ toE2 (M n (T n) ω, η ω) := by
      ext n ω <;> simp [toE2]
    have h2 : (fun p : ℝ × Ω ↦ (η p.2 * p.1, η p.2)) =
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0, q 1)) ∘
          fun p : ℝ × Ω ↦ toE2 (η p.2 * p.1, η p.2) := by
      ext p <;> simp [toE2]
    rw [h1, h2]; exact hproj
  refine tendstoInDistribution_of_tendsto_measure_dist_ge
    (hpair_eta.continuous_comp (g := fun q : ℝ × ℝ ↦ (q.1, q.2 ^ 2)) (by fun_prop))
    (fun n ↦ ((hM_meas n).prodMk (hA_meas n)).aemeasurable) fun ε hε ↦
    (hA_conv ε hε).congr fun n ↦ ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Function.comp_apply, Prod.dist_eq, Real.dist_eq, sub_self,
    abs_zero, max_eq_right (abs_nonneg (A n (T n) ω - η ω ^ 2))]

/-- **Mixed-normal joint central limit theorem for a common initial sub-`σ`-algebra**: if `m₀`
is a sub-`σ`-algebra satisfying `m₀ ≤ ℱ n 0` for all `n` (for instance `m₀ = ℱ₀ 0` or
`m₀ = ⨅ n, ℱ n 0`) and `η : Ω → ℝ` is `m₀`-measurable with `A n (T n) → η ^ 2` in probability,
then `(M n (T n), A n (T n))` converges in distribution to `(η Z, η ^ 2)` on
`(gaussianReal 0 1).prod P`. -/
theorem tendstoInDistribution_martingale_and_bracket_of_iSup_zero
    {Ω : Type*} (m₀ : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ℕ → Filtration ℝ≥0 mΩ}
    {M A : ℕ → ℝ≥0 → Ω → ℝ} {T : ℕ → ℝ≥0} {η : Ω → ℝ}
    (h : ∀ n, IsContinuousBracketMartingale (ℱ n) (M n) (A n) P)
    (hm₀ : ∀ n, m₀ ≤ ℱ n 0)
    (hη_meas : Measurable[m₀] η)
    (hA_conv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |A n (T n) ω - η ω ^ 2|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ (M n (T n) ω, A n (T n) ω)) atTop
      (fun p : ℝ × Ω ↦ (η p.2 * p.1, η p.2 ^ 2)) (fun _ ↦ P) ((gaussianReal 0 1).prod P) :=
  tendstoInDistribution_martingale_and_bracket (mΩ := mΩ) h
    (fun n ↦ @Measurable.mono Ω ℝ m₀ (ℱ n 0) _ _ η hη_meas (hm₀ n) le_rfl) hA_conv

/-- **Self-normalized mixed-normal ratio central limit theorem**: if `(M n, A n)` are continuous
bracket martingales on `(Ω, ℱ n, P)`, `I : ℕ → ℝ` are deterministic scalings, `η : Ω → ℝ` is
`ℱ n 0`-measurable for all `n` with `P.real {ω | η ω ≤ 0} = 0`, and
`I n ^ 2 * A n (T n) → η ^ 2` in probability, then
`(I n * M n (T n)) / (I n ^ 2 * A n (T n))` converges in distribution to `Z / η` on
`(gaussianReal 0 1).prod P`. -/
theorem tendstoInDistribution_martingale_mixedNormal_ratio
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → Filtration ℝ≥0 mΩ} {M A : ℕ → ℝ≥0 → Ω → ℝ} {T : ℕ → ℝ≥0}
    {I : ℕ → ℝ} {η : Ω → ℝ}
    (h : ∀ n, IsContinuousBracketMartingale (ℱ n) (M n) (A n) P)
    (hη_meas : ∀ n, Measurable[ℱ n 0] η)
    (hη_pos : P.real {ω | η ω ≤ 0} = 0)
    (hA_conv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |I n ^ 2 * A n (T n) ω - η ω ^ 2|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ (I n * M n (T n) ω) / (I n ^ 2 * A n (T n) ω)) atTop
      (fun p : ℝ × Ω ↦ p.1 / η p.2) (fun _ ↦ P) ((gaussianReal 0 1).prod P) :=
  tendstoInDistribution_div_of_joint_pair
    (fun n ↦ (measurable_const.mul
      (((h n).martingale.stronglyAdapted (T n)).measurable.mono ((ℱ n).le (T n))
        le_rfl)).aemeasurable)
    (fun n ↦ (measurable_const.mul
      (((h n).adapted_right (T n)).mono ((ℱ n).le (T n)) le_rfl)).aemeasurable)
    ((hη_meas 0).mono ((ℱ 0).le 0) le_rfl) hη_pos
    (tendstoInDistribution_martingale_and_bracket (fun n ↦ (h n).smul (I n)) hη_meas hA_conv)

/-- **Self-normalized mixed-normal ratio CLT (`M_n(T_n) / (I_n A_n(T_n))` form)**: when
`I n ≠ 0` for all `n`, `M n (T n) ω / (I n * A n (T n) ω)` converges in distribution to `Z / η`
on `(gaussianReal 0 1).prod P`. -/
theorem tendstoInDistribution_martingale_mixedNormal_ratio_of_ne_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → Filtration ℝ≥0 mΩ} {M A : ℕ → ℝ≥0 → Ω → ℝ} {T : ℕ → ℝ≥0}
    {I : ℕ → ℝ} {η : Ω → ℝ}
    (h : ∀ n, IsContinuousBracketMartingale (ℱ n) (M n) (A n) P)
    (hI : ∀ n, I n ≠ 0)
    (hη_meas : ∀ n, Measurable[ℱ n 0] η)
    (hη_pos : P.real {ω | η ω ≤ 0} = 0)
    (hA_conv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |I n ^ 2 * A n (T n) ω - η ω ^ 2|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ M n (T n) ω / (I n * A n (T n) ω)) atTop
      (fun p : ℝ × Ω ↦ p.1 / η p.2) (fun _ ↦ P) ((gaussianReal 0 1).prod P) :=
  tendstoInDistribution_div_cancel_left (β := ℝ × Ω) h hI
    (tendstoInDistribution_martingale_mixedNormal_ratio h hη_meas hη_pos hA_conv)

/-- **Gaussian ratio central limit theorem**: when `I n ^ 2 * A n (T n) → c ^ 2` in probability
for a deterministic constant `c > 0`, `(I n * M n (T n)) / (I n ^ 2 * A n (T n))` converges in
distribution to `gaussianReal 0 (Real.toNNReal ((c⁻¹) ^ 2))`. -/
theorem tendstoInDistribution_martingale_gaussian_ratio
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → Filtration ℝ≥0 mΩ} {M A : ℕ → ℝ≥0 → Ω → ℝ} {T : ℕ → ℝ≥0}
    {I : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ n, IsContinuousBracketMartingale (ℱ n) (M n) (A n) P)
    (hA_conv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |I n ^ 2 * A n (T n) ω - c ^ 2|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ (I n * M n (T n) ω) / (I n ^ 2 * A n (T n) ω)) atTop
      (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (Real.toNNReal ((c⁻¹) ^ 2))) := by
  have hη_pos : P.real {ω : Ω | c ≤ 0} = 0 := by
    have hemp : {ω : Ω | c ≤ 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hle ↦ not_le_of_gt hc hle
    rw [hemp, measureReal_empty]
  have hmix := tendstoInDistribution_martingale_mixedNormal_ratio h
    (fun _ ↦ measurable_const) hη_pos hA_conv
  refine ⟨hmix.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hmap_eq : ((gaussianReal 0 1).prod P).map (fun p : ℝ × Ω ↦ p.1 / c) =
      (gaussianReal 0 (Real.toNNReal ((c⁻¹) ^ 2))).map id := by
    have hcomp : (fun p : ℝ × Ω ↦ p.1 / c) = (fun x : ℝ ↦ x / c) ∘ Prod.fst := rfl
    rw [Measure.map_id, hcomp, ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, gaussianReal_map_div_const]
    congr 1
    · simp
    · ext
      simp only [one_div, NNReal.inv_mk, NNReal.coe_mk, inv_pow, Real.coe_toNNReal', left_eq_sup,
        inv_nonneg]
      positivity
  exact (ProbabilityMeasure.toMeasure_injective hmap_eq :
    (⟨((gaussianReal 0 1).prod P).map (fun p : ℝ × Ω ↦ p.1 / c), inferInstance⟩ :
      ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 (Real.toNNReal ((c⁻¹) ^ 2))).map id, inferInstance⟩) ▸
    hmix.tendsto

/-- **Standard normal self-normalized martingale central limit theorem**: when
`I n ^ 2 * A n (T n) → 1` in probability and `I n ≠ 0`, `M n (T n) / (I n * A n (T n))`
converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_martingale_stdNormal_ratio
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → Filtration ℝ≥0 mΩ} {M A : ℕ → ℝ≥0 → Ω → ℝ} {T : ℕ → ℝ≥0}
    {I : ℕ → ℝ} (hI : ∀ n, I n ≠ 0)
    (h : ∀ n, IsContinuousBracketMartingale (ℱ n) (M n) (A n) P)
    (hA_conv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |I n ^ 2 * A n (T n) ω - 1|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ M n (T n) ω / (I n * A n (T n) ω)) atTop
      (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  have hg := tendstoInDistribution_martingale_gaussian_ratio zero_lt_one h
    (by simpa only [one_pow] using hA_conv)
  have hvar : Real.toNNReal (((1 : ℝ)⁻¹) ^ 2) = 1 := by simp
  rw [hvar] at hg
  exact tendstoInDistribution_div_cancel_left (β := ℝ) h hI hg

end ContinuousMartingaleCLT

/-! ### Domain-Authentic Non-Vacuity Witness on Canonical Wiener Space -/

section Witnesses

/-- **Concrete non-vacuity witness on canonical Wiener space**: on
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` equipped with the natural filtration of
`gluedWienerProcess`, the continuous bracket martingale `(gluedWienerProcess, fun t _ ↦ t)` at
horizons `T n = (n + 1) ^ 2` with scalings `I n = (n + 1)⁻¹` satisfies simultaneously the
mixed-normal joint CLT, the standard normal ratio CLT, the deterministic-bracket SLLN, and the
weak law in probability. -/
theorem exists_continuousMartingaleCLT_nontrivial :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (M A : ℝ≥0 → Ω → ℝ) (T : ℕ → ℝ≥0) (I : ℕ → ℝ),
      Nontrivial Ω ∧
      IsContinuousBracketMartingale ℱ M A P ∧
      TendstoInDistribution (fun n ω ↦ (I n * M (T n) ω, I n ^ 2 * A (T n) ω)) atTop
        (fun p : ℝ × Ω ↦ (p.1, 1)) (fun _ ↦ P) ((gaussianReal 0 1).prod P) ∧
      TendstoInDistribution (fun n ω ↦ M (T n) ω / (I n * A (T n) ω)) atTop
        (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ M (T n) ω / A (T n) ω) atTop (𝓝 0)) ∧
      TendstoInMeasure P (fun n ω ↦ M (T n) ω / A (T n) ω) atTop 0 := by
  let Ω₀ := ℕ → C(unitInterval, ℝ)
  let P₀ : Measure Ω₀ := stdWienerInfinitePi
  let A₀ : ℝ≥0 → Ω₀ → ℝ := fun t _ ↦ (t : ℝ)
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hcbm : IsContinuousBracketMartingale ℱ gluedWienerProcess A₀ P₀ :=
    (isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
      ).isContinuousBracketMartingale continuous_gluedWienerProcess
      gluedWienerProcess_zero
  let T : ℕ → ℝ≥0 := fun n ↦ ⟨((n : ℝ) + 1) ^ 2, by positivity⟩
  let I : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hIA_eq : ∀ n (ω : Ω₀), I n ^ 2 * A₀ (T n) ω = 1 := fun n _ ↦ by
    dsimp only [I, A₀, T, NNReal.coe_mk]
    rw [inv_pow]
    exact inv_mul_cancel₀ (by positivity : ((n : ℝ) + 1) ^ 2 ≠ 0)
  have hA_conv1 : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P₀.real {ω | ε ≤ |I n ^ 2 * A₀ (T n) ω - 1|})
        atTop (𝓝 0) := fun ε hε ↦
    tendsto_const_nhds.congr fun n ↦ by
      have hempty : {ω : Ω₀ | ε ≤ |I n ^ 2 * A₀ (T n) ω - 1|} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hle ↦ by
          simp only [Set.mem_ofPred_eq, hIA_eq n ω, sub_self, abs_zero] at hle
          linarith
      rw [hempty, measureReal_empty]
  have hnontriv : Nontrivial Ω₀ :=
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : Ω₀ ↦ f 0 0) h)⟩
  have hclt_joint :
      TendstoInDistribution (fun n ω ↦ (I n * gluedWienerProcess (T n) ω, I n ^ 2 * A₀ (T n) ω))
        atTop (fun p : ℝ × Ω₀ ↦ (p.1, 1)) (fun _ ↦ P₀) ((gaussianReal 0 1).prod P₀) := by
    have hclt := tendstoInDistribution_martingale_and_bracket (P := P₀)
      (ℱ := fun _ ↦ ℱ) (T := T) (η := fun _ ↦ (1 : ℝ))
      (fun n ↦ hcbm.smul (I n)) (fun _ ↦ measurable_const)
      (by simpa only [one_pow] using hA_conv1)
    simpa only [one_mul, one_pow] using hclt
  have hclt_ratio :
      TendstoInDistribution (fun n ω ↦ gluedWienerProcess (T n) ω / (I n * A₀ (T n) ω))
        atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal 0 1) :=
    tendstoInDistribution_martingale_stdNormal_ratio
      (fun n ↦ inv_ne_zero (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne')
      (fun _ ↦ hcbm) hA_conv1
  have hslln :
      (∀ᵐ ω ∂P₀, Tendsto (fun n ↦ gluedWienerProcess (T n) ω / A₀ (T n) ω) atTop (𝓝 0)) :=
    tendsto_div_deterministic_bracket_ae_zero (fun _ ↦ hcbm)
      (fun n ↦ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2))
      (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
        fun n ↦ by dsimp only [A₀, T, NNReal.coe_mk]; push_cast; rfl)
  have hwlln :
      TendstoInMeasure P₀ (fun n ω ↦ gluedWienerProcess (T n) ω / A₀ (T n) ω) atTop 0 := by
    refine tendstoInMeasure_div_bracket_zero (fun _ ↦ hcbm) fun K _ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt K
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hgt : K < A₀ (T n) 0 := by
      change K < ((n : ℝ) + 1) ^ 2
      have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    have hempty : {ω : Ω₀ | A₀ (T n) ω ≤ K} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hle ↦ by
        simp only [Set.mem_ofPred_eq] at hle
        linarith
    rw [hempty, measureReal_empty]
  exact ⟨Ω₀, inferInstance, P₀, inferInstance, ℱ, gluedWienerProcess, A₀, T, I,
    hnontriv, hcbm, hclt_joint, hclt_ratio, hslln, hwlln⟩

end Witnesses

end ProbabilityTheory
