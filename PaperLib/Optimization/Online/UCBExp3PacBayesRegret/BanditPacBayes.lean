module

public import PaperLib.Optimization.Online.Regret.BanditsUCB1EXP3
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import PaperLib.InformationTheory.KullbackLeibler.GibbsVariational
import PaperLib.Probability.PacBayes.CatoniComparator
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Auer–Cesa-Bianchi–Fischer UCB1, Adversarial EXP3, Gibbs-Tilt Duality, and Catoni PAC-Bayes

Finite-time regret and generalization bounds across:
1. **Stochastic UCB1**: Hoeffding `[0, 1]`-reward bridge, Basel bounds (`4 ≤ 1 + π^2 / 3`),
   sub-Gaussian and Auer–Cesa-Bianchi–Fischer logarithmic/minimax UCB1 regret bounds.
2. **Adversarial EXP3**: importance-weighted unbiasedness, variance/second-moment bounds,
   exploratory tuning (`γ = min (1 / 2) ...`), and `2 √(T K log K)` regret bounds.
3. **Donsker–Varadhan duality & PAC-Bayes**: `Measure.tilted` attainment and uniqueness via
   `GibbsVariational`, `donskerVaradhan_variational_kl_duality`,
   `mcallester_pacBayes_generalization_bound`, and Catoni's
   `catoni_pacBayes_generalization_bound` / `catoni_pacBayes_gibbs_bound` via
   `ProbabilityTheory.catoniFunction` (`CatoniComparator`).
4. **Non-vacuity witnesses**: finite examples for UCB1, EXP3, Gibbs KL, and PAC-Bayes.
-/

public section

open Filter InformationTheory MeasureTheory PaperLib.Optimization.Online.Regret ProbabilityTheory
open Real Set
open scoped BigOperators ENNReal NNReal

namespace PaperLib.Optimization.Online.BanditPacBayes

/-! ### 1. Finite-Arm Stochastic Bandits & Auer–Cesa-Bianchi–Fischer UCB1 Regret Bounds -/

section StochasticUCB1

/-- Hoeffding bounded-interval sub-Gaussian bridge for `[a, b]`-valued random variables. -/
theorem hasSubgaussianMGF_sub_mean_of_mem_Icc_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    {a b μ : ℝ} (hab : a ≤ b) (hIcc : ∀ ω, Y ω ∈ Set.Icc a b) (hμ : ∫ ω, Y ω ∂P = μ) :
    HasSubgaussianMGF (fun ω ↦ Y ω - μ) ⟨((b - a) / 2) ^ 2, by positivity⟩ P := by
  have hc : ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) = ⟨((b - a) / 2) ^ 2, by positivity⟩ := by
    ext; simp [Real.nnNorm_of_nonneg (sub_nonneg.mpr hab)]; rfl
  have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (a := a) (b := b) hY.aemeasurable
    (ae_of_all P hIcc)
  rwa [hμ, hc] at h

/-- Hoeffding `[0, 1]`-bounded sub-Gaussian bridge (`σ^2 = (1 / 2)^2`). -/
theorem hasSubgaussianMGF_sub_mean_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hIcc : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ} (hμ : ∫ ω, Y ω ∂P = μ) :
    HasSubgaussianMGF (fun ω ↦ Y ω - μ) ⟨(1 / 2) ^ 2, by norm_num⟩ P := by
  have h := hasSubgaussianMGF_sub_mean_of_mem_Icc_bounds hY zero_le_one hIcc hμ
  refine (congrArg (fun c : ℝ≥0 ↦ HasSubgaussianMGF (fun ω ↦ Y ω - μ) c P) ?_).mp h; ext; norm_num

/-- Indexed `[0, 1]`-bounded arm-reward bridge for `K`-arm stochastic bandits. -/
theorem hasSubgaussianMGF_armRewards_of_mem_Icc {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Fin K → ℕ → Ω → ℝ)
    (hX : ∀ i r, Measurable (X i r)) (μ : Fin K → ℝ)
    (h_bdd : ∀ i r ω, X i r ω ∈ Set.Icc (0 : ℝ) 1) (h_mean : ∀ i r, ∫ ω, X i r ω ∂P = μ i) :
    ∀ i r, HasSubgaussianMGF (fun ω ↦ X i r ω - μ i) ⟨(1 / 2) ^ 2, by norm_num⟩ P :=
  fun i r ↦ hasSubgaussianMGF_sub_mean_of_mem_Icc (hX i r) (h_bdd i r) (h_mean i r)

/-- Basel-series partial-sum tail bound `∑ t ∈ Ico 1 T, 1 / t^2 ≤ π^2 / 6`. -/
theorem basel_partialSum_le_pi_sq_div_six (T : ℕ) :
    ∑ t ∈ Finset.Ico 1 T, (1 : ℝ) / (t : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 :=
  sum_le_hasSum (Finset.Ico 1 T) (fun _ _ ↦ by positivity) hasSum_zeta_two

/-- Basel constant comparison `4 ≤ 1 + π^2 / 3`. -/
theorem four_le_one_add_pi_sq_div_three : (4 : ℝ) ≤ 1 + Real.pi ^ 2 / 3 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three; nlinarith

private lemma integrable_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {a b : ℝ}
    (hIcc : ∀ ω, Y ω ∈ Set.Icc a b) : Integrable Y P :=
  Integrable.of_bound hY.aestronglyMeasurable (max |a| |b|) (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs (hIcc ω).1 (hIcc ω).2)

private lemma integral_mem_Icc_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    {a b : ℝ} (hIcc : ∀ ω, Y ω ∈ Set.Icc a b) : ∫ ω, Y ω ∂P ∈ Set.Icc a b :=
  have hY_int := integrable_of_mem_Icc (P := P) hY hIcc
  ⟨by simpa using integral_mono (integrable_const a) hY_int fun ω ↦ (hIcc ω).1,
    by simpa using integral_mono hY_int (integrable_const b) fun ω ↦ (hIcc ω).2⟩

/-- If every arm mean `μ i` lies in `[a, b]`, then every suboptimality gap is at most `b - a`. -/
theorem suboptimalityGap_le_sub_of_mem_Icc {K : ℕ} [NeZero K] {μ : Fin K → ℝ} {a b : ℝ}
    (hμ : ∀ i : Fin K, μ i ∈ Set.Icc a b) (i : Fin K) : suboptimalityGap μ i ≤ b - a := by
  rw [suboptimalityGap_def]
  have hsup : Finset.univ.sup' Finset.univ_nonempty μ ≤ b := Finset.sup'_le _ _ fun j _ ↦ (hμ j).2
  linarith [(hμ i).1]

/-- If every arm mean `μ i` lies in `[0, 1]`, then every suboptimality gap is at most `1`. -/
theorem suboptimalityGap_le_one_of_mem_Icc {K : ℕ} [NeZero K] {μ : Fin K → ℝ}
    (hμ : ∀ i : Fin K, μ i ∈ Set.Icc (0 : ℝ) 1) (i : Fin K) : suboptimalityGap μ i ≤ 1 :=
  (suboptimalityGap_le_sub_of_mem_Icc hμ i).trans_eq (sub_zero 1)

/-- UCB1 expected pull-count bound for `[0, 1]`-bounded rewards. -/
theorem ucb1_expected_pullCount_le_of_mem_Icc {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Fin K → ℕ → Ω → ℝ)
    (hX : ∀ i r, Measurable (X i r)) (μ : Fin K → ℝ) (h_bdd : ∀ i r ω, X i r ω ∈ Set.Icc (0 : ℝ) 1)
    (h_mean : ∀ i r, ∫ ω, X i r ω ∂P = μ i) (h_indep : ∀ i, iIndepFun (X i) P)
    {i : Fin K} (hi : 0 < suboptimalityGap μ i) {T : ℕ} (hT : 1 ≤ T) :
    (∫ ω, (armPullCount (fun t ↦ ucb1Arm X (1 / 2) t ω) T i : ℝ) ∂P ≤
      8 * Real.log (T : ℝ) / (suboptimalityGap μ i) ^ 2 + 4) ∧
    (∫ ω, (armPullCount (fun t ↦ ucb1Arm X (1 / 2) t ω) T i : ℝ) ∂P ≤
      8 * Real.log (T : ℝ) / (suboptimalityGap μ i) ^ 2 + (1 + Real.pi ^ 2 / 3)) := by
  have hpull := ucb1_expected_pullCount_le_half X hX μ h_indep
    (hasSubgaussianMGF_armRewards_of_mem_Icc X hX μ h_bdd h_mean) hi hT
  exact ⟨hpull, hpull.trans (add_le_add_right four_le_one_add_pi_sq_div_three _)⟩

/-- General `σ`-sub-Gaussian UCB1 gap-dependent and minimax regret bounds. -/
theorem ucb1_subgaussian_expectedRegret_bound {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Fin K → ℕ → Ω → ℝ)
    (hX : ∀ i r, Measurable (X i r)) (μ : Fin K → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (h_indep : ∀ i, iIndepFun (X i) P)
    (h_subG : ∀ i r, HasSubgaussianMGF (fun ω ↦ X i r ω - μ i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    {T : ℕ} (hT : 1 ≤ T) :
    (expectedStochasticRegret μ (ucb1Arm X σ) T P ≤
      ∑ i : Fin K, if 0 < suboptimalityGap μ i then
        32 * σ ^ 2 * Real.log (T : ℝ) / suboptimalityGap μ i +
          (1 + Real.pi ^ 2 / 3) * suboptimalityGap μ i else 0) ∧
    (expectedStochasticRegret μ (ucb1Arm X σ) T P ≤
      2 * σ * Real.sqrt (32 * (K : ℝ) * (T : ℝ) * Real.log (T : ℝ)) +
        (1 + Real.pi ^ 2 / 3) * (K : ℝ) *
          (Finset.univ.sup' Finset.univ_nonempty (suboptimalityGap μ))) ∧
    (expectedStochasticRegret μ (ucb1Arm X σ) T P ≤
      2 * σ * Real.sqrt (32 * (K : ℝ) * (T : ℝ) * Real.log (T : ℝ)) +
        4 * (K : ℝ) * (Finset.univ.sup' Finset.univ_nonempty (suboptimalityGap μ))) := by
  obtain ⟨h_inst, h_free⟩ := ucb1_gapDependent_and_gapFree_regret X hX μ hσ h_indep h_subG hT
  have h4 := four_le_one_add_pi_sq_div_three
  refine ⟨h_inst.trans (Finset.sum_le_sum fun i _ ↦ ?_), ?_, h_free⟩
  · split_ifs with hi <;> [gcongr; exact le_rfl]
  · have hΔ_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (suboptimalityGap μ) :=
      (suboptimalityGap_nonneg μ ⟨0, NeZero.pos K⟩).trans (Finset.le_sup' _ (Finset.mem_univ _))
    have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    exact h_free.trans (add_le_add_right (by gcongr) _)

/-- **Auer–Cesa-Bianchi–Fischer UCB1 Logarithmic and Minimax Expected Regret Theorem**. -/
theorem ucb1_logarithmicExpectedRegret_bound {K : ℕ} [NeZero K]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin K → ℕ → Ω → ℝ) (hX : ∀ i r, Measurable (X i r)) (μ : Fin K → ℝ)
    (h_bdd : ∀ i r ω, X i r ω ∈ Set.Icc (0 : ℝ) 1) (h_mean : ∀ i r, ∫ ω, X i r ω ∂P = μ i)
    (h_indep : ∀ i, iIndepFun (X i) P) {T : ℕ} (hT : 1 ≤ T) :
    (expectedStochasticRegret μ (ucb1Arm X (1 / 2)) T P ≤
      ∑ i : Fin K, if 0 < suboptimalityGap μ i then
        8 * Real.log (T : ℝ) / suboptimalityGap μ i +
          (1 + Real.pi ^ 2 / 3) * suboptimalityGap μ i else 0) ∧
    (expectedStochasticRegret μ (ucb1Arm X (1 / 2)) T P ≤
      Real.sqrt (32 * (K : ℝ) * (T : ℝ) * Real.log (T : ℝ)) +
        (1 + Real.pi ^ 2 / 3) * (K : ℝ)) := by
  have hsubG := hasSubgaussianMGF_armRewards_of_mem_Icc X hX μ h_bdd h_mean
  obtain ⟨h_inst, h_free, _⟩ := ucb1_subgaussian_expectedRegret_bound X hX μ
    (by norm_num : (0 : ℝ) < 1 / 2) h_indep hsubG hT
  refine ⟨h_inst.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_), ?_⟩
  · split_ifs <;> [ring; rfl]
  · have hμ_mem : ∀ i : Fin K, μ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      rw [← h_mean i 0]; exact integral_mem_Icc_of_mem_Icc (hX i 0) (h_bdd i 0)
    have hΔ_le : Finset.univ.sup' Finset.univ_nonempty (suboptimalityGap μ) ≤ 1 :=
      Finset.sup'_le _ _ fun i _ ↦ suboptimalityGap_le_one_of_mem_Icc hμ_mem i
    have hpi_nn : (0 : ℝ) ≤ 1 + Real.pi ^ 2 / 3 := by linarith [four_le_one_add_pi_sq_div_three]
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    nlinarith [h_free, mul_le_mul_of_nonneg_left hΔ_le (mul_nonneg hpi_nn hK_nn)]

end StochasticUCB1

/-! ### 2. Adversarial Multi-Armed Bandits & EXP3 `2 √(T K log K)` Regret Bound -/

section AdversarialEXP3

private lemma div_sqrt_div_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    u / Real.sqrt (u / v) = Real.sqrt (u * v) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos; · simp
  · have hpos : 0 < Real.sqrt (u / v) := Real.sqrt_pos.mpr (div_pos hu_pos hv)
    rw [div_eq_iff hpos.ne', ← Real.sqrt_mul (mul_nonneg hu_pos.le hv.le)]
    nth_rw 1 [← Real.sqrt_sq hu]; congr 1; field_simp

private lemma sqrt_div_mul_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u / v) * v = Real.sqrt (u * v) := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos; · simp
  · calc Real.sqrt (u / v) * v = Real.sqrt (u / v) * Real.sqrt (v ^ 2) := by rw [Real.sqrt_sq hv]
      _ = Real.sqrt (u * v) := by
        rw [← Real.sqrt_mul (div_nonneg hu hv_pos.le)]; congr 1; field_simp

/-- Unbiasedness of importance-weighted loss under `exp3Prob` (`0 ≤ γ < 1`, `0 < w`). -/
theorem exp3Prob_iw_unbiased {K : ℕ} [NeZero K] (w ℓ : Fin K → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hw : ∀ j : Fin K, 0 < w j) (i : Fin K) :
    ∑ a : Fin K, exp3Prob w γ a * exp3ImportanceWeightedLoss (exp3Prob w γ) ℓ a i = ℓ i :=
  exp3_iw_unbiased (exp3Prob w γ) ℓ (exp3Prob_pos_of_pos hγ0 hγ1 hw i).ne'

/-- Unbiasedness of exploratory `exp3Prob` importance-weighted loss (`0 < γ ≤ 1`, `0 ≤ w`). -/
theorem exp3Prob_iw_unbiased_of_gamma_pos {K : ℕ} [NeZero K] (w ℓ : Fin K → ℝ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hw : ∀ j : Fin K, 0 ≤ w j) (i : Fin K) :
    ∑ a : Fin K, exp3Prob w γ a * exp3ImportanceWeightedLoss (exp3Prob w γ) ℓ a i = ℓ i :=
  exp3_iw_unbiased (exp3Prob w γ) ℓ (exp3Prob_pos_of_gamma_pos hγ0 hγ1 hw i).ne'

/-- Exact variance identity and `1 / p_i - ℓ_i^2` bound for EXP3 importance-weighted loss. -/
theorem exp3_iw_variance_le {K : ℕ} (p ℓ : Fin K → ℝ) (hpsum : ∑ a : Fin K, p a = 1)
    {i : Fin K} (hp : 0 < p i) (hℓ : ℓ i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ a : Fin K, p a * (exp3ImportanceWeightedLoss p ℓ a i - ℓ i) ^ 2 =
      (∑ a : Fin K, p a * (exp3ImportanceWeightedLoss p ℓ a i) ^ 2) - (ℓ i) ^ 2) ∧
    (∑ a : Fin K, p a * (exp3ImportanceWeightedLoss p ℓ a i - ℓ i) ^ 2 ≤ 1 / p i - (ℓ i) ^ 2) := by
  have hid : ∑ a : Fin K, p a * (exp3ImportanceWeightedLoss p ℓ a i - ℓ i) ^ 2 =
      (∑ a : Fin K, p a * (exp3ImportanceWeightedLoss p ℓ a i) ^ 2) - (ℓ i) ^ 2 := by
    simp_rw [show ∀ a, p a * (exp3ImportanceWeightedLoss p ℓ a i - ℓ i) ^ 2 =
        p a * (exp3ImportanceWeightedLoss p ℓ a i) ^ 2 -
          2 * ℓ i * (p a * exp3ImportanceWeightedLoss p ℓ a i) + (ℓ i) ^ 2 * p a
        from fun a ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      exp3_iw_unbiased p ℓ hp.ne', hpsum]; ring
  exact ⟨hid, hid.symm ▸ sub_le_sub_right (exp3_iw_secondMoment_le p ℓ hp hℓ) _⟩

/-- Exploration probability floor `γ / K ≤ exp3Prob w γ i`. -/
theorem exp3Prob_ge_gamma_div_card {K : ℕ} {w : Fin K → ℝ} {γ : ℝ}
    (hγ1 : γ ≤ 1) (hw : ∀ j : Fin K, 0 ≤ w j) (i : Fin K) : γ / (K : ℝ) ≤ exp3Prob w γ i := by
  rw [exp3Prob_apply]
  have h1 : 0 ≤ (1 - γ) * (w i / ∑ j : Fin K, w j) :=
    mul_nonneg (sub_nonneg.mpr hγ1) (div_nonneg (hw i) (Finset.sum_nonneg fun j _ ↦ hw j))
  linarith

/-- Second-moment (`K / γ`) and total second-moment (`K^2 / γ`) bounds for `exp3Prob`. -/
theorem exp3Prob_iw_secondMoment_le {K : ℕ} [NeZero K] (w ℓ : Fin K → ℝ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hw : ∀ j : Fin K, 0 ≤ w j)
    (hℓ : ∀ i : Fin K, ℓ i ∈ Set.Icc (0 : ℝ) 1) :
    (∀ i : Fin K,
      ∑ a : Fin K, exp3Prob w γ a * (exp3ImportanceWeightedLoss (exp3Prob w γ) ℓ a i) ^ 2 ≤
        (K : ℝ) / γ) ∧
    (∑ a : Fin K, exp3Prob w γ a *
      ∑ i : Fin K, (exp3ImportanceWeightedLoss (exp3Prob w γ) ℓ a i) ^ 2 ≤ (K : ℝ) ^ 2 / γ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hp_ge : ∀ i, γ / (K : ℝ) ≤ exp3Prob w γ i := exp3Prob_ge_gamma_div_card hγ1 hw
  have h_arm : ∀ i : Fin K,
      ∑ a : Fin K, exp3Prob w γ a * (exp3ImportanceWeightedLoss (exp3Prob w γ) ℓ a i) ^ 2 ≤
        (K : ℝ) / γ := fun i ↦ by
    have hp_pos : 0 < exp3Prob w γ i := lt_of_lt_of_le (div_pos hγ0 hK_pos) (hp_ge i)
    refine (exp3_iw_secondMoment_le (exp3Prob w γ) ℓ hp_pos (hℓ i)).trans ?_
    rw [one_div, show (K : ℝ) / γ = (γ / (K : ℝ))⁻¹ by field_simp]
    exact inv_anti₀ (div_pos hγ0 hK_pos) (hp_ge i)
  refine ⟨h_arm, ?_⟩
  calc ∑ a, exp3Prob w γ a * ∑ i, (exp3ImportanceWeightedLoss (exp3Prob w γ) ℓ a i) ^ 2
      = ∑ i, ∑ a, exp3Prob w γ a * (exp3ImportanceWeightedLoss (exp3Prob w γ) ℓ a i) ^ 2 := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ _ : Fin K, ((K : ℝ) / γ) := Finset.sum_le_sum fun i _ ↦ h_arm i
    _ = (K : ℝ) ^ 2 / γ := by simp [Fintype.card_fin]; ring

/-- Trivial horizon upper bound `exp3ExpectedRegret ℓ η γ T ≤ T` for `[0, 1]`-valued losses. -/
theorem exp3ExpectedRegret_le_horizon {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ)
    (η : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (T : ℕ)
    (hℓ : ∀ t < T, ∀ i : Fin K, ℓ t i ∈ Set.Icc (0 : ℝ) 1) :
    exp3ExpectedRegret ℓ η γ T ≤ (T : ℝ) := by
  rw [exp3ExpectedRegret_def]
  have h1 : ∑ τ : Fin T → Fin K, exp3TrajProb ℓ η γ T τ * ∑ t : Fin T, ℓ t.1 (τ t) ≤ (T : ℝ) :=
    calc _ ≤ ∑ τ : Fin T → Fin K, exp3TrajProb ℓ η γ T τ * (T : ℝ) :=
          Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun t _ ↦ (hℓ t.1 t.2 (τ t)).2).trans_eq (by simp))
            (exp3TrajProb_nonneg ℓ η hγ0 hγ1 T τ)
      _ = (T : ℝ) := by rw [← Finset.sum_mul, sum_exp3TrajProb_eq_one, one_mul]
  have h2 : 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun i : Fin K ↦ ∑ t ∈ Finset.range T, ℓ t i :=
    (Finset.le_inf'_iff _ _).mpr fun i _ ↦ Finset.sum_nonneg fun t ht ↦
      (hℓ t (Finset.mem_range.mp ht) i).1
  linarith

/-- Exploratory EXP3 regret bound with `η = γ / K`. -/
theorem exp3_exploratory_regret_gamma_div_k {K : ℕ} [NeZero K] (ℓ : ℕ → Fin K → ℝ)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (T : ℕ)
    (hℓ : ∀ t < T, ∀ i : Fin K, ℓ t i ∈ Set.Icc (0 : ℝ) 1) :
    exp3ExpectedRegret ℓ (γ / (K : ℝ)) γ T ≤
      (K : ℝ) * Real.log (K : ℝ) / γ + (3 / 2) * γ * (T : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  refine (exp3_exploratory_regret_le ℓ (div_pos hγ0 hK_pos) hγ0.le hγ1 T hℓ).trans_eq ?_
  field_simp; ring

/-- Tuned exploratory EXP3 regret bound `≤ √(6 * T * K * log K)`. -/
theorem exp3_exploratory_regret_tuned {K : ℕ} [NeZero K] (hK : 2 ≤ K) {T : ℕ} (hT : 1 ≤ T)
    (ℓ : ℕ → Fin K → ℝ) (hℓ : ∀ t < T, ∀ i : Fin K, ℓ t i ∈ Set.Icc (0 : ℝ) 1) :
    let γ : ℝ := min (1 / 2) (Real.sqrt (2 * (K : ℝ) * Real.log (K : ℝ) / (3 * (T : ℝ))))
    γ ∈ Set.Ioo (0 : ℝ) 1 ∧ exp3ExpectedRegret ℓ (γ / (K : ℝ)) γ T ≤
      Real.sqrt (6 * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ)) := by
  intro γ
  have hK1 : (1 : ℝ) < (K : ℝ) := Nat.one_lt_cast.mpr (Nat.lt_of_lt_of_le Nat.one_lt_two hK)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos hK1
  set r : ℝ := Real.sqrt (2 * (K : ℝ) * Real.log (K : ℝ) / (3 * (T : ℝ)))
  have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)),
      (min_le_left _ _).trans_lt (by norm_num)⟩
  refine ⟨hγ_mem, ?_⟩
  rcases le_total r (1 / 2) with hr_le | hr_ge
  · have hγ_eq : γ = r := min_eq_right hr_le
    have hbd := exp3_exploratory_regret_gamma_div_k ℓ hγ_mem.1 hγ_mem.2 T hℓ
    set B := Real.sqrt (6 * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ))
    have hB_eq : Real.sqrt (2 * (K : ℝ) * Real.log (K : ℝ) * (3 * (T : ℝ))) = B := by
      dsimp only [B]; congr 1; ring
    have ht1 : (K : ℝ) * Real.log (K : ℝ) / r = B / 2 := by
      rw [show (K : ℝ) * Real.log (K : ℝ) / r = (2 * (K : ℝ) * Real.log (K : ℝ) / r) / 2 by ring,
        div_sqrt_div_eq (by positivity) (by positivity), hB_eq]
    have ht2 : (3 / 2 : ℝ) * r * (T : ℝ) = B / 2 := by
      rw [show (3 / 2 : ℝ) * r * (T : ℝ) = (r * (3 * (T : ℝ))) / 2 by ring,
        sqrt_div_mul_eq (by positivity) (by positivity), hB_eq]
    rw [hγ_eq] at hbd ⊢; linarith
  · have h14 : (1 / 4 : ℝ) ≤ r ^ 2 := by nlinarith
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at h14
    have hT_le : (T : ℝ) ^ 2 ≤ 6 * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ) := by nlinarith
    exact (exp3ExpectedRegret_le_horizon ℓ (γ / (K : ℝ)) hγ_mem.1.le hγ_mem.2.le T hℓ).trans
      ((Real.sqrt_sq hT_pos.le).symm.trans_le (Real.sqrt_le_sqrt hT_le))

/-- **EXP3 `2 √(T K log K)` Adversarial Regret Theorem**. -/
theorem exp3_adversarialBandit_regret_two_sqrtKTLogK {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {T : ℕ} (hT : 1 ≤ T) (ℓ : ℕ → Fin K → ℝ)
    (hℓ : ∀ t < T, ∀ i : Fin K, ℓ t i ∈ Set.Icc (0 : ℝ) 1) :
    let η₁ : ℝ := Real.sqrt (Real.log (K : ℝ) / ((T : ℝ) * (K : ℝ)))
    let η₂ : ℝ := Real.sqrt (2 * Real.log (K : ℝ) / ((T : ℝ) * (K : ℝ)))
    let γ : ℝ := min (1 / 2) ((2 - Real.sqrt 2) * Real.sqrt ((K : ℝ) * Real.log (K : ℝ) / (T : ℝ)))
    (exp3ExpectedRegret ℓ η₁ 0 T ≤ (3 / 2) * Real.sqrt ((T : ℝ) * (K : ℝ) * Real.log (K : ℝ)) ∧
      exp3ExpectedRegret ℓ η₁ 0 T ≤ 2 * Real.sqrt ((T : ℝ) * (K : ℝ) * Real.log (K : ℝ))) ∧
    (exp3ExpectedRegret ℓ η₂ 0 T ≤ Real.sqrt (2 * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ)) ∧
      Real.sqrt (2 * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ)) ≤
        2 * Real.sqrt ((T : ℝ) * (K : ℝ) * Real.log (K : ℝ))) ∧
    (γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      exp3ExpectedRegret ℓ η₂ γ T ≤
        Real.sqrt (2 * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ)) + γ * (T : ℝ) ∧
      exp3ExpectedRegret ℓ η₂ γ T ≤ 2 * Real.sqrt ((T : ℝ) * (K : ℝ) * Real.log (K : ℝ))) := by
  intro η₁ η₂ γ
  have hK1 : (1 : ℝ) < (K : ℝ) := Nat.one_lt_cast.mpr (Nat.lt_of_lt_of_le Nat.one_lt_two hK)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos hK1
  set R := Real.sqrt ((T : ℝ) * (K : ℝ) * Real.log (K : ℝ))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_mul : Real.sqrt (2 * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ)) = Real.sqrt 2 * R := by
    dsimp only [R]; rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have hη₁_pos : 0 < η₁ := Real.sqrt_pos.mpr (by positivity)
  have hη₂_pos : 0 < η₂ := Real.sqrt_pos.mpr (by positivity)
  have ha : exp3ExpectedRegret ℓ η₁ 0 T ≤ (3 / 2) * R ∧ exp3ExpectedRegret ℓ η₁ 0 T ≤ 2 * R := by
    have hbd := exp3_exploratory_regret_le ℓ hη₁_pos le_rfl zero_lt_one T hℓ
    have h1 : Real.log (K : ℝ) / η₁ = R := by
      dsimp only [η₁, R]; rw [div_sqrt_div_eq hlogK_pos.le (by positivity)]; congr 1; ring
    have h2 : (η₁ / 2) * (T : ℝ) * (K : ℝ) = R / 2 := by
      rw [show (η₁ / 2) * (T : ℝ) * (K : ℝ) = (η₁ * ((T : ℝ) * (K : ℝ))) / 2 by ring]
      dsimp only [η₁, R]; rw [sqrt_div_mul_eq hlogK_pos.le (by positivity)]; congr 2; ring
    have h3 : exp3ExpectedRegret ℓ η₁ 0 T ≤ (3 / 2) * R := by linarith
    exact ⟨h3, h3.trans (by linarith)⟩
  have hb : exp3ExpectedRegret ℓ η₂ 0 T ≤ Real.sqrt (2 * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ)) ∧
      Real.sqrt (2 * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ)) ≤ 2 * R :=
    ⟨exp3_adversarialBandit_regret_sqrtKTLogK hK hT ℓ hℓ,
      hsqrt2_mul ▸ mul_le_mul_of_nonneg_right hsqrt2_lt2.le hR_nn⟩
  have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (mul_pos (sub_pos.mpr hsqrt2_lt2) (Real.sqrt_pos.mpr (by positivity))),
      (min_le_left _ _).trans_lt (by norm_num)⟩
  have h_expl := exp3_exploratory_regret_le ℓ hη₂_pos hγ_mem.1.le hγ_mem.2 T hℓ
  set S := Real.sqrt (2 * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ))
  have ht1 : Real.log (K : ℝ) / η₂ = S / 2 := by
    rw [show Real.log (K : ℝ) / η₂ = ((2 * Real.log (K : ℝ)) / η₂) / 2 by ring]
    dsimp only [η₂, S]; rw [div_sqrt_div_eq (by positivity) (by positivity)]; congr 2; ring
  have ht2 : (η₂ / 2) * (T : ℝ) * (K : ℝ) = S / 2 := by
    rw [show (η₂ / 2) * (T : ℝ) * (K : ℝ) = (η₂ * ((T : ℝ) * (K : ℝ))) / 2 by ring]
    dsimp only [η₂, S]; rw [sqrt_div_mul_eq (by positivity) (by positivity)]; congr 2; ring
  have hc1 : exp3ExpectedRegret ℓ η₂ γ T ≤ S + γ * (T : ℝ) := by linarith
  have hγT_le : γ * (T : ℝ) ≤ (2 - Real.sqrt 2) * R := by
    calc γ * (T : ℝ) ≤ (2 - Real.sqrt 2) *
          (Real.sqrt ((K : ℝ) * Real.log (K : ℝ) / (T : ℝ)) * (T : ℝ)) := by
          nlinarith [min_le_right (1 / 2 : ℝ)
            ((2 - Real.sqrt 2) * Real.sqrt ((K : ℝ) * Real.log (K : ℝ) / (T : ℝ)))]
      _ = (2 - Real.sqrt 2) * R := by
          rw [sqrt_div_mul_eq (by positivity) hT_pos.le]; congr 2; ring
  exact ⟨ha, hb, ⟨hγ_mem, hc1, by rw [hsqrt2_mul] at hc1; linarith⟩⟩

end AdversarialEXP3

/-! ### 3. Donsker–Varadhan Variational KL Duality, McAllester & Catoni PAC-Bayes Bounds -/

section DonskerVaradhanAndPacBayes

private noncomputable def empAvg {κ α : Type*} [Fintype κ] (x : κ → α) (f : α → ℝ) : ℝ :=
  ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, f (x i)

private lemma measurable_empAvg {ℋ α : Type*} [MeasurableSpace ℋ]
    [MeasurableSpace α] {n : ℕ} {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L)) :
    Measurable (fun p : ℋ × (Fin n → α) ↦ empAvg p.2 (L p.1)) := by
  simp_rw [empAvg]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    hL.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

private lemma empAvg_mem_Icc {κ α : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → α) {f : α → ℝ} {a b : ℝ} (hf : ∀ z, f z ∈ Set.Icc a b) :
    empAvg x f ∈ Set.Icc a b := by
  dsimp only [empAvg]
  have hcard : (0 : ℝ) < (Fintype.card κ : ℕ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlo : (Fintype.card κ : ℝ) * a ≤ ∑ i : κ, f (x i) :=
    (by simp : (Fintype.card κ : ℝ) * a = ∑ _ : κ, a).trans_le
      (Finset.sum_le_sum fun i _ ↦ (hf (x i)).1)
  have hhi : ∑ i : κ, f (x i) ≤ (Fintype.card κ : ℝ) * b :=
    (Finset.sum_le_sum fun i _ ↦ (hf (x i)).2).trans_eq (by simp)
  have hc := inv_nonneg.mpr hcard.le
  exact ⟨(by field_simp [hcard.ne'] :
      a = ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ((Fintype.card κ : ℝ) * a)).trans_le
      (mul_le_mul_of_nonneg_left hlo hc),
    (mul_le_mul_of_nonneg_left hhi hc).trans_eq (by field_simp [hcard.ne'])⟩

private noncomputable def catoniPhi (a p : ℝ) : ℝ :=
  ProbabilityTheory.catoniFunction a 0 p / a

private lemma catoniPhi_eq {a p : ℝ} :
    catoniPhi a p = -(Real.log (1 - p * (1 - Real.exp (-a)))) / a := by
  simp [catoniPhi, ProbabilityTheory.catoniFunction_def, mul_comm]

private noncomputable def catoniPhiInv (a q : ℝ) : ℝ :=
  (1 - Real.exp (-a * q)) / (1 - Real.exp (-a))

private lemma catoniPhiInv_le_div_one_sub_exp {a q : ℝ} (ha : 0 < a) :
    catoniPhiInv a q ≤ a * q / (1 - Real.exp (-a)) := by
  have hc : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  rw [catoniPhiInv]
  exact div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (-a * q)]) hc.le

private lemma catoniPhi_mem_Icc {a p : ℝ} (ha : 0 < a) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    catoniPhi a p ∈ Set.Icc (0 : ℝ) 1 := by
  have hc : 0 ≤ 1 - Real.exp (-a) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le))
  have h1 : Real.exp (-a) ≤ 1 - p * (1 - Real.exp (-a)) := by nlinarith [hp.1, hp.2, hc]
  have h2 : 1 - p * (1 - Real.exp (-a)) ≤ 1 := by nlinarith [hp.1, hc]
  have hpos : 0 < 1 - p * (1 - Real.exp (-a)) := lt_of_lt_of_le (Real.exp_pos (-a)) h1
  have hlog : -a ≤ Real.log (1 - p * (1 - Real.exp (-a))) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (-a)) h1
  rw [catoniPhi_eq]
  exact ⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos hpos.le h2)) ha.le,
    (div_le_one ha).mpr (by linarith)⟩

private lemma catoniPhi_le_iff {a p q : ℝ} (ha : 0 < a) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    catoniPhi a p ≤ q ↔ p ≤ catoniPhiInv a q := by
  have hc : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  have hpos : 0 < 1 - p * (1 - Real.exp (-a)) := by
    have := mul_le_mul_of_nonneg_right hp.2 hc.le; linarith [Real.exp_pos (-a)]
  rw [catoniPhi_eq, catoniPhiInv, div_le_iff₀ ha, neg_le, Real.le_log_iff_exp_le hpos,
    le_div_iff₀ hc, show -(q * a) = -a * q by ring]
  constructor <;> intro h <;> linarith

private lemma convexOn_catoniPhi {a : ℝ} (ha : 0 < a) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (catoniPhi a) := by
  refine ⟨convex_Icc 0 1, fun p hp q hq u v hu hv huv ↦ ?_⟩
  have hconv := (ProbabilityTheory.convexOn_catoniFunction a).2
    (x := (0, p)) ⟨Set.mem_univ _, hp⟩ (y := (0, q)) ⟨Set.mem_univ _, hq⟩ hu hv huv
  simp only [Prod.smul_mk, Prod.mk_add_mk, add_zero, smul_eq_mul,
    ProbabilityTheory.catoniFunction_def, mul_zero, sub_zero] at hconv
  simp only [catoniPhi_eq, smul_eq_mul]
  rw [div_le_iff₀ ha]
  calc -(Real.log (1 - (u * p + v * q) * (1 - Real.exp (-a))))
      ≤ u * (-Real.log (1 - p * (1 - Real.exp (-a)))) +
          v * (-Real.log (1 - q * (1 - Real.exp (-a)))) := by
        simpa only [mul_comm _ (1 - Real.exp (-a)), add_mul] using hconv
    _ = _ := by field_simp [ha.ne']

private lemma integrable_of_bounded {ℋ : Type*} [MeasurableSpace ℋ] {P : Measure ℋ}
    [IsFiniteMeasure P] {f : ℋ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ h, |f h| ≤ M) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable (max M 0)
    (ae_of_all _ fun h ↦ by rw [Real.norm_eq_abs]; exact (hM h).trans (le_max_left M 0))

private lemma integrable_exp_of_bounded {ℋ : Type*} [MeasurableSpace ℋ] {P : Measure ℋ}
    [IsFiniteMeasure P] {f : ℋ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ h, |f h| ≤ M) :
    Integrable (fun h ↦ Real.exp (f h)) P :=
  Integrable.of_bound hf.exp.aestronglyMeasurable (Real.exp M) (ae_of_all _ fun h ↦
    (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (hM h))))

private lemma isProbabilityMeasure_tilted_bounded {ℋ : Type*} [MeasurableSpace ℋ]
    (P : Measure ℋ) [IsProbabilityMeasure P] {f : ℋ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ h, |f h| ≤ M) : IsProbabilityMeasure (P.tilted f) :=
  isProbabilityMeasure_tilted (integrable_exp_of_bounded hf hM)

private lemma klDiv_tilted_ne_top_bounded {ℋ : Type*} [MeasurableSpace ℋ]
    (P : Measure ℋ) [IsProbabilityMeasure P] {f : ℋ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ h, |f h| ≤ M) : klDiv (P.tilted f) P ≠ ∞ := by
  have heq : gibbsPosterior P (fun h ↦ -f h) = P.tilted f := by
    rw [gibbsPosterior_eq_tilted]; exact tilted_congr (ae_of_all _ fun _ ↦ neg_neg _)
  rw [← heq]
  exact InformationTheory.klDiv_gibbsPosterior_self_ne_top hf.neg.aemeasurable
    ⟨-M, ae_of_all _ fun h ↦ neg_le_neg ((le_abs_self _).trans (hM h))⟩

private lemma toReal_klDiv_tilted_bounded {ℋ : Type*} [MeasurableSpace ℋ]
    (P : Measure ℋ) [IsProbabilityMeasure P] {f : ℋ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ h, |f h| ≤ M) :
    (klDiv (P.tilted f) P).toReal =
      (∫ h, f h ∂(P.tilted f)) - Real.log (∫ h, Real.exp (f h) ∂P) := by
  have heq : gibbsPosterior P (fun h ↦ -f h) = P.tilted f := by
    rw [gibbsPosterior_eq_tilted]; exact tilted_congr (ae_of_all _ fun _ ↦ neg_neg _)
  have hZ : ProbabilityTheory.gibbsPartition P (fun h ↦ -f h) = ∫ h, Real.exp (f h) ∂P := by
    simp [ProbabilityTheory.gibbsPartition_eq_integral]
  have hid := InformationTheory.toReal_klDiv_gibbsPosterior_add_integral (γ := P)
    (c := fun h ↦ -f h) hf.neg.aemeasurable
    ⟨-M, ae_of_all _ fun h ↦ neg_le_neg ((le_abs_self _).trans (hM h))⟩
  rw [heq, hZ, integral_neg] at hid; linarith

private lemma donskerVaradhan_integral_le {ℋ : Type*} [MeasurableSpace ℋ] {P Q : Measure ℋ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : ℋ → ℝ} (hf : Integrable f Q)
    (hef : Integrable (fun h ↦ Real.exp (f h)) P) (hkl : klDiv Q P ≠ ∞) :
    (∫ h, f h ∂Q) - (klDiv Q P).toReal ≤ Real.log (∫ h, Real.exp (f h) ∂P) := by
  have h := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf hef
  have hreal : (∫ h, f h ∂Q) - Real.log (∫ h, Real.exp (f h) ∂P) ≤ (klDiv Q P).toReal := by
    by_cases hnn : 0 ≤ (∫ h, f h ∂Q) - Real.log (∫ h, Real.exp (f h) ∂P)
    · simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono hkl h
    · exact (not_le.mp hnn).le.trans ENNReal.toReal_nonneg
  linarith

/-- Gibbs-tilt attainment, uniqueness, and dual supremum for Donsker–Varadhan duality
on canonical `Measure.tilted`. -/
theorem donskerVaradhan_gibbs_attainment {ℋ : Type*} [MeasurableSpace ℋ]
    (P : Measure ℋ) [IsProbabilityMeasure P] {f : ℋ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ h, |f h| ≤ M) :
    (∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
      (∫ h, f h ∂Q) - (klDiv Q P).toReal ≤ Real.log (∫ h, Real.exp (f h) ∂P)) ∧
    (IsProbabilityMeasure (P.tilted f) ∧ klDiv (P.tilted f) P ≠ ∞ ∧
      (∫ h, f h ∂(P.tilted f)) - (klDiv (P.tilted f) P).toReal =
        Real.log (∫ h, Real.exp (f h) ∂P)) ∧
    (∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
      ((∫ h, f h ∂Q) - (klDiv Q P).toReal = Real.log (∫ h, Real.exp (f h) ∂P) ↔
        Q = P.tilted f)) ∧
    (sSup {v : ℝ | ∃ (Q : Measure ℋ) (_ : IsProbabilityMeasure Q), klDiv Q P ≠ ∞ ∧
        v = (∫ h, f h ∂Q) - (klDiv Q P).toReal} = Real.log (∫ h, Real.exp (f h) ∂P)) := by
  have hexp := integrable_exp_of_bounded (P := P) hf hM
  have hQstar_prob := isProbabilityMeasure_tilted_bounded P hf hM
  have hQstar_kl := klDiv_tilted_ne_top_bounded P hf hM
  have hQstar_eq : (∫ h, f h ∂(P.tilted f)) - (klDiv (P.tilted f) P).toReal =
      Real.log (∫ h, Real.exp (f h) ∂P) := by rw [toReal_klDiv_tilted_bounded P hf hM]; ring
  have h_upper : ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
      (∫ h, f h ∂Q) - (klDiv Q P).toReal ≤ Real.log (∫ h, Real.exp (f h) ∂P) :=
    fun Q _ hkl ↦ donskerVaradhan_integral_le (integrable_of_bounded hf hM) hexp hkl
  have h_uniq : ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
      ((∫ h, f h ∂Q) - (klDiv Q P).toReal = Real.log (∫ h, Real.exp (f h) ∂P) ↔
        Q = P.tilted f) := fun Q _ hkl ↦ by
    have heq_g : gibbsPosterior P (fun h ↦ -f h) = P.tilted f := by
      rw [gibbsPosterior_eq_tilted]; exact tilted_congr (ae_of_all _ fun _ ↦ neg_neg _)
    have hZ : gibbsPartition P (fun h ↦ -f h) = ∫ h, Real.exp (f h) ∂P := by
      simp [gibbsPartition_eq_integral]
    have hbdd : ∃ m : ℝ, ∀ᵐ h ∂P, m ≤ -f h :=
      ⟨-M, ae_of_all _ fun h ↦ neg_le_neg ((le_abs_self _).trans (hM h))⟩
    have hiff := InformationTheory.toReal_klDiv_add_integral_eq_neg_log_gibbsPartition_iff
      (μ := Q) hf.neg.aemeasurable hbdd (integrable_of_bounded hf hM).neg hkl
    change (klDiv Q P).toReal + ∫ h, -f h ∂Q = -Real.log (gibbsPartition P fun h ↦ -f h) ↔
      Q = gibbsPosterior P fun h ↦ -f h at hiff
    rw [heq_g, hZ, integral_neg] at hiff; rw [← hiff]; constructor <;> intro h <;> linarith
  let S : Set ℝ := {v : ℝ | ∃ (Q : Measure ℋ) (_ : IsProbabilityMeasure Q), klDiv Q P ≠ ∞ ∧
    v = (∫ h, f h ∂Q) - (klDiv Q P).toReal}
  have hmem : Real.log (∫ h, Real.exp (f h) ∂P) ∈ S :=
    ⟨P.tilted f, hQstar_prob, hQstar_kl, hQstar_eq.symm⟩
  exact ⟨h_upper, ⟨hQstar_prob, hQstar_kl, hQstar_eq⟩, h_uniq,
    le_antisymm (csSup_le ⟨_, hmem⟩ fun v ⟨Q, _, hkl, hv⟩ ↦ hv ▸ h_upper Q hkl)
      (le_csSup ⟨_, by rintro v ⟨Q, _, hkl, rfl⟩; exact h_upper Q hkl⟩ hmem)⟩

/-- **Full Donsker–Varadhan Variational KL Duality**. -/
theorem donskerVaradhan_variational_kl_duality {ℋ : Type*} [MeasurableSpace ℋ] :
    (∀ (Q P : Measure ℋ) [IsProbabilityMeasure Q] [IsProbabilityMeasure P],
      klDiv Q P = ⨆ (f : ℋ → ℝ) (_ : Measurable f) (_ : ∃ C : ℝ, ∀ h, |f h| ≤ C),
        ENNReal.ofReal ((∫ h, f h ∂Q) - Real.log (∫ h, Real.exp (f h) ∂P))) ∧
    (∀ (Q P : Measure ℋ) [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (f : ℋ → ℝ),
      Integrable f Q → Integrable (fun h ↦ Real.exp (f h)) P → klDiv Q P ≠ ∞ →
      (∫ h, f h ∂Q) - (klDiv Q P).toReal ≤ Real.log (∫ h, Real.exp (f h) ∂P)) ∧
    (∀ (P : Measure ℋ) [IsProbabilityMeasure P] (f : ℋ → ℝ), Measurable f →
      ∀ M : ℝ, (∀ h, |f h| ≤ M) →
      sSup {v : ℝ | ∃ (Q : Measure ℋ) (_ : IsProbabilityMeasure Q), klDiv Q P ≠ ∞ ∧
          v = (∫ h, f h ∂Q) - (klDiv Q P).toReal} = Real.log (∫ h, Real.exp (f h) ∂P) ∧
      (∫ h, f h ∂(P.tilted f)) - (klDiv (P.tilted f) P).toReal =
        Real.log (∫ h, Real.exp (f h) ∂P)) := by
  refine ⟨fun Q P _ _ ↦ TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp,
    fun Q P _ _ f hf hef hkl ↦ donskerVaradhan_integral_le hf hef hkl,
    fun P _ f hf M hM ↦ ?_⟩
  obtain ⟨_, ⟨_, _, heq⟩, _, hsup⟩ := donskerVaradhan_gibbs_attainment P hf hM; exact ⟨hsup, heq⟩

/-- Scaled Donsker–Varadhan Gibbs attainment at inverse temperature `lam > 0`. -/
theorem donskerVaradhan_scaled_gibbs_attainment {ℋ : Type*} [MeasurableSpace ℋ]
    (P : Measure ℋ) [IsProbabilityMeasure P] {f : ℋ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ h, |f h| ≤ M) {lam : ℝ} (hlam : 0 < lam) :
    let Q := P.tilted (fun h ↦ lam * f h)
    IsProbabilityMeasure Q ∧ klDiv Q P ≠ ∞ ∧
      (∫ h, f h ∂Q) - (klDiv Q P).toReal / lam =
        Real.log (∫ h, Real.exp (lam * f h) ∂P) / lam := by
  intro Q
  have hlf_meas : Measurable (fun h ↦ lam * f h) := hf.const_mul lam
  have hlf_bdd : ∀ h, |lam * f h| ≤ lam * M := fun h ↦ by
    rw [abs_mul, abs_of_pos hlam]; exact mul_le_mul_of_nonneg_left (hM h) hlam.le
  refine ⟨isProbabilityMeasure_tilted_bounded P hlf_meas hlf_bdd,
    klDiv_tilted_ne_top_bounded P hlf_meas hlf_bdd, ?_⟩
  have h_eq := toReal_klDiv_tilted_bounded P hlf_meas hlf_bdd
  rw [integral_const_mul] at h_eq; rw [h_eq]; field_simp [hlam.ne']; ring

private lemma nonempty_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra h
  have h0 : μ Set.univ = 0 := Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h) ▸ measure_empty
  simpa [h0] using (IsProbabilityMeasure.measure_univ (μ := μ))

private lemma prob_inter_ge_of_compl {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {E₁ E₂ : Set Ω} (h1 : MeasurableSet E₁) (h2 : MeasurableSet E₂)
    {d1 d2 : ℝ} (hp1 : 1 - d1 ≤ ν.real E₁) (hp2 : 1 - d2 ≤ ν.real E₂) :
    1 - (d1 + d2) ≤ ν.real (E₁ ∩ E₂) := by
  have hc1 : ν.real E₁ᶜ ≤ d1 := by rw [measureReal_compl h1, probReal_univ] at *; linarith
  have hc2 : ν.real E₂ᶜ ≤ d2 := by rw [measureReal_compl h2, probReal_univ] at *; linarith
  have hc : ν.real (E₁ ∩ E₂)ᶜ ≤ d1 + d2 := by
    rw [Set.compl_inter]; exact (measureReal_union_le _ _).trans (by linarith)
  rw [measureReal_compl (h1.inter h2), probReal_univ] at hc; linarith

private lemma pacBayes_master_exponential {ℋ 𝒟 : Type*} [MeasurableSpace ℋ] [MeasurableSpace 𝒟]
    (P : Measure ℋ) (ν : Measure 𝒟) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {Δ : ℋ → 𝒟 → ℝ} (hΔ_meas : Measurable (Function.uncurry Δ))
    {B : ℝ} (hΔ_bdd : ∀ h x, |Δ h x| ≤ B)
    {C : ℝ} (hC : 0 < C) (hmgf : ∀ h, ∫ x, Real.exp (Δ h x) ∂ν ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set 𝒟, MeasurableSet E ∧ 1 - δ ≤ ν.real E ∧
      ∀ x ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        ∫ h, Δ h x ∂Q ≤ (klDiv Q P).toReal + Real.log C + Real.log (1 / δ) := by
  let Z : 𝒟 → ℝ := fun x ↦ ∫ h, Real.exp (Δ h x) ∂P
  have hexp_meas : Measurable (fun p : ℋ × 𝒟 ↦ Real.exp (Δ p.1 p.2)) :=
    Real.continuous_exp.measurable.comp hΔ_meas
  have hZ_meas : Measurable Z := hexp_meas.stronglyMeasurable.integral_prod_left.measurable
  have hexp_int_P : ∀ x, Integrable (fun h ↦ Real.exp (Δ h x)) P := fun x ↦
    integrable_exp_of_bounded (hΔ_meas.comp (measurable_id.prodMk measurable_const))
      (fun h ↦ hΔ_bdd h x)
  have hZ_pos : ∀ x, 0 < Z x := fun x ↦ (Real.exp_pos (-B)).trans_le
    ((by simp [integral_const, probReal_univ] : Real.exp (-B) = ∫ _ : ℋ, Real.exp (-B) ∂P).trans_le
      (integral_mono (integrable_const _) (hexp_int_P x)
        fun h ↦ Real.exp_le_exp.mpr (neg_le_of_abs_le (hΔ_bdd h x))))
  have hZ_int : Integrable Z ν :=
    Integrable.of_bound hZ_meas.aestronglyMeasurable (Real.exp B) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hZ_pos x).le]
      exact (integral_mono (hexp_int_P x) (integrable_const _) fun h ↦
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hΔ_bdd h x))).trans_eq
        (by simp [integral_const, probReal_univ]))
  have h_prod_int : Integrable (fun p : ℋ × 𝒟 ↦ Real.exp (Δ p.1 p.2)) (P.prod ν) :=
    Integrable.of_bound hexp_meas.aestronglyMeasurable (Real.exp B) (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hΔ_bdd p.1 p.2)))
  have hZ_int_le : ∫ x, Z x ∂ν ≤ C := by
    rw [(integral_integral_swap h_prod_int).symm]
    exact (integral_mono h_prod_int.integral_prod_left (integrable_const C) hmgf).trans_eq
      (by simp [integral_const, probReal_univ])
  let E : Set 𝒟 := {x : 𝒟 | Z x ≤ C / δ}
  have hE_meas : MeasurableSet E := measurableSet_le hZ_meas measurable_const
  have hE_prob : 1 - δ ≤ ν.real E := by
    have hpos := div_pos hC hδ
    have hmk := (mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx ↦ Set.mem_ofPred_eq.mpr
      (lt_of_not_ge (show ¬ Z x ≤ C / δ from hx)).le : Eᶜ ⊆ {x : 𝒟 | C / δ ≤ Z x}))
      hpos.le).trans ((mul_meas_ge_le_integral_of_nonneg
      (ae_of_all ν fun x ↦ (hZ_pos x).le) hZ_int (C / δ)).trans hZ_int_le)
    have hc_le : ν.real Eᶜ ≤ δ :=
      ((le_div_iff₀' (b := C) hpos).mpr hmk).trans_eq (by field_simp [hC.ne', hδ.ne'])
    rw [measureReal_compl hE_meas, probReal_univ] at hc_le; linarith
  refine ⟨E, hE_meas, hE_prob, fun x hx Q _ hkl ↦ ?_⟩
  have hΔx_int : Integrable (fun h ↦ Δ h x) Q := integrable_of_bounded (P := Q)
    (hΔ_meas.comp (measurable_id.prodMk measurable_const)) (fun h ↦ hΔ_bdd h x)
  have hdv := donskerVaradhan_integral_le hΔx_int (hexp_int_P x) hkl
  have hlog : Real.log (∫ h, Real.exp (Δ h x) ∂P) ≤ Real.log C + Real.log (1 / δ) :=
    (Real.log_le_log (hZ_pos x) hx).trans_eq
      (by rw [div_eq_mul_one_div, Real.log_mul hC.ne' (one_div_pos.mpr hδ).ne'])
  linarith

private lemma pacBayes_hoeffding_one_side {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) (P_X : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {n : ℕ} (hn : 0 < n) {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    {a b : ℝ} (hL_bdd : ∀ h z, L h z ∈ Set.Icc a b)
    {lam δ s : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (hs : s ^ 2 = 1) :
    ∃ E : Set (Fin n → α), MeasurableSet E ∧ 1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P_X).real E ∧
      ∀ x ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        s * lam * (∫ h, (∫ z, L h z ∂P_X) ∂Q - ∫ h, empAvg x (L h) ∂Q) ≤
          (klDiv Q P).toReal + lam ^ 2 * (b - a) ^ 2 / (8 * (n : ℝ)) + Real.log (1 / δ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hab : a ≤ b := (hL_bdd (nonempty_of_prob P).some (nonempty_of_prob P_X).some).1.trans
    (hL_bdd (nonempty_of_prob P).some (nonempty_of_prob P_X).some).2
  let ν : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P_X
  let pop : ℋ → ℝ := fun h ↦ ∫ z, L h z ∂P_X
  let emp : ℋ → (Fin n → α) → ℝ := fun h x ↦ empAvg x (L h)
  let Δ : ℋ → (Fin n → α) → ℝ := fun h x ↦ (s * lam) * (pop h - emp h x)
  have hpop_meas : Measurable pop := hL.stronglyMeasurable.integral_prod_right.measurable
  have hemp_meas : Measurable (Function.uncurry emp) := measurable_empAvg hL
  have hpop_mem : ∀ h, pop h ∈ Set.Icc a b := fun h ↦
    integral_mem_Icc_of_mem_Icc (hL.comp (measurable_const.prodMk measurable_id)) (hL_bdd h)
  have hemp_mem : ∀ h x, emp h x ∈ Set.Icc a b := fun h x ↦ empAvg_mem_Icc x (hL_bdd h)
  have hΔ_meas : Measurable (Function.uncurry Δ) := by
    change Measurable (fun p : ℋ × (Fin n → α) ↦ (s * lam) * (pop p.1 - Function.uncurry emp p))
    exact ((hpop_meas.comp measurable_fst).sub hemp_meas).const_mul (s * lam)
  have hs_abs : |s| = 1 :=
    (sq_eq_one_iff.mp (by rw [sq_abs, hs])).resolve_right (by linarith [abs_nonneg s])
  have hΔ_bdd : ∀ h x, |Δ h x| ≤ lam * (b - a) := fun h x ↦ by
    dsimp only [Δ]; rw [abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [(hpop_mem h).1, (hemp_mem h x).2],
      by linarith [(hpop_mem h).2, (hemp_mem h x).1]⟩) hlam.le
  have hmgf : ∀ h, ∫ x, Real.exp (Δ h x) ∂ν ≤ Real.exp (lam ^ 2 * (b - a) ^ 2 / (8 * (n : ℝ))) :=
    fun h ↦ by
    have hLh : Measurable (L h) := hL.comp (measurable_const.prodMk measurable_id)
    have h1 := hasSubgaussianMGF_sub_mean_of_mem_Icc_bounds hLh hab (hL_bdd h) (μ := pop h) rfl
    have hcoord : ∀ i : Fin n, HasSubgaussianMGF (fun x ↦ L h (x i) - pop h)
        ⟨((b - a) / 2) ^ 2, by positivity⟩ ν := fun i ↦
      HasSubgaussianMGF.of_map (μ := ν) (X := fun z ↦ L h z - pop h)
        (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval (fun _ : Fin n ↦ P_X) i).map_eq.symm ▸ h1)
    have hind : iIndepFun (fun (i : Fin n) x ↦ L h (x i) - pop h) ν :=
      iIndepFun_pi fun i ↦ (hLh.sub measurable_const).aemeasurable
    let c₀ : ℝ≥0 := ⟨((b - a) / 2) ^ 2, by positivity⟩
    have hsum := (HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ) (c := fun _ ↦ c₀)
      (fun i _ ↦ hcoord i)).mgf_le (-(s * lam) * (n : ℝ)⁻¹)
    rw [mgf] at hsum
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hfn : (fun x ↦ Real.exp (-(s * lam) * (n : ℝ)⁻¹ * ∑ i : Fin n, (L h (x i) - pop h))) =
        fun x ↦ Real.exp (Δ h x) := by
      funext x; congr 1
      simp only [Δ, emp, empAvg, Fintype.card_fin, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hn_ne]; ring
    have hce : (((∑ _ : Fin n, c₀ : ℝ≥0) : ℝ)) = (n : ℝ) * ((b - a) / 2) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
        NNReal.coe_natCast]; rfl
    rw [hfn] at hsum; refine hsum.trans_eq (congrArg Real.exp ?_)
    rw [hce]
    calc (n : ℝ) * ((b - a) / 2) ^ 2 * (-(s * lam) * (n : ℝ)⁻¹) ^ 2 / 2
        = s ^ 2 * (lam ^ 2 * (b - a) ^ 2 / (8 * (n : ℝ))) := by field_simp [hn_ne]; ring
      _ = lam ^ 2 * (b - a) ^ 2 / (8 * (n : ℝ)) := by rw [hs, one_mul]
  obtain ⟨E, hE_m, hE_p, hE_b⟩ := pacBayes_master_exponential P ν hΔ_meas hΔ_bdd
    (Real.exp_pos _) hmgf hδ
  refine ⟨E, hE_m, hE_p, fun x hx Q _ hkl ↦ ?_⟩
  have hpop_int : Integrable pop Q := integrable_of_mem_Icc (P := Q) hpop_meas hpop_mem
  have hemp_int : Integrable (fun h ↦ emp h x) Q := integrable_of_mem_Icc (P := Q)
    (hemp_meas.comp (measurable_id.prodMk measurable_const)) (fun h ↦ hemp_mem h x)
  have hbd := hE_b x hx Q hkl; dsimp only [Δ] at hbd
  rw [integral_const_mul, integral_sub hpop_int hemp_int, Real.log_exp] at hbd; exact hbd

private lemma pacBayes_hoeffding_abs_fixed_temp {ℋ α : Type*} [MeasurableSpace ℋ]
    [MeasurableSpace α]
    (P : Measure ℋ) (P_X : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {n : ℕ} (hn : 0 < n) {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    {a b : ℝ} (hL_bdd : ∀ h z, L h z ∈ Set.Icc a b) {lam : ℝ} (hlam : 0 < lam) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ E : Set (Fin n → α), MeasurableSet E ∧ 1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P_X).real E ∧
      ∀ x ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        |∫ h, (∫ z, L h z ∂P_X) ∂Q - ∫ h, empAvg x (L h) ∂Q| ≤
          ((klDiv Q P).toReal + Real.log (2 / δ)) / lam + lam * (b - a) ^ 2 / (8 * (n : ℝ)) := by
  obtain ⟨E₁, hE₁_m, hE₁_p, hE₁_b⟩ :=
    pacBayes_hoeffding_one_side P P_X hn hL hL_bdd hlam (half_pos hδ) (s := 1) (by norm_num)
  obtain ⟨E₂, hE₂_m, hE₂_p, hE₂_b⟩ :=
    pacBayes_hoeffding_one_side P P_X hn hL hL_bdd hlam (half_pos hδ) (s := -1) (by norm_num)
  refine ⟨E₁ ∩ E₂, hE₁_m.inter hE₂_m, ?_, fun x ⟨hx₁, hx₂⟩ Q _ hkl ↦ ?_⟩
  · simpa [add_halves] using prob_inter_ge_of_compl (Measure.pi fun _ : Fin n ↦ P_X)
      hE₁_m hE₂_m hE₁_p hE₂_p
  · have hb1 := hE₁_b x hx₁ Q hkl; have hb2 := hE₂_b x hx₂ Q hkl
    rw [show (1 : ℝ) / (δ / 2) = 2 / δ by ring] at hb1 hb2
    have h_abs : |(∫ h, (∫ z, L h z ∂P_X) ∂Q - ∫ h, empAvg x (L h) ∂Q) * lam| ≤
        (klDiv Q P).toReal + lam ^ 2 * (b - a) ^ 2 / (8 * (n : ℝ)) + Real.log (2 / δ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hlam] at h_abs
    refine (mul_le_mul_iff_left₀ hlam).mp (h_abs.trans_eq ?_); field_simp [hlam.ne']; ring

/-- **McAllester's PAC-Bayes Generalization Bound**. -/
theorem mcallester_pacBayes_generalization_bound
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) (P_X : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {n : ℕ} (hn : 0 < n) {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    {a b : ℝ} (hL_bdd : ∀ h z, L h z ∈ Set.Icc a b) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set (Fin n → α), MeasurableSet E ∧ 1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P_X).real E ∧
      ∀ x ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        (|∫ h, (∫ z, L h z ∂P_X) ∂Q - ∫ h, ((n : ℝ)⁻¹ * ∑ i : Fin n, L h (x i)) ∂Q| ≤
          2 * (b - a) * Real.sqrt (((klDiv Q P).toReal + Real.log (4 / δ)) / (2 * (n : ℝ)))) ∧
        (∫ h, (∫ z, L h z ∂P_X) ∂Q ≤ ∫ h, ((n : ℝ)⁻¹ * ∑ i : Fin n, L h (x i)) ∂Q +
          2 * (b - a) * Real.sqrt (((klDiv Q P).toReal + Real.log (4 / δ)) / (2 * (n : ℝ)))) := by
  have hab : a ≤ b := (hL_bdd (nonempty_of_prob P).some (nonempty_of_prob P_X).some).1.trans
    (hL_bdd (nonempty_of_prob P).some (nonempty_of_prob P_X).some).2
  let ν : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P_X
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · refine ⟨Set.univ, MeasurableSet.univ, by simp [probReal_univ, hδ0.le], fun x _ Q _ _ ↦ ?_⟩
    have hL_eq : ∀ h z, L h z = a := fun h z ↦ le_antisymm (hL_bdd h z).2 (hL_bdd h z).1
    have hpop : ∀ h, ∫ z, L h z ∂P_X = a := fun h ↦ by simp [hL_eq h, integral_const, probReal_univ]
    have hemp : ∀ h, (n : ℝ)⁻¹ * ∑ i : Fin n, L h (x i) = a := fun h ↦ by
      simp [hL_eq h, (Nat.cast_pos.mpr hn).ne']
    simp_rw [hpop, hemp]; simp [integral_const, probReal_univ]
  · set w : ℝ := b - a; have hw_pos : 0 < w := sub_pos.mpr hab_lt
    set L₀ : ℝ := Real.log (4 / δ)
    have hL₀_ge : 2 * Real.log 2 ≤ L₀ := by
      rw [show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num, ← Real.log_pow,
        show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact Real.log_le_log (by norm_num) (le_div_self (by norm_num) hδ0 hδ1)
    have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (mul_pos two_pos (Real.log_pos one_lt_two)) hL₀_ge
    let δk : ℕ → ℝ := fun k ↦ δ / 2 ^ (k + 1)
    let lamk : ℕ → ℝ := fun k ↦ Real.sqrt (8 * (n : ℝ) * ((2 : ℝ) ^ k * L₀) / w ^ 2)
    have h_step : ∀ k : ℕ, ∃ Ek : Set (Fin n → α), MeasurableSet Ek ∧ 1 - δk k ≤ ν.real Ek ∧
        ∀ x ∈ Ek, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
          |∫ h, (∫ z, L h z ∂P_X) ∂Q - ∫ h, empAvg x (L h) ∂Q| ≤
            ((klDiv Q P).toReal + Real.log (2 / δk k)) / lamk k + lamk k * w ^ 2 / (8 * (n : ℝ)) :=
      fun k ↦ pacBayes_hoeffding_abs_fixed_temp P P_X hn hL hL_bdd
        (Real.sqrt_pos.mpr (by positivity)) (by positivity : 0 < δk k)
    choose Ek hEk_m hEk_p hEk_b using h_step
    let E : Set (Fin n → α) := ⋂ k : ℕ, Ek k
    have hE_m : MeasurableSet E := MeasurableSet.iInter hEk_m
    have hE_p : 1 - δ ≤ ν.real E := by
      have h_le_enn : ∀ k : ℕ, ν (Ek k)ᶜ ≤ ENNReal.ofReal (δk k) := fun k ↦ by
        have hc : ν.real (Ek k)ᶜ ≤ δk k := by
          rw [measureReal_compl (hEk_m k), probReal_univ] at *; linarith [hEk_p k]
        simpa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)] using
          ENNReal.ofReal_le_ofReal hc
      have hδk_eq : ∀ k : ℕ, δk k = (δ / 2) * (1 / 2 : ℝ) ^ k := fun k ↦ by
        dsimp [δk]; rw [div_pow, one_pow, pow_succ]; field_simp
      have hhalf : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      have h_sum_enn : (∑' k : ℕ, ENNReal.ofReal (δk k)) = ENNReal.ofReal δ := by
        simp_rw [hδk_eq, ENNReal.ofReal_mul (by positivity : 0 ≤ δ / 2),
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        rw [ENNReal.tsum_mul_left, hhalf, ENNReal.tsum_geometric_two, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by positivity), show (δ / 2) * 2 = δ by ring]
      have hc_real : ν.real Eᶜ ≤ δ := by
        have hc_enn : ν Eᶜ ≤ ENNReal.ofReal δ :=
          (Set.compl_iInter Ek ▸ measure_iUnion_le _).trans
            ((tsum_le_tsum h_le_enn).trans_eq h_sum_enn)
        simpa [measureReal_def, ENNReal.toReal_ofReal hδ0.le] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hc_enn
      rw [measureReal_compl hE_m, probReal_univ] at hc_real; linarith
    refine ⟨E, hE_m, hE_p, fun x hx Q _ hkl ↦ ?_⟩
    set u : ℝ := (klDiv Q P).toReal + L₀
    obtain ⟨k, hk_lo, hk_hi⟩ := exists_nat_pow_near
      ((one_le_div hL₀_pos).mpr (le_add_of_nonneg_left ENNReal.toReal_nonneg) : 1 ≤ u / L₀)
      one_lt_two
    set Rk : ℝ := (2 : ℝ) ^ k * L₀
    have hRk_pos : 0 < Rk := by positivity
    have hRk_le : Rk ≤ u := (le_div_iff₀ hL₀_pos).mp hk_lo
    have hu_lt : u < 2 * Rk := by
      have := (div_lt_iff₀ hL₀_pos).mp hk_hi
      linarith [show (2 : ℝ) ^ (k + 1) * L₀ = 2 * Rk by dsimp [Rk]; ring]
    have hk_log : (k : ℝ) * Real.log 2 ≤ Rk / 2 := by
      have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast k.lt_two_pow_self.le
      calc (k : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ k * Real.log 2 :=
            mul_le_mul_of_nonneg_right hk_pow (Real.log_pos one_lt_two).le
        _ ≤ (2 : ℝ) ^ k * (L₀ / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = Rk / 2 := by dsimp [Rk]; ring
    have hlog_eq : Real.log (2 / δk k) = L₀ + (k : ℝ) * Real.log 2 := by
      have h2d : 2 / δk k = (4 / δ) * (2 : ℝ) ^ k := by dsimp [δk]; field_simp; ring
      rw [h2d, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlam_pos : 0 < lamk k := Real.sqrt_pos.mpr (by positivity)
    have hlam_sq : lamk k ^ 2 = 8 * (n : ℝ) * Rk / w ^ 2 := Real.sq_sqrt (by positivity)
    have hterm2 : lamk k * w ^ 2 / (8 * (n : ℝ)) = Rk / lamk k := (eq_div_iff hlam_pos.ne').mpr
      (by rw [show lamk k * w ^ 2 / (8 * (n : ℝ)) * lamk k = lamk k ^ 2 * w ^ 2 / (8 * (n : ℝ))
        by ring, hlam_sq]; field_simp [(Nat.cast_pos.mpr hn).ne', hw_pos.ne'])
    have hratio : Rk / lamk k = (w / 2) * Real.sqrt (Rk / (2 * (n : ℝ))) := by
      have hsq : (Rk / lamk k) ^ 2 = ((w / 2) * Real.sqrt (Rk / (2 * (n : ℝ)))) ^ 2 := by
        rw [div_pow, hlam_sq, mul_pow (w / 2), Real.sq_sqrt (by positivity)]
        field_simp [(Nat.cast_pos.mpr hn).ne', hw_pos.ne', hRk_pos.ne']; ring
      nlinarith [div_nonneg hRk_pos.le hlam_pos.le,
        mul_nonneg (by positivity : 0 ≤ w / 2) (Real.sqrt_nonneg (Rk / (2 * (n : ℝ))))]
    have hbd_k := hEk_b k x (Set.mem_iInter.mp hx k) Q hkl
    have hnum_le : (klDiv Q P).toReal + Real.log (2 / δk k) ≤ (5 / 2) * Rk := by linarith
    have hemp_eq : (fun h ↦ empAvg x (L h)) = fun h ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, L h (x i) := by
      funext h; simp [empAvg]
    rw [hemp_eq] at hbd_k
    have hgap : |∫ h, (∫ z, L h z ∂P_X) ∂Q - ∫ h, ((n : ℝ)⁻¹ * ∑ i : Fin n, L h (x i)) ∂Q| ≤
        2 * w * Real.sqrt (u / (2 * (n : ℝ))) :=
      calc _ ≤ ((klDiv Q P).toReal + Real.log (2 / δk k)) / lamk k +
              lamk k * w ^ 2 / (8 * (n : ℝ)) := hbd_k
        _ ≤ ((5 / 2) * Rk) / lamk k + Rk / lamk k := by rw [hterm2]; gcongr
        _ = (7 / 2) * (Rk / lamk k) := by ring
        _ = (7 / 4) * w * Real.sqrt (Rk / (2 * (n : ℝ))) := by rw [hratio]; ring
        _ ≤ 2 * w * Real.sqrt (u / (2 * (n : ℝ))) :=
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hRk_le
              (by positivity))) (by positivity)).trans
              (by nlinarith [Real.sqrt_nonneg (u / (2 * (n : ℝ)))])
    exact ⟨hgap, by linarith [(le_abs_self _).trans hgap]⟩

/-- McAllester's PAC-Bayes Generalization Bound specialized to `[0, 1]`-valued losses. -/
theorem mcallester_pacBayes_unit_bound
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) (P_X : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {n : ℕ} (hn : 0 < n) {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    (hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set (Fin n → α), MeasurableSet E ∧ 1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P_X).real E ∧
      ∀ x ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        (|∫ h, (∫ z, L h z ∂P_X) ∂Q - ∫ h, ((n : ℝ)⁻¹ * ∑ i : Fin n, L h (x i)) ∂Q| ≤
          2 * Real.sqrt (((klDiv Q P).toReal + Real.log (4 / δ)) / (2 * (n : ℝ)))) ∧
        (∫ h, (∫ z, L h z ∂P_X) ∂Q ≤ ∫ h, ((n : ℝ)⁻¹ * ∑ i : Fin n, L h (x i)) ∂Q +
          2 * Real.sqrt (((klDiv Q P).toReal + Real.log (4 / δ)) / (2 * (n : ℝ)))) := by
  obtain ⟨E, hE_m, hE_p, hE_b⟩ :=
    mcallester_pacBayes_generalization_bound P P_X hn hL hL_bdd hδ0 hδ1
  exact ⟨E, hE_m, hE_p, fun x hx Q _ hkl ↦ by simpa using hE_b x hx Q hkl⟩

private lemma catoni_exp_neg_lt_secant {a z : ℝ} (ha : 0 < a) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (-a * z) < 1 - z * (1 - Real.exp (-a)) := by
  have hsc := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-a))
    (neg_ne_zero.mpr ha.ne').symm (sub_pos.mpr hz.2) hz.1 (sub_add_cancel 1 z)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hsc
  rw [show z * -a = -a * z by ring] at hsc; linarith

/-- **Catoni's PAC-Bayes Generalization Bound** (exact nonlinear and linearized forms). -/
theorem catoni_pacBayes_generalization_bound
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) (P_X : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {N : ℕ} (hN : 0 < N) {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    (hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1) {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set (Fin N → α), MeasurableSet E ∧ 1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P_X).real E ∧
      ∀ x ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        (∫ h, (∫ z, L h z ∂P_X) ∂Q ≤
          (1 - Real.exp (-(lam / (N : ℝ)) *
            (∫ h, ((N : ℝ)⁻¹ * ∑ i : Fin N, L h (x i)) ∂Q +
              ((klDiv Q P).toReal + Real.log (1 / δ)) / lam))) /
            (1 - Real.exp (-(lam / (N : ℝ))))) ∧
        (∫ h, (∫ z, L h z ∂P_X) ∂Q ≤ (lam / (N : ℝ)) *
          (∫ h, ((N : ℝ)⁻¹ * ∑ i : Fin N, L h (x i)) ∂Q +
            ((klDiv Q P).toReal + Real.log (1 / δ)) / lam) /
            (1 - Real.exp (-(lam / (N : ℝ))))) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let a : ℝ := lam / (N : ℝ); have ha_pos : 0 < a := div_pos hlam (Nat.cast_pos.mpr hN)
  let ν : Measure (Fin N → α) := Measure.pi fun _ : Fin N ↦ P_X
  let pop : ℋ → ℝ := fun h ↦ ∫ z, L h z ∂P_X
  let emp : ℋ → (Fin N → α) → ℝ := fun h x ↦ empAvg x (L h)
  have hpop_meas : Measurable pop := hL.stronglyMeasurable.integral_prod_right.measurable
  have hemp_meas : Measurable (Function.uncurry emp) := measurable_empAvg hL
  have hpop_mem : ∀ h, pop h ∈ Set.Icc (0 : ℝ) 1 := fun h ↦
    integral_mem_Icc_of_mem_Icc (hL.comp (measurable_const.prodMk measurable_id)) (hL_bdd h)
  have hemp_mem : ∀ h x, emp h x ∈ Set.Icc (0 : ℝ) 1 := fun h x ↦ empAvg_mem_Icc x (hL_bdd h)
  have hphi_meas : Measurable (fun h ↦ catoniPhi a (pop h)) := by
    simp only [catoniPhi_eq]
    exact (((measurable_const.sub (hpop_meas.mul measurable_const)).log).neg).div measurable_const
  let Δ : ℋ → (Fin N → α) → ℝ := fun h x ↦ lam * (catoniPhi a (pop h) - emp h x)
  have hΔ_meas : Measurable (Function.uncurry Δ) :=
    ((hphi_meas.comp measurable_fst).sub hemp_meas).const_mul lam
  have hΔ_bdd : ∀ h x, |Δ h x| ≤ lam := fun h x ↦ by
    have hpm := catoniPhi_mem_Icc ha_pos (hpop_mem h); rw [abs_mul, abs_of_pos hlam]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hpm.1, (hemp_mem h x).2],
      by linarith [hpm.2, (hemp_mem h x).1]⟩) hlam.le).trans_eq (mul_one lam)
  have hmgf : ∀ h, ∫ x, Real.exp (Δ h x) ∂ν ≤ 1 := fun h ↦ by
    let c : ℝ := 1 - pop h * (1 - Real.exp (-a))
    have hc_nn : 0 ≤ 1 - Real.exp (-a) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha_pos.le))
    have hc_pos : 0 < c := by
      have := mul_le_mul_of_nonneg_right (hpop_mem h).2 hc_nn; linarith [Real.exp_pos (-a)]
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have h_split : ∀ x : Fin N → α, Real.exp (Δ h x) =
        (c⁻¹) ^ N * ∏ i : Fin N, Real.exp (-a * L h (x i)) := fun x ↦ by
      have hlam_eq : lam * catoniPhi a (pop h) = (N : ℝ) * (-Real.log c) := by
        dsimp [a, c]; rw [catoniPhi_eq]; field_simp [hlam.ne', hN_ne]
      have hemp_eq : -lam * emp h x = ∑ i : Fin N, (-a * L h (x i)) := by
        dsimp [a, emp, empAvg]; simp only [Fintype.card_fin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [hN_ne]
      rw [show Δ h x = lam * catoniPhi a (pop h) + (-lam * emp h x) by dsimp [Δ]; ring,
        Real.exp_add, hlam_eq, hemp_eq, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hc_pos,
        Real.exp_sum]
    have hLh_meas : Measurable (L h) := hL.comp (measurable_const.prodMk measurable_id)
    have h_int_sec : ∫ z, Real.exp (-a * L h z) ∂P_X ≤ c := by
      have hint1 := integrable_exp_of_bounded (P := P_X) (hLh_meas.const_mul (-a)) (M := a)
        fun z ↦ by
          rw [abs_mul, abs_neg, abs_of_pos ha_pos, abs_of_nonneg (hL_bdd h z).1]
          exact (mul_le_mul_of_nonneg_left (hL_bdd h z).2 ha_pos.le).trans_eq (mul_one a)
      have hint2 : Integrable (fun z ↦ 1 - L h z * (1 - Real.exp (-a))) P_X :=
        (integrable_const 1).sub
          ((integrable_of_mem_Icc (P := P_X) hLh_meas (hL_bdd h)).mul_const _)
      calc ∫ z, Real.exp (-a * L h z) ∂P_X ≤ ∫ z, (1 - L h z * (1 - Real.exp (-a))) ∂P_X :=
            integral_mono hint1 hint2 fun z ↦ by
              rcases eq_or_lt_of_le (hL_bdd h z).1 with hz0 | hz0; · simp [← hz0]
              rcases eq_or_lt_of_le (hL_bdd h z).2 with hz1 | hz1; · simp [hz1]
              exact (catoni_exp_neg_lt_secant ha_pos ⟨hz0, hz1⟩).le
        _ = c := by
            rw [integral_sub (integrable_const 1) ((integrable_of_mem_Icc (P := P_X) hLh_meas
              (hL_bdd h)).mul_const _), integral_mul_const, integral_const, probReal_univ,
              smul_eq_mul, one_mul]
    calc ∫ x, Real.exp (Δ h x) ∂ν
        = (c⁻¹) ^ N * ∫ x : Fin N → α, (∏ i : Fin N, Real.exp (-a * L h (x i))) ∂ν := by
          simp_rw [h_split]; exact integral_const_mul _ _
      _ = (c⁻¹) ^ N * (∫ z, Real.exp (-a * L h z) ∂P_X) ^ N := by
          dsimp [ν]; rw [integral_fintype_prod_eq_pow (fun z ↦ Real.exp (-a * L h z)),
            Fintype.card_fin]
      _ ≤ (c⁻¹) ^ N * c ^ N := by gcongr
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hc_pos.ne', one_pow]
  obtain ⟨E, hE_m, hE_p, hE_b⟩ := pacBayes_master_exponential P ν hΔ_meas hΔ_bdd one_pos hmgf hδ0
  refine ⟨E, hE_m, hE_p, fun x hx Q _ hkl ↦ ?_⟩
  have hphi_int :=
    integrable_of_mem_Icc (P := Q) hphi_meas fun h ↦ catoniPhi_mem_Icc ha_pos (hpop_mem h)
  have hpop_int := integrable_of_mem_Icc (P := Q) hpop_meas hpop_mem
  have hemp_int : Integrable (fun h ↦ emp h x) Q := integrable_of_mem_Icc (P := Q)
    (hemp_meas.comp (measurable_id.prodMk measurable_const)) (fun h ↦ hemp_mem h x)
  have hbd := hE_b x hx Q hkl; dsimp only [Δ] at hbd
  rw [integral_const_mul, integral_sub hphi_int hemp_int, Real.log_one, add_zero] at hbd
  have hjensen := PaperLib.ConvexOn.map_integral_le_real (convexOn_catoniPhi ha_pos)
    (ae_of_all Q hpop_mem) hpop_int hphi_int
  have hdiv : ∫ h, catoniPhi a (pop h) ∂Q - ∫ h, emp h x ∂Q ≤
      ((klDiv Q P).toReal + Real.log (1 / δ)) / lam := (le_div_iff₀ hlam).mpr (by linarith)
  have hphi_le : catoniPhi a (∫ h, pop h ∂Q) ≤
      ∫ h, emp h x ∂Q + ((klDiv Q P).toReal + Real.log (1 / δ)) / lam := by linarith
  have h_cat :=
    (catoniPhi_le_iff ha_pos (integral_mem_Icc_of_mem_Icc hpop_meas hpop_mem)).mp hphi_le
  have hlin := catoniPhiInv_le_div_one_sub_exp ha_pos
    (q := ∫ h, emp h x ∂Q + ((klDiv Q P).toReal + Real.log (1 / δ)) / lam)
  have hemp_eq : (fun h ↦ emp h x) = fun h ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, L h (x i) := by
    funext h; simp [emp, empAvg]
  dsimp only [catoniPhiInv, a] at h_cat hlin
  rw [hemp_eq] at h_cat hlin
  exact ⟨h_cat, h_cat.trans hlin⟩

/-- Gibbs-posterior evaluation of Catoni's PAC-Bayes generalization bound on canonical
`Measure.tilted`. -/
theorem catoni_pacBayes_gibbs_bound
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) (P_X : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {N : ℕ} (hN : 0 < N) {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    (hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1) {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set (Fin N → α), MeasurableSet E ∧ 1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P_X).real E ∧
      ∀ x ∈ E,
        let Q : Measure ℋ := P.tilted (fun h ↦ -lam * ((N : ℝ)⁻¹ * ∑ i : Fin N, L h (x i)))
        IsProbabilityMeasure Q ∧
        (∫ h, (∫ z, L h z ∂P_X) ∂Q ≤
          (1 - Real.exp (-(lam / (N : ℝ)) *
            ((-Real.log (∫ h, Real.exp (-lam * ((N : ℝ)⁻¹ * ∑ i : Fin N, L h (x i))) ∂P) +
              Real.log (1 / δ)) / lam))) /
            (1 - Real.exp (-(lam / (N : ℝ))))) ∧
        (∫ h, (∫ z, L h z ∂P_X) ∂Q ≤ (lam / (N : ℝ)) *
          ((-Real.log (∫ h, Real.exp (-lam * ((N : ℝ)⁻¹ * ∑ i : Fin N, L h (x i))) ∂P) +
            Real.log (1 / δ)) / lam) / (1 - Real.exp (-(lam / (N : ℝ))))) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨E, hE_m, hE_p, hE_b⟩ := catoni_pacBayes_generalization_bound P P_X hN hL hL_bdd hlam hδ0
  refine ⟨E, hE_m, hE_p, fun x hx ↦ ?_⟩; intro Q
  have hemp_meas : Measurable (fun h ↦ empAvg x (L h)) :=
    (measurable_empAvg hL).comp (measurable_id.prodMk measurable_const)
  have hemp_eq : (fun h ↦ empAvg x (L h)) = fun h ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, L h (x i) := by
    funext h; simp [empAvg]
  have hf_meas : Measurable (fun h ↦ -lam * ((N : ℝ)⁻¹ * ∑ i : Fin N, L h (x i))) :=
    (hemp_eq ▸ hemp_meas).const_mul (-lam)
  have hf_bdd : ∀ h, |-lam * ((N : ℝ)⁻¹ * ∑ i : Fin N, L h (x i))| ≤ lam := fun h ↦ by
    have hm : (N : ℝ)⁻¹ * ∑ i : Fin N, L h (x i) ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [empAvg] using empAvg_mem_Icc x (hL_bdd h)
    rw [abs_mul, abs_neg, abs_of_pos hlam]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩)
      hlam.le).trans_eq (mul_one lam)
  have hQ_prob := isProbabilityMeasure_tilted_bounded P hf_meas hf_bdd
  have hQ_kl := klDiv_tilted_ne_top_bounded P hf_meas hf_bdd
  have hkl_eq := toReal_klDiv_tilted_bounded P hf_meas hf_bdd
  rw [integral_const_mul] at hkl_eq
  have h_sum_eq : ∫ h, ((N : ℝ)⁻¹ * ∑ i : Fin N, L h (x i)) ∂Q +
      ((klDiv Q P).toReal + Real.log (1 / δ)) / lam =
      (-Real.log (∫ h, Real.exp (-lam * ((N : ℝ)⁻¹ * ∑ i : Fin N, L h (x i))) ∂P) +
        Real.log (1 / δ)) / lam := by
    dsimp only [Q] at hkl_eq ⊢; rw [hkl_eq]; field_simp [hlam.ne']; ring
  obtain ⟨hcat, hlin⟩ := hE_b x hx Q hQ_kl; rw [h_sum_eq] at hcat hlin; exact ⟨hQ_prob, hcat, hlin⟩

end DonskerVaradhanAndPacBayes

/-! ### 4. Non-Vacuity & Sharpness Witnesses -/

section Witnesses

private lemma isProbabilityMeasure_bool_twoPoint {p q : ℝ≥0} (hpq : p + q = 1) :
    IsProbabilityMeasure (p • Measure.dirac true + q • Measure.dirac false) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, hpq, ENNReal.coe_one]

private lemma integral_bool_eval {μ : Measure Bool} [IsFiniteMeasure μ] (f : Bool → ℝ) :
    ∫ b, f b ∂μ = μ.real {true} * f true + μ.real {false} * f false := by
  rw [integral_fintype (f := f) (μ := μ) Integrable.of_finite, Fintype.sum_bool]; simp [smul_eq_mul]

/-- **Witness 1 (Stochastic UCB1)**: two-arm Bernoulli infinite-product bandit (`T = 10`). -/
private theorem witness_ucb1_logarithmic_fin2 :
    ∃ (P : Measure ((Fin 2 × ℕ) → Bool)) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → ℕ → ((Fin 2 × ℕ) → Bool) → ℝ) (μ : Fin 2 → ℝ),
      (∀ i r, Measurable (X i r)) ∧ (∀ i r ω, X i r ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i r, ∫ ω, X i r ω ∂P = μ i) ∧ (∀ i, iIndepFun (X i) P) ∧
      (∃ ω₁ ω₂, X 0 0 ω₁ ≠ X 0 0 ω₂) ∧ 0 < suboptimalityGap μ 1 ∧
      1 / 2 ≤ expectedStochasticRegret μ (ucb1Arm X (1 / 2)) 10 P ∧
      expectedStochasticRegret μ (ucb1Arm X (1 / 2)) 10 P ≤
        8 * Real.log 10 / (suboptimalityGap μ 1) +
          (1 + Real.pi ^ 2 / 3) * suboptimalityGap μ 1 ∧
      expectedStochasticRegret μ (ucb1Arm X (1 / 2)) 10 P ≤
        Real.sqrt (32 * 2 * 10 * Real.log 10) + (1 + Real.pi ^ 2 / 3) * 2 := by
  let p : Fin 2 → Set.Icc (0 : ℝ) 1 :=
    fun i ↦ if i = 0 then ⟨3 / 4, by norm_num⟩ else ⟨1 / 4, by norm_num⟩
  let P : Measure ((Fin 2 × ℕ) → Bool) :=
    Measure.infinitePi fun q : Fin 2 × ℕ ↦ bernoulliMeasure true false (p q.1)
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  let X : Fin 2 → ℕ → ((Fin 2 × ℕ) → Bool) → ℝ := fun i r ω ↦ f (ω (i, r))
  let μ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  have hf : Measurable f := measurable_of_countable f
  have hX : ∀ i r, Measurable (X i r) := fun i r ↦ hf.comp (measurable_pi_apply (i, r))
  have h_bdd : ∀ i r ω, X i r ω ∈ Set.Icc (0 : ℝ) 1 := fun i r ω ↦ by
    dsimp only [X, f]; split_ifs <;> norm_num
  have h_mean : ∀ i r, ∫ ω, X i r ω ∂P = μ i := fun i r ↦ by
    calc ∫ ω, f (ω (i, r)) ∂P = ∫ b, f b ∂(P.map fun ω ↦ ω (i, r)) :=
          (integral_map (measurable_pi_apply (i, r)).aemeasurable hf.aestronglyMeasurable).symm
      _ = ∫ b, f b ∂(bernoulliMeasure true false (p i)) := by rw [Measure.infinitePi_map_eval]
      _ = μ i := by rw [integral_bernoulliMeasure]; fin_cases i <;> norm_num [f, p, μ]
  have h_indep : ∀ i, iIndepFun (X i) P := fun i ↦
    (iIndepFun_infinitePi (fun _ ↦ hf)).precomp (Prod.mk_right_injective i)
  have hsup : Finset.univ.sup' Finset.univ_nonempty μ = 3 / 4 := le_antisymm
    (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> norm_num [μ])
    (Finset.le_sup' μ (Finset.mem_univ (0 : Fin 2)))
  have hgap0 : suboptimalityGap μ 0 = 0 := by rw [suboptimalityGap_def, hsup]; norm_num [μ]
  have hgap1 : suboptimalityGap μ 1 = 1 / 2 := by rw [suboptimalityGap_def, hsup]; norm_num [μ]
  have hgap1_pos : 0 < suboptimalityGap μ 1 := by rw [hgap1]; norm_num
  have h_reg_pos : 1 / 2 ≤ expectedStochasticRegret μ (ucb1Arm X (1 / 2)) 10 P := by
    have hpt : ∀ ω, 1 / 2 ≤ stochasticPseudoRegret μ (fun t ↦ ucb1Arm X (1 / 2) t ω) 10 :=
      fun ω ↦ by
      rw [stochasticPseudoRegret_def]
      have hterm := Finset.single_le_sum (f := fun t ↦ suboptimalityGap μ (ucb1Arm X (1 / 2) t ω))
        (fun t _ ↦ suboptimalityGap_nonneg μ _) (Finset.mem_range.mpr (by decide : 1 < 10))
      have harm1 : ucb1Arm X (1 / 2) 1 ω = (1 : Fin 2) :=
        ucb1Arm_of_lt X (1 / 2) (by decide : (1 : ℕ) < 2) ω
      rw [harm1, hgap1] at hterm; exact hterm
    have h_meas :
        Measurable (fun ω ↦ stochasticPseudoRegret μ (fun t ↦ ucb1Arm X (1 / 2) t ω) 10) := by
      simp_rw [stochasticPseudoRegret_def]
      exact Finset.measurable_sum (Finset.range 10) fun t _ ↦
        (measurable_of_countable _).comp (measurable_ucb1Arm X hX (1 / 2) t)
    have h_int :
        Integrable (fun ω ↦ stochasticPseudoRegret μ (fun t ↦ ucb1Arm X (1 / 2) t ω) 10) P :=
      Integrable.of_bound h_meas.aestronglyMeasurable 10 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (stochasticPseudoRegret_nonneg μ _ 10), stochasticPseudoRegret_def]
        exact (Finset.sum_le_sum fun t _ ↦ suboptimalityGap_le_one_of_mem_Icc (fun i ↦ by
          rw [← h_mean i 0]; exact integral_mem_Icc_of_mem_Icc (hX i 0) (h_bdd i 0)) _).trans_eq
          (by simp))
    rw [expectedStochasticRegret_def]
    exact (by simp [integral_const, probReal_univ] :
      (1 / 2 : ℝ) = ∫ _ : (Fin 2 × ℕ) → Bool, (1 / 2 : ℝ) ∂P).trans_le
      (integral_mono (integrable_const _) h_int hpt)
  obtain ⟨h_inst, h_free⟩ :=
    ucb1_logarithmicExpectedRegret_bound X hX μ h_bdd h_mean h_indep (T := 10) (by decide)
  have hsum_eq : (∑ i : Fin 2, if 0 < suboptimalityGap μ i then
      8 * Real.log ((10 : ℕ) : ℝ) / suboptimalityGap μ i +
        (1 + Real.pi ^ 2 / 3) * suboptimalityGap μ i else 0) =
      8 * Real.log 10 / (suboptimalityGap μ 1) + (1 + Real.pi ^ 2 / 3) * suboptimalityGap μ 1 := by
    rw [Fin.sum_univ_two]; simp only [hgap0, lt_irrefl, ↓reduceIte, hgap1_pos, zero_add,
      Nat.cast_ofNat]
  rw [hsum_eq] at h_inst; simp only [Nat.cast_ofNat] at h_free
  exact ⟨P, inferInstance, X, μ, hX, h_bdd, h_mean, h_indep,
    ⟨fun _ ↦ true, fun _ ↦ false, by simp [X, f]⟩, hgap1_pos, h_reg_pos, h_inst, h_free⟩

/-- **Witness 2 (Adversarial EXP3)**: time-varying two-arm loss sequence (`K = 2`, `T = 4`). -/
private theorem witness_exp3_adversarial_fin2 :
    let w : Fin 2 → ℝ := ![1, 2]
    let p : Fin 2 → ℝ := exp3Prob w (1 / 4)
    let ℓ : ℕ → Fin 2 → ℝ := fun t i ↦
      if Even t then (if i = 0 then 0 else 1) else (if i = 0 then 1 / 4 else 3 / 4)
    let η₁ : ℝ := Real.sqrt (Real.log 2 / (4 * 2))
    let η₂ : ℝ := Real.sqrt (2 * Real.log 2 / (4 * 2))
    let γ : ℝ := min (1 / 2) ((2 - Real.sqrt 2) * Real.sqrt (2 * Real.log 2 / 4))
    (∀ t < 4, ∀ i : Fin 2, ℓ t i ∈ Set.Icc (0 : ℝ) 1) ∧
    (∑ a : Fin 2, p a * exp3ImportanceWeightedLoss p (ℓ 1) a 0 = 1 / 4) ∧
    (∑ a : Fin 2, p a * (exp3ImportanceWeightedLoss p (ℓ 1) a 1) ^ 2 ≤ 2 / (1 / 4 : ℝ)) ∧
    exp3ExpectedRegret ℓ η₁ 0 4 ≤ (3 / 2) * Real.sqrt (4 * 2 * Real.log 2) ∧
    exp3ExpectedRegret ℓ η₂ 0 4 ≤ Real.sqrt (2 * 4 * 2 * Real.log 2) ∧
    (γ ∈ Set.Ioo (0 : ℝ) 1 ∧ exp3ExpectedRegret ℓ η₂ γ 4 ≤ 2 * Real.sqrt (4 * 2 * Real.log 2)) := by
  intro w p ℓ η₁ η₂ γ
  have hw_nn : ∀ j : Fin 2, 0 ≤ w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hw_pos : ∀ j : Fin 2, 0 < w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hℓ : ∀ t < 4, ∀ i : Fin 2, ℓ t i ∈ Set.Icc (0 : ℝ) 1 := fun t _ i ↦ by
    dsimp only [ℓ]; split_ifs <;> norm_num
  have hunb : ∑ a : Fin 2, p a * exp3ImportanceWeightedLoss p (ℓ 1) a 0 = 1 / 4 := by
    simpa [p, ℓ, show ¬ Even (1 : ℕ) by decide] using
      exp3Prob_iw_unbiased w (ℓ 1) (γ := 1 / 4) (by norm_num) (by norm_num) hw_pos 0
  have hsm : ∑ a : Fin 2, p a * (exp3ImportanceWeightedLoss p (ℓ 1) a 1) ^ 2 ≤ 2 / (1 / 4 : ℝ) := by
    simpa [p] using (exp3Prob_iw_secondMoment_le w (ℓ 1) (γ := 1 / 4) (by norm_num) (by norm_num)
      hw_nn (hℓ 1 (by decide))).1 1
  obtain ⟨⟨ha1, _⟩, ⟨hb1, _⟩, ⟨hc1, _, hc3⟩⟩ :=
    exp3_adversarialBandit_regret_two_sqrtKTLogK (K := 2) le_rfl (T := 4) (by norm_num) ℓ hℓ
  simp only [Nat.cast_ofNat] at ha1 hb1 hc1 hc3; exact ⟨hℓ, hunb, hsm, ha1, hb1, hc1, hc3⟩

/-- **Witness 3 (Gibbs-tilt KL attainment on `Bool`)**. -/
private theorem witness_gibbsPosterior_donskerVaradhan_bool :
    let P : Measure Bool := (1 / 3 : ℝ≥0) • Measure.dirac true + (2 / 3 : ℝ≥0) • Measure.dirac false
    let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    let Q : Measure Bool := P.tilted f
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
    P {true} ≠ P {false} ∧ Q ≠ P ∧ klDiv Q P ≠ ∞ ∧ 0 < (klDiv Q P).toReal ∧
    (klDiv Q P).toReal = (∫ b, f b ∂Q) - Real.log (∫ b, Real.exp (f b) ∂P) ∧
    (∫ b, f b ∂P < ∫ b, f b ∂Q) := by
  intro P f Q
  have hP_prob := isProbabilityMeasure_bool_twoPoint (p := 1 / 3) (q := 2 / 3) (by norm_num)
  have hf_meas : Measurable f := measurable_of_countable f
  have hf_bdd : ∀ b, |f b| ≤ 1 := fun b ↦ by cases b <;> simp [f]
  have hQ_prob := isProbabilityMeasure_tilted_bounded P hf_meas hf_bdd
  have hQ_kl := klDiv_tilted_ne_top_bounded P hf_meas hf_bdd
  have hQ_eq := toReal_klDiv_tilted_bounded P hf_meas hf_bdd
  have hP_nonunif : P {true} ≠ P {false} := fun h ↦ by
    have h' := congr_arg ENNReal.toReal h; simp [P] at h'; norm_num at h'
  have hP_true : P.real {true} = 1 / 3 := by simp [P, Measure.real]
  have hP_false : P.real {false} = 2 / 3 := by simp [P, Measure.real]
  have hZ_eq : ∫ b, Real.exp (f b) ∂P = (Real.exp 1 + 2) / 3 := by
    rw [integral_bool_eval, hP_true, hP_false]; simp [f]; ring
  have hfP : ∫ b, f b ∂P = 1 / 3 := by rw [integral_bool_eval, hP_true, hP_false]; simp [f]
  have hfQ : ∫ b, f b ∂Q = Real.exp 1 / (Real.exp 1 + 2) := by
    change ∫ b, f b ∂(P.tilted f) = _
    rw [integral_tilted, integral_bool_eval, hP_true, hP_false]; simp [f, hZ_eq]; field_simp
  have hf_strict : ∫ b, f b ∂P < ∫ b, f b ∂Q := by
    rw [hfP, hfQ, lt_div_iff₀ (by linarith [Real.exp_pos 1])]
    linarith [Real.quadratic_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)]
  have hQP_ne : Q ≠ P := fun heq ↦ by rw [heq] at hf_strict; exact lt_irrefl _ hf_strict
  have hkl_pos : 0 < (klDiv Q P).toReal :=
    ENNReal.toReal_pos (fun h0 ↦ hQP_ne (klDiv_eq_zero_iff.mp h0)) hQ_kl
  exact ⟨hP_prob, hQ_prob, hP_nonunif, hQP_ne, hQ_kl, hkl_pos, hQ_eq, hf_strict⟩

/-- **Witness 4 (McAllester and Catoni PAC-Bayes non-vacuity on `Fin 4 → Bool`)**. -/
private theorem witness_pacBayes_mcallester_catoni_bool :
    let P : Measure Bool := (1 / 3 : ℝ≥0) • Measure.dirac true + (2 / 3 : ℝ≥0) • Measure.dirac false
    let Q : Measure Bool := P.tilted (fun b ↦ if b then 1 else 0)
    let P_X : Measure Bool :=
      (1 / 4 : ℝ≥0) • Measure.dirac true + (3 / 4 : ℝ≥0) • Measure.dirac false
    let L : Bool → Bool → ℝ := fun h z ↦ if h == z then 0 else 1
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ IsProbabilityMeasure P_X ∧
    Q ≠ P ∧ klDiv Q P ≠ ∞ ∧ 0 < (klDiv Q P).toReal ∧ (0 < ∫ h, (∫ z, L h z ∂P_X) ∂Q) ∧
    (∃ E : Set (Fin 4 → Bool), MeasurableSet E ∧
      1 / 2 ≤ (Measure.pi fun _ : Fin 4 ↦ P_X).real E ∧ E.Nonempty ∧
      ∀ x ∈ E,
        (|∫ h, (∫ z, L h z ∂P_X) ∂Q - ∫ h, ((4 : ℝ)⁻¹ * ∑ i : Fin 4, L h (x i)) ∂Q| ≤
          2 * Real.sqrt (((klDiv Q P).toReal + Real.log 16) / 8)) ∧
        (∫ h, (∫ z, L h z ∂P_X) ∂Q ≤
          (1 - Real.exp (-(∫ h, ((4 : ℝ)⁻¹ * ∑ i : Fin 4, L h (x i)) ∂Q +
            ((klDiv Q P).toReal + Real.log 4) / 4))) / (1 - Real.exp (-1))) ∧
        (∫ h, (∫ z, L h z ∂P_X) ∂Q ≤
          (∫ h, ((4 : ℝ)⁻¹ * ∑ i : Fin 4, L h (x i)) ∂Q + ((klDiv Q P).toReal + Real.log 4) / 4) /
            (1 - Real.exp (-1)))) := by
  intro P Q P_X L
  have hP_prob := isProbabilityMeasure_bool_twoPoint (p := 1 / 3) (q := 2 / 3) (by norm_num)
  have hf_meas : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) := measurable_of_countable _
  have hf_bdd : ∀ b : Bool, |(if b then (1 : ℝ) else 0)| ≤ 1 := fun b ↦ by cases b <;> simp
  have hQ_prob := isProbabilityMeasure_tilted_bounded P hf_meas hf_bdd
  have hPX_prob := isProbabilityMeasure_bool_twoPoint (p := 1 / 4) (q := 3 / 4) (by norm_num)
  have hQ_kl := klDiv_tilted_ne_top_bounded P hf_meas hf_bdd
  obtain ⟨_, _, _, hQP_ne, _, hkl_pos, _, _⟩ := witness_gibbsPosterior_donskerVaradhan_bool
  have hL_meas : Measurable (Function.uncurry L) := Measurable.of_discrete
  have hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1 := fun h z ↦ by cases h <;> cases z <;> simp [L]
  have hrisk_pos : 0 < ∫ h, (∫ z, L h z ∂P_X) ∂Q := by
    have hinner : ∀ h : Bool, (1 / 4 : ℝ) ≤ ∫ z, L h z ∂P_X := fun h ↦ by
      rw [integral_bool_eval, show P_X.real {true} = 1 / 4 by simp [P_X, Measure.real],
        show P_X.real {false} = 3 / 4 by simp [P_X, Measure.real]]; cases h <;> norm_num [L]
    linarith [(by rw [integral_const, probReal_univ, smul_eq_mul, one_mul] :
      (1 / 4 : ℝ) = ∫ _ : Bool, (1 / 4 : ℝ) ∂Q).trans_le
      (integral_mono (integrable_const _) Integrable.of_finite hinner)]
  obtain ⟨E₁, hE₁_m, hE₁_p, hE₁_b⟩ := mcallester_pacBayes_unit_bound P P_X (n := 4)
    (by norm_num) hL_meas hL_bdd (δ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨E₂, hE₂_m, hE₂_p, hE₂_b⟩ := catoni_pacBayes_generalization_bound P P_X (N := 4)
    (by norm_num) hL_meas hL_bdd (lam := 4) (by norm_num) (δ := 1 / 4) (by norm_num)
  let Pn : Measure (Fin 4 → Bool) := Measure.pi fun _ : Fin 4 ↦ P_X
  let E : Set (Fin 4 → Bool) := E₁ ∩ E₂
  have hE_m : MeasurableSet E := hE₁_m.inter hE₂_m
  have hE_p : 1 / 2 ≤ Pn.real E := by linarith [prob_inter_ge_of_compl Pn hE₁_m hE₂_m hE₁_p hE₂_p]
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hE_p; norm_num at hE_p
  refine ⟨hP_prob, hQ_prob, hPX_prob, hQP_ne, hQ_kl, hkl_pos, hrisk_pos, E, hE_m, hE_p, hE_ne, ?_⟩
  rintro x ⟨hx₁, hx₂⟩
  have hm := (hE₁_b x hx₁ Q hQ_kl).1
  obtain ⟨hcat, hlin⟩ := hE₂_b x hx₂ Q hQ_kl
  rw [show (4 : ℝ) / (1 / 4 : ℝ) = 16 by norm_num, show 2 * ((4 : ℕ) : ℝ) = 8 by norm_num,
    show ((4 : ℕ) : ℝ) = 4 by norm_num] at hm
  rw [show (4 : ℝ) / ((4 : ℕ) : ℝ) = 1 by norm_num,
    show (1 : ℝ) / (1 / 4 : ℝ) = 4 by norm_num,
    show ((4 : ℕ) : ℝ) = 4 by norm_num] at hcat hlin
  rw [neg_one_mul] at hcat
  rw [one_mul] at hlin
  exact ⟨hm, hcat, hlin⟩

end Witnesses

end PaperLib.Optimization.Online.BanditPacBayes
