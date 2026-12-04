module

public import PaperLib.Statistics.Asymptotic.MEstimator
public import PaperLib.Statistics.Asymptotic.UniformSLLN
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Equicontinuity via Uniform Derivative Convergence and $C^1$ i.i.d. $Z$-Estimators

This module bridges continuous-family uniform laws of large numbers and Fréchet mean-value
control to establish the Bahadur representation and Huber sandwich asymptotic normality for
$C^1$ i.i.d. $Z$-estimators:

1. **Mean-value stochastic equicontinuity bridge**:
   `ProbabilityTheory.hequicont_of_uniform_tendsto_fderiv` deduces the $o_P(r_i^{-1} +
   \lVert \hat\theta_i - \theta_0 \rVert)$ stochastic equicontinuity remainder bound from
   consistency of $\hat\theta_i$ and uniform convergence in probability of Fréchet derivatives
   on a closed ball around $\theta_0$, without measurability of the supremum event.
2. **Banach-space continuous-family uniform SLLN**:
   `ProbabilityTheory.ae_uniform_tendsto_sampleAvg_of_continuousOn` and
   `ProbabilityTheory.tendsto_measureReal_sup_sampleAvg_of_continuousOn` prove Jennrich--Ferguson
   almost-sure and in-probability uniform convergence of sample averages on compact parameter
   sets into separable Banach spaces via countable dense oscillations, dominated convergence,
   and Etemadi's Banach-space strong law.
3. **$C^1$ i.i.d. $Z$-estimator Bahadur and Huber sandwich theorems**:
   `ProbabilityTheory.tendsto_bahadur_representation_of_c1_iid` and
   `ProbabilityTheory.tendstoInDistribution_huber_sandwich_of_c1_iid` combine Leibniz
   differentiation under the expectation, the continuous-family uniform SLLN for derivatives,
   the mean-value equicontinuity bridge, and the multivariate Lindeberg--Lévy central limit
   theorem.
4. **Sharpness counterexamples**:
   counterexamples showing necessity of uniform derivative convergence on a neighborhood and
   compactness of the parameter domain.

## Main declarations

* `ProbabilityTheory.hequicont_of_uniform_tendsto_fderiv`
* `ProbabilityTheory.ae_uniform_tendsto_sampleAvg_of_continuousOn`
* `ProbabilityTheory.tendsto_measureReal_sup_sampleAvg_of_continuousOn`
* `ProbabilityTheory.tendsto_bahadur_representation_of_c1_iid`
* `ProbabilityTheory.tendstoInDistribution_huber_sandwich_of_c1_iid`
* `ProbabilityTheory.exists_not_hequicont_of_uniform_tendsto_pointwise_fderiv`
* `ProbabilityTheory.exists_pointwise_slln_not_uniform_noncompact`
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Mean-Value Bridge for Stochastic Equicontinuity -/

section EquicontinuityBridge

/-- **Mean-value stochastic equicontinuity bridge**: if `Ψ` and `Ψ_est i ω` have Fréchet
derivatives `DΨ` and `DΨ_est i ω` on `Metric.closedBall θ₀ R` (`0 < R`), `0 < r i` eventually
along `l`, `θ_hat i → θ₀` in `(P i).real`-probability, and `sup_{θ ∈ closedBall θ₀ R}
‖DΨ_est i ω θ - DΨ θ‖ → 0` in `(P i).real`-probability along `l`, then the Bahadur stochastic
equicontinuity remainder satisfies `(P i).real {ω | ε * ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖) ≤
‖(Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)‖} → 0` along `l` for all
`ε > 0`. -/
theorem hequicont_of_uniform_tendsto_fderiv
    {ι E F : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {r : ι → ℝ} {Ψ : E → F} {DΨ : E → E →L[ℝ] F} {θ₀ : E} {R : ℝ}
    {Ψ_est : (i : ι) → Ω i → E → F} {DΨ_est : (i : ι) → Ω i → E → E →L[ℝ] F}
    {θ_hat : (i : ι) → Ω i → E}
    (hR : 0 < R)
    (hΨ_diff : ∀ θ ∈ Metric.closedBall θ₀ R, HasFDerivAt Ψ (DΨ θ) θ)
    (hΨ_est_diff : ∀ i ω, ∀ θ ∈ Metric.closedBall θ₀ R,
      HasFDerivAt (Ψ_est i ω) (DΨ_est i ω θ) θ)
    (hr_pos : ∀ᶠ i in l, 0 < r i)
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ_hat i ω - θ₀‖}) l (𝓝 0))
    (hD_unif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real
        {ω | ∃ θ ∈ Metric.closedBall θ₀ R, ε ≤ ‖DΨ_est i ω θ - DΨ θ‖}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real
      {ω | ε * ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖) ≤
        ‖(Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)‖}) l (𝓝 0) := by
  have hdom : Tendsto (fun i ↦
      (P i).real {ω | R ≤ ‖θ_hat i ω - θ₀‖} +
        (P i).real {ω | ∃ θ ∈ Metric.closedBall θ₀ R, ε ≤ ‖DΨ_est i ω θ - DΨ θ‖}) l (𝓝 0) := by
    simpa only [add_zero] using (hθ_cons R hR).add (hD_unif ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hr_pos] with i hri_pos
  have hsub :
      {ω : Ω i | ε * ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖) ≤
        ‖(Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)‖} ⊆
      {ω | R ≤ ‖θ_hat i ω - θ₀‖} ∪
        {ω | ∃ θ ∈ Metric.closedBall θ₀ R, ε ≤ ‖DΨ_est i ω θ - DΨ θ‖} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hgood
    obtain ⟨hθ_lt, hD_lt⟩ := hgood
    let g : E → F := fun θ ↦ Ψ_est i ω θ - Ψ θ
    have hg_diff : ∀ θ ∈ Metric.closedBall θ₀ R, DifferentiableAt ℝ g θ := fun θ hθ ↦
      ((hΨ_est_diff i ω θ hθ).sub (hΨ_diff θ hθ)).differentiableAt
    have hg_bound : ∀ θ ∈ Metric.closedBall θ₀ R, ‖fderiv ℝ g θ‖ ≤ ε := fun θ hθ ↦ by
      have hg' : HasFDerivAt g (DΨ_est i ω θ - DΨ θ) θ :=
        (hΨ_est_diff i ω θ hθ).sub (hΨ_diff θ hθ)
      rw [hg'.fderiv]
      exact (hD_lt θ hθ).le
    have hθ_mem : θ_hat i ω ∈ Metric.closedBall θ₀ R := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hθ_lt.le
    have hθ₀_mem : θ₀ ∈ Metric.closedBall θ₀ R := Metric.mem_closedBall_self hR.le
    have hmvt : ‖g (θ_hat i ω) - g θ₀‖ ≤ ε * ‖θ_hat i ω - θ₀‖ :=
      (convex_closedBall θ₀ R).norm_image_sub_le_of_norm_fderiv_le hg_diff hg_bound
        hθ₀_mem hθ_mem
    have hinv_pos : 0 < (r i)⁻¹ := inv_pos.mpr hri_pos
    have hlt : ‖g (θ_hat i ω) - g θ₀‖ < ε * ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖) := by
      nlinarith
    exact not_le_of_gt hlt hω
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

end EquicontinuityBridge

/-! ### 2. Continuous-Family Uniform SLLN into Separable Banach Spaces -/

section ContinuousBanachUSLLN

private lemma exists_countable_dense_subset_of_isCompact
    {P₀ : Type*} [PseudoMetricSpace P₀] {Θ : Set P₀} (hΘ : IsCompact Θ) :
    ∃ D : Set P₀, D.Countable ∧ D ⊆ Θ ∧ Θ ⊆ closure D := by
  have hnet : ∀ k : ℕ, ∃ F : Set P₀, F.Finite ∧ F ⊆ Θ ∧
      Θ ⊆ ⋃ c ∈ F, Metric.ball c ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    obtain ⟨F, hFsub, hFfin, hFcov⟩ :=
      Metric.finite_approx_of_totallyBounded hΘ.totallyBounded ((k : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨F, hFfin, hFsub, hFcov⟩
  choose F hF_fin hF_sub hF_cov using hnet
  refine ⟨⋃ k : ℕ, F k, Set.countable_iUnion fun k ↦ (hF_fin k).countable,
    Set.iUnion_subset hF_sub, fun p hp ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨c, hcF, hpc⟩ := Set.mem_iUnion₂.mp (hF_cov k hp)
  refine ⟨c, Set.mem_iUnion.mpr ⟨k, hcF⟩, ?_⟩
  have hlt : dist p c < ((k : ℝ) + 1)⁻¹ := Metric.mem_ball.mp hpc
  rw [one_div] at hk
  exact hlt.trans hk

private noncomputable def denseBallOsc {E₀ P₀ F : Type*} [PseudoMetricSpace P₀]
    [NormedAddCommGroup F] (D : Set P₀) (g : E₀ → P₀ → F) (p₀ : P₀) (m : ℕ) (e : E₀) : ℝ :=
  ⨆ d : {d : D // dist (d : P₀) p₀ < 1 / ((m : ℝ) + 1)}, ‖g e d.1 - g e p₀‖

private lemma denseBallOsc_nonempty {P₀ : Type*} [PseudoMetricSpace P₀]
    {Θ D : Set P₀} (hD_dense : Θ ⊆ closure D) {p₀ : P₀} (hp₀ : p₀ ∈ Θ) (m : ℕ) :
    Nonempty {d : D // dist (d : P₀) p₀ < 1 / ((m : ℝ) + 1)} := by
  obtain ⟨d, hdD, hdist⟩ :=
    Metric.mem_closure_iff.mp (hD_dense hp₀) (1 / ((m : ℝ) + 1)) (by positivity)
  rw [dist_comm] at hdist
  exact ⟨⟨⟨d, hdD⟩, hdist⟩⟩

private lemma denseBallOsc_le_two_mul_env {E₀ P₀ F : Type*} [PseudoMetricSpace P₀]
    [NormedAddCommGroup F] {Θ D : Set P₀} (hD_sub : D ⊆ Θ) (hD_dense : Θ ⊆ closure D)
    {g : E₀ → P₀ → F} {env : E₀ → ℝ} (henv : ∀ e, ∀ p ∈ Θ, ‖g e p‖ ≤ env e)
    {p₀ : P₀} (hp₀ : p₀ ∈ Θ) (m : ℕ) (e : E₀) :
    0 ≤ denseBallOsc D g p₀ m e ∧ denseBallOsc D g p₀ m e ≤ 2 * env e := by
  have hbdd : BddAbove (Set.range fun d : {d : D // dist (d : P₀) p₀ < 1 / ((m : ℝ) + 1)} ↦
      ‖g e d.1 - g e p₀‖) := by
    refine ⟨2 * env e, ?_⟩
    rintro _ ⟨d, rfl⟩
    have h1 := henv e d.1.1 (hD_sub d.1.2)
    have h2 := henv e p₀ hp₀
    linarith [norm_sub_le (g e d.1) (g e p₀)]
  have _ : Nonempty {d : D // dist (d : P₀) p₀ < 1 / ((m : ℝ) + 1)} :=
    denseBallOsc_nonempty hD_dense hp₀ m
  obtain ⟨d₀⟩ := denseBallOsc_nonempty hD_dense hp₀ m
  have hnonneg : 0 ≤ denseBallOsc D g p₀ m e :=
    (norm_nonneg _).trans (le_ciSup hbdd d₀)
  refine ⟨hnonneg, ciSup_le fun d ↦ ?_⟩
  have h1 := henv e d.1.1 (hD_sub d.1.2)
  have h2 := henv e p₀ hp₀
  linarith [norm_sub_le (g e d.1) (g e p₀)]

private lemma norm_sub_le_denseBallOsc {E₀ P₀ F : Type*} [PseudoMetricSpace P₀]
    [NormedAddCommGroup F] {Θ D : Set P₀} (hD_sub : D ⊆ Θ) (hD_dense : Θ ⊆ closure D)
    {g : E₀ → P₀ → F} {env : E₀ → ℝ} (hg_cont : ∀ e, ContinuousOn (g e) Θ)
    (henv : ∀ e, ∀ p ∈ Θ, ‖g e p‖ ≤ env e) {p₀ : P₀} (hp₀ : p₀ ∈ Θ) (m : ℕ) (e : E₀)
    {p : P₀} (hp : p ∈ Θ) (hdist : dist p p₀ < 1 / ((m : ℝ) + 1)) :
    ‖g e p - g e p₀‖ ≤ denseBallOsc D g p₀ m e := by
  have hbdd : BddAbove (Set.range fun d : {d : D // dist (d : P₀) p₀ < 1 / ((m : ℝ) + 1)} ↦
      ‖g e d.1 - g e p₀‖) := by
    refine ⟨2 * env e, ?_⟩
    rintro _ ⟨d, rfl⟩
    linarith [norm_sub_le (g e d.1) (g e p₀), henv e d.1.1 (hD_sub d.1.2), henv e p₀ hp₀]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hη₁ : 0 < 1 / ((m : ℝ) + 1) - dist p p₀ := sub_pos.mpr hdist
  obtain ⟨η₂, hη₂, hcont⟩ := Metric.continuousOn_iff.mp (hg_cont e) p hp δ hδ
  obtain ⟨d, hdD, hpd⟩ :=
    Metric.mem_closure_iff.mp (hD_dense hp) (min (1 / ((m : ℝ) + 1) - dist p p₀) η₂)
      (lt_min hη₁ hη₂)
  have hdp_lt : dist d p < 1 / ((m : ℝ) + 1) - dist p p₀ := by
    rw [dist_comm]; exact lt_of_lt_of_le hpd (min_le_left _ _)
  have hdp_η₂ : dist d p < η₂ := by
    rw [dist_comm]; exact lt_of_lt_of_le hpd (min_le_right _ _)
  have hd_ball : dist d p₀ < 1 / ((m : ℝ) + 1) :=
    (dist_triangle d p p₀).trans_lt (by linarith)
  have hgd : ‖g e d - g e p‖ < δ := by
    simpa only [dist_eq_norm] using hcont d (hD_sub hdD) hdp_η₂
  have hosc : ‖g e d - g e p₀‖ ≤ denseBallOsc D g p₀ m e :=
    le_ciSup hbdd ⟨⟨d, hdD⟩, hd_ball⟩
  calc ‖g e p - g e p₀‖
      ≤ ‖g e p - g e d‖ + ‖g e d - g e p₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖g e d - g e p‖ + ‖g e d - g e p₀‖ := by rw [norm_sub_rev]
    _ ≤ δ + denseBallOsc D g p₀ m e := add_le_add hgd.le hosc
    _ = denseBallOsc D g p₀ m e + δ := add_comm _ _

private lemma measurable_denseBallOsc {E₀ P₀ F : Type*} [MeasurableSpace E₀]
    [PseudoMetricSpace P₀] [NormedAddCommGroup F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F] {Θ D : Set P₀} (hD_count : D.Countable) (hD_sub : D ⊆ Θ)
    {g : E₀ → P₀ → F} (hg_meas : ∀ p ∈ Θ, Measurable (fun e ↦ g e p))
    {p₀ : P₀} (hp₀ : p₀ ∈ Θ) (m : ℕ) :
    Measurable (denseBallOsc D g p₀ m) := by
  have : Countable D := hD_count.to_subtype
  have : Countable {d : D // dist (d : P₀) p₀ < 1 / ((m : ℝ) + 1)} := Subtype.countable
  refine Measurable.iSup fun d ↦ ?_
  exact ((hg_meas d.1.1 (hD_sub d.1.2)).sub (hg_meas p₀ hp₀)).norm

private lemma tendsto_denseBallOsc_zero {E₀ P₀ F : Type*} [PseudoMetricSpace P₀]
    [NormedAddCommGroup F] {Θ D : Set P₀} (hD_sub : D ⊆ Θ) (hD_dense : Θ ⊆ closure D)
    {g : E₀ → P₀ → F} (hg_cont : ∀ e, ContinuousOn (g e) Θ)
    {p₀ : P₀} (hp₀ : p₀ ∈ Θ) (e : E₀) :
    Tendsto (fun m ↦ denseBallOsc D g p₀ m e) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨η, hη, hcont⟩ := Metric.continuousOn_iff.mp (hg_cont e) p₀ hp₀ (δ / 2) (half_pos hδ)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hη
  refine ⟨M, fun m hm ↦ ?_⟩
  have hm_lt : 1 / ((m : ℝ) + 1) < η := by
    have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact hle.trans_lt hM
  have _ : Nonempty {d : D // dist (d : P₀) p₀ < 1 / ((m : ℝ) + 1)} :=
    denseBallOsc_nonempty hD_dense hp₀ m
  obtain ⟨d₀⟩ := denseBallOsc_nonempty hD_dense hp₀ m
  have hosc_nn : 0 ≤ denseBallOsc D g p₀ m e := by
    have hbdd : BddAbove (Set.range fun d : {d : D // dist (d : P₀) p₀ < 1 / ((m : ℝ) + 1)} ↦
        ‖g e d.1 - g e p₀‖) := ⟨δ / 2, by
      rintro _ ⟨d, rfl⟩
      have hd_η : dist d.1.1 p₀ < η := d.2.trans hm_lt
      simpa only [dist_eq_norm] using (hcont d.1.1 (hD_sub d.1.2) hd_η).le⟩
    exact (norm_nonneg _).trans (le_ciSup hbdd d₀)
  have hosc_le : denseBallOsc D g p₀ m e ≤ δ / 2 := ciSup_le fun d ↦ by
    have hd_η : dist d.1.1 p₀ < η := d.2.trans hm_lt
    simpa only [dist_eq_norm] using (hcont d.1.1 (hD_sub d.1.2) hd_η).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hosc_nn]
  linarith

private lemma exists_finset_osc_cover {Ω E₀ P₀ F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [MeasurableSpace E₀] [PseudoMetricSpace P₀]
    [NormedAddCommGroup F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {Θ D : Set P₀} (hΘ : IsCompact Θ) (hD_count : D.Countable) (hD_sub : D ⊆ Θ)
    (hD_dense : Θ ⊆ closure D) {Z : ℕ → Ω → E₀} (hident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ)
    {g : E₀ → P₀ → F} {env : E₀ → ℝ} (hg_cont : ∀ e, ContinuousOn (g e) Θ)
    (hg_meas : ∀ p ∈ Θ, Measurable (fun e ↦ g e p)) (henv_int : Integrable (fun ω ↦ env (Z 0 ω)) μ)
    (hg_bound : ∀ e, ∀ p ∈ Θ, ‖g e p‖ ≤ env e) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Finset P₀) (m : P₀ → ℕ), (J : Set P₀) ⊆ Θ ∧
      Θ ⊆ ⋃ p₀ ∈ J, Metric.ball p₀ (1 / ((m p₀ : ℝ) + 1)) ∧
      ∀ p₀ ∈ J, ∫ ω, denseBallOsc D g p₀ (m p₀) (Z 0 ω) ∂μ < ε / 8 := by
  have hm_exists : ∀ p₀ : Θ, ∃ m : ℕ,
      ∫ ω, denseBallOsc D g p₀.1 m (Z 0 ω) ∂μ < ε / 8 := fun p₀ ↦ by
    have htend : Tendsto (fun m ↦ ∫ ω, denseBallOsc D g p₀.1 m (Z 0 ω) ∂μ) atTop (𝓝 0) := by
      have h0 : ∫ _ : Ω, (0 : ℝ) ∂μ = 0 := integral_zero _ _
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * env (Z 0 ω))
        (fun m ↦ ((measurable_denseBallOsc hD_count hD_sub hg_meas p₀.2 m).comp_aemeasurable
          (hident 0).aemeasurable_snd).aestronglyMeasurable)
        (henv_int.const_mul 2) ?_ ?_
      · refine fun m ↦ Eventually.of_forall fun ω ↦ ?_
        have hle := denseBallOsc_le_two_mul_env hD_sub hD_dense hg_bound p₀.2 m (Z 0 ω)
        rw [Real.norm_of_nonneg hle.1]
        exact hle.2
      · exact Eventually.of_forall fun ω ↦
          tendsto_denseBallOsc_zero hD_sub hD_dense hg_cont p₀.2 (Z 0 ω)
    exact (htend.eventually (gt_mem_nhds (by positivity : 0 < ε / 8))).exists
  choose m hm using hm_exists
  classical
  have hcov : Θ ⊆ ⋃ p₀ : Θ, Metric.ball p₀.1 (1 / ((m p₀ : ℝ) + 1)) := fun p hp ↦
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨s, hs⟩ := hΘ.elim_finite_subcover (fun p₀ : Θ ↦ Metric.ball p₀.1 (1 / ((m p₀ : ℝ) + 1)))
    (fun _ ↦ Metric.isOpen_ball) hcov
  refine ⟨s.image Subtype.val, fun p ↦ if hp : p ∈ Θ then m ⟨p, hp⟩ else 0, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, _, rfl⟩
    exact q.2
  · intro p hp
    obtain ⟨q, hqs, hqp⟩ := Set.mem_iUnion₂.mp (hs hp)
    refine Set.mem_iUnion₂.mpr ⟨q.1, Finset.mem_image_of_mem _ hqs, ?_⟩
    dsimp only
    split_ifs with h
    · exact hqp
    · exact absurd q.2 h
  · intro p₀ hp₀
    rcases Finset.mem_image.mp hp₀ with ⟨q, _, rfl⟩
    dsimp only
    split_ifs with h
    · exact hm q
    · exact absurd q.2 h

private lemma integrable_g_comp {Ω E₀ P₀ F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace E₀] [NormedAddCommGroup F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    {Θ : Set P₀} {Z : Ω → E₀} (hZm : AEMeasurable Z μ) {g : E₀ → P₀ → F} {env : E₀ → ℝ}
    (hg_meas : ∀ p ∈ Θ, Measurable (fun e ↦ g e p)) (henv_int : Integrable (fun ω ↦ env (Z ω)) μ)
    (hg_bound : ∀ e, ∀ p ∈ Θ, ‖g e p‖ ≤ env e) {p : P₀} (hp : p ∈ Θ) :
    Integrable (fun ω ↦ g (Z ω) p) μ :=
  henv_int.mono' ((hg_meas p hp).comp_aemeasurable hZm).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ hg_bound (Z ω) p hp)

private lemma integrable_denseBallOsc {Ω E₀ P₀ F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace E₀] [PseudoMetricSpace P₀] [NormedAddCommGroup F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {Θ D : Set P₀} (hD_count : D.Countable) (hD_sub : D ⊆ Θ) (hD_dense : Θ ⊆ closure D)
    {Z : Ω → E₀} (hZm : AEMeasurable Z μ) {g : E₀ → P₀ → F} {env : E₀ → ℝ}
    (hg_meas : ∀ p ∈ Θ, Measurable (fun e ↦ g e p)) (henv_int : Integrable (fun ω ↦ env (Z ω)) μ)
    (hg_bound : ∀ e, ∀ p ∈ Θ, ‖g e p‖ ≤ env e) {p₀ : P₀} (hp₀ : p₀ ∈ Θ) (m : ℕ) :
    Integrable (fun ω ↦ denseBallOsc D g p₀ m (Z ω)) μ := by
  have hosc_meas := measurable_denseBallOsc hD_count hD_sub hg_meas hp₀ m
  refine (henv_int.const_mul 2).mono'
    (hosc_meas.comp_aemeasurable hZm).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hle := denseBallOsc_le_two_mul_env hD_sub hD_dense hg_bound hp₀ m (Z ω)
  rw [Real.norm_of_nonneg hle.1]
  exact hle.2

private lemma norm_sampleAvg_sub_integral_lt_of_cover {Ω E₀ P₀ F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [MeasurableSpace E₀] [PseudoMetricSpace P₀]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F] [MeasurableSpace F]
    [BorelSpace F]
    {Θ D : Set P₀} (hD_count : D.Countable) (hD_sub : D ⊆ Θ) (hD_dense : Θ ⊆ closure D)
    {Z : ℕ → Ω → E₀} (hident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ)
    {g : E₀ → P₀ → F} {env : E₀ → ℝ} (hg_cont : ∀ e, ContinuousOn (g e) Θ)
    (hg_meas : ∀ p ∈ Θ, Measurable (fun e ↦ g e p)) (henv_int : Integrable (fun ω ↦ env (Z 0 ω)) μ)
    (hg_bound : ∀ e, ∀ p ∈ Θ, ‖g e p‖ ≤ env e)
    {J : Finset P₀} {m : P₀ → ℕ} (hJ_sub : (J : Set P₀) ⊆ Θ)
    (hJ_cov : Θ ⊆ ⋃ p₀ ∈ J, Metric.ball p₀ (1 / ((m p₀ : ℝ) + 1)))
    {ε : ℝ} (hε : 0 < ε) (hJ_osc : ∀ p₀ ∈ J, ∫ ω, denseBallOsc D g p₀ (m p₀) (Z 0 ω) ∂μ < ε / 8)
    {n : ℕ} {ω : Ω}
    (havg_pt : ∀ p₀ ∈ J,
      ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p₀ - ∫ ω', g (Z 0 ω') p₀ ∂μ‖ < ε / 4)
    (havg_osc : ∀ p₀ ∈ J,
      |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, denseBallOsc D g p₀ (m p₀) (Z k ω) -
        ∫ ω', denseBallOsc D g p₀ (m p₀) (Z 0 ω') ∂μ| < ε / 4) :
    ∀ p ∈ Θ, ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p - ∫ ω', g (Z 0 ω') p ∂μ‖ < ε := by
  intro p hp
  obtain ⟨p₀, hp₀J, hpp₀⟩ := Set.mem_iUnion₂.mp (hJ_cov hp)
  have hp₀Θ : p₀ ∈ Θ := hJ_sub hp₀J
  have hdist_lt : dist p p₀ < 1 / ((m p₀ : ℝ) + 1) := Metric.mem_ball.mp hpp₀
  have h_emp_diff :
      ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p -
        (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p₀‖ ≤
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, denseBallOsc D g p₀ (m p₀) (Z k ω) := by
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
      (by positivity)
    exact norm_sub_le_denseBallOsc hD_sub hD_dense hg_cont hg_bound hp₀Θ (m p₀) (Z k ω) hp hdist_lt
  have h_emp_lt :
      ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p -
        (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p₀‖ < ε / 4 + ε / 8 := by
    have h1 := (abs_lt.mp (havg_osc p₀ hp₀J)).2
    have h2 := hJ_osc p₀ hp₀J
    linarith
  have h_pop_diff :
      ‖∫ ω', g (Z 0 ω') p₀ ∂μ - ∫ ω', g (Z 0 ω') p ∂μ‖ ≤
        ∫ ω', denseBallOsc D g p₀ (m p₀) (Z 0 ω') ∂μ := by
    have hint_p := integrable_g_comp (hident 0).aemeasurable_snd hg_meas henv_int hg_bound hp
    have hint_p₀ := integrable_g_comp (hident 0).aemeasurable_snd hg_meas henv_int hg_bound hp₀Θ
    have hosc_int := integrable_denseBallOsc hD_count hD_sub hD_dense (hident 0).aemeasurable_snd
      hg_meas henv_int hg_bound hp₀Θ (m p₀)
    rw [← integral_sub hint_p₀ hint_p]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (hint_p₀.sub hint_p).norm hosc_int fun ω' ↦ ?_)
    rw [norm_sub_rev]
    exact norm_sub_le_denseBallOsc hD_sub hD_dense hg_cont hg_bound hp₀Θ (m p₀) (Z 0 ω') hp hdist_lt
  have h_pop_lt : ‖∫ ω', g (Z 0 ω') p₀ ∂μ - ∫ ω', g (Z 0 ω') p ∂μ‖ < ε / 8 :=
    h_pop_diff.trans_lt (hJ_osc p₀ hp₀J)
  have h_tri :
      ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p - ∫ ω', g (Z 0 ω') p ∂μ‖ ≤
      ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p -
          (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p₀‖ +
        ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p₀ - ∫ ω', g (Z 0 ω') p₀ ∂μ‖ +
        ‖∫ ω', g (Z 0 ω') p₀ ∂μ - ∫ ω', g (Z 0 ω') p ∂μ‖ := by
    have hid :
        (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p - ∫ ω', g (Z 0 ω') p ∂μ =
        ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p -
          (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p₀) +
        ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p₀ - ∫ ω', g (Z 0 ω') p₀ ∂μ) +
        (∫ ω', g (Z 0 ω') p₀ ∂μ - ∫ ω', g (Z 0 ω') p ∂μ) := by abel
    rw [hid]
    exact norm_add₃_le
  linarith [havg_pt p₀ hp₀J]

/-- **Jennrich--Ferguson continuous-family uniform strong law of large numbers in a separable
Banach space**: if `Θ` is compact in a pseudometric space `P₀`, `Z : ℕ → Ω → E₀` are pairwise
independent and identically distributed, `g : E₀ → P₀ → F` is continuous on `Θ` in the second
argument and measurable in the first argument on `Θ`, and `‖g e p‖ ≤ env e` with `env (Z 0 ·)`
integrable, then `(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p → ∫ ω', g (Z 0 ω') p ∂μ`
uniformly for `p ∈ Θ`, `μ`-almost surely. -/
theorem ae_uniform_tendsto_sampleAvg_of_continuousOn
    {Ω E₀ P₀ F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace E₀] [PseudoMetricSpace P₀]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    {Θ : Set P₀} {Z : ℕ → Ω → E₀} {g : E₀ → P₀ → F} {env : E₀ → ℝ}
    (hΘ : IsCompact Θ)
    (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[μ] Z j)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ)
    (hg_cont : ∀ e, ContinuousOn (g e) Θ)
    (hg_meas : ∀ p ∈ Θ, Measurable (fun e ↦ g e p))
    (henv_int : Integrable (fun ω ↦ env (Z 0 ω)) μ)
    (hg_bound : ∀ e, ∀ p ∈ Θ, ‖g e p‖ ≤ env e) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ Θ,
      ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p - ∫ ω', g (Z 0 ω') p ∂μ‖ < ε := by
  rcases Θ.eq_empty_or_nonempty with rfl | _
  · exact Eventually.of_forall fun _ _ _ ↦ Eventually.of_forall fun _ _ hp ↦ False.elim hp
  obtain ⟨D, hD_count, hD_sub, hD_dense⟩ := exists_countable_dense_subset_of_isCompact hΘ
  have hcover : ∀ k : ℕ, ∃ (J : Finset P₀) (m : P₀ → ℕ), (J : Set P₀) ⊆ Θ ∧
      Θ ⊆ ⋃ p₀ ∈ J, Metric.ball p₀ (1 / ((m p₀ : ℝ) + 1)) ∧
      ∀ p₀ ∈ J, ∫ ω, denseBallOsc D g p₀ (m p₀) (Z 0 ω) ∂μ < (1 / ((k : ℝ) + 1)) / 8 :=
    fun k ↦ exists_finset_osc_cover hΘ hD_count hD_sub hD_dense hident hg_cont hg_meas
      henv_int hg_bound (by positivity)
  choose J m hJ_sub hJ_cov hJ_osc using hcover
  have hslln_pt : ∀ k : ℕ, ∀ p₀ ∈ J k, ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (Z i ω) p₀)
        atTop (𝓝 (∫ ω', g (Z 0 ω') p₀ ∂μ)) := fun k p₀ hp₀ ↦ by
    have hp₀Θ : p₀ ∈ Θ := hJ_sub k hp₀
    have hint := integrable_g_comp (hident 0).aemeasurable_snd hg_meas henv_int hg_bound hp₀Θ
    exact ProbabilityTheory.strong_law_ae (fun i ω ↦ g (Z i ω) p₀) hint
      (fun i j hij ↦ (hindep hij).comp (hg_meas p₀ hp₀Θ) (hg_meas p₀ hp₀Θ))
      (fun i ↦ (hident i).comp (hg_meas p₀ hp₀Θ))
  have hslln_osc : ∀ k : ℕ, ∀ p₀ ∈ J k, ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        denseBallOsc D g p₀ (m k p₀) (Z i ω))
        atTop (𝓝 (∫ ω', denseBallOsc D g p₀ (m k p₀) (Z 0 ω') ∂μ)) := fun k p₀ hp₀ ↦ by
    have hp₀Θ : p₀ ∈ Θ := hJ_sub k hp₀
    have hosc_meas := measurable_denseBallOsc hD_count hD_sub hg_meas hp₀Θ (m k p₀)
    have hosc_int := integrable_denseBallOsc hD_count hD_sub hD_dense (hident 0).aemeasurable_snd
      hg_meas henv_int hg_bound hp₀Θ (m k p₀)
    have hslln := ProbabilityTheory.strong_law_ae_real
      (fun i ω ↦ denseBallOsc D g p₀ (m k p₀) (Z i ω)) hosc_int
      (fun i j hij ↦ (hindep hij).comp hosc_meas hosc_meas)
      (fun i ↦ (hident i).comp hosc_meas)
    filter_upwards [hslln] with ω hω
    simpa only [div_eq_inv_mul, mul_comm] using hω
  have hae_all : ∀ᵐ ω ∂μ, ∀ k : ℕ,
      (∀ p₀ ∈ J k, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (Z i ω) p₀)
        atTop (𝓝 (∫ ω', g (Z 0 ω') p₀ ∂μ))) ∧
      (∀ p₀ ∈ J k, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        denseBallOsc D g p₀ (m k p₀) (Z i ω))
        atTop (𝓝 (∫ ω', denseBallOsc D g p₀ (m k p₀) (Z 0 ω') ∂μ))) := by
    rw [ae_all_iff]
    intro k
    have hk_set : ∀ᵐ ω ∂μ, ∀ p₀ ∈ (J k : Set P₀),
        (Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (Z i ω) p₀)
          atTop (𝓝 (∫ ω', g (Z 0 ω') p₀ ∂μ))) ∧
        (Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          denseBallOsc D g p₀ (m k p₀) (Z i ω))
          atTop (𝓝 (∫ ω', denseBallOsc D g p₀ (m k p₀) (Z 0 ω') ∂μ))) :=
      (ae_ball_iff (J k).countable_toSet).mpr fun p₀ hp₀ ↦
        (hslln_pt k p₀ hp₀).and (hslln_osc k p₀ hp₀)
    filter_upwards [hk_set] with ω hω
    exact ⟨fun p₀ hp₀ ↦ (hω p₀ hp₀).1, fun p₀ hp₀ ↦ (hω p₀ hp₀).2⟩
  filter_upwards [hae_all] with ω hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hev_pt : ∀ᶠ n : ℕ in atTop, ∀ p₀ ∈ J k,
      ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (Z i ω) p₀ - ∫ ω', g (Z 0 ω') p₀ ∂μ‖ < δ / 4 := by
    rw [Finset.eventually_all]
    intro p₀ hp₀
    have hlim := ((hω k).1 p₀ hp₀).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < δ / 4))
    filter_upwards [hlim] with n hn
    simpa only [Metric.mem_ball, dist_eq_norm] using hn
  have hev_osc : ∀ᶠ n : ℕ in atTop, ∀ p₀ ∈ J k,
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, denseBallOsc D g p₀ (m k p₀) (Z i ω) -
        ∫ ω', denseBallOsc D g p₀ (m k p₀) (Z 0 ω') ∂μ| < δ / 4 := by
    rw [Finset.eventually_all]
    intro p₀ hp₀
    have hlim := ((hω k).2 p₀ hp₀).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < δ / 4))
    filter_upwards [hlim] with n hn
    simpa only [Metric.mem_ball, Real.dist_eq] using hn
  filter_upwards [hev_pt, hev_osc] with n hn_pt hn_osc p hp
  have hlt := norm_sampleAvg_sub_integral_lt_of_cover hD_count hD_sub hD_dense hident hg_cont
    hg_meas henv_int hg_bound (hJ_sub k) (hJ_cov k) hδ (hJ_osc k) hn_pt hn_osc p hp
  exact hlt.trans hk

/-- **In-probability uniform convergence of sample averages on compact sets**: under the
hypotheses of `ProbabilityTheory.ae_uniform_tendsto_sampleAvg_of_continuousOn`, for every `ε > 0`,
`μ.real {ω | ∃ p ∈ Θ, ε ≤ ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p -
∫ ω', g (Z 0 ω') p ∂μ‖} → 0` as `n → ∞`, proved via a finite-center measurable outer event
without asserting measurability of the supremum event. -/
theorem tendsto_measureReal_sup_sampleAvg_of_continuousOn
    {Ω E₀ P₀ F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace E₀] [PseudoMetricSpace P₀]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    {Θ : Set P₀} {Z : ℕ → Ω → E₀} {g : E₀ → P₀ → F} {env : E₀ → ℝ}
    (hΘ : IsCompact Θ)
    (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[μ] Z j)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ)
    (hg_cont : ∀ e, ContinuousOn (g e) Θ)
    (hg_meas : ∀ p ∈ Θ, Measurable (fun e ↦ g e p))
    (henv_int : Integrable (fun ω ↦ env (Z 0 ω)) μ)
    (hg_bound : ∀ e, ∀ p ∈ Θ, ‖g e p‖ ≤ env e)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ μ.real {ω | ∃ p ∈ Θ,
      ε ≤ ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p - ∫ ω', g (Z 0 ω') p ∂μ‖})
      atTop (𝓝 0) := by
  rcases Θ.eq_empty_or_nonempty with rfl | _
  · have hemp : ∀ n : ℕ,
        {ω : Ω | ∃ p ∈ (∅ : Set P₀), ε ≤ ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p -
          ∫ ω', g (Z 0 ω') p ∂μ‖} = ∅ := fun _ ↦ Set.eq_empty_of_forall_notMem fun _ ⟨_, hp, _⟩ ↦ hp
    simp_rw [hemp, measureReal_empty]
    exact tendsto_const_nhds
  obtain ⟨D, hD_count, hD_sub, hD_dense⟩ := exists_countable_dense_subset_of_isCompact hΘ
  obtain ⟨J, m, hJ_sub, hJ_cov, hJ_osc⟩ :=
    exists_finset_osc_cover hΘ hD_count hD_sub hD_dense hident hg_cont hg_meas henv_int hg_bound hε
  let A₁ (p₀ : P₀) (n : ℕ) : Set Ω := {ω | ε / 4 ≤
    ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p₀ - ∫ ω', g (Z 0 ω') p₀ ∂μ‖}
  let A₂ (p₀ : P₀) (n : ℕ) : Set Ω := {ω | ε / 4 ≤
    |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, denseBallOsc D g p₀ (m p₀) (Z k ω) -
      ∫ ω', denseBallOsc D g p₀ (m p₀) (Z 0 ω') ∂μ|}
  have h_pt_tend : ∀ p₀ ∈ J, Tendsto (fun n ↦ μ.real (A₁ p₀ n)) atTop (𝓝 0) := fun p₀ hp₀ ↦ by
    have hp₀Θ : p₀ ∈ Θ := hJ_sub hp₀
    have hint := integrable_g_comp (hident 0).aemeasurable_snd hg_meas henv_int hg_bound hp₀Θ
    have hae := ProbabilityTheory.strong_law_ae (fun i ω ↦ g (Z i ω) p₀) hint
      (fun i j hij ↦ (hindep hij).comp (hg_meas p₀ hp₀Θ) (hg_meas p₀ hp₀Θ))
      (fun i ↦ (hident i).comp (hg_meas p₀ hp₀Θ))
    have hmeas_avg (n : ℕ) :
        AEStronglyMeasurable (fun ω ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p₀) μ := by
      refine (Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦
        (hg_meas p₀ hp₀Θ).comp_aemeasurable (hident k).aemeasurable_fst).const_smul
        (n : ℝ)⁻¹ |>.aestronglyMeasurable
    exact (tendstoInMeasure_iff_measureReal_norm.mp
      (tendstoInMeasure_of_tendsto_ae hmeas_avg hae)) (ε / 4) (by positivity)
  have h_osc_tend : ∀ p₀ ∈ J, Tendsto (fun n ↦ μ.real (A₂ p₀ n)) atTop (𝓝 0) := fun p₀ hp₀ ↦ by
    have hp₀Θ : p₀ ∈ Θ := hJ_sub hp₀
    have hosc_meas := measurable_denseBallOsc hD_count hD_sub hg_meas hp₀Θ (m p₀)
    have hosc_int := integrable_denseBallOsc hD_count hD_sub hD_dense (hident 0).aemeasurable_snd
      hg_meas henv_int hg_bound hp₀Θ (m p₀)
    have hae := ProbabilityTheory.strong_law_ae_real
      (fun i ω ↦ denseBallOsc D g p₀ (m p₀) (Z i ω)) hosc_int
      (fun i j hij ↦ (hindep hij).comp hosc_meas hosc_meas)
      (fun i ↦ (hident i).comp hosc_meas)
    have hae' : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, denseBallOsc D g p₀ (m p₀) (Z k ω))
        atTop (𝓝 (∫ ω', denseBallOsc D g p₀ (m p₀) (Z 0 ω') ∂μ)) := by
      filter_upwards [hae] with ω hω
      simpa only [div_eq_inv_mul, mul_comm] using hω
    have hmeas_avg (n : ℕ) : AEStronglyMeasurable (fun ω ↦
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, denseBallOsc D g p₀ (m p₀) (Z k ω)) μ :=
      ((Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦
        hosc_meas.comp_aemeasurable (hident k).aemeasurable_fst).const_mul
        (n : ℝ)⁻¹).aestronglyMeasurable
    exact (tendstoInMeasure_iff_measureReal_norm.mp
      (tendstoInMeasure_of_tendsto_ae hmeas_avg hae')) (ε / 4) (by positivity)
  have hsum_tend :
      Tendsto (fun n ↦ ∑ p₀ ∈ J, (μ.real (A₁ p₀ n) + μ.real (A₂ p₀ n))) atTop (𝓝 0) := by
    have h0 : ∑ _p₀ ∈ J, ((0 : ℝ) + 0) = 0 := by simp
    rw [← h0]
    exact tendsto_finsetSum J fun p₀ hp₀ ↦ (h_pt_tend p₀ hp₀).add (h_osc_tend p₀ hp₀)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_tend
  have hsub : {ω : Ω | ∃ p ∈ Θ, ε ≤ ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p -
      ∫ ω', g (Z 0 ω') p ∂μ‖} ⊆ ⋃ p₀ ∈ J, (A₁ p₀ n ∪ A₂ p₀ n) := by
    intro ω hω
    simp only [A₁, A₂, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hgood
    have h_lt := norm_sampleAvg_sub_integral_lt_of_cover hD_count hD_sub hD_dense hident hg_cont
      hg_meas henv_int hg_bound hJ_sub hJ_cov hε hJ_osc (n := n) (ω := ω)
      (fun p₀ hp₀ ↦ (hgood p₀ hp₀).1) (fun p₀ hp₀ ↦ (hgood p₀ hp₀).2)
    obtain ⟨p, hp, hge⟩ := hω
    exact not_le_of_gt (h_lt p hp) hge
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans ?_
  calc μ.real (⋃ p₀ ∈ J, (A₁ p₀ n ∪ A₂ p₀ n))
      ≤ ∑ p₀ ∈ J, μ.real (A₁ p₀ n ∪ A₂ p₀ n) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ p₀ ∈ J, (μ.real (A₁ p₀ n) + μ.real (A₂ p₀ n)) :=
        Finset.sum_le_sum fun p₀ _ ↦ measureReal_union_le _ _

end ContinuousBanachUSLLN

/-! ### 3. Main $C^1$ i.i.d. $Z$-Estimator Bahadur and Huber Sandwich Theorems -/

section C1IIDZEstimator

private lemma hasFDerivAt_integral_closedBall_half {Ω E₀ E F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [MeasurableSpace E₀] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ E]
    {Z : Ω → E₀} (hZm : AEMeasurable Z μ) {ψ : E₀ → E → F} {Dψ : E₀ → E → E →L[ℝ] F}
    {env : E₀ → ℝ} {θ₀ : E} {R : ℝ} (hR : 0 < R)
    (hψ_diff : ∀ e, ∀ θ ∈ Metric.closedBall θ₀ R, HasFDerivAt (ψ e) (Dψ e θ) θ)
    (hψ_meas : ∀ θ ∈ Metric.closedBall θ₀ R, Measurable (fun e ↦ ψ e θ))
    (hDψ_meas : ∀ θ ∈ Metric.closedBall θ₀ R, Measurable (fun e ↦ Dψ e θ))
    (hψ_int0 : Integrable (fun ω ↦ ψ (Z ω) θ₀) μ)
    (henv_int : Integrable (fun ω ↦ env (Z ω)) μ)
    (hDψ_bound : ∀ e, ∀ θ ∈ Metric.closedBall θ₀ R, ‖Dψ e θ‖ ≤ env e) :
    ∀ θ ∈ Metric.closedBall θ₀ (R / 2),
      HasFDerivAt (fun θ' ↦ ∫ ω, ψ (Z ω) θ' ∂μ) (∫ ω, Dψ (Z ω) θ ∂μ) θ := by
  intro θ hθ
  have hθ_mem : θ ∈ Metric.closedBall θ₀ R :=
    Metric.closedBall_subset_closedBall (by linarith) hθ
  have hs_nhds : Metric.closedBall θ₀ R ∈ 𝓝 θ := by
    rw [Metric.mem_nhds_iff]
    refine ⟨R / 2, half_pos hR, fun θ' hθ' ↦ ?_⟩
    rw [Metric.mem_closedBall]
    rw [Metric.mem_ball] at hθ'
    rw [Metric.mem_closedBall] at hθ
    exact (dist_triangle θ' θ θ₀).trans (by linarith)
  have hF_meas : ∀ᶠ θ' in 𝓝 θ, AEStronglyMeasurable (fun ω ↦ ψ (Z ω) θ') μ := by
    filter_upwards [hs_nhds] with θ' hθ'
    exact ((hψ_meas θ' hθ').comp_aemeasurable hZm).aestronglyMeasurable
  have hF_int : Integrable (fun ω ↦ ψ (Z ω) θ) μ := by
    have hbound : ∀ ω, ‖ψ (Z ω) θ‖ ≤ ‖ψ (Z ω) θ₀‖ + env (Z ω) * R := fun ω ↦ by
      have hmvt : ‖ψ (Z ω) θ - ψ (Z ω) θ₀‖ ≤ env (Z ω) * ‖θ - θ₀‖ :=
        (convex_closedBall θ₀ R).norm_image_sub_le_of_norm_fderiv_le
          (fun x hx ↦ (hψ_diff (Z ω) x hx).differentiableAt)
          (fun x hx ↦ by rw [(hψ_diff (Z ω) x hx).fderiv]; exact hDψ_bound (Z ω) x hx)
          (Metric.mem_closedBall_self hR.le) hθ_mem
      have henv_nn : 0 ≤ env (Z ω) :=
        (norm_nonneg _).trans (hDψ_bound (Z ω) θ₀ (Metric.mem_closedBall_self hR.le))
      have hdist : ‖θ - θ₀‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hθ_mem
      have h1 : ‖ψ (Z ω) θ - ψ (Z ω) θ₀‖ ≤ env (Z ω) * R :=
        hmvt.trans (mul_le_mul_of_nonneg_left hdist henv_nn)
      linarith [norm_sub_norm_le (ψ (Z ω) θ) (ψ (Z ω) θ₀)]
    exact (hψ_int0.norm.add (henv_int.mul_const R)).mono'
      (((hψ_meas θ hθ_mem).comp_aemeasurable hZm).aestronglyMeasurable)
      (Eventually.of_forall hbound)
  have hF'_meas : AEStronglyMeasurable (fun ω ↦ Dψ (Z ω) θ) μ :=
    ((hDψ_meas θ hθ_mem).comp_aemeasurable hZm).aestronglyMeasurable
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs_nhds hF_meas hF_int hF'_meas
    (Eventually.of_forall fun ω x hx ↦ hDψ_bound (Z ω) x hx) henv_int
    (Eventually.of_forall fun ω x hx ↦ hψ_diff (Z ω) x hx)

/-- **Bahadur representation of $C^1$ i.i.d. $Z$-estimators**: let `Z : ℕ → Ω → E₀` be pairwise
independent and identically distributed, let `ψ : E₀ → E → F` have continuous Fréchet derivative
`Dψ e` on `Metric.closedBall θ₀ R` (`0 < R`) into a separable Banach space `F` with finite
dimensional `E` and integrable envelope `‖Dψ e θ‖ ≤ env e`, and suppose the population score
`Ψ θ = ∫ ω, ψ (Z 0 ω) θ ∂μ` vanishes at `θ₀` with invertible derivative `V = ∫ ω, Dψ (Z 0 ω) θ₀
∂μ`. If `θ_hat` is consistent, `r n • Ψ_est n · (θ_hat n ·) → 0` in probability (`r → +∞`), and
`r n • Ψ_est n · θ₀ → Z_lim` in distribution, then
`‖r n • (θ_hat n ω - θ₀) + V.symm (r n • Ψ_est n ω θ₀)‖ → 0` in `μ.real`-probability. -/
theorem tendsto_bahadur_representation_of_c1_iid
    {Ω E₀ E F Ω' : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace E₀]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → E₀} {ψ : E₀ → E → F} {Dψ : E₀ → E → E →L[ℝ] F} {env : E₀ → ℝ}
    {θ₀ : E} {R : ℝ} {V : E ≃L[ℝ] F} {θ_hat : ℕ → Ω → E} {r : ℕ → ℝ} {Z_lim : Ω' → F}
    (hR : 0 < R)
    (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[μ] Z j)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ)
    (hψ_diff : ∀ e, ∀ θ ∈ Metric.closedBall θ₀ R, HasFDerivAt (ψ e) (Dψ e θ) θ)
    (hDψ_cont : ∀ e, ContinuousOn (Dψ e) (Metric.closedBall θ₀ R))
    (hψ_meas : ∀ θ ∈ Metric.closedBall θ₀ R, Measurable (fun e ↦ ψ e θ))
    (hDψ_meas : ∀ θ ∈ Metric.closedBall θ₀ R, Measurable (fun e ↦ Dψ e θ))
    (hψ_int0 : Integrable (fun ω ↦ ψ (Z 0 ω) θ₀) μ)
    (henv_int : Integrable (fun ω ↦ env (Z 0 ω)) μ)
    (hDψ_bound : ∀ e, ∀ θ ∈ Metric.closedBall θ₀ R, ‖Dψ e θ‖ ≤ env e)
    (hΨ0 : ∫ ω, ψ (Z 0 ω) θ₀ ∂μ = 0)
    (hV_eq : ∫ ω, Dψ (Z 0 ω) θ₀ ∂μ = (V : E →L[ℝ] F))
    (hr : Tendsto r atTop atTop)
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ.real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ.real
      {ω | ε ≤ ‖r n • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (Z k ω) (θ_hat n ω))‖})
      atTop (𝓝 0))
    (hCLT : TendstoInDistribution
      (fun n ω ↦ r n • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (Z k ω) θ₀))
      atTop Z_lim (fun _ ↦ μ) P')
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ.real {ω | ε ≤ ‖r n • (θ_hat n ω - θ₀) +
      V.symm (r n • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (Z k ω) θ₀))‖}) atTop (𝓝 0) := by
  let Ψ : E → F := fun θ ↦ ∫ ω', ψ (Z 0 ω') θ ∂μ
  let DΨ : E → E →L[ℝ] F := fun θ ↦ ∫ ω', Dψ (Z 0 ω') θ ∂μ
  let Ψ_est : ℕ → Ω → E → F := fun n ω θ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (Z k ω) θ
  let DΨ_est : ℕ → Ω → E → E →L[ℝ] F := fun n ω θ ↦
    (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Dψ (Z k ω) θ
  have hΨ_ball : ∀ θ ∈ Metric.closedBall θ₀ (R / 2), HasFDerivAt Ψ (DΨ θ) θ :=
    hasFDerivAt_integral_closedBall_half (hident 0).aemeasurable_snd hR hψ_diff hψ_meas hDψ_meas
      hψ_int0 henv_int hDψ_bound
  have hΨ_deriv : HasFDerivAt Ψ (V : E →L[ℝ] F) θ₀ := by
    rw [← hV_eq]
    exact hΨ_ball θ₀ (Metric.mem_closedBall_self (by positivity))
  have hΨ_est_diff : ∀ n ω, ∀ θ ∈ Metric.closedBall θ₀ (R / 2),
      HasFDerivAt (Ψ_est n ω) (DΨ_est n ω θ) θ := fun n ω θ hθ ↦ by
    have hθR : θ ∈ Metric.closedBall θ₀ R :=
      Metric.closedBall_subset_closedBall (by linarith) hθ
    exact (HasFDerivAt.fun_sum fun k _ ↦ hψ_diff (Z k ω) θ hθR).const_smul (n : ℝ)⁻¹
  have hD_unif : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ μ.real
      {ω | ∃ θ ∈ Metric.closedBall θ₀ (R / 2), δ ≤ ‖DΨ_est n ω θ - DΨ θ‖}) atTop (𝓝 0) :=
    fun δ hδ ↦ tendsto_measureReal_sup_sampleAvg_of_continuousOn (g := Dψ) (env := env)
      (isCompact_closedBall θ₀ (R / 2)) hindep hident
      (fun e ↦ (hDψ_cont e).mono (Metric.closedBall_subset_closedBall (by linarith)))
      (fun θ hθ ↦ hDψ_meas θ (Metric.closedBall_subset_closedBall (by linarith) hθ))
      henv_int
      (fun e θ hθ ↦ hDψ_bound e θ (Metric.closedBall_subset_closedBall (by linarith) hθ)) hδ
  have hequicont : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ μ.real
      {ω | δ * ((r n)⁻¹ + ‖θ_hat n ω - θ₀‖) ≤
        ‖(Ψ_est n ω (θ_hat n ω) - Ψ (θ_hat n ω)) - (Ψ_est n ω θ₀ - Ψ θ₀)‖}) atTop (𝓝 0) :=
    fun δ hδ ↦ hequicont_of_uniform_tendsto_fderiv (Ψ := Ψ) (DΨ := DΨ) (Ψ_est := Ψ_est)
      (DΨ_est := DΨ_est) (half_pos hR) hΨ_ball hΨ_est_diff
      (hr.eventually (eventually_gt_atTop 0)) hθ_cons hD_unif hδ
  have hΨ0' : Ψ θ₀ = 0 := hΨ0
  exact tendsto_bahadur_representation_of_zEstimator (Ψ := Ψ) (Ψ_est := Ψ_est)
    hr hΨ0' hΨ_deriv hθ_cons hZ_approx hequicont hCLT hε

/-- **Huber sandwich asymptotic normality for $C^1$ i.i.d. $Z$-estimators on
`EuclideanSpace ℝ ι`**: for i.i.d. `Z : ℕ → Ω → E₀` and a $C^1$ estimating map `ψ` on
`Metric.closedBall θ₀ R` (`0 < R`) with `E[ψ(Z₀, θ₀)] = 0`, finite second moment
`MemLp (fun ω ↦ ψ (Z 0 ω) θ₀) 2 μ`, invertible expected Jacobian `V = E[Dψ(Z₀, θ₀)]`
(`IsUnit V.det`), and integrable derivative envelope `‖Dψ e θ‖ ≤ env e`, every measurable
consistent `√n`-approximate $Z$-estimator `θ_hat` satisfies `√n • (θ_hat n - θ₀) → W` in
distribution for any `W` with Huber sandwich Gaussian law
`multivariateGaussian 0 (V⁻¹ * TauCeti.covMatrix (μ.map fun ω ↦ ψ (Z 0 ω) θ₀) * V⁻¹.transpose)`.
-/
theorem tendstoInDistribution_huber_sandwich_of_c1_iid
    {Ω E₀ ι Ω'' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace E₀]
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Z : ℕ → Ω → E₀}
    {ψ : E₀ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {Dψ : E₀ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    {env : E₀ → ℝ} {θ₀ : EuclideanSpace ℝ ι} {R : ℝ} {V : Matrix ι ι ℝ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ ι} {W : Ω'' → EuclideanSpace ℝ ι}
    (hR : 0 < R)
    (hindep : iIndepFun Z μ)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ)
    (hψ_diff : ∀ e, ∀ θ ∈ Metric.closedBall θ₀ R, HasFDerivAt (ψ e) (Dψ e θ) θ)
    (hDψ_cont : ∀ e, ContinuousOn (Dψ e) (Metric.closedBall θ₀ R))
    (hψ_meas : ∀ θ ∈ Metric.closedBall θ₀ R, Measurable (fun e ↦ ψ e θ))
    (hDψ_meas : ∀ θ ∈ Metric.closedBall θ₀ R, Measurable (fun e ↦ Dψ e θ))
    (hψ_memLp : MemLp (fun ω ↦ ψ (Z 0 ω) θ₀) 2 μ)
    (henv_int : Integrable (fun ω ↦ env (Z 0 ω)) μ)
    (hDψ_bound : ∀ e, ∀ θ ∈ Metric.closedBall θ₀ R, ‖Dψ e θ‖ ≤ env e)
    (hΨ0 : ∫ ω, ψ (Z 0 ω) θ₀ ∂μ = 0)
    (hV : IsUnit V.det)
    (hV_eq : ∫ ω, Dψ (Z 0 ω) θ₀ ∂μ = Matrix.toEuclideanCLM (𝕜 := ℝ) V)
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ.real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ μ.real
      {ω | ε ≤ ‖√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (Z k ω) (θ_hat n ω))‖})
      atTop (𝓝 0))
    (hW : HasLaw W (multivariateGaussian 0
      (V⁻¹ * TauCeti.covMatrix (μ.map fun ω ↦ ψ (Z 0 ω) θ₀) * V⁻¹.transpose)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) P'' := by
  let S : Matrix ι ι ℝ := TauCeti.covMatrix (μ.map fun ω ↦ ψ (Z 0 ω) θ₀)
  have hS : S.PosSemidef := posSemidef_covMatrix_map hψ_memLp
  let Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun θ ↦ ∫ ω', ψ (Z 0 ω') θ ∂μ
  let DΨ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    fun θ ↦ ∫ ω', Dψ (Z 0 ω') θ ∂μ
  let Ψ_est : ℕ → Ω → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun n ω θ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (Z k ω) θ
  let DΨ_est : ℕ → Ω → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    fun n ω θ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Dψ (Z k ω) θ
  have hΨ_ball : ∀ θ ∈ Metric.closedBall θ₀ (R / 2), HasFDerivAt Ψ (DΨ θ) θ :=
    hasFDerivAt_integral_closedBall_half (hident 0).aemeasurable_snd hR hψ_diff hψ_meas hDψ_meas
      (hψ_memLp.integrable one_le_two) henv_int hDψ_bound
  have hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) V) θ₀ := by
    rw [← hV_eq]
    exact hΨ_ball θ₀ (Metric.mem_closedBall_self (by positivity))
  have hΨ_est_diff : ∀ n ω, ∀ θ ∈ Metric.closedBall θ₀ (R / 2),
      HasFDerivAt (Ψ_est n ω) (DΨ_est n ω θ) θ := fun n ω θ hθ ↦ by
    have hθR : θ ∈ Metric.closedBall θ₀ R :=
      Metric.closedBall_subset_closedBall (by linarith) hθ
    exact (HasFDerivAt.fun_sum fun k _ ↦ hψ_diff (Z k ω) θ hθR).const_smul (n : ℝ)⁻¹
  have hD_unif : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ μ.real
      {ω | ∃ θ ∈ Metric.closedBall θ₀ (R / 2), δ ≤ ‖DΨ_est n ω θ - DΨ θ‖}) atTop (𝓝 0) :=
    fun δ hδ ↦ tendsto_measureReal_sup_sampleAvg_of_continuousOn (g := Dψ) (env := env)
      (isCompact_closedBall θ₀ (R / 2)) (fun _ _ hij ↦ hindep.indepFun hij) hident
      (fun e ↦ (hDψ_cont e).mono (Metric.closedBall_subset_closedBall (by linarith)))
      (fun θ hθ ↦ hDψ_meas θ (Metric.closedBall_subset_closedBall (by linarith) hθ))
      henv_int
      (fun e θ hθ ↦ hDψ_bound e θ (Metric.closedBall_subset_closedBall (by linarith) hθ)) hδ
  have hr_top : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hequicont : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ μ.real
      {ω | δ * ((√(n : ℝ))⁻¹ + ‖θ_hat n ω - θ₀‖) ≤
        ‖(Ψ_est n ω (θ_hat n ω) - Ψ (θ_hat n ω)) - (Ψ_est n ω θ₀ - Ψ θ₀)‖}) atTop (𝓝 0) :=
    fun δ hδ ↦ hequicont_of_uniform_tendsto_fderiv (Ψ := Ψ) (DΨ := DΨ) (Ψ_est := Ψ_est)
      (DΨ_est := DΨ_est) (half_pos hR) hΨ_ball hΨ_est_diff
      (hr_top.eventually (eventually_gt_atTop 0)) hθ_cons hD_unif hδ
  have hθ₀_mem : θ₀ ∈ Metric.closedBall θ₀ R := Metric.mem_closedBall_self hR.le
  have hCLT_raw := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (X := fun k ω ↦ ψ (Z k ω) θ₀) (Z := (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
    (P' := multivariateGaussian 0 S)
    (hindep.comp (fun _ e ↦ ψ e θ₀) (fun _ ↦ hψ_meas θ₀ hθ₀_mem))
    (fun k ↦ (hident k).comp (hψ_meas θ₀ hθ₀_mem)) hψ_memLp HasLaw.id
  have hCLT_eq :
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ •
        (∑ k ∈ Finset.range n, ψ (Z k ω) θ₀ - (n : ℝ) • ∫ ω', ψ (Z 0 ω') θ₀ ∂μ)) =
      fun (n : ℕ) ω ↦ √(n : ℝ) • Ψ_est n ω θ₀ := by
    ext n ω
    simp only [Ψ_est, hΨ0, smul_zero, sub_zero, smul_smul]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsq : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
        calc √(n : ℝ) * (n : ℝ)⁻¹
            = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by rw [Real.mul_self_sqrt hn_pos.le]
          _ = (√(n : ℝ))⁻¹ := by
              have hrt : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
              field_simp [hrt]
      rw [hsq]
  have hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • Ψ_est n ω θ₀) atTop
      (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ ↦ μ) (multivariateGaussian 0 S) :=
    hCLT_eq ▸ hCLT_raw
  have hΨ0' : Ψ θ₀ = 0 := hΨ0
  exact tendstoInDistribution_huber_sandwich_multivariateGaussian (Ψ := Ψ) (Ψ_est := Ψ_est)
    hV hS hr_top hΨ0' hΨ_deriv hθ_meas hθ_cons hZ_approx hequicont hCLT HasLaw.id hW

end C1IIDZEstimator

/-! ### 4. Sharpness Counterexamples -/

section WitnessesAndSharpness

/- Internal 1D $C^1$ i.i.d. $Z$-estimator witness: under the countable product law
`μ = Measure.infinitePi (fun _ ↦ gaussianReal 0 1)` with coordinate observations `Z k ω = ω k`,
the estimating equation `ψ e θ = (1 + e ^ 2) * (θ - 1) - e` (`θ₀ = 1 ≠ 0`) has random
derivative `Dψ e θ = (1 + e ^ 2) • id` bounded by the integrable envelope `env e = 1 + e ^ 2`
with expected Jacobian `V = 2 • id`, satisfies `ae_uniform_tendsto_sampleAvg_of_continuousOn` for
`Dψ` on `[0, 2]`, and admits the exact empirical root `θ_hat n ω = 1 + (n⁻¹ ∑ Z k ω) /
(1 + n⁻¹ ∑ (Z k ω) ^ 2)` satisfying the Bahadur representation. -/
private theorem exists_c1_iid_zEstimator_witness :
    ∃ (μ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure μ)
      (ψ : ℝ → ℝ → ℝ) (Dψ : ℝ → ℝ → ℝ →L[ℝ] ℝ) (env : ℝ → ℝ)
      (θ₀ : ℝ) (V : ℝ ≃L[ℝ] ℝ) (θ_hat : ℕ → (ℕ → ℝ) → ℝ),
      θ₀ ≠ 0 ∧
      (∀ e θ, HasFDerivAt (ψ e) (Dψ e θ) θ) ∧
      (∀ e θ, ‖Dψ e θ‖ ≤ env e) ∧
      Integrable (fun ω ↦ env (ω 0)) μ ∧
      (∫ ω, ψ (ω 0) θ₀ ∂μ = 0) ∧
      (∫ ω, Dψ (ω 0) θ₀ ∂μ = (V : ℝ →L[ℝ] ℝ)) ∧
      (∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Metric.closedBall θ₀ 1,
        ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Dψ (ω k) θ - ∫ ω', Dψ (ω' 0) θ ∂μ‖ < ε) ∧
      (∀ n ≥ (1 : ℕ), ∀ ω, (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (ω k) (θ_hat n ω) = 0) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ μ.real
        {ω | ε ≤ ‖√(n : ℝ) • (θ_hat n ω - θ₀) +
          V.symm (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (ω k) θ₀))‖})
        atTop (𝓝 0)) := by
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  have hμ : IsProbabilityMeasure μ := inferInstance
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[μ] Z j := fun i j hij ↦
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1) (X := fun _ : ℕ ↦ (id : ℝ → ℝ))
      fun _ ↦ measurable_id).indepFun hij
  have hident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  let ψ : ℝ → ℝ → ℝ := fun e θ ↦ (1 + e ^ 2) * (θ - 1) - e
  let Dψ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun e _ ↦ (1 + e ^ 2) • ContinuousLinearMap.id ℝ ℝ
  let env : ℝ → ℝ := fun e ↦ 1 + e ^ 2
  let θ₀ : ℝ := 1
  let V : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ 2 * x
      invFun := fun x ↦ (2 : ℝ)⁻¹ * x
      map_add' := fun x y ↦ mul_add 2 x y
      map_smul' := fun r x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun x ↦ by ring
      right_inv := fun x ↦ by ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  let θ_hat : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦
    1 + ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ω k) /
      (1 + (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (ω k) ^ 2)
  have hψ_diff : ∀ e θ, HasFDerivAt (ψ e) (Dψ e θ) θ := fun e θ ↦ by
    have h1 : HasFDerivAt (fun x : ℝ ↦ x - 1) (ContinuousLinearMap.id ℝ ℝ) θ :=
      (hasFDerivAt_id θ).sub_const 1
    have h2 : HasFDerivAt (fun x : ℝ ↦ (1 + e ^ 2) * (x - 1))
        ((1 + e ^ 2) • ContinuousLinearMap.id ℝ ℝ) θ := h1.const_smul (1 + e ^ 2)
    exact h2.sub_const e
  have hDψ_bound : ∀ e θ, ‖Dψ e θ‖ ≤ env e := fun e _ ↦ by
    simp only [Dψ, env, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1 + e ^ 2), le_rfl]
  have hmap0 : μ.map (Z 0) = gaussianReal 0 1 := Measure.infinitePi_map_eval _ 0
  have hZ0_memLp : MemLp (Z 0) 2 μ := by
    have hmem : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply 0).aemeasurable).mp
      (hmap0 ▸ hmem)
  have hZ0_sq_int : Integrable (fun ω ↦ (ω 0) ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hZ0_memLp.integrable_norm_pow two_ne_zero
  have hZ0_int : Integrable (Z 0) μ := hZ0_memLp.integrable one_le_two
  have henv_int : Integrable (fun ω ↦ env (ω 0)) μ := (integrable_const 1).add hZ0_sq_int
  have hZ0_mean : ∫ ω, Z 0 ω ∂μ = 0 := by
    have heq : (∫ ω, Z 0 ω ∂μ) = ∫ x : ℝ, x ∂(μ.map (Z 0)) :=
      (integral_map (φ := Z 0) (f := id)
        (measurable_pi_apply 0).aemeasurable aestronglyMeasurable_id).symm
    rw [heq, hmap0, integral_id_gaussianReal]
  have hψ0_int : ∫ ω, ψ (ω 0) θ₀ ∂μ = 0 := by
    have heq : (fun ω ↦ ψ (ω 0) θ₀) = fun ω ↦ -Z 0 ω := by ext ω; simp [ψ, θ₀, Z]
    rw [heq, integral_neg, hZ0_mean, neg_zero]
  have hZ0_sq_eval : ∫ ω, (ω 0) ^ 2 ∂μ = 1 := by
    have hvar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
    simp only [sub_zero, NNReal.coe_one] at hvar
    have heq : (∫ ω, (ω 0) ^ 2 ∂μ) = ∫ x : ℝ, x ^ 2 ∂(μ.map (Z 0)) :=
      (integral_map (φ := fun ω : ℕ → ℝ ↦ ω 0) (f := fun x : ℝ ↦ x ^ 2)
        (measurable_pi_apply 0).aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable).symm
    rw [heq, hmap0]
    exact hvar
  have hV_eq : ∫ ω, Dψ (ω 0) θ₀ ∂μ = (V : ℝ →L[ℝ] ℝ) := by
    dsimp only [Dψ]
    rw [integral_smul_const, integral_add (integrable_const 1) hZ0_sq_int,
      integral_const, probReal_univ, one_smul, hZ0_sq_eval]
    exact ContinuousLinearMap.ext fun x ↦ by change (1 + 1) * x = 2 * x; ring
  have hDψ_meas : ∀ θ ∈ Metric.closedBall θ₀ 1, Measurable (fun e ↦ Dψ e θ) := fun _ _ ↦
    ((continuous_const.add (continuous_id.pow 2) : Continuous fun e : ℝ ↦ (1 : ℝ) + e ^ 2).smul
      continuous_const).measurable
  have hDψ_uslln := ae_uniform_tendsto_sampleAvg_of_continuousOn (g := Dψ) (env := env)
    (isCompact_closedBall θ₀ 1) hindep hident (fun _ ↦ continuousOn_const) hDψ_meas
    henv_int (fun e θ _ ↦ hDψ_bound e θ)
  have h_emp_zero : ∀ n ≥ (1 : ℕ), ∀ ω,
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (ω k) (θ_hat n ω) = 0 := fun n hn ω ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hden_pos : 0 < 1 + (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (ω k) ^ 2 :=
      add_pos_of_pos_of_nonneg one_pos
        (mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    simp only [ψ, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, θ_hat, add_sub_cancel_left]
    have h1 : ∑ k ∈ Finset.range n, (1 + (ω k) ^ 2) =
        (n : ℝ) * (1 + (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (ω k) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    rw [h1]
    field_simp [hn_pos.ne', hden_pos.ne']
    ring
  have h_mean_sq_ae : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (ω k) ^ 2) atTop (𝓝 1) := by
    have hslln := ProbabilityTheory.strong_law_ae_real (fun (k : ℕ) (ω : ℕ → ℝ) ↦ (ω k) ^ 2)
      hZ0_sq_int
      (fun i j hij ↦ (hindep hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2))
      (fun k ↦ (hident k).comp (measurable_id.pow_const 2))
    filter_upwards [hslln] with ω hω
    simpa only [div_eq_inv_mul, mul_comm, hZ0_sq_eval] using hω
  have h_mean_ae : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ω k) atTop (𝓝 0) := by
    have hslln := ProbabilityTheory.strong_law_ae_real Z hZ0_int hindep hident
    filter_upwards [hslln] with ω hω
    rw [hZ0_mean] at hω
    simpa only [Z, div_eq_inv_mul, mul_comm] using hω
  have hθ_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ θ_hat n ω) atTop (𝓝 θ₀) := by
    filter_upwards [h_mean_ae, h_mean_sq_ae] with ω hω1 hω2
    have hden : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (ω k) ^ 2)
        atTop (𝓝 2) := by
      simpa only [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add hω2
    have hfrac : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ω k) /
        (1 + (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (ω k) ^ 2)) atTop (𝓝 0) := by
      have h := hω1.div hden two_ne_zero
      rw [zero_div] at h
      exact h
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hfrac
    rw [add_zero] at h
    exact h
  have hθ_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ θ_hat n ω) μ := fun n ↦ by
    have hm1 : Measurable (fun ω : ℕ → ℝ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ω k) :=
      measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)
    have hm2 : Measurable (fun ω : ℕ → ℝ ↦ 1 + (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (ω k) ^ 2) :=
      measurable_const.add (measurable_const.mul
        (Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).pow_const 2))
    exact (measurable_const.add (hm1.div hm2)).aestronglyMeasurable
  have hθ_cons : ∀ ε > 0, Tendsto (fun n : ℕ ↦ μ.real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0) :=
    fun ε hε ↦ (tendstoInMeasure_iff_measureReal_norm.mp
      (tendstoInMeasure_of_tendsto_ae hθ_meas hθ_ae)) ε hε
  have hZ_approx : ∀ ε > 0, Tendsto (fun n : ℕ ↦ μ.real
      {ω | ε ≤ ‖√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (ω k) (θ_hat n ω))‖})
      atTop (𝓝 0) := fun ε hε ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hemp : {ω : ℕ → ℝ |
        ε ≤ ‖√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (ω k) (θ_hat n ω))‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hge ↦ by
        rw [Set.mem_ofPred_eq, h_emp_zero n hn ω, smul_zero, norm_zero] at hge
        exact not_lt_of_ge hge hε
    change 0 = _
    rw [hemp, measureReal_empty]
  let L₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)))
  let X₁ : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ L₁ (Z k ω)
  have hi : iIndepFun Z μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1) (X := fun _ : ℕ ↦ (id : ℝ → ℝ))
      fun _ ↦ measurable_id
  have hCLT_raw := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (ι := Fin 1) (X := X₁) (Z := (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)))
    (P' := multivariateGaussian 0 (TauCeti.covMatrix (μ.map (X₁ 0))))
    (hi.comp (fun _ ↦ (L₁ : ℝ → EuclideanSpace ℝ (Fin 1))) fun _ ↦ L₁.continuous.measurable)
    (fun k ↦ (hident k).comp L₁.continuous.measurable)
    (hZ0_memLp.continuousLinearMap_comp L₁) HasLaw.id
  have hint_vec0 : ∫ ω', X₁ 0 ω' ∂μ = 0 := by
    rw [show X₁ 0 = fun ω' ↦ L₁ (Z 0 ω') from rfl, L₁.integral_comp_comm hZ0_int, hZ0_mean,
      map_zero]
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hCLT_eq :
      (fun (n : ℕ) ↦ (π₀ : EuclideanSpace ℝ (Fin 1) → ℝ) ∘ fun ω ↦ (√(n : ℝ))⁻¹ •
        (∑ k ∈ Finset.range n, X₁ k ω - (n : ℝ) • ∫ ω', X₁ 0 ω' ∂μ)) =
      fun (n : ℕ) ω ↦ √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (ω k) θ₀) := by
    ext n ω
    dsimp only [Function.comp_apply]
    rw [hint_vec0, smul_zero, sub_zero, map_smul, map_sum]
    have hterm : ∀ k, π₀ (X₁ k ω) = ψ (ω k) θ₀ := fun k ↦ by
      dsimp only [X₁, L₁]
      rw [ContinuousLinearMap.toSpanSingleton_apply]
      simp [π₀, Z, ψ, θ₀]
    simp_rw [hterm]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hrt : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      simp only [smul_eq_mul]
      have hinv : (√(n : ℝ))⁻¹ = √(n : ℝ) * (n : ℝ)⁻¹ := by
        calc (√(n : ℝ))⁻¹ = √(n : ℝ) / (√(n : ℝ) * √(n : ℝ)) := by field_simp [hrt]
          _ = √(n : ℝ) * (n : ℝ)⁻¹ := by rw [Real.mul_self_sqrt hn_pos.le, div_eq_mul_inv]
      rw [hinv, mul_assoc]
  have hCLT : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (ω k) θ₀))
      atTop (π₀ ∘ id) (fun _ ↦ μ) (multivariateGaussian 0 (TauCeti.covMatrix (μ.map (X₁ 0)))) :=
    hCLT_eq ▸ hCLT_raw.continuous_comp π₀.continuous
  refine ⟨μ, hμ, ψ, Dψ, env, θ₀, V, θ_hat, one_ne_zero, hψ_diff, hDψ_bound, henv_int, hψ0_int,
    hV_eq, hDψ_uslln, h_emp_zero, fun ε hε ↦ ?_⟩
  exact tendsto_bahadur_representation_of_c1_iid (R := 1) one_pos hindep hident
    (fun e θ _ ↦ hψ_diff e θ) (fun _ ↦ continuousOn_const)
    (fun θ _ ↦ ((measurable_const.add (measurable_id.pow_const 2)).mul measurable_const).sub
      measurable_id)
    hDψ_meas
    (by
      have heq : (fun ω ↦ ψ (Z 0 ω) θ₀) = fun ω ↦ -Z 0 ω := by ext ω; simp [ψ, θ₀, Z]
      rw [heq]; exact hZ0_int.neg)
    henv_int (fun e θ _ ↦ hDψ_bound e θ) hψ0_int hV_eq
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    hθ_cons hZ_approx hCLT hε

/-- **Sharpness of uniform derivative convergence**: on `Unit` with `μ = Measure.dirac ()`,
`Ψ = 0`, `θ₀ = 0`, `R = 1`, `r n = n + 1`, `θ_hat n () = (n + 1)⁻¹`, and
`Ψ_est n () θ = ((n + 1) * θ ^ 2) / (1 + ((n + 1) * θ) ^ 2)`, `θ_hat` is consistent and the
derivatives `DΨ_est n () θ` converge pointwise to `0` at every `θ ∈ closedBall 0 1`, yet the
equicontinuity event at `ε = 1 / 8` has measure `1` for every `n`. -/
theorem exists_not_hequicont_of_uniform_tendsto_pointwise_fderiv :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ)
      (r : ℕ → ℝ) (Ψ : ℝ → ℝ) (DΨ : ℝ → ℝ →L[ℝ] ℝ) (θ₀ R : ℝ)
      (Ψ_est : ℕ → Unit → ℝ → ℝ) (DΨ_est : ℕ → Unit → ℝ → ℝ →L[ℝ] ℝ)
      (θ_hat : ℕ → Unit → ℝ),
      0 < R ∧
      (∀ θ ∈ Metric.closedBall θ₀ R, HasFDerivAt Ψ (DΨ θ) θ) ∧
      (∀ n ω, ∀ θ ∈ Metric.closedBall θ₀ R, HasFDerivAt (Ψ_est n ω) (DΨ_est n ω θ) θ) ∧
      (∀ n, 0 < r n) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ μ.real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0)) ∧
      (∀ θ ∈ Metric.closedBall θ₀ R, ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ ↦ μ.real {ω | ε ≤ ‖DΨ_est n ω θ - DΨ θ‖}) atTop (𝓝 0)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ¬ Tendsto (fun n : ℕ ↦ μ.real
        {ω | ε * ((r n)⁻¹ + ‖θ_hat n ω - θ₀‖) ≤
          ‖(Ψ_est n ω (θ_hat n ω) - Ψ (θ_hat n ω)) - (Ψ_est n ω θ₀ - Ψ θ₀)‖})
        atTop (𝓝 0) := by
  let μ : Measure Unit := Measure.dirac ()
  have hμ : IsProbabilityMeasure μ := inferInstance
  let r : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let Ψ : ℝ → ℝ := fun _ ↦ 0
  let DΨ : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ 0
  let θ₀ : ℝ := 0
  let R : ℝ := 1
  let Ψ_est : ℕ → Unit → ℝ → ℝ := fun n _ θ ↦ (r n * θ ^ 2) / (1 + (r n * θ) ^ 2)
  let DΨ_est : ℕ → Unit → ℝ → ℝ →L[ℝ] ℝ :=
    fun n _ θ ↦ (2 * r n * θ / (1 + (r n * θ) ^ 2) ^ 2) • ContinuousLinearMap.id ℝ ℝ
  let θ_hat : ℕ → Unit → ℝ := fun n _ ↦ (r n)⁻¹
  have hΨ_diff : ∀ θ ∈ Metric.closedBall θ₀ R, HasFDerivAt Ψ (DΨ θ) θ := fun θ _ ↦
    hasFDerivAt_const (0 : ℝ) θ
  have hΨ_est_diff : ∀ n ω, ∀ θ ∈ Metric.closedBall θ₀ R,
      HasFDerivAt (Ψ_est n ω) (DΨ_est n ω θ) θ := fun n _ θ _ ↦ by
    have hnum : HasDerivAt (fun x : ℝ ↦ r n * x ^ 2) (2 * r n * θ) θ := by
      refine ((hasDerivAt_pow 2 θ).const_mul (r n)).congr_deriv ?_
      norm_num; ring
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + (r n * x) ^ 2) (2 * (r n) ^ 2 * θ) θ := by
      refine (((hasDerivAt_pow 2 (r n * θ)).comp θ
        ((hasDerivAt_id θ).const_mul (r n))).const_add 1).congr_deriv ?_
      norm_num; ring
    have hne : 1 + (r n * θ) ^ 2 ≠ 0 := by positivity
    refine (hnum.fun_div hden hne).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun x ↦ ?_)
    simp only [DΨ_est, ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    field_simp [hne]
    ring
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp [r]; positivity
  have hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ μ.real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0) := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hrn : ε⁻¹ < r n := lt_of_lt_of_le hN (by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      dsimp [r]; linarith)
    have hlt : ‖(r n)⁻¹ - 0‖ < ε := by
      rw [sub_zero, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos n).le)]
      exact inv_lt_of_inv_lt₀ hε hrn
    have hemp : {ω : Unit | ε ≤ ‖θ_hat n ω - θ₀‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hge ↦ by
        change ε ≤ ‖(r n)⁻¹ - 0‖ at hge
        exact not_lt_of_ge hge hlt
    change 0 = _
    rw [hemp, measureReal_empty]
  have hD_pt : ∀ θ ∈ Metric.closedBall θ₀ R, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ μ.real {ω | ε ≤ ‖DΨ_est n ω θ - DΨ θ‖}) atTop (𝓝 0) :=
    fun θ _ ε hε ↦ by
    by_cases hθ0 : θ = 0
    · have hemp : ∀ n : ℕ, {ω : Unit | ε ≤ ‖DΨ_est n ω θ - DΨ θ‖} = ∅ := fun n ↦
        Set.eq_empty_of_forall_notMem fun _ hge ↦ by
          simp only [DΨ_est, DΨ, hθ0, mul_zero, zero_div, zero_smul, sub_zero, norm_zero] at hge
          exact not_lt_of_ge hge hε
      simp_rw [hemp, measureReal_empty]
      exact tendsto_const_nhds
    · obtain ⟨N, hN⟩ := exists_nat_gt (ε * |θ|)⁻¹
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hpos_r : 0 < r n := hr_pos n
      have hθ_abs : 0 < |θ| := abs_pos.mpr hθ0
      have hrn : (ε * |θ|)⁻¹ < r n := lt_of_lt_of_le hN (by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        dsimp [r]; linarith)
      have hinv : (r n * |θ|)⁻¹ < ε := by
        have h1 : (r n)⁻¹ < ε * |θ| := inv_lt_of_inv_lt₀ (mul_pos hε hθ_abs) hrn
        rw [mul_inv]
        exact (div_lt_iff₀ hθ_abs).mpr h1
      have hden_ge : 2 * (r n * |θ|) ^ 2 ≤ (1 + (r n * θ) ^ 2) ^ 2 := by
        rw [mul_pow, sq_abs]
        nlinarith [sq_nonneg (r n * θ)]
      have hbound : ‖DΨ_est n () θ - DΨ θ‖ ≤ (r n * |θ|)⁻¹ := by
        simp only [DΨ_est, DΨ, sub_zero, norm_smul, ContinuousLinearMap.norm_id, mul_one,
          Real.norm_eq_abs]
        have hden_pos : 0 < (1 + (r n * θ) ^ 2) ^ 2 := by positivity
        calc |2 * r n * θ / (1 + (r n * θ) ^ 2) ^ 2|
            = (2 * r n * |θ|) / (1 + (r n * θ) ^ 2) ^ 2 := by
                rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_mul, abs_of_pos two_pos,
                  abs_of_pos hpos_r]
          _ ≤ (2 * r n * |θ|) / (2 * (r n * |θ|) ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
          _ = (r n * |θ|)⁻¹ := by
                field_simp [hpos_r.ne', hθ_abs.ne']
      have hemp : {ω : Unit | ε ≤ ‖DΨ_est n ω θ - DΨ θ‖} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hge ↦ by
          rcases ω with ⟨⟩
          exact not_lt_of_ge hge (hbound.trans_lt hinv)
      change 0 = _
      rw [hemp, measureReal_empty]
  refine ⟨μ, hμ, r, Ψ, DΨ, θ₀, R, Ψ_est, DΨ_est, θ_hat, one_pos, hΨ_diff, hΨ_est_diff, hr_pos,
    hθ_cons, hD_pt, 1 / 8, by positivity, fun ht ↦ ?_⟩
  have hev : ∀ n : ℕ, μ.real {ω | (1 / 8 : ℝ) * ((r n)⁻¹ + ‖θ_hat n ω - θ₀‖) ≤
      ‖(Ψ_est n ω (θ_hat n ω) - Ψ (θ_hat n ω)) - (Ψ_est n ω θ₀ - Ψ θ₀)‖} = 1 := fun n ↦ by
    have hpos_r : 0 < r n := hr_pos n
    have huniv : {ω : Unit | (1 / 8 : ℝ) * ((r n)⁻¹ + ‖θ_hat n ω - θ₀‖) ≤
        ‖(Ψ_est n ω (θ_hat n ω) - Ψ (θ_hat n ω)) - (Ψ_est n ω θ₀ - Ψ θ₀)‖} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω ↦ ?_
      rcases ω with ⟨⟩
      have h_lhs : (1 / 8 : ℝ) * ((r n)⁻¹ + ‖θ_hat n () - θ₀‖) = (1 / 4 : ℝ) * (r n)⁻¹ := by
        simp only [θ_hat, θ₀, sub_zero, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos_r)]
        ring
      have h_rhs : ‖(Ψ_est n () (θ_hat n ()) - Ψ (θ_hat n ())) -
          (Ψ_est n () θ₀ - Ψ θ₀)‖ = (1 / 2 : ℝ) * (r n)⁻¹ := by
        simp only [Ψ_est, Ψ, θ_hat, θ₀, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, zero_div]
        have hrr : r n * (r n)⁻¹ = 1 := mul_inv_cancel₀ hpos_r.ne'
        rw [hrr, one_pow, sq, ← mul_assoc, hrr, one_mul, Real.norm_of_nonneg (by positivity)]
        ring
      change (1 / 8 : ℝ) * ((r n)⁻¹ + ‖θ_hat n () - θ₀‖) ≤
        ‖(Ψ_est n () (θ_hat n ()) - Ψ (θ_hat n ())) - (Ψ_est n () θ₀ - Ψ θ₀)‖
      rw [h_lhs, h_rhs]
      nlinarith [inv_pos.mpr hpos_r]
    rw [huniv, probReal_univ]
  have ht1 : Tendsto (fun n : ℕ ↦ μ.real {ω | (1 / 8 : ℝ) * ((r n)⁻¹ + ‖θ_hat n ω - θ₀‖) ≤
      ‖(Ψ_est n ω (θ_hat n ω) - Ψ (θ_hat n ω)) - (Ψ_est n ω θ₀ - Ψ θ₀)‖}) atTop (𝓝 1) := by
    simp_rw [hev]
    exact tendsto_const_nhds
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique ht ht1
  norm_num at h01

/-- **Sharpness of compactness in the uniform SLLN**: on the noncompact domain `Θ = Set.Ici (2 : ℝ)`
under the standard Gaussian i.i.d. law `μ = Measure.infinitePi (fun _ ↦ gaussianReal 0 1)` with
`Z k ω = ω k`, `g e p = Real.cos (p * e)`, and `env _ = 1`, all integrability, measurability,
continuity, and pointwise SLLN hypotheses hold, yet `∫ ω, cos (p * ω 0) ∂μ < 1 / 4` on `Θ`
while Dirichlet/pigeonhole alignment produces `p ∈ Θ` with empirical average `≥ 1 / 2` for
every `ω` and `n ≥ 1`, so uniform convergence fails both in probability and almost surely. -/
theorem exists_pointwise_slln_not_uniform_noncompact :
    ∃ (μ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure μ)
      (Θ : Set ℝ) (Z : ℕ → (ℕ → ℝ) → ℝ) (g : ℝ → ℝ → ℝ) (env : ℝ → ℝ),
      ¬ IsCompact Θ ∧
      (Pairwise fun i j ↦ Z i ⟂ᵢ[μ] Z j) ∧
      (∀ k, IdentDistrib (Z k) (Z 0) μ μ) ∧
      (∀ e, ContinuousOn (g e) Θ) ∧
      (∀ p ∈ Θ, Measurable (fun e ↦ g e p)) ∧
      Measurable env ∧
      Integrable (fun ω ↦ env (Z 0 ω)) μ ∧
      (∀ e, ∀ p ∈ Θ, ‖g e p‖ ≤ env e) ∧
      (∀ p ∈ Θ, ∀ᵐ ω ∂μ,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p)
          atTop (𝓝 (∫ ω', g (Z 0 ω') p ∂μ))) ∧
      (∃ ε : ℝ, 0 < ε ∧ ¬ Tendsto (fun n : ℕ ↦ μ.real {ω | ∃ p ∈ Θ,
        ε ≤ ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p - ∫ ω', g (Z 0 ω') p ∂μ‖})
        atTop (𝓝 0)) ∧
      ¬ (∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ Θ,
        ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p - ∫ ω', g (Z 0 ω') p ∂μ‖ < ε) := by
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  have hμ : IsProbabilityMeasure μ := inferInstance
  let Θ : Set ℝ := Set.Ici (2 : ℝ)
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  let g : ℝ → ℝ → ℝ := fun e p ↦ Real.cos (p * e)
  let env : ℝ → ℝ := fun _ ↦ 1
  have hnot_comp : ¬ IsCompact Θ := fun hcomp ↦ by
    obtain ⟨C, hC⟩ := hcomp.isBounded.exists_norm_le
    have hmem : max 2 (|C| + 1) ∈ Θ := le_max_left _ _
    have hle := hC (max 2 (|C| + 1)) hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
    linarith [le_max_right 2 (|C| + 1), le_abs_self C]
  have hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[μ] Z j := fun i j hij ↦
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1) (X := fun _ : ℕ ↦ (id : ℝ → ℝ))
      fun _ ↦ measurable_id).indepFun hij
  have hident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  have hg_cont : ∀ e, ContinuousOn (g e) Θ := fun e ↦
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn
  have hg_meas : ∀ p ∈ Θ, Measurable (fun e ↦ g e p) := fun p _ ↦
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
  have henv_meas : Measurable env := measurable_const
  have henv_int : Integrable (fun ω ↦ env (Z 0 ω)) μ := integrable_const 1
  have hg_bound : ∀ e, ∀ p ∈ Θ, ‖g e p‖ ≤ env e := fun e p _ ↦ by
    simpa only [g, env, Real.norm_eq_abs] using Real.abs_cos_le_one (p * e)
  have hslln_pt : ∀ p ∈ Θ, ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p)
        atTop (𝓝 (∫ ω', g (Z 0 ω') p ∂μ)) := fun p hp ↦ by
    have hgm : AEStronglyMeasurable (fun ω ↦ g (Z 0 ω) p) μ :=
      ((hg_meas p hp).comp_aemeasurable (hident 0).aemeasurable_snd).aestronglyMeasurable
    have hint : Integrable (fun ω ↦ g (Z 0 ω) p) μ :=
      henv_int.mono' hgm (Eventually.of_forall fun ω ↦ hg_bound (Z 0 ω) p hp)
    exact ProbabilityTheory.strong_law_ae (fun k ω ↦ g (Z k ω) p) hint
      (fun i j hij ↦ (hindep hij).comp (hg_meas p hp) (hg_meas p hp))
      (fun k ↦ (hident k).comp (hg_meas p hp))
  have hmap0 : μ.map (Z 0) = gaussianReal 0 1 := Measure.infinitePi_map_eval _ 0
  have h_pop_eval : ∀ p : ℝ, ∫ ω', g (Z 0 ω') p ∂μ = Real.exp (-p ^ 2 / 2) := fun p ↦ by
    have hint_c : Integrable (fun x : ℝ ↦ Complex.exp ((p * x : ℝ) * Complex.I))
        (gaussianReal 0 1) := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun x ↦ ?_)
      · exact ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const)).aestronglyMeasurable)
      · rw [Complex.norm_exp_ofReal_mul_I]
    have hre_int : (∫ x : ℝ, Complex.exp ((p * x : ℝ) * Complex.I) ∂gaussianReal 0 1).re =
        ∫ x : ℝ, Real.cos (p * x) ∂gaussianReal 0 1 := by
      rw [← RCLike.re_eq_complex_re, ← integral_re hint_c]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re]
    have hcf : (charFun (gaussianReal 0 1) p).re = Real.exp (-p ^ 2 / 2) := by
      rw [charFun_gaussianReal, Complex.ofReal_zero]
      have harg : ((p : ℂ) * (0 : ℂ) * Complex.I - ((1 : NNReal) : ℂ) * (p : ℂ) ^ 2 / 2) =
          ((-p ^ 2 / 2 : ℝ) : ℂ) := by
        simp only [NNReal.coe_one]; push_cast; ring
      rw [harg, Complex.exp_ofReal_re]
    have hcf' :
        (charFun (gaussianReal 0 1) p).re = ∫ x : ℝ, Real.cos (p * x) ∂gaussianReal 0 1 := by
      rw [charFun_apply_real]
      convert hre_int using 3 with x
      push_cast; ring
    have hmeas_g : Measurable (fun x : ℝ ↦ Real.cos (p * x)) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
    have h_int_eq : (∫ ω', g (Z 0 ω') p ∂μ) = ∫ x : ℝ, Real.cos (p * x) ∂(μ.map (Z 0)) :=
      (integral_map (φ := Z 0) (f := fun x ↦ Real.cos (p * x))
        (measurable_pi_apply 0).aemeasurable hmeas_g.aestronglyMeasurable).symm
    rw [h_int_eq, hmap0, ← hcf', hcf]
  have hexp_lt : ∀ p ∈ Θ, Real.exp (-p ^ 2 / 2) < 1 / 4 := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := hp
    have hpow : -p ^ 2 / 2 ≤ -2 := by nlinarith
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      simpa only [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero)
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
      rw [hsq]
      nlinarith
    have hexp_neg2 : Real.exp (-2) < 1 / 4 := by
      rw [Real.exp_neg, one_div]
      exact inv_lt_inv₀ (by positivity) (by positivity) |>.mpr hexp2
    exact (Real.exp_le_exp.mpr hpow).trans_lt hexp_neg2
  have hpigeon : ∀ n ≥ (1 : ℕ), ∀ ω : ℕ → ℝ, ∃ p ∈ Θ,
      (1 / 4 : ℝ) ≤ ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p -
        ∫ ω', g (Z 0 ω') p ∂μ‖ := fun n hn ω ↦ by
    let Φ : ℕ → (Fin n → Fin 6) := fun k j ↦
      ⟨Nat.floor (6 * Int.fract ((k : ℝ) * ω j.1)), by
        rw [Nat.floor_lt (by have := Int.fract_nonneg ((k : ℝ) * ω j.1); positivity)]
        have := Int.fract_lt_one ((k : ℝ) * ω j.1)
        norm_num
        linarith⟩
    let s : Finset ℕ := Finset.range (6 ^ n + 1)
    let t : Finset (Fin n → Fin 6) := Finset.univ
    have hcard : t.card < s.card := by
      simp [s, t, Finset.card_range, Fintype.card_fin]
    obtain ⟨a, _, b, _, hab, hΦ⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
    have hpair : ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ Φ k₁ = Φ k₂ := by
      rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
      · exact ⟨a, b, hlt, hΦ⟩
      · exact ⟨b, a, hlt, hΦ.symm⟩
    obtain ⟨k₁, k₂, hk_lt, hk_eq⟩ := hpair
    let p : ℝ := 2 * Real.pi * ((k₂ : ℝ) - (k₁ : ℝ))
    have hk_diff : (1 : ℝ) ≤ (k₂ : ℝ) - (k₁ : ℝ) := by
      have : k₁ + 1 ≤ k₂ := hk_lt
      have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast this
      linarith
    have hpΘ : p ∈ Θ := by
      change (2 : ℝ) ≤ p
      have := Real.two_le_pi
      nlinarith
    have hcos_ge : ∀ j ∈ Finset.range n, (1 / 2 : ℝ) ≤ Real.cos (p * ω j) := fun j hj ↦ by
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hfloor_eq : Nat.floor (6 * Int.fract ((k₁ : ℝ) * ω j)) =
          Nat.floor (6 * Int.fract ((k₂ : ℝ) * ω j)) := by
        simpa only [Φ, Fin.ext_iff] using congrFun hk_eq ⟨j, hj_lt⟩
      let m : ℕ := Nat.floor (6 * Int.fract ((k₁ : ℝ) * ω j))
      have hm1_le : (m : ℝ) ≤ 6 * Int.fract ((k₁ : ℝ) * ω j) :=
        Nat.floor_le (by have := Int.fract_nonneg ((k₁ : ℝ) * ω j); positivity)
      have hm1_lt : 6 * Int.fract ((k₁ : ℝ) * ω j) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm2_le : (m : ℝ) ≤ 6 * Int.fract ((k₂ : ℝ) * ω j) := by
        dsimp [m]
        rw [hfloor_eq]
        exact Nat.floor_le (by have := Int.fract_nonneg ((k₂ : ℝ) * ω j); positivity)
      have hm2_lt : 6 * Int.fract ((k₂ : ℝ) * ω j) < (m : ℝ) + 1 := by
        dsimp [m]
        rw [hfloor_eq]
        exact Nat.lt_floor_add_one _
      let d : ℝ := Int.fract ((k₂ : ℝ) * ω j) - Int.fract ((k₁ : ℝ) * ω j)
      have hd_abs : |d| < 1 / 6 := by
        rw [abs_lt]
        constructor <;> dsimp [d] <;> linarith
      have harg : p * ω j = 2 * Real.pi * d +
          ((⌊(k₂ : ℝ) * ω j⌋ - ⌊(k₁ : ℝ) * ω j⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
        have h1 := Int.floor_add_fract ((k₁ : ℝ) * ω j)
        have h2 := Int.floor_add_fract ((k₂ : ℝ) * ω j)
        have hdiff : (k₂ : ℝ) * ω j - (k₁ : ℝ) * ω j =
            ((⌊(k₂ : ℝ) * ω j⌋ : ℝ) - (⌊(k₁ : ℝ) * ω j⌋ : ℝ)) + d := by
          dsimp [d]; linarith
        calc p * ω j = 2 * Real.pi * ((k₂ : ℝ) * ω j - (k₁ : ℝ) * ω j) := by
              dsimp [p]; ring
          _ = 2 * Real.pi * (((⌊(k₂ : ℝ) * ω j⌋ : ℝ) - (⌊(k₁ : ℝ) * ω j⌋ : ℝ)) + d) := by
              rw [hdiff]
          _ = 2 * Real.pi * d +
              ((⌊(k₂ : ℝ) * ω j⌋ - ⌊(k₁ : ℝ) * ω j⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
              push_cast; ring
      have hcos_eq : Real.cos (p * ω j) = Real.cos |2 * Real.pi * d| := by
        rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_abs]
      have hle_pi3 : |2 * Real.pi * d| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        nlinarith [Real.pi_pos]
      have hpi3_le_pi : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
      have hanti := Real.antitoneOn_cos
        ⟨abs_nonneg _, hle_pi3.trans hpi3_le_pi⟩
        ⟨by positivity, hpi3_le_pi⟩ hle_pi3
      simpa only [← hcos_eq, Real.cos_pi_div_three] using hanti
    have havg_ge : (1 / 2 : ℝ) ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.cos (p * ω j) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsum : (n : ℝ) * (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.range n, Real.cos (p * ω j) := by
        calc (n : ℝ) * (1 / 2 : ℝ)
            = ∑ _j ∈ Finset.range n, (1 / 2 : ℝ) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.range n, Real.cos (p * ω j) := Finset.sum_le_sum hcos_ge
      calc (1 / 2 : ℝ) = (n : ℝ)⁻¹ * ((n : ℝ) * (1 / 2 : ℝ)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
        _ ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.cos (p * ω j) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    have hpop_lt : ∫ ω', g (Z 0 ω') p ∂μ < 1 / 4 := by
      rw [h_pop_eval]
      exact hexp_lt p hpΘ
    refine ⟨p, hpΘ, ?_⟩
    rw [Real.norm_eq_abs]
    have hdiff : (1 / 4 : ℝ) ≤ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p -
        ∫ ω', g (Z 0 ω') p ∂μ := by
      simp only [g, Z, smul_eq_mul]
      linarith
    exact hdiff.trans (le_abs_self _)
  refine ⟨μ, hμ, Θ, Z, g, env, hnot_comp, hindep, hident, hg_cont, hg_meas, henv_meas,
    henv_int, hg_bound, hslln_pt, ⟨1 / 4, by positivity, fun ht ↦ ?_⟩, fun hae ↦ ?_⟩
  · have ht1 : Tendsto (fun n : ℕ ↦ μ.real {ω | ∃ p ∈ Θ, (1 / 4 : ℝ) ≤
        ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p - ∫ ω', g (Z 0 ω') p ∂μ‖})
        atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have huniv : {ω : ℕ → ℝ | ∃ p ∈ Θ, (1 / 4 : ℝ) ≤
          ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p - ∫ ω', g (Z 0 ω') p ∂μ‖} =
          Set.univ := Set.eq_univ_of_forall (hpigeon n hn)
      change 1 = _
      rw [huniv, probReal_univ]
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique ht ht1
    norm_num at h01
  · obtain ⟨ω, hω⟩ := hae.exists
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω (1 / 4) (by positivity))
    obtain ⟨p, hpΘ, hp_ge⟩ := hpigeon (max N 1) (le_max_right N 1) ω
    have hp_lt := hN (max N 1) (le_max_left N 1) p hpΘ
    exact not_lt_of_ge hp_ge hp_lt

end WitnessesAndSharpness

end ProbabilityTheory

end
