module

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.Statistics.GaussianProcess.SequentialKriging.Kernel
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Probability.FunctionalLimit.PathConvergence
import PaperLib.Statistics.GaussianProcess.SequentialKriging.RankOneUpdate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Moments.Covariance

/-!
# Banach-Space Martingale Convergence, Gaussian Path Integrability, and Kriging Regularity

This module develops Banach-space martingale convergence, continuous-path Gaussian process
integrability and regularity, and continuity and strict positivity of sequential kriging moments:

1. **Separable Banach-space Lévy upward martingale convergence**:
   `MeasureTheory.Integrable.tendsto_ae_condExp_of_secondCountable` and
   `MeasureTheory.tendsto_ae_condExp_of_secondCountable`.
2. **Continuous-path Gaussian processes, Fernique moments, and continuity of mean/covariance**:
   `ProbabilityTheory.continuousPathGP` in `C(X, ℝ)` for compact pseudometric `X`,
   `ProbabilityTheory.hasGaussianLaw_continuousPathGP`,
   `ProbabilityTheory.memLp_continuousPathGP`, `ProbabilityTheory.memLp_two_continuousPathGP`,
   `ProbabilityTheory.integrable_continuousPathGP`, and automatic continuity
   `ProbabilityTheory.continuous_mean_of_isMeanCovGaussianProcess` and
   `ProbabilityTheory.continuous_cov_of_isMeanCovGaussianProcess` on arbitrary pseudometric spaces
   under almost-surely continuous sample paths.
3. **Continuity and strict positivity of sequential kriging**:
   `ProbabilityTheory.continuous_gpKrigingMean`, `ProbabilityTheory.continuous_gpKrigingCov`,
   `ProbabilityTheory.gpKrigingCov_pos_of_strictPosDef`, and
   `ProbabilityTheory.gpKrigingStd_pos_of_strictPosDef`.

## Main declarations

* `MeasureTheory.Integrable.tendsto_ae_condExp_of_secondCountable`,
  `MeasureTheory.tendsto_ae_condExp_of_secondCountable`.
* `ProbabilityTheory.continuousPathGP`, `ProbabilityTheory.continuousPathGP_def`,
  `ProbabilityTheory.continuousPathGP_apply`, `ProbabilityTheory.hasGaussianLaw_continuousPathGP`,
  `ProbabilityTheory.memLp_continuousPathGP`, `ProbabilityTheory.memLp_two_continuousPathGP`,
  `ProbabilityTheory.integrable_continuousPathGP`.
* `ProbabilityTheory.continuous_mean_of_isMeanCovGaussianProcess`,
  `ProbabilityTheory.continuous_cov_of_isMeanCovGaussianProcess`.
* `ProbabilityTheory.continuous_gpKrigingMean`, `ProbabilityTheory.continuous_gpKrigingCov`,
  `ProbabilityTheory.gpKrigingCov_pos_of_strictPosDef`,
  `ProbabilityTheory.gpKrigingStd_pos_of_strictPosDef`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Separable Banach-space Lévy upward martingale convergence -/

namespace MeasureTheory

section BanachLevyUpward

variable {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]

/-- **Banach-space L¹ martingale convergence theorem (Lévy upward, integrable case)**: if
`g : Ω → E` is integrable and strongly measurable with respect to `⨆ n, ℱ n` for a filtration
`ℱ` and a separable Banach space `E`, then `μ[g | ℱ n]` converges `μ`-almost everywhere to `g`. -/
theorem Integrable.tendsto_ae_condExp_of_secondCountable [IsFiniteMeasure μ] [CompleteSpace E]
    {g : Ω → E} (hg : Integrable g μ) (hgmeas : StronglyMeasurable[⨆ n, ℱ n] g) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (μ[g | ℱ n]) ω) atTop (𝓝 (g ω)) := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense E
  have htend_e : ∀ e ∈ s, ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ (μ[fun ω' ↦ ‖g ω' - e‖ | ℱ n]) ω) atTop (𝓝 ‖g ω - e‖) := by
    intro e _
    have hint : Integrable (fun ω' ↦ ‖g ω' - e‖) μ := (hg.sub (integrable_const e)).norm
    have hsm : StronglyMeasurable[⨆ n, ℱ n] (fun ω' ↦ ‖g ω' - e‖) :=
      (hgmeas.sub stronglyMeasurable_const).norm
    exact hint.tendsto_ae_condExp hsm
  have hbound : ∀ e ∈ s, ∀ n : ℕ, ∀ᵐ ω ∂μ,
      ‖(μ[g | ℱ n]) ω - e‖ ≤ (μ[fun ω' ↦ ‖g ω' - e‖ | ℱ n]) ω := by
    intro e _ n
    have hsub := condExp_sub hg (integrable_const e) (ℱ n)
    have hconst : μ[fun _ : Ω ↦ e | ℱ n] = fun _ ↦ e := condExp_const (ℱ.le n) e
    have hnorm := norm_condExp_le (μ := μ) (m := ℱ n) (fun ω' ↦ g ω' - e)
    filter_upwards [hsub, hnorm] with ω hω₁ hω₂
    change ‖(μ[g - fun _ ↦ e | ℱ n]) ω‖ ≤ _ at hω₂
    rw [hω₁] at hω₂
    simpa [hconst] using hω₂
  have hae_tend : ∀ᵐ ω ∂μ, ∀ e ∈ s,
      Tendsto (fun n ↦ (μ[fun ω' ↦ ‖g ω' - e‖ | ℱ n]) ω) atTop (𝓝 ‖g ω - e‖) :=
    (ae_ball_iff hs_count).mpr htend_e
  have hae_bound : ∀ᵐ ω ∂μ, ∀ e ∈ s, ∀ n : ℕ,
      ‖(μ[g | ℱ n]) ω - e‖ ≤ (μ[fun ω' ↦ ‖g ω' - e‖ | ℱ n]) ω :=
    (ae_ball_iff hs_count).mpr fun e he ↦ ae_all_iff.mpr (hbound e he)
  filter_upwards [hae_tend, hae_bound] with ω hω_tend hω_bound
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨e, he_mem, he_dist⟩ :=
    Metric.mem_closure_iff.mp (hs_dense (g ω)) (ε / 3) (by positivity)
  rw [dist_comm, dist_eq_norm, norm_sub_rev] at he_dist
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hω_tend e he_mem) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hω_bound e he_mem n
  have h2 := (abs_lt.mp (by simpa [Real.dist_eq] using hN n hn)).2
  rw [dist_eq_norm]
  calc
    ‖(μ[g | ℱ n]) ω - g ω‖
      ≤ ‖(μ[g | ℱ n]) ω - e‖ + ‖e - g ω‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (μ[fun ω' ↦ ‖g ω' - e‖ | ℱ n]) ω + ‖g ω - e‖ := by
        rw [norm_sub_rev e (g ω)]
        exact add_le_add h1 le_rfl
    _ < (‖g ω - e‖ + ε / 3) + ‖g ω - e‖ := by linarith
    _ < ε := by linarith

/-- **Separable Banach-space Lévy upward theorem**: for any filtration `ℱ : Filtration ℕ m0`,
finite measure `μ`, separable Banach space `E`, and map `g : Ω → E`, `μ[g | ℱ n]` converges
`μ`-almost everywhere to `μ[g | ⨆ n, ℱ n]`. -/
theorem tendsto_ae_condExp_of_secondCountable [IsFiniteMeasure μ] [CompleteSpace E] (g : Ω → E) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (μ[g | ℱ n]) ω) atTop (𝓝 ((μ[g | ⨆ n, ℱ n]) ω)) := by
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (μ[μ[g | ⨆ n, ℱ n] | ℱ n]) ω)
      atTop (𝓝 ((μ[g | ⨆ n, ℱ n]) ω)) :=
    integrable_condExp.tendsto_ae_condExp_of_secondCountable stronglyMeasurable_condExp
  have heq : ∀ n, ∀ᵐ ω ∂μ, (μ[μ[g | ⨆ n, ℱ n] | ℱ n]) ω = (μ[g | ℱ n]) ω := fun n ↦
    condExp_condExp_of_le (le_iSup _ n) (iSup_le fun n ↦ ℱ.le n)
  rw [← ae_all_iff] at heq
  filter_upwards [heq, ht] with ω hxeq hxt
  exact hxt.congr hxeq

end BanachLevyUpward

end MeasureTheory

/-! ### 2. Continuous-path Gaussian processes, Fernique moments, and continuity -/

namespace ProbabilityTheory

section ContinuousPathGP

/-- Path-space map `Ω → C(X, ℝ)` induced by a pathwise-continuous stochastic process
`f : X → Ω → ℝ`. -/
def continuousPathGP {X Ω : Type*} [TopologicalSpace X] (f : X → Ω → ℝ)
    (hcont : ∀ ω, Continuous (f · ω)) (ω : Ω) : C(X, ℝ) :=
  ⟨fun x ↦ f x ω, hcont ω⟩

/-- Definitional expansion of `ProbabilityTheory.continuousPathGP`. -/
theorem continuousPathGP_def {X Ω : Type*} [TopologicalSpace X] (f : X → Ω → ℝ)
    (hcont : ∀ ω, Continuous (f · ω)) (ω : Ω) :
    continuousPathGP f hcont ω = ⟨fun x ↦ f x ω, hcont ω⟩ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.continuousPathGP`. -/
@[simp, grind =]
theorem continuousPathGP_apply {X Ω : Type*} [TopologicalSpace X] (f : X → Ω → ℝ)
    (hcont : ∀ ω, Continuous (f · ω)) (ω : Ω) (x : X) :
    continuousPathGP f hcont ω x = f x ω := by rfl

private lemma hasGaussianLaw_of_tendsto_real {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hY : ∀ n, HasGaussianLaw (Y n) P)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Z ω))) :
    HasGaussianLaw Z P := by
  have : IsProbabilityMeasure P := (hY 0).isProbabilityMeasure
  have hZ_meas : AEMeasurable Z P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hY n).aemeasurable) htend
  let m : ℕ → ℝ := fun n ↦ P[Y n]
  let v : ℕ → ℝ≥0 := fun n ↦ Var[Y n; P].toNNReal
  have hcf_Y (n : ℕ) (t : ℝ) :
      charFun (P.map (Y n)) t =
        Complex.exp ((t * m n : ℝ) * Complex.I - (v n : ℝ) * (t : ℂ) ^ 2 / 2) := by
    rw [(hY n).map_eq_gaussianReal, charFun_gaussianReal]
    simp [m, v]
  have hcf_tend (t : ℝ) :
      Tendsto (fun n ↦ charFun (P.map (Y n)) t) atTop (𝓝 (charFun (P.map Z) t)) := by
    have h1 (n : ℕ) :
        charFun (P.map (Y n)) t = ∫ ω, Complex.exp ((t * Y n ω : ℝ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map (hY n).aemeasurable (by fun_prop)]
      simp [Complex.ofReal_mul]
    have h2 : charFun (P.map Z) t = ∫ ω, Complex.exp ((t * Z ω : ℝ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map hZ_meas (by fun_prop)]
      simp [Complex.ofReal_mul]
    simp_rw [h1, h2]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ ?_)
      (integrable_const 1) (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_) ?_
    · exact ((Continuous.measurable (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((t * x : ℝ) * Complex.I))).comp_aemeasurable
        (hY n).aemeasurable).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [htend] with ω hω
      exact ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((t * x : ℝ) * Complex.I)).continuousAt.tendsto.comp hω)
  have hcf0 : charFun (P.map Z) 0 = 1 := by simp [charFun_zero]
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (continuous_charFun (μ := P.map Z)).continuousAt (1 / 2)
      (by norm_num)
  let t₀ : ℝ := δ / 2
  have ht₀_pos : 0 < t₀ := half_pos hδ_pos
  have ht₀_half : 1 / 2 < ‖charFun (P.map Z) t₀‖ := by
    have hdist : dist t₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      dsimp [t₀]
      linarith
    have hlt : ‖charFun (P.map Z) t₀ - 1‖ < 1 / 2 := by
      simpa [hcf0, dist_eq_norm] using hδ hdist
    have hrev := norm_sub_norm_le 1 (charFun (P.map Z) t₀)
    rw [norm_one, norm_sub_rev] at hrev
    linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((hcf_tend t₀).norm.eventually (Ioi_mem_nhds ht₀_half))
  let hre_form (a b c : ℝ) :
      (((a : ℂ) * Complex.I - (b : ℂ) * (c : ℂ) ^ 2 / 2)).re = -(b * c ^ 2 / 2) := by
    simp [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re, sq]
  let him_form (a b c : ℝ) :
      (((a : ℂ) * Complex.I - (b : ℂ) * (c : ℂ) ^ 2 / 2)).im = a := by
    simp [Complex.sub_im, Complex.mul_im, Complex.div_ofNat_im, sq]
  let V : ℝ := max (2 * Real.log 2 / t₀ ^ 2)
    (∑ n ∈ Finset.range N₁, (v n : ℝ))
  have hv_le (n : ℕ) : (v n : ℝ) ≤ V := by
    by_cases hn : n < N₁
    · exact le_trans (Finset.single_le_sum (fun k _ ↦ (v k).2) (Finset.mem_range.mpr hn))
        (le_max_right _ _)
    · have hgt := hN₁ n (not_lt.mp hn)
      rw [hcf_Y, Complex.norm_exp, hre_form (t₀ * m n) (v n) t₀] at hgt
      have hlog : Real.log (1 / 2) ≤ -(v n : ℝ) * t₀ ^ 2 / 2 := by
        have hgt' : 1 / 2 < Real.exp (-((v n : ℝ) * t₀ ^ 2 / 2)) := hgt
        have hle := Real.log_le_log (by norm_num) hgt'.le
        rw [Real.log_exp] at hle
        linarith
      rw [one_div, Real.log_inv] at hlog
      have ht₀_sq : 0 < t₀ ^ 2 := sq_pos_of_pos ht₀_pos
      have hv_bound : (v n : ℝ) ≤ 2 * Real.log 2 / t₀ ^ 2 := by
        rw [le_div_iff₀ ht₀_sq]
        linarith
      exact hv_bound.trans (le_max_left _ _)
  let Z' := hZ_meas.mk Z
  have hZ'_meas : Measurable Z' := hZ_meas.measurable_mk
  have hZ'_ae : Z =ᵐ[P] Z' := hZ_meas.ae_eq_mk
  have htend_tail : Tendsto (fun k : ℕ ↦ P {ω | (k : ℝ) < |Z' ω|}) atTop (𝓝 0) := by
    have hinter : (⋂ k : ℕ, {ω | (k : ℝ) < |Z' ω|}) = ∅ := by
      ext ω
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact exists_nat_ge |Z' ω|
    have hlim := tendsto_measure_iInter_atTop
      (fun k ↦ (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp hZ'_meas)).nullMeasurableSet)
      (fun k l hkl ω hω ↦ lt_of_le_of_lt (Nat.cast_le.mpr hkl) (by simpa using hω))
      ⟨0, measure_ne_top P _⟩
    have hlim' : Tendsto (fun k : ℕ ↦ P {ω | (k : ℝ) < |Z' ω|}) atTop
        (𝓝 (P (⋂ n : ℕ, {ω | (n : ℝ) < |Z' ω|}))) := hlim
    rwa [hinter, measure_empty] at hlim'
  obtain ⟨R, hR⟩ := eventually_atTop.1
    (htend_tail.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 8)))
  have hR_Z : P {ω | (R : ℝ) < |Z ω|} < 1 / 8 := by
    have heq : P {ω | (R : ℝ) < |Z ω|} = P {ω | (R : ℝ) < |Z' ω|} := by
      refine measure_congr ?_
      filter_upwards [hZ'_ae] with ω hω
      simp [hω]
    rw [heq]
    exact hR R le_rfl
  have htend_in_meas : TendstoInMeasure P Y atTop Z :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hY n).aemeasurable.aestronglyMeasurable) htend
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    ((htend_in_meas (1 : ℝ≥0∞) one_pos).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 8)))
  let M : ℝ := max (2 * Real.pi * ((R : ℝ) + 1))
    (∑ n ∈ Finset.range N₂, |m n|)
  have hm_le (n : ℕ) : |m n| ≤ M := by
    by_cases hn : n < N₂
    · exact le_trans (Finset.single_le_sum (fun k _ ↦ abs_nonneg (m k))
        (Finset.mem_range.mpr hn)) (le_max_right _ _)
    · have hn_ge : N₂ ≤ n := not_lt.mp hn
      let Y' := (hY n).aemeasurable.mk (Y n)
      have hY'_meas : Measurable Y' := (hY n).aemeasurable.measurable_mk
      have hY'_ae : Y n =ᵐ[P] Y' := (hY n).aemeasurable.ae_eq_mk
      let S : Set Ω := {ω | (R : ℝ) + 1 < |Y' ω|}
      have hS_meas : MeasurableSet S :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp hY'_meas)
      have hS_lt : P S < 1 / 4 := by
        have hS_eq : P S = P {ω | (R : ℝ) + 1 < |Y n ω|} := by
          refine measure_congr ?_
          filter_upwards [hY'_ae] with ω hω
          simp [S, hω]
        rw [hS_eq]
        have hsub : {ω | (R : ℝ) + 1 < |Y n ω|} ⊆
            {ω | (R : ℝ) < |Z ω|} ∪ {ω | (1 : ℝ≥0∞) ≤ edist (Y n ω) (Z ω)} := by
          intro ω hω
          rw [mem_ofPred_eq] at hω
          by_cases hz : (R : ℝ) < |Z ω|
          · exact Or.inl hz
          · right
            rw [mem_ofPred_eq, edist_dist]
            have h1 := abs_sub_abs_le_abs_sub (Y n ω) (Z ω)
            have hdist : 1 ≤ dist (Y n ω) (Z ω) := by
              rw [Real.dist_eq]
              linarith [not_lt.mp hz]
            simpa using ENNReal.ofReal_le_ofReal hdist
        have hlt18 : P {ω | (1 : ℝ≥0∞) ≤ edist (Y n ω) (Z ω)} < 1 / 8 := hN₂ n hn_ge
        have h14 : (1 / 8 : ℝ≥0∞) + 1 / 8 = 1 / 4 := by
          rw [show (1 / 8 : ℝ≥0∞) = ((1 / 8 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_add,
            show (1 / 8 : ℝ≥0) + 1 / 8 = 1 / 4 by norm_num]
          norm_num
        calc
          P {ω | (R : ℝ) + 1 < |Y n ω|}
            ≤ P ({ω | (R : ℝ) < |Z ω|} ∪ {ω | (1 : ℝ≥0∞) ≤ edist (Y n ω) (Z ω)}) :=
              measure_mono hsub
          _ ≤ P {ω | (R : ℝ) < |Z ω|} + P {ω | (1 : ℝ≥0∞) ≤ edist (Y n ω) (Z ω)} :=
              measure_union_le _ _
          _ < 1 / 8 + 1 / 8 := ENNReal.add_lt_add hR_Z hlt18
          _ = 1 / 4 := h14
      have hre_pos (t : ℝ) (ht : |t| ≤ 1 / (4 * ((R : ℝ) + 1))) :
          0 < (charFun (P.map (Y n)) t).re := by
        have hint_cos : Integrable (fun ω ↦ Real.cos (t * Y' ω)) P :=
          Integrable.of_bound ((Continuous.measurable (by fun_prop :
            Continuous (Real.cos))).comp_aemeasurable
            (hY'_meas.const_mul t).aemeasurable).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun ω ↦ by simpa using Real.abs_cos_le_one _)
        have hcf_re : (charFun (P.map (Y n)) t).re = ∫ ω, Real.cos (t * Y' ω) ∂P := by
          rw [charFun_apply_real, integral_map (hY n).aemeasurable (by fun_prop)]
          simp_rw [← Complex.ofReal_mul]
          have hcongr : ∫ ω, Complex.exp ((t * Y n ω : ℝ) * Complex.I) ∂P =
              ∫ ω, Complex.exp ((t * Y' ω : ℝ) * Complex.I) ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [hY'_ae] with ω hω
            rw [hω]
          rw [hcongr]
          have him : (fun ω ↦ Complex.exp ((t * Y' ω : ℝ) * Complex.I)) =
              fun ω ↦ ((Real.cos (t * Y' ω) : ℝ) : ℂ) +
                ((Real.sin (t * Y' ω) : ℝ) : ℂ) * Complex.I := by
            ext ω
            rw [Complex.ofReal_mul, Complex.exp_mul_I]
            norm_cast
          have hint_sin : Integrable (fun ω ↦ Real.sin (t * Y' ω)) P :=
            Integrable.of_bound ((Continuous.measurable (by fun_prop :
              Continuous (Real.sin))).comp_aemeasurable
              (hY'_meas.const_mul t).aemeasurable).aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun ω ↦ by simpa using Real.abs_sin_le_one _)
          have hint_add : ∫ ω, Complex.exp ((t * Y' ω : ℝ) * Complex.I) ∂P =
              ∫ ω, ((Real.cos (t * Y' ω) : ℝ) : ℂ) ∂P +
                ∫ ω, ((Real.sin (t * Y' ω) : ℝ) : ℂ) * Complex.I ∂P := by
            rw [him]
            exact integral_add hint_cos.ofReal (hint_sin.ofReal.mul_const Complex.I)
          rw [hint_add, integral_complex_ofReal, integral_mul_const, integral_complex_ofReal]
          simp
        rw [hcf_re, ← integral_add_compl hS_meas hint_cos]
        have h1 : -(P.real S) ≤ ∫ ω in S, Real.cos (t * Y' ω) ∂P := by
          have hle : ∫ ω in S, (-1 : ℝ) ∂P ≤ ∫ ω in S, Real.cos (t * Y' ω) ∂P :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P S))
              hint_cos.integrableOn hS_meas fun ω _ ↦ Real.neg_one_le_cos _
          simpa using hle
        have h2 : (3 / 4 : ℝ) * P.real Sᶜ ≤ ∫ ω in Sᶜ, Real.cos (t * Y' ω) ∂P := by
          have hle : ∫ ω in Sᶜ, (3 / 4 : ℝ) ∂P ≤ ∫ ω in Sᶜ, Real.cos (t * Y' ω) ∂P := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P Sᶜ))
              hint_cos.integrableOn hS_meas.compl fun ω hω ↦ ?_
            have hY_le : |Y' ω| ≤ (R : ℝ) + 1 := not_lt.mp (by simpa [S] using hω)
            have hmul : |t * Y' ω| ≤ 1 / 4 := by
              rw [abs_mul]
              calc
                |t| * |Y' ω| ≤ (1 / (4 * ((R : ℝ) + 1))) * ((R : ℝ) + 1) :=
                  mul_le_mul ht hY_le (abs_nonneg _) (by positivity)
                _ = 1 / 4 := by
                  have hR1 : (R : ℝ) + 1 ≠ 0 := by positivity
                  field_simp [hR1]
            have hlip := Real.abs_cos_sub_cos_le (t * Y' ω) 0
            rw [Real.cos_zero, sub_zero] at hlip
            linarith [(abs_le.mp (hlip.trans hmul)).1]
          simpa [smul_eq_mul, mul_comm] using hle
        have hS_real_lt : P.real S < 1 / 4 := by
          rw [measureReal_def]
          have : (1 / 4 : ℝ) = ((1 / 4 : ℝ≥0∞).toReal) := by norm_num
          rw [this]
          exact ENNReal.toReal_strict_mono (by norm_num) hS_lt
        have hSc : P.real Sᶜ = 1 - P.real S := by
          rw [measureReal_compl hS_meas, probReal_univ]
        linarith
      by_contra hm_gt
      have hm_lt : 2 * Real.pi * ((R : ℝ) + 1) < |m n| := lt_of_le_of_lt (le_max_left _ _)
        (not_le.mp hm_gt)
      have hm_ne : m n ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hm_lt
        have hnonneg : 0 ≤ 2 * Real.pi * ((R : ℝ) + 1) := by positivity
        linarith
      let t : ℝ := Real.pi / (2 * m n)
      have ht_le : |t| ≤ 1 / (4 * ((R : ℝ) + 1)) := by
        dsimp [t]
        rw [abs_div, abs_of_pos Real.pi_pos, abs_mul, abs_of_pos two_pos]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.pi_pos]
      have hpos := hre_pos t ht_le
      rw [hcf_Y] at hpos
      have htm : t * m n = Real.pi / 2 := by
        dsimp [t]
        field_simp [hm_ne]
      rw [Complex.exp_re, hre_form (t * m n) (v n) t, him_form (t * m n) (v n) t, htm,
        Real.cos_pi_div_two, mul_zero] at hpos
      exact lt_irrefl 0 hpos
  let K_box : Set (ℝ × ℝ) := Set.Icc (-M) M ×ˢ Set.Icc 0 V
  have hK_compact : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  have hmem : ∀ n, (m n, (v n : ℝ)) ∈ K_box := fun n ↦
    ⟨abs_le.mp (hm_le n), ⟨(v n).2, hv_le n⟩⟩
  obtain ⟨⟨m₀, v₀⟩, hv₀_mem, φ, hφ_mono, hφ_tend⟩ := hK_compact.tendsto_subseq hmem
  have hv₀_nonneg : 0 ≤ v₀ := hv₀_mem.2.1
  let v₀' : ℝ≥0 := ⟨v₀, hv₀_nonneg⟩
  have hchar_eq : charFun (P.map Z) = charFun (gaussianReal m₀ v₀') := by
    ext t
    have ht1 : Tendsto (fun k ↦ charFun (P.map (Y (φ k))) t) atTop (𝓝 (charFun (P.map Z) t)) :=
      (hcf_tend t).comp hφ_mono.tendsto_atTop
    have ht2 : Tendsto (fun k ↦ charFun (P.map (Y (φ k))) t) atTop
        (𝓝 (charFun (gaussianReal m₀ v₀') t)) := by
      simp_rw [hcf_Y, charFun_gaussianReal]
      have hcont_exp : Continuous fun p : ℝ × ℝ ↦
          Complex.exp ((t * p.1 : ℝ) * Complex.I - (p.2 : ℝ) * (t : ℂ) ^ 2 / 2) := by
        fun_prop
      have hv0_coe : (v₀' : ℝ) = v₀ := rfl
      rw [hv0_coe]
      have hcomp := (hcont_exp.tendsto (m₀, v₀)).comp hφ_tend
      simpa [Complex.ofReal_mul, Function.comp_def] using hcomp
    exact tendsto_nhds_unique ht1 ht2
  have hmap_eq : P.map Z = gaussianReal m₀ v₀' := Measure.ext_of_charFun hchar_eq
  have : IsGaussian (P.map Z) := by rw [hmap_eq]; infer_instance
  exact IsGaussian.hasGaussianLaw hZ_meas

private lemma exists_tent_partition {X : Type*} [PseudoMetricSpace X] [CompactSpace X] (n : ℕ) :
    ∃ (I : Finset X) (ψ : I → C(X, ℝ)),
      (∀ c x, 0 ≤ ψ c x) ∧ (∀ x, ∑ c, ψ c x = 1) ∧
      (∀ c x, ψ c x ≠ 0 → dist x c.1 < 1 / ((n : ℝ) + 1)) := by
  have hr : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hcov : (Set.univ : Set X) ⊆ ⋃ c : X, Metric.ball c (1 / ((n : ℝ) + 1)) :=
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun c : X ↦ Metric.ball c (1 / ((n : ℝ) + 1))) (fun _ ↦ Metric.isOpen_ball) hcov
  let u (c : I) : C(X, ℝ) :=
    ⟨fun x ↦ max 0 (1 - ((n : ℝ) + 1) * dist x c.1), by fun_prop⟩
  let den : C(X, ℝ) := ∑ c : I, u c
  have hden_pos : ∀ x : X, 0 < den x := by
    intro x
    have hx : x ∈ ⋃ c ∈ I, Metric.ball c (1 / ((n : ℝ) + 1)) := hI (Set.mem_univ x)
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hx
    obtain ⟨c, hcI, hxc⟩ := hx
    have huc_pos : 0 < u ⟨c, hcI⟩ x := by
      have hmul : ((n : ℝ) + 1) * dist x c < 1 := by
        rw [mul_comm, ← lt_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
        simpa [one_div] using hxc
      exact lt_max_of_lt_right (sub_pos.mpr hmul)
    have hsum : den x = ∑ c : I, u c x := by
      simp [den, ContinuousMap.coe_sum, Finset.sum_apply]
    rw [hsum]
    exact Finset.sum_pos' (fun d _ ↦ le_max_left _ _) ⟨⟨c, hcI⟩, Finset.mem_univ _, huc_pos⟩
  let ψ (c : I) : C(X, ℝ) :=
    ⟨fun x ↦ u c x / den x, (u c).continuous.div den.continuous fun x ↦ (hden_pos x).ne'⟩
  refine ⟨I, ψ, fun c x ↦ div_nonneg (le_max_left _ _) (hden_pos x).le, fun x ↦ ?_,
    fun c x hne ↦ ?_⟩
  · have hsum : den x = ∑ c : I, u c x := by
      simp [den, ContinuousMap.coe_sum, Finset.sum_apply]
    simp_rw [ψ, ContinuousMap.coe_mk, ← Finset.sum_div, ← hsum]
    exact div_self (hden_pos x).ne'
  · have hu_ne : u c x ≠ 0 := left_ne_zero_of_mul (by simpa [ψ, div_eq_mul_inv] using hne)
    have hu_pos : 0 < 1 - ((n : ℝ) + 1) * dist x c.1 := by
      by_contra hle
      exact hu_ne (max_eq_left (not_lt.mp hle))
    have hmul : ((n : ℝ) + 1) * dist x c.1 < 1 := sub_pos.mp hu_pos
    rw [mul_comm, ← lt_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)] at hmul
    simpa [one_div] using hmul

/-- **Gaussian law in `C(X, ℝ)` for continuous-path Gaussian processes**: if `X` is a compact
pseudometric space and `f : X → Ω → ℝ` is a Gaussian process under `P` with continuous sample
paths, then `continuousPathGP f hcont : Ω → C(X, ℝ)` has a Gaussian law under `P`. -/
theorem hasGaussianLaw_continuousPathGP {X Ω : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : X → Ω → ℝ} (hf : IsGaussianProcess f P) (hcont : ∀ ω, Continuous (f · ω)) :
    HasGaussianLaw (continuousPathGP f hcont) P := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  by_cases hX : IsEmpty X
  · exact HasGaussianLaw.of_subsingleton
  have : Nonempty X := not_isEmpty_iff.mp hX
  have : SecondCountableTopology X := inferInstance
  have : LocallyCompactSpace X := inferInstance
  have hF_meas : AEMeasurable (continuousPathGP f hcont) P :=
    (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun x _ ↦ hf.aemeasurable x
  choose I_fn ψ_fn hψ_nonneg hψ_sum hψ_supp using fun n : ℕ ↦ exists_tent_partition (X := X) n
  let F_n (n : ℕ) (ω : Ω) : C(X, ℝ) := ∑ c : I_fn n, f c.1 ω • ψ_fn n c
  have hF_n_gauss (n : ℕ) : HasGaussianLaw (F_n n) P := by
    let L : (I_fn n → ℝ) →L[ℝ] C(X, ℝ) :=
      { toFun := fun v ↦ ∑ c : I_fn n, v c • ψ_fn n c
        map_add' := fun u v ↦ by
          simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ by
          simp_rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum]
        cont := by fun_prop }
    have hcomp : F_n n = L ∘ fun ω ↦ (I_fn n).restrict (f · ω) := by
      ext ω x
      simp [F_n, L, Finset.restrict_def]
    rw [hcomp]
    exact (hf.hasGaussianLaw (I_fn n)).map L
  have hF_n_tend (ω : Ω) : Tendsto (fun n ↦ F_n n ω) atTop (𝓝 (continuousPathGP f hcont ω)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      ContinuousMap.uniform_continuity (continuousPathGP f hcont ω) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hnorm_le : ‖F_n n ω - continuousPathGP f hcont ω‖ ≤ ε / 2 := by
      rw [ContinuousMap.norm_le _ (half_pos hε).le]
      intro x
      have hx_sub : F_n n ω x - continuousPathGP f hcont ω x =
          ∑ c : I_fn n, ψ_fn n c x * (f c.1 ω - f x ω) := by
        have hx_sum : F_n n ω x = ∑ c : I_fn n, ψ_fn n c x * f c.1 ω := by
          simp [F_n, ContinuousMap.coe_sum, Finset.sum_apply, mul_comm]
        have hx_one : continuousPathGP f hcont ω x = ∑ c : I_fn n, ψ_fn n c x * f x ω := by
          rw [← Finset.sum_mul, hψ_sum n x, one_mul, continuousPathGP_apply]
        rw [hx_sum, hx_one, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [ContinuousMap.sub_apply, Real.norm_eq_abs, hx_sub]
      calc
        |∑ c : I_fn n, ψ_fn n c x * (f c.1 ω - f x ω)|
          ≤ ∑ c : I_fn n, |ψ_fn n c x * (f c.1 ω - f x ω)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c : I_fn n, ψ_fn n c x * (ε / 2) := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hψ_nonneg n c x)]
          by_cases h0 : ψ_fn n c x = 0
          · simp [h0]
          · refine mul_le_mul_of_nonneg_left ?_ (hψ_nonneg n c x)
            have hdist_lt : dist x c.1 < δ := by
              have hle_n : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
              exact (hψ_supp n c x h0).trans (hle_n.trans_lt hN)
            have hfx := hδ hdist_lt
            rw [Real.dist_eq, continuousPathGP_apply, continuousPathGP_apply, abs_sub_comm] at hfx
            exact hfx.le
        _ = ε / 2 := by rw [← Finset.sum_mul, hψ_sum n x, one_mul]
    linarith
  have : IsGaussian (P.map (continuousPathGP f hcont)) := by
    refine isGaussian_of_isGaussian_map fun L ↦ ?_
    have hL_meas : Measurable L := L.continuous.measurable
    rw [AEMeasurable.map_map_of_aemeasurable hL_meas.aemeasurable hF_meas]
    have hL_tend : ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ (L ∘ F_n n) ω) atTop (𝓝 ((L ∘ continuousPathGP f hcont) ω)) :=
      Filter.Eventually.of_forall fun ω ↦ L.continuous.continuousAt.tendsto.comp (hF_n_tend ω)
    exact (hasGaussianLaw_of_tendsto_real (fun n ↦ (hF_n_gauss n).map L) hL_tend).isGaussian_map
  exact IsGaussian.hasGaussianLaw hF_meas

/-- **Fernique `L^p` integrability in `C(X, ℝ)`**: if `X` is a compact pseudometric space and
`f : X → Ω → ℝ` is a Gaussian process under `P` with continuous sample paths, then
`continuousPathGP f hcont : Ω → C(X, ℝ)` belongs to `L^p(P)` for every finite `p : ℝ≥0∞`. -/
theorem memLp_continuousPathGP {X Ω : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : X → Ω → ℝ} (hf : IsGaussianProcess f P) (hcont : ∀ ω, Continuous (f · ω))
    (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (continuousPathGP f hcont) p P := by
  have : SecondCountableTopology X := inferInstance
  have : LocallyCompactSpace X := inferInstance
  have hgauss := hasGaussianLaw_continuousPathGP hf hcont
  have : IsGaussian (P.map (continuousPathGP f hcont)) := hgauss.isGaussian_map
  rw [← Function.id_comp (continuousPathGP f hcont), ← memLp_map_measure_iff]
  · exact IsGaussian.memLp_id (P.map (continuousPathGP f hcont)) p hp
  · exact aestronglyMeasurable_id
  · exact hgauss.aemeasurable

/-- **Fernique `L^2` integrability in `C(X, ℝ)`**: specialization of `memLp_continuousPathGP`
to `p = 2`. -/
theorem memLp_two_continuousPathGP {X Ω : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : X → Ω → ℝ} (hf : IsGaussianProcess f P) (hcont : ∀ ω, Continuous (f · ω)) :
    MemLp (continuousPathGP f hcont) 2 P :=
  memLp_continuousPathGP hf hcont 2 (by simp)

/-- **Bochner integrability in `C(X, ℝ)` for continuous-path Gaussian processes**: if `X` is a
compact pseudometric space and `f : X → Ω → ℝ` is a Gaussian process under `P` with continuous
sample paths, then `continuousPathGP f hcont : Ω → C(X, ℝ)` is Bochner integrable under `P`. -/
theorem integrable_continuousPathGP {X Ω : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : X → Ω → ℝ} (hf : IsGaussianProcess f P) (hcont : ∀ ω, Continuous (f · ω)) :
    Integrable (continuousPathGP f hcont) P := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  exact (memLp_continuousPathGP hf hcont 1 (by simp)).integrable le_rfl

private lemma exists_continuous_isMeanCovGaussianProcess
    {T Ω : Type*} [TopologicalSpace T] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : T → Ω → ℝ} {m : T → ℝ} {K : T → T → ℝ}
    (hf : IsMeanCovGaussianProcess f m K P) (hcont : ∀ᵐ ω ∂P, Continuous (f · ω)) :
    ∃ f' : T → Ω → ℝ, IsMeanCovGaussianProcess f' m K P ∧ ∀ ω, Continuous (f' · ω) := by
  classical
  let f' : T → Ω → ℝ := fun t ω ↦ if Continuous (f · ω) then f t ω else 0
  have hf'_ae : ∀ t, f' t =ᵐ[P] f t := fun t ↦ by
    filter_upwards [hcont] with ω hω
    simp [f', hω]
  refine ⟨f', ?_, fun ω ↦ ?_⟩
  · refine isMeanCovGaussianProcess_iff.mpr
      ⟨hf.isGaussianProcess.congr fun t ↦ (hf'_ae t).symm,
        fun t ↦ (integral_congr_ae (hf'_ae t)).trans (hf.integral_eq t), fun s t ↦ ?_⟩
    have heq_int : ∫ ω, f' s ω ∂P = ∫ ω, f s ω ∂P := integral_congr_ae (hf'_ae s)
    have heq_int' : ∫ ω, f' t ω ∂P = ∫ ω, f t ω ∂P := integral_congr_ae (hf'_ae t)
    rw [← hf.covariance_eq s t, covariance, covariance, heq_int, heq_int']
    refine integral_congr_ae ?_
    filter_upwards [hf'_ae s, hf'_ae t] with ω hω₁ hω₂
    rw [hω₁, hω₂]
  · by_cases hω : Continuous (f · ω)
    · simp [f', hω]
    · simp [f', hω, continuous_const]

/-- **Automatic continuity of the mean function**: if a Gaussian process `f : T → Ω → ℝ` on a
pseudometric space `T` has `P`-almost surely continuous sample paths and mean `m` and covariance
`K`, then `m` is continuous on `T`. -/
theorem continuous_mean_of_isMeanCovGaussianProcess
    {T Ω : Type*} [PseudoMetricSpace T] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : T → Ω → ℝ} {m : T → ℝ} {K : T → T → ℝ}
    (hf : IsMeanCovGaussianProcess f m K P) (hcont : ∀ᵐ ω ∂P, Continuous (f · ω)) :
    Continuous m := by
  obtain ⟨f', hf', hf'_cont⟩ := exists_continuous_isMeanCovGaussianProcess hf hcont
  have : IsProbabilityMeasure P := hf'.isGaussianProcess.isProbabilityMeasure
  rw [continuous_iff_seqContinuous]
  intro u x hu
  let C : Set T := insert x (Set.range u)
  have hC : IsCompact C := hu.isCompact_insert_range
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let g : C → Ω → ℝ := fun c ω ↦ f' c.1 ω
  have hg_gp : IsGaussianProcess g P := hf'.isGaussianProcess.restrict C
  have hg_cont : ∀ ω, Continuous (g · ω) := fun ω ↦ (hf'_cont ω).comp continuous_subtype_val
  have hg_L2 := memLp_two_continuousPathGP hg_gp hg_cont
  let M : Ω → ℝ := fun ω ↦ ‖continuousPathGP g hg_cont ω‖
  have hM_int : Integrable M P := hg_L2.norm.integrable (by norm_num)
  have hm_eq (t : T) : m t = ∫ ω, f' t ω ∂P := (hf'.integral_eq t).symm
  change Tendsto (fun n ↦ m (u n)) atTop (𝓝 (m x))
  simp_rw [hm_eq]
  refine tendsto_integral_of_dominated_convergence M
    (fun n ↦ (hf'.isGaussianProcess.aemeasurable (u n)).aestronglyMeasurable) hM_int
    (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
    (Filter.Eventually.of_forall fun ω ↦ (hf'_cont ω).continuousAt.tendsto.comp hu)
  let cn : C := ⟨u n, Set.mem_insert_of_mem x (Set.mem_range_self n)⟩
  exact ContinuousMap.norm_coe_le_norm (continuousPathGP g hg_cont ω) cn

/-- **Automatic continuity of the covariance kernel**: if a Gaussian process `f : T → Ω → ℝ` on a
pseudometric space `T` has `P`-almost surely continuous sample paths and mean `m` and covariance
`K`, then `Function.uncurry K : T × T → ℝ` is continuous on `T × T`. -/
theorem continuous_cov_of_isMeanCovGaussianProcess
    {T Ω : Type*} [PseudoMetricSpace T] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : T → Ω → ℝ} {m : T → ℝ} {K : T → T → ℝ}
    (hf : IsMeanCovGaussianProcess f m K P) (hcont : ∀ᵐ ω ∂P, Continuous (f · ω)) :
    Continuous (Function.uncurry K) := by
  have hm_cont : Continuous m := continuous_mean_of_isMeanCovGaussianProcess hf hcont
  obtain ⟨f', hf', hf'_cont⟩ := exists_continuous_isMeanCovGaussianProcess hf hcont
  have : IsProbabilityMeasure P := hf'.isGaussianProcess.isProbabilityMeasure
  have hK_eq (s t : T) : K s t = (∫ ω, f' s ω * f' t ω ∂P) - m s * m t := by
    have hs_L2 : MemLp (f' s) 2 P := (hf'.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    have ht_L2 : MemLp (f' t) 2 P := (hf'.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    rw [← hf'.covariance_eq s t, covariance_eq_sub hs_L2 ht_L2, hf'.integral_eq s,
      hf'.integral_eq t]
    rfl
  rw [continuous_iff_seqContinuous]
  intro p q hpq
  have hp1 : Tendsto (fun n ↦ (p n).1) atTop (𝓝 q.1) :=
    continuous_fst.continuousAt.tendsto.comp hpq
  have hp2 : Tendsto (fun n ↦ (p n).2) atTop (𝓝 q.2) :=
    continuous_snd.continuousAt.tendsto.comp hpq
  let C : Set T := (insert q.1 (Set.range fun n ↦ (p n).1)) ∪
    (insert q.2 (Set.range fun n ↦ (p n).2))
  have hC : IsCompact C := hp1.isCompact_insert_range.union hp2.isCompact_insert_range
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let g : C → Ω → ℝ := fun c ω ↦ f' c.1 ω
  have hg_gp : IsGaussianProcess g P := hf'.isGaussianProcess.restrict C
  have hg_cont : ∀ ω, Continuous (g · ω) := fun ω ↦ (hf'_cont ω).comp continuous_subtype_val
  have hg_L2 := memLp_two_continuousPathGP hg_gp hg_cont
  let M : Ω → ℝ := fun ω ↦ ‖continuousPathGP g hg_cont ω‖
  have hM2_int : Integrable (fun ω ↦ M ω ^ 2) P := hg_L2.norm.integrable_sq
  have hint_tend : Tendsto (fun n ↦ ∫ ω, f' (p n).1 ω * f' (p n).2 ω ∂P) atTop
      (𝓝 (∫ ω, f' q.1 ω * f' q.2 ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ M ω ^ 2) (fun n ↦ ?_) hM2_int
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_) (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact ((hf'.isGaussianProcess.aemeasurable (p n).1).mul
        (hf'.isGaussianProcess.aemeasurable (p n).2)).aestronglyMeasurable
    · let c₁ : C :=
        ⟨(p n).1, Set.mem_union_left _ (Set.mem_insert_of_mem q.1 (Set.mem_range_self n))⟩
      let c₂ : C :=
        ⟨(p n).2, Set.mem_union_right _ (Set.mem_insert_of_mem q.2 (Set.mem_range_self n))⟩
      have h1 : ‖f' (p n).1 ω‖ ≤ M ω :=
        ContinuousMap.norm_coe_le_norm (continuousPathGP g hg_cont ω) c₁
      have h2 : ‖f' (p n).2 ω‖ ≤ M ω :=
        ContinuousMap.norm_coe_le_norm (continuousPathGP g hg_cont ω) c₂
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    · exact ((hf'_cont ω).continuousAt.tendsto.comp hp1).mul
        ((hf'_cont ω).continuousAt.tendsto.comp hp2)
  have hm_tend : Tendsto (fun n ↦ m (p n).1 * m (p n).2) atTop (𝓝 (m q.1 * m q.2)) :=
    (hm_cont.continuousAt.tendsto.comp hp1).mul (hm_cont.continuousAt.tendsto.comp hp2)
  change Tendsto (fun n ↦ K (p n).1 (p n).2) atTop (𝓝 (K q.1 q.2))
  simp_rw [hK_eq]
  exact hint_tend.sub hm_tend

end ContinuousPathGP

/-! ### 3. Continuity and strict positivity of sequential kriging moments -/

section KrigingRegularity

/-- **Continuity of the kriging conditional mean**: if `m : T → ℝ` and
`Function.uncurry K : T × T → ℝ` are continuous, then `gpKrigingMean m K x y : T → ℝ` is
continuous for every finite tuple `x : ι → T` and observation vector `y : ι → ℝ`. -/
theorem continuous_gpKrigingMean {T ι : Type*} [TopologicalSpace T] [Fintype ι] [DecidableEq ι]
    {m : T → ℝ} (hm : Continuous m) {K : T → T → ℝ}
    (hK : Continuous (Function.uncurry K)) (x : ι → T) (y : ι → ℝ) :
    Continuous (gpKrigingMean m K x y) := by
  have heq : gpKrigingMean m K x y = fun s : T ↦ m s +
      ∑ i : ι, K s (x i) *
        ((kernelGramMatrix K x).covariancePseudoInverse *ᵥ fun j ↦ y j - m (x j)) i := by
    ext s
    simp [gpKrigingMean_def, dotProduct]
  rw [heq]
  refine hm.add (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  exact (hK.comp (continuous_id.prodMk continuous_const)).mul continuous_const

/-- **Continuity of the kriging conditional covariance**: if `Function.uncurry K : T × T → ℝ` is
continuous, then `Function.uncurry (gpKrigingCov K x) : T × T → ℝ` is jointly continuous for every
finite observation tuple `x : ι → T`. -/
theorem continuous_gpKrigingCov {T ι : Type*} [TopologicalSpace T] [Fintype ι] [DecidableEq ι]
    {K : T → T → ℝ} (hK : Continuous (Function.uncurry K)) (x : ι → T) :
    Continuous (Function.uncurry (gpKrigingCov K x)) := by
  have heq : Function.uncurry (gpKrigingCov K x) = fun p : T × T ↦ K p.1 p.2 -
      ∑ i : ι, K p.1 (x i) *
        ∑ j : ι, (kernelGramMatrix K x).covariancePseudoInverse i j * K (x j) p.2 := by
    ext ⟨s, t⟩
    simp [gpKrigingCov_def, dotProduct, Matrix.mulVec]
  rw [heq]
  refine hK.sub (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  refine (hK.comp (continuous_fst.prodMk continuous_const)).mul ?_
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  exact continuous_const.mul (hK.comp (continuous_const.prodMk continuous_snd))

/-- **Strict positivity of kriging conditional variance**: for a strictly positive-definite kernel
`K : T → T → ℝ`, a finite observation tuple `x : ι → T`, and an unobserved site
`s ∉ Set.range x`, the conditional variance `gpKrigingCov K x s s` is strictly positive. -/
theorem gpKrigingCov_pos_of_strictPosDef {T ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : T → T → ℝ} (hK : Matrix.IsStrictlyPosDef K) (x : ι → T) {s : T}
    (hs : s ∉ Set.range x) :
    0 < gpKrigingCov K x s s := by
  classical
  have hK_cov : IsCovarianceKernel K :=
    isCovarianceKernel_iff.mpr fun J ↦ (hK.posDef_submatrix Subtype.coe_injective).posSemidef
  let I : Finset T := Finset.univ.image x
  let e : I → T := Subtype.val
  let f : ι → I := fun i ↦ ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  have hle : gpKrigingCov K e s s ≤ gpKrigingCov K x s s :=
    gpKrigingCov_comp_le hK_cov e f s
  let u : Unit ⊕ I → T := Sum.elim (fun _ ↦ s) e
  have hu : Function.Injective u := by
    intro a b hab
    rcases a with ⟨⟩ | ⟨a, ha⟩ <;> rcases b with ⟨⟩ | ⟨b, hb⟩
    · rfl
    · exfalso
      apply hs
      rcases Finset.mem_image.mp hb with ⟨i, _, hi⟩
      exact ⟨i, hi.trans hab.symm⟩
    · exfalso
      apply hs
      rcases Finset.mem_image.mp ha with ⟨i, _, hi⟩
      exact ⟨i, hi.trans hab⟩
    · congr 1
      exact Subtype.ext hab
  let B : Matrix (Unit ⊕ I) (Unit ⊕ I) ℝ := kernelGramMatrix K u
  have hB_pd : B.PosDef := hK.posDef_submatrix hu
  let k : I → ℝ := fun j ↦ K (e j) s
  have hk_symm : (fun j ↦ K s (e j)) = k := funext fun j ↦ hK_cov.symm s (e j)
  let w : I → ℝ := (kernelGramMatrix K e).covariancePseudoInverse *ᵥ k
  have hGw : kernelGramMatrix K e *ᵥ w = k := by
    simpa [w, hk_symm] using kernelGramMatrix_mulVec_covariancePseudoInverse hK_cov e s
  let c : Unit ⊕ I → ℝ := Sum.elim (fun _ ↦ 1) (-w)
  have hc : c ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (Sum.inl ()))
  have hpos : 0 < star c ⬝ᵥ (B *ᵥ c) := hB_pd.dotProduct_mulVec_pos hc
  have hquad : star c ⬝ᵥ (B *ᵥ c) = gpKrigingCov K e s s := by
    have hsplit : star c ⬝ᵥ (B *ᵥ c) =
        K s s - k ⬝ᵥ w - w ⬝ᵥ k + w ⬝ᵥ (kernelGramMatrix K e *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Fintype.sum_sum_type,
        Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, B, kernelGramMatrix_apply, u, k, c]
      simp only [Pi.neg_apply, mul_add, mul_neg, neg_mul, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, one_mul, mul_one, neg_neg]
      simp_rw [hK_cov.symm s (e _)]
      ring
    rw [hsplit, hGw, dotProduct_comm w k, sub_add_cancel, gpKrigingCov_def, hk_symm]
  exact (hquad ▸ hpos).trans_le hle

/-- **Strict positivity of kriging conditional standard deviation**: for a strictly
positive-definite kernel `K : T → T → ℝ`, a finite observation tuple `x : ι → T`, and an
unobserved site `s ∉ Set.range x`, `0 < gpKrigingStd K x s`. -/
theorem gpKrigingStd_pos_of_strictPosDef {T ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : T → T → ℝ} (hK : Matrix.IsStrictlyPosDef K) (x : ι → T) {s : T}
    (hs : s ∉ Set.range x) :
    0 < gpKrigingStd K x s := by
  rw [gpKrigingStd_def]
  exact Real.sqrt_pos.mpr (gpKrigingCov_pos_of_strictPosDef hK x hs)

end KrigingRegularity

end ProbabilityTheory
