module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.StochasticInterval

/-!
# Generalized One-Dimensional Itô Formula for Locally Absolutely Continuous First Derivatives

This module proves the generalized one-dimensional Itô formula (Karatzas–Shreve, Problem 3.7.3) for
continuous Brownian Itô processes `ProbabilityTheory.IsItoProcess` and functions `F : ℝ → ℝ`
differentiable on an open set `U ⊆ ℝ` with locally absolutely continuous first derivative `F'`,
along with occupation-time null-set congruence and non-C² Brownian-motion applications.

## Main declarations

* `ProbabilityTheory.IsItoProcess.ae_integral_congr_of_ae_eq_on`: occupation-time null-set
  congruence for `∫_0^t g(X_s) σ_s^2 ds`.
* `ProbabilityTheory.IsItoProcess.comp_acDerivOn_indist_of_ae_eq`,
  `ProbabilityTheory.IsItoProcess.comp_acDerivOn_indist`,
  `ProbabilityTheory.IsItoProcess.comp_acDerivOn_of_ae_eq`,
  `ProbabilityTheory.IsItoProcess.comp_acDerivOn`,
  `ProbabilityTheory.IsItoProcess.comp_acDeriv_of_ae_eq`,
  `ProbabilityTheory.IsItoProcess.comp_acDeriv`,
  `ProbabilityTheory.IsItoProcess.stoppedProcess_comp_acDerivOn_of_ae_eq`,
  `ProbabilityTheory.IsItoProcess.stoppedProcess_comp_acDerivOn`: generalized one-dimensional Itô
  formulas on open domains `U ⊆ ℝ`, globally on `ℝ`, and up to stopping times `τ`.
* `ProbabilityTheory.exists_isItoProcess_posPart_sq`,
  `ProbabilityTheory.exists_not_isItoProcess_posPart_sq_zero_drift`: Brownian-motion examples for
  the non-C² function `F(x) = max(x, 0)^2` (`¬ ContDiff ℝ 2 F`), showing that `max(W_t, 0)^2` is
  an Itô process and does not admit a zero-drift representation.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Global occupation-measure domination -/

section OccupationMeasure

private lemma contDiff_two_of_hasDerivAt {F F' G : ℝ → ℝ} (hG : Continuous G)
    (hF' : ∀ x, HasDerivAt F' (G x) x) (hF : ∀ x, HasDerivAt F (F' x) x) :
    ContDiff ℝ 2 F ∧ deriv F = F' ∧ deriv F' = G := by
  have hdF : deriv F = F' := funext fun x ↦ (hF x).deriv
  have hdF' : deriv F' = G := funext fun x ↦ (hF' x).deriv
  have h1 : ContDiff ℝ 1 F' :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hF' x).differentiableAt, hdF'.symm ▸ hG⟩
  have h2 : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) F := by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    exact ⟨fun x ↦ (hF x).differentiableAt, by simp, hdF.symm ▸ h1⟩
  exact ⟨by simpa using h2, hdF, hdF'⟩

private lemma integrable_abs_of_integrable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) : Integrable (fun x ↦ |f x|) μ :=
  hf.norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _)

private lemma abs_integral_le_integral_abs {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    (f : α → ℝ) : |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f

private lemma integrableOn_of_timeMeasure {t : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : Integrable f (timeMeasure t)) : IntegrableOn f (Ioc 0 t) nnvolume := by
  rw [IntegrableOn]; simpa only [timeMeasure_def, ← nnvolume_def] using hf

private lemma double_primitive_of_continuous_hasCompactSupport {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_cs : HasCompactSupport ψ) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ 2 Φ ∧
      (∀ x, 0 ≤ deriv Φ x ∧ deriv Φ x ≤ ∫ y, ψ y) ∧
      (∀ x, deriv (deriv Φ) x = ψ x) ∧
      (∀ x y, |Φ x - Φ y| ≤ (∫ z, ψ z) * |x - y|) := by
  obtain ⟨R, hR⟩ := hψ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let c : ℝ := -(max R 0 + 1); let d : ℝ := max R 0 + 1
  have hcd : c ≤ d := by dsimp [c, d]; linarith [le_max_right R 0]
  have hψ_zero : ∀ x, x ∉ Ioo c d → ψ x = 0 := fun x hx ↦ by
    by_contra hne
    have hmem := hR (subset_tsupport ψ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    have habs : |x| ≤ max R 0 := hmem.trans (le_max_left R 0)
    exact hx ⟨by dsimp [c]; linarith [(abs_le.mp habs).1],
      by dsimp [d]; linarith [(abs_le.mp habs).2]⟩
  have hI_eq : ∫ y in c..d, ψ y = ∫ y, ψ y := by
    rw [intervalIntegral.integral_of_le hcd, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Ioc c d
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]; exact (hψ_zero y fun h ↦ hy ⟨h.1, h.2.le⟩).symm
  let Φ' (x : ℝ) : ℝ := ∫ y in c..x, ψ y; let Φ (x : ℝ) : ℝ := ∫ u in c..x, Φ' u
  have hΦ'_hd (x : ℝ) : HasDerivAt Φ' (ψ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable c x)
      (hψ_cont.stronglyMeasurableAtFilter _ _) hψ_cont.continuousAt
  have hΦ'_cont : Continuous Φ' := continuous_iff_continuousAt.mpr fun x ↦ (hΦ'_hd x).continuousAt
  have hΦ_hd (x : ℝ) : HasDerivAt Φ (Φ' x) x :=
    intervalIntegral.integral_hasDerivAt_right (hΦ'_cont.intervalIntegrable c x)
      (hΦ'_cont.stronglyMeasurableAtFilter _ _) hΦ'_cont.continuousAt
  obtain ⟨hΦ_cd, hdΦ, hdΦ''⟩ := contDiff_two_of_hasDerivAt hψ_cont hΦ'_hd hΦ_hd
  have hΦ'_bdd (x : ℝ) : 0 ≤ Φ' x ∧ Φ' x ≤ ∫ y, ψ y := by
    by_cases hxc : x ≤ c
    · have hz : Φ' x = 0 := by
        dsimp [Φ']; rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hxc,
          setIntegral_eq_zero_of_forall_eq_zero (μ := volume) fun y (hy : y ∈ Ioc x c) ↦
            hψ_zero y fun h ↦ h.1.not_ge hy.2, neg_zero]
      rw [hz]; exact ⟨le_rfl, integral_nonneg hψ_nn⟩
    · push Not at hxc
      by_cases hxd : x ≤ d
      · refine ⟨intervalIntegral.integral_nonneg hxc.le (fun y _ ↦ hψ_nn y), ?_⟩
        rw [← hI_eq, ← intervalIntegral.integral_add_adjacent_intervals
          (hψ_cont.intervalIntegrable c x) (hψ_cont.intervalIntegrable x d)]
        linarith [intervalIntegral.integral_nonneg (μ := volume) hxd (fun y _ ↦ hψ_nn y)]
      · push Not at hxd
        have htail : ∫ y in d..x, ψ y = 0 := by
          rw [intervalIntegral.integral_of_le hxd.le]
          exact setIntegral_eq_zero_of_forall_eq_zero (μ := volume) fun y (hy : y ∈ Ioc d x) ↦
            hψ_zero y fun h ↦ h.2.not_gt hy.1
        have heq : Φ' x = ∫ y, ψ y := by
          dsimp [Φ']
          rw [← intervalIntegral.integral_add_adjacent_intervals (hψ_cont.intervalIntegrable c d)
            (hψ_cont.intervalIntegrable d x), hI_eq, htail, add_zero]
        rw [heq]; exact ⟨integral_nonneg hψ_nn, le_rfl⟩
  refine ⟨Φ, hΦ_cd, fun x ↦ by rw [hdΦ]; exact hΦ'_bdd x, fun x ↦ by rw [hdΦ, hdΦ''], fun x y ↦ ?_⟩
  have hsub : Φ x - Φ y = ∫ u in y..x, Φ' u := by
    dsimp [Φ]; linarith [intervalIntegral.integral_add_adjacent_intervals
      (hΦ'_cont.intervalIntegrable (μ := volume) c y)
      (hΦ'_cont.intervalIntegrable (μ := volume) y x)]
  rw [hsub]
  simpa only [Real.norm_eq_abs, mul_comm (∫ z, ψ z)] using
    intervalIntegral.norm_integral_le_of_norm_le_const (C := ∫ z, ψ z) (a := y) (b := x)
      (f := Φ') fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hΦ'_bdd u).1]; exact (hΦ'_bdd u).2

private lemma brownianIntegrable_comp_mul_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X σ : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ B)
    (hX_pred : IsStronglyPredictable ℱ X) (hσ_bi : BrownianIntegrable ℱ P σ) :
    BrownianIntegrable ℱ P (fun s ω ↦ f (X s ω) * σ s ω) := by
  have hp : IsStronglyPredictable ℱ (fun s ω ↦ f (X s ω) * σ s ω) :=
    ((hf_meas.comp hX_pred.measurable).stronglyMeasurable).mul hσ_bi.isStronglyPredictable
  refine ⟨hp, fun T ↦ ((hσ_bi.memLp T).const_mul B).mono
    (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
  simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_of_nonneg hB]
  exact mul_le_mul_of_nonneg_right (hf_bdd _) (abs_nonneg _)

private lemma integral_prod_right_nnvolume {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {t : ℝ≥0} {f : ℝ≥0 × Ω → ℝ}
    (hf : Integrable f ((timeMeasure t).prod P)) :
    Integrable (fun ω ↦ ∫ s in Ioc 0 t, f (s, ω) ∂nnvolume) P :=
  hf.integral_prod_right.congr (.of_forall fun _ ↦ by rw [timeMeasure_def, nnvolume_def])

private lemma abs_intervalIntegral_le_integral_abs {f : ℝ → ℝ} (hf : Integrable f volume)
    (a b : ℝ) : |∫ y in a..b, f y| ≤ ∫ y, |f y| := by
  have h1 : |∫ y in a..b, f y| ≤ ∫ y in uIoc a b, |f y| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm_uIoc (f := f) (a := a) (b := b)
  exact h1.trans (setIntegral_le_integral (integrable_abs_of_integrable hf)
    (.of_forall fun _ ↦ abs_nonneg _))

private lemma occupation_lintegral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) (t : ℝ≥0) (hσ_bi : BrownianIntegrable ℱ P σ)
    (hμ_L1 : Integrable (fun p : ℝ≥0 × Ω ↦ |μ p.1 p.2|) ((timeMeasure t).prod P)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (h : ℝ → ℝ≥0∞), Measurable h →
      ∫⁻ ω, (∫⁻ s in Ioc 0 t, h (X s ω) * ENNReal.ofReal ((σ s ω) ^ 2) ∂nnvolume) ∂P ≤
        ENNReal.ofReal K * ∫⁻ y, h y := by
  have hW := hX.isFilteredPreBrownian
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let K : ℝ := 2 * (2 * (∫ ω, (∫ s in Ioc 0 t, |μ s ω| ∂nnvolume) ∂P) +
    ∫ ω, |hW.itoIntegral σ t ω| ∂P)
  have hK_nn : 0 ≤ K := mul_nonneg zero_le_two (add_nonneg (mul_nonneg zero_le_two
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _))
    (integral_nonneg fun _ ↦ abs_nonneg _))
  have hμ_int_P : Integrable (fun ω ↦ ∫ s in Ioc 0 t, |μ s ω| ∂nnvolume) P :=
    integral_prod_right_nnvolume hμ_L1
  have hItoσ_int := integrable_abs_of_integrable
    ((hW.memLp_itoIntegral hX.ae_continuous_W hσ_bi t).integrable one_le_two)
  have hσ_sq_int := (hσ_bi.memLp_timeMeasure t).integrable_sq
  let μt : Measure (ℝ≥0 × Ω) := (nnvolume.restrict (Ioc 0 t)).prod P
  have hX_meas : Measurable (fun p : ℝ≥0 × Ω ↦ X p.1 p.2) :=
    (hX.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
  have hσ_meas : Measurable (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal ((σ p.1 p.2) ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (((hσ_bi.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable).pow_const 2)
  let ν : Measure ℝ := (μt.withDensity (fun p ↦ ENNReal.ofReal ((σ p.1 p.2) ^ 2))).map
    (fun p ↦ X p.1 p.2)
  have hν_lintegral (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
      ∫⁻ x, h x ∂ν =
        ∫⁻ ω, (∫⁻ s in Ioc 0 t, h (X s ω) * ENNReal.ofReal ((σ s ω) ^ 2) ∂nnvolume) ∂P := by
    rw [lintegral_map hh hX_meas]
    have h1 := lintegral_withDensity_eq_lintegral_mul μt hσ_meas (hh.comp hX_meas)
    change (∫⁻ a, (h ∘ fun p : ℝ≥0 × Ω ↦ X p.1 p.2) a ∂_) = _
    rw [h1]; dsimp [μt]
    rw [lintegral_prod_symm (f := fun p ↦ ENNReal.ofReal ((σ p.1 p.2) ^ 2) * h (X p.1 p.2))
      (hσ_meas.mul (hh.comp hX_meas)).aemeasurable]
    exact lintegral_congr fun ω ↦ lintegral_congr fun s ↦ mul_comm _ _
  have hν_cs {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
      (hψ_cs : HasCompactSupport ψ) :
      ∫⁻ x, ENNReal.ofReal (ψ x) ∂ν ≤ ENNReal.ofReal K * ∫⁻ y, ENNReal.ofReal (ψ y) := by
    obtain ⟨Φ, hΦ_cd, hΦ'_bdd, hΦ''_eq, hΦ_lip⟩ :=
      double_primitive_of_continuous_hasCompactSupport hψ_cont hψ_nn hψ_cs
    let I : ℝ := ∫ y, ψ y
    have hI_nn : 0 ≤ I := integral_nonneg hψ_nn
    have hΦ'_cont : Continuous (deriv Φ) := hΦ_cd.continuous_deriv (by norm_num)
    have hΦ'σ_bi := brownianIntegrable_comp_mul_of_bdd hI_nn hΦ'_cont.measurable
      (fun x ↦ by rw [abs_of_nonneg (hΦ'_bdd x).1]; exact (hΦ'_bdd x).2)
      hX.isStronglyPredictable_X hσ_bi
    obtain ⟨Bψ, hBψ⟩ := hψ_cs.exists_bound_of_continuous hψ_cont
    have hψ_le (x : ℝ) : ψ x ≤ max Bψ 0 :=
      ((by simpa [Real.norm_eq_abs, abs_of_nonneg (hψ_nn x)] using hBψ x : ψ x ≤ Bψ)).trans
        (le_max_left _ _)
    have hψ_prod_int : Integrable (fun p : ℝ≥0 × Ω ↦ ψ (X p.1 p.2) * (σ p.1 p.2) ^ 2)
        ((timeMeasure t).prod P) :=
      (hσ_sq_int.const_mul (max Bψ 0)).mono'
        (((hψ_cont.comp_stronglyMeasurable hX.isStronglyPredictable_X).mono
          ℱ.predictable_le_prod).aestronglyMeasurable.mul hσ_sq_int.aestronglyMeasurable)
        (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nn _), abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_right (hψ_le _) (sq_nonneg _))
    have hLHS_int := integral_prod_right_nnvolume hψ_prod_int
    have hItoΦ'_int := (hW.memLp_itoIntegral hX.ae_continuous_W hΦ'σ_bi t).integrable one_le_two
    have hpw : ∀ᵐ ω ∂P,
        (1 / 2 : ℝ) * (∫ s in Ioc 0 t, ψ (X s ω) * (σ s ω) ^ 2 ∂nnvolume) ≤
          2 * I * (∫ s in Ioc 0 t, |μ s ω| ∂nnvolume) + I * |hW.itoIntegral σ t ω| -
            hW.itoIntegral (fun s ω' ↦ deriv Φ (X s ω') * σ s ω') t ω := by
      filter_upwards [(hX.comp_contDiff hΦ_cd).eq_indist,
        hW.localItoIntegral_eq_itoIntegral_indist hX.ae_continuous_W hΦ'σ_bi,
        hW.localItoIntegral_eq_itoIntegral_indist hX.ae_continuous_W hσ_bi,
        hX.eq_indist, hX.ae_integrableOn_drift, hσ_sq_int.prod_left_ae]
        with ω hΦω hMΦ hMσ hXω hμω hσsqω
      have hΦt := hΦω t; simp only [hΦ''_eq] at hΦt; rw [hMΦ t] at hΦt
      have hXt := hXω t; rw [hMσ t] at hXt
      have hσsqω' := integrableOn_of_timeMeasure hσsqω
      have hΦ'μ_int : IntegrableOn (fun s ↦ deriv Φ (X s ω) * μ s ω) (Ioc 0 t) nnvolume :=
        ((hμω t).norm.const_mul I).mono'
          ((hΦ'_cont.measurable.comp
            (hX_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable.mul
            (hμω t).aestronglyMeasurable)
          (.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hΦ'_bdd _).1]
            exact mul_le_mul_of_nonneg_right (hΦ'_bdd _).2 (abs_nonneg _))
      have hψσ_int : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * ψ (X s ω) * (σ s ω) ^ 2)
          (Ioc 0 t) nnvolume :=
        (hσsqω'.const_mul ((1 / 2) * max Bψ 0)).mono'
          (((hψ_cont.measurable.comp
            (hX_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable.const_mul
              (1 / 2)).mul hσsqω'.aestronglyMeasurable)
          (.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
              abs_of_nonneg (hψ_nn _), abs_of_nonneg (sq_nonneg _)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hψ_le _) (by norm_num))
              (sq_nonneg _))
      rw [integral_add hΦ'μ_int hψσ_int,
        show ∫ s in Ioc 0 t, (1 / 2 : ℝ) * ψ (X s ω) * (σ s ω) ^ 2 ∂nnvolume =
            (1 / 2 : ℝ) * ∫ s in Ioc 0 t, ψ (X s ω) * (σ s ω) ^ 2 ∂nnvolume by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring] at hΦt
      have hdiff_X : |X t ω - X 0 ω| ≤
          (∫ s in Ioc 0 t, |μ s ω| ∂nnvolume) + |hW.itoIntegral σ t ω| := by
        rw [show X t ω - X 0 ω = (∫ s in Ioc 0 t, μ s ω ∂nnvolume) + hW.itoIntegral σ t ω by
          linarith]
        exact (abs_add_le _ _).trans (add_le_add (abs_integral_le_integral_abs _) le_rfl)
      have hΦ_diff : Φ (X t ω) - Φ (X 0 ω) ≤
          I * ((∫ s in Ioc 0 t, |μ s ω| ∂nnvolume) + |hW.itoIntegral σ t ω|) :=
        (le_abs_self _).trans ((hΦ_lip _ _).trans (mul_le_mul_of_nonneg_left hdiff_X hI_nn))
      have hdrift_bd : -(∫ s in Ioc 0 t, deriv Φ (X s ω) * μ s ω ∂nnvolume) ≤
          I * ∫ s in Ioc 0 t, |μ s ω| ∂nnvolume := by
        have h1 : ∫ s in Ioc 0 t, |deriv Φ (X s ω) * μ s ω| ∂nnvolume ≤
            ∫ s in Ioc 0 t, I * |μ s ω| ∂nnvolume :=
          integral_mono (integrable_abs_of_integrable hΦ'μ_int)
            ((integrable_abs_of_integrable (hμω t)).const_mul I) fun s ↦ by
              rw [abs_mul, abs_of_nonneg (hΦ'_bdd _).1]
              exact mul_le_mul_of_nonneg_right (hΦ'_bdd _).2 (abs_nonneg _)
        rw [integral_const_mul] at h1
        linarith [neg_abs_le (∫ s in Ioc 0 t, deriv Φ (X s ω) * μ s ω ∂nnvolume),
          abs_integral_le_integral_abs (μ := nnvolume.restrict (Ioc 0 t))
            (fun s ↦ deriv Φ (X s ω) * μ s ω)]
      linarith
    have hiA := hμ_int_P.const_mul (2 * I); have hiB := hItoσ_int.const_mul I
    have hiAB : Integrable (fun ω ↦ 2 * I * (∫ s in Ioc 0 t, |μ s ω| ∂nnvolume) +
        I * |hW.itoIntegral σ t ω|) P := hiA.add hiB
    have hint_le := integral_mono_ae (hLHS_int.const_mul (1 / 2)) (hiAB.sub hItoΦ'_int) hpw
    dsimp only [Pi.sub_apply] at hint_le
    rw [integral_const_mul, integral_sub hiAB hItoΦ'_int, integral_add hiA hiB,
      integral_const_mul, integral_const_mul,
      hW.integral_itoIntegral_eq_zero hX.ae_continuous_W hΦ'σ_bi t, sub_zero] at hint_le
    have hle : ∫ ω, (∫ s in Ioc 0 t, ψ (X s ω) * (σ s ω) ^ 2 ∂nnvolume) ∂P ≤ K * I := by
      dsimp [K]; linarith
    have hLHS_eq : ∫⁻ x, ENNReal.ofReal (ψ x) ∂ν =
        ENNReal.ofReal (∫ ω, (∫ s in Ioc 0 t, ψ (X s ω) * (σ s ω) ^ 2 ∂nnvolume) ∂P) := by
      rw [hν_lintegral (fun x ↦ ENNReal.ofReal (ψ x))
          (ENNReal.continuous_ofReal.measurable.comp hψ_cont.measurable),
        ofReal_integral_eq_lintegral_ofReal hLHS_int
          (.of_forall fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (hψ_nn _) (sq_nonneg _))]
      refine lintegral_congr_ae (hψ_prod_int.prod_left_ae.mono fun ω hω ↦ ?_)
      dsimp only
      rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_of_timeMeasure hω)
        (.of_forall fun _ ↦ mul_nonneg (hψ_nn _) (sq_nonneg _))]
      exact lintegral_congr fun s ↦ (ENNReal.ofReal_mul (hψ_nn _)).symm
    rw [hLHS_eq,
      ← ofReal_integral_eq_lintegral_ofReal (hψ_cont.integrable_of_hasCompactSupport hψ_cs)
        (.of_forall hψ_nn), ← ENNReal.ofReal_mul hK_nn]
    exact ENNReal.ofReal_le_ofReal hle
  have hν_open (G : Set ℝ) (hG : IsOpen G) : ν G ≤ ENNReal.ofReal K * volume G := by
    let χ (k : ℕ) (x : ℝ) : ℝ := max 0 (min 1 ((k + 1 : ℝ) - |x|))
    have hχ_cont (k : ℕ) : Continuous (χ k) :=
      continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
    have hχ_nn (k : ℕ) (x : ℝ) : 0 ≤ χ k x := le_max_left _ _
    have hχ_le1 (k : ℕ) (x : ℝ) : χ k x ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hχ_mono : Monotone χ := fun m n hmn x ↦ max_le_max_left 0 (min_le_min_left 1 (by
      have : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hmn
      linarith))
    have hχ_cs (k : ℕ) : HasCompactSupport (χ k) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(k + 1 : ℝ)) (b := k + 1))
        fun x hx ↦ by
          by_contra hnot
          have habs : (k + 1 : ℝ) ≤ |x| := by
            rcases lt_or_ge x (-(k + 1 : ℝ)) with hlt | hge
            · rw [abs_of_neg (by linarith)]; linarith
            · have hgt : (k + 1 : ℝ) < x := lt_of_not_ge fun hle ↦ hnot ⟨hge, hle⟩
              rw [abs_of_pos (by linarith)]; linarith
          exact hx (max_eq_left ((min_le_right _ _).trans (by linarith)))
    let ψ (k : ℕ) (x : ℝ) : ℝ :=
      if G = univ then χ k x else min 1 ((k : ℝ) * Metric.infDist x Gᶜ) * χ k x
    have hψ_cont (k : ℕ) : Continuous (ψ k) := by
      dsimp [ψ]; split_ifs
      exacts [hχ_cont k, (continuous_const.min (continuous_const.mul
        (Metric.continuous_infDist_pt Gᶜ))).mul (hχ_cont k)]
    have hψ_nn (k : ℕ) (x : ℝ) : 0 ≤ ψ k x := by
      dsimp [ψ]; split_ifs
      exacts [hχ_nn k x, mul_nonneg (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg k)
        Metric.infDist_nonneg)) (hχ_nn k x)]
    have hψ_le1 (k : ℕ) (x : ℝ) : ψ k x ≤ 1 := by
      dsimp [ψ]; split_ifs
      exacts [hχ_le1 k x, (mul_le_mul (min_le_left _ _) (hχ_le1 k x) (hχ_nn k x)
        zero_le_one).trans_eq (mul_one 1)]
    have hψ_cs (k : ℕ) : HasCompactSupport (ψ k) := by
      dsimp [ψ]; split_ifs; exacts [hχ_cs k, (hχ_cs k).mul_left]
    have hψ_mono : Monotone ψ := fun m n hmn x ↦ by
      dsimp [ψ]; split_ifs
      exacts [hχ_mono hmn x, mul_le_mul (min_le_min_left 1 (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hmn) Metric.infDist_nonneg)) (hχ_mono hmn x) (hχ_nn m x)
        (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg))]
    have hsup (x : ℝ) : (⨆ k : ℕ, ENNReal.ofReal (ψ k x)) = G.indicator 1 x := by
      by_cases hx : x ∈ G
      · rw [indicator_of_mem hx, Pi.one_apply]
        refine le_antisymm (iSup_le fun k ↦ by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hψ_le1 k x)) ?_
        obtain ⟨k₁, hk₁⟩ := exists_nat_gt |x|
        by_cases hGu : G = univ
        · refine le_trans ?_ (le_iSup (fun k ↦ ENNReal.ofReal (ψ k x)) k₁)
          simp [ψ, χ, hGu, min_eq_left (show (1 : ℝ) ≤ (k₁ + 1 : ℝ) - |x| by linarith)]
        · have hd_pos : 0 < Metric.infDist x Gᶜ :=
            (hG.isClosed_compl.notMem_iff_infDist_pos (Set.nonempty_compl.mpr hGu)).mp
              (by simpa using hx)
          obtain ⟨k₂, hk₂⟩ := exists_nat_gt (Metric.infDist x Gᶜ)⁻¹
          let k : ℕ := max k₁ k₂
          refine le_trans ?_ (le_iSup (fun k ↦ ENNReal.ofReal (ψ k x)) k)
          have h1 : χ k x = 1 := by
            have hle : |x| < (k : ℝ) := hk₁.trans_le (by exact_mod_cast le_max_left k₁ k₂)
            dsimp [χ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
          have h2 : min 1 ((k : ℝ) * Metric.infDist x Gᶜ) = 1 :=
            min_eq_left ((inv_le_iff_one_le_mul₀ hd_pos).mp
              (hk₂.le.trans (by exact_mod_cast le_max_right k₁ k₂)))
          simp [ψ, hGu, h1, h2]
      · rw [indicator_of_notMem hx]
        refine le_antisymm (iSup_le fun k ↦ ?_) bot_le
        have hGu : G ≠ univ := fun h ↦ hx (h ▸ mem_univ x)
        simp [ψ, hGu, Metric.infDist_zero_of_mem (show x ∈ Gᶜ from hx)]
    have hmono_enn : Monotone (fun k x ↦ ENNReal.ofReal (ψ k x)) :=
      fun _ _ hmn x ↦ ENNReal.ofReal_le_ofReal (hψ_mono hmn x)
    have hmeas_enn (k : ℕ) : Measurable (fun x ↦ ENNReal.ofReal (ψ k x)) :=
      ENNReal.continuous_ofReal.measurable.comp (hψ_cont k).measurable
    calc ν G = ∫⁻ x, G.indicator 1 x ∂ν := (lintegral_indicator_one hG.measurableSet).symm
      _ = ∫⁻ x, (⨆ k : ℕ, ENNReal.ofReal (ψ k x)) ∂ν := lintegral_congr fun x ↦ (hsup x).symm
      _ = ⨆ k : ℕ, ∫⁻ x, ENNReal.ofReal (ψ k x) ∂ν := lintegral_iSup hmeas_enn hmono_enn
      _ ≤ ⨆ k : ℕ, ENNReal.ofReal K * ∫⁻ y, ENNReal.ofReal (ψ k y) :=
          iSup_mono fun k ↦ hν_cs (hψ_cont k) (hψ_nn k) (hψ_cs k)
      _ = ENNReal.ofReal K * ⨆ k : ℕ, ∫⁻ y, ENNReal.ofReal (ψ k y) :=
          (ENNReal.mul_iSup (ENNReal.ofReal K) _).symm
      _ = ENNReal.ofReal K * ∫⁻ y, (⨆ k : ℕ, ENNReal.ofReal (ψ k y)) := by
          rw [lintegral_iSup hmeas_enn hmono_enn]
      _ = ENNReal.ofReal K * ∫⁻ y, G.indicator 1 y := by congr 1; exact lintegral_congr hsup
      _ = ENNReal.ofReal K * volume G := by rw [lintegral_indicator_one hG.measurableSet]
  have hν_le : ν ≤ ENNReal.ofReal K • volume := by
    refine Measure.le_iff'.mpr fun A ↦ ?_
    rw [smul_apply, smul_eq_mul, Set.measure_eq_iInf_isOpen A volume]
    have : Nonempty {G : Set ℝ // A ⊆ G ∧ IsOpen G} := ⟨⟨univ, subset_univ A, isOpen_univ⟩⟩
    rw [show (⨅ (G : Set ℝ) (_ : A ⊆ G) (_ : IsOpen G), volume G) =
        ⨅ G : {G : Set ℝ // A ⊆ G ∧ IsOpen G}, volume G.1 by simp only [iInf_subtype, iInf_and],
      ENNReal.mul_iInf (by simp)]
    exact le_iInf fun ⟨G, hAG, hG⟩ ↦ (measure_mono hAG).trans (hν_open G hG)
  refine ⟨K, hK_nn, fun h hh ↦ ?_⟩
  rw [← hν_lintegral h hh]
  exact (lintegral_mono' hν_le le_rfl).trans_eq (by rw [lintegral_smul_measure, smul_eq_mul])

end OccupationMeasure

/-! ### 2. Global `L¹` second-derivative Itô formula -/

section GlobalACFormula

private lemma integrable_comp_sq_of_occupation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X σ : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) {K : ℝ} (hK_nn : 0 ≤ K)
    (hX_meas : Measurable (fun p : ℝ≥0 × Ω ↦ X p.1 p.2))
    (hσ_meas : Measurable (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2))
    (hocc : ∀ (h : ℝ → ℝ≥0∞), Measurable h →
      ∫⁻ ω, (∫⁻ s in Ioc 0 t, h (X s ω) * ENNReal.ofReal ((σ s ω) ^ 2) ∂nnvolume) ∂P ≤
        ENNReal.ofReal K * ∫⁻ y, h y)
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_int : Integrable h volume) :
    Integrable (fun p : ℝ≥0 × Ω ↦ h (X p.1 p.2) * (σ p.1 p.2) ^ 2) ((timeMeasure t).prod P) ∧
    ∫ ω, (∫ s in Ioc 0 t, |h (X s ω)| * (σ s ω) ^ 2 ∂nnvolume) ∂P ≤ K * ∫ y, |h y| := by
  have hmeas_prod : Measurable (fun p : ℝ≥0 × Ω ↦ h (X p.1 p.2) * (σ p.1 p.2) ^ 2) :=
    (hh_meas.comp hX_meas).mul (hσ_meas.pow_const 2)
  have hlin : ∫⁻ p, ‖h (X p.1 p.2) * (σ p.1 p.2) ^ 2‖ₑ ∂((timeMeasure t).prod P) ≤
      ENNReal.ofReal K * ∫⁻ y, ‖h y‖ₑ := by
    have h1 := hocc (fun y ↦ ‖h y‖ₑ) hh_meas.eNorm
    rw [timeMeasure_def, ← nnvolume_def,
      lintegral_prod_symm (f := fun p ↦ ‖h (X p.1 p.2) * (σ p.1 p.2) ^ 2‖ₑ)
        hmeas_prod.eNorm.aemeasurable]
    exact (lintegral_congr fun ω ↦ lintegral_congr fun s ↦ by
      rw [eNorm_mul, Real.eNorm_eq_ofReal (sq_nonneg (σ s ω))]).trans_le h1
  have hint : Integrable (fun p : ℝ≥0 × Ω ↦ h (X p.1 p.2) * (σ p.1 p.2) ^ 2)
      ((timeMeasure t).prod P) :=
    ⟨hmeas_prod.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr
      (hlin.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (hasFiniteIntegral_iff_eNorm.mp hh_int.2)))⟩
  have hint_abs : Integrable (fun ω ↦ ∫ s in Ioc 0 t, |h (X s ω)| * (σ s ω) ^ 2 ∂nnvolume) P :=
    (integral_prod_right_nnvolume hint.norm).congr (.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (σ s ω))])
  refine ⟨hint, ?_⟩
  have hL : ∫⁻ ω, ENNReal.ofReal (∫ s in Ioc 0 t, |h (X s ω)| * (σ s ω) ^ 2 ∂nnvolume) ∂P =
      ∫⁻ p, ‖h (X p.1 p.2) * (σ p.1 p.2) ^ 2‖ₑ ∂((timeMeasure t).prod P) := by
    rw [timeMeasure_def, ← nnvolume_def,
      lintegral_prod_symm (f := fun p ↦ ‖h (X p.1 p.2) * (σ p.1 p.2) ^ 2‖ₑ)
        hmeas_prod.eNorm.aemeasurable]
    refine lintegral_congr_ae (hint.norm.prod_left_ae.mono fun ω hω ↦ ?_)
    have hω' : IntegrableOn (fun s ↦ |h (X s ω)| * (σ s ω) ^ 2) (Ioc 0 t) nnvolume :=
      (integrableOn_of_timeMeasure hω).congr (.of_forall fun s ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (σ s ω))])
    dsimp only
    rw [ofReal_integral_eq_lintegral_ofReal hω'
      (.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    exact lintegral_congr fun s ↦ by
      rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal (sq_nonneg (σ s ω)),
        ENNReal.ofReal_mul (abs_nonneg _)]
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK_nn (integral_nonneg fun _ ↦ abs_nonneg _)),
    ENNReal.ofReal_mul hK_nn,
    ofReal_integral_eq_lintegral_ofReal hint_abs
      (.of_forall fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal (integrable_abs_of_integrable hh_int)
      (.of_forall fun _ ↦ abs_nonneg _), hL]
  exact hlin.trans_eq (congrArg (ENNReal.ofReal K * ·)
    (lintegral_congr fun y ↦ Real.eNorm_eq_ofReal_abs (h y)))

private lemma ito_global_of_integrable_secondDeriv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) (t : ℝ≥0) (hσ_bi : BrownianIntegrable ℱ P σ)
    (hμ_L1 : Integrable (fun p : ℝ≥0 × Ω ↦ |μ p.1 p.2|) ((timeMeasure t).prod P))
    (p c₀ c₁ : ℝ) {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g volume) :
    let F' : ℝ → ℝ := fun x ↦ c₁ + ∫ y in p..x, g y
    let F : ℝ → ℝ := fun x ↦ c₀ + ∫ u in p..x, F' u
    (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ g (X s ω) * (σ s ω) ^ 2) (Ioc 0 t) nnvolume) ∧
    (fun ω ↦ F (X t ω) - F (X 0 ω)) =ᵐ[P] fun ω ↦
      (∫ s in Ioc 0 t, (F' (X s ω) * μ s ω + (1 / 2) * g (X s ω) * (σ s ω) ^ 2) ∂nnvolume) +
        hX.isFilteredPreBrownian.itoIntegral (fun s ω' ↦ F' (X s ω') * σ s ω') t ω := by
  intro F' F
  have hW := hX.isFilteredPreBrownian
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨K, hK_nn, hocc⟩ := occupation_lintegral_le hX t hσ_bi hμ_L1
  have hσ_meas : Measurable (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2) :=
    (hσ_bi.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable
  have hX_meas : Measurable (fun p : ℝ≥0 × Ω ↦ X p.1 p.2) :=
    (hX.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
  have hg_prod := (integrable_comp_sq_of_occupation t hK_nn hX_meas hσ_meas hocc hg_meas hg_int).1
  have hg_ae_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ g (X s ω) * (σ s ω) ^ 2) (Ioc 0 t) nnvolume :=
    hg_prod.prod_left_ae.mono fun _ hω ↦ integrableOn_of_timeMeasure hω
  refine ⟨hg_ae_int, ?_⟩
  have hF'_cont : Continuous F' :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun _ _ ↦ hg_int.intervalIntegrable) p)
  have hF_cont : Continuous F :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b ↦ hF'_cont.intervalIntegrable a b) p)
  let B : ℝ := |c₁| + ∫ y, |g y|
  have hB_nn : 0 ≤ B := add_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hF'_bdd (x : ℝ) : |F' x| ≤ B :=
    (abs_add_le _ _).trans (add_le_add le_rfl (abs_intervalIntegral_le_integral_abs hg_int p x))
  have hF_lip (x y : ℝ) : |F x - F y| ≤ B * |x - y| := by
    have hsub : F x - F y = ∫ u in y..x, F' u := by
      dsimp [F]; linarith [intervalIntegral.integral_add_adjacent_intervals
        (hF'_cont.intervalIntegrable (μ := volume) p y)
        (hF'_cont.intervalIntegrable (μ := volume) y x)]
    rw [hsub]
    simpa only [Real.norm_eq_abs, mul_comm B] using
      intervalIntegral.norm_integral_le_of_norm_le_const (C := B) (a := y) (b := x) (f := F')
        fun u _ ↦ by simpa only [Real.norm_eq_abs] using hF'_bdd u
  have hF'σ_bi := brownianIntegrable_comp_mul_of_bdd hB_nn hF'_cont.measurable hF'_bdd
    hX.isStronglyPredictable_X hσ_bi
  have hμ_int_P : Integrable (fun ω ↦ ∫ s in Ioc 0 t, |μ s ω| ∂nnvolume) P :=
    integral_prod_right_nnvolume hμ_L1
  have hItoσ_int := integrable_abs_of_integrable
    ((hW.memLp_itoIntegral hX.ae_continuous_W hσ_bi t).integrable one_le_two)
  have hXdiff_le : ∀ᵐ ω ∂P, |X t ω - X 0 ω| ≤
      (∫ s in Ioc 0 t, |μ s ω| ∂nnvolume) + |hW.itoIntegral σ t ω| := by
    filter_upwards [hX.eq_indist,
      hW.localItoIntegral_eq_itoIntegral_indist hX.ae_continuous_W hσ_bi] with ω hXω hMσ
    have ht := hXω t; rw [hMσ t] at ht
    rw [show X t ω - X 0 ω = (∫ s in Ioc 0 t, μ s ω ∂nnvolume) + hW.itoIntegral σ t ω by linarith]
    exact (abs_add_le _ _).trans (add_le_add (abs_integral_le_integral_abs _) le_rfl)
  let D (ω : Ω) : ℝ := (F (X t ω) - F (X 0 ω)) -
    ((∫ s in Ioc 0 t, (F' (X s ω) * μ s ω + (1 / 2) * g (X s ω) * (σ s ω) ^ 2) ∂nnvolume) +
      hW.itoIntegral (fun s ω' ↦ F' (X s ω') * σ s ω') t ω)
  have hD_int : Integrable D P := by
    have hFX_int : Integrable (fun ω ↦ F (X t ω) - F (X 0 ω)) P :=
      ((hμ_int_P.add hItoσ_int).const_mul B).mono'
        (((hF_cont.measurable.comp ((hX.stronglyAdapted_X t).mono (ℱ.le t)).measurable).sub
          (hF_cont.measurable.comp
            ((hX.stronglyAdapted_X 0).mono (ℱ.le 0)).measurable)).aestronglyMeasurable)
        (hXdiff_le.mono fun ω hω ↦ by
          rw [Real.norm_eq_abs]; exact (hF_lip _ _).trans (mul_le_mul_of_nonneg_left hω hB_nn))
    have hF'μ_prod : Integrable (fun p : ℝ≥0 × Ω ↦ F' (X p.1 p.2) * μ p.1 p.2)
        ((timeMeasure t).prod P) :=
      (hμ_L1.const_mul B).mono'
        ((hF'_cont.measurable.comp hX_meas).aestronglyMeasurable.mul
          (hX.stronglyPredictable_drift.mono ℱ.predictable_le_prod).aestronglyMeasurable)
        (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hF'_bdd _) (abs_nonneg _))
    have hdrift_int : Integrable (fun ω ↦ ∫ s in Ioc 0 t,
        (F' (X s ω) * μ s ω + (1 / 2) * g (X s ω) * (σ s ω) ^ 2) ∂nnvolume) P :=
      (integral_prod_right_nnvolume (hF'μ_prod.add (hg_prod.const_mul (1 / 2)))).congr
        (.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
          simp only [Pi.add_apply]; ring)
    exact hFX_int.sub (hdrift_int.add
      ((hW.memLp_itoIntegral hX.ae_continuous_W hF'σ_bi t).integrable one_le_two))
  let Q : ℝ := ∫ p, (σ p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)
  let C : ℝ := 2 * (∫ ω, (∫ s in Ioc 0 t, |μ s ω| ∂nnvolume) ∂P) +
    (∫ ω, |hW.itoIntegral σ t ω| ∂P) + (1 / 2) * K + (1 + Q / 4)
  have hC_nn : 0 ≤ C := add_nonneg (add_nonneg (add_nonneg (mul_nonneg zero_le_two
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _))
    (integral_nonneg fun _ ↦ abs_nonneg _)) (mul_nonneg (by norm_num) hK_nn))
    (add_nonneg zero_le_one (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)))
  have hD_le (ε : ℝ) (hε : 0 < ε) : ∫ ω, |D ω| ∂P ≤ ε * C := by
    obtain ⟨gε, -, hgε_err, hgε_cont, hgε_int⟩ :=
      hg_int.exists_hasCompactSupport_integral_sub_le hε
    have hgε_err' : ∫ y, |g y - gε y| ≤ ε := by simpa only [Real.norm_eq_abs] using hgε_err
    have hgε_sub_int : Integrable (fun y ↦ gε y - g y) volume := hgε_int.sub hg_int
    let F'ε (x : ℝ) : ℝ := c₁ + ∫ y in p..x, gε y
    let Fε (x : ℝ) : ℝ := c₀ + ∫ u in p..x, F'ε u
    have hF'ε_hd (x : ℝ) : HasDerivAt F'ε (gε x) x :=
      (intervalIntegral.integral_hasDerivAt_right (hgε_cont.intervalIntegrable p x)
        (hgε_cont.stronglyMeasurableAtFilter _ _) hgε_cont.continuousAt).const_add c₁
    have hF'ε_cont : Continuous F'ε :=
      continuous_iff_continuousAt.mpr fun x ↦ (hF'ε_hd x).continuousAt
    have hFε_hd (x : ℝ) : HasDerivAt Fε (F'ε x) x :=
      (intervalIntegral.integral_hasDerivAt_right (hF'ε_cont.intervalIntegrable p x)
        (hF'ε_cont.stronglyMeasurableAtFilter _ _) hF'ε_cont.continuousAt).const_add c₀
    obtain ⟨hFε_cd, hdFε, hdFε''⟩ := contDiff_two_of_hasDerivAt hgε_cont hF'ε_hd hFε_hd
    have hF'_diff (x : ℝ) : |F'ε x - F' x| ≤ ε := by
      rw [show F'ε x - F' x = ∫ y in p..x, (gε y - g y) by
        dsimp [F'ε, F']; rw [add_sub_add_left_eq_sub, intervalIntegral.integral_sub
          (hgε_cont.intervalIntegrable p x) hg_int.intervalIntegrable]]
      have h2 : ∫ y, |gε y - g y| = ∫ y, |g y - gε y| :=
        integral_congr_ae (.of_forall fun _ ↦ abs_sub_comm _ _)
      linarith [abs_intervalIntegral_le_integral_abs hgε_sub_int p x]
    have hF_diff (x y : ℝ) : |(F x - F y) - (Fε x - Fε y)| ≤ ε * |x - y| := by
      have hsub : (F x - F y) - (Fε x - Fε y) = ∫ u in y..x, (F' u - F'ε u) := by
        have h1 : F x - F y = ∫ u in y..x, F' u := by
          dsimp [F]; linarith [intervalIntegral.integral_add_adjacent_intervals
            (hF'_cont.intervalIntegrable (μ := volume) p y)
            (hF'_cont.intervalIntegrable (μ := volume) y x)]
        have h2 : Fε x - Fε y = ∫ u in y..x, F'ε u := by
          dsimp [Fε]; linarith [intervalIntegral.integral_add_adjacent_intervals
            (hF'ε_cont.intervalIntegrable (μ := volume) p y)
            (hF'ε_cont.intervalIntegrable (μ := volume) y x)]
        rw [h1, h2, intervalIntegral.integral_sub (hF'_cont.intervalIntegrable y x)
          (hF'ε_cont.intervalIntegrable y x)]
      rw [hsub]
      simpa only [Real.norm_eq_abs, mul_comm ε] using
        intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) (a := y) (b := x)
          (f := fun u ↦ F' u - F'ε u) fun u _ ↦ by
            rw [Real.norm_eq_abs, abs_sub_comm]; exact hF'_diff u
    have hF'εσ_bi := brownianIntegrable_comp_mul_of_bdd (B := B + ε) (by linarith)
      hF'ε_cont.measurable
      (fun x ↦ by
        have := abs_add_le (F'ε x - F' x) (F' x); rw [sub_add_cancel] at this
        linarith [hF'_diff x, hF'_bdd x])
      hX.isStronglyPredictable_X hσ_bi
    have hdiff_bi := brownianIntegrable_comp_mul_of_bdd (f := fun x ↦ F'ε x - F' x) hε.le
      (hF'ε_cont.measurable.sub hF'_cont.measurable) hF'_diff hX.isStronglyPredictable_X hσ_bi
    obtain ⟨hg_diff_prod, hg_diff_le⟩ :=
      integrable_comp_sq_of_occupation t hK_nn hX_meas hσ_meas hocc
        (h := fun y ↦ gε y - g y) (hgε_cont.measurable.sub hg_meas) hgε_sub_int
    have hg_diff_int_P : Integrable
        (fun ω ↦ ∫ s in Ioc 0 t, |gε (X s ω) - g (X s ω)| * (σ s ω) ^ 2 ∂nnvolume) P :=
      (integral_prod_right_nnvolume hg_diff_prod.norm).congr (.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (σ s ω))])
    let Mdiff : Ω → ℝ := hW.itoIntegral (fun s ω ↦ (F'ε (X s ω) - F' (X s ω)) * σ s ω) t
    have hMdiff_lp : MemLp Mdiff 2 P := hW.memLp_itoIntegral hX.ae_continuous_W hdiff_bi t
    have hMdiff_sq : ∫ ω, (Mdiff ω) ^ 2 ∂P ≤ ε ^ 2 * Q := by
      dsimp [Mdiff, Q]
      rw [hW.integral_sq_itoIntegral hX.ae_continuous_W hdiff_bi t, ← integral_const_mul]
      refine integral_mono (hdiff_bi.memLp_timeMeasure t).integrable_sq
        ((hσ_bi.memLp_timeMeasure t).integrable_sq.const_mul (ε ^ 2)) fun p ↦ ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by
        nlinarith [sq_abs (F'ε (X p.1 p.2) - F' (X p.1 p.2)), hF'_diff (X p.1 p.2),
          abs_nonneg (F'ε (X p.1 p.2) - F' (X p.1 p.2))]) (sq_nonneg _)
    have hMdiff_L1 : ∫ ω, |Mdiff ω| ∂P ≤ ε * (1 + Q / 4) := by
      have hR : Integrable (fun ω ↦ ε + (Mdiff ω) ^ 2 / (4 * ε)) P :=
        (integrable_const ε).add (hMdiff_lp.integrable_sq.div_const (4 * ε))
      have h1 := integral_mono (integrable_abs_of_integrable (hMdiff_lp.integrable one_le_two))
        hR fun ω ↦ by
          have h2 := (le_div_iff₀' (by positivity : 0 < 4 * ε)).mpr
            (show 4 * ε * |Mdiff ω| ≤ 4 * ε ^ 2 + (Mdiff ω) ^ 2 by
              nlinarith [sq_nonneg (|Mdiff ω| - 2 * ε), sq_abs (Mdiff ω)])
          linarith [show (4 * ε ^ 2 + (Mdiff ω) ^ 2) / (4 * ε) =
            ε + (Mdiff ω) ^ 2 / (4 * ε) by field_simp]
      rw [integral_add (integrable_const ε) (hMdiff_lp.integrable_sq.div_const (4 * ε)),
        integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
        integral_div] at h1
      have h2 : (∫ ω, (Mdiff ω) ^ 2 ∂P) / (4 * ε) ≤ ε * (Q / 4) := by
        rw [div_le_iff₀ (by positivity : 0 < 4 * ε)]
        linarith [show ε * (Q / 4) * (4 * ε) = ε ^ 2 * Q by ring]
      linarith
    have hsub_eq : (fun s ω ↦ F'ε (X s ω) * σ s ω) - (fun s ω ↦ F' (X s ω) * σ s ω) =
        fun s ω ↦ (F'ε (X s ω) - F' (X s ω)) * σ s ω := by
      ext s ω; simp [Pi.sub_apply, sub_mul]
    have hpw : ∀ᵐ ω ∂P, |D ω| ≤
        2 * ε * (∫ s in Ioc 0 t, |μ s ω| ∂nnvolume) + ε * |hW.itoIntegral σ t ω| +
          (1 / 2) * (∫ s in Ioc 0 t, |gε (X s ω) - g (X s ω)| * (σ s ω) ^ 2 ∂nnvolume) +
          |Mdiff ω| := by
      filter_upwards [(hX.comp_contDiff hFε_cd).eq_indist,
        hW.localItoIntegral_eq_itoIntegral_indist hX.ae_continuous_W hF'εσ_bi,
        hW.itoIntegral_sub_indist hX.ae_continuous_W hF'εσ_bi hF'σ_bi,
        hXdiff_le, hX.ae_integrableOn_drift, hg_ae_int,
        (hX.comp_contDiff hFε_cd).ae_integrableOn_drift, hg_diff_prod.norm.prod_left_ae]
        with ω hεω hMε hsubω hXd hμω hgω hεint hgdω
      have htε := hεω t; simp only [hdFε, hdFε''] at htε; rw [hMε t] at htε
      have hD_eq : D ω = ((F (X t ω) - F (X 0 ω)) - (Fε (X t ω) - Fε (X 0 ω))) +
          ((∫ s in Ioc 0 t, (F'ε (X s ω) * μ s ω + (1 / 2) * gε (X s ω) * (σ s ω) ^ 2) ∂nnvolume) -
            (∫ s in Ioc 0 t, (F' (X s ω) * μ s ω + (1 / 2) * g (X s ω) * (σ s ω) ^ 2) ∂nnvolume)) +
          Mdiff ω := by
        have hM : hW.itoIntegral (fun s ω' ↦ F'ε (X s ω') * σ s ω') t ω -
            hW.itoIntegral (fun s ω' ↦ F' (X s ω') * σ s ω') t ω = Mdiff ω := by
          have h := hsubω t; simp only [Pi.sub_apply] at h; rw [← h, hsub_eq]
        dsimp [D]; linarith
      have hF'μ_int : IntegrableOn (fun s ↦ F' (X s ω) * μ s ω) (Ioc 0 t) nnvolume :=
        ((hμω t).norm.const_mul B).mono'
          ((hF'_cont.measurable.comp
            (hX_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable.mul
            (hμω t).aestronglyMeasurable)
          (.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hF'_bdd _) (abs_nonneg _))
      have hFint : IntegrableOn (fun s ↦ F' (X s ω) * μ s ω + (1 / 2) * g (X s ω) * (σ s ω) ^ 2)
          (Ioc 0 t) nnvolume :=
        hF'μ_int.add (by simpa only [IntegrableOn, mul_assoc] using hgω.const_mul (1 / 2))
      have hεint' : IntegrableOn (fun s ↦ F'ε (X s ω) * μ s ω + (1 / 2) * gε (X s ω) * (σ s ω) ^ 2)
          (Ioc 0 t) nnvolume := by simpa only [hdFε, hdFε''] using hεint t
      have hgdω' : IntegrableOn (fun s ↦ |gε (X s ω) - g (X s ω)| * (σ s ω) ^ 2)
          (Ioc 0 t) nnvolume :=
        (integrableOn_of_timeMeasure hgdω).congr (.of_forall fun s ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (σ s ω))])
      have hsub_int :
          (∫ s in Ioc 0 t, (F'ε (X s ω) * μ s ω + (1 / 2) * gε (X s ω) * (σ s ω) ^ 2) ∂nnvolume) -
          (∫ s in Ioc 0 t, (F' (X s ω) * μ s ω + (1 / 2) * g (X s ω) * (σ s ω) ^ 2) ∂nnvolume) =
          ∫ s in Ioc 0 t, ((F'ε (X s ω) - F' (X s ω)) * μ s ω +
            (1 / 2) * (gε (X s ω) - g (X s ω)) * (σ s ω) ^ 2) ∂nnvolume := by
        rw [← integral_sub hεint' hFint]
        exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
      have hsub_integrable : IntegrableOn (fun s ↦ (F'ε (X s ω) - F' (X s ω)) * μ s ω +
          (1 / 2) * (gε (X s ω) - g (X s ω)) * (σ s ω) ^ 2) (Ioc 0 t) nnvolume :=
        (hεint'.sub hFint).congr (.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)
      have hInt_bd :
          |∫ s in Ioc 0 t, ((F'ε (X s ω) - F' (X s ω)) * μ s ω +
            (1 / 2) * (gε (X s ω) - g (X s ω)) * (σ s ω) ^ 2) ∂nnvolume| ≤
          ε * (∫ s in Ioc 0 t, |μ s ω| ∂nnvolume) +
            (1 / 2) * (∫ s in Ioc 0 t, |gε (X s ω) - g (X s ω)| * (σ s ω) ^ 2 ∂nnvolume) := by
        have hR : IntegrableOn (fun s ↦ ε * |μ s ω| +
            (1 / 2) * (|gε (X s ω) - g (X s ω)| * (σ s ω) ^ 2)) (Ioc 0 t) nnvolume :=
          ((integrable_abs_of_integrable (hμω t)).const_mul ε).add (hgdω'.const_mul (1 / 2))
        have h2 := (abs_integral_le_integral_abs _).trans <|
          integral_mono (integrable_abs_of_integrable hsub_integrable) hR fun s ↦ by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hF'_diff _) (abs_nonneg _)
            · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
                abs_of_nonneg (sq_nonneg (σ s ω)), mul_assoc]
        rwa [integral_add ((integrable_abs_of_integrable (hμω t)).const_mul ε)
          (hgdω'.const_mul (1 / 2)), integral_const_mul, integral_const_mul] at h2
      have hterm1 : |(F (X t ω) - F (X 0 ω)) - (Fε (X t ω) - Fε (X 0 ω))| ≤
          ε * (∫ s in Ioc 0 t, |μ s ω| ∂nnvolume) + ε * |hW.itoIntegral σ t ω| := by
        linarith [(hF_diff _ _).trans (mul_le_mul_of_nonneg_left hXd hε.le)]
      rw [hD_eq, hsub_int]
      linarith [abs_add_le (((F (X t ω) - F (X 0 ω)) - (Fε (X t ω) - Fε (X 0 ω))) +
        ∫ s in Ioc 0 t, ((F'ε (X s ω) - F' (X s ω)) * μ s ω +
          (1 / 2) * (gε (X s ω) - g (X s ω)) * (σ s ω) ^ 2) ∂nnvolume) (Mdiff ω),
        abs_add_le ((F (X t ω) - F (X 0 ω)) - (Fε (X t ω) - Fε (X 0 ω)))
          (∫ s in Ioc 0 t, ((F'ε (X s ω) - F' (X s ω)) * μ s ω +
            (1 / 2) * (gε (X s ω) - g (X s ω)) * (σ s ω) ^ 2) ∂nnvolume)]
    have hi1 := hμ_int_P.const_mul (2 * ε); have hi2 := hItoσ_int.const_mul ε
    have hi3 := hg_diff_int_P.const_mul (1 / 2)
    have hi4 := integrable_abs_of_integrable (hMdiff_lp.integrable one_le_two)
    have hi12 : Integrable (fun ω ↦ 2 * ε * (∫ s in Ioc 0 t, |μ s ω| ∂nnvolume) +
        ε * |hW.itoIntegral σ t ω|) P := hi1.add hi2
    have hi123 : Integrable (fun ω ↦ 2 * ε * (∫ s in Ioc 0 t, |μ s ω| ∂nnvolume) +
        ε * |hW.itoIntegral σ t ω| +
        (1 / 2) * (∫ s in Ioc 0 t, |gε (X s ω) - g (X s ω)| * (σ s ω) ^ 2 ∂nnvolume)) P :=
      hi12.add hi3
    have hmain := integral_mono_ae (integrable_abs_of_integrable hD_int) (hi123.add hi4) hpw
    dsimp only [Pi.add_apply] at hmain
    rw [integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul] at hmain
    have hg_diff_le' : ∫ ω, (∫ s in Ioc 0 t, |gε (X s ω) - g (X s ω)| * (σ s ω) ^ 2 ∂nnvolume) ∂P ≤
        K * ε :=
      hg_diff_le.trans (by
        rw [integral_congr_ae (.of_forall fun _ ↦ abs_sub_comm _ _)]
        exact mul_le_mul_of_nonneg_left hgε_err' hK_nn)
    dsimp [C]; linarith
  have hD_zero : ∫ ω, |D ω| ∂P = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ abs_nonneg _)
    by_contra hpos; push Not at hpos
    have hC1 : 0 < C + 1 := by linarith
    have hle := hD_le ((∫ ω, |D ω| ∂P) / (2 * (C + 1))) (by positivity)
    have hlt : (∫ ω, |D ω| ∂P) / (2 * (C + 1)) * C < ∫ ω, |D ω| ∂P := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (C + 1))]; nlinarith
    linarith
  exact ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
    (integrable_abs_of_integrable hD_int)).mp hD_zero).mono fun ω hω ↦ by
      have h0 : D ω = 0 := abs_eq_zero.mp hω; dsimp [D] at h0; linarith

end GlobalACFormula

/-! ### 3. Joint localization and compact rational interval coverings -/

section LocalizationHelpers

private lemma exists_joint_localizing_sequence {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ τ P ∧
      (∀ k, BrownianIntegrable ℱ P (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ k ω then σ s ω else 0)) ∧
      (∀ k (t : ℝ≥0), Integrable (fun p : ℝ≥0 × Ω ↦
        |if (p.1 : WithTop ℝ≥0) ≤ τ k p.2 then μ p.1 p.2 else 0|) ((timeMeasure t).prod P)) := by
  have : IsProbabilityMeasure P := (hX.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.sqrt |μ s ω| + |σ s ω|
  have hH_loc : LocallyBrownianIntegrable ℱ P H := by
    refine ⟨((Real.continuous_sqrt.comp continuous_abs).comp_stronglyMeasurable
      hX.stronglyPredictable_drift).add (continuous_abs.comp_stronglyMeasurable
      hX.locallyBrownianIntegrable_diff.isStronglyPredictable), ?_⟩
    filter_upwards [hX.ae_integrableOn_drift, hX.locallyBrownianIntegrable_diff.ae_memLp]
      with ω hμω hσω T
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have hσω' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 T)) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hσω T
    have hsqrt_lp : MemLp (fun s ↦ Real.sqrt |μ s ω|) 2 (nnvolume.restrict (Ioc 0 T)) :=
      (memLp_two_iff_integrable_sq ((Real.continuous_sqrt.comp
        continuous_abs).comp_aestronglyMeasurable (hμω T).aestronglyMeasurable)).mpr <|
        (integrable_abs_of_integrable (hμω T)).congr
          (.of_forall fun s ↦ (Real.sq_sqrt (abs_nonneg (μ s ω))).symm)
    exact hsqrt_lp.add (hσω'.norm.ae_eq (.of_forall fun _ ↦ Real.norm_eq_abs _))
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hH_loc.exists_isLocalizingSequence_brownianIntegrable
  refine ⟨τ, hτ_loc, fun k ↦ ?_, fun k t ↦ ?_⟩
  · have hσk_pred := hX.locallyBrownianIntegrable_diff.isStronglyPredictable.ite_le
      (hτ_loc.isStoppingTime k)
    refine ⟨hσk_pred, fun T ↦ ((hτ_bi k).memLp T).mono
      (hσk_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
    by_cases h : (p.1 : WithTop ℝ≥0) ≤ τ k p.2
    · simp only [Function.uncurry, H, h, ↓reduceIte, Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))]
      linarith [Real.sqrt_nonneg |μ p.1 p.2|]
    · simp only [Function.uncurry, H, h, ↓reduceIte, le_rfl]
  · have hμk_pred := hX.stronglyPredictable_drift.ite_le (hτ_loc.isStoppingTime k)
    refine ((hτ_bi k).memLp_timeMeasure t).integrable_sq.mono'
      (continuous_abs.comp_aestronglyMeasurable
        (hμk_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable)
      (.of_forall fun p ↦ ?_)
    by_cases h : (p.1 : WithTop ℝ≥0) ≤ τ k p.2
    · simp only [Function.uncurry, H, h, ↓reduceIte, Real.norm_eq_abs, abs_abs]
      nlinarith [Real.sq_sqrt (abs_nonneg (μ p.1 p.2)), Real.sqrt_nonneg |μ p.1 p.2|,
        abs_nonneg (σ p.1 p.2)]
    · simp only [Function.uncurry, H, h, ↓reduceIte, Real.norm_eq_abs, abs_zero,
        zero_pow two_ne_zero, le_rfl]

private lemma exists_rat_Icc_subset {U : Set ℝ} (hU : IsOpen U) {γ : ℝ≥0 → ℝ}
    (hγ : Continuous γ) (hγU : ∀ s, γ s ∈ U) (t : ℝ≥0) :
    ∃ p q : ℚ, (p : ℝ) < q ∧ Icc (p : ℝ) q ⊆ U ∧ ∀ s ∈ Icc 0 t, γ s ∈ Icc (p : ℝ) q := by
  have hne : (Icc (0 : ℝ≥0) t).Nonempty := ⟨0, le_rfl, zero_le⟩
  obtain ⟨s_min, -, hmin⟩ := isCompact_Icc.exists_isMinOn hne hγ.continuousOn
  obtain ⟨s_max, hs_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hγ.continuousOn
  have hmM : γ s_min ≤ γ s_max := hmin hs_max
  have hIcc_U : Icc (γ s_min) (γ s_max) ⊆ U := fun y hy ↦ by
    rcases le_total s_min s_max with hle | hle
    · obtain ⟨s, -, rfl⟩ := intermediate_value_Icc hle (hγ.continuousOn.mono (subset_univ _)) hy
      exact hγU s
    · obtain ⟨s, -, rfl⟩ := intermediate_value_Icc' hle (hγ.continuousOn.mono (subset_univ _)) hy
      exact hγU s
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hU (γ s_min) (hγU s_min)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hU (γ s_max) (hγU s_max)
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self (γ s_min) hδ₁)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (γ s_max) hδ₂)
  refine ⟨p, q, hp2.trans_le (hmM.trans_lt hq1).le, fun y hy ↦ ?_,
    fun s hs ↦ ⟨hp2.le.trans (hmin hs), (hmax hs).trans hq1.le⟩⟩
  rcases lt_or_ge y (γ s_min) with hlt | hge
  · exact hball₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith [hy.1])
  · rcases le_or_gt y (γ s_max) with hle | hgt
    · exact hIcc_U ⟨hge, hle⟩
    · exact hball₂ (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith [hy.2])

private lemma acDerivOn_ext_eqOn {U : Set ℝ} {F g : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hpqU : Icc p q ⊆ U) (hF_diff : ∀ x ∈ U, DifferentiableAt ℝ F x)
    (hF'_ac : AbsolutelyContinuousOnInterval (deriv F) p q)
    (hg_meas : Measurable g) (hg_ae : g =ᵐ[volume.restrict U] deriv (deriv F)) :
    let g_ext : ℝ → ℝ := (Icc p q).indicator g
    let F'_ext : ℝ → ℝ := fun x ↦ deriv F p + ∫ y in p..x, g_ext y
    let F_ext : ℝ → ℝ := fun x ↦ F p + ∫ u in p..x, F'_ext u
    Integrable g_ext volume ∧ Measurable g_ext ∧
    (∀ x ∈ Icc p q, F_ext x = F x ∧ F'_ext x = deriv F x ∧ g_ext x = g x) := by
  intro g_ext F'_ext F_ext
  have hg_ae_Icc : g =ᵐ[volume.restrict (Icc p q)] deriv (deriv F) :=
    ae_mono (Measure.restrict_mono hpqU le_rfl) hg_ae
  have hg_ext_int : Integrable g_ext volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (((hF'_ac.intervalIntegrable_deriv).1.congr_set_ae Ioc_ae_eq_Icc.symm).congr_fun_ae
        hg_ae_Icc.symm)
  have hF'_eq (x : ℝ) (hx : x ∈ Icc p q) : F'_ext x = deriv F x := by
    dsimp [F'_ext]
    have hsub : Icc p x ⊆ Icc p q := Icc_subset_Icc_right hx.2
    have h1 : ∫ y in p..x, g_ext y = ∫ y in p..x, deriv (deriv F) y := by
      rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have h2 := ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans hsub) le_rfl) hg_ae_Icc
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h2] with y hy hmem
      dsimp [g_ext]; rw [indicator_of_mem (hsub (Ioc_subset_Icc_self hmem)), hy hmem]
    have hac_px := hF'_ac.mono (by rw [uIcc_of_le hx.1, uIcc_of_le hpq]; exact hsub)
    rw [h1, hac_px.integral_deriv_eq_sub]; ring
  have hF_eq (x : ℝ) (hx : x ∈ Icc p q) : F_ext x = F x := by
    dsimp [F_ext]
    have h1 : ∫ u in p..x, F'_ext u = ∫ u in p..x, deriv F u :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le hx.1] at hu; exact hF'_eq u ⟨hu.1, hu.2.trans hx.2⟩
    have h2 : ∫ u in p..x, deriv F u = F x - F p :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ by
          rw [uIcc_of_le hx.1] at hu
          exact (hF_diff u (hpqU ⟨hu.1, hu.2.trans hx.2⟩)).hasDerivAt)
        ((hF'_ac.continuousOn.mono (by
          rw [uIcc_of_le hpq, uIcc_of_le hx.1]
          exact Icc_subset_Icc_right hx.2)).intervalIntegrable)
    rw [h1, h2]; ring
  exact ⟨hg_ext_int, hg_meas.indicator measurableSet_Icc,
    fun x hx ↦ ⟨hF_eq x hx, hF'_eq x hx, indicator_of_mem hx g⟩⟩

private lemma ae_acDerivOn_regularity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) {U : Set ℝ} (hU : IsOpen U) {F g : ℝ → ℝ}
    (hF_diff : ∀ x ∈ U, DifferentiableAt ℝ F x)
    (hF'_ac : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → AbsolutelyContinuousOnInterval (deriv F) a b)
    (hg_meas : Measurable g) (hg_ae : g =ᵐ[volume.restrict U] deriv (deriv F))
    (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U) :
    IsStronglyPredictable ℱ (fun s ω ↦ deriv F (X s ω)) ∧
    IsStronglyPredictable ℱ (fun s ω ↦ g (X s ω)) ∧
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ deriv F (X s ω) * σ s ω) ∧
    (∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ deriv F (X s ω) * μ s ω +
      (1 / 2) * g (X s ω) * (σ s ω) ^ 2) (Ioc 0 T) nnvolume) := by
  have : IsProbabilityMeasure P := (hX.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨τ, hτ_loc, hσ_bi, hμ_L1⟩ := exists_joint_localizing_sequence hX
  have hF'_pred : IsStronglyPredictable ℱ (fun s ω ↦ deriv F (X s ω)) :=
    ((measurable_deriv F).comp hX.isStronglyPredictable_X.measurable).stronglyMeasurable
  have hg_pred : IsStronglyPredictable ℱ (fun s ω ↦ g (X s ω)) :=
    (hg_meas.comp hX.isStronglyPredictable_X.measurable).stronglyMeasurable
  have hF'_bdd : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |deriv F (X s ω)| ≤ C := by
    filter_upwards [hX.ae_continuous_X, hXU] with ω hcX hUω T
    obtain ⟨p, q, hpq, hpqU, hmem⟩ := exists_rat_Icc_subset hU hcX hUω T
    obtain ⟨C, hC⟩ := (hF'_ac (p : ℝ) (q : ℝ) hpq.le hpqU).exists_bound
    exact ⟨C, fun s hs ↦ by
      simpa only [Real.norm_eq_abs] using
        hC (X s ω) (by rw [uIcc_of_le hpq.le]; exact hmem s ⟨zero_le, hs.2⟩)⟩
  have hF'σ_loc : LocallyBrownianIntegrable ℱ P (fun s ω ↦ deriv F (X s ω) * σ s ω) := by
    refine ⟨hF'_pred.mul hX.locallyBrownianIntegrable_diff.isStronglyPredictable, ?_⟩
    filter_upwards [hF'_bdd, hX.locallyBrownianIntegrable_diff.ae_memLp] with ω hfb hm T
    obtain ⟨C, hC⟩ := hfb T
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have hm' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 T)) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hm T
    refine (hm'.const_mul (max C 0)).mono
      ((((hF'_pred.mul hX.locallyBrownianIntegrable_diff.isStronglyPredictable).mono
        ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right C 0)]
        exact mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (abs_nonneg _))
  have hF'μ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ deriv F (X s ω) * μ s ω)
      (Ioc 0 T) nnvolume := by
    filter_upwards [hF'_bdd, hX.ae_integrableOn_drift] with ω hfb hμi T
    obtain ⟨C, hC⟩ := hfb T
    refine ((hμi T).norm.const_mul (max C 0)).mono'
      ((((hF'_pred.mul hX.stronglyPredictable_drift).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (abs_nonneg _))
  let ι := {pq : ℚ × ℚ // (pq.1 : ℝ) < pq.2 ∧ Icc (pq.1 : ℝ) pq.2 ⊆ U}
  have hstep (idx : ι) (k N : ℕ) := by
    obtain ⟨hg_ext_int, hg_ext_meas, -⟩ :=
      acDerivOn_ext_eqOn idx.2.1.le idx.2.2 hF_diff (hF'_ac _ _ idx.2.1.le idx.2.2) hg_meas hg_ae
    exact (ito_global_of_integrable_secondDeriv
      (hX.stoppedProcess (hτ_loc.isStoppingTime k)) (N : ℝ≥0) (hσ_bi k) (hμ_L1 k (N : ℝ≥0))
      (idx.1.1 : ℝ) (F (idx.1.1 : ℝ)) (deriv F (idx.1.1 : ℝ)) hg_ext_meas hg_ext_int).1
  have hgσ2_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ g (X s ω) * (σ s ω) ^ 2) (Ioc 0 T) nnvolume := by
    filter_upwards [hX.ae_continuous_X, hXU, hτ_loc.tendsto_top,
      ae_all_iff.mpr fun p : ι × ℕ × ℕ ↦ hstep p.1 p.2.1 p.2.2] with ω hcX hUω htop hint T
    obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
    have hTN : T ≤ (N : ℝ≥0) := by exact_mod_cast hN
    obtain ⟨k, hk⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (N : ℝ≥0)))).exists
    obtain ⟨p, q, hpq, hpqU, hmem⟩ := exists_rat_Icc_subset hU hcX hUω (N : ℝ≥0)
    have hint' := (hint (⟨(p, q), hpq, hpqU⟩, k, N)).mono_set (Ioc_subset_Ioc_right hTN)
    dsimp only at hint'
    refine hint'.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    have hsle : (s : WithTop ℝ≥0) ≤ τ k ω := (WithTop.coe_le_coe.mpr (hs.2.trans hTN)).trans hk.le
    dsimp only
    rw [stoppedProcess_eq_of_le hsle, ite_eq_left hsle,
      indicator_of_mem (hmem s ⟨zero_le, hs.2.trans hTN⟩)]
  refine ⟨hF'_pred, hg_pred, hF'σ_loc, ?_⟩
  filter_upwards [hF'μ_int, hgσ2_int] with _ i1 i2 T
  exact (i1 T).add (by simpa only [IntegrableOn, mul_assoc] using (i2 T).const_mul (1 / 2))

end LocalizationHelpers

/-! ### 4. Public generalized one-dimensional Itô formulas -/

namespace ProbabilityTheory

section GeneralizedItoPublic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}

/-- **Occupation-time null-set congruence for continuous Brownian Itô processes**: if `X` takes
values in an open set `U ⊆ ℝ` almost surely and measurable functions `g₁, g₂ : ℝ → ℝ` agree
Lebesgue-almost everywhere on `U`, then their quadratic-variation integrals
`∫_0^t g₁(X_s) σ_s^2 ds` and `∫_0^t g₂(X_s) σ_s^2 ds` coincide for all `t : ℝ≥0` simultaneously,
`P`-almost surely. -/
theorem IsItoProcess.ae_integral_congr_of_ae_eq_on (hX : IsItoProcess ℱ W P X μ σ)
    {U : Set ℝ} (hU : IsOpen U) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U)
    (hg : g₁ =ᵐ[volume.restrict U] g₂) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∫ s in Ioc 0 t, g₁ (X s ω) * (σ s ω) ^ 2 ∂nnvolume) =
        ∫ s in Ioc 0 t, g₂ (X s ω) * (σ s ω) ^ 2 ∂nnvolume := by
  obtain ⟨τ, hτ_loc, hσ_bi, hμ_L1⟩ := exists_joint_localizing_sequence hX
  let N : Set ℝ := U ∩ {x : ℝ | g₁ x ≠ g₂ x}
  have hne_meas : MeasurableSet {x : ℝ | g₁ x ≠ g₂ x} := (measurableSet_eq_fun hg₁ hg₂).compl
  have hN_meas : MeasurableSet N := hU.measurableSet.inter hne_meas
  have hN_vol : volume N = 0 := by
    have h1 : volume.restrict U {x : ℝ | g₁ x ≠ g₂ x} = 0 := ae_iff.mp hg
    rwa [Measure.restrict_apply hne_meas, inter_comm] at h1
  have hzero (k n : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 (n : ℝ≥0))),
      N.indicator (1 : ℝ → ℝ≥0∞) (MeasureTheory.stoppedProcess X (τ k) s ω) *
        ENNReal.ofReal ((if (s : WithTop ℝ≥0) ≤ τ k ω then σ s ω else 0) ^ 2) = 0 := by
    obtain ⟨K, -, hocc⟩ := occupation_lintegral_le (hX.stoppedProcess (hτ_loc.isStoppingTime k))
      (n : ℝ≥0) (hσ_bi k) (hμ_L1 k (n : ℝ≥0))
    have hlin0 := le_antisymm ((hocc (N.indicator 1) (measurable_const.indicator hN_meas)).trans_eq
      (by rw [lintegral_indicator_one hN_meas, hN_vol, mul_zero])) zero_le
    have hXk_meas := ((hX.stoppedProcess (hτ_loc.isStoppingTime k)).isStronglyPredictable_X.mono
      ℱ.predictable_le_prod).measurable
    have hσk_meas := ((hσ_bi k).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable
    have hprod_meas :=
      (((measurable_const : Measurable (1 : ℝ → ℝ≥0∞)).indicator hN_meas).comp hXk_meas).mul
        (ENNReal.continuous_ofReal.measurable.comp (hσk_meas.pow_const 2))
    refine ((lintegral_eq_zero_iff (Measurable.lintegral_prod_left' hprod_meas)).mp hlin0).mono
      fun _ hω ↦ (lintegral_eq_zero_iff
        (hprod_meas.comp (measurable_id.prodMk measurable_const))).mp hω
  filter_upwards [hXU, hτ_loc.tendsto_top,
    ae_all_iff.mpr fun p : ℕ × ℕ ↦ hzero p.1 p.2] with ω hUω htop hz t
  obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
  have htn : t ≤ (n : ℝ≥0) := by exact_mod_cast hn
  obtain ⟨k, hk⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (n : ℝ≥0)))).exists
  have hzkn := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right htn) le_rfl) (hz (k, n))
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hzkn] with s hs hst
  have hsle : (s : WithTop ℝ≥0) ≤ τ k ω := (WithTop.coe_le_coe.mpr (hst.2.trans htn)).trans hk.le
  have hs' := hs hst; rw [stoppedProcess_eq_of_le hsle, ite_eq_left hsle] at hs'
  rcases mul_eq_zero.mp hs' with h1 | h2
  · by_cases hmem : X s ω ∈ N
    · rw [indicator_of_mem hmem, Pi.one_apply] at h1; exact absurd h1 one_ne_zero
    · rw [show g₁ (X s ω) = g₂ (X s ω) by by_contra hne; exact hmem ⟨hUω s, hne⟩]
  · rw [show (σ s ω) ^ 2 = 0 from le_antisymm (ENNReal.ofReal_eq_zero.mp h2) (sq_nonneg _),
      mul_zero, mul_zero]

/-- **Generalized one-dimensional Itô formula on an open set `U ⊆ ℝ` (indistinguishability form,
arbitrary measurable a.e. second derivative)**: if `X` is a continuous Brownian Itô process taking
values in an open set `U ⊆ ℝ` almost surely, `F : ℝ → ℝ` is differentiable on `U` with `deriv F`
absolutely continuous on every compact interval `[a, b] ⊆ U`, and `g : ℝ → ℝ` is measurable with
`g =ᵐ[volume.restrict U] deriv (deriv F)`, then `F ∘ X` satisfies
$$F(X_t) = F(X_0) + \int_0^t \bigl(F'(X_s)\mu_s + \tfrac{1}{2} g(X_s)\sigma_s^2\bigr)\,ds
  + \int_0^t F'(X_s)\sigma_s\,dW_s$$
up to `P`-indistinguishability. -/
theorem IsItoProcess.comp_acDerivOn_indist_of_ae_eq (hX : IsItoProcess ℱ W P X μ σ)
    {U : Set ℝ} (hU : IsOpen U) {F g : ℝ → ℝ}
    (hF_diff : ∀ x ∈ U, DifferentiableAt ℝ F x)
    (hF'_ac : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → AbsolutelyContinuousOnInterval (deriv F) a b)
    (hg_meas : Measurable g) (hg_ae : g =ᵐ[volume.restrict U] deriv (deriv F))
    (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U) :
    (fun t ω ↦ F (X t ω)) ≡ᵐ[P] fun t ω ↦
      F (X 0 ω) +
        (∫ s in Ioc 0 t, (deriv F (X s ω) * μ s ω +
          (1 / 2) * g (X s ω) * (σ s ω) ^ 2) ∂nnvolume) +
        hX.isFilteredPreBrownian.localItoIntegral (fun s ω ↦ deriv F (X s ω) * σ s ω) t ω := by
  have hW := hX.isFilteredPreBrownian
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨τ, hτ_loc, hσ_bi, hμ_L1⟩ := exists_joint_localizing_sequence hX
  obtain ⟨-, -, hF'σ_loc, hdrift_int⟩ :=
    ae_acDerivOn_regularity hX hU hF_diff hF'_ac hg_meas hg_ae hXU
  have hF_contOn : ContinuousOn F U := fun x hx ↦ (hF_diff x hx).continuousAt.continuousWithinAt
  have hFX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ F (X t ω)) := by
    filter_upwards [hX.ae_continuous_X, hXU] with _ hcX hUω
    exact hF_contOn.comp_continuous hcX hUω
  have hRHS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ F (X 0 ω) +
      (∫ s in Ioc 0 t, (deriv F (X s ω) * μ s ω +
        (1 / 2) * g (X s ω) * (σ s ω) ^ 2) ∂nnvolume) +
      hW.localItoIntegral (fun s ω ↦ deriv F (X s ω) * σ s ω) t ω) := by
    filter_upwards [hdrift_int, hW.ae_continuous_localItoIntegral hX.ae_continuous_W hF'σ_loc]
      with _ hi hcI
    exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hi)).add hcI
  rw [indist_iff_forall_ae_eq hFX_cont hRHS_cont]; intro t
  let ι := {pq : ℚ × ℚ // (pq.1 : ℝ) < pq.2 ∧ Icc (pq.1 : ℝ) pq.2 ⊆ U}
  let F'_idx (idx : ι) (x : ℝ) : ℝ :=
    deriv F (idx.1.1 : ℝ) + ∫ y in (idx.1.1 : ℝ)..x, (Icc (idx.1.1 : ℝ) idx.1.2).indicator g y
  have hstep (idx : ι) (k : ℕ) := by
    obtain ⟨hg_ext_int, hg_ext_meas, -⟩ :=
      acDerivOn_ext_eqOn idx.2.1.le idx.2.2 hF_diff (hF'_ac _ _ idx.2.1.le idx.2.2) hg_meas hg_ae
    exact (ito_global_of_integrable_secondDeriv
      (hX.stoppedProcess (hτ_loc.isStoppingTime k)) t (hσ_bi k) (hμ_L1 k t)
      (idx.1.1 : ℝ) (F (idx.1.1 : ℝ)) (deriv F (idx.1.1 : ℝ)) hg_ext_meas hg_ext_int).2
  have hloc_eq (idx : ι) (k : ℕ) := by
    obtain ⟨hg_ext_int, -, -⟩ :=
      acDerivOn_ext_eqOn idx.2.1.le idx.2.2 hF_diff (hF'_ac _ _ idx.2.1.le idx.2.2) hg_meas hg_ae
    have hF'_ext_cont : Continuous (F'_idx idx) :=
      continuous_const.add
        (intervalIntegral.continuous_primitive (fun _ _ ↦ hg_ext_int.intervalIntegrable) _)
    have hG_bi := brownianIntegrable_comp_mul_of_bdd
      (add_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _))
      hF'_ext_cont.measurable
      (fun x ↦ (abs_add_le _ _).trans (add_le_add le_rfl
        (abs_intervalIntegral_le_integral_abs hg_ext_int _ _)))
      (hX.stoppedProcess (hτ_loc.isStoppingTime k)).isStronglyPredictable_X (hσ_bi k)
    exact hW.localItoIntegral_eq_itoIntegral_on_event_ae hX.ae_continuous_W hF'σ_loc hG_bi t
  filter_upwards [hX.ae_continuous_X, hXU, hτ_loc.tendsto_top,
    ae_all_iff.mpr fun p : ι × ℕ ↦ hstep p.1 p.2,
    ae_all_iff.mpr fun p : ι × ℕ ↦ hloc_eq p.1 p.2] with ω hcX hUω htop hst hloc
  obtain ⟨k, hk⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  obtain ⟨p, q, hpq, hpqU, hmem⟩ := exists_rat_Icc_subset hU hcX hUω t
  let idx : ι := ⟨(p, q), hpq, hpqU⟩
  obtain ⟨-, -, hExt⟩ :=
    acDerivOn_ext_eqOn hpq.le hpqU hF_diff (hF'_ac _ _ hpq.le hpqU) hg_meas hg_ae
  have h1 := hst (idx, k); dsimp only at h1
  have h0_le : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ k ω := WithTop.coe_zero (α := ℝ≥0) ▸ bot_le
  have hInt_eq :
      (∫ s in Ioc 0 t,
        (F'_idx idx (MeasureTheory.stoppedProcess X (τ k) s ω) *
          (if (s : WithTop ℝ≥0) ≤ τ k ω then μ s ω else 0) +
        (1 / 2) * (Icc (p : ℝ) q).indicator g (MeasureTheory.stoppedProcess X (τ k) s ω) *
          (if (s : WithTop ℝ≥0) ≤ τ k ω then σ s ω else 0) ^ 2) ∂nnvolume) =
      ∫ s in Ioc 0 t, (deriv F (X s ω) * μ s ω +
        (1 / 2) * g (X s ω) * (σ s ω) ^ 2) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have hsle : (s : WithTop ℝ≥0) ≤ τ k ω := (WithTop.coe_le_coe.mpr hs.2).trans hk.le
      rw [stoppedProcess_eq_of_le hsle, ite_eq_left hsle, ite_eq_left hsle]
      have hE := hExt (X s ω) (hmem s ⟨zero_le, hs.2⟩); dsimp only [F'_idx, idx] at hE ⊢
      rw [hE.2.1, hE.2.2]
  have hIto_eq := hloc (idx, k) fun s hs ↦ by
    have hsle : (s : WithTop ℝ≥0) ≤ τ k ω := (WithTop.coe_le_coe.mpr hs.2).trans hk.le
    have hE := hExt (X s ω) (hmem s ⟨zero_le, hs.2⟩); dsimp only [F'_idx, idx] at hE ⊢
    rw [stoppedProcess_eq_of_le hsle, ite_eq_left hsle, hE.2.1]
  have hEt := hExt (X t ω) (hmem t ⟨zero_le, le_rfl⟩); dsimp only at hEt
  have hE0 := hExt (X 0 ω) (hmem 0 ⟨le_rfl, zero_le⟩); dsimp only at hE0
  dsimp only [F'_idx, idx] at hInt_eq hIto_eq
  rw [stoppedProcess_eq_of_le hk.le, stoppedProcess_eq_of_le h0_le,
    hEt.1, hE0.1, hInt_eq, ← hIto_eq] at h1
  linarith

/-- **Generalized one-dimensional Itô formula on an open set `U ⊆ ℝ` (indistinguishability form)**:
specialization of `IsItoProcess.comp_acDerivOn_indist_of_ae_eq` using `deriv (deriv F)`. -/
theorem IsItoProcess.comp_acDerivOn_indist (hX : IsItoProcess ℱ W P X μ σ)
    {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ}
    (hF_diff : ∀ x ∈ U, DifferentiableAt ℝ F x)
    (hF'_ac : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → AbsolutelyContinuousOnInterval (deriv F) a b)
    (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U) :
    (fun t ω ↦ F (X t ω)) ≡ᵐ[P] fun t ω ↦
      F (X 0 ω) +
        (∫ s in Ioc 0 t, (deriv F (X s ω) * μ s ω +
          (1 / 2) * deriv (deriv F) (X s ω) * (σ s ω) ^ 2) ∂nnvolume) +
        hX.isFilteredPreBrownian.localItoIntegral (fun s ω ↦ deriv F (X s ω) * σ s ω) t ω :=
  hX.comp_acDerivOn_indist_of_ae_eq hU hF_diff hF'_ac (measurable_deriv (deriv F))
    EventuallyEq.rfl hXU

/-- **Generalized one-dimensional Itô formula on an open set `U ⊆ ℝ` (`IsItoProcess` form,
arbitrary measurable a.e. second derivative)**: if `F` is measurable, differentiable on open `U`,
has locally absolutely continuous first derivative on `U`, and
`g =ᵐ[volume.restrict U] deriv (deriv F)` is measurable, then `F ∘ X` is a continuous Brownian Itô
process with drift `F'(X) μ + (1 / 2) g(X) σ²` and diffusion `F'(X) σ`. -/
theorem IsItoProcess.comp_acDerivOn_of_ae_eq (hX : IsItoProcess ℱ W P X μ σ)
    {U : Set ℝ} (hU : IsOpen U) {F g : ℝ → ℝ}
    (hF_diff : ∀ x ∈ U, DifferentiableAt ℝ F x)
    (hF'_ac : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → AbsolutelyContinuousOnInterval (deriv F) a b)
    (hF_meas : Measurable F)
    (hg_meas : Measurable g) (hg_ae : g =ᵐ[volume.restrict U] deriv (deriv F))
    (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U) :
    IsItoProcess ℱ W P (fun t ω ↦ F (X t ω))
      (fun t ω ↦ deriv F (X t ω) * μ t ω + (1 / 2) * g (X t ω) * (σ t ω) ^ 2)
      (fun t ω ↦ deriv F (X t ω) * σ t ω) := by
  obtain ⟨hF'_pred, hg_pred, hF'σ_loc, hdrift_int⟩ :=
    ae_acDerivOn_regularity hX hU hF_diff hF'_ac hg_meas hg_ae hXU
  have hF_contOn : ContinuousOn F U :=
    fun x hx ↦ (hF_diff x hx).continuousAt.continuousWithinAt
  exact ⟨hX.isFilteredPreBrownian, hX.ae_continuous_W,
    (hF_meas.comp hX.isStronglyPredictable_X.measurable).stronglyMeasurable,
    by filter_upwards [hX.ae_continuous_X, hXU] with _ hcX hUω
       exact hF_contOn.comp_continuous hcX hUω,
    (hF'_pred.mul hX.stronglyPredictable_drift).add
      ((hg_pred.const_mul (1 / 2)).mul
        (hX.locallyBrownianIntegrable_diff.isStronglyPredictable.pow 2)),
    hdrift_int, hF'σ_loc,
    hX.comp_acDerivOn_indist_of_ae_eq hU hF_diff hF'_ac hg_meas hg_ae hXU⟩

/-- **Generalized one-dimensional Itô formula on an open set `U ⊆ ℝ` (`IsItoProcess` form)**:
specialization of `IsItoProcess.comp_acDerivOn_of_ae_eq` using `deriv (deriv F)`. -/
theorem IsItoProcess.comp_acDerivOn (hX : IsItoProcess ℱ W P X μ σ)
    {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ}
    (hF_diff : ∀ x ∈ U, DifferentiableAt ℝ F x)
    (hF'_ac : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → AbsolutelyContinuousOnInterval (deriv F) a b)
    (hF_meas : Measurable F)
    (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U) :
    IsItoProcess ℱ W P (fun t ω ↦ F (X t ω))
      (fun t ω ↦ deriv F (X t ω) * μ t ω + (1 / 2) * deriv (deriv F) (X t ω) * (σ t ω) ^ 2)
      (fun t ω ↦ deriv F (X t ω) * σ t ω) :=
  hX.comp_acDerivOn_of_ae_eq hU hF_diff hF'_ac hF_meas (measurable_deriv (deriv F))
    EventuallyEq.rfl hXU

/-- **Global generalized one-dimensional Itô formula (arbitrary measurable a.e. second
derivative)**: for any differentiable `F : ℝ → ℝ` whose derivative `deriv F` is absolutely
continuous on every compact interval `[a, b]` and any measurable `g =ᵐ[volume] deriv (deriv F)`,
`F ∘ X` is a continuous Brownian Itô process with drift `F'(X) μ + (1 / 2) g(X) σ²` and diffusion
`F'(X) σ`. -/
theorem IsItoProcess.comp_acDeriv_of_ae_eq (hX : IsItoProcess ℱ W P X μ σ)
    {F g : ℝ → ℝ} (hF_diff : Differentiable ℝ F)
    (hF'_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval (deriv F) a b)
    (hg_meas : Measurable g) (hg_ae : g =ᵐ[volume] deriv (deriv F)) :
    IsItoProcess ℱ W P (fun t ω ↦ F (X t ω))
      (fun t ω ↦ deriv F (X t ω) * μ t ω + (1 / 2) * g (X t ω) * (σ t ω) ^ 2)
      (fun t ω ↦ deriv F (X t ω) * σ t ω) :=
  hX.comp_acDerivOn_of_ae_eq isOpen_univ (fun x _ ↦ hF_diff x) (fun a b _ _ ↦ hF'_ac a b)
    hF_diff.continuous.measurable hg_meas (by simpa only [Measure.restrict_univ] using hg_ae)
    (.of_forall fun _ _ ↦ trivial)

/-- **Global generalized one-dimensional Itô formula**: for any differentiable `F : ℝ → ℝ` whose
derivative `deriv F` is absolutely continuous on every compact interval `[a, b]`, `F ∘ X` is a
continuous Brownian Itô process with drift `F'(X) μ + (1 / 2) F''(X) σ²` and diffusion `F'(X) σ`. -/
theorem IsItoProcess.comp_acDeriv (hX : IsItoProcess ℱ W P X μ σ)
    {F : ℝ → ℝ} (hF_diff : Differentiable ℝ F)
    (hF'_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval (deriv F) a b) :
    IsItoProcess ℱ W P (fun t ω ↦ F (X t ω))
      (fun t ω ↦ deriv F (X t ω) * μ t ω + (1 / 2) * deriv (deriv F) (X t ω) * (σ t ω) ^ 2)
      (fun t ω ↦ deriv F (X t ω) * σ t ω) :=
  hX.comp_acDeriv_of_ae_eq hF_diff hF'_ac (measurable_deriv (deriv F)) EventuallyEq.rfl

/-- **Stopped generalized one-dimensional Itô formula on an open set `U ⊆ ℝ` (arbitrary measurable
a.e. second derivative)**: if `X` remains inside an open set `U` up to an `ℱ`-stopping time `τ`
almost surely, `F` is measurable, differentiable on `U` with locally absolutely continuous
derivative on `U`, and `g =ᵐ[volume.restrict U] deriv (deriv F)` is measurable, then
`stoppedProcess (F ∘ X) τ` is a continuous Brownian Itô process with `1_{⟦0, τ⟧}`-cut drift and
diffusion. -/
theorem IsItoProcess.stoppedProcess_comp_acDerivOn_of_ae_eq (hX : IsItoProcess ℱ W P X μ σ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {U : Set ℝ} (hU : IsOpen U) {F g : ℝ → ℝ}
    (hF_diff : ∀ x ∈ U, DifferentiableAt ℝ F x)
    (hF'_ac : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → AbsolutelyContinuousOnInterval (deriv F) a b)
    (hF_meas : Measurable F)
    (hg_meas : Measurable g) (hg_ae : g =ᵐ[volume.restrict U] deriv (deriv F))
    (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → X t ω ∈ U) :
    IsItoProcess ℱ W P (MeasureTheory.stoppedProcess (fun t ω ↦ F (X t ω)) τ)
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        deriv F (X t ω) * μ t ω + (1 / 2) * g (X t ω) * (σ t ω) ^ 2 else 0)
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then deriv F (X t ω) * σ t ω else 0) := by
  have hstop_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, MeasureTheory.stoppedProcess X τ t ω ∈ U := by
    filter_upwards [hXU] with ω hω t
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le hle]; exact hω t hle
    · cases hτw : τ ω with
      | top => exact absurd (hτw ▸ le_top) hle
      | coe u =>
        rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le, show (τ ω).untopA = u by rw [hτw]; rfl]
        exact hω u (hτw ▸ le_rfl)
  have hbase := (hX.stoppedProcess hτ).comp_acDerivOn_of_ae_eq hU hF_diff hF'_ac hF_meas
    hg_meas hg_ae hstop_mem
  have hX_eq : (fun (t : ℝ≥0) ω ↦ F (MeasureTheory.stoppedProcess X τ t ω)) =
      MeasureTheory.stoppedProcess (fun t ω ↦ F (X t ω)) τ := by
    ext t ω; by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · simp only [stoppedProcess_eq_of_le hle]
    · simp only [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
  have hμ_eq : (fun (t : ℝ≥0) ω ↦ deriv F (MeasureTheory.stoppedProcess X τ t ω) *
        (if (t : WithTop ℝ≥0) ≤ τ ω then μ t ω else 0) +
      (1 / 2) * g (MeasureTheory.stoppedProcess X τ t ω) *
        (if (t : WithTop ℝ≥0) ≤ τ ω then σ t ω else 0) ^ 2) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        deriv F (X t ω) * μ t ω + (1 / 2) * g (X t ω) * (σ t ω) ^ 2 else 0 := by
    ext t ω; by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · simp only [hle, ↓reduceIte, stoppedProcess_eq_of_le hle]
    · simp only [hle, ↓reduceIte, mul_zero, zero_pow two_ne_zero, add_zero]
  have hσ_eq : (fun (t : ℝ≥0) ω ↦ deriv F (MeasureTheory.stoppedProcess X τ t ω) *
        (if (t : WithTop ℝ≥0) ≤ τ ω then σ t ω else 0)) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then deriv F (X t ω) * σ t ω else 0 := by
    ext t ω; by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · simp only [hle, ↓reduceIte, stoppedProcess_eq_of_le hle]
    · simp only [hle, ↓reduceIte, mul_zero]
  rwa [hX_eq, hμ_eq, hσ_eq] at hbase

/-- **Stopped generalized one-dimensional Itô formula on an open set `U ⊆ ℝ`**: specialization of
`IsItoProcess.stoppedProcess_comp_acDerivOn_of_ae_eq` using `deriv (deriv F)`. -/
theorem IsItoProcess.stoppedProcess_comp_acDerivOn (hX : IsItoProcess ℱ W P X μ σ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ}
    (hF_diff : ∀ x ∈ U, DifferentiableAt ℝ F x)
    (hF'_ac : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → AbsolutelyContinuousOnInterval (deriv F) a b)
    (hF_meas : Measurable F)
    (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → X t ω ∈ U) :
    IsItoProcess ℱ W P (MeasureTheory.stoppedProcess (fun t ω ↦ F (X t ω)) τ)
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        deriv F (X t ω) * μ t ω + (1 / 2) * deriv (deriv F) (X t ω) * (σ t ω) ^ 2 else 0)
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then deriv F (X t ω) * σ t ω else 0) :=
  hX.stoppedProcess_comp_acDerivOn_of_ae_eq hτ hU hF_diff hF'_ac hF_meas
    (measurable_deriv (deriv F)) EventuallyEq.rfl hXU

end GeneralizedItoPublic

/-! ### 5. Domain-authentic positive and negative `[Nontrivial]` witnesses -/

section Witnesses

private def posPartSq (x : ℝ) : ℝ := if 0 ≤ x then x ^ 2 else 0

private lemma hasDerivAt_posPartSq (x : ℝ) :
    HasDerivAt posPartSq (if 0 ≤ x then 2 * x else 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_right (not_le.mpr hx)]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy; simp [posPartSq, not_le.mpr hy]
  · rw [ite_eq_left le_rfl, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t|) (fun t ↦ ?_)
      (by simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds)
    simp only [smul_eq_mul, posPartSq, le_refl, ↓reduceIte, zero_pow two_ne_zero, sub_zero,
      zero_add, Real.norm_eq_abs, abs_mul, abs_inv]
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht, abs_pow, sq, ← mul_assoc]
      rcases eq_or_ne |t| 0 with h0 | hne
      · simp [h0]
      · rw [inv_mul_cancel₀ hne, one_mul]
    · rw [ite_eq_right ht, abs_zero, mul_zero]; exact abs_nonneg t
  · rw [ite_eq_left hx.le]
    refine ((hasDerivAt_pow 2 x).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [Ioi_mem_nhds hx] with y hy; simp [posPartSq, hy.le]

private lemma deriv_posPartSq : deriv posPartSq = fun x : ℝ ↦ if 0 ≤ x then 2 * x else 0 :=
  funext fun x ↦ (hasDerivAt_posPartSq x).deriv

private lemma lipschitzWith_deriv_posPartSq : LipschitzWith 2 (deriv posPartSq) := by
  rw [deriv_posPartSq]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
  split_ifs with hx hy
  · rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  · rw [sub_zero, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [zero_sub, abs_neg, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
  · simp [sub_self]

private lemma not_contDiff_two_posPartSq : ¬ ContDiff ℝ 2 posPartSq := by
  intro hcd
  have h1 : DifferentiableAt ℝ (deriv posPartSq) 0 :=
    (hcd.deriv' (n := 1)).differentiable (by norm_num) 0
  have hd_pos : HasDerivWithinAt (deriv posPartSq) 2 (Ioi 0) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul 2).congr_deriv (by norm_num)).hasDerivWithinAt.congr
      (fun y hy ↦ by simp only [deriv_posPartSq, ite_eq_left (le_of_lt hy), id_eq])
      (by simp only [deriv_posPartSq, ite_eq_left le_rfl, id_eq, mul_zero])
  have hd_neg : HasDerivWithinAt (deriv posPartSq) 0 (Iio 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      (fun y hy ↦ by simp only [deriv_posPartSq, ite_eq_right (not_le.mpr hy)])
      (by simp only [deriv_posPartSq, ite_eq_left le_rfl, mul_zero])
  have h2 := (hd_pos.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))).symm.trans
    (h1.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ)))
  have h0 := (hd_neg.derivWithin (uniqueDiffWithinAt_Iio (0 : ℝ))).symm.trans
    (h1.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio (0 : ℝ)))
  linarith

private lemma ae_eq_deriv_deriv_posPartSq :
    (fun x : ℝ ↦ if 0 < x then (2 : ℝ) else 0) =ᵐ[volume] deriv (deriv posPartSq) := by
  filter_upwards [(by rw [mem_ae_iff, compl_compl]; exact measure_singleton 0 :
    ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume)] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [ite_eq_right (not_lt.mpr hlt.le)]
    have hev : deriv posPartSq =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with y hy; simp [deriv_posPartSq, not_le.mpr hy]
    rw [hev.deriv_eq, deriv_const]
  · rw [ite_eq_left hgt]
    have hev : deriv posPartSq =ᶠ[𝓝 x] fun y ↦ 2 * y := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy; simp [deriv_posPartSq, hy.le]
    rw [hev.deriv_eq]; simp

private lemma nontrivial_wienerSpace : Nontrivial (ℕ → C(unitInterval, ℝ)) :=
  ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
    fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩

private lemma gluedWiener_posPartSq_isItoProcess :
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    IsItoProcess (Filtration.natural gluedWienerProcess hm) gluedWienerProcess
      stdWienerInfinitePi (fun t ω ↦ posPartSq (gluedWienerProcess t ω))
      (fun t ω ↦ if 0 < gluedWienerProcess t ω then 1 else 0)
      (fun t ω ↦ if 0 ≤ gluedWienerProcess t ω then 2 * gluedWienerProcess t ω else 0) := by
  intro hm
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hpred := (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous
    continuous_gluedWienerProcess
  have hcomp := (IsItoProcess.of_brownian hW (.of_forall continuous_gluedWienerProcess)
    hpred).comp_acDeriv_of_ae_eq (g := fun x : ℝ ↦ if 0 < x then (2 : ℝ) else 0)
    (fun x ↦ (hasDerivAt_posPartSq x).differentiableAt)
    (fun a b ↦ (lipschitzWith_deriv_posPartSq.lipschitzOnWith (s := uIcc a b))
      |>.absolutelyContinuousOnInterval)
    (measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const)
    ae_eq_deriv_deriv_posPartSq
  have hμ_eq : (fun t ω ↦ deriv posPartSq (gluedWienerProcess t ω) * (0 : ℝ) +
      (1 / 2) * (if 0 < gluedWienerProcess t ω then (2 : ℝ) else 0) * (1 : ℝ) ^ 2) =
      fun t ω ↦ if 0 < gluedWienerProcess t ω then (1 : ℝ) else 0 := by
    ext t ω; simp only [mul_zero, zero_add, one_pow, mul_one]; split_ifs <;> norm_num
  have hσ_eq : (fun t ω ↦ deriv posPartSq (gluedWienerProcess t ω) * (1 : ℝ)) =
      fun t ω ↦ if 0 ≤ gluedWienerProcess t ω then 2 * gluedWienerProcess t ω else 0 := by
    ext t ω; rw [deriv_posPartSq]; simp
  simpa only [Pi.zero_apply, Pi.one_apply, id_eq, hμ_eq, hσ_eq] using hcomp

/-- **Positive witness on Wiener space (strictly beyond `C²`)**: on canonical Wiener space
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`, the function `F(x) = max(x, 0)^2` fails to be
`C²` at `0`, yet `t ↦ F(W_t)` is a continuous Brownian Itô process with drift `1_{W_t > 0}` and
diffusion `2 W_t 1_{W_t ≥ 0}`, and the occupation-time drift integral is unchanged when replacing
`1_{W_s > 0}` by `1_{W_s ≥ 0}`. -/
theorem exists_isItoProcess_posPart_sq :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (F : ℝ → ℝ),
      Nontrivial Ω ∧ ¬ ContDiff ℝ 2 F ∧
      IsItoProcess ℱ W P (fun t ω ↦ F (W t ω))
        (fun t ω ↦ if 0 < W t ω then 1 else 0)
        (fun t ω ↦ if 0 ≤ W t ω then 2 * W t ω else 0) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        (∫ s in Ioc 0 t, (if 0 < W s ω then (1 : ℝ) else 0) ∂nnvolume) =
          ∫ s in Ioc 0 t, (if 0 ≤ W s ω then (1 : ℝ) else 0) ∂nnvolume) := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hcomp := gluedWiener_posPartSq_isItoProcess
  have hpred := (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous
    continuous_gluedWienerProcess
  have hcongr := (IsItoProcess.of_brownian hcomp.isFilteredPreBrownian
    (.of_forall continuous_gluedWienerProcess) hpred).ae_integral_congr_of_ae_eq_on isOpen_univ
    (g₁ := fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0)
    (g₂ := fun x : ℝ ↦ if 0 ≤ x then (1 : ℝ) else 0)
    (measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const)
    (measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const)
    (.of_forall fun _ _ ↦ trivial) (by
      rw [Measure.restrict_univ]
      filter_upwards [(by rw [mem_ae_iff, compl_compl]; exact measure_singleton 0 :
        ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume)] with x hx
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_right (not_le.mpr hlt)]
      · rw [ite_eq_left hgt, ite_eq_left hgt.le])
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    Filtration.natural gluedWienerProcess hm, gluedWienerProcess, posPartSq, nontrivial_wienerSpace,
    not_contDiff_two_posPartSq, hcomp, hcongr.mono fun ω hω t ↦ by simpa using hω t⟩

/-- **Negative witness on Wiener space**: omitting the generalized Itô drift correction
`1_{W_t > 0}` for `F(x) = max(x, 0)^2` breaks `IsItoProcess`, since `max(W_t, 0)^2` does not
satisfy `IsItoProcess` with drift `0` and diffusion `2 W_t 1_{W_t ≥ 0}`. -/
theorem exists_not_isItoProcess_posPart_sq_zero_drift :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ W P ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      ¬ IsItoProcess ℱ W P (fun t ω ↦ if 0 ≤ W t ω then W t ω ^ 2 else 0) 0
        (fun t ω ↦ if 0 ≤ W t ω then 2 * W t ω else 0) := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hgood := gluedWiener_posPartSq_isItoProcess
  have hW := hgood.isFilteredPreBrownian
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    Filtration.natural gluedWienerProcess hm, gluedWienerProcess, nontrivial_wienerSpace,
    hW, continuous_gluedWienerProcess, fun hbad ↦ ?_⟩
  have hle0 : ∀ᵐ ω ∂stdWienerInfinitePi, gluedWienerProcess 1 ω ≤ 0 := by
    filter_upwards [hgood.eq_indist, hbad.eq_indist] with ω hg hb
    have h1 := hg 1; have h2 := hb 1
    simp only [posPartSq, Pi.zero_apply, integral_zero] at h1 h2
    have hzero : ∫ s in Ioc (0 : ℝ≥0) 1,
        (if 0 < gluedWienerProcess s ω then (1 : ℝ) else 0) ∂nnvolume = 0 := by linarith
    by_contra hpos; push Not at hpos
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
      (((continuous_gluedWienerProcess ω).tendsto 1).eventually (Ioi_mem_nhds hpos))
    let r : ℝ≥0 := ((1 : ℝ) - min (δ / 2) (1 / 2)).toNNReal
    have hr_coe : (r : ℝ) = 1 - min (δ / 2) (1 / 2) :=
      Real.coe_toNNReal _ (by linarith [min_le_right (δ / 2) (1 / 2)])
    have hr_lt1 : r < 1 := by
      rw [← NNReal.coe_lt_coe, hr_coe, NNReal.coe_one]
      linarith [lt_min (half_pos hδ_pos) (by norm_num : (0 : ℝ) < 1 / 2)]
    have hr_pos : 0 < r := by
      rw [← NNReal.coe_lt_coe, hr_coe, NNReal.coe_zero]; linarith [min_le_right (δ / 2) (1 / 2)]
    have hpos_on : ∀ s ∈ Ioc r 1, 0 < gluedWienerProcess s ω := fun s hs ↦ hball <| by
      rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hs.2)),
        NNReal.coe_one]
      linarith [NNReal.coe_lt_coe.mpr hs.1, min_le_left (δ / 2) (1 / 2)]
    have h_int : IntegrableOn (fun s ↦ if 0 < gluedWienerProcess s ω then (1 : ℝ) else 0)
        (Ioc (0 : ℝ≥0) 1) nnvolume :=
      (integrableOn_const (C := (1 : ℝ)) (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).mono'
        ((measurable_const.ite (measurableSet_lt measurable_const
          (continuous_gluedWienerProcess ω).measurable) measurable_const).aestronglyMeasurable)
        (.of_forall fun s ↦ by by_cases h : 0 < gluedWienerProcess s ω <;> simp [h])
    have hint_ge := (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      (ite_eq_left (hpos_on s hs)).symm).trans_le <|
      setIntegral_mono_set h_int (.of_forall fun s ↦ by
        by_cases h : 0 < gluedWienerProcess s ω <;> simp [h])
        (Eventually.of_forall (Ioc_subset_Ioc_left hr_pos.le))
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, nnvolume_Ioc,
      ENNReal.coe_toReal, hzero] at hint_ge
    linarith [NNReal.coe_pos.mpr (tsub_pos_of_lt hr_lt1)]
  have hpos_zero : gaussianReal 0 1 (Ioi 0) = 0 := by
    rw [← (hW.hasLaw_eval 1).map_eq,
      Measure.map_apply (measurable_gluedWienerProcess 1) measurableSet_Ioi]
    exact measure_mono_null (fun _ h ↦ not_le.mpr h) (ae_iff.mp hle0)
  have hneg_zero : gaussianReal 0 1 (Iio 0) = 0 := by
    have hmap := gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)); rw [neg_zero] at hmap
    rw [← hmap, Measure.map_apply measurable_neg measurableSet_Iio,
      show (fun x : ℝ ↦ -x) ⁻¹' Iio 0 = Ioi 0 by ext x; simp, hpos_zero]
  have hsing_zero : gaussianReal 0 1 {0} = 0 := by
    rw [gaussianReal_apply 0 one_ne_zero {0}, Measure.restrict_eq_zero.mpr (measure_singleton 0),
      lintegral_zero_measure]
  have huniv : (1 : ℝ≥0∞) ≤ 0 :=
    calc (1 : ℝ≥0∞) = gaussianReal 0 1 univ := measure_univ.symm
      _ ≤ gaussianReal 0 1 (Iio 0 ∪ ({0} ∪ Ioi 0)) := measure_mono fun x _ ↦ by
          rcases lt_trichotomy x 0 with h | rfl | h
          exacts [Or.inl h, Or.inr (Or.inl rfl), Or.inr (Or.inr h)]
      _ ≤ gaussianReal 0 1 (Iio 0) + (gaussianReal 0 1 {0} + gaussianReal 0 1 (Ioi 0)) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ = 0 := by rw [hneg_zero, hsing_zero, hpos_zero, add_zero, add_zero]
  exact one_ne_zero (le_antisymm huniv bot_le)

end Witnesses

end ProbabilityTheory

end
end
