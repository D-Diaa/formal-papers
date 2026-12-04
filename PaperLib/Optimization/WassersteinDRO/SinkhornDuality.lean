/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.WassersteinDRO.Sinkhorn
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.Kernel.WithDensity

import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Strong Lagrangian Duality and Zero-Temperature Limit for Sinkhorn DRO

Theory of the Gibbs partition function, adjusted Sinkhorn ambiguity radius, tilted Gibbs Markov
kernel, strong Lagrangian duality, and zero-temperature limit for general-prior Sinkhorn
distributionally robust optimization.

## Main declarations

- `Optimization.sinkhornPartition`, `Optimization.sinkhornAdjustedRadius`,
  `Optimization.gibbsKernel`.
- `Optimization.lintegral_edist_add_mul_klDiv_eq_gibbsKernel`,
  `Optimization.exists_eq_iInf_sinkhornEDist`, `Optimization.iInf_sinkhornEDist_eq`.
- `Optimization.nonempty_sinkhornProbaBall_iff_adjustedRadius_nonneg`,
  `Optimization.exists_sinkhornEDist_lt_iff_adjustedRadius_pos`,
  `Optimization.isContinuousCorrespondence_sinkhornProbaBall_of_adjustedRadius_pos`,
  `Optimization.exists_temp_forall_adjustedRadius_ge_of_compactSpace`.
- `Optimization.sinkhornDualObjective`, `Optimization.sinkhornDualObjective_eq_gibbs`,
  `Optimization.sInf_integral_sinkhornProbaBall_eq_sSup_dual`.
- `Optimization.tendsto_sInf_integral_sinkhornProbaBall_nhdsWithin_zero`,
  `Optimization.not_tendsto_sInf_integral_sinkhornProbaBall_of_dirac_prior`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Optimization

/-! ### 1. Gibbs partition function and adjusted Sinkhorn radius -/

section GibbsDefs

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

/-- The Gibbs partition function `Z_{δ, ν}(x) = ∫ y, exp (-dist x y / δ) ∂ν`. -/
def sinkhornPartition (δ : ℝ≥0) (ν : Measure X) (x : X) : ℝ :=
  ∫ y, Real.exp (-dist x y / (δ : ℝ)) ∂ν

/-- Definitional formula for `Optimization.sinkhornPartition`. -/
theorem sinkhornPartition_def (δ : ℝ≥0) (ν : Measure X) (x : X) :
    sinkhornPartition δ ν x = ∫ y, Real.exp (-dist x y / (δ : ℝ)) ∂ν := by rfl

@[simp]
theorem sinkhornPartition_zero_measure (δ : ℝ≥0) (x : X) :
    sinkhornPartition δ (0 : Measure X) x = 0 := by
  simp [sinkhornPartition_def]

@[simp]
theorem sinkhornPartition_dirac [MeasurableSingletonClass X] (δ : ℝ≥0) (y₀ x : X) :
    sinkhornPartition δ (Measure.dirac y₀) x = Real.exp (-dist x y₀ / (δ : ℝ)) := by
  simp [sinkhornPartition_def]

/-- For `δ > 0` and a probability measure `ν`, `sinkhornPartition δ ν x ≤ 1`. -/
theorem sinkhornPartition_le_one {δ : ℝ≥0} (hδ : 0 < δ) (ν : Measure X) [IsProbabilityMeasure ν]
    (x : X) : sinkhornPartition δ ν x ≤ 1 := by
  have hδr : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
  by_cases hint : Integrable (fun y ↦ Real.exp (-dist x y / (δ : ℝ))) ν
  · refine (integral_mono hint (integrable_const 1) fun y ↦ ?_).trans_eq (by simp)
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr dist_nonneg) hδr.le)
  · simp [sinkhornPartition_def, integral_undef hint]

/-- The adjusted Sinkhorn ambiguity radius `ε + δ * ∫ x, log (sinkhornPartition δ ν x) ∂μ`. -/
def sinkhornAdjustedRadius (δ : ℝ≥0) (ν μ : ProbabilityMeasure X) (ε : ℝ) : ℝ :=
  ε + (δ : ℝ) * ∫ x, Real.log (sinkhornPartition δ ν.toMeasure x) ∂μ.toMeasure

/-- Definitional formula for `Optimization.sinkhornAdjustedRadius`. -/
theorem sinkhornAdjustedRadius_def (δ : ℝ≥0) (ν μ : ProbabilityMeasure X) (ε : ℝ) :
    sinkhornAdjustedRadius δ ν μ ε =
      ε + (δ : ℝ) * ∫ x, Real.log (sinkhornPartition δ ν.toMeasure x) ∂μ.toMeasure := by rfl

@[simp]
theorem sinkhornAdjustedRadius_zero (ν μ : ProbabilityMeasure X) (ε : ℝ) :
    sinkhornAdjustedRadius 0 ν μ ε = ε := by
  simp [sinkhornAdjustedRadius_def]

/-- The tilted Gibbs Markov kernel `x ↦ Z_{δ, ν}(x)⁻¹ exp(-dist x y / δ) dν(y)`. -/
def gibbsKernel (δ : ℝ≥0) (ν : Measure X) [IsFiniteMeasure ν] : Kernel X X :=
  Kernel.withDensity (Kernel.const X ν)
    (fun x y ↦ ENNReal.ofReal (Real.exp (-dist x y / (δ : ℝ)) / sinkhornPartition δ ν x))

/-- Definitional formula for `Optimization.gibbsKernel`. -/
theorem gibbsKernel_def (δ : ℝ≥0) (ν : Measure X) [IsFiniteMeasure ν] :
    gibbsKernel δ ν = Kernel.withDensity (Kernel.const X ν)
      (fun x y ↦ ENNReal.ofReal
        (Real.exp (-dist x y / (δ : ℝ)) / sinkhornPartition δ ν x)) := by rfl

@[simp]
theorem gibbsKernel_zero_measure (δ : ℝ≥0) :
    gibbsKernel δ (0 : Measure X) = 0 := by
  simp [gibbsKernel_def, sinkhornPartition_zero_measure]

/-- The Lagrangian dual objective for positive-temperature Sinkhorn DRO with loss `g`. -/
def sinkhornDualObjective (δ : ℝ≥0) (ν μ : ProbabilityMeasure X) (ε : ℝ) (g : X → ℝ) (lam : ℝ) :
    ℝ :=
  -lam * ε - lam * (δ : ℝ) *
    ∫ x, Real.log (∫ y, Real.exp ((-g y - lam * dist x y) / (lam * (δ : ℝ))) ∂(ν : Measure X))
      ∂(μ : Measure X)

/-- Definitional formula for `Optimization.sinkhornDualObjective`. -/
theorem sinkhornDualObjective_def (δ : ℝ≥0) (ν μ : ProbabilityMeasure X) (ε : ℝ) (g : X → ℝ)
    (lam : ℝ) :
    sinkhornDualObjective δ ν μ ε g lam = -lam * ε - lam * (δ : ℝ) *
      ∫ x, Real.log (∫ y, Real.exp ((-g y - lam * dist x y) / (lam * (δ : ℝ))) ∂(ν : Measure X))
        ∂(μ : Measure X) := by rfl

@[simp]
theorem sinkhornDualObjective_zero (δ : ℝ≥0) (ν μ : ProbabilityMeasure X) (ε : ℝ) (g : X → ℝ) :
    sinkhornDualObjective δ ν μ ε g 0 = 0 := by
  simp [sinkhornDualObjective_def]

/-- Expectations of any bounded function over `Optimization.sinkhornProbaBall` are bounded below. -/
theorem bddBelow_image_integral_sinkhornProbaBall (δ : ℝ≥0) (ν μ : ProbabilityMeasure X) (ε : ℝ)
    {g : X → ℝ} (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) :
    BddBelow ((fun ρ : ProbabilityMeasure X ↦ ∫ y, g y ∂(ρ : Measure X)) ''
      sinkhornProbaBall δ ν μ ε) := by
  obtain ⟨M, hM⟩ := hg_bdd
  obtain ⟨x₀⟩ := ν.nonempty
  refine ⟨-M, ?_⟩
  rintro _ ⟨ρ, -, rfl⟩
  by_cases hint : Integrable g (ρ : Measure X)
  · exact (by simp : -M = ∫ _, (-M : ℝ) ∂(ρ : Measure X)).trans_le
      (integral_mono (integrable_const _) hint fun y ↦ neg_le_of_abs_le (hM y))
  · simp [integral_undef hint, (abs_nonneg (g x₀)).trans (hM x₀)]

end GibbsDefs

section GibbsProperties

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma integrable_exp_neg_dist_div (δ : ℝ≥0) (ν : Measure X) [IsFiniteMeasure ν] (x : X) :
    Integrable (fun y ↦ Real.exp (-dist x y / (δ : ℝ))) ν := by
  have hcont : Continuous (fun y ↦ Real.exp (-dist x y / (δ : ℝ))) :=
    Real.continuous_exp.comp (((continuous_const.dist continuous_id).neg).div_const (δ : ℝ))
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr dist_nonneg) (NNReal.coe_nonneg δ)

/-- For `δ > 0` and any probability measure `ν`, `0 < sinkhornPartition δ ν x`. -/
theorem sinkhornPartition_pos {δ : ℝ≥0} (hδ : 0 < δ) (ν : Measure X) [IsProbabilityMeasure ν]
    (x : X) : 0 < sinkhornPartition δ ν x := by
  have hδr : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
  simpa only [sinkhornPartition_def, neg_div, hδr.ne'] using
    integral_exp_pos (integrable_exp_neg_dist_div δ ν x)

private lemma mul_exp_le_sinkhornPartition_of_ball {δ : ℝ≥0} (hδ : 0 < δ) (ν : Measure X)
    [IsProbabilityMeasure ν] (x x₀ : X) (R : ℝ) :
    (ν (Metric.ball x₀ R)).toReal * Real.exp (-(dist x x₀ + R) / (δ : ℝ)) ≤
      sinkhornPartition δ ν x := by
  have hδr : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
  have hint := integrable_exp_neg_dist_div δ ν x
  calc (ν (Metric.ball x₀ R)).toReal * Real.exp (-(dist x x₀ + R) / (δ : ℝ))
      = ∫ _ in Metric.ball x₀ R, Real.exp (-(dist x x₀ + R) / (δ : ℝ)) ∂ν := by
          rw [setIntegral_const, Measure.real_def, smul_eq_mul]
    _ ≤ ∫ y in Metric.ball x₀ R, Real.exp (-dist x y / (δ : ℝ)) ∂ν := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _))
            hint.integrableOn Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
          rw [Metric.mem_ball, dist_comm] at hy
          exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (neg_le_neg ((dist_triangle x x₀ y).trans (by linarith [hy.le]))) hδr.le)
    _ ≤ sinkhornPartition δ ν x :=
          setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)

private lemma neg_mul_log_sinkhornPartition_le {δ : ℝ≥0} (hδ : 0 < δ) (ν : Measure X)
    [IsProbabilityMeasure ν] (x x₀ : X) {R : ℝ} (hp : 0 < (ν (Metric.ball x₀ R)).toReal) :
    -(δ : ℝ) * Real.log (sinkhornPartition δ ν x) ≤
      (δ : ℝ) * (-Real.log (ν (Metric.ball x₀ R)).toReal) + (dist x x₀ + R) := by
  have hδr : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
  have hlog := Real.log_le_log (mul_pos hp (Real.exp_pos _))
    (mul_exp_le_sinkhornPartition_of_ball hδ ν x x₀ R)
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, neg_div] at hlog
  have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr hδr.le)
  have hrhs :
      -(δ : ℝ) * (Real.log (ν (Metric.ball x₀ R)).toReal + -((dist x x₀ + R) / (δ : ℝ))) =
      (δ : ℝ) * (-Real.log (ν (Metric.ball x₀ R)).toReal) + (dist x x₀ + R) := by
    field_simp [hδr.ne']; ring
  rwa [hrhs] at hmul

/-- For `δ > 0` and a probability measure `ν`, `sinkhornPartition δ ν` is continuous. -/
theorem continuous_sinkhornPartition {δ : ℝ≥0} (hδ : 0 < δ) (ν : Measure X)
    [IsProbabilityMeasure ν] : Continuous (sinkhornPartition δ ν) := by
  rw [continuous_iff_seqContinuous]; intro xs x hx
  have hδr : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (integrable_exp_neg_dist_div δ ν (xs n)).aestronglyMeasurable) (integrable_const 1)
    (fun _ ↦ ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr dist_nonneg) hδr.le)
    (ae_of_all _ fun _ ↦ Real.continuous_exp.continuousAt.tendsto.comp
      (((hx.dist tendsto_const_nhds).neg).div_const (δ : ℝ)))

omit [OpensMeasurableSpace X] in
private lemma exists_ball_measure_pos (ν : Measure X) [IsProbabilityMeasure ν] (x₀ : X) :
    ∃ R : ℝ, 0 < R ∧ 0 < (ν (Metric.ball x₀ R)).toReal := by
  have hcov : (⋃ n : ℕ, Metric.ball x₀ ((n : ℝ) + 1)) = Set.univ := by
    ext y; simp only [mem_iUnion, Metric.mem_ball, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (dist y x₀); exact ⟨n, hn.trans (by linarith)⟩
  have hmono : Monotone (fun n : ℕ ↦ Metric.ball x₀ ((n : ℝ) + 1)) := fun _ _ hmn ↦
    Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have htend : Tendsto (fun n : ℕ ↦ ν (Metric.ball x₀ ((n : ℝ) + 1))) atTop (𝓝 (ν Set.univ)) :=
    hcov ▸ tendsto_measure_iUnion_atTop hmono
  rw [measure_univ] at htend
  obtain ⟨n, hn⟩ := (htend.eventually (isOpen_Ioi.mem_nhds zero_lt_one)).exists
  exact ⟨(n : ℝ) + 1, by positivity,
    ENNReal.toReal_pos (pos_iff_ne_zero.mp hn) (measure_ne_top _ _)⟩

/-- For `δ > 0` and `HasFiniteMoment 1 μ`, `x ↦ Real.log (sinkhornPartition δ ν x)` is
`μ`-integrable. -/
theorem integrable_log_sinkhornPartition {δ : ℝ≥0} (hδ : 0 < δ) (ν μ : Measure X)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hμ : HasFiniteMoment 1 μ) :
    Integrable (fun x ↦ Real.log (sinkhornPartition δ ν x)) μ := by
  obtain ⟨x₀⟩ := μ.nonempty_of_neZero
  obtain ⟨R, _, hp_pos⟩ := exists_ball_measure_pos ν x₀
  set p : ℝ := (ν (Metric.ball x₀ R)).toReal
  have hδr : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
  have hLip : LipschitzWith δ⁻¹ (fun x ↦ -Real.log p + (dist x x₀ + R) / (δ : ℝ)) := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.dist_eq, NNReal.coe_inv, show (-Real.log p + (dist x₁ x₀ + R) / (δ : ℝ)) -
      (-Real.log p + (dist x₂ x₀ + R) / (δ : ℝ)) = (dist x₁ x₀ - dist x₂ x₀) / (δ : ℝ) by ring,
      abs_div, abs_of_pos hδr, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (abs_dist_sub_le x₁ x₂ x₀) hδr.le
  have hcont : Continuous (fun x ↦ Real.log (sinkhornPartition δ ν x)) :=
    (continuous_sinkhornPartition hδ ν).log fun x ↦ (sinkhornPartition_pos hδ ν x).ne'
  refine (hμ.integrable_of_lipschitzWith hLip).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (sinkhornPartition_pos hδ ν x).le
    (sinkhornPartition_le_one hδ ν x))]
  have hdiv := div_le_div_of_nonneg_right (neg_mul_log_sinkhornPartition_le hδ ν x x₀ hp_pos) hδr.le
  rw [add_div, mul_div_cancel_left₀ _ hδr.ne', neg_mul, neg_div,
    mul_div_cancel_left₀ _ hδr.ne'] at hdiv
  linarith

/-- For `δ > 0`, `Optimization.sinkhornAdjustedRadius δ ν μ ε` never exceeds `ε`. -/
theorem sinkhornAdjustedRadius_le_self {δ : ℝ≥0} (hδ : 0 < δ) (ν μ : ProbabilityMeasure X)
    (ε : ℝ) : sinkhornAdjustedRadius δ ν μ ε ≤ ε := by
  rw [sinkhornAdjustedRadius_def]
  have hint_np : ∫ x, Real.log (sinkhornPartition δ ν.toMeasure x) ∂μ.toMeasure ≤ 0 :=
    integral_nonpos fun x ↦ Real.log_nonpos (sinkhornPartition_pos hδ ν.toMeasure x).le
      (sinkhornPartition_le_one hδ ν.toMeasure x)
  linarith [mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg δ) hint_np]

end GibbsProperties

/-! ### 2. Tilted Gibbs kernel, minimum Sinkhorn discrepancy, and correspondence -/

section GibbsKernelAndDualEq

private lemma inv_nat_add_one_spec :
    (∀ n : ℕ, 0 < (((n + 1 : ℕ) : ℝ≥0)⁻¹)) ∧
    (∀ n : ℕ, (((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ) ≤ 1) ∧
    Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
  refine ⟨fun _ ↦ by positivity,
    fun _ ↦ by push_cast; exact inv_le_one_of_one_le₀ (by linarith), ?_⟩
  have heq : (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) =
      ((fun r : ℝ ↦ r⁻¹) ∘ fun n : ℕ ↦ (n : ℝ) + 1) := by ext n; push_cast; rfl
  rw [heq]
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma integral_convexComb_eq {X : Type*} [MeasurableSpace X] {t : ℝ≥0} (ht : t ≤ 1)
    (ht_sum : (t : ℝ≥0∞) + ((1 - t : ℝ≥0) : ℝ≥0∞) = 1) (ρ₁ ρ₂ : ProbabilityMeasure X)
    {f : X → ℝ} (hf₁ : Integrable f (ρ₁ : Measure X)) (hf₂ : Integrable f (ρ₂ : Measure X)) :
    ∫ ω, f ω ∂(ProbabilityMeasure.convexComb ht_sum ρ₁ ρ₂ : Measure X) =
      (t : ℝ) * ∫ ω, f ω ∂(ρ₁ : Measure X) + (1 - (t : ℝ)) * ∫ ω, f ω ∂(ρ₂ : Measure X) := by
  rw [ProbabilityMeasure.toMeasure_convexComb,
    integral_add_measure (hf₁.smul_measure ENNReal.coe_ne_top)
      (hf₂.smul_measure ENNReal.coe_ne_top),
    integral_smul_measure, integral_smul_measure]
  simp only [ENNReal.coe_toReal, NNReal.coe_sub ht, NNReal.coe_one, smul_eq_mul]

private lemma integrable_of_bounded {X : Type*} [MeasurableSpace X] (Q : Measure X)
    [IsFiniteMeasure Q] {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) :
    Integrable f Q ∧ Integrable (fun y ↦ Real.exp (f y)) Q :=
  ⟨.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM),
   .of_bound (Real.continuous_exp.measurable.comp hf).aestronglyMeasurable (Real.exp M)
     (ae_of_all _ fun y ↦ by
       rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
       exact Real.exp_le_exp.mpr (le_of_abs_le (hM y)))⟩

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X]

private lemma measurable_gibbsDensity {δ : ℝ≥0} (hδ : 0 < δ) (ν : Measure X)
    [IsProbabilityMeasure ν] :
    Measurable (Function.uncurry fun x y : X ↦
      ENNReal.ofReal (Real.exp (-dist x y / (δ : ℝ)) / sinkhornPartition δ ν x)) :=
  (((Real.continuous_exp.comp ((continuous_dist.neg).div_const (δ : ℝ))).div
    ((continuous_sinkhornPartition hδ ν).comp continuous_fst)
    fun p ↦ (sinkhornPartition_pos hδ ν p.1).ne')).measurable.ennreal_ofReal

/-- Pointwise evaluation of `Optimization.gibbsKernel` as a `withDensity` measure. -/
theorem gibbsKernel_apply {δ : ℝ≥0} (hδ : 0 < δ) (ν : Measure X) [IsProbabilityMeasure ν]
    (x : X) :
    gibbsKernel δ ν x = ν.withDensity
      (fun y ↦ ENNReal.ofReal (Real.exp (-dist x y / (δ : ℝ)) / sinkhornPartition δ ν x)) := by
  rw [gibbsKernel_def, Kernel.withDensity_apply _ (measurable_gibbsDensity hδ ν),
    Kernel.const_apply]

private lemma gibbsKernel_eq_tilted {δ : ℝ≥0} (hδ : 0 < δ) (ν : Measure X) [IsProbabilityMeasure ν]
    (x : X) : gibbsKernel δ ν x = ν.tilted (fun y ↦ -(dist x y / (δ : ℝ))) := by
  rw [gibbsKernel_apply hδ ν x, Measure.tilted, sinkhornPartition_def]; simp_rw [neg_div]

/-- For `δ > 0` and a probability measure `ν`, `Optimization.gibbsKernel δ ν` is a Markov kernel. -/
instance isMarkovKernel_gibbsKernel {δ : ℝ≥0} [Fact (0 < δ)] (ν : Measure X)
    [IsProbabilityMeasure ν] : IsMarkovKernel (gibbsKernel δ ν) := by
  refine ⟨fun x ↦ ?_⟩
  rw [gibbsKernel_eq_tilted Fact.out ν x]
  have hint := integrable_exp_neg_dist_div δ ν x; simp_rw [neg_div] at hint
  exact isProbabilityMeasure_tilted hint

private lemma isMarkovKernel_gibbsKernel_of_pos {δ : ℝ≥0} (hδ : 0 < δ) (ν : Measure X)
    [IsProbabilityMeasure ν] : IsMarkovKernel (gibbsKernel δ ν) := by
  let _ : Fact (0 < δ) := ⟨hδ⟩; infer_instance

private lemma measurable_log_integral_exp_gibbsKernel {δ : ℝ≥0} (hδ : 0 < δ)
    (ν : ProbabilityMeasure X) {g : X → ℝ} (hg_meas : Measurable g) (t : ℝ) :
    Measurable (fun x : X ↦
      Real.log (∫ y, Real.exp (-t * g y) ∂(gibbsKernel δ ν.toMeasure x))) := by
  have := isMarkovKernel_gibbsKernel_of_pos hδ ν.toMeasure
  have hm : StronglyMeasurable (fun p : X × X ↦ Real.exp (-t * g p.2)) :=
    (Real.continuous_exp.measurable.comp
      ((hg_meas.comp measurable_snd).const_mul (-t))).stronglyMeasurable
  exact Real.measurable_log.comp hm.integral_kernel_prod_right'.measurable

private lemma abs_log_integral_exp_gibbsKernel_le {δ : ℝ≥0} (hδ : 0 < δ)
    (ν : ProbabilityMeasure X) {g : X → ℝ} (hg_meas : Measurable g) {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) (t : ℝ) (x : X) :
    |Real.log (∫ y, Real.exp (-t * g y) ∂(gibbsKernel δ ν.toMeasure x))| ≤ |t| * M := by
  have := isMarkovKernel_gibbsKernel_of_pos hδ ν.toMeasure
  have hbd : ∀ y, |-t * g y| ≤ |t| * M := fun y ↦ by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hM y) (abs_nonneg t)
  have hexp := (integrable_of_bounded (gibbsKernel δ ν.toMeasure x) (hg_meas.const_mul (-t)) hbd).2
  have hlo : Real.exp (-(|t| * M)) ≤ ∫ y, Real.exp (-t * g y) ∂(gibbsKernel δ ν.toMeasure x) :=
    (by simp : Real.exp (-(|t| * M)) =
      ∫ _, Real.exp (-(|t| * M)) ∂(gibbsKernel δ ν.toMeasure x)).trans_le
      (integral_mono (integrable_const _) hexp fun y ↦
        Real.exp_le_exp.mpr (neg_le_of_abs_le (hbd y)))
  have hhi : ∫ y, Real.exp (-t * g y) ∂(gibbsKernel δ ν.toMeasure x) ≤ Real.exp (|t| * M) :=
    (integral_mono hexp (integrable_const _) fun y ↦
      Real.exp_le_exp.mpr (le_of_abs_le (hbd y))).trans_eq (by simp)
  exact abs_le.mpr ⟨by simpa using Real.log_le_log (Real.exp_pos _) hlo,
    by simpa using Real.log_le_log (integral_exp_pos hexp) hhi⟩

/-- **Gibbs-kernel representation of the Sinkhorn dual objective.** -/
theorem sinkhornDualObjective_eq_gibbs {δ : ℝ≥0} (hδ : 0 < δ) (ν μ : ProbabilityMeasure X)
    (hμ : HasFiniteMoment 1 (μ : Measure X)) (ε : ℝ) {g : X → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) {lam : ℝ} (hlam : 0 < lam) :
    sinkhornDualObjective δ ν μ ε g lam =
      -lam * sinkhornAdjustedRadius δ ν μ ε - lam * (δ : ℝ) *
        ∫ x, Real.log (∫ y, Real.exp (-g y / (lam * (δ : ℝ))) ∂(gibbsKernel δ ν.toMeasure x))
          ∂(μ : Measure X) := by
  obtain ⟨M, hM⟩ := hg_bdd
  have := isMarkovKernel_gibbsKernel_of_pos hδ ν.toMeasure
  have hδr : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
  set t : ℝ := (lam * (δ : ℝ))⁻¹
  have heq_fn : ∀ y, -g y / (lam * (δ : ℝ)) = -t * g y := fun y ↦ by dsimp [t]; ring
  have hpt : ∀ x : X,
      Real.log (∫ y, Real.exp ((-g y - lam * dist x y) / (lam * (δ : ℝ))) ∂(ν : Measure X)) =
        Real.log (sinkhornPartition δ ν.toMeasure x) +
          Real.log (∫ y, Real.exp (-t * g y) ∂(gibbsKernel δ ν.toMeasure x)) := fun x ↦ by
    have hbd : ∀ y, |-t * g y| ≤ |t| * M := fun y ↦ by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hM y) (abs_nonneg t)
    have hexp_k := (integrable_of_bounded (gibbsKernel δ ν.toMeasure x)
      (hg_meas.const_mul (-t)) hbd).2
    have hZpos := sinkhornPartition_pos hδ ν.toMeasure x
    have htilt := integral_exp_tilted (μ := ν.toMeasure)
      (fun y ↦ -(dist x y / (δ : ℝ))) (fun y ↦ -t * g y)
    rw [← gibbsKernel_eq_tilted hδ ν.toMeasure x,
      show (∫ y, Real.exp (-(dist x y / (δ : ℝ))) ∂ν.toMeasure) =
          sinkhornPartition δ ν.toMeasure x by
        simp_rw [sinkhornPartition_def, neg_div]] at htilt
    have htilt' : ∫ y, Real.exp (-t * g y) ∂(gibbsKernel δ ν.toMeasure x) =
        (∫ y, Real.exp ((-g y - lam * dist x y) / (lam * (δ : ℝ))) ∂ν.toMeasure) /
          sinkhornPartition δ ν.toMeasure x := by
      refine htilt.trans (congrArg (· / sinkhornPartition δ ν.toMeasure x) ?_)
      refine integral_congr_ae (ae_of_all _ fun y ↦ congrArg Real.exp ?_)
      simp only [Pi.add_apply]; dsimp [t]; field_simp [hlam.ne', hδr.ne']; ring
    have heq_num : ∫ y, Real.exp ((-g y - lam * dist x y) / (lam * (δ : ℝ))) ∂ν.toMeasure =
        sinkhornPartition δ ν.toMeasure x *
          ∫ y, Real.exp (-t * g y) ∂(gibbsKernel δ ν.toMeasure x) := by
      rw [htilt', mul_div_cancel₀ _ hZpos.ne']
    rw [heq_num, Real.log_mul hZpos.ne' (integral_exp_pos hexp_k).ne']
  have hint1 := integrable_log_sinkhornPartition hδ ν.toMeasure μ.toMeasure hμ
  have hint2 : Integrable (fun x ↦
      Real.log (∫ y, Real.exp (-t * g y) ∂(gibbsKernel δ ν.toMeasure x))) μ.toMeasure :=
    .of_bound (measurable_log_integral_exp_gibbsKernel hδ ν hg_meas t).aestronglyMeasurable
      (|t| * M) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_log_integral_exp_gibbsKernel_le hδ ν hg_meas hM t x)
  rw [sinkhornDualObjective_def, sinkhornAdjustedRadius_def]
  simp_rw [hpt, heq_fn]; rw [integral_add hint1 hint2]; ring

end GibbsKernelAndDualEq

section PolishMinimum

variable {X : Type*} [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Exact Gibbs decomposition of the Sinkhorn coupling objective.** -/
theorem lintegral_edist_add_mul_klDiv_eq_gibbsKernel {δ : ℝ≥0} (hδ : 0 < δ) (ν : Measure X)
    [IsProbabilityMeasure ν] {μ ρ : Measure X} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMoment 1 μ) {π : Measure (X × X)} (hπ : IsCoupling π μ ρ) :
    ∫⁻ z, edist z.1 z.2 ∂π + (δ : ℝ≥0∞) * klDiv π (μ.prod ν) =
      (δ : ℝ≥0∞) * klDiv π (μ ⊗ₘ gibbsKernel δ ν) +
        ENNReal.ofReal (-(δ : ℝ) * ∫ x, Real.log (sinkhornPartition δ ν x) ∂μ) := by
  have hne : Nonempty X := μ.nonempty_of_neZero
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have := isMarkovKernel_gibbsKernel_of_pos hδ ν
  have hdis : μ ⊗ₘ π.condKernel = π := hπ.compProd_condKernel
  have hδr : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
  have hδe : (δ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hδ.ne'
  have hkl_prod : klDiv π (μ.prod ν) = ∫⁻ x, klDiv (π.condKernel x) ν ∂μ := by
    conv_lhs => rw [← hdis, ← Measure.compProd_const]
    exact klDiv_compProd_right
  have hkl_gibbs : klDiv π (μ ⊗ₘ gibbsKernel δ ν) =
      ∫⁻ x, klDiv (π.condKernel x) (gibbsKernel δ ν x) ∂μ := by
    conv_lhs => rw [← hdis]
    exact klDiv_compProd_right
  have hed_dis : ∫⁻ z, edist z.1 z.2 ∂π = ∫⁻ x, ∫⁻ y, edist x y ∂(π.condKernel x) ∂μ := by
    conv_lhs => rw [← hdis]
    exact Measure.lintegral_compProd measurable_edist
  have hfiber : ∀ x : X,
      ∫⁻ y, edist x y ∂(π.condKernel x) + (δ : ℝ≥0∞) * klDiv (π.condKernel x) ν =
        (δ : ℝ≥0∞) * klDiv (π.condKernel x) (gibbsKernel δ ν x) +
          ENNReal.ofReal (-(δ : ℝ) * Real.log (sinkhornPartition δ ν x)) := fun x ↦ by
    have hmeas_fx : Measurable (fun y : X ↦ dist x y / (δ : ℝ)) :=
      (continuous_const.dist continuous_id).measurable.div_const _
    have htilt := klDiv_tilted_neg_add_ofReal_neg_log (μ := π.condKernel x) (ν := ν)
      hmeas_fx.aemeasurable (ae_of_all _ fun _ ↦ div_nonneg dist_nonneg hδr.le)
    rw [← gibbsKernel_eq_tilted hδ ν x,
      show (∫ y, Real.exp (-(dist x y / (δ : ℝ))) ∂ν) = sinkhornPartition δ ν x by
        simp_rw [sinkhornPartition_def, neg_div]] at htilt
    have hmul := congrArg ((δ : ℝ≥0∞) * ·) htilt.symm
    rw [mul_add, mul_add] at hmul
    have hed_x : (δ : ℝ≥0∞) * ∫⁻ y, ENNReal.ofReal (dist x y / (δ : ℝ)) ∂(π.condKernel x) =
        ∫⁻ y, edist x y ∂(π.condKernel x) := by
      rw [← lintegral_const_mul _ hmeas_fx.ennreal_ofReal]
      refine lintegral_congr fun y ↦ ?_
      rw [ENNReal.ofReal_div_of_pos hδr, ENNReal.ofReal_coe_nnreal,
        ENNReal.mul_div_cancel hδe ENNReal.coe_ne_top, edist_dist]
    have hlog_x : (δ : ℝ≥0∞) * ENNReal.ofReal (-Real.log (sinkhornPartition δ ν x)) =
        ENNReal.ofReal (-(δ : ℝ) * Real.log (sinkhornPartition δ ν x)) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg δ)]; ring_nf
    rwa [hed_x, hlog_x] at hmul
  have hint_log := (integrable_log_sinkhornPartition hδ ν μ hμ).const_mul (-(δ : ℝ))
  have hlog_int : ∫⁻ x, ENNReal.ofReal (-(δ : ℝ) * Real.log (sinkhornPartition δ ν x)) ∂μ =
      ENNReal.ofReal (-(δ : ℝ) * ∫ x, Real.log (sinkhornPartition δ ν x) ∂μ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_log
      (ae_of_all _ fun x ↦ mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hδr.le)
        (Real.log_nonpos (sinkhornPartition_pos hδ ν x).le (sinkhornPartition_le_one hδ ν x))),
      integral_const_mul]
  rw [hed_dis, hkl_prod, ← lintegral_const_mul _ (by
      simpa only [Kernel.const_apply] using
        Kernel.measurable_klDiv π.condKernel (Kernel.const X ν)),
    ← lintegral_add_left measurable_edist.lintegral_kernel_prod_right]
  simp_rw [hfiber]
  rw [lintegral_add_left ((Kernel.measurable_klDiv π.condKernel (gibbsKernel δ ν)).const_mul _),
    lintegral_const_mul _ (Kernel.measurable_klDiv π.condKernel (gibbsKernel δ ν)),
    hkl_gibbs, hlog_int]

/-- Attainment of the minimum Sinkhorn discrepancy by `(μ ⊗ₘ gibbsKernel δ ν).snd`. -/
theorem exists_eq_iInf_sinkhornEDist {δ : ℝ≥0} (hδ : 0 < δ) (ν μ : ProbabilityMeasure X)
    (hμ : HasFiniteMoment 1 (μ : Measure X)) :
    ∃ ρ₀ : ProbabilityMeasure X,
      sinkhornEDist δ ν.toMeasure μ.toMeasure ρ₀.toMeasure =
        ENNReal.ofReal
          (-(δ : ℝ) * ∫ x, Real.log (sinkhornPartition δ ν.toMeasure x) ∂μ.toMeasure) := by
  have := isMarkovKernel_gibbsKernel_of_pos hδ ν.toMeasure
  let π₀ : Measure (X × X) := μ.toMeasure ⊗ₘ gibbsKernel δ ν.toMeasure
  let ρ₀ : ProbabilityMeasure X := ⟨π₀.snd, inferInstance⟩
  have hπ₀ : IsCoupling π₀ μ.toMeasure ρ₀.toMeasure := ⟨Measure.fst_compProd μ.toMeasure _, rfl⟩
  refine ⟨ρ₀, le_antisymm ((sinkhornCost_le hπ₀ _ δ ν.toMeasure).trans_eq ?_)
    (le_sinkhornCost fun π hπ ↦ ?_)⟩
  · rw [lintegral_edist_add_mul_klDiv_eq_gibbsKernel hδ ν.toMeasure hμ hπ₀]; simp [π₀]
  · rw [lintegral_edist_add_mul_klDiv_eq_gibbsKernel hδ ν.toMeasure hμ hπ]; exact le_add_self

/-- **Exact minimum Sinkhorn discrepancy over `ProbabilityMeasure X`.** -/
theorem iInf_sinkhornEDist_eq {δ : ℝ≥0} (hδ : 0 < δ) (ν μ : ProbabilityMeasure X)
    (hμ : HasFiniteMoment 1 (μ : Measure X)) :
    (⨅ ρ : ProbabilityMeasure X, sinkhornEDist δ ν.toMeasure μ.toMeasure ρ.toMeasure) =
      ENNReal.ofReal
        (-(δ : ℝ) * ∫ x, Real.log (sinkhornPartition δ ν.toMeasure x) ∂μ.toMeasure) := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_eq_iInf_sinkhornEDist hδ ν μ hμ
  refine le_antisymm ((iInf_le _ ρ₀).trans_eq hρ₀) (le_iInf fun _ ↦ le_sinkhornCost fun π hπ ↦ ?_)
  rw [lintegral_edist_add_mul_klDiv_eq_gibbsKernel hδ ν.toMeasure hμ hπ]; exact le_add_self

/-- Nonnegativity of `sinkhornAdjustedRadius` implies nonemptiness of `sinkhornProbaBall`. -/
theorem nonempty_sinkhornProbaBall_of_adjustedRadius_nonneg {δ : ℝ≥0} (hδ : 0 < δ)
    (ν μ : ProbabilityMeasure X) (hμ : HasFiniteMoment 1 (μ : Measure X)) {ε : ℝ}
    (hε_bar : 0 ≤ sinkhornAdjustedRadius δ ν μ ε) :
    (sinkhornProbaBall δ ν μ ε).Nonempty := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_eq_iInf_sinkhornEDist hδ ν μ hμ
  rw [sinkhornAdjustedRadius_def] at hε_bar
  exact ⟨ρ₀, by rw [mem_sinkhornProbaBall_iff, hρ₀]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩

/-- Membership in `sinkhornProbaBall δ ν μ ε` for `δ > 0` and `0 ≤ ε` implies nonnegative
adjusted radius. -/
theorem adjustedRadius_nonneg_of_mem_sinkhornProbaBall {δ : ℝ≥0} (hδ : 0 < δ)
    {ν μ ρ : ProbabilityMeasure X} (hμ : HasFiniteMoment 1 (μ : Measure X)) {ε : ℝ} (hε : 0 ≤ ε)
    (hρ : ρ ∈ sinkhornProbaBall δ ν μ ε) :
    0 ≤ sinkhornAdjustedRadius δ ν μ ε := by
  have hreal := (ENNReal.ofReal_le_ofReal_iff hε).mp
    ((iInf_sinkhornEDist_eq hδ ν μ hμ) ▸ (iInf_le _ ρ).trans hρ)
  rw [sinkhornAdjustedRadius_def]; linarith

/-- **Nonemptiness criterion for positive-temperature Sinkhorn balls.** -/
theorem nonempty_sinkhornProbaBall_iff_adjustedRadius_nonneg {δ : ℝ≥0} (hδ : 0 < δ)
    (ν μ : ProbabilityMeasure X) (hμ : HasFiniteMoment 1 (μ : Measure X)) {ε : ℝ} (hε : 0 ≤ ε) :
    (sinkhornProbaBall δ ν μ ε).Nonempty ↔ 0 ≤ sinkhornAdjustedRadius δ ν μ ε :=
  ⟨fun ⟨_, hρ⟩ ↦ adjustedRadius_nonneg_of_mem_sinkhornProbaBall hδ hμ hε hρ,
   nonempty_sinkhornProbaBall_of_adjustedRadius_nonneg hδ ν μ hμ⟩

/-- **Strict feasibility criterion for positive-temperature Sinkhorn balls.** -/
theorem exists_sinkhornEDist_lt_iff_adjustedRadius_pos {δ : ℝ≥0} (hδ : 0 < δ)
    (ν μ : ProbabilityMeasure X) (hμ : HasFiniteMoment 1 (μ : Measure X)) (ε : ℝ) :
    (∃ ρ : ProbabilityMeasure X,
        sinkhornEDist δ ν.toMeasure μ.toMeasure ρ.toMeasure < ENNReal.ofReal ε) ↔
      0 < sinkhornAdjustedRadius δ ν μ ε := by
  constructor
  · rintro ⟨ρ, hρ⟩
    have hlt := (iInf_sinkhornEDist_eq hδ ν μ hμ) ▸ (iInf_le _ ρ).trans_lt hρ
    have hε_pos : 0 < ε := ENNReal.ofReal_pos.mp (zero_le.trans_lt hlt)
    have hreal := (ENNReal.ofReal_lt_ofReal_iff hε_pos).mp hlt
    rw [sinkhornAdjustedRadius_def]; linarith
  · intro hpos
    obtain ⟨ρ₀, hρ₀⟩ := exists_eq_iInf_sinkhornEDist hδ ν μ hμ
    have hm_nn := sinkhornAdjustedRadius_le_self hδ ν μ 0
    rw [sinkhornAdjustedRadius_def] at hpos hm_nn
    exact ⟨ρ₀, hρ₀ ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)⟩

end PolishMinimum

section CorrespondenceAndCompact

private lemma lowerHemicontinuous_sinkhornProbaBall_of_adjustedRadius_pos {X Z : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Z]
    {δ : ℝ≥0} (hδ : 0 < δ) (ν : ProbabilityMeasure X)
    {Phat : Z → WassersteinSpace 1 X} (hP : Continuous Phat) {ε : ℝ}
    (hpos : ∀ z, 0 < sinkhornAdjustedRadius δ ν (Phat z : ProbabilityMeasure X) ε) :
    LowerHemicontinuous (fun z ↦ sinkhornProbaBall δ ν (Phat z : ProbabilityMeasure X) ε) := by
  refine lowerHemicontinuous_iff.mpr fun z₀ ↦
    lowerHemicontinuousAt_iff.mpr fun U hU ⟨ρ, hρ_ball, hρU⟩ ↦ ?_
  let μ₀ : ProbabilityMeasure X := (Phat z₀ : ProbabilityMeasure X)
  obtain ⟨ρ₀, hρ₀⟩ := (exists_sinkhornEDist_lt_iff_adjustedRadius_pos hδ ν μ₀
    (Phat z₀).hasFiniteMoment ε).mpr (hpos z₀)
  let t : ℕ → ℝ≥0 := fun n ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹
  obtain ⟨ht_pos, ht_le_r, ht0⟩ := inv_nat_add_one_spec
  have ht_le : ∀ n, t n ≤ 1 := fun n ↦ by exact_mod_cast ht_le_r n
  have ht_sum : ∀ n, (t n : ℝ≥0∞) + ((1 - t n : ℝ≥0) : ℝ≥0∞) = 1 := fun n ↦ by
    exact_mod_cast add_tsub_cancel_of_le (ht_le n)
  have hρ_tend : Tendsto (fun n : ℕ ↦ ProbabilityMeasure.convexComb (ht_sum n) ρ₀ ρ)
      atTop (𝓝 ρ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
    simp_rw [fun n ↦ integral_convexComb_eq (ht_le n) (ht_sum n) ρ₀ ρ
      (f.integrable _) (f.integrable _)]
    simpa only [zero_mul, one_mul, zero_add, sub_zero] using
      (ht0.mul_const _).add (((tendsto_const_nhds (x := (1 : ℝ))).sub ht0).mul_const _)
  obtain ⟨N, hNU⟩ := (hρ_tend.eventually (hU.mem_nhds hρU)).exists
  let ρN : ProbabilityMeasure X := ProbabilityMeasure.convexComb (ht_sum N) ρ₀ ρ
  have hρN_lt : sinkhornEDist δ ν.toMeasure μ₀.toMeasure ρN.toMeasure < ENNReal.ofReal ε := by
    have hconv := sinkhornEDist_convex δ ν.toMeasure μ₀.toMeasure ρ₀.toMeasure ρ.toMeasure
      (add_tsub_cancel_of_le (ht_le N))
    rw [← ProbabilityMeasure.toMeasure_convexComb (ht_sum N) ρ₀ ρ] at hconv
    have h1 := ENNReal.mul_lt_mul_right (ENNReal.coe_ne_zero.2 (ht_pos N).ne')
      ENNReal.coe_ne_top hρ₀
    have h2 := mul_le_mul_right hρ_ball ((1 - t N : ℝ≥0) : ℝ≥0∞)
    refine hconv.trans_lt ((ENNReal.add_lt_add_of_lt_of_le
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h2)
      h1 h2).trans_eq ?_)
    rw [← add_mul, ht_sum N, one_mul]
  exact ((tendsto_sinkhornEDist_of_tendsto_wassersteinSpace δ ν ρN
    hP.continuousAt.tendsto).eventually (isOpen_Iio.mem_nhds hρN_lt)).mono
    fun _ hz ↦ ⟨ρN, hz.le, hNU⟩

/-- **Continuous correspondence theorem for Sinkhorn balls under positive adjusted radius.** -/
theorem isContinuousCorrespondence_sinkhornProbaBall_of_adjustedRadius_pos {X Z : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
    [TopologicalSpace Z] [FirstCountableTopology Z]
    {δ : ℝ≥0} (hδ : 0 < δ) (ν : ProbabilityMeasure X)
    {Phat : Z → WassersteinSpace 1 X} (hP : Continuous Phat) {ε : ℝ}
    (hpos : ∀ z, 0 < sinkhornAdjustedRadius δ ν (Phat z : ProbabilityMeasure X) ε) :
    IsContinuousCorrespondence
      (fun z ↦ sinkhornProbaBall δ ν (Phat z : ProbabilityMeasure X) ε) :=
  ⟨fun z ↦ nonempty_sinkhornProbaBall_of_adjustedRadius_nonneg hδ ν
      (Phat z : ProbabilityMeasure X) (Phat z).hasFiniteMoment (hpos z).le,
   fun z ↦ isCompact_sinkhornProbaBall δ ν (Phat z : ProbabilityMeasure X)
      (Phat z).hasFiniteMoment ε,
   upperHemicontinuous_sinkhornProbaBall δ ν hP ε,
   lowerHemicontinuous_sinkhornProbaBall_of_adjustedRadius_pos hδ ν hP hpos⟩

/-- **Uniform positivity of the adjusted Sinkhorn radius on compact spaces.** -/
theorem exists_temp_forall_adjustedRadius_ge_of_compactSpace {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (ν : ProbabilityMeasure X) [(ν : Measure X).IsOpenPosMeasure] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ δ : ℝ≥0, 0 < δ → δ < δ₀ →
      ∀ μ : ProbabilityMeasure X, ε / 4 ≤ sinkhornAdjustedRadius δ ν μ ε := by
  obtain ⟨x₀⟩ := ν.nonempty
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover (fun z : X ↦ Metric.ball z (ε / 4))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩)
  obtain ⟨z_init, hz_init⟩ := mem_iUnion.mp (ht_cov (mem_univ x₀))
  have ht_ne : t.Nonempty := ⟨z_init, (mem_iUnion.mp hz_init).1⟩
  have hp_pos_z : ∀ z ∈ t, 0 < ((ν : Measure X) (Metric.ball z (ε / 4))).toReal := fun z _ ↦
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_ne_zero (ν : Measure X) ⟨z, Metric.mem_ball_self (by positivity)⟩)
      (measure_ne_top _ _)
  set p_min : ℝ := t.inf' ht_ne (fun z ↦ ((ν : Measure X) (Metric.ball z (ε / 4))).toReal)
  have hp_min_pos : 0 < p_min := (Finset.lt_inf'_iff ht_ne).mpr hp_pos_z
  have hp_min_le : p_min ≤ 1 := by
    refine (Finset.inf'_le _ (mem_iUnion.mp hz_init).1).trans ?_
    simpa using ENNReal.toReal_mono (measure_ne_top (ν : Measure X) Set.univ)
      (measure_mono (subset_univ _))
  have hden_pos : 0 < -Real.log p_min + 1 := by
    linarith [Real.log_nonpos hp_min_pos.le hp_min_le]
  refine ⟨⟨(ε / 4) / (-Real.log p_min + 1), by positivity⟩,
    show (0 : ℝ) < (ε / 4) / (-Real.log p_min + 1) by positivity, fun δ hδ hδlt μ ↦ ?_⟩
  have hδr : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
  have hlb_pt : ∀ x : X, (δ : ℝ) * Real.log p_min - ε / 2 ≤
      (δ : ℝ) * Real.log (sinkhornPartition δ ν.toMeasure x) := fun x ↦ by
    obtain ⟨z, hz1⟩ := mem_iUnion.mp (ht_cov (mem_univ x))
    obtain ⟨hzt, hxz⟩ := mem_iUnion.mp hz1
    have hxz' : dist x z < ε / 4 := Metric.mem_ball.mp hxz
    have hub := neg_mul_log_sinkhornPartition_le hδ ν.toMeasure x z (hp_pos_z z hzt)
    have hlog_mono := Real.log_le_log hp_min_pos (Finset.inf'_le _ hzt)
    nlinarith
  have hint_log := (integrable_log_sinkhornPartition hδ ν.toMeasure μ.toMeasure
    (hasFiniteMoment_of_boundedSpace (μ : Measure X))).const_mul (δ : ℝ)
  have hint_lb : (δ : ℝ) * Real.log p_min - ε / 2 ≤
      (δ : ℝ) * ∫ x, Real.log (sinkhornPartition δ ν.toMeasure x) ∂μ.toMeasure := by
    rw [← integral_const_mul]
    simpa using integral_mono (integrable_const _) hint_log hlb_pt
  have hδ_lt_r : (δ : ℝ) < (ε / 4) / (-Real.log p_min + 1) := hδlt
  have hmul_lt : (δ : ℝ) * (-Real.log p_min) < ε / 4 :=
    calc (δ : ℝ) * (-Real.log p_min)
        ≤ (δ : ℝ) * (-Real.log p_min + 1) := by
          nlinarith [Real.log_nonpos hp_min_pos.le hp_min_le]
      _ < ((ε / 4) / (-Real.log p_min + 1)) * (-Real.log p_min + 1) :=
          mul_lt_mul_of_pos_right hδ_lt_r hden_pos
      _ = ε / 4 := div_mul_cancel₀ _ hden_pos.ne'
  rw [sinkhornAdjustedRadius_def]; linarith

end CorrespondenceAndCompact

/-! ### 3. Strong Lagrangian duality for Sinkhorn DRO -/

section StrongDuality

private lemma klDiv_tilted_eq_ofReal {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] {f : X → ℝ}
    (hexp : Integrable (fun y ↦ Real.exp (f y)) Q) (hf : Integrable f (Q.tilted f)) :
    klDiv (Q.tilted f) Q =
      ENNReal.ofReal (∫ y, f y ∂(Q.tilted f) - Real.log (∫ z, Real.exp (f z) ∂Q)) ∧
    0 ≤ ∫ y, f y ∂(Q.tilted f) - Real.log (∫ z, Real.exp (f z) ∂Q) := by
  have : IsProbabilityMeasure (Q.tilted f) := isProbabilityMeasure_tilted hexp
  have hac : Q.tilted f ≪ Q := tilted_absolutelyContinuous Q f
  have hllr : llr (Q.tilted f) Q =ᵐ[Q.tilted f] fun y ↦ f y - Real.log (∫ z, Real.exp (f z) ∂Q) :=
    hac.ae_le (log_rnDeriv_tilted_left_self hexp)
  have hint : Integrable (llr (Q.tilted f) Q) (Q.tilted f) :=
    (integrable_congr hllr).mpr (hf.sub (integrable_const _))
  have heq_int : ∫ y, llr (Q.tilted f) Q y ∂(Q.tilted f) =
      ∫ y, f y ∂(Q.tilted f) - Real.log (∫ z, Real.exp (f z) ∂Q) := by
    rw [integral_congr_ae hllr, integral_sub hf (integrable_const _)]; simp
  exact ⟨by rw [klDiv_of_ac_of_integrable hac hint]; simp [heq_int],
    by simpa [heq_int] using integral_llr_add_sub_measure_univ_nonneg hac hint⟩

variable {X : Type*} [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

private def gibbsPotential (δ : ℝ≥0) (ν : ProbabilityMeasure X) (g : X → ℝ) (t : ℝ)
    (z : X × X) : ℝ :=
  -t * g z.2 - Real.log (∫ w, Real.exp (-t * g w) ∂(gibbsKernel δ ν.toMeasure z.1))

private lemma gibbsPotential_spec {δ : ℝ≥0} (hδ : 0 < δ) (ν μ : ProbabilityMeasure X)
    {g : X → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) (t : ℝ) :
    Measurable (gibbsPotential δ ν g t) ∧
    (∀ z, |gibbsPotential δ ν g t z| ≤ 2 * |t| * M) ∧
    ∫ z, Real.exp (gibbsPotential δ ν g t z) ∂(μ.toMeasure ⊗ₘ gibbsKernel δ ν.toMeasure) = 1 ∧
    ((μ.toMeasure ⊗ₘ gibbsKernel δ ν.toMeasure).tilted (gibbsPotential δ ν g t)).fst =
      μ.toMeasure := by
  have := isMarkovKernel_gibbsKernel_of_pos hδ ν.toMeasure
  have hm : Measurable (gibbsPotential δ ν g t) :=
    ((hg_meas.comp measurable_snd).const_mul (-t)).sub
      ((measurable_log_integral_exp_gibbsKernel hδ ν hg_meas t).comp measurable_fst)
  have hbd_tg : ∀ y, |-t * g y| ≤ |t| * M := fun y ↦ by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hM y) (abs_nonneg t)
  have hbd : ∀ z, |gibbsPotential δ ν g t z| ≤ 2 * |t| * M := fun z ↦ by
    dsimp [gibbsPotential]
    linarith [abs_sub (-t * g z.2)
      (Real.log (∫ w, Real.exp (-t * g w) ∂(gibbsKernel δ ν.toMeasure z.1))),
      hbd_tg z.2, abs_log_integral_exp_gibbsKernel_le hδ ν hg_meas hM t z.1]
  let R := μ.toMeasure ⊗ₘ gibbsKernel δ ν.toMeasure
  have hfiber_one : ∀ x : X,
      ∫ y, Real.exp (gibbsPotential δ ν g t (x, y)) ∂(gibbsKernel δ ν.toMeasure x) = 1 := fun x ↦ by
    have hZpos := integral_exp_pos
      (integrable_of_bounded (gibbsKernel δ ν.toMeasure x) (hg_meas.const_mul (-t)) hbd_tg).2
    have heq : (fun y ↦ Real.exp (gibbsPotential δ ν g t (x, y))) =
        fun y ↦ Real.exp (-t * g y) / ∫ w, Real.exp (-t * g w) ∂(gibbsKernel δ ν.toMeasure x) := by
      ext y; dsimp [gibbsPotential]; rw [Real.exp_sub, Real.exp_log hZpos]
    rw [heq, integral_div, div_self hZpos.ne']
  have hint_one : ∫ z, Real.exp (gibbsPotential δ ν g t z) ∂R = 1 := by
    rw [Measure.integral_compProd (integrable_of_bounded R hm hbd).2]
    simp_rw [hfiber_one]; simp
  refine ⟨hm, hbd, hint_one, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.fst_apply hs, tilted_apply' R _ (measurable_fst hs), hint_one]
  simp_rw [div_one]
  rw [← lintegral_indicator (measurable_fst hs)]
  have hm_ind : Measurable (fun z : X × X ↦ (Prod.fst ⁻¹' s).indicator
      (fun z ↦ ENNReal.ofReal (Real.exp (gibbsPotential δ ν g t z))) z) :=
    ((Real.continuous_exp.measurable.comp hm).ennreal_ofReal).indicator (measurable_fst hs)
  dsimp only [R]; rw [Measure.lintegral_compProd hm_ind]
  have hinner : ∀ x : X, ∫⁻ y, (Prod.fst ⁻¹' s).indicator
      (fun z : X × X ↦ ENNReal.ofReal (Real.exp (gibbsPotential δ ν g t z))) (x, y)
      ∂(gibbsKernel δ ν.toMeasure x) = s.indicator 1 x := fun x ↦ by
    by_cases hxs : x ∈ s
    · simp only [mem_preimage, hxs, indicator_of_mem, Pi.one_apply]
      rw [← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        hfiber_one x, ENNReal.ofReal_one]
      exact (integrable_of_bounded (gibbsKernel δ ν.toMeasure x)
        (hm.comp (measurable_const.prodMk measurable_id)) fun y ↦ hbd (x, y)).2
    · simp [hxs]
  simp_rw [hinner]; rw [lintegral_indicator hs]; simp

private lemma integral_gibbsPotential_coupling {δ : ℝ≥0} (hδ : 0 < δ)
    {ν μ ρ : ProbabilityMeasure X} {π : Measure (X × X)} [IsProbabilityMeasure π]
    (hπ : IsCoupling π μ.toMeasure ρ.toMeasure) {g : X → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : ∀ y, |g y| ≤ M) (t : ℝ) :
    ∫ z, gibbsPotential δ ν g t z ∂π = -t * ∫ y, g y ∂(ρ : Measure X) -
      ∫ x, Real.log (∫ w, Real.exp (-t * g w) ∂(gibbsKernel δ ν.toMeasure x)) ∂μ.toMeasure := by
  have hint1 : Integrable (fun z : X × X ↦ -t * g z.2) π :=
    (integrable_of_bounded π ((hg_meas.comp measurable_snd).const_mul (-t)) fun z ↦ by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hM z.2) (abs_nonneg t)).1
  have hint2 : Integrable (fun z : X × X ↦
      Real.log (∫ w, Real.exp (-t * g w) ∂(gibbsKernel δ ν.toMeasure z.1))) π :=
    (integrable_of_bounded π
      ((measurable_log_integral_exp_gibbsKernel hδ ν hg_meas t).comp measurable_fst)
      fun z ↦ abs_log_integral_exp_gibbsKernel_le hδ ν hg_meas hM t z.1).1
  change ∫ z, (-t * g z.2 -
    Real.log (∫ w, Real.exp (-t * g w) ∂(gibbsKernel δ ν.toMeasure z.1))) ∂π = _
  rw [integral_sub hint1 hint2]
  have hm_snd := (integral_map (μ := π) measurable_snd.aemeasurable
    (hg_meas.const_mul (-t)).aestronglyMeasurable).symm
  have hm_fst := (integral_map (μ := π) measurable_fst.aemeasurable
    (measurable_log_integral_exp_gibbsKernel hδ ν hg_meas t).aestronglyMeasurable).symm
  rw [hm_snd, ← Measure.snd, hπ.snd_eq, integral_const_mul, hm_fst, ← Measure.fst, hπ.fst_eq]

private lemma sinkhornDualObjective_le_integral {δ : ℝ≥0} (hδ : 0 < δ)
    {ν μ ρ : ProbabilityMeasure X} (hμ : HasFiniteMoment 1 (μ : Measure X))
    {ε : ℝ} (hε_bar : 0 ≤ sinkhornAdjustedRadius δ ν μ ε)
    (hρ : ρ ∈ sinkhornProbaBall δ ν μ ε) {g : X → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) {lam : ℝ} (hlam : 0 < lam) :
    sinkhornDualObjective δ ν μ ε g lam ≤ ∫ y, g y ∂(ρ : Measure X) := by
  obtain ⟨M, hM⟩ := hg_bdd
  have := isMarkovKernel_gibbsKernel_of_pos hδ ν.toMeasure
  have hδr : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
  have hld : 0 < lam * (δ : ℝ) := mul_pos hlam hδr
  set t : ℝ := (lam * (δ : ℝ))⁻¹
  obtain ⟨π, hπ, hπ_eq⟩ := exists_isCoupling_eq_sinkhornEDist δ ν μ ρ
  set m : ℝ := -(δ : ℝ) * ∫ x, Real.log (sinkhornPartition δ ν.toMeasure x) ∂μ.toMeasure
  have hm_nn : 0 ≤ m := by
    have hle := sinkhornAdjustedRadius_le_self hδ ν μ 0
    rw [sinkhornAdjustedRadius_def] at hle; dsimp [m]; linarith
  set ε_bar : ℝ := sinkhornAdjustedRadius δ ν μ ε
  have hkl_le : klDiv π.toMeasure (μ.toMeasure ⊗ₘ gibbsKernel δ ν.toMeasure) ≤
      ENNReal.ofReal (ε_bar / (δ : ℝ)) := by
    have h1 : (δ : ℝ≥0∞) * klDiv π.toMeasure (μ.toMeasure ⊗ₘ gibbsKernel δ ν.toMeasure) +
        ENNReal.ofReal m ≤ ENNReal.ofReal ε_bar + ENNReal.ofReal m := by
      rw [← lintegral_edist_add_mul_klDiv_eq_gibbsKernel hδ ν.toMeasure hμ hπ, hπ_eq,
        ← ENNReal.ofReal_add hε_bar hm_nn,
        show ε_bar + m = ε by dsimp [ε_bar, m]; rw [sinkhornAdjustedRadius_def]; ring]
      exact hρ
    rw [ENNReal.ofReal_div_of_pos hδr, ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.mpr hδ.ne'))
      (Or.inl ENNReal.coe_ne_top)).mpr
      (by rw [mul_comm]; exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h1)
  obtain ⟨hmF, hbdF, hint_one, -⟩ := gibbsPotential_spec hδ ν μ hg_meas hM t
  have hdv := ofReal_integral_sub_log_integral_exp_le_klDiv
    (integrable_of_bounded π.toMeasure hmF hbdF).1
    (integrable_of_bounded (μ.toMeasure ⊗ₘ gibbsKernel δ ν.toMeasure) hmF hbdF).2
  rw [hint_one, Real.log_one, sub_zero] at hdv
  have hle_real := (ENNReal.ofReal_le_ofReal_iff (div_nonneg hε_bar hδr.le)).mp (hdv.trans hkl_le)
  rw [integral_gibbsPotential_coupling hδ hπ hg_meas hM t] at hle_real
  have hmul := mul_le_mul_of_nonneg_left hle_real hld.le
  rw [mul_sub, show (lam * (δ : ℝ)) * (-t * ∫ y, g y ∂(ρ : Measure X)) =
      -∫ y, g y ∂(ρ : Measure X) by dsimp [t]; field_simp [hld.ne'],
    show (lam * (δ : ℝ)) * (ε_bar / (δ : ℝ)) = lam * ε_bar by field_simp [hδr.ne']] at hmul
  rw [sinkhornDualObjective_eq_gibbs hδ ν μ hμ ε hg_meas ⟨M, hM⟩ hlam]
  have heq_log : (fun x ↦ Real.log
      (∫ y, Real.exp (-g y / (lam * (δ : ℝ))) ∂(gibbsKernel δ ν.toMeasure x))) =
      fun x ↦ Real.log (∫ w, Real.exp (-t * g w) ∂(gibbsKernel δ ν.toMeasure x)) := by
    ext x; congr 1
    exact integral_congr_ae (ae_of_all _ fun y ↦ congrArg Real.exp (by dsimp [t]; ring))
  simp_rw [heq_log]; dsimp [ε_bar] at hmul ⊢; linarith

/-- Under `0 ≤ sinkhornAdjustedRadius δ ν μ ε` and bounded measurable `g`, the dual objective image
over `(0, ∞)` is bounded above. -/
theorem bddAbove_image_sinkhornDualObjective {δ : ℝ≥0} (hδ : 0 < δ)
    (ν μ : ProbabilityMeasure X) (hμ : HasFiniteMoment 1 (μ : Measure X))
    {ε : ℝ} (hε_bar : 0 ≤ sinkhornAdjustedRadius δ ν μ ε)
    {g : X → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) :
    BddAbove (sinkhornDualObjective δ ν μ ε g '' Set.Ioi (0 : ℝ)) := by
  obtain ⟨ρ₀, hρ₀⟩ := nonempty_sinkhornProbaBall_of_adjustedRadius_nonneg hδ ν μ hμ hε_bar
  refine ⟨∫ y, g y ∂(ρ₀ : Measure X), ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩
  exact sinkhornDualObjective_le_integral hδ hμ hε_bar hρ₀ hg_meas hg_bdd hlam

private lemma continuous_integral_exp_gibbsPotential_mul {δ : ℝ≥0} (hδ : 0 < δ)
    (ν μ : ProbabilityMeasure X) {g : X → ℝ} (hg_meas : Measurable g) {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) :
    (∀ z, Continuous (fun t ↦ gibbsPotential δ ν g t z)) ∧
    (∀ {H : ℝ → X × X → ℝ} {C₁ C₂ : ℝ}, 0 ≤ C₁ → 0 ≤ C₂ →
      (∀ t, Measurable (H t)) → (∀ t z, |H t z| ≤ C₁ + C₂ * |t|) →
      (∀ z, Continuous (fun t ↦ H t z)) →
      Continuous (fun t ↦ ∫ z, Real.exp (gibbsPotential δ ν g t z) * H t z
        ∂(μ.toMeasure ⊗ₘ gibbsKernel δ ν.toMeasure))) := by
  obtain ⟨x₀⟩ := ν.nonempty
  have hM0 : 0 ≤ M := (abs_nonneg (g x₀)).trans (hM x₀)
  have := isMarkovKernel_gibbsKernel_of_pos hδ ν.toMeasure
  have hspec := fun t ↦ gibbsPotential_spec hδ ν μ hg_meas hM t
  have hts_bdd : ∀ {ts : ℕ → ℝ} {t₀ : ℝ}, Tendsto ts atTop (𝓝 t₀) →
      ∃ B > 0, ∀ n, |ts n| ≤ B := fun {ts t₀} hts ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hts 1 zero_lt_one
    refine ⟨|t₀| + 1 + ∑ k ∈ Finset.range N, |ts k|, by positivity, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have hd := hN n hn; rw [Real.dist_eq] at hd
      exact (by linarith [abs_sub_abs_le_abs_sub (ts n) t₀] : |ts n| ≤ |t₀| + 1).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    · have hle := Finset.single_le_sum (f := fun k ↦ |ts k|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (not_le.mp hn))
      linarith [abs_nonneg t₀]
  have hF_cont_z : ∀ z, Continuous (fun t ↦ gibbsPotential δ ν g t z) := fun z ↦ by
    rw [continuous_iff_seqContinuous]; intro ts t₀ hts
    obtain ⟨B, hB_pos, hB⟩ := hts_bdd hts
    have hZ_tend : Tendsto (fun n ↦ ∫ w, Real.exp (-ts n * g w) ∂(gibbsKernel δ ν.toMeasure z.1))
        atTop (𝓝 (∫ w, Real.exp (-t₀ * g w) ∂(gibbsKernel δ ν.toMeasure z.1))) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (B * M))
        (fun n ↦ (Real.continuous_exp.measurable.comp
          (hg_meas.const_mul (-ts n))).aestronglyMeasurable)
        (integrable_const _)
        (fun n ↦ ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
          rw [abs_mul, abs_neg]; exact mul_le_mul (hB n) (hM w) (abs_nonneg _) hB_pos.le)
        (ae_of_all _ fun w ↦ Real.continuous_exp.continuousAt.tendsto.comp
          ((hts.neg).mul_const (g w)))
    have hbd0 : ∀ y, |-t₀ * g y| ≤ |t₀| * M := fun y ↦ by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hM y) (abs_nonneg t₀)
    have hZ0_pos := integral_exp_pos
      (integrable_of_bounded (gibbsKernel δ ν.toMeasure z.1) (hg_meas.const_mul (-t₀)) hbd0).2
    exact ((hts.neg).mul_const (g z.2)).sub
      ((Real.continuousAt_log hZ0_pos.ne').tendsto.comp hZ_tend)
  refine ⟨hF_cont_z, fun {H C₁ C₂} hC₁ hC₂ hHm hHbd hHcont ↦ ?_⟩
  rw [continuous_iff_seqContinuous]; intro ts t₀ hts
  obtain ⟨B, hB_pos, hB⟩ := hts_bdd hts
  refine tendsto_integral_of_dominated_convergence
    (fun _ ↦ Real.exp (2 * B * M) * (C₁ + C₂ * B))
    (fun n ↦ ((Real.continuous_exp.measurable.comp (hspec (ts n)).1).mul
      (hHm (ts n))).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans
      ((hspec (ts n)).2.1 z |>.trans (mul_le_mul_of_nonneg_right (by linarith [hB n]) hM0))))
      ((hHbd (ts n) z).trans (by nlinarith [hB n])) (abs_nonneg _) (Real.exp_pos _).le
  · exact (Real.continuous_exp.continuousAt.tendsto.comp
      ((hF_cont_z z).continuousAt.tendsto.comp hts)).mul
      ((hHcont z).continuousAt.tendsto.comp hts)

/-- **Strong Lagrangian duality for Sinkhorn DRO.** -/
theorem sInf_integral_sinkhornProbaBall_eq_sSup_dual {δ : ℝ≥0} (hδ : 0 < δ)
    (ν μ : ProbabilityMeasure X) (hμ : HasFiniteMoment 1 (μ : Measure X))
    {ε : ℝ} (hε_bar : 0 ≤ sinkhornAdjustedRadius δ ν μ ε)
    {g : X → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) :
    sInf ((fun ρ : ProbabilityMeasure X ↦ ∫ y, g y ∂(ρ : Measure X)) ''
        sinkhornProbaBall δ ν μ ε) =
      sSup (sinkhornDualObjective δ ν μ ε g '' Set.Ioi (0 : ℝ)) := by
  set P := sInf ((fun ρ : ProbabilityMeasure X ↦ ∫ y, g y ∂(ρ : Measure X)) ''
    sinkhornProbaBall δ ν μ ε)
  set D := sSup (sinkhornDualObjective δ ν μ ε g '' Set.Ioi (0 : ℝ))
  have hball_ne := nonempty_sinkhornProbaBall_of_adjustedRadius_nonneg hδ ν μ hμ hε_bar
  have hbdd_P := bddBelow_image_integral_sinkhornProbaBall δ ν μ ε hg_bdd
  have hbdd_D := bddAbove_image_sinkhornDualObjective hδ ν μ hμ hε_bar hg_meas hg_bdd
  refine le_antisymm ?_ (csSup_le (Set.nonempty_Ioi.image _) fun _ ⟨lam, hlam, hEq⟩ ↦
    hEq ▸ le_csInf (hball_ne.image _) fun _ ⟨ρ, hρ, hρEq⟩ ↦
      hρEq ▸ sinkhornDualObjective_le_integral hδ hμ hε_bar hρ hg_meas hg_bdd hlam)
  obtain ⟨M, hM⟩ := hg_bdd
  obtain ⟨x₀⟩ := ν.nonempty
  have hM0 : 0 ≤ M := (abs_nonneg (g x₀)).trans (hM x₀)
  have hδr : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
  have := isMarkovKernel_gibbsKernel_of_pos hδ ν.toMeasure
  let R : Measure (X × X) := μ.toMeasure ⊗ₘ gibbsKernel δ ν.toMeasure
  let F : ℝ → X × X → ℝ := gibbsPotential δ ν g
  have hspec := fun t ↦ gibbsPotential_spec hδ ν μ hg_meas hM t
  obtain ⟨hF_cont_z, hcont_tilted⟩ := continuous_integral_exp_gibbsPotential_mul hδ ν μ hg_meas hM
  let πt : ℝ → Measure (X × X) := fun t ↦ R.tilted (F t)
  have hπt_prob : ∀ t, IsProbabilityMeasure (πt t) := fun t ↦
    isProbabilityMeasure_tilted (integrable_of_bounded R (hspec t).1 (hspec t).2.1).2
  let ρt : ℝ → ProbabilityMeasure X := fun t ↦ ⟨(πt t).snd, by have := hπt_prob t; infer_instance⟩
  have hπt_coup : ∀ t, IsCoupling (πt t) μ.toMeasure (ρt t).toMeasure := fun t ↦
    ⟨(hspec t).2.2.2, rfl⟩
  let φ : ℝ → ℝ := fun t ↦ ∫ z, F t z ∂(πt t)
  have hkl_t : ∀ t, klDiv (πt t) R = ENNReal.ofReal (φ t) ∧ 0 ≤ φ t := fun t ↦ by
    have := hπt_prob t
    have hkl := klDiv_tilted_eq_ofReal R (integrable_of_bounded R (hspec t).1 (hspec t).2.1).2
      (integrable_of_bounded (πt t) (hspec t).1 (hspec t).2.1).1
    rwa [(hspec t).2.2.1, Real.log_one, sub_zero] at hkl
  have hφ_zero : φ 0 = 0 := by
    have hF0 : F 0 = 0 := by ext z; simp [F, gibbsPotential]
    simp [φ, hF0]
  set ε_bar : ℝ := sinkhornAdjustedRadius δ ν μ ε
  have hfeas_t : ∀ t, (δ : ℝ) * φ t ≤ ε_bar → ρt t ∈ sinkhornProbaBall δ ν μ ε := fun t ht ↦ by
    rw [mem_sinkhornProbaBall_iff]
    refine (sinkhornCost_le (hπt_coup t) _ δ ν.toMeasure).trans ?_
    rw [lintegral_edist_add_mul_klDiv_eq_gibbsKernel hδ ν.toMeasure hμ (hπt_coup t), (hkl_t t).1]
    have hm_nn := sinkhornAdjustedRadius_le_self hδ ν μ 0
    rw [sinkhornAdjustedRadius_def] at hm_nn
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg δ),
      ← ENNReal.ofReal_add (mul_nonneg hδr.le (hkl_t t).2) (by linarith)]
    dsimp [ε_bar] at ht; rw [sinkhornAdjustedRadius_def] at ht
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hdual_eq : ∀ {lam : ℝ}, 0 < lam → sinkhornDualObjective δ ν μ ε g lam =
      ∫ y, g y ∂(ρt (lam * (δ : ℝ))⁻¹ : Measure X) +
        lam * ((δ : ℝ) * φ (lam * (δ : ℝ))⁻¹ - ε_bar) := fun {lam} hlam ↦ by
    let t := (lam * (δ : ℝ))⁻¹
    have := hπt_prob t
    have hld : 0 < lam * (δ : ℝ) := mul_pos hlam hδr
    have hφ_split : φ t = -t * ∫ y, g y ∂(ρt t : Measure X) -
        ∫ x, Real.log (∫ w, Real.exp (-t * g w) ∂(gibbsKernel δ ν.toMeasure x)) ∂μ.toMeasure :=
      integral_gibbsPotential_coupling hδ (hπt_coup t) hg_meas hM t
    rw [sinkhornDualObjective_eq_gibbs hδ ν μ hμ ε hg_meas ⟨M, hM⟩ hlam]
    have heq_log : (fun x ↦ Real.log
        (∫ y, Real.exp (-g y / (lam * (δ : ℝ))) ∂(gibbsKernel δ ν.toMeasure x))) =
        fun x ↦ Real.log (∫ w, Real.exp (-t * g w) ∂(gibbsKernel δ ν.toMeasure x)) := by
      ext x; congr 1
      exact integral_congr_ae (ae_of_all _ fun y ↦ congrArg Real.exp (by dsimp [t]; ring))
    simp_rw [heq_log]
    have hmul_g : lam * (δ : ℝ) * (t * ∫ y, g y ∂(ρt t : Measure X)) =
        ∫ y, g y ∂(ρt t : Measure X) := by
      rw [← mul_assoc, show lam * (δ : ℝ) * t = 1 by dsimp [t]; field_simp [hld.ne'], one_mul]
    change -lam * ε_bar - lam * (δ : ℝ) *
        ∫ x, Real.log (∫ w, Real.exp (-t * g w) ∂(gibbsKernel δ ν.toMeasure x)) ∂μ.toMeasure =
      ∫ y, g y ∂(ρt t : Measure X) + lam * ((δ : ℝ) * φ t - ε_bar)
    rw [hφ_split]; linarith
  rcases hε_bar.eq_or_lt with hε0 | hε_pos
  · have hP_le0 : P ≤ ∫ y, g y ∂(ρt 0 : Measure X) :=
      csInf_le hbdd_P ⟨ρt 0, hfeas_t 0 (by rw [hφ_zero, mul_zero, ← hε0]), rfl⟩
    have hexp_eq : (fun t ↦ ∫ y, g y ∂(ρt t : Measure X)) =
        fun t ↦ ∫ z, Real.exp (F t z) * g z.2 ∂R := by
      ext t; have := hπt_prob t
      change ∫ y, g y ∂((πt t).map Prod.snd) = _
      rw [integral_map measurable_snd.aemeasurable hg_meas.aestronglyMeasurable,
        integral_tilted, (hspec t).2.2.1]; simp_rw [div_one, smul_eq_mul]
    have hcont_g : Continuous (fun t ↦ ∫ y, g y ∂(ρt t : Measure X)) := by
      rw [hexp_eq]
      exact hcont_tilted hM0 zero_le_one (fun _ ↦ hg_meas.comp measurable_snd)
        (fun t z ↦ (hM z.2).trans (by linarith [abs_nonneg t])) (fun _ ↦ continuous_const)
    let lams : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    have hts : Tendsto (fun n ↦ (lams n * (δ : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hδr)
    refine hP_le0.trans (le_of_tendsto (hcont_g.continuousAt.tendsto.comp hts)
      (Eventually.of_forall fun n ↦ ?_))
    have hlam_pos : 0 < lams n := by dsimp [lams]; positivity
    have hd := hdual_eq hlam_pos
    have hle_sSup : sinkhornDualObjective δ ν μ ε g (lams n) ≤ D :=
      le_csSup hbdd_D ⟨lams n, hlam_pos, rfl⟩
    have hnn : 0 ≤ lams n * ((δ : ℝ) * φ (lams n * (δ : ℝ))⁻¹ - ε_bar) := by
      rw [← hε0, sub_zero]; exact mul_nonneg hlam_pos.le (mul_nonneg hδr.le (hkl_t _).2)
    dsimp only [Function.comp_apply]; linarith
  · have hφ_eq : φ = fun t ↦ ∫ z, Real.exp (F t z) * F t z ∂R := by
      ext t; dsimp [φ]; rw [integral_tilted, (hspec t).2.2.1]; simp_rw [div_one, smul_eq_mul]
    have hφ_cont : Continuous φ := by
      rw [hφ_eq]
      exact hcont_tilted le_rfl (by positivity : 0 ≤ 2 * M) (fun t ↦ (hspec t).1)
        (fun t z ↦ by dsimp [F]; linarith [(hspec t).2.1 z]) hF_cont_z
    by_cases hex : ∃ t₁ : ℝ, 0 < t₁ ∧ ε_bar / (δ : ℝ) ≤ φ t₁
    · obtain ⟨t₁, ht₁_pos, ht₁_ge⟩ := hex
      have htarget_pos : 0 < ε_bar / (δ : ℝ) := div_pos hε_pos hδr
      obtain ⟨t_star, ⟨ht_nn, _⟩, ht_eq⟩ := intermediate_value_Icc ht₁_pos.le
        hφ_cont.continuousOn ⟨by rw [hφ_zero]; exact htarget_pos.le, ht₁_ge⟩
      have ht_pos : 0 < t_star := ht_nn.lt_of_ne' fun h0 ↦ by rw [h0, hφ_zero] at ht_eq; linarith
      let lam_star : ℝ := (t_star * (δ : ℝ))⁻¹
      have hlam_pos : 0 < lam_star := inv_pos.mpr (mul_pos ht_pos hδr)
      have hδφ : (δ : ℝ) * φ t_star = ε_bar := by rw [ht_eq, mul_div_cancel₀ _ hδr.ne']
      have hP_le : P ≤ ∫ y, g y ∂(ρt t_star : Measure X) :=
        csInf_le hbdd_P ⟨ρt t_star, hfeas_t t_star hδφ.le, rfl⟩
      have hd := hdual_eq hlam_pos
      have hinv : (lam_star * (δ : ℝ))⁻¹ = t_star := by
        dsimp [lam_star]; field_simp [ht_pos.ne', hδr.ne']
      rw [hinv, hδφ, sub_self, mul_zero, add_zero] at hd
      exact hP_le.trans (hd ▸ le_csSup hbdd_D ⟨lam_star, hlam_pos, rfl⟩)
    · push Not at hex; by_contra hPD; push Not at hPD
      let lam : ℝ := (P - D) / (2 * ε_bar)
      have hlam_pos : 0 < lam := div_pos (sub_pos.mpr hPD) (by positivity)
      set t := (lam * (δ : ℝ))⁻¹
      have hδφ_le : (δ : ℝ) * φ t ≤ ε_bar :=
        (mul_lt_mul_of_pos_left (hex t (inv_pos.mpr (mul_pos hlam_pos hδr))) hδr).le.trans_eq
          (mul_div_cancel₀ _ hδr.ne')
      have hP_le : P ≤ ∫ y, g y ∂(ρt t : Measure X) :=
        csInf_le hbdd_P ⟨ρt t, hfeas_t t hδφ_le, rfl⟩
      have hd := hdual_eq hlam_pos
      have hle_D : sinkhornDualObjective δ ν μ ε g lam ≤ D := le_csSup hbdd_D ⟨lam, hlam_pos, rfl⟩
      have hnn : 0 ≤ lam * (δ : ℝ) * φ t :=
        mul_nonneg (mul_nonneg hlam_pos.le hδr.le) (hkl_t t).2
      have hlam_eps : lam * ε_bar = (P - D) / 2 := by dsimp [lam]; field_simp [hε_pos.ne']
      dsimp [t] at hP_le hnn; linarith

end StrongDuality

/-! ### 4. Zero-temperature limit and prior-positivity sharpness -/

section ZeroTempLimit

variable {X : Type*} [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma gibbsKernel_dist_and_klDiv_le {τ : ℝ≥0} (hτ : 0 < τ) (ν : ProbabilityMeasure X)
    (y : X) :
    Integrable (fun z ↦ dist y z) (gibbsKernel τ ν.toMeasure y) ∧
    ∫ z, dist y z ∂(gibbsKernel τ ν.toMeasure y) ≤
      -(τ : ℝ) * Real.log (sinkhornPartition τ ν.toMeasure y) ∧
    klDiv (gibbsKernel τ ν.toMeasure y) ν.toMeasure ≤
      ENNReal.ofReal (-Real.log (sinkhornPartition τ ν.toMeasure y)) := by
  have hτr : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  have hexp : Integrable (fun z ↦ Real.exp (-(dist y z / (τ : ℝ)))) ν.toMeasure := by
    simpa only [neg_div] using integrable_exp_neg_dist_div τ ν.toMeasure y
  have hint_d : Integrable (fun z ↦ dist y z) (gibbsKernel τ ν.toMeasure y) := by
    rw [gibbsKernel_eq_tilted hτ ν.toMeasure y, integrable_tilted_iff hexp]
    have hcont : Continuous (fun z ↦ Real.exp (-(dist y z / (τ : ℝ))) • dist y z) :=
      (Real.continuous_exp.comp
        (((continuous_const.dist continuous_id).div_const (τ : ℝ)).neg)).smul
        (continuous_const.dist continuous_id)
    refine .of_bound hcont.aestronglyMeasurable (τ : ℝ) (ae_of_all _ fun z ↦ ?_)
    set u : ℝ := dist y z / (τ : ℝ)
    have hu_exp : Real.exp (-u) * u ≤ 1 :=
      (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u))
        (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le dist_nonneg),
      show dist y z = (τ : ℝ) * u by dsimp [u]; field_simp [hτr.ne']]
    nlinarith
  have hint_f : Integrable (fun z ↦ -(dist y z / (τ : ℝ)))
      (ν.toMeasure.tilted (fun z ↦ -(dist y z / (τ : ℝ)))) := by
    rw [← gibbsKernel_eq_tilted hτ ν.toMeasure y]; exact (hint_d.div_const (τ : ℝ)).neg
  obtain ⟨hkl, hnn⟩ := klDiv_tilted_eq_ofReal ν.toMeasure hexp hint_f
  rw [← gibbsKernel_eq_tilted hτ ν.toMeasure y,
    show (∫ z, Real.exp (-(dist y z / (τ : ℝ))) ∂ν.toMeasure) = sinkhornPartition τ ν.toMeasure y by
      simp_rw [sinkhornPartition_def, neg_div], integral_neg, integral_div] at hkl hnn
  have hd_nn : 0 ≤ ∫ z, dist y z ∂(gibbsKernel τ ν.toMeasure y) :=
    integral_nonneg fun _ ↦ dist_nonneg
  have hmul := mul_le_mul_of_nonneg_left hnn hτr.le
  rw [mul_sub, mul_neg, mul_div_cancel₀ _ hτr.ne'] at hmul
  exact ⟨hint_d, by linarith, hkl.trans_le (ENNReal.ofReal_le_ofReal
    (by linarith [div_nonneg hd_nn hτr.le]))⟩

private lemma tendsto_gibbsKernel_dist_and_cont (ν : ProbabilityMeasure X)
    [(ν : Measure X).IsOpenPosMeasure] {τs : ℕ → ℝ≥0} (hτ_pos : ∀ n, 0 < τs n)
    (hτ_tend : Tendsto (fun n ↦ (τs n : ℝ)) atTop (𝓝 0))
    {g : X → ℝ} (hg_cont : Continuous g) {M : ℝ} (hM : ∀ z, |g z| ≤ M) (y : X) :
    Tendsto (fun n ↦ ∫ z, dist y z ∂(gibbsKernel (τs n) ν.toMeasure y)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∫ z, g z ∂(gibbsKernel (τs n) ν.toMeasure y)) atTop (𝓝 (g y)) := by
  have hM0 : 0 ≤ M := (abs_nonneg (g y)).trans (hM y)
  have hd_tend : Tendsto (fun n ↦ ∫ z, dist y z ∂(gibbsKernel (τs n) ν.toMeasure y))
      atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun r hr ↦ by
    set p : ℝ := ((ν : Measure X) (Metric.ball y (r / 2))).toReal
    have hp_pos : 0 < p := ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_ne_zero (ν : Measure X)
        ⟨y, Metric.mem_ball_self (by positivity)⟩) (measure_ne_top _ _)
    have hlim : Tendsto (fun n ↦ (τs n : ℝ) * (-Real.log p) + r / 2) atTop (𝓝 (r / 2)) := by
      simpa only [zero_mul, zero_add] using (hτ_tend.mul_const (-Real.log p)).add tendsto_const_nhds
    obtain ⟨N, hN⟩ :=
      (hlim.eventually (isOpen_Iio.mem_nhds (half_lt_self hr))).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ dist_nonneg)]
    refine ((gibbsKernel_dist_and_klDiv_le (hτ_pos n) ν y).2.1.trans ?_).trans_lt (hN n hn)
    simpa [dist_self] using neg_mul_log_sinkhornPartition_le (hτ_pos n) ν.toMeasure y y hp_pos
  refine ⟨hd_tend, Metric.tendsto_atTop.mpr fun r hr ↦ ?_⟩
  obtain ⟨s, hs_pos, hs⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (r / 2) (by positivity)
  have hlim_g : Tendsto (fun n ↦ r / 2 + (2 * M / s) *
      ∫ z, dist y z ∂(gibbsKernel (τs n) ν.toMeasure y)) atTop (𝓝 (r / 2)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := r / 2)).add (hd_tend.const_mul (2 * M / s))
  obtain ⟨N, hN⟩ :=
    (hlim_g.eventually (isOpen_Iio.mem_nhds (half_lt_self hr))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  have := isMarkovKernel_gibbsKernel_of_pos (hτ_pos n) ν.toMeasure
  obtain ⟨hint_d, -, -⟩ := gibbsKernel_dist_and_klDiv_le (hτ_pos n) ν y
  have hint_g := (integrable_of_bounded (gibbsKernel (τs n) ν.toMeasure y) hg_cont.measurable hM).1
  have hint_sub : Integrable (fun z ↦ g z - g y) (gibbsKernel (τs n) ν.toMeasure y) :=
    hint_g.sub (integrable_const (g y))
  have hint_rhs : Integrable (fun z ↦ r / 2 + (2 * M / s) * dist y z)
      (gibbsKernel (τs n) ν.toMeasure y) :=
    (integrable_const (r / 2)).add (hint_d.const_mul (2 * M / s))
  rw [Real.dist_eq, show ∫ z, g z ∂(gibbsKernel (τs n) ν.toMeasure y) - g y =
      ∫ z, (g z - g y) ∂(gibbsKernel (τs n) ν.toMeasure y) by
    rw [integral_sub hint_g (integrable_const _)]; simp]
  refine abs_integral_le_integral_abs.trans_lt
    ((integral_mono hint_sub.abs hint_rhs fun z ↦ ?_).trans_lt ?_)
  · by_cases hzy : dist y z < s
    · have hlt := hs (by rwa [dist_comm]); rw [Real.dist_eq] at hlt
      linarith [show 0 ≤ (2 * M / s) * dist y z by positivity]
    · push Not at hzy
      have h2M : |g z - g y| ≤ 2 * M :=
        (abs_sub (g z) (g y)).trans (by linarith [hM z, hM y])
      have hdiv : 2 * M ≤ (2 * M / s) * dist y z := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hs_pos]
        exact mul_le_mul_of_nonneg_left hzy (by positivity)
      linarith
  · rw [integral_add (integrable_const _) (hint_d.const_mul _), integral_const_mul]
    simpa using hN n hn

private lemma exists_convexComb_lt_sinkhornProbaBall_zero
    (ν μ : ProbabilityMeasure X) (hμ : HasFiniteMoment 1 (μ : Measure X)) {ε : ℝ} (hε : 0 < ε)
    {g : X → ℝ} (hg_cont : Continuous g) {M : ℝ} (hM : ∀ y, |g y| ≤ M)
    {ρ₀ : ProbabilityMeasure X} (hρ₀ : ρ₀ ∈ sinkhornProbaBall 0 ν μ ε) {η : ℝ} (hη : 0 < η) :
    ∃ (tr : ℝ) (ρt : ProbabilityMeasure X), 0 < tr ∧ tr ≤ 1 / 2 ∧
      HasFiniteMoment 1 (ρt : Measure X) ∧
      ∫ y, g y ∂(ρt : Measure X) ≤ ∫ y, g y ∂(ρ₀ : Measure X) + η / 2 ∧
      sinkhornEDist 0 ν.toMeasure μ.toMeasure ρt.toMeasure ≤ ENNReal.ofReal ((1 - tr) * ε) := by
  obtain ⟨x₀⟩ := μ.nonempty
  have hM0 : 0 ≤ M := (abs_nonneg (g x₀)).trans (hM x₀)
  let tr : ℝ := min (1 / 2) (η / (4 * (M + 1)))
  have htr_pos : 0 < tr := lt_min (by norm_num) (by positivity)
  have htr_le_half : tr ≤ 1 / 2 := min_le_left _ _
  let t : ℝ≥0 := ⟨tr, htr_pos.le⟩
  have ht_le : t ≤ 1 := by change tr ≤ 1; linarith
  have ht_sum : (t : ℝ≥0∞) + ((1 - t : ℝ≥0) : ℝ≥0∞) = 1 := by
    exact_mod_cast add_tsub_cancel_of_le ht_le
  let ρt : ProbabilityMeasure X := ProbabilityMeasure.convexComb ht_sum μ ρ₀
  have hg_μ := (integrable_of_bounded μ.toMeasure hg_cont.measurable hM).1
  have hg_ρ₀ := (integrable_of_bounded ρ₀.toMeasure hg_cont.measurable hM).1
  have hg_ρt_le : ∫ y, g y ∂(ρt : Measure X) ≤ ∫ y, g y ∂(ρ₀ : Measure X) + η / 2 := by
    rw [integral_convexComb_eq ht_le ht_sum μ ρ₀ hg_μ hg_ρ₀]
    change tr * ∫ y, g y ∂(μ : Measure X) + (1 - tr) * ∫ y, g y ∂(ρ₀ : Measure X) ≤ _
    have habs_μ : |∫ y, g y ∂(μ : Measure X)| ≤ M :=
      abs_integral_le_integral_abs.trans
        ((integral_mono hg_μ.abs (integrable_const M) hM).trans_eq (by simp))
    have habs_ρ₀ : |∫ y, g y ∂(ρ₀ : Measure X)| ≤ M :=
      abs_integral_le_integral_abs.trans
        ((integral_mono hg_ρ₀.abs (integrable_const M) hM).trans_eq (by simp))
    have hdiff : ∫ y, g y ∂(μ : Measure X) - ∫ y, g y ∂(ρ₀ : Measure X) ≤ 2 * (M + 1) := by
      linarith [le_abs_self (∫ y, g y ∂(μ : Measure X)), neg_le_of_abs_le habs_ρ₀]
    have hmul_eta : tr * (2 * (M + 1)) ≤ η / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (by field_simp; ring)
    have hlin : tr * ∫ y, g y ∂(μ : Measure X) + (1 - tr) * ∫ y, g y ∂(ρ₀ : Measure X) =
        ∫ y, g y ∂(ρ₀ : Measure X) +
          tr * (∫ y, g y ∂(μ : Measure X) - ∫ y, g y ∂(ρ₀ : Measure X)) := by ring
    rw [hlin]; linarith [mul_le_mul_of_nonneg_left hdiff htr_pos.le]
  have hW_ρt : sinkhornEDist 0 ν.toMeasure μ.toMeasure ρt.toMeasure ≤
      ENNReal.ofReal ((1 - tr) * ε) := by
    have hself : sinkhornEDist 0 ν.toMeasure μ.toMeasure μ.toMeasure = 0 := by
      rw [sinkhornEDist_zero measurable_edist, wassersteinEDist_self]
    have hconv := sinkhornEDist_convex 0 ν.toMeasure μ.toMeasure μ.toMeasure ρ₀.toMeasure
      (add_tsub_cancel_of_le ht_le)
    rw [← ProbabilityMeasure.toMeasure_convexComb ht_sum μ ρ₀, hself, mul_zero, zero_add] at hconv
    refine hconv.trans ?_
    have h1 := mul_le_mul_right hρ₀ ((1 - t : ℝ≥0) : ℝ≥0∞)
    have h1_tr : 0 ≤ 1 - (t : ℝ) := by change 0 ≤ 1 - tr; linarith
    rwa [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub ht_le, NNReal.coe_one,
      ← ENNReal.ofReal_mul h1_tr] at h1
  have hρt_ball : ρt ∈ sinkhornProbaBall 0 ν μ ε :=
    hW_ρt.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  exact ⟨tr, ρt, htr_pos, htr_le_half, hasFiniteMoment_of_mem_sinkhornProbaBall hμ hρt_ball,
    hg_ρt_le, hW_ρt⟩

private lemma exists_mem_sinkhornProbaBall_eventually_of_zero
    (ν μ : ProbabilityMeasure X) [(ν : Measure X).IsOpenPosMeasure]
    (hμ : HasFiniteMoment 1 (μ : Measure X)) {ε : ℝ} (hε : 0 < ε)
    {g : X → ℝ} (hg_cont : Continuous g) {M : ℝ} (hM : ∀ y, |g y| ≤ M)
    {ρ₀ : ProbabilityMeasure X} (hρ₀ : ρ₀ ∈ sinkhornProbaBall 0 ν μ ε) {η : ℝ} (hη : 0 < η) :
    ∃ (δ₁ : ℝ≥0) (ρ_star : ProbabilityMeasure X), 0 < δ₁ ∧
      ∫ y, g y ∂(ρ_star : Measure X) ≤ ∫ y, g y ∂(ρ₀ : Measure X) + η ∧
      ∀ δ : ℝ≥0, δ < δ₁ → ρ_star ∈ sinkhornProbaBall δ ν μ ε := by
  obtain ⟨x₀⟩ := μ.nonempty
  obtain ⟨tr, ρt, htr_pos, htr_le_half, hρt_mom, hg_ρt_le, hW_ρt⟩ :=
    exists_convexComb_lt_sinkhornProbaBall_zero ν μ hμ hε hg_cont hM hρ₀ hη
  obtain ⟨πt, hπt, hπt_eq⟩ := exists_isCoupling_eq_sinkhornEDist 0 ν μ ρt
  simp only [ENNReal.coe_zero, zero_mul, add_zero] at hπt_eq
  let τs : ℕ → ℝ≥0 := fun n ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹
  obtain ⟨hτ_pos, hτ_le1, hτ_tend⟩ := inv_nat_add_one_spec
  obtain ⟨R, _, hp₀_pos⟩ := exists_ball_measure_pos ν.toMeasure x₀
  set p₀ : ℝ := (ν.toMeasure (Metric.ball x₀ R)).toReal
  have hp₀_le1 : p₀ ≤ 1 := by
    simpa [p₀] using ENNReal.toReal_mono (measure_ne_top ν.toMeasure Set.univ)
      (measure_mono (subset_univ _))
  have hlog_p₀ : 0 ≤ -Real.log p₀ := neg_nonneg.mpr (Real.log_nonpos hp₀_pos.le hp₀_le1)
  have hdom_ub : ∀ {τ : ℝ≥0}, 0 < τ → (τ : ℝ) ≤ 1 → ∀ y : X,
      ∫ z, dist y z ∂(gibbsKernel τ ν.toMeasure y) ≤ -Real.log p₀ + dist y x₀ + R :=
    fun hτ hτ1 y ↦ ((gibbsKernel_dist_and_klDiv_le hτ ν y).2.1.trans
      (neg_mul_log_sinkhornPartition_le hτ ν.toMeasure y x₀ hp₀_pos)).trans (by nlinarith)
  have hLip_dom : LipschitzWith 1 (fun y ↦ -Real.log p₀ + dist y x₀ + R) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq,
      show (-Real.log p₀ + dist y₁ x₀ + R) - (-Real.log p₀ + dist y₂ x₀ + R) =
        dist y₁ x₀ - dist y₂ x₀ by ring]
    exact abs_dist_sub_le y₁ y₂ x₀
  have hdom_int := hρt_mom.integrable_of_lipschitzWith hLip_dom
  have hm_d_n : ∀ n, Measurable (fun y ↦ ∫ z, dist y z ∂(gibbsKernel (τs n) ν.toMeasure y)) :=
    fun n ↦ by
      have := isMarkovKernel_gibbsKernel_of_pos (hτ_pos n) ν.toMeasure
      exact continuous_dist.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hm_g_n : ∀ n, Measurable (fun y ↦ ∫ z, g z ∂(gibbsKernel (τs n) ν.toMeasure y)) :=
    fun n ↦ by
      have := isMarkovKernel_gibbsKernel_of_pos (hτ_pos n) ν.toMeasure
      exact (hg_cont.comp continuous_snd).stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hd_tend_ρt : Tendsto
      (fun n ↦ ∫ y, (∫ z, dist y z ∂(gibbsKernel (τs n) ν.toMeasure y)) ∂ρt.toMeasure)
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _, (0 : ℝ) ∂ρt.toMeasure by simp]
    exact tendsto_integral_of_dominated_convergence (fun y ↦ -Real.log p₀ + dist y x₀ + R)
      (fun n ↦ (hm_d_n n).aestronglyMeasurable) hdom_int
      (fun n ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ dist_nonneg)]
        exact hdom_ub (hτ_pos n) (hτ_le1 n) y)
      (ae_of_all _ fun y ↦ (tendsto_gibbsKernel_dist_and_cont ν hτ_pos hτ_tend hg_cont hM y).1)
  have hg_tend_ρt : Tendsto
      (fun n ↦ ∫ y, (∫ z, g z ∂(gibbsKernel (τs n) ν.toMeasure y)) ∂ρt.toMeasure)
      atTop (𝓝 (∫ y, g y ∂ρt.toMeasure)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (hm_g_n n).aestronglyMeasurable) (integrable_const M)
      (fun n ↦ ae_of_all _ fun y ↦ by
        have := isMarkovKernel_gibbsKernel_of_pos (hτ_pos n) ν.toMeasure
        have hint_gy := (integrable_of_bounded (gibbsKernel (τs n) ν.toMeasure y)
          hg_cont.measurable hM).1
        rw [Real.norm_eq_abs]
        exact abs_integral_le_integral_abs.trans
          ((integral_mono hint_gy.abs (integrable_const M) hM).trans_eq (by simp)))
      (ae_of_all _ fun y ↦ (tendsto_gibbsKernel_dist_and_cont ν hτ_pos hτ_tend hg_cont hM y).2)
  have hgap_pos : 0 < tr * ε / 2 := by positivity
  obtain ⟨N, hNd, hNg⟩ := ((hd_tend_ρt.eventually (isOpen_Iio.mem_nhds hgap_pos)).and
    (hg_tend_ρt.eventually (isOpen_Iio.mem_nhds
      (lt_add_of_pos_right (∫ y, g y ∂ρt.toMeasure) (by positivity : 0 < η / 2))))).exists
  set τ : ℝ≥0 := τs N
  have hτN : 0 < τ := hτ_pos N
  have := isMarkovKernel_gibbsKernel_of_pos hτN ν.toMeasure
  let κ_tilde : Kernel (X × X) X :=
    Kernel.comap (gibbsKernel τ ν.toMeasure) Prod.snd measurable_snd
  let α : Measure ((X × X) × X) := πt.toMeasure ⊗ₘ κ_tilde
  let proj : (X × X) × X → X × X := fun p ↦ (p.1.1, p.2)
  have hproj : Measurable proj := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  let π_star : Measure (X × X) := α.map proj
  let ρ_star : ProbabilityMeasure X := ⟨π_star.snd, inferInstance⟩
  have hπ_star_coup : IsCoupling π_star μ.toMeasure ρ_star.toMeasure := by
    refine ⟨?_, rfl⟩
    rw [Measure.fst, Measure.map_map measurable_fst hproj,
      show Prod.fst ∘ proj = Prod.fst ∘ (Prod.fst : (X × X) × X → X × X) from rfl,
      ← Measure.map_map measurable_fst measurable_fst, ← Measure.fst, ← Measure.fst]
    dsimp only [α]; rw [Measure.fst_compProd, hπt.fst_eq]
  have hg_star : ∫ z, g z ∂(ρ_star : Measure X) ≤ ∫ y, g y ∂(ρ₀ : Measure X) + η := by
    have hρ_snd : ρ_star.toMeasure = α.snd := by
      change (α.map proj).map Prod.snd = α.map Prod.snd
      rw [Measure.map_map measurable_snd hproj]; rfl
    have hint_α : Integrable (fun p : (X × X) × X ↦ g p.2) (πt.toMeasure ⊗ₘ κ_tilde) :=
      (integrable_of_bounded _ (hg_cont.measurable.comp measurable_snd) fun p ↦ hM p.2).1
    have heq : ∫ z, g z ∂(ρ_star : Measure X) =
        ∫ y, (∫ z, g z ∂(gibbsKernel τ ν.toMeasure y)) ∂ρt.toMeasure := by
      rw [hρ_snd, Measure.snd,
        integral_map measurable_snd.aemeasurable hg_cont.measurable.aestronglyMeasurable]
      dsimp only [α]; rw [Measure.integral_compProd hint_α]
      simp only [κ_tilde, Kernel.comap_apply]
      rw [← hπt.snd_eq, Measure.snd,
        integral_map measurable_snd.aemeasurable (hm_g_n N).aestronglyMeasurable]
    rw [heq]; linarith [hNg.le]
  have hed_star : ∫⁻ w, edist w.1 w.2 ∂π_star ≤ ENNReal.ofReal (ε - tr * ε / 2) := by
    rw [lintegral_map measurable_edist hproj]
    have hm1 : Measurable (fun p : (X × X) × X ↦ edist p.1.1 p.1.2) :=
      measurable_edist.comp measurable_fst
    have hm2 : Measurable (fun p : (X × X) × X ↦ edist p.1.2 p.2) :=
      measurable_edist.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have htri : ∫⁻ p : (X × X) × X, edist p.1.1 p.2 ∂α ≤
        ∫⁻ p : (X × X) × X, edist p.1.1 p.1.2 ∂α + ∫⁻ p : (X × X) × X, edist p.1.2 p.2 ∂α := by
      rw [← lintegral_add_left hm1]
      exact lintegral_mono fun p ↦ edist_triangle p.1.1 p.1.2 p.2
    have hterm1 : ∫⁻ p : (X × X) × X, edist p.1.1 p.1.2 ∂α = ∫⁻ w, edist w.1 w.2 ∂πt.toMeasure := by
      have hmap := (lintegral_map measurable_edist
        (measurable_fst (α := X × X) (β := X)) (μ := α)).symm
      rw [← Measure.fst] at hmap; dsimp only [α] at hmap; rwa [Measure.fst_compProd] at hmap
    have hterm2 : ∫⁻ p : (X × X) × X, edist p.1.2 p.2 ∂α =
        ENNReal.ofReal (∫ y, (∫ z, dist y z ∂(gibbsKernel τ ν.toMeasure y)) ∂ρt.toMeasure) := by
      dsimp only [α]; rw [Measure.lintegral_compProd hm2]
      simp only [κ_tilde, Kernel.comap_apply]
      have hfib : ∀ y : X, ∫⁻ z, edist y z ∂(gibbsKernel τ ν.toMeasure y) =
          ENNReal.ofReal (∫ z, dist y z ∂(gibbsKernel τ ν.toMeasure y)) := fun y ↦ by
        rw [ofReal_integral_eq_lintegral_ofReal (gibbsKernel_dist_and_klDiv_le hτN ν y).1
          (ae_of_all _ fun _ ↦ dist_nonneg)]
        exact lintegral_congr fun _ ↦ edist_dist _ _
      simp_rw [hfib]
      have hint_d_ρt : Integrable (fun y ↦ ∫ z, dist y z ∂(gibbsKernel τ ν.toMeasure y))
          ρt.toMeasure := hdom_int.mono' (hm_d_n N).aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ dist_nonneg)]
        exact hdom_ub hτN (hτ_le1 N) y)
      rw [← lintegral_map (hm_d_n N).ennreal_ofReal measurable_snd, ← Measure.snd, hπt.snd_eq,
        ← ofReal_integral_eq_lintegral_ofReal hint_d_ρt
          (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ dist_nonneg)]
    rw [hterm1, hπt_eq, hterm2] at htri
    refine htri.trans ?_
    have h1 := add_le_add hW_ρt (ENNReal.ofReal_le_ofReal hNd.le)
    rw [← ENNReal.ofReal_add (by nlinarith) hgap_pos.le] at h1
    exact h1.trans_eq (by congr 1; ring)
  have hkl_star_lt : klDiv π_star (μ.toMeasure.prod ν.toMeasure) < ∞ := by
    have href_map : (πt.toMeasure.prod ν.toMeasure).map proj = μ.toMeasure.prod ν.toMeasure := by
      rw [show proj = Prod.map (Prod.fst : X × X → X) (id : X → X) by ext p <;> rfl,
        ← Measure.map_prod_map πt.toMeasure ν.toMeasure measurable_fst measurable_id,
        ← Measure.fst, hπt.fst_eq, Measure.map_id]
    have hdp := klDiv_map_le α (πt.toMeasure.prod ν.toMeasure) hproj
    rw [href_map, ← Measure.compProd_const (μ := πt.toMeasure) (ν := ν.toMeasure)] at hdp
    dsimp only [α] at hdp; rw [klDiv_compProd_right] at hdp
    refine hdp.trans_lt ?_
    simp only [κ_tilde, Kernel.comap_apply, Kernel.const_apply]
    have hm_kl : Measurable (fun y : X ↦ klDiv (gibbsKernel τ ν.toMeasure y) ν.toMeasure) := by
      simpa only [Kernel.const_apply] using
        Kernel.measurable_klDiv (gibbsKernel τ ν.toMeasure) (Kernel.const X ν.toMeasure)
    rw [← lintegral_map hm_kl measurable_snd, ← Measure.snd, hπt.snd_eq]
    refine (lintegral_mono fun y ↦ (gibbsKernel_dist_and_klDiv_le hτN ν y).2.2).trans_lt ?_
    have hint_neg_log : Integrable (fun y ↦ -Real.log (sinkhornPartition τ ν.toMeasure y))
        ρt.toMeasure := (integrable_log_sinkhornPartition hτN ν.toMeasure ρt.toMeasure hρt_mom).neg
    rw [← ofReal_integral_eq_lintegral_ofReal hint_neg_log (ae_of_all _ fun y ↦ neg_nonneg.mpr
      (Real.log_nonpos (sinkhornPartition_pos hτN ν.toMeasure y).le
        (sinkhornPartition_le_one hτN ν.toMeasure y)))]
    exact ENNReal.ofReal_lt_top
  set K : ℝ := (klDiv π_star (μ.toMeasure.prod ν.toMeasure)).toReal
  have hK_nn : 0 ≤ K := ENNReal.toReal_nonneg
  refine ⟨⟨(tr * ε / 2) / (K + 1), by positivity⟩, ρ_star,
    show 0 < (tr * ε / 2) / (K + 1) by positivity, hg_star, fun δ hδ_lt ↦ ?_⟩
  rw [mem_sinkhornProbaBall_iff]
  refine (sinkhornCost_le hπ_star_coup _ δ ν.toMeasure).trans ?_
  rw [(ENNReal.ofReal_toReal hkl_star_lt.ne).symm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg δ)]
  have hlt_r : (δ : ℝ) < (tr * ε / 2) / (K + 1) := hδ_lt
  have hδK : (δ : ℝ) * K ≤ tr * ε / 2 :=
    calc (δ : ℝ) * K ≤ (δ : ℝ) * (K + 1) := by nlinarith [NNReal.coe_nonneg δ]
      _ ≤ ((tr * ε / 2) / (K + 1)) * (K + 1) := mul_le_mul_of_nonneg_right hlt_r.le (by positivity)
      _ = tr * ε / 2 := div_mul_cancel₀ _ (by positivity)
  refine (add_le_add hed_star (ENNReal.ofReal_le_ofReal hδK)).trans ?_
  rw [← ENNReal.ofReal_add (by nlinarith) hgap_pos.le]
  exact le_of_eq (by congr 1; ring)

/-- **Zero-temperature convergence of Sinkhorn DRO to `1`-Wasserstein DRO.** -/
theorem tendsto_sInf_integral_sinkhornProbaBall_nhdsWithin_zero
    (ν μ : ProbabilityMeasure X) [(ν : Measure X).IsOpenPosMeasure]
    (hμ : HasFiniteMoment 1 (μ : Measure X)) {ε : ℝ} (hε : 0 < ε)
    {g : X → ℝ} (hg_cont : Continuous g) (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) :
    Tendsto (fun δ : ℝ≥0 ↦
        sInf ((fun ρ : ProbabilityMeasure X ↦ ∫ y, g y ∂(ρ : Measure X)) ''
          sinkhornProbaBall δ ν μ ε))
      (𝓝[>] 0)
      (𝓝 (sInf ((fun ρ : ProbabilityMeasure X ↦ ∫ y, g y ∂(ρ : Measure X)) ''
        sinkhornProbaBall 0 ν μ ε))) := by
  obtain ⟨M, hM⟩ := hg_bdd
  let I : ℝ≥0 → ℝ := fun δ ↦
    sInf ((fun ρ : ProbabilityMeasure X ↦ ∫ y, g y ∂(ρ : Measure X)) '' sinkhornProbaBall δ ν μ ε)
  have hμ_mem0 : μ ∈ sinkhornProbaBall 0 ν μ ε := by
    rw [mem_sinkhornProbaBall_iff, sinkhornEDist_zero measurable_edist, wassersteinEDist_self]; simp
  have hne0 : (sinkhornProbaBall 0 ν μ ε).Nonempty := ⟨μ, hμ_mem0⟩
  obtain ⟨δ_ne, ρ_ne, hδ_ne_pos, -, hρ_ne_mem⟩ :=
    exists_mem_sinkhornProbaBall_eventually_of_zero ν μ hμ hε hg_cont hM hμ_mem0 zero_lt_one
  rw [Metric.tendsto_nhdsWithin_nhds]; intro r hr
  obtain ⟨val, ⟨ρ₀, hρ₀_mem, rfl⟩, hρ₀_lt⟩ := exists_lt_of_csInf_lt (hne0.image _)
    (lt_add_of_pos_right (I 0) (by positivity : 0 < r / 2))
  obtain ⟨δ₁, ρ_star, hδ₁_pos, hρ_star_g, hρ_star_mem⟩ :=
    exists_mem_sinkhornProbaBall_eventually_of_zero ν μ hμ hε hg_cont hM hρ₀_mem
      (by positivity : 0 < r / 2)
  refine ⟨(min δ_ne δ₁ : ℝ≥0), NNReal.coe_pos.mpr (lt_min hδ_ne_pos hδ₁_pos),
    fun δ _ hδ_dist ↦ ?_⟩
  rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg δ)] at hδ_dist
  have hδ_lt_min : δ < min δ_ne δ₁ := hδ_dist
  have hne_δ : (sinkhornProbaBall δ ν μ ε).Nonempty :=
    ⟨ρ_ne, hρ_ne_mem δ (hδ_lt_min.trans_le (min_le_left _ _))⟩
  have hI0_le : I 0 ≤ I δ := csInf_le_csInf
    (bddBelow_image_integral_sinkhornProbaBall 0 ν μ ε ⟨M, hM⟩) (hne_δ.image _)
    (Set.image_mono (sinkhornProbaBall_anti_temp bot_le ν μ ε))
  have hIδ_le : I δ ≤ ∫ y, g y ∂(ρ_star : Measure X) :=
    csInf_le (bddBelow_image_integral_sinkhornProbaBall δ ν μ ε ⟨M, hM⟩)
      ⟨ρ_star, hρ_star_mem δ (hδ_lt_min.trans_le (min_le_right _ _)), rfl⟩
  dsimp only at hρ₀_lt; rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Sharpness of `IsOpenPosMeasure` in the zero-temperature limit.** -/
theorem not_tendsto_sInf_integral_sinkhornProbaBall_of_dirac_prior :
    ¬ Tendsto
      (fun δ : ℝ≥0 ↦
        sInf ((fun ρ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) ↦
            ∫ y, (y : ℝ) ∂(ρ : Measure (Set.Icc (0 : ℝ) 1))) ''
          sinkhornProbaBall δ (diracProba ⟨1, by norm_num⟩)
            (diracProba ⟨1, by norm_num⟩) (1 / 2)))
      (𝓝[>] 0)
      (𝓝 (sInf ((fun ρ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) ↦
          ∫ y, (y : ℝ) ∂(ρ : Measure (Set.Icc (0 : ℝ) 1))) ''
        sinkhornProbaBall 0 (diracProba ⟨1, by norm_num⟩)
          (diracProba ⟨1, by norm_num⟩) (1 / 2)))) := by
  have _ : PolishSpace (Set.Icc (0 : ℝ) 1) := isClosed_Icc.polishSpace
  let p₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let ph : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let ν₀ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) := diracProba p₁
  let ρh : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) := diracProba ph
  let I : ℝ≥0 → ℝ := fun δ ↦ sInf ((fun ρ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) ↦
    ∫ y, (y : ℝ) ∂(ρ : Measure (Set.Icc (0 : ℝ) 1))) '' sinkhornProbaBall δ ν₀ ν₀ (1 / 2))
  have hν₀_coe : (ν₀ : Measure (Set.Icc (0 : ℝ) 1)) = Measure.dirac p₁ := rfl
  have hρh_coe : (ρh : Measure (Set.Icc (0 : ℝ) 1)) = Measure.dirac ph := rfl
  have hI_pos : ∀ {δ : ℝ≥0}, 0 < δ → I δ = 1 := fun {δ} hδ ↦ by
    have hν_mem : ν₀ ∈ sinkhornProbaBall δ ν₀ ν₀ (1 / 2) := by
      rw [mem_sinkhornProbaBall_iff, hν₀_coe]
      refine (sinkhornCost_self_prior_le (Measure.dirac p₁) (Measure.dirac p₁) _ δ).trans ?_
      rw [Measure.dirac_prod_dirac, lintegral_dirac]; simp
    have himg : ((fun ρ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) ↦
        ∫ y, (y : ℝ) ∂(ρ : Measure (Set.Icc (0 : ℝ) 1))) ''
        sinkhornProbaBall δ ν₀ ν₀ (1 / 2)) = {1} := by
      ext v; constructor
      · rintro ⟨ρ, hρ, rfl⟩
        have hkl_le : (δ : ℝ≥0∞) * klDiv (ρ : Measure (Set.Icc (0 : ℝ) 1)) (Measure.dirac p₁) ≤
            ENNReal.ofReal (1 / 2) := by
          rw [mem_sinkhornProbaBall_iff, sinkhornEDist_eq_entropicTransportCost_add, hν₀_coe] at hρ
          exact le_add_self.trans hρ
        have hkl_ne : klDiv (ρ : Measure (Set.Icc (0 : ℝ) 1)) (Measure.dirac p₁) ≠ ∞ :=
          fun htop ↦ by
            rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hδ.ne')] at hkl_le
            exact absurd hkl_le (not_le_of_gt ENNReal.ofReal_lt_top)
        have hac := (klDiv_ne_top_iff.mp hkl_ne).1
        have hnull : (ρ : Measure (Set.Icc (0 : ℝ) 1)) {p₁}ᶜ = 0 :=
          hac (by rw [Measure.dirac_apply' _ (measurableSet_singleton p₁).compl]; simp)
        have hae : (fun y : Set.Icc (0 : ℝ) 1 ↦ (y : ℝ)) =ᵐ[(ρ : Measure (Set.Icc (0 : ℝ) 1))]
            fun _ ↦ (1 : ℝ) := by
          filter_upwards [ae_iff.mpr (show (ρ : Measure (Set.Icc (0 : ℝ) 1))
            {y | ¬ y = p₁} = 0 from hnull)] with y hy
          simp [hy, p₁]
        rw [Set.mem_singleton_iff]; dsimp only; rw [integral_congr_ae hae]; simp
      · rintro rfl; refine ⟨ν₀, hν_mem, ?_⟩; dsimp only; rw [hν₀_coe, integral_dirac]
    dsimp [I]; rw [himg, csInf_singleton]
  have hI0_le : I 0 ≤ 1 / 2 := by
    have hρh_mem : ρh ∈ sinkhornProbaBall 0 ν₀ ν₀ (1 / 2) := by
      rw [mem_sinkhornProbaBall_iff, sinkhornEDist_zero measurable_edist, hν₀_coe, hρh_coe,
        wassersteinEDist_dirac_dirac one_ne_zero, edist_dist]
      exact ENNReal.ofReal_le_ofReal (show |1 - (1 / 2 : ℝ)| ≤ 1 / 2 by norm_num)
    have hbdd := bddBelow_image_integral_sinkhornProbaBall 0 ν₀ ν₀ (1 / 2)
      (g := fun y : Set.Icc (0 : ℝ) 1 ↦ (y : ℝ))
      ⟨1, fun y ↦ by rw [abs_of_nonneg y.2.1]; exact y.2.2⟩
    refine (csInf_le hbdd ⟨ρh, hρh_mem, rfl⟩).trans_eq ?_
    dsimp only; rw [hρh_coe, integral_dirac]
  intro htend
  let δs : ℕ → ℝ≥0 := fun n ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹
  obtain ⟨hδs_pos, -, hδs_r⟩ := inv_nat_add_one_spec
  have hδs_tend : Tendsto δs atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp hδs_r, Eventually.of_forall hδs_pos⟩
  have heq01 : I 0 = 1 := tendsto_nhds_unique (htend.comp hδs_tend)
    ((show I ∘ δs = fun _ ↦ (1 : ℝ) by ext n; exact hI_pos (hδs_pos n)) ▸ tendsto_const_nhds)
  linarith

end ZeroTempLimit

end Optimization
