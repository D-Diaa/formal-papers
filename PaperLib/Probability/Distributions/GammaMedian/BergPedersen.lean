module

public import PaperLib.Probability.Distributions.GammaMedian.ChenRubin

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Berg–Pedersen Derivative Inequalities for the Gamma Median

This module proves shape-differentiability and continuity of the Gamma median
`α ↦ (ProbabilityTheory.gammaMeasure α r).quantile (1 / 2)` on `(0, ∞)`, establishes the sharp
Berg–Pedersen derivative inequalities `0 < m'(α) < 1` for the unit-rate median
`m(α) = (gammaMeasure α 1).quantile (1 / 2)`, and deduces strict monotonicity of `m(α)` together
with strict antitonicity of the median offset `m(α) - α`.

## Main declarations

- `ProbabilityTheory.deriv_inverseRegularizedGamma_one_half_pos`,
  `ProbabilityTheory.deriv_inverseRegularizedGamma_one_half_lt_one`: shape-derivative bounds on
  `inverseRegularizedGamma · (1 / 2)`.
- `ProbabilityTheory.differentiableOn_quantile_gammaMeasure_one_half`,
  `ProbabilityTheory.continuousOn_quantile_gammaMeasure_one_half`: regularity of the Gamma median.
- `ProbabilityTheory.deriv_quantile_gammaMeasure_one_one_half_pos`,
  `ProbabilityTheory.deriv_quantile_gammaMeasure_one_one_half_lt_one`: Berg–Pedersen bounds
  `0 < m'(α) < 1` on `(0, ∞)`.
- `ProbabilityTheory.strictMonoOn_quantile_gammaMeasure_one_half`,
  `ProbabilityTheory.strictMonoOn_quantile_gammaMeasure_one_one_half`,
  `ProbabilityTheory.strictAntiOn_quantile_gammaMeasure_one_one_half_sub_self`: monotonicity of
  `m(α)` and strict antitonicity of `m(α) - α` on `(0, ∞)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Function Topology TauCeti TauCeti.Probability

namespace ProbabilityTheory

private lemma exp_sub_one_pos {d : ℝ} (hd : 0 < d) : 0 < Real.exp d - 1 := by
  linarith [Real.add_one_lt_exp hd.ne']

private def medianBalance (α x : ℝ) : ℝ :=
  (∫ w in Ioi (1 : ℝ), w ^ (α - 1) * Real.exp (-(x * w))) -
    ∫ w in Ioo (0 : ℝ) 1, w ^ (α - 1) * Real.exp (-(x * w))

private def medianLogDiff (α x : ℝ) : ℝ :=
  (∫ w in Ioi (1 : ℝ), w ^ (α - 1) * Real.log w * Real.exp (-(x * w))) -
    ∫ w in Ioo (0 : ℝ) 1, w ^ (α - 1) * Real.log w * Real.exp (-(x * w))

private lemma medianBalance_eq {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    medianBalance α x = x ^ (-α) * (Real.Gamma α - 2 * lowerIncompleteGamma α x) := by
  have h1 := Real.integral_Ioi_rpow_mul_exp_neg_mul α hx zero_le_one
  rw [mul_one, Real.upperIncompleteGamma_eq_gamma_sub hα] at h1
  have h2 : ∫ w in Ioo (0 : ℝ) 1, w ^ (α - 1) * Real.exp (-(x * w)) =
      x ^ (-α) * lowerIncompleteGamma α x := by
    have htot := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hα hx
    have hint := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hα hx le_rfl
    have hunion : Ioo (0 : ℝ) 1 ∪ Ici (1 : ℝ) = Ioi (0 : ℝ) := by
      ext w; simp only [mem_union, mem_Ioo, mem_Ici, mem_Ioi]; constructor
      · rintro (⟨hw, _⟩ | hw); exacts [hw, zero_lt_one.trans_le hw]
      · intro hw; exact (lt_or_ge w 1).imp (fun h ↦ ⟨hw, h⟩) id
    have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici (1 : ℝ)) :=
      Set.disjoint_left.mpr fun _ hw1 hw2 ↦ not_le_of_gt hw1.2 hw2
    rw [← hunion, setIntegral_union hdisj measurableSet_Ici (hint.mono_set Ioo_subset_Ioi_self)
      (hint.mono_set (Ici_subset_Ioi.mpr zero_lt_one)), integral_Ici_eq_integral_Ioi, h1] at htot
    linarith
  unfold medianBalance; linarith

private lemma medianBalance_median {α : ℝ} (hα : 0 < α) :
    medianBalance α (inverseRegularizedGamma α (1 / 2)) = 0 := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hm := inverseRegularizedGamma_pos hα hhalf
  have hPm := regularizedGamma_inverseRegularizedGamma hα hhalf
  rw [regularizedGamma_eq_div, div_eq_iff (Real.Gamma_pos_of_pos hα).ne'] at hPm
  rw [medianBalance_eq hα hm, show Real.Gamma α - 2 * lowerIncompleteGamma α _ = 0 by linarith,
    mul_zero]

private lemma log_bound_Ioo {a w : ℝ} (ha : 0 < a) (hw : w ∈ Ioo (0 : ℝ) 1) :
    |Real.log w| ≤ 2 / a * w ^ (-(a / 2)) := by
  rw [abs_of_neg (Real.log_neg hw.1 hw.2)]
  have hpos : 0 < w ^ (-(a / 2)) := Real.rpow_pos_of_pos hw.1 _
  have hlog : Real.log (w ^ (-(a / 2))) ≤ w ^ (-(a / 2)) :=
    (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  rw [Real.log_rpow hw.1] at hlog; rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith

private lemma log_integrand_bound_Ioo {a s c w : ℝ} (ha : 0 < a) (hs : a ≤ s) (hc : 0 < c)
    (hw : w ∈ Ioo (0 : ℝ) 1) :
    ‖w ^ (s - 1) * Real.log w * Real.exp (-(c * w))‖ ≤ 2 / a * w ^ (a / 2 - 1) := by
  have hw0 : 0 < w := hw.1
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hw0 _),
    abs_of_pos (Real.exp_pos _)]
  have hexp1 : Real.exp (-(c * w)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hrpow : w ^ (s - 1) ≤ w ^ (a - 1) :=
    Real.rpow_le_rpow_of_exponent_ge hw0 hw.2.le (by linarith)
  have hprod : w ^ (s - 1) * |Real.log w| ≤ w ^ (a - 1) * (2 / a * w ^ (-(a / 2))) :=
    mul_le_mul hrpow (log_bound_Ioo ha hw) (abs_nonneg _) (by positivity)
  calc w ^ (s - 1) * |Real.log w| * Real.exp (-(c * w))
      ≤ w ^ (a - 1) * (2 / a * w ^ (-(a / 2))) * 1 :=
        mul_le_mul hprod hexp1 (by positivity) (by positivity)
    _ = 2 / a * w ^ (a / 2 - 1) := by
        rw [mul_one, mul_left_comm, ← Real.rpow_add hw0]; congr 2; ring

private lemma log_integrand_bound_Ioi {b s c x w : ℝ} (hs : s ≤ b) (hcx : c ≤ x) (hw : 1 < w) :
    ‖w ^ (s - 1) * Real.log w * Real.exp (-(x * w))‖ ≤ w ^ b * Real.exp (-(c * w)) := by
  have hw0 := zero_lt_one.trans hw
  have hlog0 : 0 ≤ Real.log w := Real.log_nonneg hw.le
  have hlogw : Real.log w ≤ w := (Real.log_le_sub_one_of_pos hw0).trans (by linarith)
  rw [Real.norm_of_nonneg (by positivity)]
  have hr : w ^ (s - 1) ≤ w ^ (b - 1) := Real.rpow_le_rpow_of_exponent_le hw.le (by linarith)
  have hexp : Real.exp (-(x * w)) ≤ Real.exp (-(c * w)) := Real.exp_le_exp.mpr (by nlinarith)
  calc w ^ (s - 1) * Real.log w * Real.exp (-(x * w))
      ≤ w ^ (b - 1) * w * Real.exp (-(c * w)) :=
        mul_le_mul (mul_le_mul hr hlogw hlog0 (by positivity)) hexp (by positivity) (by positivity)
    _ = w ^ b * Real.exp (-(c * w)) := by rw [← Real.rpow_add_one hw0.ne', sub_add_cancel]

private lemma integrableOn_log_rpow_Ioi {b c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun w : ℝ ↦ w ^ b * Real.exp (-(c * w))) (Ioi 1) := by
  simpa using Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := b + 1) hc zero_lt_one

private lemma integrableOn_rpow_Ioo {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun w : ℝ ↦ 2 / a * w ^ (a / 2 - 1)) (Ioo 0 1) :=
  ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul (2 / a)

private lemma integrableOn_medianBalance_Ioo {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    IntegrableOn (fun w : ℝ ↦ w ^ (α - 1) * Real.exp (-(x * w))) (Ioo 0 1) := by
  refine ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
    (by linarith : -1 < α - 1)).mono'
    (ContinuousOn.aestronglyMeasurable (fun w (hw : w ∈ Ioo 0 1) ↦
      ((Real.continuousAt_rpow_const w (α - 1) (Or.inl hw.1.ne')).mul
        (by fun_prop)).continuousWithinAt) measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
  have hw0 : 0 < w := hw.1
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hw0.le _)
    (Real.exp_le_one_iff.mpr (by nlinarith))

private lemma aestronglyMeasurable_log_integrand (s x : ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (h0 : ∀ w ∈ S, w ≠ 0) :
    AEStronglyMeasurable (fun w : ℝ ↦ w ^ (s - 1) * Real.log w * Real.exp (-(x * w)))
      (volume.restrict S) :=
  ContinuousOn.aestronglyMeasurable (fun w hw ↦
    (((Real.continuousAt_rpow_const w (s - 1) (Or.inl (h0 w hw))).mul
      (Real.continuousAt_log (h0 w hw))).mul (by fun_prop)).continuousWithinAt) hS

private lemma hasDerivAt_medianBalance_left {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    HasDerivAt (fun s ↦ medianBalance s x) (medianLogDiff α x) α := by
  set a := α / 2; set b := α + 1; have ha : 0 < a := half_pos hα
  have hs : Ioo a b ∈ 𝓝 α := Ioo_mem_nhds (half_lt_self hα) (lt_add_one α)
  have hIoi : HasDerivAt (fun s ↦ ∫ w in Ioi (1 : ℝ), w ^ (s - 1) * Real.exp (-(x * w)))
      (∫ w in Ioi (1 : ℝ), w ^ (α - 1) * Real.log w * Real.exp (-(x * w))) α := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s w ↦ w ^ (s - 1) * Real.exp (-(x * w)))
      (F' := fun s w ↦ w ^ (s - 1) * Real.log w * Real.exp (-(x * w)))
      (s := Ioo a b) (bound := fun w ↦ w ^ b * Real.exp (-(x * w))) hs ?_
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi hx zero_lt_one)
      (aestronglyMeasurable_log_integrand α x _ measurableSet_Ioi
        fun _ hw ↦ (zero_lt_one.trans hw).ne') ?_ (integrableOn_log_rpow_Ioi hx) ?_).2
    · exact Eventually.of_forall fun s ↦ ContinuousOn.aestronglyMeasurable
        (fun w (hw : 1 < w) ↦ ((Real.continuousAt_rpow_const w (s - 1)
          (Or.inl (zero_lt_one.trans hw).ne')).mul (by fun_prop)).continuousWithinAt)
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 1 < w) s hs_mem
      exact log_integrand_bound_Ioi hs_mem.2.le le_rfl hw
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 1 < w) s _
      exact (((Real.hasStrictDerivAt_const_rpow (zero_lt_one.trans hw) (s - 1)).hasDerivAt.comp s
        ((hasDerivAt_id' s).sub_const 1)).mul_const _).congr_deriv (by ring)
  have hIoo : HasDerivAt (fun s ↦ ∫ w in Ioo (0 : ℝ) 1, w ^ (s - 1) * Real.exp (-(x * w)))
      (∫ w in Ioo (0 : ℝ) 1, w ^ (α - 1) * Real.log w * Real.exp (-(x * w))) α := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s w ↦ w ^ (s - 1) * Real.exp (-(x * w)))
      (F' := fun s w ↦ w ^ (s - 1) * Real.log w * Real.exp (-(x * w)))
      (s := Ioo a b) (bound := fun w ↦ 2 / a * w ^ (a / 2 - 1)) hs ?_
      (integrableOn_medianBalance_Ioo hα hx)
      (aestronglyMeasurable_log_integrand α x _ measurableSet_Ioo fun _ hw ↦ hw.1.ne') ?_
      (integrableOn_rpow_Ioo ha) ?_).2
    · exact Eventually.of_forall fun s ↦ ContinuousOn.aestronglyMeasurable
        (fun w (hw : w ∈ Ioo 0 1) ↦ ((Real.continuousAt_rpow_const w (s - 1)
          (Or.inl hw.1.ne')).mul (by fun_prop)).continuousWithinAt) measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw s hs_mem
      exact log_integrand_bound_Ioo ha hs_mem.1.le hx hw
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw s _
      exact (((Real.hasStrictDerivAt_const_rpow hw.1 (s - 1)).hasDerivAt.comp s
        ((hasDerivAt_id' s).sub_const 1)).mul_const _).congr_deriv (by ring)
  exact hIoi.sub hIoo

private lemma integrableOn_medianLogDiff_Ioi {α x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun w : ℝ ↦ w ^ (α - 1) * Real.log w * Real.exp (-(x * w))) (Ioi 1) := by
  refine (integrableOn_log_rpow_Ioi (b := α + 1) hx).mono'
    (aestronglyMeasurable_log_integrand α x _ measurableSet_Ioi
      fun _ hw ↦ (zero_lt_one.trans hw).ne') ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  exact log_integrand_bound_Ioi (by linarith) le_rfl hw

private lemma integrableOn_medianLogDiff_Ioo {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    IntegrableOn (fun w : ℝ ↦ w ^ (α - 1) * Real.log w * Real.exp (-(x * w))) (Ioo 0 1) := by
  refine (integrableOn_rpow_Ioo (half_pos hα)).mono'
    (aestronglyMeasurable_log_integrand α x _ measurableSet_Ioo fun _ hw ↦ hw.1.ne') ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
  exact log_integrand_bound_Ioo (half_pos hα) (half_lt_self hα).le hx hw

private lemma continuousAt_medianLogDiff {α₀ x₀ : ℝ} (hα₀ : 0 < α₀) (hx₀ : 0 < x₀) :
    ContinuousAt (fun p : ℝ × ℝ ↦ medianLogDiff p.1 p.2) (α₀, x₀) := by
  set a := α₀ / 2; set b := α₀ + 1; set c := x₀ / 2
  have ha : 0 < a := half_pos hα₀; have hc : 0 < c := half_pos hx₀
  have hnhds : Ioo a b ×ˢ Ioi c ∈ 𝓝 (α₀, x₀) :=
    prod_mem_nhds (Ioo_mem_nhds (half_lt_self hα₀) (lt_add_one α₀))
      (Ioi_mem_nhds (half_lt_self hx₀))
  have h1 : Tendsto (fun p : ℝ × ℝ ↦
      ∫ w in Ioi (1 : ℝ), w ^ (p.1 - 1) * Real.log w * Real.exp (-(p.2 * w))) (𝓝 (α₀, x₀))
      (𝓝 (∫ w in Ioi (1 : ℝ), w ^ (α₀ - 1) * Real.log w * Real.exp (-(x₀ * w)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w ↦ w ^ b * Real.exp (-(c * w))) ?_ ?_ (integrableOn_log_rpow_Ioi hc) ?_
    · filter_upwards [hnhds] with p _
      exact aestronglyMeasurable_log_integrand p.1 p.2 _ measurableSet_Ioi
        fun _ hw ↦ (zero_lt_one.trans hw).ne'
    · filter_upwards [hnhds] with p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      exact log_integrand_bound_Ioi hp.1.2.le (mem_Ioi.mp hp.2).le hw
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 1 < w)
      have hcont : ContinuousAt
          (fun p : ℝ × ℝ ↦ w ^ (p.1 - 1) * Real.log w * Real.exp (-(p.2 * w))) (α₀, x₀) :=
        (((Real.continuousAt_const_rpow (zero_lt_one.trans hw).ne').comp
          (continuousAt_fst.sub continuousAt_const)).mul continuousAt_const).mul
          (Real.continuous_exp.continuousAt.comp (continuousAt_snd.mul continuousAt_const).neg)
      exact hcont.tendsto
  have h2 : Tendsto (fun p : ℝ × ℝ ↦
      ∫ w in Ioo (0 : ℝ) 1, w ^ (p.1 - 1) * Real.log w * Real.exp (-(p.2 * w))) (𝓝 (α₀, x₀))
      (𝓝 (∫ w in Ioo (0 : ℝ) 1, w ^ (α₀ - 1) * Real.log w * Real.exp (-(x₀ * w)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w ↦ 2 / a * w ^ (a / 2 - 1)) ?_ ?_ (integrableOn_rpow_Ioo ha) ?_
    · filter_upwards [hnhds] with p _
      exact aestronglyMeasurable_log_integrand p.1 p.2 _ measurableSet_Ioo fun _ hw ↦ hw.1.ne'
    · filter_upwards [hnhds] with p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      exact log_integrand_bound_Ioo ha hp.1.1.le (hc.trans hp.2) hw
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      have hcont : ContinuousAt
          (fun p : ℝ × ℝ ↦ w ^ (p.1 - 1) * Real.log w * Real.exp (-(p.2 * w))) (α₀, x₀) :=
        (((Real.continuousAt_const_rpow hw.1.ne').comp
          (continuousAt_fst.sub continuousAt_const)).mul continuousAt_const).mul
          (Real.continuous_exp.continuousAt.comp (continuousAt_snd.mul continuousAt_const).neg)
      exact hcont.tendsto
  exact h1.sub h2

private lemma hasDerivAt_medianBalance_right {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    HasDerivAt (medianBalance α)
      ((-α) * x ^ (-α - 1) * (Real.Gamma α - 2 * lowerIncompleteGamma α x) +
        x ^ (-α) * (-(2 * (x ^ (α - 1) * Real.exp (-x))))) x := by
  have heq : medianBalance α =ᶠ[𝓝 x] fun y ↦
      y ^ (-α) * (Real.Gamma α - 2 * lowerIncompleteGamma α y) := by
    filter_upwards [eventually_gt_nhds hx] with y hy; exact medianBalance_eq hα hy
  have h1 : HasDerivAt (fun y ↦ y ^ (-α)) ((-α) * x ^ (-α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2 : HasDerivAt (fun y ↦ Real.Gamma α - 2 * lowerIncompleteGamma α y)
      (0 - 2 * (x ^ (α - 1) * Real.exp (-x))) x :=
    (hasDerivAt_const x (Real.Gamma α)).sub ((hasDerivAt_lowerIncompleteGamma hα hx).const_mul 2)
  exact ((h1.mul h2).congr_deriv (by ring)).congr_of_eventuallyEq heq

private lemma continuousAt_median {α₀ : ℝ} (hα₀ : 0 < α₀) :
    ContinuousAt (fun α ↦ inverseRegularizedGamma α (1 / 2)) α₀ := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  set m₀ := inverseRegularizedGamma α₀ (1 / 2)
  have hm₀ : 0 < m₀ := inverseRegularizedGamma_pos hα₀ hhalf
  rw [Metric.continuousAt_iff]; intro ε hε
  set δ := min (ε / 2) (m₀ / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hm₀)
  set x₁ := m₀ - δ; set x₂ := m₀ + δ
  have hx₁ : 0 < x₁ := by linarith [min_le_right (ε / 2) (m₀ / 2)]
  have hx₂ : 0 < x₂ := by linarith
  have hPm₀ := regularizedGamma_inverseRegularizedGamma hα₀ hhalf
  rw [regularizedGamma_eq_div, div_eq_iff (Real.Gamma_pos_of_pos hα₀).ne'] at hPm₀
  have hb₁ : 0 < medianBalance α₀ x₁ := by
    rw [medianBalance_eq hα₀ hx₁]
    have hlt := strictMonoOn_lowerIncompleteGamma hα₀ (mem_Ici.mpr hx₁.le) (mem_Ici.mpr hm₀.le)
      (by linarith : x₁ < m₀)
    exact mul_pos (Real.rpow_pos_of_pos hx₁ _) (by linarith)
  have hb₂ : medianBalance α₀ x₂ < 0 := by
    rw [medianBalance_eq hα₀ hx₂]
    have hlt := strictMonoOn_lowerIncompleteGamma hα₀ (mem_Ici.mpr hm₀.le) (mem_Ici.mpr hx₂.le)
      (by linarith : m₀ < x₂)
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx₂ _) (by linarith)
  have hc₁ : ∀ᶠ α in 𝓝 α₀, 0 < medianBalance α x₁ :=
    (hasDerivAt_medianBalance_left hα₀ hx₁).continuousAt.tendsto.eventually (lt_mem_nhds hb₁)
  have hc₂ : ∀ᶠ α in 𝓝 α₀, medianBalance α x₂ < 0 :=
    (hasDerivAt_medianBalance_left hα₀ hx₂).continuousAt.tendsto.eventually (gt_mem_nhds hb₂)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_gt_nhds hα₀).and (hc₁.and hc₂))
  refine ⟨η, hη, fun α hα_dist ↦ ?_⟩
  obtain ⟨hα, h1, h2⟩ := hball α hα_dist
  set m := inverseRegularizedGamma α (1 / 2)
  have hPm := regularizedGamma_inverseRegularizedGamma hα hhalf
  rw [regularizedGamma_eq_div, div_eq_iff (Real.Gamma_pos_of_pos hα).ne'] at hPm
  rw [medianBalance_eq hα hx₁] at h1; rw [medianBalance_eq hα hx₂] at h2
  have hlow1 : lowerIncompleteGamma α x₁ < lowerIncompleteGamma α m := by
    linarith [pos_of_mul_pos_right h1 (Real.rpow_nonneg hx₁.le _)]
  have hlow2 : lowerIncompleteGamma α m < lowerIncompleteGamma α x₂ := by
    linarith [neg_of_mul_neg_right h2 (Real.rpow_nonneg hx₂.le _)]
  have hx₁_lt : x₁ < m := by
    by_contra hc; push Not at hc; linarith [lowerIncompleteGamma_monotone α hc]
  have hm_lt : m < x₂ := by
    by_contra hc; push Not at hc; linarith [lowerIncompleteGamma_monotone α hc]
  rw [Real.dist_eq, abs_lt]
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_inverseRegularizedGamma_one_half {α : ℝ} (hα : 0 < α) :
    HasDerivAt (fun s ↦ inverseRegularizedGamma s (1 / 2))
      (medianLogDiff α (inverseRegularizedGamma α (1 / 2)) /
        (2 * Real.exp (-inverseRegularizedGamma α (1 / 2)) /
          inverseRegularizedGamma α (1 / 2))) α := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  set m : ℝ → ℝ := fun s ↦ inverseRegularizedGamma s (1 / 2)
  have hm0 : 0 < m α := inverseRegularizedGamma_pos hα hhalf
  have hcont_m : ContinuousAt m α := continuousAt_median hα
  set G : ℝ → ℝ := fun y ↦ (-α) * y ^ (-α - 1) * (Real.Gamma α - 2 * lowerIncompleteGamma α y) +
    y ^ (-α) * (-(2 * (y ^ (α - 1) * Real.exp (-y))))
  have hG_m : G (m α) = -(2 * Real.exp (-m α) / m α) := by
    have hPm := regularizedGamma_inverseRegularizedGamma hα hhalf
    rw [regularizedGamma_eq_div, div_eq_iff (Real.Gamma_pos_of_pos hα).ne'] at hPm
    dsimp only [G]
    rw [show Real.Gamma α - 2 * lowerIncompleteGamma α (m α) = 0 by linarith, mul_zero, zero_add]
    have hrp : (m α) ^ (-α) * (m α) ^ (α - 1) = (m α)⁻¹ := by
      rw [← Real.rpow_add hm0, show -α + (α - 1) = -1 by ring, Real.rpow_neg_one]
    calc (m α) ^ (-α) * -(2 * ((m α) ^ (α - 1) * Real.exp (-m α)))
        = -(2 * ((m α) ^ (-α) * (m α) ^ (α - 1)) * Real.exp (-m α)) := by ring
      _ = -(2 * Real.exp (-m α) / m α) := by rw [hrp]; ring
  have hG_cont : ContinuousAt G (m α) := by
    dsimp only [G]
    exact (((continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hm0.ne'))).mul
      (continuousAt_const.sub ((continuous_lowerIncompleteGamma α).continuousAt.const_mul 2))).add
      ((Real.continuousAt_rpow_const _ _ (Or.inl hm0.ne')).mul
        (((Real.continuousAt_rpow_const _ _ (Or.inl hm0.ne')).mul
          (Real.continuous_exp.comp continuous_neg).continuousAt).const_mul 2).neg))
  rw [hasDerivAt_iff_tendsto_slope]
  set num : ℝ → ℝ := fun s ↦
    if s = α then medianLogDiff α (m α)
    else (medianBalance s (m s) - medianBalance α (m s)) / (s - α)
  set den : ℝ → ℝ := fun s ↦
    if m s = m α then G (m α)
    else (medianBalance α (m s) - medianBalance α (m α)) / (m s - m α)
  have hnum_lim : Tendsto num (𝓝[≠] α) (𝓝 (medianLogDiff α (m α))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp
      (Metric.tendsto_nhds.mp (continuousAt_medianLogDiff hα hm0).tendsto ε hε)
    have hm_near : ∀ᶠ s in 𝓝 α, m s ∈ Metric.ball (m α) δ₁ ∧ 0 < m s :=
      (hcont_m.tendsto.eventually (Metric.ball_mem_nhds (m α) hδ₁)).and
        (hcont_m.tendsto.eventually (lt_mem_nhds hm0))
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp hm_near
    set δ := min (min δ₁ δ₂) (α / 2)
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (half_pos hα)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds α hδ), self_mem_nhdsWithin]
      with s hs hne
    have hne' : s ≠ α := hne
    simp only [num, ite_eq_right hne']
    have hs_pos : 0 < s := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      linarith [min_le_right (min δ₁ δ₂) (α / 2)]
    obtain ⟨hms_ball, hms_pos⟩ :=
      hball₂ s (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hs)
    have hmvt : ∃ ξ ∈ uIoo s α, medianLogDiff ξ (m s) =
        (medianBalance s (m s) - medianBalance α (m s)) / (s - α) := by
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ medianBalance t (m s))
          (fun t ↦ medianLogDiff t (m s)) hlt
          (fun t ht ↦ (hasDerivAt_medianBalance_left (hs_pos.trans_le ht.1)
            hms_pos).continuousAt.continuousWithinAt)
          (fun t ht ↦ hasDerivAt_medianBalance_left (hs_pos.trans ht.1) hms_pos)
        refine ⟨ξ, by rwa [uIoo_of_lt hlt], ?_⟩
        rw [hslope, ← neg_div_neg_eq, neg_sub, neg_sub]
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ medianBalance t (m s))
          (fun t ↦ medianLogDiff t (m s)) hgt
          (fun t ht ↦ (hasDerivAt_medianBalance_left (hα.trans_le ht.1)
            hms_pos).continuousAt.continuousWithinAt)
          (fun t ht ↦ hasDerivAt_medianBalance_left (hα.trans ht.1) hms_pos)
        exact ⟨ξ, by rwa [uIoo_of_gt hgt], hslope⟩
    obtain ⟨ξ, hξ, hξ_eq⟩ := hmvt; rw [← hξ_eq]
    have hξ_ball : dist ξ α < δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq] at hs; rw [Real.dist_eq]
      have hδ_le : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · rw [uIoo_of_lt hlt] at hξ; rw [abs_lt] at hs ⊢
        exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      · rw [uIoo_of_gt hgt] at hξ; rw [abs_lt] at hs ⊢
        exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    exact hball₁ (ξ, m s) (Metric.mem_ball.mpr
      (by rw [Prod.dist_eq]; exact max_lt hξ_ball (Metric.mem_ball.mp hms_ball)))
  have hden_lim : Tendsto den (𝓝[≠] α) (𝓝 (G (m α))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ₁, hδ₁, hballG⟩ := Metric.eventually_nhds_iff_ball.mp
      (Metric.tendsto_nhds.mp hG_cont.tendsto ε hε)
    set δ := min δ₁ (m α / 2)
    have hδ : 0 < δ := lt_min hδ₁ (half_pos hm0)
    filter_upwards [nhdsWithin_le_nhds (hcont_m.tendsto.eventually
      (Metric.ball_mem_nhds (m α) hδ))] with s hs
    by_cases heq_m : m s = m α
    · simp only [den, ite_eq_left heq_m, dist_self]; exact hε
    simp only [den, ite_eq_right heq_m]
    have hs_dist : |m s - m α| < δ := by
      have h : dist (m s) (m α) < δ := hs
      rwa [Real.dist_eq] at h
    have hms_pos : 0 < m s := by
      rw [abs_lt] at hs_dist; linarith [min_le_right δ₁ (m α / 2)]
    have hmvt : ∃ η ∈ uIoo (m s) (m α), G η =
        (medianBalance α (m s) - medianBalance α (m α)) / (m s - m α) := by
      rcases lt_or_gt_of_ne heq_m with hlt | hgt
      · obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (medianBalance α) G hlt
          (fun y hy ↦ (hasDerivAt_medianBalance_right hα
            (hms_pos.trans_le hy.1)).continuousAt.continuousWithinAt)
          (fun y hy ↦ hasDerivAt_medianBalance_right hα (hms_pos.trans hy.1))
        refine ⟨η, by rwa [uIoo_of_lt hlt], ?_⟩
        rw [hslope, ← neg_div_neg_eq, neg_sub, neg_sub]
      · obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (medianBalance α) G hgt
          (fun y hy ↦ (hasDerivAt_medianBalance_right hα
            (hm0.trans_le hy.1)).continuousAt.continuousWithinAt)
          (fun y hy ↦ hasDerivAt_medianBalance_right hα (hm0.trans hy.1))
        exact ⟨η, by rwa [uIoo_of_gt hgt], hslope⟩
    obtain ⟨η, hη, hη_eq⟩ := hmvt; rw [← hη_eq]
    refine hballG η (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq, abs_lt]; rw [abs_lt] at hs_dist
    have hδ_le : δ ≤ δ₁ := min_le_left _ _
    rcases lt_or_gt_of_ne heq_m with hlt | hgt
    · rw [uIoo_of_lt hlt] at hη; exact ⟨by linarith [hη.1], by linarith [hη.2]⟩
    · rw [uIoo_of_gt hgt] at hη; exact ⟨by linarith [hη.1], by linarith [hη.2]⟩
  have hG_ne : G (m α) ≠ 0 := by
    rw [hG_m]; exact neg_ne_zero.mpr (div_pos (by positivity) hm0).ne'
  have hquot : Tendsto (fun s ↦ -num s / den s) (𝓝[≠] α)
      (𝓝 (medianLogDiff α (m α) / (2 * Real.exp (-m α) / m α))) := by
    have h := hnum_lim.neg.div hden_lim hG_ne
    rwa [hG_m, neg_div_neg_eq] at h
  refine hquot.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hα),
    hden_lim.eventually_ne hG_ne, self_mem_nhdsWithin] with s hs_pos hden_ne hne
  have hne' : s ≠ α := hne
  have hbal_s : medianBalance s (m s) = 0 := medianBalance_median hs_pos
  have hbal_α : medianBalance α (m α) = 0 := medianBalance_median hα
  have hlin : (s - α) * num s + (m s - m α) * den s = 0 := by
    simp only [num, ite_eq_right hne', mul_div_cancel₀ _ (sub_ne_zero.mpr hne')]
    by_cases hm_eq : m s = m α
    · rw [hm_eq] at hbal_s ⊢; simp [hbal_s, hbal_α]
    · simp only [den, ite_eq_right hm_eq, mul_div_cancel₀ _ (sub_ne_zero.mpr hm_eq)]
      linarith
  rw [slope_def_field]
  have hs_sub : s - α ≠ 0 := sub_ne_zero.mpr hne'
  exact eq_of_sub_eq_zero (by field_simp [hden_ne, hs_sub]; linear_combination -hlin)

private lemma medianLogDiff_pos {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    0 < medianLogDiff α x := by
  have h1 : 0 < ∫ w in Ioi (1 : ℝ), w ^ (α - 1) * Real.log w * Real.exp (-(x * w)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ (integrableOn_medianLogDiff_Ioi hx)]
    · have hsub : Ioi (1 : ℝ) ⊆
          Function.support (fun w : ℝ ↦ w ^ (α - 1) * Real.log w * Real.exp (-(x * w))) ∩ Ioi 1 :=
        fun w (hw : 1 < w) ↦ ⟨mul_ne_zero (mul_ne_zero
          (Real.rpow_pos_of_pos (zero_lt_one.trans hw) _).ne' (Real.log_pos hw).ne')
          (Real.exp_pos _).ne', hw⟩
      exact lt_of_lt_of_le (by simp : (0 : ENNReal) < volume (Ioi (1 : ℝ))) (measure_mono hsub)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 1 < w)
      have hw0 := zero_lt_one.trans hw; have hlog := Real.log_nonneg hw.le; positivity
  have h2 : 0 < ∫ w in Ioo (0 : ℝ) 1, -(w ^ (α - 1) * Real.log w * Real.exp (-(x * w))) := by
    have hint_neg : IntegrableOn
        (fun w : ℝ ↦ -(w ^ (α - 1) * Real.log w * Real.exp (-(x * w)))) (Ioo 0 1) :=
      (integrableOn_medianLogDiff_Ioo hα hx).neg
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint_neg]
    · have hsub : Ioo (0 : ℝ) 1 ⊆
          Function.support (fun w : ℝ ↦ -(w ^ (α - 1) * Real.log w * Real.exp (-(x * w)))) ∩
            Ioo 0 1 := fun w hw ↦ ⟨neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero
          (Real.rpow_pos_of_pos hw.1 _).ne' (Real.log_neg hw.1 hw.2).ne) (Real.exp_pos _).ne'), hw⟩
      exact lt_of_lt_of_le (by simp : (0 : ENNReal) < volume (Ioo (0 : ℝ) 1)) (measure_mono hsub)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      have hw0 := hw.1; have hlog : 0 ≤ -Real.log w := neg_nonneg.mpr (Real.log_neg hw.1 hw.2).le
      have : -(w ^ (α - 1) * Real.log w * Real.exp (-(x * w))) =
          w ^ (α - 1) * (-Real.log w) * Real.exp (-(x * w)) := by ring
      rw [this]; positivity
  rw [integral_neg] at h2; unfold medianLogDiff; linarith

private lemma median_phi_diff_eq {α : ℝ} (hα : 0 < α) :
    (∫ w in Ioi (1 : ℝ),
        gammaMedianPhi w * w ^ (α - 1) * Real.exp (-(inverseRegularizedGamma α (1 / 2) * w))) -
      ∫ w in Ioo (0 : ℝ) 1,
        gammaMedianPhi w * w ^ (α - 1) * Real.exp (-(inverseRegularizedGamma α (1 / 2) * w)) =
      2 * Real.exp (-inverseRegularizedGamma α (1 / 2)) / inverseRegularizedGamma α (1 / 2) -
        medianLogDiff α (inverseRegularizedGamma α (1 / 2)) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  set m := inverseRegularizedGamma α (1 / 2)
  have hm := inverseRegularizedGamma_pos hα hhalf
  have hPm := regularizedGamma_inverseRegularizedGamma hα hhalf
  rw [regularizedGamma_eq_div, div_eq_iff (Real.Gamma_pos_of_pos hα).ne'] at hPm
  have hα1 : 0 < α + 1 := by linarith
  have hbal1 := medianBalance_eq hα1 hm
  have hrec := lowerIncompleteGamma_add_one hα hm.le
  have hΓ1 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα.ne'
  have hbal1_val : medianBalance (α + 1) m = 2 * Real.exp (-m) / m := by
    rw [hbal1, hΓ1, hrec, show α * Real.Gamma α - 2 * (α * lowerIncompleteGamma α m -
      m ^ α * Real.exp (-m)) = α * (Real.Gamma α - 2 * lowerIncompleteGamma α m) +
      2 * m ^ α * Real.exp (-m) by ring, show Real.Gamma α - 2 * lowerIncompleteGamma α m = 0 by
        linarith, mul_zero, zero_add]
    have hrp : m ^ (-(α + 1)) * m ^ α = m⁻¹ := by
      rw [← Real.rpow_add hm, show -(α + 1) + α = -1 by ring, Real.rpow_neg_one]
    calc m ^ (-(α + 1)) * (2 * m ^ α * Real.exp (-m))
        = 2 * (m ^ (-(α + 1)) * m ^ α) * Real.exp (-m) := by ring
      _ = 2 * Real.exp (-m) / m := by rw [hrp]; ring
  have hbal0 := medianBalance_median hα
  have hsplit_Ioi : ∫ w in Ioi (1 : ℝ), gammaMedianPhi w * w ^ (α - 1) * Real.exp (-(m * w)) =
      (∫ w in Ioi (1 : ℝ), w ^ (α + 1 - 1) * Real.exp (-(m * w))) -
        (∫ w in Ioi (1 : ℝ), w ^ (α - 1) * Real.exp (-(m * w))) -
        ∫ w in Ioi (1 : ℝ), w ^ (α - 1) * Real.log w * Real.exp (-(m * w)) := by
    have hint1 : IntegrableOn (fun w ↦ w ^ (α + 1 - 1) * Real.exp (-(m * w))) (Ioi 1) :=
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := α + 1) hm zero_lt_one
    have hint2 : IntegrableOn (fun w ↦ w ^ (α - 1) * Real.exp (-(m * w))) (Ioi 1) :=
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := α) hm zero_lt_one
    have hint12 : IntegrableOn (fun w ↦ w ^ (α + 1 - 1) * Real.exp (-(m * w)) -
        w ^ (α - 1) * Real.exp (-(m * w))) (Ioi 1) := hint1.sub hint2
    have hint3 : IntegrableOn (fun w ↦ w ^ (α - 1) * Real.log w * Real.exp (-(m * w))) (Ioi 1) :=
      integrableOn_medianLogDiff_Ioi (α := α) hm
    rw [← integral_sub hint1 hint2, ← integral_sub hint12 hint3]
    refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 1 < w) ↦ ?_
    have hw0 := (zero_lt_one.trans hw).ne'
    rw [gammaMedianPhi_def, add_sub_cancel_right, show w ^ α = w ^ (α - 1) * w by
      rw [← Real.rpow_add_one hw0, sub_add_cancel]]; ring
  have hsplit_Ioo : ∫ w in Ioo (0 : ℝ) 1, gammaMedianPhi w * w ^ (α - 1) * Real.exp (-(m * w)) =
      (∫ w in Ioo (0 : ℝ) 1, w ^ (α + 1 - 1) * Real.exp (-(m * w))) -
        (∫ w in Ioo (0 : ℝ) 1, w ^ (α - 1) * Real.exp (-(m * w))) -
        ∫ w in Ioo (0 : ℝ) 1, w ^ (α - 1) * Real.log w * Real.exp (-(m * w)) := by
    have hint1 : IntegrableOn (fun w ↦ w ^ (α + 1 - 1) * Real.exp (-(m * w))) (Ioo 0 1) :=
      integrableOn_medianBalance_Ioo hα1 hm
    have hint2 : IntegrableOn (fun w ↦ w ^ (α - 1) * Real.exp (-(m * w))) (Ioo 0 1) :=
      integrableOn_medianBalance_Ioo hα hm
    have hint12 : IntegrableOn (fun w ↦ w ^ (α + 1 - 1) * Real.exp (-(m * w)) -
        w ^ (α - 1) * Real.exp (-(m * w))) (Ioo 0 1) := hint1.sub hint2
    have hint3 : IntegrableOn (fun w ↦ w ^ (α - 1) * Real.log w * Real.exp (-(m * w))) (Ioo 0 1) :=
      integrableOn_medianLogDiff_Ioo hα hm
    rw [← integral_sub hint1 hint2, ← integral_sub hint12 hint3]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    have hw0 := hw.1.ne'
    rw [gammaMedianPhi_def, add_sub_cancel_right, show w ^ α = w ^ (α - 1) * w by
      rw [← Real.rpow_add_one hw0, sub_add_cancel]]; ring
  rw [hsplit_Ioi, hsplit_Ioo]
  unfold medianBalance at hbal1_val hbal0
  unfold medianLogDiff; linarith

private lemma median_phi_diff_pos {α : ℝ} (hα : 0 < α) :
    0 < (∫ w in Ioi (1 : ℝ), gammaMedianPhi w * w ^ (α - 1) *
          Real.exp (-(inverseRegularizedGamma α (1 / 2) * w))) -
        ∫ w in Ioo (0 : ℝ) 1, gammaMedianPhi w * w ^ (α - 1) *
          Real.exp (-(inverseRegularizedGamma α (1 / 2) * w)) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  set m := inverseRegularizedGamma α (1 / 2)
  have hm := inverseRegularizedGamma_pos hα hhalf
  set gv : ℝ → ℝ := fun w ↦ gammaMedianPhi w * w ^ (α - 1) * Real.exp (-(m * w))
  have himg_v : gammaMedianPairV '' Ioi 0 = Ioi 1 := by
    refine subset_antisymm (fun w hw ↦ ?_) (fun w (hw : 1 < w) ↦ ?_)
    · rcases hw with ⟨s, hs, rfl⟩; exact one_lt_gammaMedianPairV hs
    · exact isPreconnected_Ioi.intermediate_value_Ioi
        (le_principal_iff.mpr self_mem_nhdsWithin) (le_principal_iff.mpr (Ioi_mem_atTop 0))
        (fun s hs ↦ (hasDerivAt_gammaMedianPairV hs).continuousAt.continuousWithinAt)
        tendsto_gammaMedianPairV_nhdsGT_zero tendsto_gammaMedianPairV_atTop hw
  have himg_u : gammaMedianPairU '' Ioi 0 = Ioo 0 1 := by
    refine subset_antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    · rcases hw with ⟨s, (hs : 0 < s), rfl⟩
      exact ⟨gammaMedianPairU_pos hs, by
        rw [gammaMedianPairU_def]
        exact (div_lt_one (exp_sub_one_pos hs)).mpr (by linarith [Real.add_one_lt_exp hs.ne'])⟩
    · exact isPreconnected_Ioi.intermediate_value_Ioo
        (le_principal_iff.mpr (Ioi_mem_atTop 0)) (le_principal_iff.mpr self_mem_nhdsWithin)
        (fun s hs ↦ (hasDerivAt_gammaMedianPairU hs).continuousAt.continuousWithinAt)
        tendsto_gammaMedianPairU_atTop tendsto_gammaMedianPairU_nhdsGT_zero hw
  have hcov_v : ∫ w in Ioi (1 : ℝ), gv w = ∫ s in Ioi (0 : ℝ),
      (Real.exp s * (Real.exp s - 1 - s) / (Real.exp s - 1) ^ 2) *
        gv (gammaMedianPairV s) := by
    rw [← himg_v, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun s hs ↦ (hasDerivAt_gammaMedianPairV hs).hasDerivWithinAt)
      strictMonoOn_gammaMedianPairV.injOn gv]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hB : 0 < Real.exp s - 1 - s := by linarith [Real.add_one_lt_exp hs.ne']
    have hE := exp_sub_one_pos hs
    rw [abs_of_pos (by positivity), smul_eq_mul]
  have hcov_u : ∫ w in Ioo (0 : ℝ) 1, gv w = ∫ s in Ioi (0 : ℝ),
      ((Real.exp s * (s - 1) + 1) / (Real.exp s - 1) ^ 2) * gv (gammaMedianPairU s) := by
    rw [← himg_u, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun s hs ↦ (hasDerivAt_gammaMedianPairU hs).hasDerivWithinAt)
      strictAntiOn_gammaMedianPairU.injOn gv]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hB : 0 < Real.exp s - 1 - s := by linarith [Real.add_one_lt_exp hs.ne']
    have hA := hB.trans (Real.exp_sub_one_sub_lt_exp_mul_sub_one_add_one hs)
    have hE := exp_sub_one_pos hs
    rw [show -(Real.exp s * (s - 1) + 1) / (Real.exp s - 1) ^ 2 =
      -((Real.exp s * (s - 1) + 1) / (Real.exp s - 1) ^ 2) by ring, abs_neg,
      abs_of_pos (by positivity), smul_eq_mul]
  have hint_gv_Ioi : IntegrableOn gv (Ioi 1) := by
    have h1 := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := α + 1) hm zero_lt_one
    have h2 := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := α) hm zero_lt_one
    have h3 := integrableOn_medianLogDiff_Ioi (α := α) hm
    refine ((h1.sub h2).sub h3).congr_fun (fun w (hw : 1 < w) ↦ ?_) measurableSet_Ioi
    have hw0 := (zero_lt_one.trans hw).ne'
    simp only [Pi.sub_apply, gv, gammaMedianPhi_def, add_sub_cancel_right]
    rw [show w ^ α = w ^ (α - 1) * w by rw [← Real.rpow_add_one hw0, sub_add_cancel]]; ring
  have hint_gv_Ioo : IntegrableOn gv (Ioo 0 1) := by
    have h1 := integrableOn_medianBalance_Ioo (by linarith : 0 < α + 1) hm
    have h2 := integrableOn_medianBalance_Ioo hα hm
    have h3 := integrableOn_medianLogDiff_Ioo hα hm
    refine ((h1.sub h2).sub h3).congr_fun (fun w hw ↦ ?_) measurableSet_Ioo
    have hw0 := hw.1.ne'
    simp only [Pi.sub_apply, gv, gammaMedianPhi_def, add_sub_cancel_right]
    rw [show w ^ α = w ^ (α - 1) * w by rw [← Real.rpow_add_one hw0, sub_add_cancel]]; ring
  have hint_v : IntegrableOn (fun s ↦
      (Real.exp s * (Real.exp s - 1 - s) / (Real.exp s - 1) ^ 2) *
        gv (gammaMedianPairV s)) (Ioi 0) := by
    rw [← himg_v, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun s hs ↦ (hasDerivAt_gammaMedianPairV hs).hasDerivWithinAt)
      strictMonoOn_gammaMedianPairV.injOn] at hint_gv_Ioi
    refine hint_gv_Ioi.congr_fun (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
    dsimp only
    have hB : 0 < Real.exp s - 1 - s := by linarith [Real.add_one_lt_exp hs.ne']
    have hE := exp_sub_one_pos hs; rw [abs_of_pos (by positivity), smul_eq_mul]
  have hint_u : IntegrableOn (fun s ↦
      ((Real.exp s * (s - 1) + 1) / (Real.exp s - 1) ^ 2) *
        gv (gammaMedianPairU s)) (Ioi 0) := by
    rw [← himg_u, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun s hs ↦ (hasDerivAt_gammaMedianPairU hs).hasDerivWithinAt)
      strictAntiOn_gammaMedianPairU.injOn] at hint_gv_Ioo
    refine hint_gv_Ioo.congr_fun (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
    dsimp only
    have hB : 0 < Real.exp s - 1 - s := by linarith [Real.add_one_lt_exp hs.ne']
    have hA := hB.trans (Real.exp_sub_one_sub_lt_exp_mul_sub_one_add_one hs)
    have hE := exp_sub_one_pos hs
    rw [show -(Real.exp s * (s - 1) + 1) / (Real.exp s - 1) ^ 2 =
      -((Real.exp s * (s - 1) + 1) / (Real.exp s - 1) ^ 2) by ring, abs_neg,
      abs_of_pos (by positivity), smul_eq_mul]
  rw [hcov_v, hcov_u, ← integral_sub hint_v hint_u]
  set H' : ℝ → ℝ := fun s ↦ deriv (gammaScaledPairSum α m) s
  have hpointwise : ∀ s : ℝ, 0 < s →
      (Real.exp s * (Real.exp s - 1 - s) / (Real.exp s - 1) ^ 2) * gv (gammaMedianPairV s) -
        ((Real.exp s * (s - 1) + 1) / (Real.exp s - 1) ^ 2) * gv (gammaMedianPairU s) =
      Real.Gamma α / m ^ α * (gammaMedianPsi s * H' s) := fun s hs ↦ by
    have hmv := mul_pos hm (gammaMedianPairV_pos hs)
    have hmu := mul_pos hm (gammaMedianPairU_pos hs)
    have hPv : HasDerivAt (fun y ↦ regularizedGamma α (m * gammaMedianPairV y))
        ((m * gammaMedianPairV s) ^ (α - 1) * Real.exp (-(m * gammaMedianPairV s)) / Real.Gamma α *
          (m * (Real.exp s * (Real.exp s - 1 - s) / (Real.exp s - 1) ^ 2))) s :=
      (hasDerivAt_regularizedGamma hα hmv).comp s ((hasDerivAt_gammaMedianPairV hs).const_mul m)
    have hPu : HasDerivAt (fun y ↦ regularizedGamma α (m * gammaMedianPairU y))
        ((m * gammaMedianPairU s) ^ (α - 1) * Real.exp (-(m * gammaMedianPairU s)) / Real.Gamma α *
          (m * (-(Real.exp s * (s - 1) + 1) / (Real.exp s - 1) ^ 2))) s :=
      (hasDerivAt_regularizedGamma hα hmu).comp s ((hasDerivAt_gammaMedianPairU hs).const_mul m)
    have heq : gammaScaledPairSum α m = fun y ↦
        regularizedGamma α (m * gammaMedianPairV y) +
          regularizedGamma α (m * gammaMedianPairU y) :=
      funext fun y ↦ gammaScaledPairSum_def α m y
    dsimp only [H', gv]
    rw [heq, (hPv.fun_add hPu).deriv]
    rw [gammaMedianPhi_gammaMedianPairU_eq hs, ← gammaMedianPsi_def,
      Real.mul_rpow hm.le (gammaMedianPairV_pos hs).le,
      Real.mul_rpow hm.le (gammaMedianPairU_pos hs).le,
      show m ^ α = m ^ (α - 1) * m by rw [← Real.rpow_add_one hm.ne', sub_add_cancel]]
    have hΓ := (Real.Gamma_pos_of_pos hα).ne'
    have hm1 : m ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hm (α - 1)).ne'
    have hm0' : m ≠ 0 := hm.ne'
    have hEd : (Real.exp s - 1) ^ 2 ≠ 0 := (sq_pos_of_pos (exp_sub_one_pos hs)).ne'
    field_simp [hΓ, hm1, hm0', hEd]; ring
  have hcongr_ibp : ∫ s in Ioi (0 : ℝ),
      ((Real.exp s * (Real.exp s - 1 - s) / (Real.exp s - 1) ^ 2) * gv (gammaMedianPairV s) -
        ((Real.exp s * (s - 1) + 1) / (Real.exp s - 1) ^ 2) * gv (gammaMedianPairU s)) =
      Real.Gamma α / m ^ α * ∫ s in Ioi (0 : ℝ), gammaMedianPsi s * H' s := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ hpointwise s hs
  have hint_psiH' : IntegrableOn (fun s ↦ gammaMedianPsi s * H' s) (Ioi 0) := by
    have hmul : IntegrableOn (fun s ↦ m ^ α / Real.Gamma α *
        ((Real.exp s * (Real.exp s - 1 - s) / (Real.exp s - 1) ^ 2) * gv (gammaMedianPairV s) -
          ((Real.exp s * (s - 1) + 1) / (Real.exp s - 1) ^ 2) * gv (gammaMedianPairU s)))
        (Ioi 0) :=
      (hint_v.sub hint_u).const_mul (m ^ α / Real.Gamma α)
    refine hmul.congr_fun (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
    dsimp only; rw [hpointwise s hs, ← mul_assoc,
      div_mul_div_cancel₀ (Real.Gamma_pos_of_pos hα).ne',
      div_self (Real.rpow_pos_of_pos hm α).ne', one_mul]
  have htail_u : ∀ s : ℝ, 1 ≤ s → regularizedGamma α (m * gammaMedianPairU s) ≤
      (4 * m) ^ α / (α * Real.Gamma α) * (s ^ α * Real.exp (-(α * s))) := fun s hs ↦ by
    have hs0 : 0 < s := zero_lt_one.trans_le hs
    have hu_bound : m * gammaMedianPairU s ≤ 4 * m * s * Real.exp (-s) := by
      have he2 : (2 : ℝ) ≤ Real.exp s := by linarith [Real.add_one_lt_exp hs0.ne']
      rw [gammaMedianPairU_def, mul_div_assoc', Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (exp_sub_one_pos hs0) (Real.exp_pos s)]
      nlinarith [mul_pos hm hs0]
    have hy_pos : 0 < m * gammaMedianPairU s := mul_pos hm (gammaMedianPairU_pos hs0)
    have hP_le : regularizedGamma α (m * gammaMedianPairU s) ≤
        (m * gammaMedianPairU s) ^ α / (α * Real.Gamma α) := by
      rw [regularizedGamma_eq_div, lowerIncompleteGamma_eq_integral hy_pos.le,
        div_le_div_iff₀ (Real.Gamma_pos_of_pos hα) (mul_pos hα (Real.Gamma_pos_of_pos hα))]
      have hint1 := TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < α - 1)
        0 (m * gammaMedianPairU s)
      have hint2 := intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)
        (a := 0) (b := m * gammaMedianPairU s)
      have hmono := intervalIntegral.integral_mono_on hy_pos.le hint1 hint2 fun t ht ↦
        mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _)
          (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
      rw [integral_rpow (Or.inl (by linarith : -1 < α - 1)), sub_add_cancel,
        Real.zero_rpow hα.ne', sub_zero] at hmono
      have hΓ := Real.Gamma_pos_of_pos hα
      calc (∫ t in (0 : ℝ)..m * gammaMedianPairU s, t ^ (α - 1) * Real.exp (-t)) *
            (α * Real.Gamma α)
          ≤ (m * gammaMedianPairU s) ^ α / α * (α * Real.Gamma α) := by gcongr
        _ = (m * gammaMedianPairU s) ^ α * Real.Gamma α := by field_simp [hα.ne']
    have hrpow_u : (m * gammaMedianPairU s) ^ α ≤ (4 * m) ^ α * (s ^ α * Real.exp (-(α * s))) := by
      calc (m * gammaMedianPairU s) ^ α ≤ (4 * m * s * Real.exp (-s)) ^ α :=
            Real.rpow_le_rpow hy_pos.le hu_bound hα.le
        _ = (4 * m) ^ α * (s ^ α * Real.exp (-(α * s))) := by
            rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
              Real.mul_rpow (by positivity) hs0.le, ← Real.exp_mul]; ring_nf
    calc regularizedGamma α (m * gammaMedianPairU s)
        ≤ ((4 * m) ^ α * (s ^ α * Real.exp (-(α * s)))) / (α * Real.Gamma α) :=
          hP_le.trans (div_le_div_of_nonneg_right hrpow_u (by positivity))
      _ = (4 * m) ^ α / (α * Real.Gamma α) * (s ^ α * Real.exp (-(α * s))) := by ring
  have htail_v : ∀ s : ℝ, 1 ≤ s → Real.regularizedUpperGamma α (m * gammaMedianPairV s) ≤
      (2 : ℝ) ^ α * Real.exp (-(m / 2 * s)) := fun s hs ↦ by
    have hs0 : 0 < s := zero_lt_one.trans_le hs
    set y := m * gammaMedianPairV s
    have hy_ge : m * s ≤ y := by
      dsimp only [y]
      have := gammaMedianPairV_sub_gammaMedianPairU hs0
      have := gammaMedianPairU_pos hs0; nlinarith
    have hy_pos : 0 < y := (mul_pos hm hs0).trans_le hy_ge
    have hQ_le : Real.regularizedUpperGamma α y ≤ (2 : ℝ) ^ α * Real.exp (-(y / 2)) := by
      rw [Real.regularizedUpperGamma_of_pos_left hα,
        Real.upperIncompleteGamma_eq_integral hy_pos.le, div_le_iff₀ (Real.Gamma_pos_of_pos hα)]
      have hint1 := Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos hα hy_pos.le
      have hint2 := (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hα
        (by norm_num : (0 : ℝ) < 1 / 2) hy_pos.le).const_mul (Real.exp (-(y / 2)))
      have hmono := setIntegral_mono_ae_restrict hint1 hint2 <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : y < t)
        have ht0 := hy_pos.trans ht
        calc t ^ (α - 1) * Real.exp (-t)
            = Real.exp (-(t / 2)) * (t ^ (α - 1) * Real.exp (-(1 / 2 * t))) := by
                rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
          _ ≤ Real.exp (-(y / 2)) * (t ^ (α - 1) * Real.exp (-(1 / 2 * t))) := by gcongr
      have htot := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hα (by norm_num : (0 : ℝ) < 1 / 2)
      have hint_full := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hα
        (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
      have hsub_tot : ∫ t in Ioi y, t ^ (α - 1) * Real.exp (-(1 / 2 * t)) ≤
          (2 : ℝ) ^ α * Real.Gamma α := by
        calc ∫ t in Ioi y, t ^ (α - 1) * Real.exp (-(1 / 2 * t))
            ≤ ∫ t in Ioi (0 : ℝ), t ^ (α - 1) * Real.exp (-(1 / 2 * t)) :=
              setIntegral_mono_set hint_full
                (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
                    positivity)
                (Eventually.of_forall fun t (ht : y < t) ↦ hy_pos.trans ht)
          _ = (1 / 2 : ℝ) ^ (-α) * Real.Gamma α := htot
          _ = (2 : ℝ) ^ α * Real.Gamma α := by
              rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
      rw [integral_const_mul] at hmono
      exact (hmono.trans (mul_le_mul_of_nonneg_left hsub_tot (by positivity))).trans_eq (by ring)
    exact hQ_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (by positivity))
  have hlim_zero : Tendsto (fun s ↦ gammaMedianPsi s * (gammaScaledPairSum α m s - 1))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_gammaScaledPairSum_nhdsGT_zero (α := α) (x := m)
    rw [regularizedGamma_inverseRegularizedGamma hα hhalf, mul_one_div_cancel (by norm_num)] at h1
    simpa using tendsto_gammaMedianPsi_nhdsGT_zero.mul (h1.sub_const 1)
  have hpsi_le : ∀ s : ℝ, 1 ≤ s → gammaMedianPsi s ≤ 2 * s := fun s hs ↦ by
    have hs0 : 0 < s := zero_lt_one.trans_le hs
    have hlog : 0 < Real.log (gammaMedianPairV s) := Real.log_pos (one_lt_gammaMedianPairV hs0)
    have hv_le : gammaMedianPairV s ≤ 2 * s + 1 := by
      rw [gammaMedianPairV_def, div_le_iff₀ (exp_sub_one_pos hs0)]
      nlinarith [Real.add_one_lt_exp hs0.ne', Real.exp_pos s]
    rw [gammaMedianPsi_def, gammaMedianPhi_def]; linarith
  have hlim_top : Tendsto (fun s ↦ gammaMedianPsi s * (gammaScaledPairSum α m s - 1))
      atTop (𝓝 0) := by
    have hsplit : ∀ᶠ s in atTop, gammaMedianPsi s * (gammaScaledPairSum α m s - 1) =
        gammaMedianPsi s * regularizedGamma α (m * gammaMedianPairU s) -
          gammaMedianPsi s * Real.regularizedUpperGamma α (m * gammaMedianPairV s) := by
      filter_upwards [eventually_gt_atTop 0] with s _
      rw [gammaScaledPairSum_def, Real.regularizedUpperGamma_eq_one_sub hα]; ring
    have ht1 : Tendsto (fun s ↦ gammaMedianPsi s * regularizedGamma α (m * gammaMedianPairU s))
        atTop (𝓝 0) := by
      have hdom : Tendsto (fun s : ℝ ↦ 2 * (4 * m) ^ α / (α * Real.Gamma α) *
          (s ^ (α + 1) * Real.exp (-(α * s)))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α + 1) α hα).const_mul
          (2 * (4 * m) ^ α / (α * Real.Gamma α))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with s hs
        exact mul_nonneg (gammaMedianPsi_pos (zero_lt_one.trans_le hs)).le
          (regularizedGamma_nonneg α _)
      · filter_upwards [eventually_ge_atTop 1] with s hs
        have hs0 : 0 < s := zero_lt_one.trans_le hs
        refine (mul_le_mul (hpsi_le s hs) (htail_u s hs) (regularizedGamma_nonneg _ _)
          (by positivity)).trans_eq ?_
        rw [show s ^ (α + 1) = s ^ α * s by rw [Real.rpow_add_one hs0.ne']]; ring
    have ht2 : Tendsto
        (fun s ↦ gammaMedianPsi s * Real.regularizedUpperGamma α (m * gammaMedianPairV s))
        atTop (𝓝 0) := by
      have hdom : Tendsto (fun s : ℝ ↦
          2 * (2 : ℝ) ^ α * (s ^ (1 : ℝ) * Real.exp (-(m / 2 * s)))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (m / 2)
          (half_pos hm)).const_mul (2 * (2 : ℝ) ^ α)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with s hs
        exact mul_nonneg (gammaMedianPsi_pos (zero_lt_one.trans_le hs)).le
          (Real.regularizedUpperGamma_nonneg α _)
      · filter_upwards [eventually_ge_atTop 1] with s hs
        refine (mul_le_mul (hpsi_le s hs) (htail_v s hs) (Real.regularizedUpperGamma_nonneg _ _)
          (by positivity)).trans_eq ?_
        rw [Real.rpow_one]; ring
    simpa using (ht1.sub ht2).congr' (hsplit.mono fun _ h ↦ h.symm)
  set psi' : ℝ → ℝ := fun s ↦
    (Real.exp s * (s - 1) + 1) * (Real.exp s - 1 - s) / (s * (Real.exp s - 1) ^ 2)
  have hpsi'_le_one : ∀ s : ℝ, 0 < s → psi' s ≤ 1 := fun s hs ↦ by
    have hE := exp_sub_one_pos hs
    have hB : 0 < Real.exp s - 1 - s := by linarith [Real.add_one_lt_exp hs.ne']
    have hA_le : Real.exp s * (s - 1) + 1 ≤ s * (Real.exp s - 1) := by
      linarith [Real.add_one_lt_exp hs.ne']
    dsimp only [psi']; rw [div_le_one (mul_pos hs (sq_pos_of_pos hE))]
    exact (mul_le_mul hA_le (by linarith : Real.exp s - 1 - s ≤ Real.exp s - 1) hB.le
      (by positivity)).trans_eq (by ring)
  have hmeas_psi'H : ∀ S : Set ℝ, MeasurableSet S → (∀ s ∈ S, 0 < s) →
      AEStronglyMeasurable (fun s ↦ psi' s * (gammaScaledPairSum α m s - 1))
        (volume.restrict S) :=
    fun S hS hpos ↦ ContinuousOn.aestronglyMeasurable (fun s hs ↦ by
      have hs0 := hpos s hs
      have hc1 : ContinuousAt psi' s :=
        (((Real.continuous_exp.continuousAt.mul (continuousAt_id.sub continuousAt_const)).add
          continuousAt_const).mul ((Real.continuous_exp.continuousAt.sub continuousAt_const).sub
          continuousAt_id)).div (continuousAt_id.mul
            ((Real.continuous_exp.continuousAt.sub continuousAt_const).pow 2))
          (mul_pos hs0 (sq_pos_of_pos (exp_sub_one_pos hs0))).ne'
      exact (hc1.mul ((hasDerivAt_gammaScaledPairSum hα hm hs0).continuousAt.sub
        continuousAt_const)).continuousWithinAt) hS
  have hint_psi'H : IntegrableOn (fun s ↦ psi' s * (gammaScaledPairSum α m s - 1)) (Ioi 0) := by
    have hIoc : IntegrableOn (fun s ↦ psi' s * (gammaScaledPairSum α m s - 1)) (Ioc 0 1) := by
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
        (hmeas_psi'H _ measurableSet_Ioc fun _ hs ↦ hs.1) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have h1 := gammaScaledPairSum_median_lt_one hα hs.1
      have h0 : 0 ≤ gammaScaledPairSum α m s := by
        rw [gammaScaledPairSum_def]
        exact add_nonneg (regularizedGamma_nonneg _ _) (regularizedGamma_nonneg _ _)
      have hp0 := deriv_gammaMedianPsi_pos hs.1; have hp1 := hpsi'_le_one s hs.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp0, abs_of_neg (by linarith)]; nlinarith
    have hIoi1 : IntegrableOn (fun s ↦ psi' s * (gammaScaledPairSum α m s - 1)) (Ioi 1) := by
      have hdom1 := (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := α + 1) hα zero_lt_one)
        |>.const_mul ((4 * m) ^ α / (α * Real.Gamma α))
      have hdom2 := (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := 1) (half_pos hm) zero_lt_one)
        |>.const_mul ((2 : ℝ) ^ α)
      refine (hdom1.add hdom2).mono'
        (hmeas_psi'H _ measurableSet_Ioi fun _ hs ↦ zero_lt_one.trans hs) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
      have hs0 := zero_lt_one.trans hs
      have h1 := gammaScaledPairSum_median_lt_one hα hs0
      have hp0 := deriv_gammaMedianPsi_pos hs0; have hp1 := hpsi'_le_one s hs0
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp0, abs_of_neg (by linarith)]
      have h1sub : 1 - gammaScaledPairSum α m s ≤ regularizedGamma α (m * gammaMedianPairU s) +
          Real.regularizedUpperGamma α (m * gammaMedianPairV s) := by
        rw [gammaScaledPairSum_def]
        linarith [Real.regularizedUpperGamma_eq_one_sub hα (m * gammaMedianPairV s),
          regularizedGamma_nonneg α (m * gammaMedianPairU s)]
      have hb1 := htail_u s hs.le; have hb2 := htail_v s hs.le
      have hsum_le : 1 - gammaScaledPairSum α m s ≤
          (4 * m) ^ α / (α * Real.Gamma α) * (s ^ (α + 1 - 1) * Real.exp (-(α * s))) +
            (2 : ℝ) ^ α * (s ^ (1 - 1 : ℝ) * Real.exp (-(m / 2 * s))) := by
        rw [add_sub_cancel_right, sub_self, Real.rpow_zero, one_mul]; linarith
      calc psi' s * -(gammaScaledPairSum α m s - 1)
          ≤ 1 * (1 - gammaScaledPairSum α m s) := by
            rw [neg_sub]
            exact mul_le_mul_of_nonneg_right hp1 (by linarith)
        _ ≤ (4 * m) ^ α / (α * Real.Gamma α) * (s ^ (α + 1 - 1) * Real.exp (-(α * s))) +
              (2 : ℝ) ^ α * (s ^ (1 - 1 : ℝ) * Real.exp (-(m / 2 * s))) := by
            rw [one_mul]; exact hsum_le
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    exact hIoc.union hIoi1
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := gammaMedianPsi) (u' := psi') (v := fun s ↦ gammaScaledPairSum α m s - 1) (v' := H')
    (a := 0) (a' := 0) (b' := 0)
    (fun s hs ↦ hasDerivAt_gammaMedianPsi hs)
    (fun s hs ↦ ((hasDerivAt_gammaScaledPairSum hα hm hs).congr_deriv
      (hasDerivAt_gammaScaledPairSum hα hm hs).deriv.symm).sub_const 1)
    hint_psiH' hint_psi'H hlim_zero hlim_top
  have hneg_ibp : ∫ s in Ioi (0 : ℝ), gammaMedianPsi s * H' s =
      ∫ s in Ioi (0 : ℝ), psi' s * (1 - gammaScaledPairSum α m s) := by
    rw [hibp, sub_zero, zero_sub, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  rw [hcongr_ibp, hneg_ibp]
  refine mul_pos (div_pos (Real.Gamma_pos_of_pos hα) (Real.rpow_pos_of_pos hm α)) ?_
  have hint_pos : IntegrableOn (fun s ↦ psi' s * (1 - gammaScaledPairSum α m s)) (Ioi 0) :=
    hint_psi'H.neg.congr_fun (fun s _ ↦ by simp only [Pi.neg_apply]; ring) measurableSet_Ioi
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint_pos]
  · have hsub : Ioi (0 : ℝ) ⊆
        Function.support (fun s ↦ psi' s * (1 - gammaScaledPairSum α m s)) ∩ Ioi 0 :=
      fun s (hs : 0 < s) ↦ ⟨mul_ne_zero (deriv_gammaMedianPsi_pos hs).ne'
        (sub_ne_zero.mpr (gammaScaledPairSum_median_lt_one hα hs).ne'), hs⟩
    exact lt_of_lt_of_le (by simp : (0 : ENNReal) < volume (Ioi (0 : ℝ))) (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact mul_nonneg (deriv_gammaMedianPsi_pos hs).le
      (sub_pos.mpr (gammaScaledPairSum_median_lt_one hα hs)).le

/-- Strict positivity of the shape derivative of `inverseRegularizedGamma · (1 / 2)` on `(0, ∞)`. -/
theorem deriv_inverseRegularizedGamma_one_half_pos {α : ℝ} (hα : 0 < α) :
    0 < deriv (fun s ↦ inverseRegularizedGamma s (1 / 2)) α := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hm := inverseRegularizedGamma_pos hα hhalf
  rw [(hasDerivAt_inverseRegularizedGamma_one_half hα).deriv]
  exact div_pos (medianLogDiff_pos hα hm) (div_pos (by positivity) hm)

/-- **Berg–Pedersen upper bound**: the shape derivative of `inverseRegularizedGamma · (1 / 2)` is
strictly less than `1` for every `α > 0`. -/
theorem deriv_inverseRegularizedGamma_one_half_lt_one {α : ℝ} (hα : 0 < α) :
    deriv (fun s ↦ inverseRegularizedGamma s (1 / 2)) α < 1 := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hm := inverseRegularizedGamma_pos hα hhalf
  rw [(hasDerivAt_inverseRegularizedGamma_one_half hα).deriv,
    div_lt_one (div_pos (by positivity) hm)]
  linarith [median_phi_diff_eq hα, median_phi_diff_pos hα]

private lemma quantile_one_half_eventuallyEq {α : ℝ} (hα : 0 < α) (r : ℝ) (hr : 0 < r) :
    (fun s ↦ (gammaMeasure s r).quantile (1 / 2)) =ᶠ[𝓝 α]
      fun s ↦ inverseRegularizedGamma s (1 / 2) / r := by
  filter_upwards [eventually_gt_nhds hα] with s hs; exact quantile_gammaMeasure hs hr

/-- Differentiability of the Gamma median `α ↦ (gammaMeasure α r).quantile (1 / 2)` on `(0, ∞)`. -/
theorem differentiableOn_quantile_gammaMeasure_one_half {r : ℝ} (hr : 0 < r) :
    DifferentiableOn ℝ (fun s ↦ (gammaMeasure s r).quantile (1 / 2)) (Ioi 0) := fun _ hα ↦
  (((hasDerivAt_inverseRegularizedGamma_one_half hα).div_const r).congr_of_eventuallyEq
    (quantile_one_half_eventuallyEq hα r hr)).differentiableAt.differentiableWithinAt

/-- Continuity of the Gamma median `α ↦ (gammaMeasure α r).quantile (1 / 2)` on `(0, ∞)`. -/
theorem continuousOn_quantile_gammaMeasure_one_half {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun s ↦ (gammaMeasure s r).quantile (1 / 2)) (Ioi 0) :=
  (differentiableOn_quantile_gammaMeasure_one_half hr).continuousOn

/-- **Berg–Pedersen lower derivative bound**: for every `α > 0`,
`0 < deriv (fun s ↦ (gammaMeasure s 1).quantile (1 / 2)) α`. -/
theorem deriv_quantile_gammaMeasure_one_one_half_pos {α : ℝ} (hα : 0 < α) :
    0 < deriv (fun s ↦ (gammaMeasure s 1).quantile (1 / 2)) α := by
  have heq : (fun s ↦ (gammaMeasure s 1).quantile (1 / 2)) =ᶠ[𝓝 α]
      fun s ↦ inverseRegularizedGamma s (1 / 2) := by
    filter_upwards [eventually_gt_nhds hα] with s hs
    exact (inverseRegularizedGamma_eq_quantile hs).symm
  rw [heq.deriv_eq]; exact deriv_inverseRegularizedGamma_one_half_pos hα

/-- **Berg–Pedersen upper derivative bound**: for every `α > 0`,
`deriv (fun s ↦ (gammaMeasure s 1).quantile (1 / 2)) α < 1`. -/
theorem deriv_quantile_gammaMeasure_one_one_half_lt_one {α : ℝ} (hα : 0 < α) :
    deriv (fun s ↦ (gammaMeasure s 1).quantile (1 / 2)) α < 1 := by
  have heq : (fun s ↦ (gammaMeasure s 1).quantile (1 / 2)) =ᶠ[𝓝 α]
      fun s ↦ inverseRegularizedGamma s (1 / 2) := by
    filter_upwards [eventually_gt_nhds hα] with s hs
    exact (inverseRegularizedGamma_eq_quantile hs).symm
  rw [heq.deriv_eq]; exact deriv_inverseRegularizedGamma_one_half_lt_one hα

/-- Strict monotonicity of the Gamma median `α ↦ (gammaMeasure α r).quantile (1 / 2)`
on `(0, ∞)`. -/
theorem strictMonoOn_quantile_gammaMeasure_one_half {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun α ↦ (gammaMeasure α r).quantile (1 / 2)) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (continuousOn_quantile_gammaMeasure_one_half hr) fun α hα ↦ ?_
  rw [interior_Ioi] at hα
  have hd := ((hasDerivAt_inverseRegularizedGamma_one_half hα).div_const r).congr_of_eventuallyEq
    (quantile_one_half_eventuallyEq hα r hr)
  rw [hd.deriv]
  have hpos := deriv_inverseRegularizedGamma_one_half_pos hα
  rw [(hasDerivAt_inverseRegularizedGamma_one_half hα).deriv] at hpos
  exact div_pos hpos hr

/-- Unit-rate strict monotonicity of the Gamma median on `(0, ∞)`. -/
theorem strictMonoOn_quantile_gammaMeasure_one_one_half :
    StrictMonoOn (fun α ↦ (gammaMeasure α 1).quantile (1 / 2)) (Ioi 0) :=
  strictMonoOn_quantile_gammaMeasure_one_half one_pos

/-- **Berg–Pedersen strict antitonicity**: `α ↦ (gammaMeasure α 1).quantile (1 / 2) - α` is
strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_quantile_gammaMeasure_one_one_half_sub_self :
    StrictAntiOn (fun α ↦ (gammaMeasure α 1).quantile (1 / 2) - α) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    ((continuousOn_quantile_gammaMeasure_one_half one_pos).sub continuousOn_id) fun α hα ↦ ?_
  rw [interior_Ioi] at hα
  have heq : (fun s ↦ (gammaMeasure s 1).quantile (1 / 2)) =ᶠ[𝓝 α]
      fun s ↦ inverseRegularizedGamma s (1 / 2) :=
    eventually_of_mem (eventually_gt_nhds hα)
      fun s hs ↦ (inverseRegularizedGamma_eq_quantile hs).symm
  have hd : HasDerivAt (fun s ↦ (gammaMeasure s 1).quantile (1 / 2) - s) _ α :=
    ((hasDerivAt_inverseRegularizedGamma_one_half hα).congr_of_eventuallyEq heq).sub
      (hasDerivAt_id' α)
  rw [hd.deriv, ← (hasDerivAt_inverseRegularizedGamma_one_half hα).deriv]
  linarith [deriv_inverseRegularizedGamma_one_half_lt_one hα]

end ProbabilityTheory

end
