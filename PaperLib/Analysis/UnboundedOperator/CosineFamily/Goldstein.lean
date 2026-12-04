/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.CosineFamily.Basic

import PaperLib.Analysis.UnboundedOperator.TimeDependentPropagator.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Goldstein Form-Domain Regularity and Graph-Space Laplace Commutation

This module proves Goldstein's regularity theorem for mild wave solutions with initial velocity `v₀`
in the form domain `dom((-A + c I)^{1/2})` (`c > max μ 0`) and establishes the commutation of `A`
with the Bochner Laplace integral:

1. **Spectral characterization of the form domain**:
   `v₀ ∈ dom((-A + c I)^{1/2})` if and only if `r ↦ |r|` is integrable against
   `(A.realSpectralPVM hA).diag v₀`
   (`LinearPMap.mem_formDomain_iff_integrable_abs_realSpectralPVM`).
2. **Goldstein `C²(ℝ, H) ∩ C(ℝ, dom(A))` strong-solution regularity**:
   * `LinearPMap.sinPropagator_mem_domain_of_mem_formDomain`: `Sin_A(t) v₀ ∈ A.domain` for all `t`.
   * `LinearPMap.continuous_apply_sinPropagator_of_mem_formDomain`: `t ↦ A (Sin_A(t) v₀)` is
     continuous in `H`.
   * `LinearPMap.cosPropagator_mem_formDomain`, `LinearPMap.rpow_half_cosPropagator_apply`,
     `LinearPMap.continuous_rpow_half_cosPropagator`: `Cos_A(t) v₀` remains in the form domain
     continuously in the form norm.
   * `LinearPMap.hasDerivAt_sinPropagator_apply` and
     `LinearPMap.hasDerivAt_cosPropagator_of_mem_formDomain`: `u(t) := Sin_A(t) v₀` is `C²(ℝ, H)`
     and satisfies `u'(t) = Cos_A(t) v₀` and `u''(t) = A u(t)`.
3. **Graph-space Laplace commutation**:
   `LinearPMap.integrableOn_exp_neg_sqrt_mul_apply_sinPropagator` and
   `LinearPMap.integral_exp_neg_sqrt_mul_apply_sinPropagator`:
   `∫₀^∞ e^{-√λ t} A (Sin_A(t) v₀) dt = A (A.resolvent λ v₀)` for `λ > max μ 0`.

## Main declarations

* `LinearPMap.mem_formDomain_iff_integrable_abs_realSpectralPVM`,
  `LinearPMap.sinPropagator_mem_domain_of_mem_formDomain`,
  `LinearPMap.continuous_apply_sinPropagator_of_mem_formDomain`,
  `LinearPMap.cosPropagator_mem_formDomain`, `LinearPMap.rpow_half_cosPropagator_apply`,
  `LinearPMap.continuous_rpow_half_cosPropagator`,
  `LinearPMap.hasDerivAt_sinPropagator_apply`,
  `LinearPMap.hasDerivAt_cosPropagator_of_mem_formDomain`,
  `LinearPMap.integrableOn_exp_neg_sqrt_mul_apply_sinPropagator`,
  `LinearPMap.integral_exp_neg_sqrt_mul_apply_sinPropagator`.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal Interval

namespace LinearPMap

section Goldstein

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma real_cosh_le_exp_nonneg' {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)]

private lemma spectralPVM_shiftedNeg {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (c : ℝ)
    (hB : IsSelfAdjoint ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H)))) :
    ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).spectralPVM hB =
      (A.realSpectralPVM hA).map (fun r : ℝ ↦ c - r)
        (continuous_const.sub continuous_id).measurable := by
  have hneg := isSelfAdjoint_neg hA
  rw [spectralPVM_addBounded_real_one hneg c hB, spectralPVM_eq_realSpectralPVM hneg]
  have hsm : ((-A) : H →ₗ.[ℂ] H) = (((-1 : ℝ) : ℂ) • A) :=
    LinearPMap.ext rfl fun _ _ _ ↦ by
      rw [LinearPMap.smul_apply, LinearPMap.neg_apply, Complex.ofReal_neg, Complex.ofReal_one,
        neg_one_smul]
  have hneg_pvm : (-A).realSpectralPVM hneg =
      (A.realSpectralPVM hA).map (fun r : ℝ ↦ (-1 : ℝ) * r)
        (continuous_const.mul continuous_id).measurable :=
    (show ∀ (B : H →ₗ.[ℂ] H) (_ : B = (((-1 : ℝ) : ℂ) • A)) (hB' : IsSelfAdjoint B),
        B.realSpectralPVM hB' = _ by
      rintro _ rfl hB'; exact realSpectralPVM_real_smul hA (by norm_num : (-1 : ℝ) ≠ 0))
      (-A) hsm hneg
  rw [hneg_pvm, ProjValMeasure.map_map]
  refine ProjValMeasure.ext fun E hE ↦ ?_
  rw [ProjValMeasure.map_proj, ProjValMeasure.map_proj]
  exact (A.realSpectralPVM hA).proj_congr (by ext r; simp [Function.comp_apply, sub_eq_add_neg,
    add_comm]) _ _

/-- **Spectral characterization of the form domain** `dom((-A + c I)^{1/2})` for `c > max μ 0`:
`v₀ ∈ dom((-A + c I)^{1/2})` if and only if `r ↦ |r|` is integrable against
`(A.realSpectralPVM hA).diag v₀`. -/
theorem mem_formDomain_iff_integrable_abs_realSpectralPVM {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ c : ℝ} (hμ : A.HasUpperBound μ) (hc : max μ 0 < c)
    (hB : IsSelfAdjoint ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))))
    (hB_nn : ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).IsNonnegative) (v₀ : H) :
    v₀ ∈ (((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn (1 / 2)).domain ↔
      Integrable (fun r : ℝ ↦ |r|) ((A.realSpectralPVM hA).diag v₀) := by
  let P := A.realSpectralPVM hA
  rw [mem_rpow_domain_iff, spectralPVM_shiftedNeg hA c hB, ProjValMeasure.map_diag]
  have hmeas : Measurable (fun s : ℝ ↦ ((max s 0) ^ (1 / 2 : ℝ)) ^ 2) :=
    (measurable_max_zero_rpow (1 / 2)).pow_const 2
  have h_sub_meas : Measurable (fun r : ℝ ↦ c - r) := measurable_const.sub measurable_id
  rw [integrable_map_measure hmeas.aestronglyMeasurable h_sub_meas.aemeasurable]
  have hae : ((fun s : ℝ ↦ ((max s 0) ^ (1 / 2 : ℝ)) ^ 2) ∘ fun r : ℝ ↦ c - r) =ᵐ[P.diag v₀]
      fun r : ℝ ↦ c - r := by
    filter_upwards [P.ae_diag_of_ae v₀ (hA.realSpectralPVM_ae_le_of_hasUpperBound hμ)] with r hr
    dsimp only [Function.comp_apply]
    have hpos : 0 ≤ c - r := by linarith [(le_max_left μ 0).trans_lt hc]
    rw [max_eq_left hpos, ← Real.sqrt_eq_rpow, Real.sq_sqrt hpos]
  rw [integrable_congr hae]
  have hc0 : 0 < c := (le_max_right μ 0).trans_lt hc
  constructor
  · intro hint
    refine (hint.add (integrable_const (max μ 0))).mono'
      continuous_abs.measurable.aestronglyMeasurable ?_
    filter_upwards [P.ae_diag_of_ae v₀ (hA.realSpectralPVM_ae_le_of_hasUpperBound hμ)] with r hr
    rw [Real.norm_eq_abs, abs_abs, Pi.add_apply]
    rcases le_or_gt r 0 with hr0 | hr0
    · rw [abs_of_nonpos hr0]; linarith [le_max_right μ 0]
    · rw [abs_of_pos hr0]; linarith [hr.trans (le_max_left μ 0), (le_max_left μ 0).trans_lt hc]
  · intro hint
    refine ((integrable_const c).add hint).mono'
      (continuous_const.sub continuous_id).measurable.aestronglyMeasurable ?_
    filter_upwards with r
    rw [Real.norm_eq_abs, Pi.add_apply]
    exact (abs_sub c r).trans (by rw [abs_of_pos hc0])

private def symCosDerivVal (μ c t r : ℝ) : ℝ :=
  if μ < r then 0 else r * (sinSymbol μ t r).re / Real.sqrt (c - r)

private lemma abs_symCosDerivVal_le {μ c : ℝ} (hc : max μ 0 < c) (t r : ℝ) :
    |symCosDerivVal μ c t r| ≤
      (1 + max μ 0 * |t| / Real.sqrt (c - max μ 0)) * Real.cosh (|t| * Real.sqrt (max μ 0)) := by
  let d : ℝ := c - max μ 0
  have hd : 0 < d := sub_pos.mpr hc
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  simp only [symCosDerivVal]
  split_ifs with h1
  · rw [abs_zero]; exact mul_nonneg (by positivity) (Real.cosh_pos _).le
  · push Not at h1
    rcases lt_trichotomy r 0 with hr0 | rfl | hr0
    · have hc0 : 0 < c := (le_max_right μ 0).trans_lt hc
      have hsq_r : 0 < Real.sqrt (-r) := Real.sqrt_pos.mpr (neg_pos.mpr hr0)
      have hsq_cr : Real.sqrt (-r) ≤ Real.sqrt (c - r) := Real.sqrt_le_sqrt (by linarith)
      have hsq_cr_pos : 0 < Real.sqrt (c - r) := hsq_r.trans_le hsq_cr
      have hval : r * (sinSymbol μ t r).re = -(Real.sqrt (-r) * Real.sin (t * Real.sqrt (-r))) := by
        rw [sinSymbol_apply_neg hr0 h1, Complex.ofReal_re, mul_div_assoc',
          div_eq_iff hsq_r.ne', neg_mul, mul_assoc (Real.sqrt (-r)),
          mul_comm (Real.sin (t * Real.sqrt (-r))) (Real.sqrt (-r)),
          ← mul_assoc (Real.sqrt (-r)), Real.mul_self_sqrt (neg_pos.mpr hr0).le]
        ring
      rw [abs_div, hval, abs_neg, abs_mul, abs_of_pos hsq_cr_pos, abs_of_pos hsq_r]
      have h1' : Real.sqrt (-r) * |Real.sin (t * Real.sqrt (-r))| / Real.sqrt (c - r) ≤ 1 := by
        rw [div_le_one hsq_cr_pos]
        exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hsq_r.le).trans
          (by rw [mul_one]; exact hsq_cr)
      have hpos1 : (1 : ℝ) ≤ 1 + max μ 0 * |t| / Real.sqrt d :=
        le_add_of_nonneg_right (div_nonneg (mul_nonneg (le_max_right μ 0) (abs_nonneg t)) hsd.le)
      have h2' : (1 : ℝ) ≤ (1 + max μ 0 * |t| / Real.sqrt d) *
          Real.cosh (|t| * Real.sqrt (max μ 0)) :=
        le_trans (by linarith)
          (mul_le_mul hpos1 (Real.one_le_cosh _) zero_le_one (by linarith))
      exact h1'.trans h2'
    · simp only [zero_mul, zero_div, abs_zero]
      exact mul_nonneg (by positivity) (Real.cosh_pos _).le
    · have hcr : d ≤ c - r := by linarith [h1.trans (le_max_left μ 0)]
      have hsq_cr : Real.sqrt d ≤ Real.sqrt (c - r) := Real.sqrt_le_sqrt hcr
      have hsq_cr_pos : 0 < Real.sqrt (c - r) := hsd.trans_le hsq_cr
      rw [abs_div, abs_mul, abs_of_pos hr0, abs_of_pos hsq_cr_pos]
      have hsin : |(sinSymbol μ t r).re| ≤ |t| * Real.cosh (|t| * Real.sqrt (max μ 0)) :=
        (Complex.abs_re_le_norm _).trans (norm_sinSymbol_apply_le μ t r)
      calc r * |(sinSymbol μ t r).re| / Real.sqrt (c - r)
          ≤ max μ 0 * (|t| * Real.cosh (|t| * Real.sqrt (max μ 0))) / Real.sqrt d := by
            gcongr
            · exact h1.trans (le_max_left μ 0)
        _ = (max μ 0 * |t| / Real.sqrt d) * Real.cosh (|t| * Real.sqrt (max μ 0)) := by ring
        _ ≤ (1 + max μ 0 * |t| / Real.sqrt d) * Real.cosh (|t| * Real.sqrt (max μ 0)) := by
            gcongr; linarith

private def symCosDeriv (μ c t : ℝ) (hc : max μ 0 < c) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r : ℝ ↦ ((symCosDerivVal μ c t r : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (Measurable.ite measurableSet_Ioi measurable_const
        ((measurable_id.mul (Complex.continuous_re.measurable.comp (sinSymbol μ t).measurable)).div
          (measurable_const.sub measurable_id).sqrt)))
    ⟨(1 + max μ 0 * |t| / Real.sqrt (c - max μ 0)) * Real.cosh (|t| * Real.sqrt (max μ 0)),
      mul_nonneg (by positivity) (Real.cosh_pos _).le, fun r ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_symCosDerivVal_le hc t r⟩

private lemma symCosDeriv_apply {μ c t : ℝ} (hc : max μ 0 < c) (r : ℝ) :
    symCosDeriv μ c t hc r = ((symCosDerivVal μ c t r : ℝ) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply ..

private lemma symCosDeriv_continuous_time (μ c r : ℝ) :
    Continuous (fun t ↦ symCosDerivVal μ c t r) := by
  unfold symCosDerivVal
  split_ifs
  · exact continuous_const
  · exact (continuous_const.mul
      (Complex.continuous_re.comp (continuous_sinSymbol_time μ r))).div_const _

private lemma continuous_symCosDeriv_integral {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ c : ℝ} (hc : max μ 0 < c) (x : H) :
    Continuous (fun t ↦ (A.realSpectralPVM hA).integral (symCosDeriv μ c t hc) x) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  have hM : ∀ᶠ t in 𝓝 t₀, ∀ᶠ r in (A.realSpectralPVM hA).ae,
      ‖symCosDeriv μ c t hc r‖ ≤
        (1 + max μ 0 * (|t₀| + 1) / Real.sqrt (c - max μ 0)) *
          Real.cosh ((|t₀| + 1) * Real.sqrt (max μ 0)) := by
    filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    refine Eventually.of_forall fun r ↦ ?_
    rw [symCosDeriv_apply, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_symCosDerivVal_le hc t r).trans ?_
    have htabs : |t| ≤ |t₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [abs_sub_abs_le_abs_sub t t₀]
    refine mul_le_mul (by gcongr) (Real.cosh_le_cosh.mpr ?_) (Real.cosh_pos _).le (by positivity)
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)),
      abs_of_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right htabs (Real.sqrt_nonneg _)
  have hlim : ∀ᶠ r in (A.realSpectralPVM hA).ae,
      Tendsto (fun t ↦ symCosDeriv μ c t hc r) (𝓝 t₀) (𝓝 (symCosDeriv μ c t₀ hc r)) :=
    Eventually.of_forall fun r ↦ by
      have heq : (fun t ↦ symCosDeriv μ c t hc r) =
          fun t ↦ ((symCosDerivVal μ c t r : ℝ) : ℂ) :=
        funext fun t ↦ symCosDeriv_apply hc r
      rw [heq, symCosDeriv_apply]
      exact (Complex.continuous_ofReal.comp
        (symCosDeriv_continuous_time μ c r)).continuousAt.tendsto
  exact (A.realSpectralPVM hA).tendsto_integral_apply_filter_of_dominated_convergence hM hlim x

/-- **Goldstein domain membership**: for `c > max μ 0` and `v₀ ∈ dom((-A + c I)^{1/2})`,
`Sin_A(t) v₀ ∈ A.domain` for every `t : ℝ`. -/
theorem sinPropagator_mem_domain_of_mem_formDomain {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ c : ℝ} (hμ : A.HasUpperBound μ) (hc : max μ 0 < c)
    (hB : IsSelfAdjoint ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))))
    (hB_nn : ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).IsNonnegative)
    {v₀ : H} (hv₀ : v₀ ∈ (((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn
      (1 / 2)).domain) (t : ℝ) :
    sinPropagator A hA hμ t v₀ ∈ A.domain := by
  let P := A.realSpectralPVM hA
  have habs := (mem_formDomain_iff_integrable_abs_realSpectralPVM (hA := hA) hμ hc hB hB_nn v₀).mp
    hv₀
  rw [mem_domain_iff_integrable_sq_realSpectralPVM hA, sinPropagator_def, P.diag_integral_apply]
  let M_pos : ℝ := (max μ 0 * (|t| * Real.cosh (|t| * Real.sqrt (max μ 0)))) ^ 2 + 1
  have h_prod : Integrable (fun r : ℝ ↦ r ^ 2 * ‖sinSymbol μ t r‖ ^ 2) (P.diag v₀) := by
    refine ((habs.add (integrable_const M_pos))).mono'
      ((measurable_id.pow_const 2).mul
        ((sinSymbol μ t).measurable.norm.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [P.ae_diag_of_ae v₀ (hA.realSpectralPVM_ae_le_of_hasUpperBound hμ)] with r hr
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), Pi.add_apply]
    rcases le_or_gt r 0 with hr0 | hr0
    · rw [sinSymbol_apply_nonpos hr0 hr, Complex.norm_real, Real.norm_eq_abs]
      rcases eq_or_lt_of_le hr0 with rfl | hr_neg
      · have hM_nn : 0 ≤ M_pos := by positivity
        simp [hM_nn]
      · have hsq_pos : 0 < Real.sqrt (-r) := Real.sqrt_pos.mpr (neg_pos.mpr hr_neg)
        have hsin : |r * (t * Real.sinc (t * Real.sqrt (-r)))| ≤ Real.sqrt (-r) := by
          by_cases ht : t = 0
          · simp [ht]
          · rw [Real.sinc_of_ne_zero (mul_ne_zero ht hsq_pos.ne')]
            calc |r * (t * (Real.sin (t * Real.sqrt (-r)) / (t * Real.sqrt (-r))))|
                = Real.sqrt (-r) * |Real.sin (t * Real.sqrt (-r))| := by
                  have h_cancel : r * (t * (Real.sin (t * Real.sqrt (-r)) /
                      (t * Real.sqrt (-r)))) =
                      -(Real.sqrt (-r) * Real.sin (t * Real.sqrt (-r))) := by
                    have hdiv : r * (t * (Real.sin (t * Real.sqrt (-r)) / (t * Real.sqrt (-r)))) =
                        r * Real.sin (t * Real.sqrt (-r)) / Real.sqrt (-r) := by
                      field_simp [ht, hsq_pos.ne']
                    rw [hdiv, div_eq_iff hsq_pos.ne', neg_mul, mul_assoc (Real.sqrt (-r)),
                      mul_comm (Real.sin (t * Real.sqrt (-r))), ← mul_assoc (Real.sqrt (-r)),
                      Real.mul_self_sqrt (neg_pos.mpr hr_neg).le]
                    ring
                  rw [h_cancel, abs_neg, abs_mul, abs_of_pos hsq_pos]
              _ ≤ Real.sqrt (-r) * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hsq_pos.le
              _ = Real.sqrt (-r) := mul_one _
        calc r ^ 2 * |t * Real.sinc (t * Real.sqrt (-r))| ^ 2
            = |r * (t * Real.sinc (t * Real.sqrt (-r)))| ^ 2 := by
                rw [← sq_abs r, ← mul_pow, ← abs_mul]
          _ ≤ (Real.sqrt (-r)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsin 2
          _ = -r := Real.sq_sqrt (neg_pos.mpr hr_neg).le
          _ = |r| := (abs_of_neg hr_neg).symm
          _ ≤ |r| + M_pos := le_add_of_nonneg_right (by positivity)
    · have hr_le : r ≤ max μ 0 := hr.trans (le_max_left μ 0)
      have hsin : |r * ‖sinSymbol μ t r‖| ≤
          max μ 0 * (|t| * Real.cosh (|t| * Real.sqrt (max μ 0))) := by
        rw [abs_mul, abs_of_pos hr0, abs_of_nonneg (norm_nonneg _)]
        exact mul_le_mul hr_le (norm_sinSymbol_apply_le μ t r) (norm_nonneg _) (le_max_right μ 0)
      calc r ^ 2 * ‖sinSymbol μ t r‖ ^ 2
          = |r * ‖sinSymbol μ t r‖| ^ 2 := by rw [← mul_pow, ← sq_abs]
        _ ≤ (max μ 0 * (|t| * Real.cosh (|t| * Real.sqrt (max μ 0)))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hsin 2
        _ ≤ M_pos := by dsimp only [M_pos]; linarith
        _ ≤ |r| + M_pos := le_add_of_nonneg_left (abs_nonneg _)
  refine ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul₀
    (by fun_prop) (g := fun r : ℝ ↦ ‖r ^ 2‖ₑ)
    (show AEMeasurable (fun r : ℝ ↦ ‖r ^ 2‖ₑ) (P.diag v₀) by fun_prop)]
  have hEq : ((fun r : ℝ ↦ ENNReal.ofReal (‖sinSymbol μ t r‖ ^ 2)) * fun r : ℝ ↦ ‖r ^ 2‖ₑ) =
      fun r : ℝ ↦ ‖r ^ 2 * ‖sinSymbol μ t r‖ ^ 2‖ₑ := by
    ext r; simp only [Pi.mul_apply, eNorm_mul, Real.eNorm_eq_ofReal (sq_nonneg _), mul_comm]
  rw [hEq]; exact h_prod.hasFiniteIntegral

private lemma apply_sinPropagator_eq_symCosDeriv {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ c : ℝ} (hμ : A.HasUpperBound μ) (hc : max μ 0 < c)
    (hB : IsSelfAdjoint ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))))
    (hB_nn : ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).IsNonnegative)
    {v₀ : H} (hv₀ : v₀ ∈ (((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn
      (1 / 2)).domain) (t : ℝ) :
    A ⟨sinPropagator A hA hμ t v₀,
      sinPropagator_mem_domain_of_mem_formDomain hμ hc hB hB_nn hv₀ t⟩ =
      (A.realSpectralPVM hA).integral (symCosDeriv μ c t hc)
        (((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn (1 / 2) ⟨v₀, hv₀⟩) := by
  let P := A.realSpectralPVM hA
  let B := (-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))
  let B_half := B.rpow hB hB_nn (1 / 2)
  have h_negI : (-Complex.I).im ≠ 0 := by simp
  let rNegI := TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) h_negI
  have hRes : A.resolvent (-Complex.I) = P.integral rNegI :=
    resolvent_eq_integral_realSpectralPVM hA h_negI
  have hdom := sinPropagator_mem_domain_of_mem_formDomain (hA := hA) hμ hc hB hB_nn hv₀ t
  let M_b : ℝ := |t| * Real.cosh (|t| * Real.sqrt (max μ 0))
  have hbd_prod : ∀ r : ℝ,
      ‖if μ < r then (0 : ℂ) else rNegI r * (r : ℂ) * sinSymbol μ t r‖ ≤ M_b := by
    intro r
    split_ifs with hr
    · rw [norm_zero]; positivity
    · push Not at hr
      rw [norm_mul]
      have hrN : ‖rNegI r * (r : ℂ)‖ ≤ 1 := by
        dsimp only [rNegI]
        rw [TauCeti.ProjValMeasure.resolventSymbol_apply (-Complex.I) h_negI r, norm_mul,
          norm_inv, Complex.norm_real, Real.norm_eq_abs]
        have hpos : 0 < ‖-Complex.I - (r : ℂ)‖ :=
          norm_pos_iff.mpr fun h0 ↦ by simpa using congrArg Complex.im h0
        rw [← div_eq_inv_mul, div_le_one hpos]
        exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by
          rw [sq_abs, Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith)
      exact (mul_le_mul hrN (norm_sinSymbol_apply_le μ t r) (norm_nonneg _) zero_le_one).trans
        (by rw [one_mul])
  let prodSym : BoundedBorelFunction ℝ := BoundedBorelFunction.ofFunction
    (fun r : ℝ ↦ if μ < r then (0 : ℂ) else rNegI r * (r : ℂ) * sinSymbol μ t r)
    (measurable_const.ite measurableSet_Ioi
      ((rNegI.measurable.mul Complex.continuous_ofReal.measurable).mul (sinSymbol μ t).measurable))
    ⟨M_b, by positivity, hbd_prod⟩
  have hLHS : A.resolvent (-Complex.I) (A ⟨sinPropagator A hA hμ t v₀, hdom⟩) =
      P.integral prodSym v₀ := by
    have h1 := A.resolvent_smul_sub_apply hA.neg_I_mem_resolventSet
      ⟨sinPropagator A hA hμ t v₀, hdom⟩
    rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul] at h1
    have h2 : A.resolvent (-Complex.I) (A ⟨sinPropagator A hA hμ t v₀, hdom⟩) =
        (-Complex.I) • A.resolvent (-Complex.I) (sinPropagator A hA hμ t v₀) -
          sinPropagator A hA hμ t v₀ := by linear_combination (norm := module) -h1
    have h3 : (-Complex.I) • A.resolvent (-Complex.I) (sinPropagator A hA hμ t v₀) -
        sinPropagator A hA hμ t v₀ =
        P.integral ((-Complex.I) • (rNegI * sinSymbol μ t) - sinSymbol μ t) v₀ := by
      rw [_root_.map_sub, _root_.map_smul, map_mul, _root_.sub_apply, _root_.smul_apply,
        mul_apply_eq_comp, ← hRes, ← sinPropagator_def]
    rw [h2, h3]
    refine congrArg (fun T : H →L[ℂ] H ↦ T v₀) (P.integral_congr_ae ?_)
    filter_upwards [hA.realSpectralPVM_ae_le_of_hasUpperBound hμ] with r hr
    dsimp only [rNegI]
    simp only [prodSym, BoundedBorelFunction.ofFunction_apply, not_lt.mpr hr, ↓reduceIte,
      BoundedBorelFunction.sub_apply, BoundedBorelFunction.smul_apply,
      BoundedBorelFunction.mul_apply]
    rw [TauCeti.ProjValMeasure.resolventSymbol_apply (-Complex.I) h_negI r]
    have hne : -Complex.I - (r : ℂ) ≠ 0 := fun h0 ↦ by simpa using congrArg Complex.im h0
    field_simp [hne]; ring
  have hRHS : A.resolvent (-Complex.I) (P.integral (symCosDeriv μ c t hc) (B_half ⟨v₀, hv₀⟩)) =
      P.integral prodSym v₀ := by
    let cutB (n : ℕ) : BoundedBorelFunction ℝ := BoundedBorelFunction.compStarAlgHom'
      (fun r : ℝ ↦ c - r) (continuous_const.sub continuous_id).measurable
      (borelCutSymbol (fun s : ℝ ↦ (max s 0) ^ (1 / 2 : ℝ)) (measurable_max_zero_rpow (1 / 2)) n)
    have hlim_B : Tendsto (fun n : ℕ ↦ P.integral (cutB n) v₀) atTop
        (𝓝 (B_half ⟨v₀, hv₀⟩)) := by
      have h := tendsto_rpow_apply hB hB_nn (1 / 2) ⟨v₀, hv₀⟩
      simpa only [cutB, spectralPVM_shiftedNeg hA c hB, ProjValMeasure.integral_map] using h
    have hlim_op :=
      ((A.resolvent (-Complex.I) ∘L P.integral (symCosDeriv μ c t hc)).continuous.tendsto
        (B_half ⟨v₀, hv₀⟩)).comp hlim_B
    have hlim_P : Tendsto (fun n : ℕ ↦ P.integral (rNegI * symCosDeriv μ c t hc * cutB n) v₀)
        atTop (𝓝 (P.integral prodSym v₀)) := by
      refine P.tendsto_integral_apply_filter_of_dominated_convergence (M := M_b) ?_ ?_ v₀
      · refine Eventually.of_forall fun n ↦ ?_
        filter_upwards [hA.realSpectralPVM_ae_le_of_hasUpperBound hμ] with r hr
        have hcr : 0 ≤ c - r := by linarith [(le_max_left μ 0).trans_lt hc]
        have hcr_pos : 0 < Real.sqrt (c - r) :=
          Real.sqrt_pos.mpr (by linarith [(le_max_left μ 0).trans_lt hc])
        simp only [BoundedBorelFunction.mul_apply, symCosDeriv_apply, symCosDerivVal,
          not_lt.mpr hr, ↓reduceIte, cutB, BoundedBorelFunction.compStarAlgHom'_apply,
          borelCutSymbol_apply, max_eq_left hcr, ← Real.sqrt_eq_rpow]
        split_ifs
        · have heq : rNegI r * ((r * (sinSymbol μ t r).re / Real.sqrt (c - r) : ℝ) : ℂ) *
              (Real.sqrt (c - r) : ℂ) = rNegI r * (r : ℂ) * sinSymbol μ t r := by
            conv_rhs => rw [sinSymbol_eq_re μ t r]
            rw [Complex.ofReal_div, Complex.ofReal_mul]; field_simp [hcr_pos.ne']
          rw [heq]
          simpa only [prodSym, BoundedBorelFunction.ofFunction_apply, not_lt.mpr hr, ↓reduceIte]
            using hbd_prod r
        · rw [mul_zero, norm_zero]; positivity
      · filter_upwards [hA.realSpectralPVM_ae_le_of_hasUpperBound hμ] with r hr
        have hcr : 0 ≤ c - r := by linarith [(le_max_left μ 0).trans_lt hc]
        have hcr_pos : 0 < Real.sqrt (c - r) :=
          Real.sqrt_pos.mpr (by linarith [(le_max_left μ 0).trans_lt hc])
        obtain ⟨N, hN⟩ := exists_nat_ge |Real.sqrt (c - r)|
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hle : |Real.sqrt (c - r)| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
        simp only [BoundedBorelFunction.mul_apply, symCosDeriv_apply, symCosDerivVal,
          not_lt.mpr hr, ↓reduceIte, cutB, BoundedBorelFunction.compStarAlgHom'_apply,
          borelCutSymbol_apply, max_eq_left hcr, ← Real.sqrt_eq_rpow, hle, ↓reduceIte,
          prodSym, BoundedBorelFunction.ofFunction_apply]
        conv_rhs => rw [sinSymbol_eq_re μ t r]
        rw [Complex.ofReal_div, Complex.ofReal_mul]; field_simp [hcr_pos.ne']
    exact tendsto_nhds_unique (hlim_op.congr fun n ↦ by
      dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
      rw [hRes, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]) hlim_P
  have hinj : Function.Injective (A.resolvent (-Complex.I)) := by
    intro y₁ y₂ hy
    have h0 : A.resolvent (-Complex.I) (y₁ - y₂) = 0 := by
      rw [ContinuousLinearMap.map_sub, hy, sub_self]
    have hs := A.smul_sub_apply_resolvent hA.neg_I_mem_resolventSet (y₁ - y₂)
    have hdom0 : (⟨A.resolvent (-Complex.I) (y₁ - y₂),
        resolvent_mem_domain hA.neg_I_mem_resolventSet (y₁ - y₂)⟩ : A.domain) = 0 :=
      Subtype.ext h0
    rw [hdom0, LinearPMap.map_zero, h0, smul_zero, sub_zero] at hs
    exact sub_eq_zero.mp hs.symm
  exact hinj (hLHS.trans hRHS.symm)

/-- Continuity of `t ↦ A (Sin_A(t) v₀)` in `H` for `v₀ ∈ dom((-A + c I)^{1/2})`. -/
theorem continuous_apply_sinPropagator_of_mem_formDomain {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ c : ℝ} (hμ : A.HasUpperBound μ) (hc : max μ 0 < c)
    (hB : IsSelfAdjoint ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))))
    (hB_nn : ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).IsNonnegative)
    {v₀ : H} (hv₀ : v₀ ∈ (((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn
      (1 / 2)).domain) :
    Continuous (fun t : ℝ ↦ A ⟨sinPropagator A hA hμ t v₀,
      sinPropagator_mem_domain_of_mem_formDomain hμ hc hB hB_nn hv₀ t⟩) := by
  have heq : (fun t : ℝ ↦ A ⟨sinPropagator A hA hμ t v₀,
      sinPropagator_mem_domain_of_mem_formDomain hμ hc hB hB_nn hv₀ t⟩) =
      fun t : ℝ ↦ (A.realSpectralPVM hA).integral (symCosDeriv μ c t hc)
        (((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn (1 / 2) ⟨v₀, hv₀⟩) :=
    funext (apply_sinPropagator_eq_symCosDeriv hμ hc hB hB_nn hv₀)
  rw [heq]; exact continuous_symCosDeriv_integral hc _

private lemma integral_mem_formDomain {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ c : ℝ} (hμ : A.HasUpperBound μ) (hc : max μ 0 < c)
    (hB : IsSelfAdjoint ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))))
    (hB_nn : ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).IsNonnegative)
    (f : BoundedBorelFunction ℝ)
    {v₀ : H} (hv₀ : v₀ ∈ (((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn
      (1 / 2)).domain) :
    (A.realSpectralPVM hA).integral f v₀ ∈
      (((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn (1 / 2)).domain := by
  let P := A.realSpectralPVM hA
  rw [mem_formDomain_iff_integrable_abs_realSpectralPVM (hA := hA) hμ hc hB hB_nn] at hv₀ ⊢
  rw [P.diag_integral_apply]
  have hint : Integrable (fun r : ℝ ↦ |r| * ‖f r‖ ^ 2) (P.diag v₀) := by
    refine (hv₀.const_mul (‖f‖ ^ 2)).mono'
      (continuous_abs.measurable.mul (f.measurable.norm.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards with r
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm r) 2)
      (abs_nonneg _)
  refine ⟨continuous_abs.measurable.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul₀
    (by fun_prop) continuous_abs.measurable.eNorm.aemeasurable]
  have hEq : ((fun r : ℝ ↦ ENNReal.ofReal (‖f r‖ ^ 2)) * fun r : ℝ ↦ ‖|r|‖ₑ) =
      fun r : ℝ ↦ ‖|r| * ‖f r‖ ^ 2‖ₑ := by
    ext r; simp only [Pi.mul_apply, eNorm_mul, Real.eNorm_eq_ofReal (abs_nonneg _),
      Real.eNorm_eq_ofReal (sq_nonneg _), mul_comm]
  rw [hEq]; exact hint.hasFiniteIntegral

private lemma rpow_half_integral_apply {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ c : ℝ} (hμ : A.HasUpperBound μ) (hc : max μ 0 < c)
    (hB : IsSelfAdjoint ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))))
    (hB_nn : ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).IsNonnegative)
    (f : BoundedBorelFunction ℝ)
    {v₀ : H} (hv₀ : v₀ ∈ (((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn
      (1 / 2)).domain) :
    let B := (-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))
    let B_half := B.rpow hB hB_nn (1 / 2)
    B_half ⟨(A.realSpectralPVM hA).integral f v₀,
      integral_mem_formDomain hμ hc hB hB_nn f hv₀⟩ =
      (A.realSpectralPVM hA).integral f (B_half ⟨v₀, hv₀⟩) := by
  intro B B_half
  let P := A.realSpectralPVM hA
  let w : H := P.integral f v₀
  have hw := integral_mem_formDomain (hA := hA) hμ hc hB hB_nn f hv₀
  let cutB (n : ℕ) : BoundedBorelFunction ℝ := BoundedBorelFunction.compStarAlgHom'
    (fun r : ℝ ↦ c - r) (continuous_const.sub continuous_id).measurable
    (borelCutSymbol (fun s : ℝ ↦ (max s 0) ^ (1 / 2 : ℝ)) (measurable_max_zero_rpow (1 / 2)) n)
  have h1 : Tendsto (fun n : ℕ ↦ P.integral (cutB n) w) atTop (𝓝 (B_half ⟨w, hw⟩)) := by
    have h := tendsto_rpow_apply hB hB_nn (1 / 2) ⟨w, hw⟩
    simpa only [cutB, spectralPVM_shiftedNeg hA c hB, ProjValMeasure.integral_map] using h
  have h2 : Tendsto (fun n : ℕ ↦ P.integral (cutB n) (P.integral f v₀)) atTop
      (𝓝 (P.integral f (B_half ⟨v₀, hv₀⟩))) := by
    have h := tendsto_rpow_apply hB hB_nn (1 / 2) ⟨v₀, hv₀⟩
    have h' : Tendsto (fun n : ℕ ↦ P.integral (cutB n) v₀) atTop (𝓝 (B_half ⟨v₀, hv₀⟩)) := by
      simpa only [cutB, spectralPVM_shiftedNeg hA c hB, ProjValMeasure.integral_map] using h
    refine ((P.integral f).continuous.tendsto (B_half ⟨v₀, hv₀⟩)).comp h' |>.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm f]
  exact tendsto_nhds_unique h1 h2

/-- Form-domain preservation for `Cos_A(t)`: if `v₀ ∈ dom((-A + c I)^{1/2})`, then
`Cos_A(t) v₀ ∈ dom((-A + c I)^{1/2})`. -/
theorem cosPropagator_mem_formDomain {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ c : ℝ} (hμ : A.HasUpperBound μ) (hc : max μ 0 < c)
    (hB : IsSelfAdjoint ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))))
    (hB_nn : ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).IsNonnegative)
    {v₀ : H} (hv₀ : v₀ ∈ (((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn
      (1 / 2)).domain) (t : ℝ) :
    cosPropagator A hA hμ t v₀ ∈
      (((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn (1 / 2)).domain :=
  integral_mem_formDomain hμ hc hB hB_nn (cosSymbol μ t) hv₀

/-- Commutation of `(-A + c I)^{1/2}` with `Cos_A(t)`. -/
theorem rpow_half_cosPropagator_apply {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ c : ℝ} (hμ : A.HasUpperBound μ) (hc : max μ 0 < c)
    (hB : IsSelfAdjoint ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))))
    (hB_nn : ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).IsNonnegative)
    {v₀ : H} (hv₀ : v₀ ∈ (((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn
      (1 / 2)).domain) (t : ℝ) :
    ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn (1 / 2)
        ⟨cosPropagator A hA hμ t v₀, cosPropagator_mem_formDomain hμ hc hB hB_nn hv₀ t⟩ =
      cosPropagator A hA hμ t (((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn
        (1 / 2) ⟨v₀, hv₀⟩) :=
  rpow_half_integral_apply hμ hc hB hB_nn (cosSymbol μ t) hv₀

/-- Continuity of `t ↦ (-A + c I)^{1/2} (Cos_A(t) v₀)` in `H`. -/
theorem continuous_rpow_half_cosPropagator {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ c : ℝ} (hμ : A.HasUpperBound μ) (hc : max μ 0 < c)
    (hB : IsSelfAdjoint ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))))
    (hB_nn : ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).IsNonnegative)
    {v₀ : H} (hv₀ : v₀ ∈ (((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn
      (1 / 2)).domain) :
    Continuous (fun t : ℝ ↦ ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn (1 / 2)
      ⟨cosPropagator A hA hμ t v₀, cosPropagator_mem_formDomain hμ hc hB hB_nn hv₀ t⟩) := by
  have heq : (fun t : ℝ ↦ ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn (1 / 2)
      ⟨cosPropagator A hA hμ t v₀, cosPropagator_mem_formDomain hμ hc hB hB_nn hv₀ t⟩) =
      fun t : ℝ ↦ cosPropagator A hA hμ t
        (((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn (1 / 2) ⟨v₀, hv₀⟩) :=
    funext (rpow_half_cosPropagator_apply hμ hc hB hB_nn hv₀)
  rw [heq]; exact continuous_cosPropagator_apply hμ _

/-- **Goldstein first-derivative identity**: `t ↦ Sin_A(t) v₀` is `C¹(ℝ, H)` with derivative
`Cos_A(t) v₀` (and when `v₀ ∈ dom((-A + c I)^{1/2})`, `Cos_A(t) v₀` remains in the form domain
continuously by `cosPropagator_mem_formDomain` and `continuous_rpow_half_cosPropagator`). -/
theorem hasDerivAt_sinPropagator_apply {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ : ℝ} (hμ : A.HasUpperBound μ) (v₀ : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ sinPropagator A hA hμ s v₀) (cosPropagator A hA hμ t v₀) t := by
  have heq : (fun s : ℝ ↦ sinPropagator A hA hμ s v₀) =
      fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, cosPropagator A hA hμ r v₀ :=
    funext fun s ↦ sinPropagator_apply_eq_integral_cosPropagator hμ s v₀
  rw [heq]
  have hc_cos := continuous_cosPropagator_apply (hA := hA) hμ v₀
  exact (intervalIntegral.integral_hasStrictDerivAt_right (hc_cos.intervalIntegrable 0 t)
    (hc_cos.stronglyMeasurableAtFilter _ _) hc_cos.continuousAt).hasDerivAt

private def cosSubOneDivSqrt (μ c t : ℝ) (hc : max μ 0 < c) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun r : ℝ ↦ if μ < r then (0 : ℂ)
      else ((((cosSymbol μ t r).re - 1) / Real.sqrt (c - r) : ℝ) : ℂ))
    (measurable_const.ite measurableSet_Ioi (Complex.continuous_ofReal.measurable.comp
      (((Complex.continuous_re.measurable.comp (cosSymbol μ t).measurable).sub
        measurable_const).div (measurable_const.sub measurable_id).sqrt)))
    ⟨(Real.cosh (|t| * Real.sqrt (max μ 0)) + 1) / Real.sqrt (c - max μ 0), by positivity,
      fun r ↦ by
        split_ifs with hr
        · rw [norm_zero]; positivity
        · push Not at hr
          have hd : 0 < c - max μ 0 := sub_pos.mpr hc
          have hsd : 0 < Real.sqrt (c - max μ 0) := Real.sqrt_pos.mpr hd
          have hsq : Real.sqrt (c - max μ 0) ≤ Real.sqrt (c - r) :=
            Real.sqrt_le_sqrt (by linarith [hr.trans (le_max_left μ 0)])
          have hsq_pos : 0 < Real.sqrt (c - r) := hsd.trans_le hsq
          rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hsq_pos]
          have hnum : |(cosSymbol μ t r).re - 1| ≤ Real.cosh (|t| * Real.sqrt (max μ 0)) + 1 :=
            (abs_sub _ _).trans (add_le_add
              ((Complex.abs_re_le_norm _).trans (norm_cosSymbol_apply_le μ t r)) (by norm_num))
          exact div_le_div₀ (by positivity) hnum hsd hsq⟩

private lemma cosSubOneDivSqrt_apply {μ c t : ℝ} (hc : max μ 0 < c) (r : ℝ) :
    cosSubOneDivSqrt μ c t hc r = if μ < r then (0 : ℂ)
      else ((((cosSymbol μ t r).re - 1) / Real.sqrt (c - r) : ℝ) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply ..

private lemma integral_symCosDeriv_eq {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ c : ℝ} (hμ : A.HasUpperBound μ) (hc : max μ 0 < c) (t : ℝ) (x : H) :
    ∫ s in (0 : ℝ)..t, (A.realSpectralPVM hA).integral (symCosDeriv μ c s hc) x =
      (A.realSpectralPVM hA).integral (cosSubOneDivSqrt μ c t hc) x := by
  have hnonneg (u : ℝ) (hu : 0 ≤ u) (z : H) :
      ∫ s in (0 : ℝ)..u, (A.realSpectralPVM hA).integral (symCosDeriv μ c s hc) z =
        (A.realSpectralPVM hA).integral (cosSubOneDivSqrt μ c u hc) z := by
    let P := A.realSpectralPVM hA
    let M : ℝ := (1 + max μ 0 * u / Real.sqrt (c - max μ 0)) *
      Real.cosh (u * Real.sqrt (max μ 0))
    have hbd_s (s : ℝ) (hs : s ∈ Set.Ioc 0 u) (r : ℝ) :
        ‖symCosDeriv μ c s hc r‖ ≤ M := by
      rw [symCosDeriv_apply, Complex.norm_real, Real.norm_eq_abs]
      refine (abs_symCosDerivVal_le hc s r).trans ?_
      rw [abs_of_pos hs.1]
      refine mul_le_mul (by gcongr; exact hs.2) (Real.cosh_le_cosh.mpr ?_)
        (Real.cosh_pos _).le (by positivity)
      rw [abs_of_nonneg (mul_nonneg hs.1.le (Real.sqrt_nonneg _)),
        abs_of_nonneg (mul_nonneg hu (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_right hs.2 (Real.sqrt_nonneg _)
    refine clm_eq_of_intervalIntegral_diag_eq hu
      (fun s ↦ P.integral (symCosDeriv μ c s hc))
      (continuous_symCosDeriv_integral hc)
      (M := M) (fun s hs ↦ P.norm_integral_le (by dsimp only [M]; positivity) (hbd_s s hs))
      (P.integral (cosSubOneDivSqrt μ c u hc)) (fun v ↦ ?_) z
    simp_rw [← P.integral_diag_eq_inner_integral]
    rw [intervalIntegral.integral_of_le hu]
    have hmeas : Measurable (Function.uncurry fun s r : ℝ ↦ symCosDeriv μ c s hc r) := by
      change Measurable (fun p : ℝ × ℝ ↦ symCosDeriv μ c p.1 hc p.2)
      have h_eq : (fun p : ℝ × ℝ ↦ symCosDeriv μ c p.1 hc p.2) =
          fun p ↦ ((symCosDerivVal μ c p.1 p.2 : ℝ) : ℂ) :=
        funext fun p ↦ symCosDeriv_apply hc p.2
      rw [h_eq]; unfold symCosDerivVal
      exact Complex.continuous_ofReal.measurable.comp
        (Measurable.ite (measurableSet_Ioi.preimage measurable_snd) measurable_const
          ((measurable_snd.mul (Complex.continuous_re.measurable.comp
            (measurable_uncurry_sinSymbol μ))).div (measurable_const.sub measurable_snd).sqrt))
    rw [integral_integral_swap (integrable_diag_Ioc_swap P v _ hmeas hbd_s)]
    refine integral_congr_ae ?_
    filter_upwards [P.ae_diag_of_ae v (hA.realSpectralPVM_ae_le_of_hasUpperBound hμ)] with r hr
    rw [← intervalIntegral.integral_of_le hu]
    have h_eq : (fun s ↦ symCosDeriv μ c s hc r) =
        fun s ↦ ((r * (sinSymbol μ s r).re / Real.sqrt (c - r) : ℝ) : ℂ) := by
      ext s; rw [symCosDeriv_apply, symCosDerivVal]; simp only [not_lt.mpr hr, ↓reduceIte]
    rw [h_eq, intervalIntegral.integral_ofReal, cosSubOneDivSqrt_apply]
    simp only [not_lt.mpr hr, ↓reduceIte]
    congr 1
    rw [intervalIntegral.integral_div, integral_r_mul_sinSymbol_re hr u]
  rcases le_or_gt 0 t with ht | ht
  · exact hnonneg t ht x
  · have hneg := hnonneg (-t) (neg_pos.mpr ht).le x
    have hcomp := intervalIntegral.integral_comp_neg
      (fun s ↦ (A.realSpectralPVM hA).integral (symCosDeriv μ c s hc) x) (a := 0) (b := -t)
    simp only [neg_zero, neg_neg] at hcomp
    have hpar : ∀ s, (A.realSpectralPVM hA).integral (symCosDeriv μ c (-s) hc) x =
        -((A.realSpectralPVM hA).integral (symCosDeriv μ c s hc) x) := fun s ↦ by
      rw [← _root_.neg_apply, ← _root_.map_neg]
      congr 2; ext r
      rw [symCosDeriv_apply, BoundedBorelFunction.neg_apply, symCosDeriv_apply, symCosDerivVal,
        symCosDerivVal]
      split_ifs with h
      · simp
      · rw [sinSymbol_neg_time, BoundedBorelFunction.neg_apply, Complex.neg_re]; push_cast; ring
    simp_rw [hpar, intervalIntegral.integral_neg] at hcomp
    rw [intervalIntegral.integral_symm 0 t] at hcomp
    have hcomp' : ∫ s in (0 : ℝ)..t, (A.realSpectralPVM hA).integral (symCosDeriv μ c s hc) x =
        ∫ s in (0 : ℝ)..(-t), (A.realSpectralPVM hA).integral (symCosDeriv μ c s hc) x :=
      (neg_inj.mp hcomp).symm
    have hneg_sym : cosSubOneDivSqrt μ c (-t) hc = cosSubOneDivSqrt μ c t hc := by
      ext r; rw [cosSubOneDivSqrt_apply, cosSubOneDivSqrt_apply]
      split_ifs <;> simp [cosSymbol_neg_time]
    rw [hcomp', hneg, hneg_sym]

/-- **Goldstein second-derivative identity**: for `c > max μ 0` and `v₀ ∈ dom((-A + c I)^{1/2})`,
`t ↦ Cos_A(t) v₀` is `C¹(ℝ, H)` with derivative `A (Sin_A(t) v₀)`. Combined with
`hasDerivAt_sinPropagator_apply`, `u(t) := Sin_A(t) v₀` lies in `C²(ℝ, H) ∩ C(ℝ, D(A))`
and solves `u''(t) = A u(t)`. -/
theorem hasDerivAt_cosPropagator_of_mem_formDomain {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ c : ℝ} (hμ : A.HasUpperBound μ) (hc : max μ 0 < c)
    (hB : IsSelfAdjoint ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))))
    (hB_nn : ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).IsNonnegative)
    {v₀ : H} (hv₀ : v₀ ∈ (((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn
      (1 / 2)).domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cosPropagator A hA hμ s v₀)
      (A ⟨sinPropagator A hA hμ t v₀,
        sinPropagator_mem_domain_of_mem_formDomain hμ hc hB hB_nn hv₀ t⟩) t := by
  let P := A.realSpectralPVM hA
  let B := (-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))
  let B_half := B.rpow hB hB_nn (1 / 2)
  let w : H := B_half ⟨v₀, hv₀⟩
  have heq_int (s : ℝ) :
      cosPropagator A hA hμ s v₀ - v₀ =
        ∫ r in (0 : ℝ)..s, A ⟨sinPropagator A hA hμ r v₀,
          sinPropagator_mem_domain_of_mem_formDomain hμ hc hB hB_nn hv₀ r⟩ := by
    simp_rw [apply_sinPropagator_eq_symCosDeriv (hA := hA) hμ hc hB hB_nn hv₀]
    rw [integral_symCosDeriv_eq (hA := hA) hμ hc s w]
    let cutB (n : ℕ) : BoundedBorelFunction ℝ := BoundedBorelFunction.compStarAlgHom'
      (fun r : ℝ ↦ c - r) (continuous_const.sub continuous_id).measurable
      (borelCutSymbol (fun q : ℝ ↦ (max q 0) ^ (1 / 2 : ℝ)) (measurable_max_zero_rpow (1 / 2)) n)
    have hlim_B : Tendsto (fun n : ℕ ↦ P.integral (cutB n) v₀) atTop (𝓝 w) := by
      have h := tendsto_rpow_apply hB hB_nn (1 / 2) ⟨v₀, hv₀⟩
      simpa only [cutB, spectralPVM_shiftedNeg hA c hB, ProjValMeasure.integral_map] using h
    have hlim_lhs := ((P.integral (cosSubOneDivSqrt μ c s hc)).continuous.tendsto w).comp hlim_B
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        P.integral (cosSubOneDivSqrt μ c s hc * cutB n) v₀) atTop
        (𝓝 (cosPropagator A hA hμ s v₀ - v₀)) := by
      have hv_eq : cosPropagator A hA hμ s v₀ - v₀ = P.integral (cosSymbol μ s - 1) v₀ := by
        rw [_root_.map_sub, map_one, _root_.sub_apply, one_apply_eq_self, cosPropagator_def]
      rw [hv_eq]
      refine P.tendsto_integral_apply_filter_of_dominated_convergence
        (M := Real.cosh (|s| * Real.sqrt (max μ 0)) + 1) ?_ ?_ v₀
      · refine Eventually.of_forall fun n ↦ ?_
        filter_upwards [hA.realSpectralPVM_ae_le_of_hasUpperBound hμ] with r hr
        have hcr : 0 ≤ c - r := by linarith [(le_max_left μ 0).trans_lt hc]
        have hcr_pos : 0 < Real.sqrt (c - r) :=
          Real.sqrt_pos.mpr (by linarith [(le_max_left μ 0).trans_lt hc])
        simp only [BoundedBorelFunction.mul_apply, cosSubOneDivSqrt_apply, not_lt.mpr hr,
          ↓reduceIte, cutB, BoundedBorelFunction.compStarAlgHom'_apply, borelCutSymbol_apply,
          max_eq_left hcr, ← Real.sqrt_eq_rpow]
        split_ifs
        · have heq : ((((cosSymbol μ s r).re - 1) / Real.sqrt (c - r) : ℝ) : ℂ) *
              (Real.sqrt (c - r) : ℂ) = cosSymbol μ s r - 1 := by
            conv_rhs => rw [cosSymbol_eq_re μ s r]
            rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
            field_simp [hcr_pos.ne']
          rw [heq]
          exact (norm_sub_le _ _).trans (add_le_add (norm_cosSymbol_apply_le μ s r) (by norm_num))
        · rw [mul_zero, norm_zero]; positivity
      · filter_upwards [hA.realSpectralPVM_ae_le_of_hasUpperBound hμ] with r hr
        have hcr : 0 ≤ c - r := by linarith [(le_max_left μ 0).trans_lt hc]
        have hcr_pos : 0 < Real.sqrt (c - r) :=
          Real.sqrt_pos.mpr (by linarith [(le_max_left μ 0).trans_lt hc])
        obtain ⟨N, hN⟩ := exists_nat_ge |Real.sqrt (c - r)|
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hle : |Real.sqrt (c - r)| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
        simp only [BoundedBorelFunction.mul_apply, cosSubOneDivSqrt_apply, not_lt.mpr hr,
          ↓reduceIte, cutB, BoundedBorelFunction.compStarAlgHom'_apply, borelCutSymbol_apply,
          max_eq_left hcr, ← Real.sqrt_eq_rpow, hle, ↓reduceIte, BoundedBorelFunction.sub_apply,
          BoundedBorelFunction.one_apply]
        conv_rhs => rw [cosSymbol_eq_re μ s r]
        rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
        field_simp [hcr_pos.ne']
    exact (tendsto_nhds_unique (hlim_lhs.congr fun n ↦ by
      dsimp only [Function.comp_apply]; rw [← mul_apply_eq_comp, ← map_mul]) hlim_rhs).symm
  have hfun : (fun s : ℝ ↦ cosPropagator A hA hμ s v₀) =
      fun s : ℝ ↦ v₀ + ∫ r in (0 : ℝ)..s, A ⟨sinPropagator A hA hμ r v₀,
        sinPropagator_mem_domain_of_mem_formDomain hμ hc hB hB_nn hv₀ r⟩ := by
    ext s; rw [← heq_int s, add_sub_cancel]
  rw [hfun]
  have hc_app := continuous_apply_sinPropagator_of_mem_formDomain (hA := hA) hμ hc hB hB_nn hv₀
  have hd := (intervalIntegral.integral_hasStrictDerivAt_right (hc_app.intervalIntegrable 0 t)
    (hc_app.stronglyMeasurableAtFilter _ _) hc_app.continuousAt).hasDerivAt
  have hd_sum := (hasDerivAt_const t v₀).add hd
  rw [zero_add] at hd_sum
  exact hd_sum

/-- Exponential integrability of `t ↦ e^{-√λ t} • A (Sin_A(t) v₀)` on `(0, ∞)` for `λ > max μ 0`
and `v₀ ∈ dom((-A + c I)^{1/2})`. -/
theorem integrableOn_exp_neg_sqrt_mul_apply_sinPropagator {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ c lam : ℝ} (hμ : A.HasUpperBound μ) (hc : max μ 0 < c)
    (hB : IsSelfAdjoint ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))))
    (hB_nn : ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).IsNonnegative)
    {v₀ : H} (hv₀ : v₀ ∈ (((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn
      (1 / 2)).domain) (hlam : max μ 0 < lam) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-Real.sqrt lam * t) •
      A ⟨sinPropagator A hA hμ t v₀,
        sinPropagator_mem_domain_of_mem_formDomain hμ hc hB hB_nn hv₀ t⟩) (Set.Ioi 0) := by
  have hsqrt_lt : Real.sqrt (max μ 0) < Real.sqrt lam := Real.sqrt_lt_sqrt (le_max_right μ 0) hlam
  set δ : ℝ := Real.sqrt lam - Real.sqrt (max μ 0)
  have hδ : 0 < δ := sub_pos.mpr hsqrt_lt
  set w : H := ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn (1 / 2) ⟨v₀, hv₀⟩
  let K₁ : ℝ := ‖w‖
  let K₂ : ℝ := (max μ 0 / Real.sqrt (c - max μ 0)) * ‖w‖
  have hdom : IntegrableOn (fun t : ℝ ↦ K₁ * Real.exp (-δ * t) + K₂ * (t * Real.exp (-δ * t)))
      (Set.Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).const_mul K₁).add
      ((integrableOn_mul_exp_neg_mul_Ioi hδ).const_mul K₂)
  refine hdom.mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_apply_sinPropagator_of_mem_formDomain hμ hc hB hB_nn
        hv₀)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [apply_sinPropagator_eq_symCosDeriv hμ hc hB hB_nn hv₀ t, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hK : ‖(A.realSpectralPVM hA).integral (symCosDeriv μ c t hc) w‖ ≤
      (K₁ + K₂ * t) * Real.exp (t * Real.sqrt (max μ 0)) := by
    have hnorm := ((A.realSpectralPVM hA).integral (symCosDeriv μ c t hc)).le_opNorm w
    let C_t : ℝ := (1 + max μ 0 * |t| / Real.sqrt (c - max μ 0)) *
      Real.cosh (|t| * Real.sqrt (max μ 0))
    have hC_t_nn : 0 ≤ C_t :=
      mul_nonneg (add_nonneg zero_le_one (div_nonneg
        (mul_nonneg (le_max_right μ 0) (abs_nonneg t)) (Real.sqrt_nonneg _)))
        (Real.cosh_pos _).le
    have hop : ‖(A.realSpectralPVM hA).integral (symCosDeriv μ c t hc)‖ ≤ C_t :=
      (A.realSpectralPVM hA).norm_integral_le hC_t_nn fun r ↦ by
        rw [symCosDeriv_apply, Complex.norm_real, Real.norm_eq_abs]
        exact abs_symCosDerivVal_le hc t r
    have hexp := real_cosh_le_exp_nonneg' (mul_nonneg ht.le (Real.sqrt_nonneg (max μ 0)))
    dsimp only [C_t] at hop hC_t_nn
    rw [abs_of_pos ht] at hop hC_t_nn
    have hpos1 : 0 ≤ 1 + max μ 0 * t / Real.sqrt (c - max μ 0) :=
      add_nonneg zero_le_one (div_nonneg (mul_nonneg (le_max_right μ 0) ht.le)
        (Real.sqrt_nonneg _))
    calc ‖(A.realSpectralPVM hA).integral (symCosDeriv μ c t hc) w‖
        ≤ (1 + max μ 0 * t / Real.sqrt (c - max μ 0)) *
            Real.cosh (t * Real.sqrt (max μ 0)) * ‖w‖ :=
          hnorm.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg w))
      _ ≤ (1 + max μ 0 * t / Real.sqrt (c - max μ 0)) *
            Real.exp (t * Real.sqrt (max μ 0)) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hpos1) (norm_nonneg w)
      _ = (K₁ + K₂ * t) * Real.exp (t * Real.sqrt (max μ 0)) := by
          dsimp only [K₁, K₂]; ring
  calc Real.exp (-Real.sqrt lam * t) *
        ‖(A.realSpectralPVM hA).integral (symCosDeriv μ c t hc) w‖
      ≤ Real.exp (-Real.sqrt lam * t) * ((K₁ + K₂ * t) * Real.exp (t * Real.sqrt (max μ 0))) :=
        mul_le_mul_of_nonneg_left hK (Real.exp_pos _).le
    _ = (K₁ + K₂ * t) * (Real.exp (-Real.sqrt lam * t) * Real.exp (t * Real.sqrt (max μ 0))) := by
        ring
    _ = K₁ * Real.exp (-δ * t) + K₂ * (t * Real.exp (-δ * t)) := by
        rw [← Real.exp_add, show -Real.sqrt lam * t + t * Real.sqrt (max μ 0) = -δ * t by
          dsimp only [δ]; ring]
        ring

/-- **Graph-space Laplace integral commutation**: for `λ > max μ 0` and
`v₀ ∈ dom((-A + c I)^{1/2})`,
`∫ t in Set.Ioi 0, e^{-√λ t} • A (Sin_A(t) v₀) = A (A.resolvent (λ : ℂ) v₀)`. -/
theorem integral_exp_neg_sqrt_mul_apply_sinPropagator {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ c lam : ℝ} (hμ : A.HasUpperBound μ) (hc : max μ 0 < c)
    (hB : IsSelfAdjoint ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))))
    (hB_nn : ((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).IsNonnegative)
    {v₀ : H} (hv₀ : v₀ ∈ (((-A).addBounded ((c : ℂ) • (1 : H →L[ℂ] H))).rpow hB hB_nn
      (1 / 2)).domain) (hlam : max μ 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt lam * t) •
        A ⟨sinPropagator A hA hμ t v₀,
          sinPropagator_mem_domain_of_mem_formDomain hμ hc hB hB_nn hv₀ t⟩ =
      A ⟨A.resolvent (lam : ℂ) v₀,
        resolvent_mem_domain
          (hμ.ofReal_mem_resolventSet hA ((le_max_left μ 0).trans_lt hlam)) v₀⟩ := by
  let R_vec : H := A.resolvent (lam : ℂ) v₀
  have hR_dom : R_vec ∈ A.domain :=
    resolvent_mem_domain (hμ.ofReal_mem_resolventSet hA ((le_max_left μ 0).trans_lt hlam)) v₀
  have hint_sin := integrableOn_exp_neg_sqrt_mul_sinPropagator (hA := hA) hμ hlam v₀
  have hint_Asin :=
    integrableOn_exp_neg_sqrt_mul_apply_sinPropagator (hA := hA) hμ hc hB hB_nn hv₀ hlam
  have h1 (t : ℝ) : Real.exp (-Real.sqrt lam * t) • sinPropagator A hA hμ t v₀ =
      A.resolvent (-Complex.I) ((-Complex.I) • (Real.exp (-Real.sqrt lam * t) •
        sinPropagator A hA hμ t v₀) - Real.exp (-Real.sqrt lam * t) •
          A ⟨sinPropagator A hA hμ t v₀,
            sinPropagator_mem_domain_of_mem_formDomain hμ hc hB hB_nn hv₀ t⟩) := by
    let u_t : A.domain := ((Real.exp (-Real.sqrt lam * t) : ℝ) : ℂ) •
      ⟨sinPropagator A hA hμ t v₀, sinPropagator_mem_domain_of_mem_formDomain hμ hc hB hB_nn hv₀ t⟩
    have hsm := A.map_smul ((Real.exp (-Real.sqrt lam * t) : ℝ) : ℂ)
      ⟨sinPropagator A hA hμ t v₀, sinPropagator_mem_domain_of_mem_formDomain hμ hc hB hB_nn hv₀ t⟩
    have hu_coe : (u_t : H) = Real.exp (-Real.sqrt lam * t) • sinPropagator A hA hμ t v₀ := rfl
    have hres := A.resolvent_smul_sub_apply hA.neg_I_mem_resolventSet u_t
    rw [hu_coe, hsm, ← Complex.coe_smul] at hres
    exact hres.symm
  have h_comm : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt lam * t) • sinPropagator A hA hμ t v₀ =
      A.resolvent (-Complex.I) ((-Complex.I) •
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt lam * t) • sinPropagator A hA hμ t v₀) -
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt lam * t) •
          A ⟨sinPropagator A hA hμ t v₀,
            sinPropagator_mem_domain_of_mem_formDomain hμ hc hB hB_nn hv₀ t⟩) := by
    have hint_negIsin : IntegrableOn (fun t : ℝ ↦ (-Complex.I) •
        (Real.exp (-Real.sqrt lam * t) • sinPropagator A hA hμ t v₀)) (Set.Ioi 0) :=
      hint_sin.smul (-Complex.I)
    have hint_comb : IntegrableOn (fun t : ℝ ↦ (-Complex.I) •
        (Real.exp (-Real.sqrt lam * t) • sinPropagator A hA hμ t v₀) -
        Real.exp (-Real.sqrt lam * t) • A ⟨sinPropagator A hA hμ t v₀,
          sinPropagator_mem_domain_of_mem_formDomain hμ hc hB hB_nn hv₀ t⟩) (Set.Ioi 0) :=
      hint_negIsin.sub hint_Asin
    have h_eq : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt lam * t) • sinPropagator A hA hμ t v₀ =
        ∫ t in Set.Ioi (0 : ℝ), A.resolvent (-Complex.I) ((-Complex.I) •
          (Real.exp (-Real.sqrt lam * t) • sinPropagator A hA hμ t v₀) -
          Real.exp (-Real.sqrt lam * t) • A ⟨sinPropagator A hA hμ t v₀,
            sinPropagator_mem_domain_of_mem_formDomain hμ hc hB hB_nn hv₀ t⟩) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ h1 t
    have h_res_comm := (A.resolvent (-Complex.I)).integral_comp_comm hint_comb
    conv_lhs => rw [h_eq]
    rw [h_res_comm, integral_sub hint_negIsin hint_Asin, integral_smul]
  rw [integral_exp_neg_sqrt_mul_sinPropagator (hA := hA) hμ hlam v₀] at h_comm
  have h2 := A.resolvent_smul_sub_apply hA.neg_I_mem_resolventSet ⟨R_vec, hR_dom⟩
  have h_diff : A.resolvent (-Complex.I)
      (((-Complex.I) • R_vec - ∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt lam * t) •
          A ⟨sinPropagator A hA hμ t v₀,
            sinPropagator_mem_domain_of_mem_formDomain hμ hc hB hB_nn hv₀ t⟩) -
        ((-Complex.I) • R_vec - A ⟨R_vec, hR_dom⟩)) = 0 := by
    rw [ContinuousLinearMap.map_sub, ← h_comm, h2, sub_self]
  have hs := A.smul_sub_apply_resolvent hA.neg_I_mem_resolventSet
    (((-Complex.I) • R_vec - ∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt lam * t) •
        A ⟨sinPropagator A hA hμ t v₀,
          sinPropagator_mem_domain_of_mem_formDomain hμ hc hB hB_nn hv₀ t⟩) -
      ((-Complex.I) • R_vec - A ⟨R_vec, hR_dom⟩))
  have hdom0 : (⟨A.resolvent (-Complex.I) _,
      resolvent_mem_domain hA.neg_I_mem_resolventSet _⟩ : A.domain) = 0 := Subtype.ext h_diff
  rw [hdom0, LinearPMap.map_zero, h_diff, smul_zero, sub_zero] at hs
  have hzero : ((-Complex.I) • R_vec - ∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt lam * t) •
        A ⟨sinPropagator A hA hμ t v₀,
          sinPropagator_mem_domain_of_mem_formDomain hμ hc hB hB_nn hv₀ t⟩) =
      (-Complex.I) • R_vec - A ⟨R_vec, hR_dom⟩ := sub_eq_zero.mp hs.symm
  linear_combination (norm := module) -hzero

end Goldstein

end LinearPMap

end
