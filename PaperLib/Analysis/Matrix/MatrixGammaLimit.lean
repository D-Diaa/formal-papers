module

public import PaperLib.Analysis.Matrix.MatrixGamma

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Integral Representation and Jódar–Cortés Limit Formula for the Matrix Gamma Function

This module complements `PaperLib.Analysis.Matrix.MatrixGamma` by establishing the two analytic
representations of the matrix gamma function `Matrix.gamma` for positive-stable matrices
`A : Matrix ι ι ℂ`:

* `Matrix.gamma_eq_integral` and `Matrix.gamma_apply_eq_integral`: the improper Bochner integral
  representation $\Gamma(A) = \int_0^\infty e^{-t} t^{A - I}\,dt$.
* `Matrix.tendsto_gamma_limit`: the Jódar–Cortés limit formula
  $\Gamma(A) = \lim_{n \to \infty} (n - 1)! \, (A)_n^{-1} n^A$.

## Main declarations

* `Matrix.gamma_eq_integral`
* `Matrix.gamma_apply_eq_integral`
* `Matrix.tendsto_gamma_limit`
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Matrix Matrix.Norms.L2Operator Polynomial

namespace Matrix

open PaperLib.Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma holoCalc_cpow_sub_one {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    {t : ℝ} (ht : 0 < t) :
    holoCalc {z : ℂ | 0 < z.re} (fun z : ℂ ↦ (t : ℂ) ^ (z - 1)) A = cpow t (A - 1) := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hfun : (fun z : ℂ ↦ (t : ℂ) ^ (z - 1)) =
      fun z : ℂ ↦ Complex.exp ((Real.log t : ℂ) * (z - 1)) := by
    ext z
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_log ht.le]
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp ((Real.log t : ℂ) * (z - 1))) :=
    Complex.differentiable_exp.comp ((differentiable_const _).mul (differentiable_id.sub_const 1))
  have hψ : ∀ μ ∈ spectrum ℂ A, AnalyticAt ℂ (fun z : ℂ ↦ (Real.log t : ℂ) * (z - 1)) μ :=
    fun μ _ ↦ analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have hφ : ∀ μ ∈ spectrum ℂ A, AnalyticAt ℂ Complex.exp ((Real.log t : ℂ) * (μ - 1)) :=
    fun μ _ ↦ Complex.differentiable_exp.differentiableOn.analyticAt
      (isOpen_univ.mem_nhds (mem_univ _))
  have hcomp := analyticCalc_comp hψ hφ
  change analyticCalc (fun z : ℂ ↦ Complex.exp ((Real.log t : ℂ) * (z - 1))) A =
    analyticCalc Complex.exp (analyticCalc (fun z : ℂ ↦ (Real.log t : ℂ) * (z - 1)) A) at hcomp
  have hsub : analyticCalc (fun z : ℂ ↦ z - 1) A = A - 1 := by
    change analyticCalc (fun z : ℂ ↦ id z - (fun _ ↦ 1) z) A = A - 1
    rw [analyticCalc_sub (fun _ _ ↦ analyticAt_id) (fun _ _ ↦ analyticAt_const),
      analyticCalc_id, analyticCalc_one]
  have harg : analyticCalc (fun z : ℂ ↦ (Real.log t : ℂ) * (z - 1)) A =
      (Real.log t : ℂ) • (A - 1) := by
    rw [analyticCalc_smul (φ := fun z : ℂ ↦ z - 1) (Real.log t : ℂ)
      (fun _ _ ↦ analyticAt_id.sub analyticAt_const), hsub]
  rw [hfun, ← analyticCalc_eq_holoCalc hU (isPositiveStable_iff.mp hA) hdiff.differentiableOn,
    hcomp, harg, ← entireEval_eq_analyticCalc Complex.differentiable_exp, entireEval_exp,
    cpow_of_pos ht]

private lemma holoCalc_cpow {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    {t : ℝ} (ht : 0 < t) :
    holoCalc {z : ℂ | 0 < z.re} (fun z : ℂ ↦ (t : ℂ) ^ z) A = cpow t A := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hfun : (fun z : ℂ ↦ (t : ℂ) ^ z) =
      fun z : ℂ ↦ Complex.exp ((Real.log t : ℂ) * z) := by
    ext z
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_log ht.le]
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp ((Real.log t : ℂ) * z)) :=
    Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)
  have hψ : ∀ μ ∈ spectrum ℂ A, AnalyticAt ℂ (fun z : ℂ ↦ (Real.log t : ℂ) * z) μ :=
    fun μ _ ↦ analyticAt_const.mul analyticAt_id
  have hφ : ∀ μ ∈ spectrum ℂ A, AnalyticAt ℂ Complex.exp ((Real.log t : ℂ) * μ) :=
    fun μ _ ↦ Complex.differentiable_exp.differentiableOn.analyticAt
      (isOpen_univ.mem_nhds (mem_univ _))
  have hcomp := analyticCalc_comp hψ hφ
  change analyticCalc (fun z : ℂ ↦ Complex.exp ((Real.log t : ℂ) * z)) A =
    analyticCalc Complex.exp (analyticCalc (fun z : ℂ ↦ (Real.log t : ℂ) * z) A) at hcomp
  have harg : analyticCalc (fun z : ℂ ↦ (Real.log t : ℂ) * z) A = (Real.log t : ℂ) • A := by
    change analyticCalc (fun z : ℂ ↦ (Real.log t : ℂ) * id z) A = (Real.log t : ℂ) • A
    rw [analyticCalc_smul (Real.log t : ℂ) fun _ _ ↦ analyticAt_id, analyticCalc_id]
  rw [hfun, ← analyticCalc_eq_holoCalc hU (isPositiveStable_iff.mp hA) hdiff.differentiableOn,
    hcomp, harg, ← entireEval_eq_analyticCalc Complex.differentiable_exp, entireEval_exp,
    cpow_of_pos ht]

private lemma differentiableOn_intervalIntegral_gamma {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ t in a..b, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (z - 1))
      {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  let F : ℂ → ℝ → ℂ := fun z t ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (z - 1)
  let F' : ℂ → ℝ → ℂ := fun z t ↦ (Real.exp (-t) : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (z - 1)
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  let C : ℝ := |Real.log a| + |Real.log b| +
    max (a ^ (-(‖z₀‖ + 2))) (b ^ (‖z₀‖ + 1)) * (|Real.log a| + |Real.log b| + 1)
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ :=
    Eventually.of_forall fun z ↦ by
      have hcont : ContinuousOn (F z) (Set.Icc a b) := by
        refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_
        intro t ht
        have ht0 : 0 < t := ha.trans_le ht.1
        exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr ht0.ne')).continuousWithinAt
      exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (F z₀) μ := by
    have hcont : ContinuousOn (F z₀) (Set.Icc a b) := by
      refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_
      intro t ht
      have ht0 : 0 < t := ha.trans_le ht.1
      exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr ht0.ne')).continuousWithinAt
    exact (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ := by
    have hcont : ContinuousOn (F' z₀) (Set.Icc a b) := by
      refine ContinuousOn.mul ?_ ?_
      · refine (Continuous.continuousOn (by fun_prop)).mul ?_
        exact Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.mono fun t ht ↦ (ha.trans_le (Set.mem_Icc.mp ht).1).ne')
      · intro t ht
        have ht0 : 0 < t := ha.trans_le ht.1
        exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr ht0.ne')).continuousWithinAt
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖F' z t‖ ≤ C := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht z hz ↦ ?_
    have ht0 : 0 < t := ha.trans ht.1
    have htb : t ≤ b := ht.2
    have hta : a ≤ t := ht.1.le
    have hnorm_z : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hdz : ‖z - z₀‖ < 1 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
      linarith [norm_sub_norm_le z z₀]
    have hre_hi : z.re - 1 ≤ ‖z₀‖ + 1 := by linarith [Complex.re_le_norm z]
    have hre_lo : -(‖z₀‖ + 2) ≤ z.re - 1 := by
      linarith [neg_le_abs z.re, Complex.abs_re_le_norm z]
    have hpow : ‖(t : ℂ) ^ (z - 1)‖ ≤ max (a ^ (-(‖z₀‖ + 2))) (b ^ (‖z₀‖ + 1)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [Complex.sub_re, Complex.one_re]
      by_cases htl : t ≤ 1
      · refine le_trans ?_ (le_max_left _ _)
        exact (Real.rpow_le_rpow_of_exponent_ge ht0 htl hre_lo).trans
          (Real.rpow_le_rpow_of_nonpos ha hta (by linarith [norm_nonneg z₀]))
      · have ht1 : 1 ≤ t := le_of_not_ge htl
        refine le_trans ?_ (le_max_right _ _)
        exact (Real.rpow_le_rpow_of_exponent_le ht1 hre_hi).trans
          (Real.rpow_le_rpow ht0.le htb (by positivity))
    have hlog_le : |Real.log t| ≤ |Real.log a| + |Real.log b| := by
      rcases le_or_gt t 1 with htl | htl
      · have h1 : -Real.log t ≤ -Real.log a := neg_le_neg (Real.log_le_log ha hta)
        rw [abs_of_nonpos (Real.log_nonpos ht0.le htl)]
        exact h1.trans ((neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      · have h1 : Real.log t ≤ Real.log b := Real.log_le_log ht0 htb
        rw [abs_of_nonneg (Real.log_nonneg htl.le)]
        exact h1.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
    have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0.le)
    have hmax_nonneg : 0 ≤ max (a ^ (-(‖z₀‖ + 2))) (b ^ (‖z₀‖ + 1)) :=
      le_max_of_le_left (Real.rpow_nonneg ha.le _)
    calc ‖F' z t‖
        = Real.exp (-t) * |Real.log t| * ‖(t : ℂ) ^ (z - 1)‖ := by
          dsimp only [F']
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      _ ≤ 1 * (|Real.log a| + |Real.log b|) * max (a ^ (-(‖z₀‖ + 2))) (b ^ (‖z₀‖ + 1)) := by
          gcongr
      _ ≤ C := by
          simp only [C]
          nlinarith [abs_nonneg (Real.log a), abs_nonneg (Real.log b), hmax_nonneg]
  have hdiff : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (F · t) (F' z t) z := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht z _ ↦ ?_
    have ht0 : 0 < t := ha.trans ht.1
    have hfun_t : (fun w : ℂ ↦ F w t) =
        fun w : ℂ ↦ (Real.exp (-t) : ℂ) * Complex.exp ((Real.log t : ℂ) * (w - 1)) := by
      ext w
      simp only [F, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
        Complex.ofReal_log ht0.le]
    rw [hfun_t]
    have hd1 : HasDerivAt (fun w : ℂ ↦ (Real.log t : ℂ) * (w - 1)) (Real.log t : ℂ) z := by
      simpa using ((hasDerivAt_id z).sub_const 1).const_mul (Real.log t : ℂ)
    have hd2 := ((Complex.hasDerivAt_exp _).comp z hd1).const_mul (Real.exp (-t) : ℂ)
    refine hd2.congr_deriv ?_
    simp only [F', Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
      Complex.ofReal_log ht0.le]
    ring
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ one_pos)
    hF_meas hF_int hF'_meas hbound (integrable_const C) hdiff).2
  have heq : (fun z : ℂ ↦ ∫ t in a..b, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (z - 1)) =
      fun z : ℂ ↦ ∫ t, F z t ∂μ := by
    ext z
    rw [intervalIntegral.integral_of_le hab]
  rw [heq]
  exact key.differentiableAt

private lemma gamma_kernel_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {C : TauCeti.Contour.Cycle} {R : ℂ → E}
    (hR : ContinuousOn R (TauCeti.Contour.Cycle.trace C))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {γ : TauCeti.Contour.PiecewiseC1ClosedCurve} (hγ : γ ∈ FreeAbelianGroup.support C) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ ((Real.exp (-p.2) : ℂ) * (p.2 : ℂ) ^ (γ p.1 - 1)) • R (γ p.1))
      (Set.uIcc γ.a γ.b ×ˢ Set.uIcc a b) := by
  have hR_γ : ContinuousOn (fun u ↦ R (γ u)) (Set.uIcc γ.a γ.b) :=
    hR.comp γ.continuousOn fun u hu ↦
      TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, u, hu, rfl⟩
  have hpow : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 : ℂ) ^ (γ p.1 - 1))
      (Set.uIcc γ.a γ.b ×ˢ Set.uIcc a b) := by
    have hcont_exp : ContinuousOn
        (fun p : ℝ × ℝ ↦ Complex.exp ((Real.log p.2 : ℂ) * (γ p.1 - 1)))
        (Set.uIcc γ.a γ.b ×ˢ Set.uIcc a b) := by
      refine Complex.continuous_exp.comp_continuousOn (ContinuousOn.mul ?_ ?_)
      · refine Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.comp continuous_snd.continuousOn fun p hp ↦ ?_)
        have hp2 : p.2 ∈ Set.Icc a b := Set.uIcc_of_le hab ▸ (Set.mem_prod.mp hp).2
        exact (ha.trans_le hp2.1).ne'
      · exact (γ.continuousOn.comp continuous_fst.continuousOn fun p hp ↦
          (Set.mem_prod.mp hp).1).sub continuousOn_const
    refine hcont_exp.congr fun p hp ↦ ?_
    have hp2 : p.2 ∈ Set.Icc a b := Set.uIcc_of_le hab ▸ (Set.mem_prod.mp hp).2
    have ht0 : 0 < p.2 := ha.trans_le hp2.1
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
      ← Complex.ofReal_log ht0.le]
  have hsc : ContinuousOn (fun p : ℝ × ℝ ↦ (Real.exp (-p.2) : ℂ) * (p.2 : ℂ) ^ (γ p.1 - 1))
      (Set.uIcc γ.a γ.b ×ˢ Set.uIcc a b) :=
    (Continuous.continuousOn (by fun_prop)).mul hpow
  exact hsc.smul (hR_γ.comp continuous_fst.continuousOn fun p hp ↦ (Set.mem_prod.mp hp).1)

private lemma gamma_kernel_integrableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {C : TauCeti.Contour.Cycle} {R : ℂ → E}
    (hR : ContinuousOn R (TauCeti.Contour.Cycle.trace C))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {γ : TauCeti.Contour.PiecewiseC1ClosedCurve} (hγ : γ ∈ FreeAbelianGroup.support C) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ deriv γ p.2 •
        (((Real.exp (-p.1) : ℂ) * (p.1 : ℂ) ^ (γ p.2 - 1)) • R (γ p.2)))
      (Ι a b ×ˢ Ι γ.a γ.b) := by
  have hderiv : IntegrableOn (fun p : ℝ × ℝ ↦ deriv γ p.2) (Ι a b ×ˢ Ι γ.a γ.b) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Ι a b)) :=
      intervalIntegrable_const.def'
    simpa using h1.mul_prod γ.intervalIntegrable_deriv.def'
  have hcont' : ContinuousOn
      (fun p : ℝ × ℝ ↦ ((Real.exp (-p.1) : ℂ) * (p.1 : ℂ) ^ (γ p.2 - 1)) • R (γ p.2))
      (Set.uIcc a b ×ˢ Set.uIcc γ.a γ.b) :=
    (gamma_kernel_continuousOn hR ha hab hγ).comp continuous_swap.continuousOn fun p hp ↦
      ⟨(Set.mem_prod.mp hp).2, (Set.mem_prod.mp hp).1⟩
  exact hderiv.smul_continuousOn_of_subset hcont'
    (measurableSet_uIoc.prod measurableSet_uIoc)
    (isCompact_uIcc.prod isCompact_uIcc)
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

private lemma gamma_kernel_fubini_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {C : TauCeti.Contour.Cycle} {R : ℂ → E}
    (hR : ContinuousOn R (TauCeti.Contour.Cycle.trace C))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {γ : TauCeti.Contour.PiecewiseC1ClosedCurve} (hγ : γ ∈ FreeAbelianGroup.support C) :
    (∫ u in γ.a..γ.b, deriv γ u •
        ((∫ t in a..b, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (γ u - 1)) • R (γ u))) =
      ∫ t in a..b, ∫ u in γ.a..γ.b,
        deriv γ u • (((Real.exp (-t) : ℂ) * (t : ℂ) ^ (γ u - 1)) • R (γ u)) := by
  have hpt : ∀ u : ℝ, deriv γ u •
      ((∫ t in a..b, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (γ u - 1)) • R (γ u)) =
      ∫ t in a..b, deriv γ u •
        (((Real.exp (-t) : ℂ) * (t : ℂ) ^ (γ u - 1)) • R (γ u)) := fun u ↦ by
    let L₁ : ℂ →L[ℝ] E := (ContinuousLinearMap.toSpanSingleton ℂ (R (γ u))).restrictScalars ℝ
    have hint_u : IntervalIntegrable
        (fun t ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (γ u - 1)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      intro t ht
      have ht0 : 0 < t := ha.trans_le (Set.mem_Icc.mp ht).1
      exact ((Continuous.continuousAt (by fun_prop)).mul
        (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr ht0.ne'))).continuousWithinAt
    have hsm := L₁.intervalIntegral_comp_comm hint_u
    change ∫ t in a..b, ((Real.exp (-t) : ℂ) * (t : ℂ) ^ (γ u - 1)) • R (γ u) =
      (∫ t in a..b, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (γ u - 1)) • R (γ u) at hsm
    rw [← hsm]
    exact (intervalIntegral.integral_smul (deriv γ u) _).symm
  simp_rw [hpt]
  have hderiv_swap : IntegrableOn
      (fun p : ℝ × ℝ ↦ deriv γ p.1 •
        (((Real.exp (-p.2) : ℂ) * (p.2 : ℂ) ^ (γ p.1 - 1)) • R (γ p.1)))
      (Ι γ.a γ.b ×ˢ Ι a b) := by
    have hderiv : IntegrableOn (fun p : ℝ × ℝ ↦ deriv γ p.1) (Ι γ.a γ.b ×ˢ Ι a b) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have h1 : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Ι a b)) :=
        intervalIntegrable_const.def'
      simpa using γ.intervalIntegrable_deriv.def'.mul_prod h1
    exact hderiv.smul_continuousOn_of_subset (gamma_kernel_continuousOn hR ha hab hγ)
      (measurableSet_uIoc.prod measurableSet_uIoc)
      (isCompact_uIcc.prod isCompact_uIcc)
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  exact MeasureTheory.intervalIntegral_intervalIntegral_swap hderiv_swap

private lemma gamma_kernel_intervalIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {C : TauCeti.Contour.Cycle} {R : ℂ → E}
    (hR : ContinuousOn R (TauCeti.Contour.Cycle.trace C))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {γ : TauCeti.Contour.PiecewiseC1ClosedCurve} (hγ : γ ∈ FreeAbelianGroup.support C) :
    IntervalIntegrable
      (fun t : ℝ ↦ ∫ u in γ.a..γ.b,
        deriv γ u • (((Real.exp (-t) : ℂ) * (t : ℂ) ^ (γ u - 1)) • R (γ u))) volume a b := by
  have h := gamma_kernel_integrableOn hR ha hab hγ
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  rw [intervalIntegrable_iff]
  refine (h.integral_prod_left.smul (if γ.a ≤ γ.b then (1 : ℝ) else -1)).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.smul_apply]
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]

private lemma holoCalc_intervalIntegral_gamma {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    holoCalc {z : ℂ | 0 < z.re}
        (fun z : ℂ ↦ ∫ t in a..b, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (z - 1)) A =
      ∫ t in a..b, Real.exp (-t) • cpow t (A - 1) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let φ : ℂ → ℂ := fun z ↦ ∫ t in a..b, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (z - 1)
  have hφ : DifferentiableOn ℂ φ U := differentiableOn_intervalIntegral_gamma ha hab
  let E := EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι
  let T : E := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) A
  have hspec_T : spectrum ℂ T = spectrum ℂ A :=
    AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).toAlgEquiv A
  have hTU : spectrum ℂ T ⊆ U := hspec_T.symm ▸ (isPositiveStable_iff.mp hA)
  obtain ⟨C, hC, hCU, hnull⟩ := ContinuousLinearMap.exists_isSpectralCycle_spectrum hU hTU
  let R : ℂ → E := (T.toLinearMap.toPMap ⊤).resolvent
  have hR_cont : ContinuousOn R (TauCeti.Contour.Cycle.trace C) :=
    (T.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
      (TauCeti.Contour.Cycle.isIn_iff.mp hC.isIn_resolventSet)
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let L_mat : Matrix ι ι ℂ →L[ℝ] E :=
    { toLinearMap :=
        ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).toAlgEquiv.toLinearEquiv.toLinearMap
          ).restrictScalars ℝ
      cont := Matrix.continuous_toEuclideanCLM }
  have hint_mat : IntervalIntegrable (ε := Matrix ι ι ℂ)
      (fun t : ℝ ↦ Real.exp (-t) • cpow t (A - 1)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((integrableOn_gamma_integrand hA).mono_set fun _ hx ↦ ha.trans hx.1)
  have hL_rhs : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)
      (∫ t in a..b, Real.exp (-t) • cpow t (A - 1)) =
      ∫ t in a..b, Real.exp (-t) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (cpow t (A - 1)) := by
    change L_mat (∫ t in a..b, Real.exp (-t) • cpow t (A - 1)) =
      ∫ t in a..b, Real.exp (-t) • L_mat (cpow t (A - 1))
    rw [← L_mat.intervalIntegral_comp_comm hint_mat]
    exact intervalIntegral.integral_congr fun t _ ↦ L_mat.map_smul _ _
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι))
  rw [toEuclideanCLM_holoCalc, ContinuousLinearMap.holoCalc_eq_rieszIntegral hU hφ hC hCU hnull,
    LinearPMap.rieszIntegral_def, TauCeti.Contour.Cycle.integral_eq_sum_support, hL_rhs]
  let g : TauCeti.Contour.PiecewiseC1ClosedCurve → ℝ → E := fun γ t ↦
    (FreeAbelianGroup.coeff γ C : ℂ) • ∫ u in γ.a..γ.b,
      deriv γ u • (((Real.exp (-t) : ℂ) * (t : ℂ) ^ (γ u - 1)) • R (γ u))
  have hsum_eq : ∑ γ ∈ FreeAbelianGroup.support C, FreeAbelianGroup.coeff γ C •
      ∫ t in γ.a..γ.b, deriv γ t • (φ (γ t) • R (γ t)) = ∫ t in a..b,
        ∑ γ ∈ FreeAbelianGroup.support C, g γ t := by
    calc _ = ∑ γ ∈ FreeAbelianGroup.support C, ∫ t in a..b, g γ t :=
          Finset.sum_congr rfl fun γ hγ ↦ by
            rw [← Int.cast_smul_eq_zsmul ℂ (FreeAbelianGroup.coeff γ C),
              gamma_kernel_fubini_swap hR_cont ha hab hγ, ← intervalIntegral.integral_smul]
      _ = ∫ t in a..b, ∑ γ ∈ FreeAbelianGroup.support C, g γ t :=
          (intervalIntegral.integral_finsetSum (f := g) fun γ hγ ↦
            (gamma_kernel_intervalIntegrable hR_cont ha hab hγ).smul
              (FreeAbelianGroup.coeff γ C : ℂ)).symm
  rw [hsum_eq, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht0 : 0 < t := by
    rcases (Set.uIcc_of_le hab ▸ ht : t ∈ Set.Icc a b) with ⟨hat, _⟩
    exact ha.trans_le hat
  have hpull : ∀ γ : TauCeti.Contour.PiecewiseC1ClosedCurve,
      (∫ u in γ.a..γ.b, deriv γ u •
          (((Real.exp (-t) : ℂ) * (t : ℂ) ^ (γ u - 1)) • R (γ u))) =
        Real.exp (-t) • ∫ u in γ.a..γ.b, deriv γ u • ((t : ℂ) ^ (γ u - 1) • R (γ u)) :=
    fun γ ↦ by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [← mul_smul, ← algebraMap_smul ℂ (Real.exp (-t)), ← mul_smul, ← mul_smul]
      simp only [Complex.coe_algebraMap]
      congr 1; ring
  have hdiff_t : DifferentiableOn ℂ (fun z : ℂ ↦ (t : ℂ) ^ (z - 1)) U := by
    have heq : (fun w : ℂ ↦ (t : ℂ) ^ (w - 1)) =
        fun w : ℂ ↦ Complex.exp ((Real.log t : ℂ) * (w - 1)) := by
      ext w
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
        Complex.ofReal_log ht0.le]
    rw [heq]
    exact (Complex.differentiable_exp.comp
      ((differentiable_const _).mul (differentiable_id.sub_const 1))).differentiableOn
  have hriesz : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)
      (holoCalc U (fun z : ℂ ↦ (t : ℂ) ^ (z - 1)) A) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∑ γ ∈ FreeAbelianGroup.support C, (FreeAbelianGroup.coeff γ C : ℂ) •
          ∫ u in γ.a..γ.b, deriv γ u • ((t : ℂ) ^ (γ u - 1) • R (γ u)) := by
    rw [toEuclideanCLM_holoCalc,
      ContinuousLinearMap.holoCalc_eq_rieszIntegral hU hdiff_t hC hCU hnull,
      LinearPMap.rieszIntegral_def, TauCeti.Contour.Cycle.integral_eq_sum_support]
    simp_rw [Int.cast_smul_eq_zsmul]
    rfl
  have hstep : ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∑ γ ∈ FreeAbelianGroup.support C, g γ t) =
      Real.exp (-t) • Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)
        (holoCalc U (fun z : ℂ ↦ (t : ℂ) ^ (z - 1)) A) := by
    dsimp only [g]
    rw [hriesz]
    simp_rw [hpull, smul_comm _ (Real.exp (-t)), ← Finset.smul_sum, smul_comm _ (Real.exp (-t))]
  rw [hstep, holoCalc_cpow_sub_one hA ht0]

private lemma integrableOn_gamma_window_bound {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * if t ≤ 1 then t ^ (δ - 1) else t ^ (M - 1))
      (Set.Ioi (0 : ℝ)) := by
  let w : ℝ → ℝ := fun t ↦ Real.exp (-t) * if t ≤ 1 then t ^ (δ - 1) else t ^ (M - 1)
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine ((Real.GammaIntegral_convergent hδ).mono_set
      Set.Ioc_subset_Ioi_self).congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    dsimp only [w]
    simp [ht.2]
  · refine ((Real.GammaIntegral_convergent hM).mono_set
      (Set.Ioi_subset_Ioi zero_le_one)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only [w]
    simp [not_le.mpr (Set.mem_Ioi.mp ht)]

private lemma gamma_window_bound_aestronglyMeasurable {δ M : ℝ} :
    AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-t) * if t ≤ 1 then t ^ (δ - 1) else t ^ (M - 1))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  refine ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable).mul ?_
  refine Measurable.aestronglyMeasurable ?_
  exact Measurable.ite measurableSet_Iic (measurable_id.pow_const _) (measurable_id.pow_const _)

private lemma gamma_integrand_norm_le_window {δ M : ℝ} (hδ : 0 < δ) {z : ℂ} (hz₁ : δ ≤ z.re)
    (hz₂ : z.re ≤ M) {t : ℝ} (ht : 0 < t) :
    ‖(Real.exp (-t) : ℂ) * (t : ℂ) ^ (z - 1)‖ ≤
      Real.exp (-t) * (if t ≤ 1 then t ^ (δ - 1) else t ^ (M - 1)) := by
  have _ := hδ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  split_ifs with ht1
  · exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ht1) (by linarith)

private lemma compact_re_bounds {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKU : K ⊆ {z : ℂ | 0 < z.re}) :
    ∃ δ M : ℝ, 0 < δ ∧ δ ≤ M ∧ ∀ z ∈ K, δ ≤ z.re ∧ z.re ≤ M := by
  obtain ⟨z₁, hz₁, hz₁_min⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
  obtain ⟨z₂, hz₂, hz₂_max⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
  have hδ : 0 < z₁.re := hKU hz₁
  exact ⟨z₁.re, z₂.re, hδ, hz₁_min hz₂, fun z hz ↦ ⟨hz₁_min hz, hz₂_max hz⟩⟩

private lemma tendstoUniformlyOn_intervalIntegral_gamma {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ {z : ℂ | 0 < z.re}) :
    TendstoUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ ∫ t in ((n + 1 : ℝ)⁻¹)..(n + 1 : ℝ),
        (Real.exp (-t) : ℂ) * (t : ℂ) ^ (z - 1))
      Complex.Gamma atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  obtain ⟨δ, M, hδ, hδM, hbounds⟩ := compact_re_bounds hK hKne hKU
  have hM : 0 < M := hδ.trans_le hδM
  let w : ℝ → ℝ := fun t ↦ Real.exp (-t) * (if t ≤ 1 then t ^ (δ - 1) else t ^ (M - 1))
  have hw_int : Integrable w (volume.restrict (Set.Ioi 0)) :=
    integrableOn_gamma_window_bound hδ hM
  let E : ℕ → ℝ := fun n ↦
    ∫ t in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioc 0 ((n + 1 : ℝ)⁻¹) ∪ Set.Ioi (n + 1 : ℝ)) w t
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    let F : ℕ → ℝ → ℝ := fun n ↦
      Set.indicator (Set.Ioc 0 ((n + 1 : ℝ)⁻¹) ∪ Set.Ioi (n + 1 : ℝ)) w
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi 0)) := fun n ↦
      gamma_window_bound_aestronglyMeasurable.indicator
        (measurableSet_Ioc.union measurableSet_Ioi)
    have hF_bound : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖F n t‖ ≤ w t :=
      fun n ↦ (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        have ht0 : 0 < t := ht
        have hw0 : 0 ≤ w t := by
          refine mul_nonneg (Real.exp_pos _).le ?_
          split_ifs <;> exact Real.rpow_nonneg ht0.le _
        dsimp only [F]
        by_cases hmem : t ∈ Set.Ioc 0 ((n + 1 : ℝ)⁻¹) ∪ Set.Ioi (n + 1 : ℝ)
        · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg hw0]
        · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hw0
    have hF_pt : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Tendsto (fun n : ℕ ↦ F n t) atTop (𝓝 0) := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max (Nat.ceil t⁻¹ + 1) (Nat.ceil t + 1))] with n hn
      have hn1 : Nat.ceil t⁻¹ + 1 ≤ n := (le_max_left _ _).trans hn
      have hn2 : Nat.ceil t + 1 ≤ n := (le_max_right _ _).trans hn
      have hlt_b : t < (n + 1 : ℝ) := by
        have : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
        have : (Nat.ceil t : ℝ) + 1 ≤ n := by exact_mod_cast hn2
        linarith
      have hlt_a : (n + 1 : ℝ)⁻¹ < t := by
        have ht_inv : t⁻¹ < (n + 1 : ℝ) := by
          have : t⁻¹ ≤ (Nat.ceil t⁻¹ : ℝ) := Nat.le_ceil t⁻¹
          have : (Nat.ceil t⁻¹ : ℝ) + 1 ≤ n := by exact_mod_cast hn1
          linarith
        exact (inv_lt_comm₀ ht0 (by positivity)).mp ht_inv
      dsimp only [F]
      rw [Set.indicator_of_notMem]
      rintro (⟨_, hle⟩ | hgt)
      · linarith
      · linarith [Set.mem_Ioi.mp hgt]
    simpa [E] using tendsto_integral_of_dominated_convergence w hF_meas hw_int hF_bound hF_pt
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 hE_lim).2 ε hε] with n hn z hz
  obtain ⟨hz₁, hz₂⟩ := hbounds z hz
  have hz_pos : 0 < z.re := hδ.trans_le hz₁
  let a : ℝ := (n + 1 : ℝ)⁻¹
  let b : ℝ := (n + 1 : ℝ)
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := by
    have hb1 : (1 : ℝ) ≤ b := by dsimp only [b]; linarith
    exact (inv_le_one_of_one_le₀ hb1).trans hb1
  let f : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (z - 1)
  have hf_int : IntegrableOn f (Set.Ioi 0) := Complex.GammaIntegral_convergent hz_pos
  have hind_int : IntegrableOn (Set.indicator (Set.Ioc a b) f) (Set.Ioi 0) :=
    hf_int.indicator measurableSet_Ioc
  have hsub_ab : Set.Ioc a b ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦ ha0.trans hx.1
  have hset : ∫ t in a..b, f t = ∫ t in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioc a b) f t := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr hsub_ab, intervalIntegral.integral_of_le hab]
  have hdiff_int : Complex.Gamma z - ∫ t in a..b, f t =
      ∫ t in Set.Ioi (0 : ℝ), (f t - Set.indicator (Set.Ioc a b) f t) := by
    rw [Complex.Gamma_eq_integral hz_pos, Complex.GammaIntegral, hset,
      ← integral_sub hf_int hind_int]
  have hnorm_le : ‖Complex.Gamma z - ∫ t in a..b, f t‖ ≤ E n := by
    rw [hdiff_int]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ ?_ ?_)
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ norm_nonneg _
    · exact hw_int.indicator (measurableSet_Ioc.union measurableSet_Ioi)
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      by_cases hmem : t ∈ Set.Ioc a b
      · have hnot : t ∉ Set.Ioc 0 a ∪ Set.Ioi b := by
          rintro (⟨_, h1⟩ | h2)
          · linarith [hmem.1]
          · linarith [hmem.2, Set.mem_Ioi.mp h2]
        dsimp only
        rw [Set.indicator_of_mem hmem, sub_self, norm_zero, Set.indicator_of_notMem hnot]
      · have hmem' : t ∈ Set.Ioc 0 a ∪ Set.Ioi b := by
          rcases le_or_gt t a with hta | hta
          · exact Or.inl ⟨ht0, hta⟩
          · refine Or.inr ?_
            by_contra hnb
            exact hmem ⟨hta, le_of_not_gt hnb⟩
        dsimp only
        rw [Set.indicator_of_notMem hmem, sub_zero, Set.indicator_of_mem hmem']
        exact gamma_integrand_norm_le_window hδ hz₁ hz₂ ht0
  rw [Complex.dist_eq]
  exact hnorm_le.trans_lt hn

/-- For every positive-stable matrix `A : Matrix ι ι ℂ`, the matrix gamma function `gamma A`
equals the convergent improper integral $\int_0^\infty e^{-t} t^{A - I}\,dt$. -/
theorem gamma_eq_integral {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable) :
    gamma A = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • cpow t (A - 1) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hAU : spectrum ℂ A ⊆ U := isPositiveStable_iff.mp hA
  let Φ : ℕ → ℂ → ℂ := fun n z ↦
    ∫ t in ((n + 1 : ℝ)⁻¹)..(n + 1 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (z - 1)
  have hΦ : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (Φ n) U :=
    Eventually.of_forall fun n ↦ by
      have ha : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
      have hab : (n + 1 : ℝ)⁻¹ ≤ (n + 1 : ℝ) := by
        have hb1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith
        exact (inv_le_one_of_one_le₀ hb1).trans hb1
      exact differentiableOn_intervalIntegral_gamma ha hab
  have hΓ_diff : DifferentiableOn ℂ Complex.Gamma U := fun z hz ↦
    (Complex.differentiableAt_Gamma z fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      have hz0 : 0 < z.re := hz
      linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
  have ht1 : Tendsto (fun n : ℕ ↦ holoCalc U (Φ n) A) atTop (𝓝 (gamma A)) := by
    rw [gamma_def, analyticCalc_eq_holoCalc hU hAU hΓ_diff]
    exact tendsto_holoCalc_of_tendstoUniformlyOn hU hAU hΦ hΓ_diff
      fun K hKU hK ↦ tendstoUniformlyOn_intervalIntegral_gamma hK hKU
  let f : ℝ → Matrix ι ι ℂ := fun t ↦ Real.exp (-t) • cpow t (A - 1)
  have hf_int : IntegrableOn (ε := Matrix ι ι ℂ) f (Set.Ioi 0) := integrableOn_gamma_integrand hA
  have ht2 : Tendsto (fun n : ℕ ↦ ∫ t in ((n + 1 : ℝ)⁻¹)..(n + 1 : ℝ), f t)
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), f t)) := by
    let F : ℕ → ℝ → Matrix ι ι ℂ := fun n ↦ Set.indicator (Set.Ioc ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ)) f
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi 0)) := fun n ↦
      hf_int.aestronglyMeasurable.indicator measurableSet_Ioc
    have hF_bound : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖F n t‖ ≤ ‖f t‖ :=
      fun n ↦ Eventually.of_forall fun t ↦ by
        dsimp only [F]
        by_cases hmem : t ∈ Set.Ioc ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ)
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem, norm_zero]; exact norm_nonneg _
    have hF_pt : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Tendsto (fun n : ℕ ↦ F n t) atTop (𝓝 (f t)) := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max (Nat.ceil t⁻¹ + 1) (Nat.ceil t + 1))] with n hn
      have hn1 : Nat.ceil t⁻¹ + 1 ≤ n := (le_max_left _ _).trans hn
      have hn2 : Nat.ceil t + 1 ≤ n := (le_max_right _ _).trans hn
      have hlt_b : t ≤ (n + 1 : ℝ) := by
        have : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
        have : (Nat.ceil t : ℝ) + 1 ≤ n := by exact_mod_cast hn2
        linarith
      have hlt_a : (n + 1 : ℝ)⁻¹ < t := by
        have ht_inv : t⁻¹ < (n + 1 : ℝ) := by
          have : t⁻¹ ≤ (Nat.ceil t⁻¹ : ℝ) := Nat.le_ceil t⁻¹
          have : (Nat.ceil t⁻¹ : ℝ) + 1 ≤ n := by exact_mod_cast hn1
          linarith
        exact (inv_lt_comm₀ ht0 (by positivity)).mp ht_inv
      dsimp only [F]
      exact (Set.indicator_of_mem (s := Set.Ioc ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ))
        ⟨hlt_a, hlt_b⟩ f).symm
    have hlim := tendsto_integral_of_dominated_convergence (fun t ↦ ‖f t‖)
      hF_meas hf_int.norm hF_bound hF_pt
    refine hlim.congr fun n ↦ ?_
    have ha0 : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    have hab : (n + 1 : ℝ)⁻¹ ≤ (n + 1 : ℝ) := by
      have hb1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith
      exact (inv_le_one_of_one_le₀ hb1).trans hb1
    have hsub_n : Set.Ioc ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) ⊆ Set.Ioi (0 : ℝ) :=
      fun _ hx ↦ ha0.trans hx.1
    dsimp only [F]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr hsub_n, intervalIntegral.integral_of_le hab]
  have heq : (fun n : ℕ ↦ holoCalc U (Φ n) A) =
      fun n : ℕ ↦ ∫ t in ((n + 1 : ℝ)⁻¹)..(n + 1 : ℝ), f t := by
    funext n
    have ha : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    have hab : (n + 1 : ℝ)⁻¹ ≤ (n + 1 : ℝ) := by
      have hb1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith
      exact (inv_le_one_of_one_le₀ hb1).trans hb1
    exact holoCalc_intervalIntegral_gamma hA ha hab
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Entrywise integral representation of `Matrix.gamma` for positive-stable matrices. -/
theorem gamma_apply_eq_integral {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable) (i j : ι) :
    gamma A i j = ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * cpow t (A - 1) i j := by
  let evalCLM : Matrix ι ι ℂ →L[ℝ] ℂ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_apply]
      cont := continuous_apply_apply i j }
  have h_eval := evalCLM.integral_comp_comm (integrableOn_gamma_integrand hA)
  have h_lhs : gamma A i j = evalCLM (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • cpow t (A - 1)) := by
    rw [gamma_eq_integral hA]; rfl
  rw [h_lhs, ← h_eval]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  change (Real.exp (-t) • cpow t (A - 1)) i j = _
  simp [Matrix.smul_apply, Complex.real_smul]

private lemma ascPochhammer_eval_eq_prod (z : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval z = ∏ j ∈ Finset.range n, (z + (j : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

private lemma gammaSeq_tendstoUniformlyOn {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ {z : ℂ | 0 < z.re}) :
    TendstoUniformlyOn (fun (m : ℕ) (z : ℂ) ↦ Complex.GammaSeq z m) Complex.Gamma atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  obtain ⟨δ, M, hδ, hδM, hbounds⟩ := compact_re_bounds hK hKne hKU
  have hM : 0 < M := hδ.trans_le hδM
  let w : ℝ → ℝ := fun t ↦ Real.exp (-t) * (if t ≤ 1 then t ^ (δ - 1) else t ^ (M - 1))
  have hw_int : Integrable w (volume.restrict (Set.Ioi 0)) :=
    integrableOn_gamma_window_bound hδ hM
  let F : ℕ → ℝ → ℝ := fun m t ↦
    (Real.exp (-t) - Set.indicator (Set.Ioc 0 (m : ℝ)) (fun x ↦ (1 - x / m) ^ m) t) *
      (if t ≤ 1 then t ^ (δ - 1) else t ^ (M - 1))
  have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F m) (volume.restrict (Set.Ioi 0)) := fun m ↦ by
    have h1 : AEStronglyMeasurable
        (fun t : ℝ ↦ Real.exp (-t) -
          Set.indicator (Set.Ioc 0 (m : ℝ)) (fun x ↦ (1 - x / m) ^ m) t)
        (volume.restrict (Set.Ioi 0)) :=
      (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.sub
        ((by fun_prop : Continuous fun x : ℝ ↦ (1 - x / m) ^ m).aestronglyMeasurable.indicator
          measurableSet_Ioc)
    have h2 : AEStronglyMeasurable (fun t : ℝ ↦ if t ≤ 1 then t ^ (δ - 1) else t ^ (M - 1))
        (volume.restrict (Set.Ioi 0)) :=
      (Measurable.ite measurableSet_Iic (measurable_id.pow_const _)
        (measurable_id.pow_const _)).aestronglyMeasurable
    exact h1.mul h2
  have hF_bound : ∀ m : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖F m t‖ ≤ w t :=
    fun m ↦ (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      have ht0 : 0 < t := ht
      have hW0 : 0 ≤ (if t ≤ 1 then t ^ (δ - 1) else t ^ (M - 1)) := by
        split_ifs <;> exact Real.rpow_nonneg ht0.le _
      have hcoeff0 : 0 ≤ Real.exp (-t) -
          Set.indicator (Set.Ioc 0 (m : ℝ)) (fun x ↦ (1 - x / m) ^ m) t := by
        by_cases hmem : t ∈ Set.Ioc 0 (m : ℝ)
        · rw [Set.indicator_of_mem hmem, sub_nonneg]
          exact Real.one_sub_div_pow_le_exp_neg hmem.2
        · rw [Set.indicator_of_notMem hmem, sub_zero]
          exact (Real.exp_pos _).le
      have hcoeff_le : Real.exp (-t) -
          Set.indicator (Set.Ioc 0 (m : ℝ)) (fun x ↦ (1 - x / m) ^ m) t ≤ Real.exp (-t) := by
        refine sub_le_self _ ?_
        by_cases hmem : t ∈ Set.Ioc 0 (m : ℝ)
        · rw [Set.indicator_of_mem hmem]
          refine pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hmem.2 (Nat.cast_nonneg m))) m
        · rw [Set.indicator_of_notMem hmem]
      dsimp only [F, w]
      rw [Real.norm_of_nonneg (mul_nonneg hcoeff0 hW0)]
      exact mul_le_mul_of_nonneg_right hcoeff_le hW0
  have hFm_int : ∀ m : ℕ, Integrable (F m) (volume.restrict (Set.Ioi 0)) := fun m ↦
    hw_int.mono' (hF_meas m) (hF_bound m)
  have hE_lim : Tendsto (fun m : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), F m t) atTop (𝓝 0) := by
    have hF_pt : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Tendsto (fun m : ℕ ↦ F m t) atTop (𝓝 0) := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      have hpow_lim : Tendsto
          (fun m : ℕ ↦ Set.indicator (Set.Ioc 0 (m : ℝ)) (fun x ↦ (1 - x / m) ^ m) t)
          atTop (𝓝 (Real.exp (-t))) := by
        refine Tendsto.congr' (f₁ := fun m : ℕ ↦ (1 - t / m) ^ m) ?_ ?_
        · filter_upwards [eventually_ge_atTop (Nat.ceil t)] with m hm
          exact (Set.indicator_of_mem (s := Set.Ioc 0 (m : ℝ))
            ⟨ht0, (Nat.le_ceil t).trans (by exact_mod_cast hm)⟩
            (fun x ↦ (1 - x / (m : ℝ)) ^ m)).symm
        · convert Real.tendsto_one_add_div_pow_exp (-t) using 1
          ext m
          rw [neg_div, ← sub_eq_add_neg]
      have hsub : Tendsto (fun m : ℕ ↦ Real.exp (-t) -
          Set.indicator (Set.Ioc 0 (m : ℝ)) (fun x ↦ (1 - x / m) ^ m) t) atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := Real.exp (-t))).sub hpow_lim
      have hprod :=
        hsub.mul (tendsto_const_nhds (x := if t ≤ 1 then t ^ (δ - 1) else t ^ (M - 1)))
      simpa [F] using hprod
    simpa using tendsto_integral_of_dominated_convergence w hF_meas hw_int hF_bound hF_pt
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 hE_lim).2 ε hε, eventually_ge_atTop 1] with m hm hm1 z hz
  obtain ⟨hz₁, hz₂⟩ := hbounds z hz
  have hz_pos : 0 < z.re := hδ.trans_le hz₁
  have hm0 : m ≠ 0 := by omega
  let f : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (z - 1)
  let g : ℝ → ℂ := Set.indicator (Set.Ioc 0 (m : ℝ))
    fun t ↦ (((1 - t / m) ^ m : ℝ) : ℂ) * (t : ℂ) ^ (z - 1)
  have hf_int : IntegrableOn f (Set.Ioi 0) := Complex.GammaIntegral_convergent hz_pos
  have hg_int_base : IntegrableOn
      (fun t : ℝ ↦ (((1 - t / m) ^ m : ℝ) : ℂ) * (t : ℂ) ^ (z - 1)) (Set.Ioc 0 (m : ℝ)) := by
    have hint_cpow : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (z - 1)) volume 0 (m : ℝ) :=
      intervalIntegral.intervalIntegrable_cpow' (by
        rwa [Complex.sub_re, Complex.one_re, ← zero_sub, sub_lt_sub_iff_right])
    have hcont_m : Continuous fun t : ℝ ↦ (((1 - t / m) ^ m : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((continuous_const.sub (continuous_id.div_const (m : ℝ))).pow m)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg m)).mp
      (hint_cpow.continuousOn_mul hcont_m.continuousOn)
  have hsub_m : Set.Ioc (0 : ℝ) (m : ℝ) ⊆ Set.Ioi (0 : ℝ) := Set.Ioc_subset_Ioi_self
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    dsimp only [g]
    rwa [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet,
      Set.inter_eq_left.mpr hsub_m]
  have hg_eq : Complex.GammaSeq z m = ∫ t in Set.Ioi (0 : ℝ), g t := by
    dsimp only [g]
    rw [Complex.GammaSeq_eq_approx_Gamma_integral hz_pos hm0,
      intervalIntegral.integral_of_le (Nat.cast_nonneg m),
      MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub_m]
  have hdiff : Complex.Gamma z - Complex.GammaSeq z m = ∫ t in Set.Ioi (0 : ℝ), (f t - g t) := by
    rw [Complex.Gamma_eq_integral hz_pos, Complex.GammaIntegral, hg_eq,
      ← integral_sub hf_int hg_int]
  have hnorm_le : ‖Complex.Gamma z - Complex.GammaSeq z m‖ ≤ ∫ t in Set.Ioi (0 : ℝ), F m t := by
    rw [hdiff]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ (hFm_int m) ?_)
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ norm_nonneg _
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      have hsub_eq : f t - g t =
          ((Real.exp (-t) -
            Set.indicator (Set.Ioc 0 (m : ℝ)) (fun x ↦ (1 - x / m) ^ m) t : ℝ) : ℂ) *
            (t : ℂ) ^ (z - 1) := by
        by_cases hmem : t ∈ Set.Ioc 0 (m : ℝ)
        · simp [f, g, Set.indicator_of_mem hmem, sub_mul]
        · simp [f, g, Set.indicator_of_notMem hmem]
      have hcoeff0 : 0 ≤ Real.exp (-t) -
          Set.indicator (Set.Ioc 0 (m : ℝ)) (fun x ↦ (1 - x / m) ^ m) t := by
        by_cases hmem : t ∈ Set.Ioc 0 (m : ℝ)
        · rw [Set.indicator_of_mem hmem, sub_nonneg]
          exact Real.one_sub_div_pow_le_exp_neg hmem.2
        · rw [Set.indicator_of_notMem hmem, sub_zero]; exact (Real.exp_pos _).le
      dsimp only [F]
      rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff0,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re]
      refine mul_le_mul_of_nonneg_left ?_ hcoeff0
      split_ifs with ht1
      · exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
      · exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ht1) (by linarith)
  rw [Complex.dist_eq]
  exact hnorm_le.trans_lt hm

private lemma pochhammer_gamma_limit_tendstoUniformlyOn {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ {z : ℂ | 0 < z.re}) :
    TendstoUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        ((n - 1).factorial : ℂ) * ((ascPochhammer ℂ n).eval z)⁻¹ * (n : ℂ) ^ z)
      Complex.Gamma atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  have hG_bdd : ∃ G : ℝ, 0 ≤ G ∧ ∀ z ∈ K, ‖Complex.Gamma z‖ ≤ G := by
    have hcont : ContinuousOn Complex.Gamma K := fun z hz ↦
      (Complex.differentiableAt_Gamma z fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        have hz0 : 0 < z.re := hKU hz
        linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
    obtain ⟨G, hG⟩ := (hK.image_of_continuousOn hcont).isBounded.subset_closedBall 0
    refine ⟨max G 0, le_max_right _ _, fun z hz ↦ ?_⟩
    have := hG ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨G, hG0, hG⟩ := hG_bdd
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right _ _
  have hnorm_K : ∀ z ∈ K, ‖z‖ ≤ R₀ := fun z hz ↦ by
    have := hR hz
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hseq := Metric.tendstoUniformlyOn_iff.mp (gammaSeq_tendstoUniformlyOn hK hKU)
  have hlog : Tendsto (fun m : ℕ ↦ Real.log (((m + 1 : ℝ) / (m : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (m : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun m : ℕ ↦ Real.log (1 + (m : ℝ)⁻¹)) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    congr 1; field_simp
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ₁ : ℝ := ε / (2 * (G + 2))
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < min (ε / 2) 1 := lt_min (half_pos hε) zero_lt_one
  have hm_seq := (hseq (min (ε / 2) 1) hδ₂).and (eventually_ge_atTop 1)
  have hlog_sm : ∀ᶠ m : ℕ in atTop,
      |Real.log (((m + 1 : ℝ) / (m : ℝ)))| * R₀ ≤ min 1 (δ₁ / 2) := by
    have hlim : Tendsto (fun m : ℕ ↦ |Real.log (((m + 1 : ℝ) / (m : ℝ)))| * R₀) atTop (𝓝 0) := by
      simpa using (hlog.abs).mul_const R₀
    exact (tendsto_order.1 hlim).2 (min 1 (δ₁ / 2)) (lt_min zero_lt_one (half_pos hδ₁)) |>.mono
      fun _ h ↦ h.le
  have hshift : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun a ha ↦ by omega⟩
  filter_upwards [hshift.eventually (hm_seq.and hlog_sm), eventually_ge_atTop 2] with n hn hn2 z hz
  obtain ⟨⟨hseq_n, _⟩, hlog_n⟩ := hn
  set m : ℕ := n - 1
  have hm1 : 1 ≤ m := by omega
  have hn_eq : m + 1 = n := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  let r : ℝ := (m + 1 : ℝ) / (m : ℝ)
  have hr_pos : 0 < r := by positivity
  have hΦ_eq : ((n - 1).factorial : ℂ) * ((ascPochhammer ℂ n).eval z)⁻¹ * (n : ℂ) ^ z =
      (r : ℂ) ^ z * Complex.GammaSeq z m := by
    have hpow : (r : ℂ) ^ z * (m : ℂ) ^ z = (n : ℂ) ^ z := by
      rw [← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm_pos.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
        ← Complex.ofReal_log hr_pos.le, ← Complex.ofReal_log hm_pos.le,
        ← Complex.ofReal_log hn_pos.le,
        ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← Real.log_mul hr_pos.ne' hm_pos.ne']
      congr 3
      dsimp only [r]; rw [div_mul_cancel₀ _ hm_pos.ne', ← Nat.cast_add_one, hn_eq]
    rw [Complex.GammaSeq, ← ascPochhammer_eval_eq_prod z (m + 1), hn_eq]
    calc ((m.factorial : ℂ) * ((ascPochhammer ℂ n).eval z)⁻¹) * (n : ℂ) ^ z
        = ((r : ℂ) ^ z * (m : ℂ) ^ z) * (m.factorial : ℂ) *
            ((ascPochhammer ℂ n).eval z)⁻¹ := by rw [hpow]; ring
      _ = (r : ℂ) ^ z * ((m : ℂ) ^ z * (m.factorial : ℂ) / (ascPochhammer ℂ n).eval z) := by
          rw [div_eq_mul_inv]; ring
  have hGammaSeq_norm : ‖Complex.GammaSeq z m‖ ≤ G + 1 := by
    have h1 := hseq_n z hz
    rw [Complex.dist_eq] at h1
    calc ‖Complex.GammaSeq z m‖
        = ‖Complex.Gamma z - (Complex.Gamma z - Complex.GammaSeq z m)‖ := by ring_nf
      _ ≤ ‖Complex.Gamma z‖ + ‖Complex.Gamma z - Complex.GammaSeq z m‖ := norm_sub_le _ _
      _ ≤ G + 1 := add_le_add (hG z hz) (h1.le.trans (min_le_right _ _))
  have hr_norm : ‖(r : ℂ) ^ z - 1‖ ≤ δ₁ := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
      ← Complex.ofReal_log hr_pos.le]
    have hw_le : ‖(Real.log r : ℂ) * z‖ ≤ min 1 (δ₁ / 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hnorm_K z hz) (abs_nonneg _)).trans hlog_n
    calc ‖Complex.exp ((Real.log r : ℂ) * z) - 1‖
        ≤ 2 * ‖(Real.log r : ℂ) * z‖ :=
          Complex.norm_exp_sub_one_le (hw_le.trans (min_le_left _ _))
      _ ≤ 2 * (δ₁ / 2) := by gcongr; exact hw_le.trans (min_le_right _ _)
      _ = δ₁ := by ring
  rw [Complex.dist_eq, norm_sub_rev, hΦ_eq]
  have hsplit : (r : ℂ) ^ z * Complex.GammaSeq z m - Complex.Gamma z =
      ((r : ℂ) ^ z - 1) * Complex.GammaSeq z m + (Complex.GammaSeq z m - Complex.Gamma z) := by ring
  rw [hsplit]
  calc ‖((r : ℂ) ^ z - 1) * Complex.GammaSeq z m + (Complex.GammaSeq z m - Complex.Gamma z)‖
      ≤ ‖(r : ℂ) ^ z - 1‖ * ‖Complex.GammaSeq z m‖ + ‖Complex.GammaSeq z m - Complex.Gamma z‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ δ₁ * (G + 1) + ‖Complex.Gamma z - Complex.GammaSeq z m‖ := by
        rw [norm_sub_rev (Complex.GammaSeq z m)]; gcongr
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add_of_le_of_lt ?_ ?_
        · dsimp only [δ₁]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
        · simpa only [Complex.dist_eq] using (hseq_n z hz).trans_le (min_le_left _ _)
    _ = ε := add_halves ε

/-- Jódar–Cortés limit formula (Eq. (2.4)): for every positive-stable matrix `A : Matrix ι ι ℂ`,
$\Gamma(A) = \lim_{n \to \infty} (n - 1)! \, (A)_n^{-1} n^A$. -/
theorem tendsto_gamma_limit {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable) :
    Tendsto (fun n : ℕ ↦ ((n - 1).factorial : ℂ) • (pochhammer A n)⁻¹ * cpow n A)
      atTop (𝓝 (gamma A)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hAU : spectrum ℂ A ⊆ U := isPositiveStable_iff.mp hA
  let Φ : ℕ → ℂ → ℂ := fun n z ↦
    ((n - 1).factorial : ℂ) * ((ascPochhammer ℂ n).eval z)⁻¹ * (n : ℂ) ^ z
  have hne : ∀ n ≥ 1, ∀ z ∈ U, (ascPochhammer ℂ n).eval z ≠ 0 := fun n _ z hz ↦ by
    rw [ascPochhammer_eval_eq_prod, Finset.prod_ne_zero_iff]
    intro j _ hzero
    have hre := congrArg Complex.re hzero
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    have hz0 : 0 < z.re := hz
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hΦ : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (Φ n) U :=
    (eventually_ge_atTop 1).mono fun n hn ↦ by
      have hpoch : DifferentiableOn ℂ (fun z : ℂ ↦ ((ascPochhammer ℂ n).eval z)⁻¹) U :=
        fun z hz ↦ ((Polynomial.differentiableAt (p := ascPochhammer ℂ n) (x := z)).inv
          (hne n hn z hz)).differentiableWithinAt
      have hpow : DifferentiableOn ℂ (fun z : ℂ ↦ (n : ℂ) ^ z) U := by
        have heq : (fun z : ℂ ↦ (n : ℂ) ^ z) =
            fun z : ℂ ↦ Complex.exp ((Real.log n : ℂ) * z) := by
          ext z
          have hn_pos : (0 : ℝ) < n := by positivity
          rw [← Complex.ofReal_natCast n,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
            Complex.ofReal_log hn_pos.le]
        rw [heq]
        exact (Complex.differentiable_exp.comp
          ((differentiable_const _).mul differentiable_id)).differentiableOn
      exact (differentiableOn_const _ |>.mul hpoch).mul hpow
  have hΓ_diff : DifferentiableOn ℂ Complex.Gamma U := fun z hz ↦
    (Complex.differentiableAt_Gamma z fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      have hz0 : 0 < z.re := hz
      linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
  have hlim : Tendsto (fun n : ℕ ↦ holoCalc U (Φ n) A) atTop (𝓝 (gamma A)) := by
    rw [gamma_def, analyticCalc_eq_holoCalc hU hAU hΓ_diff]
    exact tendsto_holoCalc_of_tendstoUniformlyOn hU hAU hΦ hΓ_diff
      fun K hKU hK ↦ pochhammer_gamma_limit_tendstoUniformlyOn hK hKU
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hdiff_poch : DifferentiableOn ℂ (fun z : ℂ ↦ (ascPochhammer ℂ n).eval z) U :=
    (ascPochhammer ℂ n).differentiableOn
  have hdiff_inv : DifferentiableOn ℂ (fun z : ℂ ↦ ((ascPochhammer ℂ n).eval z)⁻¹) U :=
    fun z hz ↦ ((Polynomial.differentiableAt (p := ascPochhammer ℂ n) (x := z)).inv
      (hne n hn z hz)).differentiableWithinAt
  have hdiff_pow : DifferentiableOn ℂ (fun z : ℂ ↦ (n : ℂ) ^ z) U := by
    have heq : (fun z : ℂ ↦ (n : ℂ) ^ z) = fun z : ℂ ↦ Complex.exp ((Real.log n : ℂ) * z) := by
      ext z
      have hn_pos : (0 : ℝ) < n := by positivity
      rw [← Complex.ofReal_natCast n,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
        Complex.ofReal_log hn_pos.le]
    rw [heq]
    exact (Complex.differentiable_exp.comp
      ((differentiable_const _).mul differentiable_id)).differentiableOn
  have hprod_one : pochhammer A n *
      holoCalc U (fun z : ℂ ↦ ((ascPochhammer ℂ n).eval z)⁻¹) A = 1 := by
    rw [pochhammer_eq_analyticCalc, analyticCalc_eq_holoCalc hU hAU hdiff_poch,
      ← holoCalc_mul hU hAU hdiff_poch hdiff_inv,
      holoCalc_congr hU hAU (fun z hz ↦ mul_inv_cancel₀ (hne n hn z hz)), holoCalc_one hU hAU]
  have hinv_eq : holoCalc U (fun z : ℂ ↦ ((ascPochhammer ℂ n).eval z)⁻¹) A = (pochhammer A n)⁻¹ :=
    (Matrix.inv_eq_right_inv hprod_one).symm
  have hΦ_split : Φ n = fun z : ℂ ↦
      ((n - 1).factorial : ℂ) * (((ascPochhammer ℂ n).eval z)⁻¹ * (n : ℂ) ^ z) := by
    ext z; dsimp only [Φ]; ring
  have hcp_n : holoCalc U (fun z : ℂ ↦ (n : ℂ) ^ z) A = cpow n A := by
    have heq : (fun z : ℂ ↦ (n : ℂ) ^ z) = fun z : ℂ ↦ ((n : ℝ) : ℂ) ^ z := by
      ext z; rw [Complex.ofReal_natCast]
    dsimp only [U]
    rw [heq]
    exact holoCalc_cpow hA (Nat.cast_pos.mpr (by omega))
  rw [hΦ_split, holoCalc_smul U _ _ A, holoCalc_mul hU hAU hdiff_inv hdiff_pow, hinv_eq,
    hcp_n, ← smul_mul_assoc]

end Matrix
