/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import TauCeti.Analysis.CompletelyMonotone.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

/-!
# Pollard's Complete Monotonicity and Integer-Order Evaluations for Mittag-Leffler Functions

Establishes analytic properties of the one- and two-parameter Mittag-Leffler functions
$E_\alpha$ and $E_{\alpha, \alpha}$ on the real line using standard Lean axioms:

- the derivative identity $\alpha E_\alpha'(x) = E_{\alpha, \alpha}(x)$ for $\alpha > 0$;
- Pollard's complete monotonicity theorem (1948) for $x \mapsto E_\alpha(-x)$ when
  $0 < \alpha \le 1$, together with strict positivity of $E_\alpha(-x)$ and
  $E_{\alpha, \alpha}(-x)$ on $\mathbb{R}$;
- explicit closed-form formulas for $E_3(-x^3)$ and $E_4(-x^4)$ and the $\alpha = 3$ boundary
  kernel evaluation showing the failure of the cosine formula beyond $\alpha = 2$.

## Main declarations

- `Real.hasDerivAt_mittagLefflerOne`, `Real.mul_deriv_mittagLefflerOne`: derivative identity
  $\alpha E_\alpha'(x) = E_{\alpha, \alpha}(x)$.
- `Real.isCompletelyMonotone_mittagLefflerOne_neg`, `Real.mittagLefflerOne_neg_pos`,
  `Real.mittagLeffler_self_neg_nonneg`, `Real.mittagLeffler_self_neg_pos`: Pollard's complete
  monotonicity theorem and positivity corollaries.
- `Real.mittagLefflerOne_three_neg_cube`, `Real.mittagLefflerOne_four_neg_pow_four`,
  `Real.integral_mittagLeffler_kernel_three_zero`: explicit integer-order evaluations.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Real

/-! ### Derivative Identity -/

/-- Derivative of the one-parameter Mittag-Leffler function: for $\alpha > 0$ and
$x \in \mathbb{R}$, $\frac{\mathrm{d}}{\mathrm{d}x} E_\alpha(x) = E_{\alpha, \alpha}(x) / \alpha$.
-/
theorem hasDerivAt_mittagLefflerOne {α : ℝ} (hα : 0 < α) (x : ℝ) :
    HasDerivAt (Real.mittagLefflerOne α) (Real.mittagLeffler α α x / α) x := by
  have hd : HasDerivAt (Real.mittagLefflerOne α) (Real.prabhakar α (α + 1) 2 x) x := by
    rw [show Real.mittagLefflerOne α = Real.mittagLeffler α 1 from
      funext fun y ↦ Real.mittagLefflerOne_def α y]
    exact Real.hasDerivAt_mittagLeffler hα 1 x
  refine hd.congr_deriv ?_
  by_cases hx : x = 0
  · subst hx
    rw [Real.prabhakar_zero, Real.mittagLeffler_zero, Real.Gamma_add_one hα.ne', mul_inv,
      div_eq_mul_inv, mul_comm]
  · have h1 := Real.sub_one_mul_prabhakar_add hα 1 1 x
    have h2 := Real.mul_mittagLeffler_add_left hα 0 x
    rw [sub_self, zero_mul, zero_add, mul_one, one_add_one_eq_two,
      Real.prabhakar_one_gamma] at h1
    rw [add_zero, Real.Gamma_zero, inv_zero, sub_zero] at h2
    have h3 : α * x * Real.prabhakar α (α + 1) 2 x = x * Real.mittagLeffler α α x :=
      h1.trans h2.symm
    have h4 : α * Real.prabhakar α (α + 1) 2 x = Real.mittagLeffler α α x := by
      apply mul_right_cancel₀ hx
      linarith
    rw [← h4, mul_div_cancel_left₀ _ hα.ne']

/-- Scaled derivative identity $\alpha E_\alpha'(x) = E_{\alpha, \alpha}(x)$ for $\alpha > 0$. -/
theorem mul_deriv_mittagLefflerOne {α : ℝ} (hα : 0 < α) (x : ℝ) :
    α * deriv (Real.mittagLefflerOne α) x = Real.mittagLeffler α α x := by
  rw [(hasDerivAt_mittagLefflerOne hα x).deriv, mul_div_cancel₀ _ hα.ne']

/-! ### Pollard's Complete Monotonicity Theorem -/

private noncomputable def pollardBaseMeasure (α : ℝ) : Measure ℝ≥0 :=
  TauCeti.bernsteinMeasure (fun s : ℝ ↦ Real.exp (-1 * s ^ α))

private lemma pollard_isCCM {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun s : ℝ ↦ Real.exp (-1 * s ^ α)) :=
  TauCeti.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow zero_le_one hα0.le hα1

private lemma pollard_base_isProb {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsProbabilityMeasure (pollardBaseMeasure α) := by
  refine TauCeti.isProbabilityMeasure_bernsteinMeasure (pollard_isCCM hα0 hα1) ?_
  simp [Real.zero_rpow hα0.ne']

private lemma pollard_base_laplace {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    (∫ u : ℝ≥0, Real.exp (-(s * (u : ℝ))) ∂pollardBaseMeasure α) = Real.exp (-(s ^ α)) := by
  have h := TauCeti.laplaceTransform_bernsteinMeasure (pollard_isCCM hα0 hα1) hs
  rw [TauCeti.laplaceTransform_apply] at h
  simpa [pollardBaseMeasure] using h

private lemma pollard_base_singleton_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    pollardBaseMeasure α {0} = 0 := by
  have : IsProbabilityMeasure (pollardBaseMeasure α) := pollard_base_isProb hα0 hα1
  have hle : ∀ s : ℝ, 0 < s → (pollardBaseMeasure α).real {0} ≤ Real.exp (-(s ^ α)) := by
    intro s hs
    have hint : Integrable (fun u : ℝ≥0 ↦ Real.exp (-(s * (u : ℝ)))) (pollardBaseMeasure α) := by
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
      filter_upwards with u
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith [u.coe_nonneg])
    have hset : (pollardBaseMeasure α).real {0} =
        ∫ u in ({0} : Set ℝ≥0), Real.exp (-(s * (u : ℝ))) ∂pollardBaseMeasure α := by
      calc (pollardBaseMeasure α).real {0}
          = ∫ _ in ({0} : Set ℝ≥0), (1 : ℝ) ∂pollardBaseMeasure α := by
              rw [setIntegral_const, smul_eq_mul, mul_one]
        _ = ∫ u in ({0} : Set ℝ≥0), Real.exp (-(s * (u : ℝ))) ∂pollardBaseMeasure α :=
              setIntegral_congr_fun (measurableSet_singleton 0) fun u hu ↦ by
                rw [mem_singleton_iff.mp hu]; simp
    rw [hset, ← pollard_base_laplace hα0 hα1 hs.le]
    exact setIntegral_le_integral hint (Eventually.of_forall fun u ↦ (Real.exp_pos _).le)
  have hlim : Tendsto (fun s : ℝ ↦ Real.exp (-(s ^ α))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_rpow_atTop hα0))
  have hreal0 : (pollardBaseMeasure α).real {0} ≤ 0 :=
    ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun s hs ↦ hle s (by linarith)⟩)
  have hreal_eq : (pollardBaseMeasure α).real {0} = 0 :=
    le_antisymm hreal0 measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal_eq

private lemma pollard_base_lintegral_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {γ : ℝ} (hγ : 0 < γ) :
    (∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ (-γ)) ∂pollardBaseMeasure α) =
      ENNReal.ofReal (Real.Gamma (γ / α) / (α * Real.Gamma γ)) := by
  have : IsProbabilityMeasure (pollardBaseMeasure α) := pollard_base_isProb hα0 hα1
  have hG_pos : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  have hae_pos : ∀ᵐ u : ℝ≥0 ∂pollardBaseMeasure α, 0 < (u : ℝ) := by
    have h0 : pollardBaseMeasure α {u : ℝ≥0 | ¬ 0 < (u : ℝ)} = 0 := by
      have hsub : {u : ℝ≥0 | ¬ 0 < (u : ℝ)} = {0} := by
        ext u; simp [NNReal.coe_pos, pos_iff_ne_zero]
      rw [hsub]; exact pollard_base_singleton_zero hα0 hα1
    exact ae_iff.mpr h0
  have hinner : ∀ᵐ u : ℝ≥0 ∂pollardBaseMeasure α,
      ENNReal.ofReal ((u : ℝ) ^ (-γ) * Real.Gamma γ) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (γ - 1) * Real.exp (-(s * (u : ℝ)))) := by
    filter_upwards [hae_pos] with u hu
    have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi hγ hu
    rw [one_div, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le] at hgam
    have hint : IntegrableOn (fun s : ℝ ↦ s ^ (γ - 1) * Real.exp (-((u : ℝ) * s))) (Ioi 0) := by
      have hsc : IntegrableOn (fun s : ℝ ↦ Real.exp (-((u : ℝ) * s)) * ((u : ℝ) * s) ^ (γ - 1))
          (Ioi 0) :=
        ((integrableOn_Ioi_comp_mul_left_iff
          (fun w : ℝ ↦ Real.exp (-w) * w ^ (γ - 1)) 0 hu).mpr
          (by simpa [mul_zero] using Real.GammaIntegral_convergent hγ))
      refine IntegrableOn.congr_fun (hsc.const_mul ((u : ℝ) ^ (-(γ - 1)))) (fun s hs ↦ ?_)
        measurableSet_Ioi
      have hs0 : 0 < s := mem_Ioi.mp hs
      rw [Real.mul_rpow hu.le hs0.le]
      have hcancel : (u : ℝ) ^ (-(γ - 1)) * (u : ℝ) ^ (γ - 1) = 1 := by
        rw [← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero]
      linear_combination s ^ (γ - 1) * Real.exp (-((u : ℝ) * s)) * hcancel
    rw [← hgam, ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hs).le _) (Real.exp_pos _).le)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [mul_comm s (u : ℝ)]
  have hmul : ENNReal.ofReal (Real.Gamma γ) *
      (∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ (-γ)) ∂pollardBaseMeasure α) =
      ∫⁻ u : ℝ≥0, (∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ (γ - 1) * Real.exp (-(s * (u : ℝ))))) ∂pollardBaseMeasure α := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_pos, hinner] with u _ heq
    rw [← ENNReal.ofReal_mul hG_pos.le, mul_comm (Real.Gamma γ), heq]
  have hmeas_prod : AEMeasurable
      (fun p : ℝ≥0 × ℝ ↦ ENNReal.ofReal (p.2 ^ (γ - 1) * Real.exp (-(p.2 * (p.1 : ℝ)))))
      ((pollardBaseMeasure α).prod (volume.restrict (Ioi 0))) := by
    refine Measurable.aemeasurable ?_
    exact ENNReal.continuous_ofReal.measurable.comp
      ((measurable_snd.pow_const (γ - 1)).mul
        (Real.continuous_exp.measurable.comp
          (measurable_snd.mul (NNReal.continuous_coe.measurable.comp measurable_fst)).neg))
  rw [lintegral_lintegral_swap hmeas_prod] at hmul
  have hlap_en : ∀ s ∈ Ioi (0 : ℝ),
      (∫⁻ u : ℝ≥0, ENNReal.ofReal (s ^ (γ - 1) * Real.exp (-(s * (u : ℝ))))
        ∂pollardBaseMeasure α) =
      ENNReal.ofReal (s ^ (γ - 1) * Real.exp (-(s ^ α))) := by
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hint : Integrable (fun u : ℝ≥0 ↦ Real.exp (-(s * (u : ℝ)))) (pollardBaseMeasure α) := by
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
      filter_upwards with u
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith [u.coe_nonneg])
    have h1 : (∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (-(s * (u : ℝ)))) ∂pollardBaseMeasure α) =
        ENNReal.ofReal (Real.exp (-(s ^ α))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
        pollard_base_laplace hα0 hα1 hs0.le]
    have hs_nn : 0 ≤ s ^ (γ - 1) := Real.rpow_nonneg hs0.le _
    calc (∫⁻ u : ℝ≥0, ENNReal.ofReal (s ^ (γ - 1) * Real.exp (-(s * (u : ℝ))))
            ∂pollardBaseMeasure α)
        = ∫⁻ u : ℝ≥0, ENNReal.ofReal (s ^ (γ - 1)) *
            ENNReal.ofReal (Real.exp (-(s * (u : ℝ)))) ∂pollardBaseMeasure α := by
            congr 1; ext u; exact ENNReal.ofReal_mul hs_nn
      _ = ENNReal.ofReal (s ^ (γ - 1)) * ENNReal.ofReal (Real.exp (-(s ^ α))) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1]
      _ = ENNReal.ofReal (s ^ (γ - 1) * Real.exp (-(s ^ α))) :=
            (ENNReal.ofReal_mul hs_nn).symm
  rw [setLIntegral_congr_fun measurableSet_Ioi hlap_en] at hmul
  have houter_val : (∫ s in Ioi (0 : ℝ), s ^ (γ - 1) * Real.exp (-(s ^ α))) =
      (1 / α) * Real.Gamma (γ / α) := by
    simpa [sub_add_cancel] using integral_rpow_mul_exp_neg_rpow hα0 (show -1 < γ - 1 by linarith)
  have houter_pos : 0 < (1 / α) * Real.Gamma (γ / α) :=
    mul_pos (one_div_pos.mpr hα0) (Real.Gamma_pos_of_pos (div_pos hγ hα0))
  have houter_int : IntegrableOn (fun s : ℝ ↦ s ^ (γ - 1) * Real.exp (-(s ^ α))) (Ioi 0) := by
    by_contra hnot
    rw [integral_undef hnot] at houter_val
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal houter_int
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hs).le _) (Real.exp_pos _).le), houter_val] at hmul
  have hG_ne0 : ENNReal.ofReal (Real.Gamma γ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hG_pos).ne'
  have hdiv : ENNReal.ofReal ((1 / α) * Real.Gamma (γ / α)) =
      ENNReal.ofReal (Real.Gamma γ) *
        ENNReal.ofReal (Real.Gamma (γ / α) / (α * Real.Gamma γ)) := by
    rw [← ENNReal.ofReal_mul hG_pos.le]
    congr 1
    field_simp [hα0.ne', hG_pos.ne']
  rw [hdiv] at hmul
  exact (ENNReal.mul_right_inj hG_ne0 ENNReal.ofReal_ne_top).mp hmul

private noncomputable def pollardInvMap (α : ℝ) (u : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal ((u : ℝ) ^ (-α))

private lemma measurable_pollardInvMap (α : ℝ) : Measurable (pollardInvMap α) :=
  ((NNReal.continuous_coe.measurable).pow_const (-α)).real_toNNReal

private noncomputable def pollardMeasure (α : ℝ) : Measure ℝ≥0 :=
  (pollardBaseMeasure α).map (pollardInvMap α)

private lemma pollardMeasure_isProb {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsProbabilityMeasure (pollardMeasure α) := by
  have : IsProbabilityMeasure (pollardBaseMeasure α) := pollard_base_isProb hα0 hα1
  exact ⟨by
    rw [pollardMeasure, Measure.map_apply (measurable_pollardInvMap α) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

private lemma pollardMeasure_singleton_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    pollardMeasure α {0} = 0 := by
  rw [pollardMeasure, Measure.map_apply (measurable_pollardInvMap α) (measurableSet_singleton 0)]
  have hpre : pollardInvMap α ⁻¹' {0} = {0} := by
    ext u
    simp only [mem_preimage, mem_singleton_iff, pollardInvMap]
    constructor
    · intro h
      by_contra hu
      have hpos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
      have hr : 0 < (u : ℝ) ^ (-α) := Real.rpow_pos_of_pos hpos (-α)
      have hne : Real.toNNReal ((u : ℝ) ^ (-α)) ≠ 0 := by
        intro h0; exact hr.ne' (Real.toNNReal_eq_zero.mp h0 |> le_antisymm <| hr.le)
      exact hne h
    · intro h
      subst h
      simp [Real.zero_rpow (neg_ne_zero.mpr hα0.ne')]
  rw [hpre]
  exact pollard_base_singleton_zero hα0 hα1

private lemma pollardMeasure_lintegral_pow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    (∫⁻ v : ℝ≥0, ENNReal.ofReal ((v : ℝ) ^ k) ∂pollardMeasure α) =
      ENNReal.ofReal ((k.factorial : ℝ) / Real.Gamma (α * (k : ℝ) + 1)) := by
  have : IsProbabilityMeasure (pollardBaseMeasure α) := pollard_base_isProb hα0 hα1
  have hm : Measurable (fun v : ℝ≥0 ↦ ENNReal.ofReal ((v : ℝ) ^ k)) :=
    ENNReal.continuous_ofReal.measurable.comp ((NNReal.continuous_coe.measurable).pow_const k)
  rw [pollardMeasure, lintegral_map hm (measurable_pollardInvMap α)]
  cases k with
  | zero =>
    simp [Real.Gamma_one, measure_univ]
  | succ n =>
    have hfun : (fun u : ℝ≥0 ↦ ENNReal.ofReal (((pollardInvMap α u : ℝ≥0) : ℝ) ^ (n + 1))) =
        fun u : ℝ≥0 ↦ ENNReal.ofReal ((u : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α))) := by
      ext u
      dsimp only [pollardInvMap]
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg u.coe_nonneg _), ← Real.rpow_natCast,
        ← Real.rpow_mul u.coe_nonneg]
      congr 2; ring
    rw [hfun, pollard_base_lintegral_rpow hα0 hα1 (by positivity)]
    congr 1
    have hdiv_eq : ((n + 1 : ℕ) : ℝ) * α / α = (n : ℝ) + 1 := by
      field_simp [hα0.ne']; push_cast; ring
    have hpos : 0 < α * ((n + 1 : ℕ) : ℝ) := by positivity
    rw [hdiv_eq, Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hpos.ne',
      Nat.factorial_succ, Nat.cast_mul, mul_comm α ((n + 1 : ℕ) : ℝ)]
    have hG_ne : Real.Gamma (((n + 1 : ℕ) : ℝ) * α) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hα0.ne', hG_ne, hn1_ne]

private lemma pollardMeasure_integrable_pow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    Integrable (fun v : ℝ≥0 ↦ (v : ℝ) ^ k) (pollardMeasure α) := by
  refine ⟨(Continuous.aestronglyMeasurable (by fun_prop)), ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : (fun v : ℝ≥0 ↦ ‖(v : ℝ) ^ k‖ₑ) = fun v : ℝ≥0 ↦ ENNReal.ofReal ((v : ℝ) ^ k) := by
    ext v
    rw [Real.eNorm_eq_ofReal (pow_nonneg v.coe_nonneg k)]
  rw [hnorm, pollardMeasure_lintegral_pow hα0 hα1 k]
  exact ENNReal.ofReal_lt_top

private lemma pollardMeasure_integral_pow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    (∫ v : ℝ≥0, (v : ℝ) ^ k ∂pollardMeasure α) =
      (k.factorial : ℝ) / Real.Gamma (α * (k : ℝ) + 1) := by
  have hint := pollardMeasure_integrable_pow hα0 hα1 k
  have h1 := ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun v ↦ pow_nonneg v.coe_nonneg k)
  rw [pollardMeasure_lintegral_pow hα0 hα1 k] at h1
  have hnn_l : 0 ≤ ∫ v : ℝ≥0, (v : ℝ) ^ k ∂pollardMeasure α :=
    integral_nonneg fun v ↦ pow_nonneg v.coe_nonneg k
  have hnn_r : 0 ≤ (k.factorial : ℝ) / Real.Gamma (α * (k : ℝ) + 1) :=
    div_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos (by positivity)).le
  exact (ENNReal.ofReal_eq_ofReal_iff hnn_l hnn_r).mp h1

private lemma summable_pow_div_Gamma_add_one {α : ℝ} (hα : 0 < α) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ R ^ k / Real.Gamma (α * (k : ℝ) + 1) := by
  have hc := Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα) 1 hR
  refine hc.congr fun k ↦ ?_
  have hG : 0 < Real.Gamma (α * (k : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hcast : ((α : ℂ) * (k : ℂ) + 1) = ((α * (k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hG.le]

private lemma pollardMeasure_integrable_exp_mul {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (c : ℝ) :
    Integrable (fun v : ℝ≥0 ↦ Real.exp (c * (v : ℝ))) (pollardMeasure α) := by
  refine ⟨Continuous.aestronglyMeasurable (by fun_prop), ?_⟩
  rw [HasFiniteIntegral]
  have hle : (fun v : ℝ≥0 ↦ ‖Real.exp (c * (v : ℝ))‖ₑ) ≤
      fun v : ℝ≥0 ↦ ∑' k : ℕ, ENNReal.ofReal ((|c| ^ k / (k.factorial : ℝ)) * (v : ℝ) ^ k) := by
    intro v
    dsimp only
    rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
    have hexp_le : Real.exp (c * (v : ℝ)) ≤ Real.exp (|c| * (v : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self c) v.coe_nonneg)
    refine (ENNReal.ofReal_le_ofReal hexp_le).trans ?_
    have hsum : HasSum (fun k : ℕ ↦ (|c| ^ k / (k.factorial : ℝ)) * (v : ℝ) ^ k)
        (Real.exp (|c| * (v : ℝ))) := by
      have h0 := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (|c| * (v : ℝ)))
      rw [← Real.exp_eq_exp_ℝ] at h0
      refine h0.congr_fun fun k ↦ ?_
      rw [mul_pow, div_mul_eq_mul_div]
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (div_nonneg (pow_nonneg (abs_nonneg c) k) (Nat.cast_nonneg _))
        (pow_nonneg v.coe_nonneg k)) hsum.summable]
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  have hm_k : ∀ k : ℕ, AEMeasurable
      (fun v : ℝ≥0 ↦ ENNReal.ofReal ((|c| ^ k / (k.factorial : ℝ)) * (v : ℝ) ^ k))
      (pollardMeasure α) := fun k ↦
    (ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.mul ((NNReal.continuous_coe.measurable).pow_const k))).aemeasurable
  rw [lintegral_tsum hm_k]
  have hterm : ∀ k : ℕ,
      (∫⁻ v : ℝ≥0, ENNReal.ofReal ((|c| ^ k / (k.factorial : ℝ)) * (v : ℝ) ^ k)
        ∂pollardMeasure α) = ENNReal.ofReal (|c| ^ k / Real.Gamma (α * (k : ℝ) + 1)) := by
    intro k
    have hc_nn : 0 ≤ |c| ^ k / (k.factorial : ℝ) :=
      div_nonneg (pow_nonneg (abs_nonneg c) k) (Nat.cast_nonneg _)
    calc (∫⁻ v : ℝ≥0, ENNReal.ofReal ((|c| ^ k / (k.factorial : ℝ)) * (v : ℝ) ^ k)
            ∂pollardMeasure α)
        = ∫⁻ v : ℝ≥0, ENNReal.ofReal (|c| ^ k / (k.factorial : ℝ)) *
            ENNReal.ofReal ((v : ℝ) ^ k) ∂pollardMeasure α := by
            congr 1; ext v; exact ENNReal.ofReal_mul hc_nn
      _ = ENNReal.ofReal (|c| ^ k / (k.factorial : ℝ)) *
            ENNReal.ofReal ((k.factorial : ℝ) / Real.Gamma (α * (k : ℝ) + 1)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              pollardMeasure_lintegral_pow hα0 hα1 k]
      _ = ENNReal.ofReal (|c| ^ k / Real.Gamma (α * (k : ℝ) + 1)) := by
            rw [← ENNReal.ofReal_mul hc_nn]
            congr 1
            have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
            field_simp [hfac]
  simp_rw [hterm]
  have hs := summable_pow_div_Gamma_add_one hα0 (abs_nonneg c)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ div_nonneg (pow_nonneg (abs_nonneg c) k)
    (Real.Gamma_pos_of_pos (by positivity)).le) hs]
  exact ENNReal.ofReal_lt_top

private lemma pollardMeasure_integral_exp_neg_mul {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    (∫ v : ℝ≥0, Real.exp (-(x * (v : ℝ))) ∂pollardMeasure α) = Real.mittagLefflerOne α (-x) := by
  let F : ℕ → ℝ≥0 → ℝ := fun k v ↦ ((-x) ^ k / (k.factorial : ℝ)) * (v : ℝ) ^ k
  have hF_int : ∀ k : ℕ, Integrable (F k) (pollardMeasure α) := fun k ↦
    (pollardMeasure_integrable_pow hα0 hα1 k).const_mul _
  have hF_norm : ∀ k : ℕ, (∫ v : ℝ≥0, ‖F k v‖ ∂pollardMeasure α) =
      |x| ^ k / Real.Gamma (α * (k : ℝ) + 1) := by
    intro k
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hnorm : (fun v : ℝ≥0 ↦ ‖F k v‖) =
        fun v : ℝ≥0 ↦ (|x| ^ k / (k.factorial : ℝ)) * (v : ℝ) ^ k := by
      ext v
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, Nat.abs_cast,
        abs_of_nonneg (pow_nonneg v.coe_nonneg k)]
    rw [hnorm, integral_const_mul, pollardMeasure_integral_pow hα0 hα1 k]
    field_simp [hfac]
  have hsum_norm : Summable fun k : ℕ ↦ ∫ v : ℝ≥0, ‖F k v‖ ∂pollardMeasure α := by
    simp_rw [hF_norm]
    exact summable_pow_div_Gamma_add_one hα0 (abs_nonneg x)
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have hF_sum : ∀ v : ℝ≥0, (∑' k : ℕ, F k v) = Real.exp (-(x * (v : ℝ))) := by
    intro v
    have h0 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (-(x * (v : ℝ)))
    rw [← Real.exp_eq_exp_ℝ] at h0
    refine (h0.congr_fun fun k ↦ ?_).tsum_eq
    dsimp only [F]
    rw [show -(x * (v : ℝ)) = (-x) * (v : ℝ) by ring, mul_pow, div_mul_eq_mul_div]
  simp_rw [hF_sum] at htsum
  have hF_eval : ∀ k : ℕ, (∫ v : ℝ≥0, F k v ∂pollardMeasure α) =
      (-x) ^ k / Real.Gamma (α * (k : ℝ) + 1) := by
    intro k
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    dsimp only [F]
    rw [integral_const_mul, pollardMeasure_integral_pow hα0 hα1 k]
    field_simp [hfac]
  simp_rw [hF_eval] at htsum
  have hml := Real.hasSum_mittagLeffler hα0 1 (-x)
  rw [← Real.mittagLefflerOne_def] at hml
  exact htsum.unique hml

private lemma pollardMeasure_integral_mul_exp_neg_mul {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (x : ℝ) :
    α * (∫ v : ℝ≥0, (v : ℝ) * Real.exp (-(x * (v : ℝ))) ∂pollardMeasure α) =
      Real.mittagLeffler α α (-x) := by
  let F : ℝ → ℝ≥0 → ℝ := fun y v ↦ Real.exp (-(y * (v : ℝ)))
  let F' : ℝ → ℝ≥0 → ℝ := fun y v ↦ -((v : ℝ) * Real.exp (-(y * (v : ℝ))))
  let bound : ℝ≥0 → ℝ := fun v ↦ Real.exp ((|x| + 2) * (v : ℝ))
  have hdiff : HasDerivAt (fun y : ℝ ↦ ∫ v : ℝ≥0, F y v ∂pollardMeasure α)
      (∫ v : ℝ≥0, F' x v ∂pollardMeasure α) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun y ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (by simpa [F, neg_mul] using pollardMeasure_integrable_exp_mul hα0 hα1 (-x))
      (Continuous.aestronglyMeasurable (by fun_prop))
      ?_ (pollardMeasure_integrable_exp_mul hα0 hα1 (|x| + 2)) ?_).2
    · filter_upwards with v y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hy_bound : -y ≤ |x| + 1 := by linarith [neg_le_abs x, abs_lt.mp hy]
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (mul_nonneg v.coe_nonneg (Real.exp_pos _).le)]
      have hv_exp : (v : ℝ) ≤ Real.exp (v : ℝ) := by linarith [Real.add_one_le_exp (v : ℝ)]
      have he_le : Real.exp (-(y * (v : ℝ))) ≤ Real.exp ((|x| + 1) * (v : ℝ)) :=
        Real.exp_le_exp.mpr
          (by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right hy_bound v.coe_nonneg)
      calc (v : ℝ) * Real.exp (-(y * (v : ℝ)))
          ≤ Real.exp (v : ℝ) * Real.exp ((|x| + 1) * (v : ℝ)) :=
            mul_le_mul hv_exp he_le (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp ((|x| + 2) * (v : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    · filter_upwards with v y _
      dsimp only [F, F']
      have hd1 : HasDerivAt (fun t : ℝ ↦ -(t * (v : ℝ))) (-(v : ℝ)) y :=
        ((hasDerivAt_id y).mul_const (v : ℝ)).neg.congr_deriv (by ring)
      exact (hd1.exp).congr_deriv (by ring)
  have hfun : (fun y : ℝ ↦ ∫ v : ℝ≥0, F y v ∂pollardMeasure α) =
      fun y : ℝ ↦ Real.mittagLefflerOne α (-y) :=
    funext fun y ↦ pollardMeasure_integral_exp_neg_mul hα0 hα1 y
  rw [hfun] at hdiff
  have hml_deriv : HasDerivAt (fun y : ℝ ↦ Real.mittagLefflerOne α (-y))
      (-(Real.mittagLeffler α α (-x) / α)) x := by
    have hcomp := (hasDerivAt_mittagLefflerOne hα0 (-x)).comp x (hasDerivAt_neg x)
    exact hcomp.congr_deriv (by ring)
  have heq := hdiff.unique hml_deriv
  dsimp only [F'] at heq
  rw [integral_neg, neg_inj] at heq
  rw [heq, mul_div_cancel₀ _ hα0.ne']

/-- **Pollard's complete monotonicity theorem (1948)**: for $0 < \alpha \le 1$, the function
$x \mapsto E_\alpha(-x)$ is completely monotone on $[0, \infty)$. -/
theorem isCompletelyMonotone_mittagLefflerOne_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ Real.mittagLefflerOne α (-x)) := by
  have hcm : TauCeti.IsCompletelyMonotone (TauCeti.laplaceTransform (pollardMeasure α)) :=
    TauCeti.isCompletelyMonotone_laplaceTransform_of_moments (pollardMeasure α)
      (pollardMeasure_integrable_pow hα0 hα1)
  refine hcm.congr fun x _ ↦ ?_
  rw [TauCeti.laplaceTransform_apply, pollardMeasure_integral_exp_neg_mul hα0 hα1 x]

/-- Strict positivity of $E_\alpha(-x)$ on $\mathbb{R}$ for $0 < \alpha \le 1$. -/
theorem mittagLefflerOne_neg_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    0 < Real.mittagLefflerOne α (-x) := by
  have : IsProbabilityMeasure (pollardMeasure α) := pollardMeasure_isProb hα0 hα1
  rw [← pollardMeasure_integral_exp_neg_mul hα0 hα1 x]
  have hint : Integrable (fun v : ℝ≥0 ↦ Real.exp (-(x * (v : ℝ)))) (pollardMeasure α) := by
    simpa [neg_mul] using pollardMeasure_integrable_exp_mul hα0 hα1 (-x)
  rw [integral_pos_iff_support_of_nonneg (fun v ↦ (Real.exp_pos _).le) hint]
  have hsupp : Function.support (fun v : ℝ≥0 ↦ Real.exp (-(x * (v : ℝ)))) = univ := by
    ext v; simp [(Real.exp_pos _).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Strict positivity of $E_{\alpha, \alpha}(-x)$ on $\mathbb{R}$ for $0 < \alpha \le 1$. -/
theorem mittagLeffler_self_neg_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    0 < Real.mittagLeffler α α (-x) := by
  have : IsProbabilityMeasure (pollardMeasure α) := pollardMeasure_isProb hα0 hα1
  rw [← pollardMeasure_integral_mul_exp_neg_mul hα0 hα1 x]
  refine mul_pos hα0 ?_
  have hint :
      Integrable (fun v : ℝ≥0 ↦ (v : ℝ) * Real.exp (-(x * (v : ℝ)))) (pollardMeasure α) := by
    refine (pollardMeasure_integrable_exp_mul hα0 hα1 (|x| + 1)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg v.coe_nonneg (Real.exp_pos _).le)]
    have hv_exp : (v : ℝ) ≤ Real.exp (v : ℝ) := by linarith [Real.add_one_le_exp (v : ℝ)]
    have he_le : Real.exp (-(x * (v : ℝ))) ≤ Real.exp (|x| * (v : ℝ)) :=
      Real.exp_le_exp.mpr
        (by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs x) v.coe_nonneg)
    calc (v : ℝ) * Real.exp (-(x * (v : ℝ)))
        ≤ Real.exp (v : ℝ) * Real.exp (|x| * (v : ℝ)) :=
          mul_le_mul hv_exp he_le (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp ((|x| + 1) * (v : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [integral_pos_iff_support_of_nonneg
    (fun v ↦ mul_nonneg v.coe_nonneg (Real.exp_pos _).le) hint]
  have hsupp : Function.support (fun v : ℝ≥0 ↦ (v : ℝ) * Real.exp (-(x * (v : ℝ)))) =
      ({0} : Set ℝ≥0)ᶜ := by
    ext v
    simp [Function.mem_support, (Real.exp_pos _).ne']
  rw [hsupp, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _),
    measure_univ, pollardMeasure_singleton_zero hα0 hα1, tsub_zero]
  exact zero_lt_one

/-- Nonnegativity of $E_{\alpha, \alpha}(-x)$ on $\mathbb{R}$ for $0 < \alpha \le 1$. -/
theorem mittagLeffler_self_neg_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    0 ≤ Real.mittagLeffler α α (-x) :=
  (mittagLeffler_self_neg_pos hα0 hα1 x).le

/-! ### Explicit Integer Cases and Boundary Kernel Evaluation -/

private lemma tsum_nat_mul_add_fin {m : ℕ} (hm : 0 < m) {f : ℕ → ℂ} (hf : Summable f) :
    (∑' n : ℕ, f n) = ∑' k : ℕ, ∑ r : Fin m, f (m * k + r) := by
  let e : ℕ × Fin m ≃ ℕ :=
    { toFun := fun p ↦ m * p.1 + p.2
      invFun := fun n ↦ (n / m, ⟨n % m, Nat.mod_lt n hm⟩)
      left_inv := fun ⟨k, ⟨r, hr⟩⟩ ↦ by
        ext
        · dsimp only
          rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
        · dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      right_inv := fun n ↦ Nat.div_add_mod n m }
  rw [← e.tsum_eq f]
  have hf_prod : Summable (f ∘ e) := hf.comp_injective e.injective
  change (∑' p : ℕ × Fin m, (f ∘ e) p) = _
  rw [hf_prod.tsum_prod' (fun k ↦ (hasSum_fintype _).summable)]
  congr 1; ext k; exact tsum_fintype _

/-- Closed-form evaluation for $\alpha = 3$:
$E_3(-x^3) = \frac{1}{3} \mathrm{e}^{-x} + \frac{2}{3} \mathrm{e}^{x/2} \cos(\frac{\sqrt{3}}{2} x)$.
-/
theorem mittagLefflerOne_three_neg_cube (x : ℝ) :
    Real.mittagLefflerOne 3 (-(x ^ 3)) =
      (1 / 3) * Real.exp (-x) + (2 / 3) * Real.exp (x / 2) * Real.cos (Real.sqrt 3 * x / 2) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mittagLefflerOne]
  let ζ₁ : ℂ := -1
  let ζ₂ : ℂ := ((1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) / 2
  let ζ₃ : ℂ := ((1 : ℂ) - (Real.sqrt 3 : ℂ) * Complex.I) / 2
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hsq3_3 : (Real.sqrt 3 : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℂ) := by
    rw [pow_succ, hsq3]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]; ring
  have hζ₁3 : ζ₁ ^ 3 = -1 := by dsimp [ζ₁]; ring
  have hζ₂3 : ζ₂ ^ 3 = -1 := by
    dsimp [ζ₂]; ring_nf; rw [hsq3, hsq3_3, Complex.I_sq, hI3]; ring
  have hζ₃3 : ζ₃ ^ 3 = -1 := by
    dsimp [ζ₃]; ring_nf; rw [hsq3, hsq3_3, Complex.I_sq, hI3]; ring
  have hs1 : ζ₁ + ζ₂ + ζ₃ = 0 := by dsimp [ζ₁, ζ₂, ζ₃]; ring
  have hs2 : ζ₁ ^ 2 + ζ₂ ^ 2 + ζ₃ ^ 2 = 0 := by
    dsimp [ζ₁, ζ₂, ζ₃]; ring_nf; rw [hsq3, Complex.I_sq]; ring
  have hcomb : ((1 / 3 : ℝ) : ℂ) * (Complex.exp (ζ₁ * x) + Complex.exp (ζ₂ * x) +
      Complex.exp (ζ₃ * x)) =
      ((1 / 3) * Real.exp (-x) +
        (2 / 3) * Real.exp (x / 2) * Real.cos (Real.sqrt 3 * x / 2) : ℝ) := by
    have h23 : Complex.exp (ζ₂ * x) + Complex.exp (ζ₃ * x) =
        2 * Complex.exp ((x / 2 : ℝ) : ℂ) * Complex.cos ((Real.sqrt 3 * x / 2 : ℝ) : ℂ) := by
      rw [Complex.cos]
      have harg2 : ζ₂ * x = ((x / 2 : ℝ) : ℂ) + ((Real.sqrt 3 * x / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp [ζ₂]; push_cast; ring
      have harg3 : ζ₃ * x = ((x / 2 : ℝ) : ℂ) - ((Real.sqrt 3 * x / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp [ζ₃]; push_cast; ring
      rw [harg2, harg3, Complex.exp_add, sub_eq_add_neg, Complex.exp_add, neg_mul]
      ring
    rw [show ζ₁ * x = ((-x : ℝ) : ℂ) by dsimp [ζ₁]; push_cast; ring, add_assoc, h23]
    push_cast
    ring
  rw [← hcomb]
  have hf : ∀ ζ : ℂ, Summable fun n : ℕ ↦ (ζ * (x : ℂ)) ^ n / (n.factorial : ℂ) :=
    fun ζ ↦ NormedSpace.expSeries_div_summable (𝔸 := ℂ) (ζ * x)
  have hexp : ∀ ζ : ℂ, Complex.exp (ζ * x) = ∑' n : ℕ, (ζ * (x : ℂ)) ^ n / (n.factorial : ℂ) :=
    fun ζ ↦ by rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [hexp ζ₁, hexp ζ₂, hexp ζ₃, ← (hf ζ₁).tsum_add (hf ζ₂),
    ← ((hf ζ₁).add (hf ζ₂)).tsum_add (hf ζ₃)]
  have hsum_all : Summable fun n : ℕ ↦
      (ζ₁ * (x : ℂ)) ^ n / (n.factorial : ℂ) + (ζ₂ * (x : ℂ)) ^ n / (n.factorial : ℂ) +
        (ζ₃ * (x : ℂ)) ^ n / (n.factorial : ℂ) :=
    ((hf ζ₁).add (hf ζ₂)).add (hf ζ₃)
  rw [tsum_nat_mul_add_fin (by decide : 0 < 3) hsum_all, ← tsum_mul_left,
    Complex.mittagLefflerOne_def, Complex.mittagLeffler_def]
  congr 1; ext k
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have hpow : ∀ (ζ : ℂ), ζ ^ 3 = -1 → ∀ r : ℕ, (ζ * (x : ℂ)) ^ (3 * k + r) =
      (-1 : ℂ) ^ k * ζ ^ r * (x : ℂ) ^ (3 * k + r) := by
    intro ζ hζ r
    rw [mul_pow, pow_add, pow_mul, hζ]
  rw [hpow ζ₁ hζ₁3 0, hpow ζ₂ hζ₂3 0, hpow ζ₃ hζ₃3 0,
    hpow ζ₁ hζ₁3 1, hpow ζ₂ hζ₂3 1, hpow ζ₃ hζ₃3 1,
    hpow ζ₁ hζ₁3 2, hpow ζ₂ hζ₂3 2, hpow ζ₃ hζ₃3 2]
  simp only [add_zero]
  have hG : Complex.Gamma (((3 : ℝ) : ℂ) * (k : ℂ) + 1) = ((3 * k).factorial : ℂ) := by
    rw [show ((3 : ℝ) : ℂ) * (k : ℂ) + 1 = ((3 * k : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  rw [hG]
  have hpowx : ((-(x ^ 3) : ℝ) : ℂ) ^ k = (-1 : ℂ) ^ k * (x : ℂ) ^ (3 * k) := by
    push_cast
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm]
  rw [hpowx]
  have hr1 : (-1 : ℂ) ^ k * ζ₁ ^ 1 * (x : ℂ) ^ (3 * k + 1) / ((3 * k + 1).factorial : ℂ) +
      (-1 : ℂ) ^ k * ζ₂ ^ 1 * (x : ℂ) ^ (3 * k + 1) / ((3 * k + 1).factorial : ℂ) +
      (-1 : ℂ) ^ k * ζ₃ ^ 1 * (x : ℂ) ^ (3 * k + 1) / ((3 * k + 1).factorial : ℂ) = 0 := by
    linear_combination ((-1 : ℂ) ^ k * (x : ℂ) ^ (3 * k + 1) / ((3 * k + 1).factorial : ℂ)) * hs1
  have hr2 : (-1 : ℂ) ^ k * ζ₁ ^ 2 * (x : ℂ) ^ (3 * k + 2) / ((3 * k + 2).factorial : ℂ) +
      (-1 : ℂ) ^ k * ζ₂ ^ 2 * (x : ℂ) ^ (3 * k + 2) / ((3 * k + 2).factorial : ℂ) +
      (-1 : ℂ) ^ k * ζ₃ ^ 2 * (x : ℂ) ^ (3 * k + 2) / ((3 * k + 2).factorial : ℂ) = 0 := by
    linear_combination ((-1 : ℂ) ^ k * (x : ℂ) ^ (3 * k + 2) / ((3 * k + 2).factorial : ℂ)) * hs2
  push_cast
  rw [hr1, hr2]; ring

/-- Closed-form evaluation for $\alpha = 4$:
$E_4(-x^4) = \cos(x / \sqrt{2}) \cosh(x / \sqrt{2})$. -/
theorem mittagLefflerOne_four_neg_pow_four (x : ℝ) :
    Real.mittagLefflerOne 4 (-(x ^ 4)) =
      Real.cos (x / Real.sqrt 2) * Real.cosh (x / Real.sqrt 2) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mittagLefflerOne]
  let s2 : ℂ := (Real.sqrt 2 : ℂ)
  have hs2_sq : s2 ^ 2 = 2 := by dsimp [s2]; norm_cast; exact Real.sq_sqrt (by norm_num)
  have hs2_ne : s2 ≠ 0 := by intro h; rw [h] at hs2_sq; norm_num at hs2_sq
  let ξ₁ : ℂ := (1 + Complex.I) / s2
  let ξ₂ : ℂ := (1 - Complex.I) / s2
  let ξ₃ : ℂ := (-1 + Complex.I) / s2
  let ξ₄ : ℂ := (-1 - Complex.I) / s2
  have hξ : ∀ a b : ℂ, a ^ 2 = 1 → b ^ 2 = 1 → ((a + b * Complex.I) / s2) ^ 4 = -1 := by
    intro a b ha hb
    have hsq : ((a + b * Complex.I) / s2) ^ 2 = a * b * Complex.I := by
      field_simp [hs2_ne]
      ring_nf
      rw [ha, hb, Complex.I_sq, hs2_sq]
      ring
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq, mul_pow, mul_pow, ha, hb, Complex.I_sq]
    ring
  have hξ₁4 : ξ₁ ^ 4 = -1 := by simpa [ξ₁] using hξ 1 1 (by ring) (by ring)
  have hξ₂4 : ξ₂ ^ 4 = -1 := by simpa [ξ₂, sub_eq_add_neg] using hξ 1 (-1) (by ring) (by ring)
  have hξ₃4 : ξ₃ ^ 4 = -1 := by simpa [ξ₃] using hξ (-1) 1 (by ring) (by ring)
  have hξ₄4 : ξ₄ ^ 4 = -1 := by simpa [ξ₄, sub_eq_add_neg] using hξ (-1) (-1) (by ring) (by ring)
  have hs1 : ξ₁ + ξ₂ + ξ₃ + ξ₄ = 0 := by dsimp [ξ₁, ξ₂, ξ₃, ξ₄]; ring
  have hs2 : ξ₁ ^ 2 + ξ₂ ^ 2 + ξ₃ ^ 2 + ξ₄ ^ 2 = 0 := by
    dsimp [ξ₁, ξ₂, ξ₃, ξ₄]; field_simp [hs2_ne]; ring_nf; rw [Complex.I_sq]; ring
  have hs3 : ξ₁ ^ 3 + ξ₂ ^ 3 + ξ₃ ^ 3 + ξ₄ ^ 3 = 0 := by
    dsimp [ξ₁, ξ₂, ξ₃, ξ₄]; field_simp [hs2_ne]; ring
  have hcomb : ((1 / 4 : ℝ) : ℂ) * (Complex.exp (ξ₁ * x) + Complex.exp (ξ₂ * x) +
      Complex.exp (ξ₃ * x) + Complex.exp (ξ₄ * x)) =
      ((Real.cos (x / Real.sqrt 2) * Real.cosh (x / Real.sqrt 2) : ℝ) : ℂ) := by
    let u : ℂ := ((x / Real.sqrt 2 : ℝ) : ℂ)
    have h1 : ξ₁ * x = u + u * Complex.I := by dsimp [ξ₁, u, s2]; push_cast; ring
    have h2 : ξ₂ * x = u - u * Complex.I := by dsimp [ξ₂, u, s2]; push_cast; ring
    have h3 : ξ₃ * x = -u + u * Complex.I := by dsimp [ξ₃, u, s2]; push_cast; ring
    have h4 : ξ₄ * x = -u - u * Complex.I := by dsimp [ξ₄, u, s2]; push_cast; ring
    have hprod_cos :
        2 * Complex.cos u * (2 * Complex.cosh u) =
          Complex.exp (u + u * Complex.I) + Complex.exp (u - u * Complex.I) +
            Complex.exp (-u + u * Complex.I) + Complex.exp (-u - u * Complex.I) := by
      rw [Complex.cos, Complex.cosh]
      calc 2 * ((Complex.exp (u * Complex.I) + Complex.exp (-u * Complex.I)) / 2) *
              (2 * ((Complex.exp u + Complex.exp (-u)) / 2))
          = (Complex.exp (u * Complex.I) + Complex.exp (-u * Complex.I)) *
              (Complex.exp u + Complex.exp (-u)) := by ring
        _ = Complex.exp u * Complex.exp (u * Complex.I) +
              Complex.exp u * Complex.exp (-u * Complex.I) +
              Complex.exp (-u) * Complex.exp (u * Complex.I) +
              Complex.exp (-u) * Complex.exp (-u * Complex.I) := by ring
        _ = _ := by
              simp only [sub_eq_add_neg, Complex.exp_add, neg_mul]
    have hquarter : ((1 / 4 : ℝ) : ℂ) = 1 / 4 := by push_cast; rfl
    rw [hquarter, h1, h2, h3, h4, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_cosh,
      show Complex.cos ((x / Real.sqrt 2 : ℝ) : ℂ) = Complex.cos u from rfl,
      show Complex.cosh ((x / Real.sqrt 2 : ℝ) : ℂ) = Complex.cosh u from rfl]
    linear_combination (1 / 4 : ℂ) * hprod_cos.symm
  rw [← hcomb]
  have hf : ∀ ξ : ℂ, Summable fun n : ℕ ↦ (ξ * (x : ℂ)) ^ n / (n.factorial : ℂ) :=
    fun ξ ↦ NormedSpace.expSeries_div_summable (𝔸 := ℂ) (ξ * x)
  have hexp : ∀ ξ : ℂ, Complex.exp (ξ * x) = ∑' n : ℕ, (ξ * (x : ℂ)) ^ n / (n.factorial : ℂ) :=
    fun ξ ↦ by rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [hexp ξ₁, hexp ξ₂, hexp ξ₃, hexp ξ₄, ← (hf ξ₁).tsum_add (hf ξ₂),
    ← ((hf ξ₁).add (hf ξ₂)).tsum_add (hf ξ₃),
    ← (((hf ξ₁).add (hf ξ₂)).add (hf ξ₃)).tsum_add (hf ξ₄)]
  have hsum_all : Summable fun n : ℕ ↦
      (ξ₁ * (x : ℂ)) ^ n / (n.factorial : ℂ) + (ξ₂ * (x : ℂ)) ^ n / (n.factorial : ℂ) +
        (ξ₃ * (x : ℂ)) ^ n / (n.factorial : ℂ) + (ξ₄ * (x : ℂ)) ^ n / (n.factorial : ℂ) :=
    (((hf ξ₁).add (hf ξ₂)).add (hf ξ₃)).add (hf ξ₄)
  rw [tsum_nat_mul_add_fin (by decide : 0 < 4) hsum_all, ← tsum_mul_left,
    Complex.mittagLefflerOne_def, Complex.mittagLeffler_def]
  congr 1; ext k
  rw [Fin.sum_univ_four]
  have hfin3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfin3]
  have hpow : ∀ (ξ : ℂ), ξ ^ 4 = -1 → ∀ r : ℕ, (ξ * (x : ℂ)) ^ (4 * k + r) =
      (-1 : ℂ) ^ k * ξ ^ r * (x : ℂ) ^ (4 * k + r) := by
    intro ξ hξ4 r
    rw [mul_pow, pow_add, pow_mul, hξ4]
  rw [hpow ξ₁ hξ₁4 0, hpow ξ₂ hξ₂4 0, hpow ξ₃ hξ₃4 0, hpow ξ₄ hξ₄4 0,
    hpow ξ₁ hξ₁4 1, hpow ξ₂ hξ₂4 1, hpow ξ₃ hξ₃4 1, hpow ξ₄ hξ₄4 1,
    hpow ξ₁ hξ₁4 2, hpow ξ₂ hξ₂4 2, hpow ξ₃ hξ₃4 2, hpow ξ₄ hξ₄4 2,
    hpow ξ₁ hξ₁4 3, hpow ξ₂ hξ₂4 3, hpow ξ₃ hξ₃4 3, hpow ξ₄ hξ₄4 3]
  simp only [add_zero]
  have hG : Complex.Gamma (((4 : ℝ) : ℂ) * (k : ℂ) + 1) = ((4 * k).factorial : ℂ) := by
    rw [show ((4 : ℝ) : ℂ) * (k : ℂ) + 1 = ((4 * k : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  rw [hG]
  have hpowx : ((-(x ^ 4) : ℝ) : ℂ) ^ k = (-1 : ℂ) ^ k * (x : ℂ) ^ (4 * k) := by
    push_cast
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm]
  rw [hpowx]
  have hr1 : (-1 : ℂ) ^ k * ξ₁ ^ 1 * (x : ℂ) ^ (4 * k + 1) / ((4 * k + 1).factorial : ℂ) +
      (-1 : ℂ) ^ k * ξ₂ ^ 1 * (x : ℂ) ^ (4 * k + 1) / ((4 * k + 1).factorial : ℂ) +
      (-1 : ℂ) ^ k * ξ₃ ^ 1 * (x : ℂ) ^ (4 * k + 1) / ((4 * k + 1).factorial : ℂ) +
      (-1 : ℂ) ^ k * ξ₄ ^ 1 * (x : ℂ) ^ (4 * k + 1) / ((4 * k + 1).factorial : ℂ) = 0 := by
    linear_combination ((-1 : ℂ) ^ k * (x : ℂ) ^ (4 * k + 1) / ((4 * k + 1).factorial : ℂ)) * hs1
  have hr2 : (-1 : ℂ) ^ k * ξ₁ ^ 2 * (x : ℂ) ^ (4 * k + 2) / ((4 * k + 2).factorial : ℂ) +
      (-1 : ℂ) ^ k * ξ₂ ^ 2 * (x : ℂ) ^ (4 * k + 2) / ((4 * k + 2).factorial : ℂ) +
      (-1 : ℂ) ^ k * ξ₃ ^ 2 * (x : ℂ) ^ (4 * k + 2) / ((4 * k + 2).factorial : ℂ) +
      (-1 : ℂ) ^ k * ξ₄ ^ 2 * (x : ℂ) ^ (4 * k + 2) / ((4 * k + 2).factorial : ℂ) = 0 := by
    linear_combination ((-1 : ℂ) ^ k * (x : ℂ) ^ (4 * k + 2) / ((4 * k + 2).factorial : ℂ)) * hs2
  have hr3 : (-1 : ℂ) ^ k * ξ₁ ^ 3 * (x : ℂ) ^ (4 * k + 3) / ((4 * k + 3).factorial : ℂ) +
      (-1 : ℂ) ^ k * ξ₂ ^ 3 * (x : ℂ) ^ (4 * k + 3) / ((4 * k + 3).factorial : ℂ) +
      (-1 : ℂ) ^ k * ξ₃ ^ 3 * (x : ℂ) ^ (4 * k + 3) / ((4 * k + 3).factorial : ℂ) +
      (-1 : ℂ) ^ k * ξ₄ ^ 3 * (x : ℂ) ^ (4 * k + 3) / ((4 * k + 3).factorial : ℂ) = 0 := by
    linear_combination ((-1 : ℂ) ^ k * (x : ℂ) ^ (4 * k + 3) / ((4 * k + 3).factorial : ℂ)) * hs3
  push_cast
  rw [hr1, hr2, hr3]; ring

/-- Boundary kernel evaluation at $\alpha = 3$ and $x = 0$: the formal cosine integral evaluates to
$-1/3 \neq 1 = E_3(0)$, illustrating that the cosine integral representation fails beyond
$\alpha = 2$. -/
theorem integral_mittagLeffler_kernel_three_zero :
    (2 / Real.pi) * Real.sin (Real.pi * 3 / 2) *
      ∫ t in Set.Ioi (0 : ℝ), t ^ ((3 : ℝ) - 1) /
        (1 + 2 * t ^ (3 : ℝ) * Real.cos (Real.pi * 3 / 2) + t ^ (2 * (3 : ℝ))) = -(1 / 3) := by
  have hsin : Real.sin (Real.pi * 3 / 2) = -1 := by
    rw [show Real.pi * 3 / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hcos : Real.cos (Real.pi * 3 / 2) = 0 := by
    rw [show Real.pi * 3 / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two,
      neg_zero]
  rw [hsin, hcos]
  have hfun : EqOn
      (fun t : ℝ ↦ t ^ ((3 : ℝ) - 1) / (1 + 2 * t ^ (3 : ℝ) * 0 + t ^ (2 * (3 : ℝ))))
      (fun t : ℝ ↦ t ^ 2 / (1 + (t ^ 3) ^ 2)) (Ioi 0) := by
    intro t ht
    dsimp only
    rw [mul_zero, add_zero, show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast,
      show 2 * (3 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hfun]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ 2 / (1 + (t ^ 3) ^ 2)) (Ioi 0) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ 2 / (1 + (t ^ 3) ^ 2)) (Icc 0 1) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t _ ↦ by positivity
    have h1 : IntegrableOn (fun t : ℝ ↦ t ^ 2 / (1 + (t ^ 3) ^ 2)) (Ioc 0 1) :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun t : ℝ ↦ t ^ 2 / (1 + (t ^ 3) ^ 2)) (Ioi 1) := by
      refine (integrableOn_Ioi_rpow_of_lt (show (-4 : ℝ) < -1 by norm_num) zero_lt_one).mono'
        (ContinuousOn.aestronglyMeasurable
          (ContinuousOn.div (by fun_prop) (by fun_prop) fun t _ ↦ by positivity) measurableSet_Ioi)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := mem_Ioi.mp ht
      have ht0 : 0 < t := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      calc t ^ 2 / (1 + (t ^ 3) ^ 2) ≤ t ^ 2 / (t ^ 3) ^ 2 := by
            gcongr; linarith
        _ = t ^ (-4 : ℝ) := by
            rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le,
              Real.rpow_natCast]
            field_simp [ht0.ne']
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h1.union h2
  have hval : (∫ t in Ioi (0 : ℝ), t ^ 2 / (1 + (t ^ 3) ^ 2)) = Real.pi / 6 := by
    have hd : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ (1 / 3) * Real.arctan (x ^ 3)) (t ^ 2 / (1 + (t ^ 3) ^ 2)) t := by
      intro t _
      have h1 := ((Real.hasDerivAt_arctan (t ^ 3)).comp t (hasDerivAt_pow 3 t)).const_mul (1 / 3)
      refine h1.congr_deriv ?_
      ring
    have hlim : Tendsto (fun x : ℝ ↦ (1 / 3) * Real.arctan (x ^ 3)) atTop
        (𝓝 ((1 / 3) * (Real.pi / 2))) :=
      (tendsto_const_nhds.mul
        ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          (tendsto_pow_atTop (by decide : 3 ≠ 0))))
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
      (Continuous.continuousWithinAt (by fun_prop)) hd hint hlim
    simp only [zero_pow (by decide : 3 ≠ 0), Real.arctan_zero, mul_zero, sub_zero] at hftc
    linarith
  rw [hval]
  field_simp [Real.pi_ne_zero]
  ring

end Real
