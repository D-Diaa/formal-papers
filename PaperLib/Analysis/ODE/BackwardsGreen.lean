/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.PseudoAlmostPeriodic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponential Backwards Green Integrals Preserving `AP` and `PAP` Functions

This module proves invariance of Bohr almost periodicity and pseudo almost periodicity under the
scalar exponential backwards Green integral operator
`(G a f) t = ∫ s in Ioi t, exp (-∫ r in t..s, a r) * f s` for continuous coefficients
`a : ℝ → ℝ` bounded below by `a_min > 0`, following Chuanyi Zhang (*Almost Periodic Type
Functions and Ergodicity*, Springer, 2003).

## Main declarations

* `ODE.isBohrAlmostPeriodic_backwardsGreen`: if `a, f : ℝ → ℝ` are Bohr almost periodic with
  `0 < a_min ≤ a t` for all `t : ℝ`, then `t ↦ ∫ s in Ioi t, Real.exp (-∫ r in t..s, a r) * f s`
  is Bohr almost periodic.
* `ODE.isPseudoAlmostPeriodic_backwardsGreen`: if `a, f : ℝ → ℝ` are pseudo almost periodic with
  `0 < a_min ≤ a t` for all `t : ℝ`, then `t ↦ ∫ s in Ioi t, Real.exp (-∫ r in t..s, a r) * f s`
  is pseudo almost periodic.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal MeasureTheory

namespace ODE

/-! ### Exponential Backwards Green Integrals Preserving `AP` and `PAP` -/

section BackwardsGreen

private lemma integrableOn_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u)) (Ioi 0) := by
  refine integrableOn_Ioi_deriv_of_nonneg'
    (fun u _ ↦ ((Real.hasDerivAt_exp (-c * u)).comp u
      ((hasDerivAt_id u).const_mul (-c))).const_mul (-c⁻¹) |>.congr_deriv (by
        have hcne : c ≠ 0 := hc.ne'
        field_simp))
    (fun u _ ↦ (Real.exp_pos _).le)
    (by
      have h1 : Tendsto (fun u : ℝ ↦ -c * u) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-c⁻¹))

private lemma integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    (∫ u in Ioi (0 : ℝ), Real.exp (-c * u)) = c⁻¹ := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun u _ ↦ ((Real.hasDerivAt_exp (-c * u)).comp u
      ((hasDerivAt_id u).const_mul (-c))).const_mul (-c⁻¹) |>.congr_deriv (by
        have hcne : c ≠ 0 := hc.ne'
        field_simp))
    (fun u _ ↦ (Real.exp_pos _).le)
    (by
      have h1 : Tendsto (fun u : ℝ ↦ -c * u) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-c⁻¹))
  simpa using h

private lemma hasDerivAt_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(c⁻¹ * x + (c ^ 2)⁻¹) * Real.exp (-c * x))
      (u * Real.exp (-c * u)) u := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ -(c⁻¹ * x + (c ^ 2)⁻¹)) (-c⁻¹) u := by
    have h := ((hasDerivAt_id u).const_mul (-c⁻¹)).sub_const ((c ^ 2)⁻¹)
    convert h using 1
    · ext x; dsimp only [id_eq]; ring
    · ring
  have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x)) (Real.exp (-c * u) * (-c)) u := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (-c * u)).comp u ((hasDerivAt_id u).const_mul (-c))
  refine (hd1.mul hd2).congr_deriv ?_
  have hcne : c ≠ 0 := hc.ne'
  field_simp; ring

private lemma tendsto_mul_exp_neg_mul_antideriv {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ -(c⁻¹ * u + (c ^ 2)⁻¹) * Real.exp (-c * u)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ (c * u) * Real.exp (-(c * u))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hc)
    simpa only [Function.comp_def, id_eq, pow_one] using h
  have h2 : Tendsto (fun u : ℝ ↦ Real.exp (-c * u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc))
  have hcomb : Tendsto (fun u : ℝ ↦
      -(c ^ 2)⁻¹ * ((c * u) * Real.exp (-(c * u))) + -(c ^ 2)⁻¹ * Real.exp (-c * u))
      atTop (𝓝 (-(c ^ 2)⁻¹ * 0 + -(c ^ 2)⁻¹ * 0)) :=
    (h1.const_mul (-(c ^ 2)⁻¹)).add (h2.const_mul (-(c ^ 2)⁻¹))
  simp only [mul_zero, add_zero] at hcomb
  refine hcomb.congr fun u ↦ ?_
  have hcne : c ≠ 0 := hc.ne'
  rw [show -(c * u) = -c * u by ring]; field_simp; ring

private lemma integral_Ioi_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    (∫ u in Ioi (0 : ℝ), u * Real.exp (-c * u)) = (c ^ 2)⁻¹ := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun u _ ↦ hasDerivAt_mul_exp_neg_mul hc u)
    (fun u hu ↦ mul_nonneg hu.out.le (Real.exp_pos _).le)
    (tendsto_mul_exp_neg_mul_antideriv hc)
  simpa using h

private lemma integrableOn_Ioi_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-c * u)) (Ioi 0) := by
  refine integrableOn_Ioi_deriv_of_nonneg'
    (fun u _ ↦ hasDerivAt_mul_exp_neg_mul hc u)
    (fun u hu ↦ mul_nonneg hu.out.le (Real.exp_pos _).le)
    (tendsto_mul_exp_neg_mul_antideriv hc)

private lemma backwardsGreen_eq_Ioi_zero (a f : ℝ → ℝ) (t : ℝ) :
    (∫ s in Ioi t, Real.exp (-∫ r in t..s, a r) * f s) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-∫ v in (0 : ℝ)..u, a (t + v)) * f (t + u) := by
  have hpre : (fun u : ℝ ↦ u + t) ⁻¹' Ioi t = Ioi (0 : ℝ) := by ext u; simp
  have heq := (measurePreserving_add_right volume t).setIntegral_preimage_emb
    (measurableEmbedding_addRight t) (fun s ↦ Real.exp (-∫ r in t..s, a r) * f s) (Ioi t)
  rw [hpre] at heq
  rw [← heq]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have hint : (∫ r in t..(u + t), a r) = ∫ v in (0 : ℝ)..u, a (t + v) := by
    have h1 := intervalIntegral.integral_comp_add_right a t (a := (0 : ℝ)) (b := u)
    simpa only [zero_add, add_zero, add_comm] using h1.symm
  rw [hint, add_comm u t]

private lemma integrableOn_backwardsGreen_kernel {a f : ℝ → ℝ} (ha_cont : Continuous a)
    (hf_cont : Continuous f) {a_min M_f : ℝ} (ha_min : 0 < a_min) (_hM_nn : 0 ≤ M_f)
    (ha_ge : ∀ t : ℝ, a_min ≤ a t) (hf_bound : ∀ t : ℝ, |f t| ≤ M_f) (t : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-∫ v in (0 : ℝ)..u, a (t + v)) * f (t + u)) (Ioi 0) := by
  have hcont_int : Continuous (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, a (t + v)) :=
    intervalIntegral.continuous_primitive (fun a₀ b₀ ↦
      (ha_cont.comp (continuous_const.add continuous_id)).intervalIntegrable a₀ b₀) 0
  have hcont_ker : Continuous (fun u : ℝ ↦ Real.exp (-∫ v in (0 : ℝ)..u, a (t + v)) * f (t + u)) :=
    (Real.continuous_exp.comp hcont_int.neg).mul (hf_cont.comp (continuous_const.add continuous_id))
  refine ((integrableOn_Ioi_exp_neg_mul ha_min).const_mul M_f).mono'
    hcont_ker.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := hu.out.le
  have hint_ge : a_min * u ≤ ∫ v in (0 : ℝ)..u, a (t + v) := by
    have hmono : (∫ _ in (0 : ℝ)..u, a_min) ≤ ∫ v in (0 : ℝ)..u, a (t + v) :=
      intervalIntegral.integral_mono_on hu0 intervalIntegrable_const
        ((by fun_prop : Continuous fun v ↦ a (t + v)).intervalIntegrable 0 u)
        fun v _ ↦ ha_ge (t + v)
    simpa [mul_comm] using hmono
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-∫ v in (0 : ℝ)..u, a (t + v)) * |f (t + u)|
      ≤ Real.exp (-a_min * u) * M_f :=
        mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hf_bound (t + u)) (abs_nonneg _)
          (Real.exp_pos _).le
    _ = M_f * Real.exp (-a_min * u) := mul_comm _ _

private lemma continuous_backwardsGreen {a f : ℝ → ℝ} (ha_cont : Continuous a)
    (hf_cont : Continuous f) {a_min M_f : ℝ} (ha_min : 0 < a_min) (_hM_nn : 0 ≤ M_f)
    (ha_ge : ∀ t : ℝ, a_min ≤ a t) (hf_bound : ∀ t : ℝ, |f t| ≤ M_f) :
    Continuous (fun t ↦ ∫ s in Ioi t, Real.exp (-∫ r in t..s, a r) * f s) := by
  have heq : (fun t ↦ ∫ s in Ioi t, Real.exp (-∫ r in t..s, a r) * f s) =
      fun t ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-∫ v in (0 : ℝ)..u, a (t + v)) * f (t + u) :=
    funext (backwardsGreen_eq_Ioi_zero a f)
  rw [heq, continuous_iff_continuousAt]
  intro t₀
  refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ M_f * Real.exp (-a_min * u))
    ?_ ?_ ((integrableOn_Ioi_exp_neg_mul ha_min).const_mul M_f) ?_
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    have hcont_int : Continuous (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, a (t + v)) :=
      intervalIntegral.continuous_primitive (fun a₀ b₀ ↦
        (ha_cont.comp (continuous_const.add continuous_id)).intervalIntegrable a₀ b₀) 0
    exact ((Real.continuous_exp.comp hcont_int.neg).mul
      (hf_cont.comp (continuous_const.add continuous_id))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hint_ge : a_min * u ≤ ∫ v in (0 : ℝ)..u, a (t + v) := by
      have hmono : (∫ _ in (0 : ℝ)..u, a_min) ≤ ∫ v in (0 : ℝ)..u, a (t + v) :=
        intervalIntegral.integral_mono_on hu.out.le intervalIntegrable_const
          ((by fun_prop : Continuous fun v ↦ a (t + v)).intervalIntegrable 0 u)
          fun v _ ↦ ha_ge (t + v)
      simpa [mul_comm] using hmono
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-∫ v in (0 : ℝ)..u, a (t + v)) * |f (t + u)|
        ≤ Real.exp (-a_min * u) * M_f :=
          mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hf_bound (t + u)) (abs_nonneg _)
            (Real.exp_pos _).le
      _ = M_f * Real.exp (-a_min * u) := mul_comm _ _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := hu.out.le
    have hint_tend : Tendsto (fun t : ℝ ↦ ∫ v in (0 : ℝ)..u, a (t + v)) (𝓝 t₀)
        (𝓝 (∫ v in (0 : ℝ)..u, a (t₀ + v))) := by
      have hdom : ∃ B : ℝ, ∀ᶠ t in 𝓝 t₀, ∀ v ∈ Ioc (0 : ℝ) u, ‖a (t + v)‖ ≤ B := by
        obtain ⟨B, hB⟩ :=
          ((isCompact_Icc (a := t₀ - 1) (b := t₀ + 1 + u)).image
            ha_cont).isBounded.subset_closedBall 0
        refine ⟨B, ?_⟩
        filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht v hv
        have ht1 : |t - t₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.1 ht
        have hvIcc : t + v ∈ Icc (t₀ - 1) (t₀ + 1 + u) :=
          ⟨by linarith [(abs_lt.1 ht1).1, hv.1], by linarith [(abs_lt.1 ht1).2, hv.2]⟩
        simpa [Metric.mem_closedBall] using hB ⟨t + v, hvIcc, rfl⟩
      obtain ⟨B, hB⟩ := hdom
      exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
        (Filter.Eventually.of_forall fun t ↦
          (ha_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
        (hB.mono fun t ht ↦ Filter.Eventually.of_forall fun v hv ↦ by
          rw [uIoc_of_le hu0] at hv; exact ht v hv)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun v _ ↦ ha_cont.continuousAt.tendsto.comp
          (continuous_id.add continuous_const).continuousAt)
    exact ((Real.continuous_exp.continuousAt.tendsto.comp hint_tend.neg).mul
      (hf_cont.continuousAt.tendsto.comp (continuous_id.add continuous_const).continuousAt))

private lemma norm_backwardsGreen_sub_le {a₁ f₁ a₂ f₂ : ℝ → ℝ}
    (ha₁_cont : Continuous a₁) (hf₁_cont : Continuous f₁)
    (ha₂_cont : Continuous a₂) (hf₂_cont : Continuous f₂)
    {a_min M_f : ℝ} (ha_min : 0 < a_min) (hM_nn : 0 ≤ M_f)
    (ha₁_ge : ∀ t : ℝ, a_min ≤ a₁ t) (ha₂_ge : ∀ t : ℝ, a_min ≤ a₂ t)
    (hf₁_bound : ∀ t : ℝ, |f₁ t| ≤ M_f) (hf₂_bound : ∀ t : ℝ, |f₂ t| ≤ M_f) (t : ℝ)
    (hdiff_int : IntegrableOn
      (fun u : ℝ ↦ Real.exp (-a_min * u) * |f₁ (t + u) - f₂ (t + u)|) (Ioi 0))
    (hcoeff_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-a_min * u) *
      ∫ v in (0 : ℝ)..u, |a₁ (t + v) - a₂ (t + v)|) (Ioi 0)) :
    |(∫ s in Ioi t, Real.exp (-∫ r in t..s, a₁ r) * f₁ s) -
      (∫ s in Ioi t, Real.exp (-∫ r in t..s, a₂ r) * f₂ s)| ≤
      (∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * |f₁ (t + u) - f₂ (t + u)|) +
        M_f * ∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) *
          ∫ v in (0 : ℝ)..u, |a₁ (t + v) - a₂ (t + v)| := by
  rw [backwardsGreen_eq_Ioi_zero a₁ f₁ t, backwardsGreen_eq_Ioi_zero a₂ f₂ t,
    ← integral_sub
      (integrableOn_backwardsGreen_kernel ha₁_cont hf₁_cont ha_min hM_nn ha₁_ge hf₁_bound t)
      (integrableOn_backwardsGreen_kernel ha₂_cont hf₂_cont ha_min hM_nn ha₂_ge hf₂_bound t)]
  have hpt (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      ‖Real.exp (-∫ v in (0 : ℝ)..u, a₁ (t + v)) * f₁ (t + u) -
        Real.exp (-∫ v in (0 : ℝ)..u, a₂ (t + v)) * f₂ (t + u)‖ ≤
      Real.exp (-a_min * u) * |f₁ (t + u) - f₂ (t + u)| +
        M_f * (Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a₁ (t + v) - a₂ (t + v)|) := by
    let A₁ : ℝ := ∫ v in (0 : ℝ)..u, a₁ (t + v)
    let A₂ : ℝ := ∫ v in (0 : ℝ)..u, a₂ (t + v)
    have hA₁ : a_min * u ≤ A₁ := by
      have hmono : (∫ _ in (0 : ℝ)..u, a_min) ≤ ∫ v in (0 : ℝ)..u, a₁ (t + v) :=
        intervalIntegral.integral_mono_on hu.out.le
          intervalIntegrable_const
          ((by fun_prop : Continuous fun v ↦ a₁ (t + v)).intervalIntegrable 0 u)
          fun v _ ↦ ha₁_ge (t + v)
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at hmono
      exact hmono
    have hA₂ : a_min * u ≤ A₂ := by
      have hmono : (∫ _ in (0 : ℝ)..u, a_min) ≤ ∫ v in (0 : ℝ)..u, a₂ (t + v) :=
        intervalIntegral.integral_mono_on hu.out.le
          intervalIntegrable_const
          ((by fun_prop : Continuous fun v ↦ a₂ (t + v)).intervalIntegrable 0 u)
          fun v _ ↦ ha₂_ge (t + v)
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at hmono
      exact hmono
    have hexp_lip : |Real.exp (-A₁) - Real.exp (-A₂)| ≤ Real.exp (-a_min * u) * |A₁ - A₂| := by
      have hconv : Convex ℝ (Ici (a_min * u)) := convex_Ici _
      have hd : ∀ x ∈ Ici (a_min * u),
          HasDerivWithinAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-x)) (Ici (a_min * u)) x :=
        fun x _ ↦
          ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg |>.congr_deriv
            (by ring)).hasDerivWithinAt
      have hbound : ∀ x ∈ Ici (a_min * u), ‖-Real.exp (-x)‖ ≤ Real.exp (-a_min * u) := fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (by linarith [show a_min * u ≤ x from hx])
      simpa [Real.norm_eq_abs] using
        hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound hA₂ hA₁
    have hA_diff : |A₁ - A₂| ≤ ∫ v in (0 : ℝ)..u, |a₁ (t + v) - a₂ (t + v)| := by
      have hsub_int : A₁ - A₂ = ∫ v in (0 : ℝ)..u, (a₁ (t + v) - a₂ (t + v)) :=
        (intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun v ↦ a₁ (t + v)).intervalIntegrable 0 u)
          ((by fun_prop : Continuous fun v ↦ a₂ (t + v)).intervalIntegrable 0 u)).symm
      rw [hsub_int]
      have hni := intervalIntegral.norm_integral_le_integral_norm
        (μ := volume) (f := fun v ↦ a₁ (t + v) - a₂ (t + v)) (a := (0 : ℝ)) (b := u) hu.out.le
      simpa [Real.norm_eq_abs] using hni
    rw [Real.norm_eq_abs]
    calc |Real.exp (-A₁) * f₁ (t + u) - Real.exp (-A₂) * f₂ (t + u)|
        = |Real.exp (-A₁) * (f₁ (t + u) - f₂ (t + u)) +
            (Real.exp (-A₁) - Real.exp (-A₂)) * f₂ (t + u)| := by congr 1; ring
      _ ≤ |Real.exp (-A₁) * (f₁ (t + u) - f₂ (t + u))| +
            |(Real.exp (-A₁) - Real.exp (-A₂)) * f₂ (t + u)| := abs_add_le _ _
      _ = Real.exp (-A₁) * |f₁ (t + u) - f₂ (t + u)| +
            |Real.exp (-A₁) - Real.exp (-A₂)| * |f₂ (t + u)| := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (-a_min * u) * |f₁ (t + u) - f₂ (t + u)| +
            (Real.exp (-a_min * u) * |A₁ - A₂|) * M_f := by
          gcongr
          · have := neg_le_neg hA₁; linarith
          · exact hf₂_bound (t + u)
      _ ≤ Real.exp (-a_min * u) * |f₁ (t + u) - f₂ (t + u)| +
            M_f * (Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a₁ (t + v) - a₂ (t + v)|) := by
          have : (Real.exp (-a_min * u) * |A₁ - A₂|) * M_f ≤
              (Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a₁ (t + v) - a₂ (t + v)|) * M_f := by
            gcongr
          linarith [show (Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a₁ (t + v) - a₂ (t + v)|) *
            M_f = M_f * (Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a₁ (t + v) - a₂ (t + v)|) by
            ring]
  have hnorm_le :
      |∫ u in Ioi (0 : ℝ), (Real.exp (-∫ v in (0 : ℝ)..u, a₁ (t + v)) * f₁ (t + u) -
        Real.exp (-∫ v in (0 : ℝ)..u, a₂ (t + v)) * f₂ (t + u))| ≤
      ∫ u in Ioi (0 : ℝ), ‖Real.exp (-∫ v in (0 : ℝ)..u, a₁ (t + v)) * f₁ (t + u) -
        Real.exp (-∫ v in (0 : ℝ)..u, a₂ (t + v)) * f₂ (t + u)‖ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun u ↦ Real.exp (-∫ v in (0 : ℝ)..u, a₁ (t + v)) * f₁ (t + u) -
        Real.exp (-∫ v in (0 : ℝ)..u, a₂ (t + v)) * f₂ (t + u))
  calc |∫ u in Ioi (0 : ℝ), (Real.exp (-∫ v in (0 : ℝ)..u, a₁ (t + v)) * f₁ (t + u) -
        Real.exp (-∫ v in (0 : ℝ)..u, a₂ (t + v)) * f₂ (t + u))|
      ≤ ∫ u in Ioi (0 : ℝ), ‖Real.exp (-∫ v in (0 : ℝ)..u, a₁ (t + v)) * f₁ (t + u) -
          Real.exp (-∫ v in (0 : ℝ)..u, a₂ (t + v)) * f₂ (t + u)‖ := hnorm_le
    _ ≤ ∫ u in Ioi (0 : ℝ), (Real.exp (-a_min * u) * |f₁ (t + u) - f₂ (t + u)| +
          M_f * (Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a₁ (t + v) - a₂ (t + v)|)) :=
        setIntegral_mono_on
          ((integrableOn_backwardsGreen_kernel ha₁_cont hf₁_cont ha_min hM_nn
              ha₁_ge hf₁_bound t).sub
            (integrableOn_backwardsGreen_kernel ha₂_cont hf₂_cont ha_min hM_nn
              ha₂_ge hf₂_bound t)).norm
          (hdiff_int.add (hcoeff_int.const_mul M_f)) measurableSet_Ioi hpt
    _ = (∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * |f₁ (t + u) - f₂ (t + u)|) +
          M_f * ∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) *
            ∫ v in (0 : ℝ)..u, |a₁ (t + v) - a₂ (t + v)| := by
        rw [integral_add hdiff_int (hcoeff_int.const_mul M_f), integral_const_mul]

/-- **Bohr almost periodicity of the scalar exponential backwards Green integral**:
if `a, f : ℝ → ℝ` are Bohr almost periodic with `0 < a_min ≤ a t`, then
`t ↦ ∫ s in Ioi t, Real.exp (-∫ r in t..s, a r) * f s` is Bohr almost periodic. -/
theorem isBohrAlmostPeriodic_backwardsGreen
    {a f : ℝ → ℝ} (ha : IsBohrAlmostPeriodic a) (hf : IsBohrAlmostPeriodic f)
    {a_min : ℝ} (ha_min : 0 < a_min) (ha_ge : ∀ t : ℝ, a_min ≤ a t) :
    IsBohrAlmostPeriodic (fun t ↦ ∫ s in Ioi t, Real.exp (-∫ r in t..s, a r) * f s) := by
  obtain ⟨ha_cont, _⟩ := isBohrAlmostPeriodic_iff.1 ha
  obtain ⟨hf_cont, _⟩ := isBohrAlmostPeriodic_iff.1 hf
  obtain ⟨M_f, hMf⟩ := isBounded_iff_forall_norm_le.1 hf.isBounded_range
  have hMf_nn : 0 ≤ M_f := (norm_nonneg (f 0)).trans (hMf _ ⟨0, rfl⟩)
  have hf_bound (t : ℝ) : |f t| ≤ M_f := by simpa [Real.norm_eq_abs] using hMf _ ⟨t, rfl⟩
  refine isBohrAlmostPeriodic_iff.2
    ⟨continuous_backwardsGreen ha_cont hf_cont ha_min hMf_nn ha_ge hf_bound, fun ε hε ↦ ?_⟩
  let C : ℝ := a_min⁻¹ + M_f * (a_min ^ 2)⁻¹ + 1
  have hC : 0 < C := by positivity
  obtain ⟨L, hL, hrel⟩ := (isBohrAlmostPeriodic_iff.1 (ha.prod hf)).2 (ε / C) (div_pos hε hC)
  refine ⟨L, hL, fun a₀ ↦ ?_⟩
  obtain ⟨τ, hτ, hd⟩ := hrel a₀
  refine ⟨τ, hτ, fun t ↦ ?_⟩
  have hshift_eq : (∫ s in Ioi (t + τ), Real.exp (-∫ r in (t + τ)..s, a r) * f s) =
      ∫ s in Ioi t, Real.exp (-∫ r in t..s, a (r + τ)) * f (s + τ) := by
    rw [backwardsGreen_eq_Ioi_zero a f (t + τ),
      backwardsGreen_eq_Ioi_zero (fun r ↦ a (r + τ)) (fun s ↦ f (s + τ)) t]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [add_right_comm]
  rw [Real.norm_eq_abs, hshift_eq]
  have hd_a (s : ℝ) : |a (s + τ) - a s| ≤ ε / C := by
    simpa [Real.norm_eq_abs] using (le_max_left _ _).trans (hd s)
  have hd_f (s : ℝ) : |f (s + τ) - f s| ≤ ε / C := by
    simpa [Real.norm_eq_abs] using (le_max_right _ _).trans (hd s)
  have hdiff_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-a_min * u) * |f (t + u + τ) - f (t + u)|)
      (Ioi 0) :=
    ((integrableOn_Ioi_exp_neg_mul ha_min).const_mul (ε / C)).mono'
      (by fun_prop : Continuous fun u ↦
        Real.exp (-a_min * u) * |f (t + u + τ) - f (t + u)|).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hd_f (t + u)) (Real.exp_pos _).le)
  have hcoeff_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-a_min * u) *
      ∫ v in (0 : ℝ)..u, |a (t + v + τ) - a (t + v)|) (Ioi 0) := by
    have hcont_in : Continuous (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, |a (t + v + τ) - a (t + v)|) :=
      intervalIntegral.continuous_primitive (fun a₀ b₀ ↦
        (by fun_prop : Continuous fun v ↦ |a (t + v + τ) - a (t + v)|).intervalIntegrable a₀ b₀) 0
    refine ((integrableOn_Ioi_mul_exp_neg_mul ha_min).const_mul (ε / C)).mono'
      (by fun_prop : Continuous fun u : ℝ ↦
        Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a (t + v + τ) - a (t + v)|).aestronglyMeasurable
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h1 : (∫ v in (0 : ℝ)..u, |a (t + v + τ) - a (t + v)|) ≤ u * (ε / C) := by
      have hmono :
          (∫ v in (0 : ℝ)..u, |a (t + v + τ) - a (t + v)|) ≤ ∫ _ in (0 : ℝ)..u, (ε / C) :=
        intervalIntegral.integral_mono_on hu.out.le
          ((by fun_prop : Continuous fun v ↦ |a (t + v + τ) - a (t + v)|).intervalIntegrable 0 u)
          intervalIntegrable_const fun v _ ↦ hd_a (t + v)
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg
      (intervalIntegral.integral_nonneg hu.out.le fun _ _ ↦ abs_nonneg _)]
    calc Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a (t + v + τ) - a (t + v)|
        ≤ Real.exp (-a_min * u) * (u * (ε / C)) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (ε / C) * (u * Real.exp (-a_min * u)) := by ring
  have hbound := norm_backwardsGreen_sub_le (by fun_prop : Continuous fun s ↦ a (s + τ))
    (by fun_prop : Continuous fun s ↦ f (s + τ)) ha_cont hf_cont ha_min hMf_nn
    (fun s ↦ ha_ge (s + τ)) ha_ge (fun s ↦ hf_bound (s + τ)) hf_bound t hdiff_int hcoeff_int
  have hI1 : (∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * |f (t + u + τ) - f (t + u)|) ≤
      (ε / C) * a_min⁻¹ := by
    have := setIntegral_mono_on hdiff_int ((integrableOn_Ioi_exp_neg_mul ha_min).const_mul (ε / C))
      measurableSet_Ioi fun u _ ↦ by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hd_f (t + u)) (Real.exp_pos _).le
    rwa [integral_const_mul, integral_Ioi_exp_neg_mul ha_min] at this
  have hI2 : (∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) *
      ∫ v in (0 : ℝ)..u, |a (t + v + τ) - a (t + v)|) ≤ (ε / C) * (a_min ^ 2)⁻¹ := by
    have := setIntegral_mono_on hcoeff_int
      ((integrableOn_Ioi_mul_exp_neg_mul ha_min).const_mul (ε / C)) measurableSet_Ioi fun u hu ↦ by
        have h1 : (∫ v in (0 : ℝ)..u, |a (t + v + τ) - a (t + v)|) ≤ u * (ε / C) := by
          have hmono :
              (∫ v in (0 : ℝ)..u, |a (t + v + τ) - a (t + v)|) ≤ ∫ _ in (0 : ℝ)..u, (ε / C) :=
            intervalIntegral.integral_mono_on hu.out.le
              ((by fun_prop : Continuous fun v ↦
                |a (t + v + τ) - a (t + v)|).intervalIntegrable 0 u)
              intervalIntegrable_const fun v _ ↦ hd_a (t + v)
          simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
          linarith
        calc Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a (t + v + τ) - a (t + v)|
            ≤ Real.exp (-a_min * u) * (u * (ε / C)) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = (ε / C) * (u * Real.exp (-a_min * u)) := by ring
    rwa [integral_const_mul, integral_Ioi_mul_exp_neg_mul ha_min] at this
  have hI2' : M_f * (∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) *
      ∫ v in (0 : ℝ)..u, |a (t + v + τ) - a (t + v)|) ≤ M_f * ((ε / C) * (a_min ^ 2)⁻¹) :=
    mul_le_mul_of_nonneg_left hI2 hMf_nn
  calc |(∫ s in Ioi t, Real.exp (-∫ r in t..s, a (r + τ)) * f (s + τ)) -
        (∫ s in Ioi t, Real.exp (-∫ r in t..s, a r) * f s)|
      ≤ (ε / C) * a_min⁻¹ + M_f * ((ε / C) * (a_min ^ 2)⁻¹) := by linarith
    _ = (a_min⁻¹ + M_f * (a_min ^ 2)⁻¹) * (ε / C) := by ring
    _ ≤ C * (ε / C) := by gcongr; dsimp only [C]; linarith
    _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma tendsto_ergodicMean_exp_conv_Ioc_zero {g₀ : ℝ → ℝ} (hg₀ : IsErgodicPerturbation g₀)
    {a_min M₀ U : ℝ} (_ha_min : 0 < a_min) (_hM₀_nn : 0 ≤ M₀)
    (hg₀_bound : ∀ s : ℝ, |g₀ s| ≤ M₀) (hU_pos : 0 < U) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T,
      ∫ u in (0 : ℝ)..U, Real.exp (-a_min * u) * |g₀ (t + u)|) atTop (𝓝 0) := by
  obtain ⟨hg₀_cont, _, _⟩ := isErgodicPerturbation_iff.1 hg₀
  have hswap (T : ℝ) (hT : 0 < T) :
      (∫ t in (-T)..T, ∫ u in (0 : ℝ)..U, Real.exp (-a_min * u) * |g₀ (t + u)|) =
        ∫ u in (0 : ℝ)..U, Real.exp (-a_min * u) * ∫ t in (-T)..T, |g₀ (t + u)| := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le hU_pos.le]
    simp_rw [intervalIntegral.integral_of_le hU_pos.le,
      intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← integral_const_mul]
    have hcont2 : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-a_min * p.2) * |g₀ (p.1 + p.2)|) := by
      fun_prop
    have hint2 : Integrable (Function.uncurry fun t u ↦ Real.exp (-a_min * u) * |g₀ (t + u)|)
        ((volume.restrict (Ioc (-T) T)).prod (volume.restrict (Ioc 0 U))) :=
      (Measure.prod_restrict (μ := volume) (ν := volume) (Ioc (-T) T) (Ioc 0 U)).symm ▸
        ((hcont2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
    exact MeasureTheory.integral_integral_swap hint2
  have hdom : Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..U,
      Real.exp (-a_min * u) * ((2 * T)⁻¹ * ∫ t in (-T)..T, |g₀ (t + u)|)) atTop
      (𝓝 (∫ u in (0 : ℝ)..U, 0)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ Real.exp (-a_min * u) * (M₀ + 1))
      (Filter.Eventually.of_forall fun T ↦ by
        have hpar : Continuous (fun u : ℝ ↦ ∫ t in (-T)..T, |g₀ (t + u)|) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (by fun_prop : Continuous fun p : ℝ × ℝ ↦ |g₀ (p.2 + p.1)|) (-T) T
        exact (by fun_prop : Continuous fun u : ℝ ↦
          Real.exp (-a_min * u) * ((2 * T)⁻¹ * ∫ t in (-T)..T, |g₀ (t + u)|)).aestronglyMeasurable)
      ?_ ((by fun_prop : Continuous fun u : ℝ ↦
        Real.exp (-a_min * u) * (M₀ + 1)).intervalIntegrable 0 U)
      (Filter.Eventually.of_forall fun u _ ↦ by
        obtain ⟨_, _, hu_tend⟩ := isErgodicPerturbation_iff.1 (hg₀.comp_add_right u)
        simpa [Real.norm_eq_abs] using hu_tend.const_mul (Real.exp (-a_min * u)))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine Filter.Eventually.of_forall fun u _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hnn : 0 ≤ (2 * T)⁻¹ * ∫ t in (-T)..T, |g₀ (t + u)| :=
      mul_nonneg (inv_nonneg.2 (by linarith))
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _)
    rw [abs_of_nonneg hnn]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h1 : (∫ t in (-T)..T, |g₀ (t + u)|) ≤ 2 * T * (M₀ + 1) := by
      have hmono : (∫ t in (-T)..T, |g₀ (t + u)|) ≤ ∫ _ in (-T)..T, (M₀ + 1) :=
        intervalIntegral.integral_mono_on (by linarith)
          ((by fun_prop : Continuous fun t ↦ |g₀ (t + u)|).intervalIntegrable (-T) T)
          intervalIntegrable_const
          fun t _ ↦ (hg₀_bound (t + u)).trans (by linarith)
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul] at hmono
      exact hmono
    calc (2 * T)⁻¹ * ∫ t in (-T)..T, |g₀ (t + u)|
        ≤ (2 * T)⁻¹ * (2 * T * (M₀ + 1)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (by linarith))
      _ = M₀ + 1 := by rw [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  rw [intervalIntegral.integral_zero] at hdom
  refine hdom.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [hswap T hT, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  ring

private lemma isErgodicPerturbation_exp_conv_Ioi {g₀ : ℝ → ℝ} (hg₀ : IsErgodicPerturbation g₀)
    {a_min : ℝ} (ha_min : 0 < a_min) :
    IsErgodicPerturbation (fun t ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * |g₀ (t + u)|) := by
  obtain ⟨hg₀_cont, hg₀_bdd, _⟩ := isErgodicPerturbation_iff.1 hg₀
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.1 hg₀_bdd
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (g₀ 0)).trans (hM₀ _ ⟨0, rfl⟩)
  have hg₀_bound (s : ℝ) : |g₀ s| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ _ ⟨s, rfl⟩
  have heq_green : (fun t ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * |g₀ (t + u)|) =
      fun t ↦ ∫ s in Ioi t, Real.exp (-∫ _ in t..s, a_min) * |g₀ s| := by
    ext t; rw [backwardsGreen_eq_Ioi_zero (fun _ ↦ a_min) (fun s ↦ |g₀ s|) t]; simp [mul_comm]
  have hcont : Continuous (fun t ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * |g₀ (t + u)|) := by
    rw [heq_green]
    exact continuous_backwardsGreen continuous_const hg₀_cont.abs ha_min hM₀_nn
      (fun _ ↦ le_rfl) (fun s ↦ by simpa using hg₀_bound s)
  have hint_t (t : ℝ) :
      IntegrableOn (fun u : ℝ ↦ Real.exp (-a_min * u) * |g₀ (t + u)|) (Ioi 0) := by
    simpa [mul_comm] using integrableOn_backwardsGreen_kernel continuous_const hg₀_cont.abs ha_min
      hM₀_nn (fun _ ↦ le_rfl) (fun s ↦ by simpa using hg₀_bound s) t
  have hbdd : Bornology.IsBounded
      (range fun t ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * |g₀ (t + u)|) := by
    refine isBounded_iff_forall_norm_le.2 ⟨M₀ * a_min⁻¹, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hnn : 0 ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * |g₀ (t + u)| :=
      setIntegral_nonneg measurableSet_Ioi fun u _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have h1 := setIntegral_mono_on (hint_t t) ((integrableOn_Ioi_exp_neg_mul ha_min).const_mul M₀)
      measurableSet_Ioi fun u _ ↦ by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hg₀_bound (t + u)) (Real.exp_pos _).le
    rwa [integral_const_mul, integral_Ioi_exp_neg_mul ha_min] at h1
  refine isErgodicPerturbation_iff.2 ⟨hcont, hbdd, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  let U : ℝ := max 1 (Real.log (2 * (M₀ + 1) * a_min⁻¹ / ε) / a_min + 1)
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htail_small : (M₀ + 1) * a_min⁻¹ * Real.exp (-a_min * U) ≤ ε / 2 := by
    have hlog : Real.log (2 * (M₀ + 1) * a_min⁻¹ / ε) ≤ a_min * U := by
      have h1 : Real.log (2 * (M₀ + 1) * a_min⁻¹ / ε) / a_min ≤ U := by
        linarith [le_max_right 1 (Real.log (2 * (M₀ + 1) * a_min⁻¹ / ε) / a_min + 1)]
      have h2 := (div_le_iff₀ ha_min).1 h1
      linarith
    have hexp : Real.exp (-a_min * U) ≤ ε / (2 * (M₀ + 1) * a_min⁻¹) := by
      calc Real.exp (-a_min * U) ≤ Real.exp (-Real.log (2 * (M₀ + 1) * a_min⁻¹ / ε)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = (Real.exp (Real.log (2 * (M₀ + 1) * a_min⁻¹ / ε)))⁻¹ :=
            Real.exp_neg (Real.log (2 * (M₀ + 1) * a_min⁻¹ / ε))
        _ = ε / (2 * (M₀ + 1) * a_min⁻¹) := by
            rw [Real.exp_log (by positivity), inv_div]
    calc (M₀ + 1) * a_min⁻¹ * Real.exp (-a_min * U)
        ≤ (M₀ + 1) * a_min⁻¹ * (ε / (2 * (M₀ + 1) * a_min⁻¹)) := by gcongr
      _ = ε / 2 := by field_simp
  have htail_bound (t : ℝ) :
      (∫ u in Ioi U, Real.exp (-a_min * u) * |g₀ (t + u)|) ≤ ε / 2 := by
    have hshift : (∫ u in Ioi U, Real.exp (-a_min * u) * |g₀ (t + u)|) =
        Real.exp (-a_min * U) * ∫ v in Ioi (0 : ℝ), Real.exp (-a_min * v) * |g₀ (t + U + v)| := by
      have hpre : (fun v : ℝ ↦ v + U) ⁻¹' Ioi U = Ioi (0 : ℝ) := by ext v; simp
      have heq := (measurePreserving_add_right volume U).setIntegral_preimage_emb
        (measurableEmbedding_addRight U) (fun u ↦ Real.exp (-a_min * u) * |g₀ (t + u)|) (Ioi U)
      rw [hpre] at heq
      rw [← heq, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      rw [show -a_min * (v + U) = -a_min * U + -a_min * v by ring, Real.exp_add,
        show t + (v + U) = t + U + v by ring]
      ring
    rw [hshift]
    have hinner : (∫ v in Ioi (0 : ℝ), Real.exp (-a_min * v) * |g₀ (t + U + v)|) ≤
        (M₀ + 1) * a_min⁻¹ := by
      have h1 := setIntegral_mono_on (hint_t (t + U))
        ((integrableOn_Ioi_exp_neg_mul ha_min).const_mul (M₀ + 1)) measurableSet_Ioi fun v _ ↦ by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right
            ((hg₀_bound (t + U + v)).trans (by linarith)) (Real.exp_pos _).le
      rwa [integral_const_mul, integral_Ioi_exp_neg_mul ha_min] at h1
    calc Real.exp (-a_min * U) * ∫ v in Ioi (0 : ℝ), Real.exp (-a_min * v) * |g₀ (t + U + v)|
        ≤ Real.exp (-a_min * U) * ((M₀ + 1) * a_min⁻¹) :=
          mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le
      _ = (M₀ + 1) * a_min⁻¹ * Real.exp (-a_min * U) := mul_comm _ _
      _ ≤ ε / 2 := htail_small
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.1
    (tendsto_ergodicMean_exp_conv_Ioc_zero hg₀ ha_min hM₀_nn hg₀_bound hU_pos)
    (ε / 2) (by positivity)
  refine ⟨max R₀ 1, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans hT)
  have hhead_lt : (2 * T)⁻¹ * ∫ t in (-T)..T,
      ∫ u in (0 : ℝ)..U, Real.exp (-a_min * u) * |g₀ (t + u)| < ε / 2 := by
    have := hR₀ T ((le_max_left R₀ 1).trans hT)
    have hnn : 0 ≤ (2 * T)⁻¹ * ∫ t in (-T)..T,
        ∫ u in (0 : ℝ)..U, Real.exp (-a_min * u) * |g₀ (t + u)| :=
      mul_nonneg (inv_nonneg.2 (by linarith))
        (intervalIntegral.integral_nonneg (by linarith) fun t _ ↦
          intervalIntegral.integral_nonneg hU_pos.le fun u _ ↦
            mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at this
  have hsplit_t (t : ℝ) :
      (∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * |g₀ (t + u)|) =
        (∫ u in (0 : ℝ)..U, Real.exp (-a_min * u) * |g₀ (t + u)|) +
          ∫ u in Ioi U, Real.exp (-a_min * u) * |g₀ (t + u)| := by
    rw [intervalIntegral.integral_of_le hU_pos.le, ← Ioc_union_Ioi_eq_Ioi hU_pos.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((hint_t t).mono_set Ioc_subset_Ioi_self) ((hint_t t).mono_set (Ioi_subset_Ioi hU_pos.le))]
  have hnn_tot : 0 ≤ (2 * T)⁻¹ * ∫ t in (-T)..T,
      ‖∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * |g₀ (t + u)|‖ :=
    mul_nonneg (inv_nonneg.2 (by linarith))
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_tot]
  have hint_split : (∫ t in (-T)..T, ‖∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * |g₀ (t + u)|‖) ≤
      (∫ t in (-T)..T, ∫ u in (0 : ℝ)..U, Real.exp (-a_min * u) * |g₀ (t + u)|) +
        2 * T * (ε / 2) := by
    have hcont_par : Continuous (fun t : ℝ ↦
        ∫ u in (0 : ℝ)..U, Real.exp (-a_min * u) * |g₀ (t + u)|) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Real.exp (-a_min * p.2) * |g₀ (p.1 + p.2)|) 0 U
    have h1 :
        (∫ t in (-T)..T, ‖∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * |g₀ (t + u)|‖) ≤
          ∫ t in (-T)..T,
            ((∫ u in (0 : ℝ)..U, Real.exp (-a_min * u) * |g₀ (t + u)|) + ε / 2) :=
      intervalIntegral.integral_mono_on (by linarith)
        (hcont.norm.intervalIntegrable (-T) T)
        ((hcont_par.add continuous_const).intervalIntegrable (-T) T)
        fun t _ ↦ by
          have hnn_inner : 0 ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * |g₀ (t + u)| :=
            setIntegral_nonneg measurableSet_Ioi
              fun u _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn_inner, hsplit_t t]
          linarith [htail_bound t]
    rw [intervalIntegral.integral_add (hcont_par.intervalIntegrable (-T) T)
      intervalIntegrable_const] at h1
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul] at h1
    exact h1
  calc (2 * T)⁻¹ * ∫ t in (-T)..T, ‖∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * |g₀ (t + u)|‖
      ≤ (2 * T)⁻¹ * ((∫ t in (-T)..T, ∫ u in (0 : ℝ)..U, Real.exp (-a_min * u) * |g₀ (t + u)|) +
          2 * T * (ε / 2)) := mul_le_mul_of_nonneg_left hint_split (inv_nonneg.2 (by linarith))
    _ = ((2 * T)⁻¹ * ∫ t in (-T)..T, ∫ u in (0 : ℝ)..U, Real.exp (-a_min * u) * |g₀ (t + u)|) +
          ε / 2 := by rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
    _ < ε := by linarith

private lemma integral_Ioi_exp_integral_Ioc_eq {a₀ : ℝ → ℝ} (ha₀_cont : Continuous a₀)
    {a_min M₀ : ℝ} (ha_min : 0 < a_min) (hM₀_nn : 0 ≤ M₀) (ha₀_bound : ∀ s : ℝ, |a₀ s| ≤ M₀)
    (t : ℝ) :
    (∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a₀ (t + v)|) =
      a_min⁻¹ * ∫ v in Ioi (0 : ℝ), Real.exp (-a_min * v) * |a₀ (t + v)| := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (if p.2 ≤ p.1 then Real.exp (-a_min * p.1) * |a₀ (t + p.2)| else 0)
  have hF_meas : Measurable F := by
    refine ENNReal.measurable_ofReal.comp
      (Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const)
    exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Real.exp (-a_min * p.1) * |a₀ (t + p.2)|).measurable
  have hleft : (lintegral μ₀ fun u ↦ lintegral μ₀ fun v ↦ F (u, v)) =
      ENNReal.ofReal
        (∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a₀ (t + v)|) := by
    have hinner (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
        (lintegral μ₀ fun v ↦ F (u, v)) =
          ENNReal.ofReal (Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a₀ (t + v)|) := by
      have hind : (fun v : ℝ ↦ F (u, v)) =
          (Iic u).indicator fun v ↦ ENNReal.ofReal (Real.exp (-a_min * u) * |a₀ (t + v)|) := by
        ext v; by_cases hv : v ≤ u <;> simp [F, hv]
      have hint_slice : IntegrableOn (fun v : ℝ ↦ Real.exp (-a_min * u) * |a₀ (t + v)|) (Ioc 0 u) :=
        (by fun_prop : Continuous fun v ↦ Real.exp (-a_min * u) * |a₀ (t + v)|).integrableOn_Ioc
      rw [hind, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi, ← ofReal_integral_eq_lintegral_ofReal hint_slice
          (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _)),
        integral_const_mul, intervalIntegral.integral_of_le hu.out.le]
    rw [lintegral_congr_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact hinner u hu)]
    have hint_outer : IntegrableOn
        (fun u : ℝ ↦ Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a₀ (t + v)|) (Ioi 0) := by
      have hcont_in : Continuous (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, |a₀ (t + v)|) :=
        intervalIntegral.continuous_primitive (fun a₀' b₀' ↦
          (by fun_prop : Continuous fun v ↦ |a₀ (t + v)|).intervalIntegrable a₀' b₀') 0
      refine ((integrableOn_Ioi_mul_exp_neg_mul ha_min).const_mul M₀).mono'
        (by fun_prop : Continuous fun u : ℝ ↦
          Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a₀ (t + v)|).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have h1 : (∫ v in (0 : ℝ)..u, |a₀ (t + v)|) ≤ u * M₀ := by
        have hmono : (∫ v in (0 : ℝ)..u, |a₀ (t + v)|) ≤ ∫ _ in (0 : ℝ)..u, M₀ :=
          intervalIntegral.integral_mono_on hu.out.le
            ((by fun_prop : Continuous fun v ↦ |a₀ (t + v)|).intervalIntegrable 0 u)
            intervalIntegrable_const fun v _ ↦ ha₀_bound (t + v)
        simpa using hmono
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg
        (intervalIntegral.integral_nonneg hu.out.le fun _ _ ↦ abs_nonneg _)]
      calc Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a₀ (t + v)|
          ≤ Real.exp (-a_min * u) * (u * M₀) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = M₀ * (u * Real.exp (-a_min * u)) := by ring
    exact (ofReal_integral_eq_lintegral_ofReal hint_outer
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact mul_nonneg (Real.exp_pos _).le
            (intervalIntegral.integral_nonneg hu.out.le fun _ _ ↦ abs_nonneg _))).symm
  have hright : (lintegral μ₀ fun v ↦ lintegral μ₀ fun u ↦ F (u, v)) =
      ENNReal.ofReal (a_min⁻¹ * ∫ v in Ioi (0 : ℝ), Real.exp (-a_min * v) * |a₀ (t + v)|) := by
    have hinner (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) :
        (lintegral μ₀ fun u ↦ F (u, v)) =
          ENNReal.ofReal (a_min⁻¹ * (Real.exp (-a_min * v) * |a₀ (t + v)|)) := by
      have hind : (fun u : ℝ ↦ F (u, v)) =
          (Ici v).indicator fun u ↦ ENNReal.ofReal (Real.exp (-a_min * u) * |a₀ (t + v)|) := by
        ext u; by_cases hu : v ≤ u <;> simp [F, hu]
      have hv_sub : Ici v ⊆ Ioi (0 : ℝ) := Ici_subset_Ioi.2 hv.out
      rw [hind, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        inter_eq_left.2 hv_sub, ← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_Ioi_exp_neg_mul ha_min).mono_set hv_sub |>.mul_const _)
          (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _)),
        integral_mul_const]
      have hshift_int :
          (∫ u in Ici v, Real.exp (-a_min * u)) = a_min⁻¹ * Real.exp (-a_min * v) := by
        rw [integral_Ici_eq_integral_Ioi]
        have hpre : (fun w : ℝ ↦ w + v) ⁻¹' Ioi v = Ioi (0 : ℝ) := by ext w; simp
        rw [← (measurePreserving_add_right volume v).setIntegral_preimage_emb
          (measurableEmbedding_addRight v) (fun u ↦ Real.exp (-a_min * u)) (Ioi v), hpre]
        have hrew : (∫ w in Ioi (0 : ℝ), Real.exp (-a_min * (w + v))) =
            Real.exp (-a_min * v) * ∫ w in Ioi (0 : ℝ), Real.exp (-a_min * w) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
          rw [show -a_min * (w + v) = -a_min * v + -a_min * w by ring, Real.exp_add]
        rw [hrew, integral_Ioi_exp_neg_mul ha_min]; ring
      rw [hshift_int]; ring_nf
    rw [lintegral_congr_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv; exact hinner v hv)]
    have hint_v : IntegrableOn (fun v : ℝ ↦ Real.exp (-a_min * v) * |a₀ (t + v)|) (Ioi 0) := by
      simpa [mul_comm] using integrableOn_backwardsGreen_kernel continuous_const ha₀_cont.abs ha_min
        hM₀_nn (fun _ ↦ le_rfl) (fun s ↦ by simpa using ha₀_bound s) t
    have hpull :
        (lintegral μ₀ fun v ↦ ENNReal.ofReal (a_min⁻¹ * (Real.exp (-a_min * v) * |a₀ (t + v)|))) =
        ENNReal.ofReal (∫ v in Ioi (0 : ℝ), a_min⁻¹ * (Real.exp (-a_min * v) * |a₀ (t + v)|)) :=
      (ofReal_integral_eq_lintegral_ofReal (hint_v.const_mul _)
        (Filter.Eventually.of_forall fun _ ↦
          mul_nonneg (inv_nonneg.2 ha_min.le) (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)))).symm
    rw [hpull, integral_const_mul]
  have htonelli :
      (lintegral μ₀ fun u ↦ lintegral μ₀ fun v ↦ F (u, v)) =
        lintegral μ₀ fun v ↦ lintegral μ₀ fun u ↦ F (u, v) :=
    lintegral_lintegral_swap hF_meas.aemeasurable
  rw [hleft, hright] at htonelli
  have hnn1 : 0 ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a₀ (t + v)| :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦ mul_nonneg (Real.exp_pos _).le
      (intervalIntegral.integral_nonneg hu.out.le fun _ _ ↦ abs_nonneg _)
  have hnn2 : 0 ≤ a_min⁻¹ * ∫ v in Ioi (0 : ℝ), Real.exp (-a_min * v) * |a₀ (t + v)| :=
    mul_nonneg (inv_nonneg.2 ha_min.le)
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).1 htonelli

/-- **Pseudo almost periodicity of the scalar exponential backwards Green integral**:
if `a, f : ℝ → ℝ` are pseudo almost periodic with `0 < a_min ≤ a t`, then
`t ↦ ∫ s in Ioi t, Real.exp (-∫ r in t..s, a r) * f s` is pseudo almost periodic. -/
theorem isPseudoAlmostPeriodic_backwardsGreen
    {a f : ℝ → ℝ} (ha : IsPseudoAlmostPeriodic a) (hf : IsPseudoAlmostPeriodic f)
    {a_min : ℝ} (ha_min : 0 < a_min) (ha_ge : ∀ t : ℝ, a_min ≤ a t) :
    IsPseudoAlmostPeriodic (fun t ↦ ∫ s in Ioi t, Real.exp (-∫ r in t..s, a r) * f s) := by
  obtain ⟨a₁, a₀, ha₁, ha₀, rfl⟩ := isPseudoAlmostPeriodic_iff.1 ha
  obtain ⟨f₁, f₀, hf₁, hf₀, rfl⟩ := isPseudoAlmostPeriodic_iff.1 hf
  obtain ⟨ha₁_cont, _⟩ := isBohrAlmostPeriodic_iff.1 ha₁
  obtain ⟨hf₁_cont, _⟩ := isBohrAlmostPeriodic_iff.1 hf₁
  obtain ⟨ha₀_cont, ha₀_bdd, _⟩ := isErgodicPerturbation_iff.1 ha₀
  obtain ⟨hf₀_cont, hf₀_bdd, _⟩ := isErgodicPerturbation_iff.1 hf₀
  have ha₁_ge : ∀ t : ℝ, a_min ≤ a₁ t := le_bohr_of_le_add_ergodic ha₁ ha₀ ha_ge
  obtain ⟨M_f, hMf⟩ := isBounded_iff_forall_norm_le.1
    (hf₁.isPseudoAlmostPeriodic.add hf₀.isPseudoAlmostPeriodic).isBounded_range
  have hMf_nn : 0 ≤ M_f := (norm_nonneg ((f₁ + f₀) 0)).trans (hMf _ ⟨0, rfl⟩)
  have hf_bound (t : ℝ) : |(f₁ + f₀) t| ≤ M_f := by simpa [Real.norm_eq_abs] using hMf _ ⟨t, rfl⟩
  have hf₁_bound (t : ℝ) : |f₁ t| ≤ M_f := by
    have hsup := hf₁.norm_le_norm_add_ergodic hf₀ t
    rw [Real.norm_eq_abs] at hsup
    refine hsup.trans (ciSup_le fun s ↦ ?_)
    simpa [Real.norm_eq_abs] using hMf _ ⟨s, rfl⟩
  obtain ⟨M_a₀, hMa₀⟩ := isBounded_iff_forall_norm_le.1 ha₀_bdd
  have hMa₀_nn : 0 ≤ M_a₀ := (norm_nonneg (a₀ 0)).trans (hMa₀ _ ⟨0, rfl⟩)
  have ha₀_bound (t : ℝ) : |a₀ t| ≤ M_a₀ := by simpa [Real.norm_eq_abs] using hMa₀ _ ⟨t, rfl⟩
  let G : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ :=
    fun b g t ↦ ∫ s in Ioi t, Real.exp (-∫ r in t..s, b r) * g s
  have hbohr : IsBohrAlmostPeriodic (G a₁ f₁) :=
    isBohrAlmostPeriodic_backwardsGreen ha₁ hf₁ ha_min ha₁_ge
  let R : ℝ → ℝ := fun t ↦ G (a₁ + a₀) (f₁ + f₀) t - G a₁ f₁ t
  have hR_cont : Continuous R :=
    (continuous_backwardsGreen (ha₁_cont.add ha₀_cont) (hf₁_cont.add hf₀_cont)
      ha_min hMf_nn ha_ge hf_bound).sub
      (continuous_backwardsGreen ha₁_cont hf₁_cont ha_min hMf_nn ha₁_ge hf₁_bound)
  let Φ_f : ℝ → ℝ := fun t ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * |f₀ (t + u)|
  let Φ_a : ℝ → ℝ := fun t ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * |a₀ (t + u)|
  have hΦ_f_erg : IsErgodicPerturbation Φ_f := isErgodicPerturbation_exp_conv_Ioi hf₀ ha_min
  have hΦ_a_erg : IsErgodicPerturbation Φ_a := isErgodicPerturbation_exp_conv_Ioi ha₀ ha_min
  have hR_bound (t : ℝ) : ‖R t‖ ≤ (Φ_f + (M_f * a_min⁻¹) • Φ_a) t := by
    have hdiff_int : IntegrableOn
        (fun u : ℝ ↦ Real.exp (-a_min * u) * |(f₁ + f₀) (t + u) - f₁ (t + u)|) (Ioi 0) := by
      have heq : (fun u : ℝ ↦ Real.exp (-a_min * u) * |(f₁ + f₀) (t + u) - f₁ (t + u)|) =
          fun u ↦ Real.exp (-a_min * u) * |f₀ (t + u)| := by ext u; simp
      rw [heq]
      obtain ⟨Mf₀, hMf₀⟩ := isBounded_iff_forall_norm_le.1 hf₀_bdd
      simpa [mul_comm] using integrableOn_backwardsGreen_kernel continuous_const hf₀_cont.abs
        ha_min ((norm_nonneg (f₀ 0)).trans (hMf₀ _ ⟨0, rfl⟩)) (fun _ ↦ le_rfl)
        (fun s ↦ by simpa [Real.norm_eq_abs] using hMf₀ _ ⟨s, rfl⟩) t
    have hcoeff_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-a_min * u) *
        ∫ v in (0 : ℝ)..u, |(a₁ + a₀) (t + v) - a₁ (t + v)|) (Ioi 0) := by
      have heq : (fun u : ℝ ↦ Real.exp (-a_min * u) *
          ∫ v in (0 : ℝ)..u, |(a₁ + a₀) (t + v) - a₁ (t + v)|) =
          fun u ↦ Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a₀ (t + v)| := by ext u; simp
      rw [heq]
      have hcont_in : Continuous (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, |a₀ (t + v)|) :=
        intervalIntegral.continuous_primitive (fun a₀' b₀' ↦
          (by fun_prop : Continuous fun v ↦ |a₀ (t + v)|).intervalIntegrable a₀' b₀') 0
      refine ((integrableOn_Ioi_mul_exp_neg_mul ha_min).const_mul M_a₀).mono'
        (by fun_prop : Continuous fun u : ℝ ↦
          Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a₀ (t + v)|).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have h1 : (∫ v in (0 : ℝ)..u, |a₀ (t + v)|) ≤ u * M_a₀ := by
        have hmono : (∫ v in (0 : ℝ)..u, |a₀ (t + v)|) ≤ ∫ _ in (0 : ℝ)..u, M_a₀ :=
          intervalIntegral.integral_mono_on hu.out.le
            ((by fun_prop : Continuous fun v ↦ |a₀ (t + v)|).intervalIntegrable 0 u)
            intervalIntegrable_const fun v _ ↦ ha₀_bound (t + v)
        simpa using hmono
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg
        (intervalIntegral.integral_nonneg hu.out.le fun _ _ ↦ abs_nonneg _)]
      calc Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a₀ (t + v)|
          ≤ Real.exp (-a_min * u) * (u * M_a₀) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = M_a₀ * (u * Real.exp (-a_min * u)) := by ring
    have hsub := norm_backwardsGreen_sub_le (ha₁_cont.add ha₀_cont) (hf₁_cont.add hf₀_cont)
      ha₁_cont hf₁_cont ha_min hMf_nn ha_ge ha₁_ge hf_bound hf₁_bound t hdiff_int hcoeff_int
    have hdiff_eq : (∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * |(f₁ + f₀) (t + u) - f₁ (t + u)|) =
        Φ_f t := by
      dsimp only [Φ_f]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp
    have hcoeff_eq : (∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) *
        ∫ v in (0 : ℝ)..u, |(a₁ + a₀) (t + v) - a₁ (t + v)|) = a_min⁻¹ * Φ_a t := by
      have heq : (∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) *
          ∫ v in (0 : ℝ)..u, |(a₁ + a₀) (t + v) - a₁ (t + v)|) =
          ∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) * ∫ v in (0 : ℝ)..u, |a₀ (t + v)| := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        congr 1; exact intervalIntegral.integral_congr fun v _ ↦ by simp
      rw [heq, integral_Ioi_exp_integral_Ioc_eq ha₀_cont ha_min hMa₀_nn ha₀_bound t]
    have hcoeff_eq' : M_f * (∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) *
        ∫ v in (0 : ℝ)..u, |(a₁ + a₀) (t + v) - a₁ (t + v)|) = M_f * (a_min⁻¹ * Φ_a t) := by
      rw [hcoeff_eq]
    have hdiff_eq' : (∫ u in Ioi (0 : ℝ), Real.exp (-a_min * u) *
        |f₁ (t + u) + f₀ (t + u) - f₁ (t + u)|) = Φ_f t := hdiff_eq
    rw [Real.norm_eq_abs]
    dsimp only [R, G, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsub hcoeff_eq' ⊢
    linarith
  have hsum_erg : IsErgodicPerturbation (Φ_f + (M_f * a_min⁻¹) • Φ_a) :=
    hΦ_f_erg.add (hΦ_a_erg.smul (M_f * a_min⁻¹))
  obtain ⟨hsum_cont, hsum_bdd, hsum_tend⟩ := isErgodicPerturbation_iff.1 hsum_erg
  have hsum_nn (t : ℝ) : 0 ≤ (Φ_f + (M_f * a_min⁻¹) • Φ_a) t :=
    add_nonneg (setIntegral_nonneg measurableSet_Ioi fun u _ ↦
        mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (mul_nonneg (mul_nonneg hMf_nn (inv_nonneg.2 ha_min.le))
        (setIntegral_nonneg measurableSet_Ioi fun u _ ↦
          mul_nonneg (Real.exp_pos _).le (abs_nonneg _)))
  have hsum_tend' :
      Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, (Φ_f + (M_f * a_min⁻¹) • Φ_a) t)
        atTop (𝓝 0) :=
    hsum_tend.congr fun T ↦ by
      congr 1
      exact intervalIntegral.integral_congr fun t _ ↦ Real.norm_of_nonneg (hsum_nn t)
  have hR_erg : IsErgodicPerturbation R := by
    obtain ⟨M_sum, hM_sum⟩ := isBounded_iff_forall_norm_le.1 hsum_bdd
    refine isErgodicPerturbation_iff.2 ⟨hR_cont, isBounded_iff_forall_norm_le.2 ⟨M_sum, by
      rintro _ ⟨t, rfl⟩
      have h1 : ‖(Φ_f + (M_f * a_min⁻¹) • Φ_a) t‖ ≤ M_sum := hM_sum _ ⟨t, rfl⟩
      rw [Real.norm_of_nonneg (hsum_nn t)] at h1
      exact (hR_bound t).trans h1⟩,
      tendsto_ergodicMean_zero_of_bound hR_cont hsum_cont hR_bound hsum_tend'⟩
  have hdecomp : G (a₁ + a₀) (f₁ + f₀) = G a₁ f₁ + R := by ext t; simp [R]
  change IsPseudoAlmostPeriodic (G (a₁ + a₀) (f₁ + f₀))
  rw [hdecomp]
  exact hbohr.isPseudoAlmostPeriodic.add hR_erg.isPseudoAlmostPeriodic

end BackwardsGreen

end ODE
