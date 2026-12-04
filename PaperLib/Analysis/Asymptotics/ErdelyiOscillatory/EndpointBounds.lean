module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.FresnelTransition
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Endpoint Algebraic Singularity Bounds for Oscillatory Integrals

This module establishes Erdélyi's elementary oscillatory integral estimates for algebraic endpoint
singularities `(x - a)^α` and `(b - x)^α` (`α > -1`) against `exp (I * q * x)` on compact
intervals `[a, b]`, together with explicit Fresnel-tail leading asymptotics for `α = -1/2`.

## Main declarations

* `Asymptotics.norm_integral_Icc_rpow_neg_half_mul_cexp_le`,
  `Asymptotics.norm_integral_Icc_sub_rpow_neg_half_mul_cexp_le`: explicit `5 / √q` bounds for
  `α = -1/2` via Fresnel tail estimates from
  `PaperLib.Analysis.SpecialFunctions.FresnelTransition`.
* `Asymptotics.norm_integral_Icc_rpow_neg_half_mul_cexp_sub_le`,
  `Asymptotics.norm_integral_Icc_sub_rpow_neg_half_mul_cexp_sub_le`: explicit `O(q⁻¹ + q⁻²)`
  asymptotic error bounds for `α = -1/2` around `√π * exp (±I * π / 4) * exp (I * q * c) * q⁻¹/²`.
* `Asymptotics.exists_const_norm_integral_Icc_rpow_mul_cexp_le_of_nonpos`,
  `Asymptotics.exists_const_norm_integral_Icc_sub_rpow_mul_cexp_le_of_nonpos`: `O(q^(-(α + 1)))`
  bounds for `-1 < α ≤ 0`.
* `Asymptotics.exists_const_norm_integral_Icc_rpow_mul_cexp_le`,
  `Asymptotics.exists_const_norm_integral_Icc_sub_rpow_mul_cexp_le`: general `O(q^(-min (α + 1) 1))`
  bounds for all `α > -1`.
* `Asymptotics.norm_integral_Icc_zero_one_rpow_neg_half_mul_cexp_le`,
  `Asymptotics.not_exists_const_norm_integral_Icc_id_mul_cexp_le`: positive and sharpness
  witnesses for `α = -1/2` and `α = 1`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Asymptotics

private lemma fresnel_lead_const_eq :
    ((Real.fresnelCosTail 0 : ℂ) - Complex.I * (Real.fresnelSinTail 0 : ℂ)) =
      ((√Real.pi / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
  rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero,
    show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsqrt : √Real.pi / 2 * (√2 / 2) = √(Real.pi / 2) / 2 := by
    rw [div_mul_div_comm, ← Real.sqrt_mul Real.pi_pos.le,
      show Real.pi * 2 = Real.pi / 2 * 2 ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  apply Complex.ext
  · simp [hsqrt]
  · simp [hsqrt]

private lemma integral_exp_neg_I_sq_eq (R : ℝ) :
    ∫ y in (0 : ℝ)..R, Complex.exp (-Complex.I * (y : ℂ) ^ 2) =
      ((Real.fresnelCosTail 0 : ℂ) - Complex.I * (Real.fresnelSinTail 0 : ℂ)) -
        starRingEnd ℂ ((Real.fresnelCosTail R : ℂ) + Complex.I * (Real.fresnelSinTail R : ℂ)) := by
  have hpt : ∀ y : ℝ, Complex.exp (-Complex.I * (y : ℂ) ^ 2) =
      ((Real.cos (y ^ 2) : ℝ) : ℂ) - Complex.I * ((Real.sin (y ^ 2) : ℝ) : ℂ) := fun y ↦ by
    rw [show -Complex.I * (y : ℂ) ^ 2 = ((-(y ^ 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hc : IntervalIntegrable (fun y : ℝ ↦ ((Real.cos (y ^ 2) : ℝ) : ℂ)) volume 0 R :=
    (by fun_prop : Continuous fun y : ℝ ↦ ((Real.cos (y ^ 2) : ℝ) : ℂ)).intervalIntegrable 0 R
  have hs : IntervalIntegrable (fun y : ℝ ↦ Complex.I * ((Real.sin (y ^ 2) : ℝ) : ℂ))
      volume 0 R :=
    (by fun_prop : Continuous fun y : ℝ ↦
      Complex.I * ((Real.sin (y ^ 2) : ℝ) : ℂ)).intervalIntegrable 0 R
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub hc hs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    Real.intervalIntegral_cos_sq_eq, Real.intervalIntegral_sin_sq_eq]
  simp only [Real.fresnelCosTail_def, Real.fresnelSinTail_def, zero_mul, Real.fresnelC_zero,
    Real.fresnelS_zero, sub_zero, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma norm_integral_exp_neg_I_sq_sub_le {R : ℝ} (hR : 0 < R) :
    ‖(∫ y in (0 : ℝ)..R, Complex.exp (-Complex.I * (y : ℂ) ^ 2)) -
        ((√Real.pi / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))‖ ≤
      1 / (2 * R) + 1 / (2 * R ^ 3) := by
  let z : ℂ := (Real.fresnelCosTail R : ℂ) + Complex.I * (Real.fresnelSinTail R : ℂ)
  let w : ℂ := -Complex.exp (Complex.I * (R : ℂ) ^ 2) / (2 * Complex.I * (R : ℂ))
  have hsub_eq :
      (∫ y in (0 : ℝ)..R, Complex.exp (-Complex.I * (y : ℂ) ^ 2)) -
          ((√Real.pi / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        -(starRingEnd ℂ z) := by
    rw [integral_exp_neg_I_sq_eq, fresnel_lead_const_eq]
    dsimp [z]
    ring
  rw [hsub_eq, norm_neg, Complex.norm_conj]
  have htail := Real.norm_fresnelCosTail_add_im_fresnelSinTail_sub_le hR
  have hw : ‖w‖ = 1 / (2 * R) := by
    dsimp only [w]
    rw [norm_div, norm_neg,
      show Complex.I * (R : ℂ) ^ 2 = ((R ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, norm_mul, norm_mul,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num),
      Complex.norm_I, mul_one, Complex.norm_of_nonneg hR.le]
  calc
    ‖z‖ = ‖w + (z - w)‖ := by ring_nf
    _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
    _ ≤ 1 / (2 * R) + 1 / (2 * R ^ 3) := by rw [hw]; gcongr

private lemma norm_integral_exp_I_sq_sub_le {R : ℝ} (hR : 0 < R) :
    ‖(∫ y in (0 : ℝ)..R, Complex.exp (Complex.I * (y : ℂ) ^ 2)) -
        ((√Real.pi / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))‖ ≤
      1 / (2 * R) + 1 / (2 * R ^ 3) := by
  have hconj :
      starRingEnd ℂ
          ((∫ y in (0 : ℝ)..R, Complex.exp (Complex.I * (y : ℂ) ^ 2)) -
            ((√Real.pi / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) =
        (∫ y in (0 : ℝ)..R, Complex.exp (-Complex.I * (y : ℂ) ^ 2)) -
          ((√Real.pi / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
    rw [map_sub, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_of_le hR.le, ← integral_conj]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    rw [← Complex.exp_conj, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]
  rw [← Complex.norm_conj, hconj]
  exact norm_integral_exp_neg_I_sq_sub_le hR

private lemma norm_integral_exp_I_sq_le {R : ℝ} (hR : 0 ≤ R) :
    ‖∫ y in (0 : ℝ)..R, Complex.exp (Complex.I * (y : ℂ) ^ 2)‖ ≤ 2 := by
  have hconj :
      starRingEnd ℂ (∫ y in (0 : ℝ)..R, Complex.exp (Complex.I * (y : ℂ) ^ 2)) =
        ∫ y in (0 : ℝ)..R, Complex.exp (-Complex.I * (y : ℂ) ^ 2) := by
    rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    rw [← Complex.exp_conj, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]
  rw [← Complex.norm_conj, hconj]
  rcases le_or_gt R 1 with hR1 | hR1
  · have hbound : ∀ y ∈ Ioc 0 R, ‖Complex.exp (-Complex.I * (y : ℂ) ^ 2)‖ ≤ (1 : ℝ) :=
      fun y _ ↦ by
        rw [show -Complex.I * (y : ℂ) ^ 2 = ((-(y ^ 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
    calc
      ‖∫ y in (0 : ℝ)..R, Complex.exp (-Complex.I * (y : ℂ) ^ 2)‖
          ≤ ∫ _ in (0 : ℝ)..R, (1 : ℝ) :=
        intervalIntegral.norm_integral_le_of_norm_le hR (Eventually.of_forall hbound)
          intervalIntegrable_const
      _ = R := by simp
      _ ≤ 2 := by linarith
  · have hRpos : 0 < R := lt_trans zero_lt_one hR1
    have htail := norm_integral_exp_neg_I_sq_sub_le hRpos
    have hlead :
        ‖((√Real.pi / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      have hpi : √Real.pi ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])
      linarith
    have h1 : 1 / (2 * R) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 1 / (2 * R ^ 3) ≤ 1 / 2 := by
      have hR3 : 1 ≤ R ^ 3 := one_le_pow₀ hR1.le
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    calc
      ‖∫ y in (0 : ℝ)..R, Complex.exp (-Complex.I * (y : ℂ) ^ 2)‖
          = ‖((∫ y in (0 : ℝ)..R, Complex.exp (-Complex.I * (y : ℂ) ^ 2)) -
                ((√Real.pi / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) +
              ((√Real.pi / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))‖ := by
            ring_nf
      _ ≤ ‖(∫ y in (0 : ℝ)..R, Complex.exp (-Complex.I * (y : ℂ) ^ 2)) -
              ((√Real.pi / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))‖ +
            ‖((√Real.pi / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))‖ :=
          norm_add_le _ _
      _ ≤ (1 / (2 * R) + 1 / (2 * R ^ 3)) + 1 := add_le_add htail hlead
      _ ≤ (1 / 2 + 1 / 2) + 1 := by linarith
      _ = 2 := by norm_num

/-- Lift a real `IntervalIntegrable` function to `ℂ`. -/
lemma intervalIntegrable_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x : ℝ ↦ (f x : ℂ)) volume a b :=
  ⟨hf.1.ofReal, hf.2.ofReal⟩

/-- Interval integrability of `(x - a)^α * exp (I * q * x)` on `[c, d]` for `a ≤ c ≤ d`
and `-1 < α`. -/
lemma intervalIntegrable_sub_rpow_mul_cexp {a c d α q : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hα : -1 < α) :
    IntervalIntegrable
      (fun x : ℝ ↦ (((x - a) ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)))
      volume c d := by
  have hrpow : IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ α) volume c d := by
    have h0 : IntervalIntegrable (fun t : ℝ ↦ t ^ α) volume 0 (d - a) :=
      intervalIntegral.intervalIntegrable_rpow' hα
    have h1 : IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ α) volume a d := by
      simpa [sub_self] using h0.comp_sub_right a
    exact h1.mono_set (uIcc_of_le hcd ▸ uIcc_of_le (hac.trans hcd) ▸ Icc_subset_Icc_left hac)
  have hofReal : IntervalIntegrable (fun x : ℝ ↦ (((x - a) ^ α : ℝ) : ℂ)) volume c d :=
    intervalIntegrable_ofReal hrpow
  have hcont : ContinuousOn (fun x : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) (uIcc c d) :=
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).continuousOn
  exact hofReal.mul_continuousOn hcont

/-- Derivative of `t ↦ exp (I * q * t) / (I * q)` for `q ≠ 0`. -/
lemma hasDerivAt_cexp_div_I_mul (q x : ℝ) (hq : q ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) / (Complex.I * (q : ℂ)))
      (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) x := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (q : ℂ) * (t : ℂ)) (Complex.I * (q : ℂ)) x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * (q : ℂ))
  refine (h1.cexp.div_const (Complex.I * (q : ℂ))).congr_deriv ?_
  field_simp [hq_ne, Complex.I_ne_zero]

/-- Norm of `exp (I * q * t) / (I * q)` for `0 < q`. -/
lemma norm_cexp_div_I_mul (q t : ℝ) (hq : 0 < q) :
    ‖Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) / (Complex.I * (q : ℂ))‖ = q⁻¹ := by
  rw [norm_div,
    show Complex.I * (q : ℂ) * (t : ℂ) = ((q * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hq.le, one_div]

private lemma integral_rpow_neg_half_mul_cexp_eq {a b q : ℝ} (hab : a < b) (hq : 0 < q) :
    (∫ x in a..b,
        (((x - a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
      ((2 / √q : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) *
        ∫ y in (0 : ℝ)..√(q * (b - a)), Complex.exp (Complex.I * (y : ℂ) ^ 2) := by
  let H : ℝ → ℂ := fun u ↦ ∫ y in (0 : ℝ)..u, Complex.exp (Complex.I * (y : ℂ) ^ 2)
  let F : ℝ → ℂ := fun x ↦ H (√(q * (x - a)))
  have hcexp_cont : Continuous fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) ^ 2) := by fun_prop
  have hH_deriv : ∀ u : ℝ, HasDerivAt H (Complex.exp (Complex.I * (u : ℂ) ^ 2)) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hcexp_cont.intervalIntegrable 0 u)
      (hcexp_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hcexp_cont.continuousAt
  have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun u ↦ (hH_deriv u).continuousAt
  have hF_cont : ContinuousOn F (Icc a b) :=
    (hH_cont.comp (by fun_prop : Continuous fun x : ℝ ↦ √(q * (x - a)))).continuousOn
  have hF_deriv : ∀ x ∈ Ioo a b,
      HasDerivAt F
        (((√q / 2 : ℝ) : ℂ) * (((x - a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (q : ℂ) * (x - a : ℝ))) x := by
    intro x hx
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hqxa : 0 < q * (x - a) := mul_pos hq hxa
    have hinner : HasDerivAt (fun t : ℝ ↦ q * (t - a)) q x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul q
    have hsqrt : HasDerivAt (fun t : ℝ ↦ √(q * (t - a))) (q / (2 * √(q * (x - a)))) x :=
      hinner.sqrt hqxa.ne'
    have hcomp := (hH_deriv (√(q * (x - a)))).scomp x hsqrt
    change HasDerivAt F _ x at hcomp
    refine hcomp.congr_deriv ?_
    rw [real_smul]
    have hsq : ((√(q * (x - a)) : ℝ) : ℂ) ^ 2 = ((q * (x - a) : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt hqxa.le
    have hcoef :
        ((q / (2 * √(q * (x - a))) : ℝ) : ℂ) =
          ((√q / 2 : ℝ) : ℂ) * (((x - a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      have hr : q / (2 * √(q * (x - a))) = √q / 2 * (x - a) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_mul hq.le, Real.rpow_neg hxa.le, ← Real.sqrt_eq_rpow]
        have hsqq : √q * √q = q := Real.mul_self_sqrt hq.le
        have hsqx : √(x - a) ≠ 0 := (Real.sqrt_pos.mpr hxa).ne'
        have hsqqn : √q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
        field_simp [hsqx, hsqqn]
        nlinarith [hsqq]
      exact_mod_cast hr
    rw [hsq, hcoef]
    push_cast
    ring_nf
  have hint0 : IntervalIntegrable
      (fun x : ℝ ↦
        (((x - a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x - a : ℝ)))
      volume a b := by
    have h1 := intervalIntegrable_sub_rpow_mul_cexp (a := a) (c := a) (d := b)
      (α := -(1 / 2 : ℝ)) (q := q) le_rfl hab.le (by norm_num)
    refine (h1.const_mul (Complex.exp (-Complex.I * (q : ℂ) * (a : ℂ)))).congr_ae
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hexp :
        Complex.exp (-Complex.I * (q : ℂ) * (a : ℂ)) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) =
          Complex.exp (Complex.I * (q : ℂ) * (x - a : ℝ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← mul_assoc, mul_comm (Complex.exp (-Complex.I * (q : ℂ) * (a : ℂ))), mul_assoc, hexp]
  have hmul_eq :
      (fun x : ℝ ↦
        ((√q / 2 : ℝ) : ℂ) * (((x - a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (q : ℂ) * (x - a : ℝ))) =
      fun x : ℝ ↦
        ((√q / 2 : ℝ) : ℂ) * ((((x - a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (q : ℂ) * (x - a : ℝ))) :=
    funext fun x ↦ mul_assoc _ _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hF_cont hF_deriv
    (hmul_eq ▸ hint0.const_mul ((√q / 2 : ℝ) : ℂ))
  have hFa : F a = 0 := by
    dsimp [F, H]
    simp
  rw [hFa, sub_zero, hmul_eq, intervalIntegral.integral_const_mul] at hftc
  have hsqq_ne : ((√q / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : √q / 2 ≠ 0)
  have hint_sub :
      (∫ x in a..b,
          (((x - a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x - a : ℝ))) =
        ((2 / √q : ℝ) : ℂ) * F b := by
    have hdiv := congrArg (((√q / 2 : ℝ) : ℂ)⁻¹ * ·) hftc
    rw [← mul_assoc, inv_mul_cancel₀ hsqq_ne, one_mul] at hdiv
    rw [hdiv]
    congr 1
    exact_mod_cast (by field_simp : (√q / 2)⁻¹ = 2 / √q)
  have hshift :
      (∫ x in a..b,
          (((x - a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
        Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) *
          ∫ x in a..b,
            (((x - a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (q : ℂ) * (x - a : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show Complex.I * (q : ℂ) * (x : ℂ) =
        Complex.I * (q : ℂ) * (a : ℂ) + Complex.I * (q : ℂ) * ((x - a : ℝ) : ℂ) by
      push_cast; ring, Complex.exp_add]
    ring
  rw [hshift, hint_sub]
  dsimp [F, H]
  ring

/-- **Erdélyi left-endpoint square-root oscillatory bound**: for `a < b` and `0 < q`,
`‖∫ x in a..b, (x - a)^(-1/2) * exp (I * q * x)‖ ≤ 5 / √q`. -/
theorem norm_integral_Icc_rpow_neg_half_mul_cexp_le
    {a b q : ℝ} (hab : a < b) (hq : 0 < q) :
    ‖∫ x in a..b,
        (((x - a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤ 5 / √q := by
  rw [integral_rpow_neg_half_mul_cexp_eq hab hq, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show Complex.I * (q : ℂ) * (a : ℂ) = ((q * a : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2 : ‖∫ y in (0 : ℝ)..√(q * (b - a)), Complex.exp (Complex.I * (y : ℂ) ^ 2)‖ ≤ 2 :=
    norm_integral_exp_I_sq_le (Real.sqrt_nonneg _)
  calc
    (2 / √q) * ‖∫ y in (0 : ℝ)..√(q * (b - a)), Complex.exp (Complex.I * (y : ℂ) ^ 2)‖
        ≤ (2 / √q) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 4 / √q := by ring
    _ ≤ 5 / √q := div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

/-- **Erdélyi left-endpoint `α = -1/2` Fresnel leading asymptotic**: for `a < b` and `0 < q`,
`‖∫ x in a..b, (x - a)^(-1/2) * exp (I * q * x) -`
`  √π * exp (I * π / 4) * exp (I * q * a) * q^(-1/2)‖`
is at most `(b - a)^(-1/2) * q⁻¹ + (b - a)^(-3/2) * (q ^ 2)⁻¹`. -/
theorem norm_integral_Icc_rpow_neg_half_mul_cexp_sub_le
    {a b q : ℝ} (hab : a < b) (hq : 0 < q) :
    ‖(∫ x in a..b,
          (((x - a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) -
        ((√Real.pi : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤
      (b - a) ^ (-(1 / 2 : ℝ)) * q⁻¹ + (b - a) ^ (-(3 / 2 : ℝ)) * (q ^ 2)⁻¹ := by
  let R : ℝ := √(q * (b - a))
  have hba : 0 < b - a := sub_pos.mpr hab
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos hq hba)
  have hlead_eq :
      ((√Real.pi : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        ((2 / √q : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) *
          (((√Real.pi / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) := by
    rw [Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow]
    push_cast
    ring
  rw [integral_rpow_neg_half_mul_cexp_eq hab hq, hlead_eq, ← mul_sub, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show Complex.I * (q : ℂ) * (a : ℂ) = ((q * a : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have htail := norm_integral_exp_I_sq_sub_le hR
  have hterm1 : (2 / √q) * (1 / (2 * R)) = (b - a) ^ (-(1 / 2 : ℝ)) * q⁻¹ := by
    dsimp [R]
    rw [Real.sqrt_mul hq.le, Real.rpow_neg hba.le, ← Real.sqrt_eq_rpow]
    have hsqq : √q * √q = q := Real.mul_self_sqrt hq.le
    have h1 : √q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    have h2 : √(b - a) ≠ 0 := (Real.sqrt_pos.mpr hba).ne'
    field_simp [h1, h2]
    nlinarith [hsqq]
  have hterm2 : (2 / √q) * (1 / (2 * R ^ 3)) = (b - a) ^ (-(3 / 2 : ℝ)) * (q ^ 2)⁻¹ := by
    have hR3 : R ^ 3 = q * √q * ((b - a) * √(b - a)) := by
      calc
        R ^ 3 = (R * R) * R := by ring
        _ = (q * (b - a)) * √(q * (b - a)) := by rw [Real.mul_self_sqrt (mul_pos hq hba).le]
        _ = q * √q * ((b - a) * √(b - a)) := by rw [Real.sqrt_mul hq.le]; ring
    rw [hR3, Real.rpow_neg hba.le, show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num,
      Real.rpow_add hba, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsqq : √q * √q = q := Real.mul_self_sqrt hq.le
    have h1 : √q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    have h2 : √(b - a) ≠ 0 := (Real.sqrt_pos.mpr hba).ne'
    have h3 : b - a ≠ 0 := hba.ne'
    field_simp [h1, h2, h3]
    rw [Real.sq_sqrt hq.le]
  calc
    (2 / √q) *
        ‖(∫ y in (0 : ℝ)..R, Complex.exp (Complex.I * (y : ℂ) ^ 2)) -
          ((√Real.pi / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))‖
        ≤ (2 / √q) * (1 / (2 * R) + 1 / (2 * R ^ 3)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (2 / √q) * (1 / (2 * R)) + (2 / √q) * (1 / (2 * R ^ 3)) := by ring
    _ = (b - a) ^ (-(1 / 2 : ℝ)) * q⁻¹ + (b - a) ^ (-(3 / 2 : ℝ)) * (q ^ 2)⁻¹ := by
      rw [hterm1, hterm2]

/-- Reflection identity for oscillatory integrals on `[a, b]` (`a ≤ b`). -/
lemma norm_integral_Icc_rev_mul_cexp_eq (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (q : ℝ) :
    ‖∫ x in a..b, (f (b - x) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ =
      ‖∫ y in (0 : ℝ)..(b - a), (f y : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (y : ℂ))‖ := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun y : ℝ ↦ (f y : ℂ) * Complex.exp (Complex.I * (q : ℂ) * ((b - y : ℝ) : ℂ))) b
    (a := a) (b := b)
  simp only [sub_self, sub_sub_cancel] at hsub
  have h0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have hrew :
      (∫ x in a..b, (f (b - x) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
        Complex.exp (Complex.I * (q : ℂ) * (b : ℂ)) *
          starRingEnd ℂ
            (∫ y in (0 : ℝ)..(b - a),
              (f y : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (y : ℂ))) := by
    rw [hsub, intervalIntegral.integral_of_le h0, intervalIntegral.integral_of_le h0,
      ← integral_conj, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal,
      show Complex.I * (q : ℂ) * ((b - y : ℝ) : ℂ) =
          Complex.I * (q : ℂ) * (b : ℂ) + -(Complex.I * (q : ℂ) * (y : ℂ)) by
        push_cast; ring,
      Complex.exp_add]
    ring_nf
  rw [hrew, norm_mul,
    show Complex.I * (q : ℂ) * (b : ℂ) = ((q * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]

/-- **Erdélyi right-endpoint square-root oscillatory bound**: for `a < b` and `0 < q`,
`‖∫ x in a..b, (b - x)^(-1/2) * exp (I * q * x)‖ ≤ 5 / √q`. -/
theorem norm_integral_Icc_sub_rpow_neg_half_mul_cexp_le
    {a b q : ℝ} (hab : a < b) (hq : 0 < q) :
    ‖∫ x in a..b,
        (((b - x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤ 5 / √q := by
  rw [norm_integral_Icc_rev_mul_cexp_eq (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ))) a b hab.le q]
  simpa only [sub_zero] using norm_integral_Icc_rpow_neg_half_mul_cexp_le (sub_pos.mpr hab) hq

/-- **Erdélyi right-endpoint `α = -1/2` Fresnel leading asymptotic**: for `a < b` and `0 < q`,
`‖∫ x in a..b, (b - x)^(-1/2) * exp (I * q * x) -`
`  √π * exp (-I * π / 4) * exp (I * q * b) * q^(-1/2)‖`
is at most `(b - a)^(-1/2) * q⁻¹ + (b - a)^(-3/2) * (q ^ 2)⁻¹`. -/
theorem norm_integral_Icc_sub_rpow_neg_half_mul_cexp_sub_le
    {a b q : ℝ} (hab : a < b) (hq : 0 < q) :
    ‖(∫ x in a..b,
          (((b - x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) -
        ((√Real.pi : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (q : ℂ) * (b : ℂ)) * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤
      (b - a) ^ (-(1 / 2 : ℝ)) * q⁻¹ + (b - a) ^ (-(3 / 2 : ℝ)) * (q ^ 2)⁻¹ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun y : ℝ ↦ (((y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (q : ℂ) * ((b - y : ℝ) : ℂ))) b (a := a) (b := b)
  simp only [sub_self, sub_sub_cancel] at hsub
  have hint_eq :
      (∫ x in a..b,
          (((b - x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
        Complex.exp (Complex.I * (q : ℂ) * (b : ℂ)) *
          starRingEnd ℂ
            (∫ y in (0 : ℝ)..(b - a),
              (((y - 0) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (q : ℂ) * (y : ℂ))) := by
    rw [hsub, intervalIntegral.integral_of_le hba.le, intervalIntegral.integral_of_le hba.le,
      ← integral_conj, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    rw [sub_zero, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
      show Complex.I * (q : ℂ) * ((b - y : ℝ) : ℂ) =
          Complex.I * (q : ℂ) * (b : ℂ) + -(Complex.I * (q : ℂ) * (y : ℂ)) by
        push_cast; ring,
      Complex.exp_add]
    ring_nf
  have hconj_lead :
      Complex.exp (Complex.I * (q : ℂ) * (b : ℂ)) *
          starRingEnd ℂ
            (((√Real.pi : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (q : ℂ) * ((0 : ℝ) : ℂ)) *
              ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
        ((√Real.pi : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (q : ℂ) * (b : ℂ)) * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, map_mul, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    ring_nf
  rw [hint_eq, ← hconj_lead, ← mul_sub, ← map_sub, norm_mul,
    show Complex.I * (q : ℂ) * (b : ℂ) = ((q * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
  simpa only [sub_zero] using norm_integral_Icc_rpow_neg_half_mul_cexp_sub_le hba hq

private lemma norm_integral_Icc_rpow_mul_cexp_le_of_nonpos_explicit
    {a b α q : ℝ} (hab : a < b) (hα₀ : -1 < α) (hα₁ : α ≤ 0) (hq : 0 < q) :
    ‖∫ x in a..b,
        (((x - a) ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
      (1 / (α + 1) + 3) * q ^ (-(α + 1)) := by
  have hα_pos : 0 < α + 1 := by linarith
  rcases eq_or_lt_of_le hα₁ with rfl | hα_neg
  · have hF_deriv : ∀ x ∈ uIcc a b,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) / (Complex.I * (q : ℂ)))
          ((((x - a) ^ (0 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) x :=
      fun x _ ↦ by simpa using hasDerivAt_cexp_div_I_mul q x hq.ne'
    have hint := intervalIntegrable_sub_rpow_mul_cexp (a := a) (c := a) (d := b) (α := 0) (q := q)
      le_rfl hab.le (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
    calc
      ‖Complex.exp (Complex.I * (q : ℂ) * (b : ℂ)) / (Complex.I * (q : ℂ)) -
          Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) / (Complex.I * (q : ℂ))‖
          ≤ ‖Complex.exp (Complex.I * (q : ℂ) * (b : ℂ)) / (Complex.I * (q : ℂ))‖ +
              ‖Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) / (Complex.I * (q : ℂ))‖ :=
            norm_sub_le _ _
      _ = 2 * q⁻¹ := by rw [norm_cexp_div_I_mul q b hq, norm_cexp_div_I_mul q a hq]; ring
      _ ≤ (1 / ((0 : ℝ) + 1) + 3) * q ^ (-((0 : ℝ) + 1)) := by
          rw [zero_add, Real.rpow_neg_one]
          linarith [inv_nonneg.mpr hq.le]
  · have hnorm_pt : ∀ x : ℝ,
        ‖(((x - a) ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
          |(x - a) ^ α| := fun x ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show Complex.I * (q : ℂ) * (x : ℂ) = ((q * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hint_rpow : ∀ d : ℝ, a ≤ d →
        ‖∫ x in a..d,
            (((x - a) ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
          (d - a) ^ (α + 1) / (α + 1) := by
      intro d had
      have hint_ad : IntervalIntegrable (fun x : ℝ ↦ |(x - a) ^ α|) volume a d := by
        have h0 : IntervalIntegrable (fun t : ℝ ↦ t ^ α) volume 0 (d - a) :=
          intervalIntegral.intervalIntegrable_rpow' hα₀
        have h1 : IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ α) volume a d := by
          simpa [sub_self] using h0.comp_sub_right a
        exact h1.norm
      have hcongr : ∫ x in a..d, |(x - a) ^ α| = ∫ x in a..d, (x - a) ^ α :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le had] at hx
          exact abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _)
      have h0 : ∫ t in (0 : ℝ)..(d - a), t ^ α = (d - a) ^ (α + 1) / (α + 1) := by
        rw [integral_rpow (Or.inl hα₀), Real.zero_rpow hα_pos.ne', sub_zero]
      calc
        ‖_‖ ≤ ∫ x in a..d, |(x - a) ^ α| :=
          intervalIntegral.norm_integral_le_of_norm_le had
            (Eventually.of_forall fun x _ ↦ hnorm_pt x) hint_ad
        _ = ∫ x in a..d, (x - a) ^ α := hcongr
        _ = (d - a) ^ (α + 1) / (α + 1) := by
          have hcomp := intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ α) a
            (a := a) (b := d)
          simp only [sub_self] at hcomp
          rw [hcomp, h0]
    rcases le_or_gt (q * (b - a)) 1 with hqb | hqb
    · have hpow_le : (b - a) ^ (α + 1) ≤ q ^ (-(α + 1)) := by
        have hmul : q ^ (α + 1) * (b - a) ^ (α + 1) ≤ 1 := by
          rw [← Real.mul_rpow hq.le (sub_pos.mpr hab).le]
          exact Real.rpow_le_one (mul_nonneg hq.le (sub_pos.mpr hab).le) hqb hα_pos.le
        rw [Real.rpow_neg hq.le]
        simpa using (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hq _)).mpr hmul
      calc
        ‖_‖ ≤ (b - a) ^ (α + 1) / (α + 1) := hint_rpow b hab.le
        _ ≤ (1 / (α + 1)) * q ^ (-(α + 1)) := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right hpow_le hα_pos.le
        _ ≤ (1 / (α + 1) + 3) * q ^ (-(α + 1)) := by gcongr; linarith
    · let c : ℝ := a + 1 / q
      have hac : a < c := by dsimp [c]; linarith [one_div_pos.mpr hq]
      have hcb : c < b := by
        dsimp [c]
        have hinv : 1 / q < b - a := (div_lt_iff₀' hq).mpr hqb
        linarith
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sub_rpow_mul_cexp le_rfl hac.le hα₀ (q := q))
        (intervalIntegrable_sub_rpow_mul_cexp hac.le hcb.le hα₀ (q := q))
      have hca : c - a = q⁻¹ := by dsimp [c]; ring
      have h_left :
          ‖∫ x in a..c,
              (((x - a) ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
            (1 / (α + 1)) * q ^ (-(α + 1)) := by
        calc
          ‖_‖ ≤ (c - a) ^ (α + 1) / (α + 1) := hint_rpow c hac.le
          _ = (1 / (α + 1)) * q ^ (-(α + 1)) := by
            rw [hca, ← Real.rpow_neg_one q, ← Real.rpow_mul hq.le]
            ring_nf
      have hu_deriv : ∀ x ∈ uIcc c b,
          HasDerivAt (fun t : ℝ ↦ (((t - a) ^ α : ℝ) : ℂ))
            (((α * (x - a) ^ (α - 1) : ℝ) : ℂ)) x := by
        intro x hx
        rw [uIcc_of_le hcb.le] at hx
        have hxa : x - a ≠ 0 := (by linarith [hx.1] : 0 < x - a).ne'
        have h1 : HasDerivAt ((fun t : ℝ ↦ t ^ α) ∘ fun t : ℝ ↦ t - a)
            (α * (x - a) ^ (α - 1)) x := by
          simpa using
            (Real.hasDerivAt_rpow_const (Or.inl hxa)).comp x ((hasDerivAt_id x).sub_const a)
        change HasDerivAt (fun t : ℝ ↦ (t - a) ^ α) (α * (x - a) ^ (α - 1)) x at h1
        exact h1.ofReal_comp
      have hu'_cont : ContinuousOn (fun x : ℝ ↦ (((α * (x - a) ^ (α - 1) : ℝ) : ℂ))) (uIcc c b) :=
        Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const
            fun x hx ↦ Or.inl (by rw [uIcc_of_le hcb.le] at hx; dsimp; linarith [hx.1])))
      have hv'_cont : Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) := by
        fun_prop
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv
        (fun x _ ↦ hasDerivAt_cexp_div_I_mul q x hq.ne')
        hu'_cont.intervalIntegrable (hv'_cont.intervalIntegrable c b)
      have hca_eq_pow : (c - a) ^ α = q ^ (-α) := by
        rw [hca, ← Real.rpow_neg_one q, ← Real.rpow_mul hq.le, show (-1 : ℝ) * α = -α by ring]
      have hba_le : (b - a) ^ α ≤ q ^ (-α) := by
        rw [← hca_eq_pow]
        exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hac) (by linarith) hα_neg.le
      have hbdry :
          ‖(((b - a) ^ α : ℝ) : ℂ) *
                (Complex.exp (Complex.I * (q : ℂ) * (b : ℂ)) / (Complex.I * (q : ℂ))) -
              (((c - a) ^ α : ℝ) : ℂ) *
                (Complex.exp (Complex.I * (q : ℂ) * (c : ℂ)) / (Complex.I * (q : ℂ)))‖ ≤
            2 * q ^ (-(α + 1)) := by
        have h1 :
            ‖(((b - a) ^ α : ℝ) : ℂ) *
                (Complex.exp (Complex.I * (q : ℂ) * (b : ℂ)) / (Complex.I * (q : ℂ)))‖ ≤
              q ^ (-(α + 1)) := by
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hab).le _),
            norm_cexp_div_I_mul q b hq]
          calc
            (b - a) ^ α * q⁻¹ ≤ q ^ (-α) * q⁻¹ :=
              mul_le_mul_of_nonneg_right hba_le (inv_nonneg.mpr hq.le)
            _ = q ^ (-(α + 1)) := by
              rw [← Real.rpow_neg_one q, ← Real.rpow_add hq, show -α + -1 = -(α + 1) by ring]
        have h2 :
            ‖(((c - a) ^ α : ℝ) : ℂ) *
                (Complex.exp (Complex.I * (q : ℂ) * (c : ℂ)) / (Complex.I * (q : ℂ)))‖ =
              q ^ (-(α + 1)) := by
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hac).le _),
            norm_cexp_div_I_mul q c hq, hca_eq_pow, ← Real.rpow_neg_one q, ← Real.rpow_add hq,
            show -α + -1 = -(α + 1) by ring]
        calc
          ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
          _ ≤ q ^ (-(α + 1)) + q ^ (-(α + 1)) := add_le_add h1 h2.le
          _ = 2 * q ^ (-(α + 1)) := by ring
      have htail_cont : ContinuousOn (fun x : ℝ ↦ (-α / q) * (x - a) ^ (α - 1)) (uIcc c b) :=
        continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const
          fun x hx ↦ Or.inl (by rw [uIcc_of_le hcb.le] at hx; dsimp; linarith [hx.1]))
      have htail_pt : ∀ x ∈ Ioc c b,
          ‖(((α * (x - a) ^ (α - 1) : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) / (Complex.I * (q : ℂ)))‖ ≤
            (-α / q) * (x - a) ^ (α - 1) := by
        intro x hx
        have hxa : 0 < x - a := by linarith [hx.1]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_neg hα_neg, abs_of_nonneg (Real.rpow_nonneg hxa.le _),
          norm_cexp_div_I_mul q x hq]
        ring_nf
        rfl
      have htail_eval :
          ∫ x in c..b, (-α / q) * (x - a) ^ (α - 1) = (q ^ (-α) - (b - a) ^ α) / q := by
        rw [intervalIntegral.integral_const_mul]
        have h0 : ∫ t in (c - a)..(b - a), t ^ (α - 1) = ((b - a) ^ α - (c - a) ^ α) / α := by
          have h := integral_rpow (a := c - a) (b := b - a) (r := α - 1)
            (Or.inr ⟨by linarith, fun h0 ↦ by
              rw [Set.uIcc_of_le (by linarith)] at h0
              linarith [h0.1, sub_pos.mpr hac]⟩)
          rw [show α - 1 + 1 = α by ring] at h
          exact h
        have hsub0 : ∫ x in c..b, (x - a) ^ (α - 1) = ((b - a) ^ α - (c - a) ^ α) / α := by
          simpa using
            (intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ (α - 1)) a).trans h0
        rw [hsub0, hca_eq_pow]
        have hane : α ≠ 0 := hα_neg.ne
        field_simp [hane, hq.ne']
        ring
      have htail_le :
          ‖∫ x in c..b,
              (((α * (x - a) ^ (α - 1) : ℝ) : ℂ)) *
                (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) / (Complex.I * (q : ℂ)))‖ ≤
            q ^ (-(α + 1)) := by
        calc
          ‖_‖ ≤ ∫ x in c..b, (-α / q) * (x - a) ^ (α - 1) :=
            intervalIntegral.norm_integral_le_of_norm_le hcb.le
              (Eventually.of_forall htail_pt) htail_cont.intervalIntegrable
          _ = (q ^ (-α) - (b - a) ^ α) / q := htail_eval
          _ ≤ q ^ (-α) / q := by
            gcongr
            linarith [Real.rpow_nonneg (sub_pos.mpr hab).le α]
          _ = q ^ (-(α + 1)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one q, ← Real.rpow_add hq,
              show -α + -1 = -(α + 1) by ring]
      have h_right :
          ‖∫ x in c..b,
              (((x - a) ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
            3 * q ^ (-(α + 1)) := by
        rw [hibp]
        calc
          ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
          _ ≤ 2 * q ^ (-(α + 1)) + q ^ (-(α + 1)) := add_le_add hbdry htail_le
          _ = 3 * q ^ (-(α + 1)) := by ring
      rw [← hsplit]
      calc
        ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ (1 / (α + 1)) * q ^ (-(α + 1)) + 3 * q ^ (-(α + 1)) := add_le_add h_left h_right
        _ = (1 / (α + 1) + 3) * q ^ (-(α + 1)) := by ring

/-- **Erdélyi left-endpoint bound for `-1 < α ≤ 0`**: for `a < b` and `-1 < α ≤ 0`, there exists
`C ≥ 0` such that for all `0 < q`,
`‖∫ x in a..b, (x - a)^α * exp (I * q * x)‖ ≤ C * q^(-(α + 1))`. -/
theorem exists_const_norm_integral_Icc_rpow_mul_cexp_le_of_nonpos
    {a b α : ℝ} (hab : a < b) (hα₀ : -1 < α) (hα₁ : α ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q →
      ‖∫ x in a..b,
          (((x - a) ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
        C * q ^ (-(α + 1)) :=
  ⟨1 / (α + 1) + 3, add_nonneg (one_div_nonneg.mpr (by linarith)) (by norm_num),
    fun _ hq ↦ norm_integral_Icc_rpow_mul_cexp_le_of_nonpos_explicit hab hα₀ hα₁ hq⟩

/-- **Erdélyi right-endpoint bound for `-1 < α ≤ 0`**: for `a < b` and `-1 < α ≤ 0`, there exists
`C ≥ 0` such that for all `0 < q`,
`‖∫ x in a..b, (b - x)^α * exp (I * q * x)‖ ≤ C * q^(-(α + 1))`. -/
theorem exists_const_norm_integral_Icc_sub_rpow_mul_cexp_le_of_nonpos
    {a b α : ℝ} (hab : a < b) (hα₀ : -1 < α) (hα₁ : α ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q →
      ‖∫ x in a..b,
          (((b - x) ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
        C * q ^ (-(α + 1)) := by
  obtain ⟨C, hC, h⟩ := exists_const_norm_integral_Icc_rpow_mul_cexp_le_of_nonpos
    (sub_pos.mpr hab) hα₀ hα₁
  refine ⟨C, hC, fun q hq ↦ ?_⟩
  rw [norm_integral_Icc_rev_mul_cexp_eq (fun y : ℝ ↦ y ^ α) a b hab.le q]
  simpa only [sub_zero] using h q hq

/-- **General `α > -1` left-endpoint oscillatory integral bound**: for `a < b` and `-1 < α`,
there exists `C ≥ 0` such that for all `0 < q`,
`‖∫ x in a..b, (x - a)^α * exp (I * q * x)‖ ≤ C * q^(-min (α + 1) 1)`.
When `-1 < α ≤ 0`, `min (α + 1) 1 = α + 1`; when `0 < α`, `(x - a)^α` does not vanish at `b`
and the sharp decay rate as `q → +∞` is `q⁻¹`. -/
theorem exists_const_norm_integral_Icc_rpow_mul_cexp_le
    {a b α : ℝ} (hab : a < b) (hα : -1 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q →
      ‖∫ x in a..b,
          (((x - a) ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
        C * q ^ (-min (α + 1) 1) := by
  rcases le_or_gt α 0 with hα₁ | hα₁
  · obtain ⟨C, hC, h⟩ := exists_const_norm_integral_Icc_rpow_mul_cexp_le_of_nonpos hab hα hα₁
    refine ⟨C, hC, fun q hq ↦ ?_⟩
    rw [min_eq_left (by linarith)]
    exact h q hq
  · refine ⟨2 * (b - a) ^ α, by positivity, fun q hq ↦ ?_⟩
    rw [min_eq_right (by linarith), Real.rpow_neg_one]
    have hu_cont : ContinuousOn (fun x : ℝ ↦ (((x - a) ^ α : ℝ) : ℂ)) (Icc a b) :=
      Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα₁.le)
    have hu_deriv : ∀ x ∈ Ioo a b,
        HasDerivAt (fun t : ℝ ↦ (((t - a) ^ α : ℝ) : ℂ))
          (((α * (x - a) ^ (α - 1) : ℝ) : ℂ)) x := fun x hx ↦ by
      have h1 : HasDerivAt ((fun t : ℝ ↦ t ^ α) ∘ fun t : ℝ ↦ t - a)
          (α * (x - a) ^ (α - 1)) x := by
        simpa using (Real.hasDerivAt_rpow_const (Or.inl (sub_pos.mpr hx.1).ne')).comp x
          ((hasDerivAt_id x).sub_const a)
      change HasDerivAt (fun t : ℝ ↦ (t - a) ^ α) (α * (x - a) ^ (α - 1)) x at h1
      exact h1.ofReal_comp
    have hu'_int : IntervalIntegrable
        (fun x : ℝ ↦ (((α * (x - a) ^ (α - 1) : ℝ) : ℂ))) volume a b := by
      have h0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (α - 1)) volume 0 (b - a) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1 : IntervalIntegrable (fun x : ℝ ↦ α * (x - a) ^ (α - 1)) volume a b := by
        simpa [sub_self] using (h0.comp_sub_right a).const_mul α
      exact intervalIntegrable_ofReal h1
    have hv'_int : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) volume a b :=
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).intervalIntegrable a b
    have hv_cont : ContinuousOn
        (fun t : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) / (Complex.I * (q : ℂ)))
        (uIcc a b) :=
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) / (Complex.I * (q : ℂ))).continuousOn
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (Set.uIcc_of_le hab.le ▸ hu_cont) hv_cont
      (fun x hx ↦ hu_deriv x (by rwa [min_eq_left hab.le, max_eq_right hab.le] at hx))
      (fun x _ ↦ hasDerivAt_cexp_div_I_mul q x hq.ne')
      hu'_int hv'_int
    have ha0 : (((a - a) ^ α : ℝ) : ℂ) = 0 := by simp [Real.zero_rpow hα₁.ne']
    rw [hibp, ha0, zero_mul, sub_zero]
    have hbdry :
        ‖(((b - a) ^ α : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (q : ℂ) * (b : ℂ)) / (Complex.I * (q : ℂ)))‖ =
          (b - a) ^ α * q⁻¹ := by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hab).le _),
        norm_cexp_div_I_mul q b hq]
    have htail_int : IntervalIntegrable (fun x : ℝ ↦ (α / q) * (x - a) ^ (α - 1)) volume a b := by
      have h0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (α - 1)) volume 0 (b - a) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      simpa [sub_self] using (h0.comp_sub_right a).const_mul (α / q)
    have htail_pt : ∀ x ∈ Ioc a b,
        ‖(((α * (x - a) ^ (α - 1) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) / (Complex.I * (q : ℂ)))‖ ≤
          (α / q) * (x - a) ^ (α - 1) := fun x hx ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hα₁,
        abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.1).le _), norm_cexp_div_I_mul q x hq]
      ring_nf
      rfl
    have htail_eval : ∫ x in a..b, (α / q) * (x - a) ^ (α - 1) = (b - a) ^ α * q⁻¹ := by
      rw [intervalIntegral.integral_const_mul]
      have h0 : ∫ t in (0 : ℝ)..(b - a), t ^ (α - 1) = (b - a) ^ α / α := by
        have h := integral_rpow (a := 0) (b := b - a) (r := α - 1) (Or.inl (by linarith))
        rw [show α - 1 + 1 = α by ring, Real.zero_rpow hα₁.ne', sub_zero] at h
        exact h
      have hcomp := intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ (α - 1)) a
        (a := a) (b := b)
      simp only [sub_self] at hcomp
      rw [hcomp, h0]
      field_simp [hα₁.ne', hq.ne']
    have htail_le :
        ‖∫ x in a..b,
            (((α * (x - a) ^ (α - 1) : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) / (Complex.I * (q : ℂ)))‖ ≤
          (b - a) ^ α * q⁻¹ := by
      calc
        ‖_‖ ≤ ∫ x in a..b, (α / q) * (x - a) ^ (α - 1) :=
          intervalIntegral.norm_integral_le_of_norm_le hab.le (Eventually.of_forall htail_pt)
            htail_int
        _ = (b - a) ^ α * q⁻¹ := htail_eval
    calc
      ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ (b - a) ^ α * q⁻¹ + (b - a) ^ α * q⁻¹ := add_le_add hbdry.le htail_le
      _ = 2 * (b - a) ^ α * q⁻¹ := by ring

/-- **General `α > -1` right-endpoint oscillatory integral bound**: for `a < b` and `-1 < α`,
there exists `C ≥ 0` such that for all `0 < q`,
`‖∫ x in a..b, (b - x)^α * exp (I * q * x)‖ ≤ C * q^(-min (α + 1) 1)`. -/
theorem exists_const_norm_integral_Icc_sub_rpow_mul_cexp_le
    {a b α : ℝ} (hab : a < b) (hα : -1 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q →
      ‖∫ x in a..b,
          (((b - x) ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
        C * q ^ (-min (α + 1) 1) := by
  obtain ⟨C, hC, h⟩ := exists_const_norm_integral_Icc_rpow_mul_cexp_le (sub_pos.mpr hab) hα
  refine ⟨C, hC, fun q hq ↦ ?_⟩
  rw [norm_integral_Icc_rev_mul_cexp_eq (fun y : ℝ ↦ y ^ α) a b hab.le q]
  simpa only [sub_zero] using h q hq

/-- **Positive witness for Part 1**: explicit square-root oscillatory bound on `[0, 1]`. -/
theorem norm_integral_Icc_zero_one_rpow_neg_half_mul_cexp_le {q : ℝ} (hq : 0 < q) :
    ‖∫ x in (0 : ℝ)..1,
        (((x - 0) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤ 5 / √q :=
  norm_integral_Icc_rpow_neg_half_mul_cexp_le zero_lt_one hq

/-- **Sharpness witness for Part 1 (`α = 1` on `[0, 1]`)**: without upper-endpoint vanishing,
`∫ x in 0..1, x^1 * exp (I * q * x)` has exact order `q⁻¹` along `q = 2π(n + 1)` and fails any
`C * q^(-(1 + 1))` bound as `q → +∞`. -/
theorem not_exists_const_norm_integral_Icc_id_mul_cexp_le :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q →
      ‖∫ x in (0 : ℝ)..1,
          (((x - 0) ^ (1 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
        C * q ^ (-((1 : ℝ) + 1)) := by
  rintro ⟨C, _, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (2 * Real.pi))
  let q : ℝ := 2 * Real.pi * ((n : ℝ) + 1)
  have hq : 0 < q := by positivity
  have hbound := hC q hq
  have hu_deriv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := fun x _ ↦
    (hasDerivAt_id x).ofReal_comp
  have hv_deriv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun t : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) / (Complex.I * (q : ℂ)))
        (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) x := fun x _ ↦
    hasDerivAt_cexp_div_I_mul q x hq.ne'
  have hcexp_int : IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
    intervalIntegrable_const hcexp_int
  simp only [one_mul] at hibp
  have hcongr :
      (∫ x in (0 : ℝ)..1,
          (((x - 0) ^ (1 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
        ∫ x in (0 : ℝ)..1, (x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) :=
    intervalIntegral.integral_congr fun x _ ↦ by simp
  have hexpq : Complex.exp (Complex.I * (q : ℂ) * 1) = 1 := by
    rw [mul_one, show Complex.I * (q : ℂ) = ↑((n : ℕ) + 1) * (2 * Real.pi * Complex.I) by
      dsimp [q]; push_cast; ring]
    exact Complex.exp_nat_mul_two_pi_mul_I (n + 1)
  have hint_exp :
      (∫ x in (0 : ℝ)..1,
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) / (Complex.I * (q : ℂ))) = 0 := by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hv_deriv hcexp_int
    rw [intervalIntegral.integral_div, h0]
    simp only [Complex.ofReal_one, Complex.ofReal_zero]
    rw [hexpq, mul_zero, Complex.exp_zero, sub_self, zero_div]
  rw [hcongr, hibp] at hbound
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero] at hbound
  rw [hexpq, hint_exp, sub_zero] at hbound
  have hnorm_lhs : ‖(1 : ℂ) / (Complex.I * (q : ℂ))‖ = 1 / q := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hq.le]
  rw [hnorm_lhs, show -((1 : ℝ) + 1) = (-2 : ℝ) by ring,
    show (q ^ (-2 : ℝ) : ℝ) = (q ^ 2)⁻¹ by exact_mod_cast Real.rpow_neg hq.le 2] at hbound
  have hqle : q ≤ C := by
    have h1 : 1 / q ≤ C / q ^ 2 := by simpa [div_eq_mul_inv] using hbound
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ q ^ 2)
    have hqne : q ≠ 0 := hq.ne'
    field_simp [hqne] at hmul
    exact hmul
  have hn' : C < 2 * Real.pi * (n : ℝ) := (div_lt_iff₀' (by positivity : 0 < 2 * Real.pi)).mp hn
  dsimp [q] at hqle
  linarith [Real.pi_pos]

end Asymptotics
