/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.RegularizedHilbert
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Exact Semicircle Cauchy/Hilbert Identities and Continuum Operator

Proves the exact elementary Stieltjes, Hilbert, principal-value, and derivative identities for
the unit and standard semicircle laws using purely real calculus (zero complex analysis, zero
PDEs):
* `integral_sqrt_one_sub_sq_div_sub`: `∫ u in (-1)..1, √(1 - u²) / (w - u)` for `1 < |w|`;
* `regHilbert_unitSemicircle`: `regHilbert (-1) 1 (fun t ↦ √(1 - t²)) x = π * x`;
* `tendsto_pv_unitSemicircle`: symmetric principal-value limit for `√(1 - t²)` on `(-1, 1)`;
* `stdSemicircleDensityDeriv`, `hasDerivAt_stdSemicircleDensity`,
  `hasDerivAt_stdSemicircleDensityDeriv`;
* `regHilbert_stdSemicircleDensity`: `regHilbert (-2) 2 stdSemicircleDensity x = x / 2`;
* `regHilbertDeriv_stdSemicircleDensity` and `stdSemicircleDensity_deriv_identity`;
* `regHilbertDeriv_stdSemicircleDensity_sub`: localization to `[s_L, s_R] ⊆ [-2, 2]`;
* `continuumOp`, `regHilbertDeriv_mul_stdSemicircleDensity`,
  `hasDerivAt_regHilbert_mul_stdSemicircleDensity`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology

namespace ProbabilityTheory

/-- Derivative of `stdSemicircleDensity` on `(-2, 2)`. -/
def stdSemicircleDensityDeriv (x : ℝ) : ℝ :=
  -x / (2 * Real.pi * Real.sqrt (4 - x ^ 2))

/-- Definitional expansion of `ProbabilityTheory.stdSemicircleDensityDeriv`. -/
theorem stdSemicircleDensityDeriv_def (x : ℝ) :
    stdSemicircleDensityDeriv x = -x / (2 * Real.pi * Real.sqrt (4 - x ^ 2)) := (rfl)

@[simp] theorem stdSemicircleDensityDeriv_zero : stdSemicircleDensityDeriv 0 = 0 := by
  simp [stdSemicircleDensityDeriv_def]

@[simp] theorem stdSemicircleDensityDeriv_neg (x : ℝ) :
    stdSemicircleDensityDeriv (-x) = -stdSemicircleDensityDeriv x := by
  simp [stdSemicircleDensityDeriv_def, neg_div]

/-- `stdSemicircleDensity` is differentiable on `(-2, 2)` with derivative
`stdSemicircleDensityDeriv`. -/
theorem hasDerivAt_stdSemicircleDensity {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt stdSemicircleDensity (stdSemicircleDensityDeriv x) x := by
  have hpos : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h1 : HasDerivAt (fun t : ℝ ↦ 4 - t ^ 2) (-2 * x) x :=
    ((hasDerivAt_pow 2 x).const_sub (4 : ℝ)).congr_deriv (by ring)
  have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (4 - t ^ 2))
      ((-2 * x) / (2 * Real.sqrt (4 - x ^ 2))) x := h1.sqrt hpos.ne'
  have hmul := hsq.const_mul (2 * Real.pi)⁻¹
  have heq : stdSemicircleDensity = fun t ↦ (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2) :=
    funext stdSemicircleDensity_def
  rw [heq, stdSemicircleDensityDeriv_def]
  exact hmul.congr_deriv (by
    have hs : Real.sqrt (4 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [Real.pi_pos.ne', hs])

/-- Second derivative of `stdSemicircleDensity` on `(-2, 2)`. -/
theorem hasDerivAt_stdSemicircleDensityDeriv {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt stdSemicircleDensityDeriv
      (-2 / (Real.pi * (4 - x ^ 2) * Real.sqrt (4 - x ^ 2))) x := by
  have hpos : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq_pos : 0 < Real.sqrt (4 - x ^ 2) := Real.sqrt_pos.mpr hpos
  have h1 : HasDerivAt (fun t : ℝ ↦ 4 - t ^ 2) (-2 * x) x :=
    ((hasDerivAt_pow 2 x).const_sub (4 : ℝ)).congr_deriv (by ring)
  have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (4 - t ^ 2))
      ((-2 * x) / (2 * Real.sqrt (4 - x ^ 2))) x := h1.sqrt hpos.ne'
  have hden := hsq.const_mul (2 * Real.pi)
  have hnum : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
  have hne : 2 * Real.pi * Real.sqrt (4 - x ^ 2) ≠ 0 := by positivity
  have hq := hnum.div hden hne
  have heq : stdSemicircleDensityDeriv =
      fun t ↦ -t / (2 * Real.pi * Real.sqrt (4 - t ^ 2)) :=
    funext stdSemicircleDensityDeriv_def
  rw [heq]
  refine hq.congr_deriv ?_
  have hsq2 : Real.sqrt (4 - x ^ 2) ^ 2 = 4 - x ^ 2 := Real.sq_sqrt hpos.le
  field_simp [Real.pi_pos.ne', hsq_pos.ne', hpos.ne']
  nlinarith [hsq2]

private lemma integral_inv_sub_cos {w : ℝ} (hw : 1 < w) :
    ∫ θ in (0 : ℝ)..Real.pi, 1 / (w - Real.cos θ) = Real.pi / Real.sqrt (w ^ 2 - 1) := by
  have hw1 : 0 < w - 1 := by linarith
  have hw2 : 0 < w + 1 := by linarith
  have hdisc : 0 < w ^ 2 - 1 := by nlinarith
  have hsq : 0 < Real.sqrt (w ^ 2 - 1) := Real.sqrt_pos.mpr hdisc
  set a := Real.sqrt ((w + 1) / (w - 1)) with ha_def
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos hw2 hw1)
  have ha_sq : a ^ 2 = (w + 1) / (w - 1) := Real.sq_sqrt (div_nonneg hw2.le hw1.le)
  have ha_rel : a * (w - 1) = Real.sqrt (w ^ 2 - 1) := by
    have h1 : (a * (w - 1)) ^ 2 = w ^ 2 - 1 := by
      rw [mul_pow, ha_sq]; field_simp [hw1.ne']; ring
    rw [← Real.sqrt_sq (mul_nonneg ha_pos.le hw1.le), h1]
  let F : ℝ → ℝ :=
    fun θ ↦ (2 / Real.sqrt (w ^ 2 - 1)) * Real.arctan (a * Real.tan (θ / 2))
  have hF_eval : ∀ b ∈ Ioo (0 : ℝ) Real.pi,
      ∫ θ in (0 : ℝ)..b, 1 / (w - Real.cos θ) = F b := by
    intro b hb
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) b, HasDerivAt F (1 / (w - Real.cos θ)) θ := by
      intro θ hθ; rw [uIcc_of_le hb.1.le] at hθ
      have hhalf : θ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, hb.2]⟩
      have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo hhalf
      have hlin : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2) θ := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id θ).div_const 2
      have htan := (Real.hasDerivAt_tan hcos_pos.ne').comp θ hlin
      have hatan := (Real.hasDerivAt_arctan (a * Real.tan (θ / 2))).comp θ (htan.const_mul a)
      have hF' := hatan.const_mul (2 / Real.sqrt (w ^ 2 - 1))
      refine hF'.congr_deriv ?_
      set c := Real.cos (θ / 2)
      set s := Real.sin (θ / 2)
      have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
      have hcos2 : Real.cos θ = c ^ 2 - s ^ 2 := by
        have := Real.cos_two_mul (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at this
        linarith
      have htan_eq : Real.tan (θ / 2) = s / c := Real.tan_eq_sin_div_cos (θ / 2)
      have hden_pos : 0 < w - Real.cos θ := by linarith [Real.cos_le_one θ]
      have hden2 : 0 < c ^ 2 + a ^ 2 * s ^ 2 := by positivity
      rw [htan_eq]
      have h1add : 1 + (a * (s / c)) ^ 2 = (c ^ 2 + a ^ 2 * s ^ 2) / c ^ 2 := by
        field_simp [hcos_pos.ne']
      have hwc : w - Real.cos θ = (w - 1) * (c ^ 2 + a ^ 2 * s ^ 2) := by
        rw [hcos2, ha_sq]; field_simp [hw1.ne']; nlinarith [hsc]
      rw [h1add, hwc]
      field_simp [hsq.ne', hcos_pos.ne', hw1.ne', hden2.ne']
      rw [← ha_rel]
    have hc : ContinuousOn (fun θ ↦ 1 / (w - Real.cos θ)) (uIcc (0 : ℝ) b) :=
      continuousOn_const.div (continuousOn_const.sub Real.continuous_cos.continuousOn)
        (fun θ _ ↦ by dsimp; linarith [Real.cos_le_one θ])
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable
    simpa [F, zero_div, Real.tan_zero, mul_zero, Real.arctan_zero, sub_zero] using hint
  have hc_all : Continuous (fun θ ↦ 1 / (w - Real.cos θ)) :=
    continuous_const.div (continuous_const.sub Real.continuous_cos)
      (fun θ ↦ by dsimp; linarith [Real.cos_le_one θ])
  have hlim_int : Tendsto (fun b ↦ ∫ θ in (0 : ℝ)..b, 1 / (w - Real.cos θ))
      (𝓝[<] Real.pi) (𝓝 (∫ θ in (0 : ℝ)..Real.pi, 1 / (w - Real.cos θ))) := by
    have hc_prim := intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ hc_all.intervalIntegrable a b) 0
    exact (hc_prim.tendsto Real.pi).mono_left nhdsWithin_le_nhds
  have hlim_F : Tendsto F (𝓝[<] Real.pi) (𝓝 (Real.pi / Real.sqrt (w ^ 2 - 1))) := by
    have hcos_lim : Tendsto (fun θ : ℝ ↦ Real.cos (θ / 2)) (𝓝[<] Real.pi) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun θ : ℝ ↦ Real.cos (θ / 2)) := by fun_prop
        simpa [Real.cos_pi_div_two] using (hc.tendsto Real.pi).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    have hsin_lim : Tendsto (fun θ : ℝ ↦ Real.sin (θ / 2)) (𝓝[<] Real.pi) (𝓝 1) := by
      have hc : Continuous (fun θ : ℝ ↦ Real.sin (θ / 2)) := by fun_prop
      simpa [Real.sin_pi_div_two] using (hc.tendsto Real.pi).mono_left nhdsWithin_le_nhds
    have htan_lim : Tendsto (fun θ : ℝ ↦ Real.tan (θ / 2)) (𝓝[<] Real.pi) atTop := by
      have heq : (fun θ : ℝ ↦ Real.tan (θ / 2)) =
          fun θ ↦ Real.sin (θ / 2) * (Real.cos (θ / 2))⁻¹ :=
        funext fun θ ↦ by rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
      rw [heq]
      exact hsin_lim.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hcos_lim)
    have hatan : Tendsto (fun θ ↦ Real.arctan (a * Real.tan (θ / 2))) (𝓝[<] Real.pi)
        (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (htan_lim.const_mul_atTop ha_pos)
    have hmul := hatan.const_mul (2 / Real.sqrt (w ^ 2 - 1))
    convert hmul using 1
    field_simp [hsq.ne']
  have hev : (fun b ↦ ∫ θ in (0 : ℝ)..b, 1 / (w - Real.cos θ)) =ᶠ[𝓝[<] Real.pi] F := by
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with b hb
    exact hF_eval b hb
  exact tendsto_nhds_unique (hlim_int.congr' hev) hlim_F

/-- **Unit-interval semicircle Stieltjes transform** for `1 < |w|`:
`∫ u in (-1)..1, √(1 - u²) / (w - u) = π * (w - sgn(w) * √(w² - 1))`. -/
theorem integral_sqrt_one_sub_sq_div_sub {w : ℝ} (hw : 1 < |w|) :
    ∫ u in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) / (w - u) =
      Real.pi * (w - (if 0 < w then (1 : ℝ) else -1) * Real.sqrt (w ^ 2 - 1)) := by
  have hpos_case : ∀ {v : ℝ}, 1 < v →
      ∫ u in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) / (v - u) =
        Real.pi * (v - Real.sqrt (v ^ 2 - 1)) := by
    intro v hv
    have hc : ContinuousOn (fun u ↦ Real.sqrt (1 - u ^ 2) / (v - u))
        (Real.cos '' uIcc 0 Real.pi) :=
      (by fun_prop : Continuous (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2))).continuousOn.div
        (continuousOn_const.sub continuousOn_id) fun u hu ↦ by
          rcases hu with ⟨θ, _, rfl⟩; dsimp; linarith [Real.cos_le_one θ]
    have hsub := intervalIntegral.integral_comp_mul_deriv'
      (a := 0) (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ)
      (g := fun u ↦ Real.sqrt (1 - u ^ 2) / (v - u))
      (fun θ _ ↦ Real.hasDerivAt_cos θ) Real.continuous_sin.neg.continuousOn hc
    rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1] at hsub
    have hrew : (∫ u in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) / (v - u)) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 / (v - Real.cos θ) := by
      have hneg := congrArg Neg.neg hsub
      rw [neg_neg, ← intervalIntegral.integral_neg] at hneg
      rw [← hneg]
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
      have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
        rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
          Real.sqrt_sq hsin_nn]
      simp only [Function.comp_apply, hsq]; ring
    rw [hrew]
    have hident : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
        Real.sin θ ^ 2 / (v - Real.cos θ) =
          (v + Real.cos θ) - (v ^ 2 - 1) * (1 / (v - Real.cos θ)) := by
      intro θ _
      have hne : v - Real.cos θ ≠ 0 := by linarith [Real.cos_le_one θ]
      have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      rw [hsc]; field_simp [hne]; ring
    have hi1 : IntervalIntegrable (fun θ ↦ v + Real.cos θ) volume 0 Real.pi :=
      (continuous_const.add Real.continuous_cos).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ ↦ (v ^ 2 - 1) * (1 / (v - Real.cos θ)))
        volume 0 Real.pi :=
      (continuous_const.mul (continuous_const.div (continuous_const.sub Real.continuous_cos)
        (fun θ ↦ by dsimp; linarith [Real.cos_le_one θ]))).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr hident, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, integral_inv_sub_cos hv]
    have hcos_int : ∫ θ in (0 : ℝ)..Real.pi, (v + Real.cos θ) = Real.pi * v := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (Real.continuous_cos.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, integral_cos]
      simp [mul_comm]
    rw [hcos_int]
    have hdisc : 0 < v ^ 2 - 1 := by nlinarith
    have hsq_pos : 0 < Real.sqrt (v ^ 2 - 1) := Real.sqrt_pos.mpr hdisc
    have hsq2 : Real.sqrt (v ^ 2 - 1) ^ 2 = v ^ 2 - 1 := Real.sq_sqrt hdisc.le
    field_simp [hsq_pos.ne']
    nlinarith [hsq2]
  rcases lt_or_gt_of_ne (show w ≠ 0 by intro h0; subst h0; norm_num at hw) with hw_neg | hw_pos
  · have hwn : ¬ (0 < w) := not_lt.mpr hw_neg.le
    simp only [hwn, ↓reduceIte]
    have hgt : 1 < -w := by rwa [abs_of_neg hw_neg] at hw
    have hsub := intervalIntegral.integral_comp_neg
      (f := fun u ↦ Real.sqrt (1 - u ^ 2) / ((-w) - u)) (a := (-1 : ℝ)) (b := 1)
    have hrew : (∫ u in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) / (w - u)) =
        -(∫ u in (-1 : ℝ)..1, Real.sqrt (1 - (-u) ^ 2) / ((-w) - (-u))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have : (-w) - (-u) = -(w - u) := by ring
      rw [neg_sq, this, div_neg, neg_neg]
    rw [hrew, hsub, neg_neg, hpos_case hgt]
    simp only [neg_sq]
    ring
  · simp only [hw_pos, ↓reduceIte, one_mul]
    exact hpos_case (by rwa [abs_of_pos hw_pos] at hw)

/-- Exact regularized Hilbert transform of the unit semicircle `√(1 - t²)` on `[-1, 1]`. -/
theorem regHilbert_unitSemicircle {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    regHilbert (-1) 1 (fun t ↦ Real.sqrt (1 - t ^ 2)) x = Real.pi * x := by
  have hx1 : -1 < x := hx.1
  have hx2 : x < 1 := hx.2
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hsqx_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1mx2
  let h : ℝ → ℝ := fun t ↦ (x + t) / (Real.sqrt (1 - t ^ 2) + Real.sqrt (1 - x ^ 2))
  have hh_cont : ContinuousOn h (Icc (-1 : ℝ) 1) := by
    refine (continuousOn_const.add continuousOn_id).div
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)).continuousOn.add
        continuousOn_const) fun t _ ↦ by
      dsimp; linarith [Real.sqrt_nonneg (1 - t ^ 2)]
  have h_ae : (∫ t in (-1 : ℝ)..1, (Real.sqrt (1 - t ^ 2) - Real.sqrt (1 - x ^ 2)) / (x - t)) =
      ∫ t in (-1 : ℝ)..1, h t := by
    refine intervalIntegral.integral_congr_ae ?_
    have hsing : ∀ᵐ t ∂volume, t ≠ x := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton x
    filter_upwards [hsing] with t hne ht
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hden : Real.sqrt (1 - t ^ 2) + Real.sqrt (1 - x ^ 2) ≠ 0 := by
      linarith [Real.sqrt_nonneg (1 - t ^ 2)]
    have hdiff : Real.sqrt (1 - t ^ 2) ^ 2 - Real.sqrt (1 - x ^ 2) ^ 2 = (x - t) * (x + t) := by
      rw [Real.sq_sqrt h1t, Real.sq_sqrt h1mx2.le]; ring
    dsimp only [h]
    have hsub : x - t ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [hsub, hden]
    nlinarith [hdiff]
  have hc_img : ContinuousOn h (Real.cos '' uIcc 0 Real.pi) :=
    hh_cont.mono fun u hu ↦ by
      rcases hu with ⟨θ, _, rfl⟩; exact ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := 0) (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := h)
    (fun θ _ ↦ Real.hasDerivAt_cos θ) Real.continuous_sin.neg.continuousOn hc_img
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1] at hsub
  have htrig : (∫ t in (-1 : ℝ)..1, h t) =
      ∫ θ in (0 : ℝ)..Real.pi, h (Real.cos θ) * Real.sin θ := by
    have := congrArg Neg.neg hsub
    rw [neg_neg, ← intervalIntegral.integral_neg] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [Function.comp_apply]; ring
  set φ := Real.arccos x with hφ_def
  have hφ_pos : 0 < φ := Real.arccos_pos.mpr hx2
  have hφ_lt : φ < Real.pi := Real.arccos_lt_pi.mpr hx1
  have hcosφ : Real.cos φ = x := Real.cos_arccos hx1.le hx2.le
  have hsinφ : Real.sin φ = Real.sqrt (1 - x ^ 2) := Real.sin_arccos x
  have hsin_half_pos : ∀ θ ∈ Icc (0 : ℝ) Real.pi, 0 < Real.sin ((φ + θ) / 2) :=
    fun θ hθ ↦ Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  let g_trig : ℝ → ℝ := fun θ ↦
    (Real.cos φ + Real.cos θ) -
      Real.sin φ * (Real.cos ((φ + θ) / 2) / Real.sin ((φ + θ) / 2))
  have htrig_eq : (∫ θ in (0 : ℝ)..Real.pi, h (Real.cos θ) * Real.sin θ) =
      ∫ θ in (0 : ℝ)..Real.pi, g_trig θ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hsing : ∀ᵐ θ ∂volume, θ ≠ φ := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton φ
    filter_upwards [hsing] with θ hne hθ
    rw [uIoc_of_le Real.pi_pos.le] at hθ
    have hθ_icc : θ ∈ Icc (0 : ℝ) Real.pi := Ioc_subset_Icc_self hθ
    have hsinθ_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_icc.1 hθ_icc.2
    have hsqθ : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
      rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
        Real.sqrt_sq hsinθ_nn]
    set A := (φ + θ) / 2 with hA_eq
    set B := (φ - θ) / 2 with hB_eq
    have hsinA : 0 < Real.sin A := hsin_half_pos θ hθ_icc
    have hsinB : Real.sin B ≠ 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ_icc.1])).ne'
      · have : 0 < Real.sin (-B) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ_icc.2])
        rw [Real.sin_neg] at this; linarith
    have hdiff_sin : Real.sin φ - Real.sin θ = 2 * Real.cos A * Real.sin B := by
      rw [show φ = A + B by linarith, show θ = A - B by linarith, Real.sin_add, Real.sin_sub]
      ring
    have hdiff_cos : Real.cos φ - Real.cos θ = -2 * Real.sin A * Real.sin B := by
      rw [show φ = A + B by linarith, show θ = A - B by linarith, Real.cos_add, Real.cos_sub]
      ring
    have hden_ne : Real.sin θ + Real.sin φ ≠ 0 := by
      rw [hsinφ]; linarith [hsinθ_nn, hsqx_pos]
    dsimp only [h, g_trig]
    rw [hsqθ, ← hsinφ, ← hcosφ]
    have hcos_ne : Real.cos φ - Real.cos θ ≠ 0 := by
      rw [hdiff_cos]; exact mul_ne_zero (mul_ne_zero (by norm_num) hsinA.ne') hsinB
    have hquot : (Real.sin φ - Real.sin θ) / (Real.cos φ - Real.cos θ) =
        -Real.cos A / Real.sin A := by
      rw [hdiff_sin, hdiff_cos]; field_simp [hsinA.ne', hsinB]
    have hstep : (Real.cos φ + Real.cos θ) / (Real.sin θ + Real.sin φ) * Real.sin θ =
        (Real.sin θ - Real.sin φ) / (Real.cos φ - Real.cos θ) * Real.sin θ := by
      have h1 := Real.sin_sq_add_cos_sq φ
      have h2 := Real.sin_sq_add_cos_sq θ
      field_simp [hden_ne, hcos_ne]; nlinarith
    rw [hstep]
    have hstep2 : (Real.sin θ - Real.sin φ) / (Real.cos φ - Real.cos θ) * Real.sin θ =
        (Real.cos φ + Real.cos θ) +
          Real.sin φ * ((Real.sin φ - Real.sin θ) / (Real.cos φ - Real.cos θ)) := by
      have h1 := Real.sin_sq_add_cos_sq φ
      have h2 := Real.sin_sq_add_cos_sq θ
      field_simp [hcos_ne]; nlinarith
    rw [hstep2, hquot]; ring
  let G : ℝ → ℝ := fun θ ↦
    Real.cos φ * θ + Real.sin θ - 2 * Real.sin φ * Real.log (Real.sin ((φ + θ) / 2))
  have hG_deriv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt G (g_trig θ) θ := by
    intro θ hθ; rw [uIcc_of_le Real.pi_pos.le] at hθ
    have hpos := hsin_half_pos θ hθ
    have hlin : HasDerivAt (fun r : ℝ ↦ (φ + r) / 2) (1 / 2) θ := by
      simpa using ((hasDerivAt_id θ).const_add φ).div_const 2
    have hsin_d := (Real.hasDerivAt_sin ((φ + θ) / 2)).comp θ hlin
    have hlog_d := hsin_d.log hpos.ne'
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.cos φ * r + Real.sin r)
        (Real.cos φ + Real.cos θ) θ :=
      (((hasDerivAt_id θ).const_mul (Real.cos φ)).congr_deriv (by ring)).add
        (Real.hasDerivAt_sin θ)
    refine (h1.sub (hlog_d.const_mul (2 * Real.sin φ))).congr_deriv ?_
    dsimp only [g_trig, Function.comp_apply]; field_simp [hpos.ne']
  have hg_cont : ContinuousOn g_trig (uIcc (0 : ℝ) Real.pi) := by
    rw [uIcc_of_le Real.pi_pos.le]
    have hc1 : Continuous fun θ : ℝ ↦ Real.cos ((φ + θ) / 2) := by fun_prop
    have hc2 : Continuous fun θ : ℝ ↦ Real.sin ((φ + θ) / 2) := by fun_prop
    exact (continuousOn_const.add Real.continuous_cos.continuousOn).sub
      (continuousOn_const.mul (hc1.continuousOn.div hc2.continuousOn
        fun θ hθ ↦ (hsin_half_pos θ hθ).ne'))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hg_cont.intervalIntegrable
  have hlog_eval : 2 * Real.log (Real.sin ((φ + Real.pi) / 2)) - 2 * Real.log (Real.sin (φ / 2)) =
      Real.log ((1 + x) / (1 - x)) := by
    have hs1 : Real.sin ((φ + Real.pi) / 2) = Real.cos (φ / 2) := by
      rw [show (φ + Real.pi) / 2 = φ / 2 + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    have hcos_pos : 0 < Real.cos (φ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsin_pos : 0 < Real.sin (φ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [hs1, show 2 * Real.log (Real.cos (φ / 2)) - 2 * Real.log (Real.sin (φ / 2)) =
        Real.log (Real.cos (φ / 2) ^ 2) - Real.log (Real.sin (φ / 2) ^ 2) by
      rw [Real.log_pow, Real.log_pow]; norm_num]
    rw [← Real.log_div (sq_pos_of_pos hcos_pos).ne' (sq_pos_of_pos hsin_pos).ne']
    congr 1
    have hcos2 : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
      simpa [show 2 * (φ / 2) = φ by ring] using Real.cos_two_mul (φ / 2)
    have hsin2 : Real.sin (φ / 2) ^ 2 + Real.cos (φ / 2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (φ / 2)
    rw [hcosφ] at hcos2
    have h1mx : 1 - x ≠ 0 := by linarith
    field_simp [h1mx, (sq_pos_of_pos hsin_pos).ne']
    nlinarith
  rw [regHilbert_def, h_ae, htrig, htrig_eq, hftc]
  simp only [G, Real.sin_pi, Real.sin_zero, add_zero, mul_zero]
  rw [hcosφ, hsinφ, show x - (-1 : ℝ) = 1 + x by ring]
  have := congrArg (fun z ↦ Real.sqrt (1 - x ^ 2) * z) hlog_eval
  linarith

/-- Symmetric principal-value limit for the unit semicircle Hilbert transform on `(-1, 1)`. -/
theorem tendsto_pv_unitSemicircle {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun ε : ℝ ↦
      (∫ t in (-1 : ℝ)..(x - ε), Real.sqrt (1 - t ^ 2) / (x - t)) +
        (∫ t in (x + ε)..1, Real.sqrt (1 - t ^ 2) / (x - t)))
      (𝓝[>] 0) (𝓝 (Real.pi * x)) := by
  have hx1 : -1 < x := hx.1
  have hx2 : x < 1 := hx.2
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hsqx_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1mx2
  let h : ℝ → ℝ := fun t ↦ (x + t) / (Real.sqrt (1 - t ^ 2) + Real.sqrt (1 - x ^ 2))
  have hh_cont : ContinuousOn h (Icc (-1 : ℝ) 1) :=
    (continuousOn_const.add continuousOn_id).div
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)).continuousOn.add
        continuousOn_const) fun t _ ↦ by dsimp; linarith [Real.sqrt_nonneg (1 - t ^ 2)]
  have h_ae : ∀ a b, -1 ≤ a → a ≤ b → b ≤ 1 →
      (∫ t in a..b, (Real.sqrt (1 - t ^ 2) - Real.sqrt (1 - x ^ 2)) / (x - t)) =
        ∫ t in a..b, h t := by
    intro a b ha hab hb
    refine intervalIntegral.integral_congr_ae ?_
    have hsing : ∀ᵐ t ∂volume, t ≠ x := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton x
    filter_upwards [hsing] with t hne ht
    rw [uIoc_of_le hab] at ht
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2, ha, hb]
    have hden : Real.sqrt (1 - t ^ 2) + Real.sqrt (1 - x ^ 2) ≠ 0 := by
      linarith [Real.sqrt_nonneg (1 - t ^ 2)]
    have hdiff : Real.sqrt (1 - t ^ 2) ^ 2 - Real.sqrt (1 - x ^ 2) ^ 2 = (x - t) * (x + t) := by
      rw [Real.sq_sqrt h1t, Real.sq_sqrt h1mx2.le]; ring
    have hsub : x - t ≠ 0 := sub_ne_zero.mpr hne.symm
    dsimp only [h]; field_simp [hsub, hden]; nlinarith [hdiff]
  have hδ : 0 < min (x + 1) (1 - x) := lt_min (by linarith) (by linarith)
  have hev : (fun ε : ℝ ↦
      (∫ t in (-1 : ℝ)..(x - ε), Real.sqrt (1 - t ^ 2) / (x - t)) +
        (∫ t in (x + ε)..1, Real.sqrt (1 - t ^ 2) / (x - t))) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ (∫ t in (-1 : ℝ)..(x - ε), h t) + (∫ t in (x + ε)..1, h t) +
        Real.sqrt (1 - x ^ 2) * Real.log ((1 + x) / (1 - x))) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hε1 : -1 < x - ε := by linarith [hε.2, min_le_left (x + 1) (1 - x)]
    have hε2 : x + ε < 1 := by linarith [hε.2, min_le_right (x + 1) (1 - x)]
    have hL : (∫ t in (-1 : ℝ)..(x - ε), Real.sqrt (1 - t ^ 2) / (x - t)) =
        (∫ t in (-1 : ℝ)..(x - ε), h t) +
          Real.sqrt (1 - x ^ 2) * Real.log ((1 + x) / ε) := by
      have hi1 : IntervalIntegrable (fun t ↦ Real.sqrt (1 - t ^ 2) / (x - t))
          volume (-1) (x - ε) :=
        intervalIntegrable_div_sub_of_ne hε1.le (Or.inr (by linarith [hε.1]))
          ((by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)).intervalIntegrable _ _)
      have hi2 : IntervalIntegrable (fun t ↦ Real.sqrt (1 - x ^ 2) / (x - t))
          volume (-1) (x - ε) :=
        intervalIntegrable_div_sub_of_ne hε1.le (Or.inr (by linarith [hε.1]))
          intervalIntegrable_const
      have hsub := intervalIntegral.integral_sub hi1 hi2
      simp_rw [← sub_div] at hsub
      rw [h_ae (-1) (x - ε) le_rfl hε1.le (by linarith [hε.1])] at hsub
      have hc : (∫ t in (-1 : ℝ)..(x - ε), Real.sqrt (1 - x ^ 2) / (x - t)) =
          Real.sqrt (1 - x ^ 2) * Real.log ((1 + x) / ε) := by
        rw [show (∫ t in (-1 : ℝ)..(x - ε), Real.sqrt (1 - x ^ 2) / (x - t)) =
            Real.sqrt (1 - x ^ 2) * ∫ t in (-1 : ℝ)..(x - ε), 1 / (x - t) by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring]
        rw [integral_one_div_sub_left hε1.le (by linarith [hε.1])]
        have h1 : x - (-1 : ℝ) = 1 + x := by ring
        have h2 : x - (x - ε) = ε := by ring
        rw [h1, h2]
      linarith
    have hR : (∫ t in (x + ε)..1, Real.sqrt (1 - t ^ 2) / (x - t)) =
        (∫ t in (x + ε)..1, h t) -
          Real.sqrt (1 - x ^ 2) * Real.log ((1 - x) / ε) := by
      have hi1 : IntervalIntegrable (fun t ↦ Real.sqrt (1 - t ^ 2) / (x - t)) volume (x + ε) 1 :=
        intervalIntegrable_div_sub_of_ne hε2.le (Or.inl (by linarith [hε.1]))
          ((by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)).intervalIntegrable _ _)
      have hi2 : IntervalIntegrable (fun t ↦ Real.sqrt (1 - x ^ 2) / (x - t)) volume (x + ε) 1 :=
        intervalIntegrable_div_sub_of_ne hε2.le (Or.inl (by linarith [hε.1]))
          intervalIntegrable_const
      have hsub := intervalIntegral.integral_sub hi1 hi2
      simp_rw [← sub_div] at hsub
      rw [h_ae (x + ε) 1 (by linarith [hε.1]) hε2.le le_rfl] at hsub
      have hc : (∫ t in (x + ε)..1, Real.sqrt (1 - x ^ 2) / (x - t)) =
          -Real.sqrt (1 - x ^ 2) * Real.log ((1 - x) / ε) := by
        rw [show (∫ t in (x + ε)..1, Real.sqrt (1 - x ^ 2) / (x - t)) =
            Real.sqrt (1 - x ^ 2) * ∫ t in (x + ε)..1, 1 / (x - t) by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring]
        rw [integral_one_div_sub_right (by linarith [hε.1]) hε2.le]
        have : x + ε - x = ε := by ring
        rw [this]; ring
      linarith
    have hlog : Real.log ((1 + x) / ε) - Real.log ((1 - x) / ε) =
        Real.log ((1 + x) / (1 - x)) := by
      rw [Real.log_div (by linarith) hε.1.ne', Real.log_div (by linarith) hε.1.ne',
        Real.log_div (by linarith) (by linarith)]
      ring
    rw [hL, hR]; linarith [congrArg (fun z ↦ Real.sqrt (1 - x ^ 2) * z) hlog]
  have hh_int : IntegrableOn h (uIcc (-1 : ℝ) 1) volume := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hh_cont.integrableOn_Icc
  have hcont_L : ContinuousOn (fun y ↦ ∫ t in (-1 : ℝ)..y, h t) (Icc (-1 : ℝ) 1) := by
    have := intervalIntegral.continuousOn_primitive_interval hh_int
    rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at this
  have hcont_R : ContinuousOn (fun y ↦ ∫ t in y..1, h t) (Icc (-1 : ℝ) 1) := by
    have := intervalIntegral.continuousOn_primitive_interval_left hh_int
    rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at this
  have hlim_L : Tendsto (fun ε : ℝ ↦ ∫ t in (-1 : ℝ)..(x - ε), h t) (𝓝[>] 0)
      (𝓝 (∫ t in (-1 : ℝ)..x, h t)) := by
    have ht : Tendsto (fun ε : ℝ ↦ x - ε) (𝓝[>] 0) (𝓝 x) := by
      have hc : Continuous (fun ε : ℝ ↦ x - ε) := by fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact (hcont_L.continuousAt (Icc_mem_nhds hx1 hx2)).tendsto.comp ht
  have hlim_R : Tendsto (fun ε : ℝ ↦ ∫ t in (x + ε)..1, h t) (𝓝[>] 0)
      (𝓝 (∫ t in x..1, h t)) := by
    have ht : Tendsto (fun ε : ℝ ↦ x + ε) (𝓝[>] 0) (𝓝 x) := by
      have hc : Continuous (fun ε : ℝ ↦ x + ε) := by fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact (hcont_R.continuousAt (Icc_mem_nhds hx1 hx2)).tendsto.comp ht
  have hsum := (hlim_L.add hlim_R).add
    (tendsto_const_nhds (x := Real.sqrt (1 - x ^ 2) * Real.log ((1 + x) / (1 - x))))
  have htot : (∫ t in (-1 : ℝ)..x, h t) + (∫ t in x..1, h t) +
      Real.sqrt (1 - x ^ 2) * Real.log ((1 + x) / (1 - x)) = Real.pi * x := by
    have h1 : IntervalIntegrable h volume (-1 : ℝ) x :=
      (hh_cont.mono (Icc_subset_Icc_right hx2.le)).intervalIntegrable_of_Icc hx1.le
    have h2 : IntervalIntegrable h volume x 1 :=
      (hh_cont.mono (Icc_subset_Icc_left hx1.le)).intervalIntegrable_of_Icc hx2.le
    rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
      ← h_ae (-1) 1 le_rfl (by norm_num) le_rfl]
    have hreg := regHilbert_unitSemicircle hx
    rw [regHilbert_def] at hreg
    rwa [show x - (-1 : ℝ) = 1 + x by ring] at hreg
  rw [htot] at hsum
  exact hsum.congr' hev.symm

/-- **Rescaled semicircle equilibrium identity on `[-2, 2]`** (regularized, no P.V.):
`(∫ t in (-2)..2, (ρ t - ρ x) / (x - t)) + ρ x * log ((2 + x) / (2 - x)) = x / 2`. -/
theorem regHilbert_stdSemicircleDensity {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) :
    regHilbert (-2) 2 stdSemicircleDensity x = x / 2 := by
  set y := x / 2 with hy_def
  have hy : y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have haff := regHilbert_affine (m := 0) (r := 2) (a := -1) (b := 1) (ξ := y)
    (by norm_num) stdSemicircleDensity
  have h0 : 0 + 2 * (-1 : ℝ) = -2 := by norm_num
  have h1 : 0 + 2 * (1 : ℝ) = 2 := by norm_num
  have h2 : 0 + 2 * y = x := by rw [hy_def]; ring
  rw [h0, h1, h2] at haff
  rw [haff]
  have hfn : (fun u : ℝ ↦ stdSemicircleDensity (0 + 2 * u)) =
      fun u ↦ Real.pi⁻¹ * Real.sqrt (1 - u ^ 2) := by
    ext u
    rw [zero_add, stdSemicircleDensity_def,
      show 4 - (2 * u) ^ 2 = 4 * (1 - u ^ 2) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt (4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp [Real.pi_pos.ne']
  rw [hfn, regHilbert_def]
  have hpull : (∫ t in (-1 : ℝ)..1,
      (Real.pi⁻¹ * Real.sqrt (1 - t ^ 2) - Real.pi⁻¹ * Real.sqrt (1 - y ^ 2)) / (y - t)) =
      Real.pi⁻¹ * ∫ t in (-1 : ℝ)..1,
        (Real.sqrt (1 - t ^ 2) - Real.sqrt (1 - y ^ 2)) / (y - t) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext t; ring
  rw [hpull, mul_assoc, ← mul_add, ← regHilbert_def, regHilbert_unitSemicircle hy]
  field_simp [Real.pi_pos.ne']

/-- Regularized derivative identity for `stdSemicircleDensity` on `[-2, 2]`:
`regHilbertDeriv (-2) 2 stdSemicircleDensity stdSemicircleDensityDeriv x = 1 / 2`. -/
theorem regHilbertDeriv_stdSemicircleDensity {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) :
    regHilbertDeriv (-2) 2 stdSemicircleDensity stdSemicircleDensityDeriv x = 1 / 2 := by
  set a := (-2 + x) / 2 with ha_eq
  set b := (x + 2) / 2 with hb_eq
  have ha : -2 ≤ a := by linarith [hx.1]
  have hax : a < x := by linarith [hx.1]
  have hxb : x < b := by linarith [hx.2]
  have hb : b ≤ 2 := by linarith [hx.2]
  have hsub : Icc a b ⊆ Ioo (-2 : ℝ) 2 := fun t ht ↦
    ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hx.2]⟩
  have hd1 := hasDerivAt_regHilbert ha hax hxb hb
    (continuous_stdSemicircleDensity.intervalIntegrable _ _)
    (continuous_stdSemicircleDensity.intervalIntegrable _ _)
    (fun t ht ↦ hasDerivAt_stdSemicircleDensity (hsub ht))
    (fun t ht ↦ hasDerivAt_stdSemicircleDensityDeriv (hsub ht))
    (by
      refine continuousOn_const.div ?_ fun t ht ↦ ?_
      · have h1 : Continuous fun t : ℝ ↦ Real.pi * (4 - t ^ 2) := by fun_prop
        have h2 : Continuous fun t : ℝ ↦ Real.sqrt (4 - t ^ 2) := by fun_prop
        exact (h1.mul h2).continuousOn
      · have hpos : 0 < 4 - t ^ 2 := by nlinarith [(hsub ht).1, (hsub ht).2]
        have hsq := Real.sqrt_pos.mpr hpos
        positivity)
  have hd2 : HasDerivAt (regHilbert (-2) 2 stdSemicircleDensity) (1 / 2) x := by
    have hev : regHilbert (-2) 2 stdSemicircleDensity =ᶠ[𝓝 x] (fun t : ℝ ↦ t / 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact regHilbert_stdSemicircleDensity ht
    exact (((hasDerivAt_id x).div_const 2).congr_deriv (by norm_num)).congr_of_eventuallyEq hev
  exact hd1.unique hd2

/-- Explicit prompt-form derivative identity for `stdSemicircleDensity` on `[-2, 2]`. -/
theorem stdSemicircleDensity_deriv_identity {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) :
    1 / 2 =
      -(∫ t in (-2 : ℝ)..2,
        (stdSemicircleDensity t - stdSemicircleDensity x -
          stdSemicircleDensityDeriv x * (t - x)) / (x - t) ^ 2) +
        stdSemicircleDensityDeriv x * Real.log ((2 + x) / (2 - x)) +
        stdSemicircleDensity x * (1 / (2 - x) + 1 / (x + 2)) := by
  have h := regHilbertDeriv_stdSemicircleDensity hx
  rw [regHilbertDeriv_def, quadDiffInt_def] at h
  have hneg : (∫ t in (-2 : ℝ)..2,
      (stdSemicircleDensity x - stdSemicircleDensity t -
        stdSemicircleDensityDeriv x * (x - t)) / (x - t) ^ 2) =
      -(∫ t in (-2 : ℝ)..2,
        (stdSemicircleDensity t - stdSemicircleDensity x -
          stdSemicircleDensityDeriv x * (t - x)) / (x - t) ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    congr 1; ext t; ring
  rw [hneg, show x - (-2 : ℝ) = 2 + x by ring] at h
  have hterm : (1 / (2 + x) + 1 / (2 - x) : ℝ) = 1 / (2 - x) + 1 / (x + 2) := by
    rw [show (2 + x : ℝ) = x + 2 by ring, add_comm]
  rw [hterm] at h
  exact h.symm

/-- Localized semicircle derivative identity on `[s_L, s_R] ⊆ [-2, 2]`:
`regHilbertDeriv s_L s_R ρ ρ' x = 1/2 + ∫_{-2}^{s_L} ρ/(x-t)² + ∫_{s_R}^2 ρ/(x-t)²`. -/
theorem regHilbertDeriv_stdSemicircleDensity_sub {s_L s_R x : ℝ}
    (hL2 : -2 ≤ s_L) (hL : s_L < x) (hR : x < s_R) (hR2 : s_R ≤ 2) :
    regHilbertDeriv s_L s_R stdSemicircleDensity stdSemicircleDensityDeriv x =
      1 / 2 + (∫ t in (-2 : ℝ)..s_L, stdSemicircleDensity t / (x - t) ^ 2) +
        (∫ t in s_R..2, stdSemicircleDensity t / (x - t) ^ 2) := by
  have hx : x ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith, by linarith⟩
  set a := (s_L + x) / 2 with ha_eq
  set b := (x + s_R) / 2 with hb_eq
  have hsub : Icc a b ⊆ Ioo (-2 : ℝ) 2 := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmid_ab : IntervalIntegrable
      (fun t ↦ (stdSemicircleDensity x - stdSemicircleDensity t -
        stdSemicircleDensityDeriv x * (x - t)) / (x - t) ^ 2) volume a b := by
    refine (hasDerivAt_integral_diff_quot_local (a := a) (b := b) (x := x)
      (by linarith) (by linarith)
      (fun t ht ↦ hasDerivAt_stdSemicircleDensity (hsub ht))
      (fun t ht ↦ hasDerivAt_stdSemicircleDensityDeriv (hsub ht))
      (by
        refine continuousOn_const.div ?_ fun t ht ↦ ?_
        · exact ((by fun_prop : Continuous fun t : ℝ ↦ Real.pi * (4 - t ^ 2)).mul
            (by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (4 - t ^ 2))).continuousOn
        · have hpos : 0 < 4 - t ^ 2 := by nlinarith [(hsub ht).1, (hsub ht).2]
          have hsq := Real.sqrt_pos.mpr hpos
          positivity)).2.1
  have hmid_int : IntervalIntegrable
      (fun t ↦ (stdSemicircleDensity x - stdSemicircleDensity t -
        stdSemicircleDensityDeriv x * (x - t)) / (x - t) ^ 2) volume s_L s_R := by
    have hLa : IntervalIntegrable
        (fun t ↦ (stdSemicircleDensity x - stdSemicircleDensity t -
          stdSemicircleDensityDeriv x * (x - t)) / (x - t) ^ 2) volume s_L a := by
      refine (((continuousOn_const.sub continuous_stdSemicircleDensity.continuousOn).sub
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).div
        ((continuousOn_const.sub continuousOn_id).pow 2)
        (fun t ht ↦ pow_ne_zero 2 (by dsimp; linarith [ht.2]))).intervalIntegrable_of_Icc
        (by linarith)
    have hbR : IntervalIntegrable
        (fun t ↦ (stdSemicircleDensity x - stdSemicircleDensity t -
          stdSemicircleDensityDeriv x * (x - t)) / (x - t) ^ 2) volume b s_R := by
      refine (((continuousOn_const.sub continuous_stdSemicircleDensity.continuousOn).sub
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).div
        ((continuousOn_const.sub continuousOn_id).pow 2)
        (fun t ht ↦ pow_ne_zero 2 (by dsimp; linarith [ht.1]))).intervalIntegrable_of_Icc
        (by linarith)
    exact (hLa.trans hmid_ab).trans hbR
  rw [regHilbertDeriv_eq_add_outer hL2 hL hR hR2
    (continuous_stdSemicircleDensity.intervalIntegrable _ _)
    (continuous_stdSemicircleDensity.intervalIntegrable _ _) hmid_int,
    regHilbertDeriv_stdSemicircleDensity hx]

/-- Continuum operator `(A_cont φ)(x)` on `(s_L, s_R) ⊆ (-2, 2)` associated with the localized
Dyson / semicircle equilibrium equation. -/
def continuumOp (s_L s_R : ℝ) (φ φ' : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2) * φ x +
    φ x * ((∫ t in (-2 : ℝ)..s_L, stdSemicircleDensity t / (x - t) ^ 2) +
      (∫ t in s_R..2, stdSemicircleDensity t / (x - t) ^ 2)) +
    (∫ t in s_L..s_R,
      (φ x - φ t - φ' x * (x - t)) * stdSemicircleDensity t / (x - t) ^ 2) +
    φ' x * regHilbert s_L s_R stdSemicircleDensity x

/-- Definitional expansion of `ProbabilityTheory.continuumOp`. -/
theorem continuumOp_def (s_L s_R : ℝ) (φ φ' : ℝ → ℝ) (x : ℝ) :
    continuumOp s_L s_R φ φ' x =
      (1 / 2) * φ x +
        φ x * ((∫ t in (-2 : ℝ)..s_L, stdSemicircleDensity t / (x - t) ^ 2) +
          (∫ t in s_R..2, stdSemicircleDensity t / (x - t) ^ 2)) +
        (∫ t in s_L..s_R,
          (φ x - φ t - φ' x * (x - t)) * stdSemicircleDensity t / (x - t) ^ 2) +
        φ' x * regHilbert s_L s_R stdSemicircleDensity x := (rfl)

@[simp] theorem continuumOp_zero (s_L s_R x : ℝ) :
    continuumOp s_L s_R (fun _ ↦ 0) (fun _ ↦ 0) x = 0 := by
  simp [continuumOp_def]

/-- Exact continuum-operator identity: for `g = φ * ρ` (`ρ = stdSemicircleDensity`) with `φ`
`C²` on `[s_L, s_R] ⊆ [-2, 2]` and `x ∈ (s_L, s_R)`,
`regHilbertDeriv s_L s_R (φ * ρ) (φ' * ρ + φ * ρ') x = continuumOp s_L s_R φ φ' x`. -/
theorem regHilbertDeriv_mul_stdSemicircleDensity {s_L s_R x : ℝ}
    (hL2 : -2 ≤ s_L) (hL : s_L < x) (hR : x < s_R) (hR2 : s_R ≤ 2)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc s_L s_R, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Icc s_L s_R, HasDerivAt φ' (φ'' t) t)
    (hφ'' : ContinuousOn φ'' (Icc s_L s_R)) :
    regHilbertDeriv s_L s_R (fun t ↦ φ t * stdSemicircleDensity t)
      (fun t ↦ φ' t * stdSemicircleDensity t + φ t * stdSemicircleDensityDeriv t) x =
      continuumOp s_L s_R φ φ' x := by
  set ρ := stdSemicircleDensity
  set ρ' := stdSemicircleDensityDeriv
  have hρ_sub : ∀ {a b : ℝ}, s_L < a → a < x → x < b → b < s_R →
      IntervalIntegrable (fun t ↦ (ρ t - ρ x) / (x - t)) volume s_L s_R ∧
      IntervalIntegrable (fun t ↦ (ρ x - ρ t - ρ' x * (x - t)) / (x - t) ^ 2)
        volume s_L s_R := by
    intro a b ha hax hxb hb
    have hsub : Icc a b ⊆ Ioo (-2 : ℝ) 2 := fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hloc := hasDerivAt_integral_diff_quot_local hax hxb
      (fun t ht ↦ hasDerivAt_stdSemicircleDensity (hsub ht))
      (fun t ht ↦ hasDerivAt_stdSemicircleDensityDeriv (hsub ht))
      (by
        refine continuousOn_const.div ?_ fun t ht ↦ ?_
        · exact ((by fun_prop : Continuous fun t : ℝ ↦ Real.pi * (4 - t ^ 2)).mul
            (by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (4 - t ^ 2))).continuousOn
        · have hpos : 0 < 4 - t ^ 2 := by nlinarith [(hsub ht).1, (hsub ht).2]
          have hsq := Real.sqrt_pos.mpr hpos; positivity)
    have h1L : IntervalIntegrable (fun t ↦ (ρ t - ρ x) / (x - t)) volume s_L a :=
      ((continuous_stdSemicircleDensity.sub continuous_const).continuousOn.div
        (continuousOn_const.sub continuousOn_id)
        (fun t ht ↦ by dsimp; linarith [ht.2])).intervalIntegrable_of_Icc ha.le
    have h1R : IntervalIntegrable (fun t ↦ (ρ t - ρ x) / (x - t)) volume b s_R :=
      ((continuous_stdSemicircleDensity.sub continuous_const).continuousOn.div
        (continuousOn_const.sub continuousOn_id)
        (fun t ht ↦ by dsimp; linarith [ht.1])).intervalIntegrable_of_Icc hb.le
    have h2L : IntervalIntegrable (fun t ↦ (ρ x - ρ t - ρ' x * (x - t)) / (x - t) ^ 2)
        volume s_L a :=
      (((continuousOn_const.sub continuous_stdSemicircleDensity.continuousOn).sub
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).div
        ((continuousOn_const.sub continuousOn_id).pow 2)
        (fun t ht ↦ pow_ne_zero 2 (by dsimp; linarith [ht.2]))).intervalIntegrable_of_Icc ha.le
    have h2R : IntervalIntegrable (fun t ↦ (ρ x - ρ t - ρ' x * (x - t)) / (x - t) ^ 2)
        volume b s_R :=
      (((continuousOn_const.sub continuous_stdSemicircleDensity.continuousOn).sub
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).div
        ((continuousOn_const.sub continuousOn_id).pow 2)
        (fun t ht ↦ pow_ne_zero 2 (by dsimp; linarith [ht.1]))).intervalIntegrable_of_Icc hb.le
    exact ⟨(h1L.trans hloc.1).trans h1R, (h2L.trans hloc.2.1).trans h2R⟩
  obtain ⟨hi_ρ1, hi_ρ2⟩ := hρ_sub (a := (s_L + x) / 2) (b := (x + s_R) / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hi_φq : IntervalIntegrable
      (fun t ↦ (φ x - φ t - φ' x * (x - t)) / (x - t) ^ 2) volume s_L s_R :=
    (hasDerivAt_integral_diff_quot_local hL hR hφ hφ' hφ'').2.1
  have hi_φρ : IntervalIntegrable
      (fun t ↦ (φ x - φ t - φ' x * (x - t)) * ρ t / (x - t) ^ 2) volume s_L s_R := by
    simpa [mul_div_right_comm] using
      hi_φq.mul_continuousOn continuous_stdSemicircleDensity.continuousOn
  have halg : ∀ t : ℝ, t ≠ x →
      (φ x * ρ x - φ t * ρ t - (φ' x * ρ x + φ x * ρ' x) * (x - t)) / (x - t) ^ 2 =
        φ x * ((ρ x - ρ t - ρ' x * (x - t)) / (x - t) ^ 2) +
          (φ x - φ t - φ' x * (x - t)) * ρ t / (x - t) ^ 2 +
          φ' x * ((ρ t - ρ x) / (x - t)) := by
    intro t hne
    have hsub : x - t ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [hsub]; ring
  have hqd : quadDiffInt s_L s_R x (fun t ↦ φ t * ρ t)
      (fun t ↦ φ' t * ρ t + φ t * ρ' t) =
      φ x * quadDiffInt s_L s_R x ρ ρ' +
        (∫ t in s_L..s_R, (φ x - φ t - φ' x * (x - t)) * ρ t / (x - t) ^ 2) +
        φ' x * (∫ t in s_L..s_R, (ρ t - ρ x) / (x - t)) := by
    rw [quadDiffInt_def, quadDiffInt_def]
    have hcongr : (∫ t in s_L..s_R,
        (φ x * ρ x - φ t * ρ t - (φ' x * ρ x + φ x * ρ' x) * (x - t)) / (x - t) ^ 2) =
        ∫ t in s_L..s_R, (φ x * ((ρ x - ρ t - ρ' x * (x - t)) / (x - t) ^ 2) +
          (φ x - φ t - φ' x * (x - t)) * ρ t / (x - t) ^ 2 +
          φ' x * ((ρ t - ρ x) / (x - t))) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hsing : ∀ᵐ t ∂volume, t ≠ x := by
        rw [ae_iff]; simp only [not_not]; exact measure_singleton x
      filter_upwards [hsing] with t hne _
      exact halg t hne
    rw [hcongr,
      intervalIntegral.integral_add ((hi_ρ2.const_mul (φ x)).add hi_φρ)
        (hi_ρ1.const_mul (φ' x)),
      intervalIntegral.integral_add (hi_ρ2.const_mul (φ x)) hi_φρ,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [regHilbertDeriv_def, hqd, continuumOp_def]
  have hρ_id := regHilbertDeriv_stdSemicircleDensity_sub hL2 hL hR hR2
  rw [regHilbertDeriv_def] at hρ_id
  rw [regHilbert_def]
  linear_combination φ x * hρ_id

/-- `HasDerivAt` version of the continuum-operator identity:
for `φ` `C²` on `[s_L, s_R] ⊆ [-2, 2]`, the derivative of `regHilbert s_L s_R (φ * ρ)` at
`x ∈ (s_L, s_R)` is `continuumOp s_L s_R φ φ' x`. -/
theorem hasDerivAt_regHilbert_mul_stdSemicircleDensity {s_L s_R x : ℝ}
    (hL2 : -2 ≤ s_L) (hL : s_L < x) (hR : x < s_R) (hR2 : s_R ≤ 2)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc s_L s_R, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Icc s_L s_R, HasDerivAt φ' (φ'' t) t)
    (hφ'' : ContinuousOn φ'' (Icc s_L s_R)) :
    HasDerivAt (regHilbert s_L s_R (fun t ↦ φ t * stdSemicircleDensity t))
      (continuumOp s_L s_R φ φ' x) x := by
  set a := (s_L + x) / 2 with ha_eq
  set b := (x + s_R) / 2 with hb_eq
  have hsub_ab : Icc a b ⊆ Icc s_L s_R := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub_sc : Icc a b ⊆ Ioo (-2 : ℝ) 2 := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hφ_cont : ContinuousOn φ (Icc s_L s_R) :=
    fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Icc s_L s_R) :=
    fun t ht ↦ (hφ' t ht).continuousAt.continuousWithinAt
  let ρ'' : ℝ → ℝ := fun t ↦ -2 / (Real.pi * (4 - t ^ 2) * Real.sqrt (4 - t ^ 2))
  have hρ''_cont : ContinuousOn ρ'' (Icc a b) := by
    refine continuousOn_const.div ?_ fun t ht ↦ ?_
    · exact ((by fun_prop : Continuous fun t : ℝ ↦ Real.pi * (4 - t ^ 2)).mul
        (by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (4 - t ^ 2))).continuousOn
    · have hpos : 0 < 4 - t ^ 2 := by nlinarith [(hsub_sc ht).1, (hsub_sc ht).2]
      have hsq := Real.sqrt_pos.mpr hpos; positivity
  have hρ'_cont : ContinuousOn stdSemicircleDensityDeriv (Icc a b) :=
    fun t ht ↦ (hasDerivAt_stdSemicircleDensityDeriv (hsub_sc ht)).continuousAt.continuousWithinAt
  have hd := hasDerivAt_regHilbert (a := a) (b := b) (x := x)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (g := fun t ↦ φ t * stdSemicircleDensity t)
    (g' := fun t ↦ φ' t * stdSemicircleDensity t + φ t * stdSemicircleDensityDeriv t)
    (g'' := fun t ↦ φ'' t * stdSemicircleDensity t +
      2 * φ' t * stdSemicircleDensityDeriv t + φ t * ρ'' t)
    (((hφ_cont.mono (Icc_subset_Icc_right (by linarith))).mul
      continuous_stdSemicircleDensity.continuousOn).intervalIntegrable_of_Icc (by linarith))
    (((hφ_cont.mono (Icc_subset_Icc_left (by linarith))).mul
      continuous_stdSemicircleDensity.continuousOn).intervalIntegrable_of_Icc (by linarith))
    (fun t ht ↦ (hφ t (hsub_ab ht)).mul (hasDerivAt_stdSemicircleDensity (hsub_sc ht)))
    (fun t ht ↦ by
      have d1 := (hφ' t (hsub_ab ht)).mul (hasDerivAt_stdSemicircleDensity (hsub_sc ht))
      have d2 := (hφ t (hsub_ab ht)).mul (hasDerivAt_stdSemicircleDensityDeriv (hsub_sc ht))
      exact (d1.add d2).congr_deriv (by ring))
    ((((hφ''.mono hsub_ab).mul continuous_stdSemicircleDensity.continuousOn).add
      ((continuousOn_const.mul (hφ'_cont.mono hsub_ab)).mul hρ'_cont)).add
      ((hφ_cont.mono hsub_ab).mul hρ''_cont))
  rwa [regHilbertDeriv_mul_stdSemicircleDensity hL2 hL hR hR2 hφ hφ' hφ''] at hd

end ProbabilityTheory
