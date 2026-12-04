/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Vertical-Line Cauchy Integral Formulas and Smooth Mellin Witnesses

Vertical-line Cauchy integral formulas and vanishing theorems on left half-planes, right
half-planes, and vertical strips for holomorphic functions with inverse-square decay, together
with smooth compactly supported Mellin-transform witnesses demonstrating joint non-vacuity.

## Main declarations

* `TauCeti.LFunctions.integrable_vertical_of_leftHalfPlane_decay`,
  `TauCeti.LFunctions.verticalIntegral_eq_zero_of_leftHalfPlane_decay`: vertical integrability
  and vanishing under left half-plane inverse-square decay.
* `TauCeti.LFunctions.verticalCauchyIntegral_eq_apply`,
  `TauCeti.LFunctions.verticalCauchyIntegral_pow_eq_iteratedDeriv`: vertical-line Cauchy integral
  formulas for `Φ z` and `iteratedDeriv N Φ z / N!`.
* `TauCeti.LFunctions.verticalIntegral_eq_zero_of_rightHalfPlane_decay`,
  `TauCeti.LFunctions.verticalCauchyIntegral_eq_neg_apply_of_rightHalfPlane_decay`: symmetric
  right half-plane vanishing and Cauchy integral formulas.
* `TauCeti.LFunctions.verticalCauchyIntegral_strip_sub_eq_apply`: vertical-strip Cauchy
  contour-difference formula.
* `TauCeti.LFunctions.leftHalfPlane_decay_of_compactSupport_mellin`,
  `TauCeti.LFunctions.canonicalCompactSupportTest`: entire Mellin transforms of `C³` compactly
  supported test functions on `(0, ∞)` and a concrete smooth bump witness.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace TauCeti.LFunctions

/-! ### 1. Elementary Arctan Vertical Integral and `dslope` Helpers -/

private lemma tendsto_intervalIntegral_inv_vertical (d y : ℝ) (hd : d ≠ 0) :
    Tendsto (fun T : ℝ ↦ ∫ t in (-T)..T, ((d : ℂ) + ((t - y : ℝ) : ℂ) * I)⁻¹) atTop
      (𝓝 (if 0 < d then (Real.pi : ℂ) else -(Real.pi : ℂ))) := by
  have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  have hden_ne (t : ℝ) : d ^ 2 + (t - y) ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hd2 (sq_nonneg _)).ne'
  have hden_c : Continuous fun t : ℝ ↦ d ^ 2 + (t - y) ^ 2 :=
    continuous_const.add ((continuous_id.sub continuous_const).pow 2)
  have hre (T : ℝ) : ∫ t in (-T)..T, d / (d ^ 2 + (t - y) ^ 2) =
      Real.arctan ((T - y) / d) - Real.arctan ((-T - y) / d) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ Real.arctan ((x - y) / d))
      (f' := fun t : ℝ ↦ d / (d ^ 2 + (t - y) ^ 2))
      (fun t _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ (x - y) / d) (1 / d) t :=
          ((hasDerivAt_id t).sub_const y).div_const d
        have h2 := (Real.hasDerivAt_arctan ((t - y) / d)).comp t h1
        refine h2.congr_deriv ?_
        have hne : 1 + ((t - y) / d) ^ 2 ≠ 0 := by positivity
        field_simp [hd, hden_ne t, hne])
      ((continuous_const.div hden_c hden_ne).intervalIntegrable _ _)
  have him (T : ℝ) : ∫ t in (-T)..T, (t - y) / (d ^ 2 + (t - y) ^ 2) =
      Real.log (d ^ 2 + (T - y) ^ 2) / 2 - Real.log (d ^ 2 + (-T - y) ^ 2) / 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ Real.log (d ^ 2 + (x - y) ^ 2) / 2)
      (fun t _ ↦ ((((by simpa using (((hasDerivAt_id t).sub_const y).pow 2).const_add (d ^ 2) :
        HasDerivAt (fun x : ℝ ↦ d ^ 2 + (x - y) ^ 2) (2 * (t - y)) t).log
        (hden_ne t)).div_const 2)).congr_deriv (by field_simp [hden_ne t]))
      (((continuous_id.sub continuous_const).div hden_c hden_ne).intervalIntegrable _ _)
  have hsplit (T : ℝ) : ∫ t in (-T)..T, ((d : ℂ) + ((t - y : ℝ) : ℂ) * I)⁻¹ =
      ((Real.arctan ((T - y) / d) - Real.arctan ((-T - y) / d) : ℝ) : ℂ) -
        ((Real.log (d ^ 2 + (T - y) ^ 2) / 2 -
          Real.log (d ^ 2 + (-T - y) ^ 2) / 2 : ℝ) : ℂ) * I := by
    have hrew (t : ℝ) : ((d : ℂ) + ((t - y : ℝ) : ℂ) * I)⁻¹ =
        ((d / (d ^ 2 + (t - y) ^ 2) : ℝ) : ℂ) -
          (((t - y) / (d ^ 2 + (t - y) ^ 2) : ℝ) : ℂ) * I := by
      rw [Complex.inv_def, Complex.normSq_apply]
      apply Complex.ext <;> [simp [sq, div_eq_mul_inv]; (simp [sq, div_eq_mul_inv]; ring)]
    simp_rw [hrew]
    have hc1 : Continuous fun t : ℝ ↦ ((d / (d ^ 2 + (t - y) ^ 2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.div hden_c hden_ne)
    have hc2 : Continuous fun t : ℝ ↦ (((t - y) / (d ^ 2 + (t - y) ^ 2) : ℝ) : ℂ) * I :=
      (Complex.continuous_ofReal.comp
        ((continuous_id.sub continuous_const).div hden_c hden_ne)).mul continuous_const
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, hre, him]
  simp_rw [hsplit]
  have hlog_lim : Tendsto (fun T : ℝ ↦
      Real.log (d ^ 2 + (T - y) ^ 2) / 2 - Real.log (d ^ 2 + (-T - y) ^ 2) / 2) atTop (𝓝 0) := by
    have hratio : Tendsto (fun T : ℝ ↦ (d ^ 2 + (T - y) ^ 2) / (d ^ 2 + (-T - y) ^ 2))
        atTop (𝓝 1) := by
      have hT0 : Tendsto (fun T : ℝ ↦ y / T) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hT2 : Tendsto (fun T : ℝ ↦ d ^ 2 / T ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have h1 := (hT2.add ((tendsto_const_nhds (x := (1 : ℝ)).sub hT0).pow 2)).div
        (hT2.add ((tendsto_const_nhds (x := (-1 : ℝ)).sub hT0).pow 2)) (by norm_num)
      norm_num at h1
      refine h1.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun T hT ↦ ?_)
      dsimp only [Pi.div_apply]; have hTne : T ≠ 0 := hT.ne'; field_simp [hTne]
    have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).div_const 2
    rw [Real.log_one, zero_div] at hlog
    refine hlog.congr' (Eventually.of_forall fun T ↦ ?_)
    rw [Function.comp_apply, Real.log_div (hden_ne T) (hden_ne (-T)), sub_div]
  have harc_lim : Tendsto (fun T : ℝ ↦ Real.arctan ((T - y) / d) - Real.arctan ((-T - y) / d))
      atTop (𝓝 (if 0 < d then Real.pi else -Real.pi)) := by
    by_cases hdp : 0 < d
    · rw [ite_eq_left hdp]
      have h1 := (tendsto_id.atTop_add (tendsto_const_nhds (x := -y))).atTop_div_const hdp
      have h2 :=
        (tendsto_neg_atTop_atBot.atBot_add (tendsto_const_nhds (x := -y))).atBot_div_const hdp
      simpa [sub_eq_add_neg, sub_neg_eq_add, add_halves] using
        ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1).sub
          ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h2)
    · rw [ite_eq_right hdp]
      have hdn : d < 0 := lt_of_le_of_ne (not_lt.mp hdp) hd
      have h1 : Tendsto (fun T : ℝ ↦ (T - y) / d) atTop atBot := by
        simpa [sub_eq_add_neg] using
          (tendsto_id.atTop_add (tendsto_const_nhds (x := -y))).atTop_div_const_of_neg hdn
      have h2 : Tendsto (fun T : ℝ ↦ (-T - y) / d) atTop atTop := by
        have hpos : 0 < -d := neg_pos.mpr hdn
        refine ((tendsto_id.atTop_add (tendsto_const_nhds (x := y))).atTop_div_const hpos).congr
          fun T ↦ by dsimp only [id_eq]; field_simp [hd, hpos.ne']; ring
      simpa [show -(Real.pi / 2) - Real.pi / 2 = -Real.pi by ring] using
        ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1).sub
          ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h2)
  have hsub := (Complex.continuous_ofReal.continuousAt.tendsto.comp harc_lim).sub
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hlog_lim).mul_const I)
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, Function.comp_def] at hsub
  refine hsub.trans ?_; split_ifs <;> simp

private lemma integral_sub_inv_vertical (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (y₀ : ℝ) :
    Integrable (fun t : ℝ ↦
        (((c₁ : ℂ) + ((t - y₀ : ℝ) : ℂ) * I)⁻¹ - ((c₂ : ℂ) + (t : ℂ) * I)⁻¹)) ∧
    ∫ t : ℝ, (((c₁ : ℂ) + ((t - y₀ : ℝ) : ℂ) * I)⁻¹ - ((c₂ : ℂ) + (t : ℂ) * I)⁻¹) =
      ((if 0 < c₁ then (Real.pi : ℂ) else -(Real.pi : ℂ)) -
        (if 0 < c₂ then (Real.pi : ℂ) else -(Real.pi : ℂ))) := by
  let f : ℝ → ℂ := fun t ↦ ((c₁ : ℂ) + ((t - y₀ : ℝ) : ℂ) * I)⁻¹ - ((c₂ : ℂ) + (t : ℂ) * I)⁻¹
  have hne1 (t : ℝ) : (c₁ : ℂ) + ((t - y₀ : ℝ) : ℂ) * I ≠ 0 :=
    fun h ↦ hc₁ (by simpa using congrArg Complex.re h)
  have hne2 (t : ℝ) : (c₂ : ℂ) + (t : ℂ) * I ≠ 0 :=
    fun h ↦ hc₂ (by simpa using congrArg Complex.re h)
  have hc1 : Continuous fun t : ℝ ↦ ((c₁ : ℂ) + ((t - y₀ : ℝ) : ℂ) * I)⁻¹ :=
    (continuous_const.add ((Complex.continuous_ofReal.comp
      (continuous_id.sub continuous_const)).mul continuous_const)).inv₀ hne1
  have hc2 : Continuous fun t : ℝ ↦ ((c₂ : ℂ) + (t : ℂ) * I)⁻¹ :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ hne2
  have hint : Integrable f := by
    set R : ℝ := max (2 * |y₀| + 1) 1
    have htail : IntegrableOn f {t : ℝ | R ≤ |t|} := by
      refine (integrable_inv_one_add_sq.const_mul
        (4 * ‖((c₂ - c₁ : ℝ) : ℂ) + (y₀ : ℂ) * I‖)).integrableOn.mono'
        (hc1.sub hc2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (isClosed_le continuous_const continuous_abs).measurableSet]
        with t ht
      have ht1 : 1 ≤ |t| := (le_max_right _ _).trans ht
      have hfac : f t = (((c₂ - c₁ : ℝ) : ℂ) + (y₀ : ℂ) * I) /
          (((c₁ : ℂ) + ((t - y₀ : ℝ) : ℂ) * I) * ((c₂ : ℂ) + (t : ℂ) * I)) := by
        dsimp only [f]; rw [inv_sub_inv (hne1 t) (hne2 t)]; congr 1; push_cast; ring
      have hn1 : |t| / 2 ≤ ‖(c₁ : ℂ) + ((t - y₀ : ℝ) : ℂ) * I‖ := by
        have hy : 2 * |y₀| + 1 ≤ |t| := (le_max_left _ _).trans ht
        have h1 : |t - y₀| ≤ ‖(c₁ : ℂ) + ((t - y₀ : ℝ) : ℂ) * I‖ := by
          simpa using Complex.abs_im_le_norm ((c₁ : ℂ) + ((t - y₀ : ℝ) : ℂ) * I)
        linarith [abs_sub_abs_le_abs_sub t y₀]
      have hn2 : |t| ≤ ‖(c₂ : ℂ) + (t : ℂ) * I‖ := by
        simpa using Complex.abs_im_le_norm ((c₂ : ℂ) + (t : ℂ) * I)
      have hden_ge : (1 + t ^ 2) / 4 ≤
          ‖(c₁ : ℂ) + ((t - y₀ : ℝ) : ℂ) * I‖ * ‖(c₂ : ℂ) + (t : ℂ) * I‖ := by
        have h1 := mul_le_mul hn1 hn2 (abs_nonneg t) (by positivity)
        rw [← sq_abs t]; nlinarith [sq_abs t]
      have hden_pos : 0 < ‖(c₁ : ℂ) + ((t - y₀ : ℝ) : ℂ) * I‖ * ‖(c₂ : ℂ) + (t : ℂ) * I‖ :=
        mul_pos (norm_pos_iff.mpr (hne1 t)) (norm_pos_iff.mpr (hne2 t))
      rw [hfac, norm_div, norm_mul, div_le_iff₀ hden_pos]
      have h1 : 4 * ‖((c₂ - c₁ : ℝ) : ℂ) + (y₀ : ℂ) * I‖ * (1 + t ^ 2)⁻¹ * ((1 + t ^ 2) / 4) =
          ‖((c₂ - c₁ : ℝ) : ℂ) + (y₀ : ℂ) * I‖ := by
        field_simp [show (1 + t ^ 2 : ℝ) ≠ 0 by positivity]
      calc ‖((c₂ - c₁ : ℝ) : ℂ) + (y₀ : ℂ) * I‖
          = _ := h1.symm
        _ ≤ _ := by gcongr
    rw [← integrableOn_univ]
    refine (((hc1.sub hc2).integrableOn_Icc (a := -R) (b := R)).union htail).mono_set fun t _ ↦ ?_
    exact (le_or_gt R |t|).elim Or.inr (fun h ↦ Or.inl (abs_le.mp h.le))
  refine ⟨hint, tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id) ?_⟩
  refine ((tendsto_intervalIntegral_inv_vertical c₁ y₀ hc₁).sub
    (tendsto_intervalIntegral_inv_vertical c₂ 0 hc₂)).congr fun T ↦ ?_
  simp only [sub_zero]
  exact (intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _)).symm

private def cauchyDslope (Φ : ℂ → ℂ) (z w₀ : ℂ) : ℂ → ℂ :=
  dslope (fun s ↦ Φ s - Φ z * ((z - w₀) / (s - w₀))) z

private lemma differentiableOn_cauchyDslope {Φ : ℂ → ℂ} {U : Set ℂ} {z w₀ : ℂ}
    (hU : IsOpen U) (hzU : z ∈ U) (hw₀ : ∀ s ∈ U, s ≠ w₀) (hΦ : DifferentiableOn ℂ Φ U) :
    DifferentiableOn ℂ (cauchyDslope Φ z w₀) U :=
  (Complex.differentiableOn_dslope (hU.mem_nhds hzU)).mpr <|
    hΦ.sub ((differentiableOn_const _).mul ((differentiableOn_const _).div
      (differentiableOn_id.sub (differentiableOn_const _))
      fun s hs ↦ sub_ne_zero.mpr (hw₀ s hs)))

private lemma cauchyDslope_eq {Φ : ℂ → ℂ} {z w₀ s : ℂ} (hzw : z ≠ w₀) (hsz : s ≠ z)
    (hsw : s ≠ w₀) :
    cauchyDslope Φ z w₀ s = Φ s / (s - z) - Φ z * ((s - z)⁻¹ - (s - w₀)⁻¹) := by
  have hsz' : s - z ≠ 0 := sub_ne_zero.mpr hsz
  have hsw' : s - w₀ ≠ 0 := sub_ne_zero.mpr hsw
  dsimp only [cauchyDslope]
  rw [dslope_of_ne _ hsz, slope_def_field, div_self (sub_ne_zero.mpr hzw), mul_one, sub_self,
    sub_zero, inv_sub_inv hsz' hsw', show (s - w₀) - (s - z) = z - w₀ by ring]
  field_simp [hsz', hsw']

private lemma integral_sub_inv_vertical_realShift (σ c : ℝ) (z : ℂ) (hσz : σ ≠ z.re)
    (hσc : σ < c) :
    Integrable (fun t : ℝ ↦
        (((σ : ℂ) + (t : ℂ) * I) - z)⁻¹ - (((σ : ℂ) + (t : ℂ) * I) - (c : ℂ))⁻¹) ∧
    ∫ t : ℝ, ((((σ : ℂ) + (t : ℂ) * I) - z)⁻¹ - (((σ : ℂ) + (t : ℂ) * I) - (c : ℂ))⁻¹) =
      (if 0 < σ - z.re then (Real.pi : ℂ) else -(Real.pi : ℂ)) + (Real.pi : ℂ) := by
  have h := integral_sub_inv_vertical (σ - z.re) (σ - c) (sub_ne_zero.mpr hσz) (by linarith) z.im
  have hrew (t : ℝ) : (((σ : ℂ) + (t : ℂ) * I) - z)⁻¹ - (((σ : ℂ) + (t : ℂ) * I) - (c : ℂ))⁻¹ =
      (((σ - z.re : ℝ) : ℂ) + ((t - z.im : ℝ) : ℂ) * I)⁻¹ -
        (((σ - c : ℝ) : ℂ) + (t : ℂ) * I)⁻¹ := by
    congr 2 <;> apply Complex.ext <;> simp
  simp_rw [hrew]
  exact ⟨h.1, by rw [h.2, ite_eq_right (show ¬(0 < σ - c) by linarith), sub_neg_eq_add]⟩

/-! ### 2. Left Half-Plane Vertical Vanishing -/

/-- A function holomorphic on `{s | Re s < b}` with inverse-square decay on `{s | Re s ≤ a}`
(`a < b`) is integrable along the vertical line `Re s = a`. -/
theorem integrable_vertical_of_leftHalfPlane_decay {Φ : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hΦ : DifferentiableOn ℂ Φ {s : ℂ | s.re < b})
    (hdec : ∃ C > (0 : ℝ), ∀ s : ℂ, s.re ≤ a → ‖Φ s‖ ≤ C / (1 + ‖s‖ ^ 2)) :
    Integrable (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨C, hC, hΦ_dec⟩ := hdec
  have hcont : Continuous fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * I) :=
    hΦ.continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t ↦ by
        change ((a : ℂ) + (t : ℂ) * I).re < b; simpa using hab
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  have ht_le : 1 + t ^ 2 ≤ 1 + ‖(a : ℂ) + (t : ℂ) * I‖ ^ 2 := by
    have h1 : |t| ≤ ‖(a : ℂ) + (t : ℂ) * I‖ := by
      simpa using Complex.abs_im_le_norm ((a : ℂ) + (t : ℂ) * I)
    rw [← sq_abs t]; nlinarith [abs_nonneg t, norm_nonneg ((a : ℂ) + (t : ℂ) * I)]
  exact (hΦ_dec _ (by simp)).trans <|
    (div_le_div_of_nonneg_left hC.le (by positivity) ht_le).trans_eq (div_eq_mul_inv _ _)

/-- **Left half-plane vertical vanishing**: if `Φ` is holomorphic on `{s | Re s < b}` and satisfies
`‖Φ s‖ ≤ C / (1 + ‖s‖ ^ 2)` on `{s | Re s ≤ a}` (`a < b`), then `∫ t, Φ (a + it) = 0`. -/
theorem verticalIntegral_eq_zero_of_leftHalfPlane_decay {Φ : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hΦ : DifferentiableOn ℂ Φ {s : ℂ | s.re < b})
    (hdec : ∃ C > (0 : ℝ), ∀ s : ℂ, s.re ≤ a → ‖Φ s‖ ≤ C / (1 + ‖s‖ ^ 2)) :
    ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * I) = 0 := by
  have hint := integrable_vertical_of_leftHalfPlane_decay hab hΦ hdec
  obtain ⟨C, hC, hΦ_dec⟩ := hdec
  have hbound_zero : Tendsto (fun R : ℝ ↦ 2 * R * (C / (1 + R ^ 2))) atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := 2 * C).div_atTop
      ((tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_id).add_atTop tendsto_id)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hRne : R ≠ 0 := hR.ne'
    have hden : 1 + R ^ 2 ≠ 0 := by positivity
    simp only [id_eq]
    field_simp [hRne, hden]
  have hhoriz (sgn : ℝ) (hsgn : |sgn| = 1) :
      Tendsto (fun R : ℝ ↦ ∫ x in (-R)..a, Φ ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound_zero
    filter_upwards [eventually_ge_atTop (max (|a| + 1) 1)] with R hR
    have hRa : |a| + 1 ≤ R := (le_max_left _ _).trans hR
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hR)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C / (1 + R ^ 2))
      fun x hx ↦ ?_).trans ?_
    · rw [uIoc_of_le (by linarith [neg_abs_le a])] at hx
      set s : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I
      have hsim : R ≤ ‖s‖ := by
        simpa [s, abs_mul, hsgn, abs_of_pos hRpos] using Complex.abs_im_le_norm s
      exact (hΦ_dec s (by simpa [s] using hx.2)).trans
        (div_le_div_of_nonneg_left hC.le (by positivity) (by nlinarith [norm_nonneg s]))
    · rw [sub_neg_eq_add, abs_of_pos (by linarith [neg_abs_le a]), mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self a]) (by positivity)
  have hleft : Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, Φ (((-R : ℝ) : ℂ) + (t : ℂ) * I))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound_zero
    filter_upwards [eventually_ge_atTop (max (|a| + 1) 1)] with R hR
    have hRa : |a| + 1 ≤ R := (le_max_left _ _).trans hR
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hR)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C / (1 + R ^ 2))
      fun t _ ↦ ?_).trans ?_
    · set s : ℂ := ((-R : ℝ) : ℂ) + (t : ℂ) * I
      have hsn : R ≤ ‖s‖ := by simpa [s, abs_of_pos hRpos] using Complex.abs_re_le_norm s
      exact (hΦ_dec s (by simp [s]; linarith [neg_abs_le a])).trans
        (div_le_div_of_nonneg_left hC.le (by positivity) (by nlinarith [norm_nonneg s]))
    · rw [sub_neg_eq_add, show R + R = 2 * R by ring, abs_of_pos (by positivity), mul_comm]
  refine tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id) ?_
  have hcomb :=
    (((hhoriz 1 (by norm_num)).sub (hhoriz (-1) (by norm_num))).const_mul (-I)).add hleft
  simp only [sub_self, mul_zero, add_zero] at hcomb
  refine hcomb.congr' (eventually_ge_atTop (max (|a| + 1) 1) |>.mono fun R hR ↦ ?_)
  have hle : -R ≤ a := by linarith [neg_abs_le a, le_max_left (|a| + 1) 1]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ ⟨-R, -R⟩ ⟨a, R⟩
    (hΦ.mono fun s hs ↦ by
      change s.re < b; have h1 := hs.1; rw [uIcc_of_le hle] at h1; linarith [h1.2])
  simp only [smul_eq_mul, one_mul, neg_one_mul, id_eq] at hrect ⊢
  have hsub : I * ((∫ t in (-R)..R, Φ ((a : ℂ) + (t : ℂ) * I)) -
      ∫ t in (-R)..R, Φ (((-R : ℝ) : ℂ) + (t : ℂ) * I)) =
      (∫ x in (-R)..a, Φ ((x : ℂ) + (R : ℂ) * I)) -
      ∫ x in (-R)..a, Φ ((x : ℂ) + ((-R : ℝ) : ℂ) * I) := by linear_combination hrect
  rw [← hsub, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, sub_add_cancel]

/-! ### 3. Vertical-Line Cauchy Integral Formulas -/

/-- Integrability of `t ↦ Φ (a + it) / (a + it - z) ^ (N + 1)` along `Re s = a` for `Re z < a`
under left half-plane inverse-square decay. -/
theorem integrable_verticalCauchy_pow_of_leftHalfPlane_decay {Φ : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hΦ : DifferentiableOn ℂ Φ {s : ℂ | s.re < b})
    (hdec : ∃ C > (0 : ℝ), ∀ s : ℂ, s.re ≤ a → ‖Φ s‖ ≤ C / (1 + ‖s‖ ^ 2))
    (N : ℕ) {z : ℂ} (hz : z.re < a) :
    Integrable (fun t : ℝ ↦
      Φ ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - z) ^ (N + 1)) := by
  obtain ⟨C, hC, hΦ_dec⟩ := hdec
  have hd_pos : 0 < a - z.re := sub_pos.mpr hz
  have hne (t : ℝ) : ((a : ℂ) + (t : ℂ) * I) - z ≠ 0 :=
    fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  have hcont : Continuous fun t : ℝ ↦
      Φ ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - z) ^ (N + 1) :=
    (hΦ.continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t ↦ by
        change ((a : ℂ) + (t : ℂ) * I).re < b; simpa using hab).div
      (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const).pow (N + 1)) fun t ↦ pow_ne_zero _ (hne t)
  refine (integrable_inv_one_add_sq.const_mul (C / (a - z.re) ^ (N + 1))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  set s : ℂ := (a : ℂ) + (t : ℂ) * I
  have ht_le : 1 + t ^ 2 ≤ 1 + ‖s‖ ^ 2 := by
    have h1 : |t| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
    rw [← sq_abs t]; nlinarith [abs_nonneg t, norm_nonneg s]
  have hdist : a - z.re ≤ ‖s - z‖ := by
    have h1 : |(s - z).re| ≤ ‖s - z‖ := Complex.abs_re_le_norm (s - z)
    rwa [show (s - z).re = a - z.re by simp [s], abs_of_pos hd_pos] at h1
  rw [norm_div, norm_pow]
  calc ‖Φ s‖ / ‖s - z‖ ^ (N + 1)
      ≤ (C / (1 + ‖s‖ ^ 2)) / (a - z.re) ^ (N + 1) :=
        div_le_div₀ (by positivity) (hΦ_dec s (by simp [s])) (pow_pos hd_pos _)
          (pow_le_pow_left₀ hd_pos.le hdist (N + 1))
    _ ≤ (C / (1 + t ^ 2)) / (a - z.re) ^ (N + 1) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hC.le (by positivity) ht_le)
          (by positivity)
    _ = C / (a - z.re) ^ (N + 1) * (1 + t ^ 2)⁻¹ := by ring

/-- Integrability of `t ↦ Φ (a + it) / (a + it - z)` along `Re s = a` for `Re z < a` under left
half-plane inverse-square decay. -/
theorem integrable_verticalCauchy_of_leftHalfPlane_decay {Φ : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hΦ : DifferentiableOn ℂ Φ {s : ℂ | s.re < b})
    (hdec : ∃ C > (0 : ℝ), ∀ s : ℂ, s.re ≤ a → ‖Φ s‖ ≤ C / (1 + ‖s‖ ^ 2))
    {z : ℂ} (hz : z.re < a) :
    Integrable (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - z)) := by
  simpa only [zero_add, pow_one] using
    integrable_verticalCauchy_pow_of_leftHalfPlane_decay hab hΦ hdec 0 hz

/-- **Vertical-line Cauchy integral formula**: if `Φ` is holomorphic on `{s | Re s < b}` with
inverse-square decay on `{s | Re s ≤ a}` (`a < b`), then for every `z` with `Re z < a`,
`(2π)⁻¹ ∫ Φ (a + it) / (a + it - z) dt = Φ z`. -/
theorem verticalCauchyIntegral_eq_apply {Φ : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hΦ : DifferentiableOn ℂ Φ {s : ℂ | s.re < b})
    (hdec : ∃ C > (0 : ℝ), ∀ s : ℂ, s.re ≤ a → ‖Φ s‖ ≤ C / (1 + ‖s‖ ^ 2))
    {z : ℂ} (hz : z.re < a) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - z) = Φ z := by
  obtain ⟨C, hC, hΦ_dec⟩ := hdec
  let w₀ : ℂ := ((b + 1 : ℝ) : ℂ)
  have hzw : z ≠ w₀ := fun h ↦ by have := congrArg Complex.re h; simp [w₀] at this; linarith
  have hH_diff : DifferentiableOn ℂ (cauchyDslope Φ z w₀) {s : ℂ | s.re < b} :=
    differentiableOn_cauchyDslope (isOpen_lt Complex.continuous_re continuous_const)
      (show z.re < b by linarith)
      (fun s hs h ↦ by
        have := congrArg Complex.re h; simp [w₀] at this; change s.re < b at hs; linarith) hΦ
  have hH_dec : ∃ C' > (0 : ℝ), ∀ s : ℂ, s.re ≤ a →
      ‖cauchyDslope Φ z w₀ s‖ ≤ C' / (1 + ‖s‖ ^ 2) := by
    set R₀ : ℝ := 2 * max ‖z‖ ‖w₀‖ + 2
    let K : Set ℂ := {s : ℂ | s.re ≤ a} ∩ Metric.closedBall (0 : ℂ) R₀
    have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) R₀).inter_left
      (isClosed_le Complex.continuous_re continuous_const)
    obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn
      (f := fun s : ℂ ↦ ‖cauchyDslope Φ z w₀ s‖ * (1 + ‖s‖ ^ 2)) <|
      ((hH_diff.continuousOn.mono fun s hs ↦ show s.re < b by
        have h1 : s.re ≤ a := hs.1; linarith).norm).mul
      ((continuousOn_const (c := (1 : ℝ))).add (continuous_norm.continuousOn.pow 2))
    set C' : ℝ := max M₁ 0 + C + 8 * ‖Φ z‖ * ‖z - w₀‖ + 1
    refine ⟨C', by positivity, fun s hs ↦ ?_⟩
    by_cases hmem : s ∈ Metric.closedBall (0 : ℂ) R₀
    · have hbd : ‖cauchyDslope Φ z w₀ s‖ * (1 + ‖s‖ ^ 2) ≤ M₁ := by
        have := hM₁ s ⟨hs, hmem⟩
        rwa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))] at this
      rw [le_div_iff₀ (by positivity)]
      have hMC : M₁ ≤ C' := by
        have hnn : 0 ≤ ‖Φ z‖ * ‖z - w₀‖ := mul_nonneg (norm_nonneg (Φ z)) (norm_nonneg (z - w₀))
        have hM1 : M₁ ≤ max M₁ 0 := le_max_left M₁ 0
        change M₁ ≤ max M₁ 0 + C + 8 * ‖Φ z‖ * ‖z - w₀‖ + 1
        linarith
      exact hbd.trans hMC
    · have hbig : R₀ ≤ ‖s‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hmem; exact hmem.le
      have hs2 : 2 ≤ ‖s‖ := by
        dsimp only [R₀] at hbig; linarith [le_max_left ‖z‖ ‖w₀‖, norm_nonneg z]
      have hz_h : ‖s‖ / 2 ≤ ‖s - z‖ := by
        have : ‖z‖ ≤ ‖s‖ / 2 := by dsimp only [R₀] at hbig; linarith [le_max_left ‖z‖ ‖w₀‖]
        linarith [norm_sub_norm_le s z]
      have hw_h : ‖s‖ / 2 ≤ ‖s - w₀‖ := by
        have : ‖w₀‖ ≤ ‖s‖ / 2 := by dsimp only [R₀] at hbig; linarith [le_max_right ‖z‖ ‖w₀‖]
        linarith [norm_sub_norm_le s w₀]
      have hsz1 : 1 ≤ ‖s - z‖ := by linarith
      have hsw1 : 1 ≤ ‖s - w₀‖ := by linarith
      have hsz : s ≠ z := fun h ↦ by rw [h, sub_self, norm_zero] at hsz1; linarith
      have hsw : s ≠ w₀ := fun h ↦ by rw [h, sub_self, norm_zero] at hsw1; linarith
      rw [cauchyDslope_eq hzw hsz hsw,
        inv_sub_inv (sub_ne_zero.mpr hsz) (sub_ne_zero.mpr hsw),
        show (s - w₀) - (s - z) = z - w₀ by ring]
      have ht1 : ‖Φ s / (s - z)‖ ≤ C / (1 + ‖s‖ ^ 2) := by
        rw [norm_div]
        exact (div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hsz1).trans
          (by rw [div_one]; exact hΦ_dec s hs)
      have ht2 : ‖Φ z * ((z - w₀) / ((s - z) * (s - w₀)))‖ ≤
          (8 * ‖Φ z‖ * ‖z - w₀‖) / (1 + ‖s‖ ^ 2) := by
        rw [norm_mul, norm_div, norm_mul]
        have hden : (1 + ‖s‖ ^ 2) / 8 ≤ ‖s - z‖ * ‖s - w₀‖ := by
          have := mul_le_mul hz_h hw_h (by positivity) (norm_nonneg _); nlinarith
        have h1 : ‖z - w₀‖ / (‖s - z‖ * ‖s - w₀‖) ≤ (8 * ‖z - w₀‖) / (1 + ‖s‖ ^ 2) := by
          rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by positivity)]
          nlinarith [norm_nonneg (z - w₀)]
        exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring)
      calc ‖Φ s / (s - z) - Φ z * ((z - w₀) / ((s - z) * (s - w₀)))‖
          ≤ (C + 8 * ‖Φ z‖ * ‖z - w₀‖) / (1 + ‖s‖ ^ 2) := by
            rw [add_div]; exact (norm_sub_le _ _).trans (add_le_add ht1 ht2)
        _ ≤ C' / (1 + ‖s‖ ^ 2) := div_le_div_of_nonneg_right
            (by dsimp only [C']; linarith [le_max_right M₁ 0]) (by positivity)
  have hH_int := integrable_vertical_of_leftHalfPlane_decay hab hH_diff hH_dec
  have hH_zero := verticalIntegral_eq_zero_of_leftHalfPlane_decay hab hH_diff hH_dec
  have hker := integral_sub_inv_vertical_realShift a (b + 1) z hz.ne' (by linarith)
  have hsplit : ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - z) =
      (∫ t : ℝ, cauchyDslope Φ z w₀ ((a : ℂ) + (t : ℂ) * I)) +
        Φ z * ∫ t : ℝ, ((((a : ℂ) + (t : ℂ) * I) - z)⁻¹ - (((a : ℂ) + (t : ℂ) * I) - w₀)⁻¹) := by
    rw [← integral_const_mul, ← integral_add hH_int (hker.1.const_mul (Φ z))]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hsz : (a : ℂ) + (t : ℂ) * I ≠ z :=
      fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    have hsw : (a : ℂ) + (t : ℂ) * I ≠ w₀ :=
      fun h ↦ by have := congrArg Complex.re h; simp [w₀] at this; linarith
    rw [cauchyDslope_eq hzw hsz hsw]; ring
  rw [hsplit, hH_zero, zero_add, hker.2, ite_eq_left (by linarith)]
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  push_cast; field_simp [h2pi]; ring

/-- **Higher-order vertical-line Cauchy integral formula**: if `Φ` is holomorphic on
`{s | Re s < b}` with inverse-square decay on `{s | Re s ≤ a}` (`a < b`), then for every `N : ℕ`
and every `z` with `Re z < a`,
`(2π)⁻¹ ∫ Φ (a + it) / (a + it - z) ^ (N + 1) dt = iteratedDeriv N Φ z / N!`. -/
theorem verticalCauchyIntegral_pow_eq_iteratedDeriv {Φ : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hΦ : DifferentiableOn ℂ Φ {s : ℂ | s.re < b})
    (hdec : ∃ C > (0 : ℝ), ∀ s : ℂ, s.re ≤ a → ‖Φ s‖ ≤ C / (1 + ‖s‖ ^ 2))
    (N : ℕ) {z : ℂ} (hz : z.re < a) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - z) ^ (N + 1) =
        iteratedDeriv N Φ z / (N.factorial : ℂ) := by
  induction N generalizing z with
  | zero => simpa [iteratedDeriv_zero] using verticalCauchyIntegral_eq_apply hab hΦ hdec hz
  | succ n ih =>
    obtain ⟨C, hC, hΦ_dec⟩ := hdec
    set δ : ℝ := (a - z.re) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    let F : ℂ → ℝ → ℂ := fun w t ↦
      Φ ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - w) ^ (n + 1)
    let F' : ℂ → ℝ → ℂ := fun w t ↦
      ((n + 1 : ℕ) : ℂ) * Φ ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - w) ^ (n + 2)
    have hball_re (w : ℂ) (hw : w ∈ Metric.ball z δ) : w.re < a ∧ δ ≤ a - w.re := by
      have h1 : (w - z).re ≤ ‖w - z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      have h2 : ‖w - z‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      have h3 : w.re - z.re < δ := by simpa using lt_of_le_of_lt h1 h2
      dsimp only [δ] at h3 ⊢; constructor <;> linarith
    have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) volume :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds z hδ) fun w hw ↦
        (integrable_verticalCauchy_pow_of_leftHalfPlane_decay hab hΦ ⟨C, hC, hΦ_dec⟩ n
          (hball_re w hw).1).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' z) volume := by
      have h1 := (integrable_verticalCauchy_pow_of_leftHalfPlane_decay hab hΦ ⟨C, hC, hΦ_dec⟩
        (n + 1) hz).const_mul ((n + 1 : ℕ) : ℂ)
      exact (show F' z = fun t : ℝ ↦ ((n + 1 : ℕ) : ℂ) *
        (Φ ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - z) ^ (n + 2)) by
          ext t; dsimp only [F']; ring) ▸ h1.aestronglyMeasurable
    have h_bound : ∀ᵐ t ∂volume, ∀ w ∈ Metric.ball z δ,
        ‖F' w t‖ ≤ ((n + 1 : ℝ) * C / δ ^ (n + 2)) * (1 + t ^ 2)⁻¹ := by
      refine Eventually.of_forall fun t w hw ↦ ?_
      set s : ℂ := (a : ℂ) + (t : ℂ) * I
      have ht_le : 1 + t ^ 2 ≤ 1 + ‖s‖ ^ 2 := by
        have h1 : |t| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
        rw [← sq_abs t]; nlinarith [abs_nonneg t, norm_nonneg s]
      have hdist : δ ≤ ‖s - w‖ := by
        have h1 : |(s - w).re| ≤ ‖s - w‖ := Complex.abs_re_le_norm _
        rw [show (s - w).re = a - w.re by simp [s],
          abs_of_pos (sub_pos.mpr (hball_re w hw).1)] at h1
        exact (hball_re w hw).2.trans h1
      dsimp only [F']; rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
      calc ((n + 1 : ℕ) : ℝ) * ‖Φ s‖ / ‖s - w‖ ^ (n + 2)
          ≤ ((n + 1 : ℝ) * (C / (1 + ‖s‖ ^ 2))) / δ ^ (n + 2) :=
            div_le_div₀ (by positivity)
              (by
                push_cast
                exact mul_le_mul_of_nonneg_left (hΦ_dec s (by simp [s])) (by positivity))
              (pow_pos hδ _) (pow_le_pow_left₀ hδ.le hdist (n + 2))
        _ ≤ ((n + 1 : ℝ) * (C / (1 + t ^ 2))) / δ ^ (n + 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left hC.le (by positivity) ht_le) (by positivity))
              (by positivity)
        _ = (n + 1 : ℝ) * C / δ ^ (n + 2) * (1 + t ^ 2)⁻¹ := by ring
    have h_diff : ∀ᵐ t ∂volume, ∀ w ∈ Metric.ball z δ, HasDerivAt (F · t) (F' w t) w := by
      refine Eventually.of_forall fun t w hw ↦ ?_
      set s : ℂ := (a : ℂ) + (t : ℂ) * I
      have hne : s - w ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp [s] at this; linarith [(hball_re w hw).1]
      refine ((hasDerivAt_const w (Φ s)).div
        (((hasDerivAt_id w).const_sub s).pow (n + 1)) (pow_ne_zero _ hne)).congr_deriv ?_
      change (0 * (s - w) ^ (n + 1) - Φ s * (((n + 1 : ℕ) : ℂ) * (s - w) ^ n * -1)) /
          ((s - w) ^ (n + 1)) ^ 2 = ((n + 1 : ℕ) : ℂ) * Φ s / (s - w) ^ (n + 2)
      have hpow_eq : ((s - w) ^ (n + 1)) ^ 2 = (s - w) ^ n * (s - w) ^ (n + 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hpow_eq, div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ hne))
        (pow_ne_zero _ hne)]; ring
    have hderiv_scaled := ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z hδ) hF_meas
      (integrable_verticalCauchy_pow_of_leftHalfPlane_decay hab hΦ ⟨C, hC, hΦ_dec⟩ n hz)
      hF'_meas h_bound (integrable_inv_one_add_sq.const_mul _) h_diff).2).const_mul
      ((2 * Real.pi : ℝ) : ℂ)⁻¹
    have heq_nhds : (fun w : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F w t) =ᶠ[𝓝 z]
        (fun w : ℂ ↦ iteratedDeriv n Φ w / (n.factorial : ℂ)) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds z hδ) fun w hw ↦ ih (hball_re w hw).1
    have hmain : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (((n + 1 : ℕ) : ℂ) *
        ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - z) ^ (n + 2)) =
        iteratedDeriv (n + 1) Φ z / (n.factorial : ℂ) := by
      have hpull : ∫ t : ℝ, F' z t = ((n + 1 : ℕ) : ℂ) *
          ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - z) ^ (n + 2) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only [F']; ring)
      rw [← hpull, iteratedDeriv_succ, ← deriv_div_const,
        (hderiv_scaled.congr_of_eventuallyEq heq_nhds.symm).deriv]
    have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Nat.factorial_succ, Nat.cast_mul]
    apply mul_left_cancel₀ hn1_ne
    calc ((n + 1 : ℕ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - z) ^ (n + 2))
        = iteratedDeriv (n + 1) Φ z / (n.factorial : ℂ) := by
          rw [← hmain]; ring
      _ = ((n + 1 : ℕ) : ℂ) *
            (iteratedDeriv (n + 1) Φ z / (((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ))) := by
          field_simp [hn1_ne, hfac_ne]

/-! ### 4. Symmetric Right Half-Plane Formulas -/

private lemma neg_leftHalfPlane_data {Φ : ℂ → ℂ} {a b : ℝ}
    (hΦ : DifferentiableOn ℂ Φ {s : ℂ | b < s.re})
    (hdec : ∃ C > (0 : ℝ), ∀ s : ℂ, a ≤ s.re → ‖Φ s‖ ≤ C / (1 + ‖s‖ ^ 2)) :
    DifferentiableOn ℂ (fun s ↦ Φ (-s)) {s : ℂ | s.re < -b} ∧
    ∃ C > (0 : ℝ), ∀ s : ℂ, s.re ≤ -a → ‖Φ (-s)‖ ≤ C / (1 + ‖s‖ ^ 2) := by
  refine ⟨hΦ.comp (differentiableOn_neg _) fun s hs ↦ by
    change b < (-s).re; simp only [neg_re]; exact lt_neg.mp hs, ?_⟩
  obtain ⟨C, hC, h⟩ := hdec
  exact ⟨C, hC, fun s hs ↦ by simpa [norm_neg] using h (-s) (by simp only [neg_re]; linarith)⟩

/-- A function holomorphic on `{s | b < Re s}` with inverse-square decay on `{s | a ≤ Re s}`
(`b < a`) is integrable along the vertical line `Re s = a`. -/
theorem integrable_vertical_of_rightHalfPlane_decay {Φ : ℂ → ℂ} {a b : ℝ} (hba : b < a)
    (hΦ : DifferentiableOn ℂ Φ {s : ℂ | b < s.re})
    (hdec : ∃ C > (0 : ℝ), ∀ s : ℂ, a ≤ s.re → ‖Φ s‖ ≤ C / (1 + ‖s‖ ^ 2)) :
    Integrable (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨hΨ, hΨ_dec⟩ := neg_leftHalfPlane_data hΦ hdec
  refine ((integrable_vertical_of_leftHalfPlane_decay (neg_lt_neg hba) hΨ hΨ_dec).comp_neg).congr
    (Eventually.of_forall fun t ↦ by
      dsimp only [Function.comp_def]; congr 1; apply Complex.ext <;> simp)

/-- **Right half-plane vertical vanishing**: if `Φ` is holomorphic on `{s | b < Re s}` and
satisfies `‖Φ s‖ ≤ C / (1 + ‖s‖ ^ 2)` on `{s | a ≤ Re s}` (`b < a`), then
`∫ t, Φ (a + it) = 0`. -/
theorem verticalIntegral_eq_zero_of_rightHalfPlane_decay {Φ : ℂ → ℂ} {a b : ℝ} (hba : b < a)
    (hΦ : DifferentiableOn ℂ Φ {s : ℂ | b < s.re})
    (hdec : ∃ C > (0 : ℝ), ∀ s : ℂ, a ≤ s.re → ‖Φ s‖ ≤ C / (1 + ‖s‖ ^ 2)) :
    ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * I) = 0 := by
  obtain ⟨hΨ, hΨ_dec⟩ := neg_leftHalfPlane_data hΦ hdec
  rw [← integral_neg_eq_self (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * I))]
  convert verticalIntegral_eq_zero_of_leftHalfPlane_decay (neg_lt_neg hba) hΨ hΨ_dec using 2
  ext t; congr 1; apply Complex.ext <;> simp

/-- Integrability of `t ↦ Φ (a + it) / (a + it - z)` along `Re s = a` for `a < Re z` under right
half-plane inverse-square decay. -/
theorem integrable_verticalCauchy_of_rightHalfPlane_decay {Φ : ℂ → ℂ} {a b : ℝ} (hba : b < a)
    (hΦ : DifferentiableOn ℂ Φ {s : ℂ | b < s.re})
    (hdec : ∃ C > (0 : ℝ), ∀ s : ℂ, a ≤ s.re → ‖Φ s‖ ≤ C / (1 + ‖s‖ ^ 2))
    {z : ℂ} (hz : a < z.re) :
    Integrable (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - z)) := by
  obtain ⟨hΨ, hΨ_dec⟩ := neg_leftHalfPlane_data hΦ hdec
  refine ((integrable_verticalCauchy_of_leftHalfPlane_decay (neg_lt_neg hba) hΨ hΨ_dec
    (z := -z) (by simp only [neg_re, neg_lt_neg_iff]; exact hz)).comp_neg.neg).congr
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_def, Pi.neg_apply]
  rw [show -(((-a : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) = (a : ℂ) + (t : ℂ) * I by
        apply Complex.ext <;> simp,
    show (((-a : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) - (-z) = -(((a : ℂ) + (t : ℂ) * I) - z) by
        apply Complex.ext <;> simp [sub_eq_add_neg, add_comm],
    div_neg, neg_neg]

/-- **Right half-plane vertical-line Cauchy integral formula**: if `Φ` is holomorphic on
`{s | b < Re s}` with inverse-square decay on `{s | a ≤ Re s}` (`b < a`), then for every `z` with
`a < Re z`, `(2π)⁻¹ ∫ Φ (a + it) / (a + it - z) dt = -Φ z`. -/
theorem verticalCauchyIntegral_eq_neg_apply_of_rightHalfPlane_decay {Φ : ℂ → ℂ} {a b : ℝ}
    (hba : b < a) (hΦ : DifferentiableOn ℂ Φ {s : ℂ | b < s.re})
    (hdec : ∃ C > (0 : ℝ), ∀ s : ℂ, a ≤ s.re → ‖Φ s‖ ≤ C / (1 + ‖s‖ ^ 2))
    {z : ℂ} (hz : a < z.re) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - z) = -Φ z := by
  obtain ⟨hΨ, hΨ_dec⟩ := neg_leftHalfPlane_data hΦ hdec
  have hval := verticalCauchyIntegral_eq_apply (neg_lt_neg hba) hΨ hΨ_dec
    (z := -z) (by simp only [neg_re, neg_lt_neg_iff]; exact hz)
  simp only [neg_neg] at hval
  have hint_eq : ∫ t : ℝ, Φ (-(((-a : ℝ) : ℂ) + (t : ℂ) * I)) /
      ((((-a : ℝ) : ℂ) + (t : ℂ) * I) - (-z)) =
      -∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - z) := by
    rw [← integral_neg, ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [show -(((-a : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) = (a : ℂ) + (t : ℂ) * I by
          apply Complex.ext <;> simp,
      show (((-a : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) - (-z) = -(((a : ℂ) + (t : ℂ) * I) - z) by
          apply Complex.ext <;> simp [sub_eq_add_neg, add_comm],
      div_neg]
  rw [hint_eq, mul_neg] at hval
  exact neg_eq_iff_eq_neg.mp hval

/-! ### 5. Vertical-Strip Cauchy Contour Difference -/

/-- Integrability of `t ↦ Φ (σ + it) / (σ + it - z)` along a vertical line `Re s = σ` inside a
strip with inverse-square decay when `σ ≠ Re z`. -/
theorem integrable_verticalCauchy_of_strip_decay {Φ : ℂ → ℂ} {a₁' a₁ a₂ a₂' σ : ℝ} {z : ℂ}
    (hσ_lo : a₁' < σ) (hσ_hi : σ < a₂') (hσ_mem : σ ∈ Icc a₁ a₂) (hσz : σ ≠ z.re)
    (hΦ : DifferentiableOn ℂ Φ {s : ℂ | a₁' < s.re ∧ s.re < a₂'})
    (hdec : ∃ C > (0 : ℝ), ∀ u ∈ Icc a₁ a₂, ∀ t : ℝ,
      ‖Φ ((u : ℂ) + (t : ℂ) * I)‖ ≤ C / (1 + t ^ 2)) :
    Integrable (fun t : ℝ ↦ Φ ((σ : ℂ) + (t : ℂ) * I) / (((σ : ℂ) + (t : ℂ) * I) - z)) := by
  obtain ⟨C, _, hΦ_dec⟩ := hdec
  have hne (t : ℝ) : ((σ : ℂ) + (t : ℂ) * I) - z ≠ 0 :=
    fun h ↦ hσz (by have := congrArg Complex.re h; simp at this; linarith)
  have hcont : Continuous fun t : ℝ ↦
      Φ ((σ : ℂ) + (t : ℂ) * I) / (((σ : ℂ) + (t : ℂ) * I) - z) :=
    (hΦ.continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t ↦ by
        change a₁' < ((σ : ℂ) + (t : ℂ) * I).re ∧ ((σ : ℂ) + (t : ℂ) * I).re < a₂'
        simpa using ⟨hσ_lo, hσ_hi⟩).div
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const) hne
  refine (integrable_inv_one_add_sq.const_mul (C / |σ - z.re|)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  have hdist : |σ - z.re| ≤ ‖((σ : ℂ) + (t : ℂ) * I) - z‖ := by
    simpa using Complex.abs_re_le_norm (((σ : ℂ) + (t : ℂ) * I) - z)
  rw [norm_div]
  exact (div_le_div₀ (by positivity) (hΦ_dec σ hσ_mem t)
    (abs_pos.mpr (sub_ne_zero.mpr hσz)) hdist).trans_eq (by ring)

/-- **Vertical-strip Cauchy contour difference**: if `Φ` is holomorphic on `{s | a₁' < Re s < a₂'}`
with `a₁' < a₁ < Re z < a₂ < a₂'` and uniform inverse-square decay on `[a₁, a₂] × ℝ`, then the
difference of the normalized vertical Cauchy integrals along `Re s = a₂` and `Re s = a₁` equals
`Φ z`. -/
theorem verticalCauchyIntegral_strip_sub_eq_apply {Φ : ℂ → ℂ} {a₁' a₁ a₂ a₂' : ℝ} {z : ℂ}
    (ha₁' : a₁' < a₁) (hz₁ : a₁ < z.re) (hz₂ : z.re < a₂) (ha₂' : a₂ < a₂')
    (hΦ : DifferentiableOn ℂ Φ {s : ℂ | a₁' < s.re ∧ s.re < a₂'})
    (hdec : ∃ C > (0 : ℝ), ∀ σ ∈ Icc a₁ a₂, ∀ t : ℝ,
      ‖Φ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C / (1 + t ^ 2)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ, Φ ((a₂ : ℂ) + (t : ℂ) * I) / (((a₂ : ℂ) + (t : ℂ) * I) - z)) -
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ, Φ ((a₁ : ℂ) + (t : ℂ) * I) / (((a₁ : ℂ) + (t : ℂ) * I) - z)) = Φ z := by
  obtain ⟨C, hC, hΦ_dec⟩ := hdec
  let w₀ : ℂ := ((a₂' + 1 : ℝ) : ℂ)
  have hzw : z ≠ w₀ := fun h ↦ by have := congrArg Complex.re h; simp [w₀] at this; linarith
  have hH_diff : DifferentiableOn ℂ (cauchyDslope Φ z w₀) {s : ℂ | a₁' < s.re ∧ s.re < a₂'} :=
    differentiableOn_cauchyDslope
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)) ⟨by linarith, by linarith⟩
      (fun s hs h ↦ by have := congrArg Complex.re h; simp [w₀] at this; linarith [hs.2]) hΦ
  have hker2 := integral_sub_inv_vertical_realShift a₂ (a₂' + 1) z hz₂.ne' (by linarith)
  have hker1 := integral_sub_inv_vertical_realShift a₁ (a₂' + 1) z hz₁.ne (by linarith)
  have hH_int (σ : ℝ) (hσ_lo : a₁' < σ) (hσ_hi : σ < a₂') (hσm : σ ∈ Icc a₁ a₂) (hσz : σ ≠ z.re)
      (hK : Integrable (fun t : ℝ ↦
        (((σ : ℂ) + (t : ℂ) * I) - z)⁻¹ - (((σ : ℂ) + (t : ℂ) * I) - w₀)⁻¹)) :
      Integrable (fun t : ℝ ↦ cauchyDslope Φ z w₀ ((σ : ℂ) + (t : ℂ) * I)) :=
    ((integrable_verticalCauchy_of_strip_decay hσ_lo hσ_hi hσm hσz hΦ ⟨C, hC, hΦ_dec⟩).sub
      (hK.const_mul (Φ z))).congr (Eventually.of_forall fun t ↦ (cauchyDslope_eq hzw
      (fun h ↦ hσz (by have := congrArg Complex.re h; simp at this; linarith))
      (fun h ↦ by have := congrArg Complex.re h; simp [w₀] at this; linarith)).symm)
  have hH2_int := hH_int a₂ (by linarith) ha₂' ⟨by linarith, le_rfl⟩ hz₂.ne' hker2.1
  have hH1_int := hH_int a₁ ha₁' (by linarith) ⟨le_rfl, by linarith⟩ hz₁.ne hker1.1
  have hH_eq_int : ∫ t : ℝ, cauchyDslope Φ z w₀ ((a₂ : ℂ) + (t : ℂ) * I) =
      ∫ t : ℝ, cauchyDslope Φ z w₀ ((a₁ : ℂ) + (t : ℂ) * I) := by
    have hhoriz (sgn : ℝ) (hsgn : |sgn| = 1) :
        Tendsto (fun T : ℝ ↦ ∫ σ in a₁..a₂, cauchyDslope Φ z w₀ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I))
          atTop (𝓝 0) := by
      have hlim_bd : Tendsto (fun T : ℝ ↦
          (a₂ - a₁) * (C / (1 + T ^ 2) + 2 * ‖Φ z‖ * ‖z - w₀‖ / T ^ 2)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds.div_atTop
          (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).add
          (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).const_mul
          (a₂ - a₁)
      refine squeeze_zero_norm' ?_ hlim_bd
      filter_upwards [eventually_ge_atTop (max (2 * (|z.im| + 1)) 2)] with T hT
      have hT1 : 2 * (|z.im| + 1) ≤ T := (le_max_left _ _).trans hT
      have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
      have habs : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_pos (by linarith)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C / (1 + T ^ 2) + 2 * ‖Φ z‖ * ‖z - w₀‖ / T ^ 2) fun σ hσ ↦ ?_).trans
        (by rw [abs_of_pos (by linarith), mul_comm])
      rw [uIoc_of_le (by linarith : a₁ ≤ a₂)] at hσ
      set s : ℂ := (σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I
      have hsz_n : T / 2 ≤ ‖s - z‖ := by
        have h1 : |sgn * T - z.im| ≤ ‖s - z‖ := by simpa [s] using Complex.abs_im_le_norm (s - z)
        linarith [abs_sub_abs_le_abs_sub (sgn * T) z.im, habs]
      have hsw_n : T ≤ ‖s - w₀‖ := by simpa [s, w₀, habs] using Complex.abs_im_le_norm (s - w₀)
      have hsz : s ≠ z := fun h ↦ by rw [h, sub_self, norm_zero] at hsz_n; linarith
      have hsw : s ≠ w₀ := fun h ↦ by rw [h, sub_self, norm_zero] at hsw_n; linarith
      rw [cauchyDslope_eq hzw hsz hsw, inv_sub_inv (sub_ne_zero.mpr hsz) (sub_ne_zero.mpr hsw),
        show (s - w₀) - (s - z) = z - w₀ by ring]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div]
        have hsq : (sgn * T) ^ 2 = T ^ 2 := by rw [← sq_abs (sgn * T), habs]
        exact (div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one (by linarith)).trans
          (by rw [div_one]; simpa [s, hsq] using hΦ_dec σ ⟨hσ.1.le, hσ.2⟩ (sgn * T))
      · rw [norm_mul, norm_div, norm_mul]
        have hden : T ^ 2 / 2 ≤ ‖s - z‖ * ‖s - w₀‖ := by
          have := mul_le_mul hsz_n hsw_n (by positivity) (norm_nonneg _); linarith
        have h1 : ‖z - w₀‖ / (‖s - z‖ * ‖s - w₀‖) ≤ 2 * ‖z - w₀‖ / T ^ 2 := by
          rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by positivity)]
          nlinarith [norm_nonneg (z - w₀)]
        exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring)
    have hcomb := ((hhoriz 1 (by norm_num)).sub (hhoriz (-1) (by norm_num))).const_mul (-I)
    simp only [sub_self, mul_zero] at hcomb
    refine sub_eq_zero.mp (tendsto_nhds_unique
      ((intervalIntegral_tendsto_integral hH2_int tendsto_neg_atTop_atBot tendsto_id).sub
        (intervalIntegral_tendsto_integral hH1_int tendsto_neg_atTop_atBot tendsto_id))
      (hcomb.congr' (Eventually.of_forall fun T ↦ ?_)))
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (cauchyDslope Φ z w₀) ⟨a₁, -T⟩ ⟨a₂, T⟩ (hH_diff.mono fun s hs ↦ by
        have h1 := hs.1; rw [uIcc_of_le (by linarith : a₁ ≤ a₂)] at h1
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    simp only [smul_eq_mul, one_mul, neg_one_mul, id_eq] at hrect ⊢
    have hsub : I * ((∫ t in (-T)..T, cauchyDslope Φ z w₀ ((a₂ : ℂ) + (t : ℂ) * I)) -
        ∫ t in (-T)..T, cauchyDslope Φ z w₀ ((a₁ : ℂ) + (t : ℂ) * I)) =
        (∫ σ in a₁..a₂, cauchyDslope Φ z w₀ ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ σ in a₁..a₂, cauchyDslope Φ z w₀ ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) := by
      linear_combination hrect
    rw [← hsub, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hsplit (σ : ℝ) (hσz : σ ≠ z.re) (hσw : σ < a₂' + 1)
      (hHσ : Integrable (fun t : ℝ ↦ cauchyDslope Φ z w₀ ((σ : ℂ) + (t : ℂ) * I)))
      (hKσ : Integrable (fun t : ℝ ↦
        (((σ : ℂ) + (t : ℂ) * I) - z)⁻¹ - (((σ : ℂ) + (t : ℂ) * I) - w₀)⁻¹)) :
      ∫ t : ℝ, Φ ((σ : ℂ) + (t : ℂ) * I) / (((σ : ℂ) + (t : ℂ) * I) - z) =
        (∫ t : ℝ, cauchyDslope Φ z w₀ ((σ : ℂ) + (t : ℂ) * I)) +
          Φ z * ∫ t : ℝ, ((((σ : ℂ) + (t : ℂ) * I) - z)⁻¹ -
            (((σ : ℂ) + (t : ℂ) * I) - w₀)⁻¹) := by
    rw [← integral_const_mul, ← integral_add hHσ (hKσ.const_mul (Φ z))]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [cauchyDslope_eq hzw
      (fun h ↦ hσz (by have := congrArg Complex.re h; simp at this; linarith))
      (fun h ↦ by have := congrArg Complex.re h; simp [w₀] at this; linarith)]; ring
  rw [hsplit a₂ hz₂.ne' (by linarith) hH2_int hker2.1,
    hsplit a₁ hz₁.ne (by linarith) hH1_int hker1.1, hH_eq_int, hker2.2, hker1.2,
    ite_eq_left (by linarith), ite_eq_right (by linarith)]
  set J : ℂ := ∫ t : ℝ, cauchyDslope Φ z w₀ ((a₁ : ℂ) + (t : ℂ) * I)
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  push_cast; field_simp [h2pi]; ring

/-! ### 6. Smooth Compactly Supported Mellin-Transform Witnesses -/

private lemma mellin_comp_log_eq_integral_exp (g : ℝ → ℂ) (s : ℂ) :
    mellin (fun x ↦ g (Real.log x)) s = ∫ u : ℝ, Complex.exp (s * (u : ℂ)) * g u := by
  rw [mellin, ← integral_comp_exp]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [Real.log_exp, Complex.real_smul, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [Complex.ofReal_exp u, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [Real.pi_pos]) (by simpa using Real.pi_nonneg), ← Complex.exp_add]
  congr 1; ring

private lemma ibp_exp_compactSupport {h : ℝ → ℂ} (hh : ContDiff ℝ 1 h)
    (hsupp : HasCompactSupport h) (s : ℂ) :
    s * ∫ u : ℝ, Complex.exp (s * (u : ℂ)) * h u =
      -∫ u : ℝ, Complex.exp (s * (u : ℂ)) * deriv h u := by
  have hcont_exp : Continuous fun u : ℝ ↦ Complex.exp (s * (u : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := h) (v := fun u : ℝ ↦ Complex.exp (s * (u : ℂ)))
    (u' := deriv h) (v' := fun u : ℝ ↦ s * Complex.exp (s * (u : ℂ)))
    (fun x _ ↦ (hh.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ s * (u : ℂ)) s x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul s
      simpa [mul_comm] using h1.cexp)
    ((hh.continuous.mul (continuous_const.mul hcont_exp)).integrable_of_hasCompactSupport
      hsupp.mul_right)
    (((hh.continuous_deriv le_rfl).mul hcont_exp).integrable_of_hasCompactSupport
      hsupp.deriv.mul_right)
    ((hh.continuous.mul hcont_exp).integrable_of_hasCompactSupport hsupp.mul_right)
  rw [← integral_const_mul]
  have h1 : (∫ u : ℝ, s * (Complex.exp (s * (u : ℂ)) * h u)) =
      ∫ u : ℝ, h u * (s * Complex.exp (s * (u : ℂ))) :=
    integral_congr_ae (Eventually.of_forall fun u ↦ by ring)
  have h2 : (∫ u : ℝ, Complex.exp (s * (u : ℂ)) * deriv h u) =
      ∫ u : ℝ, deriv h u * Complex.exp (s * (u : ℂ)) :=
    integral_congr_ae (Eventually.of_forall fun u ↦ by ring)
  rw [h1, h2, hibp]

/-- If `g : ℝ → ℂ` is `C³`, compactly supported, and vanishes on `(-∞, 0]`, then the Mellin
transform `Φ(s) = mellin (fun x ↦ g (Real.log x)) s` is entire and satisfies cubic left
half-plane decay `‖Φ s‖ ≤ C / (1 + ‖s‖ ^ 3)` on `{s | Re s ≤ a}` for every `a : ℝ`. -/
theorem leftHalfPlane_decay_of_compactSupport_mellin {g : ℝ → ℂ} (hg : ContDiff ℝ 3 g)
    (hsupp : HasCompactSupport g) (hzero : ∀ u ≤ 0, g u = 0) :
    Differentiable ℂ (mellin (fun x ↦ g (Real.log x))) ∧
    ∀ a : ℝ, ∃ C > (0 : ℝ), ∀ s : ℂ, s.re ≤ a →
      ‖mellin (fun x ↦ g (Real.log x)) s‖ ≤ C / (1 + ‖s‖ ^ 3) := by
  have hΦ_eq : mellin (fun x ↦ g (Real.log x)) =
      fun s ↦ ∫ u : ℝ, Complex.exp (s * (u : ℂ)) * g u :=
    funext fun s ↦ mellin_comp_log_eq_integral_exp g s
  obtain ⟨R, hR_sub⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R' : ℝ := max R 0
  have hsupp_bound (u : ℝ) (hu : u ∈ tsupport g) : 0 ≤ u ∧ u ≤ R' := by
    have h1 : ‖u‖ ≤ R := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hR_sub hu)
    refine ⟨?_, (le_abs_self u).trans (h1.trans (le_max_left R 0))⟩
    by_contra hlt; push Not at hlt
    have hdisj : Disjoint (Function.support g) (Iio (0 : ℝ)) :=
      Set.disjoint_left.mpr fun x hgx hx ↦ hgx (hzero x hx.le)
    exact Set.disjoint_left.mp (hdisj.closure_left isOpen_Iio) hu hlt
  have hdiff : Differentiable ℂ (mellin (fun x ↦ g (Real.log x))) := by
    rw [hΦ_eq]; intro s₀
    let F : ℂ → ℝ → ℂ := fun s u ↦ Complex.exp (s * (u : ℂ)) * g u
    let F' : ℂ → ℝ → ℂ := fun s u ↦ (u : ℂ) * Complex.exp (s * (u : ℂ)) * g u
    have hcont_F (s : ℂ) : Continuous (F s) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        hg.continuous
    have hF'_meas : AEStronglyMeasurable (F' s₀) volume :=
      ((Complex.continuous_ofReal.mul (Complex.continuous_exp.comp
        ((continuous_const (y := s₀)).mul Complex.continuous_ofReal))).mul
        hg.continuous).aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (Metric.ball_mem_nhds s₀ zero_lt_one)
      (Eventually.of_forall fun s ↦ (hcont_F s).aestronglyMeasurable)
      ((hcont_F s₀).integrable_of_hasCompactSupport hsupp.mul_left)
      hF'_meas
      (Eventually.of_forall fun u s hs ↦ ?_)
      ((hg.continuous.norm.integrable_of_hasCompactSupport hsupp.norm).const_mul
        (R' * Real.exp ((‖s₀‖ + 1) * R')))
      (Eventually.of_forall fun u s _ ↦ ((by simpa using (hasDerivAt_id s).mul_const (u : ℂ) :
        HasDerivAt (fun w : ℂ ↦ w * (u : ℂ)) (u : ℂ) s).cexp.mul_const (g u)).congr_deriv
        (by dsimp only [F']; ring))).2.differentiableAt
    dsimp only [F']
    by_cases hgu : g u = 0
    · simp [hgu]
    · obtain ⟨hu0, huR⟩ := hsupp_bound u (subset_tsupport g hgu)
      have hs_re : s.re ≤ ‖s₀‖ + 1 := by
        have := Metric.mem_ball.mp hs; rw [dist_eq_norm] at this
        exact (le_abs_self _).trans ((Complex.abs_re_le_norm s).trans
          (by linarith [norm_sub_norm_le s s₀]))
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0,
        Complex.norm_exp, show (s * (u : ℂ)).re = s.re * u by simp]
      exact mul_le_mul_of_nonneg_right (mul_le_mul huR
        (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hs_re hu0).trans
          (mul_le_mul_of_nonneg_left huR (by positivity))))
        (Real.exp_pos _).le (le_max_right R 0)) (norm_nonneg _)
  refine ⟨hdiff, fun a ↦ ?_⟩
  have hdg : ContDiff ℝ 2 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hddg : ContDiff ℝ 1 (deriv (deriv g)) := (contDiff_succ_iff_deriv.mp hdg).2.2
  have hiter3 : iteratedDeriv 3 g = deriv (deriv (deriv g)) := by
    simp [iteratedDeriv_succ, iteratedDeriv_zero]
  have hnorm_bound {k : ℝ → ℂ} (hk_cont : Continuous k) (hk_supp : HasCompactSupport k)
      (hk_sub : tsupport k ⊆ tsupport g) (s : ℂ) (hs : s.re ≤ a) :
      ‖∫ u : ℝ, Complex.exp (s * (u : ℂ)) * k u‖ ≤ Real.exp (max a 0 * R') * ∫ u : ℝ, ‖k u‖ := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hk_cont.norm.integrable_of_hasCompactSupport hk_supp.norm).const_mul _)
      (Eventually.of_forall fun u ↦ ?_))
    dsimp only
    by_cases hku : k u = 0
    · simp [hku]
    · obtain ⟨hu0, huR⟩ := hsupp_bound u (hk_sub (subset_tsupport k hku))
      rw [norm_mul, Complex.norm_exp, show (s * (u : ℂ)).re = s.re * u by simp]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right (hs.trans (le_max_left a 0)) hu0).trans
          (mul_le_mul_of_nonneg_left huR (le_max_right a 0)))) (norm_nonneg _)
  set M₀ : ℝ := Real.exp (max a 0 * R') * ∫ u : ℝ, ‖g u‖
  set M₃ : ℝ := Real.exp (max a 0 * R') * ∫ u : ℝ, ‖iteratedDeriv 3 g u‖
  have hM₀_nn : 0 ≤ M₀ := mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ norm_nonneg _)
  have hM₃_nn : 0 ≤ M₃ := mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ norm_nonneg _)
  refine ⟨M₀ + M₃ + 1, by linarith, fun s hs ↦ ?_⟩
  rw [hΦ_eq]
  have hb0 := hnorm_bound hg.continuous hsupp Subset.rfl s hs
  have hibp3 : s ^ 3 * ∫ u : ℝ, Complex.exp (s * (u : ℂ)) * g u =
      -∫ u : ℝ, Complex.exp (s * (u : ℂ)) * iteratedDeriv 3 g u := by
    have h1 := ibp_exp_compactSupport (hg.of_le (by norm_num)) hsupp s
    have h2 := ibp_exp_compactSupport (hdg.of_le (by norm_num)) hsupp.deriv s
    have h3 := ibp_exp_compactSupport hddg hsupp.deriv.deriv s
    rw [hiter3]
    calc s ^ 3 * ∫ u : ℝ, Complex.exp (s * (u : ℂ)) * g u
        = s * (s * (s * ∫ u : ℝ, Complex.exp (s * (u : ℂ)) * g u)) := by ring
      _ = -(s * (s * ∫ u : ℝ, Complex.exp (s * (u : ℂ)) * deriv g u)) := by rw [h1]; ring
      _ = s * ∫ u : ℝ, Complex.exp (s * (u : ℂ)) * deriv (deriv g) u := by rw [h2]; ring
      _ = -∫ u : ℝ, Complex.exp (s * (u : ℂ)) * deriv (deriv (deriv g)) u := h3
  have hb3 : ‖s‖ ^ 3 * ‖∫ u : ℝ, Complex.exp (s * (u : ℂ)) * g u‖ ≤ M₃ := by
    rw [← norm_pow, ← norm_mul, hibp3, norm_neg]
    exact hnorm_bound (hg.continuous_iteratedDeriv 3 le_rfl)
      (hiter3 ▸ hsupp.deriv.deriv.deriv)
      (hiter3 ▸ tsupport_deriv_subset.trans (tsupport_deriv_subset.trans tsupport_deriv_subset))
      s hs
  rw [le_div_iff₀ (by positivity)]; nlinarith

/-- Inverse-square left half-plane decay deduced from
`leftHalfPlane_decay_of_compactSupport_mellin`. -/
theorem leftHalfPlane_sq_decay_of_compactSupport_mellin {g : ℝ → ℂ} (hg : ContDiff ℝ 3 g)
    (hsupp : HasCompactSupport g) (hzero : ∀ u ≤ 0, g u = 0) (a : ℝ) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, s.re ≤ a →
      ‖mellin (fun x ↦ g (Real.log x)) s‖ ≤ C / (1 + ‖s‖ ^ 2) := by
  obtain ⟨C, hC, hdec⟩ := (leftHalfPlane_decay_of_compactSupport_mellin hg hsupp hzero).2 a
  refine ⟨2 * C, by positivity, fun s hs ↦ (hdec s hs).trans ?_⟩
  have h1 : 1 + ‖s‖ ^ 2 ≤ 2 * (1 + ‖s‖ ^ 3) := by
    have hnn : 0 ≤ ‖s‖ := norm_nonneg s; nlinarith [sq_nonneg (‖s‖ - 1)]
  rw [show C / (1 + ‖s‖ ^ 3) = (2 * C) / (2 * (1 + ‖s‖ ^ 3)) by
    field_simp [show (1 + ‖s‖ ^ 3 : ℝ) ≠ 0 by positivity]]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1

/-- Weighted vertical-line integrability of `(1 + |t|) * ‖mellin (g ∘ log) (a + it)‖` for `C³`
compactly supported `g` vanishing on `(-∞, 0]`. -/
theorem integrable_one_add_abs_mul_norm_mellin_of_compactSupport {g : ℝ → ℂ} (hg : ContDiff ℝ 3 g)
    (hsupp : HasCompactSupport g) (hzero : ∀ u ≤ 0, g u = 0) (a : ℝ) :
    Integrable
      (fun t : ℝ ↦ (1 + |t|) * ‖mellin (fun x ↦ g (Real.log x)) ((a : ℂ) + (t : ℂ) * I)‖) := by
  obtain ⟨hdiff, hdec_all⟩ := leftHalfPlane_decay_of_compactSupport_mellin hg hsupp hzero
  obtain ⟨C, hC, hdec⟩ := hdec_all a
  have hcont : Continuous fun t : ℝ ↦
      (1 + |t|) * ‖mellin (fun x ↦ g (Real.log x)) ((a : ℂ) + (t : ℂ) * I)‖ :=
    (continuous_const.add continuous_abs).mul (hdiff.continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm
  refine (integrable_inv_one_add_sq.const_mul (2 * C)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  set s : ℂ := (a : ℂ) + (t : ℂ) * I
  have hcub : 1 + |t| ^ 3 ≤ 1 + ‖s‖ ^ 3 :=
    by linarith [pow_le_pow_left₀ (abs_nonneg t) (by simpa [s] using Complex.abs_im_le_norm s) 3]
  have halg : (1 + |t|) * (1 + t ^ 2) ≤ 2 * (1 + |t| ^ 3) := by
    have hnn : 0 ≤ |t| := abs_nonneg t; rw [← sq_abs t]; nlinarith [sq_nonneg (1 - |t|)]
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((hdec s (by simp [s])).trans
    (div_le_div_of_nonneg_left hC.le (by positivity) hcub)) (by positivity)).trans ?_
  rw [← div_eq_mul_inv, show (1 + |t|) * (C / (1 + |t| ^ 3)) =
    ((1 + |t|) * C) / (1 + |t| ^ 3) by ring, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private def canonicalBump : ContDiffBump (1 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Canonical smooth compactly supported complex-valued test function on `ℝ`, built from a
`ContDiffBump` centered at `1` with inner radius `1 / 4` and outer radius `1 / 2`. -/
def canonicalCompactSupportTest : ℝ → ℂ := fun u ↦ (canonicalBump u : ℂ)

/-- `canonicalCompactSupportTest` is infinitely smooth (`C^∞`). -/
theorem contDiff_canonicalCompactSupportTest :
    ContDiff ℝ (⊤ : ℕ∞) canonicalCompactSupportTest :=
  (Complex.ofRealCLM.contDiff.of_le le_top).comp canonicalBump.contDiff

/-- `canonicalCompactSupportTest` has compact support. -/
theorem hasCompactSupport_canonicalCompactSupportTest :
    HasCompactSupport canonicalCompactSupportTest :=
  canonicalBump.hasCompactSupport.comp_left Complex.ofReal_zero

/-- `canonicalCompactSupportTest` vanishes on `(-∞, 0]`. -/
theorem canonicalCompactSupportTest_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    canonicalCompactSupportTest u = 0 := by
  dsimp only [canonicalCompactSupportTest]
  have hdist : canonicalBump.rOut ≤ dist u (1 : ℝ) := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]; change (1 / 2 : ℝ) ≤ -(u - 1); linarith
  rw [canonicalBump.zero_of_le_dist hdist, Complex.ofReal_zero]

/-- `canonicalCompactSupportTest` takes the value `1` at `1`. -/
theorem canonicalCompactSupportTest_one : canonicalCompactSupportTest 1 = 1 := by
  dsimp only [canonicalCompactSupportTest]
  rw [canonicalBump.one_of_mem_closedBall (Metric.mem_closedBall_self canonicalBump.rIn_pos.le),
    Complex.ofReal_one]

/-- Concrete non-vacuity witness: the Mellin transform of `canonicalCompactSupportTest ∘ Real.log`
is nonzero at `0` and satisfies `verticalCauchyIntegral_eq_apply` on every vertical line
`Re s = a > 0`. -/
theorem verticalCauchyIntegral_canonicalCompactSupportTest_mellin {a : ℝ} (ha : 0 < a) :
    mellin (fun x ↦ canonicalCompactSupportTest (Real.log x)) 0 ≠ 0 ∧
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, mellin (fun x ↦ canonicalCompactSupportTest (Real.log x)) ((a : ℂ) + (t : ℂ) * I) /
        (((a : ℂ) + (t : ℂ) * I) - 0) =
      mellin (fun x ↦ canonicalCompactSupportTest (Real.log x)) 0 := by
  have hg3 : ContDiff ℝ 3 canonicalCompactSupportTest :=
    contDiff_canonicalCompactSupportTest.of_le (by simp)
  have hzero : ∀ u ≤ 0, canonicalCompactSupportTest u = 0 :=
    fun _ hu ↦ canonicalCompactSupportTest_eq_zero_of_nonpos hu
  refine ⟨?_, verticalCauchyIntegral_eq_apply (lt_add_one a)
    (leftHalfPlane_decay_of_compactSupport_mellin hg3
      hasCompactSupport_canonicalCompactSupportTest hzero).1.differentiableOn
    (leftHalfPlane_sq_decay_of_compactSupport_mellin hg3
      hasCompactSupport_canonicalCompactSupportTest hzero a) (by simpa using ha)⟩
  rw [mellin_comp_log_eq_integral_exp]
  simp only [zero_mul, Complex.exp_zero, one_mul, canonicalCompactSupportTest]
  have hint : Integrable (fun u : ℝ ↦ canonicalBump u) :=
    canonicalBump.continuous.integrable_of_hasCompactSupport canonicalBump.hasCompactSupport
  rw [show (∫ u : ℝ, (canonicalBump u : ℂ)) = ((∫ u : ℝ, canonicalBump u : ℝ) : ℂ) from
    Complex.ofRealCLM.integral_comp_comm hint]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt <|
    (integral_pos_iff_support_of_nonneg canonicalBump.nonneg' hint).mpr <| by
      rw [canonicalBump.support_eq]
      exact Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr canonicalBump.rOut_pos))

end TauCeti.LFunctions
