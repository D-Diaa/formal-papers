module

public import PaperLib.Analysis.PDE.PiecewiseHeatKernel.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Temporal and Spatial $L^2$ Increment Bounds for the Piecewise-Constant Heat Kernel

This module establishes sharp $L^2(\mathbb{R})$ and space-time $L^2([0, t] \times \mathbb{R})$
increment bounds for the Chen–Zili fundamental solution `TauCeti.PDE.piecewiseHeatKernel`, using
exact Gaussian convolution identities via `ProbabilityTheory.lineHeatKernel_convolution` and
elementary calculus rather than Fourier–Plancherel transforms.

## Main declarations

* `TauCeti.PDE.integral_lineHeatKernel_temporal_diff_sq` and
  `TauCeti.PDE.integral_lineHeatKernel_spatial_diff_sq`: exact spatial $L^2$ squared-increment
  identities for the standard one-dimensional heat kernel `ProbabilityTheory.lineHeatKernel 1`.
* `TauCeti.PDE.integral_lineHeatKernel_temporal_diff_sq_le`: sharp $O(h^2 (t - s)^{-3/2})$
  temporal increment bound for the standard heat kernel on $[0, s]$.
* `TauCeti.PDE.integral_lineHeatKernel_temporal_diff_sq_global_le`: uniform $O(h^{1/2})$ temporal
  increment bound for the standard heat kernel on $[0, s]$.
* `TauCeti.PDE.integral_lineHeatKernel_spatial_diff_sq_le`: uniform $O(|a - b|)$ spatial
  increment bound for the standard heat kernel on $[0, t]$.
* `TauCeti.PDE.integral_piecewiseHeatKernel_temporal_diff_sq_le`: sharp $O(h^2 (t - s)^{-3/2})$
  space-time $L^2$ temporal increment bound for `piecewiseHeatKernel` on $[0, s]$ ($0 \le s < t$).
* `TauCeti.PDE.integral_piecewiseHeatKernel_temporal_increment_sq_Icc_le` and
  `TauCeti.PDE.integral_piecewiseHeatKernel_temporal_increment_sq_le`: uniform $O((t - s)^{1/2})$
  temporal increment bounds for `piecewiseHeatKernel` on $[0, s]$ and $[0, t]$ ($0 \le s \le t$).
* `TauCeti.PDE.integral_piecewiseHeatKernel_spatial_diff_sq_le`: uniform $O(|x - y|)$ spatial
  increment bound for `piecewiseHeatKernel` on $[0, t]$ ($t \ge 0$, $x, y \in \mathbb{R}$).
-/

@[expose] public section

namespace TauCeti.PDE

open MeasureTheory Real Set ProbabilityTheory

/-! ### Standard One-Dimensional Heat Kernel $L^2$ Increment Identities and Bounds -/

private lemma integrable_lineHeatKernel_sq {u : ℝ} (hu : 0 < u) (a : ℝ) :
    Integrable fun z : ℝ ↦ (lineHeatKernel 1 u (z - a)) ^ 2 := by
  have h1 : Integrable (lineHeatKernel 1 u) := integrable_lineHeatKernel zero_lt_one hu
  have hle : ∀ z : ℝ, lineHeatKernel 1 u z ≤ (2 * Real.pi * u) ^ (-(1 / 2 : ℝ)) := fun z ↦ by
    rw [lineHeatKernel_of_pos zero_lt_one hu, mul_one]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)))
  have hsq : Integrable fun z : ℝ ↦ (lineHeatKernel 1 u z) ^ 2 := by
    refine (h1.const_mul ((2 * Real.pi * u) ^ (-(1 / 2 : ℝ)))).mono'
      (h1.aestronglyMeasurable.pow 2) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hle z) (lineHeatKernel_nonneg 1 u z)
  exact hsq.comp_sub_right a

private lemma integrable_lineHeatKernel_mul_shift {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a b : ℝ) :
    Integrable fun z : ℝ ↦ lineHeatKernel 1 u (z - a) * lineHeatKernel 1 v (z - b) := by
  have hdom : Integrable fun z : ℝ ↦
      (1 / 2 : ℝ) * ((lineHeatKernel 1 u (z - a)) ^ 2 + (lineHeatKernel 1 v (z - b)) ^ 2) :=
    ((integrable_lineHeatKernel_sq hu a).add (integrable_lineHeatKernel_sq hv b)).const_mul _
  refine hdom.mono'
    (((integrable_lineHeatKernel zero_lt_one hu).comp_sub_right a).aestronglyMeasurable.mul
      ((integrable_lineHeatKernel zero_lt_one hv).comp_sub_right b).aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (lineHeatKernel_nonneg _ _ _) (lineHeatKernel_nonneg _ _ _))]
  nlinarith [sq_nonneg (lineHeatKernel 1 u (z - a) - lineHeatKernel 1 v (z - b))]

private lemma integrable_lineHeatKernel_sub_sq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a b : ℝ) :
    Integrable fun w : ℝ ↦ (lineHeatKernel 1 u (w - a) - lineHeatKernel 1 v (w - b)) ^ 2 := by
  have hdom : Integrable fun w : ℝ ↦
      2 * ((lineHeatKernel 1 u (w - a)) ^ 2 + (lineHeatKernel 1 v (w - b)) ^ 2) :=
    ((integrable_lineHeatKernel_sq hu a).add (integrable_lineHeatKernel_sq hv b)).const_mul 2
  refine hdom.mono'
    ((((integrable_lineHeatKernel zero_lt_one hu).comp_sub_right a).sub
      ((integrable_lineHeatKernel zero_lt_one hv).comp_sub_right b)).aestronglyMeasurable.pow 2)
    (.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (lineHeatKernel 1 u (w - a) + lineHeatKernel 1 v (w - b))]

private lemma integral_lineHeatKernel_mul_shift {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a b : ℝ) :
    (∫ z : ℝ, lineHeatKernel 1 u (z - a) * lineHeatKernel 1 v (z - b)) =
      lineHeatKernel 1 (u + v) (a - b) := by
  have hconv := lineHeatKernel_convolution zero_lt_one hu hv (a - b)
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun w : ℝ ↦ lineHeatKernel 1 u ((a - b) - w) * lineHeatKernel 1 v w) b
  rw [← hconv, ← hshift]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [show (a - b) - (z - b) = -(z - a) by ring, lineHeatKernel_neg]

private lemma lineHeatKernel_one_zero {w : ℝ} (hw : 0 < w) :
    lineHeatKernel 1 w 0 = (2 * Real.pi * w) ^ (-(1 / 2 : ℝ)) := by
  simp [lineHeatKernel_of_pos zero_lt_one hw]

private lemma two_pi_two_mul_rpow {w : ℝ} (hw : 0 < w) :
    (2 * Real.pi * (2 * w)) ^ (-(1 / 2 : ℝ)) = (2 * Real.sqrt Real.pi)⁻¹ * w ^ (-(1 / 2 : ℝ)) := by
  rw [show 2 * Real.pi * (2 * w) = (4 * Real.pi) * w by ring,
    Real.mul_rpow (by positivity) hw.le, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Exact spatial $L^2$ squared temporal increment identity for the standard 1D heat kernel:
$\int_{\mathbb{R}} (p_u(z) - p_v(z))^2\,\mathrm{d}z =
(2\sqrt{\pi})^{-1}\bigl(u^{-1/2} + v^{-1/2} - 2((u+v)/2)^{-1/2}\bigr)$. -/
theorem integral_lineHeatKernel_temporal_diff_sq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ z : ℝ, (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2) =
      (2 * Real.sqrt Real.pi)⁻¹ *
        (u ^ (-(1 / 2 : ℝ)) + v ^ (-(1 / 2 : ℝ)) - 2 * ((u + v) / 2) ^ (-(1 / 2 : ℝ))) := by
  have h1 : Integrable fun z : ℝ ↦ (lineHeatKernel 1 u z) ^ 2 := by
    simpa using integrable_lineHeatKernel_sq hu 0
  have h2 : Integrable fun z : ℝ ↦ (lineHeatKernel 1 v z) ^ 2 := by
    simpa using integrable_lineHeatKernel_sq hv 0
  have h12 : Integrable fun z : ℝ ↦ lineHeatKernel 1 u z * lineHeatKernel 1 v z := by
    simpa using integrable_lineHeatKernel_mul_shift hu hv 0 0
  have hsum : Integrable fun z : ℝ ↦ (lineHeatKernel 1 u z) ^ 2 + (lineHeatKernel 1 v z) ^ 2 :=
    h1.add h2
  have hexp : (fun z : ℝ ↦ (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2) =
      fun z ↦ ((lineHeatKernel 1 u z) ^ 2 + (lineHeatKernel 1 v z) ^ 2) -
        2 * (lineHeatKernel 1 u z * lineHeatKernel 1 v z) := funext fun z ↦ by ring
  rw [hexp, integral_sub hsum (h12.const_mul 2), integral_add h1 h2, integral_const_mul]
  have hsq : ∀ {w : ℝ}, 0 < w →
      (∫ z : ℝ, (lineHeatKernel 1 w z) ^ 2) =
        (2 * Real.sqrt Real.pi)⁻¹ * w ^ (-(1 / 2 : ℝ)) := fun hw ↦ by
    have hm := integral_lineHeatKernel_mul_shift hw hw 0 0
    simp only [sub_zero, ← sq] at hm
    rw [hm, lineHeatKernel_one_zero (add_pos hw hw), ← two_mul, two_pi_two_mul_rpow hw]
  have hcross : (∫ z : ℝ, lineHeatKernel 1 u z * lineHeatKernel 1 v z) =
      (2 * Real.sqrt Real.pi)⁻¹ * ((u + v) / 2) ^ (-(1 / 2 : ℝ)) := by
    have hm := integral_lineHeatKernel_mul_shift hu hv 0 0
    simp only [sub_zero] at hm
    rw [hm, lineHeatKernel_one_zero (add_pos hu hv)]
    have huv : 2 * Real.pi * (u + v) = 2 * Real.pi * (2 * ((u + v) / 2)) := by ring
    rw [huv, two_pi_two_mul_rpow (by positivity)]
  rw [hsq hu, hsq hv, hcross]; ring

/-- Exact spatial $L^2$ squared spatial increment identity for the standard 1D heat kernel:
$\int_{\mathbb{R}} (p_u(z - a) - p_u(z - b))^2\,\mathrm{d}z =
(\sqrt{\pi u})^{-1}\bigl(1 - \exp(-(a - b)^2 / (4 u))\bigr)$. -/
theorem integral_lineHeatKernel_spatial_diff_sq {u : ℝ} (hu : 0 < u) (a b : ℝ) :
    (∫ z : ℝ, (lineHeatKernel 1 u (z - a) - lineHeatKernel 1 u (z - b)) ^ 2) =
      (Real.sqrt (Real.pi * u))⁻¹ * (1 - Real.exp (-((a - b) ^ 2) / (4 * u))) := by
  have h1 := integrable_lineHeatKernel_sq hu a
  have h2 := integrable_lineHeatKernel_sq hu b
  have h12 := integrable_lineHeatKernel_mul_shift hu hu a b
  have hsum : Integrable fun z : ℝ ↦
      (lineHeatKernel 1 u (z - a)) ^ 2 + (lineHeatKernel 1 u (z - b)) ^ 2 := h1.add h2
  have hexp : (fun z : ℝ ↦ (lineHeatKernel 1 u (z - a) - lineHeatKernel 1 u (z - b)) ^ 2) =
      fun z ↦ ((lineHeatKernel 1 u (z - a)) ^ 2 + (lineHeatKernel 1 u (z - b)) ^ 2) -
        2 * (lineHeatKernel 1 u (z - a) * lineHeatKernel 1 u (z - b)) := funext fun z ↦ by ring
  rw [hexp, integral_sub hsum (h12.const_mul 2), integral_add h1 h2, integral_const_mul]
  have ha : (∫ z : ℝ, (lineHeatKernel 1 u (z - a)) ^ 2) = lineHeatKernel 1 (u + u) 0 := by
    simpa only [← sq, sub_self] using integral_lineHeatKernel_mul_shift hu hu a a
  have hb : (∫ z : ℝ, (lineHeatKernel 1 u (z - b)) ^ 2) = lineHeatKernel 1 (u + u) 0 := by
    simpa only [← sq, sub_self] using integral_lineHeatKernel_mul_shift hu hu b b
  rw [ha, hb, integral_lineHeatKernel_mul_shift hu hu a b,
    lineHeatKernel_one_zero (add_pos hu hu), lineHeatKernel_of_pos zero_lt_one (add_pos hu hu)]
  have hfac : 2 * (2 * Real.pi * (u + u)) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (Real.pi * u))⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      show 2 * Real.pi * (u + u) = 4 * (Real.pi * u) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      mul_inv]
    field_simp
  rw [show -((a - b) ^ 2) / (2 * 1 * (u + u)) = -((a - b) ^ 2) / (4 * u) by ring,
    show 2 * Real.pi * 1 * (u + u) = 2 * Real.pi * (u + u) by ring]
  calc _ = 2 * (2 * Real.pi * (u + u)) ^ (-(1 / 2 : ℝ)) *
        (1 - Real.exp (-((a - b) ^ 2) / (4 * u))) := by ring
    _ = _ := by rw [hfac]

private lemma rpow_neg_half_second_diff_le {u h : ℝ} (hu : 0 < u) (hh : 0 ≤ h) :
    u ^ (-(1 / 2 : ℝ)) + (u + h) ^ (-(1 / 2 : ℝ)) - 2 * (u + h / 2) ^ (-(1 / 2 : ℝ)) ≤
      (3 / 16 : ℝ) * h ^ 2 * u ^ (-(5 / 2 : ℝ)) := by
  rcases hh.eq_or_lt with rfl | hh'
  · simp; linarith
  let F : ℝ → ℝ := fun τ ↦ (τ + h / 2) ^ (-(1 / 2 : ℝ)) - τ ^ (-(1 / 2 : ℝ))
  have hF_deriv : ∀ τ ∈ Ioo u (u + h / 2), HasDerivAt F
      ((1 / 2 : ℝ) * (τ ^ (-(3 / 2 : ℝ)) - (τ + h / 2) ^ (-(3 / 2 : ℝ)))) τ := fun τ hτ ↦ by
    have hd1 := ((hasDerivAt_id τ).add_const (h / 2)).rpow_const
      (p := -(1 / 2 : ℝ)) (Or.inl (by simp only [id_eq]; linarith [hτ.1]))
    have hd2 := (hasDerivAt_id τ).rpow_const
      (p := -(1 / 2 : ℝ)) (Or.inl (lt_trans hu hτ.1).ne')
    refine (hd1.sub hd2).congr_deriv ?_; norm_num; ring
  have hF_cont : ContinuousOn F (Icc u (u + h / 2)) :=
    ((continuousOn_id.add continuousOn_const).rpow_const fun τ hτ ↦
      Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [hτ.1])).sub
    (continuousOn_id.rpow_const fun τ hτ ↦ Or.inl (by simp only [id_eq]; linarith [hτ.1]))
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope F _ (by linarith) hF_cont hF_deriv
  have hcpos : 0 < c := lt_trans hu hc.1
  let K : ℝ → ℝ := fun τ ↦ -(τ ^ (-(3 / 2 : ℝ)))
  have hK_deriv : ∀ τ ∈ Ioo c (c + h / 2),
      HasDerivAt K ((3 / 2 : ℝ) * τ ^ (-(5 / 2 : ℝ))) τ := fun τ hτ ↦ by
    refine ((hasDerivAt_id τ).rpow_const
      (p := -(3 / 2 : ℝ)) (Or.inl (lt_trans hcpos hτ.1).ne')).neg.congr_deriv ?_; norm_num
  have hK_cont : ContinuousOn K (Icc c (c + h / 2)) :=
    (continuousOn_id.rpow_const fun τ hτ ↦ Or.inl (by simp only [id_eq]; linarith [hτ.1])).neg
  obtain ⟨d, hd, hd_eq⟩ := exists_hasDerivAt_eq_slope K _ (by linarith) hK_cont hK_deriv
  have h1 := (eq_div_iff (by linarith : (u + h / 2) - u ≠ 0)).mp hc_eq
  have h2 := (eq_div_iff (by linarith : (c + h / 2) - c ≠ 0)).mp hd_eq
  simp only [F, K, show u + h / 2 + h / 2 = u + h by ring,
    show u + h / 2 - u = h / 2 by ring, show c + h / 2 - c = h / 2 by ring] at h1 h2
  have hd_le : d ^ (-(5 / 2 : ℝ)) ≤ u ^ (-(5 / 2 : ℝ)) := by
    rw [Real.rpow_neg (lt_trans hcpos hd.1).le, Real.rpow_neg hu.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hu _)
      (Real.rpow_le_rpow hu.le (lt_trans hc.1 hd.1).le (by norm_num))
  calc u ^ (-(1 / 2 : ℝ)) + (u + h) ^ (-(1 / 2 : ℝ)) - 2 * (u + h / 2) ^ (-(1 / 2 : ℝ))
      = (3 / 16 : ℝ) * h ^ 2 * d ^ (-(5 / 2 : ℝ)) := by nlinarith
    _ ≤ (3 / 16 : ℝ) * h ^ 2 * u ^ (-(5 / 2 : ℝ)) := by gcongr

private lemma intervalIntegrable_std_temporal_diff {s t h : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hh : 0 ≤ h) :
    IntervalIntegrable (fun r : ℝ ↦ ∫ z : ℝ,
      (lineHeatKernel 1 (t + h - r) z - lineHeatKernel 1 (t - r) z) ^ 2) volume 0 s := by
  have hcont : ContinuousOn (fun r : ℝ ↦ (2 * Real.sqrt Real.pi)⁻¹ *
      ((t + h - r) ^ (-(1 / 2 : ℝ)) + (t - r) ^ (-(1 / 2 : ℝ)) -
        2 * ((t + h - r + (t - r)) / 2) ^ (-(1 / 2 : ℝ)))) (uIcc 0 s) := by
    rw [uIcc_of_le hs]
    refine continuousOn_const.mul ((ContinuousOn.add ?_ ?_).sub (continuousOn_const.mul ?_))
    · exact (continuousOn_const.sub continuousOn_id).rpow_const fun r hr ↦
        Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hr.2])
    · exact (continuousOn_const.sub continuousOn_id).rpow_const fun r hr ↦
        Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hr.2])
    · exact (((continuousOn_const.sub continuousOn_id).add
        (continuousOn_const.sub continuousOn_id)).div_const 2).rpow_const fun r hr ↦
          Or.inl (by simp only [Pi.add_apply, Pi.sub_apply, id_eq]; linarith [hr.2])
  refine hcont.intervalIntegrable.congr fun r hr ↦ ?_
  rw [uIoc_of_le hs] at hr
  exact (integral_lineHeatKernel_temporal_diff_sq (by linarith [hr.2]) (by linarith [hr.2])).symm

/-- Sharp $O(h^2 (t - s)^{-3/2})$ temporal increment bound for the standard 1D heat kernel
on $[0, s]$ ($0 \le s < t$, $h \ge 0$). -/
theorem integral_lineHeatKernel_temporal_diff_sq_le {s t h : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hh : 0 ≤ h) :
    (∫ r in (0 : ℝ)..s, ∫ z : ℝ,
        (lineHeatKernel 1 (t + h - r) z - lineHeatKernel 1 (t - r) z) ^ 2) ≤
      (16 * Real.sqrt Real.pi)⁻¹ * h ^ 2 * (t - s) ^ (-(3 / 2 : ℝ)) := by
  have hpt : ∀ r ∈ Icc (0 : ℝ) s,
      (∫ z : ℝ, (lineHeatKernel 1 (t + h - r) z - lineHeatKernel 1 (t - r) z) ^ 2) ≤
        (2 * Real.sqrt Real.pi)⁻¹ * ((3 / 16 : ℝ) * h ^ 2 * (t - r) ^ (-(5 / 2 : ℝ))) := by
    intro r hr
    have hu : 0 < t - r := by linarith [hr.2]
    rw [integral_lineHeatKernel_temporal_diff_sq (by linarith) hu,
      show (t + h - r + (t - r)) / 2 = (t - r) + h / 2 by ring,
      show t + h - r = (t - r) + h by ring, add_comm (((t - r) + h) ^ (-(1 / 2 : ℝ)))]
    exact mul_le_mul_of_nonneg_left (rpow_neg_half_second_diff_le hu hh) (by positivity)
  have hg_cont : ContinuousOn (fun r : ℝ ↦ (2 * Real.sqrt Real.pi)⁻¹ *
      ((3 / 16 : ℝ) * h ^ 2 * (t - r) ^ (-(5 / 2 : ℝ)))) (uIcc 0 s) := by
    rw [uIcc_of_le hs]
    exact continuousOn_const.mul (continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun r hr ↦
        Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hr.2])))
  calc (∫ r in (0 : ℝ)..s, ∫ z : ℝ,
        (lineHeatKernel 1 (t + h - r) z - lineHeatKernel 1 (t - r) z) ^ 2)
      ≤ ∫ r in (0 : ℝ)..s, (2 * Real.sqrt Real.pi)⁻¹ *
          ((3 / 16 : ℝ) * h ^ 2 * (t - r) ^ (-(5 / 2 : ℝ))) :=
        intervalIntegral.integral_mono_on hs
          (intervalIntegrable_std_temporal_diff hs hst hh) hg_cont.intervalIntegrable hpt
    _ = (2 * Real.sqrt Real.pi)⁻¹ * ((3 / 16 : ℝ) * h ^ 2) *
          ∫ r in (0 : ℝ)..s, (t - r) ^ (-(5 / 2 : ℝ)) := by
        simp_rw [← mul_assoc]; rw [intervalIntegral.integral_const_mul]
    _ = (2 * Real.sqrt Real.pi)⁻¹ * ((3 / 16 : ℝ) * h ^ 2) *
          ((2 / 3 : ℝ) * ((t - s) ^ (-(3 / 2 : ℝ)) - t ^ (-(3 / 2 : ℝ)))) := by
        congr 1
        rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-(5 / 2 : ℝ))) t, sub_zero]
        have h0 : (0 : ℝ) ∉ uIcc (t - s) t := by
          rw [uIcc_of_le (by linarith)]; intro hmem; linarith [hmem.1]
        rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩)]; norm_num; ring
    _ ≤ (2 * Real.sqrt Real.pi)⁻¹ * ((3 / 16 : ℝ) * h ^ 2) *
          ((2 / 3 : ℝ) * (t - s) ^ (-(3 / 2 : ℝ))) := by
        gcongr; linarith [Real.rpow_nonneg (by linarith : 0 ≤ t) (-(3 / 2 : ℝ))]
    _ = (16 * Real.sqrt Real.pi)⁻¹ * h ^ 2 * (t - s) ^ (-(3 / 2 : ℝ)) := by ring

private lemma intervalIntegrable_add_rpow_neg_half (c s : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ (u + c) ^ (-(1 / 2 : ℝ))) volume 0 s := by
  simpa only [add_sub_cancel_right] using
    (intervalIntegral.intervalIntegrable_rpow' (a := 0 + c) (b := s + c)
      (r := -(1 / 2 : ℝ)) (by norm_num)).comp_add_right c

private lemma integral_add_rpow_neg_half (c s : ℝ) :
    (∫ u in (0 : ℝ)..s, (u + c) ^ (-(1 / 2 : ℝ))) = 2 * (Real.sqrt (s + c) - Real.sqrt c) := by
  rw [intervalIntegral.integral_comp_add_right (fun u ↦ u ^ (-(1 / 2 : ℝ))) c, zero_add,
    integral_rpow (Or.inl (by norm_num))]
  norm_num [← Real.sqrt_eq_rpow]; ring

/-- Uniform $O(h^{1/2})$ temporal increment bound for the standard 1D heat kernel on $[0, s]$
($s \ge 0$, $h \ge 0$). -/
theorem integral_lineHeatKernel_temporal_diff_sq_global_le {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    (∫ r in (0 : ℝ)..s, ∫ z : ℝ,
        (lineHeatKernel 1 (s + h - r) z - lineHeatKernel 1 (s - r) z) ^ 2) ≤
      ((Real.sqrt 2 - 1) / Real.sqrt Real.pi) * Real.sqrt h := by
  rcases hh.eq_or_lt with rfl | hh'
  · simp
  rcases hs.eq_or_lt with rfl | hs'
  · simp only [intervalIntegral.integral_same]
    have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact mul_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have heq : (∫ r in (0 : ℝ)..s, ∫ z : ℝ,
        (lineHeatKernel 1 (s + h - r) z - lineHeatKernel 1 (s - r) z) ^ 2) =
      ∫ r in (0 : ℝ)..s, (2 * Real.sqrt Real.pi)⁻¹ *
        (((s - r) + h) ^ (-(1 / 2 : ℝ)) + (s - r) ^ (-(1 / 2 : ℝ)) -
          2 * ((s - r) + h / 2) ^ (-(1 / 2 : ℝ))) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {r : ℝ | ¬r ≠ s} = 0)] with r hr hmem
    rw [uIoc_of_le hs] at hmem
    have hu : 0 < s - r := sub_pos.mpr (lt_of_le_of_ne hmem.2 hr)
    rw [integral_lineHeatKernel_temporal_diff_sq (by linarith) hu,
      show s + h - r = (s - r) + h by ring,
      show ((s - r) + h + (s - r)) / 2 = (s - r) + h / 2 by ring]
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left
      (fun u ↦ (u + h) ^ (-(1 / 2 : ℝ)) + u ^ (-(1 / 2 : ℝ)) - 2 * (u + h / 2) ^ (-(1 / 2 : ℝ))) s]
  simp only [sub_self, sub_zero]
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  rw [intervalIntegral.integral_sub ((intervalIntegrable_add_rpow_neg_half h s).add hi2)
      ((intervalIntegrable_add_rpow_neg_half (h / 2) s).const_mul 2),
    intervalIntegral.integral_add (intervalIntegrable_add_rpow_neg_half h s) hi2,
    intervalIntegral.integral_const_mul, integral_add_rpow_neg_half h s,
    integral_add_rpow_neg_half (h / 2) s,
    show (∫ u in (0 : ℝ)..s, u ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt s by
      simpa using integral_add_rpow_neg_half 0 s]
  have hconc : Real.sqrt (s + h) + Real.sqrt s ≤ 2 * Real.sqrt (s + h / 2) := by
    have hgm : Real.sqrt (s + h) * Real.sqrt s ≤ s + h / 2 := by
      rw [← Real.sqrt_mul (by linarith)]
      exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg h])).trans_eq (Real.sqrt_sq (by linarith))
    have hsq : (Real.sqrt (s + h) + Real.sqrt s) ^ 2 ≤ (2 * Real.sqrt (s + h / 2)) ^ 2 := by
      rw [add_sq, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hs, Real.sq_sqrt (by linarith)]
      linarith
    nlinarith [Real.sqrt_nonneg (s + h), Real.sqrt_nonneg s, Real.sqrt_nonneg (s + h / 2)]
  have hhalf : 2 * Real.sqrt (h / 2) = Real.sqrt 2 * Real.sqrt h := by
    rw [Real.sqrt_div hh, show 2 * (Real.sqrt h / Real.sqrt 2) =
      (2 / Real.sqrt 2) * Real.sqrt h by ring]
    congr 1
    rw [div_eq_iff (Real.sqrt_pos.mpr zero_lt_two).ne', Real.mul_self_sqrt (by norm_num)]
  calc _ = (Real.sqrt Real.pi)⁻¹ *
          ((Real.sqrt (s + h) + Real.sqrt s - 2 * Real.sqrt (s + h / 2)) +
            (2 * Real.sqrt (h / 2) - Real.sqrt h)) := by ring
    _ ≤ (Real.sqrt Real.pi)⁻¹ * (0 + (2 * Real.sqrt (h / 2) - Real.sqrt h)) := by gcongr; linarith
    _ = ((Real.sqrt 2 - 1) / Real.sqrt Real.pi) * Real.sqrt h := by rw [zero_add, hhalf]; ring

private lemma intervalIntegrable_spatial_std {t : ℝ} (ht : 0 ≤ t) (d : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ (Real.sqrt (Real.pi * u))⁻¹ *
      (1 - Real.exp (-(d ^ 2) / (4 * u)))) volume 0 t := by
  have hg : IntervalIntegrable (fun u : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * u ^ (-(1 / 2 : ℝ)))
      volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  refine hg.mono_fun' ?_ ?_
  · exact ((((measurable_const.mul measurable_id).sqrt).inv).mul
      (measurable_const.sub ((measurable_const.div
        (measurable_const.mul measurable_id)).exp))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le ht] at hu
    have hexp_le : Real.exp (-(d ^ 2) / (4 * u)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by linarith [hu.1]))
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by linarith)),
      Real.sqrt_mul Real.pi_pos.le, mul_inv, Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow]
    calc (Real.sqrt Real.pi)⁻¹ * (Real.sqrt u)⁻¹ * (1 - Real.exp (-(d ^ 2) / (4 * u)))
        ≤ (Real.sqrt Real.pi)⁻¹ * (Real.sqrt u)⁻¹ * 1 := by
          gcongr; linarith [Real.exp_pos (-(d ^ 2) / (4 * u))]
      _ = (Real.sqrt Real.pi)⁻¹ * (Real.sqrt u)⁻¹ := mul_one _

/-- Uniform $O(|a - b|)$ spatial increment bound for the standard 1D heat kernel on $[0, t]$
($t \ge 0$, $a, b \in \mathbb{R}$). -/
theorem integral_lineHeatKernel_spatial_diff_sq_le {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) :
    (∫ u in (0 : ℝ)..t, ∫ z : ℝ,
        (lineHeatKernel 1 u (z - a) - lineHeatKernel 1 u (z - b)) ^ 2) ≤
      (5 / (2 * Real.sqrt Real.pi)) * |a - b| := by
  set d := |a - b|
  have heq : (∫ u in (0 : ℝ)..t, ∫ z : ℝ,
        (lineHeatKernel 1 u (z - a) - lineHeatKernel 1 u (z - b)) ^ 2) =
      ∫ u in (0 : ℝ)..t, (Real.sqrt (Real.pi * u))⁻¹ * (1 - Real.exp (-(d ^ 2) / (4 * u))) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with u hu
    rw [uIoc_of_le ht] at hu
    rw [integral_lineHeatKernel_spatial_diff_sq hu.1, show (a - b) ^ 2 = d ^ 2 from (sq_abs _).symm]
  rw [heq]
  rcases (abs_nonneg (a - b)).eq_or_lt with hd0 | hdpos
  · have hd : d = 0 := hd0.symm; simp [hd]
  have hsmall : ∀ {c : ℝ}, 0 ≤ c →
      (∫ u in (0 : ℝ)..c, (Real.sqrt (Real.pi * u))⁻¹ * (1 - Real.exp (-(d ^ 2) / (4 * u)))) ≤
        (2 / Real.sqrt Real.pi) * Real.sqrt c := fun {c} hc ↦ by
    calc _ ≤ ∫ u in (0 : ℝ)..c, (Real.sqrt Real.pi)⁻¹ * u ^ (-(1 / 2 : ℝ)) := by
          refine intervalIntegral.integral_mono_ae_restrict hc
            (intervalIntegrable_spatial_std hc d)
            ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc,
            ae_restrict_of_ae (ae_iff.mpr (by simp : volume {u : ℝ | ¬u ≠ 0} = 0))] with u hu hne'
          have hupos : 0 < u := lt_of_le_of_ne hu.1 hne'.symm
          rw [Real.sqrt_mul Real.pi_pos.le, mul_inv, Real.rpow_neg hupos.le, ← Real.sqrt_eq_rpow]
          exact mul_le_of_le_one_right (by positivity)
            (by linarith [Real.exp_pos (-(d ^ 2) / (4 * u))])
      _ = (Real.sqrt Real.pi)⁻¹ * ∫ u in (0 : ℝ)..c, u ^ (-(1 / 2 : ℝ)) :=
          intervalIntegral.integral_const_mul _ _
      _ = (2 / Real.sqrt Real.pi) * Real.sqrt c := by
          rw [show (∫ u in (0 : ℝ)..c, u ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt c by
            simpa using integral_add_rpow_neg_half 0 c]; ring
  by_cases htd : t ≤ d ^ 2
  · calc _ ≤ (2 / Real.sqrt Real.pi) * Real.sqrt t := hsmall ht
      _ ≤ (2 / Real.sqrt Real.pi) * d := by
          gcongr; exact (Real.sqrt_le_sqrt htd).trans_eq (Real.sqrt_sq hdpos.le)
      _ ≤ (5 / (2 * Real.sqrt Real.pi)) * d := by
          have : 0 ≤ d / Real.sqrt Real.pi := by positivity
          linarith [show (2 / Real.sqrt Real.pi) * d = 2 * (d / Real.sqrt Real.pi) by ring,
            show (5 / (2 * Real.sqrt Real.pi)) * d = (5 / 2) * (d / Real.sqrt Real.pi) by ring]
  · have hdt : d ^ 2 ≤ t := le_of_not_ge htd
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ (Real.sqrt (Real.pi * u))⁻¹ *
        (1 - Real.exp (-(d ^ 2) / (4 * u)))) volume (d ^ 2) t :=
      (intervalIntegrable_spatial_std ht d).mono_set (by
        rw [uIcc_of_le hdt, uIcc_of_le ht]; exact Icc_subset_Icc (sq_nonneg d) le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_spatial_std (sq_nonneg d) d) hi2]
    have hpart1 := hsmall (sq_nonneg d)
    rw [Real.sqrt_sq hdpos.le] at hpart1
    have hdom2 : IntervalIntegrable (fun u : ℝ ↦ (d ^ 2 / (4 * Real.sqrt Real.pi)) *
        u ^ (-(3 / 2 : ℝ))) volume (d ^ 2) t :=
      (continuousOn_const.mul (continuousOn_id.rpow_const fun u hu ↦ by
        rw [uIcc_of_le hdt] at hu
        exact Or.inl (by simp only [id_eq]; nlinarith [hu.1, sq_pos_of_pos hdpos])))
      |>.intervalIntegrable
    have hpart2 : (∫ u in (d ^ 2)..t, (Real.sqrt (Real.pi * u))⁻¹ *
        (1 - Real.exp (-(d ^ 2) / (4 * u)))) ≤ (1 / (2 * Real.sqrt Real.pi)) * d := by
      calc _ ≤ (d ^ 2 / (4 * Real.sqrt Real.pi)) * ∫ u in (d ^ 2)..t, u ^ (-(3 / 2 : ℝ)) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_mono_on hdt hi2 hdom2 fun u hu ↦ ?_
            have hupos : 0 < u := lt_of_lt_of_le (sq_pos_of_pos hdpos) hu.1
            have hexp : 1 - Real.exp (-(d ^ 2) / (4 * u)) ≤ d ^ 2 / (4 * u) := by
              linarith [Real.add_one_le_exp (-(d ^ 2) / (4 * u)),
                show -(d ^ 2) / (4 * u) = -(d ^ 2 / (4 * u)) by ring]
            have hpow : (Real.sqrt u)⁻¹ * u⁻¹ = u ^ (-(3 / 2 : ℝ)) := by
              rw [Real.rpow_neg hupos.le, show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
                Real.rpow_add hupos, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_inv]
            calc _ ≤ (Real.sqrt (Real.pi * u))⁻¹ * (d ^ 2 / (4 * u)) :=
                  mul_le_mul_of_nonneg_left hexp (by positivity)
              _ = (d ^ 2 / (4 * Real.sqrt Real.pi)) * ((Real.sqrt u)⁻¹ * u⁻¹) := by
                  rw [Real.sqrt_mul Real.pi_pos.le, mul_inv]; ring
              _ = _ := by rw [hpow]
        _ = (d ^ 2 / (4 * Real.sqrt Real.pi)) * (2 * d⁻¹ - 2 * t ^ (-(1 / 2 : ℝ))) := by
            congr 1
            have h0 : (0 : ℝ) ∉ uIcc (d ^ 2) t := by
              rw [uIcc_of_le hdt]; intro hmem; linarith [hmem.1, sq_pos_of_pos hdpos]
            rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩),
              show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
              Real.rpow_neg (sq_nonneg d), ← Real.sqrt_eq_rpow, Real.sqrt_sq hdpos.le]; ring
        _ ≤ (d ^ 2 / (4 * Real.sqrt Real.pi)) * (2 * d⁻¹) := by
            gcongr; linarith [Real.rpow_nonneg ht (-(1 / 2 : ℝ))]
        _ = (1 / (2 * Real.sqrt Real.pi)) * d := by field_simp [hdpos.ne']; ring
    linarith [show (2 / Real.sqrt Real.pi) * d + (1 / (2 * Real.sqrt Real.pi)) * d =
      (5 / (2 * Real.sqrt Real.pi)) * d by ring]

/-! ### Reduction from `piecewiseHeatKernel` to `lineHeatKernel 1` -/

private lemma max_inv_mul_max_sqrt {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    max a₁⁻¹ a₂⁻¹ * max (Real.sqrt a₁) (Real.sqrt a₂) =
      max (Real.sqrt a₂ / a₁) (Real.sqrt a₁ / a₂) := by
  rcases le_total a₁ a₂ with h | h
  · rw [max_eq_left (inv_anti₀ ha₁ h), max_eq_right (Real.sqrt_le_sqrt h),
      max_eq_left (div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h) ha₁ h), div_eq_inv_mul]
  · rw [max_eq_right (inv_anti₀ ha₂ h), max_eq_left (Real.sqrt_le_sqrt h),
      max_eq_right (div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h) ha₂ h), div_eq_inv_mul]

private lemma lineHeatKernel_one_of_pos_eq {u z : ℝ} (hu : 0 < u) :
    lineHeatKernel 1 u z = (Real.sqrt (2 * Real.pi * u))⁻¹ * Real.exp (-(z ^ 2) / (2 * u)) := by
  rw [lineHeatKernel_of_pos zero_lt_one hu, mul_one, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow]
  congr 2; ring

private lemma sq_piecewiseHeatKernel_sub_le {a₁ a₂ ρ₁ ρ₂ u v : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hu : 0 < u) (hv : 0 < v) (x₁ x₂ y : ℝ) :
    (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x₁ y - piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ v x₂ y) ^ 2 ≤
      2 * max a₁⁻¹ a₂⁻¹ *
        ((lineHeatKernel 1 u (piecewiseCoord a₁ a₂ y - piecewiseCoord a₁ a₂ x₁) -
            lineHeatKernel 1 v (piecewiseCoord a₁ a₂ y - piecewiseCoord a₁ a₂ x₂)) ^ 2 +
          (piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂) ^ 2 *
            (lineHeatKernel 1 u (|piecewiseCoord a₁ a₂ y| + |piecewiseCoord a₁ a₂ x₁|) -
              lineHeatKernel 1 v (|piecewiseCoord a₁ a₂ y| + |piecewiseCoord a₁ a₂ x₂|)) ^ 2) := by
  rw [piecewiseHeatKernel_of_pos hu, piecewiseHeatKernel_of_pos hv]
  set c := (Real.sqrt (piecewiseCoeff a₁ a₂ y))⁻¹
  set β := piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂
  set s := Real.sign y
  set A := lineHeatKernel 1 u (piecewiseCoord a₁ a₂ y - piecewiseCoord a₁ a₂ x₁) -
      lineHeatKernel 1 v (piecewiseCoord a₁ a₂ y - piecewiseCoord a₁ a₂ x₂)
  set B := lineHeatKernel 1 u (|piecewiseCoord a₁ a₂ y| + |piecewiseCoord a₁ a₂ x₁|) -
      lineHeatKernel 1 v (|piecewiseCoord a₁ a₂ y| + |piecewiseCoord a₁ a₂ x₂|)
  have hrew : (Real.sqrt (2 * Real.pi * u))⁻¹ * c *
        (Real.exp (-((piecewiseCoord a₁ a₂ x₁ - piecewiseCoord a₁ a₂ y) ^ 2) / (2 * u)) +
          β * s * Real.exp
            (-((|piecewiseCoord a₁ a₂ x₁| + |piecewiseCoord a₁ a₂ y|) ^ 2) / (2 * u))) -
      (Real.sqrt (2 * Real.pi * v))⁻¹ * c *
        (Real.exp (-((piecewiseCoord a₁ a₂ x₂ - piecewiseCoord a₁ a₂ y) ^ 2) / (2 * v)) +
          β * s * Real.exp
            (-((|piecewiseCoord a₁ a₂ x₂| + |piecewiseCoord a₁ a₂ y|) ^ 2) / (2 * v))) =
      c * (A + β * s * B) := by
    simp only [A, B, lineHeatKernel_one_of_pos_eq hu, lineHeatKernel_one_of_pos_eq hv,
      sub_sq_comm (piecewiseCoord a₁ a₂ y), add_comm |piecewiseCoord a₁ a₂ y|]; ring
  rw [hrew, mul_pow]
  have hc2 : c ^ 2 ≤ max a₁⁻¹ a₂⁻¹ := by
    simp only [c, inv_pow, Real.sq_sqrt (piecewiseCoeff_pos ha₁ ha₂ y).le]
    by_cases hy : y ≤ 0
    · rw [piecewiseCoeff_of_nonpos hy]; exact le_max_left _ _
    · rw [piecewiseCoeff_of_pos (not_le.mp hy)]; exact le_max_right _ _
  have hs2 : s ^ 2 ≤ 1 := by rcases Real.sign_apply_eq y with h | h | h <;> simp [s, h]
  have hab : (A + β * s * B) ^ 2 ≤ 2 * (A ^ 2 + β ^ 2 * B ^ 2) := by
    have h2 : s ^ 2 * (β ^ 2 * B ^ 2) ≤ 1 * (β ^ 2 * B ^ 2) :=
      mul_le_mul_of_nonneg_right hs2 (by positivity)
    nlinarith [sq_nonneg (A - β * s * B), show (β * s * B) ^ 2 = s ^ 2 * (β ^ 2 * B ^ 2) by ring]
  calc c ^ 2 * (A + β * s * B) ^ 2
      ≤ max a₁⁻¹ a₂⁻¹ * (2 * (A ^ 2 + β ^ 2 * B ^ 2)) :=
        mul_le_mul hc2 hab (sq_nonneg _) (by positivity)
    _ = 2 * max a₁⁻¹ a₂⁻¹ * (A ^ 2 + β ^ 2 * B ^ 2) := by ring

private lemma integrable_piecewiseHeatKernel_sub_sq {a₁ a₂ ρ₁ ρ₂ u v : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (x₁ x₂ : ℝ) :
    Integrable fun y : ℝ ↦
      (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x₁ y - piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ v x₂ y) ^ 2 := by
  have hi : ∀ w x, Integrable fun y : ℝ ↦ (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ w x y) ^ 2 :=
    fun w x ↦ by
      by_cases hw : 0 < w
      · exact integrable_piecewiseHeatKernel_sq ha₁ ha₂ hρ₁ hρ₂ hw x
      · simp_rw [piecewiseHeatKernel_of_nonpos (not_lt.mp hw), zero_pow (by norm_num : 2 ≠ 0)]
        exact integrable_zero _ _ _
  have hdom : Integrable fun y : ℝ ↦ 2 * ((piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x₁ y) ^ 2 +
      (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ v x₂ y) ^ 2) := ((hi u x₁).add (hi v x₂)).const_mul 2
  refine hdom.mono'
    (((measurable_piecewiseHeatKernel_right a₁ a₂ ρ₁ ρ₂ u x₁).sub
      (measurable_piecewiseHeatKernel_right a₁ a₂ ρ₁ ρ₂ v x₂)).pow_const 2).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x₁ y +
    piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ v x₂ y)]

private lemma integral_Ioi_comp_add_right (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in Ioi a, f (x + b)) = ∫ x in Ioi (a + b), f x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) (fun x ↦ (Ioi (a + b)).indicator f x) b]
  congr 1; ext x
  by_cases hx : a < x
  · have hx' : a + b < x + b := by linarith
    simp [indicator_of_mem, hx, hx']
  · have hx' : ¬ a + b < x + b := by linarith
    simp [indicator_of_notMem, hx, hx']

private lemma integral_piecewiseHeatKernel_temporal_diff_sq_le_std {a₁ a₂ ρ₁ ρ₂ u v : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hu : 0 < u) (hv : 0 < v)
    (x : ℝ) :
    (∫ y : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x y -
        piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ v x y) ^ 2) ≤
      2 * max (Real.sqrt a₂ / a₁) (Real.sqrt a₁ / a₂) *
        (1 + (piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂) ^ 2) *
        ∫ z : ℝ, (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2 := by
  set c := piecewiseCoord a₁ a₂ x
  set β := piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂
  have hE1_int := integrable_comp_piecewiseCoord ha₁ ha₂
    (integrable_lineHeatKernel_sub_sq hu hv c c)
  have hE2_base : Integrable fun w : ℝ ↦
      (lineHeatKernel 1 u (w + |c|) - lineHeatKernel 1 v (w + |c|)) ^ 2 := by
    simpa [sub_neg_eq_add] using integrable_lineHeatKernel_sub_sq hu hv (-|c|) (-|c|)
  have hE2_int := integrable_comp_abs_piecewiseCoord ha₁ ha₂ hE2_base
  have hdom := (hE1_int.add (hE2_int.const_mul (β ^ 2))).const_mul (2 * max a₁⁻¹ a₂⁻¹)
  have hI1 : (∫ y : ℝ, (lineHeatKernel 1 u (piecewiseCoord a₁ a₂ y - c) -
        lineHeatKernel 1 v (piecewiseCoord a₁ a₂ y - c)) ^ 2) ≤
      max (Real.sqrt a₁) (Real.sqrt a₂) *
        ∫ z : ℝ, (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2 := by
    calc _ ≤ max (Real.sqrt a₁) (Real.sqrt a₂) *
          ∫ w : ℝ, (lineHeatKernel 1 u (w - c) - lineHeatKernel 1 v (w - c)) ^ 2 :=
        integral_comp_piecewiseCoord_le ha₁ ha₂
          (integrable_lineHeatKernel_sub_sq hu hv c c) fun _ ↦ sq_nonneg _
      _ = _ := by
        rw [integral_sub_right_eq_self (μ := volume)
          (fun z ↦ (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2) c]
  have hI2 : (∫ y : ℝ, (lineHeatKernel 1 u (|piecewiseCoord a₁ a₂ y| + |c|) -
        lineHeatKernel 1 v (|piecewiseCoord a₁ a₂ y| + |c|)) ^ 2) ≤
      max (Real.sqrt a₁) (Real.sqrt a₂) *
        ∫ z : ℝ, (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2 := by
    rw [integral_comp_abs_piecewiseCoord ha₁ ha₂ hE2_base]
    have h0 : Integrable fun z : ℝ ↦ (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2 := by
      simpa using integrable_lineHeatKernel_sub_sq hu hv 0 0
    have hshift : (∫ w in Ioi (0 : ℝ), (lineHeatKernel 1 u (w + |c|) -
          lineHeatKernel 1 v (w + |c|)) ^ 2) ≤
        ∫ w in Ioi (0 : ℝ), (lineHeatKernel 1 u w - lineHeatKernel 1 v w) ^ 2 := by
      rw [integral_Ioi_comp_add_right
        (fun w ↦ (lineHeatKernel 1 u w - lineHeatKernel 1 v w) ^ 2) 0 |c|, zero_add]
      exact setIntegral_mono_set h0.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall (Ioi_subset_Ioi (abs_nonneg c)))
    have hhalf : (∫ w in Ioi (0 : ℝ), (lineHeatKernel 1 u w - lineHeatKernel 1 v w) ^ 2) =
        (1 / 2 : ℝ) * ∫ z : ℝ, (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2 := by
      have hsym : (∫ z in Iic (0 : ℝ), (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2) =
          ∫ z in Ioi (0 : ℝ), (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2 := by
        simpa [lineHeatKernel_neg] using (integral_comp_neg_Ioi (0 : ℝ)
          (fun z ↦ (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2)).symm
      have htot : (∫ z : ℝ, (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2) =
          (∫ z in Iic (0 : ℝ), (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2) +
            ∫ z in Ioi (0 : ℝ), (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2 := by
        rw [← setIntegral_univ, ← Iic_union_Ioi,
          setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
            h0.integrableOn h0.integrableOn]
      rw [htot, hsym]; ring
    have hsum_le : (Real.sqrt a₁ + Real.sqrt a₂) * (1 / 2 : ℝ) ≤
        max (Real.sqrt a₁) (Real.sqrt a₂) := by
      linarith [le_max_left (Real.sqrt a₁) (Real.sqrt a₂),
        le_max_right (Real.sqrt a₁) (Real.sqrt a₂)]
    calc _ ≤ (Real.sqrt a₁ + Real.sqrt a₂) *
          ((1 / 2 : ℝ) * ∫ z : ℝ, (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2) := by
            rw [← hhalf]; gcongr
      _ = ((Real.sqrt a₁ + Real.sqrt a₂) * (1 / 2 : ℝ)) *
          ∫ z : ℝ, (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum_le (integral_nonneg fun _ ↦ sq_nonneg _)
  calc _ ≤ 2 * max a₁⁻¹ a₂⁻¹ *
          ((∫ y : ℝ, (lineHeatKernel 1 u (piecewiseCoord a₁ a₂ y - c) -
              lineHeatKernel 1 v (piecewiseCoord a₁ a₂ y - c)) ^ 2) +
            β ^ 2 * ∫ y : ℝ, (lineHeatKernel 1 u (|piecewiseCoord a₁ a₂ y| + |c|) -
              lineHeatKernel 1 v (|piecewiseCoord a₁ a₂ y| + |c|)) ^ 2) := by
        rw [← integral_const_mul, ← integral_add hE1_int (hE2_int.const_mul _),
          ← integral_const_mul]
        exact integral_mono (integrable_piecewiseHeatKernel_sub_sq ha₁ ha₂ hρ₁ hρ₂ x x) hdom
          (sq_piecewiseHeatKernel_sub_le ha₁ ha₂ hu hv x x)
    _ ≤ 2 * max a₁⁻¹ a₂⁻¹ *
          (max (Real.sqrt a₁) (Real.sqrt a₂) *
              (∫ z : ℝ, (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2) +
            β ^ 2 * (max (Real.sqrt a₁) (Real.sqrt a₂) *
              ∫ z : ℝ, (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2)) := by gcongr
    _ = 2 * (max a₁⁻¹ a₂⁻¹ * max (Real.sqrt a₁) (Real.sqrt a₂)) * (1 + β ^ 2) *
          ∫ z : ℝ, (lineHeatKernel 1 u z - lineHeatKernel 1 v z) ^ 2 := by ring
    _ = _ := by rw [max_inv_mul_max_sqrt ha₁ ha₂]

private lemma measurable_integral_piecewiseHeatKernel_diff_sq
    (a₁ a₂ ρ₁ ρ₂ t₁ t₂ x₁ x₂ : ℝ) :
    Measurable fun r : ℝ ↦ ∫ y : ℝ,
      (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t₁ - r) x₁ y -
        piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t₂ - r) x₂ y) ^ 2 := by
  have hm1 : Measurable fun p : ℝ × ℝ ↦ piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t₁ - p.1) x₁ p.2 :=
    (measurable_piecewiseHeatKernel_prod a₁ a₂ ρ₁ ρ₂ x₁).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hm2 : Measurable fun p : ℝ × ℝ ↦ piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t₂ - p.1) x₂ p.2 :=
    (measurable_piecewiseHeatKernel_prod a₁ a₂ ρ₁ ρ₂ x₂).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  exact ((hm1.sub hm2).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

private lemma intervalIntegrable_sub_rpow_neg_half (t a b : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ (t - r) ^ (-(1 / 2 : ℝ))) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := t - b) (b := t - a)
    (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left t
  simpa only [sub_sub_cancel] using h.symm

private lemma ae_sub_pos_uIoc {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ r ∂volume.restrict (uIoc a b), 0 < b - r := by
  have hne : ∀ᵐ r ∂volume.restrict (uIoc a b), r ≠ b := ae_restrict_of_ae (ae_iff.mpr (by simp))
  filter_upwards [ae_restrict_mem measurableSet_uIoc, hne] with r hr hne'
  rw [uIoc_of_le hab] at hr
  exact sub_pos.mpr (lt_of_le_of_ne hr.2 hne')

private lemma ae_sub_pos_Icc {a b : ℝ} :
    ∀ᵐ r ∂volume.restrict (Icc a b), 0 < b - r := by
  have hne : ∀ᵐ r ∂volume.restrict (Icc a b), r ≠ b := ae_restrict_of_ae (ae_iff.mpr (by simp))
  filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with r hr hne'
  exact sub_pos.mpr (lt_of_le_of_ne hr.2 hne')

/-! ### Main Space-Time Temporal and Spatial Increment Bounds -/

/-- Sharp $O(h^2 (t - s)^{-3/2})$ temporal increment bound for `piecewiseHeatKernel` on $[0, s]$:
for $0 \le s < t$, $h \ge 0$, and $x \in \mathbb{R}$,
$$\int_0^s \int_{\mathbb{R}} \bigl(G(t + h - r, x, y) - G(t - r, x, y)\bigr)^2\,\mathrm{d}y\,
  \mathrm{d}r \le \frac{1}{8\sqrt{\pi}} \max\!\Bigl(\frac{\sqrt{a_2}}{a_1},
  \frac{\sqrt{a_1}}{a_2}\Bigr) (1 + \beta^2) h^2 (t - s)^{-3/2}.$$ -/
theorem integral_piecewiseHeatKernel_temporal_diff_sq_le {a₁ a₂ ρ₁ ρ₂ s t h : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hs : 0 ≤ s) (hst : s < t) (hh : 0 ≤ h) (x : ℝ) :
    (∫ r in (0 : ℝ)..s, ∫ y : ℝ,
        (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t + h - r) x y -
          piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t - r) x y) ^ 2) ≤
      (8 * Real.sqrt Real.pi)⁻¹ * max (Real.sqrt a₂ / a₁) (Real.sqrt a₁ / a₂) *
        (1 + (piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂) ^ 2) * h ^ 2 * (t - s) ^ (-(3 / 2 : ℝ)) := by
  set M := 2 * max (Real.sqrt a₂ / a₁) (Real.sqrt a₁ / a₂) *
    (1 + (piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂) ^ 2)
  have hg_int := (intervalIntegrable_std_temporal_diff hs hst hh).const_mul M
  have hf_int : IntervalIntegrable (fun r : ℝ ↦ ∫ y : ℝ,
      (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t + h - r) x y -
        piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t - r) x y) ^ 2) volume 0 s := by
    refine hg_int.mono_fun' (measurable_integral_piecewiseHeatKernel_diff_sq
      a₁ a₂ ρ₁ ρ₂ (t + h) t x x).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [uIoc_of_le hs] at hr
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact integral_piecewiseHeatKernel_temporal_diff_sq_le_std ha₁ ha₂ hρ₁ hρ₂
      (by linarith [hr.2]) (by linarith [hr.2]) x
  calc _ ≤ M * ∫ r in (0 : ℝ)..s, ∫ z : ℝ,
          (lineHeatKernel 1 (t + h - r) z - lineHeatKernel 1 (t - r) z) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hs hf_int hg_int fun r hr ↦
          integral_piecewiseHeatKernel_temporal_diff_sq_le_std ha₁ ha₂ hρ₁ hρ₂
            (by linarith [hr.2]) (by linarith [hr.2]) x
    _ ≤ M * ((16 * Real.sqrt Real.pi)⁻¹ * h ^ 2 * (t - s) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (integral_lineHeatKernel_temporal_diff_sq_le hs hst hh)
          (by positivity)
    _ = _ := by simp only [M]; ring

private lemma intervalIntegrable_piecewiseHeatKernel_diff_Icc {a₁ a₂ ρ₁ ρ₂ s t : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ ∫ z : ℝ,
      (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t - r) x z -
        piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s - r) x z) ^ 2) volume 0 s := by
  obtain ⟨C₂, hC₂, hsq⟩ := integral_piecewiseHeatKernel_sq_le_rpow ha₁ ha₂ hρ₁ hρ₂
  set K := C₂ * (2 * Real.sqrt Real.pi)⁻¹
  have hdom : IntervalIntegrable (fun r : ℝ ↦ 2 * K *
      ((t - r) ^ (-(1 / 2 : ℝ)) + (s - r) ^ (-(1 / 2 : ℝ)))) volume 0 s :=
    ((intervalIntegrable_sub_rpow_neg_half t 0 s).add
      (intervalIntegrable_sub_rpow_neg_half s 0 s)).const_mul _
  refine hdom.mono_fun'
    (measurable_integral_piecewiseHeatKernel_diff_sq a₁ a₂ ρ₁ ρ₂ t s x x).aestronglyMeasurable ?_
  filter_upwards [ae_sub_pos_uIoc hs] with r hus
  have hut : 0 < t - r := by linarith
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hi1 := integrable_piecewiseHeatKernel_sq ha₁ ha₂ hρ₁ hρ₂ hut x
  have hi2 := integrable_piecewiseHeatKernel_sq ha₁ ha₂ hρ₁ hρ₂ hus x
  have hsum : Integrable fun z : ℝ ↦ 2 * ((piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t - r) x z) ^ 2 +
      (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s - r) x z) ^ 2) := (hi1.add hi2).const_mul 2
  calc _ ≤ 2 * ((∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t - r) x z) ^ 2) +
          ∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s - r) x z) ^ 2) := by
        rw [← integral_add hi1 hi2, ← integral_const_mul]
        exact integral_mono (integrable_piecewiseHeatKernel_sub_sq ha₁ ha₂ hρ₁ hρ₂ x x) hsum
          fun z ↦ by
            nlinarith [sq_nonneg (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t - r) x z +
              piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s - r) x z)]
    _ ≤ 2 * (K * (t - r) ^ (-(1 / 2 : ℝ)) + K * (s - r) ^ (-(1 / 2 : ℝ))) := by
        gcongr
        · exact hsq (t - r) hut x
        · exact hsq (s - r) hus x
    _ = 2 * K * ((t - r) ^ (-(1 / 2 : ℝ)) + (s - r) ^ (-(1 / 2 : ℝ))) := by ring

/-- Uniform $O((t - s)^{1/2})$ temporal increment bound for `piecewiseHeatKernel` on $[0, s]$
($0 \le s \le t$, $x \in \mathbb{R}$). -/
theorem integral_piecewiseHeatKernel_temporal_increment_sq_Icc_le {a₁ a₂ ρ₁ ρ₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    ∃ C > 0, ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ x : ℝ,
      (∫ r in (0 : ℝ)..s, ∫ z : ℝ,
          (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t - r) x z -
            piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s - r) x z) ^ 2) ≤
        C * (t - s) ^ (1 / 2 : ℝ) := by
  set M := 2 * max (Real.sqrt a₂ / a₁) (Real.sqrt a₁ / a₂) *
    (1 + (piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂) ^ 2)
  have hsqrt2 : 0 < Real.sqrt 2 - 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  refine ⟨M * ((Real.sqrt 2 - 1) / Real.sqrt Real.pi), by positivity, fun s t hs hst x ↦ ?_⟩
  set h := t - s
  have hh : 0 ≤ h := sub_nonneg.mpr hst
  have ht_eq : t = s + h := by simp [h]
  rcases hh.eq_or_lt with hh0 | hhpos
  · have hts : t = s := by linarith
    simp only [hts, sub_self, zero_pow (by norm_num : 2 ≠ 0), integral_zero,
      intervalIntegral.integral_zero]
    positivity
  have hstd_int : IntervalIntegrable (fun r : ℝ ↦ M * ∫ z : ℝ,
      (lineHeatKernel 1 (s + h - r) z - lineHeatKernel 1 (s - r) z) ^ 2) volume 0 s := by
    have hdom : IntervalIntegrable (fun r : ℝ ↦ M * ((2 * Real.sqrt Real.pi)⁻¹ *
        ((s + h - r) ^ (-(1 / 2 : ℝ)) + (s - r) ^ (-(1 / 2 : ℝ))))) volume 0 s :=
      ((intervalIntegrable_sub_rpow_neg_half (s + h) 0 s).add
        (intervalIntegrable_sub_rpow_neg_half s 0 s)).const_mul _ |>.const_mul _
    refine hdom.mono_fun' ?_ ?_
    · have hm : Measurable fun r : ℝ ↦ M * ((2 * Real.sqrt Real.pi)⁻¹ *
          ((s + h - r) ^ (-(1 / 2 : ℝ)) + (s - r) ^ (-(1 / 2 : ℝ)) -
            2 * ((s + h - r + (s - r)) / 2) ^ (-(1 / 2 : ℝ)))) := by fun_prop
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [ae_sub_pos_uIoc hs] with r hu
      rw [integral_lineHeatKernel_temporal_diff_sq (by linarith) hu]
    · filter_upwards [ae_sub_pos_uIoc hs] with r hu
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)),
        integral_lineHeatKernel_temporal_diff_sq (by linarith) hu]
      gcongr
      linarith [Real.rpow_nonneg (by linarith : 0 ≤ (s + h - r + (s - r)) / 2) (-(1 / 2 : ℝ))]
  calc _ ≤ M * ∫ r in (0 : ℝ)..s, ∫ z : ℝ,
          (lineHeatKernel 1 (s + h - r) z - lineHeatKernel 1 (s - r) z) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_ae_restrict hs
          (intervalIntegrable_piecewiseHeatKernel_diff_Icc ha₁ ha₂ hρ₁ hρ₂ hs hst x) hstd_int ?_
        filter_upwards [ae_sub_pos_Icc] with r hu
        rw [ht_eq]
        exact integral_piecewiseHeatKernel_temporal_diff_sq_le_std ha₁ ha₂ hρ₁ hρ₂
          (by linarith) hu x
    _ ≤ M * (((Real.sqrt 2 - 1) / Real.sqrt Real.pi) * Real.sqrt h) :=
        mul_le_mul_of_nonneg_left (integral_lineHeatKernel_temporal_diff_sq_global_le hs hh)
          (by positivity)
    _ = M * ((Real.sqrt 2 - 1) / Real.sqrt Real.pi) * (t - s) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; ring

/-- Uniform $O((t - s)^{1/2})$ full temporal increment bound for `piecewiseHeatKernel` on $[0, t]$
($0 \le s \le t$, $x \in \mathbb{R}$). -/
theorem integral_piecewiseHeatKernel_temporal_increment_sq_le {a₁ a₂ ρ₁ ρ₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    ∃ C > 0, ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ x : ℝ,
      (∫ r in (0 : ℝ)..t, ∫ z : ℝ,
          (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t - r) x z -
            piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s - r) x z) ^ 2) ≤
        C * (t - s) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, hIcc⟩ :=
    integral_piecewiseHeatKernel_temporal_increment_sq_Icc_le ha₁ ha₂ hρ₁ hρ₂
  obtain ⟨C₂, hC₂, hsq⟩ := integral_piecewiseHeatKernel_sq_le_rpow ha₁ ha₂ hρ₁ hρ₂
  set K := C₂ * (2 * Real.sqrt Real.pi)⁻¹
  refine ⟨C₁ + 2 * K, by positivity, fun s t hs hst x ↦ ?_⟩
  have htail_dom : IntervalIntegrable (fun r : ℝ ↦ K * (t - r) ^ (-(1 / 2 : ℝ))) volume s t :=
    (intervalIntegrable_sub_rpow_neg_half t s t).const_mul K
  have htail_int : IntervalIntegrable (fun r : ℝ ↦ ∫ z : ℝ,
      (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t - r) x z -
        piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s - r) x z) ^ 2) volume s t := by
    refine htail_dom.mono_fun'
      (measurable_integral_piecewiseHeatKernel_diff_sq a₁ a₂ ρ₁ ρ₂ t s x x).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_sub_pos_uIoc hst] with r hr hu
    rw [uIoc_of_le hst] at hr
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    simp_rw [piecewiseHeatKernel_of_nonpos (by linarith [hr.1] : s - r ≤ 0), sub_zero]
    exact hsq (t - r) hu x
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_piecewiseHeatKernel_diff_Icc ha₁ ha₂ hρ₁ hρ₂ hs hst x) htail_int]
  have htail_le : (∫ r in s..t, ∫ z : ℝ,
        (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t - r) x z -
          piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s - r) x z) ^ 2) ≤
      2 * K * (t - s) ^ (1 / 2 : ℝ) := by
    calc _ ≤ ∫ r in s..t, K * (t - r) ^ (-(1 / 2 : ℝ)) := by
          refine intervalIntegral.integral_mono_ae_restrict hst htail_int htail_dom ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc, ae_sub_pos_Icc] with r hr hu
          simp_rw [piecewiseHeatKernel_of_nonpos (by linarith [hr.1] : s - r ≤ 0), sub_zero]
          exact hsq (t - r) hu x
      _ = K * ∫ r in s..t, (t - r) ^ (-(1 / 2 : ℝ)) := intervalIntegral.integral_const_mul _ _
      _ = 2 * K * (t - s) ^ (1 / 2 : ℝ) := by
          rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-(1 / 2 : ℝ))) t, sub_self,
            integral_rpow (Or.inl (by norm_num))]
          norm_num; ring
  linarith [hIcc s t hs hst x]

private lemma integral_piecewiseHeatKernel_spatial_diff_sq_le_std {a₁ a₂ ρ₁ ρ₂ u : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hu : 0 < u) (x y : ℝ) :
    (∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z -
        piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u y z) ^ 2) ≤
      2 * max (Real.sqrt a₂ / a₁) (Real.sqrt a₁ / a₂) *
        ((∫ w : ℝ, (lineHeatKernel 1 u (w - piecewiseCoord a₁ a₂ x) -
            lineHeatKernel 1 u (w - piecewiseCoord a₁ a₂ y)) ^ 2) +
          2 * (piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂) ^ 2 *
            ∫ w : ℝ, (lineHeatKernel 1 u (w - (-|piecewiseCoord a₁ a₂ x|)) -
              lineHeatKernel 1 u (w - (-|piecewiseCoord a₁ a₂ y|))) ^ 2) := by
  set fx := piecewiseCoord a₁ a₂ x
  set fy := piecewiseCoord a₁ a₂ y
  set β := piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂
  have hE1_int := integrable_comp_piecewiseCoord ha₁ ha₂
    (integrable_lineHeatKernel_sub_sq hu hu fx fy)
  have hE2_base : Integrable fun w : ℝ ↦
      (lineHeatKernel 1 u (w + |fx|) - lineHeatKernel 1 u (w + |fy|)) ^ 2 := by
    simpa [sub_neg_eq_add] using integrable_lineHeatKernel_sub_sq hu hu (-|fx|) (-|fy|)
  have hE2_int := integrable_comp_abs_piecewiseCoord ha₁ ha₂ hE2_base
  have hdom := (hE1_int.add (hE2_int.const_mul (β ^ 2))).const_mul (2 * max a₁⁻¹ a₂⁻¹)
  have hI1 := integral_comp_piecewiseCoord_le ha₁ ha₂
    (integrable_lineHeatKernel_sub_sq hu hu fx fy) fun _ ↦ sq_nonneg _
  have hI2 : (∫ z : ℝ, (lineHeatKernel 1 u (|piecewiseCoord a₁ a₂ z| + |fx|) -
        lineHeatKernel 1 u (|piecewiseCoord a₁ a₂ z| + |fy|)) ^ 2) ≤
      2 * max (Real.sqrt a₁) (Real.sqrt a₂) *
        ∫ w : ℝ, (lineHeatKernel 1 u (w - (-|fx|)) - lineHeatKernel 1 u (w - (-|fy|))) ^ 2 := by
    rw [integral_comp_abs_piecewiseCoord ha₁ ha₂ hE2_base]
    have hset : (∫ w in Ioi (0 : ℝ), (lineHeatKernel 1 u (w + |fx|) -
          lineHeatKernel 1 u (w + |fy|)) ^ 2) ≤
        ∫ w : ℝ, (lineHeatKernel 1 u (w - (-|fx|)) - lineHeatKernel 1 u (w - (-|fy|))) ^ 2 := by
      simpa only [sub_neg_eq_add] using
        setIntegral_le_integral hE2_base (.of_forall fun _ ↦ sq_nonneg _)
    have hsum : Real.sqrt a₁ + Real.sqrt a₂ ≤ 2 * max (Real.sqrt a₁) (Real.sqrt a₂) := by
      linarith [le_max_left (Real.sqrt a₁) (Real.sqrt a₂),
        le_max_right (Real.sqrt a₁) (Real.sqrt a₂)]
    exact mul_le_mul hsum hset (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _)
      (by positivity)
  calc _ ≤ 2 * max a₁⁻¹ a₂⁻¹ *
          ((∫ z : ℝ, (lineHeatKernel 1 u (piecewiseCoord a₁ a₂ z - fx) -
              lineHeatKernel 1 u (piecewiseCoord a₁ a₂ z - fy)) ^ 2) +
            β ^ 2 * ∫ z : ℝ, (lineHeatKernel 1 u (|piecewiseCoord a₁ a₂ z| + |fx|) -
              lineHeatKernel 1 u (|piecewiseCoord a₁ a₂ z| + |fy|)) ^ 2) := by
        rw [← integral_const_mul, ← integral_add hE1_int (hE2_int.const_mul _),
          ← integral_const_mul]
        exact integral_mono (integrable_piecewiseHeatKernel_sub_sq ha₁ ha₂ hρ₁ hρ₂ x y) hdom
          (sq_piecewiseHeatKernel_sub_le ha₁ ha₂ hu hu x y)
    _ ≤ 2 * max a₁⁻¹ a₂⁻¹ *
          (max (Real.sqrt a₁) (Real.sqrt a₂) *
              (∫ w : ℝ, (lineHeatKernel 1 u (w - fx) - lineHeatKernel 1 u (w - fy)) ^ 2) +
            β ^ 2 * (2 * max (Real.sqrt a₁) (Real.sqrt a₂) *
              ∫ w : ℝ, (lineHeatKernel 1 u (w - (-|fx|)) -
                lineHeatKernel 1 u (w - (-|fy|))) ^ 2)) := by gcongr
    _ = 2 * (max a₁⁻¹ a₂⁻¹ * max (Real.sqrt a₁) (Real.sqrt a₂)) *
          ((∫ w : ℝ, (lineHeatKernel 1 u (w - fx) - lineHeatKernel 1 u (w - fy)) ^ 2) +
            2 * β ^ 2 * ∫ w : ℝ, (lineHeatKernel 1 u (w - (-|fx|)) -
              lineHeatKernel 1 u (w - (-|fy|))) ^ 2) := by ring
    _ = _ := by rw [max_inv_mul_max_sqrt ha₁ ha₂]

/-- Uniform $O(|x - y|)$ spatial increment bound for `piecewiseHeatKernel` on $[0, t]$:
there exists $C > 0$, depending only on $a_1, a_2, \rho_1, \rho_2$, such that for all $t \ge 0$
and all $x, y \in \mathbb{R}$,
$$\int_0^t \int_{\mathbb{R}} \bigl(G(t - r, x, z) - G(t - r, y, z)\bigr)^2\,\mathrm{d}z\,\mathrm{d}r
  \le C |x - y|.$$ -/
theorem integral_piecewiseHeatKernel_spatial_diff_sq_le {a₁ a₂ ρ₁ ρ₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ x y : ℝ,
      (∫ r in (0 : ℝ)..t, ∫ z : ℝ,
          (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t - r) x z -
            piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t - r) y z) ^ 2) ≤
        C * |x - y| := by
  set M := 2 * max (Real.sqrt a₂ / a₁) (Real.sqrt a₁ / a₂)
  set β := piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂
  set L := max (Real.sqrt a₁)⁻¹ (Real.sqrt a₂)⁻¹
  refine ⟨M * (1 + 2 * β ^ 2) * (5 / (2 * Real.sqrt Real.pi)) * L, by positivity,
    fun t ht x y ↦ ?_⟩
  set fx := piecewiseCoord a₁ a₂ x
  set fy := piecewiseCoord a₁ a₂ y
  have h1_int : IntervalIntegrable (fun u : ℝ ↦ ∫ w : ℝ,
      (lineHeatKernel 1 u (w - fx) - lineHeatKernel 1 u (w - fy)) ^ 2) volume 0 t := by
    refine (intervalIntegrable_spatial_std ht |fx - fy|).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le ht] at hu
    rw [integral_lineHeatKernel_spatial_diff_sq hu.1, sq_abs]
  have h2_int : IntervalIntegrable (fun u : ℝ ↦ ∫ w : ℝ,
      (lineHeatKernel 1 u (w - (-|fx|)) - lineHeatKernel 1 u (w - (-|fy|))) ^ 2) volume 0 t := by
    refine (intervalIntegrable_spatial_std ht |-|fx| - (-|fy|)|).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le ht] at hu
    rw [integral_lineHeatKernel_spatial_diff_sq hu.1, sq_abs]
  have hg_int : IntervalIntegrable (fun r : ℝ ↦ M *
      ((∫ w : ℝ, (lineHeatKernel 1 (t - r) (w - fx) - lineHeatKernel 1 (t - r) (w - fy)) ^ 2) +
        2 * β ^ 2 * ∫ w : ℝ, (lineHeatKernel 1 (t - r) (w - (-|fx|)) -
          lineHeatKernel 1 (t - r) (w - (-|fy|))) ^ 2)) volume 0 t := by
    have hcomp := (((h1_int.add (h2_int.const_mul (2 * β ^ 2))).const_mul M).comp_sub_left t).symm
    simpa only [sub_self, sub_zero] using hcomp
  have hf_int : IntervalIntegrable (fun r : ℝ ↦ ∫ z : ℝ,
      (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t - r) x z -
        piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t - r) y z) ^ 2) volume 0 t := by
    refine hg_int.mono_fun'
      (measurable_integral_piecewiseHeatKernel_diff_sq a₁ a₂ ρ₁ ρ₂ t t x y).aestronglyMeasurable ?_
    filter_upwards [ae_sub_pos_uIoc ht] with r hu
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact integral_piecewiseHeatKernel_spatial_diff_sq_le_std ha₁ ha₂ hρ₁ hρ₂ hu x y
  have hlip1 : |fx - fy| ≤ L * |x - y| := abs_piecewiseCoord_sub_le ha₁ ha₂ x y
  have hlip2 : |-|fx| - (-|fy|)| ≤ L * |x - y| := by
    rw [show -|fx| - (-|fy|) = |fy| - |fx| by ring, abs_sub_comm]
    exact (abs_abs_sub_abs_le_abs_sub fx fy).trans hlip1
  calc _ ≤ ∫ r in (0 : ℝ)..t, M *
          ((∫ w : ℝ, (lineHeatKernel 1 (t - r) (w - fx) -
              lineHeatKernel 1 (t - r) (w - fy)) ^ 2) +
            2 * β ^ 2 * ∫ w : ℝ, (lineHeatKernel 1 (t - r) (w - (-|fx|)) -
              lineHeatKernel 1 (t - r) (w - (-|fy|))) ^ 2) := by
        refine intervalIntegral.integral_mono_ae_restrict ht hf_int hg_int ?_
        filter_upwards [ae_sub_pos_Icc] with r hu
        exact integral_piecewiseHeatKernel_spatial_diff_sq_le_std ha₁ ha₂ hρ₁ hρ₂ hu x y
    _ = M * ((∫ u in (0 : ℝ)..t, ∫ w : ℝ,
            (lineHeatKernel 1 u (w - fx) - lineHeatKernel 1 u (w - fy)) ^ 2) +
          2 * β ^ 2 * ∫ u in (0 : ℝ)..t, ∫ w : ℝ,
            (lineHeatKernel 1 u (w - (-|fx|)) - lineHeatKernel 1 u (w - (-|fy|))) ^ 2) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun u ↦
            (∫ w : ℝ, (lineHeatKernel 1 u (w - fx) - lineHeatKernel 1 u (w - fy)) ^ 2) +
            2 * β ^ 2 * ∫ w : ℝ, (lineHeatKernel 1 u (w - (-|fx|)) -
              lineHeatKernel 1 u (w - (-|fy|))) ^ 2) t,
          sub_self, sub_zero,
          intervalIntegral.integral_add h1_int (h2_int.const_mul _),
          intervalIntegral.integral_const_mul]
    _ ≤ M * ((5 / (2 * Real.sqrt Real.pi)) * |fx - fy| +
          2 * β ^ 2 * ((5 / (2 * Real.sqrt Real.pi)) * |-|fx| - (-|fy|)|)) := by
        gcongr
        · exact integral_lineHeatKernel_spatial_diff_sq_le ht fx fy
        · exact integral_lineHeatKernel_spatial_diff_sq_le ht (-|fx|) (-|fy|)
    _ ≤ M * ((5 / (2 * Real.sqrt Real.pi)) * (L * |x - y|) +
          2 * β ^ 2 * ((5 / (2 * Real.sqrt Real.pi)) * (L * |x - y|))) := by gcongr
    _ = M * (1 + 2 * β ^ 2) * (5 / (2 * Real.sqrt Real.pi)) * L * |x - y| := by ring

end TauCeti.PDE
