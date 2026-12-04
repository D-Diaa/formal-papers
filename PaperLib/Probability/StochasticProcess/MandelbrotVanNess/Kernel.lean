module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mandelbrot–Van Ness, Riemann–Liouville, and Smooth Past Kernels in $L^2(\mathbb{R})$

This module develops the deterministic $L^2(\mathbb{R})$ kernel theory underlying the
Mandelbrot–Van Ness representation of fractional Brownian motion, the Riemann–Liouville fractional
process, and the conditional past–middle–future decomposition $B = X + Y + Z$ for Hurst parameter
$H \in (0, 1)$:

1. **Mandelbrot–Van Ness kernel** `mvnKernel H t s = (t - s)_+^{H - 1/2} - (-s)_+^{H - 1/2}`:
   $L^2(\mathbb{R})$ membership for all $t \in \mathbb{R}$, positivity of the variance constant
   `mvnVarianceConst H` (with lower bound $(2H)^{-1} \le a_H$), exact increment norm identity
   $\int (K_H(t, u) - K_H(s, u))^2 \, du = a_H |t - s|^{2H}$, and exact covariance inner product.
2. **Riemann–Liouville kernel** `rlKernel H v r u = 1_{(v, r)}(u) (r - u)^{H - 1/2}`:
   $L^2(\mathbb{R})$ membership, exact variance $(r - v)^{2H} / (2H)$, increment domination by the
   Mandelbrot–Van Ness increment variance for all $r_1, r_2 \in \mathbb{R}$, shift invariance, and
   self-similar scaling.
3. **Past, middle, and derivative kernels** `mvnPastKernel`, `mvnMidKernel`, `mvnPastDerivKernel`,
   `mvnPastDeriv2Kernel`: exact $L^2(\mathbb{R})$ decompositions, closed-form $L^2$ norms
   matching $(r - v)^{2H - 2}$ and $(r - v)^{2H - 4}$, local Lipschitz regularity in
   $L^2(\mathbb{R})$, and Bochner integral fundamental theorem of calculus identities in
   `Lp ℝ 2 volume`.

## Main declarations

* `ProbabilityTheory.mvnKernel`, `ProbabilityTheory.mvnKernel_def`,
  `ProbabilityTheory.mvnKernel_apply`, `ProbabilityTheory.mvnKernel_zero`,
  `ProbabilityTheory.mvnKernel_of_nonneg`, `ProbabilityTheory.mvnKernel_sub_comp_add`,
  `ProbabilityTheory.mvnKernel_mul_of_pos`, `ProbabilityTheory.memLp_mvnKernel`,
  `ProbabilityTheory.mvnKernelLp`, `ProbabilityTheory.coeFn_mvnKernelLp`,
  `ProbabilityTheory.mvnKernelLp_zero`, `ProbabilityTheory.mvnKernelLp_ae_eq_zero_Ioi`:
  Mandelbrot–Van Ness kernel and its $L^2(\mathbb{R})$ embedding.
* `ProbabilityTheory.mvnVarianceConst`, `ProbabilityTheory.mvnVarianceConst_def`,
  `ProbabilityTheory.one_div_two_mul_le_mvnVarianceConst`,
  `ProbabilityTheory.mvnVarianceConst_pos`, `ProbabilityTheory.integral_mvnKernel_sq`,
  `ProbabilityTheory.integral_mvnKernel_sub_sq`, `ProbabilityTheory.integral_mvnKernel_mul`,
  `ProbabilityTheory.norm_mvnKernelLp_sq`, `ProbabilityTheory.norm_mvnKernelLp_sub_sq`,
  `ProbabilityTheory.inner_mvnKernelLp`: Mandelbrot–Van Ness variance constant and $L^2$ inner
  product formulas.
* `ProbabilityTheory.rlKernel`, `ProbabilityTheory.rlKernel_def`,
  `ProbabilityTheory.rlKernel_apply`, `ProbabilityTheory.rlKernel_of_le`,
  `ProbabilityTheory.rlKernel_add`, `ProbabilityTheory.rlKernel_mul_of_pos`,
  `ProbabilityTheory.memLp_rlKernel`, `ProbabilityTheory.rlKernelLp`,
  `ProbabilityTheory.coeFn_rlKernelLp`, `ProbabilityTheory.rlKernelLp_of_le`,
  `ProbabilityTheory.rlKernelLp_ae_eq_zero_Iic`, `ProbabilityTheory.rlKernelLp_ae_eq_zero_Ioi`,
  `ProbabilityTheory.integral_rlKernel_sq`, `ProbabilityTheory.norm_rlKernelLp_sq`,
  `ProbabilityTheory.integral_rlKernel_sub_sq_le`, `ProbabilityTheory.norm_rlKernelLp_sub_sq_le`,
  `ProbabilityTheory.inner_rlKernelLp_add`, `ProbabilityTheory.inner_rlKernelLp_scale`:
  Riemann–Liouville kernel, exact variance, increment domination, shift, and scaling.
* `ProbabilityTheory.mvnPastKernel`, `ProbabilityTheory.mvnMidKernel`,
  `ProbabilityTheory.mvnPastDerivKernel`, `ProbabilityTheory.mvnPastDeriv2Kernel`,
  `ProbabilityTheory.mvnPastKernelLp`, `ProbabilityTheory.mvnMidKernelLp`,
  `ProbabilityTheory.mvnPastDerivKernelLp`, `ProbabilityTheory.mvnPastDeriv2KernelLp`,
  `ProbabilityTheory.mvnPastKernelLp_ae_eq_zero_Ioi`,
  `ProbabilityTheory.mvnMidKernelLp_ae_eq_zero_Iic`,
  `ProbabilityTheory.mvnMidKernelLp_ae_eq_zero_Ioi`,
  `ProbabilityTheory.mvnPastKernelLp_add_mvnMidKernelLp`,
  `ProbabilityTheory.mvnPastKernelLp_add_rlKernelLp`,
  `ProbabilityTheory.mvnMidKernelLp_add_rlKernelLp`,
  `ProbabilityTheory.norm_mvnMidKernelLp_sq`,
  `ProbabilityTheory.norm_mvnPastDerivKernelLp_sq`,
  `ProbabilityTheory.norm_mvnPastDeriv2KernelLp_sq`,
  `ProbabilityTheory.norm_mvnPastDerivKernelLp_sub_le`,
  `ProbabilityTheory.norm_mvnPastDeriv2KernelLp_sub_le`,
  `ProbabilityTheory.continuousOn_mvnPastDerivKernelLp`,
  `ProbabilityTheory.continuousOn_mvnPastDeriv2KernelLp`,
  `ProbabilityTheory.intervalIntegral_mvnPastDeriv2KernelLp`,
  `ProbabilityTheory.intervalIntegral_mvnPastDerivKernelLp`: past/middle/derivative kernels,
  exact $L^2$ norms, Lipschitz bounds, and $L^2(\mathbb{R})$ Bochner FTC identities.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### Elementary power-function integral and MVT helpers -/

section Helpers

private lemma abs_rpow_sub_rpow_le {α x y : ℝ} (hα : α < 1) (hx : 0 < x) (hxy : x ≤ y) :
    |y ^ α - x ^ α| ≤ |α| * x ^ (α - 1) * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun z : ℝ ↦ z ^ α) (Icc x y) := fun z hz ↦
      (Real.continuousAt_rpow_const z α (Or.inl (hx.trans_le hz.1).ne')).continuousWithinAt
    have hderiv : ∀ z ∈ Ioo x y, HasDerivAt (fun w : ℝ ↦ w ^ α) (α * z ^ (α - 1)) z :=
      fun z hz ↦ Real.hasDerivAt_rpow_const (p := α) (Or.inl (hx.trans hz.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun w : ℝ ↦ w ^ α) _ hlt hcont hderiv
    have hyx : 0 < y - x := sub_pos.mpr hlt
    have hdiff : y ^ α - x ^ α = α * c ^ (α - 1) * (y - x) :=
      ((eq_div_iff hyx.ne').mp hslope).symm
    rw [hdiff, abs_mul, abs_mul, abs_of_pos hyx,
      abs_of_pos (Real.rpow_pos_of_pos (hx.trans hc.1) _)]
    have hpow : c ^ (α - 1) ≤ x ^ (α - 1) := by
      have hpos : 0 < 1 - α := sub_pos.mpr hα
      rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (hx.trans hc.1).le, Real.rpow_neg hx.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le hc.1.le hpos.le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (abs_nonneg α)) hyx.le

private lemma integrableOn_Iic_sub_rpow {p v r : ℝ} (hp : p < -1) (hvr : v < r) :
    IntegrableOn (fun θ : ℝ ↦ (r - θ) ^ p) (Iic v) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ p) (Ioi (r - v)) :=
    integrableOn_Ioi_rpow_of_lt hp (sub_pos.mpr hvr)
  have h2 : IntegrableOn (fun θ : ℝ ↦ (r - θ) ^ p) (Iio v) := by
    have hpre : (fun θ : ℝ ↦ r - θ) ⁻¹' Ioi (r - v) = Iio v := by
      ext θ; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
    have := (Measure.measurePreserving_sub_left (volume : Measure ℝ) r).integrableOn_comp_preimage
      (Homeomorph.subLeft r).measurableEmbedding (f := fun u : ℝ ↦ u ^ p) (s := Ioi (r - v))
    rw [hpre] at this
    exact this.mpr h1
  exact h2.congr_set_ae Iio_ae_eq_Iic.symm

private lemma integral_Iic_sub_rpow {p v r : ℝ} (hp : p < -1) (hvr : v < r) :
    ∫ θ in Iic v, (r - θ) ^ p = -(r - v) ^ (p + 1) / (p + 1) := by
  rw [← setIntegral_congr_set Iio_ae_eq_Iic]
  have hpre : (fun θ : ℝ ↦ r - θ) ⁻¹' Ioi (r - v) = Iio v := by
    ext θ; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) r
  have hchg := hmp.setIntegral_preimage_emb (Homeomorph.subLeft r).measurableEmbedding
    (fun u : ℝ ↦ u ^ p) (Ioi (r - v))
  rw [hpre] at hchg
  rw [hchg, integral_Ioi_rpow_of_lt hp (sub_pos.mpr hvr)]

private lemma integral_Ioo_sub_rpow {p v r : ℝ} (hp : -1 < p) (hvr : v ≤ r) :
    ∫ u in Ioo v r, (r - u) ^ p = (r - v) ^ (p + 1) / (p + 1) := by
  rcases hvr.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  · rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hlt.le,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ p) r, sub_self,
      integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]

private lemma integrableOn_Ioo_sub_rpow {p v r : ℝ} (hp : -1 < p) :
    IntegrableOn (fun u : ℝ ↦ (r - u) ^ p) (Ioo v r) := by
  rcases le_or_gt r v with hrv | hvr
  · rw [Ioo_eq_empty (not_lt.mpr hrv)]; exact integrableOn_empty
  · have hpre : (fun u : ℝ ↦ r - u) ⁻¹' Ioo 0 (r - v) = Ioo v r := by
      ext u; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
        linarith
    have h1 : IntegrableOn (fun x : ℝ ↦ x ^ p) (Ioo 0 (r - v)) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (s := p) (t := r - v) (sub_pos.mpr hvr)).mpr hp
    have := (Measure.measurePreserving_sub_left (volume : Measure ℝ) r).integrableOn_comp_preimage
      (Homeomorph.subLeft r).measurableEmbedding (f := fun x : ℝ ↦ x ^ p) (s := Ioo 0 (r - v))
    rw [hpre] at this
    exact this.mpr h1

private lemma memLp_two_of_integrable_sq {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hsq : Integrable (fun u : ℝ ↦ (f u) ^ 2)) : MemLp f 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable]
  exact hsq

private lemma norm_toLp_sq_eq_integral_sq {f : ℝ → ℝ} (hf : MemLp f 2 (volume : Measure ℝ)) :
    ‖hf.toLp f‖ ^ 2 = ∫ u : ℝ, (f u) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with u hu
  rw [hu]; simp [sq]

end Helpers

/-! ### Mandelbrot–Van Ness kernel and $L^2(\mathbb{R})$ covariance identities -/

section MvnKernel

/-- The **Mandelbrot–Van Ness fractional Brownian motion kernel**:
`mvnKernel H t s = (t - s)_+ ^ (H - 1 / 2) - (-s)_+ ^ (H - 1 / 2)` for `H, t, s : ℝ`. -/
@[expose] def mvnKernel (H t s : ℝ) : ℝ :=
  (if s < t then (t - s) ^ (H - 1 / 2) else 0) - (if s < 0 then (-s) ^ (H - 1 / 2) else 0)

/-- Definitional expansion of `mvnKernel`. -/
theorem mvnKernel_def (H : ℝ) :
    mvnKernel H = fun t s : ℝ ↦
      (if s < t then (t - s) ^ (H - 1 / 2) else 0) - (if s < 0 then (-s) ^ (H - 1 / 2) else 0) :=
  rfl

/-- Pointwise evaluation formula for `mvnKernel`. -/
@[grind =]
theorem mvnKernel_apply (H t s : ℝ) :
    mvnKernel H t s =
      (if s < t then (t - s) ^ (H - 1 / 2) else 0) - (if s < 0 then (-s) ^ (H - 1 / 2) else 0) :=
  rfl

/-- At `t = 0`, `mvnKernel H 0 s = 0` for all `s : ℝ`. -/
@[simp, grind =]
theorem mvnKernel_zero (H s : ℝ) : mvnKernel H 0 s = 0 := by
  simp [mvnKernel_apply]

/-- For nonnegative `t ≥ 0`, `mvnKernel H t s` agrees with the one-sided form
`if s < t then (t - s) ^ (H - 1 / 2) - (if s < 0 then (-s) ^ (H - 1 / 2) else 0) else 0`. -/
theorem mvnKernel_of_nonneg {H t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    mvnKernel H t s =
      if s < t then (t - s) ^ (H - 1 / 2) - (if s < 0 then (-s) ^ (H - 1 / 2) else 0) else 0 := by
  simp only [mvnKernel_apply]
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · exact absurd (lt_of_lt_of_le h3 ht) h1
  · simp

/-- For `0 ≤ s` and `s < t`, `mvnKernel H t s = (t - s) ^ (H - 1 / 2)`. -/
theorem mvnKernel_of_nonneg_of_lt {H t s : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    mvnKernel H t s = (t - s) ^ (H - 1 / 2) := by
  simp [mvnKernel_apply, hst, not_lt.mpr hs]

/-- For `0 ≤ s` and `t ≤ s`, `mvnKernel H t s = 0`. -/
theorem mvnKernel_of_ge_of_nonneg {H t s : ℝ} (hts : t ≤ s) (hs : 0 ≤ s) :
    mvnKernel H t s = 0 := by
  simp [mvnKernel_apply, not_lt.mpr hts, not_lt.mpr hs]

/-- Shift-difference identity for `mvnKernel`:
`mvnKernel H t (u + s) - mvnKernel H s (u + s) = mvnKernel H (t - s) u`. -/
theorem mvnKernel_sub_comp_add (H s t u : ℝ) :
    mvnKernel H t (u + s) - mvnKernel H s (u + s) = mvnKernel H (t - s) u := by
  simp only [mvnKernel_apply, sub_sub_sub_cancel_right]
  have h1 : (u + s < t) ↔ (u < t - s) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h2 : (u + s < s) ↔ (u < 0) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp only [h1, h2]
  congr 1
  · split_ifs
    · congr 1; ring
    · rfl
  · split_ifs
    · congr 1; ring
    · rfl

/-- Reflection-shift identity for `mvnKernel`: `mvnKernel H (-t) (u - t) = - mvnKernel H t u`. -/
theorem mvnKernel_neg_comp_sub (H t u : ℝ) :
    mvnKernel H (-t) (u - t) = -mvnKernel H t u := by
  have h := mvnKernel_sub_comp_add H t 0 (u - t)
  simp only [mvnKernel_zero, zero_sub, sub_add_cancel] at h
  linarith

/-- Positive scaling identity for `mvnKernel`: for `0 < c`,
`mvnKernel H (c * t) (c * s) = c ^ (H - 1 / 2) * mvnKernel H t s`. -/
theorem mvnKernel_mul_of_pos {c : ℝ} (hc : 0 < c) (H t s : ℝ) :
    mvnKernel H (c * t) (c * s) = c ^ (H - 1 / 2) * mvnKernel H t s := by
  simp only [mvnKernel_apply, mul_sub]
  have h1 : (c * s < c * t) ↔ (s < t) := mul_lt_mul_iff_right₀ hc
  have h2 : (c * s < 0) ↔ (s < 0) := by
    simpa [mul_zero] using (mul_lt_mul_iff_right₀ hc (b := s) (c := 0))
  simp only [h1, h2]
  congr 1
  · split_ifs with hst
    · rw [← mul_sub, Real.mul_rpow hc.le (sub_nonneg.mpr hst.le)]
    · rw [mul_zero]
  · split_ifs with hs
    · rw [show -(c * s) = c * (-s) by ring, Real.mul_rpow hc.le (by linarith)]
    · rw [mul_zero]

/-- `mvnKernel H t` is measurable for all `H, t : ℝ`. -/
theorem measurable_mvnKernel (H t : ℝ) : Measurable (mvnKernel H t) := by
  unfold mvnKernel
  exact (Measurable.ite measurableSet_Iio ((measurable_const.sub measurable_id).pow_const _)
    measurable_const).sub
    (Measurable.ite measurableSet_Iio (measurable_id.neg.pow_const _) measurable_const)

private lemma integrable_mvnKernel_one_sq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    Integrable (fun u : ℝ ↦ (mvnKernel H 1 u) ^ 2) := by
  have hmeas : Measurable (fun u : ℝ ↦ (mvnKernel H 1 u) ^ 2) :=
    (measurable_mvnKernel H 1).pow_const 2
  rw [← integrableOn_univ]
  have huniv : (univ : Set ℝ) = (Iic (-1) ∪ Ioo (-1) 0) ∪ (Ico 0 1 ∪ Ici 1) := by
    ext u
    simp only [mem_univ, mem_union, mem_Iic, mem_Ioo, mem_Ico, mem_Ici, true_iff]
    by_cases h1 : u ≤ -1
    · exact Or.inl (Or.inl h1)
    · push Not at h1
      by_cases h2 : u < 0
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · push Not at h2
        by_cases h3 : u < 1
        · exact Or.inr (Or.inl ⟨h2, h3⟩)
        · push Not at h3; exact Or.inr (Or.inr h3)
  rw [huniv]
  refine (IntegrableOn.union ?_ ?_).union (IntegrableOn.union ?_ ?_)
  · have hdom : IntegrableOn (fun u : ℝ ↦ (H - 1 / 2) ^ 2 * (0 - u) ^ (2 * H - 3)) (Iic (-1)) :=
      (integrableOn_Iic_sub_rpow (p := 2 * H - 3) (v := -1) (r := 0) (by linarith)
        (by norm_num)).const_mul _
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    have hu_neg : u < 0 := lt_of_le_of_lt hu (by norm_num)
    have hu_lt1 : u < 1 := lt_trans hu_neg zero_lt_one
    rw [Real.norm_of_nonneg (sq_nonneg _), mvnKernel_apply, ite_eq_left hu_lt1, ite_eq_left hu_neg]
    have hmvt := abs_rpow_sub_rpow_le (α := H - 1 / 2) (x := -u) (y := 1 - u)
      (by linarith) (by linarith) (by linarith)
    rw [show 1 - u - (-u) = 1 by ring, mul_one, show H - 1 / 2 - 1 = H - 3 / 2 by ring] at hmvt
    have hsq : ((1 - u) ^ (H - 1 / 2) - (-u) ^ (H - 1 / 2)) ^ 2 ≤
        (|H - 1 / 2| * (-u) ^ (H - 3 / 2)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hmvt 2
    refine hsq.trans_eq ?_
    rw [mul_pow, sq_abs, ← Real.rpow_natCast ((-u) ^ (H - 3 / 2)) 2,
      ← Real.rpow_mul (by linarith), show (H - 3 / 2) * ((2 : ℕ) : ℝ) = 2 * H - 3 by norm_num; ring,
      zero_sub]
  · have h1 : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (2 * H - 1)) (Ioo (-1) 0) :=
      (integrableOn_Ioo_sub_rpow (p := 2 * H - 1) (v := -1) (r := 1) (by linarith)).mono_set
        (fun u hu ↦ ⟨hu.1, hu.2.trans zero_lt_one⟩)
    have h2 : IntegrableOn (fun u : ℝ ↦ (0 - u) ^ (2 * H - 1)) (Ioo (-1) 0) :=
      integrableOn_Ioo_sub_rpow (p := 2 * H - 1) (v := -1) (r := 0) (by linarith)
    refine ((h1.const_mul 2).add (h2.const_mul 2)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu_lt1 : u < 1 := hu.2.trans zero_lt_one
    rw [Real.norm_of_nonneg (sq_nonneg _), mvnKernel_apply, ite_eq_left hu_lt1, ite_eq_left hu.2]
    have hineq : ((1 - u) ^ (H - 1 / 2) - (-u) ^ (H - 1 / 2)) ^ 2 ≤
        2 * ((1 - u) ^ (H - 1 / 2)) ^ 2 + 2 * ((-u) ^ (H - 1 / 2)) ^ 2 := by
      nlinarith [sq_nonneg ((1 - u) ^ (H - 1 / 2) + (-u) ^ (H - 1 / 2))]
    refine hineq.trans_eq ?_
    simp only [Pi.add_apply, zero_sub]
    rw [← Real.rpow_natCast ((1 - u) ^ _) 2, ← Real.rpow_mul (by linarith),
      ← Real.rpow_natCast ((-u) ^ _) 2, ← Real.rpow_mul (by linarith [hu.2]),
      show (H - 1 / 2) * ((2 : ℕ) : ℝ) = 2 * H - 1 by norm_num; ring]
  · refine ((integrableOn_Ioo_sub_rpow (p := 2 * H - 1) (v := 0) (r := 1) (by linarith)).congr_fun
      (fun u hu ↦ ?_) measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ico.symm
    rw [mvnKernel_of_nonneg_of_lt hu.1.le hu.2, ← Real.rpow_natCast ((1 - u) ^ _) 2,
      ← Real.rpow_mul (by linarith [hu.2]),
      show (H - 1 / 2) * ((2 : ℕ) : ℝ) = 2 * H - 1 by norm_num; ring]
  · refine (integrableOn_zero (μ := (volume : Measure ℝ)) (s := Ici 1)).congr_fun
      (fun u hu ↦ ?_) measurableSet_Ici
    rw [mvnKernel_of_ge_of_nonneg hu (zero_le_one.trans hu), zero_pow two_ne_zero]

/-- The **Mandelbrot–Van Ness variance constant**
`mvnVarianceConst H = ∫ u, (mvnKernel H 1 u) ^ 2`. -/
@[expose] def mvnVarianceConst (H : ℝ) : ℝ := ∫ u : ℝ, (mvnKernel H 1 u) ^ 2

/-- Definitional formula for `mvnVarianceConst`. -/
theorem mvnVarianceConst_def (H : ℝ) :
    mvnVarianceConst H = ∫ u : ℝ, (mvnKernel H 1 u) ^ 2 := rfl

/-- Quantitative lower bound `(2 * H)⁻¹ ≤ mvnVarianceConst H` for `0 < H < 1`, obtained by
restricting the defining integral to `(0, 1)`. -/
theorem one_div_two_mul_le_mvnVarianceConst {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    1 / (2 * H) ≤ mvnVarianceConst H := by
  have hint := integrable_mvnKernel_one_sq hH0 hH1
  have h1 : ∫ u in Ioo (0 : ℝ) 1, (mvnKernel H 1 u) ^ 2 = 1 / (2 * H) := by
    have hcongr : EqOn (fun u : ℝ ↦ (mvnKernel H 1 u) ^ 2) (fun u : ℝ ↦ (1 - u) ^ (2 * H - 1))
        (Ioo 0 1) := fun u hu ↦ by
      dsimp only
      rw [mvnKernel_of_nonneg_of_lt hu.1.le hu.2, ← Real.rpow_natCast ((1 - u) ^ _) 2,
        ← Real.rpow_mul (by linarith [hu.2]),
        show (H - 1 / 2) * ((2 : ℕ) : ℝ) = 2 * H - 1 by norm_num; ring]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      integral_Ioo_sub_rpow (by linarith) zero_le_one, sub_zero,
      show 2 * H - 1 + 1 = 2 * H by ring, Real.one_rpow]
  rw [mvnVarianceConst_def, ← h1]
  exact setIntegral_le_integral hint (.of_forall fun _ ↦ sq_nonneg _)

/-- Positivity of `mvnVarianceConst H` for every `0 < H < 1`. -/
theorem mvnVarianceConst_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    0 < mvnVarianceConst H :=
  lt_of_lt_of_le (by positivity) (one_div_two_mul_le_mvnVarianceConst hH0 hH1)

private lemma integrable_mvnKernel_sq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ) :
    Integrable (fun u : ℝ ↦ (mvnKernel H t u) ^ 2) := by
  have h1 := integrable_mvnKernel_one_sq hH0 hH1
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hpos : 0 < -t := neg_pos.mpr ht
    have hsh : Integrable (fun u : ℝ ↦ (-t) ^ (2 * H - 1) *
        (mvnKernel H 1 ((-t)⁻¹ * (u - t))) ^ 2) :=
      ((h1.comp_mul_left' (inv_ne_zero hpos.ne')).const_mul _).comp_sub_right t
    refine hsh.congr (.of_forall fun u ↦ ?_)
    dsimp only
    have hmul := mvnKernel_mul_of_pos hpos H 1 ((-t)⁻¹ * (u - t))
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    have hflip : mvnKernel H t u = -mvnKernel H (-t) (u - t) := by
      have := mvnKernel_neg_comp_sub H (-t) (u - t)
      simp only [neg_neg, sub_neg_eq_add, sub_add_cancel] at this
      exact this
    rw [hflip, neg_sq, hmul, mul_pow, ← Real.rpow_natCast ((-t) ^ _) 2,
      ← Real.rpow_mul hpos.le, show (H - 1 / 2) * ((2 : ℕ) : ℝ) = 2 * H - 1 by norm_num; ring]
  · simp [mvnKernel_zero]
  · have hsc : Integrable (fun u : ℝ ↦ t ^ (2 * H - 1) * (mvnKernel H 1 (t⁻¹ * u)) ^ 2) :=
      (h1.comp_mul_left' (inv_ne_zero ht.ne')).const_mul _
    refine hsc.congr (.of_forall fun u ↦ ?_)
    dsimp only
    have hmul := mvnKernel_mul_of_pos ht H 1 (t⁻¹ * u)
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hmul
    rw [hmul, mul_pow, ← Real.rpow_natCast (t ^ _) 2, ← Real.rpow_mul ht.le,
      show (H - 1 / 2) * ((2 : ℕ) : ℝ) = 2 * H - 1 by norm_num; ring]

/-- For every `0 < H < 1` and `t : ℝ`, `mvnKernel H t` belongs to `L²(ℝ)`. -/
theorem memLp_mvnKernel {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ) :
    MemLp (mvnKernel H t) 2 (volume : Measure ℝ) :=
  memLp_two_of_integrable_sq (measurable_mvnKernel H t) (integrable_mvnKernel_sq hH0 hH1 t)

/-- The `Lp ℝ 2 volume` class of the Mandelbrot–Van Ness kernel `mvnKernel H t`. -/
def mvnKernelLp (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_mvnKernel hH0 hH1 t).toLp (mvnKernel H t)

/-- `mvnKernelLp H hH0 hH1 t` represents `mvnKernel H t` Lebesgue-a.e. -/
theorem coeFn_mvnKernelLp {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ) :
    ⇑(mvnKernelLp H hH0 hH1 t) =ᵐ[volume] mvnKernel H t :=
  MemLp.coeFn_toLp _

/-- At `t = 0`, `mvnKernelLp H hH0 hH1 0 = 0`. -/
@[simp, grind =]
theorem mvnKernelLp_zero {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    mvnKernelLp H hH0 hH1 0 = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_mvnKernelLp hH0 hH1 0, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with u h1 h2
  rw [h1, h2, mvnKernel_zero]; rfl

/-- For `0 ≤ t`, `mvnKernelLp H hH0 hH1 t` vanishes Lebesgue-a.e. on `(t, ∞)`. -/
theorem mvnKernelLp_ae_eq_zero_Ioi {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) {t : ℝ} (ht : 0 ≤ t) :
    mvnKernelLp H hH0 hH1 t =ᵐ[volume.restrict (Ioi t)] 0 := by
  change ∀ᵐ u ∂volume.restrict (Ioi t), (mvnKernelLp H hH0 hH1 t : ℝ → ℝ) u = 0
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [coeFn_mvnKernelLp hH0 hH1 t] with u hu htu
  rw [hu, mvnKernel_of_ge_of_nonneg (le_of_lt htu) (ht.trans (le_of_lt htu))]

/-- Exact `L²` norm squared of `mvnKernel H t`:
`∫ u, (mvnKernel H t u) ^ 2 = mvnVarianceConst H * |t| ^ (2 * H)`. -/
theorem integral_mvnKernel_sq {H : ℝ} (hH0 : 0 < H) (t : ℝ) :
    ∫ u : ℝ, (mvnKernel H t u) ^ 2 = mvnVarianceConst H * |t| ^ (2 * H) := by
  have hpos_case {a : ℝ} (ha : 0 < a) :
      ∫ u : ℝ, (mvnKernel H a u) ^ 2 = mvnVarianceConst H * a ^ (2 * H) := by
    have hfun : (fun u : ℝ ↦ (mvnKernel H a u) ^ 2) =
        fun u : ℝ ↦ a ^ (2 * H - 1) * (mvnKernel H 1 (a⁻¹ * u)) ^ 2 := funext fun u ↦ by
      have hmul := mvnKernel_mul_of_pos ha H 1 (a⁻¹ * u)
      rw [mul_one, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hmul
      rw [hmul, mul_pow, ← Real.rpow_natCast (a ^ _) 2, ← Real.rpow_mul ha.le,
        show (H - 1 / 2) * ((2 : ℕ) : ℝ) = 2 * H - 1 by norm_num; ring]
    rw [hfun, integral_const_mul,
      Measure.integral_comp_mul_left (fun x ↦ (mvnKernel H 1 x) ^ 2) a⁻¹,
      inv_inv, abs_of_pos ha, smul_eq_mul, ← mvnVarianceConst_def, ← mul_assoc,
      ← Real.rpow_add_one ha.ne', show 2 * H - 1 + 1 = 2 * H by ring, mul_comm]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hflip : (fun u : ℝ ↦ (mvnKernel H t u) ^ 2) =
        fun u : ℝ ↦ (mvnKernel H (-t) (u - t)) ^ 2 := funext fun u ↦ by
      have h := mvnKernel_neg_comp_sub H (-t) (u - t)
      simp only [neg_neg, sub_neg_eq_add, sub_add_cancel] at h
      rw [h, neg_sq]
    rw [hflip, integral_sub_right_eq_self (μ := (volume : Measure ℝ))
        (fun u : ℝ ↦ (mvnKernel H (-t) u) ^ 2) t,
      hpos_case (neg_pos.mpr ht), abs_of_neg ht]
  · simp [mvnKernel_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hH0.ne')]
  · rw [hpos_case ht, abs_of_pos ht]

/-- Exact increment `L²` identity for `mvnKernel`:
`∫ u, (mvnKernel H t u - mvnKernel H s u) ^ 2 = mvnVarianceConst H * |t - s| ^ (2 * H)`. -/
theorem integral_mvnKernel_sub_sq {H : ℝ} (hH0 : 0 < H) (s t : ℝ) :
    ∫ u : ℝ, (mvnKernel H t u - mvnKernel H s u) ^ 2 = mvnVarianceConst H * |t - s| ^ (2 * H) := by
  have hshift := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun u : ℝ ↦ (mvnKernel H t u - mvnKernel H s u) ^ 2) s
  rw [← hshift]
  have hfun : (fun u : ℝ ↦ (mvnKernel H t (u + s) - mvnKernel H s (u + s)) ^ 2) =
      fun u : ℝ ↦ (mvnKernel H (t - s) u) ^ 2 := funext fun u ↦ by
    rw [mvnKernel_sub_comp_add]
  rw [hfun, integral_mvnKernel_sq hH0 (t - s)]

/-- Exact `L²` inner product (covariance kernel) of `mvnKernel`:
`∫ u, mvnKernel H s u * mvnKernel H t u =`
`(mvnVarianceConst H / 2) * (|s|^(2H) + |t|^(2H) - |t - s|^(2H))`. -/
theorem integral_mvnKernel_mul {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (s t : ℝ) :
    ∫ u : ℝ, mvnKernel H s u * mvnKernel H t u =
      (mvnVarianceConst H / 2) * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H)) := by
  have hs := integrable_mvnKernel_sq hH0 hH1 s
  have ht := integrable_mvnKernel_sq hH0 hH1 t
  have hsub : Integrable (fun u : ℝ ↦ (mvnKernel H t u - mvnKernel H s u) ^ 2) := by
    have hshift : Integrable (fun u : ℝ ↦ (mvnKernel H (t - s) (u - s)) ^ 2) :=
      (integrable_mvnKernel_sq hH0 hH1 (t - s)).comp_sub_right s
    refine hshift.congr (.of_forall fun u ↦ ?_)
    dsimp only
    have := mvnKernel_sub_comp_add H s t (u - s)
    rw [sub_add_cancel] at this
    rw [this]
  have hpol : (fun u : ℝ ↦ mvnKernel H s u * mvnKernel H t u) =
      fun u : ℝ ↦ (1 / 2 : ℝ) * ((mvnKernel H s u) ^ 2 + (mvnKernel H t u) ^ 2 -
        (mvnKernel H t u - mvnKernel H s u) ^ 2) := funext fun u ↦ by ring
  rw [hpol, integral_const_mul]
  have h1 : (∫ u : ℝ, ((mvnKernel H s u) ^ 2 + (mvnKernel H t u) ^ 2 -
      (mvnKernel H t u - mvnKernel H s u) ^ 2)) =
      (∫ u : ℝ, ((mvnKernel H s u) ^ 2 + (mvnKernel H t u) ^ 2)) -
        ∫ u : ℝ, (mvnKernel H t u - mvnKernel H s u) ^ 2 :=
    integral_sub (hs.add ht) hsub
  rw [h1, integral_add hs ht, integral_mvnKernel_sq hH0 s,
    integral_mvnKernel_sq hH0 t, integral_mvnKernel_sub_sq hH0 s t]
  ring

/-- Squared `Lp` norm of `mvnKernelLp H hH0 hH1 t`. -/
@[simp, grind =]
theorem norm_mvnKernelLp_sq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ) :
    ‖mvnKernelLp H hH0 hH1 t‖ ^ 2 = mvnVarianceConst H * |t| ^ (2 * H) := by
  rw [mvnKernelLp, norm_toLp_sq_eq_integral_sq, integral_mvnKernel_sq hH0 t]

/-- Squared `Lp` distance between `mvnKernelLp H hH0 hH1 t` and `mvnKernelLp H hH0 hH1 s`. -/
@[simp, grind =]
theorem norm_mvnKernelLp_sub_sq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (s t : ℝ) :
    ‖mvnKernelLp H hH0 hH1 t - mvnKernelLp H hH0 hH1 s‖ ^ 2 =
      mvnVarianceConst H * |t - s| ^ (2 * H) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hcongr : (∫ u : ℝ, ⟪(mvnKernelLp H hH0 hH1 t - mvnKernelLp H hH0 hH1 s) u,
      (mvnKernelLp H hH0 hH1 t - mvnKernelLp H hH0 hH1 s) u⟫_ℝ) =
      ∫ u : ℝ, (mvnKernel H t u - mvnKernel H s u) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (mvnKernelLp H hH0 hH1 t) (mvnKernelLp H hH0 hH1 s),
      coeFn_mvnKernelLp hH0 hH1 t, coeFn_mvnKernelLp hH0 hH1 s] with u hsub ht hs
    rw [hsub, Pi.sub_apply, ht, hs]; simp [sq]
  rw [hcongr, integral_mvnKernel_sub_sq hH0 s t]

/-- `L²(ℝ)` inner product of `mvnKernelLp H hH0 hH1 s` and `mvnKernelLp H hH0 hH1 t`. -/
@[simp, grind =]
theorem inner_mvnKernelLp {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (s t : ℝ) :
    ⟪mvnKernelLp H hH0 hH1 s, mvnKernelLp H hH0 hH1 t⟫_ℝ =
      (mvnVarianceConst H / 2) * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H)) := by
  rw [L2.inner_def]
  have hcongr : (∫ u : ℝ, ⟪mvnKernelLp H hH0 hH1 s u, mvnKernelLp H hH0 hH1 t u⟫_ℝ) =
      ∫ u : ℝ, mvnKernel H s u * mvnKernel H t u := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mvnKernelLp hH0 hH1 s, coeFn_mvnKernelLp hH0 hH1 t] with u hs ht
    rw [hs, ht]; simp [mul_comm]
  rw [hcongr, integral_mvnKernel_mul hH0 hH1 s t]

end MvnKernel

/-! ### Riemann–Liouville kernel in $L^2(\mathbb{R})$ -/

section RlKernel

/-- The **Riemann–Liouville fractional kernel** starting at `v : ℝ`:
`rlKernel H v r u = (r - u) ^ (H - 1 / 2)` for `v < u < r` and `0` otherwise. -/
@[expose] def rlKernel (H v r u : ℝ) : ℝ :=
  if v < u ∧ u < r then (r - u) ^ (H - 1 / 2) else 0

/-- Definitional expansion of `rlKernel`. -/
theorem rlKernel_def (H v r : ℝ) :
    rlKernel H v r = fun u : ℝ ↦ if v < u ∧ u < r then (r - u) ^ (H - 1 / 2) else 0 := rfl

/-- Pointwise evaluation formula for `rlKernel`. -/
@[grind =]
theorem rlKernel_apply (H v r u : ℝ) :
    rlKernel H v r u = if v < u ∧ u < r then (r - u) ^ (H - 1 / 2) else 0 := rfl

/-- For `r ≤ v`, `rlKernel H v r u = 0` everywhere. -/
theorem rlKernel_of_le {H v r : ℝ} (h : r ≤ v) (u : ℝ) : rlKernel H v r u = 0 := by
  rw [rlKernel_apply, ite_eq_right fun ⟨h1, h2⟩ ↦ not_lt.mpr h (h1.trans h2)]

/-- Translation invariance of `rlKernel`: `rlKernel H v (v + t) (v + u) = rlKernel H 0 t u`. -/
theorem rlKernel_add (H v t u : ℝ) :
    rlKernel H v (v + t) (v + u) = rlKernel H 0 t u := by
  simp only [rlKernel_apply]
  have h1 : (v < v + u ∧ v + u < v + t) ↔ (0 < u ∧ u < t) := by
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  simp only [h1]
  split_ifs
  · congr 1; ring
  · rfl

/-- Scaling identity for `rlKernel H 0`: for `0 < c`,
`rlKernel H 0 (c * t) (c * u) = c ^ (H - 1 / 2) * rlKernel H 0 t u`. -/
theorem rlKernel_mul_of_pos {c : ℝ} (hc : 0 < c) (H t u : ℝ) :
    rlKernel H 0 (c * t) (c * u) = c ^ (H - 1 / 2) * rlKernel H 0 t u := by
  simp only [rlKernel_apply]
  have h1 : (0 < c * u ∧ c * u < c * t) ↔ (0 < u ∧ u < t) := by
    rw [mul_pos_iff_of_pos_left hc, mul_lt_mul_iff_right₀ hc]
  simp only [h1]
  split_ifs with h
  · rw [← mul_sub, Real.mul_rpow hc.le (sub_nonneg.mpr h.2.le)]
  · rw [mul_zero]

/-- `rlKernel H v r` is measurable for all `H, v, r : ℝ`. -/
theorem measurable_rlKernel (H v r : ℝ) : Measurable (rlKernel H v r) :=
  Measurable.ite measurableSet_Ioo ((measurable_const.sub measurable_id).pow_const _)
    measurable_const

private lemma integrable_rlKernel_sq {H : ℝ} (hH0 : 0 < H) (v r : ℝ) :
    Integrable (fun u : ℝ ↦ (rlKernel H v r u) ^ 2) := by
  have h2 := (integrableOn_Ioo_sub_rpow (p := 2 * H - 1) (v := v) (r := r) (by linarith))
    |>.integrable_indicator measurableSet_Ioo
  refine h2.congr (.of_forall fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ Ioo v r
  · rw [Set.indicator_of_mem hu, rlKernel_apply, ite_eq_left (mem_Ioo.mp hu),
      ← Real.rpow_natCast ((r - u) ^ _) 2, ← Real.rpow_mul (sub_nonneg.mpr hu.2.le),
      show (H - 1 / 2) * ((2 : ℕ) : ℝ) = 2 * H - 1 by norm_num; ring]
  · rw [Set.indicator_of_notMem hu, rlKernel_apply, ite_eq_right (by simpa [mem_Ioo] using hu),
      zero_pow two_ne_zero]

/-- For every `0 < H` and `v, r : ℝ`, `rlKernel H v r` belongs to `L²(ℝ)`. -/
theorem memLp_rlKernel {H : ℝ} (hH0 : 0 < H) (v r : ℝ) :
    MemLp (rlKernel H v r) 2 (volume : Measure ℝ) :=
  memLp_two_of_integrable_sq (measurable_rlKernel H v r) (integrable_rlKernel_sq hH0 v r)

/-- The `Lp ℝ 2 volume` class of the Riemann–Liouville kernel `rlKernel H v r`. -/
def rlKernelLp (H : ℝ) (hH0 : 0 < H) (v r : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_rlKernel hH0 v r).toLp (rlKernel H v r)

/-- `rlKernelLp H hH0 v r` represents `rlKernel H v r` Lebesgue-a.e. -/
theorem coeFn_rlKernelLp {H : ℝ} (hH0 : 0 < H) (v r : ℝ) :
    ⇑(rlKernelLp H hH0 v r) =ᵐ[volume] rlKernel H v r :=
  MemLp.coeFn_toLp _

/-- For `r ≤ v`, `rlKernelLp H hH0 v r = 0`. -/
theorem rlKernelLp_of_le {H : ℝ} (hH0 : 0 < H) {v r : ℝ} (h : r ≤ v) :
    rlKernelLp H hH0 v r = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_rlKernelLp hH0 v r, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with u h1 h2
  rw [h1, h2, rlKernel_of_le h]; rfl

/-- `rlKernelLp H hH0 v r` vanishes Lebesgue-a.e. on `(-∞, v]`. -/
theorem rlKernelLp_ae_eq_zero_Iic {H : ℝ} (hH0 : 0 < H) (v r : ℝ) :
    rlKernelLp H hH0 v r =ᵐ[volume.restrict (Iic v)] 0 := by
  change ∀ᵐ u ∂volume.restrict (Iic v), (rlKernelLp H hH0 v r : ℝ → ℝ) u = 0
  rw [ae_restrict_iff' measurableSet_Iic]
  filter_upwards [coeFn_rlKernelLp hH0 v r] with u hu huv
  rw [hu, rlKernel_apply, ite_eq_right fun h ↦ not_lt.mpr huv h.1]

/-- `rlKernelLp H hH0 v r` vanishes Lebesgue-a.e. on `(r, ∞)`. -/
theorem rlKernelLp_ae_eq_zero_Ioi {H : ℝ} (hH0 : 0 < H) (v r : ℝ) :
    rlKernelLp H hH0 v r =ᵐ[volume.restrict (Ioi r)] 0 := by
  change ∀ᵐ u ∂volume.restrict (Ioi r), (rlKernelLp H hH0 v r : ℝ → ℝ) u = 0
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [coeFn_rlKernelLp hH0 v r] with u hu hru
  rw [hu, rlKernel_apply, ite_eq_right fun h ↦ not_lt.mpr (le_of_lt hru) h.2]

/-- Exact `L²` norm squared of `rlKernel H v r` for `v ≤ r`:
`∫ u, (rlKernel H v r u) ^ 2 = (r - v) ^ (2 * H) / (2 * H)`. -/
theorem integral_rlKernel_sq {H : ℝ} (hH0 : 0 < H) {v r : ℝ} (hvr : v ≤ r) :
    ∫ u : ℝ, (rlKernel H v r u) ^ 2 = (r - v) ^ (2 * H) / (2 * H) := by
  have hfun : (fun u : ℝ ↦ (rlKernel H v r u) ^ 2) =
      (Ioo v r).indicator (fun u : ℝ ↦ (r - u) ^ (2 * H - 1)) := funext fun u ↦ by
    by_cases hu : u ∈ Ioo v r
    · rw [Set.indicator_of_mem hu, rlKernel_apply, ite_eq_left (mem_Ioo.mp hu),
        ← Real.rpow_natCast ((r - u) ^ _) 2, ← Real.rpow_mul (sub_nonneg.mpr hu.2.le),
        show (H - 1 / 2) * ((2 : ℕ) : ℝ) = 2 * H - 1 by norm_num; ring]
    · rw [Set.indicator_of_notMem hu, rlKernel_apply, ite_eq_right (by simpa [mem_Ioo] using hu),
        zero_pow two_ne_zero]
  rw [hfun, integral_indicator measurableSet_Ioo,
    integral_Ioo_sub_rpow (p := 2 * H - 1) (by linarith) hvr,
    show 2 * H - 1 + 1 = 2 * H by ring]

/-- Squared `Lp` norm of `rlKernelLp H hH0 v r` for `v ≤ r`. -/
@[simp, grind =]
theorem norm_rlKernelLp_sq {H : ℝ} (hH0 : 0 < H) {v r : ℝ} (hvr : v ≤ r) :
    ‖rlKernelLp H hH0 v r‖ ^ 2 = (r - v) ^ (2 * H) / (2 * H) := by
  rw [rlKernelLp, norm_toLp_sq_eq_integral_sq, integral_rlKernel_sq hH0 hvr]

/-- **Increment domination for the Riemann–Liouville kernel**: for `0 < H < 1` and all
`v, r₁, r₂ : ℝ`, the squared `L²(ℝ)` increment of `rlKernel H v` is bounded by the Mandelbrot–Van
Ness increment variance `mvnVarianceConst H * |r₂ - r₁| ^ (2 * H)`. -/
theorem integral_rlKernel_sub_sq_le {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (v r₁ r₂ : ℝ) :
    ∫ u : ℝ, (rlKernel H v r₂ u - rlKernel H v r₁ u) ^ 2 ≤
      mvnVarianceConst H * |r₂ - r₁| ^ (2 * H) := by
  wlog h12 : r₁ ≤ r₂ generalizing r₁ r₂
  · rw [abs_sub_comm]
    simpa only [sub_sq_comm] using this r₂ r₁ (le_of_not_ge h12)
  rcases le_or_gt r₂ v with h2v | hv2
  · simp only [rlKernel_of_le h2v, rlKernel_of_le (h12.trans h2v), sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    exact mul_nonneg (mvnVarianceConst_pos hH0 hH1).le (Real.rpow_nonneg (abs_nonneg _) _)
  · rcases le_or_gt r₁ v with h1v | hv1
    · have hzero : ∀ u, rlKernel H v r₁ u = 0 := rlKernel_of_le h1v
      simp only [hzero, sub_zero, integral_rlKernel_sq hH0 hv2.le]
      have hdiv : (r₂ - v) ^ (2 * H) / (2 * H) = (1 / (2 * H)) * (r₂ - v) ^ (2 * H) := by ring
      rw [hdiv, abs_of_nonneg (sub_nonneg.mpr h12)]
      exact mul_le_mul (one_div_two_mul_le_mvnVarianceConst hH0 hH1)
        (Real.rpow_le_rpow (sub_nonneg.mpr hv2.le) (by linarith) (by positivity))
        (Real.rpow_nonneg (sub_nonneg.mpr hv2.le) _) (mvnVarianceConst_pos hH0 hH1).le
    · have hpt (u : ℝ) : (rlKernel H v r₂ u - rlKernel H v r₁ u) ^ 2 =
          (Ioi v).indicator (fun w ↦ (mvnKernel H r₂ w - mvnKernel H r₁ w) ^ 2) u := by
        by_cases huv : v < u
        · rw [Set.indicator_of_mem huv, rlKernel_apply, rlKernel_apply, mvnKernel_apply,
            mvnKernel_apply]
          simp only [huv, true_and, sub_sub_sub_cancel_right]
        · rw [Set.indicator_of_notMem huv, rlKernel_apply, rlKernel_apply]
          simp [huv]
      rw [funext hpt, integral_indicator measurableSet_Ioi,
        ← integral_mvnKernel_sub_sq hH0 r₁ r₂]
      have hshift := (integrable_mvnKernel_sq hH0 hH1 (r₂ - r₁)).comp_sub_right r₁
      have hint_sub : Integrable (fun u : ℝ ↦ (mvnKernel H r₂ u - mvnKernel H r₁ u) ^ 2) :=
        hshift.congr (.of_forall fun u ↦ by
          dsimp only
          have := mvnKernel_sub_comp_add H r₁ r₂ (u - r₁)
          rw [sub_add_cancel] at this; rw [this])
      exact setIntegral_le_integral hint_sub (.of_forall fun _ ↦ sq_nonneg _)

/-- Squared `Lp` increment domination for `rlKernelLp H hH0 v`. -/
theorem norm_rlKernelLp_sub_sq_le {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (v r₁ r₂ : ℝ) :
    ‖rlKernelLp H hH0 v r₂ - rlKernelLp H hH0 v r₁‖ ^ 2 ≤
      mvnVarianceConst H * |r₂ - r₁| ^ (2 * H) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hcongr : (∫ u : ℝ, ⟪(rlKernelLp H hH0 v r₂ - rlKernelLp H hH0 v r₁) u,
      (rlKernelLp H hH0 v r₂ - rlKernelLp H hH0 v r₁) u⟫_ℝ) =
      ∫ u : ℝ, (rlKernel H v r₂ u - rlKernel H v r₁ u) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (rlKernelLp H hH0 v r₂) (rlKernelLp H hH0 v r₁),
      coeFn_rlKernelLp hH0 v r₂, coeFn_rlKernelLp hH0 v r₁] with u hsub h2 h1
    rw [hsub, Pi.sub_apply, h2, h1]; simp [sq]
  rw [hcongr]
  exact integral_rlKernel_sub_sq_le hH0 hH1 v r₁ r₂

/-- Shift invariance of the Riemann–Liouville `L²(ℝ)` inner product. -/
theorem inner_rlKernelLp_add {H : ℝ} (hH0 : 0 < H) (v s t : ℝ) :
    ⟪rlKernelLp H hH0 v (v + s), rlKernelLp H hH0 v (v + t)⟫_ℝ =
      ⟪rlKernelLp H hH0 0 s, rlKernelLp H hH0 0 t⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : (∫ u : ℝ, ⟪rlKernelLp H hH0 v (v + s) u, rlKernelLp H hH0 v (v + t) u⟫_ℝ) =
      ∫ u : ℝ, rlKernel H v (v + s) u * rlKernel H v (v + t) u := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_rlKernelLp hH0 v (v + s), coeFn_rlKernelLp hH0 v (v + t)] with u hs ht
    rw [hs, ht]; simp [mul_comm]
  have h2 : (∫ u : ℝ, ⟪rlKernelLp H hH0 0 s u, rlKernelLp H hH0 0 t u⟫_ℝ) =
      ∫ u : ℝ, rlKernel H 0 s u * rlKernel H 0 t u := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_rlKernelLp hH0 0 s, coeFn_rlKernelLp hH0 0 t] with u hs ht
    rw [hs, ht]; simp [mul_comm]
  rw [h1, h2, ← integral_add_left_eq_self (μ := (volume : Measure ℝ))
    (fun u ↦ rlKernel H v (v + s) u * rlKernel H v (v + t) u) v]
  simp only [rlKernel_add]

/-- Self-similar scaling of the Riemann–Liouville `L²(ℝ)` inner product at `v = 0`. -/
theorem inner_rlKernelLp_scale {H c : ℝ} (hH0 : 0 < H) (hc : 0 < c) (s t : ℝ) :
    ⟪rlKernelLp H hH0 0 (c * s), rlKernelLp H hH0 0 (c * t)⟫_ℝ =
      c ^ (2 * H) * ⟪rlKernelLp H hH0 0 s, rlKernelLp H hH0 0 t⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : (∫ u : ℝ, ⟪rlKernelLp H hH0 0 (c * s) u, rlKernelLp H hH0 0 (c * t) u⟫_ℝ) =
      ∫ u : ℝ, rlKernel H 0 (c * s) u * rlKernel H 0 (c * t) u := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_rlKernelLp hH0 0 (c * s), coeFn_rlKernelLp hH0 0 (c * t)] with u hs ht
    rw [hs, ht]; simp [mul_comm]
  have h2 : (∫ u : ℝ, ⟪rlKernelLp H hH0 0 s u, rlKernelLp H hH0 0 t u⟫_ℝ) =
      ∫ u : ℝ, rlKernel H 0 s u * rlKernel H 0 t u := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_rlKernelLp hH0 0 s, coeFn_rlKernelLp hH0 0 t] with u hs ht
    rw [hs, ht]; simp [mul_comm]
  rw [h1, h2]
  have hchg := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ rlKernel H 0 (c * s) y * rlKernel H 0 (c * t) y) c
  have hmul : (fun y : ℝ ↦ rlKernel H 0 (c * s) (c * y) * rlKernel H 0 (c * t) (c * y)) =
      fun y : ℝ ↦ c ^ (2 * H - 1) * (rlKernel H 0 s y * rlKernel H 0 t y) := funext fun y ↦ by
    rw [rlKernel_mul_of_pos hc, rlKernel_mul_of_pos hc]
    calc c ^ (H - 1 / 2) * rlKernel H 0 s y * (c ^ (H - 1 / 2) * rlKernel H 0 t y)
        = (c ^ (H - 1 / 2) * c ^ (H - 1 / 2)) * (rlKernel H 0 s y * rlKernel H 0 t y) := by ring
      _ = c ^ (2 * H - 1) * (rlKernel H 0 s y * rlKernel H 0 t y) := by
          rw [← Real.rpow_add hc, show H - 1 / 2 + (H - 1 / 2) = 2 * H - 1 by ring]
  rw [hmul, integral_const_mul, abs_inv, abs_of_pos hc, smul_eq_mul] at hchg
  have hinv : c * (c ^ (2 * H - 1) * ∫ a : ℝ, rlKernel H 0 s a * rlKernel H 0 t a) =
      c * (c⁻¹ * ∫ y : ℝ, rlKernel H 0 (c * s) y * rlKernel H 0 (c * t) y) :=
    congrArg (c * ·) hchg
  rw [← mul_assoc c c⁻¹, mul_inv_cancel₀ hc.ne', one_mul, ← mul_assoc,
    mul_comm c (c ^ (2 * H - 1)), ← Real.rpow_add_one hc.ne',
    show 2 * H - 1 + 1 = 2 * H by ring] at hinv
  exact hinv.symm

end RlKernel

/-! ### Past, middle, and derivative kernels in $L^2(\mathbb{R})$ -/

section PastMidDerivKernels

/-- The **past-truncated Mandelbrot–Van Ness kernel** up to cutoff `v : ℝ`:
`mvnPastKernel H v r θ = mvnKernel H r θ` for `θ ≤ v` and `0` for `θ > v`. -/
@[expose] def mvnPastKernel (H v r θ : ℝ) : ℝ :=
  if θ ≤ v then mvnKernel H r θ else 0

/-- Pointwise evaluation formula for `mvnPastKernel`. -/
@[grind =]
theorem mvnPastKernel_apply (H v r θ : ℝ) :
    mvnPastKernel H v r θ = if θ ≤ v then mvnKernel H r θ else 0 := rfl

/-- The **middle-band kernel** on `(v, u]` for `u < r`:
`mvnMidKernel H v u r θ = (r - θ) ^ (H - 1 / 2)` for `v < θ ≤ u < r` and `0` otherwise. -/
@[expose] def mvnMidKernel (H v u r θ : ℝ) : ℝ :=
  if v < θ ∧ θ ≤ u ∧ u < r then (r - θ) ^ (H - 1 / 2) else 0

/-- The **first `r`-derivative kernel** of `mvnPastKernel H v r` for `v < r`:
`mvnPastDerivKernel H v r θ = (H - 1 / 2) * (r - θ) ^ (H - 3 / 2)` for `θ ≤ v < r`. -/
@[expose] def mvnPastDerivKernel (H v r θ : ℝ) : ℝ :=
  if θ ≤ v ∧ v < r then (H - 1 / 2) * (r - θ) ^ (H - 3 / 2) else 0

/-- The **second `r`-derivative kernel** of `mvnPastKernel H v r` for `v < r`:
`mvnPastDeriv2Kernel H v r θ = (H - 1 / 2) * (H - 3 / 2) * (r - θ) ^ (H - 5 / 2)` for
`θ ≤ v < r`. -/
@[expose] def mvnPastDeriv2Kernel (H v r θ : ℝ) : ℝ :=
  if θ ≤ v ∧ v < r then (H - 1 / 2) * (H - 3 / 2) * (r - θ) ^ (H - 5 / 2) else 0

/-- `mvnPastKernel H v r` belongs to `L²(ℝ)` for `0 < H < 1`. -/
theorem memLp_mvnPastKernel {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (v r : ℝ) :
    MemLp (mvnPastKernel H v r) 2 (volume : Measure ℝ) := by
  refine (memLp_mvnKernel hH0 hH1 r).mono ?_ (.of_forall fun θ ↦ ?_)
  · exact (Measurable.ite measurableSet_Iic (measurable_mvnKernel H r)
      measurable_const).aestronglyMeasurable
  · rw [Real.norm_eq_abs, Real.norm_eq_abs]
    unfold mvnPastKernel
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _

/-- The `Lp ℝ 2 volume` class of `mvnPastKernel H v r`. -/
def mvnPastKernelLp (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (v r : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_mvnPastKernel hH0 hH1 v r).toLp (mvnPastKernel H v r)

/-- `mvnPastKernelLp` represents `mvnPastKernel` Lebesgue-a.e. -/
theorem coeFn_mvnPastKernelLp {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (v r : ℝ) :
    ⇑(mvnPastKernelLp H hH0 hH1 v r) =ᵐ[volume] mvnPastKernel H v r :=
  MemLp.coeFn_toLp _

/-- `mvnPastKernelLp H hH0 hH1 v r` vanishes Lebesgue-a.e. on `(v, ∞)`. -/
theorem mvnPastKernelLp_ae_eq_zero_Ioi {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (v r : ℝ) :
    mvnPastKernelLp H hH0 hH1 v r =ᵐ[volume.restrict (Ioi v)] 0 := by
  change ∀ᵐ θ ∂volume.restrict (Ioi v), (mvnPastKernelLp H hH0 hH1 v r : ℝ → ℝ) θ = 0
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [coeFn_mvnPastKernelLp hH0 hH1 v r] with θ hθ hgt
  rw [hθ, mvnPastKernel, ite_eq_right (not_le.mpr hgt)]

/-- `mvnMidKernel H v u r` belongs to `L²(ℝ)` for `0 < H`. -/
theorem memLp_mvnMidKernel {H : ℝ} (hH0 : 0 < H) (v u r : ℝ) :
    MemLp (mvnMidKernel H v u r) 2 (volume : Measure ℝ) := by
  refine (memLp_rlKernel hH0 v r).mono ?_ (.of_forall fun θ ↦ ?_)
  · have hmeas : Measurable (mvnMidKernel H v u r) := by
      unfold mvnMidKernel
      by_cases hur : u < r
      · simp only [hur, and_true]
        exact Measurable.ite measurableSet_Ioc ((measurable_const.sub measurable_id).pow_const _)
          measurable_const
      · simp only [hur, and_false, ↓reduceIte]
        exact measurable_const
    exact hmeas.aestronglyMeasurable
  · rw [Real.norm_eq_abs, Real.norm_eq_abs]
    unfold mvnMidKernel rlKernel
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, lt_of_le_of_lt h1.2.1 h1.2.2⟩ h2
    · rw [abs_zero]; exact abs_nonneg _
    · exact le_rfl

/-- The `Lp ℝ 2 volume` class of `mvnMidKernel H v u r`. -/
def mvnMidKernelLp (H : ℝ) (hH0 : 0 < H) (v u r : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_mvnMidKernel hH0 v u r).toLp (mvnMidKernel H v u r)

/-- `mvnMidKernelLp` represents `mvnMidKernel` Lebesgue-a.e. -/
theorem coeFn_mvnMidKernelLp {H : ℝ} (hH0 : 0 < H) (v u r : ℝ) :
    ⇑(mvnMidKernelLp H hH0 v u r) =ᵐ[volume] mvnMidKernel H v u r :=
  MemLp.coeFn_toLp _

/-- `mvnMidKernelLp H hH0 v u r` vanishes Lebesgue-a.e. on `(-∞, v]`. -/
theorem mvnMidKernelLp_ae_eq_zero_Iic {H : ℝ} (hH0 : 0 < H) (v u r : ℝ) :
    mvnMidKernelLp H hH0 v u r =ᵐ[volume.restrict (Iic v)] 0 := by
  change ∀ᵐ θ ∂volume.restrict (Iic v), (mvnMidKernelLp H hH0 v u r : ℝ → ℝ) θ = 0
  rw [ae_restrict_iff' measurableSet_Iic]
  filter_upwards [coeFn_mvnMidKernelLp hH0 v u r] with θ hθ hle
  rw [hθ, mvnMidKernel, ite_eq_right fun h ↦ not_lt.mpr hle h.1]

/-- `mvnMidKernelLp H hH0 v u r` vanishes Lebesgue-a.e. on `(u, ∞)`. -/
theorem mvnMidKernelLp_ae_eq_zero_Ioi {H : ℝ} (hH0 : 0 < H) (v u r : ℝ) :
    mvnMidKernelLp H hH0 v u r =ᵐ[volume.restrict (Ioi u)] 0 := by
  change ∀ᵐ θ ∂volume.restrict (Ioi u), (mvnMidKernelLp H hH0 v u r : ℝ → ℝ) θ = 0
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [coeFn_mvnMidKernelLp hH0 v u r] with θ hθ hgt
  rw [hθ, mvnMidKernel, ite_eq_right fun h ↦ not_le.mpr hgt h.2.1]

/-- For `0 ≤ v`, `v < u < r`, `mvnPastKernelLp v r + mvnMidKernelLp v u r = mvnPastKernelLp u r`. -/
theorem mvnPastKernelLp_add_mvnMidKernelLp {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {v u r : ℝ} (hv0 : 0 ≤ v) (hvu : v < u) (hur : u < r) :
    mvnPastKernelLp H hH0 hH1 v r + mvnMidKernelLp H hH0 v u r =
      mvnPastKernelLp H hH0 hH1 u r := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (mvnPastKernelLp H hH0 hH1 v r) (mvnMidKernelLp H hH0 v u r),
    coeFn_mvnPastKernelLp hH0 hH1 v r, coeFn_mvnMidKernelLp hH0 v u r,
    coeFn_mvnPastKernelLp hH0 hH1 u r] with θ hadd h1 h2 h3
  rw [hadd, Pi.add_apply, h1, h2, h3, mvnPastKernel, mvnMidKernel, mvnPastKernel]
  by_cases hθv : θ ≤ v
  · have hθu : θ ≤ u := hθv.trans hvu.le
    rw [ite_eq_left hθv, ite_eq_left hθu, ite_eq_right (fun h ↦ not_lt.mpr hθv h.1), add_zero]
  · push Not at hθv
    by_cases hθu : θ ≤ u
    · rw [ite_eq_right (not_le.mpr hθv), ite_eq_left ⟨hθv, hθu, hur⟩, ite_eq_left hθu, zero_add,
        mvnKernel_of_nonneg_of_lt (hv0.trans hθv.le) (lt_of_le_of_lt hθu hur)]
    · rw [ite_eq_right (not_le.mpr hθv), ite_eq_right (fun h ↦ hθu h.2.1), ite_eq_right hθu,
        add_zero]

/-- For `0 ≤ u`, `mvnPastKernelLp u r + rlKernelLp u r = mvnKernelLp r`. -/
theorem mvnPastKernelLp_add_rlKernelLp {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {u r : ℝ} (hu0 : 0 ≤ u) :
    mvnPastKernelLp H hH0 hH1 u r + rlKernelLp H hH0 u r = mvnKernelLp H hH0 hH1 r := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (mvnPastKernelLp H hH0 hH1 u r) (rlKernelLp H hH0 u r),
    coeFn_mvnPastKernelLp hH0 hH1 u r, coeFn_rlKernelLp hH0 u r,
    coeFn_mvnKernelLp hH0 hH1 r] with θ hadd h1 h2 h3
  rw [hadd, Pi.add_apply, h1, h2, h3, mvnPastKernel, rlKernel]
  by_cases hθu : θ ≤ u
  · rw [ite_eq_left hθu, ite_eq_right (fun h ↦ not_lt.mpr hθu h.1), add_zero]
  · push Not at hθu
    rw [ite_eq_right (not_le.mpr hθu), zero_add]
    by_cases hθr : θ < r
    · rw [ite_eq_left ⟨hθu, hθr⟩, mvnKernel_of_nonneg_of_lt (hu0.trans hθu.le) hθr]
    · push Not at hθr
      rw [ite_eq_right (fun h ↦ not_lt.mpr hθr h.2),
        mvnKernel_of_ge_of_nonneg hθr (hu0.trans hθu.le)]

/-- For `v ≤ u < r`, `mvnMidKernelLp v u r + rlKernelLp u r = rlKernelLp v r`. -/
theorem mvnMidKernelLp_add_rlKernelLp {H : ℝ} (hH0 : 0 < H)
    {v u r : ℝ} (hvu : v ≤ u) (hur : u < r) :
    mvnMidKernelLp H hH0 v u r + rlKernelLp H hH0 u r = rlKernelLp H hH0 v r := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (mvnMidKernelLp H hH0 v u r) (rlKernelLp H hH0 u r),
    coeFn_mvnMidKernelLp hH0 v u r, coeFn_rlKernelLp hH0 u r,
    coeFn_rlKernelLp hH0 v r] with θ hadd h1 h2 h3
  rw [hadd, Pi.add_apply, h1, h2, h3, mvnMidKernel, rlKernel, rlKernel]
  by_cases hθv : v < θ
  · by_cases hθu : θ ≤ u
    · rw [ite_eq_left ⟨hθv, hθu, hur⟩, ite_eq_right (fun h ↦ not_lt.mpr hθu h.1),
        ite_eq_left ⟨hθv, lt_of_le_of_lt hθu hur⟩, add_zero]
    · push Not at hθu
      rw [ite_eq_right (fun h ↦ not_le.mpr hθu h.2.1), zero_add]
      by_cases hθr : θ < r
      · rw [ite_eq_left ⟨hθu, hθr⟩, ite_eq_left ⟨hθv, hθr⟩]
      · rw [ite_eq_right (fun h ↦ hθr h.2), ite_eq_right (fun h ↦ hθr h.2)]
  · have hnotu : ¬ u < θ := fun h ↦ hθv (lt_of_le_of_lt hvu h)
    rw [ite_eq_right (fun h ↦ hθv h.1), ite_eq_right (fun h ↦ hnotu h.1),
      ite_eq_right (fun h ↦ hθv h.1), add_zero]

/-- Exact squared `L²(ℝ)` norm of `mvnMidKernelLp H hH0 v u r` for `v ≤ u < r`:
`‖mvnMidKernelLp H hH0 v u r‖ ^ 2 = ((r - v) ^ (2 * H) - (r - u) ^ (2 * H)) / (2 * H)`. -/
@[simp, grind =]
theorem norm_mvnMidKernelLp_sq {H : ℝ} (hH0 : 0 < H) {v u r : ℝ} (hvu : v ≤ u) (hur : u < r) :
    ‖mvnMidKernelLp H hH0 v u r‖ ^ 2 = ((r - v) ^ (2 * H) - (r - u) ^ (2 * H)) / (2 * H) := by
  have horth : ⟪mvnMidKernelLp H hH0 v u r, rlKernelLp H hH0 u r⟫_ℝ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_mvnMidKernelLp hH0 v u r, coeFn_rlKernelLp hH0 u r] with θ h1 h2
    rw [h1, h2, mvnMidKernel, rlKernel]
    simp only [RCLike.inner_apply, conj_trivial]
    by_cases hθu : θ ≤ u
    · rw [ite_eq_right (fun h ↦ not_lt.mpr hθu h.1), zero_mul]; rfl
    · rw [mul_comm, ite_eq_right (fun h ↦ hθu h.2.1), zero_mul]; rfl
  have hpyth : ‖mvnMidKernelLp H hH0 v u r + rlKernelLp H hH0 u r‖ ^ 2 =
      ‖mvnMidKernelLp H hH0 v u r‖ ^ 2 + ‖rlKernelLp H hH0 u r‖ ^ 2 := by
    rw [norm_add_sq_real, horth]; ring
  rw [mvnMidKernelLp_add_rlKernelLp hH0 hvu hur, norm_rlKernelLp_sq hH0 (hvu.trans hur.le),
    norm_rlKernelLp_sq hH0 hur.le] at hpyth
  rw [sub_div]
  linarith

/-! #### Factored past power kernel engine for `α < -1 / 2` -/

private def pastPowK (c α v r θ : ℝ) : ℝ :=
  if θ ≤ v ∧ v < r then c * (r - θ) ^ α else 0

private lemma measurable_pastPowK (c α v r : ℝ) : Measurable (pastPowK c α v r) := by
  unfold pastPowK
  by_cases hvr : v < r
  · simp only [hvr, and_true]
    exact Measurable.ite measurableSet_Iic
      (measurable_const.mul ((measurable_const.sub measurable_id).pow_const _)) measurable_const
  · simp only [hvr, and_false, ↓reduceIte]; exact measurable_const

private lemma memLp_pastPowK {c α : ℝ} (hα : α < -(1 / 2 : ℝ)) (v r : ℝ) :
    MemLp (pastPowK c α v r) 2 (volume : Measure ℝ) := by
  refine memLp_two_of_integrable_sq (measurable_pastPowK c α v r) ?_
  by_cases hvr : v < r
  · have h1 : Integrable ((Iic v).indicator (fun θ : ℝ ↦ c ^ 2 * (r - θ) ^ (2 * α))) :=
      IntegrableOn.integrable_indicator
        ((integrableOn_Iic_sub_rpow (p := 2 * α) (by linarith) hvr).const_mul (c ^ 2))
        measurableSet_Iic
    refine h1.congr (.of_forall fun θ ↦ ?_)
    dsimp only
    by_cases hθv : θ ≤ v
    · rw [Set.indicator_of_mem (mem_Iic.mpr hθv), pastPowK, ite_eq_left ⟨hθv, hvr⟩, mul_pow,
        ← Real.rpow_natCast ((r - θ) ^ _) 2, ← Real.rpow_mul (by linarith),
        show α * ((2 : ℕ) : ℝ) = 2 * α by norm_num; ring]
    · rw [Set.indicator_of_notMem (by simpa using hθv), pastPowK, ite_eq_right (fun h ↦ hθv h.1),
        zero_pow two_ne_zero]
  · simp [pastPowK, hvr]

private lemma integral_pastPowK_sq {c α : ℝ} (hα : α < -(1 / 2 : ℝ)) {v r : ℝ} (hvr : v < r) :
    ∫ θ : ℝ, (pastPowK c α v r θ) ^ 2 = c ^ 2 / (-(2 * α + 1)) * (r - v) ^ (2 * α + 1) := by
  have hfun : (fun θ : ℝ ↦ (pastPowK c α v r θ) ^ 2) =
      (Iic v).indicator (fun θ : ℝ ↦ c ^ 2 * (r - θ) ^ (2 * α)) := funext fun θ ↦ by
    by_cases hθv : θ ≤ v
    · rw [Set.indicator_of_mem (mem_Iic.mpr hθv), pastPowK, ite_eq_left ⟨hθv, hvr⟩, mul_pow,
        ← Real.rpow_natCast ((r - θ) ^ _) 2, ← Real.rpow_mul (by linarith),
        show α * ((2 : ℕ) : ℝ) = 2 * α by norm_num; ring]
    · rw [Set.indicator_of_notMem (by simpa using hθv), pastPowK, ite_eq_right (fun h ↦ hθv h.1),
        zero_pow two_ne_zero]
  rw [hfun, integral_indicator measurableSet_Iic, integral_const_mul,
    integral_Iic_sub_rpow (p := 2 * α) (by linarith) hvr]
  have hne : 2 * α + 1 ≠ 0 := by linarith
  have hne' : -(2 * α + 1) ≠ 0 := neg_ne_zero.mpr hne
  field_simp [hne, hne']

private lemma norm_pastPowK_sub_le {c α : ℝ} (hα : α < -(1 / 2 : ℝ)) {v s r₁ r₂ : ℝ}
    (hvs : v < s) (hr₁ : s ≤ r₁) (hr₂ : s ≤ r₂) :
    ‖(memLp_pastPowK (c := c) hα v r₂).toLp (pastPowK c α v r₂) -
      (memLp_pastPowK (c := c) hα v r₁).toLp (pastPowK c α v r₁)‖ ≤
      |c * α| / √(1 - 2 * α) * (s - v) ^ (α - 1 / 2) * |r₂ - r₁| := by
  wlog h12 : r₁ ≤ r₂ generalizing r₁ r₂
  · rw [norm_sub_rev, abs_sub_comm]; exact this hr₂ hr₁ (le_of_not_ge h12)
  have hv1 : v < r₁ := lt_of_lt_of_le hvs hr₁
  have hv2 : v < r₂ := lt_of_lt_of_le hvs hr₂
  have hsq : ‖(memLp_pastPowK (c := c) hα v r₂).toLp (pastPowK c α v r₂) -
      (memLp_pastPowK (c := c) hα v r₁).toLp (pastPowK c α v r₁)‖ ^ 2 ≤
      (|c * α| / √(1 - 2 * α) * (s - v) ^ (α - 1 / 2) * |r₂ - r₁|) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : (∫ θ : ℝ,
        ⟪((memLp_pastPowK (c := c) hα v r₂).toLp (pastPowK c α v r₂) -
          (memLp_pastPowK (c := c) hα v r₁).toLp (pastPowK c α v r₁)) θ,
        ((memLp_pastPowK (c := c) hα v r₂).toLp (pastPowK c α v r₂) -
          (memLp_pastPowK (c := c) hα v r₁).toLp (pastPowK c α v r₁)) θ⟫_ℝ) =
        ∫ θ : ℝ, (pastPowK c α v r₂ θ - pastPowK c α v r₁ θ) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub
          ((memLp_pastPowK (c := c) hα v r₂).toLp (pastPowK c α v r₂))
          ((memLp_pastPowK (c := c) hα v r₁).toLp (pastPowK c α v r₁)),
        (memLp_pastPowK (c := c) hα v r₂).coeFn_toLp,
        (memLp_pastPowK (c := c) hα v r₁).coeFn_toLp] with θ hsub h2 h1
      rw [hsub, Pi.sub_apply, h2, h1]; simp [sq]
    rw [hcongr]
    let g : ℝ → ℝ := (Iic v).indicator fun θ ↦ (c * α) ^ 2 * (r₂ - r₁) ^ 2 * (s - θ) ^ (2 * α - 2)
    have hg_int : Integrable g :=
      IntegrableOn.integrable_indicator
        ((integrableOn_Iic_sub_rpow (p := 2 * α - 2) (by linarith) hvs).const_mul _)
        measurableSet_Iic
    have hf_int : Integrable (fun θ : ℝ ↦ (pastPowK c α v r₂ θ - pastPowK c α v r₁ θ) ^ 2) :=
      (memLp_two_iff_integrable_sq ((memLp_pastPowK hα v r₂).sub
        (memLp_pastPowK hα v r₁)).aestronglyMeasurable).mp
        ((memLp_pastPowK hα v r₂).sub (memLp_pastPowK hα v r₁))
    have hle : ∀ θ : ℝ, (pastPowK c α v r₂ θ - pastPowK c α v r₁ θ) ^ 2 ≤ g θ := by
      intro θ
      by_cases hθv : θ ≤ v
      · have h1 : pastPowK c α v r₂ θ - pastPowK c α v r₁ θ =
            c * ((r₂ - θ) ^ α - (r₁ - θ) ^ α) := by
          unfold pastPowK
          rw [ite_eq_left ⟨hθv, hv2⟩, ite_eq_left ⟨hθv, hv1⟩]; ring
        have h2 : g θ = (c * α) ^ 2 * (r₂ - r₁) ^ 2 * (s - θ) ^ (2 * α - 2) :=
          Set.indicator_of_mem (mem_Iic.mpr hθv) _
        rw [h1, h2]
        have hmvt := abs_rpow_sub_rpow_le (α := α) (x := r₁ - θ) (y := r₂ - θ)
          (by linarith) (by linarith) (by linarith)
        rw [show r₂ - θ - (r₁ - θ) = r₂ - r₁ by ring] at hmvt
        have hmono : (r₁ - θ) ^ (α - 1) ≤ (s - θ) ^ (α - 1) := by
          rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (by linarith),
            Real.rpow_neg (by linarith)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
            (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
        have habs : |c * ((r₂ - θ) ^ α - (r₁ - θ) ^ α)| ≤
            |c * α| * (s - θ) ^ (α - 1) * (r₂ - r₁) := by
          rw [abs_mul, abs_mul]
          calc |c| * |(r₂ - θ) ^ α - (r₁ - θ) ^ α|
              ≤ |c| * (|α| * (r₁ - θ) ^ (α - 1) * (r₂ - r₁)) :=
                mul_le_mul_of_nonneg_left hmvt (abs_nonneg _)
            _ ≤ |c| * (|α| * (s - θ) ^ (α - 1) * (r₂ - r₁)) := by gcongr
            _ = |c| * |α| * (s - θ) ^ (α - 1) * (r₂ - r₁) := by ring
        calc (c * ((r₂ - θ) ^ α - (r₁ - θ) ^ α)) ^ 2
            ≤ (|c * α| * (s - θ) ^ (α - 1) * (r₂ - r₁)) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = (c * α) ^ 2 * (r₂ - r₁) ^ 2 * (s - θ) ^ (2 * α - 2) := by
              rw [mul_pow, mul_pow, sq_abs, ← Real.rpow_natCast ((s - θ) ^ _) 2,
                ← Real.rpow_mul (by linarith),
                show (α - 1) * ((2 : ℕ) : ℝ) = 2 * α - 2 by norm_num; ring]
              ring
      · simp [g, pastPowK, hθv]
    refine (integral_mono hf_int hg_int hle).trans_eq ?_
    rw [integral_indicator measurableSet_Iic, integral_const_mul,
      integral_Iic_sub_rpow (p := 2 * α - 2) (by linarith) hvs,
      show 2 * α - 2 + 1 = 2 * α - 1 by ring, mul_pow, mul_pow, mul_pow, div_pow, sq_abs, sq_abs,
      Real.sq_sqrt (by linarith), ← Real.rpow_natCast ((s - v) ^ _) 2,
      ← Real.rpow_mul (by linarith),
      show (α - 1 / 2) * ((2 : ℕ) : ℝ) = 2 * α - 1 by norm_num; ring,
      show 2 * α - 1 = -(1 - 2 * α) by ring]
    have hne : 1 - 2 * α ≠ 0 := by linarith
    field_simp [hne]
  have hrhs_nn : 0 ≤ |c * α| / √(1 - 2 * α) * (s - v) ^ (α - 1 / 2) * |r₂ - r₁| := by positivity
  nlinarith [norm_nonneg ((memLp_pastPowK (c := c) hα v r₂).toLp (pastPowK c α v r₂) -
    (memLp_pastPowK (c := c) hα v r₁).toLp (pastPowK c α v r₁))]

private lemma continuousOn_pastPowK {c α : ℝ} (hα : α < -(1 / 2 : ℝ)) (v : ℝ) :
    ContinuousOn (fun r ↦ (memLp_pastPowK (c := c) hα v r).toLp (pastPowK c α v r)) (Ioi v) := by
  intro r hr
  have hr' : v < r := mem_Ioi.mp hr
  have hmid : v < (v + r) / 2 := by linarith
  set C := |c * α| / √(1 - 2 * α) * ((v + r) / 2 - v) ^ (α - 1 / 2)
  have hC : 0 ≤ C := by positivity
  refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨min ((r - v) / 2) (ε / (C + 1)), lt_min (by linarith) (by positivity), fun x _ hx ↦ ?_⟩
  have hxr : |x - r| < min ((r - v) / 2) (ε / (C + 1)) := by simpa [Real.dist_eq] using hx
  have hxs : (v + r) / 2 ≤ x := by linarith [(abs_lt.mp (lt_of_lt_of_le hxr (min_le_left _ _))).1]
  have hrs : (v + r) / 2 ≤ r := by linarith
  rw [dist_eq_norm]
  calc ‖(memLp_pastPowK (c := c) hα v x).toLp (pastPowK c α v x) -
          (memLp_pastPowK (c := c) hα v r).toLp (pastPowK c α v r)‖
      ≤ C * |x - r| := norm_pastPowK_sub_le hα hmid hrs hxs
    _ ≤ (C + 1) * |x - r| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le hxr (min_le_right _ _)) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma intervalIntegral_pastPowK_of_deriv {c α : ℝ} (hα : α < -(1 / 2 : ℝ)) {v s r : ℝ}
    (hvs : v < s) (hsr : s ≤ r) {F : ℝ → ℝ → ℝ} (hF : ∀ x, MemLp (F x) 2 (volume : Measure ℝ))
    (hderiv : ∀ θ : ℝ, (∫ x in s..r, pastPowK c α v x θ) = F r θ - F s θ) :
    (∫ x in s..r, (memLp_pastPowK (c := c) hα v x).toLp (pastPowK c α v x)) =
      (hF r).toLp (F r) - (hF s).toLp (F s) := by
  refine ext_inner_left ℝ fun g ↦ ?_
  have hint_lp : IntervalIntegrable
      (fun x ↦ (memLp_pastPowK (c := c) hα v x).toLp (pastPowK c α v x)) volume s r :=
    (continuousOn_pastPowK hα v).mono
      (by rw [uIcc_of_le hsr]; exact fun x hx ↦ hvs.trans_le hx.1) |>.intervalIntegrable
  rw [← innerSL_apply_apply (𝕜 := ℝ) g, ← (innerSL ℝ g).intervalIntegral_comp_comm hint_lp,
    inner_sub_right]
  simp only [innerSL_apply_apply]
  have hinner_eq : ∀ x ∈ Ioc s r,
      ⟪g, (memLp_pastPowK (c := c) hα v x).toLp (pastPowK c α v x)⟫_ℝ =
        ∫ θ : ℝ, g θ * pastPowK c α v x θ := by
    intro x _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_pastPowK (c := c) hα v x).coeFn_toLp] with θ hθ
    rw [hθ]; simp [mul_comm]
  rw [intervalIntegral.integral_of_le hsr, setIntegral_congr_fun measurableSet_Ioc hinner_eq]
  have hprod_int : Integrable (Function.uncurry fun (x θ : ℝ) ↦ g θ * pastPowK c α v x θ)
      ((volume.restrict (Ioc s r)).prod volume) := by
    have hmeas_prod : AEStronglyMeasurable
        (Function.uncurry fun (x θ : ℝ) ↦ g θ * pastPowK c α v x θ)
        ((volume.restrict (Ioc s r)).prod volume) := by
      have hg_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.2)
          ((volume.restrict (Ioc s r)).prod volume) := (Lp.aestronglyMeasurable g).comp_snd
      have hk_m : Measurable (fun p : ℝ × ℝ ↦ pastPowK c α v p.1 p.2) := by
        unfold pastPowK
        exact Measurable.ite ((measurableSet_le measurable_snd measurable_const).inter
          (measurableSet_lt measurable_const measurable_fst))
          (measurable_const.mul ((measurable_fst.sub measurable_snd).pow_const _)) measurable_const
      exact hg_m.mul hk_m.aestronglyMeasurable
    rw [integrable_prod_iff hmeas_prod]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
      exact (Lp.memLp g).integrable_mul (memLp_pastPowK hα v x)
    · let B := ‖g‖ * (|c| / √(-(2 * α + 1)) * (s - v) ^ (α + 1 / 2))
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := B)).mono'
        hmeas_prod.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hvx : v < x := hvs.trans hx.1
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hcs : ∫ θ, ‖g θ * pastPowK c α v x θ‖ ≤
          ‖g‖ * ‖(memLp_pastPowK (c := c) hα v x).toLp (pastPowK c α v x)‖ := by
        have h1 : ∫ θ, ‖g θ * pastPowK c α v x θ‖ =
            ∫ θ, ‖g θ‖ * ‖(memLp_pastPowK (c := c) hα v x).toLp (pastPowK c α v x) θ‖ := by
          refine integral_congr_ae ?_
          filter_upwards [(memLp_pastPowK (c := c) hα v x).coeFn_toLp] with θ hθ
          rw [norm_mul, hθ]
        rw [h1]
        have h2p : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
        have hg2 : MemLp (⇑g) (ENNReal.ofReal 2) volume := by rw [h2p]; exact Lp.memLp g
        have hk2 : MemLp (⇑((memLp_pastPowK (c := c) hα v x).toLp (pastPowK c α v x)))
            (ENNReal.ofReal 2) volume := by rw [h2p]; exact Lp.memLp _
        have h := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hg2 hk2
        have hnorm_eq (u : Lp ℝ 2 (volume : Measure ℝ)) :
            (∫ θ : ℝ, ‖u θ‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖u‖ := by
          have hsq : ∫ θ : ℝ, ‖u θ‖ ^ (2 : ℝ) = ‖u‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine integral_congr_ae (.of_forall fun θ ↦ ?_)
            simp [sq]
          rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg u)]
        rwa [hnorm_eq g, hnorm_eq _] at h
      refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg g))
      have hnorm_le : ‖(memLp_pastPowK (c := c) hα v x).toLp (pastPowK c α v x)‖ ^ 2 ≤
          (|c| / √(-(2 * α + 1)) * (s - v) ^ (α + 1 / 2)) ^ 2 := by
        rw [norm_toLp_sq_eq_integral_sq, integral_pastPowK_sq hα hvx, mul_pow, div_pow, sq_abs,
          Real.sq_sqrt (by linarith), ← Real.rpow_natCast ((s - v) ^ _) 2,
          ← Real.rpow_mul (by linarith),
          show (α + 1 / 2) * ((2 : ℕ) : ℝ) = 2 * α + 1 by norm_num; ring]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg c) (by linarith))
        have hpos_exp : 0 < -(2 * α + 1) := by linarith
        rw [show 2 * α + 1 = -(-(2 * α + 1)) by ring, Real.rpow_neg (sub_nonneg.mpr hvx.le),
          Real.rpow_neg (sub_nonneg.mpr hvs.le)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (sub_pos.mpr hvs) _)
          (Real.rpow_le_rpow (sub_nonneg.mpr hvs.le) (by linarith [hx.1]) hpos_exp.le)
      nlinarith [norm_nonneg ((memLp_pastPowK (c := c) hα v x).toLp (pastPowK c α v x)),
        show 0 ≤ |c| / √(-(2 * α + 1)) * (s - v) ^ (α + 1 / 2) by positivity]
  rw [integral_integral_swap hprod_int]
  have hinner_diff : ⟪g, (hF r).toLp (F r)⟫_ℝ - ⟪g, (hF s).toLp (F s)⟫_ℝ =
      ∫ θ : ℝ, g θ * (F r θ - F s θ) := by
    rw [L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner g _)
      (L2.integrable_inner g _)]
    refine integral_congr_ae ?_
    filter_upwards [(hF r).coeFn_toLp, (hF s).coeFn_toLp] with θ hr hs
    rw [hr, hs]; simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [hinner_diff]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  dsimp only
  rw [← intervalIntegral.integral_of_le hsr, intervalIntegral.integral_const_mul, hderiv θ]

/-- `mvnPastDerivKernel H v r` belongs to `L²(ℝ)` for `H < 1`. -/
theorem memLp_mvnPastDerivKernel {H : ℝ} (hH1 : H < 1) (v r : ℝ) :
    MemLp (mvnPastDerivKernel H v r) 2 (volume : Measure ℝ) :=
  memLp_pastPowK (c := H - 1 / 2) (α := H - 3 / 2) (by linarith) v r

/-- `mvnPastDeriv2Kernel H v r` belongs to `L²(ℝ)` for `H < 1`. -/
theorem memLp_mvnPastDeriv2Kernel {H : ℝ} (hH1 : H < 1) (v r : ℝ) :
    MemLp (mvnPastDeriv2Kernel H v r) 2 (volume : Measure ℝ) :=
  memLp_pastPowK (c := (H - 1 / 2) * (H - 3 / 2)) (α := H - 5 / 2) (by linarith) v r

/-- The `Lp ℝ 2 volume` class of `mvnPastDerivKernel H v r`. -/
def mvnPastDerivKernelLp (H : ℝ) (hH1 : H < 1) (v r : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_mvnPastDerivKernel hH1 v r).toLp (mvnPastDerivKernel H v r)

/-- The `Lp ℝ 2 volume` class of `mvnPastDeriv2Kernel H v r`. -/
def mvnPastDeriv2KernelLp (H : ℝ) (hH1 : H < 1) (v r : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_mvnPastDeriv2Kernel hH1 v r).toLp (mvnPastDeriv2Kernel H v r)

/-- `mvnPastDerivKernelLp` represents `mvnPastDerivKernel` Lebesgue-a.e. -/
theorem coeFn_mvnPastDerivKernelLp {H : ℝ} (hH1 : H < 1) (v r : ℝ) :
    ⇑(mvnPastDerivKernelLp H hH1 v r) =ᵐ[volume] mvnPastDerivKernel H v r :=
  MemLp.coeFn_toLp _

/-- `mvnPastDeriv2KernelLp` represents `mvnPastDeriv2Kernel` Lebesgue-a.e. -/
theorem coeFn_mvnPastDeriv2KernelLp {H : ℝ} (hH1 : H < 1) (v r : ℝ) :
    ⇑(mvnPastDeriv2KernelLp H hH1 v r) =ᵐ[volume] mvnPastDeriv2Kernel H v r :=
  MemLp.coeFn_toLp _

/-- `mvnPastDerivKernelLp H hH1 v r` vanishes Lebesgue-a.e. on `(v, ∞)`. -/
theorem mvnPastDerivKernelLp_ae_eq_zero_Ioi {H : ℝ} (hH1 : H < 1) (v r : ℝ) :
    mvnPastDerivKernelLp H hH1 v r =ᵐ[volume.restrict (Ioi v)] 0 := by
  change ∀ᵐ θ ∂volume.restrict (Ioi v), (mvnPastDerivKernelLp H hH1 v r : ℝ → ℝ) θ = 0
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [coeFn_mvnPastDerivKernelLp hH1 v r] with θ hθ hgt
  rw [hθ, mvnPastDerivKernel, ite_eq_right (fun h ↦ not_le.mpr hgt h.1)]

/-- `mvnPastDeriv2KernelLp H hH1 v r` vanishes Lebesgue-a.e. on `(v, ∞)`. -/
theorem mvnPastDeriv2KernelLp_ae_eq_zero_Ioi {H : ℝ} (hH1 : H < 1) (v r : ℝ) :
    mvnPastDeriv2KernelLp H hH1 v r =ᵐ[volume.restrict (Ioi v)] 0 := by
  change ∀ᵐ θ ∂volume.restrict (Ioi v), (mvnPastDeriv2KernelLp H hH1 v r : ℝ → ℝ) θ = 0
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [coeFn_mvnPastDeriv2KernelLp hH1 v r] with θ hθ hgt
  rw [hθ, mvnPastDeriv2Kernel, ite_eq_right (fun h ↦ not_le.mpr hgt h.1)]

/-- Exact squared `L²(ℝ)` norm of the first-derivative past kernel (`H < 1`, `v < r`):
`‖mvnPastDerivKernelLp H hH1 v r‖ ^ 2 = (H - 1 / 2) ^ 2 / (2 - 2 * H) * (r - v) ^ (2 * H - 2)`. -/
@[simp, grind =]
theorem norm_mvnPastDerivKernelLp_sq {H : ℝ} (hH1 : H < 1) {v r : ℝ} (hvr : v < r) :
    ‖mvnPastDerivKernelLp H hH1 v r‖ ^ 2 =
      (H - 1 / 2) ^ 2 / (2 - 2 * H) * (r - v) ^ (2 * H - 2) := by
  rw [mvnPastDerivKernelLp, norm_toLp_sq_eq_integral_sq]
  have h := integral_pastPowK_sq (c := H - 1 / 2) (α := H - 3 / 2) (by linarith) hvr
  have heq : 2 * (H - 3 / 2) + 1 = 2 * H - 2 := by ring
  have hneg : -(2 * (H - 3 / 2) + 1) = 2 - 2 * H := by ring
  rw [hneg, heq] at h
  exact h

/-- Exact squared `L²(ℝ)` norm of the second-derivative past kernel (`H < 1`, `v < r`):
`‖mvnPastDeriv2KernelLp H hH1 v r‖ ^ 2 =`
`((H - 1 / 2) * (H - 3 / 2)) ^ 2 / (4 - 2 * H) * (r - v) ^ (2 * H - 4)`. -/
@[simp, grind =]
theorem norm_mvnPastDeriv2KernelLp_sq {H : ℝ} (hH1 : H < 1) {v r : ℝ} (hvr : v < r) :
    ‖mvnPastDeriv2KernelLp H hH1 v r‖ ^ 2 =
      ((H - 1 / 2) * (H - 3 / 2)) ^ 2 / (4 - 2 * H) * (r - v) ^ (2 * H - 4) := by
  rw [mvnPastDeriv2KernelLp, norm_toLp_sq_eq_integral_sq]
  have h := integral_pastPowK_sq (c := (H - 1 / 2) * (H - 3 / 2)) (α := H - 5 / 2) (by linarith) hvr
  have heq : 2 * (H - 5 / 2) + 1 = 2 * H - 4 := by ring
  have hneg : -(2 * (H - 5 / 2) + 1) = 4 - 2 * H := by ring
  rw [hneg, heq] at h
  exact h

/-- Local Lipschitz bound for `mvnPastDerivKernelLp` in `Lp ℝ 2 volume` on `[s, ∞)` (`v < s`). -/
theorem norm_mvnPastDerivKernelLp_sub_le {H : ℝ} (hH1 : H < 1) {v s r₁ r₂ : ℝ}
    (hvs : v < s) (hr₁ : s ≤ r₁) (hr₂ : s ≤ r₂) :
    ‖mvnPastDerivKernelLp H hH1 v r₂ - mvnPastDerivKernelLp H hH1 v r₁‖ ≤
      |(H - 1 / 2) * (H - 3 / 2)| / √(4 - 2 * H) * (s - v) ^ (H - 2) * |r₂ - r₁| := by
  have h := norm_pastPowK_sub_le (c := H - 1 / 2) (α := H - 3 / 2) (by linarith) hvs hr₁ hr₂
  rw [show 1 - 2 * (H - 3 / 2) = 4 - 2 * H by ring,
    show H - 3 / 2 - 1 / 2 = H - 2 by ring] at h
  exact h

/-- Local Lipschitz bound for `mvnPastDeriv2KernelLp` in `Lp ℝ 2 volume` on `[s, ∞)` (`v < s`). -/
theorem norm_mvnPastDeriv2KernelLp_sub_le {H : ℝ} (hH1 : H < 1) {v s r₁ r₂ : ℝ}
    (hvs : v < s) (hr₁ : s ≤ r₁) (hr₂ : s ≤ r₂) :
    ‖mvnPastDeriv2KernelLp H hH1 v r₂ - mvnPastDeriv2KernelLp H hH1 v r₁‖ ≤
      |(H - 1 / 2) * (H - 3 / 2) * (H - 5 / 2)| / √(6 - 2 * H) * (s - v) ^ (H - 3) * |r₂ - r₁| := by
  have h := norm_pastPowK_sub_le (c := (H - 1 / 2) * (H - 3 / 2)) (α := H - 5 / 2)
    (by linarith) hvs hr₁ hr₂
  rw [show 1 - 2 * (H - 5 / 2) = 6 - 2 * H by ring,
    show H - 5 / 2 - 1 / 2 = H - 3 by ring] at h
  exact h

/-- `r ↦ mvnPastDerivKernelLp H hH1 v r` is continuous on `(v, ∞)`. -/
theorem continuousOn_mvnPastDerivKernelLp {H : ℝ} (hH1 : H < 1) (v : ℝ) :
    ContinuousOn (mvnPastDerivKernelLp H hH1 v) (Ioi v) :=
  continuousOn_pastPowK (c := H - 1 / 2) (α := H - 3 / 2) (by linarith) v

/-- `r ↦ mvnPastDeriv2KernelLp H hH1 v r` is continuous on `(v, ∞)`. -/
theorem continuousOn_mvnPastDeriv2KernelLp {H : ℝ} (hH1 : H < 1) (v : ℝ) :
    ContinuousOn (mvnPastDeriv2KernelLp H hH1 v) (Ioi v) :=
  continuousOn_pastPowK (c := (H - 1 / 2) * (H - 3 / 2)) (α := H - 5 / 2) (by linarith) v

/-- Bochner fundamental theorem of calculus in `Lp ℝ 2 volume` connecting `mvnPastDeriv2KernelLp`
and `mvnPastDerivKernelLp` on `[s, r]` (`v < s ≤ r`). -/
theorem intervalIntegral_mvnPastDeriv2KernelLp {H : ℝ} (hH1 : H < 1) {v s r : ℝ}
    (hvs : v < s) (hsr : s ≤ r) :
    ∫ x in s..r, mvnPastDeriv2KernelLp H hH1 v x =
      mvnPastDerivKernelLp H hH1 v r - mvnPastDerivKernelLp H hH1 v s := by
  refine intervalIntegral_pastPowK_of_deriv (c := (H - 1 / 2) * (H - 3 / 2)) (α := H - 5 / 2)
    (by linarith) hvs hsr (memLp_mvnPastDerivKernel hH1 v) fun θ ↦ ?_
  by_cases hθv : θ ≤ v
  · have hd : ∀ x ∈ uIcc s r, HasDerivAt (fun w : ℝ ↦ (H - 1 / 2) * (w - θ) ^ (H - 3 / 2))
        ((H - 1 / 2) * (H - 3 / 2) * (x - θ) ^ (H - 5 / 2)) x := fun x hx ↦ by
      rw [uIcc_of_le hsr] at hx
      have hpos : 0 < x - θ := by linarith [hx.1]
      have h1 := (((hasDerivAt_id x).sub_const θ).rpow_const (p := H - 3 / 2)
        (Or.inl hpos.ne')).const_mul (H - 1 / 2)
      refine h1.congr_deriv ?_
      simp only [id_eq, show H - 3 / 2 - 1 = H - 5 / 2 by ring]; ring
    have hcont : ContinuousOn (fun x : ℝ ↦ (H - 1 / 2) * (H - 3 / 2) * (x - θ) ^ (H - 5 / 2))
        (uIcc s r) := by
      refine continuousOn_const.mul ?_
      refine ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) fun x hx ↦ ?_
      rw [uIcc_of_le hsr] at hx
      exact Or.inl (by linarith [hx.1])
    have hcongr : EqOn (fun x : ℝ ↦ pastPowK ((H - 1 / 2) * (H - 3 / 2)) (H - 5 / 2) v x θ)
        (fun x : ℝ ↦ (H - 1 / 2) * (H - 3 / 2) * (x - θ) ^ (H - 5 / 2)) (uIcc s r) := fun x hx ↦ by
      rw [uIcc_of_le hsr] at hx
      dsimp only
      rw [pastPowK, ite_eq_left ⟨hθv, lt_of_lt_of_le hvs hx.1⟩]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable,
      mvnPastDerivKernel, mvnPastDerivKernel, ite_eq_left ⟨hθv, lt_of_lt_of_le hvs hsr⟩,
      ite_eq_left ⟨hθv, hvs⟩]
  · simp [pastPowK, mvnPastDerivKernel, hθv]

/-- Bochner fundamental theorem of calculus in `Lp ℝ 2 volume` connecting `mvnPastDerivKernelLp`
and `mvnPastKernelLp` on `[s, r]` (`0 < H < 1`, `v < s ≤ r`). -/
theorem intervalIntegral_mvnPastDerivKernelLp {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) {v s r : ℝ}
    (hvs : v < s) (hsr : s ≤ r) :
    ∫ x in s..r, mvnPastDerivKernelLp H hH1 v x =
      mvnPastKernelLp H hH0 hH1 v r - mvnPastKernelLp H hH0 hH1 v s := by
  refine intervalIntegral_pastPowK_of_deriv (c := H - 1 / 2) (α := H - 3 / 2)
    (by linarith) hvs hsr (memLp_mvnPastKernel hH0 hH1 v) fun θ ↦ ?_
  by_cases hθv : θ ≤ v
  · have hd : ∀ x ∈ uIcc s r, HasDerivAt (fun w : ℝ ↦ (w - θ) ^ (H - 1 / 2))
        ((H - 1 / 2) * (x - θ) ^ (H - 3 / 2)) x := fun x hx ↦ by
      rw [uIcc_of_le hsr] at hx
      have hpos : 0 < x - θ := by linarith [hx.1]
      have h1 := ((hasDerivAt_id x).sub_const θ).rpow_const (p := H - 1 / 2) (Or.inl hpos.ne')
      refine h1.congr_deriv ?_
      simp only [id_eq, show H - 1 / 2 - 1 = H - 3 / 2 by ring]; ring
    have hcont : ContinuousOn (fun x : ℝ ↦ (H - 1 / 2) * (x - θ) ^ (H - 3 / 2))
        (uIcc s r) := by
      refine continuousOn_const.mul ?_
      refine ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) fun x hx ↦ ?_
      rw [uIcc_of_le hsr] at hx
      exact Or.inl (by linarith [hx.1])
    have hcongr : EqOn (fun x : ℝ ↦ pastPowK (H - 1 / 2) (H - 3 / 2) v x θ)
        (fun x : ℝ ↦ (H - 1 / 2) * (x - θ) ^ (H - 3 / 2)) (uIcc s r) := fun x hx ↦ by
      rw [uIcc_of_le hsr] at hx
      dsimp only
      rw [pastPowK, ite_eq_left ⟨hθv, lt_of_lt_of_le hvs hx.1⟩]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable,
      mvnPastKernel, mvnPastKernel, ite_eq_left hθv, ite_eq_left hθv, mvnKernel_apply,
      mvnKernel_apply, ite_eq_left (lt_of_le_of_lt hθv (lt_of_lt_of_le hvs hsr)),
      ite_eq_left (lt_of_le_of_lt hθv hvs), sub_sub_sub_cancel_right]
  · simp [pastPowK, mvnPastKernel, hθv]

end PastMidDerivKernels

end ProbabilityTheory
