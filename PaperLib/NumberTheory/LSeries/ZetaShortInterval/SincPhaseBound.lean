module

public import PaperLib.NumberTheory.LSeries.ZetaShortInterval.SincDirichlet

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Uniform Bound for the Oscillatory Sinc Phase-Kernel Integral

This module proves uniform boundedness of $\int_0^Y \varphi_v(y)\,\frac{dy}{y}$ over all
$(v, Y) \in [-1, 1] \times (0, \infty)$,
decomposing $\mathrm{sgn}_{\sin}(y) = \frac{4}{\pi}\sin y + r(y)$ so that the first Fourier
harmonic reduces to the bounded sine integral while the remainder has a uniformly bounded
antiderivative across $v \in [-1, 1]$.

## Main declarations

- `RiemannZeta.exists_abs_integral_sincPhaseKernel_le`
-/

@[expose] public section

open Complex Filter MeasureTheory
open scoped Interval Real Topology

namespace RiemannZeta

/-! ### 3. Uniform Bound on $\int_0^Y \varphi_v(y)\,\frac{dy}{y}$ -/

private lemma abs_integral_sin_div_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |∫ t in a..b, Real.sin t / t| ≤ 6 := by
  have hi : ∀ u w : ℝ, 0 ≤ u → u ≤ w →
      IntervalIntegrable (fun t : ℝ ↦ Real.sin t / t) volume u w := by
    intro u w hu huw
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huw]
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      ((Real.continuous_sin.measurable.div measurable_id).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := hu.trans_lt ht.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
    exact (div_le_one ht0).mpr (by simpa [abs_of_pos ht0] using Real.abs_sin_le_abs (x := t))
  have hge1 : ∀ u w : ℝ, 1 ≤ u → u ≤ w → |∫ t in u..w, Real.sin t / t| ≤ 3 := by
    intro u w hu huw
    have hd : ∀ t ∈ Set.uIcc u w,
        HasDerivAt (fun x : ℝ ↦ -(Real.cos x / x)) (Real.sin t / t + Real.cos t / t ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le huw] at ht
      have ht0 : t ≠ 0 := (zero_lt_one.trans_le (hu.trans ht.1)).ne'
      exact ((Real.hasDerivAt_cos t).div (hasDerivAt_id t) ht0).neg.congr_deriv
        (by dsimp only [id_eq]; field_simp [ht0]; ring)
    have hic : IntervalIntegrable (fun t : ℝ ↦ Real.cos t / t ^ 2) volume u w :=
      (Real.continuous_cos.continuousOn.div (continuousOn_id.pow 2)
        fun t (ht : t ∈ Set.Icc u w) ↦
          (sq_pos_of_pos (zero_lt_one.trans_le (hu.trans ht.1))).ne').intervalIntegrable_of_Icc huw
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hi u w (zero_le_one.trans hu) huw).add hic)
    rw [intervalIntegral.integral_add (hi u w (zero_le_one.trans hu) huw) hic] at hftc
    have hcos_int : |∫ t in u..w, Real.cos t / t ^ 2| ≤ 1 := by
      have hi_inv2 : IntervalIntegrable (fun t : ℝ ↦ (t ^ 2)⁻¹) volume u w :=
        (continuousOn_inv₀.comp (continuousOn_id.pow 2)
          fun t (ht : t ∈ Set.Icc u w) ↦
            (sq_pos_of_pos (zero_lt_one.trans_le (hu.trans ht.1))).ne').intervalIntegrable_of_Icc
          huw
      calc |∫ t in u..w, Real.cos t / t ^ 2|
          ≤ ∫ t in u..w, |Real.cos t / t ^ 2| := intervalIntegral.abs_integral_le_integral_abs huw
        _ ≤ ∫ t in u..w, (t ^ 2)⁻¹ :=
            intervalIntegral.integral_mono_on huw hic.abs hi_inv2 fun t ht ↦ by
              rw [abs_div, abs_of_pos (sq_pos_of_pos (zero_lt_one.trans_le (hu.trans ht.1))),
                div_eq_mul_inv]
              exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg t)) (Real.abs_cos_le_one t)
        _ = u⁻¹ - w⁻¹ := by
            have hd2 : ∀ t ∈ Set.uIcc u w, HasDerivAt (fun x : ℝ ↦ -x⁻¹) ((t ^ 2)⁻¹) t :=
              fun t ht ↦ by
                rw [Set.uIcc_of_le huw] at ht
                exact (hasDerivAt_inv
                  (zero_lt_one.trans_le (hu.trans ht.1)).ne').neg.congr_deriv (by ring)
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hi_inv2]; ring
        _ ≤ 1 := by
            have : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
            have : 0 ≤ w⁻¹ := inv_nonneg.mpr (zero_le_one.trans (hu.trans huw))
            linarith
    have hu_b : |Real.cos u / u| ≤ 1 := by
      rw [abs_div, abs_of_pos (zero_lt_one.trans_le hu)]
      exact (div_le_one (zero_lt_one.trans_le hu)).mpr ((Real.abs_cos_le_one u).trans hu)
    have hw_b : |Real.cos w / w| ≤ 1 := by
      rw [abs_div, abs_of_pos (zero_lt_one.trans_le (hu.trans huw))]
      exact (div_le_one (zero_lt_one.trans_le (hu.trans huw))).mpr
        ((Real.abs_cos_le_one w).trans (hu.trans huw))
    have heq : (∫ t in u..w, Real.sin t / t) =
        -(Real.cos w / w) + (Real.cos u / u) - ∫ t in u..w, Real.cos t / t ^ 2 := by linarith
    rw [heq]
    calc |-(Real.cos w / w) + Real.cos u / u - ∫ t in u..w, Real.cos t / t ^ 2|
        ≤ |-(Real.cos w / w) + Real.cos u / u| + |∫ t in u..w, Real.cos t / t ^ 2| := abs_sub _ _
      _ ≤ |-(Real.cos w / w)| + |Real.cos u / u| + |∫ t in u..w, Real.cos t / t ^ 2| := by
          gcongr; exact abs_add_le _ _
      _ ≤ 1 + 1 + 1 := by rw [abs_neg]; linarith
      _ = 3 := by norm_num
  have hle1 : ∀ u w : ℝ, 0 ≤ u → u ≤ w → w ≤ 1 → |∫ t in u..w, Real.sin t / t| ≤ 1 := by
    intro u w hu huw hw1
    calc |∫ t in u..w, Real.sin t / t|
        ≤ ∫ t in u..w, |Real.sin t / t| := intervalIntegral.abs_integral_le_integral_abs huw
      _ ≤ ∫ _ in u..w, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_ae_restrict huw (hi u w hu huw).abs
            intervalIntegrable_const ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc,
            ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with t ht ht0
          have htpos : 0 < t := lt_of_le_of_ne (hu.trans ht.1) (Ne.symm ht0)
          rw [abs_div, abs_of_pos htpos]
          exact (div_le_one htpos).mpr
            (by simpa [abs_of_pos htpos] using Real.abs_sin_le_abs (x := t))
      _ = w - u := by simp
      _ ≤ 1 := by linarith
  by_cases ha1 : 1 ≤ a
  · exact (hge1 a b ha1 hab).trans (by norm_num)
  · push Not at ha1
    by_cases hb1 : b ≤ 1
    · exact (hle1 a b ha hab hb1).trans (by norm_num)
    · push Not at hb1
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi a 1 ha ha1.le)
        (hi 1 b zero_le_one hb1.le)]
      exact (abs_add_le _ _).trans
        (by linarith [hle1 a 1 ha ha1.le le_rfl, hge1 1 b le_rfl hb1.le])

private lemma abs_tan_div_sub_four_div_pi_le {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    |Real.tan (π * v / 2) / v - 4 / (π * (1 - v ^ 2))| ≤ 10 := by
  by_cases hv_half : v ≤ 1 / 2
  · have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (π * v / 2) := by
      have h1 : π * v / 2 ≤ π / 4 := by nlinarith [Real.pi_pos]
      have h2 := Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, h1.trans (by linarith [Real.pi_pos])⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ h1
      rw [Real.cos_pi_div_four] at h2
      have hsq : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      linarith
    have htan : |Real.tan (π * v / 2) / v| ≤ π := by
      rw [Real.tan_eq_sin_div_cos, div_div, abs_div,
        abs_of_pos (mul_pos (by linarith) hv0)]
      have hsin : |Real.sin (π * v / 2)| ≤ π * v / 2 := by
        simpa [abs_of_pos (by positivity : 0 < π * v / 2)] using
          Real.abs_sin_le_abs (x := π * v / 2)
      calc |Real.sin (π * v / 2)| / (Real.cos (π * v / 2) * v)
          ≤ (π * v / 2) / ((1 / 2) * v) :=
            div_le_div₀ (by positivity) hsin (by positivity) (by nlinarith)
        _ = π := by field_simp [hv0.ne']
    have hrat : |4 / (π * (1 - v ^ 2))| ≤ 2 := by
      have hv2 : v ^ 2 ≤ 1 / 4 := by nlinarith
      have hden : 2 ≤ π * (1 - v ^ 2) := by nlinarith [Real.pi_gt_three]
      rw [abs_of_pos (div_pos (by norm_num) (by linarith))]
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact (abs_sub _ _).trans (by linarith [Real.pi_lt_four])
  · push Not at hv_half
    set w : ℝ := 1 - v
    have hw0 : 0 < w := sub_pos.mpr hv1
    have hw_half : w ≤ 1 / 2 := by linarith
    set θ : ℝ := π * w / 2
    have hθ0 : 0 < θ := by positivity
    have hθ_le : θ ≤ π / 4 := by dsimp [θ]; nlinarith [Real.pi_pos]
    have htan_eq : Real.tan (π * v / 2) = Real.cos θ / Real.sin θ := by
      rw [show π * v / 2 = π / 2 - θ by dsimp [θ, w]; ring,
        Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    have hsin_ge : θ / 2 ≤ Real.sin θ := by
      have h := Real.le_sin_mul (x := w) hw0.le (by linarith)
      rw [show π / 2 * w = θ by dsimp [θ]; ring] at h
      have hpi4 : π / 4 ≤ 1 := by linarith [Real.pi_lt_four]
      dsimp [θ]; nlinarith
    have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) hsin_ge
    have hid : Real.tan (π * v / 2) / v - 4 / (π * (1 - v ^ 2)) =
        (Real.cos θ / Real.sin θ - θ⁻¹) / v + 2 / (π * v * (1 + v)) := by
      rw [htan_eq]
      have h1v2 : 1 - v ^ 2 = w * (1 + v) := by dsimp [w]; ring
      rw [h1v2]; dsimp [θ]
      field_simp [hv0.ne', hw0.ne', Real.pi_pos.ne', hsin_pos.ne', (by linarith : 1 + v ≠ 0)]
      ring
    rw [hid]
    have h1 : |(Real.cos θ / Real.sin θ - θ⁻¹) / v| ≤ 4 := by
      rw [abs_div, abs_of_pos hv0]
      have hcot : |Real.cos θ / Real.sin θ - θ⁻¹| ≤ 2 := by
        rw [(show Real.cos θ / Real.sin θ - θ⁻¹ =
            (θ * Real.cos θ - Real.sin θ) / (θ * Real.sin θ) by
          field_simp [hθ0.ne', hsin_pos.ne'])]
        rw [abs_div, abs_of_pos (mul_pos hθ0 hsin_pos)]
        have hnum : |θ * Real.cos θ - Real.sin θ| ≤ θ ^ 3 / 3 := by
          have h := (abs_sinc_deriv_le hθ0).trans (min_le_left _ _)
          rw [abs_div, abs_of_pos (sq_pos_of_pos hθ0)] at h
          have hmul := mul_le_mul_of_nonneg_right h (sq_nonneg θ)
          rw [div_mul_cancel₀ _ (sq_pos_of_pos hθ0).ne'] at hmul
          linarith
        calc |θ * Real.cos θ - Real.sin θ| / (θ * Real.sin θ)
            ≤ (θ ^ 3 / 3) / (θ * (θ / 2)) :=
              div_le_div₀ (by positivity) hnum (by positivity)
                (mul_le_mul_of_nonneg_left hsin_ge hθ0.le)
          _ = 2 * θ / 3 := by field_simp [hθ0.ne']
          _ ≤ 2 := by linarith [Real.pi_lt_four]
      calc |Real.cos θ / Real.sin θ - θ⁻¹| / v ≤ 2 / (1 / 2) :=
            div_le_div₀ (by norm_num) hcot (by norm_num) hv_half.le
        _ = 4 := by norm_num
    have h2 : |2 / (π * v * (1 + v))| ≤ 2 := by
      have hden : 1 ≤ π * v * (1 + v) := by nlinarith [Real.pi_gt_three]
      rw [abs_of_pos (div_pos two_pos (by linarith))]
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact (abs_add_le _ _).trans (by linarith)

private lemma bounded_antideriv_remainder_cos :
    ∃ M : ℝ, 0 < M ∧ ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ y : ℝ, π ≤ y →
      |∫ t in π..y, (sinSign t - (4 / π) * Real.sin t) * Real.cos (v * t)| ≤ M := by
  let r : ℝ → ℝ := fun t ↦ sinSign t - (4 / π) * Real.sin t
  have hr_bd : ∀ t : ℝ, |r t| ≤ 3 := fun t ↦ by
    dsimp only [r]
    have h4pi : 4 / π ≤ 2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.two_le_pi])
    calc |sinSign t - 4 / π * Real.sin t| ≤ |sinSign t| + |4 / π * Real.sin t| := abs_sub _ _
      _ = 1 + (4 / π) * |Real.sin t| := by
          rw [abs_sinSign, abs_mul, abs_of_pos (by positivity : 0 < 4 / π)]
      _ ≤ 1 + 2 * 1 := by nlinarith [Real.abs_sin_le_one t, abs_nonneg (Real.sin t)]
      _ = 3 := by norm_num
  have hr_int : ∀ v a b : ℝ, IntervalIntegrable (fun t ↦ r t * Real.cos (v * t)) volume a b :=
    fun v a b ↦ (intervalIntegrable_const (c := (3 : ℝ))).mono_fun'
      (((measurable_sinSign.sub (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul]
        calc |r t| * |Real.cos (v * t)| ≤ 3 * 1 :=
              mul_le_mul (hr_bd t) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
          _ = 3 := mul_one 3)
  -- For any N ≥ 1 and v ∈ [-1, 1], |∫_π^{N π} r(t) cos(v t) dt| ≤ 20
  have hper : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ N : ℕ, 1 ≤ N →
      |∫ t in π..((N : ℝ) * π), r t * Real.cos (v * t)| ≤ 20 := by
    intro v hv N hN
    -- Even in v, so reduce to v ∈ [0, 1]
    suffices hnn : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        |∫ t in π..((N : ℝ) * π), r t * Real.cos (u * t)| ≤ 20 by
      rcases le_total 0 v with hv0 | hv0
      · exact hnn v hv0 hv.2
      · have heq : (fun t : ℝ ↦ r t * Real.cos (v * t)) =
            fun t ↦ r t * Real.cos ((-v) * t) := by
          ext t; rw [neg_mul, Real.cos_neg]
        rw [heq]; exact hnn (-v) (by linarith) (by linarith [hv.1])
    intro u hu0 hu1
    rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · -- u = 0: ∫_{k π}^{(k+1) π} r(t) dt = (-1)^k (π - 8 / π)
      have hval : ∫ t in π..((N : ℝ) * π), r t * Real.cos (0 * t) =
          (∑ k ∈ Finset.Ico 1 N, (-1 : ℝ) ^ k) * (π - 8 / π) := by
        simp only [zero_mul, Real.cos_zero, mul_one]
        induction N with
        | zero => omega
        | succ m ih =>
          rcases eq_or_ne m 0 with rfl | hm0
          · simp
          · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (by simpa using hr_int 0 π ((m : ℝ) * π))
              (by simpa using hr_int 0 ((m : ℝ) * π) (((m + 1 : ℕ) : ℝ) * π)),
              ih hm1, Finset.sum_Ico_succ_top hm1, add_mul]
            congr 1
            have hle : (m : ℝ) * π ≤ ((m + 1 : ℕ) : ℝ) * π := by
              push_cast; linarith [Real.pi_pos]
            have hc : ∫ t in ((m : ℝ) * π)..(((m + 1 : ℕ) : ℝ) * π), r t =
                (-1 : ℝ) ^ m * ∫ t in (0 : ℝ)..π, (1 - (4 / π) * Real.sin t) := by
              have h1 : ∫ t in ((m : ℝ) * π)..(((m + 1 : ℕ) : ℝ) * π), r t =
                  (-1 : ℝ) ^ m * ∫ t in ((m : ℝ) * π)..(((m + 1 : ℕ) : ℝ) * π),
                    (1 - (4 / π) * Real.sin (t - (m : ℝ) * π)) := by
                rw [← intervalIntegral.integral_const_mul]
                refine intervalIntegral.integral_congr_ae ?_
                filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (((m + 1 : ℕ) : ℝ) * π))]
                  with t ht htI
                rw [Set.uIoc_of_le hle] at htI
                have hsin : Real.sin t = (-1 : ℝ) ^ m * Real.sin (t - (m : ℝ) * π) := by
                  have h := Real.sin_add_nat_mul_pi (t - (m : ℝ) * π) m
                  rwa [sub_add_cancel] at h
                dsimp only [r]
                rw [sinSign_eq_neg_one_pow htI.1 (lt_of_le_of_ne htI.2 (by simpa using ht)), hsin]
                ring
              rw [h1]; congr 1
              have hsh := intervalIntegral.integral_comp_sub_right
                (fun x : ℝ ↦ 1 - (4 / π) * Real.sin x) ((m : ℝ) * π)
                (a := (m : ℝ) * π) (b := ((m + 1 : ℕ) : ℝ) * π)
              rw [sub_self,
                show ((m + 1 : ℕ) : ℝ) * π - (m : ℝ) * π = π by push_cast; ring] at hsh
              exact hsh
            rw [hc, intervalIntegral.integral_sub intervalIntegrable_const
              (Real.continuous_sin.intervalIntegrable _ _ |>.const_mul _),
              intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_sin,
              Real.cos_zero, Real.cos_pi, sub_zero, smul_eq_mul, mul_one]
            ring
      rw [hval, abs_mul]
      have hsum : |∑ k ∈ Finset.Ico 1 N, (-1 : ℝ) ^ k| ≤ 1 := by
        have hfull : (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k) =
            1 + ∑ k ∈ Finset.Ico 1 N, (-1 : ℝ) ^ k := by
          have : Finset.range N = insert 0 (Finset.Ico 1 N) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [this, Finset.sum_insert (by simp), pow_zero]
        have h2 : ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k = (1 - (-1 : ℝ) ^ N) / 2 := by
          linarith [geom_sum_mul (-1 : ℝ) N]
        have heq : ∑ k ∈ Finset.Ico 1 N, (-1 : ℝ) ^ k = (-1 - (-1 : ℝ) ^ N) / 2 := by linarith
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : |-1 - (-1 : ℝ) ^ N| ≤ 2 :=
          (abs_sub _ _).trans (by
            rw [abs_neg, abs_one, abs_pow, abs_neg, abs_one, one_pow]; norm_num)
        linarith
      have hpi_b : |π - 8 / π| ≤ 4 := by
        have h1 : 8 / π ≤ 3 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
        have h2 : 0 < 8 / π := div_pos (by norm_num) Real.pi_pos
        rw [abs_le]; constructor <;> linarith [Real.pi_lt_four, Real.pi_gt_three]
      nlinarith [abs_nonneg (π - 8 / π)]
    · rcases eq_or_lt_of_le hu1 with rfl | hu_lt1
      · -- u = 1: each period integral ∫_{k π}^{(k+1) π} r(t) cos t dt = 0!
        have h0 : ∫ t in π..((N : ℝ) * π), r t * Real.cos (1 * t) = 0 := by
          simp only [one_mul]
          induction N with
          | zero => omega
          | succ m ih =>
            rcases eq_or_ne m 0 with rfl | hm0
            · simp
            · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
              rw [← intervalIntegral.integral_add_adjacent_intervals
                (by simpa using hr_int 1 π ((m : ℝ) * π))
                (by simpa using hr_int 1 ((m : ℝ) * π) (((m + 1 : ℕ) : ℝ) * π)), ih hm1, zero_add]
              have hle : (m : ℝ) * π ≤ ((m + 1 : ℕ) : ℝ) * π := by
                push_cast; linarith [Real.pi_pos]
              have hc : ∫ t in ((m : ℝ) * π)..(((m + 1 : ℕ) : ℝ) * π), r t * Real.cos t =
                  (-1 : ℝ) ^ m *
                    (∫ t in ((m : ℝ) * π)..(((m + 1 : ℕ) : ℝ) * π), Real.cos t) -
                  (4 / π) *
                    ∫ t in ((m : ℝ) * π)..(((m + 1 : ℕ) : ℝ) * π), Real.sin t * Real.cos t := by
                have hi1 : IntervalIntegrable (fun t : ℝ ↦ sinSign t * Real.cos t) volume
                    ((m : ℝ) * π) (((m + 1 : ℕ) : ℝ) * π) :=
                  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
                    ((measurable_sinSign.mul Real.continuous_cos.measurable).aestronglyMeasurable)
                    (Eventually.of_forall fun t ↦ by
                      dsimp only
                      rw [Real.norm_eq_abs, abs_mul, abs_sinSign, one_mul]
                      exact Real.abs_cos_le_one t)
                have hi2 : IntervalIntegrable (fun t : ℝ ↦ (4 / π) * Real.sin t * Real.cos t) volume
                    ((m : ℝ) * π) (((m + 1 : ℕ) : ℝ) * π) :=
                  (by fun_prop : Continuous _).intervalIntegrable _ _
                have heq : (fun t : ℝ ↦ r t * Real.cos t) =
                    fun t ↦ sinSign t * Real.cos t - (4 / π) * Real.sin t * Real.cos t := by
                  ext t; dsimp [r]; ring
                rw [heq, intervalIntegral.integral_sub hi1 hi2]
                congr 1
                · rw [← intervalIntegral.integral_const_mul]
                  refine intervalIntegral.integral_congr_ae ?_
                  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (((m + 1 : ℕ) : ℝ) * π))]
                    with t ht htI
                  rw [Set.uIoc_of_le hle] at htI
                  rw [sinSign_eq_neg_one_pow htI.1 (lt_of_le_of_ne htI.2 (by simpa using ht))]
                · rw [← intervalIntegral.integral_const_mul]
                  exact intervalIntegral.integral_congr fun _ _ ↦ by ring
              have hsc :
                  ∫ t in ((m : ℝ) * π)..(((m + 1 : ℕ) : ℝ) * π), Real.sin t * Real.cos t = 0 := by
                have hd : ∀ t ∈ Set.uIcc ((m : ℝ) * π) (((m + 1 : ℕ) : ℝ) * π),
                    HasDerivAt (fun x : ℝ ↦ Real.sin x ^ 2 / 2) (Real.sin t * Real.cos t) t :=
                  fun t _ ↦
                    (HasDerivAt.pow (Real.hasDerivAt_sin t) 2).div_const 2 |>.congr_deriv (by ring)
                rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
                  ((by fun_prop : Continuous _).intervalIntegrable _ _),
                  Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]; ring
              rw [hc, integral_cos, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi, hsc]; ring
        rw [h0, abs_zero]; norm_num
      · -- 0 < u < 1: exact complex geometric sum identity!
        set ζ : ℂ := -Complex.exp (((π * u : ℝ) : ℂ) * I)
        set I₀ : ℂ := ∫ t in (0 : ℝ)..π,
          ((1 - (4 / π) * Real.sin t : ℝ) : ℂ) * Complex.exp (((u * t : ℝ) : ℂ) * I)
        have h1ζ : 1 - ζ ≠ 0 := by
          intro h
          have hre := congrArg Complex.re h
          simp only [sub_re, one_re, neg_re, Complex.exp_ofReal_mul_I_re, zero_re, ζ] at hre
          have hlt : π * u < π := by nlinarith [Real.pi_pos]
          have hgt : -1 < Real.cos (π * u) := by
            rw [← Real.cos_pi]
            exact Real.strictAntiOn_cos ⟨by positivity, hlt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt
          linarith
        -- Evaluate I₀ / (1 - ζ) = ((Real.tan (π * u / 2) / u - 4 / (π * (1 - u ^ 2)) : ℝ) : ℂ)
        have hI₀_val : I₀ = (1 - ζ) *
            (((Real.tan (π * u / 2) / u - 4 / (π * (1 - u ^ 2)) : ℝ) : ℂ)) := by
          have hi_e : IntervalIntegrable
              (fun t : ℝ ↦ Complex.exp (((u * t : ℝ) : ℂ) * I)) volume 0 π :=
            (by fun_prop : Continuous _).intervalIntegrable _ _
          have hi_se : IntervalIntegrable (fun t : ℝ ↦
              ((Real.sin t : ℝ) : ℂ) * Complex.exp (((u * t : ℝ) : ℂ) * I)) volume 0 π :=
            (by fun_prop : Continuous _).intervalIntegrable _ _
          have hI₀_split : I₀ = (∫ t in (0 : ℝ)..π, Complex.exp (((u * t : ℝ) : ℂ) * I)) -
              ((4 / π : ℝ) : ℂ) * ∫ t in (0 : ℝ)..π,
                ((Real.sin t : ℝ) : ℂ) * Complex.exp (((u * t : ℝ) : ℂ) * I) := by
            dsimp only [I₀]
            rw [← intervalIntegral.integral_const_mul,
              ← intervalIntegral.integral_sub hi_e (hi_se.const_mul _)]
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            push_cast; ring
          have hE1 : ∫ t in (0 : ℝ)..π, Complex.exp (((u * t : ℝ) : ℂ) * I) =
              (Complex.exp (((π * u : ℝ) : ℂ) * I) - 1) / ((u : ℂ) * I) := by
            have hu_c : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
            have huI : (u : ℂ) * I ≠ 0 := mul_ne_zero hu_c I_ne_zero
            have hd : ∀ t ∈ Set.uIcc (0 : ℝ) π,
                HasDerivAt (fun x : ℝ ↦ Complex.exp (((u * x : ℝ) : ℂ) * I) / ((u : ℂ) * I))
                  (Complex.exp (((u * t : ℝ) : ℂ) * I)) t := fun t _ ↦ by
              have h1 : HasDerivAt (fun x : ℝ ↦ ((u * x : ℝ) : ℂ) * I) ((u : ℂ) * I) t := by
                have h' :=
                  ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (u : ℂ)).mul_const I
                refine h'.congr_of_eventuallyEq
                  (Eventually.of_forall fun x ↦ by
                    simp only [Complex.ofRealCLM_apply]; push_cast; ring)
                  |>.congr_deriv (by simp)
              exact (h1.cexp.div_const _).congr_deriv (by field_simp [huI, hu_c])
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_e]
            simp only [mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_comm u π]
            ring
          have hE2 : ∫ t in (0 : ℝ)..π,
              ((Real.sin t : ℝ) : ℂ) * Complex.exp (((u * t : ℝ) : ℂ) * I) =
              (1 + Complex.exp (((π * u : ℝ) : ℂ) * I)) / ((1 - u ^ 2 : ℝ) : ℂ) := by
            have h1u2 : ((1 - u ^ 2 : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (by nlinarith)
            have hd : ∀ t ∈ Set.uIcc (0 : ℝ) π,
                HasDerivAt (fun x : ℝ ↦
                  (((u : ℂ) * I * (Real.sin x : ℂ) - (Real.cos x : ℂ)) *
                    Complex.exp (((u * x : ℝ) : ℂ) * I)) / ((1 - u ^ 2 : ℝ) : ℂ))
                  (((Real.sin t : ℝ) : ℂ) * Complex.exp (((u * t : ℝ) : ℂ) * I)) t := fun t _ ↦ by
              have hs : HasDerivAt (fun x : ℝ ↦ (Real.sin x : ℂ)) (Real.cos t : ℂ) t :=
                (Real.hasDerivAt_sin t).ofReal_comp
              have hc : HasDerivAt (fun x : ℝ ↦ (Real.cos x : ℂ)) (-(Real.sin t : ℂ)) t := by
                simpa using (Real.hasDerivAt_cos t).ofReal_comp
              have he : HasDerivAt (fun x : ℝ ↦ Complex.exp (((u * x : ℝ) : ℂ) * I))
                  (((u : ℂ) * I) * Complex.exp (((u * t : ℝ) : ℂ) * I)) t := by
                have h1 : HasDerivAt (fun x : ℝ ↦ ((u * x : ℝ) : ℂ) * I) ((u : ℂ) * I) t := by
                  have h' :=
                    ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (u : ℂ)).mul_const I
                  refine h'.congr_of_eventuallyEq
                    (Eventually.of_forall fun x ↦ by
                      simp only [Complex.ofRealCLM_apply]; push_cast; ring)
                    |>.congr_deriv (by simp)
                simpa [mul_comm] using h1.cexp
              have hprod := ((hs.const_mul ((u : ℂ) * I)).sub hc).mul he
              refine (hprod.div_const _).congr_deriv ?_
              dsimp only [Pi.sub_apply]
              have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
              have h1u2' : (1 : ℂ) - (u : ℂ) ^ 2 ≠ 0 := by
                exact_mod_cast (by nlinarith : (1 : ℝ) - u ^ 2 ≠ 0)
              rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
              field_simp [h1u2']
              ring_nf; simp [Complex.I_sq]
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_se]
            simp only [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero, mul_zero,
              ofReal_zero, zero_mul, ofReal_neg, ofReal_one, Complex.exp_zero, mul_one,
              mul_comm u π]
            ring
          have h1ζ_eq : 1 - ζ = 1 + Complex.exp (((π * u : ℝ) : ℂ) * I) := by dsimp [ζ]; ring
          have htan_c : (Complex.exp (((π * u : ℝ) : ℂ) * I) - 1) / ((u : ℂ) * I) =
              (1 + Complex.exp (((π * u : ℝ) : ℂ) * I)) *
                ((Real.tan (π * u / 2) / u : ℝ) : ℂ) := by
            have huI : (u : ℂ) * I ≠ 0 :=
              mul_ne_zero (Complex.ofReal_ne_zero.mpr hu_pos.ne') I_ne_zero
            have hcos_nz : Real.cos (π * u / 2) ≠ 0 :=
              (Real.cos_pos_of_mem_Ioo
                ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
            have hhalf : Complex.exp (((π * u : ℝ) : ℂ) * I) =
                Complex.exp (((π * u / 2 : ℝ) : ℂ) * I) *
                  Complex.exp (((π * u / 2 : ℝ) : ℂ) * I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            have hconj : Complex.exp (((π * u / 2 : ℝ) : ℂ) * I) *
                Complex.exp (((-(π * u / 2) : ℝ) : ℂ) * I) = 1 := by
              rw [← Complex.exp_add]; simp
            have hsub_e : Complex.exp (((π * u / 2 : ℝ) : ℂ) * I) -
                Complex.exp (((-(π * u / 2) : ℝ) : ℂ) * I) =
                2 * (Real.sin (π * u / 2) : ℂ) * I := by
              rw [Complex.exp_mul_I, Complex.exp_mul_I]
              simp only [ofReal_neg, Complex.cos_neg, Complex.sin_neg]
              push_cast; ring
            have hadd_e : Complex.exp (((π * u / 2 : ℝ) : ℂ) * I) +
                Complex.exp (((-(π * u / 2) : ℝ) : ℂ) * I) =
                2 * (Real.cos (π * u / 2) : ℂ) := by
              rw [Complex.exp_mul_I, Complex.exp_mul_I]
              simp only [ofReal_neg, Complex.cos_neg, Complex.sin_neg]
              push_cast; ring
            rw [Real.tan_eq_sin_div_cos]
            have hnum : Complex.exp (((π * u : ℝ) : ℂ) * I) - 1 =
                Complex.exp (((π * u / 2 : ℝ) : ℂ) * I) *
                  (2 * (Real.sin (π * u / 2) : ℂ) * I) := by
              rw [← hsub_e, mul_sub, hhalf, hconj]
            have hden : 1 + Complex.exp (((π * u : ℝ) : ℂ) * I) =
                Complex.exp (((π * u / 2 : ℝ) : ℂ) * I) * (2 * (Real.cos (π * u / 2) : ℂ)) := by
              rw [← hadd_e, mul_add, hhalf, hconj, add_comm]
            have hcos_c : Complex.cos ((π : ℂ) * (u : ℂ) / 2) ≠ 0 := by
              simpa [Complex.ofReal_cos] using Complex.ofReal_ne_zero.mpr hcos_nz
            rw [hnum, hden]; push_cast
            field_simp [huI, Complex.ofReal_ne_zero.mpr hu_pos.ne', hcos_c, I_ne_zero]
          have h1u2_c : (1 : ℂ) - (u : ℂ) ^ 2 ≠ 0 := by
            exact_mod_cast (by nlinarith : (1 : ℝ) - u ^ 2 ≠ 0)
          rw [hI₀_split, hE1, hE2, htan_c, ← h1ζ_eq]
          push_cast
          field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, h1u2_c]
        have hcomplex : ∫ t in π..((N : ℝ) * π),
            (r t : ℂ) * Complex.exp (((u * t : ℝ) : ℂ) * I) =
            (∑ k ∈ Finset.Ico 1 N, ζ ^ k) * I₀ := by
          induction N with
          | zero => omega
          | succ m ih =>
            rcases eq_or_ne m 0 with rfl | hm0
            · simp
            · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
              have hi : ∀ a b : ℝ, IntervalIntegrable
                  (fun t : ℝ ↦ (r t : ℂ) * Complex.exp (((u * t : ℝ) : ℂ) * I)) volume a b :=
                fun a b ↦ (intervalIntegrable_const (c := (3 : ℝ))).mono_fun'
                  (((Complex.continuous_ofReal.measurable.comp
                    (measurable_sinSign.sub (by fun_prop))).mul (by fun_prop)).aestronglyMeasurable)
                  (Eventually.of_forall fun t ↦ by
                    dsimp only
                    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                      Complex.norm_exp_ofReal_mul_I, mul_one]
                    exact hr_bd t)
              rw [← intervalIntegral.integral_add_adjacent_intervals (hi π _) (hi _ _), ih hm1,
                Finset.sum_Ico_succ_top hm1, add_mul]
              congr 1
              have hle : (m : ℝ) * π ≤ ((m + 1 : ℕ) : ℝ) * π := by
                push_cast; linarith [Real.pi_pos]
              have hc : ∫ t in ((m : ℝ) * π)..(((m + 1 : ℕ) : ℝ) * π),
                  (r t : ℂ) * Complex.exp (((u * t : ℝ) : ℂ) * I) =
                  ((-1 : ℂ) ^ m) * ∫ t in ((m : ℝ) * π)..(((m + 1 : ℕ) : ℝ) * π),
                    ((1 - (4 / π) * Real.sin (t - (m : ℝ) * π) : ℝ) : ℂ) *
                      Complex.exp (((u * t : ℝ) : ℂ) * I) := by
                rw [← intervalIntegral.integral_const_mul]
                refine intervalIntegral.integral_congr_ae ?_
                filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (((m + 1 : ℕ) : ℝ) * π))]
                  with t ht htI
                rw [Set.uIoc_of_le hle] at htI
                have hsin : Real.sin t = (-1 : ℝ) ^ m * Real.sin (t - (m : ℝ) * π) := by
                  have h := Real.sin_add_nat_mul_pi (t - (m : ℝ) * π) m
                  rwa [sub_add_cancel] at h
                dsimp only [r]
                rw [sinSign_eq_neg_one_pow htI.1 (lt_of_le_of_ne htI.2 (by simpa using ht)), hsin]
                push_cast; ring
              rw [hc]
              have hshift := intervalIntegral.integral_comp_add_right
                (fun x : ℝ ↦ ((1 - (4 / π) * Real.sin (x - (m : ℝ) * π) : ℝ) : ℂ) *
                  Complex.exp (((u * x : ℝ) : ℂ) * I)) ((m : ℝ) * π) (a := (0 : ℝ)) (b := π)
              rw [zero_add,
                show π + (m : ℝ) * π = ((m + 1 : ℕ) : ℝ) * π by push_cast; ring] at hshift
              rw [← hshift]
              have hfac : ∀ x : ℝ,
                  ((1 - (4 / π) * Real.sin (x + (m : ℝ) * π - (m : ℝ) * π) : ℝ) : ℂ) *
                    Complex.exp (((u * (x + (m : ℝ) * π) : ℝ) : ℂ) * I) =
                  Complex.exp (((π * u : ℝ) : ℂ) * I) ^ m *
                    (((1 - (4 / π) * Real.sin x : ℝ) : ℂ) *
                      Complex.exp (((u * x : ℝ) : ℂ) * I)) := by
                intro x
                rw [add_sub_cancel_right, ← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
                congr 2; push_cast; ring
              simp_rw [hfac, intervalIntegral.integral_const_mul]
              dsimp only [ζ, I₀]; rw [neg_eq_neg_one_mul, mul_pow]; ring
        have hre : (∫ t in π..((N : ℝ) * π),
            (r t : ℂ) * Complex.exp (((u * t : ℝ) : ℂ) * I)).re =
            ∫ t in π..((N : ℝ) * π), r t * Real.cos (u * t) := by
          have hi : IntervalIntegrable
              (fun t : ℝ ↦ (r t : ℂ) * Complex.exp (((u * t : ℝ) : ℂ) * I)) volume π
              ((N : ℝ) * π) :=
            (intervalIntegrable_const (c := (3 : ℝ))).mono_fun'
              (((Complex.continuous_ofReal.measurable.comp
                (measurable_sinSign.sub (by fun_prop))).mul (by fun_prop)).aestronglyMeasurable)
              (Eventually.of_forall fun t ↦ by
                dsimp only
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
                exact hr_bd t)
          change Complex.reCLM (∫ t in π..((N : ℝ) * π),
            (r t : ℂ) * Complex.exp (((u * t : ℝ) : ℂ) * I)) = _
          rw [← Complex.reCLM.intervalIntegral_comp_comm hi]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          change ((r t : ℂ) * Complex.exp (((u * t : ℝ) : ℂ) * I)).re = _
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
        have hgeom : (∑ k ∈ Finset.Ico 1 N, ζ ^ k) * (1 - ζ) = ζ - ζ ^ N := by
          have hfull : (∑ k ∈ Finset.range N, ζ ^ k) = 1 + ∑ k ∈ Finset.Ico 1 N, ζ ^ k := by
            have : Finset.range N = insert 0 (Finset.Ico 1 N) := by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [this, Finset.sum_insert (by simp), pow_zero]
          have hg := geom_sum_mul ζ N
          rw [hfull] at hg; linear_combination -hg
        have hζ1 : ‖ζ‖ = 1 := by dsimp [ζ]; rw [norm_neg, Complex.norm_exp_ofReal_mul_I]
        rw [← hre]
        calc |(∫ t in π..((N : ℝ) * π), (r t : ℂ) * Complex.exp (((u * t : ℝ) : ℂ) * I)).re|
            ≤ ‖∫ t in π..((N : ℝ) * π), (r t : ℂ) * Complex.exp (((u * t : ℝ) : ℂ) * I)‖ :=
              Complex.abs_re_le_norm _
          _ = ‖(ζ - ζ ^ N) *
                (((Real.tan (π * u / 2) / u - 4 / (π * (1 - u ^ 2)) : ℝ) : ℂ))‖ := by
              rw [hcomplex, hI₀_val, ← mul_assoc, hgeom]
          _ = ‖ζ - ζ ^ N‖ * |Real.tan (π * u / 2) / u - 4 / (π * (1 - u ^ 2))| := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 2 * 10 := by
              have h1 : ‖ζ - ζ ^ N‖ ≤ 2 :=
                (norm_sub_le _ _).trans (by rw [norm_pow, hζ1, one_pow]; norm_num)
              exact mul_le_mul h1 (abs_tan_div_sub_four_div_pi_le hu_pos hu_lt1) (abs_nonneg _)
                (by norm_num)
          _ = 20 := by norm_num
  refine ⟨20 + 3 * π, by positivity, fun v hv y hy ↦ ?_⟩
  set N : ℕ := ⌊y / π⌋₊
  have hy0 : 0 ≤ y := Real.pi_pos.le.trans hy
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using (one_le_div Real.pi_pos).mpr hy)
  have hN_le : (N : ℝ) * π ≤ y := (le_div_iff₀ Real.pi_pos).mp (Nat.floor_le (by positivity))
  have hy_lt : y - (N : ℝ) * π ≤ π := by
    linarith [(div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one (y / π))]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hr_int v π ((N : ℝ) * π)) (hr_int v ((N : ℝ) * π) y)]
  have hrem : |∫ t in ((N : ℝ) * π)..y, r t * Real.cos (v * t)| ≤ 3 * π := by
    calc |∫ t in ((N : ℝ) * π)..y, r t * Real.cos (v * t)|
        ≤ ∫ t in ((N : ℝ) * π)..y, |r t * Real.cos (v * t)| :=
          intervalIntegral.abs_integral_le_integral_abs hN_le
      _ ≤ ∫ _ in ((N : ℝ) * π)..y, (3 : ℝ) :=
          intervalIntegral.integral_mono_on hN_le (hr_int v _ y).abs
            intervalIntegrable_const fun t _ ↦ by
              rw [abs_mul]
              exact (mul_le_mul (hr_bd t) (Real.abs_cos_le_one _) (abs_nonneg _)
                (by norm_num)).trans_eq (mul_one 3)
      _ = (y - (N : ℝ) * π) * 3 := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 3 * π := by linarith
  exact (abs_add_le _ _).trans (add_le_add (hper v hv N hN1) hrem)

/-- Uniform bound on the oscillatory phase-kernel integral: there exists $C_0 > 0$ such that
$\bigl|\int_0^Y \varphi_v(y)\,\frac{dy}{y}\bigr| \le C_0$ for all $v \in [-1, 1]$ and $Y > 0$. -/
theorem exists_abs_integral_sincPhaseKernel_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ Y : ℝ, 0 < Y →
      |∫ y in (0 : ℝ)..Y, sincPhaseKernel v y / y| ≤ C₀ := by
  obtain ⟨M, hM, hR_bd⟩ := bounded_antideriv_remainder_cos
  refine ⟨2 * π + 1 / π + 24 / π + 2 * M / π, by positivity, fun v hv Y hY ↦ ?_⟩
  have hv_le : |v| ≤ 1 := abs_le.mpr hv
  by_cases hYπ : Y ≤ π
  · calc |∫ y in (0 : ℝ)..Y, sincPhaseKernel v y / y|
        ≤ ∫ y in (0 : ℝ)..Y, |sincPhaseKernel v y / y| :=
          intervalIntegral.abs_integral_le_integral_abs hY.le
      _ ≤ ∫ _ in (0 : ℝ)..Y, (2 : ℝ) := by
          refine intervalIntegral.integral_mono_ae_restrict hY.le
            (intervalIntegrable_sincPhaseKernel_div hv_le le_rfl hY.le).abs
            intervalIntegrable_const ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc,
            ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with y hy hy0
          exact abs_sincPhaseKernel_div_le hv_le (lt_of_le_of_ne hy.1 (Ne.symm hy0))
      _ = 2 * Y := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      _ ≤ 2 * π := by linarith
      _ ≤ 2 * π + 1 / π + 24 / π + 2 * M / π := by
          have : 0 ≤ 1 / π + 24 / π + 2 * M / π := by positivity
          linarith
  · push Not at hYπ
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sincPhaseKernel_div hv_le le_rfl Real.pi_pos.le)
      (intervalIntegrable_sincPhaseKernel_div hv_le Real.pi_pos.le hYπ.le)]
    have hhead : |∫ y in (0 : ℝ)..π, sincPhaseKernel v y / y| ≤ 2 * π := by
      calc |∫ y in (0 : ℝ)..π, sincPhaseKernel v y / y|
          ≤ ∫ y in (0 : ℝ)..π, |sincPhaseKernel v y / y| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
        _ ≤ ∫ _ in (0 : ℝ)..π, (2 : ℝ) := by
            refine intervalIntegral.integral_mono_ae_restrict Real.pi_pos.le
              (intervalIntegrable_sincPhaseKernel_div hv_le le_rfl Real.pi_pos.le).abs
              intervalIntegrable_const ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc,
              ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with y hy hy0
            exact abs_sincPhaseKernel_div_le hv_le (lt_of_le_of_ne hy.1 (Ne.symm hy0))
        _ = 2 * π := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    -- Split ∫_π^Y φ_v(y)/y dy into (4/π) sin y cos(v y)/y, r(y) cos(v y)/y, and -|sin y|/y^2
    let r : ℝ → ℝ := fun y ↦ sinSign y - (4 / π) * Real.sin y
    have hi_s : IntervalIntegrable (fun y : ℝ ↦ (4 / π) * Real.sin y * Real.cos (v * y) / y)
        volume π Y :=
      ((by fun_prop : Continuous
          (fun y : ℝ ↦ (4 / π) * Real.sin y * Real.cos (v * y))).continuousOn.div
        continuousOn_id fun y (hy : y ∈ Set.Icc π Y) ↦
          (Real.pi_pos.trans_le hy.1).ne').intervalIntegrable_of_Icc hYπ.le
    have hi_r : IntervalIntegrable (fun y : ℝ ↦ r y * Real.cos (v * y) / y) volume π Y := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hYπ.le]
      refine (integrableOn_const (C := (3 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        ((((measurable_sinSign.sub (by fun_prop)).mul (by fun_prop)).div
          measurable_id).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy1 : 1 ≤ y := (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ π).trans hy.1.le
      have hy0 : 0 < y := zero_lt_one.trans_le hy1
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hy0]
      have hrb : |r y| ≤ 3 := by
        dsimp only [r]
        have h4pi : 4 / π ≤ 2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.two_le_pi])
        calc |sinSign y - 4 / π * Real.sin y| ≤ |sinSign y| + |4 / π * Real.sin y| := abs_sub _ _
          _ = 1 + (4 / π) * |Real.sin y| := by
              rw [abs_sinSign, abs_mul, abs_of_pos (by positivity : 0 < 4 / π)]
          _ ≤ 3 := by nlinarith [Real.abs_sin_le_one y, abs_nonneg (Real.sin y)]
      calc |r y| * |Real.cos (v * y)| / y ≤ (3 * 1) / 1 :=
            div_le_div₀ (by positivity)
              (mul_le_mul hrb (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)) zero_lt_one hy1
        _ = 3 := by norm_num
    have hi_a : IntervalIntegrable (fun y : ℝ ↦ |Real.sin y| / y ^ 2) volume π Y :=
      (Real.continuous_sin.abs.continuousOn.div (continuousOn_id.pow 2)
        fun y (hy : y ∈ Set.Icc π Y) ↦
          (sq_pos_of_pos (Real.pi_pos.trans_le hy.1)).ne').intervalIntegrable_of_Icc hYπ.le
    have htail_split : (∫ y in π..Y, sincPhaseKernel v y / y) =
        (∫ y in π..Y, (4 / π) * Real.sin y * Real.cos (v * y) / y) +
        (∫ y in π..Y, r y * Real.cos (v * y) / y) -
        ∫ y in π..Y, |Real.sin y| / y ^ 2 := by
      rw [← intervalIntegral.integral_add hi_s hi_r,
        ← intervalIntegral.integral_sub (hi_s.add hi_r) hi_a]
      refine intervalIntegral.integral_congr fun y _ ↦ by rw [sincPhaseKernel_def]; dsimp [r]; ring
    have hb_a : |∫ y in π..Y, |Real.sin y| / y ^ 2| ≤ 1 / π := by
      have hi_inv2 : IntervalIntegrable (fun y : ℝ ↦ (y ^ 2)⁻¹) volume π Y :=
        (continuousOn_inv₀.comp (continuousOn_id.pow 2)
          fun y (hy : y ∈ Set.Icc π Y) ↦
            (sq_pos_of_pos (Real.pi_pos.trans_le hy.1)).ne').intervalIntegrable_of_Icc hYπ.le
      calc |∫ y in π..Y, |Real.sin y| / y ^ 2|
          ≤ ∫ y in π..Y, |(|Real.sin y| / y ^ 2)| :=
            intervalIntegral.abs_integral_le_integral_abs hYπ.le
        _ ≤ ∫ y in π..Y, (y ^ 2)⁻¹ :=
            intervalIntegral.integral_mono_on hYπ.le hi_a.abs hi_inv2 fun y hy ↦ by
              rw [abs_div, abs_abs, abs_of_pos (sq_pos_of_pos (Real.pi_pos.trans_le hy.1)),
                div_eq_mul_inv]
              exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg y)) (Real.abs_sin_le_one y)
        _ = π⁻¹ - Y⁻¹ := by
            have hd2 : ∀ y ∈ Set.uIcc π Y, HasDerivAt (fun x : ℝ ↦ -x⁻¹) ((y ^ 2)⁻¹) y :=
              fun y hy ↦ by
                rw [Set.uIcc_of_le hYπ.le] at hy
                exact (hasDerivAt_inv (Real.pi_pos.trans_le hy.1).ne').neg.congr_deriv (by ring)
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hi_inv2]; ring
        _ ≤ 1 / π := by rw [one_div]; linarith [inv_nonneg.mpr hY.le]
    have hb_s : |∫ y in π..Y, (4 / π) * Real.sin y * Real.cos (v * y) / y| ≤ 24 / π := by
      have hsc : ∀ c : ℝ, 0 ≤ c → |∫ y in π..Y, Real.sin (c * y) / y| ≤ 6 := by
        intro c hc
        rcases eq_or_lt_of_le hc with rfl | hc0
        · simp
        · have hsub := intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ Real.sin t / t)
            (c := c) (a := π) (b := Y) hc0.ne'
          have heq : (fun y : ℝ ↦ Real.sin (c * y) / y) =
              fun y ↦ c * (Real.sin (c * y) / (c * y)) := by
            ext y; field_simp [hc0.ne']
          rw [heq, intervalIntegral.integral_const_mul, hsub, smul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ hc0.ne', one_mul]
          exact abs_integral_sin_div_le (by positivity) (by nlinarith)
      have hi1 : IntervalIntegrable (fun y : ℝ ↦ Real.sin ((1 + v) * y) / y) volume π Y :=
        ((by fun_prop : Continuous (fun y : ℝ ↦ Real.sin ((1 + v) * y))).continuousOn.div
          continuousOn_id fun y (hy : y ∈ Set.Icc π Y) ↦
            (Real.pi_pos.trans_le hy.1).ne').intervalIntegrable_of_Icc hYπ.le
      have hi2 : IntervalIntegrable (fun y : ℝ ↦ Real.sin ((1 - v) * y) / y) volume π Y :=
        ((by fun_prop : Continuous (fun y : ℝ ↦ Real.sin ((1 - v) * y))).continuousOn.div
          continuousOn_id fun y (hy : y ∈ Set.Icc π Y) ↦
            (Real.pi_pos.trans_le hy.1).ne').intervalIntegrable_of_Icc hYπ.le
      have hdecomp : (∫ y in π..Y, (4 / π) * Real.sin y * Real.cos (v * y) / y) =
          (2 / π) * ((∫ y in π..Y, Real.sin ((1 + v) * y) / y) +
            ∫ y in π..Y, Real.sin ((1 - v) * y) / y) := by
        rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        have htrig : Real.sin ((1 + v) * y) + Real.sin ((1 - v) * y) =
            2 * Real.sin y * Real.cos (v * y) := by
          rw [show (1 + v) * y = y + v * y by ring, show (1 - v) * y = y - v * y by ring,
            Real.sin_add, Real.sin_sub]; ring
        rw [← add_div, htrig]; ring
      rw [hdecomp, abs_mul, abs_of_pos (by positivity : 0 < 2 / π)]
      calc (2 / π) * |(∫ y in π..Y, Real.sin ((1 + v) * y) / y) +
              ∫ y in π..Y, Real.sin ((1 - v) * y) / y|
          ≤ (2 / π) * (6 + 6) := mul_le_mul_of_nonneg_left
            ((abs_add_le _ _).trans (add_le_add (hsc (1 + v) (by linarith [hv.1]))
              (hsc (1 - v) (by linarith [hv.2])))) (by positivity)
        _ = 24 / π := by ring
    have hb_r : |∫ y in π..Y, r y * Real.cos (v * y) / y| ≤ 2 * M / π := by
      let R : ℝ → ℝ := fun y ↦ ∫ t in π..y, r t * Real.cos (v * t)
      -- Express ∫_π^Y r(y) cos(v y) / y dy = R(Y) / Y + ∫_π^Y R(y) / y^2 dy via IBP!
      have h1 := integral_sinSign_mul_ibp (f := fun t ↦ Real.cos (v * t)) (by fun_prop)
        Real.pi_pos.le hYπ.le (g := fun y ↦ y⁻¹) (g' := fun y ↦ -((y ^ 2)⁻¹))
        (fun y hy ↦ (hasDerivAt_inv (Real.pi_pos.trans_le hy.1).ne').congr_deriv (by ring))
        ((continuousOn_inv₀.comp (continuousOn_id.pow 2)
          fun y (hy : y ∈ Set.Icc π Y) ↦
            (sq_pos_of_pos (Real.pi_pos.trans_le hy.1)).ne')).neg
      let S : ℝ → ℝ := fun y ↦ ∫ t in π..y, (4 / π) * Real.sin t * Real.cos (v * t)
      have hS_f : Continuous (fun t : ℝ ↦ (4 / π) * Real.sin t * Real.cos (v * t)) := by fun_prop
      have hS_deriv : ∀ y ∈ Set.uIcc π Y,
          HasDerivAt S ((4 / π) * Real.sin y * Real.cos (v * y)) y := fun y _ ↦
        intervalIntegral.integral_hasDerivAt_right (hS_f.intervalIntegrable _ _)
          hS_f.stronglyMeasurable.stronglyMeasurableAtFilter hS_f.continuousAt
      have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := S) (v := fun y ↦ y⁻¹) (u' := fun y ↦ (4 / π) * Real.sin y * Real.cos (v * y))
        (v' := fun y ↦ -((y ^ 2)⁻¹))
        hS_deriv
        (fun y hy ↦ by
          rw [Set.uIcc_of_le hYπ.le] at hy
          exact (hasDerivAt_inv (Real.pi_pos.trans_le hy.1).ne').congr_deriv (by ring))
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        (((continuousOn_inv₀.comp (continuousOn_id.pow 2)
          fun y (hy : y ∈ Set.Icc π Y) ↦
            (sq_pos_of_pos (Real.pi_pos.trans_le hy.1)).ne').neg).intervalIntegrable_of_Icc
          hYπ.le)
      -- Subtract h2 from h1 and shift the basepoint of the first antiderivative from 0 to π:
      set C_π : ℝ := ∫ t in (0 : ℝ)..π, sinSign t * Real.cos (v * t)
      have hR_eq : ∀ y : ℝ, R y =
          ((∫ t in (0 : ℝ)..y, sinSign t * Real.cos (v * t)) - C_π) - S y := by
        intro y
        have hi1 : ∀ a b : ℝ,
            IntervalIntegrable (fun t : ℝ ↦ sinSign t * Real.cos (v * t)) volume a b :=
          fun a b ↦ (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
            ((measurable_sinSign.mul (by fun_prop)).aestronglyMeasurable)
            (Eventually.of_forall fun t ↦ by
              dsimp only
              rw [Real.norm_eq_abs, abs_mul, abs_sinSign, one_mul]
              exact Real.abs_cos_le_one _)
        have hi2 : IntervalIntegrable
            (fun t : ℝ ↦ (4 / π) * Real.sin t * Real.cos (v * t)) volume π y :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        have hadd := intervalIntegral.integral_add_adjacent_intervals (hi1 0 π) (hi1 π y)
        dsimp only [R, S, C_π, r]
        rw [show (fun t : ℝ ↦ (sinSign t - 4 / π * Real.sin t) * Real.cos (v * t)) =
          fun t ↦ sinSign t * Real.cos (v * t) - 4 / π * Real.sin t * Real.cos (v * t) by
            ext t; ring,
          intervalIntegral.integral_sub (hi1 π y) hi2]
        linarith
      have hS_pi : S π = 0 := by simp [S]
      have hC_int : ∫ y in π..Y, C_π * -((y ^ 2)⁻¹) = C_π * Y⁻¹ - C_π * π⁻¹ := by
        have hd : ∀ y ∈ Set.uIcc π Y,
            HasDerivAt (fun x : ℝ ↦ C_π * x⁻¹) (C_π * -((y ^ 2)⁻¹)) y :=
          fun y hy ↦ by
            rw [Set.uIcc_of_le hYπ.le] at hy
            exact ((hasDerivAt_inv (Real.pi_pos.trans_le hy.1).ne').const_mul C_π).congr_deriv
              (by ring)
        have hi_c : IntervalIntegrable (fun y : ℝ ↦ C_π * -((y ^ 2)⁻¹)) volume π Y :=
          (continuousOn_const.mul ((continuousOn_inv₀.comp (continuousOn_id.pow 2)
            fun y (hy : y ∈ Set.Icc π Y) ↦
              (sq_pos_of_pos (Real.pi_pos.trans_le hy.1)).ne').neg)).intervalIntegrable_of_Icc
            hYπ.le
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_c
      have hR_cont : Continuous R := by
        refine intervalIntegral.continuous_primitive (fun a b ↦ ?_) π
        exact (intervalIntegrable_const (c := (3 : ℝ))).mono_fun'
          (((measurable_sinSign.sub (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable)
          (Eventually.of_forall fun t ↦ by
            dsimp only
            rw [Real.norm_eq_abs, abs_mul]
            have h4pi : 4 / π ≤ 2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.two_le_pi])
            have hrb : |r t| ≤ 3 := by
              dsimp only [r]
              calc |sinSign t - 4 / π * Real.sin t|
                  ≤ |sinSign t| + |4 / π * Real.sin t| := abs_sub _ _
                _ = 1 + (4 / π) * |Real.sin t| := by
                    rw [abs_sinSign, abs_mul, abs_of_pos (by positivity : 0 < 4 / π)]
                _ ≤ 3 := by nlinarith [Real.abs_sin_le_one t, abs_nonneg (Real.sin t)]
            exact (mul_le_mul hrb (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans_eq
              (mul_one 3))
      have hibp_R : (∫ y in π..Y, r y * Real.cos (v * y) / y) =
          R Y / Y + ∫ y in π..Y, R y / y ^ 2 := by
        have hi_1 : IntervalIntegrable
            (fun y : ℝ ↦ sinSign y * Real.cos (v * y) * y⁻¹) volume π Y := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hYπ.le]
          refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
            (((measurable_sinSign.mul (by fun_prop)).mul
              measurable_id.inv).aestronglyMeasurable.restrict) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          have hy1 : 1 ≤ y := (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ π).trans hy.1.le
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sinSign, one_mul, abs_inv,
            abs_of_pos (zero_lt_one.trans_le hy1)]
          exact (mul_le_mul (Real.abs_cos_le_one _) (inv_le_one_of_one_le₀ hy1) (by positivity)
            zero_le_one).trans_eq (mul_one 1)
        have hi_2 : IntervalIntegrable
            (fun y : ℝ ↦ (4 / π) * Real.sin y * Real.cos (v * y) * y⁻¹) volume π Y :=
          ((by fun_prop : Continuous _).continuousOn.mul
            (continuousOn_inv₀.mono fun y (hy : y ∈ Set.Icc π Y) ↦
              (Real.pi_pos.trans_le hy.1).ne')).intervalIntegrable_of_Icc
            hYπ.le
        have hl : (∫ y in π..Y, r y * Real.cos (v * y) / y) =
            (∫ y in π..Y, sinSign y * Real.cos (v * y) * y⁻¹) -
            ∫ y in π..Y, (4 / π) * Real.sin y * Real.cos (v * y) * y⁻¹ := by
          rw [← intervalIntegral.integral_sub hi_1 hi_2]
          exact intervalIntegral.integral_congr fun y _ ↦ by dsimp [r]; ring
        have hF_c : Continuous (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, sinSign t * Real.cos (v * t)) :=
          intervalIntegral.continuous_primitive (fun a b ↦
            (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
              (f := fun t : ℝ ↦ sinSign t * Real.cos (v * t))
              ((measurable_sinSign.mul (by fun_prop)).aestronglyMeasurable)
              (Eventually.of_forall fun t ↦ by
                dsimp only
                rw [Real.norm_eq_abs, abs_mul, abs_sinSign, one_mul]
                exact Real.abs_cos_le_one _)) 0
        have hS_c : Continuous S := intervalIntegral.continuous_primitive
          (fun a b ↦ (by fun_prop : Continuous _).intervalIntegrable _ _) π
        have hi_a1 : IntervalIntegrable
            (fun y : ℝ ↦ (∫ t in (0 : ℝ)..y, sinSign t * Real.cos (v * t)) * -((y ^ 2)⁻¹))
            volume π Y :=
          (hF_c.continuousOn.mul ((continuousOn_inv₀.comp (continuousOn_id.pow 2)
            fun y (hy : y ∈ Set.Icc π Y) ↦
              (sq_pos_of_pos (Real.pi_pos.trans_le hy.1)).ne').neg)).intervalIntegrable_of_Icc
            hYπ.le
        have hi_a2 : IntervalIntegrable (fun y : ℝ ↦ C_π * -((y ^ 2)⁻¹)) volume π Y :=
          (continuousOn_const.mul ((continuousOn_inv₀.comp (continuousOn_id.pow 2)
            fun y (hy : y ∈ Set.Icc π Y) ↦
              (sq_pos_of_pos (Real.pi_pos.trans_le hy.1)).ne').neg)).intervalIntegrable_of_Icc
            hYπ.le
        have hi_a3 : IntervalIntegrable (fun y : ℝ ↦ S y * -((y ^ 2)⁻¹)) volume π Y :=
          (hS_c.continuousOn.mul ((continuousOn_inv₀.comp (continuousOn_id.pow 2)
            fun y (hy : y ∈ Set.Icc π Y) ↦
              (sq_pos_of_pos (Real.pi_pos.trans_le hy.1)).ne').neg)).intervalIntegrable_of_Icc
            hYπ.le
        have hR_int_eq : (∫ y in π..Y, R y / y ^ 2) =
            -((∫ y in π..Y, (∫ t in (0 : ℝ)..y, sinSign t * Real.cos (v * t)) * -((y ^ 2)⁻¹)) -
              (∫ y in π..Y, C_π * -((y ^ 2)⁻¹)) - ∫ y in π..Y, S y * -((y ^ 2)⁻¹)) := by
          rw [← intervalIntegral.integral_sub hi_a1 hi_a2,
            ← intervalIntegral.integral_sub (hi_a1.sub hi_a2) hi_a3,
            ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          rw [hR_eq y]; ring
        have h2' : (∫ y in π..Y, (4 / π) * Real.sin y * Real.cos (v * y) * y⁻¹) =
            S Y * Y⁻¹ - S π * π⁻¹ - ∫ y in π..Y, S y * -((y ^ 2)⁻¹) := by
          have h2_rw : (∫ y in π..Y, y⁻¹ * ((4 / π) * Real.sin y * Real.cos (v * y))) =
              ∫ y in π..Y, (4 / π) * Real.sin y * Real.cos (v * y) * y⁻¹ :=
            intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
          linarith
        rw [hl, h1, h2', hS_pi, zero_mul, sub_zero, hR_int_eq, hC_int, hR_eq Y]
        rw [div_eq_mul_inv]; ring
      rw [hibp_R]
      have hRY : |R Y / Y| ≤ M / π := by
        rw [abs_div, abs_of_pos hY]
        exact div_le_div₀ hM.le (hR_bd v hv Y hYπ.le) Real.pi_pos hYπ.le
      have hR_int : |∫ y in π..Y, R y / y ^ 2| ≤ M / π := by
        have hi_R2 : IntervalIntegrable (fun y : ℝ ↦ R y / y ^ 2) volume π Y :=
          (hR_cont.continuousOn.div (continuousOn_id.pow 2)
            fun y (hy : y ∈ Set.Icc π Y) ↦
              (sq_pos_of_pos (Real.pi_pos.trans_le hy.1)).ne').intervalIntegrable_of_Icc hYπ.le
        have hi_M2 : IntervalIntegrable (fun y : ℝ ↦ M / y ^ 2) volume π Y :=
          (continuousOn_const.div (continuousOn_id.pow 2)
            fun y (hy : y ∈ Set.Icc π Y) ↦
              (sq_pos_of_pos (Real.pi_pos.trans_le hy.1)).ne').intervalIntegrable_of_Icc hYπ.le
        calc |∫ y in π..Y, R y / y ^ 2|
            ≤ ∫ y in π..Y, |R y / y ^ 2| := intervalIntegral.abs_integral_le_integral_abs hYπ.le
          _ ≤ ∫ y in π..Y, M / y ^ 2 :=
              intervalIntegral.integral_mono_on hYπ.le hi_R2.abs hi_M2 fun y hy ↦ by
                rw [abs_div, abs_of_pos (sq_pos_of_pos (Real.pi_pos.trans_le hy.1))]
                exact div_le_div_of_nonneg_right (hR_bd v hv y hy.1) (sq_nonneg y)
          _ = M / π - M / Y := by
              have hd : ∀ y ∈ Set.uIcc π Y, HasDerivAt (fun x : ℝ ↦ -(M / x)) (M / y ^ 2) y :=
                fun y hy ↦ by
                  rw [Set.uIcc_of_le hYπ.le] at hy
                  have hy0 : y ≠ 0 := (Real.pi_pos.trans_le hy.1).ne'
                  exact ((hasDerivAt_inv hy0).const_mul M).neg.congr_deriv (by field_simp [hy0])
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_M2]; ring
          _ ≤ M / π := by linarith [div_nonneg hM.le hY.le]
      calc |R Y / Y + ∫ y in π..Y, R y / y ^ 2|
          ≤ |R Y / Y| + |∫ y in π..Y, R y / y ^ 2| := abs_add_le _ _
        _ ≤ M / π + M / π := add_le_add hRY hR_int
        _ = 2 * M / π := by ring
    rw [htail_split]
    have htail_bd :
        |(∫ y in π..Y, 4 / π * Real.sin y * Real.cos (v * y) / y) +
          (∫ y in π..Y, r y * Real.cos (v * y) / y) -
          ∫ y in π..Y, |Real.sin y| / y ^ 2| ≤ 24 / π + 2 * M / π + 1 / π :=
      (abs_sub _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add hb_s hb_r)) hb_a)
    calc |(∫ y in (0 : ℝ)..π, sincPhaseKernel v y / y) +
            ((∫ y in π..Y, 4 / π * Real.sin y * Real.cos (v * y) / y) +
              (∫ y in π..Y, r y * Real.cos (v * y) / y) -
              ∫ y in π..Y, |Real.sin y| / y ^ 2)|
        ≤ |∫ y in (0 : ℝ)..π, sincPhaseKernel v y / y| +
            |(∫ y in π..Y, 4 / π * Real.sin y * Real.cos (v * y) / y) +
              (∫ y in π..Y, r y * Real.cos (v * y) / y) -
              ∫ y in π..Y, |Real.sin y| / y ^ 2| := abs_add_le _ _
      _ ≤ 2 * π + (24 / π + 2 * M / π + 1 / π) := add_le_add hhead htail_bd
      _ = 2 * π + 1 / π + 24 / π + 2 * M / π := by ring

end RiemannZeta
