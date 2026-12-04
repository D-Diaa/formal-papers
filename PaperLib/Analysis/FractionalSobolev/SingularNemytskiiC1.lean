module

public import PaperLib.Analysis.FractionalSobolev.SingularNemytskii

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.SpecialFunctions.Pow.Holder

/-!
# `C¹` Fréchet Differentiability and Complete Continuity of Singular Power Operators

For a finite-dimensional real inner product space `E` of dimension `N = Module.finrank ℝ E`,
fractional order `0 < s` with `2 * s < N`, singular weight `0 < b`, and subcritical exponent
`max 1 (2 - 2 * b / N) < m < (2 * N - 2 * b) / (N - 2 * s)`, this module completes the `C¹`
calculus for `singularPowerEnergy` and `singularPowerDual` introduced in
`PaperLib.Analysis.FractionalSobolev.SingularNemytskii`:

1. **Continuity and weak-to-norm complete continuity of `singularPowerDual`**:
   `continuous_singularPowerDual` and `tendsto_singularPowerDual_of_weak`.
2. **`C¹` Fréchet differentiability of `singularPowerEnergy`**:
   `hasFDerivAt_singularPowerEnergy` and `contDiff_singularPowerEnergy`.
3. **Second Fréchet derivative and `C¹` regularity of `singularPowerDual` (`2 < m`)**:
   `singularPowerDualDeriv_integrable`, `singularPowerDualDeriv`, `singularPowerDualDeriv_apply`,
   `continuous_singularPowerDualDeriv`, `hasFDerivAt_singularPowerDual`, and
   `contDiff_singularPowerDual`.

## Main declarations

* `TauCeti.RealFracSobolev.continuous_singularPowerDual`,
  `TauCeti.RealFracSobolev.tendsto_singularPowerDual_of_weak`:
  norm continuity and weak-to-norm complete continuity of `singularPowerDual`.
* `TauCeti.RealFracSobolev.hasFDerivAt_singularPowerEnergy`,
  `TauCeti.RealFracSobolev.contDiff_singularPowerEnergy`:
  `C¹` Fréchet differentiability of `singularPowerEnergy`.
* `TauCeti.RealFracSobolev.singularPowerDualDeriv_integrable`,
  `TauCeti.RealFracSobolev.singularPowerDualDeriv`,
  `TauCeti.RealFracSobolev.singularPowerDualDeriv_apply`,
  `TauCeti.RealFracSobolev.continuous_singularPowerDualDeriv`,
  `TauCeti.RealFracSobolev.hasFDerivAt_singularPowerDual`,
  `TauCeti.RealFracSobolev.contDiff_singularPowerDual`:
  bilinear second derivative and `C¹` regularity of `singularPowerDual` when `2 < m`.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### 1. Elementary Real Calculus and Weighted Hölder Helpers -/

section Helpers

private lemma add_rpow_le_two_rpow_mul' {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) :
    (x + y) ^ s ≤ (2 : ℝ) ^ s * (x ^ s + y ^ s) := by
  have h := ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow (.ofReal x) (.ofReal y) hs
  rw [← ENNReal.ofReal_add hx hy, ENNReal.ofReal_rpow_of_nonneg (add_nonneg hx hy) hs,
    ENNReal.ofReal_rpow_of_nonneg hx hs, ENNReal.ofReal_rpow_of_nonneg hy hs,
    ← ENNReal.ofReal_add (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs,
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

private lemma abs_signedPower' {m t : ℝ} (hm1 : 1 < m) :
    |(|t| ^ (m - 2) * t)| = |t| ^ (m - 1) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow (sub_pos.mpr hm1).ne']
  · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
      ← Real.rpow_add_one (abs_pos.mpr ht).ne']
    congr 1; ring

private lemma hasDerivAt_inv_mul_abs_rpow' {m : ℝ} (hm1 : 1 < m) (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ m⁻¹ * |y| ^ m) (|t| ^ (m - 2) * t) t := by
  have hm0 : 0 < m := zero_lt_one.trans hm1
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hev : (fun y : ℝ ↦ m⁻¹ * |y| ^ m) =ᶠ[𝓝 t] (fun y : ℝ ↦ m⁻¹ * (-y) ^ m) := by
      filter_upwards [gt_mem_nhds ht_neg] with y hy; rw [abs_of_neg hy]
    have hder : HasDerivAt (fun y : ℝ ↦ m⁻¹ * (-y) ^ m)
        (m⁻¹ * (m * (-t) ^ (m - 1) * (-1))) t := by
      simpa using ((hasDerivAt_id t).neg).rpow_const (Or.inl (neg_pos.mpr ht_neg).ne')
        |>.const_mul m⁻¹
    have hval : m⁻¹ * (m * (-t) ^ (m - 1) * (-1)) = |t| ^ (m - 2) * t := by
      rw [abs_of_neg ht_neg,
        show (-t) ^ (m - 1) = (-t) ^ (m - 2) * (-t) by
          rw [← Real.rpow_add_one (neg_pos.mpr ht_neg).ne']; congr 1; ring]
      field_simp [hm0.ne']
    exact (hval ▸ hder).congr_of_eventuallyEq hev
  · rw [abs_zero, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, abs_zero, Real.zero_rpow hm0.ne', mul_zero, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hm1' : 0 < m - 1 := sub_pos.mpr hm1
    refine Metric.eventually_nhds_iff.mpr ⟨(c * m) ^ (1 / (m - 1)), by positivity, fun {h} hh ↦ ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs] at hh
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hm0.le)
      (Real.rpow_nonneg (abs_nonneg h) m)), Real.norm_eq_abs]
    have hpow : |h| ^ (m - 1) ≤ c * m := by
      calc |h| ^ (m - 1) ≤ ((c * m) ^ (1 / (m - 1))) ^ (m - 1) :=
            Real.rpow_le_rpow (abs_nonneg h) hh.le hm1'.le
        _ = c * m := by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hm1'.ne',
            Real.rpow_one]
    calc m⁻¹ * |h| ^ m = (m⁻¹ * |h| ^ (m - 1)) * |h| := by
          rcases eq_or_ne h 0 with rfl | hh0
          · simp [Real.zero_rpow hm0.ne']
          · rw [mul_assoc, ← Real.rpow_add_one (abs_pos.mpr hh0).ne']; congr 2; ring
      _ ≤ (m⁻¹ * (c * m)) * |h| := by gcongr
      _ = c * |h| := by field_simp [hm0.ne']
  · have hev : (fun y : ℝ ↦ m⁻¹ * |y| ^ m) =ᶠ[𝓝 t] (fun y : ℝ ↦ m⁻¹ * y ^ m) := by
      filter_upwards [lt_mem_nhds ht_pos] with y hy; rw [abs_of_pos hy]
    have hder : HasDerivAt (fun y : ℝ ↦ m⁻¹ * y ^ m) (m⁻¹ * (m * t ^ (m - 1))) t := by
      simpa using (hasDerivAt_id t).rpow_const (Or.inl ht_pos.ne') |>.const_mul m⁻¹
    have hval : m⁻¹ * (m * t ^ (m - 1)) = |t| ^ (m - 2) * t := by
      rw [abs_of_pos ht_pos, ← mul_assoc, inv_mul_cancel₀ hm0.ne', one_mul,
        ← Real.rpow_add_one ht_pos.ne']
      congr 1; ring
    exact (hval ▸ hder).congr_of_eventuallyEq hev

private lemma hasDerivAt_signedPower' {m : ℝ} (hm2 : 2 < m) (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ (m - 2) * y) ((m - 1) * |t| ^ (m - 2)) t := by
  have hm1 : 1 < m := one_lt_two.trans hm2
  have hm2' : 0 < m - 2 := sub_pos.mpr hm2
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hev : (fun y : ℝ ↦ |y| ^ (m - 2) * y) =ᶠ[𝓝 t] (fun y : ℝ ↦ -((-y) ^ (m - 1))) := by
      filter_upwards [gt_mem_nhds ht_neg] with y hy
      rw [abs_of_neg hy, show (-y) ^ (m - 1) = (-y) ^ (m - 2) * (-y) by
        rw [← Real.rpow_add_one (neg_pos.mpr hy).ne']; congr 1; ring]
      ring
    have hder : HasDerivAt (fun y : ℝ ↦ -((-y) ^ (m - 1))) ((m - 1) * |t| ^ (m - 2)) t := by
      have h1 := (((hasDerivAt_id t).neg).rpow_const (p := m - 1)
        (Or.inl (neg_pos.mpr ht_neg).ne')).neg
      convert h1 using 1
      · funext y; rfl
      · rw [abs_of_neg ht_neg, Pi.neg_apply, id_eq, show m - 1 - 1 = m - 2 by ring]; ring
    exact hder.congr_of_eventuallyEq hev
  · rw [abs_zero, Real.zero_rpow hm2'.ne', mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, abs_zero, Real.zero_rpow hm2'.ne', mul_zero, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    refine Metric.eventually_nhds_iff.mpr ⟨c ^ (1 / (m - 2)), by positivity, fun {h} hh ↦ ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs] at hh
    rw [Real.norm_eq_abs, abs_signedPower' hm1, Real.norm_eq_abs]
    have hpow : |h| ^ (m - 2) ≤ c := by
      calc |h| ^ (m - 2) ≤ (c ^ (1 / (m - 2))) ^ (m - 2) :=
            Real.rpow_le_rpow (abs_nonneg h) hh.le hm2'.le
        _ = c := by rw [← Real.rpow_mul hc.le, one_div_mul_cancel hm2'.ne', Real.rpow_one]
    calc |h| ^ (m - 1) = |h| ^ (m - 2) * |h| := by
          rcases eq_or_ne h 0 with rfl | hh0
          · simp [Real.zero_rpow (sub_pos.mpr hm1).ne']
          · rw [← Real.rpow_add_one (abs_pos.mpr hh0).ne']; congr 1; ring
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hpow (abs_nonneg h)
  · have hev : (fun y : ℝ ↦ |y| ^ (m - 2) * y) =ᶠ[𝓝 t] (fun y : ℝ ↦ y ^ (m - 1)) := by
      filter_upwards [lt_mem_nhds ht_pos] with y hy
      rw [abs_of_pos hy, ← Real.rpow_add_one hy.ne']; congr 1; ring
    have hder : HasDerivAt (fun y : ℝ ↦ y ^ (m - 1)) ((m - 1) * |t| ^ (m - 2)) t := by
      have h1 := (hasDerivAt_id t).rpow_const (p := m - 1) (Or.inl ht_pos.ne')
      convert h1 using 1
      · funext y; rfl
      · rw [abs_of_pos ht_pos, id_eq, show m - 1 - 1 = m - 2 by ring, one_mul]
    exact hder.congr_of_eventuallyEq hev

private lemma abs_rpow_sub_rpow_le_add_rpow'' {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    |x ^ p - y ^ p| ≤ p * (x + y) ^ (p - 1) * |x - y| := by
  have hp0 : 0 ≤ p := by linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ ↦ t ^ p)
    (f' := fun t : ℝ ↦ p * t ^ (p - 1)) (s := Icc (min x y) (max x y))
    (C := p * (x + y) ^ (p - 1))
    (fun t _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hp)).hasDerivWithinAt)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := le_trans (le_min hx hy) ht.1
      have htle : t ≤ x + y := ht.2.trans (max_le (le_add_of_nonneg_right hy)
        (le_add_of_nonneg_left hx))
      rw [Real.norm_of_nonneg (mul_nonneg hp0 (Real.rpow_nonneg ht0 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 htle (sub_nonneg.mpr hp)) hp0)
    (convex_Icc _ _) ⟨min_le_left x y, le_max_left x y⟩ ⟨min_le_right x y, le_max_right x y⟩
  simp only [Real.norm_eq_abs] at hmvt
  rw [abs_sub_comm y x, abs_sub_comm (y ^ p) (x ^ p)] at hmvt
  exact hmvt

private lemma mem_Icc_abs_le_add {a k r y : ℝ} (hr : |r| ≤ 1)
    (hy : y ∈ Icc (min a (a + r * k)) (max a (a + r * k))) : |y| ≤ |a| + |k| := by
  have hark : |a + r * k| ≤ |a| + |k| := by
    calc |a + r * k| ≤ |a| + |r * k| := abs_add_le _ _
      _ = |a| + |r| * |k| := by rw [abs_mul]
      _ ≤ |a| + 1 * |k| := by gcongr
      _ = |a| + |k| := by rw [one_mul]
  refine abs_le.mpr ⟨?_, hy.2.trans (max_le ((le_abs_self a).trans
    (le_add_of_nonneg_right (abs_nonneg k))) ((le_abs_self _).trans hark))⟩
  rcases le_total a (a + r * k) with h | h
  · rw [min_eq_left h] at hy; linarith [hy.1, neg_abs_le a, abs_nonneg k]
  · rw [min_eq_right h] at hy; linarith [hy.1, neg_abs_le (a + r * k), hark]

private lemma abs_slope_inv_mul_abs_rpow_le {m a k r : ℝ} (hm1 : 1 < m)
    (hr : |r| ≤ 1) (hr0 : r ≠ 0) :
    |r⁻¹ * (m⁻¹ * |a + r * k| ^ m - m⁻¹ * |a| ^ m)| ≤ 2 ^ m * (|a| ^ m + |k| ^ m) := by
  have hm0 : 0 < m := zero_lt_one.trans hm1
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y : ℝ ↦ m⁻¹ * |y| ^ m) (f' := fun y : ℝ ↦ |y| ^ (m - 2) * y)
    (s := Icc (min a (a + r * k)) (max a (a + r * k))) (C := (|a| + |k|) ^ (m - 1))
    (fun y _ ↦ (hasDerivAt_inv_mul_abs_rpow' hm1 y).hasDerivWithinAt)
    (fun y hy ↦ by
      rw [Real.norm_eq_abs, abs_signedPower' hm1]
      exact Real.rpow_le_rpow (abs_nonneg y) (mem_Icc_abs_le_add hr hy) (sub_pos.mpr hm1).le)
    (convex_Icc _ _) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_mul] at hmvt
  have hslope : |r⁻¹ * (m⁻¹ * |a + r * k| ^ m - m⁻¹ * |a| ^ m)| ≤ (|a| + |k|) ^ (m - 1) * |k| := by
    rw [abs_mul, abs_inv]
    calc |r|⁻¹ * |m⁻¹ * |a + r * k| ^ m - m⁻¹ * |a| ^ m|
        ≤ |r|⁻¹ * ((|a| + |k|) ^ (m - 1) * (|r| * |k|)) :=
          mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg r))
      _ = (|a| + |k|) ^ (m - 1) * |k| := by field_simp [abs_ne_zero.mpr hr0]
  have hpow : (|a| + |k|) ^ (m - 1) * |k| ≤ (|a| + |k|) ^ m := by
    rcases (add_nonneg (abs_nonneg a) (abs_nonneg k)).eq_or_lt with h0 | hpos
    · have hk0 : |k| = 0 := by linarith [abs_nonneg a, abs_nonneg k]
      rw [hk0, mul_zero]; exact Real.rpow_nonneg (by positivity) m
    · calc (|a| + |k|) ^ (m - 1) * |k|
          ≤ (|a| + |k|) ^ (m - 1) * (|a| + |k|) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg a)) (by positivity)
        _ = (|a| + |k|) ^ m := by rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
  exact hslope.trans (hpow.trans (add_rpow_le_two_rpow_mul' (abs_nonneg a) (abs_nonneg k) hm0.le))

private lemma abs_slope_signedPower_mul_le {m a k c r : ℝ} (hm2 : 2 < m)
    (hr : |r| ≤ 1) (hr0 : r ≠ 0) :
    |r⁻¹ * (|a + r * k| ^ (m - 2) * (a + r * k) - |a| ^ (m - 2) * a) * c| ≤
      (m - 1) * 4 ^ m * (|a| ^ m + |k| ^ m + |c| ^ m) := by
  have hm0 : 0 < m := by linarith
  have hm1_nn : 0 ≤ m - 1 := by linarith
  have hm2_nn : 0 ≤ m - 2 := by linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y : ℝ ↦ |y| ^ (m - 2) * y) (f' := fun y : ℝ ↦ (m - 1) * |y| ^ (m - 2))
    (s := Icc (min a (a + r * k)) (max a (a + r * k))) (C := (m - 1) * (|a| + |k|) ^ (m - 2))
    (fun y _ ↦ (hasDerivAt_signedPower' hm2 y).hasDerivWithinAt)
    (fun y hy ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg hm1_nn (Real.rpow_nonneg (abs_nonneg y) _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg y) (mem_Icc_abs_le_add hr hy) hm2_nn) hm1_nn)
    (convex_Icc _ _) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_mul] at hmvt
  have hslope : |r⁻¹ * (|a + r * k| ^ (m - 2) * (a + r * k) - |a| ^ (m - 2) * a) * c| ≤
      (m - 1) * ((|a| + |k|) ^ (m - 2) * |k| * |c|) := by
    rw [abs_mul, abs_mul, abs_inv]
    calc |r|⁻¹ * |(|a + r * k| ^ (m - 2) * (a + r * k) - |a| ^ (m - 2) * a)| * |c|
        ≤ |r|⁻¹ * ((m - 1) * (|a| + |k|) ^ (m - 2) * (|r| * |k|)) * |c| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg r))) (abs_nonneg c)
      _ = (m - 1) * ((|a| + |k|) ^ (m - 2) * |k| * |c|) := by field_simp [abs_ne_zero.mpr hr0]
  set S : ℝ := |a| + |k| + |c|
  have hS_nn : 0 ≤ S := by positivity
  have hprod : (|a| + |k|) ^ (m - 2) * |k| * |c| ≤ S ^ m := by
    rcases hS_nn.eq_or_lt with h0 | hpos
    · have hk0 : |k| = 0 := by dsimp [S] at h0; linarith [abs_nonneg a, abs_nonneg k, abs_nonneg c]
      rw [hk0, mul_zero, zero_mul]; exact Real.rpow_nonneg hS_nn m
    · have h1 : (|a| + |k|) ^ (m - 2) ≤ S ^ (m - 2) :=
        Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right (abs_nonneg c)) hm2_nn
      have h2 : |k| ≤ S := by dsimp [S]; linarith [abs_nonneg a, abs_nonneg c]
      have h3 : |c| ≤ S := by dsimp [S]; linarith [abs_nonneg a, abs_nonneg k]
      calc (|a| + |k|) ^ (m - 2) * |k| * |c|
          ≤ S ^ (m - 2) * S * S := by gcongr
        _ = S ^ (m - 2) * S ^ (2 : ℝ) := by rw [mul_assoc, Real.rpow_two, sq]
        _ = S ^ m := by rw [← Real.rpow_add hpos]; congr 1; ring
  have h4 : S ^ m ≤ 4 ^ m * (|a| ^ m + |k| ^ m + |c| ^ m) := by
    have h1 := add_rpow_le_two_rpow_mul' (add_nonneg (abs_nonneg a) (abs_nonneg k))
      (abs_nonneg c) hm0.le
    have h2 := add_rpow_le_two_rpow_mul' (abs_nonneg a) (abs_nonneg k) hm0.le
    have h2m_ge1 : (1 : ℝ) ≤ 2 ^ m := Real.one_le_rpow one_le_two hm0.le
    have h4eq : (2 : ℝ) ^ m * (2 : ℝ) ^ m = 4 ^ m := by
      rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
    calc S ^ m ≤ 2 ^ m * ((|a| + |k|) ^ m + |c| ^ m) := h1
      _ ≤ 2 ^ m * (2 ^ m * (|a| ^ m + |k| ^ m) + 2 ^ m * |c| ^ m) := by
          gcongr; exact le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg c) m) h2m_ge1
      _ = (2 ^ m * 2 ^ m) * (|a| ^ m + |k| ^ m + |c| ^ m) := by ring
      _ = 4 ^ m * (|a| ^ m + |k| ^ m + |c| ^ m) := by rw [h4eq]
  calc |r⁻¹ * (|a + r * k| ^ (m - 2) * (a + r * k) - |a| ^ (m - 2) * a) * c|
      ≤ (m - 1) * S ^ m := hslope.trans (mul_le_mul_of_nonneg_left hprod hm1_nn)
    _ ≤ (m - 1) * (4 ^ m * (|a| ^ m + |k| ^ m + |c| ^ m)) := mul_le_mul_of_nonneg_left h4 hm1_nn
    _ = (m - 1) * 4 ^ m * (|a| ^ m + |k| ^ m + |c| ^ m) := by ring

private lemma rpow_neg_div_add' {E : Type*} [NormedAddCommGroup E] {b p q : ℝ} (hb0 : 0 < b)
    (hpq : p.HolderConjugate q) (x : E) :
    ‖x‖ ^ (-b / p) * ‖x‖ ^ (-b / q) = ‖x‖ ^ (-b) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h1 : -b / p ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb0.ne') hpq.pos.ne'
    have h2 : -b / q ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb0.ne') hpq.symm.pos.ne'
    simp [Real.zero_rpow h1, Real.zero_rpow h2, Real.zero_rpow (neg_ne_zero.mpr hb0.ne')]
  · rw [← Real.rpow_add (norm_pos_iff.mpr hx)]
    congr 1
    calc -b / p + -b / q = -b * (p⁻¹ + q⁻¹) := by ring
      _ = -b * 1 := by rw [hpq.inv_add_inv_eq_one]
      _ = -b := mul_one _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_integral_norm_neg_rpow_mul_abs_rpow_le_of_pos' {s b p : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hp0 : 0 < p)
    (hp_low : 2 - 2 * b / Module.finrank ℝ E < p)
    (hp_top : p < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : RealFracSobolev E s,
      Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |u x| ^ p) volume ∧
      (∫ x : E, ‖x‖ ^ (-b) * |u x| ^ p) ≤ C * ‖u‖ ^ p := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := by linarith
  have hsub_pos : 0 < N - 2 * s := sub_pos.mpr hN
  have hm_low : 2 * N / (N * p + 2 * b) < 1 := by
    rw [div_lt_one (by positivity)]
    have h2 : (2 - 2 * b / N) * N < p * N := mul_lt_mul_of_pos_right hp_low hN_pos
    rw [sub_mul, div_mul_cancel₀ _ hN_pos.ne'] at h2; linarith
  have hm_high : 1 < critExp E s * N / (N * p + critExp E s * b) := by
    have hcrit_pos : 0 < critExp E s := critExp_pos hs hN
    rw [one_lt_div (by positivity)]
    have h1 : p * (N - 2 * s) < 2 * N - 2 * b := (lt_div_iff₀ hsub_pos).mp hp_top
    rw [critExp_def]; dsimp [N] at *; field_simp [hsub_pos.ne']; nlinarith
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_eLpNorm_abs_rpow_mul_norm_neg_rpow_le (E := E) hs hN hb0 hp0 hm_low hm_high
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  have hmem1 : MemLp (fun x : E ↦ |u x| ^ p * ‖x‖ ^ (-b)) (ENNReal.ofReal 1) volume :=
    memLp_abs_rpow_mul_norm_neg_rpow hs hN hb0 hp0 hm_low hm_high u
  rw [ENNReal.ofReal_one] at hmem1
  have hint : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |u x| ^ p) volume := by
    simpa only [mul_comm] using memLp_one_iff_integrable.mp hmem1
  refine ⟨hint, ?_⟩
  have hbd := (hC u).2
  rw [ENNReal.ofReal_one] at hbd
  have heq : ∫ x : E, ‖x‖ ^ (-b) * |u x| ^ p =
      (eLpNorm (fun x : E ↦ |u x| ^ p * ‖x‖ ^ (-b)) 1 volume).toReal := by
    have hnn : ∀ x : E, 0 ≤ |u x| ^ p * ‖x‖ ^ (-b) := fun _ ↦ by positivity
    have hint' : Integrable (fun x : E ↦ |u x| ^ p * ‖x‖ ^ (-b)) volume :=
      memLp_one_iff_integrable.mp hmem1
    rw [eLpNorm_one_eq_lintegral_eNorm hint'.aestronglyMeasurable,
      show (fun x : E ↦ ‖|u x| ^ p * ‖x‖ ^ (-b)‖ₑ) =
        fun x : E ↦ ENNReal.ofReal (|u x| ^ p * ‖x‖ ^ (-b)) from
        funext fun x ↦ Real.eNorm_eq_ofReal (hnn x),
      ← ofReal_integral_eq_lintegral_ofReal hint' (.of_forall hnn),
      ENNReal.toReal_ofReal (integral_nonneg hnn)]
    exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  exact heq.trans_le hbd

private lemma memLp_norm_neg_div_mul' {b q : ℝ} (hq : 0 < q) {f : E → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hint : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |f x| ^ q) volume) :
    MemLp (fun x : E ↦ ‖x‖ ^ (-b / q) * f x) (ENNReal.ofReal q) volume := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hmeas : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ (-b / q) * f x) volume :=
    (measurable_norm.pow_const (-b / q)).aestronglyMeasurable.mul hf
  rw [← integrable_norm_rpow_iff hmeas hq0 ENNReal.ofReal_ne_top]
  refine hint.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal hq.le, norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), Real.norm_eq_abs,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg x) _) (abs_nonneg (f x)),
    ← Real.rpow_mul (norm_nonneg x), div_mul_cancel₀ (-b) hq.ne']

private lemma weighted_holder_two {b p q : ℝ} (hb0 : 0 < b) (hpq : p.HolderConjugate q)
    {f g : E → ℝ} (hf_m : AEStronglyMeasurable f volume) (hg_m : AEStronglyMeasurable g volume)
    (hf_int : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |f x| ^ p) volume)
    (hg_int : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |g x| ^ q) volume) :
    Integrable (fun x : E ↦ ‖x‖ ^ (-b) * f x * g x) volume ∧
      |∫ x : E, ‖x‖ ^ (-b) * f x * g x| ≤
        (∫ x : E, ‖x‖ ^ (-b) * |f x| ^ p) ^ (1 / p) *
          (∫ x : E, ‖x‖ ^ (-b) * |g x| ^ q) ^ (1 / q) := by
  have hmem_f := memLp_norm_neg_div_mul' hpq.pos hf_m hf_int
  have hmem_g := memLp_norm_neg_div_mul' hpq.symm.pos hg_m hg_int
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos hpq.pos, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.pos.le) (inv_nonneg.mpr hpq.symm.pos.le),
      hpq.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]
  have heq : ∀ x : E, (‖x‖ ^ (-b / p) * f x) * (‖x‖ ^ (-b / q) * g x) =
      ‖x‖ ^ (-b) * f x * g x := fun x ↦ by
    calc (‖x‖ ^ (-b / p) * f x) * (‖x‖ ^ (-b / q) * g x)
        = (‖x‖ ^ (-b / p) * ‖x‖ ^ (-b / q)) * f x * g x := by ring
      _ = ‖x‖ ^ (-b) * f x * g x := by rw [rpow_neg_div_add' hb0 hpq x]
  have hint : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * f x * g x) volume := by
    rw [← funext heq]; exact memLp_one_iff_integrable.mp (hmem_f.fun_mul hmem_g)
  refine ⟨hint, ?_⟩
  have hhol := integral_mul_norm_le_Lp_mul_Lq hpq hmem_f hmem_g
  have hnorm_l : (∫ x : E, ‖‖x‖ ^ (-b / p) * f x‖ * ‖‖x‖ ^ (-b / q) * g x‖) =
      ∫ x : E, |‖x‖ ^ (-b) * f x * g x| := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
    rw [← Real.norm_eq_abs, ← heq x, ← norm_mul]
  have hnorm_f : (∫ x : E, ‖‖x‖ ^ (-b / p) * f x‖ ^ p) = ∫ x : E, ‖x‖ ^ (-b) * |f x| ^ p := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), Real.norm_eq_abs,
      Real.mul_rpow (Real.rpow_nonneg (norm_nonneg x) _) (abs_nonneg _),
      ← Real.rpow_mul (norm_nonneg x), div_mul_cancel₀ (-b) hpq.pos.ne']
  have hnorm_g : (∫ x : E, ‖‖x‖ ^ (-b / q) * g x‖ ^ q) = ∫ x : E, ‖x‖ ^ (-b) * |g x| ^ q := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), Real.norm_eq_abs,
      Real.mul_rpow (Real.rpow_nonneg (norm_nonneg x) _) (abs_nonneg _),
      ← Real.rpow_mul (norm_nonneg x), div_mul_cancel₀ (-b) hpq.symm.pos.ne']
  rw [hnorm_l, hnorm_f, hnorm_g] at hhol
  exact abs_integral_le_integral_abs.trans hhol

private lemma weighted_holder_three_m {b m : ℝ} (hb0 : 0 < b) (hm2 : 2 < m)
    {f g h : E → ℝ} (hf_m : AEStronglyMeasurable f volume)
    (hg_m : AEStronglyMeasurable g volume) (hh_m : AEStronglyMeasurable h volume)
    (hf_int : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |f x| ^ (m / (m - 2))) volume)
    (hg_int : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |g x| ^ m) volume)
    (hh_int : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |h x| ^ m) volume) :
    Integrable (fun x : E ↦ ‖x‖ ^ (-b) * f x * g x * h x) volume ∧
      |∫ x : E, ‖x‖ ^ (-b) * f x * g x * h x| ≤
        (∫ x : E, ‖x‖ ^ (-b) * |f x| ^ (m / (m - 2))) ^ ((m - 2) / m) *
          (∫ x : E, ‖x‖ ^ (-b) * |g x| ^ m) ^ (1 / m) *
          (∫ x : E, ‖x‖ ^ (-b) * |h x| ^ m) ^ (1 / m) := by
  have hm0 : 0 < m := by linarith
  have hm2' : 0 < m - 2 := sub_pos.mpr hm2
  set p : ℝ := m / (m - 2)
  set q : ℝ := m / 2
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hm2').mpr (by linarith), ?_⟩
    dsimp [p, q]; field_simp [hm0.ne', hm2'.ne']; ring
  have h22 : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; constructor <;> norm_num
  have hhalf_eq : ∀ z : E → ℝ, ∀ x : E, ‖x‖ ^ (-b) * |(|z x| ^ q)| ^ (2 : ℝ) =
      ‖x‖ ^ (-b) * |z x| ^ m := fun z x ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
    congr 2; dsimp [q]; ring
  have hgi := hg_int.congr (.of_forall fun x ↦ (hhalf_eq g x).symm)
  have hhi := hh_int.congr (.of_forall fun x ↦ (hhalf_eq h x).symm)
  have hgm : AEStronglyMeasurable (fun x : E ↦ |g x| ^ q) volume :=
    (hg_m.norm.aemeasurable.pow_const q).aestronglyMeasurable
  have hhm : AEStronglyMeasurable (fun x : E ↦ |h x| ^ q) volume :=
    (hh_m.norm.aemeasurable.pow_const q).aestronglyMeasurable
  obtain ⟨hgh_int0, hgh_le0⟩ := weighted_holder_two hb0 h22 hgm hhm hgi hhi
  have hgh_eq : ∀ x : E, ‖x‖ ^ (-b) * |g x * h x| ^ q = ‖x‖ ^ (-b) * |g x| ^ q * |h x| ^ q :=
    fun x ↦ by rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_assoc]
  have hgh_int := hgh_int0.congr (.of_forall fun x ↦ (hgh_eq x).symm)
  obtain ⟨hprod_int0, hprod_le0⟩ :=
    weighted_holder_two (g := fun x ↦ g x * h x) hb0 hpq hf_m (hg_m.mul hh_m) hf_int hgh_int
  refine ⟨hprod_int0.congr (.of_forall fun _ ↦ by dsimp only; ring), ?_⟩
  rw [integral_congr_ae (.of_forall (hhalf_eq g)),
    integral_congr_ae (.of_forall (hhalf_eq h))] at hgh_le0
  have hgh_bound : (∫ x : E, ‖x‖ ^ (-b) * |g x * h x| ^ q) ≤
      (∫ x : E, ‖x‖ ^ (-b) * |g x| ^ m) ^ (1 / (2 : ℝ)) *
        (∫ x : E, ‖x‖ ^ (-b) * |h x| ^ m) ^ (1 / (2 : ℝ)) :=
    (integral_congr_ae (.of_forall hgh_eq)).trans_le ((le_abs_self _).trans hgh_le0)
  have hgh_rpow : (∫ x : E, ‖x‖ ^ (-b) * |g x * h x| ^ q) ^ (1 / q) ≤
      (∫ x : E, ‖x‖ ^ (-b) * |g x| ^ m) ^ (1 / m) *
        (∫ x : E, ‖x‖ ^ (-b) * |h x| ^ m) ^ (1 / m) := by
    have h1 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hgh_bound
      (one_div_nonneg.mpr hpq.symm.pos.le)
    rwa [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      show 1 / (2 : ℝ) * (1 / q) = 1 / m by dsimp [q]; field_simp [hm0.ne']] at h1
  rw [integral_congr_ae (.of_forall fun x : E ↦ show ‖x‖ ^ (-b) * f x * g x * h x =
      ‖x‖ ^ (-b) * f x * (g x * h x) by ring),
    show (m - 2) / m = 1 / p by dsimp [p]; field_simp [hm0.ne', hm2'.ne']]
  exact (hprod_le0.trans (mul_le_mul_of_nonneg_left hgh_rpow (by positivity))).trans_eq (by ring)

private lemma tendsto_integral_sub_zero_of_weak_lt_two {s b p : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hp0 : 0 < p) (hp_lt2 : p < 2)
    (hp_low : 2 - 2 * b / Module.finrank ℝ E < p)
    (hp_top : p < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    {w : ℕ → RealFracSobolev E s}
    (hw_weak : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (w n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) 0))) :
    Tendsto (fun n ↦ ∫ x : E, ‖x‖ ^ (-b) * |(w n) x| ^ p) atTop (𝓝 0) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := by linarith
  have hsub_pos : 0 < N - 2 * s := sub_pos.mpr hN
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hN_pos)
  have hb_lt_N : b < N := by
    have h1 : (2 * N - 2 * b) / N < (2 * N - 2 * b) / (N - 2 * s) := by
      simpa [show 2 - 2 * b / N = (2 * N - 2 * b) / N by field_simp [hN_pos.ne']] using
        hp_low.trans hp_top
    rw [div_lt_div_iff₀ hN_pos hsub_pos] at h1; nlinarith
  have hNb_pos : 0 < N - b := sub_pos.mpr hb_lt_N
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hw_weak.isBounded_range_of_toWeakSpace
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hw_norm : ∀ n, ‖w n‖ ≤ M := fun n ↦ (hM₀ (w n) (mem_range_self n)).trans (le_max_left _ _)
  have hq_low_lt_crit : max 2 (p * N / (N - b)) < critExp E s := by
    refine max_lt (two_lt_critExp hs hN) ?_
    rw [critExp_def, div_lt_div_iff₀ hNb_pos hsub_pos]
    have h1 := (lt_div_iff₀ hsub_pos).mp hp_top; dsimp [N] at *; nlinarith
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_between hq_low_lt_crit
  have hq_ge2 : 2 ≤ q := (le_max_left 2 _).trans hq_gt.le
  have hq_gt_low : p * N / (N - b) < q := (le_max_right _ _).trans_lt hq_gt
  set r : ℝ := q / p
  have hr_gt1 : 1 < r := (one_lt_div hp0).mpr (hp_lt2.trans_le hq_ge2)
  set r' : ℝ := r / (r - 1)
  have hr_conj : r'.HolderConjugate r := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div (sub_pos.mpr hr_gt1)).mpr (by linarith), ?_⟩
    dsimp [r']; field_simp [(sub_pos.mpr hr_gt1).ne', (zero_lt_one.trans hr_gt1).ne']; ring
  have hbr'_lt_N : b * r' < N := by
    have hm_gt_Nb : N / (N - b) < r := by
      dsimp [r]; rw [div_lt_div_iff₀ hNb_pos hp0]
      have := (div_lt_iff₀ hNb_pos).mp hq_gt_low; linarith
    have h1 : N < r * (N - b) := (div_lt_iff₀ hNb_pos).mp hm_gt_Nb
    dsimp [r']; rw [← mul_div_assoc, div_lt_iff₀ (sub_pos.mpr hr_gt1)]; nlinarith
  have hball_tend : ∀ R : ℝ, Tendsto
      (fun n ↦ ∫ x in ball (0 : E) R, ‖x‖ ^ (-b) * |(w n) x| ^ p) atTop (𝓝 0) := fun R ↦ by
    have hq_tend' : Tendsto (fun n ↦ ∫ x in ball (0 : E) R, |(w n).toLp x| ^ q) atTop (𝓝 0) := by
      refine (tendsto_setIntegral_abs_sub_rpow_zero_of_weak hs hN hq_ge2 hq_lt R hw_weak).congr
        fun n ↦ setIntegral_congr_ae isOpen_ball.measurableSet ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx _
      rw [toLp_zero, hx, Pi.zero_apply, sub_zero]
    have hw_ball := memLp_norm_neg_rpow_ball (E := E) (R := R) hr_conj.pos hbr'_lt_N
    set B_ball : ℝ := (∫ x in ball (0 : E) R, ‖x‖ ^ (-(b * r'))) ^ (1 / r')
    have hle_ball : ∀ n, ∫ x in ball (0 : E) R, ‖x‖ ^ (-b) * |(w n) x| ^ p ≤
        B_ball * (∫ x in ball (0 : E) R, |(w n).toLp x| ^ q) ^ (1 / r) := fun n ↦ by
      have hw_mem_q : MemLp (fun x : E ↦ |(w n) x| ^ p) (ENNReal.ofReal r)
          (volume.restrict (ball (0 : E) R)) := by
        have hmem := (memLp_of_le_critExp hs hN hq_ge2 hq_lt.le (w n)).restrict (ball (0 : E) R)
        have hmeas_wp : AEStronglyMeasurable (fun x : E ↦ |(w n) x| ^ p)
            (volume.restrict (ball (0 : E) R)) :=
          (((Lp.aestronglyMeasurable (w n).toLp).restrict.norm.aemeasurable.pow_const p)
            |>.aestronglyMeasurable)
        rw [← integrable_norm_rpow_iff hmeas_wp
          (ENNReal.ofReal_pos.mpr hr_conj.symm.pos).ne' ENNReal.ofReal_ne_top]
        refine (hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
          ENNReal.ofReal_ne_top).congr (.of_forall fun x ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal hr_conj.symm.pos.le, ENNReal.toReal_ofReal (by linarith),
          Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
          ← Real.rpow_mul (abs_nonneg _), coe_apply]
        congr 2; dsimp [r]; field_simp [hp0.ne']
      refine (integral_mul_le_Lp_mul_Lq_of_nonneg hr_conj
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hw_ball hw_mem_q).trans_eq ?_
      congr 1
      · congr 1; refine setIntegral_congr_ae isOpen_ball.measurableSet (.of_forall fun x _ ↦ ?_)
        rw [← Real.rpow_mul (norm_nonneg x), neg_mul]
      · congr 1; refine setIntegral_congr_ae isOpen_ball.measurableSet (.of_forall fun x _ ↦ ?_)
        rw [coe_apply, ← Real.rpow_mul (abs_nonneg _)]; congr 2; dsimp [r]; field_simp [hp0.ne']
    have hrhs_ball : Tendsto
        (fun n ↦ B_ball * (∫ x in ball (0 : E) R, |(w n).toLp x| ^ q) ^ (1 / r)) atTop (𝓝 0) := by
      have h1r : 0 < 1 / r := one_div_pos.mpr hr_conj.symm.pos
      have hp0' := (Real.continuous_rpow_const h1r.le).continuousAt.tendsto.comp hq_tend'
      simpa only [Function.comp_def, Real.zero_rpow h1r.ne', mul_zero] using hp0'.const_mul B_ball
    exact squeeze_zero
      (fun _ ↦ setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ by positivity)
      hle_ball hrhs_ball
  set t : ℝ := 2 / (2 - p)
  have ht_conj : t.HolderConjugate (2 / p) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div (sub_pos.mpr hp_lt2)).mpr (by linarith), ?_⟩
    dsimp [t]; field_simp [(sub_pos.mpr hp_lt2).ne', hp0.ne']; ring
  have hN_lt_bt : N < b * t := by
    have h1 : 2 * N - 2 * b < p * N := by
      have := mul_lt_mul_of_pos_right hp_low hN_pos
      rw [sub_mul, div_mul_cancel₀ _ hN_pos.ne'] at this; linarith
    dsimp [t]; rw [← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hp_lt2)]; nlinarith
  set δ : ℝ := (b * t - N) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hint_δ : IntegrableOn (fun x : E ↦ ‖x‖ ^ (-(b * t - δ))) (ball (0 : E) 1)ᶜ volume :=
    integrableOn_norm_neg_rpow_compl_ball zero_lt_one (by dsimp [δ]; linarith)
  set I_δ : ℝ := ∫ x in (ball (0 : E) 1)ᶜ, ‖x‖ ^ (-(b * t - δ))
  have hI_nn : 0 ≤ I_δ :=
    setIntegral_nonneg isOpen_ball.measurableSet.compl fun _ _ ↦ by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := max 1 (((2 * (I_δ + 1) ^ (1 / t) * M ^ p) / ε) ^ (t / δ) + 1)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  have hR_compl : ∀ n : ℕ, ∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-b) * |(w n) x| ^ p < ε / 2 := by
    intro n
    have hsub_compl : (ball (0 : E) R)ᶜ ⊆ (ball (0 : E) 1)ᶜ :=
      compl_subset_compl.mpr (ball_subset_ball hR_ge1)
    have hw_t : MemLp (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal t)
        (volume.restrict (ball (0 : E) R)ᶜ) :=
      (memLp_norm_neg_rpow_compl_ball zero_lt_one ht_conj.pos hN_lt_bt).mono_measure
        (Measure.restrict_mono hsub_compl le_rfl)
    have hsq : Integrable (fun x : E ↦ |(w n) x| ^ 2) volume := by
      simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, coe_apply] using
        (Lp.memLp (w n).toLp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hw_2p : MemLp (fun x : E ↦ |(w n) x| ^ p) (ENNReal.ofReal (2 / p))
        (volume.restrict (ball (0 : E) R)ᶜ) := by
      have h2p_pos : 0 < 2 / p := div_pos zero_lt_two hp0
      have hmeas_wp : AEStronglyMeasurable (fun x : E ↦ |(w n) x| ^ p)
          (volume.restrict (ball (0 : E) R)ᶜ) :=
        (((Lp.aestronglyMeasurable (w n).toLp).restrict.norm.aemeasurable.pow_const p)
          |>.aestronglyMeasurable)
      rw [← integrable_norm_rpow_iff hmeas_wp
        (ENNReal.ofReal_pos.mpr h2p_pos).ne' ENNReal.ofReal_ne_top]
      refine hsq.integrableOn.congr (.of_forall fun x ↦ ?_); dsimp only
      rw [ENNReal.toReal_ofReal h2p_pos.le,
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
        ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
    have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg ht_conj
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hw_t hw_2p
    have htail_le : (∫ x in (ball (0 : E) R)ᶜ, (‖x‖ ^ (-b)) ^ t) ≤ R ^ (-δ) * I_δ := by
      calc (∫ x in (ball (0 : E) R)ᶜ, (‖x‖ ^ (-b)) ^ t)
          ≤ ∫ x in (ball (0 : E) R)ᶜ, R ^ (-δ) * ‖x‖ ^ (-(b * t - δ)) := by
            refine setIntegral_mono_on
              ((integrableOn_norm_neg_rpow_compl_ball hR_pos hN_lt_bt).congr_fun (fun x _ ↦ by
                rw [← Real.rpow_mul (norm_nonneg x), neg_mul]) isOpen_ball.measurableSet.compl)
              ((hint_δ.mono_set hsub_compl).const_mul (R ^ (-δ)))
              isOpen_ball.measurableSet.compl fun x hx ↦ ?_
            rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hx
            have hx_pos : 0 < ‖x‖ := hR_pos.trans_le hx
            rw [← Real.rpow_mul hx_pos.le, neg_mul,
              show -(b * t) = -δ + -(b * t - δ) by ring, Real.rpow_add hx_pos]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos hR_pos hx (neg_nonpos.mpr hδ_pos.le)) (by positivity)
        _ = R ^ (-δ) * ∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-(b * t - δ)) := integral_const_mul _ _
        _ ≤ R ^ (-δ) * I_δ := mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hint_δ (.of_forall fun _ ↦ by positivity)
              hsub_compl.eventuallySubset) (by positivity)
    have h2 : (∫ x in (ball (0 : E) R)ᶜ, (|(w n) x| ^ p) ^ (2 / p)) ≤ M ^ 2 := by
      have hl2 : ∫ x : E, |(w n) x| ^ 2 = ‖(w n).toLp‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (.of_forall fun _ ↦ by simp [coe_apply, sq])
      have h_eq : (∫ x in (ball (0 : E) R)ᶜ, (|(w n) x| ^ p) ^ (2 / p)) =
          ∫ x in (ball (0 : E) R)ᶜ, |(w n) x| ^ 2 :=
        setIntegral_congr_ae isOpen_ball.measurableSet.compl (.of_forall fun _ _ ↦ by
          rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne', Real.rpow_two])
      exact h_eq.trans_le (((setIntegral_le_integral hsq (.of_forall fun _ ↦ sq_nonneg _)).trans_eq
        hl2).trans ((pow_le_pow_left₀ (norm_nonneg _) (norm_toLp_le (w n)) 2).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hw_norm n) 2)))
    have h2p_rpow : (∫ x in (ball (0 : E) R)ᶜ, (|(w n) x| ^ p) ^ (2 / p)) ^ (1 / (2 / p)) ≤
        M ^ p := by
      rw [one_div_div]
      calc (∫ x in (ball (0 : E) R)ᶜ, (|(w n) x| ^ p) ^ (2 / p)) ^ (p / 2)
          ≤ (M ^ 2) ^ (p / 2) := Real.rpow_le_rpow
            (setIntegral_nonneg isOpen_ball.measurableSet.compl fun _ _ ↦ by positivity) h2
            (by positivity)
        _ = M ^ p := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hM_pos.le]; congr 1; push_cast; ring
    have htail_rpow : (∫ x in (ball (0 : E) R)ᶜ, (‖x‖ ^ (-b)) ^ t) ^ (1 / t) ≤
        R ^ (-(δ / t)) * (I_δ + 1) ^ (1 / t) := by
      calc _ ≤ (R ^ (-δ) * (I_δ + 1)) ^ (1 / t) :=
            Real.rpow_le_rpow
              (setIntegral_nonneg isOpen_ball.measurableSet.compl fun _ _ ↦ by positivity)
              (htail_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
              (one_div_nonneg.mpr ht_conj.pos.le)
        _ = R ^ (-(δ / t)) * (I_δ + 1) ^ (1 / t) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR_pos.le]
            congr 2; ring
    have hR_small : R ^ (-(δ / t)) * (I_δ + 1) ^ (1 / t) * M ^ p < ε / 2 := by
      have hbase : ((2 * (I_δ + 1) ^ (1 / t) * M ^ p) / ε) ^ (t / δ) < R :=
        (lt_add_one _).trans_le (le_max_right _ _)
      have hpow := Real.rpow_lt_rpow (by positivity) hbase (div_pos hδ_pos ht_conj.pos)
      rw [← Real.rpow_mul (by positivity),
        show t / δ * (δ / t) = 1 by field_simp [hδ_pos.ne', ht_conj.pos.ne'], Real.rpow_one] at hpow
      rw [Real.rpow_neg hR_pos.le, mul_assoc, inv_mul_eq_div,
        div_lt_iff₀ (Real.rpow_pos_of_pos hR_pos _)]
      nlinarith [(div_lt_iff₀ hε).mp hpow]
    exact (hhol.trans (mul_le_mul htail_rpow h2p_rpow (by positivity) (by positivity))).trans_lt
      hR_small
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hball_tend R) (ε / 2) (half_pos hε)
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have hint_full : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |(w n) x| ^ p) volume :=
    (exists_integral_norm_neg_rpow_mul_abs_rpow_le_of_pos' hs hN hb0 hp0 hp_low
      hp_top).choose_spec.2 (w n) |>.1
  have hsplit := (integral_add_compl (s := ball (0 : E) R) isOpen_ball.measurableSet hint_full).symm
  have h1 := hN₁ n hn
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ by positivity)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity), hsplit]
  linarith [hR_compl n]

private lemma tendsto_integral_sub_zero_of_weak' {s b p : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hp0 : 0 < p)
    (hp_low : 2 - 2 * b / Module.finrank ℝ E < p)
    (hp_top : p < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    {u : ℕ → RealFracSobolev E s} {u₀ : RealFracSobolev E s}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀))) :
    Tendsto (fun n ↦ ∫ x : E, ‖x‖ ^ (-b) * |u n x - u₀ x| ^ p) atTop (𝓝 0) := by
  set w : ℕ → RealFracSobolev E s := fun n ↦ u n - u₀
  have hw_weak : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (w n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) 0)) := by
    have heq : (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (w n)) =
        fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n) -
          toWeakSpace ℝ (RealFracSobolev E s) u₀ := by funext n; simp [w, map_sub]
    rw [heq, map_zero]
    exact tendsto_sub_nhds_zero_iff.mpr hweak
  have hcongr : ∀ n, ∫ x : E, ‖x‖ ^ (-b) * |u n x - u₀ x| ^ p =
      ∫ x : E, ‖x‖ ^ (-b) * |(w n) x| ^ p := fun n ↦ integral_congr_ae <| by
    filter_upwards [Lp.coeFn_sub (u n).toLp u₀.toLp] with x hx
    dsimp only [w]; rw [coe_apply, toLp_sub, hx, Pi.sub_apply, coe_apply, coe_apply]
  simp_rw [hcongr]
  rcases le_or_gt 2 p with hp2 | hp_lt2
  · have hzero : ∫ x : E, ‖x‖ ^ (-b) * |(0 : RealFracSobolev E s) x| ^ p = 0 := by
      have hae : (fun x : E ↦ ‖x‖ ^ (-b) * |(0 : RealFracSobolev E s) x| ^ p) =ᵐ[volume]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx
        rw [coe_apply, toLp_zero, hx, Pi.zero_apply, abs_zero, Real.zero_rpow hp0.ne', mul_zero]
      rw [integral_congr_ae hae, integral_zero]
    simpa only [hzero] using
      tendsto_integral_norm_neg_rpow_mul_abs_rpow_of_weak hs hN hb0 hp2 hp_top hw_weak
  · exact tendsto_integral_sub_zero_of_weak_lt_two hs hN hb0 hp0 hp_lt2 hp_low hp_top hw_weak

end Helpers

/-! ### 2. Continuity, Complete Continuity, and `C¹` Energy Regularity -/

section SingularPowerEnergyC1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Norm-to-norm continuity of the singular power dual operator `singularPowerDual`. -/
theorem continuous_singularPowerDual {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / Module.finrank ℝ E < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s)) :
    Continuous (singularPowerDual (E := E) hs hN hb0 hm1 hm_low hm_top) := by
  have hm0 : 0 < m := zero_lt_one.trans hm1
  obtain ⟨C, hC_pos, hC⟩ := norm_singularPowerDual_sub_le (E := E) hs hN hb0 hm1 hm_low hm_top
  obtain ⟨C_emb, hC_emb_pos, hC_emb⟩ :=
    exists_integral_norm_neg_rpow_mul_abs_rpow_le_of_pos' (E := E) hs hN hb0 hm0 hm_low hm_top
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hdiff_int : ∀ u : RealFracSobolev E s,
      ∫ x : E, ‖x‖ ^ (-b) * |u x - u₀ x| ^ m ≤ C_emb * ‖u - u₀‖ ^ m := fun u ↦ by
    have heq : (∫ x : E, ‖x‖ ^ (-b) * |u x - u₀ x| ^ m) =
        ∫ x : E, ‖x‖ ^ (-b) * |(u - u₀) x| ^ m := integral_congr_ae <| by
      filter_upwards [Lp.coeFn_sub u.toLp u₀.toLp] with x hx
      rw [coe_apply, toLp_sub, hx, Pi.sub_apply, coe_apply, coe_apply]
    rw [heq]; exact (hC_emb (u - u₀)).2
  by_cases hm2 : m ≤ 2
  · have hm1_pos : 0 < m - 1 := sub_pos.mpr hm1
    set K : ℝ := C * C_emb ^ ((m - 1) / m)
    have hK_pos : 0 < K := by positivity
    refine ⟨(ε / (2 * K)) ^ (1 / (m - 1)), by positivity, fun {u} hu ↦ ?_⟩
    rw [dist_eq_norm] at hu ⊢
    have hle := hC u u₀
    simp only [hm2, ↓reduceIte] at hle
    have hpow : (∫ x : E, ‖x‖ ^ (-b) * |u x - u₀ x| ^ m) ^ ((m - 1) / m) ≤
        C_emb ^ ((m - 1) / m) * ‖u - u₀‖ ^ (m - 1) := by
      calc _ ≤ (C_emb * ‖u - u₀‖ ^ m) ^ ((m - 1) / m) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) (hdiff_int u) (by positivity)
        _ = C_emb ^ ((m - 1) / m) * ‖u - u₀‖ ^ (m - 1) := by
            rw [Real.mul_rpow hC_emb_pos.le (by positivity),
              ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hm0.ne']
    have hnorm_lt : ‖u - u₀‖ ^ (m - 1) < ε / (2 * K) := by
      have h1 := Real.rpow_lt_rpow (norm_nonneg _) hu hm1_pos
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hm1_pos.ne', Real.rpow_one] at h1
    calc ‖singularPowerDual hs hN hb0 hm1 hm_low hm_top u -
            singularPowerDual hs hN hb0 hm1 hm_low hm_top u₀‖
        ≤ C * (C_emb ^ ((m - 1) / m) * ‖u - u₀‖ ^ (m - 1)) :=
          hle.trans (mul_le_mul_of_nonneg_left hpow hC_pos.le)
      _ = K * ‖u - u₀‖ ^ (m - 1) := by dsimp [K]; ring
      _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hnorm_lt hK_pos
      _ = ε / 2 := by field_simp [hK_pos.ne']
      _ < ε := half_lt_self hε
  · push Not at hm2
    set B : ℝ := 2 * ‖u₀‖ + 1
    set K : ℝ := C * B ^ (m - 2) * C_emb ^ (1 / m)
    have hB_pos : 0 < B := by positivity
    have hK_pos : 0 < K := by positivity
    refine ⟨min 1 (ε / (2 * K)), lt_min zero_lt_one (by positivity), fun {u} hu ↦ ?_⟩
    rw [dist_eq_norm] at hu ⊢
    have hu1 : ‖u - u₀‖ < 1 := hu.trans_le (min_le_left _ _)
    have hu2 : ‖u - u₀‖ < ε / (2 * K) := hu.trans_le (min_le_right _ _)
    have hle := hC u u₀
    simp only [not_le.mpr hm2, ↓reduceIte] at hle
    have hsum_le : ‖u‖ + ‖u₀‖ ≤ B := by
      have htri : ‖u‖ ≤ ‖u - u₀‖ + ‖u₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (u - u₀) u₀
      dsimp [B]; linarith
    have hpow : (∫ x : E, ‖x‖ ^ (-b) * |u x - u₀ x| ^ m) ^ (1 / m) ≤
        C_emb ^ (1 / m) * ‖u - u₀‖ := by
      calc _ ≤ (C_emb * ‖u - u₀‖ ^ m) ^ (1 / m) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) (hdiff_int u) (by positivity)
        _ = C_emb ^ (1 / m) * ‖u - u₀‖ := by
            rw [Real.mul_rpow hC_emb_pos.le (by positivity),
              ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hm0.ne', Real.rpow_one]
    calc ‖singularPowerDual hs hN hb0 hm1 hm_low hm_top u -
            singularPowerDual hs hN hb0 hm1 hm_low hm_top u₀‖
        ≤ C * B ^ (m - 2) * (C_emb ^ (1 / m) * ‖u - u₀‖) :=
          hle.trans (mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hsum_le (sub_pos.mpr hm2).le) hC_pos.le)
            hpow (by positivity) (by positivity))
      _ = K * ‖u - u₀‖ := by dsimp [K]; ring
      _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hu2 hK_pos
      _ = ε / 2 := by field_simp [hK_pos.ne']
      _ < ε := half_lt_self hε

/-- **Weak-to-norm complete continuity of `singularPowerDual`**: if `u n ⇀ u₀` weakly in
`RealFracSobolev E s`, then `singularPowerDual ... (u n) → singularPowerDual ... u₀` in the dual
operator norm on `StrongDual ℝ (RealFracSobolev E s)`. -/
theorem tendsto_singularPowerDual_of_weak {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / Module.finrank ℝ E < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    {u : ℕ → RealFracSobolev E s} {u₀ : RealFracSobolev E s}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀))) :
    Tendsto (fun n ↦ singularPowerDual hs hN hb0 hm1 hm_low hm_top (u n)) atTop
      (𝓝 (singularPowerDual hs hN hb0 hm1 hm_low hm_top u₀)) := by
  have hm0 : 0 < m := zero_lt_one.trans hm1
  obtain ⟨C, hC_pos, hC⟩ := norm_singularPowerDual_sub_le (E := E) hs hN hb0 hm1 hm_low hm_top
  have hint_zero := tendsto_integral_sub_zero_of_weak' hs hN hb0 hm0 hm_low hm_top hweak
  rw [tendsto_iff_norm_sub_tendsto_zero]
  by_cases hm2 : m ≤ 2
  · have hexp_pos : 0 < (m - 1) / m := div_pos (sub_pos.mpr hm1) hm0
    have hrhs : Tendsto
        (fun n ↦ C * (∫ x : E, ‖x‖ ^ (-b) * |u n x - u₀ x| ^ m) ^ ((m - 1) / m)) atTop (𝓝 0) := by
      have h1 := (Real.continuous_rpow_const hexp_pos.le).continuousAt.tendsto.comp hint_zero
      simpa only [Function.comp_def, Real.zero_rpow hexp_pos.ne', mul_zero] using h1.const_mul C
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [hm2] using hC (u n) u₀) hrhs
  · push Not at hm2
    obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
    set M : ℝ := max M₀ 0 + ‖u₀‖
    have hM_nn : 0 ≤ M := by positivity
    have hexp_pos : 0 < 1 / m := one_div_pos.mpr hm0
    have hrhs : Tendsto
        (fun n ↦ C * M ^ (m - 2) * (∫ x : E, ‖x‖ ^ (-b) * |u n x - u₀ x| ^ m) ^ (1 / m))
        atTop (𝓝 0) := by
      have h1 := (Real.continuous_rpow_const hexp_pos.le).continuousAt.tendsto.comp hint_zero
      simpa only [Function.comp_def, Real.zero_rpow hexp_pos.ne', mul_zero] using
        h1.const_mul (C * M ^ (m - 2))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hrhs
    have hle := hC (u n) u₀
    simp only [not_le.mpr hm2, ↓reduceIte] at hle
    have hsum : ‖u n‖ + ‖u₀‖ ≤ M := by
      have hle_M0 : ‖u n‖ ≤ max M₀ 0 := (hM₀ (u n) (mem_range_self n)).trans (le_max_left _ _)
      dsimp [M]; linarith
    exact hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsum (sub_pos.mpr hm2).le)
        hC_pos.le) (by positivity))

/-- Directional derivative of `singularPowerEnergy` along `t ↦ u + t • h`. -/
private lemma hasDerivAt_singularPowerEnergy_line {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / Module.finrank ℝ E < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (u h : RealFracSobolev E s) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ singularPowerEnergy s b m (u + τ • h))
      (singularPowerDual hs hN hb0 hm1 hm_low hm_top (u + t • h) h) t := by
  have hm0 : 0 < m := zero_lt_one.trans hm1
  have hbd := (exists_integral_norm_neg_rpow_mul_abs_rpow_le_of_pos' (E := E) hs hN hb0 hm0
    hm_low hm_top).choose_spec.2
  set u₀ : RealFracSobolev E s := u + t • h
  rw [hasDerivAt_iff_tendsto_slope_zero, singularPowerDual_apply]
  let F : ℝ → E → ℝ := fun r x ↦
    ‖x‖ ^ (-b) * (r⁻¹ * (m⁻¹ * |u₀ x + r * h x| ^ m - m⁻¹ * |u₀ x| ^ m))
  have hslope_eq : ∀ r : ℝ,
      r⁻¹ • (singularPowerEnergy s b m (u + (t + r) • h) - singularPowerEnergy s b m u₀) =
        ∫ x : E, F r x := fun r ↦ by
    have hadd_eq : u + (t + r) • h = u₀ + r • h := by dsimp [u₀]; rw [add_smul, add_assoc]
    rw [hadd_eq, smul_eq_mul, singularPowerEnergy_apply, singularPowerEnergy_apply,
      ← mul_sub, ← integral_sub (hbd (u₀ + r • h)).1 (hbd u₀).1, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add u₀.toLp (r • h).toLp, Lp.coeFn_smul r h.toLp] with x h1 h2
    dsimp only [F]
    rw [coe_apply, toLp_add, h1, Pi.add_apply, toLp_smul, h2, Pi.smul_apply, smul_eq_mul,
      ← coe_apply u₀, ← coe_apply h]
    ring
  rw [funext hslope_eq]
  let bound : E → ℝ := fun x ↦ ‖x‖ ^ (-b) * (2 ^ m * (|u₀ x| ^ m + |h x| ^ m))
  have hbound_int : Integrable bound volume :=
    (((hbd u₀).1.add (hbd h).1).const_mul (2 ^ m)).congr (.of_forall fun _ ↦ by
      dsimp only [bound, Pi.add_apply]; ring)
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · refine .of_forall fun r ↦ ?_
    exact (measurable_norm.pow_const (-b)).aestronglyMeasurable.mul
      ((((((Lp.aestronglyMeasurable u₀.toLp).add
        ((Lp.aestronglyMeasurable h.toLp).const_mul r)).norm.aemeasurable.pow_const m)
          |>.aestronglyMeasurable.const_mul m⁻¹).sub
        (((Lp.aestronglyMeasurable u₀.toLp).norm.aemeasurable.pow_const m)
          |>.aestronglyMeasurable.const_mul m⁻¹)).const_mul r⁻¹)
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
      self_mem_nhdsWithin] with r hr hr0
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
    refine .of_forall fun x ↦ ?_
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    exact mul_le_mul_of_nonneg_left
      (abs_slope_inv_mul_abs_rpow_le hm1 hr.le hr0) (Real.rpow_nonneg (norm_nonneg x) _)
  · refine .of_forall fun x ↦ ?_
    have hlin_der : HasDerivAt (fun r : ℝ ↦ u₀ x + r * h x) (h x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h x)).const_add (u₀ x)
    have hcomp : HasDerivAt (fun r : ℝ ↦ m⁻¹ * |u₀ x + r * h x| ^ m)
        ((|u₀ x| ^ (m - 2) * u₀ x) * h x) 0 := by
      have h1 := HasDerivAt.comp (0 : ℝ) (by simpa using hasDerivAt_inv_mul_abs_rpow' hm1 (u₀ x))
        hlin_der
      simpa only [Function.comp_def, zero_mul, add_zero] using h1
    have htend := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).const_mul (‖x‖ ^ (-b))
    rw [← show ‖x‖ ^ (-b) * ((|u₀ x| ^ (m - 2) * u₀ x) * h x) =
        ‖x‖ ^ (-b) * |u₀ x| ^ (m - 2) * u₀ x * h x by ring]
    exact htend.congr fun _ ↦ by dsimp only [F]; simp [smul_eq_mul]

/-- **Fréchet differentiability of `singularPowerEnergy`**: at every `u : RealFracSobolev E s`,
`singularPowerEnergy s b m` has Fréchet derivative `singularPowerDual ... u`. -/
theorem hasFDerivAt_singularPowerEnergy {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / Module.finrank ℝ E < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (u : RealFracSobolev E s) :
    HasFDerivAt (singularPowerEnergy s b m)
      (singularPowerDual hs hN hb0 hm1 hm_low hm_top u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (continuous_singularPowerDual (E := E) hs hN hb0 hm1 hm_low hm_top).continuousAt ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : RealFracSobolev E s) hδ_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  let φ : ℝ → ℝ := fun τ ↦
    singularPowerEnergy s b m (u + τ • h) - τ * singularPowerDual hs hN hb0 hm1 hm_low hm_top u h
  have hφ_deriv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt φ ((singularPowerDual hs hN hb0 hm1 hm_low hm_top (u + τ • h) -
        singularPowerDual hs hN hb0 hm1 hm_low hm_top u) h) (Icc 0 1) τ := fun τ _ ↦ by
    have hc : HasDerivAt (fun t : ℝ ↦ t * singularPowerDual hs hN hb0 hm1 hm_low hm_top u h)
        (singularPowerDual hs hN hb0 hm1 hm_low hm_top u h) τ := by
      simpa using (hasDerivAt_id τ).mul_const (singularPowerDual hs hN hb0 hm1 hm_low hm_top u h)
    exact ((hasDerivAt_singularPowerEnergy_line hs hN hb0 hm1 hm_low hm_top u h τ).sub
      hc).hasDerivWithinAt
  have hφ_bd : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖(singularPowerDual hs hN hb0 hm1 hm_low hm_top (u + τ • h) -
        singularPowerDual hs hN hb0 hm1 hm_low hm_top u) h‖ ≤ ε * ‖h‖ := fun τ hτ ↦ by
    have hdist : dist (u + τ • h) u < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) hτ.2).trans_lt hh
    have hnd := hδ hdist
    rw [dist_eq_norm] at hnd
    exact (ContinuousLinearMap.le_opNorm _ h).trans
      (mul_le_mul_of_nonneg_right hnd.le (norm_nonneg h))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_bd
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simp only [φ, one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero, abs_one, mul_one,
    Real.norm_eq_abs] at hmvt
  rw [Real.norm_eq_abs]
  exact (le_of_eq (congrArg abs (by ring))).trans hmvt

/-- **`C¹` regularity of `singularPowerEnergy`** on `RealFracSobolev E s`. -/
theorem contDiff_singularPowerEnergy {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / Module.finrank ℝ E < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s)) :
    ContDiff ℝ 1 (singularPowerEnergy (E := E) s b m) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_singularPowerEnergy hs hN hb0 hm1 hm_low hm_top u).differentiableAt,
    ?_⟩
  have hfeq : fderiv ℝ (singularPowerEnergy (E := E) s b m) =
      singularPowerDual hs hN hb0 hm1 hm_low hm_top := by
    ext u v; rw [(hasFDerivAt_singularPowerEnergy hs hN hb0 hm1 hm_low hm_top u).fderiv]
  exact hfeq ▸ continuous_singularPowerDual hs hN hb0 hm1 hm_low hm_top

end SingularPowerEnergyC1

/-! ### 3. Second Fréchet Derivative and `C¹` Regularity of `singularPowerDual` (`2 < m`) -/

section SingularPowerDualC1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_abs_rpow_m_sub_two {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hm2 : 2 < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (u : RealFracSobolev E s) :
    AEStronglyMeasurable (fun x : E ↦ |u x| ^ (m - 2)) volume ∧
      Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |(|u x| ^ (m - 2))| ^ (m / (m - 2))) volume := by
  have hm2' : 0 < m - 2 := sub_pos.mpr hm2
  refine ⟨((Lp.aestronglyMeasurable u.toLp).norm.aemeasurable.pow_const (m - 2))
      |>.aestronglyMeasurable,
    ((integrable_norm_neg_rpow_mul_abs_rpow hs hN hb0 hm2.le hm_top u).congr
      (.of_forall fun x ↦ ?_))⟩
  dsimp only
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hm2'.ne']

/-- Integrability of the second-derivative integrand
`x ↦ ‖x‖ ^ (-b) * |u x| ^ (m - 2) * w x * v x` when `2 < m`. -/
theorem singularPowerDualDeriv_integrable {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm2 : 2 < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (u w v : RealFracSobolev E s) :
    Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |u x| ^ (m - 2) * w x * v x) volume := by
  obtain ⟨hf_m, hf_int⟩ := integrable_abs_rpow_m_sub_two hs hN hb0 hm2 hm_top u
  exact (weighted_holder_three_m hb0 hm2 hf_m (Lp.aestronglyMeasurable w.toLp)
    (Lp.aestronglyMeasurable v.toLp) hf_int
    (integrable_norm_neg_rpow_mul_abs_rpow hs hN hb0 hm2.le hm_top w)
    (integrable_norm_neg_rpow_mul_abs_rpow hs hN hb0 hm2.le hm_top v)).1

private lemma singularPowerDualDeriv_holder_bound {s b m : ℝ} (hb0 : 0 < b) (hm2 : 2 < m)
    {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hC₀ : ∀ z : RealFracSobolev E s,
      Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |z x| ^ m) volume ∧
      (∫ x : E, ‖x‖ ^ (-b) * |z x| ^ m) ≤ C₀ * ‖z‖ ^ m)
    {f : E → ℝ} (hf_m : AEStronglyMeasurable f volume)
    (hf_int : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |f x| ^ (m / (m - 2))) volume)
    (w v : RealFracSobolev E s) :
    (m - 1) * |∫ x : E, ‖x‖ ^ (-b) * f x * w x * v x| ≤
      (m - 1) * C₀ ^ (2 / m) *
        (∫ x : E, ‖x‖ ^ (-b) * |f x| ^ (m / (m - 2))) ^ ((m - 2) / m) * ‖w‖ * ‖v‖ := by
  have hm0 : 0 < m := by linarith
  have hhol := (weighted_holder_three_m hb0 hm2 hf_m (Lp.aestronglyMeasurable w.toLp)
    (Lp.aestronglyMeasurable v.toLp) hf_int (hC₀ w).1 (hC₀ v).1).2
  have hnorm : ∀ z : RealFracSobolev E s,
      (∫ x : E, ‖x‖ ^ (-b) * |z x| ^ m) ^ (1 / m) ≤ C₀ ^ (1 / m) * ‖z‖ := fun z ↦
    (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) (hC₀ z).2 (by positivity)).trans_eq
      (by rw [Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg (norm_nonneg z) _),
            ← Real.rpow_mul (norm_nonneg z), mul_one_div_cancel hm0.ne', Real.rpow_one])
  have hC2 : C₀ ^ (1 / m) * C₀ ^ (1 / m) = C₀ ^ (2 / m) := by
    rw [← Real.rpow_add hC₀_pos]; congr 1; ring
  calc (m - 1) * |∫ x : E, ‖x‖ ^ (-b) * f x * w x * v x|
      ≤ (m - 1) * ((∫ x : E, ‖x‖ ^ (-b) * |f x| ^ (m / (m - 2))) ^ ((m - 2) / m) *
          (C₀ ^ (1 / m) * ‖w‖) * (C₀ ^ (1 / m) * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (hhol.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (hnorm w) (by positivity))
          (hnorm v) (by positivity) (by positivity))) (by linarith)
    _ = (m - 1) * (C₀ ^ (1 / m) * C₀ ^ (1 / m)) *
          (∫ x : E, ‖x‖ ^ (-b) * |f x| ^ (m / (m - 2))) ^ ((m - 2) / m) * ‖w‖ * ‖v‖ := by ring
    _ = _ := by rw [hC2]

private def singularPowerDualDerivEval {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm2 : 2 < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (u w : RealFracSobolev E s) : StrongDual ℝ (RealFracSobolev E s) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun v ↦ (m - 1) * ∫ x : E, ‖x‖ ^ (-b) * |u x| ^ (m - 2) * w x * v x
      map_add' := fun v₁ v₂ ↦ by
        have hadd_ae : (fun x : E ↦ ‖x‖ ^ (-b) * |u x| ^ (m - 2) * w x * (v₁ + v₂) x) =ᵐ[volume]
            fun x : E ↦ ‖x‖ ^ (-b) * |u x| ^ (m - 2) * w x * v₁ x +
              ‖x‖ ^ (-b) * |u x| ^ (m - 2) * w x * v₂ x := by
          filter_upwards [Lp.coeFn_add v₁.toLp v₂.toLp] with x hx
          rw [coe_apply, toLp_add, hx, Pi.add_apply]; ring
        rw [integral_congr_ae hadd_ae, integral_add
          (singularPowerDualDeriv_integrable hs hN hb0 hm2 hm_top u w v₁)
          (singularPowerDualDeriv_integrable hs hN hb0 hm2 hm_top u w v₂), mul_add]
      map_smul' := fun c v ↦ by
        have hsmul_ae : (fun x : E ↦ ‖x‖ ^ (-b) * |u x| ^ (m - 2) * w x * (c • v) x) =ᵐ[volume]
            fun x : E ↦ c * (‖x‖ ^ (-b) * |u x| ^ (m - 2) * w x * v x) := by
          filter_upwards [Lp.coeFn_smul c v.toLp] with x hx
          rw [coe_apply, toLp_smul, hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [RingHom.id_apply, smul_eq_mul, integral_congr_ae hsmul_ae, integral_const_mul]; ring }
    (by
      obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_integral_norm_neg_rpow_mul_abs_rpow_le (E := E)
        hs hN hb0 hm2.le hm_top
      obtain ⟨hf_m, hf_int⟩ := integrable_abs_rpow_m_sub_two hs hN hb0 hm2 hm_top u
      refine ⟨(m - 1) * C₀ ^ (2 / m) *
          (∫ x : E, ‖x‖ ^ (-b) * |(|u x| ^ (m - 2))| ^ (m / (m - 2))) ^ ((m - 2) / m) * ‖w‖,
        fun v ↦ ?_⟩
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by linarith : 0 < m - 1)]
      exact singularPowerDualDeriv_holder_bound hb0 hm2 hC₀_pos hC₀ hf_m hf_int w v)

/-- The Fréchet derivative of `singularPowerDual` for `2 < m`, mapping `u : RealFracSobolev E s`
to `w ↦ (v ↦ (m - 1) * ∫ x, ‖x‖ ^ (-b) * |u x| ^ (m - 2) * w x * v x)` in
`RealFracSobolev E s →L[ℝ] StrongDual ℝ (RealFracSobolev E s)`. -/
def singularPowerDualDeriv {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm2 : 2 < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (u : RealFracSobolev E s) :
    RealFracSobolev E s →L[ℝ] StrongDual ℝ (RealFracSobolev E s) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := singularPowerDualDerivEval hs hN hb0 hm2 hm_top u
      map_add' := fun w₁ w₂ ↦ by
        ext v
        change (m - 1) * ∫ x : E, ‖x‖ ^ (-b) * |u x| ^ (m - 2) * (w₁ + w₂) x * v x =
          (m - 1) * (∫ x : E, ‖x‖ ^ (-b) * |u x| ^ (m - 2) * w₁ x * v x) +
          (m - 1) * (∫ x : E, ‖x‖ ^ (-b) * |u x| ^ (m - 2) * w₂ x * v x)
        have hadd_ae : (fun x : E ↦ ‖x‖ ^ (-b) * |u x| ^ (m - 2) * (w₁ + w₂) x * v x) =ᵐ[volume]
            fun x : E ↦ ‖x‖ ^ (-b) * |u x| ^ (m - 2) * w₁ x * v x +
              ‖x‖ ^ (-b) * |u x| ^ (m - 2) * w₂ x * v x := by
          filter_upwards [Lp.coeFn_add w₁.toLp w₂.toLp] with x hx
          rw [coe_apply, toLp_add, hx, Pi.add_apply]; ring
        rw [integral_congr_ae hadd_ae, integral_add
          (singularPowerDualDeriv_integrable hs hN hb0 hm2 hm_top u w₁ v)
          (singularPowerDualDeriv_integrable hs hN hb0 hm2 hm_top u w₂ v), mul_add]
      map_smul' := fun c w ↦ by
        ext v
        change (m - 1) * ∫ x : E, ‖x‖ ^ (-b) * |u x| ^ (m - 2) * (c • w) x * v x =
          c * ((m - 1) * ∫ x : E, ‖x‖ ^ (-b) * |u x| ^ (m - 2) * w x * v x)
        have hsmul_ae : (fun x : E ↦ ‖x‖ ^ (-b) * |u x| ^ (m - 2) * (c • w) x * v x) =ᵐ[volume]
            fun x : E ↦ c * (‖x‖ ^ (-b) * |u x| ^ (m - 2) * w x * v x) := by
          filter_upwards [Lp.coeFn_smul c w.toLp] with x hx
          rw [coe_apply, toLp_smul, hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hsmul_ae, integral_const_mul]; ring }
    (by
      have hm1_pos : 0 < m - 1 := by linarith
      obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_integral_norm_neg_rpow_mul_abs_rpow_le (E := E)
        hs hN hb0 hm2.le hm_top
      obtain ⟨hf_m, hf_int⟩ := integrable_abs_rpow_m_sub_two hs hN hb0 hm2 hm_top u
      refine ⟨(m - 1) * C₀ ^ (2 / m) *
          (∫ x : E, ‖x‖ ^ (-b) * |(|u x| ^ (m - 2))| ^ (m / (m - 2))) ^ ((m - 2) / m),
        fun w ↦ ?_⟩
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg (mul_nonneg hm1_pos.le (Real.rpow_nonneg hC₀_pos.le _))
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)) (norm_nonneg w)) fun v ↦ ?_
      change |(m - 1) * ∫ x : E, ‖x‖ ^ (-b) * |u x| ^ (m - 2) * w x * v x| ≤ _
      rw [abs_mul, abs_of_pos hm1_pos]
      exact singularPowerDualDeriv_holder_bound hb0 hm2 hC₀_pos hC₀ hf_m hf_int w v)

@[simp]
theorem singularPowerDualDeriv_apply {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm2 : 2 < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (u w v : RealFracSobolev E s) :
    singularPowerDualDeriv hs hN hb0 hm2 hm_top u w v =
      (m - 1) * ∫ x : E, ‖x‖ ^ (-b) * |u x| ^ (m - 2) * w x * v x := by
  rfl

/-- Operator-norm continuity of `u ↦ singularPowerDualDeriv ... u` when `2 < m`. -/
theorem continuous_singularPowerDualDeriv {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm2 : 2 < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s)) :
    Continuous (singularPowerDualDeriv (E := E) hs hN hb0 hm2 hm_top) := by
  have hm0 : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := by linarith
  have hm2' : 0 < m - 2 := sub_pos.mpr hm2
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_integral_norm_neg_rpow_mul_abs_rpow_le (E := E)
    hs hN hb0 hm2.le hm_top
  set p : ℝ := m / (m - 2)
  have hp_pos : 0 < p := div_pos hm0 hm2'
  have hop_diff : ∀ u u₀ : RealFracSobolev E s,
      ‖singularPowerDualDeriv hs hN hb0 hm2 hm_top u -
          singularPowerDualDeriv hs hN hb0 hm2 hm_top u₀‖ ≤
        (m - 1) * C₀ ^ (2 / m) *
          (∫ x : E, ‖x‖ ^ (-b) * |(|u x| ^ (m - 2) - |u₀ x| ^ (m - 2))| ^ p) ^ ((m - 2) / m) := by
    intro u u₀
    have hf_m : AEStronglyMeasurable (fun x : E ↦ |u x| ^ (m - 2) - |u₀ x| ^ (m - 2)) volume :=
      (integrable_abs_rpow_m_sub_two hs hN hb0 hm2 hm_top u).1.sub
        (integrable_abs_rpow_m_sub_two hs hN hb0 hm2 hm_top u₀).1
    have hf_int : Integrable
        (fun x : E ↦ ‖x‖ ^ (-b) * |(|u x| ^ (m - 2) - |u₀ x| ^ (m - 2))| ^ p) volume := by
      refine (((hC₀ u).1.add (hC₀ u₀).1).const_mul (2 ^ p)).mono'
        ((measurable_norm.pow_const (-b)).aestronglyMeasurable.mul
          (hf_m.norm.aemeasurable.pow_const p).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have htri : |(|u x| ^ (m - 2) - |u₀ x| ^ (m - 2))| ^ p ≤
          2 ^ p * (|u x| ^ m + |u₀ x| ^ m) := by
        have h1 := (Real.rpow_le_rpow (abs_nonneg _)
          (abs_sub (|u x| ^ (m - 2)) (|u₀ x| ^ (m - 2))) hp_pos.le).trans
          (add_rpow_le_two_rpow_mul' (abs_nonneg _) (abs_nonneg _) hp_pos.le)
        simpa only [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), p, mul_div_cancel₀ _ hm2'.ne'] using h1
      exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq
        (by dsimp only [Pi.add_apply]; ring)
    have hcoeff_nn : 0 ≤ (m - 1) * C₀ ^ (2 / m) *
        (∫ x : E, ‖x‖ ^ (-b) * |(|u x| ^ (m - 2) - |u₀ x| ^ (m - 2))| ^ p) ^ ((m - 2) / m) :=
      mul_nonneg (mul_nonneg hm1_pos.le (Real.rpow_nonneg hC₀_pos.le _))
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
    refine ContinuousLinearMap.opNorm_le_bound _ hcoeff_nn fun w ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hcoeff_nn (norm_nonneg w)) fun v ↦ ?_
    have hsub_eq : ((singularPowerDualDeriv hs hN hb0 hm2 hm_top u -
          singularPowerDualDeriv hs hN hb0 hm2 hm_top u₀) w) v =
        (m - 1) * ∫ x : E, ‖x‖ ^ (-b) * (|u x| ^ (m - 2) - |u₀ x| ^ (m - 2)) * w x * v x := by
      rw [sub_apply, sub_apply, singularPowerDualDeriv_apply, singularPowerDualDeriv_apply,
        ← mul_sub, ← integral_sub (singularPowerDualDeriv_integrable hs hN hb0 hm2 hm_top u w v)
          (singularPowerDualDeriv_integrable hs hN hb0 hm2 hm_top u₀ w v)]
      congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    rw [Real.norm_eq_abs, hsub_eq, abs_mul, abs_of_pos hm1_pos]
    exact singularPowerDualDeriv_holder_bound hb0 hm2 hC₀_pos hC₀ hf_m hf_int w v
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hdiff_int : ∀ u : RealFracSobolev E s,
      Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |u x - u₀ x| ^ m) volume ∧
      ∫ x : E, ‖x‖ ^ (-b) * |u x - u₀ x| ^ m ≤ C₀ * ‖u - u₀‖ ^ m := fun u ↦ by
    have hae : (fun x : E ↦ ‖x‖ ^ (-b) * |u x - u₀ x| ^ m) =ᵐ[volume]
        fun x : E ↦ ‖x‖ ^ (-b) * |(u - u₀) x| ^ m := by
      filter_upwards [Lp.coeFn_sub u.toLp u₀.toLp] with x hx
      rw [coe_apply, toLp_sub, hx, Pi.sub_apply, coe_apply, coe_apply]
    exact ⟨(hC₀ (u - u₀)).1.congr hae.symm, by rw [integral_congr_ae hae]; exact (hC₀ (u - u₀)).2⟩
  by_cases hm3 : m ≤ 3
  · set K : ℝ := (m - 1) * C₀ ^ (2 / m) * C₀ ^ ((m - 2) / m)
    have hK_pos : 0 < K := by positivity
    refine ⟨(ε / (2 * K)) ^ (1 / (m - 2)), by positivity, fun {u} hu ↦ ?_⟩
    rw [dist_eq_norm] at hu ⊢
    have hmono : (∫ x : E, ‖x‖ ^ (-b) * |(|u x| ^ (m - 2) - |u₀ x| ^ (m - 2))| ^ p) ≤
        ∫ x : E, ‖x‖ ^ (-b) * |u x - u₀ x| ^ m := by
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) (hdiff_int u).1
        (.of_forall fun x ↦ ?_)
      have h1 : |(|u x| ^ (m - 2) - |u₀ x| ^ (m - 2))| ≤ |u x - u₀ x| ^ (m - 2) :=
        (Real.abs_rpow_sub_rpow_le (abs_nonneg _) (abs_nonneg _) hm2'.le (by linarith)).trans
          (Real.rpow_le_rpow (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) hm2'.le)
      have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 hp_pos.le
      rw [← Real.rpow_mul (abs_nonneg _), show (m - 2) * p = m by dsimp [p]; field_simp [hm2'.ne']]
        at h2
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hpow : (∫ x : E, ‖x‖ ^ (-b) * |(|u x| ^ (m - 2) - |u₀ x| ^ (m - 2))| ^ p) ^ ((m - 2) / m) ≤
        C₀ ^ ((m - 2) / m) * ‖u - u₀‖ ^ (m - 2) := by
      calc _ ≤ (C₀ * ‖u - u₀‖ ^ m) ^ ((m - 2) / m) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
              (hmono.trans (hdiff_int u).2) (by positivity)
        _ = C₀ ^ ((m - 2) / m) * ‖u - u₀‖ ^ (m - 2) := by
            rw [Real.mul_rpow hC₀_pos.le (by positivity), ← Real.rpow_mul (norm_nonneg _),
              mul_div_cancel₀ _ hm0.ne']
    have hnorm_lt : ‖u - u₀‖ ^ (m - 2) < ε / (2 * K) := by
      have h1 := Real.rpow_lt_rpow (norm_nonneg _) hu hm2'
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hm2'.ne', Real.rpow_one] at h1
    calc ‖singularPowerDualDeriv hs hN hb0 hm2 hm_top u -
            singularPowerDualDeriv hs hN hb0 hm2 hm_top u₀‖
        ≤ (m - 1) * C₀ ^ (2 / m) * (C₀ ^ ((m - 2) / m) * ‖u - u₀‖ ^ (m - 2)) :=
          (hop_diff u u₀).trans (mul_le_mul_of_nonneg_left hpow
            (mul_nonneg hm1_pos.le (Real.rpow_nonneg hC₀_pos.le _)))
      _ = K * ‖u - u₀‖ ^ (m - 2) := by dsimp [K]; ring
      _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hnorm_lt hK_pos
      _ = ε / 2 := by field_simp [hK_pos.ne']
      _ < ε := half_lt_self hε
  · push Not at hm3
    have hm3' : 0 < m - 3 := sub_pos.mpr hm3
    set q₁ : ℝ := (m - 2) / (m - 3)
    set q₂ : ℝ := m - 2
    have hq_conj : q₁.HolderConjugate q₂ := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hm3').mpr (by linarith), ?_⟩
      dsimp [q₁, q₂]; field_simp [hm2'.ne', hm3'.ne']; ring
    set B : ℝ := 2 * ‖u₀‖ + 1
    have hB_pos : 0 < B := by positivity
    set K : ℝ := (m - 1) * C₀ ^ (2 / m) * ((m - 2) * (2 * 2 ^ m * C₀) ^ ((m - 3) / m) *
        B ^ (m - 3) * C₀ ^ (1 / m))
    have hK_pos : 0 < K := by positivity
    refine ⟨min 1 (ε / (2 * K)), lt_min zero_lt_one (by positivity), fun {u} hu ↦ ?_⟩
    rw [dist_eq_norm] at hu ⊢
    have hu1 : ‖u - u₀‖ < 1 := hu.trans_le (min_le_left _ _)
    have hu2 : ‖u - u₀‖ < ε / (2 * K) := hu.trans_le (min_le_right _ _)
    have hpt_dom : ∀ x : E, ‖x‖ ^ (-b) * (|u x| + |u₀ x|) ^ m ≤
        2 ^ m * (‖x‖ ^ (-b) * |u x| ^ m + ‖x‖ ^ (-b) * |u₀ x| ^ m) := fun x ↦
      (mul_le_mul_of_nonneg_left
        (add_rpow_le_two_rpow_mul' (abs_nonneg (u x)) (abs_nonneg (u₀ x)) hm0.le)
        (by positivity)).trans_eq (by ring)
    have hsum_int : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * (|u x| + |u₀ x|) ^ m) volume := by
      refine (((hC₀ u).1.add (hC₀ u₀).1).const_mul (2 ^ m)).mono'
        ((measurable_norm.pow_const (-b)).aestronglyMeasurable.mul
          ((((Lp.aestronglyMeasurable u.toLp).norm.add
            (Lp.aestronglyMeasurable u₀.toLp).norm).aemeasurable.pow_const m).aestronglyMeasurable))
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt_dom x
    have hsum_le : (∫ x : E, ‖x‖ ^ (-b) * (|u x| + |u₀ x|) ^ m) ≤ 2 * 2 ^ m * C₀ * B ^ m := by
      have h1 : (∫ x : E, ‖x‖ ^ (-b) * (|u x| + |u₀ x|) ^ m) ≤
          2 ^ m * ((∫ x : E, ‖x‖ ^ (-b) * |u x| ^ m) + ∫ x : E, ‖x‖ ^ (-b) * |u₀ x| ^ m) := by
        rw [← integral_add (hC₀ u).1 (hC₀ u₀).1, ← integral_const_mul]
        exact integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
          (((hC₀ u).1.add (hC₀ u₀).1).const_mul (2 ^ m)) (.of_forall hpt_dom)
      have huB : ‖u‖ ≤ B := by
        have htri : ‖u‖ ≤ ‖u - u₀‖ + ‖u₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (u - u₀) u₀
        dsimp [B]; linarith [norm_nonneg u₀]
      have hu₀B : ‖u₀‖ ≤ B := by dsimp [B]; linarith [norm_nonneg u₀]
      calc _ ≤ 2 ^ m * (C₀ * B ^ m + C₀ * B ^ m) := h1.trans (mul_le_mul_of_nonneg_left
            (add_le_add ((hC₀ u).2.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg u) huB hm0.le) hC₀_pos.le))
              ((hC₀ u₀).2.trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (norm_nonneg u₀) hu₀B hm0.le) hC₀_pos.le))) (by positivity))
        _ = 2 * 2 ^ m * C₀ * B ^ m := by ring
    set f₁ : E → ℝ := fun x ↦ (|u x| + |u₀ x|) ^ ((m - 3) * p)
    set f₂ : E → ℝ := fun x ↦ |u x - u₀ x| ^ p
    have hf₁_pt : ∀ x : E, ‖x‖ ^ (-b) * |f₁ x| ^ q₁ = ‖x‖ ^ (-b) * (|u x| + |u₀ x|) ^ m :=
      fun x ↦ by
        dsimp only [f₁]
        rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by positivity)]
        congr 2; dsimp [p, q₁]; field_simp [hm2'.ne', hm3'.ne']
    have hf₂_pt : ∀ x : E, ‖x‖ ^ (-b) * |f₂ x| ^ q₂ = ‖x‖ ^ (-b) * |u x - u₀ x| ^ m := fun x ↦ by
      dsimp only [f₂]
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
      congr 2; dsimp [p, q₂]; field_simp [hm2'.ne']
    obtain ⟨hprod_int, hprod_le⟩ := weighted_holder_two hb0 hq_conj
      ((((Lp.aestronglyMeasurable u.toLp).norm.add
        (Lp.aestronglyMeasurable u₀.toLp).norm).aemeasurable.pow_const _).aestronglyMeasurable)
      ((((Lp.aestronglyMeasurable u.toLp).sub
        (Lp.aestronglyMeasurable u₀.toLp)).norm.aemeasurable.pow_const _).aestronglyMeasurable)
      (hsum_int.congr (.of_forall fun x ↦ (hf₁_pt x).symm))
      ((hdiff_int u).1.congr (.of_forall fun x ↦ (hf₂_pt x).symm))
    have hsup_le : (∫ x : E, ‖x‖ ^ (-b) * |(|u x| ^ (m - 2) - |u₀ x| ^ (m - 2))| ^ p) ≤
        (m - 2) ^ p * ((∫ x : E, ‖x‖ ^ (-b) * (|u x| + |u₀ x|) ^ m) ^ (1 / q₁) *
          (∫ x : E, ‖x‖ ^ (-b) * |u x - u₀ x| ^ m) ^ (1 / q₂)) := by
      have hmono : (∫ x : E, ‖x‖ ^ (-b) * |(|u x| ^ (m - 2) - |u₀ x| ^ (m - 2))| ^ p) ≤
          (m - 2) ^ p * ∫ x : E, ‖x‖ ^ (-b) * f₁ x * f₂ x := by
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) (hprod_int.const_mul _)
          (.of_forall fun x ↦ ?_)
        have hmvt : |(|u x| ^ (m - 2) - |u₀ x| ^ (m - 2))| ≤
            (m - 2) * (|u x| + |u₀ x|) ^ (m - 3) * |u x - u₀ x| := by
          have h1 := abs_rpow_sub_rpow_le_add_rpow'' (abs_nonneg (u x)) (abs_nonneg (u₀ x))
            (by linarith : 1 ≤ m - 2)
          rw [show m - 2 - 1 = m - 3 by ring] at h1
          exact h1.trans
            (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (by positivity))
        have h1 := Real.rpow_le_rpow (abs_nonneg _) hmvt hp_pos.le
        rw [Real.mul_rpow (by positivity) (abs_nonneg _),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)] at h1
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
      have hprod_le' : |∫ x : E, ‖x‖ ^ (-b) * f₁ x * f₂ x| ≤
          (∫ x : E, ‖x‖ ^ (-b) * |f₁ x| ^ q₁) ^ (1 / q₁) *
            (∫ x : E, ‖x‖ ^ (-b) * |f₂ x| ^ q₂) ^ (1 / q₂) := hprod_le
      rw [integral_congr_ae (.of_forall hf₁_pt), integral_congr_ae (.of_forall hf₂_pt)] at hprod_le'
      exact hmono.trans
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hprod_le') (by positivity))
    have hpow :
        (∫ x : E, ‖x‖ ^ (-b) * |(|u x| ^ (m - 2) - |u₀ x| ^ (m - 2))| ^ p) ^ ((m - 2) / m) ≤
        (m - 2) * (2 * 2 ^ m * C₀) ^ ((m - 3) / m) * B ^ (m - 3) * C₀ ^ (1 / m) * ‖u - u₀‖ := by
      have hr := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hsup_le
        (div_nonneg hm2'.le hm0.le)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity),
        show p * ((m - 2) / m) = 1 by dsimp [p]; field_simp [hm0.ne', hm2'.ne'], Real.rpow_one,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
        ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
        show 1 / q₁ * ((m - 2) / m) = (m - 3) / m by dsimp [q₁]; field_simp [hm0.ne', hm2'.ne'],
        show 1 / q₂ * ((m - 2) / m) = 1 / m by dsimp [q₂]; field_simp [hm0.ne', hm2'.ne']] at hr
      have h1 := (Real.rpow_le_rpow (z := (m - 3) / m) (integral_nonneg fun _ ↦ by positivity)
        hsum_le (div_nonneg hm3'.le hm0.le)).trans_eq (by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hB_pos.le,
            mul_div_cancel₀ _ hm0.ne'])
      have h2 := (Real.rpow_le_rpow (z := 1 / m) (integral_nonneg fun _ ↦ by positivity)
        (hdiff_int u).2 (one_div_nonneg.mpr hm0.le)).trans_eq (by
          rw [Real.mul_rpow hC₀_pos.le (by positivity), ← Real.rpow_mul (norm_nonneg _),
            mul_one_div_cancel hm0.ne', Real.rpow_one])
      exact (hr.trans (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
        hm2'.le)).trans_eq (by ring)
    calc ‖singularPowerDualDeriv hs hN hb0 hm2 hm_top u -
            singularPowerDualDeriv hs hN hb0 hm2 hm_top u₀‖
        ≤ (m - 1) * C₀ ^ (2 / m) * ((m - 2) * (2 * 2 ^ m * C₀) ^ ((m - 3) / m) * B ^ (m - 3) *
            C₀ ^ (1 / m) * ‖u - u₀‖) :=
          (hop_diff u u₀).trans (mul_le_mul_of_nonneg_left hpow
            (mul_nonneg hm1_pos.le (Real.rpow_nonneg hC₀_pos.le _)))
      _ = K * ‖u - u₀‖ := by dsimp [K]; ring
      _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hu2 hK_pos
      _ = ε / 2 := by field_simp [hK_pos.ne']
      _ < ε := half_lt_self hε

/-- Directional derivative of `τ ↦ singularPowerDual ... (u + τ • h) v` for `2 < m`. -/
private lemma hasDerivAt_singularPowerDual_line {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / Module.finrank ℝ E < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (hm2 : 2 < m) (u h v : RealFracSobolev E s) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ singularPowerDual hs hN hb0 hm1 hm_low hm_top (u + τ • h) v)
      (singularPowerDualDeriv hs hN hb0 hm2 hm_top (u + t • h) h v) t := by
  have hbd := (exists_integral_norm_neg_rpow_mul_abs_rpow_le (E := E) hs hN hb0 hm2.le
    hm_top).choose_spec.2
  set u₀ : RealFracSobolev E s := u + t • h
  rw [hasDerivAt_iff_tendsto_slope_zero, singularPowerDualDeriv_apply, ← integral_const_mul]
  let F : ℝ → E → ℝ := fun r x ↦
    ‖x‖ ^ (-b) * (r⁻¹ * (|u₀ x + r * h x| ^ (m - 2) * (u₀ x + r * h x) -
      |u₀ x| ^ (m - 2) * u₀ x) * v x)
  have hslope_eq : ∀ r : ℝ,
      r⁻¹ • (singularPowerDual hs hN hb0 hm1 hm_low hm_top (u + (t + r) • h) v -
        singularPowerDual hs hN hb0 hm1 hm_low hm_top u₀ v) = ∫ x : E, F r x := fun r ↦ by
    have hadd_eq : u + (t + r) • h = u₀ + r • h := by dsimp [u₀]; rw [add_smul, add_assoc]
    rw [hadd_eq, smul_eq_mul, singularPowerDual_apply, singularPowerDual_apply,
      ← integral_sub (singularPowerDual_integrable hs hN hb0 hm1 hm_low hm_top (u₀ + r • h) v)
        (singularPowerDual_integrable hs hN hb0 hm1 hm_low hm_top u₀ v),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add u₀.toLp (r • h).toLp, Lp.coeFn_smul r h.toLp] with x h1 h2
    dsimp only [F]
    rw [coe_apply, toLp_add, h1, Pi.add_apply, toLp_smul, h2, Pi.smul_apply, smul_eq_mul,
      ← coe_apply u₀, ← coe_apply h]
    ring
  rw [funext hslope_eq]
  let bound : E → ℝ := fun x ↦
    ‖x‖ ^ (-b) * ((m - 1) * 4 ^ m * (|u₀ x| ^ m + |h x| ^ m + |v x| ^ m))
  have hbound_int : Integrable bound volume :=
    ((((hbd u₀).1.add (hbd h).1).add (hbd v).1).const_mul ((m - 1) * 4 ^ m)).congr
      (.of_forall fun _ ↦ by dsimp only [bound, Pi.add_apply]; ring)
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · refine .of_forall fun r ↦ ?_
    have hlin : AEStronglyMeasurable (fun x : E ↦ u₀ x + r * h x) volume :=
      (Lp.aestronglyMeasurable u₀.toLp).add ((Lp.aestronglyMeasurable h.toLp).const_mul r)
    have hs1 : AEStronglyMeasurable
        (fun x : E ↦ |u₀ x + r * h x| ^ (m - 2) * (u₀ x + r * h x)) volume :=
      ((hlin.norm.aemeasurable.pow_const (m - 2)).mul hlin.aemeasurable).aestronglyMeasurable
    have hs0 : AEStronglyMeasurable (fun x : E ↦ |u₀ x| ^ (m - 2) * u₀ x) volume :=
      (((Lp.aestronglyMeasurable u₀.toLp).norm.aemeasurable.pow_const (m - 2)).mul
        (Lp.aestronglyMeasurable u₀.toLp).aemeasurable).aestronglyMeasurable
    exact (measurable_norm.pow_const (-b)).aestronglyMeasurable.mul
      (((hs1.sub hs0).const_mul r⁻¹).mul (Lp.aestronglyMeasurable v.toLp))
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
      self_mem_nhdsWithin] with r hr hr0
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
    refine .of_forall fun x ↦ ?_
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    exact mul_le_mul_of_nonneg_left
      (abs_slope_signedPower_mul_le hm2 hr.le hr0) (Real.rpow_nonneg (norm_nonneg x) _)
  · refine .of_forall fun x ↦ ?_
    have hlin_der : HasDerivAt (fun r : ℝ ↦ u₀ x + r * h x) (h x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h x)).const_add (u₀ x)
    have hcomp : HasDerivAt (fun r : ℝ ↦ |u₀ x + r * h x| ^ (m - 2) * (u₀ x + r * h x))
        (((m - 1) * |u₀ x| ^ (m - 2)) * h x) 0 := by
      have h1 := HasDerivAt.comp (0 : ℝ) (by simpa using hasDerivAt_signedPower' hm2 (u₀ x))
        hlin_der
      simpa only [Function.comp_def, zero_mul, add_zero] using h1
    have htend := ((hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mul_const (v x)).const_mul
      (‖x‖ ^ (-b))
    rw [← show ‖x‖ ^ (-b) * ((((m - 1) * |u₀ x| ^ (m - 2)) * h x) * v x) =
        (m - 1) * (‖x‖ ^ (-b) * |u₀ x| ^ (m - 2) * h x * v x) by ring]
    exact htend.congr fun _ ↦ by dsimp only [F]; simp [smul_eq_mul]

/-- **Fréchet differentiability of `singularPowerDual` for `2 < m`**: at every
`u : RealFracSobolev E s`, `singularPowerDual ...` has Fréchet derivative
`singularPowerDualDeriv ... u`. -/
theorem hasFDerivAt_singularPowerDual {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / Module.finrank ℝ E < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (hm2 : 2 < m) (u : RealFracSobolev E s) :
    HasFDerivAt (singularPowerDual hs hN hb0 hm1 hm_low hm_top)
      (singularPowerDualDeriv hs hN hb0 hm2 hm_top u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (continuous_singularPowerDualDeriv (E := E) hs hN hb0 hm2 hm_top).continuousAt ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : RealFracSobolev E s) hδ_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let ψ : ℝ → ℝ := fun τ ↦
    singularPowerDual hs hN hb0 hm1 hm_low hm_top (u + τ • h) v -
      τ * singularPowerDualDeriv hs hN hb0 hm2 hm_top u h v
  have hψ_deriv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt ψ (((singularPowerDualDeriv hs hN hb0 hm2 hm_top (u + τ • h) -
        singularPowerDualDeriv hs hN hb0 hm2 hm_top u) h) v) (Icc 0 1) τ := fun τ _ ↦ by
    have hc : HasDerivAt (fun t : ℝ ↦ t * singularPowerDualDeriv hs hN hb0 hm2 hm_top u h v)
        (singularPowerDualDeriv hs hN hb0 hm2 hm_top u h v) τ := by
      simpa using (hasDerivAt_id τ).mul_const (singularPowerDualDeriv hs hN hb0 hm2 hm_top u h v)
    exact ((hasDerivAt_singularPowerDual_line hs hN hb0 hm1 hm_low hm_top hm2 u h v τ).sub
      hc).hasDerivWithinAt
  have hψ_bd : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖((singularPowerDualDeriv hs hN hb0 hm2 hm_top (u + τ • h) -
        singularPowerDualDeriv hs hN hb0 hm2 hm_top u) h) v‖ ≤ ε * ‖h‖ * ‖v‖ := fun τ hτ ↦ by
    have hdist : dist (u + τ • h) u < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) hτ.2).trans_lt hh
    have hnd := hδ hdist
    rw [dist_eq_norm] at hnd
    exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm _ h).trans
        (mul_le_mul_of_nonneg_right hnd.le (norm_nonneg h))) (norm_nonneg v))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hψ_deriv hψ_bd
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simp only [ψ, one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero, abs_one, mul_one,
    Real.norm_eq_abs] at hmvt
  rw [sub_apply, sub_apply, Real.norm_eq_abs]
  exact (le_of_eq (congrArg abs (by ring))).trans hmvt

/-- **`C¹` regularity of `singularPowerDual` for `2 < m`** on `RealFracSobolev E s`. -/
theorem contDiff_singularPowerDual {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / Module.finrank ℝ E < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (hm2 : 2 < m) :
    ContDiff ℝ 1 (singularPowerDual (E := E) hs hN hb0 hm1 hm_low hm_top) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦
    (hasFDerivAt_singularPowerDual hs hN hb0 hm1 hm_low hm_top hm2 u).differentiableAt, ?_⟩
  have hfeq : fderiv ℝ (singularPowerDual (E := E) hs hN hb0 hm1 hm_low hm_top) =
      singularPowerDualDeriv hs hN hb0 hm2 hm_top := by
    ext u w v; rw [(hasFDerivAt_singularPowerDual hs hN hb0 hm1 hm_low hm_top hm2 u).fderiv]
  exact hfeq ▸ continuous_singularPowerDualDeriv hs hN hb0 hm2 hm_top

end SingularPowerDualC1

end TauCeti.RealFracSobolev
