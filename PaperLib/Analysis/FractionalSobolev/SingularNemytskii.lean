module

public import PaperLib.Analysis.FractionalSobolev.SingularConvergence

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.SpecialFunctions.Pow.Holder

/-!
# Singular Power Energy and Nemytskii Dual Operators

For a finite-dimensional real inner product space `E` of dimension `N = Module.finrank ℝ E`,
fractional order `0 < s` with `2 * s < N`, singular weight `0 < b`, and subcritical exponent
`max 1 (2 - 2 * b / N) < m < (2 * N - 2 * b) / (N - 2 * s)`, this module constructs the singular
weighted power energy functional `singularPowerEnergy`, its gradient operator `singularPowerDual`
into `(RealFracSobolev E s) →L[ℝ] ℝ`, and the Hölder/Lipschitz difference bound
`norm_singularPowerDual_sub_le` on bounded balls.

## Main declarations

* `TauCeti.RealFracSobolev.singularPowerEnergy`,
  `TauCeti.RealFracSobolev.singularPowerEnergy_def`,
  `TauCeti.RealFracSobolev.singularPowerEnergy_apply`,
  `TauCeti.RealFracSobolev.singularPowerEnergy_nonneg`,
  `TauCeti.RealFracSobolev.singularPowerEnergy_zero`,
  `TauCeti.RealFracSobolev.singularPowerEnergy_smul`,
  `TauCeti.RealFracSobolev.singularPowerEnergy_pos_of_ne_zero`:
  singular weighted power energy functional `m⁻¹ * ∫ ‖x‖ ^ (-b) * |u x| ^ m` and basic API.
* `TauCeti.RealFracSobolev.singularPowerDual`,
  `TauCeti.RealFracSobolev.singularPowerDual_integrable`,
  `TauCeti.RealFracSobolev.singularPowerDual_apply`,
  `TauCeti.RealFracSobolev.singularPowerDual_smul`,
  `TauCeti.RealFracSobolev.singularPowerDual_self`,
  `TauCeti.RealFracSobolev.norm_singularPowerDual_sub_le`:
  singular power Nemytskii dual operator `v ↦ ∫ ‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x * v x` and
  Hölder/Lipschitz difference estimates on `H^s(E)`.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### 1. Signed Power Calculus and Superposition Inequalities -/

section SignedPowerHelpers

private lemma add_rpow_le_two_rpow_mul {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) :
    (x + y) ^ s ≤ (2 : ℝ) ^ s * (x ^ s + y ^ s) := by
  have h := ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow
    (ENNReal.ofReal x) (ENNReal.ofReal y) hs
  rw [← ENNReal.ofReal_add hx hy, ENNReal.ofReal_rpow_of_nonneg (add_nonneg hx hy) hs,
    ENNReal.ofReal_rpow_of_nonneg hx hs, ENNReal.ofReal_rpow_of_nonneg hy hs,
    ← ENNReal.ofReal_add (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs,
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

private lemma abs_signedPower {m t : ℝ} (hm1 : 1 < m) :
    |(|t| ^ (m - 2) * t)| = |t| ^ (m - 1) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow (sub_pos.mpr hm1).ne']
  · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
      ← Real.rpow_add_one (abs_pos.mpr ht).ne']
    congr 1; ring

private lemma signedPower_neg (m t : ℝ) :
    |(-t)| ^ (m - 2) * (-t) = -(|t| ^ (m - 2) * t) := by
  rw [abs_neg, mul_neg]

private lemma signedPower_mul_self {m t : ℝ} (hm1 : 1 < m) :
    |t| ^ (m - 2) * t * t = |t| ^ m := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow (zero_lt_one.trans hm1).ne']
  · rw [mul_assoc, ← sq, ← sq_abs, ← Real.rpow_natCast |t| 2,
      ← Real.rpow_add (abs_pos.mpr ht)]
    congr 1; push_cast; ring

private lemma continuous_signedPower {m : ℝ} (hm1 : 1 < m) :
    Continuous fun t : ℝ ↦ |t| ^ (m - 2) * t := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · refine continuousAt_iff.mpr fun ε hε ↦ ?_
    have hm1' : 0 < m - 1 := sub_pos.mpr hm1
    refine ⟨ε ^ (1 / (m - 1)), Real.rpow_pos_of_pos hε _, fun y hy ↦ ?_⟩
    rw [Real.dist_eq, mul_zero, sub_zero, abs_signedPower hm1]
    rw [Real.dist_eq, sub_zero] at hy
    calc |y| ^ (m - 1) < (ε ^ (1 / (m - 1))) ^ (m - 1) :=
          Real.rpow_lt_rpow (abs_nonneg y) hy hm1'
      _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hm1'.ne', Real.rpow_one]
  · exact ((continuousAt_id.abs.rpow_const (Or.inl (abs_ne_zero.mpr ht))).mul continuousAt_id)

private lemma hasDerivAt_inv_mul_abs_rpow {m : ℝ} (hm1 : 1 < m) (t : ℝ) :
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

private lemma hasDerivAt_signedPower {m : ℝ} (hm2 : 2 < m) (t : ℝ) :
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
    rw [Real.norm_eq_abs, abs_signedPower hm1, Real.norm_eq_abs]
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

private lemma rpow_add_rpow_le_two_rpow_mul_add_rpow {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    x ^ p + y ^ p ≤ 2 ^ (1 - p) * (x + y) ^ p := by
  let w : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let z : Fin 2 → ℝ := ![x ^ p, y ^ p]
  have hw0 : ∀ i ∈ Finset.univ, 0 ≤ w i := fun _ _ ↦ by norm_num
  have hw1 : ∑ i ∈ Finset.univ, w i = 1 := by simp [w]
  have hz0 : ∀ i ∈ Finset.univ, 0 ≤ z i := fun i _ ↦ by
    fin_cases i <;> exact Real.rpow_nonneg (by assumption) p
  have hm := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w z hw0 hw1 hz0
    ((one_le_div hp0).mpr hp1)
  simp only [Fin.sum_univ_two, w, z, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy, mul_one_div_cancel hp0.ne', Real.rpow_one] at hm
  have hpow := Real.rpow_le_rpow (by positivity) hm hp0.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
  have h12 : (1 / 2 * x ^ p + 1 / 2 * y ^ p) = (x ^ p + y ^ p) / 2 := by ring
  have h12' : (1 / 2 * x + 1 / 2 * y) = (x + y) / 2 := by ring
  rw [h12, h12', Real.div_rpow (add_nonneg hx hy) zero_le_two] at hpow
  have hmul := mul_le_mul_of_nonneg_right hpow zero_le_two
  rw [div_mul_cancel₀ _ two_ne_zero] at hmul
  calc x ^ p + y ^ p ≤ (x + y) ^ p / 2 ^ p * 2 := hmul
    _ = 2 ^ (1 : ℝ) * 2 ^ (-p) * (x + y) ^ p := by
        rw [Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]; ring
    _ = 2 ^ (1 - p) * (x + y) ^ p := by
        rw [← Real.rpow_add zero_lt_two, sub_eq_add_neg]

private lemma abs_signedPower_sub_le_of_le_two {m : ℝ} (hm1 : 1 < m) (hm2 : m ≤ 2) (a c : ℝ) :
    |(|a| ^ (m - 2) * a - |c| ^ (m - 2) * c)| ≤ 2 ^ (2 - m) * |a - c| ^ (m - 1) := by
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm1
  have hm1_le1 : m - 1 ≤ 1 := by linarith
  have h1_le : (1 : ℝ) ≤ 2 ^ (2 - m) := Real.one_le_rpow one_le_two (sub_nonneg.mpr hm2)
  have hpos_eq : ∀ x : ℝ, 0 ≤ x → |x| ^ (m - 2) * x = x ^ (m - 1) := fun x hx ↦ by
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp [Real.zero_rpow hm1_pos.ne']
    · rw [abs_of_pos hx_pos, ← Real.rpow_add_one hx_pos.ne']; congr 1; ring
  have hneg_eq : ∀ x : ℝ, x ≤ 0 → |x| ^ (m - 2) * x = -((-x) ^ (m - 1)) := fun x hx ↦ by
    rw [← neg_neg (|x| ^ (m - 2) * x), ← signedPower_neg, hpos_eq (-x) (neg_nonneg.mpr hx)]
  rcases le_total 0 a with ha0 | ha0 <;> rcases le_total 0 c with hc0 | hc0
  · rw [hpos_eq a ha0, hpos_eq c hc0]
    exact (Real.abs_rpow_sub_rpow_le ha0 hc0 hm1_pos.le hm1_le1).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) h1_le)
  · have hsum_nn : 0 ≤ a ^ (m - 1) + (-c) ^ (m - 1) :=
      add_nonneg (Real.rpow_nonneg ha0 _) (Real.rpow_nonneg (neg_nonneg.mpr hc0) _)
    rw [hpos_eq a ha0, hneg_eq c hc0, sub_neg_eq_add, abs_of_nonneg hsum_nn,
      show |a - c| = a + (-c) by rw [abs_of_nonneg (by linarith)]; ring,
      show 2 - m = 1 - (m - 1) by ring]
    exact rpow_add_rpow_le_two_rpow_mul_add_rpow ha0 (neg_nonneg.mpr hc0) hm1_pos hm1_le1
  · have hsum_nn : 0 ≤ c ^ (m - 1) + (-a) ^ (m - 1) :=
      add_nonneg (Real.rpow_nonneg hc0 _) (Real.rpow_nonneg (neg_nonneg.mpr ha0) _)
    rw [abs_sub_comm (|a| ^ (m - 2) * a), abs_sub_comm a c,
      hpos_eq c hc0, hneg_eq a ha0, sub_neg_eq_add, abs_of_nonneg hsum_nn,
      show |c - a| = c + (-a) by rw [abs_of_nonneg (by linarith)]; ring,
      show 2 - m = 1 - (m - 1) by ring]
    exact rpow_add_rpow_le_two_rpow_mul_add_rpow hc0 (neg_nonneg.mpr ha0) hm1_pos hm1_le1
  · rw [hneg_eq a ha0, hneg_eq c hc0,
      show -((-a) ^ (m - 1)) - -((-c) ^ (m - 1)) = (-c) ^ (m - 1) - (-a) ^ (m - 1) by ring,
      show |a - c| = |(-c) - (-a)| by congr 1; ring]
    exact (Real.abs_rpow_sub_rpow_le (neg_nonneg.mpr hc0) (neg_nonneg.mpr ha0)
      hm1_pos.le hm1_le1).trans (le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) h1_le)

private lemma abs_signedPower_sub_le_of_two_lt {m : ℝ} (hm2 : 2 < m) (a c : ℝ) :
    |(|a| ^ (m - 2) * a - |c| ^ (m - 2) * c)| ≤ (m - 1) * (|a| + |c|) ^ (m - 2) * |a - c| := by
  have hm1_nn : 0 ≤ m - 1 := by linarith
  have hm2_nn : 0 ≤ m - 2 := by linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ |t| ^ (m - 2) * t) (f' := fun t : ℝ ↦ (m - 1) * |t| ^ (m - 2))
    (s := Icc (min a c) (max a c)) (C := (m - 1) * (|a| + |c|) ^ (m - 2))
    (fun t _ ↦ (hasDerivAt_signedPower hm2 t).hasDerivWithinAt)
    (fun t ht ↦ by
      have ht_le : |t| ≤ |a| + |c| := abs_le.mpr ⟨by
          rcases le_total a c with h | h
          · rw [min_eq_left h] at ht; linarith [ht.1, neg_abs_le a, abs_nonneg c]
          · rw [min_eq_right h] at ht; linarith [ht.1, neg_abs_le c, abs_nonneg a],
        ht.2.trans (max_le ((le_abs_self a).trans (le_add_of_nonneg_right (abs_nonneg c)))
          ((le_abs_self c).trans (le_add_of_nonneg_left (abs_nonneg a))))⟩
      rw [Real.norm_of_nonneg (mul_nonneg hm1_nn (Real.rpow_nonneg (abs_nonneg t) _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg t) ht_le hm2_nn) hm1_nn)
    (convex_Icc _ _) ⟨min_le_left a c, le_max_left a c⟩ ⟨min_le_right a c, le_max_right a c⟩
  simp only [Real.norm_eq_abs] at hmvt
  rw [abs_sub_comm c a, abs_sub_comm (|c| ^ (m - 2) * c) (|a| ^ (m - 2) * a)] at hmvt
  exact hmvt

private lemma abs_rpow_sub_rpow_le_add_rpow' {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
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

private lemma abs_sub_deriv_mul_le_of_interval {F f : ℝ → ℝ} (hf_cont : Continuous f)
    (hderiv : ∀ t, HasDerivAt F (f t) t) (a k C : ℝ)
    (hbd : ∀ θ ∈ Ioc (0 : ℝ) 1, |(f (a + θ * k) - f a) * k| ≤ C) :
    |F (a + k) - F a - f a * k| ≤ C := by
  have hint : IntervalIntegrable (fun θ : ℝ ↦ f (a + θ * k) * k) volume 0 1 :=
    ((hf_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
      continuous_const).intervalIntegrable 0 1
  have hcomp : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ F (a + t * k)) (f (a + θ * k) * k) θ := fun θ _ ↦
    HasDerivAt.comp (h := fun t : ℝ ↦ a + t * k) θ (hderiv (a + θ * k))
      (by simpa using ((hasDerivAt_id θ).mul_const k).const_add a)
  have h01 := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint
  simp only [zero_mul, add_zero, one_mul] at h01
  have hftc : F (a + k) - F a - f a * k = ∫ θ in (0 : ℝ)..1, (f (a + θ * k) - f a) * k := by
    have hconst : f a * k = ∫ _ in (0 : ℝ)..1, f a * k := by
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
    rw [← h01, hconst, ← intervalIntegral.integral_sub hint intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [hftc]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun θ : ℝ ↦ (f (a + θ * k) - f a) * k) (C := C) fun θ hθ ↦ by
      rw [uIoc_of_le zero_le_one] at hθ
      simpa [Real.norm_eq_abs] using hbd θ hθ
  simpa [Real.norm_eq_abs] using hle

private lemma abs_inv_mul_abs_rpow_sub_le_of_le_two {m : ℝ} (hm1 : 1 < m) (hm2 : m ≤ 2)
    (a k : ℝ) :
    |m⁻¹ * |a + k| ^ m - m⁻¹ * |a| ^ m - (|a| ^ (m - 2) * a) * k| ≤ 2 ^ (2 - m) * |k| ^ m := by
  refine abs_sub_deriv_mul_le_of_interval (continuous_signedPower hm1)
    (hasDerivAt_inv_mul_abs_rpow hm1) a k (2 ^ (2 - m) * |k| ^ m) fun θ hθ ↦ ?_
  rw [abs_mul]
  have hθ_nn : 0 ≤ θ := hθ.1.le
  have h1 := abs_signedPower_sub_le_of_le_two hm1 hm2 (a + θ * k) a
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hθ_nn] at h1
  have hθk : (θ * |k|) ^ (m - 1) ≤ |k| ^ (m - 1) :=
    Real.rpow_le_rpow (mul_nonneg hθ_nn (abs_nonneg k)) (mul_le_of_le_one_left (abs_nonneg k) hθ.2)
      (sub_pos.mpr hm1).le
  calc |(|a + θ * k| ^ (m - 2) * (a + θ * k) - |a| ^ (m - 2) * a)| * |k|
      ≤ (2 ^ (2 - m) * |k| ^ (m - 1)) * |k| := by
        gcongr; exact h1.trans (mul_le_mul_of_nonneg_left hθk (by positivity))
    _ = 2 ^ (2 - m) * |k| ^ m := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [Real.zero_rpow (zero_lt_one.trans hm1).ne']
        · rw [mul_assoc, ← Real.rpow_add_one (abs_pos.mpr hk0).ne']; congr 2; ring

private lemma abs_inv_mul_abs_rpow_sub_le_of_two_lt {m : ℝ} (hm2 : 2 < m) (a k : ℝ) :
    |m⁻¹ * |a + k| ^ m - m⁻¹ * |a| ^ m - (|a| ^ (m - 2) * a) * k| ≤
      (m - 1) * (2 * |a| + |k|) ^ (m - 2) * |k| ^ 2 := by
  have hm1 : 1 < m := one_lt_two.trans hm2
  refine abs_sub_deriv_mul_le_of_interval (continuous_signedPower hm1)
    (hasDerivAt_inv_mul_abs_rpow hm1) a k _ fun θ hθ ↦ ?_
  rw [abs_mul]
  have hθ_nn : 0 ≤ θ := hθ.1.le
  have hθk_nn : 0 ≤ θ * |k| := mul_nonneg hθ_nn (abs_nonneg k)
  have h1 := abs_signedPower_sub_le_of_two_lt hm2 (a + θ * k) a
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hθ_nn] at h1
  have hθk : |θ * k| ≤ |k| := by
    rw [abs_mul, abs_of_nonneg hθ_nn]; exact mul_le_of_le_one_left (abs_nonneg k) hθ.2
  have hpow : (|a + θ * k| + |a|) ^ (m - 2) ≤ (2 * |a| + |k|) ^ (m - 2) :=
    Real.rpow_le_rpow (by positivity) (by linarith [abs_add_le a (θ * k)]) (sub_pos.mpr hm2).le
  have hm1_nn : 0 ≤ m - 1 := by linarith
  have hθk' : θ * |k| ≤ |k| := mul_le_of_le_one_left (abs_nonneg k) hθ.2
  calc |(|a + θ * k| ^ (m - 2) * (a + θ * k) - |a| ^ (m - 2) * a)| * |k|
      ≤ ((m - 1) * (|a + θ * k| + |a|) ^ (m - 2) * (θ * |k|)) * |k| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg k)
    _ ≤ ((m - 1) * (2 * |a| + |k|) ^ (m - 2) * |k|) * |k| := by gcongr
    _ = (m - 1) * (2 * |a| + |k|) ^ (m - 2) * |k| ^ 2 := by ring

private lemma abs_signedPower_sub_deriv_le_of_le_three {m : ℝ} (hm2 : 2 < m) (hm3 : m ≤ 3)
    (a k : ℝ) :
    |(|a + k| ^ (m - 2) * (a + k) - |a| ^ (m - 2) * a - (m - 1) * |a| ^ (m - 2) * k)| ≤
      (m - 1) * |k| ^ (m - 1) := by
  have hm1_nn : 0 ≤ m - 1 := by linarith
  have hcont : Continuous fun t : ℝ ↦ (m - 1) * |t| ^ (m - 2) :=
    continuous_const.mul (continuous_abs.rpow_const (fun _ ↦ Or.inr (sub_pos.mpr hm2).le))
  rw [show (m - 1) * |a| ^ (m - 2) * k = ((m - 1) * |a| ^ (m - 2)) * k from rfl]
  refine abs_sub_deriv_mul_le_of_interval hcont (hasDerivAt_signedPower hm2) a k _ fun θ hθ ↦ ?_
  rw [abs_mul, ← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < m - 1)]
  have h1 := Real.abs_rpow_sub_rpow_le (abs_nonneg (a + θ * k)) (abs_nonneg a)
    (sub_pos.mpr hm2).le (by linarith : m - 2 ≤ 1)
  have h2 : |(|a + θ * k| - |a|)| ≤ |k| := by
    calc |(|a + θ * k| - |a|)| ≤ |(a + θ * k) - a| := abs_abs_sub_abs_le_abs_sub _ _
      _ = θ * |k| := by rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hθ.1.le]
      _ ≤ |k| := mul_le_of_le_one_left (abs_nonneg k) hθ.2
  have hhol := h1.trans (Real.rpow_le_rpow (abs_nonneg _) h2 (sub_pos.mpr hm2).le)
  calc (m - 1) * |(|a + θ * k| ^ (m - 2) - |a| ^ (m - 2))| * |k|
      ≤ (m - 1) * |k| ^ (m - 2) * |k| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhol hm1_nn) (abs_nonneg k)
    _ = (m - 1) * |k| ^ (m - 1) := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [Real.zero_rpow (by linarith : m - 1 ≠ 0)]
        · rw [mul_assoc, ← Real.rpow_add_one (abs_pos.mpr hk0).ne']; congr 2; ring

private lemma abs_signedPower_sub_deriv_le_of_three_lt {m : ℝ} (hm3 : 3 < m) (a k : ℝ) :
    |(|a + k| ^ (m - 2) * (a + k) - |a| ^ (m - 2) * a - (m - 1) * |a| ^ (m - 2) * k)| ≤
      (m - 1) * (m - 2) * (2 * |a| + |k|) ^ (m - 3) * |k| ^ 2 := by
  have hm2 : 2 < m := by linarith
  have hcont : Continuous fun t : ℝ ↦ (m - 1) * |t| ^ (m - 2) :=
    continuous_const.mul (continuous_abs.rpow_const (fun _ ↦ Or.inr (sub_pos.mpr hm2).le))
  refine abs_sub_deriv_mul_le_of_interval hcont (hasDerivAt_signedPower hm2) a k _ fun θ hθ ↦ ?_
  rw [abs_mul, ← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < m - 1)]
  have hmvt := abs_rpow_sub_rpow_le_add_rpow' (abs_nonneg (a + θ * k)) (abs_nonneg a)
    (by linarith : 1 ≤ m - 2)
  have hθk : |θ * k| ≤ |k| := by
    rw [abs_mul, abs_of_nonneg hθ.1.le]; exact mul_le_of_le_one_left (abs_nonneg k) hθ.2
  have hdiff : |(|a + θ * k| - |a|)| ≤ |k| :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (by rw [add_sub_cancel_left]; exact hθk)
  have hpow : (|a + θ * k| + |a|) ^ (m - 2 - 1) ≤ (2 * |a| + |k|) ^ (m - 3) := by
    rw [show m - 2 - 1 = m - 3 by ring]
    exact Real.rpow_le_rpow (by positivity) (by linarith [abs_add_le a (θ * k)]) (by linarith)
  have hm1_nn : 0 ≤ m - 1 := by linarith
  have hm2_nn : 0 ≤ m - 2 := by linarith
  calc (m - 1) * |(|a + θ * k| ^ (m - 2) - |a| ^ (m - 2))| * |k|
      ≤ (m - 1) * ((m - 2) * (|a + θ * k| + |a|) ^ (m - 2 - 1) * |(|a + θ * k| - |a|)|) *
          |k| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmvt hm1_nn) (abs_nonneg k)
    _ ≤ (m - 1) * ((m - 2) * (2 * |a| + |k|) ^ (m - 3) * |k|) * |k| := by gcongr
    _ = (m - 1) * (m - 2) * (2 * |a| + |k|) ^ (m - 3) * |k| ^ 2 := by ring

end SignedPowerHelpers

/-! ### 2. General Weighted `L^p` Bounds and Weak-to-Zero Convergence (`0 < p`) -/

section SingularWeightedGeneral

private lemma rpow_neg_div_add {E : Type*} [NormedAddCommGroup E] {b p q : ℝ} (hb0 : 0 < b)
    (hpq : p.HolderConjugate q) (x : E) :
    ‖x‖ ^ (-b / p) * ‖x‖ ^ (-b / q) = ‖x‖ ^ (-b) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h1 : -b / p ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb0.ne') hpq.pos.ne'
    have h2 : -b / q ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb0.ne') hpq.symm.pos.ne'
    simp [Real.zero_rpow h1, Real.zero_rpow h2, Real.zero_rpow (neg_ne_zero.mpr hb0.ne')]
  · rw [← Real.rpow_add (norm_pos_iff.mpr hx)]
    congr 1
    have hinv := hpq.inv_add_inv_eq_one
    calc -b / p + -b / q = -b * (p⁻¹ + q⁻¹) := by ring
      _ = -b * 1 := by rw [hinv]
      _ = -b := mul_one _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Singular power integral bound and integrability for all `p > 0` in
`(2 - 2 * b / N, (2 * N - 2 * b) / (N - 2 * s))`. -/
private lemma exists_integral_norm_neg_rpow_mul_abs_rpow_le_of_pos {s b p : ℝ}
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
    rw [sub_mul, div_mul_cancel₀ _ hN_pos.ne'] at h2
    linarith
  have hm_high : 1 < critExp E s * N / (N * p + critExp E s * b) := by
    have hcrit_pos : 0 < critExp E s := critExp_pos hs hN
    rw [one_lt_div (by positivity)]
    have h1 : p * (N - 2 * s) < 2 * N - 2 * b := (lt_div_iff₀ hsub_pos).mp hp_top
    rw [critExp_def]
    dsimp [N] at *
    field_simp [hsub_pos.ne']
    nlinarith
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
    have hnn : ∀ x : E, 0 ≤ |u x| ^ p * ‖x‖ ^ (-b) := fun x ↦ by positivity
    have hint' : Integrable (fun x : E ↦ |u x| ^ p * ‖x‖ ^ (-b)) volume :=
      memLp_one_iff_integrable.mp hmem1
    rw [eLpNorm_one_eq_lintegral_eNorm hint'.aestronglyMeasurable,
      show (fun x : E ↦ ‖|u x| ^ p * ‖x‖ ^ (-b)‖ₑ) =
        fun x : E ↦ ENNReal.ofReal (|u x| ^ p * ‖x‖ ^ (-b)) from
        funext fun x ↦ Real.eNorm_eq_ofReal (hnn x),
      ← ofReal_integral_eq_lintegral_ofReal hint' (.of_forall hnn),
      ENNReal.toReal_ofReal (integral_nonneg hnn)]
    exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
  exact heq.trans_le hbd

/-- Weighted `L^q` membership of `x ↦ ‖x‖ ^ (-b / q) * f x` from integrability of
`‖x‖ ^ (-b) * |f x| ^ q`. -/
private lemma memLp_norm_neg_div_mul {b q : ℝ} (hq : 0 < q) {f : E → ℝ}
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

private lemma weighted_holder_integrable_and_le {b p q : ℝ} (hb0 : 0 < b)
    (hpq : p.HolderConjugate q) {f g : E → ℝ}
    (hf_m : AEStronglyMeasurable f volume) (hg_m : AEStronglyMeasurable g volume)
    (hf_int : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |f x| ^ p) volume)
    (hg_int : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |g x| ^ q) volume) :
    Integrable (fun x : E ↦ ‖x‖ ^ (-b) * f x * g x) volume ∧
      |∫ x : E, ‖x‖ ^ (-b) * f x * g x| ≤
        (∫ x : E, ‖x‖ ^ (-b) * |f x| ^ p) ^ (1 / p) *
          (∫ x : E, ‖x‖ ^ (-b) * |g x| ^ q) ^ (1 / q) := by
  have hmem_f := memLp_norm_neg_div_mul hpq.pos hf_m hf_int
  have hmem_g := memLp_norm_neg_div_mul hpq.symm.pos hg_m hg_int
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos hpq.pos, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.pos.le) (inv_nonneg.mpr hpq.symm.pos.le),
      hpq.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]
  have heq : ∀ x : E, (‖x‖ ^ (-b / p) * f x) * (‖x‖ ^ (-b / q) * g x) =
      ‖x‖ ^ (-b) * f x * g x := fun x ↦ by
    calc (‖x‖ ^ (-b / p) * f x) * (‖x‖ ^ (-b / q) * g x)
        = (‖x‖ ^ (-b / p) * ‖x‖ ^ (-b / q)) * f x * g x := by ring
      _ = ‖x‖ ^ (-b) * f x * g x := by rw [rpow_neg_div_add hb0 hpq x]
  have hint : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * f x * g x) volume := by
    rw [← funext heq]
    exact memLp_one_iff_integrable.mp (hmem_f.fun_mul hmem_g)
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

/-- Weak convergence `u n ⇀ u₀` implies `∫ x, ‖x‖ ^ (-b) * |u n x - u₀ x| ^ p → 0` for all
`p > 0` in `(2 - 2 * b / N, (2 * N - 2 * b) / (N - 2 * s))`. -/
private lemma tendsto_integral_norm_neg_rpow_mul_abs_rpow_sub_zero_of_weak {s b p : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hp0 : 0 < p)
    (hp_low : 2 - 2 * b / Module.finrank ℝ E < p)
    (hp_top : p < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    {u : ℕ → RealFracSobolev E s} {u₀ : RealFracSobolev E s}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀))) :
    Tendsto (fun n ↦ ∫ x : E, ‖x‖ ^ (-b) * |u n x - u₀ x| ^ p) atTop (𝓝 0) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := by linarith
  have hsub_pos : 0 < N - 2 * s := sub_pos.mpr hN
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hN_pos)
  have hb_lt_N : b < N := by
    have h1 : (2 * N - 2 * b) / N < (2 * N - 2 * b) / (N - 2 * s) := by
      simpa [show 2 - 2 * b / N = (2 * N - 2 * b) / N by field_simp [hN_pos.ne']] using
        hp_low.trans hp_top
    rw [div_lt_div_iff₀ hN_pos hsub_pos] at h1
    nlinarith
  have hNb_pos : 0 < N - b := sub_pos.mpr hb_lt_N
  set w : ℕ → RealFracSobolev E s := fun n ↦ u n - u₀
  have hw_weak : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (w n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) 0)) := by
    have heq : (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (w n)) =
        fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n) -
          toWeakSpace ℝ (RealFracSobolev E s) u₀ := by
      funext n; simp [w, map_sub]
    rw [heq, map_zero]
    exact tendsto_sub_nhds_zero_iff.mpr hweak
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hw_weak.isBounded_range_of_toWeakSpace
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hw_norm : ∀ n, ‖w n‖ ≤ M := fun n ↦ (hM₀ (w n) (mem_range_self n)).trans (le_max_left _ _)
  have hq_low_lt_crit : max 2 (p * N / (N - b)) < critExp E s := by
    refine max_lt (two_lt_critExp hs hN) ?_
    rw [critExp_def, div_lt_div_iff₀ hNb_pos hsub_pos]
    have h1 := (lt_div_iff₀ hsub_pos).mp hp_top
    dsimp [N] at *; nlinarith
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_between hq_low_lt_crit
  have hq_ge2 : 2 ≤ q := (le_max_left 2 _).trans hq_gt.le
  have hq_gt_low : p * N / (N - b) < q := (le_max_right _ _).trans_lt hq_gt
  have hq_gt_p : p < q := by
    have h1 : 1 < N / (N - b) := (one_lt_div hNb_pos).mpr (by linarith)
    have h2 : p < p * (N / (N - b)) := by nlinarith
    linarith [mul_div_assoc p N (N - b)]
  set r : ℝ := q / p
  have hr_gt1 : 1 < r := (one_lt_div hp0).mpr hq_gt_p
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
    have hq_tend := tendsto_setIntegral_abs_sub_rpow_zero_of_weak hs hN hq_ge2 hq_lt R hw_weak
    have hq_tend' : Tendsto (fun n ↦ ∫ x in ball (0 : E) R, |(w n).toLp x| ^ q) atTop (𝓝 0) := by
      refine hq_tend.congr fun n ↦ setIntegral_congr_ae isOpen_ball.measurableSet ?_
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
        have hq_int := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
          ENNReal.ofReal_ne_top
        refine hq_int.congr (.of_forall fun x ↦ ?_); dsimp only
        rw [ENNReal.toReal_ofReal hr_conj.symm.pos.le, ENNReal.toReal_ofReal (by linarith),
          Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
          ← Real.rpow_mul (abs_nonneg _), coe_apply]
        congr 2; dsimp [r]; field_simp [hp0.ne']
      have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg hr_conj
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hw_ball hw_mem_q
      refine hhol.trans_eq ?_
      congr 1
      · congr 1
        refine setIntegral_congr_ae isOpen_ball.measurableSet (.of_forall fun x _ ↦ ?_)
        rw [← Real.rpow_mul (norm_nonneg x), neg_mul]
      · congr 1
        refine setIntegral_congr_ae isOpen_ball.measurableSet (.of_forall fun x _ ↦ ?_)
        rw [coe_apply, ← Real.rpow_mul (abs_nonneg _)]
        congr 2; dsimp [r]; field_simp [hp0.ne']
    have hrhs_ball : Tendsto
        (fun n ↦ B_ball * (∫ x in ball (0 : E) R, |(w n).toLp x| ^ q) ^ (1 / r)) atTop (𝓝 0) := by
      have h1r : 0 < 1 / r := one_div_pos.mpr hr_conj.symm.pos
      have hp0' := (Real.continuous_rpow_const h1r.le).continuousAt.tendsto.comp hq_tend'
      simpa only [Function.comp_def, Real.zero_rpow h1r.ne', mul_zero] using hp0'.const_mul B_ball
    exact squeeze_zero
      (fun _ ↦ setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ by positivity)
      hle_ball hrhs_ball
  have hcompl_small : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ,
      ∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-b) * |(w n) x| ^ p < ε / 2 := by
    intro ε hε
    rcases le_or_gt 2 p with hp2 | hp_lt2
    · have hp_le_crit : p ≤ critExp E s := hp_top.le.trans (by
        rw [critExp_def]; exact div_le_div_of_nonneg_right (by linarith) hsub_pos.le)
      obtain ⟨C_p, hC_p_pos, hC_p⟩ := exists_eLpNorm_le_mul_norm (E := E) hs hN hp2 hp_le_crit
      set K_tail : ℝ := (C_p * M) ^ p
      set R : ℝ := max 1 ((2 * (K_tail + 1) / ε) ^ (1 / b) + 1)
      have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
      refine ⟨R, hR_pos, fun n ↦ ?_⟩
      have hmem_p := memLp_of_le_critExp hs hN hp2 hp_le_crit (w n)
      have hint_p : Integrable (fun x : E ↦ |(w n) x| ^ p) volume := by
        simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs, coe_apply] using
          hmem_p.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      have hle_p : ∫ x : E, |(w n) x| ^ p ≤ K_tail := by
        have hv_le : ENNReal.ofReal C_p * ENNReal.ofReal ‖w n‖ ≤ ENNReal.ofReal (C_p * M) := by
          rw [← ENNReal.ofReal_mul hC_p_pos.le]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hw_norm n) hC_p_pos.le)
        have hrpow := ENNReal.rpow_le_rpow ((hC_p (w n)).trans hv_le) hp0.le
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
            ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable (w n).toLp),
          ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
          ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le] at hrpow
        have hlin : (∫⁻ x : E, ‖(w n).toLp x‖ₑ ^ p) =
            ENNReal.ofReal (∫ x : E, |(w n) x| ^ p) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_p (.of_forall fun _ ↦ by positivity)]
          refine lintegral_congr fun x ↦ ?_
          rw [coe_apply, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
        rw [hlin] at hrpow
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hrpow
      have hRb : 2 * (K_tail + 1) / ε < R ^ b := by
        have hbase : (2 * (K_tail + 1) / ε) ^ (1 / b) < R :=
          (lt_add_one _).trans_le (le_max_right _ _)
        have := Real.rpow_lt_rpow (by positivity) hbase hb0
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hb0.ne', Real.rpow_one] at this
      have hRb_inv : R ^ (-b) * K_tail < ε / 2 := by
        rw [Real.rpow_neg hR_pos.le, inv_mul_eq_div, div_lt_iff₀ (Real.rpow_pos_of_pos hR_pos b)]
        have h1 := (div_lt_iff₀ hε).mp hRb
        nlinarith
      have hmono : ∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-b) * |(w n) x| ^ p ≤
          R ^ (-b) * ∫ x : E, |(w n) x| ^ p := by
        calc ∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-b) * |(w n) x| ^ p
            ≤ ∫ x in (ball (0 : E) R)ᶜ, R ^ (-b) * |(w n) x| ^ p := by
              refine setIntegral_mono_on
                ((hint_p.const_mul (R ^ (-b))).integrableOn.mono' ?_ ?_)
                (hint_p.const_mul (R ^ (-b))).integrableOn isOpen_ball.measurableSet.compl ?_
              · exact ((measurable_norm.pow_const (-b)).aestronglyMeasurable.mul
                  ((Lp.aestronglyMeasurable (w n).toLp).norm.aemeasurable.pow_const p
                    |>.aestronglyMeasurable)).restrict
              · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with x hx
                rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hx
                rw [Real.norm_of_nonneg (by positivity)]
                exact mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_nonpos hR_pos hx (neg_nonpos.mpr hb0.le)) (by positivity)
              · intro x hx
                rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hx
                exact mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_nonpos hR_pos hx (neg_nonpos.mpr hb0.le)) (by positivity)
          _ ≤ ∫ x : E, R ^ (-b) * |(w n) x| ^ p :=
              setIntegral_le_integral (hint_p.const_mul (R ^ (-b)))
                (.of_forall fun _ ↦ by positivity)
          _ = R ^ (-b) * ∫ x : E, |(w n) x| ^ p := integral_const_mul _ _
      exact (hmono.trans (mul_le_mul_of_nonneg_left hle_p (by positivity))).trans_lt hRb_inv
    · set t : ℝ := 2 / (2 - p)
      have ht_gt1 : 1 < t := (one_lt_div (sub_pos.mpr hp_lt2)).mpr (by linarith)
      have ht_conj : t.HolderConjugate (2 / p) := by
        rw [Real.holderConjugate_iff]
        refine ⟨ht_gt1, ?_⟩
        dsimp [t]; field_simp [(sub_pos.mpr hp_lt2).ne', hp0.ne']; ring
      have hN_lt_bt : N < b * t := by
        have h1 : 2 * N - 2 * b < p * N := by
          have := mul_lt_mul_of_pos_right hp_low hN_pos
          rw [sub_mul, div_mul_cancel₀ _ hN_pos.ne'] at this; linarith
        dsimp [t]; rw [← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hp_lt2)]; nlinarith
      have hint_compl1 : IntegrableOn (fun x : E ↦ ‖x‖ ^ (-(b * t))) (ball (0 : E) 1)ᶜ volume :=
        integrableOn_norm_neg_rpow_compl_ball zero_lt_one hN_lt_bt
      have htail_lim : Tendsto
          (fun k : ℕ ↦ ∫ x in (ball (0 : E) ((k : ℝ) + 1))ᶜ, ‖x‖ ^ (-(b * t))) atTop (𝓝 0) := by
        let F : ℕ → E → ℝ := fun k x ↦
          ((ball (0 : E) ((k : ℝ) + 1))ᶜ).indicator (fun y ↦ ‖y‖ ^ (-(b * t))) x
        have hF_meas : ∀ k, AEStronglyMeasurable (F k) (volume.restrict (ball (0 : E) 1)ᶜ) :=
          fun k ↦ (measurable_norm.pow_const (-(b * t))).aestronglyMeasurable.indicator
            isOpen_ball.measurableSet.compl
        have hF_dom : ∀ k, ∀ᵐ x ∂volume.restrict (ball (0 : E) 1)ᶜ,
            ‖F k x‖ ≤ ‖x‖ ^ (-(b * t)) := fun k ↦ .of_forall fun x ↦ by
          dsimp only [F]
          by_cases hx : x ∈ (ball (0 : E) ((k : ℝ) + 1))ᶜ
          · rw [indicator_of_mem hx, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
          · rw [indicator_of_notMem hx, norm_zero]; exact Real.rpow_nonneg (norm_nonneg x) _
        have hF_pt : ∀ᵐ x ∂volume.restrict (ball (0 : E) 1)ᶜ,
            Tendsto (fun k ↦ F k x) atTop (𝓝 0) := .of_forall fun x ↦ by
          obtain ⟨k₀, hk₀⟩ := exists_nat_gt ‖x‖
          refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ ?_
          have hmem_ball : x ∈ ball (0 : E) ((k : ℝ) + 1) := by
            rw [mem_ball, dist_zero_right]
            exact hk₀.trans_le (by exact_mod_cast hk.trans (Nat.le_succ k))
          exact indicator_of_notMem (notMem_compl_iff.mpr hmem_ball) _
        have hdct := tendsto_integral_of_dominated_convergence (fun x : E ↦ ‖x‖ ^ (-(b * t)))
          hF_meas hint_compl1 hF_dom hF_pt
        simp only [integral_zero] at hdct
        refine hdct.congr fun k ↦ ?_
        have hinter : (ball (0 : E) 1)ᶜ ∩ (ball (0 : E) ((k : ℝ) + 1))ᶜ =
            (ball (0 : E) ((k : ℝ) + 1))ᶜ :=
          inter_eq_right.mpr (compl_subset_compl.mpr
            (ball_subset_ball (by linarith [Nat.cast_nonneg (α := ℝ) k])))
        dsimp [F]
        rw [setIntegral_indicator isOpen_ball.measurableSet.compl, hinter]
      have hpow_lim : Tendsto (fun k : ℕ ↦
          (∫ x in (ball (0 : E) ((k : ℝ) + 1))ᶜ, ‖x‖ ^ (-(b * t))) ^ (1 / t) * M ^ p)
          atTop (𝓝 0) := by
        have h1t : 0 < 1 / t := one_div_pos.mpr ht_conj.pos
        have h0 := (Real.continuous_rpow_const h1t.le).continuousAt.tendsto.comp htail_lim
        simpa only [Function.comp_def, Real.zero_rpow h1t.ne', zero_mul] using h0.mul_const (M ^ p)
      obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hpow_lim (ε / 2) (half_pos hε)
      set R : ℝ := (k : ℝ) + 1
      have hR_pos : 0 < R := by positivity
      have hk_lt : (∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-(b * t))) ^ (1 / t) * M ^ p < ε / 2 := by
        have hnn : 0 ≤ (∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-(b * t))) ^ (1 / t) * M ^ p := by
          positivity
        have hk0 := hk k le_rfl
        rw [Real.dist_eq, sub_zero] at hk0
        exact (le_abs_self _).trans_lt hk0
      refine ⟨R, hR_pos, fun n ↦ ?_⟩
      have hsub_compl : (ball (0 : E) R)ᶜ ⊆ (ball (0 : E) 1)ᶜ :=
        compl_subset_compl.mpr
          (ball_subset_ball (by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) k]))
      have hw_t : MemLp (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal t)
          (volume.restrict (ball (0 : E) R)ᶜ) :=
        (memLp_norm_neg_rpow_compl_ball zero_lt_one ht_conj.pos hN_lt_bt).mono_measure
          (Measure.restrict_mono hsub_compl le_rfl)
      have hw_2p : MemLp (fun x : E ↦ |(w n) x| ^ p) (ENNReal.ofReal (2 / p))
          (volume.restrict (ball (0 : E) R)ᶜ) := by
        have h2p_pos : 0 < 2 / p := div_pos zero_lt_two hp0
        have hmeas_wp : AEStronglyMeasurable (fun x : E ↦ |(w n) x| ^ p)
            (volume.restrict (ball (0 : E) R)ᶜ) :=
          (((Lp.aestronglyMeasurable (w n).toLp).restrict.norm.aemeasurable.pow_const p)
            |>.aestronglyMeasurable)
        rw [← integrable_norm_rpow_iff hmeas_wp
          (ENNReal.ofReal_pos.mpr h2p_pos).ne' ENNReal.ofReal_ne_top]
        have hsq : Integrable (fun x : E ↦ |(w n) x| ^ 2) volume := by
          simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, coe_apply] using
            (Lp.memLp (w n).toLp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
        refine hsq.integrableOn.congr (.of_forall fun x ↦ ?_); dsimp only
        rw [ENNReal.toReal_ofReal h2p_pos.le,
          Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
          ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
      have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg ht_conj
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hw_t hw_2p
      have h1 : (∫ x in (ball (0 : E) R)ᶜ, (‖x‖ ^ (-b)) ^ t) =
          ∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-(b * t)) :=
        setIntegral_congr_ae isOpen_ball.measurableSet.compl (.of_forall fun x _ ↦ by
          rw [← Real.rpow_mul (norm_nonneg x), neg_mul])
      have h2 : (∫ x in (ball (0 : E) R)ᶜ, (|(w n) x| ^ p) ^ (2 / p)) ≤ ‖w n‖ ^ 2 := by
        have hsq : Integrable (fun x : E ↦ |(w n) x| ^ 2) volume := by
          simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, coe_apply] using
            (Lp.memLp (w n).toLp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
        have h_eq : (∫ x in (ball (0 : E) R)ᶜ, (|(w n) x| ^ p) ^ (2 / p)) =
            ∫ x in (ball (0 : E) R)ᶜ, |(w n) x| ^ 2 :=
          setIntegral_congr_ae isOpen_ball.measurableSet.compl (.of_forall fun x _ ↦ by
            rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne',
              Real.rpow_two])
        have hl2 : ∫ x : E, |(w n) x| ^ 2 = ‖(w n).toLp‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          simp [coe_apply, sq]
        rw [h_eq]
        calc ∫ x in (ball (0 : E) R)ᶜ, |(w n) x| ^ 2
            ≤ ∫ x : E, |(w n) x| ^ 2 :=
              setIntegral_le_integral hsq (.of_forall fun _ ↦ sq_nonneg _)
          _ = ‖(w n).toLp‖ ^ 2 := hl2
          _ ≤ ‖w n‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_toLp_le (w n)) 2
      have h2p_rpow : (∫ x in (ball (0 : E) R)ᶜ, (|(w n) x| ^ p) ^ (2 / p)) ^ (1 / (2 / p)) ≤
          M ^ p := by
        rw [one_div_div]
        calc (∫ x in (ball (0 : E) R)ᶜ, (|(w n) x| ^ p) ^ (2 / p)) ^ (p / 2)
            ≤ (‖w n‖ ^ 2) ^ (p / 2) := Real.rpow_le_rpow
              (setIntegral_nonneg isOpen_ball.measurableSet.compl fun _ _ ↦ by positivity) h2
              (by positivity)
          _ = ‖w n‖ ^ p := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
              congr 1; push_cast; ring
          _ ≤ M ^ p := Real.rpow_le_rpow (norm_nonneg _) (hw_norm n) hp0.le
      rw [h1] at hhol
      exact (hhol.trans (mul_le_mul_of_nonneg_left h2p_rpow (by positivity))).trans_lt hk_lt
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, _, hR_compl⟩ := hcompl_small ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hball_tend R) (ε / 2) (half_pos hε)
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have hint_full : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |(w n) x| ^ p) volume :=
    (exists_integral_norm_neg_rpow_mul_abs_rpow_le_of_pos hs hN hb0 hp0 hp_low
      hp_top).choose_spec.2 (w n) |>.1
  have hsplit : (∫ x : E, ‖x‖ ^ (-b) * |(w n) x| ^ p) =
      (∫ x in ball (0 : E) R, ‖x‖ ^ (-b) * |(w n) x| ^ p) +
        ∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-b) * |(w n) x| ^ p :=
    (integral_add_compl isOpen_ball.measurableSet hint_full).symm
  have h1 := hN₁ n hn
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ by positivity)] at h1
  have h2 : ∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-b) * |(w n) x| ^ p < ε / 2 := hR_compl n
  have heq : (fun x : E ↦ ‖x‖ ^ (-b) * |u n x - u₀ x| ^ p) =ᵐ[volume]
      fun x : E ↦ ‖x‖ ^ (-b) * |(w n) x| ^ p := by
    filter_upwards [Lp.coeFn_sub (u n).toLp u₀.toLp] with x hx
    dsimp only [w]; rw [coe_apply, toLp_sub, hx, Pi.sub_apply, coe_apply, coe_apply]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity),
    integral_congr_ae heq, hsplit]
  linarith

end SingularWeightedGeneral

/-! ### 3. Singular Power Energy Functional -/

section SingularPowerEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The singular weighted power energy functional
`Ψ_{b, m}(u) = m⁻¹ * ∫ x, ‖x‖ ^ (-b) * |u x| ^ m` on `RealFracSobolev E s`. -/
def singularPowerEnergy (s b m : ℝ) (u : RealFracSobolev E s) : ℝ :=
  m⁻¹ * ∫ x : E, ‖x‖ ^ (-b) * |u x| ^ m

/-- Definitional formula for `singularPowerEnergy`. -/
theorem singularPowerEnergy_def (s b m : ℝ) (u : RealFracSobolev E s) :
    singularPowerEnergy s b m u = m⁻¹ * ∫ x : E, ‖x‖ ^ (-b) * |u x| ^ m := by
  rfl

@[simp, grind =]
theorem singularPowerEnergy_apply (s b m : ℝ) (u : RealFracSobolev E s) :
    singularPowerEnergy s b m u = m⁻¹ * ∫ x : E, ‖x‖ ^ (-b) * |u x| ^ m := by
  rfl

/-- Nonnegativity of `singularPowerEnergy` when `0 ≤ m`. -/
theorem singularPowerEnergy_nonneg {s b m : ℝ} (hm : 0 ≤ m) (u : RealFracSobolev E s) :
    0 ≤ singularPowerEnergy s b m u :=
  mul_nonneg (inv_nonneg.mpr hm) (integral_nonneg fun _ ↦ by positivity)

/-- Vanishing of `singularPowerEnergy` at `0` for `m ≠ 0`. -/
theorem singularPowerEnergy_zero {s b m : ℝ} (hm : m ≠ 0) :
    singularPowerEnergy (E := E) s b m 0 = 0 := by
  rw [singularPowerEnergy_apply]
  have hae : (fun x : E ↦ ‖x‖ ^ (-b) * |(0 : RealFracSobolev E s) x| ^ m) =ᵐ[volume]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx
    rw [coe_apply, toLp_zero, hx, Pi.zero_apply, abs_zero, Real.zero_rpow hm, mul_zero]
  rw [integral_congr_ae hae, integral_zero, mul_zero]

/-- Homogeneity of `singularPowerEnergy` under real scalar multiplication. -/
theorem singularPowerEnergy_smul (s b m c : ℝ) (u : RealFracSobolev E s) :
    singularPowerEnergy s b m (c • u) = |c| ^ m * singularPowerEnergy s b m u := by
  simp only [singularPowerEnergy_apply]
  have hae : (fun x : E ↦ ‖x‖ ^ (-b) * |(c • u) x| ^ m) =ᵐ[volume]
      fun x : E ↦ |c| ^ m * (‖x‖ ^ (-b) * |u x| ^ m) := by
    filter_upwards [Lp.coeFn_smul c u.toLp] with x hx
    rw [coe_apply, toLp_smul, hx, Pi.smul_apply, smul_eq_mul, abs_mul,
      Real.mul_rpow (abs_nonneg c) (abs_nonneg (u.toLp x))]
    change ‖x‖ ^ (-b) * (|c| ^ m * |u x| ^ m) = |c| ^ m * (‖x‖ ^ (-b) * |u x| ^ m)
    ring
  rw [integral_congr_ae hae, integral_const_mul]
  ring

/-- Positivity of `singularPowerEnergy` at any nonzero `u : RealFracSobolev E s` under the
subcritical singular Sobolev hypotheses. -/
theorem singularPowerEnergy_pos_of_ne_zero {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm0 : 0 < m)
    (hm_low : 2 - 2 * b / Module.finrank ℝ E < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    {u : RealFracSobolev E s} (hu : u ≠ 0) :
    0 < singularPowerEnergy s b m u := by
  have hint : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |u x| ^ m) volume :=
    (exists_integral_norm_neg_rpow_mul_abs_rpow_le_of_pos hs hN hb0 hm0 hm_low
      hm_top).choose_spec.2 u |>.1
  rw [singularPowerEnergy_apply]
  refine mul_pos (inv_pos.mpr hm0) ?_
  by_contra hle
  push Not at hle
  have hzero : ∫ x : E, ‖x‖ ^ (-b) * |u x| ^ m = 0 :=
    le_antisymm hle (integral_nonneg fun _ ↦ by positivity)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint).mp hzero
  have hN_pos : 0 < (Module.finrank ℝ E : ℝ) := by linarith
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hN_pos)
  have h0_null : ({(0 : E)} : Set E)ᶜ ∈ ae (volume : Measure E) := by
    rw [mem_ae_iff, compl_compl]
    exact measure_singleton (0 : E)
  have hu_ae : u.toLp =ᵐ[volume] (0 : Lp ℝ 2 (volume : Measure E)) := by
    filter_upwards [hae, h0_null, Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx hx0 hzx
    have hnx : 0 < ‖x‖ ^ (-b) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) (-b)
    have habs0 : |u x| ^ m = 0 := (mul_eq_zero.mp hx).resolve_left hnx.ne'
    have hu0 : |u x| = 0 := by
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) m).ne' habs0
    rw [hzx, Pi.zero_apply]; exact abs_eq_zero.mp hu0
  exact hu (toLp_injective (Lp.ext hu_ae))

end SingularPowerEnergy

/-! ### 4. Singular Power Dual Operator, Complete Continuity, and `C¹` Energy -/

section SingularPowerDual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integrability of the pairing `x ↦ ‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x * v x` for
`u, v : RealFracSobolev E s`. -/
theorem singularPowerDual_integrable {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / Module.finrank ℝ E < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (u v : RealFracSobolev E s) :
    Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x * v x) volume := by
  have hm0 : 0 < m := zero_lt_one.trans hm1
  set m' : ℝ := m / (m - 1)
  have hm'_conj : m'.HolderConjugate m := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div (sub_pos.mpr hm1)).mpr (by linarith), ?_⟩
    dsimp [m']; field_simp [(sub_pos.mpr hm1).ne', hm0.ne']; ring
  have hbd := (exists_integral_norm_neg_rpow_mul_abs_rpow_le_of_pos hs hN hb0 hm0 hm_low
    hm_top).choose_spec.2
  have hu_int : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |(|u x| ^ (m - 2) * u x)| ^ m') volume := by
    refine (hbd u).1.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [abs_signedPower hm1, ← Real.rpow_mul (abs_nonneg _)]
    congr 2; dsimp [m']; field_simp [(sub_pos.mpr hm1).ne']
  have hmeas_u : AEStronglyMeasurable (fun x : E ↦ |u x| ^ (m - 2) * u x) volume :=
    (((Lp.aestronglyMeasurable u.toLp).norm.aemeasurable.pow_const (m - 2)).mul
      (Lp.aestronglyMeasurable u.toLp).aemeasurable).aestronglyMeasurable
  have hres := (weighted_holder_integrable_and_le hb0 hm'_conj hmeas_u
    (Lp.aestronglyMeasurable v.toLp) hu_int (hbd v).1).1
  refine hres.congr (.of_forall fun x ↦ ?_)
  dsimp only; ring

/-- The singular power Nemytskii operator
`v ↦ ∫ x, ‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x * v x` as a continuous linear functional on
`RealFracSobolev E s`. -/
def singularPowerDual {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / Module.finrank ℝ E < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (u : RealFracSobolev E s) : StrongDual ℝ (RealFracSobolev E s) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun v ↦ ∫ x : E, ‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x * v x
      map_add' := fun v₁ v₂ ↦ by
        have hadd_ae : (fun x : E ↦ ‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x * (v₁ + v₂) x) =ᵐ[volume]
            fun x : E ↦ ‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x * v₁ x +
              ‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x * v₂ x := by
          filter_upwards [Lp.coeFn_add v₁.toLp v₂.toLp] with x hx
          rw [coe_apply, toLp_add, hx, Pi.add_apply]; ring
        rw [integral_congr_ae hadd_ae, integral_add
          (singularPowerDual_integrable hs hN hb0 hm1 hm_low hm_top u v₁)
          (singularPowerDual_integrable hs hN hb0 hm1 hm_low hm_top u v₂)]
      map_smul' := fun c v ↦ by
        have hsmul_ae : (fun x : E ↦ ‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x * (c • v) x) =ᵐ[volume]
            fun x : E ↦ c * (‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x * v x) := by
          filter_upwards [Lp.coeFn_smul c v.toLp] with x hx
          rw [coe_apply, toLp_smul, hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [RingHom.id_apply, smul_eq_mul, integral_congr_ae hsmul_ae, integral_const_mul] }
    (by
      have hm0 : 0 < m := zero_lt_one.trans hm1
      obtain ⟨C_emb, hC_pos, hC⟩ := exists_integral_norm_neg_rpow_mul_abs_rpow_le_of_pos (E := E)
        hs hN hb0 hm0 hm_low hm_top
      set m' : ℝ := m / (m - 1)
      refine ⟨(∫ x : E, ‖x‖ ^ (-b) * |u x| ^ m) ^ (1 / m') * C_emb ^ (1 / m), fun v ↦ ?_⟩
      have hm'_conj : m'.HolderConjugate m := by
        rw [Real.holderConjugate_iff]
        refine ⟨(one_lt_div (sub_pos.mpr hm1)).mpr (by linarith), ?_⟩
        dsimp [m']; field_simp [(sub_pos.mpr hm1).ne', hm0.ne']; ring
      have hmeas_u : AEStronglyMeasurable (fun x : E ↦ |u x| ^ (m - 2) * u x) volume :=
        (((Lp.aestronglyMeasurable u.toLp).norm.aemeasurable.pow_const (m - 2)).mul
          (Lp.aestronglyMeasurable u.toLp).aemeasurable).aestronglyMeasurable
      have hu_int :
          Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |(|u x| ^ (m - 2) * u x)| ^ m') volume := by
        refine (hC u).1.congr (.of_forall fun x ↦ ?_)
        dsimp only
        rw [abs_signedPower hm1, ← Real.rpow_mul (abs_nonneg _)]
        congr 2; dsimp [m']; field_simp [(sub_pos.mpr hm1).ne']
      have hhol := (weighted_holder_integrable_and_le hb0 hm'_conj hmeas_u
        (Lp.aestronglyMeasurable v.toLp) hu_int (hC v).1).2
      have hnorm_u : (∫ x : E, ‖x‖ ^ (-b) * |(|u x| ^ (m - 2) * u x)| ^ m') =
          ∫ x : E, ‖x‖ ^ (-b) * |u x| ^ m :=
        integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [abs_signedPower hm1, ← Real.rpow_mul (abs_nonneg _)]
          congr 2; dsimp [m']; field_simp [(sub_pos.mpr hm1).ne'])
      have hnorm_v : (∫ x : E, ‖x‖ ^ (-b) * |v x| ^ m) ^ (1 / m) ≤ C_emb ^ (1 / m) * ‖v‖ := by
        calc (∫ x : E, ‖x‖ ^ (-b) * |v x| ^ m) ^ (1 / m)
            ≤ (C_emb * ‖v‖ ^ m) ^ (1 / m) :=
              Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) (hC v).2 (by positivity)
          _ = C_emb ^ (1 / m) * ‖v‖ := by
              rw [Real.mul_rpow hC_pos.le (by positivity),
                ← Real.rpow_mul (norm_nonneg v), mul_one_div_cancel hm0.ne', Real.rpow_one]
      have hint_eq : (∫ x : E, ‖x‖ ^ (-b) * (|u x| ^ (m - 2) * u x) * v x) =
          ∫ x : E, ‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x * v x :=
        integral_congr_ae (.of_forall fun _ ↦ by ring)
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, ← hint_eq]
      calc |∫ x : E, ‖x‖ ^ (-b) * (|u x| ^ (m - 2) * u x) * v x|
          ≤ (∫ x : E, ‖x‖ ^ (-b) * |u x| ^ m) ^ (1 / m') *
              (∫ x : E, ‖x‖ ^ (-b) * |v x| ^ m) ^ (1 / m) := by rwa [hnorm_u] at hhol
        _ ≤ (∫ x : E, ‖x‖ ^ (-b) * |u x| ^ m) ^ (1 / m') * (C_emb ^ (1 / m) * ‖v‖) :=
            mul_le_mul_of_nonneg_left hnorm_v (by positivity)
        _ = (∫ x : E, ‖x‖ ^ (-b) * |u x| ^ m) ^ (1 / m') * C_emb ^ (1 / m) * ‖v‖ := by ring)

@[simp]
theorem singularPowerDual_apply {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / Module.finrank ℝ E < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (u v : RealFracSobolev E s) :
    singularPowerDual hs hN hb0 hm1 hm_low hm_top u v =
      ∫ x : E, ‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x * v x := by
  rfl

/-- Homogeneous scaling of `singularPowerDual` under real scalar multiplication. -/
theorem singularPowerDual_smul {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / Module.finrank ℝ E < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (c : ℝ) (u : RealFracSobolev E s) :
    singularPowerDual hs hN hb0 hm1 hm_low hm_top (c • u) =
      (|c| ^ (m - 2) * c) • singularPowerDual hs hN hb0 hm1 hm_low hm_top u := by
  ext v
  simp only [singularPowerDual_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hae : (fun x : E ↦ ‖x‖ ^ (-b) * |(c • u) x| ^ (m - 2) * (c • u) x * v x) =ᵐ[volume]
      fun x : E ↦ (|c| ^ (m - 2) * c) * (‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x * v x) := by
    filter_upwards [Lp.coeFn_smul c u.toLp] with x hx
    rw [coe_apply, toLp_smul, hx, Pi.smul_apply, smul_eq_mul, abs_mul,
      Real.mul_rpow (abs_nonneg c) (abs_nonneg (u.toLp x))]
    change ‖x‖ ^ (-b) * (|c| ^ (m - 2) * |u x| ^ (m - 2)) * (c * u x) * v x =
      (|c| ^ (m - 2) * c) * (‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x * v x)
    ring
  rw [integral_congr_ae hae, integral_const_mul]

/-- Euler identity pairing `singularPowerDual` with `u` itself. -/
theorem singularPowerDual_self {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / Module.finrank ℝ E < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (u : RealFracSobolev E s) :
    singularPowerDual hs hN hb0 hm1 hm_low hm_top u u = m * singularPowerEnergy s b m u := by
  rw [singularPowerDual_apply, singularPowerEnergy_apply, ← mul_assoc,
    mul_inv_cancel₀ (zero_lt_one.trans hm1).ne', one_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  calc ‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x * u x
      = ‖x‖ ^ (-b) * (|u x| ^ (m - 2) * u x * u x) := by ring
    _ = ‖x‖ ^ (-b) * |u x| ^ m := by rw [signedPower_mul_self hm1]

/-- Quantitative Hölder/Lipschitz difference bound for `singularPowerDual` in operator norm. -/
theorem norm_singularPowerDual_sub_le {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / Module.finrank ℝ E < m)
    (hm_top : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : RealFracSobolev E s,
      ‖singularPowerDual hs hN hb0 hm1 hm_low hm_top u -
          singularPowerDual hs hN hb0 hm1 hm_low hm_top v‖ ≤
        if m ≤ 2 then
          C * (∫ x : E, ‖x‖ ^ (-b) * |u x - v x| ^ m) ^ ((m - 1) / m)
        else
          C * (‖u‖ + ‖v‖) ^ (m - 2) *
            (∫ x : E, ‖x‖ ^ (-b) * |u x - v x| ^ m) ^ (1 / m) := by
  have hm0 : 0 < m := zero_lt_one.trans hm1
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_integral_norm_neg_rpow_mul_abs_rpow_le_of_pos (E := E)
    hs hN hb0 hm0 hm_low hm_top
  set m' : ℝ := m / (m - 1)
  have hm'_conj : m'.HolderConjugate m := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div (sub_pos.mpr hm1)).mpr (by linarith), ?_⟩
    dsimp [m']; field_simp [(sub_pos.mpr hm1).ne', hm0.ne']; ring
  have hm'1 : (1 / m') = (m - 1) / m := by dsimp [m']; field_simp [(sub_pos.mpr hm1).ne']
  set K₀ : ℝ := max (2 ^ (2 - m) * C₀ ^ (1 / m))
    ((m - 1) * (2 * 2 ^ m * C₀) ^ ((m - 2) / m) * C₀ ^ (1 / m))
  refine ⟨K₀, by positivity, fun u v ↦ ?_⟩
  have hdiff_ae : ∀ w : RealFracSobolev E s,
      |(singularPowerDual hs hN hb0 hm1 hm_low hm_top u -
          singularPowerDual hs hN hb0 hm1 hm_low hm_top v) w| ≤
        (∫ x : E, ‖x‖ ^ (-b) * |(|u x| ^ (m - 2) * u x - |v x| ^ (m - 2) * v x)| ^ m') ^
          (1 / m') * (∫ x : E, ‖x‖ ^ (-b) * |w x| ^ m) ^ (1 / m) := fun w ↦ by
    have hmeas_d : AEStronglyMeasurable
        (fun x : E ↦ |u x| ^ (m - 2) * u x - |v x| ^ (m - 2) * v x) volume :=
      ((((Lp.aestronglyMeasurable u.toLp).norm.aemeasurable.pow_const (m - 2)).mul
        (Lp.aestronglyMeasurable u.toLp).aemeasurable).aestronglyMeasurable).sub
      ((((Lp.aestronglyMeasurable v.toLp).norm.aemeasurable.pow_const (m - 2)).mul
        (Lp.aestronglyMeasurable v.toLp).aemeasurable).aestronglyMeasurable)
    have hint_du :
        Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |(|u x| ^ (m - 2) * u x)| ^ m') volume := by
      refine (hC₀ u).1.congr (.of_forall fun x ↦ ?_); dsimp only
      rw [abs_signedPower hm1, ← Real.rpow_mul (abs_nonneg _)]
      congr 2; dsimp [m']; field_simp [(sub_pos.mpr hm1).ne']
    have hint_dv :
        Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |(|v x| ^ (m - 2) * v x)| ^ m') volume := by
      refine (hC₀ v).1.congr (.of_forall fun x ↦ ?_); dsimp only
      rw [abs_signedPower hm1, ← Real.rpow_mul (abs_nonneg _)]
      congr 2; dsimp [m']; field_simp [(sub_pos.mpr hm1).ne']
    have hint_diff_m' : Integrable
        (fun x : E ↦ ‖x‖ ^ (-b) * |(|u x| ^ (m - 2) * u x - |v x| ^ (m - 2) * v x)| ^ m')
        volume := by
      have hdom := (hint_du.add hint_dv).const_mul ((2 : ℝ) ^ m')
      refine hdom.mono' ((measurable_norm.pow_const (-b)).aestronglyMeasurable.mul
        (hmeas_d.norm.aemeasurable.pow_const m').aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have htri : |(|u x| ^ (m - 2) * u x - |v x| ^ (m - 2) * v x)| ^ m' ≤
          (2 : ℝ) ^ m' * (|(|u x| ^ (m - 2) * u x)| ^ m' + |(|v x| ^ (m - 2) * v x)| ^ m') :=
        (Real.rpow_le_rpow (abs_nonneg _)
          (abs_sub (|u x| ^ (m - 2) * u x) (|v x| ^ (m - 2) * v x)) hm'_conj.pos.le).trans
          (add_rpow_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) hm'_conj.pos.le)
      calc ‖x‖ ^ (-b) * |(|u x| ^ (m - 2) * u x - |v x| ^ (m - 2) * v x)| ^ m'
          ≤ ‖x‖ ^ (-b) * ((2 : ℝ) ^ m' * (|(|u x| ^ (m - 2) * u x)| ^ m' +
              |(|v x| ^ (m - 2) * v x)| ^ m')) := by gcongr
        _ = (2 : ℝ) ^ m' * (‖x‖ ^ (-b) * |(|u x| ^ (m - 2) * u x)| ^ m' +
              ‖x‖ ^ (-b) * |(|v x| ^ (m - 2) * v x)| ^ m') := by ring
    have hhol := (weighted_holder_integrable_and_le hb0 hm'_conj hmeas_d
      (Lp.aestronglyMeasurable w.toLp) hint_diff_m' (hC₀ w).1).2
    have hsub_int : (singularPowerDual hs hN hb0 hm1 hm_low hm_top u -
          singularPowerDual hs hN hb0 hm1 hm_low hm_top v) w =
        ∫ x : E, ‖x‖ ^ (-b) * (|u x| ^ (m - 2) * u x - |v x| ^ (m - 2) * v x) * w x := by
      rw [sub_apply, singularPowerDual_apply, singularPowerDual_apply,
        ← integral_sub (singularPowerDual_integrable hs hN hb0 hm1 hm_low hm_top u w)
          (singularPowerDual_integrable hs hN hb0 hm1 hm_low hm_top v w)]
      exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    rwa [hsub_int]
  have hint_diff_uv : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |u x - v x| ^ m) volume := by
    refine (hC₀ (u - v)).1.congr ?_
    filter_upwards [Lp.coeFn_sub u.toLp v.toLp] with x hx
    rw [coe_apply, toLp_sub, hx, Pi.sub_apply, coe_apply, coe_apply]
  have hnorm_w : ∀ w : RealFracSobolev E s,
      (∫ x : E, ‖x‖ ^ (-b) * |w x| ^ m) ^ (1 / m) ≤ C₀ ^ (1 / m) * ‖w‖ := fun w ↦ by
    calc (∫ x : E, ‖x‖ ^ (-b) * |w x| ^ m) ^ (1 / m)
        ≤ (C₀ * ‖w‖ ^ m) ^ (1 / m) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) (hC₀ w).2 (by positivity)
      _ = C₀ ^ (1 / m) * ‖w‖ := by
          rw [Real.mul_rpow hC₀_pos.le (by positivity),
            ← Real.rpow_mul (norm_nonneg w), mul_one_div_cancel hm0.ne', Real.rpow_one]
  split_ifs with hm2
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hsup_le : (∫ x : E, ‖x‖ ^ (-b) *
        |(|u x| ^ (m - 2) * u x - |v x| ^ (m - 2) * v x)| ^ m') ≤
        (2 ^ (2 - m)) ^ m' * ∫ x : E, ‖x‖ ^ (-b) * |u x - v x| ^ m := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
        (hint_diff_uv.const_mul _) (.of_forall fun x ↦ ?_)
      have h1 := Real.rpow_le_rpow (abs_nonneg _)
        (abs_signedPower_sub_le_of_le_two hm1 hm2 (u x) (v x)) hm'_conj.pos.le
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (abs_nonneg _),
        show (m - 1) * m' = m by dsimp [m']; field_simp [(sub_pos.mpr hm1).ne']] at h1
      calc ‖x‖ ^ (-b) * |(|u x| ^ (m - 2) * u x - |v x| ^ (m - 2) * v x)| ^ m'
          ≤ ‖x‖ ^ (-b) * ((2 ^ (2 - m)) ^ m' * |u x - v x| ^ m) := by gcongr
        _ = (2 ^ (2 - m)) ^ m' * (‖x‖ ^ (-b) * |u x - v x| ^ m) := by ring
    have hpow1 : (∫ x : E, ‖x‖ ^ (-b) *
        |(|u x| ^ (m - 2) * u x - |v x| ^ (m - 2) * v x)| ^ m') ^ (1 / m') ≤
        2 ^ (2 - m) * (∫ x : E, ‖x‖ ^ (-b) * |u x - v x| ^ m) ^ ((m - 1) / m) := by
      calc _ ≤ ((2 ^ (2 - m)) ^ m' * ∫ x : E, ‖x‖ ^ (-b) * |u x - v x| ^ m) ^ (1 / m') :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hsup_le (by positivity)
        _ = 2 ^ (2 - m) * (∫ x : E, ‖x‖ ^ (-b) * |u x - v x| ^ m) ^ ((m - 1) / m) := by
            rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦ by positivity),
              ← Real.rpow_mul (by positivity), mul_one_div_cancel hm'_conj.pos.ne', Real.rpow_one,
              hm'1]
    rw [Real.norm_eq_abs]
    calc |(singularPowerDual hs hN hb0 hm1 hm_low hm_top u -
            singularPowerDual hs hN hb0 hm1 hm_low hm_top v) w|
        ≤ (2 ^ (2 - m) * (∫ x : E, ‖x‖ ^ (-b) * |u x - v x| ^ m) ^ ((m - 1) / m)) *
            (C₀ ^ (1 / m) * ‖w‖) :=
          (hdiff_ae w).trans (mul_le_mul hpow1 (hnorm_w w) (by positivity) (by positivity))
      _ = (2 ^ (2 - m) * C₀ ^ (1 / m)) *
            (∫ x : E, ‖x‖ ^ (-b) * |u x - v x| ^ m) ^ ((m - 1) / m) * ‖w‖ := by ring
      _ ≤ K₀ * (∫ x : E, ‖x‖ ^ (-b) * |u x - v x| ^ m) ^ ((m - 1) / m) * ‖w‖ := by
          have hle_K : 2 ^ (2 - m) * C₀ ^ (1 / m) ≤ K₀ := le_max_left _ _
          gcongr
  · push Not at hm2
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    set p₁ : ℝ := (m - 1) / (m - 2)
    set p₂ : ℝ := m - 1
    have hp₁_conj : p₁.HolderConjugate p₂ := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div (sub_pos.mpr hm2)).mpr (by linarith), ?_⟩
      dsimp [p₁, p₂]; field_simp [(sub_pos.mpr hm2).ne', (sub_pos.mpr hm1).ne']; ring
    have hsum_int : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * (|u x| + |v x|) ^ m) volume := by
      have hdom := ((hC₀ u).1.add (hC₀ v).1).const_mul ((2 : ℝ) ^ m)
      refine hdom.mono' ((measurable_norm.pow_const (-b)).aestronglyMeasurable.mul
        ((((Lp.aestronglyMeasurable u.toLp).norm.add
          (Lp.aestronglyMeasurable v.toLp).norm).aemeasurable.pow_const m).aestronglyMeasurable))
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 := add_rpow_le_two_rpow_mul (abs_nonneg (u x)) (abs_nonneg (v x)) hm0.le
      calc ‖x‖ ^ (-b) * (|u x| + |v x|) ^ m
          ≤ ‖x‖ ^ (-b) * (2 ^ m * (|u x| ^ m + |v x| ^ m)) := by gcongr
        _ = 2 ^ m * (‖x‖ ^ (-b) * |u x| ^ m + ‖x‖ ^ (-b) * |v x| ^ m) := by ring
    have hsum_le : (∫ x : E, ‖x‖ ^ (-b) * (|u x| + |v x|) ^ m) ≤
        2 * 2 ^ m * C₀ * (‖u‖ + ‖v‖) ^ m := by
      have h1 : (∫ x : E, ‖x‖ ^ (-b) * (|u x| + |v x|) ^ m) ≤
          2 ^ m * ((∫ x : E, ‖x‖ ^ (-b) * |u x| ^ m) + ∫ x : E, ‖x‖ ^ (-b) * |v x| ^ m) := by
        rw [← integral_add (hC₀ u).1 (hC₀ v).1, ← integral_const_mul]
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
          (((hC₀ u).1.add (hC₀ v).1).const_mul (2 ^ m)) (.of_forall fun x ↦ ?_)
        have h2 := add_rpow_le_two_rpow_mul (abs_nonneg (u x)) (abs_nonneg (v x)) hm0.le
        calc ‖x‖ ^ (-b) * (|u x| + |v x|) ^ m
            ≤ ‖x‖ ^ (-b) * (2 ^ m * (|u x| ^ m + |v x| ^ m)) := by gcongr
          _ = 2 ^ m * (‖x‖ ^ (-b) * |u x| ^ m + ‖x‖ ^ (-b) * |v x| ^ m) := by ring
      have hpu : ‖u‖ ^ m ≤ (‖u‖ + ‖v‖) ^ m :=
        Real.rpow_le_rpow (norm_nonneg u) (le_add_of_nonneg_right (norm_nonneg v)) hm0.le
      have hpv : ‖v‖ ^ m ≤ (‖u‖ + ‖v‖) ^ m :=
        Real.rpow_le_rpow (norm_nonneg v) (le_add_of_nonneg_left (norm_nonneg u)) hm0.le
      calc (∫ x : E, ‖x‖ ^ (-b) * (|u x| + |v x|) ^ m)
          ≤ 2 ^ m * (C₀ * (‖u‖ + ‖v‖) ^ m + C₀ * (‖u‖ + ‖v‖) ^ m) :=
            h1.trans (mul_le_mul_of_nonneg_left (add_le_add
              ((hC₀ u).2.trans (mul_le_mul_of_nonneg_left hpu hC₀_pos.le))
              ((hC₀ v).2.trans (mul_le_mul_of_nonneg_left hpv hC₀_pos.le))) (by positivity))
        _ = 2 * 2 ^ m * C₀ * (‖u‖ + ‖v‖) ^ m := by ring
    set f₁ : E → ℝ := fun x ↦ (|u x| + |v x|) ^ ((m - 2) * m')
    set f₂ : E → ℝ := fun x ↦ |u x - v x| ^ m'
    have hf₁_m : AEStronglyMeasurable f₁ volume :=
      (((Lp.aestronglyMeasurable u.toLp).norm.add
        (Lp.aestronglyMeasurable v.toLp).norm).aemeasurable.pow_const _).aestronglyMeasurable
    have hf₂_m : AEStronglyMeasurable f₂ volume :=
      ((((Lp.aestronglyMeasurable u.toLp).sub
        (Lp.aestronglyMeasurable v.toLp)).norm).aemeasurable.pow_const _).aestronglyMeasurable
    have hf₁_int : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |f₁ x| ^ p₁) volume := by
      refine hsum_int.congr (.of_forall fun x ↦ ?_); dsimp only [f₁]
      rw [abs_of_nonneg (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _),
        ← Real.rpow_mul (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      congr 2; dsimp [m', p₁]; field_simp [(sub_pos.mpr hm1).ne', (sub_pos.mpr hm2).ne']
    have hf₂_int : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |f₂ x| ^ p₂) volume := by
      refine hint_diff_uv.congr (.of_forall fun x ↦ ?_); dsimp only [f₂]
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
      congr 2; dsimp [m', p₂]; field_simp [(sub_pos.mpr hm1).ne']
    obtain ⟨hprod_int, hprod_le⟩ := weighted_holder_integrable_and_le hb0 hp₁_conj
      hf₁_m hf₂_m hf₁_int hf₂_int
    have hsup_le : (∫ x : E, ‖x‖ ^ (-b) *
        |(|u x| ^ (m - 2) * u x - |v x| ^ (m - 2) * v x)| ^ m') ≤
        (m - 1) ^ m' * ((∫ x : E, ‖x‖ ^ (-b) * (|u x| + |v x|) ^ m) ^ (1 / p₁) *
          (∫ x : E, ‖x‖ ^ (-b) * |u x - v x| ^ m) ^ (1 / p₂)) := by
      have hmono : (∫ x : E, ‖x‖ ^ (-b) *
          |(|u x| ^ (m - 2) * u x - |v x| ^ (m - 2) * v x)| ^ m') ≤
          (m - 1) ^ m' * ∫ x : E, ‖x‖ ^ (-b) * f₁ x * f₂ x := by
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
          (hprod_int.const_mul _) (.of_forall fun x ↦ ?_)
        have hmvt := Real.rpow_le_rpow (abs_nonneg _)
          (abs_signedPower_sub_le_of_two_lt hm2 (u x) (v x)) hm'_conj.pos.le
        rw [Real.mul_rpow (by positivity) (abs_nonneg _),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)] at hmvt
        calc ‖x‖ ^ (-b) * |(|u x| ^ (m - 2) * u x - |v x| ^ (m - 2) * v x)| ^ m'
            ≤ ‖x‖ ^ (-b) * ((m - 1) ^ m' * f₁ x * f₂ x) :=
              mul_le_mul_of_nonneg_left hmvt (by positivity)
          _ = (m - 1) ^ m' * (‖x‖ ^ (-b) * f₁ x * f₂ x) := by ring
      have hf₁_eq : (∫ x : E, ‖x‖ ^ (-b) * |f₁ x| ^ p₁) =
          ∫ x : E, ‖x‖ ^ (-b) * (|u x| + |v x|) ^ m :=
        integral_congr_ae (.of_forall fun x ↦ by
          dsimp only [f₁]; rw [abs_of_nonneg (by positivity), ← Real.rpow_mul (by positivity)]
          congr 2; dsimp [m', p₁]; field_simp [(sub_pos.mpr hm1).ne', (sub_pos.mpr hm2).ne'])
      have hf₂_eq : (∫ x : E, ‖x‖ ^ (-b) * |f₂ x| ^ p₂) =
          ∫ x : E, ‖x‖ ^ (-b) * |u x - v x| ^ m :=
        integral_congr_ae (.of_forall fun x ↦ by
          dsimp only [f₂]; rw [abs_of_nonneg (by positivity), ← Real.rpow_mul (abs_nonneg _)]
          congr 2; dsimp [m', p₂]; field_simp [(sub_pos.mpr hm1).ne'])
      rw [hf₁_eq, hf₂_eq] at hprod_le
      exact hmono.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hprod_le) (by positivity))
    have hpow1 : (∫ x : E, ‖x‖ ^ (-b) *
        |(|u x| ^ (m - 2) * u x - |v x| ^ (m - 2) * v x)| ^ m') ^ (1 / m') ≤
        (m - 1) * (2 * 2 ^ m * C₀) ^ ((m - 2) / m) * (‖u‖ + ‖v‖) ^ (m - 2) *
          (∫ x : E, ‖x‖ ^ (-b) * |u x - v x| ^ m) ^ ((m - 1) / (m * (m - 1))) := by
      have hr := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hsup_le
        (one_div_nonneg.mpr hm'_conj.pos.le)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hm'_conj.pos.ne', Real.rpow_one,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
        ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
        show 1 / p₁ * (1 / m') = (m - 2) / m by
          dsimp [p₁, m']; field_simp [(sub_pos.mpr hm2).ne', (sub_pos.mpr hm1).ne', hm0.ne'],
        show 1 / p₂ * (1 / m') = (m - 1) / (m * (m - 1)) by
          dsimp [p₂, m']; field_simp [(sub_pos.mpr hm1).ne', hm0.ne']] at hr
      have hsum_pow : (∫ x : E, ‖x‖ ^ (-b) * (|u x| + |v x|) ^ m) ^ ((m - 2) / m) ≤
          (2 * 2 ^ m * C₀) ^ ((m - 2) / m) * (‖u‖ + ‖v‖) ^ (m - 2) := by
        calc _ ≤ (2 * 2 ^ m * C₀ * (‖u‖ + ‖v‖) ^ m) ^ ((m - 2) / m) :=
              Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hsum_le (by positivity)
          _ = (2 * 2 ^ m * C₀) ^ ((m - 2) / m) * (‖u‖ + ‖v‖) ^ (m - 2) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hm0.ne']
      calc _ ≤ (m - 1) * (((2 * 2 ^ m * C₀) ^ ((m - 2) / m) * (‖u‖ + ‖v‖) ^ (m - 2)) *
              (∫ x : E, ‖x‖ ^ (-b) * |u x - v x| ^ m) ^ ((m - 1) / (m * (m - 1)))) :=
            hr.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsum_pow (by positivity)) (by linarith))
        _ = _ := by ring
    have hexp_eq : (m - 1) / (m * (m - 1)) = 1 / m := by
      field_simp [(sub_pos.mpr hm1).ne', hm0.ne']
    rw [hexp_eq] at hpow1
    rw [Real.norm_eq_abs]
    calc |(singularPowerDual hs hN hb0 hm1 hm_low hm_top u -
            singularPowerDual hs hN hb0 hm1 hm_low hm_top v) w|
        ≤ ((m - 1) * (2 * 2 ^ m * C₀) ^ ((m - 2) / m) * (‖u‖ + ‖v‖) ^ (m - 2) *
              (∫ x : E, ‖x‖ ^ (-b) * |u x - v x| ^ m) ^ (1 / m)) *
            (C₀ ^ (1 / m) * ‖w‖) :=
          (hdiff_ae w).trans (mul_le_mul hpow1 (hnorm_w w) (by positivity) (by positivity))
      _ = ((m - 1) * (2 * 2 ^ m * C₀) ^ ((m - 2) / m) * C₀ ^ (1 / m)) *
            (‖u‖ + ‖v‖) ^ (m - 2) *
            (∫ x : E, ‖x‖ ^ (-b) * |u x - v x| ^ m) ^ (1 / m) * ‖w‖ := by ring
      _ ≤ K₀ * (‖u‖ + ‖v‖) ^ (m - 2) *
            (∫ x : E, ‖x‖ ^ (-b) * |u x - v x| ^ m) ^ (1 / m) * ‖w‖ := by
          have hle_K : (m - 1) * (2 * 2 ^ m * C₀) ^ ((m - 2) / m) * C₀ ^ (1 / m) ≤ K₀ :=
            le_max_right _ _
          gcongr

end SingularPowerDual

end TauCeti.RealFracSobolev
