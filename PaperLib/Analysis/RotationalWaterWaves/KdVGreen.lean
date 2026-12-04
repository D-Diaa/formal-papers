/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RotationalWaterWaves.KdvGreenPhys

/-!
# Linearized KdV Green's Operator on $W_4(\mathbb{C}) \times W_4(\mathbb{C})$

This module lifts the physical-space linearized KdV Green's operator `kdvGreenPhys` from
`KdvGreenPhys` to a bounded linear operator (`kdvGreenW0`, `kdvGreenW34`) mapping even
weight-consistent pairs in $W_2(\mathbb{C})^2$ (exponential weights $\sigma = 0$ and
$\sigma = 3/2$) into $W_4(\mathbb{C})^2$ (exponential weights $\sigma = 0$ and
$\sigma = 3/4$), preserving evenness and Hermitian symmetry.
-/

public section

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped FourierTransform NNReal ENNReal Real

namespace WaterWave

/-! ### Two-Step Fourier Bootstrap to $W_4(\mathbb{C}) \times W_4(\mathbb{C})$ -/

section KdVGreenFourier

/-- Uniqueness for $d'' = d$ under sub-exponential growth: any $C^2$ solution bounded on
$[0, \infty)$ and growing at most like $e^{(3/4)|x|}$ on $(-\infty, 0]$ vanishes identically. -/
theorem eq_zero_of_second_deriv_eq {d d' : ℝ → ℂ} {C : ℝ}
    (hd1 : ∀ x, HasDerivAt d (d' x) x)
    (hd2 : ∀ x, HasDerivAt d' (d x) x)
    (hpos : ∀ x, 0 ≤ x → ‖d x‖ ≤ C)
    (hneg : ∀ x, x ≤ 0 → ‖d x‖ ≤ C * Real.exp (-(3 / 4) * x)) :
    ∀ x, d x = 0 := by
  let fplus : ℝ → ℂ := fun x ↦ ((Real.exp (-x) : ℝ) : ℂ) * (d' x + d x)
  let fminus : ℝ → ℂ := fun x ↦ ((Real.exp x : ℝ) : ℂ) * (d' x - d x)
  have hfplus : ∀ x, HasDerivAt fplus 0 x := fun x ↦ by
    have he : HasDerivAt (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ))
        (((-Real.exp (-x) : ℝ) : ℂ)) x := by
      have h := (hasDerivAt_neg x).exp
      exact (h.congr_deriv (by ring)).ofReal_comp
    refine (he.mul ((hd2 x).add (hd1 x))).congr_deriv ?_
    simp only [Pi.add_apply, Complex.ofReal_neg]; ring
  have hfminus : ∀ x, HasDerivAt fminus 0 x := fun x ↦ by
    have he : HasDerivAt (fun t : ℝ ↦ ((Real.exp t : ℝ) : ℂ)) ((Real.exp x : ℝ) : ℂ) x :=
      (Real.hasDerivAt_exp x).ofReal_comp
    refine (he.mul ((hd2 x).sub (hd1 x))).congr_deriv ?_
    simp only [Pi.sub_apply]; ring
  have hcp : ∀ x, fplus x = fplus 0 := fun x ↦
    is_const_of_deriv_eq_zero (fun t ↦ (hfplus t).differentiableAt)
      (fun t ↦ (hfplus t).deriv) x 0
  have hcm : ∀ x, fminus x = fminus 0 := fun x ↦
    is_const_of_deriv_eq_zero (fun t ↦ (hfminus t).differentiableAt)
      (fun t ↦ (hfminus t).deriv) x 0
  set cp : ℂ := fplus 0
  set cm : ℂ := fminus 0
  have hrep : ∀ x : ℝ, (2 : ℂ) * d x =
      ((Real.exp x : ℝ) : ℂ) * cp - ((Real.exp (-x) : ℝ) : ℂ) * cm := fun x ↦ by
    have hp := hcp x
    have hm := hcm x
    dsimp only [fplus, fminus] at hp hm
    have h1 : d' x + d x = ((Real.exp x : ℝ) : ℂ) * cp := by
      have hmul := congrArg (fun z ↦ ((Real.exp x : ℝ) : ℂ) * z) hp
      have hexp : ((Real.exp x : ℝ) : ℂ) * ((Real.exp (-x) : ℝ) : ℂ) = 1 := by
        exact_mod_cast (show Real.exp x * Real.exp (-x) = 1 by rw [← Real.exp_add]; simp)
      calc d' x + d x = 1 * (d' x + d x) := (one_mul _).symm
        _ = ((Real.exp x : ℝ) : ℂ) * (((Real.exp (-x) : ℝ) : ℂ) * (d' x + d x)) := by
            rw [← mul_assoc, hexp]
        _ = ((Real.exp x : ℝ) : ℂ) * cp := hmul
    have h2 : d' x - d x = ((Real.exp (-x) : ℝ) : ℂ) * cm := by
      have hmul := congrArg (fun z ↦ ((Real.exp (-x) : ℝ) : ℂ) * z) hm
      have hexp : ((Real.exp (-x) : ℝ) : ℂ) * ((Real.exp x : ℝ) : ℂ) = 1 := by
        exact_mod_cast (show Real.exp (-x) * Real.exp x = 1 by rw [← Real.exp_add]; simp)
      calc d' x - d x = 1 * (d' x - d x) := (one_mul _).symm
        _ = ((Real.exp (-x) : ℝ) : ℂ) * (((Real.exp x : ℝ) : ℂ) * (d' x - d x)) := by
            rw [← mul_assoc, hexp]
        _ = ((Real.exp (-x) : ℝ) : ℂ) * cm := hmul
    linear_combination h1 - h2
  have hcp0 : cp = 0 := by
    have hlim : Tendsto (fun x : ℝ ↦
        ((Real.exp (-x) : ℝ) : ℂ) * ((2 : ℂ) * d x + ((Real.exp (-x) : ℝ) : ℂ) * cm))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x : ℝ ↦
          Real.exp (-x) * (2 * max C 0 + Real.exp (-x) * ‖cm‖)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        calc ‖(2 : ℂ) * d x + ((Real.exp (-x) : ℝ) : ℂ) * cm‖
            ≤ ‖(2 : ℂ) * d x‖ + ‖((Real.exp (-x) : ℝ) : ℂ) * cm‖ := norm_add_le _ _
          _ = 2 * ‖d x‖ + Real.exp (-x) * ‖cm‖ := by
              rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (Real.exp_pos _)]
          _ ≤ 2 * max C 0 + Real.exp (-x) * ‖cm‖ := by
              linarith [(hpos x hx).trans (le_max_left C 0)]
      · have hex : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        simpa using hex.mul ((tendsto_const_nhds.add (hex.mul tendsto_const_nhds)))
    have heq : ∀ x : ℝ, ((Real.exp (-x) : ℝ) : ℂ) *
        ((2 : ℂ) * d x + ((Real.exp (-x) : ℝ) : ℂ) * cm) = cp := fun x ↦ by
      rw [hrep x]
      have hexp : ((Real.exp (-x) : ℝ) : ℂ) * ((Real.exp x : ℝ) : ℂ) = 1 := by
        exact_mod_cast (show Real.exp (-x) * Real.exp x = 1 by rw [← Real.exp_add]; simp)
      linear_combination cp * hexp
    exact tendsto_nhds_unique (by simpa only [heq] using tendsto_const_nhds) hlim
  have hcm0 : cm = 0 := by
    have hlim : Tendsto (fun x : ℝ ↦ -(((Real.exp x : ℝ) : ℂ) * ((2 : ℂ) * d x)))
        atBot (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x : ℝ ↦ 2 * max C 0 * Real.exp ((1 / 4) * x)) ?_ ?_
      · filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), Complex.norm_ofNat]
        have hbd : ‖d x‖ ≤ max C 0 * Real.exp (-(3 / 4) * x) :=
          (hneg x hx).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_nonneg _))
        calc Real.exp x * (2 * ‖d x‖)
            ≤ Real.exp x * (2 * (max C 0 * Real.exp (-(3 / 4) * x))) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
          _ = 2 * max C 0 * (Real.exp x * Real.exp (-(3 / 4) * x)) := by ring
          _ = 2 * max C 0 * Real.exp ((1 / 4) * x) := by
              congr 1; rw [← Real.exp_add]; congr 1; ring
      · have hex : Tendsto (fun x : ℝ ↦ Real.exp ((1 / 4) * x)) atBot (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 4))
        simpa using hex.const_mul (2 * max C 0)
    have heq : ∀ x : ℝ, -(((Real.exp x : ℝ) : ℂ) * ((2 : ℂ) * d x)) = cm := fun x ↦ by
      rw [hrep x, hcp0, mul_zero, zero_sub]
      have hexp : ((Real.exp x : ℝ) : ℂ) * ((Real.exp (-x) : ℝ) : ℂ) = 1 := by
        exact_mod_cast (show Real.exp x * Real.exp (-x) = 1 by rw [← Real.exp_add]; simp)
      linear_combination cm * hexp
    exact tendsto_nhds_unique (by simpa only [heq] using tendsto_const_nhds) hlim
  intro x
  have h2 := hrep x
  rw [hcp0, hcm0, mul_zero, mul_zero, sub_self] at h2
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma contDiff_two_of_hasDerivAt {f f' f'' : ℝ → ℂ}
    (hd1 : ∀ x, HasDerivAt f (f' x) x)
    (hd2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hc2 : Continuous f'') :
    ContDiff ℝ 2 f := by
  have h2 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := by norm_num
  rw [h2, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hd1 x).differentiableAt, by simp, ?_⟩
  have h1 : deriv f = f' := funext fun x ↦ (hd1 x).deriv
  rw [h1, Nat.cast_one, contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hd2 x).differentiableAt, ?_⟩
  have h2' : deriv f' = f'' := funext fun x ↦ (hd2 x).deriv
  rw [h2']
  exact hc2

private lemma sech_mul_kdvGreenPhys_fourier_W0 {R : ℝ → ℂ} (hR_cont : Continuous R)
    (hR_even : ∀ x, R (-x) = R x) {B : ℝ} (hB : 0 ≤ B)
    (hR_bd : ∀ x, ‖R x‖ ≤ B * Real.exp (-(3 / 2) * |x|)) :
    let h : ℝ → ℂ := fun x ↦ (kdvSechSq x : ℂ) * kdvGreenPhys R x
    Integrable (fun k : ℝ ↦ (1 + |k|) ^ 0 • 𝓕 h k) volume ∧
    (∫ k : ℝ, (1 + |k|) ^ 0 * ‖𝓕 h k‖) ≤ 5500 * Real.pi * B ∧
    Integrable h volume ∧ Continuous h := by
  intro h
  set a := kdvGreenPhys R
  set a' := kdvGreenPhysDeriv R
  set a'' : ℝ → ℂ := fun x ↦ ((1 - 3 * kdvSechSq x : ℝ) : ℂ) * a x + R x
  set h' : ℝ → ℂ := fun x ↦
    ((-(kdvSechSq x * kdvTanh x) : ℝ) : ℂ) * a x + (kdvSechSq x : ℂ) * a' x
  set h'' : ℝ → ℂ := fun x ↦
    ((kdvSechSq x - (3 / 2) * kdvSechSq x ^ 2 : ℝ) : ℂ) * a x +
    (2 : ℂ) * ((-(kdvSechSq x * kdvTanh x) : ℝ) : ℂ) * a' x +
    (kdvSechSq x : ℂ) * a'' x
  have hd_h1 : ∀ x, HasDerivAt h (h' x) x := fun x ↦
    ((hasDerivAt_kdvSechSq x).ofReal_comp).mul (hasDerivAt_kdvGreenPhys hR_cont x)
  have hd_h2 : ∀ x, HasDerivAt h' (h'' x) x := fun x ↦ by
    have t1 := ((hasDerivAt_kdvSechSq_deriv x).ofReal_comp).mul
      (hasDerivAt_kdvGreenPhys hR_cont x)
    have t2 := ((hasDerivAt_kdvSechSq x).ofReal_comp).mul
      (hasDerivAt_kdvGreenPhysDeriv hR_cont x)
    refine (t1.add t2).congr_deriv ?_
    dsimp only [h'', a'']; ring
  have hc_s : Continuous kdvSechSq :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_kdvSechSq x).continuousAt
  have hc_t : Continuous kdvTanh :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_kdvTanh x).continuousAt
  have hc_a : Continuous a :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_kdvGreenPhys hR_cont x).continuousAt
  have hc_a' : Continuous a' :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_kdvGreenPhysDeriv hR_cont x).continuousAt
  have hc_h : Continuous h := (Complex.continuous_ofReal.comp hc_s).mul hc_a
  have hc_h' : Continuous h' :=
    ((Complex.continuous_ofReal.comp (hc_s.mul hc_t).neg).mul hc_a).add
      ((Complex.continuous_ofReal.comp hc_s).mul hc_a')
  have hc_h'' : Continuous h'' := by
    have hc_a'' : Continuous a'' :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul hc_s))).mul
        hc_a).add hR_cont
    exact (((Complex.continuous_ofReal.comp (hc_s.sub (continuous_const.mul (hc_s.pow 2)))).mul
      hc_a).add ((continuous_const.mul
        (Complex.continuous_ofReal.comp (hc_s.mul hc_t).neg)).mul hc_a')).add
      ((Complex.continuous_ofReal.comp hc_s).mul hc_a'')
  have hcd2 : ContDiff ℝ 2 h := contDiff_two_of_hasDerivAt hd_h1 hd_h2 hc_h''
  have ha_bd : ∀ x, ‖a x‖ ≤ 125 * B * Real.exp (-|x|) :=
    norm_kdvGreenPhys_le hR_cont hR_even hB hR_bd
  have ha'_bd : ∀ x, ‖a' x‖ ≤ 300 * B * Real.exp (-|x|) :=
    norm_kdvGreenPhysDeriv_le hR_cont hR_even hB hR_bd
  have ha''_bd : ∀ x, ‖a'' x‖ ≤ 251 * B * Real.exp (-|x|) := fun x ↦ by
    have h13 : |1 - 3 * kdvSechSq x| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [kdvSechSq_nonneg x, kdvSechSq_le_one x]
    have hexp : Real.exp (-(3 / 2) * |x|) ≤ Real.exp (-|x|) :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
    calc ‖a'' x‖
        ≤ ‖((1 - 3 * kdvSechSq x : ℝ) : ℂ) * a x‖ + ‖R x‖ := norm_add_le _ _
      _ = |1 - 3 * kdvSechSq x| * ‖a x‖ + ‖R x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * (125 * B * Real.exp (-|x|)) + B * Real.exp (-(3 / 2) * |x|) :=
          add_le_add (mul_le_mul h13 (ha_bd x) (norm_nonneg _) zero_le_two) (hR_bd x)
      _ ≤ 2 * (125 * B * Real.exp (-|x|)) + B * Real.exp (-|x|) := by nlinarith
      _ = 251 * B * Real.exp (-|x|) := by ring
  have hh0_bd : ∀ x, ‖h x‖ ≤ 500 * B * Real.exp (-(2 * |x|)) := fun x ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kdvSechSq_nonneg x)]
    calc kdvSechSq x * ‖a x‖
        ≤ (4 * Real.exp (-|x|)) * (125 * B * Real.exp (-|x|)) :=
          mul_le_mul (kdvSechSq_le_four_exp x) (ha_bd x) (norm_nonneg _) (by positivity)
      _ = 500 * B * (Real.exp (-|x|) * Real.exp (-|x|)) := by ring
      _ = 500 * B * Real.exp (-(2 * |x|)) := by congr 1; rw [← Real.exp_add]; congr 1; ring
  have hh1_bd : ∀ x, ‖h' x‖ ≤ 1700 * B * Real.exp (-(2 * |x|)) := fun x ↦ by
    have hst : |-(kdvSechSq x * kdvTanh x)| ≤ 4 * Real.exp (-|x|) := by
      rw [abs_neg, abs_mul, abs_of_nonneg (kdvSechSq_nonneg x)]
      calc kdvSechSq x * |kdvTanh x| ≤ kdvSechSq x * 1 :=
            mul_le_mul_of_nonneg_left (abs_kdvTanh_le_one x) (kdvSechSq_nonneg x)
        _ ≤ 4 * Real.exp (-|x|) := by linarith [kdvSechSq_le_four_exp x]
    calc ‖h' x‖
        ≤ ‖((-(kdvSechSq x * kdvTanh x) : ℝ) : ℂ) * a x‖ + ‖(kdvSechSq x : ℂ) * a' x‖ :=
          norm_add_le _ _
      _ = |-(kdvSechSq x * kdvTanh x)| * ‖a x‖ + kdvSechSq x * ‖a' x‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (kdvSechSq_nonneg x)]
      _ ≤ (4 * Real.exp (-|x|)) * (125 * B * Real.exp (-|x|)) +
            (4 * Real.exp (-|x|)) * (300 * B * Real.exp (-|x|)) :=
          add_le_add (mul_le_mul hst (ha_bd x) (norm_nonneg _) (by positivity))
            (mul_le_mul (kdvSechSq_le_four_exp x) (ha'_bd x) (norm_nonneg _) (by positivity))
      _ = 1700 * B * (Real.exp (-|x|) * Real.exp (-|x|)) := by ring
      _ = 1700 * B * Real.exp (-(2 * |x|)) := by congr 1; rw [← Real.exp_add]; congr 1; ring
  have hh2_bd : ∀ x, ‖h'' x‖ ≤ 5000 * B * Real.exp (-(2 * |x|)) := fun x ↦ by
    have hs2 : |kdvSechSq x - (3 / 2) * kdvSechSq x ^ 2| ≤ 10 * Real.exp (-|x|) := by
      have hsnn := kdvSechSq_nonneg x
      have hs1 := kdvSechSq_le_one x
      calc |kdvSechSq x - (3 / 2) * kdvSechSq x ^ 2|
          ≤ |kdvSechSq x| + |(3 / 2) * kdvSechSq x ^ 2| := abs_sub _ _
        _ = kdvSechSq x + (3 / 2) * kdvSechSq x ^ 2 := by
            rw [abs_of_nonneg hsnn, abs_of_nonneg (by positivity)]
        _ ≤ kdvSechSq x + (3 / 2) * kdvSechSq x := by nlinarith
        _ ≤ 10 * Real.exp (-|x|) := by linarith [kdvSechSq_le_four_exp x]
    have hst : |-(kdvSechSq x * kdvTanh x)| ≤ 4 * Real.exp (-|x|) := by
      rw [abs_neg, abs_mul, abs_of_nonneg (kdvSechSq_nonneg x)]
      calc kdvSechSq x * |kdvTanh x| ≤ kdvSechSq x * 1 :=
            mul_le_mul_of_nonneg_left (abs_kdvTanh_le_one x) (kdvSechSq_nonneg x)
        _ ≤ 4 * Real.exp (-|x|) := by linarith [kdvSechSq_le_four_exp x]
    have h1 := norm_add_le
      (((kdvSechSq x - (3 / 2) * kdvSechSq x ^ 2 : ℝ) : ℂ) * a x +
        (2 : ℂ) * ((-(kdvSechSq x * kdvTanh x) : ℝ) : ℂ) * a' x)
      ((kdvSechSq x : ℂ) * a'' x)
    have h2 := norm_add_le
      (((kdvSechSq x - (3 / 2) * kdvSechSq x ^ 2 : ℝ) : ℂ) * a x)
      ((2 : ℂ) * ((-(kdvSechSq x * kdvTanh x) : ℝ) : ℂ) * a' x)
    have ht1 : ‖((kdvSechSq x - (3 / 2) * kdvSechSq x ^ 2 : ℝ) : ℂ) * a x‖ ≤
        1250 * B * Real.exp (-(2 * |x|)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (10 * Real.exp (-|x|)) * (125 * B * Real.exp (-|x|)) :=
            mul_le_mul hs2 (ha_bd x) (norm_nonneg _) (by positivity)
        _ = 1250 * B * (Real.exp (-|x|) * Real.exp (-|x|)) := by ring
        _ = 1250 * B * Real.exp (-(2 * |x|)) := by congr 1; rw [← Real.exp_add]; congr 1; ring
    have ht2 : ‖(2 : ℂ) * ((-(kdvSechSq x * kdvTanh x) : ℝ) : ℂ) * a' x‖ ≤
        2400 * B * Real.exp (-(2 * |x|)) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (2 * (4 * Real.exp (-|x|))) * (300 * B * Real.exp (-|x|)) :=
            mul_le_mul (by linarith) (ha'_bd x) (norm_nonneg _) (by positivity)
        _ = 2400 * B * (Real.exp (-|x|) * Real.exp (-|x|)) := by ring
        _ = 2400 * B * Real.exp (-(2 * |x|)) := by congr 1; rw [← Real.exp_add]; congr 1; ring
    have ht3 : ‖(kdvSechSq x : ℂ) * a'' x‖ ≤ 1004 * B * Real.exp (-(2 * |x|)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kdvSechSq_nonneg x)]
      calc _ ≤ (4 * Real.exp (-|x|)) * (251 * B * Real.exp (-|x|)) :=
            mul_le_mul (kdvSechSq_le_four_exp x) (ha''_bd x) (norm_nonneg _) (by positivity)
        _ = 1004 * B * (Real.exp (-|x|) * Real.exp (-|x|)) := by ring
        _ = 1004 * B * Real.exp (-(2 * |x|)) := by congr 1; rw [← Real.exp_add]; congr 1; ring
    have hexp_pos : 0 ≤ B * Real.exp (-(2 * |x|)) := by positivity
    dsimp only [h'']; linarith
  have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (-(2 * |x|))) volume :=
    TauCeti.integrable_exp_neg_mul_abs zero_lt_two
  have hexp_val : ∫ x : ℝ, Real.exp (-(2 * |x|)) = 1 := by
    rw [TauCeti.integral_exp_neg_mul_abs zero_lt_two, div_self two_ne_zero]
  have hint_h : Integrable h volume :=
    (hexp_int.const_mul (500 * B)).mono' hc_h.aestronglyMeasurable (ae_of_all _ hh0_bd)
  have hiter_int : ∀ n ≤ 2, Integrable (iteratedFDeriv ℝ n h) volume := by
    intro n hn
    have hcont_n : Continuous (iteratedFDeriv ℝ n h) :=
      hcd2.continuous_iteratedFDeriv (by exact_mod_cast hn)
    have hdom_n : ∀ x, ‖iteratedFDeriv ℝ n h x‖ ≤ 5000 * B * Real.exp (-(2 * |x|)) := fun x ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      interval_cases n
      · rw [iteratedDeriv_zero]
        have h0 := hh0_bd x
        have hnn : 0 ≤ B * Real.exp (-(2 * |x|)) := by positivity
        linarith
      · rw [iteratedDeriv_one, (hd_h1 x).deriv]
        have h1 := hh1_bd x
        have hnn : 0 ≤ B * Real.exp (-(2 * |x|)) := by positivity
        linarith
      · have hd1_eq : deriv h = h' := funext fun t ↦ (hd_h1 t).deriv
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_eq, (hd_h2 x).deriv]
        exact hh2_bd x
    exact (hexp_int.const_mul (5000 * B)).mono' hcont_n.aestronglyMeasurable (ae_of_all _ hdom_n)
  have hI0 : ∫ x : ℝ, ‖iteratedFDeriv ℝ 0 h x‖ ≤ 500 * B := by
    calc ∫ x : ℝ, ‖iteratedFDeriv ℝ 0 h x‖
        ≤ ∫ x : ℝ, 500 * B * Real.exp (-(2 * |x|)) :=
          integral_mono (hiter_int 0 (by omega)).norm (hexp_int.const_mul _) fun x ↦ by
            rw [norm_iteratedFDeriv_zero]; exact hh0_bd x
      _ = 500 * B * ∫ x : ℝ, Real.exp (-(2 * |x|)) := integral_const_mul _ _
      _ = 500 * B := by rw [hexp_val, mul_one]
  have hI2 : ∫ x : ℝ, ‖iteratedFDeriv ℝ 2 h x‖ ≤ 5000 * B := by
    calc ∫ x : ℝ, ‖iteratedFDeriv ℝ 2 h x‖
        ≤ ∫ x : ℝ, 5000 * B * Real.exp (-(2 * |x|)) :=
          integral_mono (hiter_int 2 le_rfl).norm (hexp_int.const_mul _) fun x ↦ by
            rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one]
            have hd1_eq : deriv h = h' := funext fun t ↦ (hd_h1 t).deriv
            rw [hd1_eq, (hd_h2 x).deriv]
            exact hh2_bd x
      _ = 5000 * B * ∫ x : ℝ, Real.exp (-(2 * |x|)) := integral_const_mul _ _
      _ = 5000 * B := by rw [hexp_val, mul_one]
  have hF_bd : ∀ k : ℝ, ‖𝓕 h k‖ ≤ (5500 * B) * (1 + k ^ 2)⁻¹ := fun k ↦ by
    have h0 := TauCeti.pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv (N := 0)
      (fun _ hn ↦ (Nat.not_lt_zero _ hn).elim) (fun n hn ↦ hiter_int n (by omega)) k
    simp only [pow_zero, one_mul] at h0
    have h2 := TauCeti.pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv (N := 2)
      (fun n hn ↦ hcd2.differentiable_iteratedFDeriv (by exact_mod_cast hn))
      (fun n hn ↦ hiter_int n hn) k
    simp only [Real.norm_eq_abs] at h2
    have h4pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
    have hk2 : k ^ 2 * ‖𝓕 h k‖ ≤ (2 * Real.pi * |k|) ^ 2 * ‖𝓕 h k‖ := by
      have : k ^ 2 ≤ (2 * Real.pi * |k|) ^ 2 := by
        rw [mul_pow, sq_abs]
        nlinarith [sq_nonneg k]
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    have hpos : 0 < 1 + k ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    calc ‖𝓕 h k‖ * (1 + k ^ 2) = ‖𝓕 h k‖ + k ^ 2 * ‖𝓕 h k‖ := by ring
      _ ≤ 500 * B + 5000 * B := add_le_add (h0.trans hI0) (hk2.trans (h2.trans hI2))
      _ = 5500 * B := by ring
  have hcont_F : Continuous (𝓕 h) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hint_h
  have hdom_F : Integrable (fun k : ℝ ↦ (5500 * B) * (1 + k ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul (5500 * B)
  have hint_F : Integrable (fun k : ℝ ↦ (1 + |k|) ^ 0 • 𝓕 h k) volume := by
    refine hdom_F.mono' ?_ (ae_of_all _ fun k ↦ by simpa only [pow_zero, one_smul] using hF_bd k)
    simpa only [pow_zero, one_smul] using hcont_F.aestronglyMeasurable
  have hnorm_F : ∫ k : ℝ, (1 + |k|) ^ 0 * ‖𝓕 h k‖ ≤ 5500 * Real.pi * B := by
    calc ∫ k : ℝ, (1 + |k|) ^ 0 * ‖𝓕 h k‖
        = ∫ k : ℝ, ‖𝓕 h k‖ := by simp
      _ ≤ ∫ k : ℝ, (5500 * B) * (1 + k ^ 2)⁻¹ :=
          integral_mono (by simpa using hint_F.norm) hdom_F hF_bd
      _ = (5500 * B) * ∫ k : ℝ, (1 + k ^ 2)⁻¹ := integral_const_mul _ _
      _ = (5500 * B) * Real.pi := by rw [integral_univ_inv_one_add_sq]
      _ = 5500 * Real.pi * B := by ring
  exact ⟨hint_F, hnorm_F, hint_h, hc_h⟩

/-- Fourier multiplier $((2\pi i k)^2 - 1)^{-1}$ for the unshifted KdV operator $a'' - a$. -/
noncomputable def kdvMult0 (k : ℝ) : ℂ :=
  ((2 * Real.pi * Complex.I * (k : ℂ)) ^ 2 - 1)⁻¹

/-- Fourier multiplier $((2\pi i k - 3/4)^2 - 1)^{-1}$ for the $\sigma = 3/4$-shifted KdV
operator. -/
noncomputable def kdvMult34 (k : ℝ) : ℂ :=
  ((2 * Real.pi * Complex.I * (k : ℂ) - (3 / 4 : ℂ)) ^ 2 - 1)⁻¹

private lemma norm_kdvMult0_mul_le (k : ℝ) : ‖kdvMult0 k‖ * (1 + |k|) ^ 2 ≤ 2 := by
  have hden : (2 * Real.pi * Complex.I * (k : ℂ)) ^ 2 - 1 =
      ((-((2 * Real.pi * k) ^ 2 + 1) : ℝ) : ℂ) := by
    apply Complex.ext; · simp [sq]; ring
    · simp [sq]
  rw [kdvMult0, hden, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi * k) ^ 2 + 1)]
  rw [inv_mul_le_iff₀ (by positivity)]
  have h4pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
  have hsq : (1 + |k|) ^ 2 ≤ 2 * (1 + k ^ 2) := by
    have : 0 ≤ (1 - |k|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs k]
  have hle : 1 + k ^ 2 ≤ (2 * Real.pi * k) ^ 2 + 1 := by
    rw [mul_pow]; nlinarith [sq_nonneg k]
  linarith

private lemma norm_kdvMult34_mul_le (k : ℝ) : ‖kdvMult34 k‖ * (1 + |k|) ^ 2 ≤ 5 := by
  set z : ℂ := (2 * Real.pi * Complex.I * (k : ℂ) - (3 / 4 : ℂ)) ^ 2 - 1
  have hz_re : z.re = -((2 * Real.pi * k) ^ 2 + 7 / 16) := by
    dsimp only [z]; simp [sq]; ring
  have hre_pos : 0 < (2 * Real.pi * k) ^ 2 + 7 / 16 := by positivity
  have hz_norm : (2 * Real.pi * k) ^ 2 + 7 / 16 ≤ ‖z‖ := by
    calc (2 * Real.pi * k) ^ 2 + 7 / 16 = |z.re| := by rw [hz_re, abs_neg, abs_of_pos hre_pos]
      _ ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hz_pos : 0 < ‖z‖ := hre_pos.trans_le hz_norm
  rw [kdvMult34, norm_inv, inv_mul_le_iff₀ hz_pos]
  have h4pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
  have hsq : (1 + |k|) ^ 2 ≤ 2 * (1 + k ^ 2) := by
    have : 0 ≤ (1 - |k|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs k]
  have hle : (7 / 16) * (1 + k ^ 2) ≤ (2 * Real.pi * k) ^ 2 + 7 / 16 := by
    rw [mul_pow]; nlinarith [sq_nonneg k]
  nlinarith

private lemma continuous_kdvMult0 : Continuous kdvMult0 := by
  refine Continuous.inv₀ (by fun_prop) fun k ↦ ?_
  intro h
  have hden : (2 * Real.pi * Complex.I * (k : ℂ)) ^ 2 - 1 =
      ((-((2 * Real.pi * k) ^ 2 + 1) : ℝ) : ℂ) := by
    apply Complex.ext; · simp [sq]; ring
    · simp [sq]
  rw [hden] at h
  have : -((2 * Real.pi * k) ^ 2 + 1) = 0 := Complex.ofReal_eq_zero.mp h
  nlinarith [sq_nonneg (2 * Real.pi * k)]

private lemma continuous_kdvMult34 : Continuous kdvMult34 := by
  refine Continuous.inv₀ (by fun_prop) fun k ↦ ?_
  intro h
  have hre : ((2 * Real.pi * Complex.I * (k : ℂ) - (3 / 4 : ℂ)) ^ 2 - 1).re =
      -((2 * Real.pi * k) ^ 2 + 7 / 16) := by
    simp [sq]; ring
  rw [h, Complex.zero_re] at hre
  nlinarith [sq_nonneg (2 * Real.pi * k)]

/-- Unshifted KdV resolvent boost `W_m(ℂ) →L[ℂ] W_{m+2}(ℂ)` dividing by `(2π i k)^2 - 1`. -/
noncomputable def kdvBoost0 (m : ℕ) : WeightedFourier ℂ m →L[ℂ] WeightedFourier ℂ (m + 2) :=
  wfScalarBoost kdvMult0 continuous_kdvMult0.aestronglyMeasurable 2 zero_le_two norm_kdvMult0_mul_le

/-- $\sigma = 3/4$-shifted KdV resolvent boost `W_m(ℂ) →L[ℂ] W_{m+2}(ℂ)` dividing by
`(2π i k - 3/4)^2 - 1`. -/
noncomputable def kdvBoost34 (m : ℕ) : WeightedFourier ℂ m →L[ℂ] WeightedFourier ℂ (m + 2) :=
  wfScalarBoost kdvMult34 continuous_kdvMult34.aestronglyMeasurable 5 (by norm_num)
    norm_kdvMult34_mul_le

private lemma kdvBoost0_ode {m : ℕ} (f : WeightedFourier ℂ m) (x : ℝ) :
    let u := wfInv (kdvBoost0 m f)
    HasDerivAt u (wfInv (wfMulFreq (m + 1) (kdvBoost0 m f)) x) x ∧
    HasDerivAt (wfInv (wfMulFreq (m + 1) (kdvBoost0 m f)))
      (u x + wfInv f x) x := by
  intro u
  have hd1 := hasDerivAt_wfInv (kdvBoost0 m f) x
  have hd2 := hasDerivAt_wfInv (wfMulFreq (m + 1) (kdvBoost0 m f)) x
  refine ⟨hd1, hd2.congr_deriv ?_⟩
  have hwf : wfMulFreq m (wfMulFreq (m + 1) (kdvBoost0 m f)) -
      wfEmbed (by omega : m ≤ m + 2) (kdvBoost0 m f) = f := by
    refine wf_ext_ae ?_
    filter_upwards [wf_sub_ae (wfMulFreq m (wfMulFreq (m + 1) (kdvBoost0 m f)))
        (wfEmbed (by omega : m ≤ m + 2) (kdvBoost0 m f)),
      wfMulFreq_ae_eq (wfMulFreq (m + 1) (kdvBoost0 m f)),
      wfMulFreq_ae_eq (kdvBoost0 m f), wfEmbed_ae_eq (by omega : m ≤ m + 2) (kdvBoost0 m f),
      wfScalarBoost_ae_eq kdvMult0 continuous_kdvMult0.aestronglyMeasurable 2 zero_le_two
        norm_kdvMult0_mul_le f] with k hsub h1 h2 he hb
    change (wfMulFreq m (wfMulFreq (m + 1) (kdvBoost0 m f)) -
      wfEmbed (by omega : m ≤ m + 2) (kdvBoost0 m f)) k = f k
    rw [hsub, h1, h2, he]
    change (2 * Real.pi * Complex.I * (k : ℂ)) • ((2 * Real.pi * Complex.I * (k : ℂ)) •
      kdvBoost0 m f k) - kdvBoost0 m f k = f k
    have hb' : kdvBoost0 m f k = kdvMult0 k • f k := hb
    rw [hb', smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hne : (2 * Real.pi * Complex.I * (k : ℂ)) ^ 2 - 1 ≠ 0 := by
      intro h0
      have hden : (2 * Real.pi * Complex.I * (k : ℂ)) ^ 2 - 1 =
          ((-((2 * Real.pi * k) ^ 2 + 1) : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [sq]; ring
        · simp [sq]
      rw [hden] at h0
      have : -((2 * Real.pi * k) ^ 2 + 1) = 0 := Complex.ofReal_eq_zero.mp h0
      nlinarith [sq_nonneg (2 * Real.pi * k)]
    rw [kdvMult0]
    have hfac : (2 * Real.pi * Complex.I * (k : ℂ)) *
        ((2 * Real.pi * Complex.I * (k : ℂ)) *
          (((2 * Real.pi * Complex.I * (k : ℂ)) ^ 2 - 1)⁻¹ * f k)) -
        (((2 * Real.pi * Complex.I * (k : ℂ)) ^ 2 - 1)⁻¹ * f k) =
        (((2 * Real.pi * Complex.I * (k : ℂ)) ^ 2 - 1) *
          ((2 * Real.pi * Complex.I * (k : ℂ)) ^ 2 - 1)⁻¹) * f k := by ring
    rw [hfac, mul_inv_cancel₀ hne, one_mul]
  have hinv := congrArg (fun g ↦ wfInv g x) hwf
  rw [wfInv_sub, wfInv_embed] at hinv
  linear_combination hinv

private lemma kdvBoost34_ode {m : ℕ} (f : WeightedFourier ℂ m) (x : ℝ) :
    let v := wfInv (kdvBoost34 m f)
    let v' := wfInv (wfMulFreq (m + 1) (kdvBoost34 m f))
    let u : ℝ → ℂ := fun t ↦ ((Real.exp (-(3 / 4) * t) : ℝ) : ℂ) * v t
    let u' : ℝ → ℂ := fun t ↦
      ((Real.exp (-(3 / 4) * t) : ℝ) : ℂ) * (v' t - (3 / 4 : ℂ) * v t)
    HasDerivAt u (u' x) x ∧
    HasDerivAt u' (u x + ((Real.exp (-(3 / 4) * x) : ℝ) : ℂ) * wfInv f x) x := by
  intro v v' u u'
  have hd1 := hasDerivAt_wfInv (kdvBoost34 m f) x
  have hd2 := hasDerivAt_wfInv (wfMulFreq (m + 1) (kdvBoost34 m f)) x
  set t1 := wfMulFreq m (wfMulFreq (m + 1) (kdvBoost34 m f))
  set t2 := (3 / 2 : ℂ) • wfEmbed (by omega : m ≤ m + 1) (wfMulFreq (m + 1) (kdvBoost34 m f))
  set t3 := (7 / 16 : ℂ) • wfEmbed (by omega : m ≤ m + 2) (kdvBoost34 m f)
  have hwf : t1 - t2 - t3 = f := by
    refine wf_ext_ae ?_
    filter_upwards [wf_sub_ae (t1 - t2) t3, wf_sub_ae t1 t2,
      wf_smul_ae (3 / 2 : ℂ) (wfEmbed (by omega : m ≤ m + 1) (wfMulFreq (m + 1) (kdvBoost34 m f))),
      wf_smul_ae (7 / 16 : ℂ) (wfEmbed (by omega : m ≤ m + 2) (kdvBoost34 m f)),
      wfMulFreq_ae_eq (wfMulFreq (m + 1) (kdvBoost34 m f)),
      wfMulFreq_ae_eq (kdvBoost34 m f),
      wfEmbed_ae_eq (by omega : m ≤ m + 1) (wfMulFreq (m + 1) (kdvBoost34 m f)),
      wfEmbed_ae_eq (by omega : m ≤ m + 2) (kdvBoost34 m f),
      wfScalarBoost_ae_eq kdvMult34 continuous_kdvMult34.aestronglyMeasurable 5 (by norm_num)
        norm_kdvMult34_mul_le f] with k hs1 hs2 hsm1 hsm2 h1 h2 he1 he2 hb
    rw [hs1, hs2]
    dsimp only [t1, t2, t3]
    rw [hsm1, hsm2, h1, he1, h2, he2]
    have hb' : kdvBoost34 m f k = kdvMult34 k • f k := hb
    rw [hb', smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hne : (2 * Real.pi * Complex.I * (k : ℂ) - (3 / 4 : ℂ)) ^ 2 - 1 ≠ 0 := by
      intro h0
      have hre : ((2 * Real.pi * Complex.I * (k : ℂ) - (3 / 4 : ℂ)) ^ 2 - 1).re =
          -((2 * Real.pi * k) ^ 2 + 7 / 16) := by
        simp [sq]; ring
      rw [h0, Complex.zero_re] at hre
      nlinarith [sq_nonneg (2 * Real.pi * k)]
    rw [kdvMult34]
    have hfac : (2 * Real.pi * Complex.I * (k : ℂ)) *
        ((2 * Real.pi * Complex.I * (k : ℂ)) *
          (((2 * Real.pi * Complex.I * (k : ℂ) - 3 / 4) ^ 2 - 1)⁻¹ * f k)) -
        3 / 2 * ((2 * Real.pi * Complex.I * (k : ℂ)) *
          (((2 * Real.pi * Complex.I * (k : ℂ) - 3 / 4) ^ 2 - 1)⁻¹ * f k)) -
        7 / 16 * (((2 * Real.pi * Complex.I * (k : ℂ) - 3 / 4) ^ 2 - 1)⁻¹ * f k) =
        (((2 * Real.pi * Complex.I * (k : ℂ) - 3 / 4) ^ 2 - 1) *
          ((2 * Real.pi * Complex.I * (k : ℂ) - 3 / 4) ^ 2 - 1)⁻¹) * f k := by ring
    rw [hfac, mul_inv_cancel₀ hne, one_mul]
  have hinv := congrArg (fun g ↦ wfInv g x) hwf
  dsimp only [t1, t2, t3] at hinv
  rw [wfInv_sub, wfInv_sub, wfInv_smul, wfInv_smul, wfInv_embed, wfInv_embed] at hinv
  simp only [smul_eq_mul] at hinv
  have hexp : HasDerivAt (fun t : ℝ ↦ ((Real.exp (-(3 / 4) * t) : ℝ) : ℂ))
      ((-(3 / 4 : ℂ)) * ((Real.exp (-(3 / 4) * x) : ℝ) : ℂ)) x := by
    have h : HasDerivAt (fun t : ℝ ↦ Real.exp (-(3 / 4) * t))
        (-(3 / 4) * Real.exp (-(3 / 4) * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-(3 / 4 : ℝ))).exp
    refine h.ofReal_comp.congr_deriv ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
  constructor
  · refine (hexp.mul hd1).congr_deriv ?_
    dsimp only [u', v, v']; ring
  · refine (hexp.mul (hd2.sub (hd1.const_mul (3 / 4 : ℂ)))).congr_deriv ?_
    simp only [u, v, Pi.sub_apply]
    linear_combination ((Real.exp (-(3 / 4) * x) : ℝ) : ℂ) * hinv

private lemma wfInv_even_decay {R₀ R₃₂ : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x) (x : ℝ) :
    ‖wfInv R₀ x‖ ≤ ‖R₃₂‖ * Real.exp (-(3 / 2) * |x|) := by
  have hev : ∀ t, wfInv R₀ (-t) = wfInv R₀ t := fun t ↦ by
    rw [← wfInv_wfReflect, heven]
  suffices hpos : ∀ t : ℝ, 0 ≤ t → ‖wfInv R₀ t‖ ≤ ‖R₃₂‖ * Real.exp (-(3 / 2) * t) by
    rcases le_total 0 x with hx | hx
    · simpa only [abs_of_nonneg hx] using hpos x hx
    · rw [← hev x, abs_of_nonpos hx]
      exact hpos (-x) (neg_nonneg.mpr hx)
  intro t ht
  have h := hcons t
  have hmul := congrArg (fun z ↦ ((Real.exp (-(3 / 2) * t) : ℝ) : ℂ) * z) h
  have hexp : ((Real.exp (-(3 / 2) * t) : ℝ) : ℂ) * ((Real.exp ((3 / 2) * t) : ℝ) : ℂ) = 1 := by
    exact_mod_cast (show Real.exp (-(3 / 2) * t) * Real.exp ((3 / 2) * t) = 1 by
      rw [← Real.exp_add]; simp)
  have heq : wfInv R₀ t = ((Real.exp (-(3 / 2) * t) : ℝ) : ℂ) * wfInv R₃₂ t := by
    rw [hmul, ← mul_assoc, hexp, one_mul]
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_wfInv_le R₃₂ t) (Real.exp_nonneg _)

private lemma kdvGreenH0_data {R₀ R₃₂ : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x) :
    let g : ℝ → ℂ := fun t ↦ (kdvSechSq t : ℂ) * kdvGreenPhys (wfInv R₀) t
    Integrable (fun k : ℝ ↦ (1 + |k|) ^ 0 • 𝓕 g k) volume ∧
      (∫ k : ℝ, (1 + |k|) ^ 0 * ‖𝓕 g k‖) ≤ 5500 * Real.pi * ‖R₃₂‖ ∧
      Integrable g volume ∧ Continuous g :=
  sech_mul_kdvGreenPhys_fourier_W0 (contDiff_wfInv R₀).continuous
    (fun t ↦ by rw [← wfInv_wfReflect, heven]) (norm_nonneg R₃₂) (wfInv_even_decay heven hcons)

private noncomputable def kdvGreenH0 {R₀ R₃₂ : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x) :
    WeightedFourier ℂ 0 :=
  wfOfIntegrable (m := 0) (kdvGreenH0_data heven hcons).1

/-- Intermediate $W_2(\mathbb{C})$ step of the two-step KdV Fourier bootstrap. -/
private noncomputable def kdvGreenW2 {R₀ R₃₂ : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x) :
    WeightedFourier ℂ 2 :=
  kdvBoost0 0 (wfEmbed (by omega : 0 ≤ 2) R₀ - (3 : ℂ) • kdvGreenH0 heven hcons)

private lemma wfInv_kdvGreenW2 {R₀ R₃₂ : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x) (x : ℝ) :
    wfInv (kdvGreenW2 heven hcons) x = kdvGreenPhys (wfInv R₀) x := by
  have hR_cont : Continuous (wfInv R₀) := (contDiff_wfInv R₀).continuous
  have hW0 := kdvGreenH0_data heven hcons
  let h0 : WeightedFourier ℂ 0 := kdvGreenH0 heven hcons
  have hh0_inv : ∀ t, wfInv h0 t = (kdvSechSq t : ℂ) * kdvGreenPhys (wfInv R₀) t := fun t ↦ by
    dsimp only [h0, kdvGreenH0]
    rw [wfInv_ofIntegrable]
    have hintF : Integrable (𝓕 (fun y ↦ (kdvSechSq y : ℂ) * kdvGreenPhys (wfInv R₀) y)) volume :=
      (wf_integrable h0).congr (wfOfIntegrable_ae_eq hW0.1)
    exact congrFun (hW0.2.2.2.fourierInv_fourier_eq hW0.2.2.1 hintF) t
  set f0 : WeightedFourier ℂ 0 := wfEmbed (by omega : 0 ≤ 2) R₀ - (3 : ℂ) • h0
  have hd_u := fun t ↦ kdvBoost0_ode f0 t
  set d : ℝ → ℂ := fun t ↦ wfInv (kdvGreenW2 heven hcons) t - kdvGreenPhys (wfInv R₀) t
  set d' : ℝ → ℂ := fun t ↦
    wfInv (wfMulFreq 1 (kdvGreenW2 heven hcons)) t - kdvGreenPhysDeriv (wfInv R₀) t
  have hd1 : ∀ t, HasDerivAt d (d' t) t := fun t ↦
    (hd_u t).1.sub (hasDerivAt_kdvGreenPhys hR_cont t)
  have hd2 : ∀ t, HasDerivAt d' (d t) t := fun t ↦ by
    refine ((hd_u t).2.sub (hasDerivAt_kdvGreenPhysDeriv hR_cont t)).congr_deriv ?_
    have hEq : kdvGreenW2 heven hcons = kdvBoost0 0 f0 := rfl
    dsimp only [d]
    rw [hEq]
    dsimp only [f0]
    rw [wfInv_sub, wfInv_embed, wfInv_smul, hh0_inv t, smul_eq_mul]
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hC_bd : ∀ t, ‖d t‖ ≤ ‖kdvGreenW2 heven hcons‖ + 125 * ‖R₃₂‖ := fun t ↦ by
    have h1 := norm_wfInv_le (kdvGreenW2 heven hcons) t
    have h2 := norm_kdvGreenPhys_le hR_cont (fun y ↦ by rw [← wfInv_wfReflect, heven])
      (norm_nonneg R₃₂) (wfInv_even_decay heven hcons) t
    have hexp : Real.exp (-|t|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg t])
    calc ‖d t‖ ≤ ‖wfInv (kdvGreenW2 heven hcons) t‖ + ‖kdvGreenPhys (wfInv R₀) t‖ :=
          norm_sub_le _ _
      _ ≤ ‖kdvGreenW2 heven hcons‖ + 125 * ‖R₃₂‖ * 1 := by
          nlinarith [norm_nonneg R₃₂]
      _ = ‖kdvGreenW2 heven hcons‖ + 125 * ‖R₃₂‖ := by ring
  have hzero := eq_zero_of_second_deriv_eq hd1 hd2 (fun t _ ↦ hC_bd t)
    (fun t ht ↦ (hC_bd t).trans (by
      have h1 : 1 ≤ Real.exp (-(3 / 4) * t) := Real.one_le_exp (by linarith)
      have hnn : 0 ≤ ‖kdvGreenW2 heven hcons‖ + 125 * ‖R₃₂‖ := by positivity
      nlinarith)) x
  exact sub_eq_zero.mp hzero

private lemma norm_kdvGreenW2_le {R₀ R₃₂ : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x) :
    ‖kdvGreenW2 heven hcons‖ ≤ 2 * ‖R₀‖ + 33000 * Real.pi * ‖R₃₂‖ := by
  have hh0_norm : ‖kdvGreenH0 heven hcons‖ ≤ 5500 * Real.pi * ‖R₃₂‖ := by
    unfold kdvGreenH0
    rw [wfOfIntegrable_norm]
    exact (kdvGreenH0_data heven hcons).2.1
  unfold kdvGreenW2
  calc ‖kdvBoost0 0 (wfEmbed (by omega : 0 ≤ 2) R₀ - (3 : ℂ) • kdvGreenH0 heven hcons)‖
      ≤ 2 * ‖wfEmbed (by omega : 0 ≤ 2) R₀ - (3 : ℂ) • kdvGreenH0 heven hcons‖ :=
        norm_wfScalarBoost_le _ _ 2 zero_le_two norm_kdvMult0_mul_le _
    _ ≤ 2 * (‖wfEmbed (by omega : 0 ≤ 2) R₀‖ + ‖(3 : ℂ) • kdvGreenH0 heven hcons‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) zero_le_two
    _ ≤ 2 * (‖R₀‖ + 3 * (5500 * Real.pi * ‖R₃₂‖)) := by
        rw [norm_smul, Complex.norm_ofNat]
        nlinarith [norm_wfEmbed_le (by omega : 0 ≤ 2) R₀]
    _ = 2 * ‖R₀‖ + 33000 * Real.pi * ‖R₃₂‖ := by ring

/-- Unshifted $W_4(\mathbb{C})$ KdV Green's operator output for an even weight-consistent pair
`(R₀, R₃₂) ∈ W_2(ℂ)^2`. -/
noncomputable def kdvGreenW0 {R₀ R₃₂ : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x) :
    WeightedFourier ℂ 4 :=
  kdvBoost0 2 (R₀ - (3 : ℂ) • wfMul (kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 2)
    (kdvGreenW2 heven hcons))

/-- $\sigma = 3/4$-shifted $W_4(\mathbb{C})$ KdV Green's operator output for an even
weight-consistent pair `(R₀, R₃₂) ∈ W_2(ℂ)^2`. -/
noncomputable def kdvGreenW34 {R₀ R₃₂ : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x) :
    WeightedFourier ℂ 4 :=
  kdvBoost34 2
    (wfMul (weightedSechW (by norm_num : |(0 : ℝ)| < 3 / 4) 2) (R₀ + R₃₂) -
      (3 : ℂ) • wfMul (kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 2)
        (kdvGreenW2 heven hcons))

/-- Universal operator bound constant for `(kdvGreenW0, kdvGreenW34)`. -/
noncomputable def kdvGreenConst : ℝ :=
  let cs0 := ‖kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 2‖
  let cs34 := ‖kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 2‖
  let csh := ‖weightedSechW (by norm_num : |(0 : ℝ)| < 3 / 4) 2‖
  2 + 5 * csh + (6 * cs0 + 15 * cs34) * (2 + 33000 * Real.pi)

lemma kdvGreenConst_pos : 0 < kdvGreenConst := by
  unfold kdvGreenConst
  have h1 : 0 ≤ ‖kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 2‖ := norm_nonneg _
  have h2 : 0 ≤ ‖kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 2‖ := norm_nonneg _
  have h3 : 0 ≤ ‖weightedSechW (by norm_num : |(0 : ℝ)| < 3 / 4) 2‖ := norm_nonneg _
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem wfInv_kdvGreenW0 {R₀ R₃₂ : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x) (x : ℝ) :
    wfInv (kdvGreenW0 heven hcons) x = kdvGreenPhys (wfInv R₀) x := by
  have hR_cont : Continuous (wfInv R₀) := (contDiff_wfInv R₀).continuous
  have hR_even : ∀ t, wfInv R₀ (-t) = wfInv R₀ t := fun t ↦ by rw [← wfInv_wfReflect, heven]
  have hR_bd : ∀ t, ‖wfInv R₀ t‖ ≤ ‖R₃₂‖ * Real.exp (-(3 / 2) * |t|) :=
    wfInv_even_decay heven hcons
  set f := R₀ - (3 : ℂ) • wfMul (kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 2)
    (kdvGreenW2 heven hcons)
  have hd_u := fun t ↦ kdvBoost0_ode f t
  set d : ℝ → ℂ := fun t ↦ wfInv (kdvGreenW0 heven hcons) t - kdvGreenPhys (wfInv R₀) t
  set d' : ℝ → ℂ := fun t ↦
    wfInv (wfMulFreq 3 (kdvGreenW0 heven hcons)) t - kdvGreenPhysDeriv (wfInv R₀) t
  have hd1 : ∀ t, HasDerivAt d (d' t) t := fun t ↦
    (hd_u t).1.sub (hasDerivAt_kdvGreenPhys hR_cont t)
  have hd2 : ∀ t, HasDerivAt d' (d t) t := fun t ↦ by
    refine ((hd_u t).2.sub (hasDerivAt_kdvGreenPhysDeriv hR_cont t)).congr_deriv ?_
    have hEq : kdvGreenW0 heven hcons = kdvBoost0 2 f := rfl
    dsimp only [d]
    rw [hEq]
    dsimp only [f]
    rw [wfInv_sub, wfInv_smul, wfInv_wfMul, wfInv_kdvSechSqW, wfInv_kdvGreenW2 heven hcons,
      smul_eq_mul]
    simp only [zero_mul, Real.exp_zero, one_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hC_bd : ∀ t, ‖d t‖ ≤ ‖kdvGreenW0 heven hcons‖ + 125 * ‖R₃₂‖ := fun t ↦ by
    have h1 := norm_wfInv_le (kdvGreenW0 heven hcons) t
    have h2 := norm_kdvGreenPhys_le hR_cont hR_even (norm_nonneg R₃₂) hR_bd t
    have hexp : Real.exp (-|t|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg t])
    calc ‖d t‖ ≤ ‖wfInv (kdvGreenW0 heven hcons) t‖ + ‖kdvGreenPhys (wfInv R₀) t‖ :=
          norm_sub_le _ _
      _ ≤ ‖kdvGreenW0 heven hcons‖ + 125 * ‖R₃₂‖ := by nlinarith [norm_nonneg R₃₂]
  have hzero := eq_zero_of_second_deriv_eq hd1 hd2 (fun t _ ↦ hC_bd t)
    (fun t ht ↦ (hC_bd t).trans (by
      have h1 : 1 ≤ Real.exp (-(3 / 4) * t) := Real.one_le_exp (by linarith)
      have hnn : 0 ≤ ‖kdvGreenW0 heven hcons‖ + 125 * ‖R₃₂‖ := by positivity
      nlinarith)) x
  exact sub_eq_zero.mp hzero

theorem wfInv_kdvGreenW34 {R₀ R₃₂ : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x) (x : ℝ) :
    wfInv (kdvGreenW34 heven hcons) x =
      ((Real.exp ((3 / 4) * x) : ℝ) : ℂ) * wfInv (kdvGreenW0 heven hcons) x := by
  have hR_cont : Continuous (wfInv R₀) := (contDiff_wfInv R₀).continuous
  have hR_even : ∀ t, wfInv R₀ (-t) = wfInv R₀ t := fun t ↦ by rw [← wfInv_wfReflect, heven]
  have hR_bd : ∀ t, ‖wfInv R₀ t‖ ≤ ‖R₃₂‖ * Real.exp (-(3 / 2) * |t|) :=
    wfInv_even_decay heven hcons
  set f := wfMul (weightedSechW (by norm_num : |(0 : ℝ)| < 3 / 4) 2) (R₀ + R₃₂) -
    (3 : ℂ) • wfMul (kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 2)
      (kdvGreenW2 heven hcons)
  have hf_inv : ∀ t, wfInv f t =
      ((Real.exp ((3 / 4) * t) : ℝ) : ℂ) *
        (wfInv R₀ t - (3 : ℂ) * (kdvSechSq t : ℂ) * kdvGreenPhys (wfInv R₀) t) := fun t ↦ by
    dsimp only [f]
    rw [wfInv_sub, wfInv_wfMul, wfInv_weightedSechW, wfInv_add, hcons t,
      wfInv_smul, wfInv_wfMul, wfInv_kdvSechSqW, wfInv_kdvGreenW2 heven hcons, smul_eq_mul]
    rw [weightedSech_def, weightedSechR_def, zero_mul, Real.exp_zero]
    set e := Real.exp ((3 / 4) * t)
    set em := Real.exp (-(3 / 4) * t)
    set e2 := Real.exp ((3 / 2) * t)
    have hden : e + em ≠ 0 := (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
    have hsech : 1 / (e + em) * (1 + e2) = e := by
      have h1 : e * e = e2 := by dsimp only [e, e2]; rw [← Real.exp_add]; congr 1; ring
      have h2 : e * em = 1 := by dsimp only [e, em]; rw [← Real.exp_add]; simp
      field_simp [hden]; nlinarith [h1, h2]
    have hsech_c : ((1 / (e + em) : ℝ) : ℂ) * (1 + (e2 : ℂ)) = (e : ℂ) := by
      exact_mod_cast hsech
    simp only [Complex.ofReal_mul]
    linear_combination wfInv R₀ t * hsech_c
  have hd_u := fun t ↦ kdvBoost34_ode f t
  set u : ℝ → ℂ := fun t ↦
    ((Real.exp (-(3 / 4) * t) : ℝ) : ℂ) * wfInv (kdvGreenW34 heven hcons) t
  set u' : ℝ → ℂ := fun t ↦
    ((Real.exp (-(3 / 4) * t) : ℝ) : ℂ) *
      (wfInv (wfMulFreq 3 (kdvGreenW34 heven hcons)) t -
        (3 / 4 : ℂ) * wfInv (kdvGreenW34 heven hcons) t)
  set d : ℝ → ℂ := fun t ↦ u t - kdvGreenPhys (wfInv R₀) t
  set d' : ℝ → ℂ := fun t ↦ u' t - kdvGreenPhysDeriv (wfInv R₀) t
  have hd1 : ∀ t, HasDerivAt d (d' t) t := fun t ↦
    (hd_u t).1.sub (hasDerivAt_kdvGreenPhys hR_cont t)
  have hd2 : ∀ t, HasDerivAt d' (d t) t := fun t ↦ by
    refine ((hd_u t).2.sub (hasDerivAt_kdvGreenPhysDeriv hR_cont t)).congr_deriv ?_
    have hEq : kdvGreenW34 heven hcons = kdvBoost34 2 f := rfl
    dsimp only [d, u]
    rw [hEq, hf_inv t]
    have hexp : ((Real.exp (-(3 / 4) * t) : ℝ) : ℂ) * ((Real.exp ((3 / 4) * t) : ℝ) : ℂ) = 1 := by
      exact_mod_cast (show Real.exp (-(3 / 4) * t) * Real.exp ((3 / 4) * t) = 1 by
        rw [← Real.exp_add]; simp)
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination (wfInv R₀ t - 3 * (kdvSechSq t : ℂ) * kdvGreenPhys (wfInv R₀) t) * hexp
  set C : ℝ := ‖kdvGreenW34 heven hcons‖ + 125 * ‖R₃₂‖
  have hC_pos : ∀ t, 0 ≤ t → ‖d t‖ ≤ C := fun t ht ↦ by
    have h1 := norm_wfInv_le (kdvGreenW34 heven hcons) t
    have h2 := norm_kdvGreenPhys_le hR_cont hR_even (norm_nonneg R₃₂) hR_bd t
    have he1 : Real.exp (-(3 / 4) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he2 : Real.exp (-|t|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg t])
    calc ‖d t‖ ≤ ‖u t‖ + ‖kdvGreenPhys (wfInv R₀) t‖ := norm_sub_le _ _
      _ = Real.exp (-(3 / 4) * t) * ‖wfInv (kdvGreenW34 heven hcons) t‖ +
            ‖kdvGreenPhys (wfInv R₀) t‖ := by
          dsimp only [u]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ 1 * ‖kdvGreenW34 heven hcons‖ + 125 * ‖R₃₂‖ * 1 := by
          nlinarith [norm_nonneg (kdvGreenW34 heven hcons), norm_nonneg R₃₂,
            Real.exp_nonneg (-(3 / 4) * t)]
      _ = C := by ring
  have hC_neg : ∀ t, t ≤ 0 → ‖d t‖ ≤ C * Real.exp (-(3 / 4) * t) := fun t ht ↦ by
    have h1 := norm_wfInv_le (kdvGreenW34 heven hcons) t
    have h2 := norm_kdvGreenPhys_le hR_cont hR_even (norm_nonneg R₃₂) hR_bd t
    have he1 : 1 ≤ Real.exp (-(3 / 4) * t) := Real.one_le_exp (by linarith)
    have he2 : Real.exp (-|t|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg t])
    calc ‖d t‖ ≤ ‖u t‖ + ‖kdvGreenPhys (wfInv R₀) t‖ := norm_sub_le _ _
      _ = Real.exp (-(3 / 4) * t) * ‖wfInv (kdvGreenW34 heven hcons) t‖ +
            ‖kdvGreenPhys (wfInv R₀) t‖ := by
          dsimp only [u]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (-(3 / 4) * t) * ‖kdvGreenW34 heven hcons‖ +
            125 * ‖R₃₂‖ * Real.exp (-(3 / 4) * t) := by
          nlinarith [norm_nonneg (kdvGreenW34 heven hcons), norm_nonneg R₃₂,
            Real.exp_nonneg (-(3 / 4) * t)]
      _ = C * Real.exp (-(3 / 4) * t) := by dsimp only [C]; ring
  have hu_eq : u x = kdvGreenPhys (wfInv R₀) x :=
    sub_eq_zero.mp (eq_zero_of_second_deriv_eq hd1 hd2 hC_pos hC_neg x)
  rw [wfInv_kdvGreenW0 heven hcons x, ← hu_eq]
  dsimp only [u]
  have hexp : ((Real.exp ((3 / 4) * x) : ℝ) : ℂ) * ((Real.exp (-(3 / 4) * x) : ℝ) : ℂ) = 1 := by
    exact_mod_cast (show Real.exp ((3 / 4) * x) * Real.exp (-(3 / 4) * x) = 1 by
      rw [← Real.exp_add]; simp)
  rw [← mul_assoc, hexp, one_mul]

theorem norm_kdvGreenW_le {R₀ R₃₂ : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x) :
    ‖kdvGreenW0 heven hcons‖ + ‖kdvGreenW34 heven hcons‖ ≤
      kdvGreenConst * (‖R₀‖ + ‖R₃₂‖) := by
  have hw2 := norm_kdvGreenW2_le heven hcons
  have hw2' : ‖kdvGreenW2 heven hcons‖ ≤ (2 + 33000 * Real.pi) * (‖R₀‖ + ‖R₃₂‖) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith [norm_nonneg R₀, norm_nonneg R₃₂]
  set cs0 := ‖kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 2‖
  set cs34 := ‖kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 2‖
  set csh := ‖weightedSechW (by norm_num : |(0 : ℝ)| < 3 / 4) 2‖
  have h0 : ‖kdvGreenW0 heven hcons‖ ≤
      2 * (‖R₀‖ + 3 * cs0 * ‖kdvGreenW2 heven hcons‖) := by
    unfold kdvGreenW0
    calc _ ≤ 2 * ‖R₀ - (3 : ℂ) • wfMul _ (kdvGreenW2 heven hcons)‖ :=
          norm_wfScalarBoost_le _ _ 2 zero_le_two norm_kdvMult0_mul_le _
      _ ≤ 2 * (‖R₀‖ + ‖(3 : ℂ) • wfMul _ (kdvGreenW2 heven hcons)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) zero_le_two
      _ ≤ 2 * (‖R₀‖ + 3 * (cs0 * ‖kdvGreenW2 heven hcons‖)) := by
          rw [norm_smul, Complex.norm_ofNat]
          nlinarith [norm_wfMul_le (kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 2)
            (kdvGreenW2 heven hcons)]
      _ = 2 * (‖R₀‖ + 3 * cs0 * ‖kdvGreenW2 heven hcons‖) := by ring
  have h34 : ‖kdvGreenW34 heven hcons‖ ≤
      5 * (csh * (‖R₀‖ + ‖R₃₂‖) + 3 * cs34 * ‖kdvGreenW2 heven hcons‖) := by
    unfold kdvGreenW34
    calc _ ≤ 5 * ‖wfMul _ (R₀ + R₃₂) - (3 : ℂ) • wfMul _ (kdvGreenW2 heven hcons)‖ :=
          norm_wfScalarBoost_le _ _ 5 (by norm_num) norm_kdvMult34_mul_le _
      _ ≤ 5 * (‖wfMul _ (R₀ + R₃₂)‖ + ‖(3 : ℂ) • wfMul _ (kdvGreenW2 heven hcons)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ ≤ 5 * (csh * (‖R₀‖ + ‖R₃₂‖) + 3 * (cs34 * ‖kdvGreenW2 heven hcons‖)) := by
          rw [norm_smul, Complex.norm_ofNat]
          have hm1 : ‖wfMul (weightedSechW (by norm_num : |(0 : ℝ)| < 3 / 4) 2) (R₀ + R₃₂)‖ ≤
              csh * (‖R₀‖ + ‖R₃₂‖) :=
            (norm_wfMul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
          have hm2 := norm_wfMul_le (kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 2)
            (kdvGreenW2 heven hcons)
          nlinarith
      _ = 5 * (csh * (‖R₀‖ + ‖R₃₂‖) + 3 * cs34 * ‖kdvGreenW2 heven hcons‖) := by ring
  unfold kdvGreenConst
  have hnn0 : 0 ≤ cs0 := norm_nonneg _
  have hnn34 : 0 ≤ cs34 := norm_nonneg _
  have hnnh : 0 ≤ csh := norm_nonneg _
  nlinarith [norm_nonneg R₀, norm_nonneg R₃₂]

private lemma wfScalarBoost_reflect {m d : ℕ} {g : ℝ → ℂ} (hg_m : AEStronglyMeasurable g volume)
    (C : ℝ) (hC : 0 ≤ C) (hg_bd : ∀ k, ‖g k‖ * (1 + |k|) ^ d ≤ C)
    (hg_even : ∀ k, g (-k) = g k) (f : WeightedFourier ℂ m) :
    wfReflect (wfScalarBoost g hg_m C hC hg_bd f) =
      wfScalarBoost g hg_m C hC hg_bd (wfReflect f) := by
  refine wf_ext_ae ?_
  have h1 : (fun k : ℝ ↦ wfScalarBoost g hg_m C hC hg_bd f (-k)) =ᵐ[volume]
      fun k ↦ g (-k) • f (-k) :=
    (wfScalarBoost_ae_eq g hg_m C hC hg_bd f).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfReflect_ae_eq (wfScalarBoost g hg_m C hC hg_bd f), h1,
    wfScalarBoost_ae_eq g hg_m C hC hg_bd (wfReflect f), wfReflect_ae_eq f] with k hk1 hk2 hk3 hk4
  rw [hk1, hk2, hk3, hk4, hg_even]

private lemma wfScalarBoost_conjReflect {m d : ℕ} {g : ℝ → ℂ} (hg_m : AEStronglyMeasurable g volume)
    (C : ℝ) (hC : 0 ≤ C) (hg_bd : ∀ k, ‖g k‖ * (1 + |k|) ^ d ≤ C)
    (hg_herm : ∀ k, starRingEnd ℂ (g (-k)) = g k) (f : WeightedFourier ℂ m) :
    wfConjReflect complexConjSLM norm_complexConjSLM (wfScalarBoost g hg_m C hC hg_bd f) =
      wfScalarBoost g hg_m C hC hg_bd (wfConjReflect complexConjSLM norm_complexConjSLM f) := by
  refine wf_ext_ae ?_
  have h1 : (fun k : ℝ ↦ wfScalarBoost g hg_m C hC hg_bd f (-k)) =ᵐ[volume]
      fun k ↦ g (-k) • f (-k) :=
    (wfScalarBoost_ae_eq g hg_m C hC hg_bd f).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfConjReflect_ae_eq complexConjSLM norm_complexConjSLM
      (wfScalarBoost g hg_m C hC hg_bd f), h1,
    wfScalarBoost_ae_eq g hg_m C hC hg_bd (wfConjReflect complexConjSLM norm_complexConjSLM f),
    wfConjReflect_ae_eq complexConjSLM norm_complexConjSLM f] with k hk1 hk2 hk3 hk4
  rw [hk1, hk2, hk3, hk4, complexConjSLM_apply, complexConjSLM_apply, smul_eq_mul, smul_eq_mul,
    map_mul, hg_herm]

@[simp]
lemma kdvMult0_neg (k : ℝ) : kdvMult0 (-k) = kdvMult0 k := by
  simp only [kdvMult0, Complex.ofReal_neg]; ring_nf

private lemma kdvMult0_conj_neg (k : ℝ) : starRingEnd ℂ (kdvMult0 (-k)) = kdvMult0 k := by
  rw [kdvMult0_neg]
  have hden : (2 * Real.pi * Complex.I * (k : ℂ)) ^ 2 - 1 =
      ((-((2 * Real.pi * k) ^ 2 + 1) : ℝ) : ℂ) := by
    apply Complex.ext; · simp [sq]; ring
    · simp [sq]
  rw [kdvMult0, hden, map_inv₀, Complex.conj_ofReal]

private lemma kdvMult34_conj_neg (k : ℝ) : starRingEnd ℂ (kdvMult34 (-k)) = kdvMult34 k := by
  simp only [kdvMult34, map_inv₀, map_sub, map_pow, map_mul, map_one, map_div₀, map_ofNat,
    Complex.ofReal_neg, map_neg, Complex.conj_ofReal, Complex.conj_I]
  congr 1; ring

private lemma wfReflect_kdvBoost0 (m : ℕ) (f : WeightedFourier ℂ m) :
    wfReflect (kdvBoost0 m f) = kdvBoost0 m (wfReflect f) := by
  unfold kdvBoost0
  exact wfScalarBoost_reflect _ _ _ _ kdvMult0_neg f

private lemma wfConjReflect_kdvBoost0 (m : ℕ) (f : WeightedFourier ℂ m) :
    wfConjReflect complexConjSLM norm_complexConjSLM (kdvBoost0 m f) =
      kdvBoost0 m (wfConjReflect complexConjSLM norm_complexConjSLM f) := by
  unfold kdvBoost0
  exact wfScalarBoost_conjReflect _ _ _ _ kdvMult0_conj_neg f

private lemma wfConjReflect_kdvBoost34 (m : ℕ) (f : WeightedFourier ℂ m) :
    wfConjReflect complexConjSLM norm_complexConjSLM (kdvBoost34 m f) =
      kdvBoost34 m (wfConjReflect complexConjSLM norm_complexConjSLM f) := by
  unfold kdvBoost34
  exact wfScalarBoost_conjReflect _ _ _ _ kdvMult34_conj_neg f

private lemma complexConjSLM_mul (a b : ℂ) :
    complexConjSLM (a * b) = complexConjSLM a * complexConjSLM b := by
  simp only [complexConjSLM_apply, map_mul]

private lemma kdvGreenW2_reflect {R₀ R₃₂ : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x) :
    wfReflect (kdvGreenW2 heven hcons) = kdvGreenW2 heven hcons := by
  have hR_even : ∀ t, wfInv R₀ (-t) = wfInv R₀ t := fun t ↦ by rw [← wfInv_wfReflect, heven]
  have hW0 := kdvGreenH0_data heven hcons
  let h0 : WeightedFourier ℂ 0 := kdvGreenH0 heven hcons
  have hh0_ref : wfReflect h0 = h0 := by
    refine wf_ext_ae ?_
    have hae := wfOfIntegrable_ae_eq hW0.1
    have hae_neg := hae.comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
    filter_upwards [wfReflect_ae_eq h0, hae_neg, hae] with k hk1 hk2 hk3
    dsimp only [Function.comp_apply] at hk2
    dsimp only [h0, kdvGreenH0] at hk1 ⊢
    rw [hk1, hk2, hk3, Real.fourier_real_eq, Real.fourier_real_eq,
      ← integral_neg_eq_self _ (volume : Measure ℝ)]
    congr 1; ext v
    rw [kdvSechSq_neg, kdvGreenPhys_neg hR_even, neg_mul_neg]
  have hemb : wfReflect (wfEmbed (by omega : 0 ≤ 2) R₀) = wfEmbed (by omega : 0 ≤ 2) R₀ := by
    refine wf_ext_ae ?_
    have hae := (wfEmbed_ae_eq (by omega : 0 ≤ 2) R₀).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
    filter_upwards [wfReflect_ae_eq (wfEmbed (by omega : 0 ≤ 2) R₀), hae,
      wfEmbed_ae_eq (by omega : 0 ≤ 2) R₀, wfReflect_ae_eq R₀] with k h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2, h3, ← h4, heven]
  change wfReflect (kdvBoost0 0 (wfEmbed (by omega : 0 ≤ 2) R₀ - (3 : ℂ) • h0)) =
    kdvBoost0 0 (wfEmbed (by omega : 0 ≤ 2) R₀ - (3 : ℂ) • h0)
  rw [wfReflect_kdvBoost0, map_sub, map_smul, hemb, hh0_ref]

theorem wfReflect_kdvGreenW0 {R₀ R₃₂ : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x) :
    wfReflect (kdvGreenW0 heven hcons) = kdvGreenW0 heven hcons := by
  unfold kdvGreenW0
  rw [wfReflect_kdvBoost0, map_sub, map_smul, heven,
    wfReflect_wfMul, wfReflect_kdvSechSqW_zero, kdvGreenW2_reflect heven hcons]

private lemma kdvGreenW2_conjReflect {R₀ R₃₂ : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x)
    (hherm : wfConjReflect complexConjSLM norm_complexConjSLM R₀ = R₀) :
    wfConjReflect complexConjSLM norm_complexConjSLM (kdvGreenW2 heven hcons) =
      kdvGreenW2 heven hcons := by
  have hR_real : ∀ t, starRingEnd ℂ (wfInv R₀ t) = wfInv R₀ t := fun t ↦ by
    have h := wfInv_wfConjReflect complexConjSLM norm_complexConjSLM R₀ t
    rw [hherm, complexConjSLM_apply] at h
    exact h.symm
  have hW0 := kdvGreenH0_data heven hcons
  let h0 : WeightedFourier ℂ 0 := kdvGreenH0 heven hcons
  have hh0_herm : wfConjReflect complexConjSLM norm_complexConjSLM h0 = h0 := by
    refine wf_ext_ae ?_
    have hae := wfOfIntegrable_ae_eq hW0.1
    have hae_neg := hae.comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
    filter_upwards [wfConjReflect_ae_eq complexConjSLM norm_complexConjSLM h0, hae_neg, hae] with
      k hk1 hk2 hk3
    dsimp only [Function.comp_apply] at hk2
    dsimp only [h0, kdvGreenH0] at hk1 ⊢
    rw [hk1, hk2, hk3, Real.fourier_real_eq, Real.fourier_real_eq]
    have hi : Integrable (fun v : ℝ ↦ Real.fourierChar (-(v * (-k))) •
        ((kdvSechSq v : ℂ) * kdvGreenPhys (wfInv R₀) v)) volume := by
      refine hW0.2.2.1.norm.mono' ?_ (ae_of_all _ fun v ↦ by simp [Circle.norm_smul])
      exact (Real.continuous_fourierChar.comp (by fun_prop)).aestronglyMeasurable.smul
        hW0.2.2.2.aestronglyMeasurable
    let Jℝ : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
    rw [complexConjSLM_apply]
    change Jℝ (∫ v : ℝ, Real.fourierChar (-(v * (-k))) •
      ((kdvSechSq v : ℂ) * kdvGreenPhys (wfInv R₀) v)) = _
    rw [← Jℝ.integral_comp_comm hi]
    congr 1; ext v
    change starRingEnd ℂ (Real.fourierChar (-(v * (-k))) •
      ((kdvSechSq v : ℂ) * kdvGreenPhys (wfInv R₀) v)) = _
    simp only [Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal,
      kdvGreenPhys_conj (contDiff_wfInv R₀).continuous (wfInv_even_decay heven hcons) hR_real]
    congr 1
    rw [mul_neg, neg_neg, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
  have hemb : wfConjReflect complexConjSLM norm_complexConjSLM (wfEmbed (by omega : 0 ≤ 2) R₀) =
      wfEmbed (by omega : 0 ≤ 2) R₀ := by
    refine wf_ext_ae ?_
    have hae := (wfEmbed_ae_eq (by omega : 0 ≤ 2) R₀).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
    filter_upwards [wfConjReflect_ae_eq complexConjSLM norm_complexConjSLM
        (wfEmbed (by omega : 0 ≤ 2) R₀), hae, wfEmbed_ae_eq (by omega : 0 ≤ 2) R₀,
      wfConjReflect_ae_eq complexConjSLM norm_complexConjSLM R₀] with k h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2, h3, ← h4, hherm]
  have h3c : starRingEnd ℂ (3 : ℂ) = 3 := map_ofNat (starRingEnd ℂ) 3
  change wfConjReflect complexConjSLM norm_complexConjSLM
      (kdvBoost0 0 (wfEmbed (by omega : 0 ≤ 2) R₀ - (3 : ℂ) • h0)) =
    kdvBoost0 0 (wfEmbed (by omega : 0 ≤ 2) R₀ - (3 : ℂ) • h0)
  rw [wfConjReflect_kdvBoost0, wfConjReflect_sub, wfConjReflect_smul, hemb, hh0_herm, h3c]

theorem wfConjReflect_kdvGreenW0 {R₀ R₃₂ : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x)
    (hherm : wfConjReflect complexConjSLM norm_complexConjSLM R₀ = R₀) :
    wfConjReflect complexConjSLM norm_complexConjSLM (kdvGreenW0 heven hcons) =
      kdvGreenW0 heven hcons := by
  have h3c : starRingEnd ℂ (3 : ℂ) = 3 := map_ofNat (starRingEnd ℂ) 3
  unfold kdvGreenW0
  rw [wfConjReflect_kdvBoost0, wfConjReflect_sub, wfConjReflect_smul, hherm,
    wfConjReflect_wfMul complexConjSLM norm_complexConjSLM complexConjSLM_mul,
    wfConjReflect_kdvSechSqW, kdvGreenW2_conjReflect heven hcons hherm, h3c]

theorem wfConjReflect_kdvGreenW34 {R₀ R₃₂ : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x)
    (hherm0 : wfConjReflect complexConjSLM norm_complexConjSLM R₀ = R₀)
    (hherm32 : wfConjReflect complexConjSLM norm_complexConjSLM R₃₂ = R₃₂) :
    wfConjReflect complexConjSLM norm_complexConjSLM (kdvGreenW34 heven hcons) =
      kdvGreenW34 heven hcons := by
  have h3c : starRingEnd ℂ (3 : ℂ) = 3 := map_ofNat (starRingEnd ℂ) 3
  unfold kdvGreenW34
  rw [wfConjReflect_kdvBoost34, wfConjReflect_sub,
    wfConjReflect_wfMul complexConjSLM norm_complexConjSLM complexConjSLM_mul,
    wfConjReflect_weightedSechW, wfConjReflect_add, hherm0, hherm32,
    wfConjReflect_smul,
    wfConjReflect_wfMul complexConjSLM norm_complexConjSLM complexConjSLM_mul,
    wfConjReflect_kdvSechSqW, kdvGreenW2_conjReflect heven hcons hherm0, h3c]

private lemma kdvGreenW2_sub {R₀ R₃₂ R₀' R₃₂' : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x)
    (heven' : wfReflect R₀' = R₀')
    (hcons' : ∀ x, wfInv R₃₂' x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀' x)
    (heven_sub : wfReflect (R₀ - R₀') = R₀ - R₀')
    (hcons_sub : ∀ x, wfInv (R₃₂ - R₃₂') x =
      ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv (R₀ - R₀') x) :
    kdvGreenW2 heven hcons - kdvGreenW2 heven' hcons' =
      kdvGreenW2 heven_sub hcons_sub := by
  have hR1_c : Continuous (wfInv R₀) := (contDiff_wfInv R₀).continuous
  have hR2_c : Continuous (wfInv R₀') := (contDiff_wfInv R₀').continuous
  have hR1_bd := wfInv_even_decay heven hcons
  have hR2_bd := wfInv_even_decay heven' hcons'
  have hW1 := kdvGreenH0_data heven hcons
  have hW2 := kdvGreenH0_data heven' hcons'
  have hWs := kdvGreenH0_data heven_sub hcons_sub
  have hsub_h0 : kdvGreenH0 heven hcons - kdvGreenH0 heven' hcons' =
      kdvGreenH0 heven_sub hcons_sub := by
    refine wf_ext_ae ?_
    filter_upwards [wf_sub_ae (kdvGreenH0 heven hcons) (kdvGreenH0 heven' hcons'),
      wfOfIntegrable_ae_eq hW1.1, wfOfIntegrable_ae_eq hW2.1,
      wfOfIntegrable_ae_eq hWs.1] with k hsub ha1 ha2 has
    dsimp only [kdvGreenH0] at hsub ⊢
    rw [hsub, ha1, ha2, has]
    have hfun : (fun x : ℝ ↦ (kdvSechSq x : ℂ) * kdvGreenPhys (wfInv (R₀ - R₀')) x) =
        fun x ↦ (kdvSechSq x : ℂ) * kdvGreenPhys (wfInv R₀) x -
          (kdvSechSq x : ℂ) * kdvGreenPhys (wfInv R₀') x := by
      ext x
      have hlin : wfInv (R₀ - R₀') = fun y ↦ wfInv R₀ y - wfInv R₀' y :=
        funext fun y ↦ wfInv_sub R₀ R₀' y
      rw [hlin, kdvGreenPhys_sub hR1_c hR2_c hR1_bd hR2_bd]; ring
    rw [hfun, Real.fourier_real_eq, Real.fourier_real_eq, Real.fourier_real_eq]
    have hi1 : Integrable (fun v : ℝ ↦ Real.fourierChar (-(v * k)) •
        ((kdvSechSq v : ℂ) * kdvGreenPhys (wfInv R₀) v)) volume :=
      hW1.2.2.1.norm.mono'
        ((Real.continuous_fourierChar.comp (by fun_prop)).aestronglyMeasurable.smul
          hW1.2.2.2.aestronglyMeasurable) (ae_of_all _ fun v ↦ by simp [Circle.norm_smul])
    have hi2 : Integrable (fun v : ℝ ↦ Real.fourierChar (-(v * k)) •
        ((kdvSechSq v : ℂ) * kdvGreenPhys (wfInv R₀') v)) volume :=
      hW2.2.2.1.norm.mono'
        ((Real.continuous_fourierChar.comp (by fun_prop)).aestronglyMeasurable.smul
          hW2.2.2.2.aestronglyMeasurable) (ae_of_all _ fun v ↦ by simp [Circle.norm_smul])
    rw [← integral_sub hi1 hi2]
    congr 1; ext v; rw [smul_sub]
  unfold kdvGreenW2
  rw [← map_sub]
  congr 1
  rw [map_sub, ← hsub_h0, smul_sub]
  abel

theorem kdvGreenW0_sub {R₀ R₃₂ R₀' R₃₂' : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x)
    (heven' : wfReflect R₀' = R₀')
    (hcons' : ∀ x, wfInv R₃₂' x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀' x)
    (heven_sub : wfReflect (R₀ - R₀') = R₀ - R₀')
    (hcons_sub : ∀ x, wfInv (R₃₂ - R₃₂') x =
      ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv (R₀ - R₀') x) :
    kdvGreenW0 heven hcons - kdvGreenW0 heven' hcons' =
      kdvGreenW0 heven_sub hcons_sub := by
  unfold kdvGreenW0
  rw [← map_sub]
  congr 1
  rw [← kdvGreenW2_sub heven hcons heven' hcons' heven_sub hcons_sub, wfMul_sub_right, smul_sub]
  abel

theorem kdvGreenW34_sub {R₀ R₃₂ R₀' R₃₂' : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x)
    (heven' : wfReflect R₀' = R₀')
    (hcons' : ∀ x, wfInv R₃₂' x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀' x)
    (heven_sub : wfReflect (R₀ - R₀') = R₀ - R₀')
    (hcons_sub : ∀ x, wfInv (R₃₂ - R₃₂') x =
      ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv (R₀ - R₀') x) :
    kdvGreenW34 heven hcons - kdvGreenW34 heven' hcons' =
      kdvGreenW34 heven_sub hcons_sub := by
  unfold kdvGreenW34
  rw [← map_sub]
  congr 1
  rw [← kdvGreenW2_sub heven hcons heven' hcons' heven_sub hcons_sub, wfMul_sub_right, smul_sub]
  have hadd : (R₀ - R₀') + (R₃₂ - R₃₂') = (R₀ + R₃₂) - (R₀' + R₃₂') := by abel
  rw [hadd, wfMul_sub_right]
  abel

theorem norm_kdvGreenW_sub_le {R₀ R₃₂ R₀' R₃₂' : WeightedFourier ℂ 2}
    (heven : wfReflect R₀ = R₀)
    (hcons : ∀ x, wfInv R₃₂ x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀ x)
    (heven' : wfReflect R₀' = R₀')
    (hcons' : ∀ x, wfInv R₃₂' x = ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv R₀' x) :
    ‖kdvGreenW0 heven hcons - kdvGreenW0 heven' hcons'‖ +
      ‖kdvGreenW34 heven hcons - kdvGreenW34 heven' hcons'‖ ≤
      kdvGreenConst * (‖R₀ - R₀'‖ + ‖R₃₂ - R₃₂'‖) := by
  have hev_s : wfReflect (R₀ - R₀') = R₀ - R₀' := by rw [map_sub, heven, heven']
  have hcons_s : ∀ x, wfInv (R₃₂ - R₃₂') x =
      ((Real.exp ((3 / 2) * x) : ℝ) : ℂ) * wfInv (R₀ - R₀') x := fun x ↦ by
    rw [wfInv_sub, wfInv_sub, hcons x, hcons' x]; ring
  rw [kdvGreenW0_sub heven hcons heven' hcons' hev_s hcons_s,
    kdvGreenW34_sub heven hcons heven' hcons' hev_s hcons_s]
  exact norm_kdvGreenW_le hev_s hcons_s

end KdVGreenFourier

end WaterWave
