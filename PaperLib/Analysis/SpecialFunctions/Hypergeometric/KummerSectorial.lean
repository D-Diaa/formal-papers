/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Complex Euler Integral and Sectorial Large-Argument Asymptotics of Kummer's `M`

This module extends the theory of Kummer's confluent hypergeometric function `Complex.kummerM`
(`₁F₁(a; b; z)`) from real parameters to the complex parameter strip `0 < a.re < b.re` and
arbitrary Stolz sectors in the left and right half-planes:

1. **Complex Euler Beta integral representation**: for all `a, b, z : ℂ` with `0 < a.re < b.re`,
   `Complex.kummerM a b z = (Γ(b) / (Γ(a) * Γ(b - a))) *`
   `∫ t in 0..1, exp (z * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1)`.
2. **Stolz-sectorial large-argument asymptotics with explicit `O(‖z‖⁻¹)` rate**:
   for `0 < a.re < b.re` and any sector opening parameter `δ > 0`:
   - In `{z : ℂ | δ * ‖z‖ ≤ (-z).re}`,
     `(-z) ^ a * Complex.kummerM a b z = Γ(b) / Γ(b - a) + O(‖z‖⁻¹)` as `‖z‖ → ∞`;
   - In `{z : ℂ | δ * ‖z‖ ≤ z.re}`, via Kummer's first transformation,
     `z ^ (b - a) * Complex.exp (-z) * Complex.kummerM a b z = Γ(b) / Γ(a) + O(‖z‖⁻¹)` as
     `‖z‖ → ∞`.
3. **Stokes boundary sharpness witnesses**: explicit counterexamples at `(a, b) = (1, 2)` showing
   that the sector condition `δ * ‖z‖ ≤ ±z.re` cannot be relaxed to the open half-planes
   `z.re < 0` or `0 < z.re` (along the vertical lines `z = ±1 + i * y`, the subdominant Stokes
   exponential term has constant nonvanishing relative size `e⁻¹`).

## Main declarations

* `Complex.kummerM_eq_euler_integral_of_re`.
* `Complex.exists_bound_kummerM_neg_sector`, `Complex.kummerM_neg_sector_isBigO`,
  `Complex.tendsto_cpow_mul_kummerM_neg_sector`.
* `Complex.exists_bound_kummerM_pos_sector`, `Complex.kummerM_pos_sector_isBigO`,
  `Complex.tendsto_exp_neg_mul_cpow_mul_kummerM_pos_sector`.
* `Complex.not_tendsto_kummerM_halfPlane_neg`, `Complex.not_tendsto_kummerM_halfPlane_pos`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial Set
open scoped Interval Nat Topology

namespace Complex

private lemma add_natCast_ne_zero_of_re_pos {c : ℂ} (hc : 0 < c.re) (n : ℕ) :
    c + (n : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [add_re, natCast_re, zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma Gamma_add_nat_eq_ascPochhammer_mul {c : ℂ} (hc : 0 < c.re) (n : ℕ) :
    Gamma (c + n) = (ascPochhammer ℂ n).eval c * Gamma c := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hck : c + k ≠ 0 := add_natCast_ne_zero_of_re_pos hc k
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ hck, ih, ascPochhammer_succ_eval]
    ring

/-- **Complex Euler Beta integral representation** for `Complex.kummerM`: whenever `0 < a.re` and
`a.re < b.re`, for every `z : ℂ`,
`kummerM a b z = (Γ(b) / (Γ(a) * Γ(b - a))) *`
`∫ t in 0..1, exp (z * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1)`. -/
theorem kummerM_eq_euler_integral_of_re {a b : ℂ} (ha : 0 < a.re) (hab : a.re < b.re) (z : ℂ) :
    kummerM a b z =
      Gamma b / (Gamma a * Gamma (b - a)) *
        ∫ t in (0 : ℝ)..1,
          exp (z * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1) := by
  have hb_re : 0 < b.re := ha.trans hab
  have hq_re : 0 < (b - a).re := by simp only [sub_re]; linarith
  have hb_ne : ∀ n : ℕ, b + n ≠ 0 := add_natCast_ne_zero_of_re_pos hb_re
  let wR : ℝ → ℝ := fun t ↦ t ^ (a.re - 1) * (1 - t) ^ ((b - a).re - 1)
  have hwR_int : IntervalIntegrable wR volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hq_re ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩
  let F : ℕ → ℝ → ℂ := fun n t ↦
    (z ^ n / (n ! : ℂ)) * ((t : ℂ) ^ (a + n - 1) * (1 - (t : ℂ)) ^ (b - a - 1))
  let B : ℕ → ℝ → ℝ := fun n t ↦ (‖z‖ ^ n / (n ! : ℝ)) * wR t
  have h_ae : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)] with t ht1 ht
    exact ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  have h_ioo : ∀ n : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1,
      F n t = ((z * t) ^ n / (n ! : ℂ)) * ((t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1)) := by
    intro n t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    have hpow : (t : ℂ) ^ (a + n - 1) = (t : ℂ) ^ n * (t : ℂ) ^ (a - 1) := by
      rw [show a + (n : ℂ) - 1 = (n : ℂ) + (a - 1) by ring, cpow_add _ _ ht0, cpow_natCast]
    dsimp only [F]; rw [hpow, mul_pow]; ring
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ι (0 : ℝ) 1)) := fun n ↦ by
    have han : 0 < (a + n).re := by
      simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hbc := (betaIntegral_convergent han hq_re).const_mul (z ^ n / (n ! : ℂ))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hbc
    rw [Set.uIoc_of_le zero_le_one]
    exact hbc.aestronglyMeasurable
  have h_bound : ∀ n, ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ‖F n t‖ ≤ B n t := fun n ↦ by
    filter_upwards [h_ae] with t ht hmem
    obtain ⟨ht0, ht1⟩ := ht hmem
    have han : 0 < (a + n).re := by
      simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hnorm1 : ‖(t : ℂ) ^ (a + n - 1)‖ = t ^ (a.re + n - 1) := by
      rw [norm_cpow_eq_rpow_re_of_pos ht0]; simp
    have hnorm2 : ‖(1 - (t : ℂ)) ^ (b - a - 1)‖ = (1 - t) ^ ((b - a).re - 1) := by
      rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht1)]; simp
    have htn_le : t ^ (a.re + n - 1) ≤ t ^ (a.re - 1) := by
      have h1 : t ^ (a.re + n - 1) = t ^ n * t ^ (a.re - 1) := by
        rw [← Real.rpow_natCast t n, ← Real.rpow_add ht0]; congr 1; ring
      rw [h1]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (pow_le_one₀ ht0.le ht1.le)
    dsimp only [F, B, wR]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_mul, hnorm1, hnorm2]
    gcongr
  have h_sum_B : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → Summable (fun n ↦ B n t) :=
    Eventually.of_forall fun t _ ↦ (Real.summable_pow_div_factorial ‖z‖).mul_right (wR t)
  have h_int_B : IntervalIntegrable (fun t ↦ ∑' n, B n t) volume 0 1 := by
    have heq : (fun t ↦ ∑' n, B n t) = fun t ↦ (∑' n : ℕ, ‖z‖ ^ n / (n ! : ℝ)) * wR t :=
      funext fun _ ↦ tsum_mul_right
    rw [heq]; exact hwR_int.const_mul _
  have h_lim : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      HasSum (fun n ↦ F n t)
        (exp (z * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1)) := by
    filter_upwards [h_ae] with t ht hmem
    have htIoo := ht hmem
    have hexp : HasSum (fun n : ℕ ↦ (z * t) ^ n / (n ! : ℂ)) (exp (z * t)) := by
      rw [exp_eq_exp_ℂ]
      simpa only [div_eq_inv_mul, smul_eq_mul] using NormedSpace.expSeries_div_hasSum_exp (z * t)
    have hmul_sum := hexp.mul_right ((t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1))
    rw [← mul_assoc] at hmul_sum
    exact hmul_sum.congr_fun fun n ↦ h_ioo n t htIoo
  have hsum_int := intervalIntegral.hasSum_integral_of_dominated_convergence B hF_meas h_bound
    h_sum_B h_int_B h_lim
  have hpref_sum := hsum_int.mul_left (Gamma b / (Gamma a * Gamma (b - a)))
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hGb : Gamma b ≠ 0 := Gamma_ne_zero_of_re_pos hb_re
  have hGq : Gamma (b - a) ≠ 0 := Gamma_ne_zero_of_re_pos hq_re
  refine (hasSum_kummerM a hb_ne z).unique (hpref_sum.congr_fun fun n ↦ ?_)
  have han : 0 < (a + n).re := by
    simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hG_beta := Gamma_mul_Gamma_eq_betaIntegral han hq_re
  rw [show (a + n) + (b - a) = b + n by ring] at hG_beta
  have hGbn_ne : Gamma (b + n) ≠ 0 := Gamma_ne_zero_of_re_pos
    (by simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hbeta_eq : betaIntegral (a + n) (b - a) =
      Gamma (a + n) * Gamma (b - a) / Gamma (b + n) := by
    rw [eq_div_iff hGbn_ne, mul_comm, hG_beta]
  have hint_eq : ∫ t in (0 : ℝ)..1, F n t =
      (z ^ n / (n ! : ℂ)) * betaIntegral (a + n) (b - a) := by
    dsimp only [F]; rw [intervalIntegral.integral_const_mul, betaIntegral]
  rw [hint_eq, hbeta_eq, Gamma_add_nat_eq_ascPochhammer_mul ha n,
    Gamma_add_nat_eq_ascPochhammer_mul hb_re n]
  have hbn_poch : (ascPochhammer ℂ n).eval b ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, _, hk⟩
    exact hb_ne k (by linear_combination hk)
  field_simp [hGa, hGb, hGq, hbn_poch]

private lemma integrableOn_cpow_mul_exp_neg_mul_Ioi {a w : ℂ} (ha : 0 < a.re) (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ ↦ exp (-w * t) * (t : ℂ) ^ (a - 1)) (Ioi (0 : ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ exp (-w * t) * (t : ℂ) ^ (a - 1))
      (volume.restrict (Ioi 0)) :=
    ((continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn.mul
      (continuous_ofReal.continuousOn.cpow_const fun _ (ht : 0 < _) ↦
        Or.inl (by simpa using ht))).aestronglyMeasurable measurableSet_Ioi
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hw).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, Complex.norm_exp, norm_cpow_eq_rpow_re_of_pos ht]
  simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sub_re, one_re]
  exact (mul_comm _ _).le

private lemma integral_Ioi_exp_neg_mul_cpow_eq {a w : ℂ} (ha : 0 < a.re) (hw : 0 < w.re) :
    ∫ t in Ioi (0 : ℝ), exp (-w * t) * (t : ℂ) ^ (a - 1) = Gamma a * w ^ (-a) := by
  have hU := kummerU_add_one_middle ha hw
  rw [kummerU_def] at hU
  have hcongr : ∫ t in Ioi (0 : ℝ),
        exp (-w * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (a + 1 - a - 1) =
      ∫ t in Ioi (0 : ℝ), exp (-w * t) * (t : ℂ) ^ (a - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [show a + 1 - a - 1 = 0 by ring, cpow_zero, mul_one]
  rw [hcongr] at hU
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  rw [← hU, ← mul_assoc, mul_inv_cancel₀ hGa, one_mul]

private lemma norm_one_sub_cpow_sub_one_le (c : ℂ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ‖(1 - (t : ℂ)) ^ c - 1‖ ≤ ‖c‖ * max 1 ((2 : ℝ) ^ (1 - c.re)) * t := by
  let M : ℝ := ‖c‖ * max 1 ((2 : ℝ) ^ (1 - c.re))
  let f : ℝ → ℂ := fun s ↦ (1 - (s : ℂ)) ^ c
  let f' : ℝ → ℂ := fun s ↦ -c * (1 - (s : ℂ)) ^ (c - 1)
  have hderiv : ∀ s ∈ Icc (0 : ℝ) (1 / 2), HasDerivWithinAt f (f' s) (Icc 0 (1 / 2)) s := by
    intro s hs
    have hslit : 1 - (s : ℂ) ∈ slitPlane :=
      Or.inl (by simp only [sub_re, one_re, ofReal_re]; linarith [hs.2])
    have hc1 : HasDerivAt (fun z : ℂ ↦ z ^ c) (c * (1 - (s : ℂ)) ^ (c - 1)) (1 - (s : ℂ)) := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (1 - (s : ℂ))).cpow_const (c := c) hslit
    have hlin : HasDerivAt (fun u : ℝ ↦ (1 - (u : ℂ))) (-1 : ℂ) s := by
      have h := (hasDerivAt_id s).ofReal_comp.const_sub (1 : ℂ)
      simpa using h
    refine ((hc1.comp s hlin).hasDerivWithinAt (s := Icc 0 (1 / 2))).congr_deriv ?_
    dsimp [f']; ring
  have hbound : ∀ s ∈ Icc (0 : ℝ) (1 / 2), ‖f' s‖ ≤ M := by
    intro s hs
    have h1s_pos : 0 < 1 - s := by linarith [hs.2]
    have h1s_le : 1 - s ≤ 1 := by linarith [hs.1]
    have hnorm : ‖(1 - (s : ℂ)) ^ (c - 1)‖ = (1 - s) ^ (c.re - 1) := by
      rw [show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_eq_rpow_re_of_pos h1s_pos, sub_re, one_re]
    have hrpow : (1 - s) ^ (c.re - 1) ≤ max 1 ((2 : ℝ) ^ (1 - c.re)) := by
      rcases le_or_gt 0 (c.re - 1) with hc1 | hc1
      · exact (Real.rpow_le_one h1s_pos.le h1s_le hc1).trans (le_max_left _ _)
      · have h12 : (1 / 2 : ℝ) ≤ 1 - s := by linarith [hs.2]
        have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) h12 hc1.le
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub] at hle
        exact hle.trans (le_max_right _ _)
    dsimp only [f', M]
    rw [norm_mul, norm_neg, hnorm]
    exact mul_le_mul_of_nonneg_left hrpow (norm_nonneg _)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc 0 (1 / 2)) (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Icc 0 (1 / 2)) ⟨ht0, ht1⟩
  simpa [f, sub_zero, Real.norm_of_nonneg ht0] using hmv

private lemma kummerM_neg_sector_core_bound {a b : ℂ} (ha : 0 < a.re) (hab : a.re < b.re) :
    ∃ K > 0, ∀ w : ℂ, 1 ≤ w.re →
      ‖w ^ a * kummerM a b (-w) - Gamma b / Gamma (b - a)‖ ≤
        K * Real.exp (Real.pi * |a.im|) * (‖w‖ / w.re) ^ a.re * w.re⁻¹ := by
  have hb_re : 0 < b.re := ha.trans hab
  have hq_re : 0 < (b - a).re := by simp only [sub_re]; linarith
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hGb : Gamma b ≠ 0 := Gamma_ne_zero_of_re_pos hb_re
  have hGq : Gamma (b - a) ≠ 0 := Gamma_ne_zero_of_re_pos hq_re
  let M₁ : ℝ := ‖b - a - 1‖ * max 1 ((2 : ℝ) ^ (1 - (b - a - 1).re))
  let C₁ : ℝ := M₁ * Real.Gamma (a.re + 1)
  let I_tail : ℝ := ∫ t in Ioc (1 / 2 : ℝ) 1, t ^ (a.re - 1) * (1 - t) ^ ((b - a).re - 1)
  let m : ℕ := Nat.ceil (a.re + 1)
  let C₂ : ℝ := (m ! : ℝ) * (2 : ℝ) ^ m * I_tail
  let C₃ : ℝ := 4 * (2 : ℝ) ^ a.re * Real.Gamma a.re
  let K₀ : ℝ := C₁ + C₂ + C₃
  let K : ℝ := ‖Gamma b / (Gamma a * Gamma (b - a))‖ * K₀ + 1
  have hM₁_nn : 0 ≤ M₁ := mul_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg hM₁_nn (Real.Gamma_pos_of_pos (by linarith)).le
  have hI_tail_nn : 0 ≤ I_tail :=
    setIntegral_nonneg measurableSet_Ioc fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)
        (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
  have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hC₃_pos : 0 < C₃ := by dsimp [C₃]; positivity
  have hK₀_pos : 0 < K₀ := by linarith
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK_pos, fun w hw1 ↦ ?_⟩
  have hw_pos : 0 < w.re := by linarith
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_pos
  have hzn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hw_int : IntegrableOn (fun t : ℝ ↦ exp (-w * t) * (t : ℂ) ^ (a - 1) *
      (1 - (t : ℂ)) ^ (b - a - 1)) (Ioc 0 1) := by
    have hbeta : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1))
        (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (betaIntegral_convergent ha hq_re)
    have hexp_cont : ContinuousOn (fun t : ℝ ↦ exp (-w * (t : ℂ))) (Icc 0 1) :=
      (continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn
    exact (hbeta.mul_continuousOn_of_subset hexp_cont
      measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self).congr_fun
      (fun t _ ↦ by dsimp only; ring) measurableSet_Ioc
  have hsplit : ∫ t in (0 : ℝ)..1,
        exp (-w * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1) =
      (∫ t in Ioc (0 : ℝ) (1 / 2),
          exp (-w * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1)) +
        ∫ t in Ioc (1 / 2 : ℝ) 1,
          exp (-w * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hw_int.mono_set (Ioc_subset_Ioc_right (by norm_num)))
        (hw_int.mono_set (Ioc_subset_Ioc_left (by norm_num)))]
  have href_int : IntegrableOn (fun t : ℝ ↦ exp (-w * t) * (t : ℂ) ^ (a - 1)) (Ioi 0) :=
    integrableOn_cpow_mul_exp_neg_mul_Ioi ha hw_pos
  have href_split : ∫ t in Ioi (0 : ℝ), exp (-w * t) * (t : ℂ) ^ (a - 1) =
      (∫ t in Ioc (0 : ℝ) (1 / 2), exp (-w * t) * (t : ℂ) ^ (a - 1)) +
        ∫ t in Ioi (1 / 2 : ℝ), exp (-w * t) * (t : ℂ) ^ (a - 1) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (href_int.mono_set Ioc_subset_Ioi_self) (href_int.mono_set (Ioi_subset_Ioi (by norm_num)))]
  let R₁ := ∫ t in Ioc (0 : ℝ) (1 / 2),
    exp (-w * t) * (t : ℂ) ^ (a - 1) * ((1 - (t : ℂ)) ^ (b - a - 1) - 1)
  let R₂ := ∫ t in Ioi (1 / 2 : ℝ), exp (-w * t) * (t : ℂ) ^ (a - 1)
  let I₂ := ∫ t in Ioc (1 / 2 : ℝ) 1,
    exp (-w * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1)
  have h1_int := hw_int.mono_set (Ioc_subset_Ioc_right (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have href1_int := href_int.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) (1 / 2) ⊆ Ioi 0)
  have hR₁_eq : (∫ t in Ioc (0 : ℝ) (1 / 2),
        exp (-w * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1)) -
      ∫ t in Ioc (0 : ℝ) (1 / 2), exp (-w * t) * (t : ℂ) ^ (a - 1) = R₁ := by
    rw [← integral_sub h1_int href1_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
  have hsub_int :
      (∫ t in (0 : ℝ)..1,
          exp (-w * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1)) -
        Gamma a * w ^ (-a) = R₁ + I₂ - R₂ := by
    rw [← integral_Ioi_exp_neg_mul_cpow_eq ha hw_pos, hsplit, href_split]
    linear_combination hR₁_eq
  have hR₁_le : ‖R₁‖ ≤ C₁ * w.re ^ (-(a.re + 1)) := by
    have hR₁_int : IntegrableOn (fun t : ℝ ↦
        exp (-w * t) * (t : ℂ) ^ (a - 1) * ((1 - (t : ℂ)) ^ (b - a - 1) - 1)) (Ioc 0 (1 / 2)) :=
      (h1_int.sub href1_int).congr_fun (fun t _ ↦ by dsimp [Pi.sub_apply]; ring) measurableSet_Ioc
    have hdom_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(w.re * t)) * t ^ ((a.re + 1) - 1))
        (Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := a.re + 1) (by linarith)
        hw_pos).congr_fun (fun t _ ↦ by rw [mul_comm]) measurableSet_Ioi
    have hpt : ∀ t ∈ Ioc (0 : ℝ) (1 / 2),
        ‖exp (-w * t) * (t : ℂ) ^ (a - 1) * ((1 - (t : ℂ)) ^ (b - a - 1) - 1)‖ ≤
          M₁ * (Real.exp (-(w.re * t)) * t ^ ((a.re + 1) - 1)) := fun t ht ↦ by
      have hsub := norm_one_sub_cpow_sub_one_le (b - a - 1) ht.1.le ht.2
      have hpow : t ^ (a.re - 1) * t = t ^ ((a.re + 1) - 1) := by
        nth_rw 2 [← Real.rpow_one t]
        rw [← Real.rpow_add ht.1]; congr 1; ring
      rw [norm_mul, norm_mul, Complex.norm_exp, norm_cpow_eq_rpow_re_of_pos ht.1]
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sub_re, one_re]
      calc Real.exp (-(w.re * t)) * t ^ (a.re - 1) * ‖(1 - (t : ℂ)) ^ (b - a - 1) - 1‖
          ≤ Real.exp (-(w.re * t)) * t ^ (a.re - 1) * (M₁ * t) := by
            have := ht.1; gcongr
        _ = M₁ * (Real.exp (-(w.re * t)) * (t ^ (a.re - 1) * t)) := by ring
        _ = M₁ * (Real.exp (-(w.re * t)) * t ^ ((a.re + 1) - 1)) := by rw [hpow]
    have hgam : ∫ t in Ioi (0 : ℝ), Real.exp (-(w.re * t)) * t ^ ((a.re + 1) - 1) =
        Real.Gamma (a.re + 1) * w.re ^ (-(a.re + 1)) := by
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := a.re + 1) (by linarith) hw_pos
      have hc : ∫ t in Ioi (0 : ℝ), Real.exp (-(w.re * t)) * t ^ ((a.re + 1) - 1) =
          ∫ t in Ioi (0 : ℝ), t ^ ((a.re + 1) - 1) * Real.exp (-(w.re * t)) :=
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
      rw [hc, h, one_div, Real.inv_rpow hw_pos.le, ← Real.rpow_neg hw_pos.le, mul_comm]
    calc ‖R₁‖ ≤ ∫ t in Ioc (0 : ℝ) (1 / 2),
          ‖exp (-w * t) * (t : ℂ) ^ (a - 1) * ((1 - (t : ℂ)) ^ (b - a - 1) - 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc (0 : ℝ) (1 / 2), M₁ * (Real.exp (-(w.re * t)) * t ^ ((a.re + 1) - 1)) :=
          setIntegral_mono_on hR₁_int.norm
            ((hdom_int.mono_set Ioc_subset_Ioi_self).const_mul M₁) measurableSet_Ioc hpt
      _ = M₁ * ∫ t in Ioc (0 : ℝ) (1 / 2), Real.exp (-(w.re * t)) * t ^ ((a.re + 1) - 1) :=
          integral_const_mul _ _
      _ ≤ M₁ * ∫ t in Ioi (0 : ℝ), Real.exp (-(w.re * t)) * t ^ ((a.re + 1) - 1) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hdom_int
              (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
                  positivity)
              Ioc_subset_Ioi_self.eventuallySubset) hM₁_nn
      _ = C₁ * w.re ^ (-(a.re + 1)) := by rw [hgam]; ring
  have hI₂_le : ‖I₂‖ ≤ C₂ * w.re ^ (-(a.re + 1)) := by
    have hI₂_int := hw_int.mono_set (Ioc_subset_Ioc_left (by norm_num : (0 : ℝ) ≤ 1 / 2))
    have hIt_int : IntegrableOn (fun t : ℝ ↦ t ^ (a.re - 1) * (1 - t) ^ ((b - a).re - 1))
        (Ioc (1 / 2) 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hq_re ⟨le_rfl, zero_le_one⟩
          ⟨zero_le_one, le_rfl⟩)).mono_set (Ioc_subset_Ioc_left (by norm_num))
    have hexp_half : Real.exp (-(w.re / 2)) ≤ (m ! : ℝ) * (2 : ℝ) ^ m * w.re ^ (-(a.re + 1)) := by
      have hm_ge : a.re + 1 ≤ (m : ℝ) := Nat.le_ceil _
      have h1 : Real.exp (-(w.re / 2)) ≤ ((w.re / 2) ^ m / (m ! : ℝ))⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp (w.re / 2) (by positivity) m)
      have h2 : ((w.re / 2) ^ m / (m ! : ℝ))⁻¹ = (m ! : ℝ) * (2 : ℝ) ^ m * w.re ^ (-(m : ℝ)) := by
        rw [inv_div, div_pow, div_eq_mul_inv, inv_div, Real.rpow_neg hw_pos.le, Real.rpow_natCast]
        ring
      have h3 : w.re ^ (-(m : ℝ)) ≤ w.re ^ (-(a.re + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hw1 (by linarith)
      rw [h2] at h1
      exact h1.trans (by gcongr)
    have hI₂_oo : I₂ = ∫ t in Ioo (1 / 2 : ℝ) 1,
        exp (-w * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1) :=
      (setIntegral_congr_set Ioo_ae_eq_Ioc).symm
    have hIt_oo : I_tail = ∫ t in Ioo (1 / 2 : ℝ) 1, t ^ (a.re - 1) * (1 - t) ^ ((b - a).re - 1) :=
      (setIntegral_congr_set Ioo_ae_eq_Ioc).symm
    have hpt : ∀ t ∈ Ioo (1 / 2 : ℝ) 1,
        ‖exp (-w * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1)‖ ≤
          Real.exp (-(w.re / 2)) * (t ^ (a.re - 1) * (1 - t) ^ ((b - a).re - 1)) := fun t ht ↦ by
      have ht0 : 0 < t := lt_trans (by norm_num) ht.1
      rw [norm_mul, norm_mul, Complex.norm_exp, norm_cpow_eq_rpow_re_of_pos ht0,
        show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2)]
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, one_re,
        sub_re]
      have hexp : Real.exp (-(w.re * t)) ≤ Real.exp (-(w.re / 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.1])
      have hrw : (b.re - a.re - 1) = (b - a).re - 1 := by simp [sub_re]
      rw [hrw, mul_assoc]
      exact mul_le_mul_of_nonneg_right hexp
        (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
    calc ‖I₂‖ = ‖∫ t in Ioo (1 / 2 : ℝ) 1,
          exp (-w * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1)‖ := by rw [hI₂_oo]
      _ ≤ ∫ t in Ioo (1 / 2 : ℝ) 1,
          ‖exp (-w * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioo (1 / 2 : ℝ) 1,
            Real.exp (-(w.re / 2)) * (t ^ (a.re - 1) * (1 - t) ^ ((b - a).re - 1)) :=
          setIntegral_mono_on (hI₂_int.mono_set Ioo_subset_Ioc_self).norm
            ((hIt_int.mono_set Ioo_subset_Ioc_self).const_mul _) measurableSet_Ioo hpt
      _ = Real.exp (-(w.re / 2)) * I_tail := by rw [integral_const_mul, ← hIt_oo]
      _ ≤ ((m ! : ℝ) * (2 : ℝ) ^ m * w.re ^ (-(a.re + 1))) * I_tail := by gcongr
      _ = C₂ * w.re ^ (-(a.re + 1)) := by dsimp [C₂]; ring
  have hR₂_le : ‖R₂‖ ≤ C₃ * w.re ^ (-(a.re + 1)) := by
    have hR₂_int := href_int.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2))
    have hdom_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(w.re / 2 * t)) * t ^ (a.re - 1))
        (Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha (half_pos hw_pos)).congr_fun
        (fun _ _ ↦ by rw [mul_comm]) measurableSet_Ioi
    have hpt : ∀ t ∈ Ioi (1 / 2 : ℝ),
        ‖exp (-w * t) * (t : ℂ) ^ (a - 1)‖ ≤
          Real.exp (-(w.re / 4)) * (Real.exp (-(w.re / 2 * t)) * t ^ (a.re - 1)) := fun t ht ↦ by
      have ht0 : 0 < t := lt_trans (by norm_num) ht
      rw [norm_mul, Complex.norm_exp, norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sub_re, one_re]
      have hexp : Real.exp (-(w.re * t)) ≤ Real.exp (-(w.re / 4)) * Real.exp (-(w.re / 2 * t)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [ht.out])
      exact (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg ht0.le (a.re - 1))).trans_eq
        (mul_assoc _ _ _)
    have hexp_inv : Real.exp (-(w.re / 4)) ≤ 4 * w.re⁻¹ := by
      have h1 : w.re / 4 ≤ Real.exp (w.re / 4) := by linarith [Real.add_one_le_exp (w.re / 4)]
      rw [Real.exp_neg]
      calc (Real.exp (w.re / 4))⁻¹ ≤ (w.re / 4)⁻¹ := inv_anti₀ (by positivity) h1
        _ = 4 * w.re⁻¹ := by rw [inv_div]; ring
    have hgam : ∫ t in Ioi (0 : ℝ), Real.exp (-(w.re / 2 * t)) * t ^ (a.re - 1) =
        (2 : ℝ) ^ a.re * Real.Gamma a.re * w.re ^ (-a.re) := by
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha (half_pos hw_pos)
      have hc : ∫ t in Ioi (0 : ℝ), Real.exp (-(w.re / 2 * t)) * t ^ (a.re - 1) =
          ∫ t in Ioi (0 : ℝ), t ^ (a.re - 1) * Real.exp (-(w.re / 2 * t)) :=
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
      rw [hc, h, one_div, Real.inv_rpow (half_pos hw_pos).le, Real.div_rpow hw_pos.le zero_le_two,
        inv_div, div_eq_mul_inv, ← Real.rpow_neg hw_pos.le]
      ring
    have hpow_add : w.re⁻¹ * w.re ^ (-a.re) = w.re ^ (-(a.re + 1)) := by
      nth_rw 1 [← Real.rpow_neg_one w.re]
      rw [← Real.rpow_add hw_pos]; congr 1; ring
    calc ‖R₂‖ ≤ ∫ t in Ioi (1 / 2 : ℝ), ‖exp (-w * t) * (t : ℂ) ^ (a - 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (1 / 2 : ℝ),
            Real.exp (-(w.re / 4)) * (Real.exp (-(w.re / 2 * t)) * t ^ (a.re - 1)) :=
          setIntegral_mono_on hR₂_int.norm
            ((hdom_int.mono_set (Ioi_subset_Ioi (by norm_num))).const_mul _) measurableSet_Ioi hpt
      _ = Real.exp (-(w.re / 4)) *
            ∫ t in Ioi (1 / 2 : ℝ), Real.exp (-(w.re / 2 * t)) * t ^ (a.re - 1) :=
          integral_const_mul _ _
      _ ≤ Real.exp (-(w.re / 4)) *
            ∫ t in Ioi (0 : ℝ), Real.exp (-(w.re / 2 * t)) * t ^ (a.re - 1) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hdom_int
              (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
                  positivity)
              (Eventually.of_forall (Ioi_subset_Ioi (by norm_num))))
            (Real.exp_pos _).le
      _ ≤ (4 * w.re⁻¹) * ((2 : ℝ) ^ a.re * Real.Gamma a.re * w.re ^ (-a.re)) := by
          rw [hgam]; gcongr
      _ = C₃ * w.re ^ (-(a.re + 1)) := by dsimp [C₃]; rw [← hpow_add]; ring
  have herr_sum : ‖R₁ + I₂ - R₂‖ ≤ K₀ * w.re ^ (-(a.re + 1)) := by
    calc ‖R₁ + I₂ - R₂‖ ≤ ‖R₁‖ + ‖I₂‖ + ‖R₂‖ := by
          linarith [norm_sub_le (R₁ + I₂) R₂, norm_add_le R₁ I₂]
      _ ≤ (C₁ + C₂ + C₃) * w.re ^ (-(a.re + 1)) := by linarith
  have hwa_norm : ‖w ^ a‖ ≤ ‖w‖ ^ a.re * Real.exp (Real.pi * |a.im|) := by
    rw [cpow_def_of_ne_zero hw0, Complex.norm_exp, mul_re, log_re, log_im, Real.exp_sub,
      Real.exp_mul, Real.exp_log hzn, div_eq_mul_inv, ← Real.exp_neg]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    exact (neg_le_abs _).trans <| by rw [abs_mul]; gcongr; exact Complex.abs_arg_le_pi w
  have hcancel : w ^ a * (Gamma b / (Gamma a * Gamma (b - a)) * (Gamma a * w ^ (-a))) =
      Gamma b / Gamma (b - a) := by
    have hpow1 : w ^ a * w ^ (-a) = 1 := by rw [← cpow_add _ _ hw0, add_neg_cancel, cpow_zero]
    calc w ^ a * (Gamma b / (Gamma a * Gamma (b - a)) * (Gamma a * w ^ (-a)))
        = (Gamma b / Gamma (b - a)) * (Gamma a * (Gamma a)⁻¹) * (w ^ a * w ^ (-a)) := by ring
      _ = Gamma b / Gamma (b - a) := by rw [mul_inv_cancel₀ hGa, hpow1, mul_one, mul_one]
  have hid : w ^ a * kummerM a b (-w) - Gamma b / Gamma (b - a) =
      w ^ a * (Gamma b / (Gamma a * Gamma (b - a))) * (R₁ + I₂ - R₂) := by
    rw [kummerM_eq_euler_integral_of_re ha hab (-w)]
    have hsub' : ∫ t in (0 : ℝ)..1,
          exp (-w * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1) =
        Gamma a * w ^ (-a) + (R₁ + I₂ - R₂) := by
      linear_combination hsub_int
    rw [hsub', mul_add (Gamma b / (Gamma a * Gamma (b - a))), mul_add (w ^ a), hcancel,
      add_sub_cancel_left, mul_assoc (w ^ a)]
  have hpow_comb : ‖w‖ ^ a.re * w.re ^ (-(a.re + 1)) = (‖w‖ / w.re) ^ a.re * w.re⁻¹ := by
    rw [Real.div_rpow hzn.le hw_pos.le,
      show -(a.re + 1) = -a.re + (-1) by ring, Real.rpow_add hw_pos, Real.rpow_neg hw_pos.le,
      Real.rpow_neg_one]
    ring
  rw [hid, norm_mul, norm_mul]
  calc ‖w ^ a‖ * ‖Gamma b / (Gamma a * Gamma (b - a))‖ * ‖R₁ + I₂ - R₂‖
      ≤ (‖w‖ ^ a.re * Real.exp (Real.pi * |a.im|)) * ‖Gamma b / (Gamma a * Gamma (b - a))‖ *
          (K₀ * w.re ^ (-(a.re + 1))) := by gcongr
    _ = ‖Gamma b / (Gamma a * Gamma (b - a))‖ * K₀ * Real.exp (Real.pi * |a.im|) *
          (‖w‖ ^ a.re * w.re ^ (-(a.re + 1))) := by ring
    _ = ‖Gamma b / (Gamma a * Gamma (b - a))‖ * K₀ * Real.exp (Real.pi * |a.im|) *
          (‖w‖ / w.re) ^ a.re * w.re⁻¹ := by rw [hpow_comb]; ring
    _ ≤ K * Real.exp (Real.pi * |a.im|) * (‖w‖ / w.re) ^ a.re * w.re⁻¹ := by
        have hK_le : ‖Gamma b / (Gamma a * Gamma (b - a))‖ * K₀ ≤ K := by dsimp [K]; linarith
        gcongr

/-- **Explicit Stolz-sectorial error bound in the left half-plane** for `Complex.kummerM`:
for `0 < a.re < b.re` and `0 < δ`, there exists `C > 0` such that whenever `1 ≤ (-z).re` and
`δ * ‖z‖ ≤ (-z).re`,
`‖(-z) ^ a * Complex.kummerM a b z - Γ(b) / Γ(b - a)‖ ≤ C * ‖z‖⁻¹`. -/
theorem exists_bound_kummerM_neg_sector {a b : ℂ} (ha : 0 < a.re) (hab : a.re < b.re)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ z : ℂ, 1 ≤ (-z).re → δ * ‖z‖ ≤ (-z).re →
      ‖(-z) ^ a * kummerM a b z - Gamma b / Gamma (b - a)‖ ≤ C * ‖z‖⁻¹ := by
  obtain ⟨K, hK, hbd⟩ := kummerM_neg_sector_core_bound ha hab
  let C : ℝ := K * Real.exp (Real.pi * |a.im|) * δ ^ (-(a.re + 1))
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun z hz1 hsec ↦ ?_⟩
  have hnorm : 0 < ‖z‖ := by
    have : 0 < (-z).re := by linarith
    have hne : z ≠ 0 := fun h ↦ by simp [h] at this
    exact norm_pos_iff.mpr hne
  have hzre : 0 < (-z).re := by linarith
  have hle : ‖-z‖ / (-z).re ≤ δ⁻¹ := by
    rw [norm_neg, div_le_iff₀ hzre, ← div_eq_inv_mul, le_div_iff₀' hδ]
    exact hsec
  have hrpow : (‖-z‖ / (-z).re) ^ a.re ≤ δ ^ (-a.re) := by
    have h := Real.rpow_le_rpow (by positivity) hle ha.le
    rwa [Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le] at h
  have hinv : (-z).re⁻¹ ≤ δ⁻¹ * ‖z‖⁻¹ :=
    (inv_anti₀ (mul_pos hδ hnorm) hsec).trans_eq (mul_inv _ _)
  have hcore := hbd (-z) hz1
  rw [neg_neg] at hcore
  calc ‖(-z) ^ a * kummerM a b z - Gamma b / Gamma (b - a)‖
      ≤ K * Real.exp (Real.pi * |a.im|) * (‖-z‖ / (-z).re) ^ a.re * (-z).re⁻¹ := hcore
    _ ≤ K * Real.exp (Real.pi * |a.im|) * δ ^ (-a.re) * (δ⁻¹ * ‖z‖⁻¹) := by gcongr
    _ = C * ‖z‖⁻¹ := by
        dsimp [C]
        rw [show -(a.re + 1) = -a.re + (-1) by ring, Real.rpow_add hδ, Real.rpow_neg_one]
        ring

/-- **Big-$O$ Stolz-sectorial asymptotic in the left half-plane**: for `0 < a.re < b.re` and
`0 < δ`,
`(-z)^a * Complex.kummerM a b z - Γ(b) / Γ(b - a) = O(‖z‖⁻¹)` as `‖z‖ → ∞` within the sector
`{z : ℂ | δ * ‖z‖ ≤ (-z).re}`. -/
theorem kummerM_neg_sector_isBigO {a b : ℂ} (ha : 0 < a.re) (hab : a.re < b.re)
    {δ : ℝ} (hδ : 0 < δ) :
    (fun z : ℂ ↦ (-z) ^ a * kummerM a b z - Gamma b / Gamma (b - a)) =O[
        comap norm atTop ⊓ 𝓟 {z : ℂ | δ * ‖z‖ ≤ (-z).re}] (fun z : ℂ ↦ ‖z‖⁻¹) := by
  obtain ⟨C, hC, hbd⟩ := exists_bound_kummerM_neg_sector ha hab hδ
  let l : Filter ℂ := comap norm atTop ⊓ 𝓟 {z : ℂ | δ * ‖z‖ ≤ (-z).re}
  have hl_sec : ∀ᶠ z : ℂ in l, δ * ‖z‖ ≤ (-z).re := mem_inf_of_right (mem_principal_self _)
  have hl_norm : Tendsto norm l atTop := tendsto_comap.mono_left inf_le_left
  have hl_re : Tendsto (fun z : ℂ ↦ (-z).re) l atTop :=
    tendsto_atTop_mono' l hl_sec (hl_norm.const_mul_atTop hδ)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hl_re.eventually (eventually_ge_atTop (1 : ℝ)), hl_sec] with z hz1 hsec
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
  exact hbd z hz1 hsec

/-- **Limit form of the left-half-plane sectorial asymptotic**: for `0 < a.re < b.re` and `0 < δ`,
`(-z)^a * Complex.kummerM a b z → Γ(b) / Γ(b - a)` as `‖z‖ → ∞` within
`{z : ℂ | δ * ‖z‖ ≤ (-z).re}`. -/
theorem tendsto_cpow_mul_kummerM_neg_sector {a b : ℂ} (ha : 0 < a.re) (hab : a.re < b.re)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun z : ℂ ↦ (-z) ^ a * kummerM a b z)
      (comap norm atTop ⊓ 𝓟 {z : ℂ | δ * ‖z‖ ≤ (-z).re}) (𝓝 (Gamma b / Gamma (b - a))) := by
  let l : Filter ℂ := comap norm atTop ⊓ 𝓟 {z : ℂ | δ * ‖z‖ ≤ (-z).re}
  have hl_inv : Tendsto (fun z : ℂ ↦ ‖z‖⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_comap.mono_left inf_le_left)
  have hsub : Tendsto (fun z : ℂ ↦ (-z) ^ a * kummerM a b z - Gamma b / Gamma (b - a)) l (𝓝 0) :=
    (kummerM_neg_sector_isBigO ha hab hδ).trans_tendsto hl_inv
  have hlim : Tendsto (fun z : ℂ ↦ (-z) ^ a * kummerM a b z) l (𝓝 (Gamma b / Gamma (b - a))) := by
    simpa using hsub.add (tendsto_const_nhds (x := Gamma b / Gamma (b - a)))
  exact hlim

/-- **Explicit Stolz-sectorial error bound in the right half-plane** for `Complex.kummerM`:
for `0 < a.re < b.re` and `0 < δ`, there exists `C > 0` such that whenever `1 ≤ z.re` and
`δ * ‖z‖ ≤ z.re`,
`‖z ^ (b - a) * Complex.exp (-z) * Complex.kummerM a b z - Γ(b) / Γ(a)‖ ≤ C * ‖z‖⁻¹`. -/
theorem exists_bound_kummerM_pos_sector {a b : ℂ} (ha : 0 < a.re) (hab : a.re < b.re)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ z : ℂ, 1 ≤ z.re → δ * ‖z‖ ≤ z.re →
      ‖z ^ (b - a) * exp (-z) * kummerM a b z - Gamma b / Gamma a‖ ≤ C * ‖z‖⁻¹ := by
  have hb_re : 0 < b.re := ha.trans hab
  have hq_re : 0 < (b - a).re := by simp only [sub_re]; linarith
  have hqb_re : (b - a).re < b.re := by simp only [sub_re]; linarith
  obtain ⟨C, hC, hbd⟩ := exists_bound_kummerM_neg_sector hq_re hqb_re hδ
  refine ⟨C, hC, fun z hz1 hsec ↦ ?_⟩
  have hk := kummerM_kummer_transform a (add_natCast_ne_zero_of_re_pos hb_re) z
  have hsimp : z ^ (b - a) * exp (-z) * kummerM a b z =
      (-(-z)) ^ (b - a) * kummerM (b - a) b (-z) := by
    rw [hk, neg_neg, show z ^ (b - a) * exp (-z) * (exp z * kummerM (b - a) b (-z)) =
      z ^ (b - a) * (exp (-z) * exp z) * kummerM (b - a) b (-z) by ring,
      ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hGeq : Gamma b / Gamma a = Gamma b / Gamma (b - (b - a)) := by rw [sub_sub_cancel]
  rw [hsimp, hGeq]
  have hbd' := hbd (-z) (by simpa using hz1) (by simpa using hsec)
  simpa only [norm_neg, neg_neg] using hbd'

/-- **Big-$O$ Stolz-sectorial asymptotic in the right half-plane**: for `0 < a.re < b.re` and
`0 < δ`,
`z^(b - a) * exp(-z) * Complex.kummerM a b z - Γ(b) / Γ(a) = O(‖z‖⁻¹)` as `‖z‖ → ∞` within the
sector `{z : ℂ | δ * ‖z‖ ≤ z.re}`. -/
theorem kummerM_pos_sector_isBigO {a b : ℂ} (ha : 0 < a.re) (hab : a.re < b.re)
    {δ : ℝ} (hδ : 0 < δ) :
    (fun z : ℂ ↦ z ^ (b - a) * exp (-z) * kummerM a b z - Gamma b / Gamma a) =O[
        comap norm atTop ⊓ 𝓟 {z : ℂ | δ * ‖z‖ ≤ z.re}] (fun z : ℂ ↦ ‖z‖⁻¹) := by
  obtain ⟨C, hC, hbd⟩ := exists_bound_kummerM_pos_sector ha hab hδ
  let l : Filter ℂ := comap norm atTop ⊓ 𝓟 {z : ℂ | δ * ‖z‖ ≤ z.re}
  have hl_sec : ∀ᶠ z : ℂ in l, δ * ‖z‖ ≤ z.re := mem_inf_of_right (mem_principal_self _)
  have hl_norm : Tendsto norm l atTop := tendsto_comap.mono_left inf_le_left
  have hl_re : Tendsto (fun z : ℂ ↦ z.re) l atTop :=
    tendsto_atTop_mono' l hl_sec (hl_norm.const_mul_atTop hδ)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hl_re.eventually (eventually_ge_atTop (1 : ℝ)), hl_sec] with z hz1 hsec
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
  exact hbd z hz1 hsec

/-- **Limit form of the right-half-plane sectorial asymptotic**: for `0 < a.re < b.re` and
`0 < δ`,
`z^(b - a) * exp(-z) * Complex.kummerM a b z → Γ(b) / Γ(a)` as `‖z‖ → ∞` within
`{z : ℂ | δ * ‖z‖ ≤ z.re}`. -/
theorem tendsto_exp_neg_mul_cpow_mul_kummerM_pos_sector {a b : ℂ} (ha : 0 < a.re)
    (hab : a.re < b.re) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun z : ℂ ↦ z ^ (b - a) * exp (-z) * kummerM a b z)
      (comap norm atTop ⊓ 𝓟 {z : ℂ | δ * ‖z‖ ≤ z.re}) (𝓝 (Gamma b / Gamma a)) := by
  let l : Filter ℂ := comap norm atTop ⊓ 𝓟 {z : ℂ | δ * ‖z‖ ≤ z.re}
  have hl_inv : Tendsto (fun z : ℂ ↦ ‖z‖⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_comap.mono_left inf_le_left)
  have hsub : Tendsto (fun z : ℂ ↦ z ^ (b - a) * exp (-z) * kummerM a b z - Gamma b / Gamma a)
      l (𝓝 0) :=
    (kummerM_pos_sector_isBigO ha hab hδ).trans_tendsto hl_inv
  have hlim : Tendsto (fun z : ℂ ↦ z ^ (b - a) * exp (-z) * kummerM a b z) l
      (𝓝 (Gamma b / Gamma a)) := by
    simpa using hsub.add (tendsto_const_nhds (x := Gamma b / Gamma a))
  exact hlim

/-- **Stokes boundary-line counterexample (left half-plane)**: along the vertical line
`z(y) = -1 + i * y` (`Re z = -1 < 0`, `‖z(y)‖ → ∞`), `(-z) ^ 1 * kummerM 1 2 z` differs from
`Γ(2) / Γ(1) = 1` by `-exp (-1 + i * y)` of constant modulus `exp (-1) > 0`, so the
half-plane limit `Re z < 0` fails. -/
theorem not_tendsto_kummerM_halfPlane_neg :
    (∀ y : ℝ, (-(-1 + (y : ℂ) * I)) ^ (1 : ℂ) * kummerM 1 2 (-1 + (y : ℂ) * I) -
        Gamma 2 / Gamma 1 = -exp (-1 + (y : ℂ) * I)) ∧
      (∀ y : ℝ, ‖(-(-1 + (y : ℂ) * I)) ^ (1 : ℂ) * kummerM 1 2 (-1 + (y : ℂ) * I) -
        Gamma 2 / Gamma 1‖ = Real.exp (-1)) ∧
      ¬ Tendsto (fun z : ℂ ↦ (-z) ^ (1 : ℂ) * kummerM 1 2 z)
        (comap norm atTop ⊓ 𝓟 {z : ℂ | z.re < 0}) (𝓝 (Gamma 2 / Gamma 1)) := by
  have hG2 : Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Gamma_add_one _ one_ne_zero, Gamma_one, mul_one]
  have hG : Gamma (2 : ℂ) / Gamma (1 : ℂ) = 1 := by
    rw [hG2, Gamma_one, div_one]
  have heq : ∀ y : ℝ, (-(-1 + (y : ℂ) * I)) ^ (1 : ℂ) * kummerM 1 2 (-1 + (y : ℂ) * I) -
      Gamma 2 / Gamma 1 = -exp (-1 + (y : ℂ) * I) := fun y ↦ by
    let z : ℂ := -1 + (y : ℂ) * I
    have hz : z ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z] at this
    change (-z) ^ (1 : ℂ) * kummerM 1 2 z - Gamma 2 / Gamma 1 = -exp z
    rw [cpow_one, kummerM_one_two hz, hG]
    have hmul : (-z) * ((exp z - 1) / z) = 1 - exp z := by field_simp [hz]; ring
    rw [hmul]; ring
  have hnorm : ∀ y : ℝ, ‖(-(-1 + (y : ℂ) * I)) ^ (1 : ℂ) * kummerM 1 2 (-1 + (y : ℂ) * I) -
      Gamma 2 / Gamma 1‖ = Real.exp (-1) := fun y ↦ by
    rw [heq y, norm_neg, Complex.norm_exp]; simp
  refine ⟨heq, hnorm, fun htend ↦ ?_⟩
  let g : ℝ → ℂ := fun y ↦ -1 + (y : ℂ) * I
  have hg_norm : Tendsto (fun y : ℝ ↦ ‖g y‖) atTop atTop :=
    tendsto_atTop_mono (fun y ↦ (le_abs_self y).trans
      (by simpa [g] using Complex.abs_im_le_norm (g y))) tendsto_id
  have hg_mem : ∀ y : ℝ, (g y).re < 0 := fun y ↦ by simp [g]
  have hcomp : Tendsto (fun y : ℝ ↦ (-g y) ^ (1 : ℂ) * kummerM 1 2 (g y))
      atTop (𝓝 (Gamma 2 / Gamma 1)) :=
    htend.comp (tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hg_norm,
      tendsto_principal.mpr (Eventually.of_forall hg_mem)⟩)
  have hnorm_lim : Tendsto (fun y : ℝ ↦
      ‖(-g y) ^ (1 : ℂ) * kummerM 1 2 (g y) - Gamma 2 / Gamma 1‖) atTop (𝓝 0) := by
    have h0 := (hcomp.sub (tendsto_const_nhds (x := Gamma 2 / Gamma 1))).norm
    rwa [sub_self, norm_zero] at h0
  have hconst : (fun y : ℝ ↦ ‖(-g y) ^ (1 : ℂ) * kummerM 1 2 (g y) - Gamma 2 / Gamma 1‖) =
      fun _ ↦ Real.exp (-1) := funext hnorm
  rw [hconst] at hnorm_lim
  exact (Real.exp_pos (-1)).ne' (tendsto_nhds_unique hnorm_lim tendsto_const_nhds).symm

/-- **Stokes boundary-line counterexample (right half-plane)**: along the vertical line
`z(y) = 1 + i * y` (`Re z = 1 > 0`, `‖z(y)‖ → ∞`), `z ^ (2 - 1) * exp (-z) * kummerM 1 2 z`
differs from `Γ(2) / Γ(1) = 1` by `-exp (-(1 + i * y))` of constant modulus `exp (-1) > 0`, so
the half-plane limit `0 < Re z` fails. -/
theorem not_tendsto_kummerM_halfPlane_pos :
    (∀ y : ℝ, (1 + (y : ℂ) * I) ^ ((2 : ℂ) - 1) * exp (-(1 + (y : ℂ) * I)) *
        kummerM 1 2 (1 + (y : ℂ) * I) - Gamma 2 / Gamma 1 = -exp (-(1 + (y : ℂ) * I))) ∧
      (∀ y : ℝ, ‖(1 + (y : ℂ) * I) ^ ((2 : ℂ) - 1) * exp (-(1 + (y : ℂ) * I)) *
        kummerM 1 2 (1 + (y : ℂ) * I) - Gamma 2 / Gamma 1‖ = Real.exp (-1)) ∧
      ¬ Tendsto (fun z : ℂ ↦ z ^ ((2 : ℂ) - 1) * exp (-z) * kummerM 1 2 z)
        (comap norm atTop ⊓ 𝓟 {z : ℂ | 0 < z.re}) (𝓝 (Gamma 2 / Gamma 1)) := by
  have hG2 : Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Gamma_add_one _ one_ne_zero, Gamma_one, mul_one]
  have hG : Gamma (2 : ℂ) / Gamma (1 : ℂ) = 1 := by
    rw [hG2, Gamma_one, div_one]
  have heq : ∀ y : ℝ, (1 + (y : ℂ) * I) ^ ((2 : ℂ) - 1) * exp (-(1 + (y : ℂ) * I)) *
      kummerM 1 2 (1 + (y : ℂ) * I) - Gamma 2 / Gamma 1 = -exp (-(1 + (y : ℂ) * I)) := fun y ↦ by
    let z : ℂ := 1 + (y : ℂ) * I
    have hz : z ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z] at this
    change z ^ ((2 : ℂ) - 1) * exp (-z) * kummerM 1 2 z - Gamma 2 / Gamma 1 = -exp (-z)
    rw [show (2 : ℂ) - 1 = 1 by ring, cpow_one, kummerM_one_two hz, hG]
    have hexp_cancel : exp (-z) * exp z = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    calc z * exp (-z) * ((exp z - 1) / z) - 1
        = (z / z) * (exp (-z) * exp z - exp (-z)) - 1 := by ring
      _ = 1 * (1 - exp (-z)) - 1 := by rw [div_self hz, hexp_cancel]
      _ = -exp (-z) := by ring
  have hnorm : ∀ y : ℝ, ‖(1 + (y : ℂ) * I) ^ ((2 : ℂ) - 1) * exp (-(1 + (y : ℂ) * I)) *
      kummerM 1 2 (1 + (y : ℂ) * I) - Gamma 2 / Gamma 1‖ = Real.exp (-1) := fun y ↦ by
    rw [heq y, norm_neg, Complex.norm_exp]; simp
  refine ⟨heq, hnorm, fun htend ↦ ?_⟩
  let g : ℝ → ℂ := fun y ↦ 1 + (y : ℂ) * I
  have hg_norm : Tendsto (fun y : ℝ ↦ ‖g y‖) atTop atTop :=
    tendsto_atTop_mono (fun y ↦ (le_abs_self y).trans
      (by simpa [g] using Complex.abs_im_le_norm (g y))) tendsto_id
  have hg_mem : ∀ y : ℝ, 0 < (g y).re := fun y ↦ by simp [g]
  have hcomp : Tendsto (fun y : ℝ ↦ (g y) ^ ((2 : ℂ) - 1) * exp (-g y) * kummerM 1 2 (g y))
      atTop (𝓝 (Gamma 2 / Gamma 1)) :=
    htend.comp (tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hg_norm,
      tendsto_principal.mpr (Eventually.of_forall hg_mem)⟩)
  have hnorm_lim : Tendsto (fun y : ℝ ↦
      ‖(g y) ^ ((2 : ℂ) - 1) * exp (-g y) * kummerM 1 2 (g y) - Gamma 2 / Gamma 1‖)
      atTop (𝓝 0) := by
    have h0 := (hcomp.sub (tendsto_const_nhds (x := Gamma 2 / Gamma 1))).norm
    rwa [sub_self, norm_zero] at h0
  have hconst : (fun y : ℝ ↦
      ‖(g y) ^ ((2 : ℂ) - 1) * exp (-g y) * kummerM 1 2 (g y) - Gamma 2 / Gamma 1‖) =
      fun _ ↦ Real.exp (-1) := funext hnorm
  rw [hconst] at hnorm_lim
  exact (Real.exp_pos (-1)).ne' (tendsto_nhds_unique hnorm_lim tendsto_const_nhds).symm

end Complex

end
