/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.DunklTransform.TranslateKernel
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Rösler's One-Dimensional Dunkl Product Formula and $L^p$ Translation Operator

Proves Rösler's product formula for `Complex.dunklKernel1D` against `Real.dunklTranslateKernel`,
and constructs the pointwise Dunkl translation operator `MeasureTheory.dunklTranslateFun`, proving
its commutativity, eigenfunction identity on `Complex.dunklKernel1D`, support propagation,
$L^\infty$ bound, uniform $L^p(\mu_k)$ boundedness (`≤ 4`) for all `1 ≤ p ≤ ∞`, and intertwining
with `MeasureTheory.dunklIntegral1D`.

## Main declarations

* `Complex.dunklKernel1D_mul_eq_integral`: Rösler's product formula
  `E_k(z, x) E_k(z, y) = ∫ w, E_k(z, w) W_k(x, y, w) dμ_k(w)` for `-1 / 2 < k` and `x, y ≠ 0`.
* `MeasureTheory.dunklTranslateFun`, `MeasureTheory.dunklTranslateFun_def`,
  `MeasureTheory.dunklTranslateFun_zero_left`, `MeasureTheory.dunklTranslateFun_zero_right`,
  `MeasureTheory.dunklTranslateFun_neg_one_half`, `MeasureTheory.dunklTranslateFun_comm`,
  `MeasureTheory.dunklTranslateFun_dunklKernel1D`, `MeasureTheory.dunklTranslateFun_support_subset`,
  `MeasureTheory.norm_dunklTranslateFun_le_of_bdd`, `MeasureTheory.eLpNorm_dunklTranslateFun_le`,
  `MeasureTheory.dunklIntegral1D_dunklTranslateFun`: pointwise Dunkl translation operator,
  eigenfunction identity on `Complex.dunklKernel1D`, support propagation, $L^\infty$ bound,
  uniform $L^p(\mu_k)$ boundedness (`≤ 4`) for all `1 ≤ p ≤ ∞`, and Fourier-Dunkl intertwining.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal Nat Real

/-! ### 1. Rösler's One-Dimensional Product Formula -/

namespace Complex

private lemma dunklMehlerConst_mul_intervalIntegral {k : ℝ} (hk : -1 / 2 < k) :
    Real.dunklMehlerConst k * ∫ v in (-1 : ℝ)..1, (1 - v ^ 2) ^ (k - 1 / 2) = 1 := by
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  exact Real.dunklMehlerConst_mul_Ioo hk

private lemma intervalIntegrable_pow_mul_one_sub_sq_rpow (m : ℕ) {k : ℝ} (hk : -1 / 2 < k) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ m * (1 - t ^ 2) ^ (k - 1 / 2)) volume (-1) 1 := by
  have hw := Real.integrableOn_Ioo_one_sub_sq_rpow_k hk
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
    (hw.mono' ((continuous_pow m).aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h1t : 0 ≤ (1 - t ^ 2) ^ (k - 1 / 2) := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h1t]
  exact mul_le_of_le_one_left h1t (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))

private lemma sum_integral_mul_eq {k : ℝ} (hk : -1 / 2 < k) (m : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range m,
        (∫ v in (-1 : ℝ)..1, v ^ j * (1 - v ^ 2) ^ (k - 1 / 2)) * f j) =
      ∫ v in (-1 : ℝ)..1,
        (∑ j ∈ Finset.range m, f j * v ^ j) * (1 - v ^ 2) ^ (k - 1 / 2) := by
  have hsum := intervalIntegral.integral_finsetSum (s := Finset.range m) (a := (-1 : ℝ)) (b := 1)
    (fun j _ ↦ (intervalIntegrable_pow_mul_one_sub_sq_rpow j hk).const_mul (f j))
  rw [show (fun v : ℝ ↦ (∑ j ∈ Finset.range m, f j * v ^ j) * (1 - v ^ 2) ^ (k - 1 / 2)) =
      fun v : ℝ ↦ ∑ j ∈ Finset.range m, f j * (v ^ j * (1 - v ^ 2) ^ (k - 1 / 2)) from by
      ext v; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hsum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [intervalIntegral.integral_const_mul, mul_comm]

private lemma integral_v_mul_add_pow_one_sub_sq_rpow {k : ℝ} (hk : -1 / 2 < k) (n : ℕ)
    (A B : ℝ) :
    ∫ v in (-1 : ℝ)..1, v * (A + B * v) ^ (n + 1) * (1 - v ^ 2) ^ (k - 1 / 2) =
      ((n + 1 : ℝ) * B / (2 * k + 1)) *
        ∫ v in (-1 : ℝ)..1, (A + B * v) ^ n * (1 - v ^ 2) ^ (k + 1 / 2) := by
  let F : ℝ → ℝ := fun v ↦ (A + B * v) ^ (n + 1) * (1 - v ^ 2) ^ (k + 1 / 2)
  let G1 : ℝ → ℝ := fun v ↦ (n + 1 : ℝ) * B * (A + B * v) ^ n * (1 - v ^ 2) ^ (k + 1 / 2)
  let G2 : ℝ → ℝ := fun v ↦
    (2 * k + 1) * v * (A + B * v) ^ (n + 1) * (1 - v ^ 2) ^ (k - 1 / 2)
  have hF_deriv : ∀ v ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (G1 v - G2 v) v := fun v hv ↦ by
    have h1v : 1 - v ^ 2 ≠ 0 := (by nlinarith [hv.1, hv.2] : 0 < 1 - v ^ 2).ne'
    have hlin : HasDerivAt (fun t : ℝ ↦ A + B * t) B v := by
      simpa using ((hasDerivAt_id v).const_mul B).const_add A
    have h1 : HasDerivAt (fun t : ℝ ↦ (A + B * t) ^ (n + 1))
        ((n + 1 : ℝ) * (A + B * v) ^ n * B) v :=
      (hlin.pow (n + 1)).congr_deriv (by simp)
    have hquad : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * v) v := by
      simpa using (hasDerivAt_pow 2 v).const_sub 1
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (k + 1 / 2))
        ((k + 1 / 2) * (1 - v ^ 2) ^ (k - 1 / 2) * (-2 * v)) v := by
      have hr := (Real.hasDerivAt_rpow_const (Or.inl h1v) (p := k + 1 / 2)).comp v hquad
      exact hr.congr_deriv (by rw [show k + 1 / 2 - 1 = k - 1 / 2 by ring])
    exact (h1.mul h2).congr_deriv (by dsimp [G1, G2]; ring)
  have hG1_int : IntervalIntegrable G1 volume (-1) 1 :=
    ((continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)).pow n)).mul
      ((continuous_const.sub (continuous_pow 2)).rpow_const
        fun _ ↦ Or.inr (by linarith))).intervalIntegrable (-1) 1
  have hG2_int : IntervalIntegrable G2 volume (-1) 1 := by
    have h0 := (intervalIntegrable_pow_mul_one_sub_sq_rpow 0 hk).mul_continuousOn
      (g := fun v : ℝ ↦ (2 * k + 1) * v * (A + B * v) ^ (n + 1)) (by fun_prop)
    have heq : (fun v : ℝ ↦ (v ^ 0 * (1 - v ^ 2) ^ (k - 1 / 2)) *
        ((2 * k + 1) * v * (A + B * v) ^ (n + 1))) = G2 := by ext v; dsimp [G2]; ring
    rwa [heq] at h0
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    (((continuous_const.add (continuous_const.mul continuous_id)).pow (n + 1)).mul
      ((continuous_const.sub (continuous_pow 2)).rpow_const
        fun _ ↦ Or.inr (by linarith))).continuousOn hF_deriv (hG1_int.sub hG2_int)
  have hkpos : k + 1 / 2 ≠ 0 := by linarith
  have hF1 : F 1 = 0 := by dsimp [F]; norm_num [Real.zero_rpow hkpos]
  have hFm1 : F (-1) = 0 := by dsimp [F]; norm_num [Real.zero_rpow hkpos]
  have hftc0 : ∫ v in (-1 : ℝ)..1, (G1 v - G2 v) = 0 := by
    change ∫ v in (-1 : ℝ)..1, (G1 v - G2 v) = F 1 - F (-1) at hftc
    rw [hftc, hF1, hFm1, sub_zero]
  have hI1 : ∫ v in (-1 : ℝ)..1, G1 v =
      (n + 1 : ℝ) * B * ∫ v in (-1 : ℝ)..1, (A + B * v) ^ n * (1 - v ^ 2) ^ (k + 1 / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun v _ ↦ by dsimp [G1]; ring
  have hI2 : ∫ v in (-1 : ℝ)..1, G2 v =
      (2 * k + 1) * ∫ v in (-1 : ℝ)..1, v * (A + B * v) ^ (n + 1) * (1 - v ^ 2) ^ (k - 1 / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun v _ ↦ by dsimp [G2]; ring
  rw [intervalIntegral.integral_sub hG1_int hG2_int, hI1, hI2] at hftc0
  have h2k1 : 2 * k + 1 ≠ 0 := by linarith
  have hmul : (2 * k + 1) *
      ∫ v in (-1 : ℝ)..1, v * (A + B * v) ^ (n + 1) * (1 - v ^ 2) ^ (k - 1 / 2) =
      (n + 1 : ℝ) * B * ∫ v in (-1 : ℝ)..1, (A + B * v) ^ n * (1 - v ^ 2) ^ (k + 1 / 2) := by
    linarith
  rw [div_mul_eq_mul_div, eq_div_iff h2k1, mul_comm]; exact hmul

private def prodPolyP (k : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  Real.dunklMehlerConst k *
    ∫ v in (-1 : ℝ)..1, (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ n * (1 - v ^ 2) ^ (k - 1 / 2)

private def prodPolyQ (k : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (n + 1),
    (n.choose a : ℝ) *
      (Real.Gamma (k + 1) * Real.Gamma (k + 1 + n) /
        (Real.Gamma (k + 1 + a) * Real.Gamma (k + 1 + (n - a : ℕ)))) *
      x ^ (2 * a) * y ^ (2 * (n - a))

private lemma prodPolyP_eq_sum {k : ℝ} (hk : -1 / 2 < k) (n : ℕ) (x y : ℝ) :
    prodPolyP k n x y =
      Real.dunklMehlerConst k * ∑ m ∈ Finset.range (n + 1),
        (∫ v in (-1 : ℝ)..1, v ^ m * (1 - v ^ 2) ^ (k - 1 / 2)) *
          ((n.choose m : ℝ) * (x ^ 2 + y ^ 2) ^ (n - m) * (2 * x * y) ^ m) := by
  dsimp [prodPolyP]; rw [sum_integral_mul_eq hk]; congr 1
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  congr 1; rw [add_pow (x ^ 2 + y ^ 2) (2 * x * y * v) n, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hle, Nat.choose_symm hle, mul_pow]; ring

private lemma contDiff_prodPolyP {k : ℝ} (hk : -1 / 2 < k) (n : ℕ) (y : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ prodPolyP k n x y) := by
  rw [show (fun x ↦ prodPolyP k n x y) = fun x ↦
      Real.dunklMehlerConst k * ∑ m ∈ Finset.range (n + 1),
        (∫ v in (-1 : ℝ)..1, v ^ m * (1 - v ^ 2) ^ (k - 1 / 2)) *
          ((n.choose m : ℝ) * (x ^ 2 + y ^ 2) ^ (n - m) * (2 * x * y) ^ m) from
      funext fun x ↦ prodPolyP_eq_sum hk n x y]
  exact contDiff_const.mul (ContDiff.sum fun m _ ↦ contDiff_const.mul
    ((contDiff_const.mul (((contDiff_id.pow 2).add contDiff_const).pow (n - m))).mul
      (((contDiff_const.mul contDiff_id).mul contDiff_const).pow m)))

private lemma prodPolyP_neg (k : ℝ) (n : ℕ) (x y : ℝ) :
    prodPolyP k n (-x) y = prodPolyP k n x y := by
  dsimp [prodPolyP]; congr 1
  have h := (intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun v ↦ (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ n * (1 - v ^ 2) ^ (k - 1 / 2))).symm
  simp only [neg_neg] at h; rw [h]
  exact intervalIntegral.integral_congr fun v _ ↦ by
    rw [show (-x) ^ 2 + y ^ 2 + 2 * (-x) * y * v = x ^ 2 + y ^ 2 + 2 * x * y * (-v) by ring,
      show 1 - v ^ 2 = 1 - (-v) ^ 2 by ring]

private lemma prodPolyP_zero_left {k : ℝ} (hk : -1 / 2 < k) (n : ℕ) (y : ℝ) :
    prodPolyP k n 0 y = y ^ (2 * n) := by
  dsimp [prodPolyP]
  rw [show (fun v : ℝ ↦ (0 ^ 2 + y ^ 2 + 2 * 0 * y * v) ^ n * (1 - v ^ 2) ^ (k - 1 / 2)) =
      fun v : ℝ ↦ y ^ (2 * n) * (1 - v ^ 2) ^ (k - 1 / 2) from
      funext fun v ↦ by rw [show (0 : ℝ) ^ 2 + y ^ 2 + 2 * 0 * y * v = y ^ 2 by ring, ← pow_mul],
    intervalIntegral.integral_const_mul, mul_left_comm, dunklMehlerConst_mul_intervalIntegral hk,
    mul_one]

private lemma besselODE_prodPolyP {k : ℝ} (hk : -1 / 2 < k) (n : ℕ) {x y : ℝ} (hx : x ≠ 0) :
    deriv (deriv (fun t ↦ prodPolyP k (n + 1) t y)) x +
      (2 * k + 1) / x * deriv (fun t ↦ prodPolyP k (n + 1) t y) x =
      4 * (n + 1 : ℝ) * (k + (n + 1 : ℝ)) * prodPolyP k n x y := by
  let c : ℕ → ℝ → ℝ := fun m t ↦
    ((n + 1).choose m : ℝ) * (t ^ 2 + y ^ 2) ^ (n + 1 - m) * (2 * t * y) ^ m
  have hc_cd : ∀ m, ContDiff ℝ ∞ (c m) := fun m ↦
    (contDiff_const.mul (((contDiff_id.pow 2).add contDiff_const).pow (n + 1 - m))).mul
      (((contDiff_const.mul contDiff_id).mul contDiff_const).pow m)
  have hc1 : ∀ m t, HasDerivAt (c m) (deriv (c m) t) t :=
    fun m t ↦ ((hc_cd m).differentiable (by simp) t).hasDerivAt
  have hc2 : ∀ m t, HasDerivAt (deriv (c m)) (deriv (deriv (c m)) t) t :=
    fun m t ↦ (((hc_cd m).iterate_deriv 1).differentiable (by simp) t).hasDerivAt
  have hpoly_eq : ∀ v t : ℝ,
      (∑ m ∈ Finset.range (n + 2), c m t * v ^ m) = (t ^ 2 + y ^ 2 + 2 * t * y * v) ^ (n + 1) :=
    fun v t ↦ by
      rw [add_pow (t ^ 2 + y ^ 2) (2 * t * y * v) (n + 1), ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      dsimp [c]
      rw [Nat.sub_sub_self hle, Nat.choose_symm hle, mul_pow]; ring
  have hsum1 : ∀ v t : ℝ,
      (∑ m ∈ Finset.range (n + 2), deriv (c m) t * v ^ m) =
        2 * (n + 1 : ℝ) * (t + y * v) * (t ^ 2 + y ^ 2 + 2 * t * y * v) ^ n := fun v t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ ∑ m ∈ Finset.range (n + 2), c m s * v ^ m)
        (∑ m ∈ Finset.range (n + 2), deriv (c m) t * v ^ m) t :=
      (HasDerivAt.sum fun m _ ↦ (hc1 m t).mul_const (v ^ m)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp)
    have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 + y ^ 2 + 2 * s * y * v) (2 * t + 2 * y * v) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 + y ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).add_const (y ^ 2)
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s * y * v) (2 * y * v) t := by
        simpa [mul_assoc] using ((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const (y * v)
      exact hsq.add hlin
    rw [show (fun s : ℝ ↦ ∑ m ∈ Finset.range (n + 2), c m s * v ^ m) =
        fun s ↦ (s ^ 2 + y ^ 2 + 2 * s * y * v) ^ (n + 1) from funext (hpoly_eq v)] at hd1
    exact hd1.unique ((hb.pow (n + 1)).congr_deriv (by
      rw [Nat.add_sub_cancel]; push_cast; ring))
  have hsum2 : ∀ v : ℝ,
      (∑ m ∈ Finset.range (n + 2), deriv (deriv (c m)) x * v ^ m) =
        2 * (n + 1 : ℝ) * (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ n +
          4 * (n + 1 : ℝ) * (n : ℝ) * (x + y * v) ^ 2 *
            (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ (n - 1) := fun v ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ ∑ m ∈ Finset.range (n + 2), deriv (c m) s * v ^ m)
        (∑ m ∈ Finset.range (n + 2), deriv (deriv (c m)) x * v ^ m) x :=
      (HasDerivAt.sum fun m _ ↦ (hc2 m x).mul_const (v ^ m)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp)
    rw [show (fun s : ℝ ↦ ∑ m ∈ Finset.range (n + 2), deriv (c m) s * v ^ m) =
        fun s ↦ 2 * (n + 1 : ℝ) * (s + y * v) * (s ^ 2 + y ^ 2 + 2 * s * y * v) ^ n from
        funext (hsum1 v)] at hd1
    rcases n with _ | m
    · simp only [Nat.cast_zero, pow_zero, mul_one, mul_zero, zero_mul, add_zero] at hd1 ⊢
      have ha0 : HasDerivAt (fun s : ℝ ↦ 2 * ((0 : ℝ) + 1) * (s + y * v))
          (2 * ((0 : ℝ) + 1)) x := by
        simpa using ((hasDerivAt_id x).add_const (y * v)).const_mul (2 * ((0 : ℝ) + 1))
      exact hd1.unique ha0
    · have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 + y ^ 2 + 2 * s * y * v) (2 * x + 2 * y * v) x := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 + y ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
        have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s * y * v) (2 * y * v) x := by
          simpa [mul_assoc] using ((hasDerivAt_id x).const_mul (2 : ℝ)).mul_const (y * v)
        exact hsq.add hlin
      have ha : HasDerivAt (fun s : ℝ ↦ 2 * ((m + 1 : ℕ) + 1 : ℝ) * (s + y * v))
          (2 * ((m + 1 : ℕ) + 1 : ℝ)) x := by
        simpa using ((hasDerivAt_id x).add_const (y * v)).const_mul (2 * ((m + 1 : ℕ) + 1 : ℝ))
      have hprod := (ha.mul (hb.pow (m + 1))).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only [Pi.mul_apply, Pi.pow_apply])
      exact hd1.unique (hprod.congr_deriv (by
        dsimp only [Pi.pow_apply]
        rw [Nat.add_sub_cancel]; push_cast; ring))
  set w : ℝ → ℝ := fun v ↦ (1 - v ^ 2) ^ (k - 1 / 2)
  have hp1_eq : (fun t ↦ prodPolyP k (n + 1) t y) = fun t ↦ Real.dunklMehlerConst k *
      ∑ m ∈ Finset.range (n + 2), (∫ v in (-1 : ℝ)..1, v ^ m * w v) * c m t :=
    funext fun t ↦ prodPolyP_eq_sum hk (n + 1) t y
  have hd_gen : ∀ (f f' : ℕ → ℝ → ℝ), (∀ m t, HasDerivAt (f m) (f' m t) t) → ∀ t,
      HasDerivAt (fun s ↦ Real.dunklMehlerConst k * ∑ m ∈ Finset.range (n + 2),
        (∫ v in (-1 : ℝ)..1, v ^ m * w v) * f m s) (Real.dunklMehlerConst k *
        ∑ m ∈ Finset.range (n + 2), (∫ v in (-1 : ℝ)..1, v ^ m * w v) * f' m t) t :=
    fun f f' hf t ↦
      ((HasDerivAt.sum fun m _ ↦ (hf m t).const_mul (∫ v in (-1 : ℝ)..1, v ^ m * w v)).const_mul
        (Real.dunklMehlerConst k)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp)
  have hdP1 := hd_gen c (fun m t ↦ deriv (c m) t) hc1 x; rw [← hp1_eq] at hdP1
  have hdP2 : HasDerivAt (deriv (fun t ↦ prodPolyP k (n + 1) t y))
      (Real.dunklMehlerConst k * ∑ m ∈ Finset.range (n + 2),
        (∫ v in (-1 : ℝ)..1, v ^ m * w v) * deriv (deriv (c m)) x) x := by
    rw [show deriv (fun t ↦ prodPolyP k (n + 1) t y) = fun t ↦ Real.dunklMehlerConst k *
        ∑ m ∈ Finset.range (n + 2), (∫ v in (-1 : ℝ)..1, v ^ m * w v) * deriv (c m) t from
        funext fun t ↦ by rw [hp1_eq]; exact (hd_gen c (fun m s ↦ deriv (c m) s) hc1 t).deriv]
    exact hd_gen (fun m t ↦ deriv (c m) t) (fun m t ↦ deriv (deriv (c m)) t) hc2 x
  have hI1 : deriv (fun t ↦ prodPolyP k (n + 1) t y) x = Real.dunklMehlerConst k *
      ∫ v in (-1 : ℝ)..1, 2 * (n + 1 : ℝ) * (x + y * v) *
        (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ n * w v := by
    rw [hdP1.deriv, sum_integral_mul_eq hk]; congr 1
    exact intervalIntegral.integral_congr fun v _ ↦ by rw [hsum1 v x]
  have hI2 : deriv (deriv (fun t ↦ prodPolyP k (n + 1) t y)) x = Real.dunklMehlerConst k *
      ∫ v in (-1 : ℝ)..1, (2 * (n + 1 : ℝ) * (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ n +
        4 * (n + 1 : ℝ) * (n : ℝ) * (x + y * v) ^ 2 *
          (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ (n - 1)) * w v := by
    rw [hdP2.deriv, sum_integral_mul_eq hk]; congr 1
    exact intervalIntegral.integral_congr fun v _ ↦ by rw [hsum2 v]
  have hint_w : IntervalIntegrable w volume (-1) 1 := by
    simpa [w] using intervalIntegrable_pow_mul_one_sub_sq_rpow 0 hk
  have hint_mul : ∀ g : ℝ → ℝ, Continuous g →
      IntervalIntegrable (fun v : ℝ ↦ g v * w v) volume (-1) 1 := fun g hg ↦
    (hint_w.mul_continuousOn hg.continuousOn).congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have hint_lin : ∀ (c : ℝ) (g : ℝ → ℝ),
      ∫ v in (-1 : ℝ)..1, (c * g v) * w v = c * ∫ v in (-1 : ℝ)..1, g v * w v := fun c g ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun v _ ↦ by ring
  rcases n with _ | m
  · have hodd_w : ∫ v in (-1 : ℝ)..1, v * w v = 0 :=
      intervalIntegral.integral_eq_zero_of_odd (fun v : ℝ ↦ by simp only [w, neg_sq]; ring) 1
    have h0_i1 : ∫ v in (-1 : ℝ)..1,
        2 * ((0 : ℕ) + 1 : ℝ) * (x + y * v) * (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ 0 * w v =
        (2 * x * ∫ v in (-1 : ℝ)..1, w v) + 2 * y * ∫ v in (-1 : ℝ)..1, v * w v := by
      have hcongr1 : (fun v : ℝ ↦ 2 * ((0 : ℕ) + 1 : ℝ) * (x + y * v) *
            (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ 0 * w v) =
          fun v ↦ (2 * x * 1) * w v + (2 * y * v) * w v := funext fun v ↦ by ring
      rw [hcongr1, intervalIntegral.integral_add (hint_mul _ (by fun_prop))
        (hint_mul _ (by fun_prop)), hint_lin (2 * x) (fun _ ↦ 1), hint_lin (2 * y) (fun v ↦ v)]
      simp only [one_mul]
    have h0_i2 : ∫ v in (-1 : ℝ)..1,
        (2 * ((0 : ℕ) + 1 : ℝ) * (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ 0 +
          4 * ((0 : ℕ) + 1 : ℝ) * ((0 : ℕ) : ℝ) * (x + y * v) ^ 2 *
            (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ ((0 : ℕ) - 1)) * w v =
        2 * ∫ v in (-1 : ℝ)..1, w v := by
      have hcongr2 : (fun v : ℝ ↦ (2 * ((0 : ℕ) + 1 : ℝ) * (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ 0 +
            4 * ((0 : ℕ) + 1 : ℝ) * ((0 : ℕ) : ℝ) * (x + y * v) ^ 2 *
              (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ ((0 : ℕ) - 1)) * w v) =
          fun v ↦ (2 * 1) * w v := funext fun v ↦ by ring
      rw [hcongr2, hint_lin 2 (fun _ ↦ 1)]; simp
    have hp0 : prodPolyP k 0 x y = Real.dunklMehlerConst k * ∫ v in (-1 : ℝ)..1, w v := by
      dsimp [prodPolyP, w]; simp
    rw [hI1, hI2, h0_i1, h0_i2, hodd_w, hp0]
    simp only [Nat.cast_zero, zero_add, mul_zero, add_zero]; field_simp [hx]; ring
  · set n : ℕ := m + 1
    have hibp := integral_v_mul_add_pow_one_sub_sq_rpow hk m (x ^ 2 + y ^ 2) (2 * x * y)
    have h2k1 : 2 * k + 1 ≠ 0 := by linarith
    have hibp' : (2 * k + 1) * ∫ v in (-1 : ℝ)..1, v * (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ n * w v =
        (n : ℝ) * (2 * x * y) * ∫ v in (-1 : ℝ)..1,
          (1 - v ^ 2) * (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ m * w v := by
      rw [show ∫ v in (-1 : ℝ)..1, (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ m * (1 - v ^ 2) ^ (k + 1 / 2) =
          ∫ v in (-1 : ℝ)..1, (1 - v ^ 2) * (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ m * w v from by
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hv
        rcases eq_or_lt_of_le hv.1 with rfl | hvm1
        · rw [show (1 : ℝ) - (-1 : ℝ) ^ 2 = 0 by norm_num, Real.zero_rpow (by linarith),
            mul_zero, zero_mul, zero_mul]
        · rcases eq_or_lt_of_le hv.2 with rfl | hv1
          · rw [show (1 : ℝ) - (1 : ℝ) ^ 2 = 0 by norm_num, Real.zero_rpow (by linarith),
              mul_zero, zero_mul, zero_mul]
          · rw [show k + 1 / 2 = 1 + (k - 1 / 2) by ring,
              Real.rpow_add (by nlinarith : 0 < 1 - v ^ 2), Real.rpow_one]
            dsimp [w]; ring] at hibp
      have hibp_n :
          ∫ v in (-1 : ℝ)..1, v * (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ n * w v =
            ((n : ℝ) * (2 * x * y) / (2 * k + 1)) * ∫ v in (-1 : ℝ)..1,
              (1 - v ^ 2) * (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ m * w v := by
        simpa [n, Nat.cast_succ, w] using hibp
      rw [hibp_n]; field_simp [h2k1]
    set Q : ℝ → ℝ := fun v ↦ x ^ 2 + y ^ 2 + 2 * x * y * v
    have h1_split : ∫ v in (-1 : ℝ)..1, 2 * (n + 1 : ℝ) * (x + y * v) * Q v ^ n * w v =
        (2 * (n + 1 : ℝ) * x * ∫ v in (-1 : ℝ)..1, Q v ^ n * w v) +
          2 * (n + 1 : ℝ) * y * ∫ v in (-1 : ℝ)..1, v * Q v ^ n * w v := by
      have hcongr : (fun v ↦ 2 * (n + 1 : ℝ) * (x + y * v) * Q v ^ n * w v) =
          fun v ↦ (2 * (n + 1 : ℝ) * x * Q v ^ n) * w v +
            (2 * (n + 1 : ℝ) * y * (v * Q v ^ n)) * w v := funext fun v ↦ by ring
      rw [hcongr, intervalIntegral.integral_add (hint_mul _ (by fun_prop))
        (hint_mul _ (by fun_prop)), hint_lin (2 * (n + 1 : ℝ) * x) (fun v ↦ Q v ^ n),
        hint_lin (2 * (n + 1 : ℝ) * y) (fun v ↦ v * Q v ^ n)]
    have h2_split : ∫ v in (-1 : ℝ)..1,
          (2 * (n + 1 : ℝ) * Q v ^ n +
            4 * (n + 1 : ℝ) * (n : ℝ) * (x + y * v) ^ 2 * Q v ^ (n - 1)) * w v =
        ((2 * (n + 1 : ℝ) + 4 * (n + 1 : ℝ) * (n : ℝ)) * ∫ v in (-1 : ℝ)..1, Q v ^ n * w v) -
          4 * (n + 1 : ℝ) * (n : ℝ) * y ^ 2 *
            ∫ v in (-1 : ℝ)..1, (1 - v ^ 2) * Q v ^ m * w v := by
      have hcongr : (fun v ↦ (2 * (n + 1 : ℝ) * Q v ^ n +
            4 * (n + 1 : ℝ) * (n : ℝ) * (x + y * v) ^ 2 * Q v ^ (n - 1)) * w v) =
          fun v ↦ ((2 * (n + 1 : ℝ) + 4 * (n + 1 : ℝ) * (n : ℝ)) * Q v ^ n) * w v -
            (4 * (n + 1 : ℝ) * (n : ℝ) * y ^ 2 * ((1 - v ^ 2) * Q v ^ m)) * w v :=
          funext fun v ↦ by
            have hnm : n - 1 = m := rfl
            rw [hnm, show Q v ^ n = Q v * Q v ^ m from pow_succ' _ m]; ring
      rw [hcongr, intervalIntegral.integral_sub (hint_mul _ (by fun_prop))
        (hint_mul _ (by fun_prop)),
        hint_lin (2 * (n + 1 : ℝ) + 4 * (n + 1 : ℝ) * (n : ℝ)) (fun v ↦ Q v ^ n),
        hint_lin (4 * (n + 1 : ℝ) * (n : ℝ) * y ^ 2) (fun v ↦ (1 - v ^ 2) * Q v ^ m)]
    rw [hI1, hI2, h1_split, h2_split]
    let I_n : ℝ := ∫ v in (-1 : ℝ)..1, Q v ^ n * w v
    let I_v : ℝ := ∫ v in (-1 : ℝ)..1, v * Q v ^ n * w v
    let I_r : ℝ := ∫ v in (-1 : ℝ)..1, (1 - v ^ 2) * Q v ^ m * w v
    have hibp'' : (2 * k + 1) * I_v = (n : ℝ) * (2 * x * y) * I_r := by
      simpa only [I_v, I_r, Q, w, mul_assoc] using hibp'
    have hP_eq : prodPolyP k n x y = Real.dunklMehlerConst k * I_n := rfl
    rw [hP_eq]
    change Real.dunklMehlerConst k * ((2 * (n + 1 : ℝ) + 4 * (n + 1 : ℝ) * (n : ℝ)) * I_n -
          4 * (n + 1 : ℝ) * (n : ℝ) * y ^ 2 * I_r) +
        (2 * k + 1) / x * (Real.dunklMehlerConst k *
          (2 * (n + 1 : ℝ) * x * I_n + 2 * (n + 1 : ℝ) * y * I_v)) =
      4 * (n + 1 : ℝ) * (k + (n + 1 : ℝ)) * (Real.dunklMehlerConst k * I_n)
    calc Real.dunklMehlerConst k * ((2 * (n + 1 : ℝ) + 4 * (n + 1 : ℝ) * (n : ℝ)) * I_n -
            4 * (n + 1 : ℝ) * (n : ℝ) * y ^ 2 * I_r) +
          (2 * k + 1) / x * (Real.dunklMehlerConst k *
            (2 * (n + 1 : ℝ) * x * I_n + 2 * (n + 1 : ℝ) * y * I_v))
        = Real.dunklMehlerConst k * ((2 * (n + 1 : ℝ) + 4 * (n + 1 : ℝ) * (n : ℝ) +
              2 * (n + 1 : ℝ) * (2 * k + 1)) * I_n - 4 * (n + 1 : ℝ) * (n : ℝ) * y ^ 2 * I_r +
            (2 * (n + 1 : ℝ) * y / x) * ((2 * k + 1) * I_v)) := by field_simp [hx]; ring
      _ = Real.dunklMehlerConst k * ((2 * (n + 1 : ℝ) + 4 * (n + 1 : ℝ) * (n : ℝ) +
              2 * (n + 1 : ℝ) * (2 * k + 1)) * I_n - 4 * (n + 1 : ℝ) * (n : ℝ) * y ^ 2 * I_r +
            (2 * (n + 1 : ℝ) * y / x) * ((n : ℝ) * (2 * x * y) * I_r)) := by rw [hibp'']
      _ = 4 * (n + 1 : ℝ) * (k + (n + 1 : ℝ)) * (Real.dunklMehlerConst k * I_n) := by
          field_simp [hx]; ring

private lemma contDiff_prodPolyQ (k : ℝ) (n : ℕ) (y : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ prodPolyQ k n x y) :=
  ContDiff.sum fun a _ ↦ (contDiff_const.mul (contDiff_id.pow (2 * a))).mul contDiff_const

private lemma prodPolyQ_neg (k : ℝ) (n : ℕ) (x y : ℝ) :
    prodPolyQ k n (-x) y = prodPolyQ k n x y := by
  dsimp [prodPolyQ]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [pow_mul (-x) 2 a, neg_sq, ← pow_mul x 2 a]

private lemma prodPolyQ_zero_left {k : ℝ} (hk : -1 / 2 < k) (n : ℕ) (y : ℝ) :
    prodPolyQ k n 0 y = y ^ (2 * n) := by
  dsimp [prodPolyQ]; rw [Finset.sum_eq_single 0]
  · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, add_zero,
      Nat.sub_zero, mul_zero, pow_zero, mul_one]
    have h1 : Real.Gamma (k + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have h2 : Real.Gamma (k + 1 + (n : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
    rw [div_self (mul_ne_zero h1 h2), one_mul]
  · intro a _ ha; rw [zero_pow (by omega), mul_zero, zero_mul]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) hmem

private lemma besselODE_prodPolyQ {k : ℝ} (hk : -1 / 2 < k) (n : ℕ) {x y : ℝ} (hx : x ≠ 0) :
    deriv (deriv (fun t ↦ prodPolyQ k (n + 1) t y)) x +
      (2 * k + 1) / x * deriv (fun t ↦ prodPolyQ k (n + 1) t y) x =
      4 * (n + 1 : ℝ) * (k + (n + 1 : ℝ)) * prodPolyQ k n x y := by
  let coeff : ℕ → ℕ → ℝ := fun m a ↦
    (m.choose a : ℝ) * (Real.Gamma (k + 1) * Real.Gamma (k + 1 + m) /
      (Real.Gamma (k + 1 + a) * Real.Gamma (k + 1 + (m - a : ℕ)))) * y ^ (2 * (m - a))
  have hQ_eq : ∀ t : ℝ, ∀ m' : ℕ, prodPolyQ k m' t y =
      ∑ a ∈ Finset.range (m' + 1), coeff m' a * t ^ (2 * a) := fun t m' ↦ by
    dsimp [prodPolyQ, coeff]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s ↦ prodPolyQ k (n + 1) s y)
      (∑ a ∈ Finset.range (n + 2),
        coeff (n + 1) a * ((2 * a : ℕ) : ℝ) * t ^ (2 * a - 1)) t :=
    fun t ↦ by
      rw [show (fun s ↦ prodPolyQ k (n + 1) s y) = fun s ↦ ∑ a ∈ Finset.range (n + 2),
          coeff (n + 1) a * s ^ (2 * a) from funext fun s ↦ hQ_eq s (n + 1)]
      exact (HasDerivAt.sum fun a _ ↦
        ((hasDerivAt_pow (2 * a) t).const_mul (coeff (n + 1) a)).congr_deriv (by
          dsimp only [coeff]; ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)
  have hd1_eq : deriv (fun s ↦ prodPolyQ k (n + 1) s y) = fun t ↦
      ∑ a ∈ Finset.range (n + 2),
        coeff (n + 1) a * ((2 * a : ℕ) : ℝ) * t ^ (2 * a - 1) :=
    funext fun t ↦ (hd1 t).deriv
  have hd2 : HasDerivAt (deriv (fun s ↦ prodPolyQ k (n + 1) s y))
      (∑ a ∈ Finset.range (n + 2),
        coeff (n + 1) a * ((2 * a : ℕ) : ℝ) * ((2 * a - 1 : ℕ) : ℝ) * x ^ (2 * a - 2)) x := by
    rw [hd1_eq]
    exact (HasDerivAt.sum fun a _ ↦
      ((hasDerivAt_pow (2 * a - 1) x).const_mul
        (coeff (n + 1) a * ((2 * a : ℕ) : ℝ))).congr_deriv (by
        rw [show 2 * a - 1 - 1 = 2 * a - 2 by omega]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp)
  rw [(hd1 x).deriv, hd2.deriv]
  conv_lhs =>
    lhs
    rw [Finset.sum_range_succ']
  conv_lhs =>
    rhs
    rhs
    rw [Finset.sum_range_succ']
  simp only [mul_zero, Nat.cast_zero, zero_mul, add_zero]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, hQ_eq x n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_range] at ha
  have hchoose : ((a + 1 : ℕ) : ℝ) * ((n + 1).choose (a + 1) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (n.choose a : ℝ) := by
    exact_mod_cast (by rw [mul_comm]; exact (Nat.add_one_mul_choose_eq n a).symm)
  have hΓn : Real.Gamma (k + 1 + ((n + 1 : ℕ) : ℝ)) =
      (k + (n + 1 : ℝ)) * Real.Gamma (k + 1 + (n : ℝ)) := by
    rw [Nat.cast_succ, show k + 1 + ((n : ℝ) + 1) = (k + 1 + (n : ℝ)) + 1 by ring,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n])]; ring
  have hΓa : Real.Gamma (k + 1 + ((a + 1 : ℕ) : ℝ)) =
      (k + (a + 1 : ℝ)) * Real.Gamma (k + 1 + (a : ℝ)) := by
    rw [Nat.cast_succ, show k + 1 + ((a : ℝ) + 1) = (k + 1 + (a : ℝ)) + 1 by ring,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) a])]; ring
  have hΓa0 : Real.Gamma (k + 1 + (a : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) a])).ne'
  have hΓna0 : Real.Gamma (k + 1 + ((n - a : ℕ) : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n - a)])).ne'
  have hka0 : k + (a + 1 : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [show 2 * (a + 1) - 1 = 2 * a + 1 by omega, show 2 * (a + 1) - 2 = 2 * a by omega]
  dsimp [coeff]
  rw [show n + 1 - (a + 1) = n - a by omega, hΓn, hΓa,
    show ((2 * (a + 1) : ℕ) : ℝ) = 2 * ((a : ℝ) + 1) by push_cast; ring,
    show ((2 * a + 1 : ℕ) : ℝ) = 2 * (a : ℝ) + 1 by push_cast; ring, pow_succ x (2 * a),
    show ((n + 1).choose (a + 1) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (n.choose a : ℝ) / ((a + 1 : ℕ) : ℝ)
      from by field_simp [ha1]; rw [mul_comm, hchoose]]
  push_cast; field_simp [hx, hΓa0, hΓna0, hka0]; ring

private lemma eq_zero_of_even_bessel_ode_eq_zero {k : ℝ} (hk : -1 / 2 < k) {D : ℝ → ℝ}
    (hD : ContDiff ℝ ∞ D) (heven : ∀ x, D (-x) = D x) (hzero : D 0 = 0)
    (hode : ∀ x, 0 < x → deriv (deriv D) x + (2 * k + 1) / x * deriv D x = 0) (x : ℝ) :
    D x = 0 := by
  have hD1 : Differentiable ℝ D := hD.differentiable (by simp)
  have hD2 : Differentiable ℝ (deriv D) := (hD.iterate_deriv 1).differentiable (by simp)
  have hd0 : deriv D 0 = 0 := by
    have hcomp : HasDerivAt (fun t ↦ D (-t)) (-deriv D 0) 0 := by
      have hneg := (hD1 (-0 : ℝ)).hasDerivAt.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      change HasDerivAt (fun t ↦ D (-t)) (deriv D (-0) * -1) 0 at hneg
      simpa using hneg
    rw [show (fun t ↦ D (-t)) = D from funext heven] at hcomp
    linarith [hcomp.unique (hD1 0).hasDerivAt]
  let g : ℝ → ℝ := fun t ↦ t ^ (2 * k + 1) * deriv D t
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt g 0 (Ioi 0) t := fun t ht ↦ by
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (2 * k + 1)) ((2 * k + 1) * t ^ (2 * k)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := 2 * k + 1)).congr_deriv
        (by rw [show 2 * k + 1 - 1 = 2 * k by ring])
    refine ((hpow.mul (hD2 t).hasDerivAt).hasDerivWithinAt (s := Ioi 0)).congr_deriv ?_
    calc (2 * k + 1) * t ^ (2 * k) * deriv D t + t ^ (2 * k + 1) * deriv (deriv D) t
        = t ^ (2 * k + 1) * (deriv (deriv D) t + (2 * k + 1) / t * deriv D t) := by
          rw [Real.rpow_add_one ht0.ne' (2 * k)]; field_simp [ht0.ne']; ring
      _ = 0 := by rw [hode t ht0, mul_zero]
  have hg_tendsto : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t ^ (2 * k + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hc := (continuous_id.rpow_const
        (fun _ ↦ Or.inr (by linarith : 0 ≤ 2 * k + 1))).continuousWithinAt (x := 0) (s := Ioi 0)
      simpa [Real.zero_rpow (by linarith : 2 * k + 1 ≠ 0)] using hc.tendsto
    have h2 : Tendsto (deriv D) (𝓝[>] 0) (𝓝 0) := by
      have hc := (hD2.continuous.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      simpa [hd0] using hc.tendsto
    simpa [g] using h1.mul h2
  have hd_zero : ∀ t : ℝ, 0 < t → deriv D t = 0 := fun t ht ↦ by
    have hg_diffOn : DifferentiableOn ℝ g (Ioi (0 : ℝ)) := fun s hs ↦
      (hg_deriv s hs).differentiableWithinAt
    have hg_fderiv : ∀ s ∈ Ioi (0 : ℝ), fderivWithin ℝ g (Ioi 0) s = 0 := fun s hs ↦ by
      rw [(hg_deriv s hs).hasFDerivWithinAt.fderivWithin (isOpen_Ioi.uniqueDiffWithinAt hs)]
      simp
    have hconst : Tendsto g (𝓝[>] 0) (𝓝 (g t)) := tendsto_const_nhds.congr'
      (eventually_mem_nhdsWithin.mono fun s hs ↦
        (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero hg_diffOn hg_fderiv ht hs)
    exact (mul_eq_zero.mp (tendsto_nhds_unique hconst hg_tendsto)).resolve_left
      (Real.rpow_pos_of_pos ht (2 * k + 1)).ne'
  have hD_nonneg : ∀ t : ℝ, 0 ≤ t → D t = 0 := fun t ht ↦ by
    have hD_fderiv : ∀ s ∈ Ici (0 : ℝ), fderivWithin ℝ D (Ici 0) s = 0 := fun s hs ↦ by
      rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs0
      · have hds : HasDerivAt D 0 0 := by simpa only [hd0] using (hD1 0).hasDerivAt
        rw [hds.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffWithinAt_Ici 0)]; simp
      · have hds : HasDerivAt D 0 s := by simpa only [hd_zero s hs0] using (hD1 s).hasDerivAt
        rw [hds.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]; simp
    have heq := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero hD1.differentiableOn hD_fderiv
      (Set.mem_Ici.mpr le_rfl) ht
    rw [← heq, hzero]
  rcases le_total 0 x with hx | hx
  · exact hD_nonneg x hx
  · rw [← heven x]; exact hD_nonneg (-x) (neg_nonneg.mpr hx)

private lemma prodPolyP_eq_prodPolyQ {k : ℝ} (hk : -1 / 2 < k) (n : ℕ) (x y : ℝ) :
    prodPolyP k n x y = prodPolyQ k n x y := by
  induction n generalizing x with
  | zero =>
    dsimp [prodPolyP, prodPolyQ]
    simp only [pow_zero, one_mul, Finset.sum_singleton,
      Nat.choose_self, Nat.cast_one, Nat.cast_zero, Nat.sub_zero, mul_zero, mul_one, add_zero]
    have hΓ : Real.Gamma (k + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [div_self (mul_ne_zero hΓ hΓ), dunklMehlerConst_mul_intervalIntegral hk]
  | succ n ih =>
    let D : ℝ → ℝ := fun t ↦ prodPolyP k (n + 1) t y - prodPolyQ k (n + 1) t y
    have hD_cd : ContDiff ℝ ∞ D :=
      (contDiff_prodPolyP hk (n + 1) y).sub (contDiff_prodPolyQ k (n + 1) y)
    have hD_ode : ∀ t, 0 < t → deriv (deriv D) t + (2 * k + 1) / t * deriv D t = 0 := fun t ht ↦ by
      have hp1 := (contDiff_prodPolyP hk (n + 1) y).differentiable (by simp)
      have hq1 := (contDiff_prodPolyQ k (n + 1) y).differentiable (by simp)
      have hp2 := ((contDiff_prodPolyP hk (n + 1) y).iterate_deriv 1).differentiable (by simp)
      have hq2 := ((contDiff_prodPolyQ k (n + 1) y).iterate_deriv 1).differentiable (by simp)
      have hd2 : deriv (deriv D) t = deriv (deriv (fun s ↦ prodPolyP k (n + 1) s y)) t -
          deriv (deriv (fun s ↦ prodPolyQ k (n + 1) s y)) t := by
        rw [show deriv D = fun s ↦ deriv (fun r ↦ prodPolyP k (n + 1) r y) s -
            deriv (fun r ↦ prodPolyQ k (n + 1) r y) s from
            funext fun s ↦ deriv_sub (hp1 s) (hq1 s)]
        exact deriv_sub (hp2 t) (hq2 t)
      have hd1 : deriv D t = deriv (fun s ↦ prodPolyP k (n + 1) s y) t -
          deriv (fun s ↦ prodPolyQ k (n + 1) s y) t := deriv_sub (hp1 t) (hq1 t)
      rw [hd1, hd2]
      have hP := besselODE_prodPolyP hk n ht.ne' (y := y)
      have hQ := besselODE_prodPolyQ hk n ht.ne' (y := y)
      rw [ih t] at hP; linear_combination hP - hQ
    exact sub_eq_zero.mp (eq_zero_of_even_bessel_ode_eq_zero hk hD_cd
      (fun t ↦ by dsimp [D]; rw [prodPolyP_neg, prodPolyQ_neg])
      (by
        dsimp [D]
        rw [prodPolyP_zero_left hk (n + 1) y, prodPolyQ_zero_left hk (n + 1) y, sub_self])
      hD_ode x)

private def prodPolyR (k : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  Real.dunklMehlerConst k *
    ∫ v in (-1 : ℝ)..1, v * (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ n * (1 - v ^ 2) ^ (k - 1 / 2)

private lemma prodPolyR_zero (k : ℝ) (x y : ℝ) : prodPolyR k 0 x y = 0 := by
  dsimp [prodPolyR]
  rw [intervalIntegral.integral_eq_zero_of_odd
    (fun v : ℝ ↦ by simp only [pow_zero, mul_one, neg_sq]; ring) 1, mul_zero]

private lemma prodPolyR_succ {k : ℝ} (hk : -1 / 2 < k) (m : ℕ) (x y : ℝ) :
    prodPolyR k (m + 1) x y = ((m + 1 : ℝ) * x * y / (k + 1)) * prodPolyQ (k + 1) m x y := by
  dsimp [prodPolyR]
  rw [integral_v_mul_add_pow_one_sub_sq_rpow hk m (x ^ 2 + y ^ 2) (2 * x * y),
    ← prodPolyP_eq_prodPolyQ (by linarith : -1 / 2 < k + 1) m x y]
  dsimp [prodPolyP]
  have hconst : Real.dunklMehlerConst k * (((m + 1 : ℝ) * (2 * x * y)) / (2 * k + 1)) =
      ((m + 1 : ℝ) * x * y / (k + 1)) * Real.dunklMehlerConst (k + 1) := by
    have hk1 : k + 1 ≠ 0 := by linarith
    have hk2 : k + 1 / 2 ≠ 0 := by linarith
    rw [Real.dunklMehlerConst_def, Real.dunklMehlerConst_def,
      show k + 1 + 1 = (k + 1) + 1 by ring, show k + 1 + 1 / 2 = (k + 1 / 2) + 1 by ring,
      Real.Gamma_add_one hk1, Real.Gamma_add_one hk2]
    have hΓ1 : Real.Gamma (k + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓ2 : Real.Gamma (k + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpi : Real.sqrt π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have h2k1 : 2 * k + 1 ≠ 0 := by linarith
    field_simp
  rw [← mul_assoc, hconst, mul_assoc,
    show k + 1 - 1 / 2 = k + 1 / 2 by ring]

private def prodEvenC (k : ℂ) (n : ℕ) : ℂ :=
  Gamma (k + 1) / ((4 : ℂ) ^ n * (n ! : ℂ) * Gamma (k + 1 + n))

private def prodOddC (k : ℂ) (n : ℕ) : ℂ :=
  Gamma (k + 1) / (2 * (4 : ℂ) ^ n * (n ! : ℂ) * Gamma (k + 2 + n))

private def prodQTermC (k : ℂ) (m : ℕ) (u v : ℂ) (a : ℕ) : ℂ :=
  (m.choose a : ℂ) * (Gamma (k + 1) * Gamma (k + 1 + m) /
    (Gamma (k + 1 + a) * Gamma (k + 1 + (m - a : ℕ)))) * u ^ (2 * a) * v ^ (2 * (m - a))

private lemma prodPolyQ_ofReal (k : ℝ) (n : ℕ) (x y : ℝ) :
    (prodPolyQ k n x y : ℂ) = ∑ a ∈ Finset.range (n + 1), prodQTermC k n x y a := by
  dsimp [prodPolyQ, prodQTermC]; push_cast
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal]
  push_cast; ring

private lemma prodC_choose_div (m a : ℕ) (ham : a ≤ m) :
    (m.choose a : ℂ) = (m ! : ℂ) / ((a ! : ℂ) * ((m - a)! : ℂ)) := by
  have hf : ∀ j : ℕ, (j ! : ℂ) ≠ 0 := fun j ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have h1 : (m.choose a : ℂ) * (a ! : ℂ) * ((m - a)! : ℂ) = (m ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ham
  field_simp [hf a, hf (m - a)]; rw [h1]

private lemma gamma_one_add_nat_ne_zero {k : ℝ} (hk : -1 / 2 < k) (j : ℕ) :
    Gamma (1 + (k : ℂ) + (j : ℂ)) ≠ 0 := by
  have h := (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j] :
    0 < k + 1 + (j : ℝ))).ne'
  rw [show (1 + (k : ℂ) + (j : ℂ)) = ((k + 1 + (j : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal]
  exact Complex.ofReal_ne_zero.mpr h

private lemma prodEvenC_cauchy {k : ℝ} (hk : -1 / 2 < k) (z : ℂ) (x y : ℝ) (n : ℕ) :
    (∑ a ∈ Finset.range (n + 1),
        (prodEvenC k a * (z * x) ^ (2 * a)) *
          (prodEvenC k (n - a) * (z * y) ^ (2 * (n - a)))) =
      prodEvenC k n * z ^ (2 * n) * (prodPolyQ k n x y : ℂ) := by
  have hΓ := gamma_one_add_nat_ne_zero hk
  have hΓk : ∀ j : ℕ, Gamma ((k : ℂ) + 1 + (j : ℂ)) ≠ 0 := fun j ↦ by
    simpa [add_comm (1 : ℂ) (k : ℂ)] using hΓ j
  have hΓ0 : Gamma ((k : ℂ) + 1) ≠ 0 := by simpa using hΓk 0
  have hf : ∀ j : ℕ, (j ! : ℂ) ≠ 0 := fun j ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [prodPolyQ_ofReal, Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have h4 : (4 : ℂ) ^ a * (4 : ℂ) ^ (n - a) = (4 : ℂ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  have hz : z ^ (2 * a) * z ^ (2 * (n - a)) = z ^ (2 * n) := by
    rw [← pow_add, show 2 * a + 2 * (n - a) = 2 * n by omega]
  have hΓna : Gamma ((k : ℂ) + 1 + ((n - a : ℕ) : ℂ)) ≠ 0 := hΓk (n - a)
  dsimp [prodEvenC, prodQTermC]; rw [mul_pow, mul_pow, prodC_choose_div n a hle]
  field_simp [hf n, hf a, hf (n - a), hΓ0, hΓk n, hΓk a, hΓna]
  calc z ^ (2 * a) * (x : ℂ) ^ (2 * a) * z ^ (2 * (n - a)) * (y : ℂ) ^ (2 * (n - a)) * (4 : ℂ) ^ n
      = (z ^ (2 * a) * z ^ (2 * (n - a))) * (x : ℂ) ^ (2 * a) * (y : ℂ) ^ (2 * (n - a)) *
          ((4 : ℂ) ^ a * (4 : ℂ) ^ (n - a)) := by rw [h4]; ring
    _ = _ := by rw [hz]; ring

private lemma prodOddC_cauchy_even {k : ℝ} (hk : -1 / 2 < k) (z : ℂ) (x y : ℝ) (n : ℕ) :
    (if n = 0 then 0 else ∑ a ∈ Finset.range n,
        (prodOddC k a * (z * x) ^ (2 * a + 1)) *
          (prodOddC k (n - 1 - a) * (z * y) ^ (2 * (n - 1 - a) + 1))) =
      prodEvenC k n * z ^ (2 * n) * (prodPolyR k n x y : ℂ) := by
  rcases n with _ | m
  · simp [prodPolyR_zero]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [prodPolyR_succ hk m x y]; push_cast
    rw [prodPolyQ_ofReal, Finset.mul_sum, Finset.mul_sum]
    have hΓ := gamma_one_add_nat_ne_zero hk
    have hΓk : ∀ j : ℕ, Gamma (1 + (k : ℂ) + (j : ℂ)) ≠ 0 := hΓ
    have hΓ0 : Gamma (1 + (k : ℂ)) ≠ 0 := by simpa using hΓk 0
    have hka0 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : k + 1 ≠ 0)
    have hf : ∀ j : ℕ, (j ! : ℂ) ≠ 0 := fun j ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h4 : (4 : ℂ) ^ a * (4 : ℂ) ^ (m - a) = (4 : ℂ) ^ m := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have hz : z ^ (2 * a + 1) * z ^ (2 * (m - a) + 1) = z ^ (2 * (m + 1)) := by
      rw [← pow_add, show 2 * a + 1 + (2 * (m - a) + 1) = 2 * (m + 1) by omega]
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    dsimp [prodEvenC, prodOddC, prodQTermC]
    rw [show ((k + 1 : ℝ) : ℂ) = (k : ℂ) + 1 by push_cast; rfl,
      mul_pow, mul_pow, pow_succ (x : ℂ) (2 * a), pow_succ (y : ℂ) (2 * (m - a)),
      show (k : ℂ) + 2 = (k : ℂ) + 1 + 1 by ring,
      Complex.Gamma_add_one ((k : ℂ) + 1) hka0, Nat.factorial_succ, pow_succ' (4 : ℂ) m,
      prodC_choose_div m a hle]
    push_cast
    rw [show Gamma ((k : ℂ) + 1) = Gamma (1 + (k : ℂ)) from congrArg Gamma (by ring),
      show Gamma ((k : ℂ) + 1 + 1 + (a : ℂ)) = Gamma (1 + (k : ℂ) + ((a + 1 : ℕ) : ℂ)) from
        congrArg Gamma (by push_cast; ring),
      show Gamma ((k : ℂ) + 1 + 1 + ((m - a : ℕ) : ℂ)) =
          Gamma (1 + (k : ℂ) + ((m - a + 1 : ℕ) : ℂ)) from
        congrArg Gamma (by push_cast; ring),
      show Gamma ((k : ℂ) + 1 + 1 + (m : ℂ)) = Gamma (1 + (k : ℂ) + ((m + 1 : ℕ) : ℂ)) from
        congrArg Gamma (by push_cast; ring),
      show Gamma ((k : ℂ) + 1 + ((m : ℂ) + 1)) = Gamma (1 + (k : ℂ) + ((m + 1 : ℕ) : ℂ)) from
        congrArg Gamma (by push_cast; ring)]
    have hΓm1 : Gamma (1 + (k : ℂ) + ((m + 1 : ℕ) : ℂ)) ≠ 0 := hΓk (m + 1)
    have hΓa1 : Gamma (1 + (k : ℂ) + ((a + 1 : ℕ) : ℂ)) ≠ 0 := hΓk (a + 1)
    have hΓma1 : Gamma (1 + (k : ℂ) + ((m - a + 1 : ℕ) : ℂ)) ≠ 0 := hΓk (m - a + 1)
    have hfm : (m ! : ℂ) ≠ 0 := hf m
    have hfa : (a ! : ℂ) ≠ 0 := hf a
    have hfma : ((m - a)! : ℂ) ≠ 0 := hf (m - a)
    field_simp
    rw [← hz, ← h4]; ring

private lemma prodOddC_cauchy_odd {k : ℝ} (hk : -1 / 2 < k) (z : ℂ) (u v : ℝ) (n : ℕ) :
    (∑ a ∈ Finset.range (n + 1),
        (prodOddC k a * (z * u) ^ (2 * a + 1)) *
          (prodEvenC k (n - a) * (z * v) ^ (2 * (n - a)))) =
      prodOddC k n * z ^ (2 * n + 1) *
        ((u : ℂ) * (prodPolyQ k n u v : ℂ) +
          if n = 0 then 0 else ((n : ℂ) / ((k : ℂ) + 1)) * (u : ℂ) * (v : ℂ) ^ 2 *
            (prodPolyQ (k + 1) (n - 1) u v : ℂ)) := by
  have hΓ := gamma_one_add_nat_ne_zero hk
  have hΓ0 : Gamma (1 + (k : ℂ)) ≠ 0 := by simpa using hΓ 0
  have hka0 : ∀ j : ℕ, (k : ℂ) + 1 + (j : ℂ) ≠ 0 := fun j ↦ by
    exact_mod_cast Complex.ofReal_ne_zero.mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) j] : (0 : ℝ) < k + 1 + j).ne'
  have hf : ∀ j : ℕ, (j ! : ℂ) ≠ 0 := fun j ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rcases n with _ | m
  · have hΓ1 : Gamma ((k : ℂ) + 1) ≠ 0 := by simpa [add_comm] using hΓ0
    have hΓ2 : Gamma ((k : ℂ) + 2) ≠ 0 := by
      have h2 := hΓ 1; simpa [show (k : ℂ) + 2 = 1 + (k : ℂ) + 1 by ring] using h2
    simp only [Finset.range_one, Finset.sum_singleton, tsub_self, mul_zero,
      pow_zero, mul_one, zero_add, pow_one, ↓reduceIte, add_zero, prodOddC, prodEvenC, prodPolyQ,
      Nat.choose_self, Nat.cast_one, Nat.cast_zero, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_one]
    rw [← Complex.Gamma_ofReal,
      show ((k + 1 : ℝ) : ℂ) = (k : ℂ) + 1 by push_cast; ring, Nat.factorial_zero, Nat.cast_one]
    field_simp
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [prodPolyQ_ofReal, prodPolyQ_ofReal, Finset.mul_sum, Finset.mul_sum]; push_cast
    rw [show m + 1 + 1 = m + 2 by ring]
    have hpad : (∑ a ∈ Finset.range (m + 1),
          ((m + 1 : ℂ) / ((k : ℂ) + 1)) * (u : ℂ) * (v : ℂ) ^ 2 *
            prodQTermC ((k : ℂ) + 1) m u v a) =
        ∑ a ∈ Finset.range (m + 2),
          (if a = m + 1 then 0 else ((m + 1 : ℂ) / ((k : ℂ) + 1)) * (u : ℂ) * (v : ℂ) ^ 2 *
            prodQTermC ((k : ℂ) + 1) m u v a) := by
      rw [Finset.sum_range_succ _ (m + 1), ite_eq_left rfl, add_zero]
      exact Finset.sum_congr rfl fun a ha ↦ (ite_eq_right (Finset.mem_range.mp ha).ne).symm
    have hsum_step :
        (∑ i ∈ Finset.range (m + 2), (u : ℂ) * prodQTermC (k : ℂ) (m + 1) (u : ℂ) (v : ℂ) i +
          ∑ i ∈ Finset.range (m + 1),
            (((m : ℂ) + 1) / ((k : ℂ) + 1)) * (u : ℂ) * (v : ℂ) ^ 2 *
              prodQTermC ((k : ℂ) + 1) m u v i) =
        ∑ a ∈ Finset.range (m + 2),
          ((u : ℂ) * prodQTermC (k : ℂ) (m + 1) (u : ℂ) (v : ℂ) a +
            (if a = m + 1 then 0 else ((m + 1 : ℂ) / ((k : ℂ) + 1)) * (u : ℂ) * (v : ℂ) ^ 2 *
              prodQTermC ((k : ℂ) + 1) m u v a)) := by
      rw [hpad, ← Finset.sum_add_distrib]
    rw [hsum_step, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h4 : (4 : ℂ) ^ a * (4 : ℂ) ^ (m + 1 - a) = (4 : ℂ) ^ (m + 1) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have hz : z ^ (2 * a + 1) * z ^ (2 * (m + 1 - a)) = z ^ (2 * (m + 1) + 1) := by
      rw [← pow_add, show 2 * a + 1 + 2 * (m + 1 - a) = 2 * (m + 1) + 1 by omega]
    have hΓm2 : Gamma ((k : ℂ) + 2 + ((m + 1 : ℕ) : ℂ)) =
        ((k : ℂ) + 1 + ((m + 1 : ℕ) : ℂ)) * Gamma ((k : ℂ) + 1 + ((m + 1 : ℕ) : ℂ)) := by
      rw [show (k : ℂ) + 2 + ((m + 1 : ℕ) : ℂ) = ((k : ℂ) + 1 + ((m + 1 : ℕ) : ℂ)) + 1 by ring]
      exact Complex.Gamma_add_one _ (hka0 (m + 1))
    have hΓa2 : Gamma ((k : ℂ) + 2 + (a : ℂ)) =
        ((k : ℂ) + 1 + (a : ℂ)) * Gamma ((k : ℂ) + 1 + (a : ℂ)) := by
      rw [show (k : ℂ) + 2 + (a : ℂ) = ((k : ℂ) + 1 + (a : ℂ)) + 1 by ring]
      exact Complex.Gamma_add_one _ (hka0 a)
    rcases eq_or_lt_of_le hle with rfl | ham
    · simp only [↓reduceIte, add_zero]
      dsimp [prodOddC, prodEvenC, prodQTermC]
      rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self (m + 1), Nat.cast_zero, add_zero,
        Nat.factorial_zero, Nat.cast_one, mul_zero, pow_zero, mul_one,
        show Gamma ((k : ℂ) + 1) = Gamma (1 + (k : ℂ)) from congrArg Gamma (by ring),
        show Gamma ((k : ℂ) + 1 + ((m + 1 : ℕ) : ℂ)) =
          Gamma (1 + (k : ℂ) + ((m + 1 : ℕ) : ℂ)) from congrArg Gamma (by ring),
        mul_pow, pow_succ (u : ℂ) (2 * (m + 1))]
      have hΓm1 : Gamma (1 + (k : ℂ) + ((m + 1 : ℕ) : ℂ)) ≠ 0 := hΓ (m + 1)
      have hfm1 : ((m + 1)! : ℂ) ≠ 0 := hf (m + 1)
      field_simp
    · have ham' : a ≤ m := Nat.lt_succ_iff.mp ham
      rw [ite_eq_right ham.ne]
      have hsec : ((m + 1 : ℂ) / ((k : ℂ) + 1)) * (u : ℂ) * (v : ℂ) ^ 2 *
            prodQTermC ((k : ℂ) + 1) m u v a =
          (((m + 1 - a : ℕ) : ℂ) / ((k : ℂ) + 1 + (a : ℂ))) * (u : ℂ) *
            prodQTermC k (m + 1) u v a := by
        have hch : ((m + 1 - a : ℕ) : ℂ) * ((m + 1).choose a : ℂ) =
            ((m : ℂ) + 1) * (m.choose a : ℂ) := by
          have h1 : (m + 1) * m.choose (m - a) = (m + 1).choose (m - a + 1) * (m - a + 1) :=
            Nat.add_one_mul_choose_eq m (m - a)
          rw [show m - a + 1 = m + 1 - a by omega,
            Nat.choose_symm ham', Nat.choose_symm hle] at h1
          have h2 : ((m + 1 - a : ℕ) : ℂ) * ((m + 1).choose a : ℂ) =
              ((m + 1 : ℕ) : ℂ) * (m.choose a : ℂ) := by
            exact_mod_cast (by linarith : (m + 1 - a) * (m + 1).choose a = (m + 1) * m.choose a)
          simpa using h2
        have hΓma : Gamma ((k : ℂ) + 1 + ((m + 1 - a : ℕ) : ℂ)) =
            ((k : ℂ) + 1 + ((m - a : ℕ) : ℂ)) * Gamma ((k : ℂ) + 1 + ((m - a : ℕ) : ℂ)) := by
          rw [show m + 1 - a = (m - a) + 1 by omega, Nat.cast_succ,
            show (k : ℂ) + 1 + (((m - a : ℕ) : ℂ) + 1) =
              ((k : ℂ) + 1 + ((m - a : ℕ) : ℂ)) + 1 by ring]
          exact Complex.Gamma_add_one _ (hka0 (m - a))
        have hΓa1_eq : Gamma (1 + (k : ℂ) + ((a + 1 : ℕ) : ℂ)) =
            ((k : ℂ) + 1 + (a : ℂ)) * Gamma (1 + (k : ℂ) + (a : ℂ)) := by
          rw [show 1 + (k : ℂ) + ((a + 1 : ℕ) : ℂ) = ((k : ℂ) + 1 + (a : ℂ)) + 1 by push_cast; ring,
            Complex.Gamma_add_one _ (hka0 a)]
          congr 2; ring
        have hΓma1_eq : Gamma (1 + (k : ℂ) + ((m - a + 1 : ℕ) : ℂ)) =
            ((k : ℂ) + 1 + ((m - a : ℕ) : ℂ)) * Gamma (1 + (k : ℂ) + ((m - a : ℕ) : ℂ)) := by
          rw [show 1 + (k : ℂ) + ((m - a + 1 : ℕ) : ℂ) =
              ((k : ℂ) + 1 + ((m - a : ℕ) : ℂ)) + 1 by push_cast; ring,
            Complex.Gamma_add_one _ (hka0 (m - a))]
          congr 2; ring
        dsimp [prodQTermC]
        rw [Complex.Gamma_add_one ((k : ℂ) + 1) (by simpa using hka0 0), hΓma,
          show (k : ℂ) + 1 + ((m + 1 : ℕ) : ℂ) = (k : ℂ) + 1 + 1 + (m : ℂ) by push_cast; ring,
          show (k : ℂ) + 1 + 1 + (a : ℂ) = (k : ℂ) + 1 + ((a + 1 : ℕ) : ℂ) by push_cast; ring,
          show (k : ℂ) + 1 + 1 + ((m - a : ℕ) : ℂ) =
            (k : ℂ) + 1 + ((m - a + 1 : ℕ) : ℂ) by push_cast; ring,
          show 2 * (m + 1 - a) = 2 * (m - a) + 2 by omega, pow_add (v : ℂ) (2 * (m - a)) 2,
          show Gamma ((k : ℂ) + 1 + ((a + 1 : ℕ) : ℂ)) =
            Gamma (1 + (k : ℂ) + ((a + 1 : ℕ) : ℂ)) from congrArg Gamma (by ring),
          show Gamma ((k : ℂ) + 1 + ((m - a + 1 : ℕ) : ℂ)) =
            Gamma (1 + (k : ℂ) + ((m - a + 1 : ℕ) : ℂ)) from congrArg Gamma (by ring),
          hΓa1_eq, hΓma1_eq,
          show Gamma ((k : ℂ) + 1 + (a : ℂ)) = Gamma (1 + (k : ℂ) + (a : ℂ)) from
            congrArg Gamma (by ring),
          show Gamma ((k : ℂ) + 1 + ((m - a : ℕ) : ℂ)) =
            Gamma (1 + (k : ℂ) + ((m - a : ℕ) : ℂ)) from congrArg Gamma (by ring)]
        have hka0_0 : (k : ℂ) + 1 ≠ 0 := by simpa using hka0 0
        have hka0_a : (k : ℂ) + 1 + (a : ℂ) ≠ 0 := hka0 a
        have hka0_ma : (k : ℂ) + 1 + ((m - a : ℕ) : ℂ) ≠ 0 := hka0 (m - a)
        have hΓa : Gamma (1 + (k : ℂ) + (a : ℂ)) ≠ 0 := hΓ a
        have hΓma0 : Gamma (1 + (k : ℂ) + ((m - a : ℕ) : ℂ)) ≠ 0 := hΓ (m - a)
        field_simp
        linear_combination -((u : ℂ) * (v : ℂ) ^ 2 *
          Gamma ((k : ℂ) + 1) * Gamma ((k : ℂ) + 1 + 1 + (m : ℂ)) *
          (u : ℂ) ^ (2 * a) * (v : ℂ) ^ (2 * (m - a)) * hch)
      have hsum_k : ((k : ℂ) + 1 + (a : ℂ)) + ((m + 1 - a : ℕ) : ℂ) =
          (k : ℂ) + 1 + ((m + 1 : ℕ) : ℂ) := by
        have hnatC : (a : ℂ) + ((m + 1 - a : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by
          exact_mod_cast Nat.add_sub_cancel' hle
        linear_combination hnatC
      rw [hsec, show (u : ℂ) * prodQTermC k (m + 1) u v a + (((m + 1 - a : ℕ) : ℂ) /
            ((k : ℂ) + 1 + (a : ℂ))) * (u : ℂ) * prodQTermC k (m + 1) u v a =
          (((k : ℂ) + 1 + ((m + 1 : ℕ) : ℂ)) / ((k : ℂ) + 1 + (a : ℂ))) * (u : ℂ) *
            prodQTermC k (m + 1) u v a from by
        calc _ = (1 + ((m + 1 - a : ℕ) : ℂ) / ((k : ℂ) + 1 + (a : ℂ))) * (u : ℂ) *
              prodQTermC k (m + 1) u v a := by ring
          _ = _ := by rw [one_add_div (hka0 a), hsum_k]]
      dsimp [prodOddC, prodEvenC, prodQTermC]
      rw [mul_pow, mul_pow, pow_succ (u : ℂ) (2 * a), hΓm2, hΓa2,
        prodC_choose_div (m + 1) a hle]
      rw [show Gamma ((k : ℂ) + 1) = Gamma (1 + (k : ℂ)) from congrArg Gamma (by ring),
        show Gamma ((k : ℂ) + 1 + (a : ℂ)) = Gamma (1 + (k : ℂ) + (a : ℂ)) from
          congrArg Gamma (by ring),
        show Gamma ((k : ℂ) + 1 + ((m + 1 : ℕ) : ℂ)) =
            Gamma (1 + (k : ℂ) + ((m + 1 : ℕ) : ℂ)) from congrArg Gamma (by ring),
        show Gamma ((k : ℂ) + 1 + ((m + 1 - a : ℕ) : ℂ)) =
            Gamma (1 + (k : ℂ) + ((m + 1 - a : ℕ) : ℂ)) from congrArg Gamma (by ring)]
      have hfm1 : ((m + 1)! : ℂ) ≠ 0 := hf (m + 1)
      have hfa : (a ! : ℂ) ≠ 0 := hf a
      have hfma : ((m + 1 - a)! : ℂ) ≠ 0 := hf (m + 1 - a)
      have hΓa : Gamma (1 + (k : ℂ) + (a : ℂ)) ≠ 0 := hΓ a
      have hΓm1 : Gamma (1 + (k : ℂ) + ((m + 1 : ℕ) : ℂ)) ≠ 0 := hΓ (m + 1)
      have hΓma : Gamma (1 + (k : ℂ) + ((m + 1 - a : ℕ) : ℂ)) ≠ 0 := hΓ (m + 1 - a)
      have hka0_a : (k : ℂ) + 1 + (a : ℂ) ≠ 0 := hka0 a
      have hka0_m1 : (k : ℂ) + 1 + ((m + 1 : ℕ) : ℂ) ≠ 0 := hka0 (m + 1)
      field_simp
      rw [← hz, ← h4]; ring

private lemma prodC_term_eq {k : ℝ} (hk : -1 / 2 < k) (z : ℂ) (x y : ℝ) (n : ℕ) :
    ((∑ a ∈ Finset.range (n + 1),
        (prodEvenC k a * (z * x) ^ (2 * a)) * (prodEvenC k (n - a) * (z * y) ^ (2 * (n - a)))) +
      (if n = 0 then 0 else ∑ a ∈ Finset.range n,
        (prodOddC k a * (z * x) ^ (2 * a + 1)) *
          (prodOddC k (n - 1 - a) * (z * y) ^ (2 * (n - 1 - a) + 1)))) +
      ((∑ a ∈ Finset.range (n + 1),
        (prodOddC k a * (z * x) ^ (2 * a + 1)) * (prodEvenC k (n - a) * (z * y) ^ (2 * (n - a)))) +
       (∑ a ∈ Finset.range (n + 1),
        (prodEvenC k a * (z * x) ^ (2 * a)) *
          (prodOddC k (n - a) * (z * y) ^ (2 * (n - a) + 1)))) =
      (prodEvenC k n * z ^ (2 * n) + ((x + y : ℝ) : ℂ) * prodOddC k n * z ^ (2 * n + 1)) *
        ((prodPolyQ k n x y + prodPolyR k n x y : ℝ) : ℂ) := by
  have hswap : (∑ a ∈ Finset.range (n + 1),
        (prodEvenC k a * (z * x) ^ (2 * a)) *
          (prodOddC k (n - a) * (z * y) ^ (2 * (n - a) + 1))) =
      ∑ a ∈ Finset.range (n + 1),
        (prodOddC k a * (z * y) ^ (2 * a + 1)) *
          (prodEvenC k (n - a) * (z * x) ^ (2 * (n - a))) := by
    rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Nat.succ_sub_one, Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]; ring
  have hQ_comm : ∀ (k' : ℝ) (m' : ℕ) (u v : ℝ), prodPolyQ k' m' u v = prodPolyQ k' m' v u := by
    intro k' m' u v; dsimp [prodPolyQ]; rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [Nat.add_sub_cancel, Nat.choose_symm hle, Nat.sub_sub_self hle]; ring
  have hU_sumC :
      ((x : ℂ) * (prodPolyQ k n x y : ℂ) +
          if n = 0 then 0 else ((n : ℂ) / ((k : ℂ) + 1)) * (x : ℂ) * (y : ℂ) ^ 2 *
            (prodPolyQ (k + 1) (n - 1) x y : ℂ)) +
        ((y : ℂ) * (prodPolyQ k n y x : ℂ) +
          if n = 0 then 0 else ((n : ℂ) / ((k : ℂ) + 1)) * (y : ℂ) * (x : ℂ) ^ 2 *
            (prodPolyQ (k + 1) (n - 1) y x : ℂ)) =
      ((x + y : ℝ) : ℂ) * ((prodPolyQ k n x y + prodPolyR k n x y : ℝ) : ℂ) := by
    rcases n with _ | m
    · simp only [↓reduceIte, add_zero, prodPolyR_zero]
      rw [hQ_comm k 0 y x]; push_cast; ring
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [prodPolyR_succ hk m x y, hQ_comm k (m + 1) y x, hQ_comm (k + 1) m y x]
      push_cast; ring
  rw [prodEvenC_cauchy hk z x y n, prodOddC_cauchy_even hk z x y n, hswap,
    prodOddC_cauchy_odd hk z x y n, prodOddC_cauchy_odd hk z y x n, ← mul_add, ← mul_add,
    hU_sumC]
  push_cast; ring

/-- **Rösler's one-dimensional product formula**: for `-1 / 2 < k`, `z : ℂ`, and nonzero
`x, y : ℝ`,
`E_k(z, x) E_k(z, y) = ∫ w, E_k(z, w) W_k(x, y, w) dμ_k(w)`. -/
theorem dunklKernel1D_mul_eq_integral {k : ℝ} (hk : -1 / 2 < k) (z : ℂ) {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    dunklKernel1D k z x * dunklKernel1D k z y =
      ∫ w, dunklKernel1D k z w * (Real.dunklTranslateKernel k x y w : ℂ)
        ∂(MeasureTheory.dunklMeasure1D k) := by
  let μ := MeasureTheory.dunklMeasure1D k
  let M : ℝ := |x| + |y|
  have hM : 0 < M := add_pos (abs_pos.mpr hx) (abs_pos.mpr hy)
  have hint_prod : Integrable (fun w : ℝ ↦ Real.dunklTranslateKernel k x y w • dunklKernel1D k z w)
      μ := by
    refine Integrable.mono'
      ((Real.integrable_abs_dunklTranslateKernel hk hx hy).const_mul (Real.exp (‖z‖ * M)))
      (((Real.measurable_dunklTranslateKernel k).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable.smul
        ((continuous_dunklKernel1D_right k z).comp continuous_ofReal).aestronglyMeasurable)
      (ae_of_all _ fun w ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    by_cases hw0 : Real.dunklTranslateKernel k x y w = 0
    · simp [hw0]
    · obtain ⟨_, hsupp⟩ := Real.dunklTranslateKernel_support hw0
      exact mul_le_mul_of_nonneg_right ((norm_dunklKernel1D_le_exp (by linarith) z w).trans
        (Real.exp_le_exp.mpr (calc |(z * (w : ℂ)).re| ≤ ‖z * (w : ℂ)‖ := Complex.abs_re_le_norm _
          _ = ‖z‖ * |w| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ‖z‖ * M := mul_le_mul_of_nonneg_left hsupp.le (norm_nonneg z)))) (abs_nonneg _)
  rw [show ∫ w, dunklKernel1D k z w * (Real.dunklTranslateKernel k x y w : ℂ) ∂μ =
      ∫ w, Real.dunklTranslateKernel k x y w • dunklKernel1D k z w ∂μ from
      integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only; rw [Complex.real_smul, mul_comm]),
    Real.integral_dunklTranslateKernel_mul hk hx hy hint_prod]
  have hs_even : ∀ w : ℂ, HasSum (fun n : ℕ ↦ prodEvenC k n * (z * w) ^ (2 * n))
      (Gamma ((k : ℂ) + 1) * regularizedHGFun 0 {(k : ℂ) + 1} ((z * w) ^ 2 / 4)) := fun w ↦
    ((hasSum_regularizedHGFun (a := 0) (b := {(k : ℂ) + 1}) (by simp)
      ((z * w) ^ 2 / 4)).mul_left (Gamma ((k : ℂ) + 1))).congr_fun fun n ↦ by
      dsimp [prodEvenC]; rw [regularizedHGFunCoeff_zero_singleton, div_pow, ← pow_mul,
        show (4 : ℂ) ^ n = ((2 : ℂ) ^ 2) ^ n by norm_num, ← pow_mul]; ring
  have hs_odd : ∀ w : ℂ, HasSum (fun n : ℕ ↦ prodOddC k n * (z * w) ^ (2 * n + 1))
      (Gamma ((k : ℂ) + 1) * (z * w / 2) *
        regularizedHGFun 0 {(k : ℂ) + 2} ((z * w) ^ 2 / 4)) := fun w ↦
    ((hasSum_regularizedHGFun (a := 0) (b := {(k : ℂ) + 2}) (by simp)
      ((z * w) ^ 2 / 4)).mul_left (Gamma ((k : ℂ) + 1) * (z * w / 2))).congr_fun fun n ↦ by
      dsimp [prodOddC]; rw [regularizedHGFunCoeff_zero_singleton, div_pow, ← pow_mul,
        show (4 : ℂ) ^ n = ((2 : ℂ) ^ 2) ^ n by norm_num, ← pow_mul, pow_succ (z * w) (2 * n)]
      ring
  have hsum_norm_even : ∀ R : ℝ,
      Summable fun n : ℕ ↦ ‖prodEvenC k n * ((z * R) ^ (2 * n))‖ :=
    fun R ↦ ((summable_norm_regularizedHGFun (a := 0) (b := {(k : ℂ) + 1}) (by simp)
      ((z * R) ^ 2 / 4)).mul_left ‖Gamma ((k : ℂ) + 1)‖).congr fun n ↦ by
      dsimp [prodEvenC]; rw [← norm_mul, regularizedHGFunCoeff_zero_singleton, div_pow, ← pow_mul,
        show (4 : ℂ) ^ n = ((2 : ℂ) ^ 2) ^ n by norm_num, ← pow_mul]; congr 1; ring
  have hsum_norm_odd : ∀ R : ℝ,
      Summable fun n : ℕ ↦ ‖prodOddC k n * ((z * R) ^ (2 * n + 1))‖ :=
    fun R ↦ ((summable_norm_regularizedHGFun (a := 0) (b := {(k : ℂ) + 2}) (by simp)
      ((z * R) ^ 2 / 4)).mul_left ‖Gamma ((k : ℂ) + 1) * (z * R / 2)‖).congr fun n ↦ by
      dsimp [prodOddC]; rw [← norm_mul, regularizedHGFunCoeff_zero_singleton, div_pow, ← pow_mul,
        show (4 : ℂ) ^ n = ((2 : ℂ) ^ 2) ^ n by norm_num, ← pow_mul, pow_succ (z * R) (2 * n)]
      congr 1; ring
  let g_v : ℝ → ℂ := fun v ↦ (((1 + v) * (1 - v ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) *
    ((∑' n : ℕ, prodEvenC k n * z ^ (2 * n) * (((x ^ 2 + y ^ 2 + 2 * x * y * v : ℝ) : ℂ) ^ n)) +
      ((x + y : ℝ) : ℂ) * (∑' n : ℕ,
        prodOddC k n * z ^ (2 * n + 1) * (((x ^ 2 + y ^ 2 + 2 * x * y * v : ℝ) : ℂ) ^ n)))
  have hint_v : (Real.dunklMehlerConst k : ℂ) *
        ∫ t in Ioo (-1 : ℝ) 1, (((1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) *
          ((Real.dunklAng x y (Real.sqrt (|x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t)) : ℂ) *
              dunklKernel1D k z (Real.sqrt (|x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t)) +
            (Real.dunklAng x y (-Real.sqrt (|x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t)) : ℂ) *
              dunklKernel1D k z (-Real.sqrt (|x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t))) =
      (Real.dunklMehlerConst k : ℂ) * ∫ v in (-1 : ℝ)..1, g_v v := by
    congr 1
    have hpt : ∀ t ∈ Ioo (-1 : ℝ) 1,
        (((1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) *
          ((Real.dunklAng x y (Real.sqrt (|x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t)) : ℂ) *
              dunklKernel1D k z (Real.sqrt (|x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t)) +
            (Real.dunklAng x y (-Real.sqrt (|x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t)) : ℂ) *
              dunklKernel1D k z (-Real.sqrt (|x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t))) =
        g_v (if 0 < x * y then t else -t) := fun t ht ↦ by
      have hq : 0 < |x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t := by
        have h1t : 0 < 2 * |x| * |y| * (1 + t) :=
          mul_pos (by positivity) (by linarith [ht.1])
        linarith [sq_nonneg (|x| - |y|)]
      set u : ℝ := Real.sqrt (|x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t)
      have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
      have hp1 : ∀ n : ℕ, (z * -(u : ℂ)) ^ (2 * n) = (z * (u : ℂ)) ^ (2 * n) :=
        fun n ↦ by rw [mul_neg, pow_mul, neg_sq, ← pow_mul]
      have hp2 : ∀ n : ℕ, (z * -(u : ℂ)) ^ (2 * n + 1) = -(z * (u : ℂ)) ^ (2 * n + 1) :=
        fun n ↦ by rw [mul_neg, pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
      have hs1 : HasSum (fun n : ℕ ↦ prodEvenC k n * (z * u) ^ (2 * n) +
          prodOddC k n * (z * u) ^ (2 * n + 1)) (dunklKernel1D k z u) := by
        simpa [dunklKernel1D_def, mul_add, ← mul_assoc] using (hs_even u).add (hs_odd u)
      have hs2 : HasSum (fun n : ℕ ↦ prodEvenC k n * (z * -u) ^ (2 * n) +
          prodOddC k n * (z * -u) ^ (2 * n + 1)) (dunklKernel1D k z (-u)) := by
        simpa [dunklKernel1D_def, mul_add, ← mul_assoc] using (hs_even (-u)).add (hs_odd (-u))
      have hcomb_u : (Real.dunklAng x y u : ℂ) * dunklKernel1D k z u +
            (Real.dunklAng x y (-u) : ℂ) * dunklKernel1D k z (-u) =
          (((u ^ 2 - (x - y) ^ 2) / (2 * x * y) : ℝ) : ℂ) *
            ((∑' n : ℕ, prodEvenC k n * z ^ (2 * n) * (((u ^ 2 : ℝ) : ℂ) ^ n)) +
              ((x + y : ℝ) : ℂ) *
                (∑' n : ℕ, prodOddC k n * z ^ (2 * n + 1) * (((u ^ 2 : ℝ) : ℂ) ^ n))) := by
        rw [← ((hs1.add hs2).div_const 2).tsum_eq.symm.trans (tsum_congr fun n ↦ by
            rw [hp1, hp2]; push_cast; rw [mul_pow, ← pow_mul]; ring),
          ← ((hs1.sub hs2).div_const (2 * (u : ℂ))).tsum_eq.symm.trans (tsum_congr fun n ↦ by
            rw [hp1, hp2]; push_cast; rw [pow_succ (z * (u : ℂ)) (2 * n), mul_pow, ← pow_mul]
            field_simp [huC]; ring)]
        have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
        have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
        rw [Real.dunklAng_def, Real.dunklAng_def]; push_cast; field_simp [huC, hxC, hyC]; ring
      dsimp [g_v]; rw [hcomb_u, Real.sq_sqrt hq.le]
      split_ifs with hxy
      · have hxy_abs : |x| * |y| = x * y := by rw [← abs_mul, abs_of_pos hxy]
        have hq_eq : |x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t = x ^ 2 + y ^ 2 + 2 * x * y * t := by
          rw [sq_abs x, sq_abs y, mul_assoc 2 |x| |y|, hxy_abs]; ring
        rw [hq_eq,
          show (x ^ 2 + y ^ 2 + 2 * x * y * t - (x - y) ^ 2) / (2 * x * y) = 1 + t from by
            field_simp [hx, hy]; ring]
        push_cast; ring
      · have hxy_neg : x * y < 0 := lt_of_le_of_ne (not_lt.mp hxy) (mul_ne_zero hx hy)
        have hxy_abs : |x| * |y| = -(x * y) := by rw [← abs_mul, abs_of_neg hxy_neg]
        have hq_eq : |x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t = x ^ 2 + y ^ 2 + 2 * x * y * (-t) := by
          rw [sq_abs x, sq_abs y, mul_assoc 2 |x| |y|, hxy_abs]; ring
        rw [hq_eq,
          show (x ^ 2 + y ^ 2 + 2 * x * y * (-t) - (x - y) ^ 2) / (2 * x * y) = 1 + -t from by
            field_simp [hx, hy]; ring,
          show 1 - t ^ 2 = 1 - (-t) ^ 2 by ring]
        push_cast; ring
    split_ifs at hpt with hxy
    · rw [setIntegral_congr_fun measurableSet_Ioo hpt, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num)]
    · have hneg := (intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) g_v).symm
      simp only [neg_neg] at hneg
      rw [setIntegral_congr_fun measurableSet_Ioo hpt, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num), hneg]
  simp_rw [Algebra.smul_def, Complex.coe_algebraMap, Complex.ofReal_neg]; rw [hint_v]
  let term : ℕ → ℝ → ℂ := fun n v ↦ (((1 + v) * (1 - v ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) *
    (prodEvenC k n * z ^ (2 * n) + ((x + y : ℝ) : ℂ) * prodOddC k n * z ^ (2 * n + 1)) *
    (((x ^ 2 + y ^ 2 + 2 * x * y * v : ℝ) : ℂ) ^ n)
  let bound : ℕ → ℝ → ℝ := fun n v ↦
    (2 * (‖prodEvenC k n * (z * M) ^ (2 * n)‖ + ‖prodOddC k n * (z * M) ^ (2 * n + 1)‖)) *
      (1 - v ^ 2) ^ (k - 1 / 2)
  have hq_pow : ∀ v ∈ Icc (-1 : ℝ) 1, ∀ n : ℕ,
      ‖(((x ^ 2 + y ^ 2 + 2 * x * y * v : ℝ) : ℂ) ^ n)‖ ≤ M ^ (2 * n) := fun v hv n ↦ by
    have h3 : |2 * x * y * v| ≤ 2 * |x| * |y| := by
      rw [abs_mul, abs_mul, abs_mul, Nat.abs_ofNat]
      simpa using mul_le_mul_of_nonneg_left (abs_le.mpr hv) (by positivity : 0 ≤ 2 * |x| * |y|)
    have hadd := abs_add_le (x ^ 2 + y ^ 2) (2 * x * y * v)
    rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + y ^ 2)] at hadd
    have hqb : |x ^ 2 + y ^ 2 + 2 * x * y * v| ≤ M ^ 2 := by
      have hM2 : M ^ 2 = x ^ 2 + y ^ 2 + 2 * |x| * |y| := by
        dsimp [M]; rw [add_sq, sq_abs x, sq_abs y]; ring
      linarith
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) hqb n
  have hw_ioc : IntegrableOn (fun v : ℝ ↦ (1 - v ^ 2) ^ (k - 1 / 2)) (Ioc (-1) 1) := by
    have h0 := (TauCeti.integrableOn_Ioo_one_sub_sq_rpow
      (a := k + 1 / 2) (by linarith)).congr_set_ae Ioo_ae_eq_Ioc.symm
    rwa [show k + 1 / 2 - 1 = k - 1 / 2 by ring] at h0
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (term n) (volume.restrict (uIoc (-1) 1)) :=
    fun n ↦ by
      rw [uIoc_of_le (by norm_num)]
      exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((continuous_const.add continuous_id).aestronglyMeasurable.mul
          hw_ioc.aestronglyMeasurable)).mul
        (by fun_prop : Continuous fun v : ℝ ↦
          (prodEvenC k n * z ^ (2 * n) + ((x + y : ℝ) : ℂ) * prodOddC k n * z ^ (2 * n + 1)) *
            (((x ^ 2 + y ^ 2 + 2 * x * y * v : ℝ) : ℂ) ^ n)).aestronglyMeasurable).congr
        (ae_of_all _ fun v ↦ by dsimp [term]; ring)
  have hnorm_mul : ∀ (c : ℂ) (m : ℕ), ‖c * (z * M) ^ m‖ = ‖c * z ^ m‖ * M ^ m := fun c m ↦ by
    rw [mul_pow, ← mul_assoc, norm_mul (c * z ^ m), norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hM.le]
  have hF_le : ∀ n : ℕ, ∀ᵐ v ∂volume, v ∈ uIoc (-1 : ℝ) 1 → ‖term n v‖ ≤ bound n v := by
    intro n; refine ae_of_all _ fun v hv ↦ ?_; rw [uIoc_of_le (by norm_num)] at hv
    have h1v : 0 ≤ (1 - v ^ 2) ^ (k - 1 / 2) := Real.rpow_nonneg (by nlinarith [hv.1, hv.2]) _
    have h1pv : |1 + v| ≤ 2 := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hqp := hq_pow v ⟨hv.1.le, hv.2⟩ n
    have hterm2 : |x + y| * ‖prodOddC k n * z ^ (2 * n + 1)‖ * M ^ (2 * n) ≤
        ‖prodOddC k n * (z * M) ^ (2 * n + 1)‖ := by
      rw [hnorm_mul, pow_succ M (2 * n)]
      calc |x + y| * ‖prodOddC k n * z ^ (2 * n + 1)‖ * M ^ (2 * n)
          = ‖prodOddC k n * z ^ (2 * n + 1)‖ * (M ^ (2 * n) * |x + y|) := by ring
        _ ≤ ‖prodOddC k n * z ^ (2 * n + 1)‖ * (M ^ (2 * n) * M) := by
            gcongr; exact abs_add_le x y
    have hxy_norm : ‖((x + y : ℝ) : ℂ) * prodOddC k n * z ^ (2 * n + 1)‖ =
        |x + y| * ‖prodOddC k n * z ^ (2 * n + 1)‖ := by
      rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcoeff_le : ‖prodEvenC k n * z ^ (2 * n) + ((x + y : ℝ) : ℂ) * prodOddC k n *
          z ^ (2 * n + 1)‖ * ‖(((x ^ 2 + y ^ 2 + 2 * x * y * v : ℝ) : ℂ) ^ n)‖ ≤
        ‖prodEvenC k n * (z * M) ^ (2 * n)‖ + ‖prodOddC k n * (z * M) ^ (2 * n + 1)‖ := by
      calc _ ≤ (‖prodEvenC k n * z ^ (2 * n)‖ +
              ‖((x + y : ℝ) : ℂ) * prodOddC k n * z ^ (2 * n + 1)‖) * M ^ (2 * n) := by
            gcongr; exact norm_add_le _ _
        _ = ‖prodEvenC k n * z ^ (2 * n)‖ * M ^ (2 * n) +
              |x + y| * ‖prodOddC k n * z ^ (2 * n + 1)‖ * M ^ (2 * n) := by rw [hxy_norm]; ring
        _ ≤ _ := by linarith [hnorm_mul (prodEvenC k n) (2 * n)]
    dsimp [term, bound]
    rw [norm_mul, norm_mul (((1 + v) * (1 - v ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ),
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1v, mul_assoc]
    calc |1 + v| * (1 - v ^ 2) ^ (k - 1 / 2) *
          (‖prodEvenC k n * z ^ (2 * n) + ((x + y : ℝ) : ℂ) * prodOddC k n * z ^ (2 * n + 1)‖ *
            ‖(((x ^ 2 + y ^ 2 + 2 * x * y * v : ℝ) : ℂ) ^ n)‖)
        ≤ 2 * (1 - v ^ 2) ^ (k - 1 / 2) *
            (‖prodEvenC k n * (z * M) ^ (2 * n)‖ + ‖prodOddC k n * (z * M) ^ (2 * n + 1)‖) := by
          gcongr
      _ = _ := by ring
  have hbound_sum : Summable (fun n ↦
      2 * (‖prodEvenC k n * (z * M) ^ (2 * n)‖ + ‖prodOddC k n * (z * M) ^ (2 * n + 1)‖)) :=
    ((hsum_norm_even M).add (hsum_norm_odd M)).mul_left 2
  have h_int : IntervalIntegrable (fun v ↦ ∑' n, bound n v) volume (-1) 1 := by
    rw [show (fun v ↦ ∑' n, bound n v) = fun v ↦
          (∑' n, 2 * (‖prodEvenC k n * (z * M) ^ (2 * n)‖ +
            ‖prodOddC k n * (z * M) ^ (2 * n + 1)‖)) * (1 - v ^ 2) ^ (k - 1 / 2) from
        funext fun _ ↦ tsum_mul_right,
      intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact hw_ioc.const_mul _
  have h_lim : ∀ᵐ v ∂volume, v ∈ uIoc (-1 : ℝ) 1 → HasSum (fun n ↦ term n v) (g_v v) := by
    refine ae_of_all _ fun v hv ↦ ?_; rw [uIoc_of_le (by norm_num)] at hv
    have hs1 : Summable fun n : ℕ ↦ prodEvenC k n * z ^ (2 * n) *
        (((x ^ 2 + y ^ 2 + 2 * x * y * v : ℝ) : ℂ) ^ n) :=
      Summable.of_norm_bounded (hsum_norm_even M) fun n ↦ by
        rw [norm_mul, hnorm_mul]
        exact mul_le_mul_of_nonneg_left (hq_pow v ⟨hv.1.le, hv.2⟩ n) (norm_nonneg _)
    have hs2 : Summable fun n : ℕ ↦ prodOddC k n * z ^ (2 * n + 1) *
        (((x ^ 2 + y ^ 2 + 2 * x * y * v : ℝ) : ℂ) ^ n) :=
      Summable.of_norm_bounded ((hsum_norm_odd M).mul_left M⁻¹) fun n ↦ by
        have hnorm_odd : ‖prodOddC k n * (z * M) ^ (2 * n + 1)‖ =
            ‖prodOddC k n * z ^ (2 * n + 1)‖ * M ^ (2 * n) * M := by
          rw [hnorm_mul, pow_succ M (2 * n), mul_assoc]
        rw [norm_mul, hnorm_odd]
        calc ‖prodOddC k n * z ^ (2 * n + 1)‖ *
              ‖(((x ^ 2 + y ^ 2 + 2 * x * y * v : ℝ) : ℂ) ^ n)‖
            ≤ ‖prodOddC k n * z ^ (2 * n + 1)‖ * M ^ (2 * n) := by
              gcongr; exact hq_pow v ⟨hv.1.le, hv.2⟩ n
          _ = M⁻¹ * (‖prodOddC k n * z ^ (2 * n + 1)‖ * M ^ (2 * n) * M) := by
              field_simp [hM.ne']
    exact ((hs1.hasSum.add (hs2.hasSum.mul_left ((x + y : ℝ) : ℂ))).mul_left
      (((1 + v) * (1 - v ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ)).congr_fun fun n ↦ by
        dsimp [term]; ring
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    (ae_of_all _ fun v _ ↦ hbound_sum.mul_right ((1 - v ^ 2) ^ (k - 1 / 2))) h_int h_lim
  have hrhs_hasSum : HasSum (fun n : ℕ ↦
      (prodEvenC k n * z ^ (2 * n) + ((x + y : ℝ) : ℂ) * prodOddC k n * z ^ (2 * n + 1)) *
        ((prodPolyQ k n x y + prodPolyR k n x y : ℝ) : ℂ))
      ((Real.dunklMehlerConst k : ℂ) * ∫ v in (-1 : ℝ)..1, g_v v) := by
    refine (hdom.mul_left (Real.dunklMehlerConst k : ℂ)).congr_fun fun n ↦ ?_
    have hint_n : ∫ v in (-1 : ℝ)..1, term n v =
        (prodEvenC k n * z ^ (2 * n) + ((x + y : ℝ) : ℂ) * prodOddC k n * z ^ (2 * n + 1)) *
          ((∫ v in (-1 : ℝ)..1,
            (1 + v) * (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ n *
              (1 - v ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) := by
      rw [show term n = fun v ↦
          (prodEvenC k n * z ^ (2 * n) + ((x + y : ℝ) : ℂ) * prodOddC k n * z ^ (2 * n + 1)) *
            (((1 + v) * (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ n *
              (1 - v ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ)
          from funext fun v ↦ by dsimp [term]; push_cast; ring,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have hPR : Real.dunklMehlerConst k * ∫ v in (-1 : ℝ)..1,
          (1 + v) * (x ^ 2 + y ^ 2 + 2 * x * y * v) ^ n * (1 - v ^ 2) ^ (k - 1 / 2) =
        prodPolyQ k n x y + prodPolyR k n x y := by
      rw [← prodPolyP_eq_prodPolyQ hk n x y]; dsimp [prodPolyP, prodPolyR]
      have hw_icc : IntegrableOn (fun v : ℝ ↦ (1 - v ^ 2) ^ (k - 1 / 2)) (Icc (-1) 1) :=
        hw_ioc.congr_set_ae Ioc_ae_eq_Icc.symm
      rw [← mul_add, ← intervalIntegral.integral_add]
      · congr 1; exact intervalIntegral.integral_congr fun v _ ↦ by ring
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
        exact ((hw_icc.mul_continuousOn (by fun_prop) isCompact_Icc).mono_set
          Ioc_subset_Icc_self).congr_fun (fun v _ ↦ mul_comm _ _) measurableSet_Ioc
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
        exact ((hw_icc.mul_continuousOn (by fun_prop) isCompact_Icc).mono_set
          Ioc_subset_Icc_self).congr_fun (fun v _ ↦ mul_comm _ _) measurableSet_Ioc
    rw [hint_n, mul_left_comm (Real.dunklMehlerConst k : ℂ) _ _, ← Complex.ofReal_mul, hPR]
  have hcauchy : ∀ {f g : ℕ → ℂ} {sf sg : ℂ}, HasSum f sf → HasSum g sg →
      (Summable fun n ↦ ‖f n‖) → (Summable fun n ↦ ‖g n‖) →
      HasSum (fun n ↦ ∑ a ∈ Finset.range (n + 1), f a * g (n - a)) (sf * sg) := by
    intro f g sf sg hf hg hfn hgn
    have hprod := summable_mul_of_summable_norm hfn hgn
    have htsum := hf.summable.tsum_mul_tsum_eq_tsum_sum_range hg.summable hprod
    rw [hf.tsum_eq, hg.tsum_eq] at htsum
    exact htsum ▸ (summable_sum_mul_range_of_summable_mul hprod).hasSum
  have h00 := hcauchy (hs_even (x : ℂ)) (hs_even (y : ℂ)) (hsum_norm_even x) (hsum_norm_even y)
  have h11 := hcauchy (hs_odd (x : ℂ)) (hs_odd (y : ℂ)) (hsum_norm_odd x) (hsum_norm_odd y)
  have h10 := hcauchy (hs_odd (x : ℂ)) (hs_even (y : ℂ)) (hsum_norm_odd x) (hsum_norm_even y)
  have h01 := hcauchy (hs_even (x : ℂ)) (hs_odd (y : ℂ)) (hsum_norm_even x) (hsum_norm_odd y)
  let f11 : ℕ → ℂ := fun n ↦ if n = 0 then 0 else ∑ a ∈ Finset.range n,
    (prodOddC k a * (z * x) ^ (2 * a + 1)) *
      (prodOddC k (n - 1 - a) * (z * y) ^ (2 * (n - 1 - a) + 1))
  have h11_shift : HasSum f11
      ((Gamma ((k : ℂ) + 1) * (z * x / 2) * regularizedHGFun 0 {(k : ℂ) + 2} ((z * x) ^ 2 / 4)) *
       (Gamma ((k : ℂ) + 1) * (z * y / 2) *
         regularizedHGFun 0 {(k : ℂ) + 2} ((z * y) ^ 2 / 4))) := by
    simpa [f11] using (hasSum_nat_add_iff' (f := f11) 1).mp (by simpa [f11] using h11)
  have hlhs_hasSum := (h00.add h11_shift).add (h10.add h01)
  rw [show (Gamma ((k : ℂ) + 1) * regularizedHGFun 0 {(k : ℂ) + 1} ((z * x) ^ 2 / 4) *
      (Gamma ((k : ℂ) + 1) * regularizedHGFun 0 {(k : ℂ) + 1} ((z * y) ^ 2 / 4)) +
      (Gamma ((k : ℂ) + 1) * (z * x / 2) * regularizedHGFun 0 {(k : ℂ) + 2} ((z * x) ^ 2 / 4)) *
      (Gamma ((k : ℂ) + 1) * (z * y / 2) * regularizedHGFun 0 {(k : ℂ) + 2} ((z * y) ^ 2 / 4))) +
      ((Gamma ((k : ℂ) + 1) * (z * x / 2) * regularizedHGFun 0 {(k : ℂ) + 2} ((z * x) ^ 2 / 4)) *
        (Gamma ((k : ℂ) + 1) * regularizedHGFun 0 {(k : ℂ) + 1} ((z * y) ^ 2 / 4)) +
      (Gamma ((k : ℂ) + 1) * regularizedHGFun 0 {(k : ℂ) + 1} ((z * x) ^ 2 / 4)) *
        (Gamma ((k : ℂ) + 1) * (z * y / 2) * regularizedHGFun 0 {(k : ℂ) + 2} ((z * y) ^ 2 / 4))) =
      dunklKernel1D k z x * dunklKernel1D k z y from by
      rw [dunklKernel1D_def, dunklKernel1D_def]; ring] at hlhs_hasSum
  exact hlhs_hasSum.unique (hrhs_hasSum.congr_fun fun n ↦ prodC_term_eq hk z x y n)

end Complex

/-! ### 2. Pointwise Dunkl Translation Operator and $L^p$ Boundedness -/

namespace MeasureTheory

/-- Pointwise Dunkl translation operator `(\tau_x f)(y)` for `k ≥ -1 / 2`, `f : ℝ → ℂ`, and
`x, y ∈ ℝ`. At `k = -1 / 2` it reduces to Euclidean translation `f (x + y)`; at `x = 0` or
`y = 0` it reduces to `f y` or `f x`; otherwise it integrates `f w * W_k(x, y, w)` against
`dunklMeasure1D k`. -/
@[expose] def dunklTranslateFun (k : ℝ) (f : ℝ → ℂ) (x y : ℝ) : ℂ :=
  if k = -1 / 2 then f (x + y)
  else if x = 0 then f y
  else if y = 0 then f x
  else ∫ w, f w * (Real.dunklTranslateKernel k x y w : ℂ) ∂(dunklMeasure1D k)

/-- Definitional unfolding of `MeasureTheory.dunklTranslateFun`. -/
theorem dunklTranslateFun_def (k : ℝ) (f : ℝ → ℂ) (x y : ℝ) :
    dunklTranslateFun k f x y =
      if k = -1 / 2 then f (x + y)
      else if x = 0 then f y
      else if y = 0 then f x
      else ∫ w, f w * (Real.dunklTranslateKernel k x y w : ℂ) ∂(dunklMeasure1D k) := rfl

/-- Left identity `(\tau_0 f)(y) = f(y)`. -/
@[simp, grind =]
theorem dunklTranslateFun_zero_left (k : ℝ) (f : ℝ → ℂ) (y : ℝ) :
    dunklTranslateFun k f 0 y = f y := by
  simp only [dunklTranslateFun_def, ↓reduceIte, zero_add]; split_ifs <;> rfl

/-- Right identity `(\tau_x f)(0) = f(x)`. -/
@[simp, grind =]
theorem dunklTranslateFun_zero_right (k : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    dunklTranslateFun k f x 0 = f x := by
  simp only [dunklTranslateFun_def, ↓reduceIte, add_zero]
  split_ifs with hk hx <;> [rfl; (subst hx; rfl); rfl]

/-- Euclidean translation specialization at `k = -1 / 2`: `(\tau_x f)(y) = f(x + y)`. -/
theorem dunklTranslateFun_neg_one_half (f : ℝ → ℂ) (x y : ℝ) :
    dunklTranslateFun (-1 / 2) f x y = f (x + y) := by
  rw [dunklTranslateFun_def, ite_eq_left rfl]

/-- Commutativity `(\tau_x f)(y) = (\tau_y f)(x)` for all `k, x, y ∈ ℝ`. -/
theorem dunklTranslateFun_comm (k : ℝ) (f : ℝ → ℂ) (x y : ℝ) :
    dunklTranslateFun k f x y = dunklTranslateFun k f y x := by
  rw [dunklTranslateFun_def, dunklTranslateFun_def]
  split_ifs <;> simp_all [add_comm, Real.dunklTranslateKernel_comm]

/-- Eigenfunction identity `(\tau_x E_k(z, \cdot))(y) = E_k(z, x) E_k(z, y)` for `-1 / 2 ≤ k`,
`z : ℂ`, and `x, y : ℝ`. -/
theorem dunklTranslateFun_dunklKernel1D {k : ℝ} (hk : -1 / 2 ≤ k) (z : ℂ) (x y : ℝ) :
    dunklTranslateFun k (fun w ↦ Complex.dunklKernel1D k z w) x y =
      Complex.dunklKernel1D k z x * Complex.dunklKernel1D k z y := by
  rw [dunklTranslateFun_def]; split_ifs with hk_eq hx hy
  · subst hk_eq
    rw [Complex.dunklKernel1D_neg_one_half, Complex.dunklKernel1D_neg_one_half,
      Complex.dunklKernel1D_neg_one_half]
    push_cast; rw [mul_add, Complex.exp_add]
  · subst hx; rw [Complex.ofReal_zero, Complex.dunklKernel1D_zero_right (by linarith), one_mul]
  · subst hy; rw [Complex.ofReal_zero, Complex.dunklKernel1D_zero_right (by linarith), mul_one]
  · exact (Complex.dunklKernel1D_mul_eq_integral
      (lt_of_le_of_ne hk (Ne.symm hk_eq)) z hx hy).symm

/-- Support propagation: if `f w = 0` for `R < |w|`, then `(\tau_x f)(y) = 0` for
`|x| + R < |y|`. -/
theorem dunklTranslateFun_support_subset {k : ℝ} {f : ℝ → ℂ} {R : ℝ}
    (hf : ∀ w, R < |w| → f w = 0) {x y : ℝ} (hy : |x| + R < |y|) :
    dunklTranslateFun k f x y = 0 := by
  rw [dunklTranslateFun_def]; split_ifs with hk hx hy0
  · exact hf _ (by linarith [show |y| ≤ |x + y| + |x| by simpa using abs_add_le (x + y) (-x)])
  · subst hx; rw [abs_zero, zero_add] at hy; exact hf y hy
  · subst hy0; rw [abs_zero] at hy; exact hf x (by linarith [abs_nonneg x])
  · rw [show (fun w : ℝ ↦ f w * (Real.dunklTranslateKernel k x y w : ℂ)) = fun _ ↦ 0 from by
        ext w; by_cases hker : Real.dunklTranslateKernel k x y w = 0
        · simp [hker]
        · obtain ⟨hsupp, _⟩ := Real.dunklTranslateKernel_support hker
          have hR : R < |w| := by
            rcases lt_or_ge R 0 with hR0 | hR0
            · exact lt_of_lt_of_le hR0 (abs_nonneg w)
            · have habs : |(|x| - |y|)| = |y| - |x| := (abs_of_neg (by linarith)).trans (by ring)
              linarith
          rw [hf w hR, zero_mul], integral_zero]

/-- Pointwise $L^\infty$ bound `‖(\tau_x f)(y)‖ ≤ 4 M` whenever `‖f w‖ ≤ M` for all `w`. -/
theorem norm_dunklTranslateFun_le_of_bdd {k : ℝ} (hk : -1 / 2 ≤ k) {f : ℝ → ℂ} {M : ℝ}
    (hf : ∀ w, ‖f w‖ ≤ M) (x y : ℝ) :
    ‖dunklTranslateFun k f x y‖ ≤ 4 * M := by
  have hM : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hf 0)
  rw [dunklTranslateFun_def]; split_ifs with hk_eq hx hy
  · exact (hf (x + y)).trans (by linarith)
  · exact (hf y).trans (by linarith)
  · exact (hf x).trans (by linarith)
  · have hk_lt : -1 / 2 < k := lt_of_le_of_ne hk (Ne.symm hk_eq)
    by_cases hint : Integrable (fun w ↦ f w * (Real.dunklTranslateKernel k x y w : ℂ))
        (dunklMeasure1D k)
    · have hle : ∫ w, ‖f w * (Real.dunklTranslateKernel k x y w : ℂ)‖ ∂(dunklMeasure1D k) ≤
          ∫ w, M * |Real.dunklTranslateKernel k x y w| ∂(dunklMeasure1D k) :=
        integral_mono hint.norm ((Real.integrable_abs_dunklTranslateKernel hk_lt hx hy).const_mul M)
          fun w ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hf w) (abs_nonneg _)
      rw [integral_const_mul] at hle
      calc ‖∫ w, f w * (Real.dunklTranslateKernel k x y w : ℂ) ∂(dunklMeasure1D k)‖
          ≤ ∫ w, ‖f w * (Real.dunklTranslateKernel k x y w : ℂ)‖ ∂(dunklMeasure1D k) :=
            norm_integral_le_integral_norm _
        _ ≤ M * ∫ w, |Real.dunklTranslateKernel k x y w| ∂(dunklMeasure1D k) := hle
        _ ≤ M * 4 := mul_le_mul_of_nonneg_left
            (Real.integral_abs_dunklTranslateKernel_le hk_lt hx hy) hM
        _ = 4 * M := mul_comm M 4
    · rw [integral_undef hint, norm_zero]; positivity

private lemma ae_ne_zero_dunklMeasure1D {k : ℝ} (hk : -1 / 2 ≤ k) :
    ∀ᵐ x ∂(dunklMeasure1D k), x ≠ 0 := by
  simpa [ae_iff] using dunklMeasure1D_singleton_zero hk

private lemma integrable_abs_dunklTranslateKernel_left {k x w : ℝ} (hk : -1 / 2 < k)
    (hx : x ≠ 0) (hw : w ≠ 0) :
    Integrable (fun y ↦ |Real.dunklTranslateKernel k x y w|) (dunklMeasure1D k) := by
  rw [show (fun y : ℝ ↦ |Real.dunklTranslateKernel k x y w|) =
      fun y ↦ |Real.dunklTranslateKernel k x (-w) (-y)| from
      funext fun y ↦ by rw [show y = -(-y) by ring, Real.dunklTranslateKernel_neg_right, neg_neg]]
  exact (measurePreserving_neg_dunklMeasure1D k).integrable_comp_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr
    (Real.integrable_abs_dunklTranslateKernel hk hx (neg_ne_zero.mpr hw))

/-- Uniform $L^p(\mu_k)$ boundedness `‖\tau_x f‖_{L^p(\mu_k)} ≤ 4 ‖f‖_{L^p(\mu_k)}` for all
`-1 / 2 ≤ k` and `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_dunklTranslateFun_le {k : ℝ} (hk : -1 / 2 ≤ k) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℝ → ℂ} (hf : AEStronglyMeasurable f (dunklMeasure1D k)) (x : ℝ) :
    eLpNorm (dunklTranslateFun k f x) p (dunklMeasure1D k) ≤
      4 * eLpNorm f p (dunklMeasure1D k) := by
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · have hmp :
        MeasurePreserving (x + ·) (dunklMeasure1D (-1 / 2)) (dunklMeasure1D (-1 / 2)) := by
      rw [dunklMeasure1D_neg_one_half]
      exact (measurePreserving_add_left (volume : Measure ℝ) x).smul_measure _
    rw [show dunklTranslateFun (-1 / 2) f x = f ∘ (x + ·) from
        funext (dunklTranslateFun_neg_one_half f x), eLpNorm_comp_measurePreserving hf hmp]
    exact le_mul_of_one_le_left (by simp) (by norm_num)
  · by_cases hx : x = 0
    · subst hx
      rw [show dunklTranslateFun k f 0 = f from funext (dunklTranslateFun_zero_left k f)]
      exact le_mul_of_one_le_left (by simp) (by norm_num)
    · let μ := dunklMeasure1D k
      have : SigmaFinite μ := sigmaFinite_dunklMeasure1D hk
      let K : ℝ → ℝ → ℝ≥0∞ := fun y w ↦ ENNReal.ofReal |Real.dunklTranslateKernel k x y w|
      have hK_meas : Measurable (Function.uncurry K) := ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp ((Real.measurable_dunklTranslateKernel k).comp
          (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))))
      have hA : ∀ᵐ y ∂μ, ∫⁻ w, K y w ∂μ ≤ 4 := by
        filter_upwards [ae_ne_zero_dunklMeasure1D hk] with y hy
        rw [← ofReal_integral_eq_lintegral_ofReal
          (Real.integrable_abs_dunklTranslateKernel hk_lt hx hy)
          (ae_of_all _ fun _ ↦ abs_nonneg _)]
        exact (ENNReal.ofReal_le_ofReal
          (Real.integral_abs_dunklTranslateKernel_le hk_lt hx hy)).trans_eq (by norm_num)
      have hB : ∀ᵐ w ∂μ, ∫⁻ y, K y w ∂μ ≤ 4 := by
        filter_upwards [ae_ne_zero_dunklMeasure1D hk] with w hw
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrable_abs_dunklTranslateKernel_left hk_lt hx hw)
          (ae_of_all _ fun _ ↦ abs_nonneg _)]
        exact (ENNReal.ofReal_le_ofReal
          (Real.integral_abs_dunklTranslateKernel_left_le hk_lt hx hw)).trans_eq (by norm_num)
      have hmeas : AEStronglyMeasurable (dunklTranslateFun k f x) μ := by
        let g := hf.mk f
        refine ⟨fun y ↦ ∫ w, g w * (Real.dunklTranslateKernel k x y w : ℂ) ∂μ,
          ((hf.stronglyMeasurable_mk.comp_measurable measurable_snd).mul
            (Complex.continuous_ofReal.measurable.comp
              ((Real.measurable_dunklTranslateKernel k).comp
                (measurable_const.prodMk
                  (measurable_fst.prodMk measurable_snd)))).stronglyMeasurable).integral_prod_right,
          ?_⟩
        filter_upwards [ae_ne_zero_dunklMeasure1D hk] with y hy
        rw [dunklTranslateFun_def, ite_eq_right hk_lt.ne', ite_eq_right hx, ite_eq_right hy]
        exact integral_congr_ae (hf.ae_eq_mk.mono fun w hw ↦ by dsimp only; rw [hw])
      have hpt : ∀ᵐ y ∂μ, ‖dunklTranslateFun k f x y‖ₑ ≤ ∫⁻ w, K y w * ‖f w‖ₑ ∂μ := by
        filter_upwards [ae_ne_zero_dunklMeasure1D hk] with y hy
        rw [dunklTranslateFun_def, ite_eq_right hk_lt.ne', ite_eq_right hx, ite_eq_right hy]
        refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun w ↦ ?_)
        rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      have hschur := TauCeti.eLpNorm_lintegral_mul_le hK_meas.aemeasurable hf.eNorm hp hA hB
      have h4 : (4 : ℝ≥0∞) ^ (1 - p.toReal⁻¹) * (4 : ℝ≥0∞) ^ p.toReal⁻¹ = 4 := by
        rcases eq_or_ne p ∞ with rfl | hp_top
        · simp
        · have hle1 : p.toReal⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp)
          rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hle1) (by positivity),
            sub_add_cancel, ENNReal.rpow_one]
      rw [h4, eLpNorm_eNorm f hf] at hschur
      exact (eLpNorm_mono_eNorm_ae hmeas
        (hpt.mono fun y hy ↦ by simpa only [eNorm_eq_self] using hy)).trans hschur

end MeasureTheory
