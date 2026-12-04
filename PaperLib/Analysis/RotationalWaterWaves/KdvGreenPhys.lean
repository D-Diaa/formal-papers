/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RotationalWaterWaves.WeightedConvolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit KdV Solitary Profile and Linearized KdV Green's Operator on $W_m(\mathbb{C})$

This module constructs:
1. The explicit normalized KdV solitary profile $s(x) = \mathrm{sech}^2(x/2)$ satisfying
   $s'' - s + \frac{3}{2} s^2 = 0$, together with sharp exponential upper and lower bounds on
   $s$ and $-s'$ and its weighted Fourier representations `kdvSechSqW` in $W_m(\mathbb{C})$ for
   $|\sigma| < 1$.
2. Exact fundamental solutions $u_1$ (odd, decaying) and $u_2$ (even, growing) of the linearized
   KdV operator $L u = u'' - u + 3 s u = 0$ with constant Wronskian $u_1 u_2' - u_1' u_2 = 1$,
   and the physical-space Green's operator `kdvGreenPhys` mapping even $O(e^{-(3/2)|x|})$ inputs
   to even $O(e^{-|x|})$ solutions of $a'' - a + 3 s a = R$.
-/

public section

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped FourierTransform NNReal ENNReal Real

namespace WaterWave

/-! ### Explicit Normalized KdV Profile $s(x) = \mathrm{sech}^2(x/2)$ -/

section KdVProfile

/-- Normalized KdV solitary profile $s(x) = (2 / (e^{x/2} + e^{-x/2}))^2 = \mathrm{sech}^2(x/2)$.
-/
noncomputable def kdvSechSq (x : ℝ) : ℝ :=
  (2 / (Real.exp (x / 2) + Real.exp (-x / 2))) ^ 2

/-- Half-argument hyperbolic tangent $t(x) = (e^{x/2} - e^{-x/2}) / (e^{x/2} + e^{-x/2})$. -/
noncomputable def kdvTanh (x : ℝ) : ℝ :=
  (Real.exp (x / 2) - Real.exp (-x / 2)) / (Real.exp (x / 2) + Real.exp (-x / 2))

lemma kdvSechSq_def (x : ℝ) :
    kdvSechSq x = (2 / (Real.exp (x / 2) + Real.exp (-x / 2))) ^ 2 := by
  unfold kdvSechSq; rfl

lemma kdvTanh_def (x : ℝ) :
    kdvTanh x =
      (Real.exp (x / 2) - Real.exp (-x / 2)) / (Real.exp (x / 2) + Real.exp (-x / 2)) := by
  unfold kdvTanh; rfl

lemma kdvSechSq_pos (x : ℝ) : 0 < kdvSechSq x := by
  rw [kdvSechSq_def]
  have hden : 0 < Real.exp (x / 2) + Real.exp (-x / 2) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  positivity

lemma kdvSechSq_nonneg (x : ℝ) : 0 ≤ kdvSechSq x := (kdvSechSq_pos x).le

lemma kdvSechSq_le_one (x : ℝ) : kdvSechSq x ≤ 1 := by
  rw [kdvSechSq_def]
  have hden : 2 ≤ Real.exp (x / 2) + Real.exp (-x / 2) := by
    have hmul : Real.exp (x / 2) * Real.exp (-x / 2) = 1 := by
      rw [← Real.exp_add, show x / 2 + -x / 2 = 0 by ring, Real.exp_zero]
    have hsq : 0 ≤ (Real.exp (x / 2) - Real.exp (-x / 2)) ^ 2 := sq_nonneg _
    have h2 : 4 ≤ (Real.exp (x / 2) + Real.exp (-x / 2)) ^ 2 := by nlinarith
    have hpos : 0 < Real.exp (x / 2) + Real.exp (-x / 2) :=
      add_pos (Real.exp_pos _) (Real.exp_pos _)
    nlinarith
  have hdiv : 2 / (Real.exp (x / 2) + Real.exp (-x / 2)) ≤ 1 :=
    (div_le_one (by linarith)).mpr hden
  have hnn : 0 ≤ 2 / (Real.exp (x / 2) + Real.exp (-x / 2)) := by positivity
  nlinarith

@[simp]
lemma kdvSechSq_neg (x : ℝ) : kdvSechSq (-x) = kdvSechSq x := by
  simp only [kdvSechSq_def, neg_div, neg_neg, add_comm]

@[simp]
lemma kdvTanh_neg (x : ℝ) : kdvTanh (-x) = -kdvTanh x := by
  simp only [kdvTanh_def, neg_div, neg_neg]
  have hden : Real.exp (x / 2) + Real.exp (-(x / 2)) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have hden' : Real.exp (-(x / 2)) + Real.exp (x / 2) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  field_simp [hden, hden']
  ring

lemma kdvTanh_sq (x : ℝ) : kdvTanh x ^ 2 = 1 - kdvSechSq x := by
  simp only [kdvTanh_def, kdvSechSq_def, neg_div]
  have hden : Real.exp (x / 2) + Real.exp (-(x / 2)) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have hmul : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [hden]
  nlinarith

lemma abs_kdvTanh_le_one (x : ℝ) : |kdvTanh x| ≤ 1 := by
  have hsq : |kdvTanh x| ^ 2 ≤ 1 := by
    rw [sq_abs, kdvTanh_sq]; linarith [kdvSechSq_nonneg x]
  nlinarith [abs_nonneg (kdvTanh x)]

lemma kdvSechSq_le_four_exp (x : ℝ) : kdvSechSq x ≤ 4 * Real.exp (-|x|) := by
  rw [kdvSechSq_def]
  have hden : Real.exp (|x| / 2) ≤ Real.exp (x / 2) + Real.exp (-x / 2) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x / 2)]
    · rw [abs_of_nonpos hx]; linarith [Real.exp_pos (x / 2)]
  have hpos : 0 < Real.exp (|x| / 2) := Real.exp_pos _
  have hdiv : 2 / (Real.exp (x / 2) + Real.exp (-x / 2)) ≤ 2 / Real.exp (|x| / 2) :=
    div_le_div_of_nonneg_left zero_le_two hpos hden
  have hnn : 0 ≤ 2 / (Real.exp (x / 2) + Real.exp (-x / 2)) := by positivity
  calc (2 / (Real.exp (x / 2) + Real.exp (-x / 2))) ^ 2
      ≤ (2 / Real.exp (|x| / 2)) ^ 2 := sq_le_sq' (by linarith) hdiv
    _ = 4 / Real.exp (|x| / 2) ^ 2 := by ring
    _ = 4 / Real.exp |x| := by
        congr 1; rw [sq, ← Real.exp_add]; congr 1; ring
    _ = 4 * Real.exp (-|x|) := by rw [Real.exp_neg, div_eq_mul_inv]

lemma exp_le_kdvSechSq (x : ℝ) : Real.exp (-|x|) ≤ kdvSechSq x := by
  rw [kdvSechSq_def]
  have hden : Real.exp (x / 2) + Real.exp (-x / 2) ≤ 2 * Real.exp (|x| / 2) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      have : Real.exp (-x / 2) ≤ Real.exp (x / 2) := Real.exp_le_exp.mpr (by linarith)
      linarith
    · rw [abs_of_nonpos hx]
      have : Real.exp (x / 2) ≤ Real.exp (-x / 2) := Real.exp_le_exp.mpr (by linarith)
      linarith
  have hpos : 0 < Real.exp (x / 2) + Real.exp (-x / 2) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hdiv : 2 / (2 * Real.exp (|x| / 2)) ≤ 2 / (Real.exp (x / 2) + Real.exp (-x / 2)) :=
    div_le_div_of_nonneg_left zero_le_two hpos hden
  have hsimp : 2 / (2 * Real.exp (|x| / 2)) = Real.exp (-|x| / 2) := by
    rw [neg_div, Real.exp_neg]
    have hne : Real.exp (|x| / 2) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hne]
  rw [hsimp] at hdiv
  calc Real.exp (-|x|) = Real.exp (-|x| / 2) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
    _ ≤ (2 / (Real.exp (x / 2) + Real.exp (-x / 2))) ^ 2 :=
        sq_le_sq' (by linarith [Real.exp_pos (-|x| / 2)]) hdiv

lemma kdvTanh_ge_quarter_min {x : ℝ} (hx : 0 ≤ x) :
    min x 1 / 4 ≤ kdvTanh x := by
  rw [kdvTanh_def]
  have h1 : 1 + x ≤ Real.exp x := Real.add_one_le_exp x |> fun h ↦ by linarith
  have hpos1x : 0 < 1 + x := by linarith
  have hexp_inv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos1x h1
  have hnum : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [hpos1x.ne']; ring
    linarith
  have hmin : min x 1 / 2 ≤ x / (1 + x) := by
    rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_left hx1]
      exact div_le_div_of_nonneg_left hx hpos1x (by linarith)
    · rw [min_eq_right hx1, div_le_div_iff₀ zero_lt_two hpos1x]
      linarith
  have hrew : (Real.exp (x / 2) - Real.exp (-x / 2)) / (Real.exp (x / 2) + Real.exp (-x / 2)) =
      (1 - Real.exp (-x)) / (1 + Real.exp (-x)) := by
    have hmul : Real.exp (x / 2) * Real.exp (-x) = Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hd1 : Real.exp (x / 2) + Real.exp (-(x / 2)) ≠ 0 :=
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
    have hd2 : 1 + Real.exp (-x) ≠ 0 := (add_pos zero_lt_one (Real.exp_pos _)).ne'
    rw [neg_div]
    field_simp [hd1, hd2]
    nlinarith [hmul]
  rw [hrew]
  have hden_le : 1 + Real.exp (-x) ≤ 2 := by
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hden_pos : 0 < 1 + Real.exp (-x) := add_pos zero_lt_one (Real.exp_pos _)
  calc min x 1 / 4 = (min x 1 / 2) / 2 := by ring
    _ ≤ (1 - Real.exp (-x)) / 2 := div_le_div_of_nonneg_right (hmin.trans hnum) zero_le_two
    _ ≤ (1 - Real.exp (-x)) / (1 + Real.exp (-x)) :=
        div_le_div_of_nonneg_left (by linarith [Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0)])
          hden_pos hden_le

lemma kdvSechSq_mul_kdvTanh_ge {x : ℝ} (hx : 0 ≤ x) :
    min x 1 / 4 * Real.exp (-x) ≤ kdvSechSq x * kdvTanh x := by
  have hs : Real.exp (-x) ≤ kdvSechSq x := by
    simpa only [abs_of_nonneg hx] using exp_le_kdvSechSq x
  have ht : min x 1 / 4 ≤ kdvTanh x := kdvTanh_ge_quarter_min hx
  have hmin_nn : 0 ≤ min x 1 / 4 := div_nonneg (le_min hx zero_le_one) (by norm_num)
  calc min x 1 / 4 * Real.exp (-x)
      = Real.exp (-x) * (min x 1 / 4) := mul_comm _ _
    _ ≤ kdvSechSq x * kdvTanh x :=
        mul_le_mul hs ht hmin_nn (kdvSechSq_nonneg x)

lemma hasDerivAt_kdvTanh (x : ℝ) :
    HasDerivAt kdvTanh (kdvSechSq x / 2) x := by
  have hden_pos : 0 < Real.exp (x / 2) + Real.exp (-x / 2) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have h1 : HasDerivAt (fun t ↦ Real.exp (t / 2)) (Real.exp (x / 2) / 2) x := by
    simpa [div_eq_mul_inv, mul_comm] using ((hasDerivAt_id x).div_const 2).exp
  have h2 : HasDerivAt (fun t ↦ Real.exp (-t / 2)) (-Real.exp (-x / 2) / 2) x := by
    have h0 : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2) x := (hasDerivAt_neg x).div_const 2
    refine h0.exp.congr_deriv ?_; ring
  have hnum : HasDerivAt (fun t ↦ Real.exp (t / 2) - Real.exp (-t / 2))
      (Real.exp (x / 2) / 2 - -Real.exp (-x / 2) / 2) x := h1.sub h2
  have hden : HasDerivAt (fun t ↦ Real.exp (t / 2) + Real.exp (-t / 2))
      (Real.exp (x / 2) / 2 + -Real.exp (-x / 2) / 2) x := h1.add h2
  refine (hnum.div hden hden_pos.ne').congr_deriv ?_
  have hmul : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [kdvSechSq_def, neg_div]
  have hden_ne : Real.exp (x / 2) + Real.exp (-(x / 2)) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  field_simp [hden_ne]
  nlinarith [hmul]

lemma hasDerivAt_kdvSechSq (x : ℝ) :
    HasDerivAt kdvSechSq (-(kdvSechSq x * kdvTanh x)) x := by
  have hden_pos : 0 < Real.exp (x / 2) + Real.exp (-x / 2) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have h1 : HasDerivAt (fun t ↦ Real.exp (t / 2)) (Real.exp (x / 2) / 2) x := by
    simpa [div_eq_mul_inv, mul_comm] using ((hasDerivAt_id x).div_const 2).exp
  have h2 : HasDerivAt (fun t ↦ Real.exp (-t / 2)) (-Real.exp (-x / 2) / 2) x := by
    have h0 : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2) x := (hasDerivAt_neg x).div_const 2
    refine h0.exp.congr_deriv ?_; ring
  have hden : HasDerivAt (fun t ↦ Real.exp (t / 2) + Real.exp (-t / 2))
      (Real.exp (x / 2) / 2 + -Real.exp (-x / 2) / 2) x := h1.add h2
  have hdiv : HasDerivAt (fun t ↦ 2 / (Real.exp (t / 2) + Real.exp (-t / 2)))
      ((0 * (Real.exp (x / 2) + Real.exp (-x / 2)) -
        2 * (Real.exp (x / 2) / 2 + -Real.exp (-x / 2) / 2)) /
        (Real.exp (x / 2) + Real.exp (-x / 2)) ^ 2) x :=
    (hasDerivAt_const x (2 : ℝ)).div hden hden_pos.ne'
  refine (hdiv.pow 2).congr_deriv ?_
  rw [kdvSechSq_def, kdvTanh_def]
  set a := Real.exp (x / 2)
  set b := Real.exp (-x / 2)
  have h1' : (0 * (a + b) - 2 * (a / 2 + -b / 2)) / (a + b) ^ 2 = -(a - b) / (a + b) ^ 2 := by
    ring
  change (2 : ℝ) * (2 / (a + b)) ^ 1 *
      ((0 * (a + b) - 2 * (a / 2 + -b / 2)) / (a + b) ^ 2) =
      -((2 / (a + b)) ^ 2 * ((a - b) / (a + b)))
  rw [h1']
  have hne : a + b ≠ 0 := hden_pos.ne'
  field_simp [hne]

lemma hasDerivAt_kdvSechSq_deriv (x : ℝ) :
    HasDerivAt (fun t ↦ -(kdvSechSq t * kdvTanh t))
      (kdvSechSq x - (3 / 2) * kdvSechSq x ^ 2) x := by
  have hd := ((hasDerivAt_kdvSechSq x).mul (hasDerivAt_kdvTanh x)).neg
  refine hd.congr_deriv ?_
  nlinarith [kdvTanh_sq x]

/-- Weighted Fourier representation of $x \mapsto e^{\sigma x} \mathrm{sech}^2(x/2)$ in
$W_m(\mathbb{C})$ for every $|\sigma| < 1$. -/
noncomputable def kdvSechSqW {σ : ℝ} (hσ : |σ| < 1) (m : ℕ) : WeightedFourier ℂ m :=
  have hhalf : |σ / 2| < (1 / 2 : ℝ) := by
    rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; linarith
  (4 : ℂ) • wfMul (weightedSechW hhalf m) (weightedSechW hhalf m)

theorem wfInv_kdvSechSqW {σ : ℝ} (hσ : |σ| < 1) (m : ℕ) (x : ℝ) :
    wfInv (kdvSechSqW hσ m) x = ((Real.exp (σ * x) * kdvSechSq x : ℝ) : ℂ) := by
  unfold kdvSechSqW
  rw [wfInv_smul, wfInv_wfMul, wfInv_weightedSechW]
  simp only [weightedSech_def, weightedSechR_def, kdvSechSq_def, smul_eq_mul]
  have hreal : (4 : ℝ) *
      (Real.exp (σ / 2 * x) / (Real.exp (1 / 2 * x) + Real.exp (-(1 / 2) * x)) *
        (Real.exp (σ / 2 * x) / (Real.exp (1 / 2 * x) + Real.exp (-(1 / 2) * x)))) =
      Real.exp (σ * x) * (2 / (Real.exp (x / 2) + Real.exp (-x / 2))) ^ 2 := by
    have h1 : Real.exp (σ / 2 * x) * Real.exp (σ / 2 * x) = Real.exp (σ * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : (1 / 2 : ℝ) * x = x / 2 := by ring
    have h3 : -(1 / 2 : ℝ) * x = -x / 2 := by ring
    rw [h2, h3]
    set a := Real.exp (σ / 2 * x)
    set b := Real.exp (x / 2) + Real.exp (-x / 2)
    have hb : b ≠ 0 := (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
    field_simp [hb]
    linear_combination 4 * h1
  exact_mod_cast hreal

theorem wfConjReflect_kdvSechSqW {σ : ℝ} (hσ : |σ| < 1) (m : ℕ) :
    wfConjReflect complexConjSLM norm_complexConjSLM (kdvSechSqW hσ m) = kdvSechSqW hσ m := by
  unfold kdvSechSqW
  rw [wfConjReflect_smul, wfConjReflect_wfMul complexConjSLM norm_complexConjSLM
    (fun a b ↦ by simp only [complexConjSLM_apply, map_mul]), wfConjReflect_weightedSechW]
  simp only [map_ofNat]

theorem wfReflect_kdvSechSqW_zero (m : ℕ) :
    wfReflect (kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) m) =
      kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) m := by
  unfold kdvSechSqW
  rw [map_smul, wfReflect_wfMul]
  have hz : (0 : ℝ) / 2 = 0 := zero_div 2
  congr 1
  have h := wfReflect_weightedSechW_zero (β := 1 / 2) (by norm_num) m
  simpa only [hz] using congrArg (fun f ↦ wfMul f f) h

end KdVProfile

/-! ### Exact Fundamental Solutions and Physical-Space Linearized KdV Green's Operator -/

section KdVGreenPhysical

/-- Odd decaying fundamental solution $u_1(x) = s(x) t(x)$ of $u'' - u + 3 s u = 0$. -/
noncomputable def kdvU1 (x : ℝ) : ℝ :=
  kdvSechSq x * kdvTanh x

/-- First derivative $u_1'(x) = -s(x) + \frac{3}{2} s(x)^2$. -/
noncomputable def kdvU1' (x : ℝ) : ℝ :=
  -kdvSechSq x + (3 / 2) * kdvSechSq x ^ 2

/-- Even growing fundamental solution
$u_2(x) = \frac{1}{8}(e^x + e^{-x} + 12 - 30 s(x) + 15 x s(x) t(x))$ of $u'' - u + 3 s u = 0$,
normalized so that $u_1 u_2' - u_1' u_2 = 1$. -/
noncomputable def kdvU2 (x : ℝ) : ℝ :=
  (Real.exp x + Real.exp (-x) + 12 - 30 * kdvSechSq x +
    15 * x * kdvSechSq x * kdvTanh x) / 8

/-- First derivative $u_2'(x)$. -/
noncomputable def kdvU2' (x : ℝ) : ℝ :=
  (Real.exp x - Real.exp (-x) + 45 * kdvSechSq x * kdvTanh x -
    15 * x * kdvSechSq x + (45 / 2) * x * kdvSechSq x ^ 2) / 8

@[simp]
lemma kdvU1_neg (x : ℝ) : kdvU1 (-x) = -kdvU1 x := by
  simp only [kdvU1, kdvSechSq_neg, kdvTanh_neg]; ring

@[simp]
lemma kdvU2_neg (x : ℝ) : kdvU2 (-x) = kdvU2 x := by
  simp only [kdvU2, neg_neg, kdvSechSq_neg, kdvTanh_neg]; ring

lemma hasDerivAt_kdvU1 (x : ℝ) : HasDerivAt kdvU1 (kdvU1' x) x := by
  have hd : HasDerivAt (fun t ↦ -(-(kdvSechSq t * kdvTanh t)))
      (-(kdvSechSq x - (3 / 2) * kdvSechSq x ^ 2)) x :=
    (hasDerivAt_kdvSechSq_deriv x).neg
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [kdvU1])).congr_deriv ?_
  simp only [kdvU1']; ring

lemma hasDerivAt_kdvU1' (x : ℝ) :
    HasDerivAt kdvU1' ((1 - 3 * kdvSechSq x) * kdvU1 x) x := by
  have h1 := (hasDerivAt_kdvSechSq x).neg
  have h2 := ((hasDerivAt_kdvSechSq x).pow 2).const_mul (3 / 2 : ℝ)
  refine (h1.add h2).congr_deriv ?_
  simp only [kdvU1]; ring

lemma hasDerivAt_kdvU2 (x : ℝ) : HasDerivAt kdvU2 (kdvU2' x) x := by
  have h1 : HasDerivAt (fun t ↦ Real.exp t) (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have h3 : HasDerivAt (fun _ : ℝ ↦ (12 : ℝ)) 0 x := hasDerivAt_const x 12
  have h4 := (hasDerivAt_kdvSechSq x).const_mul (30 : ℝ)
  have h5 : HasDerivAt (fun t ↦ 15 * t * (kdvSechSq t * kdvTanh t))
      (15 * (kdvSechSq x * kdvTanh x) + 15 * x * kdvU1' x) x := by
    have ht : HasDerivAt (fun t ↦ 15 * t) 15 x := by
      simpa using (hasDerivAt_id x).const_mul (15 : ℝ)
    exact ht.mul (hasDerivAt_kdvU1 x)
  have hall := ((((h1.add h2).add h3).sub h4).add h5).div_const 8
  refine (hall.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    simp only [kdvU2, Pi.add_apply, Pi.sub_apply]; ring)).congr_deriv ?_
  simp only [kdvU2', kdvU1']; ring

private lemma kdvSechSq_mul_exp_add (x : ℝ) :
    kdvSechSq x * (Real.exp x + Real.exp (-x)) = 4 - 2 * kdvSechSq x := by
  rw [kdvSechSq_def]
  have hp : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hq : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hpq : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hden : Real.exp (x / 2) + Real.exp (-(x / 2)) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  rw [neg_div, ← hp, ← hq]
  field_simp [hden]
  nlinarith [hpq]

private lemma kdvSechSq_mul_kdvTanh_mul_exp_sub (x : ℝ) :
    kdvSechSq x * kdvTanh x * (Real.exp x - Real.exp (-x)) = 4 * (1 - kdvSechSq x) := by
  rw [kdvSechSq_def, kdvTanh_def]
  have hp : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hq : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hpq : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hden : Real.exp (x / 2) + Real.exp (-(x / 2)) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  rw [neg_div, ← hp, ← hq]
  field_simp [hden]
  linear_combination -16 * (Real.exp (x / 2) + Real.exp (-(x / 2))) * hpq

lemma hasDerivAt_kdvU2' (x : ℝ) :
    HasDerivAt kdvU2' ((1 - 3 * kdvSechSq x) * kdvU2 x) x := by
  have h1 : HasDerivAt (fun t ↦ Real.exp t) (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have h3 := (hasDerivAt_kdvU1 x).const_mul (45 : ℝ)
  have h4 : HasDerivAt (fun t ↦ 15 * t * kdvSechSq t)
      (15 * kdvSechSq x + 15 * x * (-(kdvSechSq x * kdvTanh x))) x := by
    have ht : HasDerivAt (fun t ↦ 15 * t) 15 x := by
      simpa using (hasDerivAt_id x).const_mul (15 : ℝ)
    exact ht.mul (hasDerivAt_kdvSechSq x)
  have h5 : HasDerivAt (fun t ↦ (45 / 2 : ℝ) * t * kdvSechSq t ^ 2)
      ((45 / 2 : ℝ) * kdvSechSq x ^ 2 +
        (45 / 2 : ℝ) * x * (2 * kdvSechSq x ^ 1 * (-(kdvSechSq x * kdvTanh x)))) x := by
    have ht : HasDerivAt (fun t ↦ (45 / 2 : ℝ) * t) (45 / 2) x := by
      simpa using (hasDerivAt_id x).const_mul (45 / 2 : ℝ)
    exact ht.mul ((hasDerivAt_kdvSechSq x).pow 2)
  have hall := ((((h1.sub h2).add h3).sub h4).add h5).div_const 8
  refine (hall.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    simp only [kdvU2', kdvU1, Pi.add_apply, Pi.sub_apply]; ring)).congr_deriv ?_
  simp only [kdvU2, kdvU1']
  linear_combination (3 / 8) * kdvSechSq_mul_exp_add x

lemma kdv_wronskian (x : ℝ) : kdvU1 x * kdvU2' x - kdvU1' x * kdvU2 x = 1 := by
  simp only [kdvU1, kdvU1', kdvU2, kdvU2']
  have h1 := kdvSechSq_mul_exp_add x
  have h2 := kdvSechSq_mul_kdvTanh_mul_exp_sub x
  have h3 := kdvTanh_sq x
  linear_combination
    (1 / 8) * h2 +
    (1 / 8 - (3 / 16) * kdvSechSq x) * h1 +
    ((45 / 8) * kdvSechSq x ^ 2) * h3

lemma abs_kdvU1_le {x : ℝ} (hx : 0 ≤ x) : |kdvU1 x| ≤ 4 * Real.exp (-x) := by
  rw [kdvU1, abs_mul, abs_of_nonneg (kdvSechSq_nonneg x)]
  have hs : kdvSechSq x ≤ 4 * Real.exp (-x) := by
    simpa only [abs_of_nonneg hx] using kdvSechSq_le_four_exp x
  calc kdvSechSq x * |kdvTanh x| ≤ kdvSechSq x * 1 :=
        mul_le_mul_of_nonneg_left (abs_kdvTanh_le_one x) (kdvSechSq_nonneg x)
    _ ≤ 4 * Real.exp (-x) := by linarith

lemma abs_kdvU1'_le {x : ℝ} (hx : 0 ≤ x) : |kdvU1' x| ≤ 10 * Real.exp (-x) := by
  rw [kdvU1']
  have hs : kdvSechSq x ≤ 4 * Real.exp (-x) := by
    simpa only [abs_of_nonneg hx] using kdvSechSq_le_four_exp x
  have hs1 : kdvSechSq x ≤ 1 := kdvSechSq_le_one x
  have hsnn : 0 ≤ kdvSechSq x := kdvSechSq_nonneg x
  calc |-kdvSechSq x + 3 / 2 * kdvSechSq x ^ 2|
      ≤ |-kdvSechSq x| + |3 / 2 * kdvSechSq x ^ 2| := abs_add_le _ _
    _ = kdvSechSq x + 3 / 2 * kdvSechSq x ^ 2 := by
        rw [abs_neg, abs_of_nonneg hsnn, abs_of_nonneg (by positivity)]
    _ ≤ kdvSechSq x + 3 / 2 * kdvSechSq x := by nlinarith
    _ ≤ 10 * Real.exp (-x) := by linarith

lemma abs_kdvU2_le {x : ℝ} (hx : 0 ≤ x) : |kdvU2 x| ≤ 13 * Real.exp x := by
  rw [kdvU2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 : x * Real.exp (-x) ≤ 1 := by
    have hle : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    calc x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have hs : kdvSechSq x ≤ 4 * Real.exp (-x) := by
    simpa only [abs_of_nonneg hx] using kdvSechSq_le_four_exp x
  have hsnn : 0 ≤ kdvSechSq x := kdvSechSq_nonneg x
  have hxs : |15 * x * kdvSechSq x * kdvTanh x| ≤ 60 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15),
      abs_of_nonneg hx, abs_of_nonneg hsnn]
    have h4 : 15 * x * kdvSechSq x ≤ 60 := by nlinarith
    calc 15 * x * kdvSechSq x * |kdvTanh x| ≤ 15 * x * kdvSechSq x * 1 :=
          mul_le_mul_of_nonneg_left (abs_kdvTanh_le_one x) (by positivity)
      _ ≤ 60 := by linarith
  have hs_abs : |30 * kdvSechSq x| ≤ 30 := by
    rw [abs_of_nonneg (by positivity)]; linarith [kdvSechSq_le_one x]
  have hsum : |Real.exp x + Real.exp (-x) + 12 - 30 * kdvSechSq x +
      15 * x * kdvSechSq x * kdvTanh x| ≤ 104 * Real.exp x := by
    have htri := abs_add_le
      (Real.exp x + Real.exp (-x) + 12 - 30 * kdvSechSq x)
      (15 * x * kdvSechSq x * kdvTanh x)
    have htri2 := abs_sub (Real.exp x + Real.exp (-x) + 12) (30 * kdvSechSq x)
    have hpos1 : 0 ≤ Real.exp x + Real.exp (-x) + 12 := by
      linarith [Real.exp_pos x, Real.exp_pos (-x)]
    rw [abs_of_nonneg hpos1] at htri2
    linarith
  linarith

lemma abs_kdvU2'_le {x : ℝ} (hx : 0 ≤ x) : |kdvU2' x| ≤ 25 * Real.exp x := by
  rw [kdvU2', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 : x * Real.exp (-x) ≤ 1 := by
    have hle : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    calc x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have hs : kdvSechSq x ≤ 4 * Real.exp (-x) := by
    simpa only [abs_of_nonneg hx] using kdvSechSq_le_four_exp x
  have hsnn : 0 ≤ kdvSechSq x := kdvSechSq_nonneg x
  have hs1 : kdvSechSq x ≤ 1 := kdvSechSq_le_one x
  have ha : |Real.exp x - Real.exp (-x)| ≤ Real.exp x := by
    rw [abs_of_nonneg (by linarith)]; linarith [Real.exp_pos (-x)]
  have hb : |45 * kdvSechSq x * kdvTanh x| ≤ 45 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc 45 * kdvSechSq x * |kdvTanh x| ≤ 45 * kdvSechSq x * 1 :=
          mul_le_mul_of_nonneg_left (abs_kdvTanh_le_one x) (by positivity)
      _ ≤ 45 := by linarith
  have hc : |15 * x * kdvSechSq x| ≤ 60 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have hd : |45 / 2 * x * kdvSechSq x ^ 2| ≤ 90 := by
    rw [abs_of_nonneg (by positivity)]
    have hsq : kdvSechSq x ^ 2 ≤ kdvSechSq x := by nlinarith
    have hxsq : x * kdvSechSq x ^ 2 ≤ x * kdvSechSq x := mul_le_mul_of_nonneg_left hsq hx
    nlinarith
  have htri : |Real.exp x - Real.exp (-x) + 45 * kdvSechSq x * kdvTanh x -
      15 * x * kdvSechSq x + 45 / 2 * x * kdvSechSq x ^ 2| ≤
      |Real.exp x - Real.exp (-x)| + |45 * kdvSechSq x * kdvTanh x| +
      |15 * x * kdvSechSq x| + |45 / 2 * x * kdvSechSq x ^ 2| := by
    have h1' := abs_add_le
      (Real.exp x - Real.exp (-x) + 45 * kdvSechSq x * kdvTanh x - 15 * x * kdvSechSq x)
      (45 / 2 * x * kdvSechSq x ^ 2)
    have h2' := abs_sub
      (Real.exp x - Real.exp (-x) + 45 * kdvSechSq x * kdvTanh x)
      (15 * x * kdvSechSq x)
    have h3' := abs_add_le (Real.exp x - Real.exp (-x)) (45 * kdvSechSq x * kdvTanh x)
    linarith
  linarith

/-- Physical-space Green's operator for the normalized linearized KdV ODE $a'' - a + 3 s a = R$.
For even $R$ decaying like $e^{-(3/2)|x|}$, this produces the unique even $O(e^{-|x|})$ solution.
-/
noncomputable def kdvGreenPhys (R : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((kdvU2 x : ℂ) * ((∫ y in Ici (0 : ℝ), (kdvU1 y : ℂ) * R y) -
      ∫ y in (0 : ℝ)..x, (kdvU1 y : ℂ) * R y) +
    (kdvU1 x : ℂ) * (∫ y in (0 : ℝ)..x, (kdvU2 y : ℂ) * R y))

/-- Exact first derivative of `kdvGreenPhys R`. -/
noncomputable def kdvGreenPhysDeriv (R : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((kdvU2' x : ℂ) * ((∫ y in Ici (0 : ℝ), (kdvU1 y : ℂ) * R y) -
      ∫ y in (0 : ℝ)..x, (kdvU1 y : ℂ) * R y) +
    (kdvU1' x : ℂ) * (∫ y in (0 : ℝ)..x, (kdvU2 y : ℂ) * R y))

lemma kdvGreenPhys_neg {R : ℝ → ℂ} (hR_even : ∀ x, R (-x) = R x) (x : ℝ) :
    kdvGreenPhys R (-x) = kdvGreenPhys R x := by
  unfold kdvGreenPhys
  have hi1 : (∫ y in (0 : ℝ)..(-x), (kdvU1 y : ℂ) * R y) =
      ∫ y in (0 : ℝ)..x, (kdvU1 y : ℂ) * R y := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
      (f := fun y ↦ (kdvU1 y : ℂ) * R y)
    rw [neg_zero] at hcomp
    calc (∫ y in (0 : ℝ)..(-x), (kdvU1 y : ℂ) * R y)
        = -(∫ y in (-x)..(0 : ℝ), (kdvU1 y : ℂ) * R y) := intervalIntegral.integral_symm _ _
      _ = -(∫ y in (0 : ℝ)..x, (kdvU1 (-y) : ℂ) * R (-y)) := by rw [hcomp]
      _ = ∫ y in (0 : ℝ)..x, -((kdvU1 (-y) : ℂ) * R (-y)) := by
            rw [intervalIntegral.integral_neg]
      _ = ∫ y in (0 : ℝ)..x, (kdvU1 y : ℂ) * R y :=
            intervalIntegral.integral_congr fun y _ ↦ by
              rw [kdvU1_neg, hR_even]; push_cast; ring
  have hi2 : (∫ y in (0 : ℝ)..(-x), (kdvU2 y : ℂ) * R y) =
      -(∫ y in (0 : ℝ)..x, (kdvU2 y : ℂ) * R y) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
      (f := fun y ↦ (kdvU2 y : ℂ) * R y)
    rw [neg_zero] at hcomp
    calc (∫ y in (0 : ℝ)..(-x), (kdvU2 y : ℂ) * R y)
        = -(∫ y in (-x)..(0 : ℝ), (kdvU2 y : ℂ) * R y) := intervalIntegral.integral_symm _ _
      _ = -(∫ y in (0 : ℝ)..x, (kdvU2 (-y) : ℂ) * R (-y)) := by rw [hcomp]
      _ = -(∫ y in (0 : ℝ)..x, (kdvU2 y : ℂ) * R y) := by
            congr 1; exact intervalIntegral.integral_congr fun y _ ↦ by rw [kdvU2_neg, hR_even]
  rw [kdvU2_neg, kdvU1_neg, hi1, hi2]
  push_cast; ring

lemma kdvGreenPhysDeriv_neg {R : ℝ → ℂ} (hR_even : ∀ x, R (-x) = R x) (x : ℝ) :
    kdvGreenPhysDeriv R (-x) = -kdvGreenPhysDeriv R x := by
  unfold kdvGreenPhysDeriv
  have h1' : kdvU1' (-x) = kdvU1' x := by simp only [kdvU1', kdvSechSq_neg]
  have h2' : kdvU2' (-x) = -kdvU2' x := by
    simp only [kdvU2', neg_neg, kdvSechSq_neg, kdvTanh_neg]; ring
  have hi1 : (∫ y in (0 : ℝ)..(-x), (kdvU1 y : ℂ) * R y) =
      ∫ y in (0 : ℝ)..x, (kdvU1 y : ℂ) * R y := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
      (f := fun y ↦ (kdvU1 y : ℂ) * R y)
    rw [neg_zero] at hcomp
    calc (∫ y in (0 : ℝ)..(-x), (kdvU1 y : ℂ) * R y)
        = -(∫ y in (-x)..(0 : ℝ), (kdvU1 y : ℂ) * R y) := intervalIntegral.integral_symm _ _
      _ = -(∫ y in (0 : ℝ)..x, (kdvU1 (-y) : ℂ) * R (-y)) := by rw [hcomp]
      _ = ∫ y in (0 : ℝ)..x, -((kdvU1 (-y) : ℂ) * R (-y)) := by
            rw [intervalIntegral.integral_neg]
      _ = ∫ y in (0 : ℝ)..x, (kdvU1 y : ℂ) * R y :=
            intervalIntegral.integral_congr fun y _ ↦ by
              rw [kdvU1_neg, hR_even]; push_cast; ring
  have hi2 : (∫ y in (0 : ℝ)..(-x), (kdvU2 y : ℂ) * R y) =
      -(∫ y in (0 : ℝ)..x, (kdvU2 y : ℂ) * R y) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
      (f := fun y ↦ (kdvU2 y : ℂ) * R y)
    rw [neg_zero] at hcomp
    calc (∫ y in (0 : ℝ)..(-x), (kdvU2 y : ℂ) * R y)
        = -(∫ y in (-x)..(0 : ℝ), (kdvU2 y : ℂ) * R y) := intervalIntegral.integral_symm _ _
      _ = -(∫ y in (0 : ℝ)..x, (kdvU2 (-y) : ℂ) * R (-y)) := by rw [hcomp]
      _ = -(∫ y in (0 : ℝ)..x, (kdvU2 y : ℂ) * R y) := by
            congr 1; exact intervalIntegral.integral_congr fun y _ ↦ by rw [kdvU2_neg, hR_even]
  rw [h2', h1', hi1, hi2]
  push_cast; ring

lemma hasDerivAt_kdvGreenPhys {R : ℝ → ℂ} (hR_cont : Continuous R) (x : ℝ) :
    HasDerivAt (kdvGreenPhys R) (kdvGreenPhysDeriv R x) x := by
  have hu1_c : Continuous fun y ↦ (kdvU1 y : ℂ) * R y :=
    (Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_kdvU1 t).continuousAt)).mul hR_cont
  have hu2_c : Continuous fun y ↦ (kdvU2 y : ℂ) * R y :=
    (Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_kdvU2 t).continuousAt)).mul hR_cont
  have hd_i1 : HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..t, (kdvU1 y : ℂ) * R y)
      ((kdvU1 x : ℂ) * R x) x :=
    intervalIntegral.integral_hasDerivAt_right (hu1_c.intervalIntegrable 0 x)
      (hu1_c.stronglyMeasurableAtFilter volume (𝓝 x)) hu1_c.continuousAt
  have hd_i2 : HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..t, (kdvU2 y : ℂ) * R y)
      ((kdvU2 x : ℂ) * R x) x :=
    intervalIntegral.integral_hasDerivAt_right (hu2_c.intervalIntegrable 0 x)
      (hu2_c.stronglyMeasurableAtFilter volume (𝓝 x)) hu2_c.continuousAt
  have hd1 := ((hasDerivAt_kdvU2 x).ofReal_comp).mul
    (hd_i1.const_sub (∫ y in Ici (0 : ℝ), (kdvU1 y : ℂ) * R y))
  have hd2 := ((hasDerivAt_kdvU1 x).ofReal_comp).mul hd_i2
  refine (hd1.add hd2).neg.congr_deriv ?_
  simp only [kdvGreenPhysDeriv]; ring

lemma hasDerivAt_kdvGreenPhysDeriv {R : ℝ → ℂ} (hR_cont : Continuous R) (x : ℝ) :
    HasDerivAt (kdvGreenPhysDeriv R)
      (((1 - 3 * kdvSechSq x : ℝ) : ℂ) * kdvGreenPhys R x + R x) x := by
  have hu1_c : Continuous fun y ↦ (kdvU1 y : ℂ) * R y :=
    (Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_kdvU1 t).continuousAt)).mul hR_cont
  have hu2_c : Continuous fun y ↦ (kdvU2 y : ℂ) * R y :=
    (Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_kdvU2 t).continuousAt)).mul hR_cont
  have hd_i1 : HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..t, (kdvU1 y : ℂ) * R y)
      ((kdvU1 x : ℂ) * R x) x :=
    intervalIntegral.integral_hasDerivAt_right (hu1_c.intervalIntegrable 0 x)
      (hu1_c.stronglyMeasurableAtFilter volume (𝓝 x)) hu1_c.continuousAt
  have hd_i2 : HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..t, (kdvU2 y : ℂ) * R y)
      ((kdvU2 x : ℂ) * R x) x :=
    intervalIntegral.integral_hasDerivAt_right (hu2_c.intervalIntegrable 0 x)
      (hu2_c.stronglyMeasurableAtFilter volume (𝓝 x)) hu2_c.continuousAt
  have hd1 := ((hasDerivAt_kdvU2' x).ofReal_comp).mul
    (hd_i1.const_sub (∫ y in Ici (0 : ℝ), (kdvU1 y : ℂ) * R y))
  have hd2 := ((hasDerivAt_kdvU1' x).ofReal_comp).mul hd_i2
  refine (hd1.add hd2).neg.congr_deriv ?_
  have hw : (kdvU1 x : ℂ) * (kdvU2' x : ℂ) - (kdvU1' x : ℂ) * (kdvU2 x : ℂ) = 1 := by
    exact_mod_cast kdv_wronskian x
  simp only [kdvGreenPhys]
  push_cast
  linear_combination R x * hw

private lemma integral_Ici_exp_neg_mul {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ y in Ici x, Real.exp (-a * y) = Real.exp (-a * x) / a := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (neg_neg_of_pos ha), neg_div_neg_eq]

private lemma integrableOn_Ici_exp_neg_mul {a : ℝ} (ha : 0 < a) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-a * y)) (Ici x) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) x

private lemma integral_Icc_exp_neg_mul_le {a : ℝ} (ha : 0 < a) {x : ℝ} (_hx : 0 ≤ x) :
    ∫ y in (0 : ℝ)..x, Real.exp (-a * y) ≤ 1 / a := by
  have hd : ∀ y ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun t ↦ -Real.exp (-a * t) / a) (Real.exp (-a * y)) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun t ↦ Real.exp (-a * t)) (Real.exp (-a * y) * (-a)) y := by
      simpa [mul_comm] using ((hasDerivAt_id y).const_mul (-a)).exp
    refine (h1.neg.div_const a).congr_deriv ?_
    field_simp [ha.ne']
  have hint : IntervalIntegrable (fun y : ℝ ↦ Real.exp (-a * y)) volume 0 x :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hpos : 0 < Real.exp (-a * x) := Real.exp_pos _
  have h0 : Real.exp (-a * 0) = 1 := by simp
  rw [h0]
  have hdiff : -Real.exp (-a * x) / a - -(1 : ℝ) / a = (1 - Real.exp (-a * x)) / a := by ring
  rw [hdiff]
  exact div_le_div_of_nonneg_right (by linarith) ha.le

private lemma integrableOn_u1_mul {R : ℝ → ℂ} (hR_cont : Continuous R) {B : ℝ}
    (hR_bd : ∀ x, ‖R x‖ ≤ B * Real.exp (-(3 / 2) * |x|)) (x : ℝ) (hx : 0 ≤ x) :
    IntegrableOn (fun y ↦ (kdvU1 y : ℂ) * R y) (Ici x) volume := by
  have hu1_c : Continuous fun y ↦ (kdvU1 y : ℂ) * R y :=
    (Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_kdvU1 t).continuousAt)).mul hR_cont
  have hdom : IntegrableOn (fun y : ℝ ↦ 4 * max B 0 * Real.exp (-(5 / 2) * y)) (Ici x) volume :=
    (integrableOn_Ici_exp_neg_mul (by norm_num : (0 : ℝ) < 5 / 2) x).const_mul (4 * max B 0)
  refine hdom.mono' hu1_c.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  have hy0 : 0 ≤ y := hx.trans hy
  have hB : B ≤ max B 0 := le_max_left B 0
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |kdvU1 y| * ‖R y‖
      ≤ (4 * Real.exp (-y)) * (B * Real.exp (-(3 / 2) * |y|)) :=
        mul_le_mul (abs_kdvU1_le hy0) (hR_bd y) (norm_nonneg _) (by positivity)
    _ ≤ (4 * Real.exp (-y)) * (max B 0 * Real.exp (-(3 / 2) * y)) := by
        rw [abs_of_nonneg hy0]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hB (Real.exp_nonneg _)) (by positivity)
    _ = 4 * max B 0 * (Real.exp (-y) * Real.exp (-(3 / 2) * y)) := by ring
    _ = 4 * max B 0 * Real.exp (-(5 / 2) * y) := by
        congr 1; rw [← Real.exp_add]; congr 1; ring

private lemma sub_intervalIntegral_eq_Ici {g : ℝ → ℂ} (hg : IntegrableOn g (Ici (0 : ℝ)) volume)
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in Ici (0 : ℝ), g y) - (∫ y in (0 : ℝ)..x, g y) = ∫ y in Ici x, g y := by
  have hunion : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := by
    ext y; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
    · intro hy; rcases le_or_gt y x with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr h
    · rintro (⟨hy, _⟩ | hy)
      · exact hy
      · linarith
  have hdisj : Disjoint (Ioc (0 : ℝ) x) (Ioi x) :=
    Set.disjoint_left.mpr fun y h1 h2 ↦ not_lt.mpr h1.2 h2
  have hg_oi : IntegrableOn g (Ioi (0 : ℝ)) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp hg
  have h1 : IntegrableOn g (Ioc (0 : ℝ) x) volume :=
    hg_oi.mono_set (fun y hy ↦ hy.1)
  have h2 : IntegrableOn g (Ioi x) volume :=
    hg_oi.mono_set (fun y hy ↦ lt_of_le_of_lt hx hy)
  have hsplit : (∫ y in Ici (0 : ℝ), g y) =
      (∫ y in Ioc (0 : ℝ) x, g y) + ∫ y in Ici x, g y := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi, hunion,
      MeasureTheory.setIntegral_union hdisj measurableSet_Ioi h1 h2,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
  rw [hsplit, intervalIntegral.integral_of_le hx]
  ring

theorem norm_kdvGreenPhys_le {R : ℝ → ℂ} (hR_cont : Continuous R)
    (hR_even : ∀ x, R (-x) = R x) {B : ℝ} (hB : 0 ≤ B)
    (hR_bd : ∀ x, ‖R x‖ ≤ B * Real.exp (-(3 / 2) * |x|)) (x : ℝ) :
    ‖kdvGreenPhys R x‖ ≤ 125 * B * Real.exp (-|x|) := by
  suffices hpos : ∀ t : ℝ, 0 ≤ t → ‖kdvGreenPhys R t‖ ≤ 125 * B * Real.exp (-t) by
    rcases le_total 0 x with hx | hx
    · simpa only [abs_of_nonneg hx] using hpos x hx
    · rw [← kdvGreenPhys_neg hR_even x, abs_of_nonpos hx]
      exact hpos (-x) (neg_nonneg.mpr hx)
  intro t ht
  have hint0 := integrableOn_u1_mul hR_cont hR_bd 0 le_rfl
  unfold kdvGreenPhys
  rw [sub_intervalIntegral_eq_Ici hint0 ht, norm_neg]
  have hI1 : ‖∫ y in Ici t, (kdvU1 y : ℂ) * R y‖ ≤ (8 / 5) * B * Real.exp (-(5 / 2) * t) := by
    have hdom : IntegrableOn (fun y : ℝ ↦ 4 * B * Real.exp (-(5 / 2) * y)) (Ici t) volume :=
      (integrableOn_Ici_exp_neg_mul (by norm_num : (0 : ℝ) < 5 / 2) t).const_mul (4 * B)
    have hpt : ∀ᵐ y ∂(volume.restrict (Ici t)),
        ‖(kdvU1 y : ℂ) * R y‖ ≤ 4 * B * Real.exp (-(5 / 2) * y) := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      have hy0 : 0 ≤ y := ht.trans hy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |kdvU1 y| * ‖R y‖
          ≤ (4 * Real.exp (-y)) * (B * Real.exp (-(3 / 2) * |y|)) :=
            mul_le_mul (abs_kdvU1_le hy0) (hR_bd y) (norm_nonneg _) (by positivity)
        _ = 4 * B * (Real.exp (-y) * Real.exp (-(3 / 2) * y)) := by
            rw [abs_of_nonneg hy0]; ring
        _ = 4 * B * Real.exp (-(5 / 2) * y) := by
            congr 1; rw [← Real.exp_add]; congr 1; ring
    calc ‖∫ y in Ici t, (kdvU1 y : ℂ) * R y‖
        ≤ ∫ y in Ici t, ‖(kdvU1 y : ℂ) * R y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ici t, 4 * B * Real.exp (-(5 / 2) * y) :=
          integral_mono_ae (integrableOn_u1_mul hR_cont hR_bd t ht).norm hdom hpt
      _ = 4 * B * ∫ y in Ici t, Real.exp (-(5 / 2) * y) := integral_const_mul _ _
      _ = 4 * B * (Real.exp (-(5 / 2) * t) / (5 / 2)) := by
          rw [integral_Ici_exp_neg_mul (by norm_num : (0 : ℝ) < 5 / 2) t]
      _ = (8 / 5) * B * Real.exp (-(5 / 2) * t) := by ring
  have hI2 : ‖∫ y in (0 : ℝ)..t, (kdvU2 y : ℂ) * R y‖ ≤ 26 * B := by
    have hu2_c : Continuous fun y ↦ (kdvU2 y : ℂ) * R y :=
      (Complex.continuous_ofReal.comp
        (continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_kdvU2 z).continuousAt)).mul hR_cont
    have hdom : IntervalIntegrable (fun y : ℝ ↦ 13 * B * Real.exp (-(1 / 2) * y)) volume 0 t :=
      (Continuous.const_mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        (13 * B)).intervalIntegrable 0 t
    calc ‖∫ y in (0 : ℝ)..t, (kdvU2 y : ℂ) * R y‖
        ≤ ∫ y in (0 : ℝ)..t, ‖(kdvU2 y : ℂ) * R y‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ y in (0 : ℝ)..t, 13 * B * Real.exp (-(1 / 2) * y) := by
          refine intervalIntegral.integral_mono_on ht (hu2_c.norm.intervalIntegrable 0 t) hdom
            fun y hy ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |kdvU2 y| * ‖R y‖
              ≤ (13 * Real.exp y) * (B * Real.exp (-(3 / 2) * |y|)) :=
                mul_le_mul (abs_kdvU2_le hy.1) (hR_bd y) (norm_nonneg _) (by positivity)
            _ = 13 * B * (Real.exp y * Real.exp (-(3 / 2) * y)) := by
                rw [abs_of_nonneg hy.1]; ring
            _ = 13 * B * Real.exp (-(1 / 2) * y) := by
                congr 1; rw [← Real.exp_add]; congr 1; ring
      _ = 13 * B * ∫ y in (0 : ℝ)..t, Real.exp (-(1 / 2) * y) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ 13 * B * (1 / (1 / 2)) :=
          mul_le_mul_of_nonneg_left
            (integral_Icc_exp_neg_mul_le (by norm_num : (0 : ℝ) < 1 / 2) ht) (by positivity)
      _ = 26 * B := by ring
  have hexp_le : Real.exp (-(3 / 2) * t) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (by linarith)
  have ht1 : ‖(kdvU2 t : ℂ) * (∫ y in Ici t, (kdvU1 y : ℂ) * R y)‖ ≤
      21 * B * Real.exp (-t) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |kdvU2 t| * ‖∫ y in Ici t, (kdvU1 y : ℂ) * R y‖
        ≤ (13 * Real.exp t) * ((8 / 5) * B * Real.exp (-(5 / 2) * t)) :=
          mul_le_mul (abs_kdvU2_le ht) hI1 (norm_nonneg _) (by positivity)
      _ = (104 / 5) * B * (Real.exp t * Real.exp (-(5 / 2) * t)) := by ring
      _ = (104 / 5) * B * Real.exp (-(3 / 2) * t) := by
          congr 1; rw [← Real.exp_add]; congr 1; ring
      _ ≤ 21 * B * Real.exp (-t) := by nlinarith [Real.exp_pos (-t)]
  have ht2 : ‖(kdvU1 t : ℂ) * (∫ y in (0 : ℝ)..t, (kdvU2 y : ℂ) * R y)‖ ≤
      104 * B * Real.exp (-t) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |kdvU1 t| * ‖∫ y in (0 : ℝ)..t, (kdvU2 y : ℂ) * R y‖
        ≤ (4 * Real.exp (-t)) * (26 * B) :=
          mul_le_mul (abs_kdvU1_le ht) hI2 (norm_nonneg _) (by positivity)
      _ = 104 * B * Real.exp (-t) := by ring
  calc ‖(kdvU2 t : ℂ) * (∫ y in Ici t, (kdvU1 y : ℂ) * R y) +
          (kdvU1 t : ℂ) * (∫ y in (0 : ℝ)..t, (kdvU2 y : ℂ) * R y)‖
      ≤ ‖(kdvU2 t : ℂ) * (∫ y in Ici t, (kdvU1 y : ℂ) * R y)‖ +
          ‖(kdvU1 t : ℂ) * (∫ y in (0 : ℝ)..t, (kdvU2 y : ℂ) * R y)‖ := norm_add_le _ _
    _ ≤ 21 * B * Real.exp (-t) + 104 * B * Real.exp (-t) := add_le_add ht1 ht2
    _ = 125 * B * Real.exp (-t) := by ring

theorem norm_kdvGreenPhysDeriv_le {R : ℝ → ℂ} (hR_cont : Continuous R)
    (hR_even : ∀ x, R (-x) = R x) {B : ℝ} (hB : 0 ≤ B)
    (hR_bd : ∀ x, ‖R x‖ ≤ B * Real.exp (-(3 / 2) * |x|)) (x : ℝ) :
    ‖kdvGreenPhysDeriv R x‖ ≤ 300 * B * Real.exp (-|x|) := by
  suffices hpos : ∀ t : ℝ, 0 ≤ t → ‖kdvGreenPhysDeriv R t‖ ≤ 300 * B * Real.exp (-t) by
    rcases le_total 0 x with hx | hx
    · simpa only [abs_of_nonneg hx] using hpos x hx
    · rw [abs_of_nonpos hx]
      have hneg := kdvGreenPhysDeriv_neg hR_even (-x)
      rw [neg_neg] at hneg
      rw [hneg, norm_neg]
      exact hpos (-x) (neg_nonneg.mpr hx)
  intro t ht
  have hint0 := integrableOn_u1_mul hR_cont hR_bd 0 le_rfl
  unfold kdvGreenPhysDeriv
  rw [sub_intervalIntegral_eq_Ici hint0 ht, norm_neg]
  have hI1 : ‖∫ y in Ici t, (kdvU1 y : ℂ) * R y‖ ≤ (8 / 5) * B * Real.exp (-(5 / 2) * t) := by
    have hdom : IntegrableOn (fun y : ℝ ↦ 4 * B * Real.exp (-(5 / 2) * y)) (Ici t) volume :=
      (integrableOn_Ici_exp_neg_mul (by norm_num : (0 : ℝ) < 5 / 2) t).const_mul (4 * B)
    have hpt : ∀ᵐ y ∂(volume.restrict (Ici t)),
        ‖(kdvU1 y : ℂ) * R y‖ ≤ 4 * B * Real.exp (-(5 / 2) * y) := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      have hy0 : 0 ≤ y := ht.trans hy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |kdvU1 y| * ‖R y‖
          ≤ (4 * Real.exp (-y)) * (B * Real.exp (-(3 / 2) * |y|)) :=
            mul_le_mul (abs_kdvU1_le hy0) (hR_bd y) (norm_nonneg _) (by positivity)
        _ = 4 * B * (Real.exp (-y) * Real.exp (-(3 / 2) * y)) := by
            rw [abs_of_nonneg hy0]; ring
        _ = 4 * B * Real.exp (-(5 / 2) * y) := by
            congr 1; rw [← Real.exp_add]; congr 1; ring
    calc ‖∫ y in Ici t, (kdvU1 y : ℂ) * R y‖
        ≤ ∫ y in Ici t, ‖(kdvU1 y : ℂ) * R y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ici t, 4 * B * Real.exp (-(5 / 2) * y) :=
          integral_mono_ae (integrableOn_u1_mul hR_cont hR_bd t ht).norm hdom hpt
      _ = 4 * B * ∫ y in Ici t, Real.exp (-(5 / 2) * y) := integral_const_mul _ _
      _ = 4 * B * (Real.exp (-(5 / 2) * t) / (5 / 2)) := by
          rw [integral_Ici_exp_neg_mul (by norm_num : (0 : ℝ) < 5 / 2) t]
      _ = (8 / 5) * B * Real.exp (-(5 / 2) * t) := by ring
  have hI2 : ‖∫ y in (0 : ℝ)..t, (kdvU2 y : ℂ) * R y‖ ≤ 26 * B := by
    have hu2_c : Continuous fun y ↦ (kdvU2 y : ℂ) * R y :=
      (Complex.continuous_ofReal.comp
        (continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_kdvU2 z).continuousAt)).mul hR_cont
    have hdom : IntervalIntegrable (fun y : ℝ ↦ 13 * B * Real.exp (-(1 / 2) * y)) volume 0 t :=
      (Continuous.const_mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        (13 * B)).intervalIntegrable 0 t
    calc ‖∫ y in (0 : ℝ)..t, (kdvU2 y : ℂ) * R y‖
        ≤ ∫ y in (0 : ℝ)..t, ‖(kdvU2 y : ℂ) * R y‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ y in (0 : ℝ)..t, 13 * B * Real.exp (-(1 / 2) * y) := by
          refine intervalIntegral.integral_mono_on ht (hu2_c.norm.intervalIntegrable 0 t) hdom
            fun y hy ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |kdvU2 y| * ‖R y‖
              ≤ (13 * Real.exp y) * (B * Real.exp (-(3 / 2) * |y|)) :=
                mul_le_mul (abs_kdvU2_le hy.1) (hR_bd y) (norm_nonneg _) (by positivity)
            _ = 13 * B * (Real.exp y * Real.exp (-(3 / 2) * y)) := by
                rw [abs_of_nonneg hy.1]; ring
            _ = 13 * B * Real.exp (-(1 / 2) * y) := by
                congr 1; rw [← Real.exp_add]; congr 1; ring
      _ = 13 * B * ∫ y in (0 : ℝ)..t, Real.exp (-(1 / 2) * y) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ 13 * B * (1 / (1 / 2)) :=
          mul_le_mul_of_nonneg_left
            (integral_Icc_exp_neg_mul_le (by norm_num : (0 : ℝ) < 1 / 2) ht) (by positivity)
      _ = 26 * B := by ring
  have hexp_le : Real.exp (-(3 / 2) * t) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (by linarith)
  have ht1 : ‖(kdvU2' t : ℂ) * (∫ y in Ici t, (kdvU1 y : ℂ) * R y)‖ ≤
      40 * B * Real.exp (-t) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |kdvU2' t| * ‖∫ y in Ici t, (kdvU1 y : ℂ) * R y‖
        ≤ (25 * Real.exp t) * ((8 / 5) * B * Real.exp (-(5 / 2) * t)) :=
          mul_le_mul (abs_kdvU2'_le ht) hI1 (norm_nonneg _) (by positivity)
      _ = 40 * B * (Real.exp t * Real.exp (-(5 / 2) * t)) := by ring
      _ = 40 * B * Real.exp (-(3 / 2) * t) := by
          congr 1; rw [← Real.exp_add]; congr 1; ring
      _ ≤ 40 * B * Real.exp (-t) := by nlinarith [Real.exp_pos (-t)]
  have ht2 : ‖(kdvU1' t : ℂ) * (∫ y in (0 : ℝ)..t, (kdvU2 y : ℂ) * R y)‖ ≤
      260 * B * Real.exp (-t) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |kdvU1' t| * ‖∫ y in (0 : ℝ)..t, (kdvU2 y : ℂ) * R y‖
        ≤ (10 * Real.exp (-t)) * (26 * B) :=
          mul_le_mul (abs_kdvU1'_le ht) hI2 (norm_nonneg _) (by positivity)
      _ = 260 * B * Real.exp (-t) := by ring
  calc ‖(kdvU2' t : ℂ) * (∫ y in Ici t, (kdvU1 y : ℂ) * R y) +
          (kdvU1' t : ℂ) * (∫ y in (0 : ℝ)..t, (kdvU2 y : ℂ) * R y)‖
      ≤ ‖(kdvU2' t : ℂ) * (∫ y in Ici t, (kdvU1 y : ℂ) * R y)‖ +
          ‖(kdvU1' t : ℂ) * (∫ y in (0 : ℝ)..t, (kdvU2 y : ℂ) * R y)‖ := norm_add_le _ _
    _ ≤ 40 * B * Real.exp (-t) + 260 * B * Real.exp (-t) := add_le_add ht1 ht2
    _ = 300 * B * Real.exp (-t) := by ring

lemma kdvGreenPhys_sub {R₁ R₂ : ℝ → ℂ} (h1 : Continuous R₁) (h2 : Continuous R₂)
    {B₁ B₂ : ℝ} (hb1 : ∀ x, ‖R₁ x‖ ≤ B₁ * Real.exp (-(3 / 2) * |x|))
    (hb2 : ∀ x, ‖R₂ x‖ ≤ B₂ * Real.exp (-(3 / 2) * |x|)) (x : ℝ) :
    kdvGreenPhys (fun y ↦ R₁ y - R₂ y) x = kdvGreenPhys R₁ x - kdvGreenPhys R₂ x := by
  unfold kdvGreenPhys
  have hi1 := integrableOn_u1_mul h1 hb1 0 le_rfl
  have hi2 := integrableOn_u1_mul h2 hb2 0 le_rfl
  have hc0 : (∫ y in Ici (0 : ℝ), (kdvU1 y : ℂ) * (R₁ y - R₂ y)) =
      (∫ y in Ici (0 : ℝ), (kdvU1 y : ℂ) * R₁ y) -
      (∫ y in Ici (0 : ℝ), (kdvU1 y : ℂ) * R₂ y) := by
    rw [← integral_sub hi1 hi2]
    congr 1; ext y; ring
  have hu1 : Continuous fun y ↦ (kdvU1 y : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_kdvU1 t).continuousAt)
  have hu2 : Continuous fun y ↦ (kdvU2 y : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_kdvU2 t).continuousAt)
  have hj1 : (∫ y in (0 : ℝ)..x, (kdvU1 y : ℂ) * (R₁ y - R₂ y)) =
      (∫ y in (0 : ℝ)..x, (kdvU1 y : ℂ) * R₁ y) -
      (∫ y in (0 : ℝ)..x, (kdvU1 y : ℂ) * R₂ y) := by
    have hi1' : IntervalIntegrable (fun y ↦ (kdvU1 y : ℂ) * R₁ y) volume 0 x :=
      (hu1.mul h1).intervalIntegrable 0 x
    have hi2' : IntervalIntegrable (fun y ↦ (kdvU1 y : ℂ) * R₂ y) volume 0 x :=
      (hu1.mul h2).intervalIntegrable 0 x
    rw [← intervalIntegral.integral_sub hi1' hi2']
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  have hj2 : (∫ y in (0 : ℝ)..x, (kdvU2 y : ℂ) * (R₁ y - R₂ y)) =
      (∫ y in (0 : ℝ)..x, (kdvU2 y : ℂ) * R₁ y) -
      (∫ y in (0 : ℝ)..x, (kdvU2 y : ℂ) * R₂ y) := by
    have hi1' : IntervalIntegrable (fun y ↦ (kdvU2 y : ℂ) * R₁ y) volume 0 x :=
      (hu2.mul h1).intervalIntegrable 0 x
    have hi2' : IntervalIntegrable (fun y ↦ (kdvU2 y : ℂ) * R₂ y) volume 0 x :=
      (hu2.mul h2).intervalIntegrable 0 x
    rw [← intervalIntegral.integral_sub hi1' hi2']
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  rw [hc0, hj1, hj2]; ring

lemma kdvGreenPhys_conj {R : ℝ → ℂ} (hR_cont : Continuous R) {B : ℝ}
    (hR_bd : ∀ x, ‖R x‖ ≤ B * Real.exp (-(3 / 2) * |x|))
    (hR_real : ∀ x, starRingEnd ℂ (R x) = R x) (x : ℝ) :
    starRingEnd ℂ (kdvGreenPhys R x) = kdvGreenPhys R x := by
  unfold kdvGreenPhys
  let J : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hi0 := integrableOn_u1_mul hR_cont hR_bd 0 le_rfl
  have hu1 : Continuous fun y ↦ (kdvU1 y : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_kdvU1 t).continuousAt)
  have hu2 : Continuous fun y ↦ (kdvU2 y : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_kdvU2 t).continuousAt)
  have hc0 : starRingEnd ℂ (∫ y in Ici (0 : ℝ), (kdvU1 y : ℂ) * R y) =
      ∫ y in Ici (0 : ℝ), (kdvU1 y : ℂ) * R y := by
    change J (∫ y in Ici (0 : ℝ), (kdvU1 y : ℂ) * R y) = _
    rw [← J.integral_comp_comm hi0]
    congr 1; ext y
    change starRingEnd ℂ ((kdvU1 y : ℂ) * R y) = _
    rw [map_mul, Complex.conj_ofReal, hR_real]
  have hj1 : starRingEnd ℂ (∫ y in (0 : ℝ)..x, (kdvU1 y : ℂ) * R y) =
      ∫ y in (0 : ℝ)..x, (kdvU1 y : ℂ) * R y := by
    have hi : IntervalIntegrable (fun y ↦ (kdvU1 y : ℂ) * R y) volume 0 x :=
      (hu1.mul hR_cont).intervalIntegrable 0 x
    change J (∫ y in (0 : ℝ)..x, (kdvU1 y : ℂ) * R y) = _
    rw [← J.intervalIntegral_comp_comm hi]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      change starRingEnd ℂ ((kdvU1 y : ℂ) * R y) = _
      rw [map_mul, Complex.conj_ofReal, hR_real]
  have hj2 : starRingEnd ℂ (∫ y in (0 : ℝ)..x, (kdvU2 y : ℂ) * R y) =
      ∫ y in (0 : ℝ)..x, (kdvU2 y : ℂ) * R y := by
    have hi : IntervalIntegrable (fun y ↦ (kdvU2 y : ℂ) * R y) volume 0 x :=
      (hu2.mul hR_cont).intervalIntegrable 0 x
    change J (∫ y in (0 : ℝ)..x, (kdvU2 y : ℂ) * R y) = _
    rw [← J.intervalIntegral_comp_comm hi]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      change starRingEnd ℂ ((kdvU2 y : ℂ) * R y) = _
      rw [map_mul, Complex.conj_ofReal, hR_real]
  simp only [map_neg, map_add, map_mul, map_sub, Complex.conj_ofReal, hc0, hj1, hj2]

end KdVGreenPhysical

end WaterWave
