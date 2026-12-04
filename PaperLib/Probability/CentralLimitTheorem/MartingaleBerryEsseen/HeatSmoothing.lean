module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleBerryEsseen.Reduction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Heat-Smoothing Taylor Bounds and Shell Localization Inequalities

This module develops the real-analytic Gaussian smoothing, heat-equation telescoping, and dyadic
shell-summation inequalities underlying Bolthausen's inductive martingale Berry–Esseen method:

- third-order spatial and second-order variance Taylor remainder bounds for the standard Gaussian
  cumulative distribution function `cdf (gaussianReal 0 1)` with exponential decay
  `Real.exp (-z ^ 2 / 8)`, combined into a one-step heat-equation remainder bound;
- the telescoping Lindeberg–heat inequality for clean unit-predictable-quadratic-variation
  `ε`-bounded martingale difference sequences (`ProbabilityTheory.IsCleanUnitQVMartingale`);
- Bolthausen's Gaussian de-smoothing bound translating smoothed CDF proximity at width `δ` into
  uniform Kolmogorov–Smirnov proximity (`ProbabilityTheory.kolmogorovSmirnovDist`);
- fourth-power spatial shell summation and conditional Rademacher-padding anti-concentration bounds
  in terms of `ProbabilityTheory.bolthausenSup`.

## Main declarations

- `ProbabilityTheory.abs_heat_step_remainder_le`: pointwise one-step Gaussian heat-equation Taylor
  remainder bound.
- `ProbabilityTheory.abs_integral_cdf_smooth_sub_le`: telescoping Lindeberg–heat bound for clean
  unit-predictable-quadratic-variation martingales.
- `ProbabilityTheory.kolmogorovSmirnovDist_le_of_gaussian_smooth`: Bolthausen's Gaussian
  de-smoothing inequality for Kolmogorov–Smirnov distance.
- `ProbabilityTheory.integral_inv_one_add_pow_four_le`,
  `ProbabilityTheory.integral_inv_one_add_pow_four_le_of_pad`: fourth-power localization weight
  bounds via Abel shell summation and conditional Rademacher padding.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section HeatSmoothing

private lemma hasDerivAt_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h1 : (gaussianPDFReal 0 1) =
      fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
    ext t; simp [gaussianPDFReal_def]
  rw [h1]
  have hd : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
    have h := ((hasDerivAt_pow 2 x).neg).div_const (2 : ℝ)
    convert h using 1; ring
  convert (hd.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1
  ring

private lemma abs_gaussianPDFReal_zero_one_le (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ Real.exp (-x ^ 2 / 2) := by
  rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
  have h1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt zero_le_one (by positivity), one_pow]; linarith [Real.two_le_pi]
  exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h1) (Real.exp_pos _).le).trans_eq
    (one_mul _)

private lemma poly_exp_le_of_nonneg (a : ℝ) :
    (1 + a ^ 2) * Real.exp (-a ^ 2 / 4) ≤ 5 ∧
    (1 + |a| ^ 3) * Real.exp (-a ^ 2 / 4) ≤ 14 := by
  have he : 1 + a ^ 2 / 4 + (a ^ 2 / 4) ^ 2 / 2 ≤ Real.exp (a ^ 2 / 4) := by
    have h1 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ a ^ 2 / 4) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h1; linarith
  have hpos : 0 < Real.exp (a ^ 2 / 4) := Real.exp_pos _
  have hinv : Real.exp (-a ^ 2 / 4) = (Real.exp (a ^ 2 / 4))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hinv, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ hpos, div_le_iff₀ hpos]
  constructor
  · nlinarith [sq_nonneg a]
  · nlinarith [sq_abs a, abs_nonneg a, sq_nonneg (|a| - 2), sq_nonneg (|a| ^ 2 - 4)]

private lemma gaussian_exp_shift_le {z r : ℝ} (hr : |r| ≤ 1 / 4) :
    Real.exp (-(z - r) ^ 2 / 2) ≤ 2 * Real.exp (-z ^ 2 / 4) * Real.exp (-z ^ 2 / 8) := by
  have hr2 : r ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg r) hr 2).trans (by norm_num)
  have h1 : -(z - r) ^ 2 / 2 ≤ (-z ^ 2 / 4 + -z ^ 2 / 8) + 1 / 2 := by
    nlinarith [sq_nonneg (z / 2 - 2 * r)]
  calc Real.exp (-(z - r) ^ 2 / 2)
      ≤ Real.exp ((-z ^ 2 / 4 + -z ^ 2 / 8) + 1 / 2) := Real.exp_le_exp.mpr h1
    _ = Real.exp (1 / 2) * Real.exp (-z ^ 2 / 4 + -z ^ 2 / 8) := by rw [Real.exp_add, mul_comm]
    _ ≤ 2 * Real.exp (-z ^ 2 / 4 + -z ^ 2 / 8) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hinv : Real.exp (-(1 / 2 : ℝ)) ≥ 1 / 2 := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    _ = 2 * Real.exp (-z ^ 2 / 4) * Real.exp (-z ^ 2 / 8) := by rw [Real.exp_add]; ring

private lemma abs_cdf_sub_taylor3_le (z r : ℝ) (hr : |r| ≤ 1 / 4) :
    |cdf (gaussianReal 0 1) (z - r) -
      (cdf (gaussianReal 0 1) z - gaussianPDFReal 0 1 z * r -
        (z / 2) * gaussianPDFReal 0 1 z * r ^ 2)| ≤
      20 * |r| ^ 3 * Real.exp (-z ^ 2 / 8) := by
  let φ : ℝ → ℝ := gaussianPDFReal 0 1
  let h0 : ℝ → ℝ := fun u ↦ cdf (gaussianReal 0 1) (z - u) -
    (cdf (gaussianReal 0 1) z - φ z * u - (z / 2) * φ z * u ^ 2)
  let h1 : ℝ → ℝ := fun u ↦ -φ (z - u) + φ z + z * φ z * u
  let h2 : ℝ → ℝ := fun u ↦ -(z - u) * φ (z - u) + z * φ z
  let h3 : ℝ → ℝ := fun u ↦ (1 - (z - u) ^ 2) * φ (z - u)
  have hsub (u : ℝ) : HasDerivAt (fun t : ℝ ↦ z - t) (-1) u := by
    have h := (hasDerivAt_const u z).sub (hasDerivAt_id u)
    refine h.congr_deriv ?_; ring
  have hφ_sub (u : ℝ) : HasDerivAt (fun t : ℝ ↦ φ (z - t)) ((z - u) * φ (z - u)) u := by
    have h := (hasDerivAt_gaussianPDFReal_zero_one (z - u)).comp u (hsub u)
    exact h.congr_deriv (by dsimp [φ]; ring)
  have hd0 (u : ℝ) : HasDerivAt h0 (h1 u) u := by
    have hcdf : HasDerivAt (fun t : ℝ ↦ cdf (gaussianReal 0 1) (z - t)) (-φ (z - u)) u := by
      have h := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (z - u)).comp u
        (hsub u)
      exact h.congr_deriv (by dsimp [φ]; ring)
    have hpoly : HasDerivAt (fun t : ℝ ↦ cdf (gaussianReal 0 1) z - φ z * t - (z / 2) * φ z * t ^ 2)
        (-φ z - z * φ z * u) u := by
      have ha := (hasDerivAt_const u (cdf (gaussianReal 0 1) z)).sub
        ((hasDerivAt_id u).const_mul (φ z))
      have hb := ((hasDerivAt_pow 2 u).const_mul ((z / 2) * φ z))
      refine (ha.sub hb).congr_deriv ?_; simp; ring
    refine (hcdf.sub hpoly).congr_deriv ?_; dsimp [h1]; ring
  have hd1 (u : ℝ) : HasDerivAt h1 (h2 u) u := by
    have h := ((hφ_sub u).neg.add (hasDerivAt_const u (φ z))).add
      ((hasDerivAt_id u).const_mul (z * φ z))
    refine h.congr_deriv ?_; dsimp [h2]; ring
  have hd2 (u : ℝ) : HasDerivAt h2 (h3 u) u := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(z - t)) 1 u :=
      (hsub u).neg.congr_deriv (by ring)
    have h := (hlin.mul (hφ_sub u)).add (hasDerivAt_const u (z * φ z))
    refine h.congr_deriv ?_; dsimp [h3]; ring
  let M : ℝ := 20 * Real.exp (-z ^ 2 / 8)
  have hM_nn : 0 ≤ M := by positivity
  have hh3_bd (u : ℝ) (hu : |u| ≤ 1 / 4) : |h3 u| ≤ M := by
    have h1 : |h3 u| ≤ (1 + (z - u) ^ 2) * Real.exp (-(z - u) ^ 2 / 2) := by
      dsimp only [h3]; rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
      exact mul_le_mul (abs_le.mpr
        ⟨by linarith [sq_nonneg (z - u)], by linarith [sq_nonneg (z - u)]⟩)
        (abs_gaussianPDFReal_zero_one_le (z - u)) (gaussianPDFReal_nonneg 0 1 _) (by positivity)
    have hzu : (z - u) ^ 2 ≤ 2 * z ^ 2 + 1 / 8 := by
      have hu2 : u ^ 2 ≤ 1 / 16 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg u) hu 2).trans (by norm_num)
      nlinarith [sq_nonneg (z + u)]
    have hshift := gaussian_exp_shift_le (z := z) hu
    have hpe := (poly_exp_le_of_nonneg z).1
    have h2 : 1 + (z - u) ^ 2 ≤ 2 * (1 + z ^ 2) := by linarith
    calc |h3 u| ≤ (1 + (z - u) ^ 2) * (2 * Real.exp (-z ^ 2 / 4) * Real.exp (-z ^ 2 / 8)) :=
          h1.trans (mul_le_mul_of_nonneg_left hshift (by positivity))
      _ ≤ (2 * (1 + z ^ 2)) * (2 * Real.exp (-z ^ 2 / 4) * Real.exp (-z ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 4 * ((1 + z ^ 2) * Real.exp (-z ^ 2 / 4)) * Real.exp (-z ^ 2 / 8) := by ring
      _ ≤ 4 * 5 * Real.exp (-z ^ 2 / 8) := by gcongr
      _ = M := by norm_num [M]
  have hIcc_mem (s : ℝ) (u : ℝ) (hu : u ∈ Set.uIcc 0 s) : |u| ≤ |s| := by
    rw [Set.mem_uIcc] at hu
    rcases hu with ⟨h0u, hus⟩ | ⟨hsu, hu0⟩
    · rw [abs_of_nonneg h0u, abs_of_nonneg (h0u.trans hus)]; exact hus
    · rw [abs_of_nonpos hu0, abs_of_nonpos (hsu.trans hu0)]; linarith
  have hh2_bd (s : ℝ) (hs : |s| ≤ 1 / 4) : |h2 s| ≤ M * |s| := by
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h2) (f' := h3)
      (fun u _ ↦ (hd2 u).hasDerivWithinAt) (fun u hu ↦ by
        rw [Real.norm_eq_abs]; exact hh3_bd u ((hIcc_mem s u hu).trans hs))
      (convex_uIcc 0 s) Set.left_mem_uIcc Set.right_mem_uIcc
    simpa [h2, Real.norm_eq_abs] using hm
  have hh1_bd (s : ℝ) (hs : |s| ≤ 1 / 4) : |h1 s| ≤ M * s ^ 2 := by
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h1) (f' := h2)
      (fun u _ ↦ (hd1 u).hasDerivWithinAt) (fun u hu ↦ by
        rw [Real.norm_eq_abs]
        exact (hh2_bd u ((hIcc_mem s u hu).trans hs)).trans
          (mul_le_mul_of_nonneg_left (hIcc_mem s u hu) hM_nn))
      (convex_uIcc 0 s) Set.left_mem_uIcc Set.right_mem_uIcc
    simpa [h1, Real.norm_eq_abs, sq_abs, mul_assoc, pow_two] using hm
  have hh0_bd : |h0 r| ≤ M * |r| ^ 3 := by
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h0) (f' := h1)
      (fun u _ ↦ (hd0 u).hasDerivWithinAt) (fun u hu ↦ by
        rw [Real.norm_eq_abs]
        have hu' := hIcc_mem r u hu
        have hu2 : u ^ 2 ≤ r ^ 2 := by
          rw [← sq_abs u, ← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg _) hu' 2
        exact (hh1_bd u (hu'.trans hr)).trans (mul_le_mul_of_nonneg_left hu2 hM_nn))
      (convex_uIcc 0 r) Set.left_mem_uIcc Set.right_mem_uIcc
    have : M * r ^ 2 * |r| = M * |r| ^ 3 := by rw [← sq_abs r]; ring
    simpa [h0, Real.norm_eq_abs, this] using hm
  exact hh0_bd.trans_eq (by dsimp [M]; ring)

private lemma abs_cdf_div_sqrt_one_add_sub_taylor2_le (z u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 16) :
    |cdf (gaussianReal 0 1) (z / Real.sqrt (1 + u)) -
      (cdf (gaussianReal 0 1) z - (z / 2) * gaussianPDFReal 0 1 z * u)| ≤
      15 * u ^ 2 * Real.exp (-z ^ 2 / 8) := by
  let φ : ℝ → ℝ := gaussianPDFReal 0 1
  let q : ℝ → ℝ := fun s ↦ z / Real.sqrt (1 + s)
  let f0 : ℝ → ℝ := fun s ↦ cdf (gaussianReal 0 1) (q s) -
    (cdf (gaussianReal 0 1) z - (z / 2) * φ z * s)
  let f1 : ℝ → ℝ := fun s ↦ -(1 / 2) * (1 + s)⁻¹ * q s * φ (q s) + (z / 2) * φ z
  let f2 : ℝ → ℝ := fun s ↦ (1 / 4) * (1 + s)⁻¹ ^ 2 * (3 * q s - q s ^ 3) * φ (q s)
  have h1p (s : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s :=
    ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).congr_deriv (by ring)
  have hq_deriv (s : ℝ) (hs : 0 < 1 + s) :
      HasDerivAt q (-(1 / 2) * (1 + s)⁻¹ * q s) s := by
    have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (1 + t)) (1 / (2 * Real.sqrt (1 + s))) s := by
      simpa [mul_one] using (h1p s).sqrt hs.ne'
    have hdiv := (hasDerivAt_const s z).div hsqrt (Real.sqrt_pos.mpr hs).ne'
    refine hdiv.congr_deriv ?_
    have hsq : Real.sqrt (1 + s) ^ 2 = 1 + s := Real.sq_sqrt hs.le
    have hsp : Real.sqrt (1 + s) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    dsimp only [q]; field_simp [hs.ne', hsp]; rw [hsq]; ring
  have hd0 (s : ℝ) (hs : 0 < 1 + s) : HasDerivAt f0 (f1 s) s := by
    have hcdf : HasDerivAt (fun t : ℝ ↦ cdf (gaussianReal 0 1) (q t))
        (φ (q s) * (-(1 / 2) * (1 + s)⁻¹ * q s)) s :=
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (q s)).comp s (hq_deriv s hs)
    have hlin : HasDerivAt (fun t : ℝ ↦ cdf (gaussianReal 0 1) z - (z / 2) * φ z * t)
        (-((z / 2) * φ z)) s := by
      have h := (hasDerivAt_const s (cdf (gaussianReal 0 1) z)).sub
        ((hasDerivAt_id s).const_mul ((z / 2) * φ z))
      refine h.congr_deriv ?_; ring
    refine (hcdf.sub hlin).congr_deriv ?_; dsimp [f1]; ring
  have hd1 (s : ℝ) (hs : 0 < 1 + s) : HasDerivAt f1 (f2 s) s := by
    have hinv : HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) (-((1 + s) ^ 2)⁻¹) s :=
      ((h1p s).inv hs.ne').congr_deriv (by ring)
    have hφq : HasDerivAt (fun t : ℝ ↦ φ (q t))
        (-q s * φ (q s) * (-(1 / 2) * (1 + s)⁻¹ * q s)) s :=
      (hasDerivAt_gaussianPDFReal_zero_one (q s)).comp s (hq_deriv s hs)
    have hprod := (((hinv.const_mul (-(1 / 2))).mul (hq_deriv s hs)).mul hφq).add
      (hasDerivAt_const s ((z / 2) * φ z))
    refine hprod.congr_deriv ?_
    change ((_ * _ + _ * _) * _ + ((-(1 / 2) * (1 + s)⁻¹) * q s) * _ + 0) = f2 s
    dsimp only [f2]; field_simp [hs.ne']; ring
  let M : ℝ := 15 * Real.exp (-z ^ 2 / 8)
  have hM_nn : 0 ≤ M := by positivity
  have hf2_bd (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 16) : |f2 s| ≤ M := by
    have hs_pos : 0 < 1 + s := by linarith
    have hqs_sq : q s ^ 2 = z ^ 2 / (1 + s) := by
      dsimp only [q]; rw [div_pow, Real.sq_sqrt hs_pos.le]
    have hqs_abs : |q s| ≤ |z| := by
      dsimp only [q]; rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hs_pos)]
      exact div_le_self (abs_nonneg z) (Real.one_le_sqrt.mpr (by linarith))
    have hexp_le : Real.exp (-q s ^ 2 / 2) ≤ Real.exp (-z ^ 2 / 4) * Real.exp (-z ^ 2 / 8) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      rw [hqs_sq, neg_div, div_div, show (-z ^ 2 / 4 + -z ^ 2 / 8) = -(3 / 8) * z ^ 2 by ring]
      have hdiv : (3 / 8 : ℝ) * z ^ 2 ≤ z ^ 2 / ((1 + s) * 2) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 + s) * 2)]
        nlinarith [sq_nonneg z]
      linarith
    have hpoly : |3 * q s - q s ^ 3| ≤ 4 * (1 + |z| ^ 3) := by
      have h1 : |3 * q s - q s ^ 3| ≤ 3 * |q s| + |q s| ^ 3 := by
        calc |3 * q s - q s ^ 3| ≤ |3 * q s| + |q s ^ 3| := abs_sub _ _
          _ = 3 * |q s| + |q s| ^ 3 := by rw [abs_mul, abs_of_nonneg (by norm_num), abs_pow]
      have h2 : |q s| ≤ 1 + |q s| ^ 3 := by
        rcases le_or_gt |q s| 1 with hq | hq
        · linarith [pow_nonneg (abs_nonneg (q s)) 3]
        · nlinarith [sq_nonneg (|q s| - 1), abs_nonneg (q s)]
      have h3 : |q s| ^ 3 ≤ |z| ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hqs_abs 3
      linarith
    have hinv_le : (1 + s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hpe := (poly_exp_le_of_nonneg z).2
    have hφ_nn : 0 ≤ φ (q s) := gaussianPDFReal_nonneg 0 1 (q s)
    have hf2_eq : |f2 s| = (1 / 4) * (1 + s)⁻¹ ^ 2 * |3 * q s - q s ^ 3| * φ (q s) := by
      dsimp only [f2]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4),
        abs_of_nonneg (sq_nonneg _), abs_of_nonneg hφ_nn]
    calc |f2 s| = (1 / 4) * (1 + s)⁻¹ ^ 2 * |3 * q s - q s ^ 3| * φ (q s) := hf2_eq
      _ ≤ (1 / 4) * 1 ^ 2 * (4 * (1 + |z| ^ 3)) * Real.exp (-q s ^ 2 / 2) := by
          gcongr
          exact abs_gaussianPDFReal_zero_one_le (q s)
      _ ≤ (1 + |z| ^ 3) * (Real.exp (-z ^ 2 / 4) * Real.exp (-z ^ 2 / 8)) := by
          nlinarith [Real.exp_pos (-q s ^ 2 / 2), pow_nonneg (abs_nonneg z) 3]
      _ = ((1 + |z| ^ 3) * Real.exp (-z ^ 2 / 4)) * Real.exp (-z ^ 2 / 8) := by ring
      _ ≤ 14 * Real.exp (-z ^ 2 / 8) := by gcongr
      _ ≤ M := by dsimp [M]; linarith [Real.exp_pos (-z ^ 2 / 8)]
  have hf1_0 : f1 0 = 0 := by dsimp only [f1, q]; norm_num; ring
  have hf0_0 : f0 0 = 0 := by dsimp only [f0, q]; norm_num
  have hf1_bd (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 16) : |f1 s| ≤ M * s := by
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f1) (f' := f2)
      (fun t ht ↦ (hd1 t (by linarith [ht.1])).hasDerivWithinAt) (fun t ht ↦ by
        rw [Real.norm_eq_abs]; exact hf2_bd t ht.1 (ht.2.trans hs1))
      (convex_Icc 0 s) (Set.left_mem_Icc.mpr hs0) (Set.right_mem_Icc.mpr hs0)
    rw [hf1_0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs0] at hm
    exact hm
  have hf0_bd : |f0 u| ≤ M * u ^ 2 := by
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f0) (f' := f1)
      (fun t ht ↦ (hd0 t (by linarith [ht.1])).hasDerivWithinAt) (fun t ht ↦ by
        rw [Real.norm_eq_abs]
        exact (hf1_bd t ht.1 (ht.2.trans hu1)).trans (mul_le_mul_of_nonneg_left ht.2 hM_nn))
      (convex_Icc 0 u) (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0)
    rw [hf0_0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu0] at hm
    exact hm.trans_eq (by ring)
  exact hf0_bd.trans_eq (by dsimp [M]; ring)

/-- One-step heat-equation Taylor remainder bound combining the third-order space expansion and
second-order time expansion of `cdf (gaussianReal 0 1)`. -/
theorem abs_heat_step_remainder_le {y S d v t₁ ε : ℝ} (ht₁ : 0 < t₁) (hε : 0 < ε)
    (hd : |d| ≤ ε) (hv0 : 0 ≤ v) (hv : v ≤ ε ^ 2) (hε_le : ε ≤ Real.sqrt t₁ / 4) :
    let σ := Real.sqrt t₁
    let z := (y - S) / σ
    |cdf (gaussianReal 0 1) ((y - (S + d)) / σ) -
      cdf (gaussianReal 0 1) ((y - S) / Real.sqrt (t₁ + v)) +
      gaussianPDFReal 0 1 z * (d / σ) +
      (z / 2) * gaussianPDFReal 0 1 z * ((d ^ 2 - v) / t₁)| ≤
      (20 * (ε * d ^ 2 / σ ^ 3) + 15 * (ε * v / σ ^ 3)) * Real.exp (-z ^ 2 / 8) := by
  intro σ z
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr ht₁
  have hσ2 : σ ^ 2 = t₁ := Real.sq_sqrt ht₁.le
  have hr : |d / σ| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hσ_pos, div_le_iff₀ hσ_pos]; linarith
  have hu0 : 0 ≤ v / t₁ := div_nonneg hv0 ht₁.le
  have hu1 : v / t₁ ≤ 1 / 16 := by
    rw [div_le_iff₀ ht₁]
    calc v ≤ ε ^ 2 := hv
      _ ≤ (σ / 4) ^ 2 := pow_le_pow_left₀ hε.le hε_le 2
      _ = (1 / 16) * t₁ := by rw [div_pow, hσ2]; ring
  have hsp := abs_cdf_sub_taylor3_le z (d / σ) hr
  have htm := abs_cdf_div_sqrt_one_add_sub_taylor2_le z (v / t₁) hu0 hu1
  have harg1 : z - d / σ = (y - (S + d)) / σ := by dsimp [z]; ring
  have harg2 : z / Real.sqrt (1 + v / t₁) = (y - S) / Real.sqrt (t₁ + v) := by
    dsimp [z, σ]; rw [div_div, ← Real.sqrt_mul ht₁.le]; congr 2; field_simp [ht₁.ne']
  rw [harg1] at hsp; rw [harg2] at htm
  have hcomb :
      cdf (gaussianReal 0 1) ((y - (S + d)) / σ) -
        cdf (gaussianReal 0 1) ((y - S) / Real.sqrt (t₁ + v)) +
        gaussianPDFReal 0 1 z * (d / σ) +
        (z / 2) * gaussianPDFReal 0 1 z * ((d ^ 2 - v) / t₁) =
      (cdf (gaussianReal 0 1) ((y - (S + d)) / σ) -
        (cdf (gaussianReal 0 1) z - gaussianPDFReal 0 1 z * (d / σ) -
          (z / 2) * gaussianPDFReal 0 1 z * (d / σ) ^ 2)) -
      (cdf (gaussianReal 0 1) ((y - S) / Real.sqrt (t₁ + v)) -
        (cdf (gaussianReal 0 1) z - (z / 2) * gaussianPDFReal 0 1 z * (v / t₁))) := by
    rw [div_pow, hσ2]; ring
  rw [hcomb]
  have hd3 : |d / σ| ^ 3 ≤ ε * d ^ 2 / σ ^ 3 := by
    rw [abs_div, abs_of_pos hσ_pos, div_pow]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hσ_pos.le 3)
    rw [show |d| ^ 3 = |d| * |d| ^ 2 by ring, sq_abs]
    exact mul_le_mul_of_nonneg_right hd (sq_nonneg d)
  have hu2 : (v / t₁) ^ 2 ≤ ε * v / σ ^ 3 := by
    rw [div_pow, show t₁ ^ 2 = σ * σ ^ 3 by rw [← hσ2]; ring]
    have hv_le : v ≤ ε * σ := by
      calc v ≤ ε ^ 2 := hv
        _ = ε * ε := sq ε
        _ ≤ ε * σ := mul_le_mul_of_nonneg_left (by linarith) hε.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : v * v ≤ (ε * σ) * v := mul_le_mul_of_nonneg_right hv_le hv0
    nlinarith [pow_pos hσ_pos 3]
  calc |cdf (gaussianReal 0 1) ((y - (S + d)) / σ) -
          (cdf (gaussianReal 0 1) z - gaussianPDFReal 0 1 z * (d / σ) -
            z / 2 * gaussianPDFReal 0 1 z * (d / σ) ^ 2) -
        (cdf (gaussianReal 0 1) ((y - S) / Real.sqrt (t₁ + v)) -
          (cdf (gaussianReal 0 1) z - z / 2 * gaussianPDFReal 0 1 z * (v / t₁)))|
      ≤ |cdf (gaussianReal 0 1) ((y - (S + d)) / σ) -
          (cdf (gaussianReal 0 1) z - gaussianPDFReal 0 1 z * (d / σ) -
            z / 2 * gaussianPDFReal 0 1 z * (d / σ) ^ 2)| +
        |cdf (gaussianReal 0 1) ((y - S) / Real.sqrt (t₁ + v)) -
          (cdf (gaussianReal 0 1) z - z / 2 * gaussianPDFReal 0 1 z * (v / t₁))| := abs_sub _ _
    _ ≤ 20 * |d / σ| ^ 3 * Real.exp (-z ^ 2 / 8) +
        15 * (v / t₁) ^ 2 * Real.exp (-z ^ 2 / 8) := add_le_add hsp htm
    _ ≤ (20 * (ε * d ^ 2 / σ ^ 3) + 15 * (ε * v / σ ^ 3)) * Real.exp (-z ^ 2 / 8) := by
        nlinarith [Real.exp_pos (-z ^ 2 / 8), hd3, hu2]

private lemma one_sub_cdf_gaussianReal_le_exp {L : ℝ} (hL : 0 ≤ L) :
    1 - cdf (gaussianReal 0 1) L ≤ Real.exp (-L ^ 2 / 2) := by
  have h1 := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) L hL
    (integrable_exp_mul_gaussianReal L)
  have hmgf : mgf id (gaussianReal 0 1) L = Real.exp (L ^ 2 / 2) := by
    rw [mgf_id_gaussianReal]; simp
  have hsub : (Set.Ioi L : Set ℝ) ⊆ {x : ℝ | L ≤ id x} := fun _ hx ↦ le_of_lt hx
  have htail : 1 - cdf (gaussianReal 0 1) L = (gaussianReal 0 1).real (Set.Ioi L) := by
    have h := TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero L
    simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one] at h
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at h; exact h.symm
  rw [htail]
  calc (gaussianReal 0 1).real (Set.Ioi L)
      ≤ (gaussianReal 0 1).real {x : ℝ | L ≤ id x} := measureReal_mono hsub
    _ ≤ Real.exp (-L * L) * mgf id (gaussianReal 0 1) L := h1
    _ = Real.exp (-L ^ 2 / 2) := by rw [hmgf, ← Real.exp_add]; congr 1; ring

private lemma abs_cdf_gaussianReal_zero_one_sub_le (a b : ℝ) :
    |cdf (gaussianReal 0 1) a - cdf (gaussianReal 0 1) b| ≤ |a - b| := by
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x ↦ cdf (gaussianReal 0 1) x) (f' := gaussianPDFReal 0 1)
    (fun x _ ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).hasDerivWithinAt)
    (fun x _ ↦ by
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
      exact (abs_gaussianPDFReal_zero_one_le x).trans
        (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])))
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using hm

/-- **Gaussian de-smoothing inequality**: if a probability measure `μ` on `ℝ` satisfies
`|∫ x, Φ((y - x) / δ) ∂μ - Φ(y / √(1 + δ^2))| ≤ B` for every `y : ℝ` (`0 < δ`), then
`kolmogorovSmirnovDist μ (gaussianReal 0 1) ≤ 2 * B + 2 * δ * L + 4 * δ ^ 2 + 4 * exp(-L^2/2)`
for every `0 < L` with `exp(-L^2 / 2) ≤ 1 / 4`. -/
theorem kolmogorovSmirnovDist_le_of_gaussian_smooth {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ L B : ℝ} (hδ : 0 < δ) (hL : 0 < L) (hL_tail : Real.exp (-L ^ 2 / 2) ≤ 1 / 4)
    (hsmooth : ∀ y : ℝ, |∫ x, cdf (gaussianReal 0 1) ((y - x) / δ) ∂μ -
      cdf (gaussianReal 0 1) (y / Real.sqrt (1 + δ ^ 2))| ≤ B) :
    kolmogorovSmirnovDist μ (gaussianReal 0 1) ≤
      2 * B + 2 * δ * L + 4 * δ ^ 2 + 4 * Real.exp (-L ^ 2 / 2) := by
  have hscale (y : ℝ) : |cdf (gaussianReal 0 1) (y / Real.sqrt (1 + δ ^ 2)) -
      cdf (gaussianReal 0 1) y| ≤ 2 * δ ^ 2 := by
    have hs_pos : 0 < (Real.sqrt (1 + δ ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have h := abs_cdf_gaussianReal_mul_sub_le hs_pos y
    rw [inv_mul_eq_div] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have hge1 : 1 ≤ Real.sqrt (1 + δ ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg δ])
    have hinv_le : (Real.sqrt (1 + δ ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
    rw [abs_of_nonpos (sub_nonpos.mpr hinv_le)]
    have hsqrt_le : Real.sqrt (1 + δ ^ 2) ≤ 1 + δ ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg δ]
    have hmul : 1 - (Real.sqrt (1 + δ ^ 2))⁻¹ =
        (Real.sqrt (1 + δ ^ 2) - 1) / Real.sqrt (1 + δ ^ 2) := by
      field_simp [(by positivity : Real.sqrt (1 + δ ^ 2) ≠ 0)]
    rw [neg_sub, hmul]
    exact (div_le_self (by linarith) hge1).trans (by linarith)
  have htail_pos : 1 - cdf (gaussianReal 0 1) L ≤ Real.exp (-L ^ 2 / 2) :=
    one_sub_cdf_gaussianReal_le_exp hL.le
  have htail_neg : cdf (gaussianReal 0 1) (-L) ≤ Real.exp (-L ^ 2 / 2) := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]; exact htail_pos
  have hΦ_meas (y : ℝ) : Measurable (fun x : ℝ ↦ cdf (gaussianReal 0 1) ((y - x) / δ)) :=
    (cdf (gaussianReal 0 1)).mono.measurable.comp ((measurable_const.sub measurable_id).div_const δ)
  have hΦ_int (y : ℝ) : Integrable (fun x : ℝ ↦ cdf (gaussianReal 0 1) ((y - x) / δ)) μ :=
    Integrable.of_bound (hΦ_meas y).aestronglyMeasurable 1 (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
  have hind_int (a : ℝ) : Integrable (Set.indicator (Set.Iic a) (fun _ : ℝ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hind_val (a : ℝ) : ∫ x, Set.indicator (Set.Iic a) (fun _ : ℝ ↦ (1 : ℝ)) x ∂μ = cdf μ a := by
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one, cdf_eq_real]
  rw [kolmogorovSmirnovDist_le_iff]; intro x
  have hup : cdf μ x ≤ cdf (gaussianReal 0 1) x +
      (2 * B + 2 * δ * L + 4 * δ ^ 2 + 4 * Real.exp (-L ^ 2 / 2)) := by
    have hlow : (cdf (gaussianReal 0 1) L) * cdf μ x ≤
        ∫ t, cdf (gaussianReal 0 1) ((x + δ * L - t) / δ) ∂μ := by
      rw [← hind_val x, ← integral_const_mul]
      refine integral_mono ((hind_int x).const_mul _) (hΦ_int _) fun t ↦ ?_
      by_cases ht : t ≤ x
      · simp only [Set.indicator_of_mem (Set.mem_Iic.mpr ht), mul_one]
        exact (cdf (gaussianReal 0 1)).mono (by rw [le_div_iff₀ hδ]; linarith)
      · simp only [Set.indicator_of_notMem (show t ∉ Set.Iic x from ht), mul_zero]
        exact cdf_nonneg _ _
    have hsm := (abs_sub_le_iff.mp (hsmooth (x + δ * L))).1
    have hsc := (abs_sub_le_iff.mp (hscale (x + δ * L))).1
    have hlip := (abs_sub_le_iff.mp (abs_cdf_gaussianReal_zero_one_sub_le (x + δ * L) x)).1
    rw [add_sub_cancel_left, abs_of_pos (mul_pos hδ hL)] at hlip
    have hc_le1 : cdf μ x ≤ 1 := cdf_le_one μ x
    have hc_nn : 0 ≤ cdf μ x := cdf_nonneg μ x
    have h1 : (1 - Real.exp (-L ^ 2 / 2)) * cdf μ x ≤
        cdf (gaussianReal 0 1) x + B + 2 * δ ^ 2 + δ * L := by
      nlinarith [htail_pos, hlow, hsm, hsc, hlip]
    have h2 : (1 / 2 : ℝ) ≤ 1 - Real.exp (-L ^ 2 / 2) := by linarith
    have h3 : (1 - Real.exp (-L ^ 2 / 2)) * (cdf μ x - cdf (gaussianReal 0 1) x) ≤
        B + 2 * δ ^ 2 + δ * L + Real.exp (-L ^ 2 / 2) := by
      nlinarith [cdf_le_one (gaussianReal 0 1) x, Real.exp_pos (-L ^ 2 / 2)]
    have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hsmooth 0)
    have h4 : cdf μ x - cdf (gaussianReal 0 1) x ≤
        2 * (B + 2 * δ ^ 2 + δ * L + Real.exp (-L ^ 2 / 2)) := by
      rcases le_or_gt (cdf μ x - cdf (gaussianReal 0 1) x) 0 with hd | hd
      · linarith [Real.exp_pos (-L ^ 2 / 2), mul_pos hδ hL, sq_nonneg δ]
      · nlinarith
    linarith [Real.exp_pos (-L ^ 2 / 2)]
  have hlo : cdf (gaussianReal 0 1) x -
      (2 * B + 2 * δ * L + 4 * δ ^ 2 + 4 * Real.exp (-L ^ 2 / 2)) ≤ cdf μ x := by
    have hupp : ∫ t, cdf (gaussianReal 0 1) ((x - δ * L - t) / δ) ∂μ ≤
        cdf μ x + cdf (gaussianReal 0 1) (-L) := by
      have hconst_int : ∫ _ : ℝ, (cdf (gaussianReal 0 1) (-L) : ℝ) ∂μ =
          cdf (gaussianReal 0 1) (-L) := by simp [probReal_univ]
      rw [← hind_val x, ← hconst_int, ← integral_add (hind_int x) (integrable_const _)]
      refine integral_mono (hΦ_int _) ((hind_int x).add (integrable_const _)) fun t ↦ ?_
      dsimp only [Pi.add_apply]
      by_cases ht : t ≤ x
      · simp only [Set.indicator_of_mem (Set.mem_Iic.mpr ht)]
        linarith [cdf_le_one (gaussianReal 0 1) ((x - δ * L - t) / δ),
          cdf_nonneg (gaussianReal 0 1) (-L)]
      · simp only [Set.indicator_of_notMem (show t ∉ Set.Iic x from ht), zero_add]
        exact (cdf (gaussianReal 0 1)).mono (by
          rw [div_le_iff₀ hδ]; linarith [not_le.mp ht])
    have hsm := (abs_sub_le_iff.mp (hsmooth (x - δ * L))).2
    have hsc := (abs_sub_le_iff.mp (hscale (x - δ * L))).2
    have hlip := (abs_sub_le_iff.mp (abs_cdf_gaussianReal_zero_one_sub_le x (x - δ * L))).1
    rw [sub_sub_cancel, abs_of_pos (mul_pos hδ hL)] at hlip
    have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hsmooth 0)
    linarith [hupp, htail_neg, hsm, hsc, hlip, Real.exp_pos (-L ^ 2 / 2), mul_pos hδ hL,
      sq_nonneg δ]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Shell summation inequality** for the fourth-power localization weight
`G(u) = (1 + (u / h)^4)⁻¹`: if `μ.real {ω | |y - X ω| ≤ (r + 1) * h} ≤ a * (r + 3) * h + b` for
every `r : ℕ`, then `∫ (1 + ((y - X ω) / h)^4)⁻¹ ∂μ ≤ 14 * a * h + 4 * b`. -/
theorem integral_inv_one_add_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : StronglyMeasurable X)
    (y : ℝ) {h a b : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hshell : ∀ r : ℕ, μ.real {ω | |y - X ω| ≤ ((r + 1 : ℕ) : ℝ) * h} ≤
      a * ((r + 3 : ℕ) : ℝ) * h + b) :
    ∫ ω, (1 + ((y - X ω) / h) ^ 4)⁻¹ ∂μ ≤ 14 * a * h + 4 * b := by
  have hG_sm : StronglyMeasurable (fun ω ↦ (1 + ((y - X ω) / h) ^ 4)⁻¹) :=
    ((((stronglyMeasurable_const.sub hX).div stronglyMeasurable_const).pow 4).const_add 1).inv₀
  have hG_int : Integrable (fun ω ↦ (1 + ((y - X ω) / h) ^ 4)⁻¹) μ :=
    Integrable.of_bound hG_sm.aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      have hpos : (1 : ℝ) ≤ 1 + ((y - X ω) / h) ^ 4 := by
        linarith [pow_nonneg (sq_nonneg ((y - X ω) / h)) 2,
          show ((y - X ω) / h) ^ 4 = (((y - X ω) / h) ^ 2) ^ 2 by ring]
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact inv_le_one_of_one_le₀ hpos)
  let A : ℕ → Set Ω := fun r ↦ {ω | |y - X ω| ≤ ((r + 1 : ℕ) : ℝ) * h}
  have hA_meas (r : ℕ) : MeasurableSet (A r) :=
    (continuous_abs.comp_stronglyMeasurable (stronglyMeasurable_const.sub hX)).measurable
      measurableSet_Iic
  suffices ∀ R : ℕ, ∫ ω, (1 + ((y - X ω) / h) ^ 4)⁻¹ ∂μ ≤
      14 * a * h + 4 * b + ((R + 1 : ℕ) : ℝ)⁻¹ by
    by_contra hlt; push Not at hlt
    set gap : ℝ := (∫ ω, (1 + ((y - X ω) / h) ^ 4)⁻¹ ∂μ) - (14 * a * h + 4 * b)
    have hgap : 0 < gap := sub_pos.mpr hlt
    obtain ⟨R, hR⟩ := exists_nat_gt gap⁻¹
    have hR1 : gap⁻¹ < ((R + 1 : ℕ) : ℝ) := hR.trans (by exact_mod_cast Nat.lt_succ_self R)
    have hinv : ((R + 1 : ℕ) : ℝ)⁻¹ < gap := by rwa [inv_lt_comm₀ (by positivity) hgap]
    linarith [this R]
  intro R
  let w : ℕ → ℝ := fun r ↦ (1 + (r : ℝ) ^ 4)⁻¹
  have hw_dec (r : ℕ) : w (r + 1) ≤ w r := by
    dsimp only [w]; refine inv_anti₀ (by positivity) ?_
    gcongr; exact Nat.cast_le.mpr (Nat.le_succ r)
  have hpt (ω : Ω) : (1 + ((y - X ω) / h) ^ 4)⁻¹ ≤
      (∑ r ∈ Finset.range (R + 1), (w r - w (r + 1)) * (A r).indicator (fun _ ↦ (1 : ℝ)) ω) +
        w (R + 1) := by
    by_cases hR : ω ∈ A R
    · classical
      let hex : ∃ r, ω ∈ A r := ⟨R, hR⟩
      set r₀ : ℕ := Nat.find hex
      have hr₀_mem : ω ∈ A r₀ := Nat.find_spec hex
      have hr₀_le : r₀ ≤ R := Nat.find_min' hex hR
      have hr₀_lb : (r₀ : ℝ) * h ≤ |y - X ω| := by
        cases hcase : r₀ with
        | zero => simp [abs_nonneg]
        | succ k =>
          have hlt_find : k < Nat.find hex := by omega
          have hnot : ω ∉ A k := Nat.find_min hex hlt_find
          have hgt : ((k + 1 : ℕ) : ℝ) * h < |y - X ω| := lt_of_not_ge hnot
          exact_mod_cast hgt.le
      have hG_le : (1 + ((y - X ω) / h) ^ 4)⁻¹ ≤ w r₀ := by
        dsimp only [w]; refine inv_anti₀ (by positivity) ?_
        have hdiv : (r₀ : ℝ) ≤ |(y - X ω) / h| := by
          rw [abs_div, abs_of_pos hh, le_div_iff₀ hh]; exact hr₀_lb
        have h4 : (r₀ : ℝ) ^ 4 ≤ ((y - X ω) / h) ^ 4 := by
          rw [show ((y - X ω) / h) ^ 4 = |(y - X ω) / h| ^ 4 by
            rw [show |(y - X ω) / h| ^ 4 = (|(y - X ω) / h| ^ 2) ^ 2 by ring, sq_abs]; ring]
          exact pow_le_pow_left₀ (Nat.cast_nonneg r₀) hdiv 4
        linarith
      have hge_mem (r : ℕ) (hr : r₀ ≤ r) : ω ∈ A r := by
        refine (show |y - X ω| ≤ ((r₀ + 1 : ℕ) : ℝ) * h from hr₀_mem).trans
          (mul_le_mul_of_nonneg_right ?_ hh.le)
        exact_mod_cast Nat.succ_le_succ hr
      have hsum_ge : w r₀ - w (R + 1) ≤
          ∑ r ∈ Finset.range (R + 1), (w r - w (r + 1)) * (A r).indicator (fun _ ↦ (1 : ℝ)) ω := by
        calc w r₀ - w (R + 1)
            = ∑ r ∈ Finset.Ico r₀ (R + 1), (w r - w (r + 1)) := by
              rw [Finset.sum_Ico_eq_sub _ (Nat.le_succ_of_le hr₀_le)]
              have ht1 := Finset.sum_range_sub' w (R + 1)
              have ht2 := Finset.sum_range_sub' w r₀
              linarith
          _ = ∑ r ∈ Finset.Ico r₀ (R + 1),
                (w r - w (r + 1)) * (A r).indicator (fun _ ↦ (1 : ℝ)) ω :=
              Finset.sum_congr rfl fun r hr ↦ by
                rw [Set.indicator_of_mem (hge_mem r (Finset.mem_Ico.mp hr).1), mul_one]
          _ ≤ ∑ r ∈ Finset.range (R + 1),
                (w r - w (r + 1)) * (A r).indicator (fun _ ↦ (1 : ℝ)) ω :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ Finset.mem_range.mpr
                (Finset.mem_Ico.mp hr).2) fun r _ _ ↦
                  mul_nonneg (sub_nonneg.mpr (hw_dec r))
                    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      linarith
    · have hgt : ((R + 1 : ℕ) : ℝ) * h < |y - X ω| := lt_of_not_ge hR
      have hdiv : ((R + 1 : ℕ) : ℝ) ≤ |(y - X ω) / h| := by
        rw [abs_div, abs_of_pos hh, le_div_iff₀ hh]; exact hgt.le
      have hG_le : (1 + ((y - X ω) / h) ^ 4)⁻¹ ≤ w (R + 1) := by
        dsimp only [w]; refine inv_anti₀ (by positivity) ?_
        have h4 : ((R + 1 : ℕ) : ℝ) ^ 4 ≤ ((y - X ω) / h) ^ 4 := by
          rw [show ((y - X ω) / h) ^ 4 = |(y - X ω) / h| ^ 4 by
            rw [show |(y - X ω) / h| ^ 4 = (|(y - X ω) / h| ^ 2) ^ 2 by ring, sq_abs]; ring]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv 4
        linarith
      have hsum_nn : 0 ≤ ∑ r ∈ Finset.range (R + 1),
          (w r - w (r + 1)) * (A r).indicator (fun _ ↦ (1 : ℝ)) ω :=
        Finset.sum_nonneg fun r _ ↦
          mul_nonneg (sub_nonneg.mpr (hw_dec r)) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      linarith
  have hterm_int (r : ℕ) :
      Integrable (fun ω ↦ (w r - w (r + 1)) * (A r).indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator (hA_meas r)).const_mul _
  have hint_le : ∫ ω, (1 + ((y - X ω) / h) ^ 4)⁻¹ ∂μ ≤
      (∑ r ∈ Finset.range (R + 1),
        ∫ ω, (w r - w (r + 1)) * (A r).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) + w (R + 1) := by
    have hsum_int : Integrable (fun ω ↦ ∑ r ∈ Finset.range (R + 1),
        (w r - w (r + 1)) * (A r).indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
      integrable_finsetSum (Finset.range (R + 1)) fun r _ ↦ hterm_int r
    have hm := integral_mono hG_int (hsum_int.add (integrable_const (w (R + 1)))) hpt
    simp only [Pi.add_apply] at hm
    have hadd := integral_add (μ := μ) hsum_int (integrable_const (w (R + 1)))
    have hsum_i := integral_finsetSum (μ := μ) (Finset.range (R + 1)) fun r _ ↦ hterm_int r
    have hconst_i : ∫ _ : Ω, w (R + 1) ∂μ = w (R + 1) := by simp [probReal_univ]
    linarith [hm, hadd, hsum_i, hconst_i]
  have hsum_bd : (∑ r ∈ Finset.range (R + 1),
      ∫ ω, (w r - w (r + 1)) * (A r).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) ≤
      14 * a * h + 4 * b := by
    have hterm_eq (r : ℕ) :
        ∫ ω, (w r - w (r + 1)) * (A r).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
          (w r - w (r + 1)) * μ.real (A r) := by
      rw [integral_const_mul, integral_indicator_const _ (hA_meas r), smul_eq_mul, mul_one]
    simp_rw [hterm_eq]
    have hstep : ∑ r ∈ Finset.range (R + 1), (w r - w (r + 1)) * μ.real (A r) ≤
        ∑ r ∈ Finset.range (R + 1), (w r - w (r + 1)) * (a * ((r + 3 : ℕ) : ℝ) * h + b) :=
      Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_left (hshell r) (sub_nonneg.mpr (hw_dec r))
    have hsplit : ∑ r ∈ Finset.range (R + 1), (w r - w (r + 1)) * (a * ((r + 3 : ℕ) : ℝ) * h + b) =
        a * h * (∑ r ∈ Finset.range (R + 1), (w r - w (r + 1)) * ((r + 3 : ℕ) : ℝ)) +
        b * (∑ r ∈ Finset.range (R + 1), (w r - w (r + 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_b : ∑ r ∈ Finset.range (R + 1), (w r - w (r + 1)) ≤ 1 := by
      rw [Finset.sum_range_sub' w (R + 1)]
      have : w 0 = 1 := by norm_num [w]
      have : 0 ≤ w (R + 1) := by dsimp [w]; positivity
      linarith
    have hsum_a : ∑ r ∈ Finset.range (R + 1), (w r - w (r + 1)) * ((r + 3 : ℕ) : ℝ) ≤ 14 := by
      have habel : ∀ N : ℕ, ∑ r ∈ Finset.range N, (w r - w (r + 1)) * ((r + 3 : ℕ) : ℝ) =
          3 * w 0 + (∑ r ∈ Finset.Ico 1 N, w r) - ((N + 2 : ℕ) : ℝ) * w N +
            (if N = 0 then (2 : ℝ) * w 0 - 3 * w 0 else 0) := by
        intro N; induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          cases N with
          | zero => simp; ring
          | succ k =>
            rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
            simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
            push_cast; ring
      have htail_le : ∑ r ∈ Finset.Ico 1 (R + 1), w r ≤ 2 := by
        have h1 : ∀ r : ℕ, 1 ≤ r →
            w r ≤ (1 / ((r : ℝ) * ((r : ℝ) + 1))) + (if r = 1 then 1 / 2 else 0) := by
          intro r hr
          rcases hr.eq_or_lt with rfl | hgt
          · norm_num [w]
          · simp only [show r ≠ 1 by omega, ↓reduceIte, add_zero]
            dsimp only [w]; rw [one_div]; refine inv_anti₀ (by positivity) ?_
            have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hgt
            nlinarith [sq_nonneg ((r : ℝ) - 2)]
        have htel : ∑ r ∈ Finset.Ico 1 (R + 1), (1 / ((r : ℝ) * ((r : ℝ) + 1))) ≤ 1 := by
          have hpar (r : ℕ) (hr : 1 ≤ r) :
              1 / ((r : ℝ) * ((r : ℝ) + 1)) = (r : ℝ)⁻¹ - ((r + 1 : ℕ) : ℝ)⁻¹ := by
            have hr0 : (r : ℝ) ≠ 0 := by positivity
            have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
            push_cast; field_simp [hr0, hr1]; ring
          have heq : ∑ r ∈ Finset.Ico 1 (R + 1), (1 / ((r : ℝ) * ((r : ℝ) + 1))) =
              ∑ r ∈ Finset.Ico 1 (R + 1), ((r : ℝ)⁻¹ - ((r + 1 : ℕ) : ℝ)⁻¹) :=
            Finset.sum_congr rfl fun r hr ↦ hpar r (Finset.mem_Ico.mp hr).1
          rw [heq]
          have hsub : ∀ N : ℕ, ∑ r ∈ Finset.Ico 1 (N + 1), ((r : ℝ)⁻¹ - ((r + 1 : ℕ) : ℝ)⁻¹) =
              1 - ((N + 1 : ℕ) : ℝ)⁻¹ := by
            intro N; induction N with
            | zero => simp
            | succ N ih =>
              rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ N + 1), ih]; ring
          rw [hsub R]; linarith [inv_nonneg.mpr (Nat.cast_nonneg (R + 1) : (0 : ℝ) ≤ _)]
        calc ∑ r ∈ Finset.Ico 1 (R + 1), w r
            ≤ ∑ r ∈ Finset.Ico 1 (R + 1),
                ((1 / ((r : ℝ) * ((r : ℝ) + 1))) + (if r = 1 then (1 / 2 : ℝ) else 0)) :=
              Finset.sum_le_sum fun r hr ↦ h1 r (Finset.mem_Ico.mp hr).1
          _ = (∑ r ∈ Finset.Ico 1 (R + 1), 1 / ((r : ℝ) * ((r : ℝ) + 1))) +
                (∑ r ∈ Finset.Ico 1 (R + 1), if r = 1 then (1 / 2 : ℝ) else 0) :=
              Finset.sum_add_distrib
          _ ≤ 1 + 1 / 2 := by
              refine add_le_add htel ?_
              rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
          _ ≤ 2 := by norm_num
      have h0 := habel (R + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero] at h0
      have hw0 : w 0 = 1 := by norm_num [w]
      have hwR_nn : 0 ≤ ((R + 1 + 2 : ℕ) : ℝ) * w (R + 1) := by dsimp [w]; positivity
      linarith
    have hab1 : a * h * (∑ r ∈ Finset.range (R + 1), (w r - w (r + 1)) * ((r + 3 : ℕ) : ℝ)) ≤
        14 * a * h := by
      have := mul_le_mul_of_nonneg_left hsum_a (mul_nonneg ha hh.le); linarith
    have hab2 : b * (∑ r ∈ Finset.range (R + 1), (w r - w (r + 1))) ≤ 4 * b := by
      have := mul_le_mul_of_nonneg_left hsum_b hb; linarith
    linarith [hstep, hsplit]
  have hwR_le : w (R + 1) ≤ ((R + 1 : ℕ) : ℝ)⁻¹ := by
    dsimp only [w]; refine inv_anti₀ (by positivity) ?_
    have hge1 : (1 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos R
    nlinarith [sq_nonneg (((R + 1 : ℕ) : ℝ) - 1),
      pow_nonneg (Nat.cast_nonneg (R + 1) : (0 : ℝ) ≤ _) 2]
  linarith

private lemma integral_mul_bdd_condExp_eq {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {F X Y : Ω → ℝ} {C : ℝ}
    (hF : StronglyMeasurable[m] F) (hFb : ∀ ω, |F ω| ≤ C) (hX : Integrable X μ)
    (hY : μ[X | m] =ᵐ[μ] Y) :
    Integrable (fun ω ↦ F ω * X ω) μ ∧ ∫ ω, F ω * X ω ∂μ = ∫ ω, F ω * Y ω ∂μ := by
  have hnorm (ω : Ω) : ‖F ω‖ ≤ C := (Real.norm_eq_abs _).trans_le (hFb ω)
  refine ⟨Integrable.bdd_mul hX (hF.mono hm).aestronglyMeasurable (.of_forall hnorm), ?_⟩
  have hpull : μ[fun ω ↦ F ω * X ω | m] =ᵐ[μ] fun ω ↦ F ω * Y ω :=
    (condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) hm hF hX C (.of_forall hnorm)).trans
      (hY.mono fun _ hω ↦ by simp [hω])
  rw [← integral_condExp hm, integral_congr_ae hpull]

/-- **Telescoping Lindeberg–heat bound** for a clean unit-predictable-quadratic-variation
`ε`-bounded martingale difference sequence: for any smoothing width `δ ≥ 4 * ε` (`0 < ε`),
`|∫ Φ((y - S_m) / δ) - Φ(y / √(1 + δ^2))|` is bounded by
`35 * ε * ∑_{j < m} ∫ (v_j / σ_j^3) * exp(-z_j^2 / 8)`. -/
theorem abs_integral_cdf_smooth_sub_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {ℱ : Filtration ℕ mΩ} {d v : ℕ → Ω → ℝ}
    {m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ4 : 4 * ε ≤ δ)
    (hclean : IsCleanUnitQVMartingale m ε ν ℱ d v) (y : ℝ) :
    let S : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ Finset.range j, d i ω
    let R : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ Finset.Ico j m, v i ω
    let σ : ℕ → Ω → ℝ := fun j ω ↦ Real.sqrt (R (j + 1) ω + δ ^ 2)
    |∫ ω, cdf (gaussianReal 0 1) ((y - S m ω) / δ) ∂ν -
      cdf (gaussianReal 0 1) (y / Real.sqrt (1 + δ ^ 2))| ≤
      35 * ε * ∑ j ∈ Finset.range m, ∫ ω,
        (v j ω / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ∂ν := by
  intro S R σ
  rcases (isCleanUnitQVMartingale_iff m ε ν ℱ d v).mp hclean with
    ⟨hd_sm, hd_bdd, hd_cond, hv_sm, hv_bdd, hv_cond, hv_sum⟩
  have hδ : 0 < δ := by linarith
  have hS_sm (j : ℕ) (hj : j ≤ m) : StronglyMeasurable[ℱ j] (S j) :=
    Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      (hd_sm i ((Finset.mem_range.mp hi).trans_le hj)).mono
        (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
  have hR_eq (j : ℕ) (hj : j ≤ m) (ω : Ω) : R j ω = 1 - ∑ i ∈ Finset.range j, v i ω := by
    have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ v i ω) hj
    dsimp only [R]; linarith [hv_sum ω]
  have hR_nn (j : ℕ) (ω : Ω) : 0 ≤ R j ω :=
    Finset.sum_nonneg fun i hi ↦ (hv_bdd i (Finset.mem_Ico.mp hi).2 ω).1
  have hR_step (j : ℕ) (hj : j < m) (ω : Ω) : R j ω = v j ω + R (j + 1) ω := by
    dsimp only [R]; rw [← Finset.sum_Ico_consecutive (f := fun i ↦ v i ω)
      (Nat.le_succ j) (Nat.succ_le_of_lt hj), Nat.Ico_succ_singleton, Finset.sum_singleton]
  have hR1_sm (j : ℕ) (hj : j < m) : StronglyMeasurable[ℱ j] (R (j + 1)) := by
    rw [funext (hR_eq (j + 1) (Nat.succ_le_of_lt hj))]
    let _ : MeasurableSpace Ω := ℱ j
    exact stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      (hv_sm i ((Finset.mem_range.mp hi).trans_le hj)).mono
        (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
  let g : ℕ → Ω → ℝ := fun j ω ↦ cdf (gaussianReal 0 1) ((y - S j ω) / Real.sqrt (R j ω + δ ^ 2))
  have hg_sm (j : ℕ) (hj : j ≤ m) : StronglyMeasurable (g j) := by
    have hR_amb : StronglyMeasurable (R j) := by
      rw [funext (hR_eq j hj)]
      exact stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
        (hv_sm i ((Finset.mem_range.mp hi).trans_le hj)).mono (ℱ.le i))
    have hden_sm : StronglyMeasurable (fun ω ↦ Real.sqrt (R j ω + δ ^ 2)) :=
      Real.continuous_sqrt.comp_stronglyMeasurable (hR_amb.add stronglyMeasurable_const)
    have harg_sm : StronglyMeasurable (fun ω ↦ (y - S j ω) / Real.sqrt (R j ω + δ ^ 2)) :=
      (stronglyMeasurable_const.sub ((hS_sm j hj).mono (ℱ.le j))).div hden_sm
    exact ((cdf (gaussianReal 0 1)).mono.measurable.comp harg_sm.measurable).stronglyMeasurable
  have hg_int (j : ℕ) (hj : j ≤ m) : Integrable (g j) ν :=
    Integrable.of_bound (hg_sm j hj).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
  have hstep (j : ℕ) (hj : j < m) :
      |∫ ω, g (j + 1) ω ∂ν - ∫ ω, g j ω ∂ν| ≤
        35 * ε * ∫ ω, (v j ω / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ∂ν := by
    let t₁ : Ω → ℝ := fun ω ↦ R (j + 1) ω + δ ^ 2
    let z : Ω → ℝ := fun ω ↦ (y - S j ω) / σ j ω
    have ht₁_ge (ω : Ω) : δ ^ 2 ≤ t₁ ω := by dsimp [t₁]; linarith [hR_nn (j + 1) ω]
    have hσ_ge (ω : Ω) : δ ≤ σ j ω := by
      rw [← Real.sqrt_sq hδ.le]; exact Real.sqrt_le_sqrt (ht₁_ge ω)
    have ht₁_sm : StronglyMeasurable[ℱ j] t₁ := by
      let _ : MeasurableSpace Ω := ℱ j; exact (hR1_sm j hj).add stronglyMeasurable_const
    have hσ_sm : StronglyMeasurable[ℱ j] (σ j) :=
      Real.continuous_sqrt.comp_stronglyMeasurable ht₁_sm
    have hz_sm : StronglyMeasurable[ℱ j] z := by
      let _ : MeasurableSpace Ω := ℱ j
      exact (stronglyMeasurable_const.sub (hS_sm j hj.le)).div hσ_sm
    have hφ_cont : Continuous (gaussianPDFReal 0 1) := by
      have heq : gaussianPDFReal 0 1 =
          fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
        ext x; simp [gaussianPDFReal_def]
      rw [heq]; fun_prop
    let F₁ : Ω → ℝ := fun ω ↦ gaussianPDFReal 0 1 (z ω) / σ j ω
    let F₂ : Ω → ℝ := fun ω ↦ ((z ω / 2) * gaussianPDFReal 0 1 (z ω)) / t₁ ω
    let F₃ : Ω → ℝ := fun ω ↦ (1 / σ j ω ^ 3) * Real.exp (-z ω ^ 2 / 8)
    have hF₁_sm : StronglyMeasurable[ℱ j] F₁ := by
      let _ : MeasurableSpace Ω := ℱ j
      exact (hφ_cont.comp_stronglyMeasurable hz_sm).div hσ_sm
    have hF₂_sm : StronglyMeasurable[ℱ j] F₂ := by
      let _ : MeasurableSpace Ω := ℱ j
      exact ((hz_sm.div stronglyMeasurable_const).mul
        (hφ_cont.comp_stronglyMeasurable hz_sm)).div ht₁_sm
    have hF₃_sm : StronglyMeasurable[ℱ j] F₃ := by
      let _ : MeasurableSpace Ω := ℱ j
      exact (stronglyMeasurable_const.div (hσ_sm.pow 3)).mul
        (Real.continuous_exp.comp_stronglyMeasurable
          (((hz_sm.pow 2).neg).div stronglyMeasurable_const))
    have hF₁_bdd (ω : Ω) : |F₁ ω| ≤ δ⁻¹ := by
      dsimp only [F₁]
      have hφ1 : gaussianPDFReal 0 1 (z ω) ≤ 1 :=
        (abs_gaussianPDFReal_zero_one_le (z ω)).trans
          (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (z ω)]))
      rw [abs_div, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _),
        abs_of_pos (hδ.trans_le (hσ_ge ω)), div_le_iff₀ (hδ.trans_le (hσ_ge ω))]
      calc gaussianPDFReal 0 1 (z ω) ≤ 1 := hφ1
        _ = δ⁻¹ * δ := (inv_mul_cancel₀ hδ.ne').symm
        _ ≤ δ⁻¹ * σ j ω := mul_le_mul_of_nonneg_left (hσ_ge ω) (inv_nonneg.mpr hδ.le)
    have hF₂_bdd (ω : Ω) : |F₂ ω| ≤ 5 / δ ^ 2 := by
      dsimp only [F₂]
      have hzφ : |(z ω / 2) * gaussianPDFReal 0 1 (z ω)| ≤ 5 := by
        rw [abs_mul, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
          abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
        have h1 : |z ω| / 2 ≤ 1 + z ω ^ 2 := by nlinarith [sq_nonneg (|z ω| - 1), sq_abs (z ω)]
        calc (|z ω| / 2) * gaussianPDFReal 0 1 (z ω)
            ≤ (1 + z ω ^ 2) * Real.exp (-z ω ^ 2 / 2) :=
              mul_le_mul h1 (abs_gaussianPDFReal_zero_one_le _)
                (gaussianPDFReal_nonneg _ _ _) (by positivity)
          _ ≤ (1 + z ω ^ 2) * Real.exp (-z ω ^ 2 / 4) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by linarith [sq_nonneg (z ω)])) (by positivity)
          _ ≤ 5 := (poly_exp_le_of_nonneg (z ω)).1
      rw [abs_div, abs_of_pos ((sq_pos_of_pos hδ).trans_le (ht₁_ge ω)),
        div_le_iff₀ ((sq_pos_of_pos hδ).trans_le (ht₁_ge ω))]
      calc |(z ω / 2) * gaussianPDFReal 0 1 (z ω)| ≤ 5 := hzφ
        _ = (5 / δ ^ 2) * δ ^ 2 := by field_simp [hδ.ne']
        _ ≤ (5 / δ ^ 2) * t₁ ω := mul_le_mul_of_nonneg_left (ht₁_ge ω) (by positivity)
    have hF₃_bdd (ω : Ω) : |F₃ ω| ≤ (δ ^ 3)⁻¹ := by
      dsimp only [F₃]
      have hexp1 : Real.exp (-z ω ^ 2 / 8) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (z ω)])
      rw [abs_mul, one_div, abs_inv, abs_of_pos (pow_pos (hδ.trans_le (hσ_ge ω)) 3),
        abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (by positivity) hexp1).trans
        (inv_anti₀ (pow_pos hδ 3) (pow_le_pow_left₀ hδ.le (hσ_ge ω) 3))
    have hd_int : Integrable (d j) ν :=
      Integrable.of_bound ((hd_sm j hj).mono (ℱ.le (j + 1))).aestronglyMeasurable ε
        (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hd_bdd j hj ω))
    have hd2_int : Integrable (fun ω ↦ d j ω ^ 2) ν :=
      Integrable.of_bound (((hd_sm j hj).mono (ℱ.le (j + 1))).pow 2).aestronglyMeasurable (ε ^ 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg (d j ω)), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd j hj ω) 2)
    have hv_int : Integrable (v j) ν :=
      Integrable.of_bound ((hv_sm j hj).mono (ℱ.le j)).aestronglyMeasurable (ε ^ 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hv_bdd j hj ω).1]; exact (hv_bdd j hj ω).2)
    have hd2v_cond : ν[fun ω ↦ d j ω ^ 2 - v j ω | ℱ j] =ᵐ[ν] 0 :=
      (condExp_sub hd2_int hv_int (ℱ j)).trans (by
        have hvc := condExp_of_stronglyMeasurable (ℱ.le j) (hv_sm j hj) hv_int
        filter_upwards [hv_cond j hj] with ω hω; simp [Pi.sub_apply, hvc, hω])
    obtain ⟨h1_int, h1_eq⟩ := integral_mul_bdd_condExp_eq (ℱ.le j) hF₁_sm hF₁_bdd hd_int
      (hd_cond j hj)
    obtain ⟨h2_int, h2_eq⟩ := integral_mul_bdd_condExp_eq (ℱ.le j) hF₂_sm hF₂_bdd
      (hd2_int.sub hv_int) hd2v_cond
    obtain ⟨h3d_int, h3_eq⟩ := integral_mul_bdd_condExp_eq (ℱ.le j) hF₃_sm hF₃_bdd hd2_int
      (hv_cond j hj)
    obtain ⟨h3v_int, _⟩ := integral_mul_bdd_condExp_eq (ℱ.le j) hF₃_sm hF₃_bdd hv_int
      Filter.EventuallyEq.rfl
    simp only [Pi.zero_apply, mul_zero, integral_zero] at h1_eq h2_eq
    let lhs_fn : Ω → ℝ := fun ω ↦
      g (j + 1) ω - g j ω + F₁ ω * d j ω + F₂ ω * (d j ω ^ 2 - v j ω)
    let rhs_fn : Ω → ℝ := fun ω ↦
      20 * ε * (F₃ ω * d j ω ^ 2) + 15 * ε * (F₃ ω * v j ω)
    have hlhs_int : Integrable lhs_fn ν :=
      (((hg_int (j + 1) (Nat.succ_le_of_lt hj)).sub (hg_int j hj.le)).add h1_int).add h2_int
    have hrhs_int : Integrable rhs_fn ν :=
      (h3d_int.const_mul (20 * ε)).add (h3v_int.const_mul (15 * ε))
    have hpt (ω : Ω) : |lhs_fn ω| ≤ rhs_fn ω := by
      have ht₁_pos : 0 < t₁ ω := (sq_pos_of_pos hδ).trans_le (ht₁_ge ω)
      have hε_le : ε ≤ Real.sqrt (t₁ ω) / 4 := by
        have := hσ_ge ω; dsimp only [σ] at this; linarith
      have hrem := abs_heat_step_remainder_le (y := y) (S := S j ω) (d := d j ω) (v := v j ω)
        ht₁_pos hε (hd_bdd j hj ω) (hv_bdd j hj ω).1 (hv_bdd j hj ω).2 hε_le
      have heq_l : lhs_fn ω =
          cdf (gaussianReal 0 1) ((y - (S j ω + d j ω)) / Real.sqrt (t₁ ω)) -
            cdf (gaussianReal 0 1) ((y - S j ω) / Real.sqrt (t₁ ω + v j ω)) +
            gaussianPDFReal 0 1 (z ω) * (d j ω / Real.sqrt (t₁ ω)) +
            (z ω / 2) * gaussianPDFReal 0 1 (z ω) * ((d j ω ^ 2 - v j ω) / t₁ ω) := by
        dsimp only [lhs_fn, g, F₁, F₂, z, σ, t₁]
        rw [show S (j + 1) ω = S j ω + d j ω from Finset.sum_range_succ _ j,
          hR_step j hj ω, show v j ω + R (j + 1) ω + δ ^ 2 = R (j + 1) ω + δ ^ 2 + v j ω by ring]
        ring
      have heq_r : rhs_fn ω =
          (20 * (ε * d j ω ^ 2 / Real.sqrt (t₁ ω) ^ 3) +
            15 * (ε * v j ω / Real.sqrt (t₁ ω) ^ 3)) * Real.exp (-z ω ^ 2 / 8) := by
        dsimp only [rhs_fn, F₃, z, σ, t₁]; ring
      rw [heq_l, heq_r]; exact hrem
    have hint_lhs : ∫ ω, lhs_fn ω ∂ν = ∫ ω, g (j + 1) ω ∂ν - ∫ ω, g j ω ∂ν := by
      have ha1 := integral_add
        (((hg_int (j + 1) (Nat.succ_le_of_lt hj)).sub (hg_int j hj.le)).add h1_int) h2_int
      have ha2 := integral_add
        ((hg_int (j + 1) (Nat.succ_le_of_lt hj)).sub (hg_int j hj.le)) h1_int
      have hs := integral_sub (hg_int (j + 1) (Nat.succ_le_of_lt hj)) (hg_int j hj.le)
      simp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2 hs h2_eq
      dsimp only [lhs_fn]; linarith
    have hint_rhs : ∫ ω, rhs_fn ω ∂ν =
        35 * ε * ∫ ω, (v j ω / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ∂ν := by
      have ha := integral_add (h3d_int.const_mul (20 * ε)) (h3v_int.const_mul (15 * ε))
      dsimp only [rhs_fn]
      rw [ha, integral_const_mul, integral_const_mul, h3_eq,
        show 20 * ε * ∫ ω, F₃ ω * v j ω ∂ν + 15 * ε * ∫ ω, F₃ ω * v j ω ∂ν =
          35 * ε * ∫ ω, F₃ ω * v j ω ∂ν by ring]
      congr 1; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [F₃, z]; ring
    calc |∫ ω, g (j + 1) ω ∂ν - ∫ ω, g j ω ∂ν|
        = |∫ ω, lhs_fn ω ∂ν| := by rw [hint_lhs]
      _ ≤ ∫ ω, |lhs_fn ω| ∂ν := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm lhs_fn
      _ ≤ ∫ ω, rhs_fn ω ∂ν := integral_mono hlhs_int.abs hrhs_int hpt
      _ = 35 * ε * ∫ ω, (v j ω / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ∂ν :=
          hint_rhs
  have hg0 : ∫ ω, g 0 ω ∂ν = cdf (gaussianReal 0 1) (y / Real.sqrt (1 + δ ^ 2)) := by
    have heq : g 0 = fun _ ↦ cdf (gaussianReal 0 1) (y / Real.sqrt (1 + δ ^ 2)) := by
      ext ω; simp [g, S, hR_eq 0 (Nat.zero_le m) ω]
    rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hgm : g m = fun ω ↦ cdf (gaussianReal 0 1) ((y - S m ω) / δ) := by
    ext ω; dsimp only [g, R]
    rw [Finset.Ico_self, Finset.sum_empty, zero_add, Real.sqrt_sq hδ.le]
  have htel : ∫ ω, g m ω ∂ν - ∫ ω, g 0 ω ∂ν =
      ∑ j ∈ Finset.range m, (∫ ω, g (j + 1) ω ∂ν - ∫ ω, g j ω ∂ν) :=
    (Finset.sum_range_sub (fun j ↦ ∫ ω, g j ω ∂ν) m).symm
  rw [← hgm, ← hg0, htel]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j hj ↦ hstep j (Finset.mem_range.mp hj)).trans_eq
      (Finset.mul_sum _ _ _).symm)

/-- **Rademacher shell localization bound**: for any sub-unit-QV `ε`-bounded martingale difference
sequence on `Finset.range m` whose remaining quadratic variation `1 - ∑ j < m, v j ω` is bounded
pointwise by `h ^ 2` (`0 < h`), the fourth-power localization weight satisfies
`∫ ω, (1 + ((y - ∑ j < m, d j ω) / h) ^ 4)⁻¹ ∂ν ≤ 42 * h + 12 * bolthausenSup ε`. -/
theorem integral_inv_one_add_pow_four_le_of_pad {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ν : Measure Ω} [IsProbabilityMeasure ν] {ℱ : Filtration ℕ mΩ} {d v : ℕ → Ω → ℝ}
    {m : ℕ} {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h)
    (hd_sm : ∀ j < m, StronglyMeasurable[ℱ (j + 1)] (d j))
    (hd_bdd : ∀ j < m, ∀ ω, |d j ω| ≤ ε) (hd_cond : ∀ j < m, ν[d j | ℱ j] =ᵐ[ν] 0)
    (hv_sm : ∀ j < m, StronglyMeasurable[ℱ j] (v j))
    (hv_bdd : ∀ j < m, ∀ ω, 0 ≤ v j ω ∧ v j ω ≤ ε ^ 2)
    (hv_cond : ∀ j < m, ν[fun ω ↦ d j ω ^ 2 | ℱ j] =ᵐ[ν] v j)
    (hv_sum_le : ∀ ω, ∑ j ∈ Finset.range m, v j ω ≤ 1)
    (hrem_le : ∀ ω, 1 - ∑ j ∈ Finset.range m, v j ω ≤ h ^ 2) (y : ℝ) :
    ∫ ω, (1 + ((y - ∑ j ∈ Finset.range m, d j ω) / h) ^ 4)⁻¹ ∂ν ≤
      42 * h + 12 * bolthausenSup ε := by
  let X : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range m, d j ω
  have hX_sm : StronglyMeasurable X :=
    Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hd_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _)
  obtain ⟨W, hW_sm, hW_mem, hks, hW_var, _⟩ := rademacher_pad_spec hε hd_sm hd_bdd hd_cond
    hv_sm hv_bdd hv_cond hv_sum_le
  have hB_nn : 0 ≤ bolthausenSup ε := bolthausenSup_nonneg ε
  refine (integral_inv_one_add_pow_four_le hX_sm y hh (a := 3) (b := 3 * bolthausenSup ε)
    (by positivity) (by positivity) fun r ↦ ?_).trans_eq (by ring)
  let P2 : Measure (Ω × (ℕ → ℝ)) := ν.prod radInfMeasure
  let S_pad : Ω × (ℕ → ℝ) → ℝ := fun p ↦ X p.1 + W p
  have hSpad_sm : StronglyMeasurable S_pad :=
    (hX_sm.comp_measurable measurable_fst).add hW_sm
  let A : Set Ω := {ω | |y - X ω| ≤ ((r + 1 : ℕ) : ℝ) * h}
  let E : Set (Ω × (ℕ → ℝ)) := {p | p.1 ∈ A ∧ |W p| ≤ 2 * h}
  let F : Set (Ω × (ℕ → ℝ)) := {p | |y - S_pad p| ≤ ((r + 3 : ℕ) : ℝ) * h}
  have hA_meas : MeasurableSet A :=
    (continuous_abs.comp_stronglyMeasurable (stronglyMeasurable_const.sub hX_sm)).measurable
      measurableSet_Iic
  have hE_meas : MeasurableSet E :=
    (hA_meas.preimage measurable_fst).inter
      ((continuous_abs.comp_stronglyMeasurable hW_sm).measurable measurableSet_Iic)
  have hEF : E ⊆ F := fun p ⟨hpA, hpW⟩ ↦ by
    have htri : |y - S_pad p| ≤ |y - X p.1| + |W p| := by
      dsimp only [S_pad]
      rw [show y - (X p.1 + W p) = (y - X p.1) - W p by ring]
      exact abs_sub _ _
    have hpA' : |y - X p.1| ≤ ((r + 1 : ℕ) : ℝ) * h := hpA
    have hpW' : |W p| ≤ 2 * h := hpW
    change |y - S_pad p| ≤ ((r + 3 : ℕ) : ℝ) * h
    push_cast at hpA' ⊢; linarith
  have hW2_prod_int : Integrable (fun p : Ω × (ℕ → ℝ) ↦ W p ^ 2) P2 :=
    (hW_mem.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  have hW_sec_ge : ∀ᵐ ω ∂ν, (3 / 4 : ℝ) ≤ radInfMeasure.real {z | |W (ω, z)| ≤ 2 * h} := by
    filter_upwards [(integrable_prod_iff hW2_prod_int.aestronglyMeasurable).mp hW2_prod_int |>.1]
      with ω hsec_int
    have hsec_sm : StronglyMeasurable (fun z : ℕ → ℝ ↦ W (ω, z)) :=
      hW_sm.comp_measurable (measurable_const.prodMk measurable_id)
    let B_set : Set (ℕ → ℝ) := {z | |W (ω, z)| ≤ 2 * h}
    have hB_meas : MeasurableSet B_set :=
      (continuous_abs.comp_stronglyMeasurable hsec_sm).measurable measurableSet_Iic
    have hsub : B_setᶜ ⊆ {z : ℕ → ℝ | 4 * h ^ 2 ≤ W (ω, z) ^ 2} := fun z hz ↦ by
      have hgt : 2 * h < |W (ω, z)| := lt_of_not_ge hz
      calc 4 * h ^ 2 = (2 * h) ^ 2 := by ring
        _ ≤ |W (ω, z)| ^ 2 := pow_le_pow_left₀ (by positivity) hgt.le 2
        _ = W (ω, z) ^ 2 := sq_abs _
    have hmul : 4 * h ^ 2 * radInfMeasure.real {z : ℕ → ℝ | 4 * h ^ 2 ≤ W (ω, z) ^ 2} ≤
        h ^ 2 :=
      (mul_meas_ge_le_integral_of_nonneg (μ := radInfMeasure) (f := fun z ↦ W (ω, z) ^ 2)
        (.of_forall fun z ↦ sq_nonneg _) hsec_int (4 * h ^ 2)).trans
        ((hW_var ω).trans_le (hrem_le ω))
    have hcomp_le : radInfMeasure.real B_setᶜ ≤ 1 / 4 := by
      refine (measureReal_mono hsub).trans ?_
      have hpos4 : 0 < 4 * h ^ 2 := by positivity
      nlinarith
    have hcompl_eq := probReal_compl_eq_one_sub (μ := radInfMeasure) hB_meas
    linarith
  have hE_ge : (3 / 4 : ℝ) * ν.real A ≤ P2.real E := by
    have hind_int : Integrable (E.indicator (fun _ : Ω × (ℕ → ℝ) ↦ (1 : ℝ))) P2 :=
      (integrable_const (1 : ℝ)).indicator hE_meas
    have hP2E : P2.real E = ∫ p, E.indicator (fun _ ↦ (1 : ℝ)) p ∂P2 := by
      rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_one]
    rw [hP2E, integral_prod _ hind_int]
    have hsec_eq (ω : Ω) : ∫ z, E.indicator (fun _ ↦ (1 : ℝ)) (ω, z) ∂radInfMeasure =
        A.indicator (fun ω' ↦ radInfMeasure.real {z | |W (ω', z)| ≤ 2 * h}) ω := by
      by_cases hω : ω ∈ A
      · have heq : (fun z : ℕ → ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) (ω, z)) =
            {z | |W (ω, z)| ≤ 2 * h}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext z; by_cases hz : |W (ω, z)| ≤ 2 * h <;> simp [E, hω, hz]
        have hm : MeasurableSet {z : ℕ → ℝ | |W (ω, z)| ≤ 2 * h} :=
          (continuous_abs.comp_stronglyMeasurable
            (hW_sm.comp_measurable (measurable_const.prodMk measurable_id))).measurable
            measurableSet_Iic
        rw [heq, Set.indicator_of_mem hω, integral_indicator_const _ hm, smul_eq_mul, mul_one]
      · have heq : (fun z : ℕ → ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) (ω, z)) = fun _ ↦ 0 := by
          ext z; simp [E, hω]
        rw [heq, Set.indicator_of_notMem hω, integral_zero]
    simp_rw [hsec_eq]
    have hlhs_eq : (3 / 4 : ℝ) * ν.real A =
        ∫ ω, A.indicator (fun _ ↦ (3 / 4 : ℝ)) ω ∂ν := by
      rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_comm]
    rw [hlhs_eq]
    refine integral_mono_ae ((integrable_const (3 / 4 : ℝ)).indicator hA_meas)
      (by simpa only [hsec_eq] using hind_int.integral_prod_left) ?_
    filter_upwards [hW_sec_ge] with ω hω
    by_cases hA : ω ∈ A
    · simp [hA, hω]
    · simp [hA]
  have hF_le : P2.real F ≤ 2 * (((r + 3 : ℕ) : ℝ) * h) + 2 * bolthausenSup ε := by
    let δ_r : ℝ := ((r + 3 : ℕ) : ℝ) * h
    have hδr_pos : 0 < δ_r := by dsimp [δ_r]; positivity
    suffices ∀ n : ℕ, P2.real F ≤
        2 * δ_r + ((n + 1 : ℕ) : ℝ)⁻¹ + 2 * bolthausenSup ε by
      by_contra hlt; push Not at hlt
      set gap : ℝ := P2.real F - (2 * δ_r + 2 * bolthausenSup ε)
      have hgap : 0 < gap := sub_pos.mpr hlt
      obtain ⟨n, hn⟩ := exists_nat_gt gap⁻¹
      have hn1 : gap⁻¹ < ((n + 1 : ℕ) : ℝ) := hn.trans (by exact_mod_cast Nat.lt_succ_self n)
      have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ < gap := by rwa [inv_lt_comm₀ (by positivity) hgap]
      linarith [this n]
    intro n
    set η : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
    have hη : 0 < η := by positivity
    let a_lo : ℝ := y - δ_r - η
    let a_hi : ℝ := y + δ_r
    have hF_sub : F ⊆ S_pad ⁻¹' Set.Ioc a_lo a_hi := fun p hp ↦ by
      rcases abs_le.mp (show |y - S_pad p| ≤ δ_r from hp) with ⟨h1, h2⟩
      exact ⟨by dsimp [a_lo]; linarith, by dsimp [a_hi]; linarith⟩
    have hIoc_eq : P2.real (S_pad ⁻¹' Set.Ioc a_lo a_hi) =
        cdf (P2.map S_pad) a_hi - cdf (P2.map S_pad) a_lo := by
      have hle_a : a_lo ≤ a_hi := by dsimp [a_lo, a_hi]; linarith
      have hioc : Set.Ioc a_lo a_hi = Set.Iic a_hi \ Set.Iic a_lo := by
        ext t; simp [Set.mem_Ioc]
      rw [← map_measureReal_apply_of_aemeasurable hSpad_sm.aemeasurable measurableSet_Ioc,
        hioc, measureReal_sdiff (Set.Iic_subset_Iic.mpr hle_a) measurableSet_Iic,
        cdf_eq_real, cdf_eq_real]
    have hks_hi := (abs_sub_le_iff.mp
      (abs_cdf_sub_le_kolmogorovSmirnovDist (P2.map S_pad) (gaussianReal 0 1) a_hi)).1
    have hks_lo := (abs_sub_le_iff.mp
      (abs_cdf_sub_le_kolmogorovSmirnovDist (P2.map S_pad) (gaussianReal 0 1) a_lo)).2
    have hlip := (abs_sub_le_iff.mp (abs_cdf_gaussianReal_zero_one_sub_le a_hi a_lo)).1
    have hdiff_a : |a_hi - a_lo| = 2 * δ_r + η := by
      rw [show a_hi - a_lo = 2 * δ_r + η by dsimp [a_hi, a_lo]; ring, abs_of_pos (by positivity)]
    rw [hdiff_a] at hlip
    have hmono := measureReal_mono (μ := P2) hF_sub
    linarith [hIoc_eq, hks_hi, hks_lo, hlip, hks]
  have hEF_le : P2.real E ≤ P2.real F := measureReal_mono hEF
  have hr_pos : 0 < ((r + 3 : ℕ) : ℝ) * h := by positivity
  linarith

end HeatSmoothing

end ProbabilityTheory

end
