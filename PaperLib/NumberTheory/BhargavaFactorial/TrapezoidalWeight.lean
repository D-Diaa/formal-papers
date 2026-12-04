/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeContinuation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trapezoidal Contour Weights and Bilateral Laplace Bounds

This module defines the piecewise-linear trapezoidal contour weight `Real.trapezoidalContourWeight`
on `[a, d] ⊆ [0, 1]` and proves its continuity, support, exact bilateral Laplace transform,
vertical-strip decay estimates, admissibility for smoothed Mellin--Laplace explicit formulas, and
exponential-weighting bounds on the negative real axis.

## Main declarations

- `Real.trapezoidalContourWeight`, `Real.trapezoidalContourWeight_def`: piecewise-linear
  trapezoidal cutoff equal to `1` on `[b, c]` and supported in `[a, d]`.
- `Real.trapezoidalContourWeight_nonneg`, `Real.trapezoidalContourWeight_le_one`,
  `Real.continuous_trapezoidalContourWeight`, `Real.trapezoidalContourWeight_eq_zero_of_notMem`,
  `Real.trapezoidalContourWeight_eq_one_of_mem`: pointwise bounds, continuity, support, and plateau
  value.
- `Real.bilatLaplace_trapezoidalContourWeight`,
  `Real.re_bilatLaplace_trapezoidalContourWeight_zero_nonneg`,
  `Real.re_bilatLaplace_trapezoidalContourWeight_zero_le`: closed-form bilateral Laplace transform
  for `s ≠ 0` and mass bounds at `s = 0`.
- `Real.norm_bilatLaplace_trapezoidalContourWeight_le_div`,
  `Real.norm_bilatLaplace_trapezoidalContourWeight_le_div_sq`,
  `Real.norm_bilatLaplace_trapezoidalContourWeight_le`,
  `Real.isAdmissibleContourWeight_trapezoidalContourWeight`: `O(|s|⁻¹)` and `O(|s|⁻²)` decay
  bounds and contour-weight admissibility.
- `Real.mul_re_bilatLaplace_trapezoidalContourWeight_neg_le`,
  `Real.le_mul_re_bilatLaplace_trapezoidalContourWeight_neg`: two-sided exponential comparison at
  `-L` for `L > 0`.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti.LFunctions
open scoped Topology

namespace Real

/-- Piecewise-linear trapezoidal contour weight equal to `1` on `[b, c]`, linear on `[a, b]` and
`[c, d]`, and vanishing outside `[a, d]`. -/
def trapezoidalContourWeight (a b c d u : ℝ) : ℝ :=
  max 0 (min 1 (min ((u - a) / (b - a)) ((d - u) / (d - c))))

/-- Definitional expansion of `Real.trapezoidalContourWeight`. -/
theorem trapezoidalContourWeight_def (a b c d u : ℝ) :
    trapezoidalContourWeight a b c d u =
      max 0 (min 1 (min ((u - a) / (b - a)) ((d - u) / (d - c)))) := by rfl

/-- Nonnegativity of `Real.trapezoidalContourWeight`. -/
theorem trapezoidalContourWeight_nonneg (a b c d u : ℝ) :
    0 ≤ trapezoidalContourWeight a b c d u :=
  le_max_left _ _

/-- Upper bound `≤ 1` for `Real.trapezoidalContourWeight`. -/
theorem trapezoidalContourWeight_le_one (a b c d u : ℝ) :
    trapezoidalContourWeight a b c d u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- Continuity of `Real.trapezoidalContourWeight a b c d`. -/
theorem continuous_trapezoidalContourWeight (a b c d : ℝ) :
    Continuous (trapezoidalContourWeight a b c d) := by
  unfold trapezoidalContourWeight; fun_prop

/-- Vanishing of `Real.trapezoidalContourWeight` outside `[a, d]`. -/
theorem trapezoidalContourWeight_eq_zero_of_notMem {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {u : ℝ} (hu : u ∉ Set.Icc a d) : trapezoidalContourWeight a b c d u = 0 :=
  (not_and_or.mp hu).elim
    (fun _ ↦ max_eq_left <| (min_le_right _ _).trans <|
      (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
    (fun _ ↦ max_eq_left <| (min_le_right _ _).trans <|
      (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

/-- Plateau value `1` of `Real.trapezoidalContourWeight` on `[b, c]`. -/
theorem trapezoidalContourWeight_eq_one_of_mem {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {u : ℝ} (hu : u ∈ Set.Icc b c) : trapezoidalContourWeight a b c d u = 1 := by
  rw [trapezoidalContourWeight, min_eq_left (le_min ((one_le_div (by linarith)).mpr
    (by linarith [hu.1])) ((one_le_div (by linarith)).mpr (by linarith [hu.2]))),
    max_eq_right zero_le_one]

private lemma intervalIntegral_trapezoidalContourWeight_linear {a b c d p q : ℝ} (α β : ℝ)
    {s : ℂ} (hs : s ≠ 0) (hpq : p ≤ q)
    (hlin : ∀ u ∈ Set.Icc p q, trapezoidalContourWeight a b c d u = α * u + β) :
    ∫ u in p..q, (trapezoidalContourWeight a b c d u : ℂ) * Complex.exp (-s * (u : ℂ)) =
      (-((α * (q : ℂ) + β) / s + α / s ^ 2) * Complex.exp (-s * (q : ℂ))) -
      (-((α * (p : ℂ) + β) / s + α / s ^ 2) * Complex.exp (-s * (p : ℂ))) := by
  rw [intervalIntegral.integral_congr (g := fun u : ℝ ↦ ((α * u + β : ℝ) : ℂ) *
    Complex.exp (-s * (u : ℂ))) fun u hu ↦ by rw [Set.uIcc_of_le hpq] at hu; rw [hlin u hu]]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦
    -((α * (x : ℂ) + β) / s + α / s ^ 2) * Complex.exp (-s * (x : ℂ))) (fun u _ ↦
      (((((Complex.ofRealCLM.hasDerivAt.const_mul (α : ℂ)).add_const (β : ℂ)).div_const
        s).add_const ((α : ℂ) / s ^ 2)).fun_neg.mul
          ((Complex.ofRealCLM.hasDerivAt.const_mul (-s)).cexp (x := u))).congr_deriv (by
            push_cast; simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
            linear_combination Complex.exp (-s * ↑u) *
              (by field_simp [hs]; ring : -(↑α / s) +
                -((↑α * ↑u + ↑β) / s + ↑α / s ^ 2) * (-s) = ↑α * ↑u + ↑β)))
    ((by fun_prop : Continuous fun u : ℝ ↦
      ((α * u + β : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ))).intervalIntegrable p q)

private lemma hasCompactSupport_trapezoidalContourWeight_mul {a b c d : ℝ} {β : Type*} [Zero β]
    (hab : a < b) (hcd : c < d) (g : ℝ → ℝ → β) (hg : ∀ u, g 0 u = 0) :
    HasCompactSupport fun u : ℝ ↦ g (trapezoidalContourWeight a b c d u) u :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := d)) fun u hu ↦
    by_contra fun hn ↦ Function.mem_support.mp hu
      (by rw [trapezoidalContourWeight_eq_zero_of_notMem hab hcd hn, hg])

/-- Closed-form bilateral Laplace transform of `Real.trapezoidalContourWeight` for `s ≠ 0`. -/
theorem bilatLaplace_trapezoidalContourWeight {a b c d : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) {s : ℂ} (hs : s ≠ 0) :
    bilatLaplace (trapezoidalContourWeight a b c d) s =
      ((Complex.exp (-s * (a : ℂ)) - Complex.exp (-s * (b : ℂ))) / ((b - a : ℝ) : ℂ) -
      (Complex.exp (-s * (c : ℂ)) - Complex.exp (-s * (d : ℂ))) / ((d - c : ℝ) : ℂ)) /
        s ^ 2 := by
  have hint : MeasureTheory.Integrable
      fun u : ℝ ↦ (trapezoidalContourWeight a b c d u : ℂ) * Complex.exp (-s * (u : ℂ)) :=
    ((Complex.continuous_ofReal.comp (continuous_trapezoidalContourWeight a b c d)).mul
      (Continuous.cexp (continuous_const.mul
        Complex.continuous_ofReal))).integrable_of_hasCompactSupport
      (hasCompactSupport_trapezoidalContourWeight_mul hab hcd
        (fun x u ↦ (x : ℂ) * Complex.exp (-s * (u : ℂ))) fun _ ↦ by simp)
  have h1 : ((b : ℂ) - a) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith))
  have h2 : ((d : ℂ) - c) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith))
  have hi1 := intervalIntegral_trapezoidalContourWeight_linear (a := a) (b := b) (c := c) (d := d)
    (1 / (b - a)) (-a / (b - a)) hs hab.le fun u hu ↦ by
      rw [trapezoidalContourWeight, min_eq_left (((div_le_one (by linarith)).mpr
        (by linarith [hu.2])).trans ((one_le_div (by linarith)).mpr (by linarith [hu.2]))),
        min_eq_right ((div_le_one (by linarith)).mpr (by linarith [hu.2])),
        max_eq_right (div_nonneg (by linarith [hu.1]) (by linarith))]; ring
  have hi2 := intervalIntegral_trapezoidalContourWeight_linear (a := a) (b := b) (c := c) (d := d)
    0 1 hs hbc.le fun u hu ↦ by rw [trapezoidalContourWeight_eq_one_of_mem hab hcd hu]; ring
  have hi3 := intervalIntegral_trapezoidalContourWeight_linear (a := a) (b := b) (c := c) (d := d)
    (-1 / (d - c)) (d / (d - c)) hs hcd.le fun u hu ↦ by
      rw [trapezoidalContourWeight, min_eq_right (((div_le_one (by linarith)).mpr
        (by linarith [hu.1])).trans ((one_le_div (by linarith)).mpr (by linarith [hu.1]))),
        min_eq_right ((div_le_one (by linarith)).mpr (by linarith [hu.1])),
        max_eq_right (div_nonneg (by linarith [hu.2]) (by linarith))]; ring
  rw [bilatLaplace_def, ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun u hu ↦ by simp [trapezoidalContourWeight_eq_zero_of_notMem hab hcd hu]),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith :
      a ≤ d), ← intervalIntegral.integral_add_adjacent_intervals hint.intervalIntegrable
      hint.intervalIntegrable, ← intervalIntegral.integral_add_adjacent_intervals
      hint.intervalIntegrable hint.intervalIntegrable, hi1, hi2, hi3]
  push_cast; field_simp [hs, h1, h2]; ring

private lemma norm_exp_neg_mul_le {s : ℂ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖Complex.exp (-s * (u : ℂ))‖ ≤ exp (max (-s).re 0) := by
  rw [Complex.norm_exp, show (-s * (u : ℂ)).re = (-s).re * u by simp]
  exact exp_le_exp.mpr <| (le_total (-s).re 0).elim
    (fun h ↦ (mul_nonpos_of_nonpos_of_nonneg h hu0).trans (le_max_right _ _))
    (fun h ↦ (mul_le_of_le_one_right h hu1).trans (le_max_left _ _))

private lemma norm_bilatLaplace_trapezoidalContourWeight_of_seg {a b c d : ℝ} (ha0 : 0 ≤ a)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd1 : d ≤ 1) {s : ℂ} (hs : s ≠ 0)
    (F : ℝ → ℝ → ℝ) (hseg : ∀ {p q : ℝ}, 0 ≤ p → p < q → q ≤ 1 →
      ‖(Complex.exp (-s * (p : ℂ)) - Complex.exp (-s * (q : ℂ))) /
        ((q - p : ℝ) : ℂ)‖ ≤ F p q) :
    ‖bilatLaplace (trapezoidalContourWeight a b c d) s‖ ≤ (F a b + F c d) / ‖s‖ ^ 2 := by
  rw [bilatLaplace_trapezoidalContourWeight hab hbc hcd hs, norm_div, norm_pow]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add
    (hseg ha0 hab (by linarith)) (hseg (by linarith) hcd hd1))) (sq_nonneg _)

/-- `O(|s|⁻¹)` vertical-strip bound on `bilatLaplace (Real.trapezoidalContourWeight a b c d) s`. -/
theorem norm_bilatLaplace_trapezoidalContourWeight_le_div {a b c d : ℝ} (ha0 : 0 ≤ a)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd1 : d ≤ 1) {s : ℂ} (hs : s ≠ 0) :
    ‖bilatLaplace (trapezoidalContourWeight a b c d) s‖ ≤ 2 * exp (max (-s).re 0) / ‖s‖ := by
  set M : ℝ := exp (max (-s).re 0)
  refine (norm_bilatLaplace_trapezoidalContourWeight_of_seg ha0 hab hbc hcd hd1 hs
    (fun _ _ ↦ ‖s‖ * M) fun {p q} hp0 hpq hq1 ↦ ?_).trans_eq
    (by field_simp [(norm_pos_iff.mpr hs).ne']; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ by
    simpa [mul_comm] using (Complex.ofRealCLM.hasDerivAt.const_mul (-s)).cexp) ((by fun_prop :
      Continuous fun u : ℝ ↦ -s * Complex.exp (-s * (u : ℂ))).intervalIntegrable p q)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hsub : Complex.exp (-s * (p : ℂ)) - Complex.exp (-s * (q : ℂ)) =
      s * ∫ u in p..q, Complex.exp (-s * (u : ℂ)) := by
    rw [neg_mul s, neg_mul s]; linear_combination hftc
  have hint : ‖∫ u in p..q, Complex.exp (-s * (u : ℂ))‖ ≤ M * (q - p) := by
    simpa [abs_of_pos (by linarith : 0 < q - p)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q)
        (f := fun u : ℝ ↦ Complex.exp (-s * (u : ℂ))) fun u hu ↦ by
          rw [Set.uIoc_of_le hpq.le] at hu
          exact norm_exp_neg_mul_le (hp0.trans hu.1.le) (hu.2.trans hq1)
  rw [hsub, norm_div, norm_mul, Complex.norm_real, norm_of_nonneg (by linarith),
    div_le_iff₀ (by linarith)]
  exact (mul_le_mul_of_nonneg_left hint (norm_nonneg s)).trans_eq (by ring)

/-- `O(|s|⁻²)` vertical-strip bound on `bilatLaplace (Real.trapezoidalContourWeight a b c d) s`. -/
theorem norm_bilatLaplace_trapezoidalContourWeight_le_div_sq {a b c d : ℝ} (ha0 : 0 ≤ a)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd1 : d ≤ 1) {s : ℂ} (hs : s ≠ 0) :
    ‖bilatLaplace (trapezoidalContourWeight a b c d) s‖ ≤
      (2 / (b - a) + 2 / (d - c)) * exp (max (-s).re 0) / ‖s‖ ^ 2 :=
  (norm_bilatLaplace_trapezoidalContourWeight_of_seg ha0 hab hbc hcd hd1 hs
    (fun p q ↦ 2 / (q - p) * exp (max (-s).re 0)) fun {p q} hp0 hpq hq1 ↦ by
      rw [norm_div, Complex.norm_real, norm_of_nonneg (by linarith)]
      exact (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add
        (norm_exp_neg_mul_le hp0 (hpq.le.trans hq1))
        (norm_exp_neg_mul_le (hp0.trans hpq.le) hq1))) (by linarith)).trans_eq (by ring)).trans_eq
    (by ring)

/-- Uniform bound on `‖bilatLaplace (Real.trapezoidalContourWeight a b c d) s‖` for all `s`. -/
theorem norm_bilatLaplace_trapezoidalContourWeight_le {a b c d : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hcd : c < d) (hd1 : d ≤ 1) (s : ℂ) :
    ‖bilatLaplace (trapezoidalContourWeight a b c d) s‖ ≤ exp (max (-s).re 0) := by
  set M : ℝ := exp (max (-s).re 0); rw [bilatLaplace_def]
  refine (MeasureTheory.norm_integral_le_of_norm_le ((ContinuousOn.integrableOn_Icc (by fun_prop :
    ContinuousOn (fun _ : ℝ ↦ M) (Set.Icc 0 1))).integrable_indicator measurableSet_Icc)
    (Eventually.of_forall fun u ↦ ?_)).trans_eq (by
      rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
        smul_eq_mul, volume_real_Icc_of_le zero_le_one, sub_zero, one_mul])
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hu, norm_mul, Complex.norm_real,
      norm_of_nonneg (trapezoidalContourWeight_nonneg _ _ _ _ _)]
    exact (mul_le_mul (trapezoidalContourWeight_le_one _ _ _ _ _) (norm_exp_neg_mul_le hu.1 hu.2)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
  · simp [trapezoidalContourWeight_eq_zero_of_notMem hab hcd fun h ↦
      hu ⟨ha0.trans h.1, h.2.trans hd1⟩, hu]

/-- Admissibility of `Real.trapezoidalContourWeight a b c d` for the Mellin--Laplace explicit
formula whenever `0 ≤ a < b < c < d ≤ 1`. -/
theorem isAdmissibleContourWeight_trapezoidalContourWeight {a b c d : ℝ} (ha0 : 0 ≤ a)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd1 : d ≤ 1) :
    IsAdmissibleContourWeight (trapezoidalContourWeight a b c d) := by
  rw [isAdmissibleContourWeight_iff]
  refine ⟨continuous_trapezoidalContourWeight a b c d, fun _ hu ↦
    trapezoidalContourWeight_eq_zero_of_notMem hab hcd fun h ↦ hu ⟨ha0.trans h.1, h.2.trans hd1⟩,
    4 * (2 / (b - a) + 2 / (d - c) + 1) * exp 2, by positivity, fun s hs ↦ ?_⟩
  have hre := abs_le.mp hs
  have hM : exp (max (-s).re 0) ≤ exp 2 :=
    exp_le_exp.mpr (max_le (by simp; linarith) (by norm_num))
  by_cases hnorm : 1 ≤ ‖s‖
  · exact (norm_bilatLaplace_trapezoidalContourWeight_le_div_sq ha0 hab hbc hcd hd1
      (fun (h : s = 0) ↦ by rw [h, norm_zero] at hnorm; norm_num at hnorm)).trans
      ((div_le_div₀ (by positivity) (mul_le_mul (le_add_of_nonneg_right zero_le_one) hM
        (exp_nonneg _) (by positivity)) (by positivity)
        (by nlinarith : (1 + ‖s‖) ^ 2 / 4 ≤ ‖s‖ ^ 2)).trans_eq (by field_simp))
  · push Not at hnorm
    exact ((norm_bilatLaplace_trapezoidalContourWeight_le ha0 hab hcd hd1 s).trans hM).trans <|
      (by nlinarith [exp_pos 2, show 0 < 2 / (b - a) + 2 / (d - c) by positivity] :
        exp 2 ≤ (4 * (2 / (b - a) + 2 / (d - c) + 1) * exp 2) / 4).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [norm_nonneg s]))

private lemma integrable_trapezoidalContourWeight_mul_exp {a b c d L : ℝ} (hab : a < b)
    (hcd : c < d) :
    MeasureTheory.Integrable fun u : ℝ ↦ trapezoidalContourWeight a b c d u * exp (L * u) :=
  ((continuous_trapezoidalContourWeight a b c d).mul (continuous_exp.comp
    (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
    (hasCompactSupport_trapezoidalContourWeight_mul hab hcd (fun x u ↦ x * exp (L * u))
      fun _ ↦ by simp)

private lemma re_bilatLaplace_neg_eq_integral {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (L : ℝ) : (bilatLaplace (trapezoidalContourWeight a b c d) (-(L : ℂ))).re =
      ∫ u : ℝ, trapezoidalContourWeight a b c d u * exp (L * u) := by
  rw [bilatLaplace_def, show (fun u : ℝ ↦ (trapezoidalContourWeight a b c d u : ℂ) *
      Complex.exp (-(-(L : ℂ)) * (u : ℂ))) = fun u : ℝ ↦ Complex.ofRealCLM
        (trapezoidalContourWeight a b c d u * exp (L * u)) by ext u; simp [Complex.ofReal_exp],
    Complex.ofRealCLM.integral_comp_comm
      (integrable_trapezoidalContourWeight_mul_exp (L := L) hab hcd),
    Complex.ofRealCLM_apply, Complex.ofReal_re]

/-- Nonnegativity of `(bilatLaplace (Real.trapezoidalContourWeight a b c d) 0).re`. -/
theorem re_bilatLaplace_trapezoidalContourWeight_zero_nonneg {a b c d : ℝ} (hab : a < b)
    (hcd : c < d) : 0 ≤ (bilatLaplace (trapezoidalContourWeight a b c d) 0).re := by
  have hre := re_bilatLaplace_neg_eq_integral hab hcd 0
  simp only [neg_zero, Complex.ofReal_zero, zero_mul, exp_zero, mul_one] at hre
  exact hre ▸ MeasureTheory.integral_nonneg fun u ↦ trapezoidalContourWeight_nonneg _ _ _ _ u

/-- Support-length upper bound `(bilatLaplace (Real.trapezoidalContourWeight a b c d) 0).re ≤ d - a`
when `a ≤ d`. -/
theorem re_bilatLaplace_trapezoidalContourWeight_zero_le {a b c d : ℝ} (hab : a < b)
    (hcd : c < d) (had : a ≤ d) :
    (bilatLaplace (trapezoidalContourWeight a b c d) 0).re ≤ d - a := by
  have hre := re_bilatLaplace_neg_eq_integral hab hcd 0
  have hint : MeasureTheory.Integrable fun u : ℝ ↦ trapezoidalContourWeight a b c d u := by
    simpa using integrable_trapezoidalContourWeight_mul_exp (L := 0) hab hcd
  simp only [neg_zero, Complex.ofReal_zero, zero_mul, exp_zero, mul_one] at hre
  rw [hre, ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun u hu ↦ trapezoidalContourWeight_eq_zero_of_notMem hab hcd hu)]
  refine (MeasureTheory.setIntegral_mono_on hint.integrableOn
    (MeasureTheory.integrableOn_const (hs := by simp))
    measurableSet_Icc fun u _ ↦ trapezoidalContourWeight_le_one _ _ _ _ _).trans_eq ?_
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, volume_real_Icc_of_le had]

private lemma exp_mul_intervalIntegral {p q L : ℝ} (hL : 0 < L) :
    ∫ u in p..q, exp (L * u) = (exp (L * q) - exp (L * p)) / L := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ (((hasDerivAt_id u).const_mul
    L).exp.div_const L).congr_deriv (by simp [hL.ne'])) ((by fun_prop : Continuous fun u : ℝ ↦
      exp (L * u)).intervalIntegrable p q)]; simp only [id_eq]; ring

/-- Upper exponential-weighting bound for `L * (bilatLaplace w (-L)).re`. -/
theorem mul_re_bilatLaplace_trapezoidalContourWeight_neg_le {a b c d L : ℝ} (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hL : 0 < L) :
    L * (bilatLaplace (trapezoidalContourWeight a b c d) (-(L : ℂ))).re ≤
      exp (L * d) - exp (L * a) := by
  rw [re_bilatLaplace_neg_eq_integral hab hcd,
    ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun u hu ↦ by simp [trapezoidalContourWeight_eq_zero_of_notMem hab hcd hu]),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith :
      a ≤ d)]
  exact (mul_le_mul_of_nonneg_left ((intervalIntegral.integral_mono_on (by linarith)
    (integrable_trapezoidalContourWeight_mul_exp (L := L) hab hcd).intervalIntegrable
    ((by fun_prop : Continuous fun u : ℝ ↦ exp (L * u)).intervalIntegrable a d)
    fun u _ ↦ mul_le_of_le_one_left (exp_nonneg _)
      (trapezoidalContourWeight_le_one _ _ _ _ _)).trans_eq
    (exp_mul_intervalIntegral hL)) hL.le).trans_eq (mul_div_cancel₀ _ hL.ne')

/-- Lower exponential-weighting bound for `L * (bilatLaplace w (-L)).re`. -/
theorem le_mul_re_bilatLaplace_trapezoidalContourWeight_neg {a b c d L : ℝ} (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hL : 0 < L) :
    exp (L * c) - exp (L * b) ≤
      L * (bilatLaplace (trapezoidalContourWeight a b c d) (-(L : ℂ))).re := by
  have hicc : ∫ u in Set.Icc b c, trapezoidalContourWeight a b c d u * exp (L * u) =
      ∫ u in b..c, exp (L * u) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hbc.le]
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hbc.le] at hu
      rw [trapezoidalContourWeight_eq_one_of_mem hab hcd hu, one_mul]
  rw [re_bilatLaplace_neg_eq_integral hab hcd]
  exact (mul_div_cancel₀ _ hL.ne').symm.trans_le (mul_le_mul_of_nonneg_left
    ((exp_mul_intervalIntegral hL) ▸ hicc ▸ MeasureTheory.setIntegral_le_integral
      (s := Set.Icc b c) (integrable_trapezoidalContourWeight_mul_exp (L := L) hab hcd)
      (Eventually.of_forall fun u ↦ mul_nonneg (trapezoidalContourWeight_nonneg _ _ _ _ _)
        (exp_nonneg _))) hL.le)

end Real
