module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ClassFieldHecke.ArtinCharacter
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeZeroExplicit
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Orthogonality
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Auxiliary Analytic and Explicit-Formula Bounds for Effective Abelian Chebotarev

Reusable analytic, tent-weight, prime-power, zero-count, and contour bounds for
`PaperLib.NumberTheory.ClassFieldHecke.AbelianChebotarev`.

## Main declarations

- `NumberField.Chebotarev.re_bilatLaplace_tent_neg_ge`,
  `NumberField.Chebotarev.re_bilatLaplace_tent_neg_sub_ge`: tent-weight Laplace lower bounds.
- `NumberField.Chebotarev.lhs_character_sum_re_le`: character-weighted explicit-formula LHS bound.
- `NumberField.Chebotarev.sum_nonExc_zeros_finset_le`: non-exceptional critical-strip zero bound.
- `NumberField.Chebotarev.contour_and_origin_norm_le`: origin and `Re s = -1/2` contour bound.
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField Set
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators NumberField nonZeroDivisors Topology

namespace NumberField.Chebotarev

/-! ### 1. Elementary analytic, tent-weight, and integral bounds -/

section AnalyticHelpers

private lemma tentContourWeight_nonneg (u : ℝ) : 0 ≤ tentContourWeight u := by
  rw [tentContourWeight_def]; exact le_max_left _ _

private lemma tentContourWeight_le_one (u : ℝ) : tentContourWeight u ≤ 1 := by
  rw [tentContourWeight_def]; exact max_le zero_le_one (by linarith [abs_nonneg (2 * u - 1)])

private lemma tentContourWeight_eq_zero_of_notMem {u : ℝ} (hu : u ∉ Icc (0 : ℝ) 1) :
    tentContourWeight u = 0 :=
  ((isAdmissibleContourWeight_iff _).mp isAdmissibleContourWeight_tentContourWeight).2.1 u hu

private lemma continuous_tentWeight : Continuous tentContourWeight :=
  ((isAdmissibleContourWeight_iff _).mp isAdmissibleContourWeight_tentContourWeight).1

private lemma one_sub_exp_neg_ge_half_min {y : ℝ} (hy : 0 ≤ y) :
    (1 / 2 : ℝ) * min 1 y ≤ 1 - Real.exp (-y) := by
  have hinv : Real.exp (-y) ≤ (1 + y)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp y])
  have hsub : y / (1 + y) ≤ 1 - Real.exp (-y) := by
    have : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp [show (1 : ℝ) + y ≠ 0 by linarith]; ring
    linarith
  refine le_trans ?_ hsub; rw [le_div_iff₀ (by linarith)]
  rcases le_total 1 y with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; nlinarith

private lemma bilatLaplace_tent_neg_ofReal (a : ℝ) :
    bilatLaplace tentContourWeight (-(a : ℂ)) =
      Complex.ofReal (∫ u in (0 : ℝ)..1, tentContourWeight u * Real.exp (a * u)) := by
  rw [bilatLaplace_def]
  have hfun : (fun u : ℝ ↦ (tentContourWeight u : ℂ) * Complex.exp (-(-(a : ℂ)) * (u : ℂ))) =
      fun u : ℝ ↦ ((tentContourWeight u * Real.exp (a * u) : ℝ) : ℂ) := by
    funext u; simp [Complex.ofReal_mul, Complex.ofReal_exp]
  rw [hfun]
  refine (integral_ofReal (𝕜 := ℂ)
    (f := fun u : ℝ ↦ tentContourWeight u * Real.exp (a * u))).trans ?_
  rw [intervalIntegral.integral_of_le zero_le_one]
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (0 : ℝ) 1)
      fun u hu ↦ by simp [tentContourWeight_eq_zero_of_notMem hu],
    integral_Icc_eq_integral_Ioc]

private lemma integral_tent_exp_half_one_ge {a : ℝ} (ha : 6 ≤ a) :
    (Real.exp (-1) / 2) * (Real.exp a / a ^ 2) ≤
      ∫ u in (1 / 2 : ℝ)..1, tentContourWeight u * Real.exp (a * u) := by
  have ha_pos : 0 < a := by linarith
  let g : ℝ → ℝ := fun u ↦ tentContourWeight u * Real.exp (a * u)
  have hcont : Continuous g := continuous_tentWeight.mul (by fun_prop)
  set p : ℝ := 1 - 1 / a; set q : ℝ := 1 - 1 / (2 * a)
  have hp_ge : (1 / 2 : ℝ) ≤ p := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ a)]
  have hpq : p ≤ q := by linarith [one_div_le_one_div_of_le ha_pos (by linarith : a ≤ 2 * a)]
  have hq_le : q ≤ 1 := by dsimp only [q]; linarith [show (0 : ℝ) < 1 / (2 * a) by positivity]
  have hsplit : ∫ u in (1 / 2 : ℝ)..1, g u =
      (∫ u in (1 / 2 : ℝ)..p, g u) + (∫ u in p..q, g u) + (∫ u in q..1, g u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _)]
  have hnn (u₁ u₂ : ℝ) (h : u₁ ≤ u₂) : 0 ≤ ∫ u in u₁..u₂, g u :=
    intervalIntegral.integral_nonneg h fun u _ ↦
      mul_nonneg (tentContourWeight_nonneg u) (Real.exp_pos _).le
  have hconst : ∫ _u in p..q, (1 / a) * Real.exp (a - 1) =
      (Real.exp (-1) / 2) * (Real.exp a / a ^ 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show q - p = 1 / (2 * a) by dsimp only [p, q]; field_simp [ha_pos.ne']; ring,
      show Real.exp (a - 1) = Real.exp a * Real.exp (-1) by rw [← Real.exp_add]; ring_nf]
    field_simp [ha_pos.ne']
  have hmid : (Real.exp (-1) / 2) * (Real.exp a / a ^ 2) ≤ ∫ u in p..q, g u := by
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hpq intervalIntegrable_const
      (hcont.intervalIntegrable _ _) fun u hu ↦ mul_le_mul ?_ ?_ (Real.exp_pos _).le
      (tentContourWeight_nonneg u)
    · rw [tentContourWeight_def, abs_of_nonneg (by linarith [hu.1, hp_ge] : 0 ≤ 2 * u - 1),
        max_eq_right (by linarith [hu.2, hq_le] : (0 : ℝ) ≤ 1 - (2 * u - 1))]
      have : 1 / a = 2 * (1 - q) := by dsimp only [q]; field_simp [ha_pos.ne']; ring
      linarith [hu.2]
    · exact Real.exp_le_exp.mpr (by
        have : a - 1 = a * p := by dsimp only [p]; field_simp [ha_pos.ne']
        nlinarith [hu.1])
  change _ ≤ ∫ u in (1 / 2 : ℝ)..1, g u
  linarith [hnn (1 / 2) p hp_ge, hnn q 1 hq_le]

/-- Lower bound on the real part of the bilateral Laplace transform of `tentContourWeight` at `-a`
for `a ≥ 6`. -/
public theorem re_bilatLaplace_tent_neg_ge {a : ℝ} (ha : 6 ≤ a) :
    (Real.exp (-1) / 2) * (Real.exp a / a ^ 2) ≤
      (bilatLaplace tentContourWeight (-(a : ℂ))).re := by
  rw [bilatLaplace_tent_neg_ofReal, Complex.ofReal_re]
  have hint : Continuous (fun u : ℝ ↦ tentContourWeight u * Real.exp (a * u)) :=
    continuous_tentWeight.mul (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
    (hint.intervalIntegrable _ _) (hint.intervalIntegrable _ _)]
  have h0 : 0 ≤ ∫ u in (0 : ℝ)..(1 / 2 : ℝ), tentContourWeight u * Real.exp (a * u) :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦
      mul_nonneg (tentContourWeight_nonneg u) (Real.exp_pos _).le
  linarith [integral_tent_exp_half_one_ge ha]

/-- Lower bound on the difference of bilateral Laplace transforms of `tentContourWeight` at `-a`
and `-β * a` for `a ≥ 6` and `0 < β < 1`. -/
public theorem re_bilatLaplace_tent_neg_sub_ge {a β : ℝ} (ha : 6 ≤ a) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (Real.exp (-1) / 8) * (Real.exp a / a ^ 2) * min 1 ((1 - β) * a) ≤
      (bilatLaplace tentContourWeight (-(a : ℂ))).re -
        (bilatLaplace tentContourWeight (-((β * a : ℝ) : ℂ))).re := by
  rw [bilatLaplace_tent_neg_ofReal, bilatLaplace_tent_neg_ofReal, Complex.ofReal_re,
    Complex.ofReal_re]
  have hint1 : Continuous (fun u : ℝ ↦ tentContourWeight u * Real.exp (a * u)) :=
    continuous_tentWeight.mul (by fun_prop)
  have hint2 : Continuous (fun u : ℝ ↦ tentContourWeight u * Real.exp (β * a * u)) :=
    continuous_tentWeight.mul (by fun_prop)
  have hintd : Continuous (fun u : ℝ ↦
      tentContourWeight u * Real.exp (a * u) - tentContourWeight u * Real.exp (β * a * u)) :=
    hint1.sub hint2
  rw [← intervalIntegral.integral_sub (hint1.intervalIntegrable _ _) (hint2.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
      (hintd.intervalIntegrable _ _) (hintd.intervalIntegrable _ _)]
  have h1βa : 0 < (1 - β) * a := mul_pos (by linarith) (by linarith)
  have hfirst : 0 ≤ ∫ u in (0 : ℝ)..(1 / 2 : ℝ),
      (tentContourWeight u * Real.exp (a * u) - tentContourWeight u * Real.exp (β * a * u)) :=
    intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦ by
      nlinarith [tentContourWeight_nonneg u,
        Real.exp_le_exp.mpr (by nlinarith [hu.1, h1βa] : β * a * u ≤ a * u)]
  set c : ℝ := (1 / 4 : ℝ) * min 1 ((1 - β) * a)
  have hsecond : c * ∫ u in (1 / 2 : ℝ)..1, tentContourWeight u * Real.exp (a * u) ≤
      ∫ u in (1 / 2 : ℝ)..1,
        (tentContourWeight u * Real.exp (a * u) - tentContourWeight u * Real.exp (β * a * u)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((hint1.intervalIntegrable _ _).const_mul c) (hintd.intervalIntegrable _ _) fun u hu ↦ ?_
    have hexp_diff : Real.exp (a * u) - Real.exp (β * a * u) =
        Real.exp (a * u) * (1 - Real.exp (-((1 - β) * a * u))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hmin : c ≤ 1 - Real.exp (-((1 - β) * a * u)) := by
      have h1 := one_sub_exp_neg_ge_half_min (y := (1 - β) * a * u) (by nlinarith [hu.1])
      have h2 : (1 / 2 : ℝ) * min 1 ((1 - β) * a) ≤ min 1 ((1 - β) * a * u) :=
        le_min (by linarith [min_le_left (1 : ℝ) ((1 - β) * a)])
          (by nlinarith [hu.1, min_le_right (1 : ℝ) ((1 - β) * a)])
      dsimp only [c]; linarith
    have hle := mul_le_mul_of_nonneg_right hmin
      (mul_nonneg (tentContourWeight_nonneg u) (Real.exp_pos (a * u)).le)
    calc c * (tentContourWeight u * Real.exp (a * u)) ≤ _ := hle
      _ = tentContourWeight u * (Real.exp (a * u) * (1 - Real.exp (-((1 - β) * a * u)))) := by ring
      _ = _ := by rw [← hexp_diff]; ring
  have hge := mul_le_mul_of_nonneg_left (integral_tent_exp_half_one_ge ha)
    (mul_nonneg (by norm_num) (le_min zero_le_one h1βa.le) : 0 ≤ c)
  dsimp only [c] at hge hsecond ⊢; linarith

/-- Nonnegativity of `(bilatLaplace tentContourWeight (-a)).re` for real `a`. -/
public theorem bilatLaplace_tent_neg_ofReal_nonneg (a : ℝ) :
    0 ≤ (bilatLaplace tentContourWeight (-(a : ℂ))).re := by
  rw [bilatLaplace_tent_neg_ofReal, Complex.ofReal_re]
  exact intervalIntegral.integral_nonneg zero_le_one fun u _ ↦
    mul_nonneg (tentContourWeight_nonneg u) (Real.exp_pos _).le

/-- Vanishing of `(bilatLaplace tentContourWeight (-a)).im` for real `a`. -/
public theorem bilatLaplace_tent_neg_ofReal_im (a : ℝ) :
    (bilatLaplace tentContourWeight (-(a : ℂ))).im = 0 := by
  rw [bilatLaplace_tent_neg_ofReal, Complex.ofReal_im]

private lemma norm_bilatLaplace_tent_neg_le_exp {z : ℂ} (hz : 0 ≤ z.re) :
    ‖bilatLaplace tentContourWeight (-z)‖ ≤ Real.exp z.re := by
  rw [bilatLaplace_def]
  refine (norm_integral_le_of_norm_le
    ((integrableOn_const (s := Icc (0 : ℝ) 1) (C := Real.exp z.re)
        (hs := by simp)).integrable_indicator measurableSet_Icc)
    (Eventually.of_forall fun u ↦ ?_)).trans_eq
    (by rw [integral_indicator measurableSet_Icc, setIntegral_const]; simp)
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hu, neg_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (tentContourWeight_nonneg u), Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (mul_le_mul (tentContourWeight_le_one u)
      (Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])) (Real.exp_pos _).le zero_le_one).trans_eq
      (one_mul _)
  · rw [Set.indicator_of_notMem hu, tentContourWeight_eq_zero_of_notMem hu]; simp

private lemma norm_tent_num_le {w : ℂ} {M : ℝ} (h1 : 1 ≤ M)
    (he1 : ‖Complex.exp (w / 2)‖ ≤ M) (he2 : ‖Complex.exp w‖ ≤ M) :
    ‖2 - 4 * Complex.exp (w / 2) + 2 * Complex.exp w‖ ≤ 8 * M := by
  have ha := norm_add_le (2 - 4 * Complex.exp (w / 2)) (2 * Complex.exp w)
  have hb := norm_sub_le (2 : ℂ) (4 * Complex.exp (w / 2))
  simp only [norm_mul, Complex.norm_ofNat] at ha hb; linarith

private lemma norm_bilatLaplace_tent_neg_le_div_norm_sq {z : ℂ} (hz : 0 < z.re) :
    ‖bilatLaplace tentContourWeight (-z)‖ ≤ 8 * Real.exp z.re / ‖z‖ ^ 2 := by
  have hz0 : -z ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [bilatLaplace_tentContourWeight hz0, norm_div, norm_pow, norm_neg]
  refine div_le_div_of_nonneg_right (norm_tent_num_le (Real.one_le_exp hz.le) ?_ ?_) (sq_nonneg _)
  · rw [neg_neg, Complex.norm_exp]; exact Real.exp_le_exp.mpr (by simp; linarith)
  · rw [neg_neg, Complex.norm_exp]

private lemma norm_bilatLaplace_tent_zero_le : ‖bilatLaplace tentContourWeight 0‖ ≤ 1 := by
  simpa using norm_bilatLaplace_tent_neg_le_exp (z := 0) (by simp)

private lemma norm_bilatLaplace_tent_half_line_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖bilatLaplace tentContourWeight (-(-1 / 2 + (t : ℂ) * Complex.I) * (a : ℂ))‖ ≤
      8 / (a ^ 2 * (1 / 4 + t ^ 2)) := by
  set s : ℂ := -(-1 / 2 + (t : ℂ) * Complex.I) * (a : ℂ)
  have hs_re : s.re = a / 2 := by dsimp only [s]; simp; ring
  have hs_sq : ‖s‖ ^ 2 = a ^ 2 * (1 / 4 + t ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply, hs_re,
      show s.im = -(t * a) by dsimp only [s]; simp]; ring
  have hs0 : s ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [hs_re] at this; simp at this; linarith
  rw [bilatLaplace_tentContourWeight hs0, norm_div, norm_pow, hs_sq, show (8 : ℝ) = 8 * 1 by ring]
  refine div_le_div_of_nonneg_right (norm_tent_num_le le_rfl ?_ ?_) (by positivity)
  · rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr (by simp [hs_re]; linarith)
  · rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr (by simp [hs_re]; linarith)

private lemma log_le_four_rpow_quarter {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (1 / 4 : ℝ))
  rw [Real.log_rpow hu] at h1; linarith

private lemma integrable_one_add_abs_rpow_neg_three_halves :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
  have hIoc : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-(3 / 2 : ℝ))) (Ioc 0 1) :=
    ((continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
      Or.inl (show (1 : ℝ) + x ≠ 0 by linarith [hx.1])).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hIoi1 : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-(3 / 2 : ℝ))) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (c := 1) (by norm_num)
      (by norm_num)).mono' (((continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
        Or.inl (show (1 : ℝ) + x ≠ 0 by linarith [Set.mem_Ioi.mp hx])).aestronglyMeasurable
          measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := Set.mem_Ioi.mp ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have hIoi : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-(3 / 2 : ℝ))) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi1
  have hpos : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ (-(3 / 2 : ℝ))) (Ioi 0) :=
    hIoi.congr_fun (fun t ht ↦ by dsimp only; rw [abs_of_pos (Set.mem_Ioi.mp ht)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ (-(3 / 2 : ℝ))) (Iic 0) := by
    refine ((by simpa using hIoi.comp_neg : IntegrableOn (fun t : ℝ ↦ (1 + (-t)) ^ (-(3 / 2 : ℝ)))
      (Iio 0)).congr_set_ae Iio_ae_eq_Iic.symm).congr_fun (fun t ht ↦ ?_) measurableSet_Iic
    dsimp only; rw [abs_of_nonpos (Set.mem_Iic.mp ht)]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hneg.union hpos

private lemma log_abs_add_three_div_quarter_add_sq_le (t : ℝ) :
    Real.log (|t| + 3) / (1 / 4 + t ^ 2) ≤ 32 * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  have ht := abs_nonneg t; have h1t : 0 < 1 + |t| := by linarith
  have hden : (1 / 8 : ℝ) * (1 + |t|) ^ 2 ≤ 1 / 4 + t ^ 2 := by
    nlinarith [sq_abs t, sq_nonneg (1 - |t|)]
  have hlog : Real.log (|t| + 3) ≤ 4 * (1 + |t|) ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < |t| + 3))
    rw [Real.log_sqrt (by linarith)] at h1
    have hsq : Real.sqrt (|t| + 3) ≤ 2 * (1 + |t|) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt (|t| + 3) ≤ Real.sqrt (4 * (1 + |t|)) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt (1 + |t|) := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith
  have hrpow : (1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2 = (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast (1 + |t|) 2, ← Real.rpow_sub h1t]; norm_num
  calc _ ≤ (4 * (1 + |t|) ^ (1 / 2 : ℝ)) / ((1 / 8 : ℝ) * (1 + |t|) ^ 2) :=
        div_le_div₀ (by positivity) hlog (by positivity) hden
    _ = 32 * ((1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2) := by field_simp [h1t.ne']; ring
    _ = _ := by rw [hrpow]

private lemma inv_quarter_add_sq_le (t : ℝ) :
    1 / (1 / 4 + t ^ 2) ≤ 8 * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  have ht := abs_nonneg t
  have hden : (1 / 8 : ℝ) * (1 + |t|) ^ 2 ≤ 1 / 4 + t ^ 2 := by
    nlinarith [sq_abs t, sq_nonneg (1 - |t|)]
  calc _ ≤ 1 / ((1 / 8 : ℝ) * (1 + |t|) ^ 2) := div_le_div₀ zero_le_one le_rfl (by positivity) hden
    _ = 8 * (1 + |t|) ^ (-(2 : ℝ)) := by rw [Real.rpow_neg (by linarith), Real.rpow_two]; field_simp
    _ ≤ 8 * (1 + |t|) ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num)

private lemma summable_succ_rpow_neg_three_halves :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
  ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
    Nat.succ_injective).congr fun k ↦ by
    simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _), Nat.succ_eq_add_one]

private lemma sum_range_exp_neg_half_le (N : ℕ) :
    ∑ k ∈ Finset.range N, Real.exp (-((k : ℝ) / 2)) ≤ 3 := by
  set r : ℝ := Real.exp (-(1 / 2 : ℝ))
  have hr_le : r ≤ 2 / 3 := by
    have h2 : Real.exp (-(1 / 2 : ℝ)) ≤ (3 / 2 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)])
    linarith
  simp_rw [show ∀ k : ℕ, Real.exp (-((k : ℝ) / 2)) = r ^ k from fun k ↦ by
    dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring]
  have hle := (summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)).sum_le_tsum
    (Finset.range N) (fun _ _ ↦ pow_nonneg (Real.exp_pos _).le _)
  rw [tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)] at hle
  exact hle.trans ((inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith))

/-- Absorbs an exponential-linear factor `A * exp (B * u)` into `exp (α * u ^ 2)` for sufficiently
large `u ≥ 1`. -/
public theorem exp_quad_le {A B α u : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hu1 : 1 ≤ u) (huB : 2 * B / α ≤ u) (huK : 2 * Real.log A / α ≤ u) :
    A * Real.exp (B * u) ≤ Real.exp (α * u ^ 2) := by
  rw [← Real.exp_log hA, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have h1 := (div_le_iff₀ hα).mp huB; have h2 := (div_le_iff₀ hα).mp huK
  have hu2 : u ≤ u ^ 2 := by nlinarith
  nlinarith

end AnalyticHelpers

/-! ### 2. Prime counting, prime-power bounds, and character-weighted explicit formula LHS -/

section PrimeCountingHelpers

/-- Trivial upper bound on the number of prime ideals of `K` with norm at most `B`. -/
public theorem card_primesLE_le (K : Type) [Field K] [NumberField K] (B : ℕ) :
    ((TauCeti.primesLE K (B : ℝ)).card : ℝ) ≤ (Module.finrank ℚ K : ℝ) * (B : ℝ) := by
  classical
  have hmaps : ∀ v ∈ TauCeti.primesLE K (B : ℝ),
      TauCeti.rationalPrimeBelow v ∈ Finset.Icc 1 B := fun v hv ↦ by
    rw [TauCeti.mem_normLE_natCast] at hv
    have hp_le : TauCeti.rationalPrimeBelow v ≤ Ideal.absNorm v.asIdeal := by
      simpa using TauCeti.rationalPrimeBelow_pow_le_absNorm (𝔭 := v) (n := 1)
        (Ideal.inertiaDeg_pos _ _)
    exact Finset.mem_Icc.mpr ⟨(TauCeti.prime_rationalPrimeBelow v).pos, hp_le.trans hv⟩
  have hcard : (TauCeti.primesLE K (B : ℝ)).card ≤ Module.finrank ℚ K * B := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact (Finset.sum_le_sum fun m _ ↦
      TauCeti.card_filter_rationalPrimeBelow_le_finrank _ m).trans_eq
      (by simp [Nat.card_Icc, mul_comm])
  exact_mod_cast hcard

private lemma card_support_modulus_le (K : Type) [Field K] [NumberField K] (𝔪 : Modulus K) :
    (𝔪.support.card : ℝ) ≤ (Module.finrank ℚ K : ℝ) * (Ideal.absNorm 𝔪.finitePart : ℝ) := by
  have hsub : 𝔪.support ⊆ TauCeti.primesLE K (Ideal.absNorm 𝔪.finitePart : ℝ) := fun v hv ↦ by
    rw [TauCeti.mem_normLE_natCast]
    obtain ⟨J, hJ⟩ := (Modulus.mem_support_iff 𝔪 v).mp hv
    exact Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_bot⟩)
      ⟨Ideal.absNorm J, by rw [hJ, map_mul]⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_primesLE_le K _)

/-- Any finite-group character into `ℂˣ` takes values of norm `1`. -/
public theorem norm_inv_galoisChar_eq_one {G : Type*} [Group G] [Finite G]
    (χ : G →* ℂˣ) (g : G) : ‖(((χ g)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
  have hfin : IsOfFinOrder g⁻¹ := isOfFinOrder_of_finite g⁻¹
  have h1 : (((χ g)⁻¹ : ℂˣ) : ℂ) ^ orderOf g⁻¹ = 1 := by
    rw [← map_inv, ← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one,
      Units.val_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hfin.orderOf_pos.ne').mp
    (by rw [← norm_pow, h1, norm_one])

open scoped IsMulCommutative in
/-- The number of linear characters of an abelian Galois group `Gal(F / K)` equals `[F : K]`. -/
public theorem card_galoisChar_eq_finrank_real {K F : Type}
    [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F] :
    (Fintype.card ((F ≃ₐ[K] F) →* ℂˣ) : ℝ) = (Module.finrank K F : ℝ) := by
  classical
  have : NeZero ((Monoid.exponent (F ≃ₐ[K] F) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have h : (∑ χ : (F ≃ₐ[K] F) →* ℂˣ, (((χ 1)⁻¹ : ℂˣ) : ℂ) * ((χ 1 : ℂˣ) : ℂ)) =
      if (1 : F ≃ₐ[K] F) = 1 then (Nat.card (F ≃ₐ[K] F) : ℂ) else 0 :=
    CommGroup.sum_inv_mul_monoidHom_apply_eq_ite _ _
  simp only [map_one, inv_one, Units.val_one, mul_one, ↓reduceIte, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at h
  have hre := congrArg Complex.re h
  simp only [Complex.natCast_re] at hre
  rw [hre, IsGalois.card_aut_eq_finrank]

private lemma norm_vonMangoldt_prim_le {K : Type} [Field K] [NumberField K]
    (ψ : PrimitiveRayClassCharacter K) (A : (Ideal (𝓞 K))⁰) :
    ‖ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction.vonMangoldtTransform A‖ ≤
      Real.log (Ideal.absNorm (A : Ideal (𝓞 K))) := by
  set fn := ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  by_cases h0 : fn.vonMangoldtTransform A = 0
  · rw [h0, norm_zero]
    exact Real.log_nonneg (Nat.one_le_cast.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A))
  · obtain ⟨I, k, hI_prime, hk_pos, hIk⟩ :=
      ((IdealArithmeticFunction.vonMangoldtTransform_ne_zero_iff fn).mp h0).1
    set P0 : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI_prime.ne_zero⟩
    have hA_eq : A = P0 ^ k := Subtype.ext (by simp [P0, hIk])
    rw [hA_eq, IdealArithmeticFunction.vonMangoldtTransform_apply_prime_pow fn hI_prime hk_pos,
      norm_mul]
    have hI_pos : 0 < Ideal.absNorm I := Ideal.absNorm_pos_of_nonZeroDivisors P0
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm I) := Real.log_nonneg (Nat.one_le_cast.mpr hI_pos)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn]
    have hI_le : Ideal.absNorm I ≤ Ideal.absNorm ((P0 ^ k : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) := by
      rw [show ((P0 ^ k : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = I ^ k by simp [P0], map_pow]
      exact Nat.le_self_pow hk_pos.ne' _
    refine ((mul_le_mul_of_nonneg_right (by
        dsimp only [fn]; rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
        exact ψ.character.toUnitaryIdealWeight.norm_le_one _) hlog_nn).trans_eq (one_mul _)).trans
      (Real.log_le_log (Nat.cast_pos.mpr hI_pos) (Nat.cast_le.mpr hI_le))

private lemma card_nonDegOne_primePowers_le (K : Type) [Field K] [NumberField K]
    {x : ℝ} (hx : 2 ≤ x) :
    let nonDegOne : Finset ((Ideal (𝓞 K))⁰) := by
      classical
      exact (TauCeti.idealsLE K x).filter fun A ↦
        IsPrimePow (A : Ideal (𝓞 K)) ∧
          ¬ ((A : Ideal (𝓞 K)).IsPrime ∧ (Ideal.absNorm (A : Ideal (𝓞 K))).Prime)
    (nonDegOne.card : ℝ) ≤ 2 * (Module.finrank ℚ K : ℝ) * Real.sqrt x * Real.log x := by
  classical
  intro nonDegOne
  set B : ℕ := Nat.floor (Real.sqrt x); set Kmax : ℕ := Nat.floor (2 * Real.log x)
  set Pbox : Finset (HeightOneSpectrum (𝓞 K)) :=
    (TauCeti.primesLE K x).filter (fun v ↦ TauCeti.rationalPrimeBelow v ≤ B)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hinj : ∀ A ∈ nonDegOne, ∃ pk ∈ Pbox ×ˢ Finset.Icc 1 Kmax,
      (A : Ideal (𝓞 K)) = pk.1.asIdeal ^ pk.2 := fun A hA ↦ by
    obtain ⟨hA_le, ⟨I, k, hI_prime, hk_pos, hIk⟩, hnot_deg1⟩ := Finset.mem_filter.mp hA
    rw [TauCeti.mem_normLE] at hA_le
    have : I.IsPrime := Ideal.isPrime_of_prime hI_prime
    let v : HeightOneSpectrum (𝓞 K) := ⟨I, ‹I.IsPrime›, hI_prime.ne_zero⟩
    have hv_norm : Ideal.absNorm (A : Ideal (𝓞 K)) = Ideal.absNorm v.asIdeal ^ k := by
      rw [← hIk, map_pow]
    have hp_le_N : TauCeti.rationalPrimeBelow v ≤ Ideal.absNorm v.asIdeal := by
      simpa using TauCeti.rationalPrimeBelow_pow_le_absNorm (𝔭 := v) (n := 1)
        (Ideal.inertiaDeg_pos _ _)
    have hv_le_x : (Ideal.absNorm v.asIdeal : ℝ) ≤ x :=
      (Nat.cast_le.mpr (by rw [hv_norm]; exact Nat.le_self_pow hk_pos.ne' _)).trans hA_le
    have hp_sq : (TauCeti.rationalPrimeBelow v : ℝ) ^ 2 ≤ x := by
      by_cases hk1 : k = 1
      · have hNp : ¬ (Ideal.absNorm v.asIdeal).Prime := fun hpr ↦
          hnot_deg1 ⟨by rw [← hIk, hk1, pow_one]; exact v.isPrime,
            by rw [hv_norm, hk1, pow_one]; exact hpr⟩
        have hsq := TauCeti.rationalPrimeBelow_pow_le_absNorm (TauCeti.mem_higherDegreePrimes.mp
          ((TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm (𝔭 := v)).mpr hNp))
        exact (by exact_mod_cast hsq : (TauCeti.rationalPrimeBelow v : ℝ) ^ 2 ≤
          Ideal.absNorm v.asIdeal).trans hv_le_x
      · have hsq : TauCeti.rationalPrimeBelow v ^ 2 ≤ Ideal.absNorm (A : Ideal (𝓞 K)) := by
          rw [hv_norm]; exact (Nat.pow_le_pow_left hp_le_N 2).trans
            (Nat.pow_le_pow_right
              (lt_of_lt_of_le (TauCeti.prime_rationalPrimeBelow v).pos hp_le_N) (by omega))
        exact (by exact_mod_cast hsq : (TauCeti.rationalPrimeBelow v : ℝ) ^ 2 ≤
          Ideal.absNorm (A : Ideal (𝓞 K))).trans hA_le
    have hp_le_B : TauCeti.rationalPrimeBelow v ≤ B := Nat.le_floor <| by
      rw [← Real.sqrt_sq (Nat.cast_nonneg (TauCeti.rationalPrimeBelow v))]
      exact Real.sqrt_le_sqrt hp_sq
    have hk_le : k ≤ Kmax := by
      have h2k : (2 : ℝ) ^ k ≤ x :=
        (pow_le_pow_left₀ (by norm_num) (by
          exact_mod_cast (TauCeti.prime_rationalPrimeBelow v).two_le.trans hp_le_N) k).trans
          ((by rw [hv_norm]; push_cast; rfl :
            (Ideal.absNorm v.asIdeal : ℝ) ^ k = Ideal.absNorm (A : Ideal (𝓞 K))).trans_le hA_le)
      have hlog : (k : ℝ) * Real.log 2 ≤ Real.log x := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2k
      exact Nat.le_floor (by nlinarith)
    exact ⟨(v, k), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨(TauCeti.mem_normLE _).mpr hv_le_x, hp_le_B⟩, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩⟩, hIk.symm⟩
  choose f hf_mem hf_eq using hinj
  have hcard_le : nonDegOne.card ≤ Pbox.card * Kmax := by
    have h1 : nonDegOne.card = (nonDegOne.attach.image fun A ↦ f A.1 A.2).card := by
      rw [Finset.card_image_of_injOn, Finset.card_attach]
      intro A₁ _ A₂ _ heq; dsimp only at heq
      have h := hf_eq A₁.1 A₁.2; rw [heq] at h
      exact Subtype.ext (Subtype.ext (h.trans (hf_eq A₂.1 A₂.2).symm))
    have hsub : (nonDegOne.attach.image fun A ↦ f A.1 A.2) ⊆ Pbox ×ˢ Finset.Icc 1 Kmax := by
      intro pk hpk; obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hpk; exact hf_mem A.1 A.2
    rw [h1]; simpa [Finset.card_product, Nat.card_Icc] using Finset.card_le_card hsub
  have hPbox_card : Pbox.card ≤ Module.finrank ℚ K * B := by
    rw [Finset.card_eq_sum_card_fiberwise (f := TauCeti.rationalPrimeBelow) (t := Finset.Icc 1 B)
      fun v hv ↦ Finset.mem_Icc.mpr ⟨(TauCeti.prime_rationalPrimeBelow v).pos,
        (Finset.mem_filter.mp hv).2⟩]
    exact (Finset.sum_le_sum fun m _ ↦
      TauCeti.card_filter_rationalPrimeBelow_le_finrank _ m).trans_eq
      (by simp [Nat.card_Icc, mul_comm])
  have hnat : nonDegOne.card ≤ Module.finrank ℚ K * B * Kmax :=
    hcard_le.trans (Nat.mul_le_mul_right _ hPbox_card)
  calc (nonDegOne.card : ℝ) ≤ (Module.finrank ℚ K : ℝ) * (B : ℝ) * (Kmax : ℝ) := by
        exact_mod_cast hnat
    _ ≤ (Module.finrank ℚ K : ℝ) * Real.sqrt x * (2 * Real.log x) := by
        gcongr
        · exact Nat.floor_le (Real.sqrt_nonneg x)
        · exact Nat.floor_le (by positivity)
    _ = 2 * (Module.finrank ℚ K : ℝ) * Real.sqrt x * Real.log x := by ring

private abbrev primVM {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsAbelianGalois K F] (ψ : (F ≃ₐ[K] F) →* ℂˣ) :
    IdealArithmeticFunction K :=
  (primitiveArtinCharacter K F ψ).character.toUnitaryIdealWeight.toIdealArithmeticFunction
    |>.vonMangoldtTransform

private lemma finsum_rayClassLogDerivCoeff_tent_eq_sum_idealsLE
    {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsAbelianGalois K F]
    {𝔪 : Modulus K} (h𝔪 : IsAdmissibleModulus K F 𝔪)
    (ψ : (F ≃ₐ[K] F) →* ℂˣ) {x : ℝ} (hx : 2 ≤ x) :
    (∑ᶠ n : ℕ, rayClassLogDerivCoeff (artinRayClassCharacter h𝔪 ψ) n *
        (tentContourWeight (Real.log (n : ℝ) / Real.log x) : ℂ)) =
      ∑ A ∈ TauCeti.idealsLE K x, primVM ψ A *
        (tentContourWeight (Real.log (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / Real.log x) : ℂ) := by
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  set M : ℕ := Nat.floor x
  have hsupp : Function.support (fun n : ℕ ↦
      rayClassLogDerivCoeff (artinRayClassCharacter h𝔪 ψ) n *
        (tentContourWeight (Real.log (n : ℝ) / Real.log x) : ℂ)) ⊆
      (Finset.Icc 1 M : Set ℕ) := fun n hn ↦ by
    rw [Function.mem_support] at hn; rw [Finset.mem_coe, Finset.mem_Icc]
    have hn0 : n ≠ 0 := by
      rintro rfl; exact hn (by simp [isAdmissibleContourWeight_tentContourWeight.apply_zero])
    have hmem : Real.log (n : ℝ) / Real.log x ∈ Icc (0 : ℝ) 1 := by
      by_contra hnot; exact hn (by simp [tentContourWeight_eq_zero_of_notMem hnot])
    refine ⟨Nat.pos_of_ne_zero hn0, Nat.le_floor ?_⟩
    rw [← Real.exp_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)),
      ← Real.exp_log (show (0 : ℝ) < x by linarith)]
    exact Real.exp_le_exp.mpr ((div_le_iff₀ hlogx).mp hmem.2 |>.trans_eq (one_mul _))
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  simp_rw [show ∀ n, rayClassLogDerivCoeff (artinRayClassCharacter h𝔪 ψ) n =
      ∑ A ∈ TauCeti.normFiber K n, primVM ψ A from fun n ↦ by
    rw [rayClassLogDerivCoeff_def, of_artinRayClassCharacter h𝔪 ψ,
      TauCeti.normCoeff_eq_sum_normFiber], Finset.sum_mul]
  trans ∑ n ∈ Finset.Icc 1 M, ∑ A ∈ TauCeti.normFiber K n, primVM ψ A *
      (tentContourWeight (Real.log (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / Real.log x) : ℂ)
  · exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun A hA ↦ by
      rw [(TauCeti.mem_normFiber K).mp hA]
  · rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext A
      simp only [Finset.mem_biUnion, Finset.mem_Icc, TauCeti.mem_normFiber, TauCeti.mem_normLE]
      exact ⟨fun ⟨_, ⟨_, hnM⟩, hAn⟩ ↦
          hAn ▸ (Nat.cast_le.mpr hnM).trans (Nat.floor_le (by linarith)),
        fun hAx ↦ ⟨Ideal.absNorm (A : Ideal (𝓞 K)),
          ⟨Ideal.absNorm_pos_of_nonZeroDivisors A, Nat.le_floor hAx⟩, rfl⟩⟩
    · intro n₁ _ n₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro A hA₁ hA₂
      exact hne (((TauCeti.mem_normFiber K).mp hA₁).symm.trans ((TauCeti.mem_normFiber K).mp hA₂))

open scoped IsMulCommutative in
private lemma re_inv_log_sum_char_box_le {K F : Type}
    [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F]
    (σ : F ≃ₐ[K] F) {x : ℝ} (hx : 2 ≤ x) {box : Finset ((Ideal (𝓞 K))⁰)}
    (hbox : box ⊆ TauCeti.idealsLE K x) :
    ((Real.log x : ℂ)⁻¹ *
      ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) * ∑ A ∈ box, primVM ψ A *
        (tentContourWeight
          (Real.log (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / Real.log x) : ℂ)).re ≤
      (Module.finrank K F : ℝ) * (box.card : ℝ) := by
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  calc ((Real.log x : ℂ)⁻¹ * _).re
      ≤ (Real.log x)⁻¹ * ‖∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) * ∑ A ∈ box, _‖ :=
        (Complex.re_le_norm _).trans_eq (by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogx_pos])
    _ ≤ (Real.log x)⁻¹ * ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, ∑ A ∈ box, Real.log x := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ _ ↦ ?_))
          (inv_nonneg.mpr hlogx_pos.le)
        rw [norm_mul, norm_inv_galoisChar_eq_one, one_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A hA ↦ ?_)
        have hAx := (TauCeti.mem_normLE _).mp (hbox hA)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (tentContourWeight_nonneg _)]
        exact ((mul_le_mul (norm_vonMangoldt_prim_le _ A) (tentContourWeight_le_one _)
          (tentContourWeight_nonneg _) (Real.log_nonneg (Nat.one_le_cast.mpr
            (Ideal.absNorm_pos_of_nonZeroDivisors A)))).trans_eq (mul_one _)).trans
          (Real.log_le_log (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)) hAx)
    _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
          card_galoisChar_eq_finrank_real]; field_simp [hlogx_pos.ne']

open scoped IsMulCommutative in
/-- Upper bound on the real part of the tent-weighted character sum over ideal norms in terms of
degree-one unramified Frobenius primes, ramified primes, and higher prime powers. -/
public theorem lhs_character_sum_re_le {K F : Type}
    [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F]
    {𝔪 : Modulus K} (h𝔪 : IsAdmissibleModulus K F 𝔪) (σ : F ≃ₐ[K] F) {x : ℝ} (hx : 2 ≤ x) :
    ((Real.log x : ℂ)⁻¹ *
      ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) *
        ∑ᶠ n : ℕ, rayClassLogDerivCoeff (artinRayClassCharacter h𝔪 ψ) n *
          (tentContourWeight (Real.log (n : ℝ) / Real.log x) : ℂ)).re ≤
      (Module.finrank K F : ℝ) *
        ({𝔮 : HeightOneSpectrum (𝓞 K) |
          𝔮 ∈ frobeniusPrimeSet K F (ConjClasses.mk σ) ∧ 𝔮 ∉ 𝔪.support ∧
          Nat.Prime (Ideal.absNorm 𝔮.asIdeal) ∧ (Ideal.absNorm 𝔮.asIdeal : ℝ) ≤ x}.ncard : ℝ) +
      (Module.finrank K F : ℝ) * (Module.finrank ℚ K : ℝ) * (Ideal.absNorm 𝔪.finitePart : ℝ) +
      2 * (Module.finrank K F : ℝ) * (Module.finrank ℚ K : ℝ) * Real.sqrt x * Real.log x := by
  classical
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  simp_rw [finsum_rayClassLogDerivCoeff_tent_eq_sum_idealsLE h𝔪 _ hx]
  let isDeg1 (A : (Ideal (𝓞 K))⁰) : Prop :=
    (A : Ideal (𝓞 K)).IsPrime ∧ (Ideal.absNorm (A : Ideal (𝓞 K))).Prime
  let deg1Box := (TauCeti.idealsLE K x).filter isDeg1
  let nonDeg1Box := (TauCeti.idealsLE K x).filter (fun A ↦ ¬ isDeg1 A)
  let goodBox := deg1Box.filter fun (A : (Ideal (𝓞 K))⁰) ↦ ∀ hP : (A : Ideal (𝓞 K)).IsPrime,
    (⟨(A : Ideal (𝓞 K)), hP, nonZeroDivisors.coe_ne_zero A⟩ : HeightOneSpectrum (𝓞 K)) ∉ 𝔪.support
  let ramBox := deg1Box.filter fun (A : (Ideal (𝓞 K))⁰) ↦ ¬ ∀ hP : (A : Ideal (𝓞 K)).IsPrime,
    (⟨(A : Ideal (𝓞 K)), hP, nonZeroDivisors.coe_ne_zero A⟩ : HeightOneSpectrum (𝓞 K)) ∉ 𝔪.support
  let wt (A : (Ideal (𝓞 K))⁰) : ℝ :=
    tentContourWeight (Real.log (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / Real.log x)
  let term (ψ : (F ≃ₐ[K] F) →* ℂˣ) (A : (Ideal (𝓞 K))⁰) : ℂ := primVM ψ A * (wt A : ℂ)
  have hsplit : ∀ ψ, ∑ A ∈ TauCeti.idealsLE K x, term ψ A =
      (∑ A ∈ goodBox, term ψ A) + (∑ A ∈ ramBox, term ψ A) + ∑ A ∈ nonDeg1Box, term ψ A := by
    intro ψ
    rw [← Finset.sum_filter_add_sum_filter_not (TauCeti.idealsLE K x) isDeg1 (term ψ)]
    congr 1; exact (Finset.sum_filter_add_sum_filter_not deg1Box _ (term ψ)).symm
  change ((Real.log x : ℂ)⁻¹ *
      ∑ ψ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) * ∑ A ∈ TauCeti.idealsLE K x, term ψ A).re ≤ _
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  rw [mul_add, mul_add, Complex.add_re, Complex.add_re]
  have hgood_re : ((Real.log x : ℂ)⁻¹ *
      ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) * ∑ A ∈ goodBox, term ψ A).re ≤
      (Module.finrank K F : ℝ) *
        ({𝔮 : HeightOneSpectrum (𝓞 K) |
          𝔮 ∈ frobeniusPrimeSet K F (ConjClasses.mk σ) ∧ 𝔮 ∉ 𝔪.support ∧
          Nat.Prime (Ideal.absNorm 𝔮.asIdeal) ∧ (Ideal.absNorm 𝔮.asIdeal : ℝ) ≤ x}.ncard : ℝ) := by
    have hswap : (∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) * ∑ A ∈ goodBox, term ψ A) =
        ∑ A ∈ goodBox,
          (∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) * primVM ψ A) * (wt A : ℂ) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ψ _ ↦ by dsimp only [term]; ring
    rw [hswap]
    set Sgood : Set (HeightOneSpectrum (𝓞 K)) := {𝔮 |
      𝔮 ∈ frobeniusPrimeSet K F (ConjClasses.mk σ) ∧ 𝔮 ∉ 𝔪.support ∧
      Nat.Prime (Ideal.absNorm 𝔮.asIdeal) ∧ (Ideal.absNorm 𝔮.asIdeal : ℝ) ≤ x}
    let inSgood (A : (Ideal (𝓞 K))⁰) : Prop :=
      ∃ hP : (A : Ideal (𝓞 K)).IsPrime,
        (⟨(A : Ideal (𝓞 K)), hP, nonZeroDivisors.coe_ne_zero A⟩ : HeightOneSpectrum (𝓞 K)) ∈ Sgood
    have hSfin : Sgood.Finite := (TauCeti.primesLE K x).finite_toSet.subset fun v hv ↦ by
      rw [Finset.mem_coe, TauCeti.mem_normLE]; exact hv.2.2.2
    have hgood_eval : ∀ A ∈ goodBox,
        ((Real.log x : ℂ)⁻¹ *
          ((∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) * primVM ψ A) * (wt A : ℂ))).re ≤
          if inSgood A then (Module.finrank K F : ℝ) else 0 := fun A hA ↦ by
      obtain ⟨hA_deg1, hA_not_ram⟩ := Finset.mem_filter.mp hA
      obtain ⟨hA_le, hA_isPrime, hA_Np⟩ := Finset.mem_filter.mp hA_deg1
      rw [TauCeti.mem_normLE] at hA_le
      let v : HeightOneSpectrum (𝓞 K) :=
        ⟨(A : Ideal (𝓞 K)), hA_isPrime, nonZeroDivisors.coe_ne_zero A⟩
      have : v.asIdeal.IsMaximal := v.isMaximal
      have hv_not_supp : v ∉ 𝔪.support := hA_not_ram hA_isPrime
      have hur : ∀ (Q : Ideal (𝓞 F)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
          Algebra.IsUnramifiedAt (𝓞 K) Q := fun Q _ _ ↦ h𝔪.isUnramifiedAway v hv_not_supp Q
      have hvm : ∀ ψ : (F ≃ₐ[K] F) →* ℂˣ, primVM ψ A =
            (ψ (NumberField.artinSymbol (L := F) v.asIdeal hur).out : ℂ) *
              (Real.log (Ideal.absNorm v.asIdeal) : ℂ) := fun ψ ↦ by
        dsimp only [primVM]
        have hA1 : A =
            (⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ : (Ideal (𝓞 K))⁰) ^ 1 :=
          Subtype.ext (by simp [v])
        rw [hA1, IdealArithmeticFunction.vonMangoldtTransform_apply_prime_pow _
            (Ideal.prime_of_isPrime v.ne_bot v.isPrime) one_pos,
          pow_one, UnitaryIdealWeight.toIdealArithmeticFunction_apply,
          RayClassCharacter.val_toUnitaryIdealWeight]
        exact congrArg (· * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
          (@primitiveArtinCharacter_weight_apply_of_unramified K F _ _ _ _ _ _ ψ
            v.asIdeal v.isMaximal hur)
      have : NeZero ((Monoid.exponent (F ≃ₐ[K] F) : ℕ) : ℂ) :=
        ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
      have horth : (∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) * primVM ψ A) =
          (if (NumberField.artinSymbol (L := F) v.asIdeal hur).out = σ then
            (Module.finrank K F : ℂ) else 0) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) := by
        simp_rw [hvm, ← mul_assoc]
        rw [← Finset.sum_mul, CommGroup.sum_inv_mul_monoidHom_apply_eq_ite,
          IsGalois.card_aut_eq_finrank]
      rw [horth]
      by_cases hout : (NumberField.artinSymbol (L := F) v.asIdeal hur).out = σ
      · have hin : inSgood A := ⟨hA_isPrime,
          (mem_frobeniusPrimeSet_iff_artinSymbol_eq hur (ConjClasses.mk σ)).mpr
            (by rw [← hout]; exact (Quotient.out_eq _).symm), hv_not_supp, hA_Np, hA_le⟩
        simp only [hout, hin, ↓reduceIte]
        have hre : ((Real.log x : ℂ)⁻¹ *
            ((Module.finrank K F : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) *
              (wt A : ℂ))).re =
            (Module.finrank K F : ℝ) *
              (Real.log (Ideal.absNorm v.asIdeal) / Real.log x) * wt A := by
          norm_cast; simp [div_eq_inv_mul]; ring
        rw [hre]
        have hlog_le : Real.log (Ideal.absNorm v.asIdeal) / Real.log x ≤ 1 :=
          (div_le_one hlogx_pos).mpr (Real.log_le_log (Nat.cast_pos.mpr
            (Ideal.absNorm_pos_of_nonZeroDivisors A)) hA_le)
        have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) / Real.log x :=
          div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr
            (Ideal.absNorm_pos_of_nonZeroDivisors A))) hlogx_pos.le
        have h1 : (Real.log (Ideal.absNorm v.asIdeal) / Real.log x) * wt A ≤ 1 := by
          nlinarith [tentContourWeight_nonneg
              (Real.log (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / Real.log x),
            tentContourWeight_le_one
              (Real.log (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / Real.log x)]
        nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank K F)]
      · simp only [hout, ↓reduceIte, zero_mul, mul_zero, Complex.zero_re]
        split_ifs <;> positivity
    rw [Finset.mul_sum, Complex.re_sum]
    calc ∑ A ∈ goodBox, ((Real.log x : ℂ)⁻¹ * _).re
        ≤ ((goodBox.filter inSgood).card : ℝ) * (Module.finrank K F : ℝ) :=
          (Finset.sum_le_sum hgood_eval).trans_eq (by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul])
      _ ≤ (Sgood.ncard : ℝ) * (Module.finrank K F : ℝ) := by
          refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
          rw [Set.ncard_eq_toFinset_card Sgood hSfin]; set Fgood := goodBox.filter inSgood
          have hcard : Fgood.card = (Fgood.attach.image fun A ↦
              (⟨(A.1 : Ideal (𝓞 K)), (Finset.mem_filter.mp A.2).2.choose,
                nonZeroDivisors.coe_ne_zero A.1⟩ : HeightOneSpectrum (𝓞 K))).card := by
            rw [Finset.card_image_of_injOn, Finset.card_attach]
            intro a _ b _ h; exact Subtype.ext (Subtype.ext (congrArg HeightOneSpectrum.asIdeal h))
          rw [hcard]; refine Finset.card_le_card fun v hv ↦ ?_
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hv
          exact hSfin.mem_toFinset.mpr (Finset.mem_filter.mp A.2).2.choose_spec
      _ = (Module.finrank K F : ℝ) * (Sgood.ncard : ℝ) := mul_comm _ _
  have hram_re : ((Real.log x : ℂ)⁻¹ *
      ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) * ∑ A ∈ ramBox, term ψ A).re ≤
      (Module.finrank K F : ℝ) * (Module.finrank ℚ K : ℝ) * (Ideal.absNorm 𝔪.finitePart : ℝ) := by
    have hram_card : (ramBox.card : ℝ) ≤ (𝔪.support.card : ℝ) := by
      have hcard : ramBox.card = (ramBox.attach.image fun A ↦
          (⟨(A.1 : Ideal (𝓞 K)), (Finset.mem_filter.mp (Finset.mem_filter.mp A.2).1).2.1,
            nonZeroDivisors.coe_ne_zero A.1⟩ : HeightOneSpectrum (𝓞 K))).card := by
        rw [Finset.card_image_of_injOn, Finset.card_attach]
        intro a _ b _ h; exact Subtype.ext (Subtype.ext (congrArg HeightOneSpectrum.asIdeal h))
      refine Nat.cast_le.mpr (hcard ▸ Finset.card_le_card fun v hv ↦ ?_)
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hv
      have hnot := (Finset.mem_filter.mp A.2).2; push Not at hnot; exact hnot.choose_spec
    exact (re_inv_log_sum_char_box_le σ hx
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans
      ((mul_le_mul_of_nonneg_left (hram_card.trans (card_support_modulus_le K 𝔪))
        (Nat.cast_nonneg _)).trans_eq (by ring))
  have hnon_re : ((Real.log x : ℂ)⁻¹ *
      ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) * ∑ A ∈ nonDeg1Box, term ψ A).re ≤
      2 * (Module.finrank K F : ℝ) * (Module.finrank ℚ K : ℝ) * Real.sqrt x * Real.log x := by
    set nonDegPP := (TauCeti.idealsLE K x).filter fun (A : (Ideal (𝓞 K))⁰) ↦
      IsPrimePow (A : Ideal (𝓞 K)) ∧ ¬ isDeg1 A
    have hdrop : ∀ ψ, ∑ A ∈ nonDeg1Box, term ψ A = ∑ A ∈ nonDegPP, term ψ A := fun ψ ↦ by
      symm; refine Finset.sum_subset (fun A hA ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hA).1, (Finset.mem_filter.mp hA).2.2⟩) fun A hA hnot ↦ ?_
      have h0 : primVM ψ A = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1,
          ((IdealArithmeticFunction.vonMangoldtTransform_ne_zero_iff _).mp hne).1,
          (Finset.mem_filter.mp hA).2⟩)
      simp [term, h0]
    simp_rw [hdrop]
    exact (re_inv_log_sum_char_box_le σ hx (Finset.filter_subset _ _)).trans
      ((mul_le_mul_of_nonneg_left (card_nonDegOne_primePowers_le K hx)
        (Nat.cast_nonneg _)).trans_eq (by ring))
  linarith

end PrimeCountingHelpers

/-! ### 3. Zero-count bounds, contour-integral bounds, and explicit formula RHS lower bound -/

section ZeroAndContourBounds

/-- The finite-part norm of the primitive conductor of a ray class character modulo `𝔪` is at most
`N(𝔪_f)`. -/
public theorem absNorm_primitive_conductor_le {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) :
    Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart ≤
      Ideal.absNorm 𝔪.finitePart :=
  Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_bot⟩)
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd
      (Modulus.dvd_iff.mp (PrimitiveRayClassCharacter.conductor_of_dvd χ)).1))

/-- The product `|Δ_K| * N(𝔣_χ)` is bounded above by the modulus analytic conductor `Q(K, 𝔪)`. -/
public theorem discr_mul_primitive_conductor_le_modulusConductor {K : Type}
    [Field K] [NumberField K] {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) :
    ((NumberField.discr K).natAbs *
      Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) ≤
      (modulusAnalyticConductor K 𝔪 : ℝ) := by
  have h1 : (NumberField.discr K).natAbs *
      Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart ≤
      modulusAnalyticConductor K 𝔪 := by
    rw [modulusAnalyticConductor_def]
    exact (Nat.mul_le_mul_left _ (absNorm_primitive_conductor_le χ)).trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ Module.finrank_pos))
  exact_mod_cast h1

/-- Every ray class Hecke L-function is analytic away from `s = 1`. -/
public theorem analyticOnNhd_rayClassHeckeL_compl_one {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) :
    AnalyticOnNhd ℂ (rayClassHeckeL χ) {(1 : ℂ)}ᶜ := by
  obtain ⟨h1_0, _, h3_0, _⟩ := heckeContinuation_and_zeroExplicit_corollaries.{0, 0}
  by_cases hχ : χ = 1
  · subst hχ; rw [rayClassHeckeL_one]; exact h1_0 K
  · have hprim_ne : (PrimitiveRayClassCharacter.of χ).character ≠ 1 := fun h1 ↦
      hχ (by rw [← PrimitiveRayClassCharacter.induced_character_of χ, h1, map_one])
    rw [rayClassHeckeL_def]; exact fun z _ ↦ (h3_0 hprim_ne).analyticAt z

private lemma rayClassHeckeL_eq_zero_of_analyticOrderNatAt_ne_zero {K : Type}
    [Field K] [NumberField K] {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) {ρ : ℂ} (hρ1 : ρ ≠ 1)
    (hne : analyticOrderNatAt (rayClassHeckeL χ) ρ ≠ 0) : rayClassHeckeL χ ρ = 0 := by
  by_contra hz
  have h0 := (analyticOnNhd_rayClassHeckeL_compl_one χ ρ hρ1).analyticOrderAt_eq_zero.mpr hz
  exact hne (by simp [analyticOrderNatAt, h0])

/-- A simple zero (`f z₀ = 0`, `deriv f z₀ ≠ 0`) of an analytic function has analytic order `1`. -/
public theorem analyticOrderNatAt_eq_one_of_zero_deriv_ne_zero {f : ℂ → ℂ} {z₀ : ℂ}
    (hana : AnalyticAt ℂ f z₀) (hz : f z₀ = 0) (hd : deriv f z₀ ≠ 0) :
    analyticOrderNatAt f z₀ = 1 := by
  have htop : analyticOrderAt f z₀ ≠ ⊤ := fun h ↦ by
    have h0 : f =ᶠ[𝓝 z₀] (0 : ℂ → ℂ) := analyticOrderAt_eq_top.mp h
    exact hd (by rw [h0.deriv_eq]; exact deriv_const z₀ 0)
  obtain ⟨g, hg, hgz0, hev⟩ := hana.analyticOrderAt_ne_top.mp htop
  cases hn : analyticOrderNatAt f z₀ with
  | zero =>
    have hs := hev.self_of_nhds; dsimp only at hs
    rw [hn, pow_zero, one_smul] at hs; exact absurd (hs.symm.trans hz) hgz0
  | succ m =>
    cases m with
    | zero => rfl
    | succ k =>
      exfalso; apply hd
      have hev' : f =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (k + 2) * g z := by
        simpa [hn, smul_eq_mul] using hev
      have hd1 : HasDerivAt (fun z : ℂ ↦ (z - z₀) ^ (k + 2)) 0 z₀ := by
        simpa [zero_pow (Nat.succ_ne_zero k)] using
          ((hasDerivAt_id z₀).sub_const z₀).fun_pow (k + 2)
      rw [hev'.deriv_eq, deriv_fun_mul hd1.differentiableAt hg.differentiableAt, hd1.deriv]
      simp [zero_pow (Nat.succ_ne_zero (k + 1))]

private lemma finset_sum_analyticOrderNatAt_le_zeroCount {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) {R : Set ℂ} (hRb : Bornology.IsBounded R)
    {S : Finset ℂ} (hS1 : (1 : ℂ) ∉ S) (hSR : (S : Set ℂ) ⊆ R) :
    ∑ ρ ∈ S, analyticOrderNatAt (rayClassHeckeL χ) ρ ≤
      TauCeti.zeroCount (rayClassHeckeL χ) Set.univ R := by
  classical
  have hfm : MeromorphicOn (rayClassHeckeL χ) Set.univ := by
    rw [rayClassHeckeL_def]; exact (meromorphicNFOn_heckeLFunctionC _).meromorphicOn
  have hfin := TauCeti.zeroCount_support_finite
    (MeromorphicOn.divisor_finite_inter_support (f := rayClassHeckeL χ) hRb (subset_univ _))
  rw [TauCeti.zeroCount_def, finsum_mem_eq_sum _ hfin]
  have hdiv : ∀ ρ ∈ S, (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat =
      analyticOrderNatAt (rayClassHeckeL χ) ρ := fun ρ hρ ↦ by
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hfm
      (analyticOnNhd_rayClassHeckeL_compl_one χ ρ fun h ↦ hS1 (h ▸ hρ)) (Set.mem_univ ρ),
      Int.toNat_natCast]
  set S' := S.filter fun ρ ↦ analyticOrderNatAt (rayClassHeckeL χ) ρ ≠ 0
  have heq : ∑ ρ ∈ S, analyticOrderNatAt (rayClassHeckeL χ) ρ =
      ∑ ρ ∈ S', (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat := by
    rw [← Finset.sum_filter_of_ne (p := fun ρ ↦ analyticOrderNatAt (rayClassHeckeL χ) ρ ≠ 0)
      fun _ _ h ↦ h]
    exact Finset.sum_congr rfl fun ρ hρ ↦ (hdiv ρ (Finset.mem_filter.mp hρ).1).symm
  rw [heq]
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ hfin.mem_toFinset.mpr ?_
  obtain ⟨hρS, hne⟩ := Finset.mem_filter.mp hρ
  exact ⟨hSR hρS, by rw [Function.mem_support, hdiv ρ hρS]; exact hne⟩

private lemma finset_sum_analyticOrderNatAt_le_bandZeroCount {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) {t : ℝ} {S : Finset ℂ}
    (hS : ∀ ρ ∈ S, ρ ∈ criticalHorizontalBand t 1) :
    (∑ ρ ∈ S, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
      (rayClassBandZeroCount χ t 1 : ℝ) := by
  norm_cast; rw [rayClassBandZeroCount_def]
  have hbd : Bornology.IsBounded (criticalHorizontalBand t 1) :=
    (isBounded_zeroBox 0 (|t| + 1)).subset fun ρ hρ ↦ by
      obtain ⟨h0, h1, him⟩ := (mem_criticalHorizontalBand_iff t 1 ρ).mp hρ
      refine (mem_zeroBox_iff 0 (|t| + 1) ρ).mpr ⟨h0.le, h1.le, ?_⟩
      linarith [abs_sub_abs_le_abs_sub ρ.im t]
  exact finset_sum_analyticOrderNatAt_le_zeroCount χ hbd
    (fun h ↦ by have hlt := ((mem_criticalHorizontalBand_iff t 1 1).mp (hS 1 h)).2.1; simp at hlt)
    hS

/-- The sum of zero counts over Artin ray class characters is bounded by the full ray class family
zero count. -/
public theorem sum_artin_zeroCount_le_family {K F : Type}
    [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F]
    {𝔪 : Modulus K} (h𝔪 : IsAdmissibleModulus K F 𝔪) (σ T : ℝ) :
    ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, rayClassZeroCount (artinRayClassCharacter h𝔪 ψ) σ T ≤
      rayClassFamilyZeroCount K 𝔪 σ T := by
  classical
  let _ : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite (RayClassGroup 𝔪)
  let _ : Fintype (RayClassCharacter 𝔪) := Fintype.ofFinite (RayClassCharacter 𝔪)
  rw [rayClassFamilyZeroCount_def, finsum_eq_sum_of_fintype,
    ← Finset.sum_image (f := fun χ ↦ rayClassZeroCount χ σ T) (g := artinRayClassCharacter h𝔪)
      (fun _ _ _ _ h ↦ artinRayClassCharacter_injective h𝔪 h)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The sum of zero counts (excluding a single real zero `β₁` of `χ₁`) over Artin ray class
characters is bounded by the exceptional ray class family zero count. -/
public theorem sum_artin_zeroCount_le_familyExcept {K F : Type}
    [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F]
    {𝔪 : Modulus K} (h𝔪 : IsAdmissibleModulus K F 𝔪)
    (χ₁ : RayClassCharacter 𝔪) (β₁ σ T : ℝ) [DecidableEq (RayClassCharacter 𝔪)] :
    ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ,
      (if artinRayClassCharacter h𝔪 ψ = χ₁ then
        TauCeti.zeroCount (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) Set.univ
          (zeroBox σ T \ {(β₁ : ℂ)})
      else rayClassZeroCount (artinRayClassCharacter h𝔪 ψ) σ T) ≤
      rayClassFamilyZeroCountExcept K 𝔪 χ₁ β₁ σ T := by
  classical
  let _ : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite (RayClassGroup 𝔪)
  let _ : Fintype (RayClassCharacter 𝔪) := Fintype.ofFinite (RayClassCharacter 𝔪)
  rw [rayClassFamilyZeroCountExcept_def, finsum_eq_sum_of_fintype]
  let g : RayClassCharacter 𝔪 → ℕ := fun χ ↦
    if χ = χ₁ then TauCeti.zeroCount (rayClassHeckeL χ) Set.univ (zeroBox σ T \ {(β₁ : ℂ)})
    else rayClassZeroCount χ σ T
  change ∑ ψ, g (artinRayClassCharacter h𝔪 ψ) ≤ ∑ χ, g χ
  rw [← Finset.sum_image (f := g) (g := artinRayClassCharacter h𝔪)
    (fun _ _ _ _ h ↦ artinRayClassCharacter_injective h𝔪 h)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Unified bound on any finite partial sum of non-exceptional critical-strip zeros across the
near-`1`, low-real-part, and high-imaginary-part regions. -/
public theorem sum_nonExc_zeros_finset_le {K F : Type}
    [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F]
    {𝔪 : Modulus K} (h𝔪 : IsAdmissibleModulus K F 𝔪)
    {isExc : RayClassCharacter 𝔪 → ℂ → Prop} {x T_cut η δ₀ C_ZDE c_ZDE C_LO R : ℝ}
    (hx : Real.exp 6 ≤ x) (hTcut : 1 ≤ T_cut) (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 2)
    (hη0 : 0 < η) (hCZDE : 0 < C_ZDE) (hCLO : 0 < C_LO) (hR0 : 0 ≤ R)
    (hM_le : c_ZDE * Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
      T_cut ^ Module.finrank ℚ K) ≤ (1 / 2) * Real.log x)
    (hzero_gap : ∀ (ψ : (F ≃ₐ[K] F) →* ℂˣ) (ρ : ℂ),
      ρ ∈ criticalStrip → rayClassHeckeL (artinRayClassCharacter h𝔪 ψ) ρ = 0 →
      ¬ isExc (artinRayClassCharacter h𝔪 ψ) ρ → |ρ.im| ≤ T_cut → η ≤ 1 - ρ.re)
    (hzde_fam : ∀ σ : ℝ, 1 - δ₀ ≤ σ → σ < 1 →
      ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ,
        (TauCeti.zeroCount (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) Set.univ
          {ρ ∈ zeroBox σ T_cut | ¬ isExc (artinRayClassCharacter h𝔪 ψ) ρ} : ℝ) ≤
        C_ZDE * R * ((modulusAnalyticConductor K 𝔪 : ℝ) *
          T_cut ^ Module.finrank ℚ K) ^ (c_ZDE * (1 - σ)))
    (hband : ∀ (ψ : (F ≃ₐ[K] F) →* ℂˣ) (t : ℝ),
      (rayClassBandZeroCount (artinRayClassCharacter h𝔪 ψ) t 1 : ℝ) ≤
        C_LO * (Real.log (modulusAnalyticConductor K 𝔪 : ℝ) +
          (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3)))
    (s : Finset ℂ) :
    ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, ∑ ρ ∈ s,
      ‖Set.indicator {ρ : ℂ | ρ ∈ criticalStrip ∧ ¬ isExc (artinRayClassCharacter h𝔪 ψ) ρ}
        (fun ρ ↦ (analyticOrderNatAt (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) ρ : ℂ) *
          bilatLaplace tentContourWeight (-ρ * (Real.log x : ℂ))) ρ‖ ≤
      96 * C_ZDE * Real.exp (1 / 2) * R * (x / Real.log x ^ 2) *
        Real.exp (-(1 / 2) * η * Real.log x) +
      5 * (Module.finrank K F : ℝ) * C_LO * T_cut *
        (Real.log (modulusAnalyticConductor K 𝔪 : ℝ) +
          (Module.finrank ℚ K : ℝ) * Real.log (T_cut + 4)) *
        Real.exp ((1 - δ₀) * Real.log x) +
      16 * (Module.finrank K F : ℝ) * C_LO *
        (Real.log (modulusAnalyticConductor K 𝔪 : ℝ) + 8 * (Module.finrank ℚ K : ℝ)) *
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
        (x / Real.log x ^ 2) * T_cut ^ (-(1 / 4 : ℝ)) := by
  classical
  set a : ℝ := Real.log x; set Q : ℝ := (modulusAnalyticConductor K 𝔪 : ℝ)
  set nK : ℕ := Module.finrank ℚ K; set M_cut : ℝ := Q * T_cut ^ nK
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 6) hx
  have ha6 : 6 ≤ a := by
    dsimp only [a]; rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hx
  have ha_pos : 0 < a := by linarith
  have hQ1 : 1 ≤ Q := Nat.one_le_cast.mpr (one_le_modulusAnalyticConductor K 𝔪)
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  have hM1 : 1 ≤ M_cut := one_le_mul_of_one_le_of_one_le hQ1 (one_le_pow₀ hTcut)
  have hexpa : Real.exp a = x := Real.exp_log hx_pos
  let χ := artinRayClassCharacter h𝔪
  let ord (ψ : (F ≃ₐ[K] F) →* ℂˣ) (ρ : ℂ) : ℕ := analyticOrderNatAt (rayClassHeckeL (χ ψ)) ρ
  let fnorm (ψ : (F ≃ₐ[K] F) →* ℂˣ) (ρ : ℂ) : ℝ :=
    ‖Set.indicator {ρ : ℂ | ρ ∈ criticalStrip ∧ ¬ isExc (χ ψ) ρ}
      (fun ρ ↦ (ord ψ ρ : ℂ) * bilatLaplace tentContourWeight (-ρ * (a : ℂ))) ρ‖
  have hdrop_cs : ∀ (t : Finset ℂ) (ψ : (F ≃ₐ[K] F) →* ℂˣ),
      ∑ ρ ∈ t, fnorm ψ ρ = ∑ ρ ∈ t.filter (fun ρ ↦ ρ ∈ criticalStrip ∧ ¬ isExc (χ ψ) ρ),
        fnorm ψ ρ := fun t ψ ↦ by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun ρ hρ hnot ↦ ?_
    dsimp only [fnorm]
    rw [Set.indicator_of_notMem (fun h ↦ hnot (Finset.mem_filter.mpr ⟨hρ, h⟩)), norm_zero]
  have hfnorm_eq : ∀ ψ ρ (hc : ρ ∈ criticalStrip ∧ ¬ isExc (χ ψ) ρ),
      fnorm ψ ρ = (ord ψ ρ : ℝ) * ‖bilatLaplace tentContourWeight (-(ρ * (a : ℂ)))‖ := by
    intro ψ ρ hc
    dsimp only [fnorm]; rw [Set.indicator_of_mem hc, norm_mul, Complex.norm_natCast,
      show -ρ * (a : ℂ) = -(ρ * (a : ℂ)) by ring]
  let s₁ := s.filter fun ρ : ℂ ↦ 1 - δ₀ ≤ ρ.re ∧ |ρ.im| ≤ T_cut
  let s₂ := s.filter fun ρ : ℂ ↦ ρ.re < 1 - δ₀ ∧ |ρ.im| ≤ T_cut
  let s₃ := s.filter fun ρ : ℂ ↦ T_cut < |ρ.im|
  have hsplit : ∀ ψ, ∑ ρ ∈ s, fnorm ψ ρ =
      (∑ ρ ∈ s₁, fnorm ψ ρ) + (∑ ρ ∈ s₂, fnorm ψ ρ) + ∑ ρ ∈ s₃, fnorm ψ ρ := fun ψ ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ : ℂ ↦ |ρ.im| ≤ T_cut) (fnorm ψ)]
    rw [show s.filter (fun ρ : ℂ ↦ ¬ |ρ.im| ≤ T_cut) = s₃ by ext ρ; simp [s₃]]; congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (s.filter fun ρ : ℂ ↦ |ρ.im| ≤ T_cut)
      (fun ρ : ℂ ↦ 1 - δ₀ ≤ ρ.re) (fnorm ψ)]
    congr 1
    · exact Finset.sum_congr (by ext ρ; simp only [s₁, Finset.mem_filter]; tauto) fun _ _ ↦ rfl
    · exact Finset.sum_congr (by ext ρ; simp only [s₂, Finset.mem_filter, not_le]; tauto)
        fun _ _ ↦ rfl
  change ∑ ψ, ∑ ρ ∈ s, fnorm ψ ρ ≤ _
  simp_rw [hsplit, Finset.sum_add_distrib]
  -- Region 1: 1 - δ₀ ≤ ρ.re ∧ |ρ.im| ≤ T_cut
  have hreg1 : ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, ∑ ρ ∈ s₁, fnorm ψ ρ ≤
      96 * C_ZDE * Real.exp (1 / 2) * R * (x / a ^ 2) * Real.exp (-(1 / 2) * η * a) := by
    set N₁ : ℕ := Nat.floor (δ₀ * a) + 1
    let idx (ρ : ℂ) : ℕ := Nat.floor ((1 - ρ.re - η) * a)
    let box_k (k : ℕ) (ψ : (F ≃ₐ[K] F) →* ℂˣ) : Finset ℂ :=
      (s₁.filter fun ρ ↦ ρ ∈ criticalStrip ∧ ¬ isExc (χ ψ) ρ ∧ ord ψ ρ ≠ 0).filter
        fun ρ ↦ idx ρ = k
    have hstep1 : ∀ ψ, ∑ ρ ∈ s₁, fnorm ψ ρ ≤ ∑ k ∈ Finset.range N₁,
        (32 * (x / a ^ 2) * Real.exp (-η * a) * Real.exp (-(k : ℝ))) *
        ∑ ρ ∈ box_k k ψ, (ord ψ ρ : ℝ) := fun ψ ↦ by
      set s₁' := s₁.filter fun ρ ↦ ρ ∈ criticalStrip ∧ ¬ isExc (χ ψ) ρ ∧ ord ψ ρ ≠ 0
      have hdrop : ∑ ρ ∈ s₁, fnorm ψ ρ = ∑ ρ ∈ s₁', fnorm ψ ρ := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun ρ hρ hnot ↦ ?_
        by_cases hc : ρ ∈ criticalStrip ∧ ¬ isExc (χ ψ) ρ
        · have h0 : ord ψ ρ = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hρ, hc.1, hc.2, hne⟩)
          rw [hfnorm_eq ψ ρ hc, h0, Nat.cast_zero, zero_mul]
        · dsimp only [fnorm]; rw [Set.indicator_of_notMem hc, norm_zero]
      rw [hdrop, ← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.range N₁) fun ρ hρ ↦ by
        have hre_ge := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2.1
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor (by nlinarith)))]
      refine Finset.sum_le_sum fun k _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ hρ ↦ ?_
      obtain ⟨hρ', hidx⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hρ1, hcs, hnexc, hord⟩ := Finset.mem_filter.mp hρ'
      obtain ⟨_, hre_ge, him_le⟩ := Finset.mem_filter.mp hρ1
      have hcs' := (mem_criticalStrip_iff ρ).mp hcs
      have hz := rayClassHeckeL_eq_zero_of_analyticOrderNatAt_ne_zero _
        (fun h ↦ hcs'.2.ne (by rw [h]; simp)) hord
      have hgap := hzero_gap ψ ρ hcs hz hnexc him_le
      have hk_le : (k : ℝ) ≤ (1 - ρ.re - η) * a := hidx ▸ Nat.floor_le (by nlinarith)
      have hza_re : (ρ * (a : ℂ)).re = ρ.re * a := by simp
      have hnorm_ge : (1 / 2 : ℝ) * a ≤ ‖ρ * (a : ℂ)‖ :=
        (by rw [hza_re, abs_of_pos (mul_pos (by linarith) ha_pos)]; nlinarith :
          (1 / 2 : ℝ) * a ≤ |(ρ * (a : ℂ)).re|).trans (Complex.abs_re_le_norm _)
      have hbl : ‖bilatLaplace tentContourWeight (-(ρ * (a : ℂ)))‖ ≤
          32 * (x / a ^ 2) * Real.exp (-η * a) * Real.exp (-(k : ℝ)) := by
        have h1 := norm_bilatLaplace_tent_neg_le_div_norm_sq (z := ρ * (a : ℂ))
          (by rw [hza_re]; exact mul_pos hcs'.1 ha_pos)
        have hexp : Real.exp (ρ.re * a) ≤ x * Real.exp (-η * a) * Real.exp (-(k : ℝ)) := by
          rw [← hexpa, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        calc ‖bilatLaplace tentContourWeight (-(ρ * (a : ℂ)))‖
            ≤ 8 * Real.exp (ρ.re * a) / ‖ρ * (a : ℂ)‖ ^ 2 := by rwa [hza_re] at h1
          _ ≤ 8 * (x * Real.exp (-η * a) * Real.exp (-(k : ℝ))) / ((1 / 2 : ℝ) * a) ^ 2 :=
              div_le_div₀ (by positivity) (by gcongr) (by positivity)
                (pow_le_pow_left₀ (by positivity) hnorm_ge 2)
          _ = 32 * (x / a ^ 2) * Real.exp (-η * a) * Real.exp (-(k : ℝ)) := by
              field_simp [ha_pos.ne']; ring
      rw [hfnorm_eq ψ ρ ⟨hcs, hnexc⟩, mul_comm]
      exact mul_le_mul_of_nonneg_right hbl (Nat.cast_nonneg _)
    calc ∑ ψ, ∑ ρ ∈ s₁, fnorm ψ ρ
        ≤ ∑ k ∈ Finset.range N₁, (32 * (x / a ^ 2) * Real.exp (-η * a) * Real.exp (-(k : ℝ))) *
            ∑ ψ, ∑ ρ ∈ box_k k ψ, (ord ψ ρ : ℝ) := by
          refine (Finset.sum_le_sum fun ψ _ ↦ hstep1 ψ).trans_eq ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ k ∈ Finset.range N₁, (32 * C_ZDE * Real.exp (1 / 2) * R * (x / a ^ 2) *
            Real.exp (-(1 / 2) * η * a)) * Real.exp (-((k : ℝ) / 2)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          set σk : ℝ := max (1 - δ₀) (1 - η - ((k : ℝ) + 1) / a)
          have hσk_hi : σk < 1 := max_lt (by linarith)
            (by linarith [show (0 : ℝ) < ((k : ℝ) + 1) / a by positivity])
          have h1σk : 1 - σk ≤ η + ((k : ℝ) + 1) / a := by
            linarith [le_max_right (1 - δ₀) (1 - η - ((k : ℝ) + 1) / a)]
          have hsub_cnt : ∀ ψ, ∑ ρ ∈ box_k k ψ, (ord ψ ρ : ℝ) ≤
              (TauCeti.zeroCount (rayClassHeckeL (χ ψ)) Set.univ
                {ρ ∈ zeroBox σk T_cut | ¬ isExc (χ ψ) ρ} : ℝ) := fun ψ ↦ by
            norm_cast
            refine finset_sum_analyticOrderNatAt_le_zeroCount _
              ((isBounded_zeroBox σk T_cut).subset (Set.sep_subset _ _))
              (fun h ↦ by
                have hlt := ((mem_criticalStrip_iff 1).mp
                  (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1).2; simp at hlt)
              fun ρ hρ ↦ ?_
            obtain ⟨hρ', hidx⟩ := Finset.mem_filter.mp hρ
            obtain ⟨hρ1, hcs, hnexc, _⟩ := Finset.mem_filter.mp hρ'
            obtain ⟨_, hre_ge, him_le⟩ := Finset.mem_filter.mp hρ1
            have hlt : 1 - ρ.re - η < ((k : ℝ) + 1) / a :=
              (lt_div_iff₀ ha_pos).mpr (hidx ▸ Nat.lt_floor_add_one _)
            exact ⟨(mem_zeroBox_iff σk T_cut ρ).mpr
              ⟨max_le hre_ge (by linarith), ((mem_criticalStrip_iff ρ).mp hcs).2.le, him_le⟩, hnexc⟩
          have hsum_zde := (Finset.sum_le_sum fun ψ _ ↦ hsub_cnt ψ).trans
            (hzde_fam σk (le_max_left _ _) hσk_hi)
          have hMrpow : M_cut ^ (c_ZDE * (1 - σk)) ≤
              Real.exp ((1 / 2) * η * a + (k : ℝ) / 2 + 1 / 2) := by
            rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hM1)]
            refine Real.exp_le_exp.mpr ?_
            calc Real.log M_cut * (c_ZDE * (1 - σk)) = (c_ZDE * Real.log M_cut) * (1 - σk) := by
                  ring
              _ ≤ ((1 / 2) * a) * (η + ((k : ℝ) + 1) / a) :=
                  mul_le_mul hM_le h1σk (by linarith) (by positivity)
              _ = (1 / 2) * η * a + (k : ℝ) / 2 + 1 / 2 := by field_simp [ha_pos.ne']; ring
          have hle := mul_le_mul_of_nonneg_left (hsum_zde.trans (mul_le_mul_of_nonneg_left hMrpow
            (mul_nonneg hCZDE.le hR0))) (by positivity :
              0 ≤ 32 * (x / a ^ 2) * Real.exp (-η * a) * Real.exp (-(k : ℝ)))
          refine hle.trans_eq ?_
          have hexp_eq : Real.exp (-η * a) * Real.exp (-(k : ℝ)) *
              Real.exp ((1 / 2) * η * a + (k : ℝ) / 2 + 1 / 2) =
              Real.exp (1 / 2) * Real.exp (-(1 / 2) * η * a) * Real.exp (-((k : ℝ) / 2)) := by
            simp only [← Real.exp_add]; congr 1; ring
          calc _ = 32 * C_ZDE * R * (x / a ^ 2) * (Real.exp (-η * a) * Real.exp (-(k : ℝ)) *
                  Real.exp ((1 / 2) * η * a + (k : ℝ) / 2 + 1 / 2)) := by ring
            _ = _ := by rw [hexp_eq]; ring
      _ ≤ (32 * C_ZDE * Real.exp (1 / 2) * R * (x / a ^ 2) * Real.exp (-(1 / 2) * η * a)) * 3 := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_range_exp_neg_half_le N₁)
            (by positivity)
      _ = _ := by ring
  -- Region 2: ρ.re < 1 - δ₀ ∧ |ρ.im| ≤ T_cut
  have hreg2 : ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, ∑ ρ ∈ s₂, fnorm ψ ρ ≤
      5 * (Module.finrank K F : ℝ) * C_LO * T_cut *
        (Real.log Q + (nK : ℝ) * Real.log (T_cut + 4)) * Real.exp ((1 - δ₀) * a) := by
    set J : ℕ := Nat.ceil T_cut
    have hcardIcc : ((Finset.Icc (-(J : ℤ)) (J : ℤ)).card : ℝ) ≤ 5 * T_cut := by
      rw [Int.card_Icc, show (J : ℤ) + 1 - -(J : ℤ) = (2 * J + 1 : ℕ) by omega, Int.toNat_natCast]
      push_cast; linarith [(Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ T_cut)).le]
    have hperψ : ∀ ψ, ∑ ρ ∈ s₂, fnorm ψ ρ ≤
        5 * C_LO * T_cut * (Real.log Q + (nK : ℝ) * Real.log (T_cut + 4)) *
          Real.exp ((1 - δ₀) * a) := fun ψ ↦ by
      set s₂' := s₂.filter fun ρ ↦ ρ ∈ criticalStrip ∧ ¬ isExc (χ ψ) ρ
      rw [hdrop_cs s₂ ψ, ← Finset.sum_fiberwise_of_maps_to (g := fun ρ : ℂ ↦ Int.floor ρ.im)
        (t := Finset.Icc (-(J : ℤ)) (J : ℤ)) fun ρ hρ ↦ by
          have him := abs_le.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2.2
          have hTJ : T_cut ≤ (J : ℝ) := Nat.le_ceil T_cut
          exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by push_cast; linarith),
            Int.floor_le_iff.mpr (by push_cast; linarith)⟩]
      calc ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
            ∑ ρ ∈ s₂'.filter (fun ρ ↦ Int.floor ρ.im = j), fnorm ψ ρ
          ≤ ∑ _j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
              C_LO * (Real.log Q + (nK : ℝ) * Real.log (T_cut + 4)) * Real.exp ((1 - δ₀) * a) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hbound_ρ : ∀ ρ ∈ s₂'.filter (fun ρ ↦ Int.floor ρ.im = j), fnorm ψ ρ ≤
                (ord ψ ρ : ℝ) * Real.exp ((1 - δ₀) * a) := fun ρ hρ ↦ by
              obtain ⟨hρ2, hcs, hnexc⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1
              have hre_lt := (Finset.mem_filter.mp hρ2).2.1
              have hre_pos := ((mem_criticalStrip_iff ρ).mp hcs).1
              rw [hfnorm_eq ψ ρ ⟨hcs, hnexc⟩]
              exact mul_le_mul_of_nonneg_left ((norm_bilatLaplace_tent_neg_le_exp (z := ρ * (a : ℂ))
                (by simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
                  sub_zero]; positivity)).trans
                (Real.exp_le_exp.mpr (by simp only [Complex.mul_re, Complex.ofReal_re,
                  Complex.ofReal_im, mul_zero, sub_zero]; nlinarith)))
                (Nat.cast_nonneg _)
            refine (Finset.sum_le_sum hbound_ρ).trans ?_; rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have hcnt := finset_sum_analyticOrderNatAt_le_bandZeroCount (χ ψ) (t := (j : ℝ))
              (S := s₂'.filter fun ρ ↦ Int.floor ρ.im = j) fun ρ hρ ↦ by
                obtain ⟨hρ', hfl⟩ := Finset.mem_filter.mp hρ
                have hcs' := (mem_criticalStrip_iff ρ).mp (Finset.mem_filter.mp hρ').2.1
                exact (mem_criticalHorizontalBand_iff (j : ℝ) 1 ρ).mpr
                  ⟨hcs'.1, hcs'.2, abs_le.mpr ⟨by linarith [hfl ▸ Int.floor_le ρ.im],
                    by linarith [hfl ▸ Int.lt_floor_add_one ρ.im]⟩⟩
            have hj_abs : |(j : ℝ)| ≤ T_cut + 1 := by
              obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
              have hJ_le : (J : ℝ) ≤ T_cut + 1 := (Nat.ceil_lt_add_one (by linarith)).le
              exact abs_le.mpr ⟨by linarith [show (-(J : ℝ)) ≤ (j : ℝ) by exact_mod_cast h1],
                by linarith [show (j : ℝ) ≤ (J : ℝ) by exact_mod_cast h2]⟩
            exact hcnt.trans ((hband ψ (j : ℝ)).trans (mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log
                (show (0 : ℝ) < |(j : ℝ)| + 3 by linarith [abs_nonneg (j : ℝ)])
                (show |(j : ℝ)| + 3 ≤ T_cut + 4 by linarith))
                (Nat.cast_nonneg _))) hCLO.le))
        _ ≤ (5 * T_cut) * (C_LO * (Real.log Q + (nK : ℝ) * Real.log (T_cut + 4)) *
              Real.exp ((1 - δ₀) * a)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have : 0 ≤ Real.log (T_cut + 4) := Real.log_nonneg (by linarith)
            exact mul_le_mul_of_nonneg_right hcardIcc (by positivity)
        _ = _ := by ring
    exact (Finset.sum_le_sum fun ψ _ ↦ hperψ ψ).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_galoisChar_eq_finrank_real]; ring)
  -- Region 3: T_cut < |ρ.im|
  have hreg3 : ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, ∑ ρ ∈ s₃, fnorm ψ ρ ≤
      16 * (Module.finrank K F : ℝ) * C_LO * (Real.log Q + 8 * (nK : ℝ)) *
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
        (x / a ^ 2) * T_cut ^ (-(1 / 4 : ℝ)) := by
    have hband_tail : ∀ k : ℕ,
        (Real.log Q + (nK : ℝ) * Real.log (T_cut + 2 * (k : ℝ) + 4)) / (T_cut + 2 * (k : ℝ)) ^ 2 ≤
          (Real.log Q + 8 * (nK : ℝ)) * T_cut ^ (-(1 / 4 : ℝ)) *
            ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := fun k ↦ by
      set u : ℝ := T_cut + 2 * (k : ℝ)
      have hu1 : 1 ≤ u := by dsimp only [u]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hu_pos : 0 < u := by linarith
      have hrpow_bd : u ^ (-(7 / 4 : ℝ)) ≤ T_cut ^ (-(1 / 4 : ℝ)) *
          ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [show u ^ (-(7 / 4 : ℝ)) = u ^ (-(1 / 4 : ℝ)) * u ^ (-(3 / 2 : ℝ)) by
          rw [← Real.rpow_add hu_pos]; norm_num]
        exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by linarith)
            (by dsimp only [u]; linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num))
          (Real.rpow_le_rpow_of_nonpos (by positivity) (by dsimp only [u]; push_cast; linarith)
            (by norm_num)) (Real.rpow_nonneg hu_pos.le _) (Real.rpow_nonneg (by linarith) _)
      have hlog_u : Real.log (u + 4) ≤ 8 * u ^ (1 / 4 : ℝ) := by
        have h2 : (u + 4) ^ (1 / 4 : ℝ) ≤ 2 * u ^ (1 / 4 : ℝ) := by
          calc (u + 4) ^ (1 / 4 : ℝ) ≤ (16 * u) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
            _ = (16 : ℝ) ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hu_pos.le
            _ = 2 * u ^ (1 / 4 : ℝ) := by
                congr 1; rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
                  ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith [log_le_four_rpow_quarter (show (0 : ℝ) < u + 4 by linarith)]
      have hdiv1 : 1 / u ^ 2 ≤ u ^ (-(7 / 4 : ℝ)) :=
        (show 1 / u ^ 2 = u ^ (-(2 : ℝ)) by
          rw [Real.rpow_neg hu_pos.le, Real.rpow_two]; ring).trans_le
          (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num))
      have hdiv2 : u ^ (1 / 4 : ℝ) / u ^ 2 = u ^ (-(7 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_sub hu_pos]; norm_num
      have hnum : (Real.log Q + (nK : ℝ) * Real.log (u + 4)) / u ^ 2 ≤
          (Real.log Q + 8 * (nK : ℝ)) * u ^ (-(7 / 4 : ℝ)) := by
        rw [add_div]
        have hA := mul_le_mul_of_nonneg_left hdiv1 hlogQ_nn; rw [← div_eq_mul_one_div] at hA
        have hB : (nK : ℝ) * Real.log (u + 4) / u ^ 2 ≤ 8 * (nK : ℝ) * u ^ (-(7 / 4 : ℝ)) := by
          calc _ ≤ (nK : ℝ) * (8 * u ^ (1 / 4 : ℝ)) / u ^ 2 := by gcongr
            _ = 8 * (nK : ℝ) * (u ^ (1 / 4 : ℝ) / u ^ 2) := by ring
            _ = _ := by rw [hdiv2]
        linarith
      exact hnum.trans ((mul_le_mul_of_nonneg_left hrpow_bd
        (by positivity : 0 ≤ Real.log Q + 8 * (nK : ℝ))).trans_eq (by ring))
    have hhalf_side : ∀ (ψ : (F ≃ₐ[K] F) →* ℂˣ) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
        ∑ ρ ∈ s₃.filter (fun ρ : ℂ ↦ T_cut < sgn * ρ.im), fnorm ψ ρ ≤
          8 * C_LO * (Real.log Q + 8 * (nK : ℝ)) *
            (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
            (x / a ^ 2) * T_cut ^ (-(1 / 4 : ℝ)) := fun ψ sgn hsgn ↦ by
      set sh := (s₃.filter fun ρ : ℂ ↦ T_cut < sgn * ρ.im).filter fun ρ ↦
        ρ ∈ criticalStrip ∧ ¬ isExc (χ ψ) ρ
      let kidx (ρ : ℂ) : ℕ := Nat.floor ((sgn * ρ.im - T_cut) / 2)
      set Khi : ℕ := sh.sup kidx + 1
      rw [hdrop_cs _ ψ, ← Finset.sum_fiberwise_of_maps_to (g := kidx) (t := Finset.range Khi)
        fun ρ hρ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := kidx) hρ))]
      have hstep : ∀ k ∈ Finset.range Khi,
          ∑ ρ ∈ sh.filter (fun ρ ↦ kidx ρ = k), fnorm ψ ρ ≤
            (8 * C_LO * (Real.log Q + 8 * (nK : ℝ)) * (x / a ^ 2) * T_cut ^ (-(1 / 4 : ℝ))) *
              ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := fun k _ ↦ by
        have hρ_le : ∀ ρ ∈ sh.filter (fun ρ ↦ kidx ρ = k), fnorm ψ ρ ≤
            (ord ψ ρ : ℝ) * (8 * x / ((T_cut + 2 * (k : ℝ)) ^ 2 * a ^ 2)) := fun ρ hρ ↦ by
          obtain ⟨hρ', hk⟩ := Finset.mem_filter.mp hρ
          obtain ⟨hρside, hcs, hnexc⟩ := Finset.mem_filter.mp hρ'
          have hside := (Finset.mem_filter.mp hρside).2
          have hcs' := (mem_criticalStrip_iff ρ).mp hcs
          have hk_lo : (k : ℝ) ≤ (sgn * ρ.im - T_cut) / 2 := hk ▸ Nat.floor_le (by linarith)
          have him_ge : T_cut + 2 * (k : ℝ) ≤ |ρ.im| := by
            rcases hsgn with rfl | rfl
            · exact (by linarith : T_cut + 2 * (k : ℝ) ≤ ρ.im).trans (le_abs_self _)
            · exact (by linarith : T_cut + 2 * (k : ℝ) ≤ -ρ.im).trans (neg_le_abs _)
          have hnorm_ge : (T_cut + 2 * (k : ℝ)) * a ≤ ‖ρ * (a : ℂ)‖ :=
            (mul_le_mul_of_nonneg_right him_ge ha_pos.le).trans
              ((by simp [abs_mul, abs_of_pos ha_pos] :
                |ρ.im| * a = |(ρ * (a : ℂ)).im|).trans_le (Complex.abs_im_le_norm _))
          have h1 := norm_bilatLaplace_tent_neg_le_div_norm_sq (z := ρ * (a : ℂ))
            (by simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
              sub_zero]; exact mul_pos hcs'.1 ha_pos)
          have hexp : Real.exp (ρ * (a : ℂ)).re ≤ x := by
            rw [← hexpa]
            exact Real.exp_le_exp.mpr (by simp only [Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, mul_zero, sub_zero]; nlinarith [hcs'.2])
          have hsq : (T_cut + 2 * (k : ℝ)) ^ 2 * a ^ 2 ≤ ‖ρ * (a : ℂ)‖ ^ 2 := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hnorm_ge 2
          rw [hfnorm_eq ψ ρ ⟨hcs, hnexc⟩]
          exact mul_le_mul_of_nonneg_left
            (h1.trans (div_le_div₀ (by positivity) (by gcongr) (by positivity) hsq))
            (Nat.cast_nonneg _)
        refine (Finset.sum_le_sum hρ_le).trans ?_; rw [← Finset.sum_mul]
        set ctr : ℝ := sgn * (T_cut + 2 * (k : ℝ) + 1)
        have hcnt := finset_sum_analyticOrderNatAt_le_bandZeroCount (χ ψ) (t := ctr)
          (S := sh.filter fun ρ ↦ kidx ρ = k) fun ρ hρ ↦ by
            obtain ⟨hρ', hk⟩ := Finset.mem_filter.mp hρ
            obtain ⟨hρside, hcs, _⟩ := Finset.mem_filter.mp hρ'
            have hcs' := (mem_criticalStrip_iff ρ).mp hcs
            have hside := (Finset.mem_filter.mp hρside).2
            have hk_lo : (k : ℝ) ≤ (sgn * ρ.im - T_cut) / 2 := hk ▸ Nat.floor_le (by linarith)
            have hk_hi : (sgn * ρ.im - T_cut) / 2 < (k : ℝ) + 1 := hk ▸ Nat.lt_floor_add_one _
            refine (mem_criticalHorizontalBand_iff ctr 1 ρ).mpr ⟨hcs'.1, hcs'.2, ?_⟩
            dsimp only [ctr]
            rcases hsgn with rfl | rfl <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hctr_abs : |ctr| + 3 = T_cut + 2 * (k : ℝ) + 4 := by
          dsimp only [ctr]
          rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul,
            abs_of_pos (by positivity)]; ring
        have hbd_cnt := hcnt.trans (hband ψ ctr); rw [hctr_abs] at hbd_cnt
        calc _ ≤ (C_LO * (Real.log Q + (nK : ℝ) * Real.log (T_cut + 2 * (k : ℝ) + 4))) *
              (8 * x / ((T_cut + 2 * (k : ℝ)) ^ 2 * a ^ 2)) :=
            mul_le_mul_of_nonneg_right hbd_cnt (by positivity)
          _ = 8 * C_LO * (x / a ^ 2) * ((Real.log Q + (nK : ℝ) *
                Real.log (T_cut + 2 * (k : ℝ) + 4)) / (T_cut + 2 * (k : ℝ)) ^ 2) := by
              have htk : T_cut + 2 * (k : ℝ) ≠ 0 := by positivity
              field_simp [ha_pos.ne', htk]
          _ ≤ 8 * C_LO * (x / a ^ 2) * ((Real.log Q + 8 * (nK : ℝ)) * T_cut ^ (-(1 / 4 : ℝ)) *
                ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hband_tail k) (by positivity)
          _ = _ := by ring
      calc ∑ k ∈ Finset.range Khi, ∑ ρ ∈ sh.filter (fun ρ ↦ kidx ρ = k), fnorm ψ ρ
          ≤ (8 * C_LO * (Real.log Q + 8 * (nK : ℝ)) * (x / a ^ 2) * T_cut ^ (-(1 / 4 : ℝ))) *
              ∑ k ∈ Finset.range Khi, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep
        _ ≤ _ := (mul_le_mul_of_nonneg_left (summable_succ_rpow_neg_three_halves.sum_le_tsum
            (Finset.range Khi) fun _ _ ↦ by positivity) (by positivity)).trans_eq (by ring)
    have hperψ : ∀ ψ, ∑ ρ ∈ s₃, fnorm ψ ρ ≤ 16 * C_LO * (Real.log Q + 8 * (nK : ℝ)) *
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) * (x / a ^ 2) * T_cut ^ (-(1 / 4 : ℝ)) := by
      intro ψ
      have hpart : ∑ ρ ∈ s₃, fnorm ψ ρ =
          (∑ ρ ∈ s₃.filter (fun ρ : ℂ ↦ T_cut < (1 : ℝ) * ρ.im), fnorm ψ ρ) +
          ∑ ρ ∈ s₃.filter (fun ρ : ℂ ↦ T_cut < (-1 : ℝ) * ρ.im), fnorm ψ ρ := by
        rw [← Finset.sum_filter_add_sum_filter_not s₃ (fun ρ : ℂ ↦ T_cut < (1 : ℝ) * ρ.im)]
        congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext ρ; simp only [Finset.mem_filter, one_mul, neg_mul, not_lt]
        refine ⟨fun ⟨hρ, hle⟩ ↦ ⟨hρ, ?_⟩, fun ⟨hρ, hlt⟩ ↦ ⟨hρ, by linarith⟩⟩
        have habs := (Finset.mem_filter.mp hρ).2
        rcases lt_or_ge ρ.im 0 with hneg | hnn
        · rwa [abs_of_neg hneg] at habs
        · rw [abs_of_nonneg hnn] at habs; linarith
      rw [hpart]; linarith [hhalf_side ψ 1 (Or.inl rfl), hhalf_side ψ (-1) (Or.inr rfl)]
    exact (Finset.sum_le_sum fun ψ _ ↦ hperψ ψ).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_galoisChar_eq_finrank_real]; ring)
  linarith

/-- Combined norm bound on the origin zero contribution and the `Re s = -1/2` contour integral in
the tent-weighted explicit formula. -/
public theorem contour_and_origin_norm_le {K F : Type}
    [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F]
    {𝔪 : Modulus K} (h𝔪 : IsAdmissibleModulus K F 𝔪) {C_LO x : ℝ}
    (hCLO : 0 < C_LO) (hx : Real.exp 6 ≤ x)
    (horig : ∀ ψ : (F ≃ₐ[K] F) →* ℂˣ,
      analyticOrderNatAt (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) 0 ≤ Module.finrank ℚ K)
    (hlogd : ∀ (ψ : (F ≃ₐ[K] F) →* ℂˣ) (t : ℝ),
      ‖-(deriv (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) (-1 / 2 + (t : ℂ) * Complex.I) /
          rayClassHeckeL (artinRayClassCharacter h𝔪 ψ) (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤
        C_LO * (Real.log (modulusAnalyticConductor K 𝔪 : ℝ) +
          (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3)))
    (ψ : (F ≃ₐ[K] F) →* ℂˣ) :
    ‖(analyticOrderNatAt (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) 0 : ℂ) *
        bilatLaplace tentContourWeight 0‖ +
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
      (-(deriv (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) (-1 / 2 + (t : ℂ) * Complex.I) /
          rayClassHeckeL (artinRayClassCharacter h𝔪 ψ) (-1 / 2 + (t : ℂ) * Complex.I))) *
        bilatLaplace tentContourWeight
          (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ))‖ ≤
      (Module.finrank ℚ K : ℝ) +
      8 * C_LO * (8 * Real.log (modulusAnalyticConductor K 𝔪 : ℝ) +
        32 * (Module.finrank ℚ K : ℝ)) *
        (∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))) / Real.log x ^ 2 := by
  set a : ℝ := Real.log x; set Q : ℝ := (modulusAnalyticConductor K 𝔪 : ℝ)
  set nK : ℕ := Module.finrank ℚ K
  have ha6 : 6 ≤ a := by
    dsimp only [a]; rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hx
  have ha_pos : 0 < a := by linarith
  have hlogQ_nn : 0 ≤ Real.log Q :=
    Real.log_nonneg (Nat.one_le_cast.mpr (one_le_modulusAnalyticConductor K 𝔪))
  have h1 : ‖(analyticOrderNatAt (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) 0 : ℂ) *
      bilatLaplace tentContourWeight 0‖ ≤ (nK : ℝ) := by
    rw [norm_mul, Complex.norm_natCast]
    exact (mul_le_mul (Nat.cast_le.mpr (horig ψ)) norm_bilatLaplace_tent_zero_le (norm_nonneg _)
      (Nat.cast_nonneg _)).trans_eq (mul_one _)
  have h2 : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
      (-(deriv (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) (-1 / 2 + (t : ℂ) * Complex.I) /
          rayClassHeckeL (artinRayClassCharacter h𝔪 ψ) (-1 / 2 + (t : ℂ) * Complex.I))) *
        bilatLaplace tentContourWeight (-(-1 / 2 + (t : ℂ) * Complex.I) * (a : ℂ))‖ ≤
      8 * C_LO * (8 * Real.log Q + 32 * (nK : ℝ)) *
        (∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))) / a ^ 2 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    set C₀ : ℝ := 8 * C_LO * (8 * Real.log Q + 32 * (nK : ℝ)) / a ^ 2
    have hpt : ∀ t : ℝ,
        ‖(-(deriv (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) (-1 / 2 + (t : ℂ) * Complex.I) /
            rayClassHeckeL (artinRayClassCharacter h𝔪 ψ) (-1 / 2 + (t : ℂ) * Complex.I))) *
          bilatLaplace tentContourWeight (-(-1 / 2 + (t : ℂ) * Complex.I) * (a : ℂ))‖ ≤
          C₀ * (1 + |t|) ^ (-(3 / 2 : ℝ)) := fun t ↦ by
      rw [norm_mul]
      have hden_pos : 0 < 1 / 4 + t ^ 2 := by positivity
      have hlt3 : 0 ≤ Real.log (|t| + 3) := Real.log_nonneg (by linarith [abs_nonneg t])
      calc _ ≤ (C_LO * (Real.log Q + (nK : ℝ) * Real.log (|t| + 3))) *
              (8 / (a ^ 2 * (1 / 4 + t ^ 2))) :=
            mul_le_mul (hlogd ψ t) (norm_bilatLaplace_tent_half_line_le ha_pos t) (norm_nonneg _)
              (by positivity)
        _ = (8 * C_LO / a ^ 2) * (Real.log Q * (1 / (1 / 4 + t ^ 2)) +
              (nK : ℝ) * (Real.log (|t| + 3) / (1 / 4 + t ^ 2))) := by
            field_simp [ha_pos.ne', hden_pos.ne']
        _ ≤ (8 * C_LO / a ^ 2) * (Real.log Q * (8 * (1 + |t|) ^ (-(3 / 2 : ℝ))) +
              (nK : ℝ) * (32 * (1 + |t|) ^ (-(3 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left (inv_quarter_add_sq_le t) hlogQ_nn)
              (mul_le_mul_of_nonneg_left (log_abs_add_three_div_quarter_add_sq_le t)
                (Nat.cast_nonneg _))) (by positivity)
        _ = C₀ * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by dsimp only [C₀]; ring
    have hint_le := norm_integral_le_of_norm_le
      (integrable_one_add_abs_rpow_neg_three_halves.const_mul C₀) (Eventually.of_forall hpt)
    rw [integral_const_mul] at hint_le
    exact (mul_le_mul (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])) hint_le
      (norm_nonneg _) zero_le_one).trans_eq (by dsimp only [C₀]; ring)
  linarith

end ZeroAndContourBounds

end NumberField.Chebotarev
