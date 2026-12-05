/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LFunctions.InghamDichotomy
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import PaperLib.NumberTheory.LFunctions.DirichletFourthMoment
import PaperLib.NumberTheory.LFunctions.InghamContour
import PaperLib.NumberTheory.LSeries.HybridLargeSieve
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Zero-Detection Dichotomy and Class II Bound for Bombieri's Zero-Density Theorem

This module proves the parametric Gaussian-smoothed Ingham--Bombieri zero-detection dichotomy
`PaperLib.DirichletCharacter.bombieri_zero_dichotomy` for zeros of nonprincipal primitive
Dirichlet $L$-functions in the critical strip, and the Class II critical-line fourth-moment and
mollifier bound `PaperLib.DirichletCharacter.exists_bombieri_classTwo_le`, unconditionally under
standard Lean axioms.

## Main results

- `PaperLib.DirichletCharacter.bombieri_zero_dichotomy`: Class I / Class II zero-detection dichotomy
  for nonprincipal primitive Dirichlet $L$-functions in the critical strip.
- `PaperLib.DirichletCharacter.exists_bombieri_classTwo_le`: Class II cardinality bound
  `C₂ * T * M₀^(4(1 - σ)/(3 - 2σ)) * (Q * T)^(ε / 2)` for `1`-separated primitive families.

## References

- E. Bombieri, *On the large sieve*, Mathematika 12 (1965), 201–225,
  `doi:10.1112/s0025579300005313`.
- H. Davenport, *Multiplicative Number Theory*, 2nd ed., Graduate Texts in Mathematics 74,
  Springer-Verlag, New York, 1980, `doi:10.1007/978-1-4757-5927-3`.
- H. L. Montgomery, *Topics in Multiplicative Number Theory*, Lecture Notes in Mathematics 227,
  Springer-Verlag, Berlin, 1971, `doi:10.1007/bfb0060851`.
-/

public section

open scoped BigOperators Topology _root_.DirichletCharacter
open Complex Real Filter Set Finset MeasureTheory intervalIntegral PaperLib
open _root_.DirichletCharacter

namespace PaperLib.DirichletCharacter

/-! ### Section 1: Parametric zero-detection dichotomy -/

private lemma ne_one_of_isPrimitive_of_two_le {q : ℕ} [NeZero q]
    {χ : _root_.DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hq : 2 ≤ q) : χ ≠ 1 := by
  intro h1
  have hc := (isPrimitive_def χ).mp hprim
  rw [h1, conductor_one] at hc; omega

private lemma cpow_neg_mul_cpow_eq_div_cpow_neg {n : ℕ} (hn : 1 ≤ n) {Y : ℝ} (hY : 0 < Y)
    (w : ℂ) : (n : ℂ) ^ (-w) * (Y : ℂ) ^ w = (((n : ℝ) / Y : ℝ) : ℂ) ^ (-w) := by
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdp : 0 < (n : ℝ) / Y := div_pos hnp hY
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hY.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hdp.ne'), ← Complex.exp_add,
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hnp.le, ← Complex.ofReal_log hY.le,
    ← Complex.ofReal_log hdp.le, Real.log_div hnp.ne' hY.ne']
  congr 1; push_cast; ring

private lemma bombieri_right_line_expansion {l : ℕ} [NeZero l] (χ : _root_.DirichletCharacter ℂ l)
    {X Y₁ : ℕ} (hX : 1 ≤ X) (hXY : X ≤ Y₁) {Y : ℝ} (hY : 1 ≤ Y) {ρ : ℂ} (hρ : 1 / 2 ≤ ρ.re) :
    (2 * (Real.pi : ℂ))⁻¹ *
        (∫ t : ℝ,
          χ.LFunction (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            _root_.DirichletCharacter.truncatedMoebiusMollifier χ X
              (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
              ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) =
      _root_.DirichletCharacter.inghamSmoothingWeight Y⁻¹ +
        (∑ n ∈ Finset.Ioc X Y₁,
          _root_.DirichletCharacter.inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)) +
        ∑' n : ℕ, if Y₁ < n then
          _root_.DirichletCharacter.inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0 := by
  have hY_pos : 0 < Y := by linarith
  let w : ℝ → ℂ := fun t ↦ (2 : ℂ) + (t : ℂ) * Complex.I
  let K : ℝ → ℂ := fun t ↦ (Complex.exp (w t ^ 2) / w t) * (Y : ℂ) ^ w t
  let a : ℕ → ℂ := fun n ↦
    (∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)) * χ n
  let F : ℕ → ℝ → ℂ := fun n t ↦ if X < n then a n * (n : ℂ) ^ (-(ρ + w t)) * K t else 0
  have hK_int : Integrable K := by
    simpa only [K, w, Complex.ofReal_ofNat] using
      integrable_gaussianMellinKernel hY_pos (c := 2) (by norm_num)
  have hK_bd : ∀ t : ℝ, ‖K t‖ ≤ (Real.exp 4 * Y ^ 2 / 2) * Real.exp (-t ^ 2) := fun t ↦ by
    have h := norm_gaussianMellinKernel_le hY_pos (c := 2) (by norm_num) t
    simpa only [K, w, Complex.ofReal_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) ^ 2 = 4 by norm_num, Real.rpow_two] using h
  have hF_bd : ∀ n : ℕ, ∀ t : ℝ, ‖F n t‖ ≤ (if X < n then
      (Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-t ^ 2) else 0) := by
    intro n t; by_cases hn : X < n
    · have hn1 : 1 ≤ n := by omega
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have ha_bd : ‖a n‖ ≤ (n : ℝ) := by
        dsimp only [a]; rw [norm_mul]
        exact (mul_le_mul (norm_inghamCoeff_divisor_part_le X n) (χ.norm_le_one n)
          (norm_nonneg _) (Nat.cast_nonneg _)).trans
          (by rw [mul_one]; exact Nat.cast_le.mpr (Nat.card_divisors_le_self n))
      have hnp : ‖(n : ℂ) ^ (-(ρ + w t))‖ ≤ (n : ℝ) ^ (-5 / 2 : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos, Complex.neg_re,
          show (ρ + w t).re = ρ.re + 2 by simp [w]]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      have hpow_eq : (n : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ) = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hnpos, show (1 : ℝ) + (-5 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
          Real.rpow_neg hnpos.le]
      simp only [F, hn, ↓reduceIte, norm_mul]
      calc ‖a n‖ * ‖(n : ℂ) ^ (-(ρ + w t))‖ * ‖K t‖
          ≤ ((n : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ)) * ((Real.exp 4 * Y ^ 2 / 2) * Real.exp (-t ^ 2)) :=
            mul_le_mul (mul_le_mul ha_bd hnp (norm_nonneg _) (Nat.cast_nonneg n))
              (hK_bd t) (norm_nonneg _) (by positivity)
        _ = (Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-t ^ 2) := by
            rw [hpow_eq]; ring
    · simp only [F, hn, ↓reduceIte, norm_zero, le_refl]
  have hw_cont : Continuous w := by fun_prop
  have hK_cont : Continuous K :=
    (Continuous.div (Complex.continuous_exp.comp (hw_cont.pow 2)) hw_cont fun t h0 ↦ by
      have := congrArg Complex.re h0; simp [w] at this).mul
      (continuous_iff_continuousAt.mpr fun t ↦ (DifferentiableAt.const_cpow differentiableAt_id
        (Or.inl (Complex.ofReal_ne_zero.mpr hY_pos.ne'))).continuousAt.comp hw_cont.continuousAt)
  have hF_cont : ∀ n : ℕ, Continuous (F n) := fun n ↦ by
    by_cases hn : X < n
    · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [F, hn, ↓reduceIte]
      refine (continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦ ?_)).mul hK_cont
      exact (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hn_ne)).continuousAt.comp
        (continuous_const.add hw_cont).continuousAt
    · simp only [F, hn, ↓reduceIte]; exact continuous_const
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n ↦ by
    have hgauss : Integrable fun t : ℝ ↦ (if X < n then
        (Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ else 0) * Real.exp (-t ^ 2) := by
      simpa only [neg_mul, one_mul] using (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
    refine hgauss.mono' (hF_cont n).aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    have h1 := hF_bd n t; split_ifs at h1 ⊢ <;> simpa using h1
  have hgauss_val : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
    simpa only [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
  have hS32_sum : Summable fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  have hF_sum_norm : Summable fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hS32_sum.mul_left (Real.exp 4 * Y ^ 2 / 2 * Real.sqrt Real.pi))
    by_cases hn : X < n
    · have hgi : Integrable fun t : ℝ ↦
          ((Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) * Real.exp (-t ^ 2) := by
        simpa only [neg_mul, one_mul] using (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
      calc ∫ t : ℝ, ‖F n t‖
          ≤ ∫ t : ℝ, ((Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
              Real.exp (-t ^ 2) := MeasureTheory.integral_mono (hF_int n).norm hgi fun t ↦ by
              have h1 := hF_bd n t; simp only [hn, ↓reduceIte] at h1; exact h1
        _ = (Real.exp 4 * Y ^ 2 / 2 * Real.sqrt Real.pi) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [MeasureTheory.integral_const_mul, hgauss_val]; ring
    · simp only [F, hn, ↓reduceIte, norm_zero, MeasureTheory.integral_zero]
      exact mul_nonneg (by positivity) (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hpt : ∀ t : ℝ,
      χ.LFunction (ρ + w t) * truncatedMoebiusMollifier χ X (ρ + w t) * K t =
        K t + ∑' n : ℕ, F n t := fun t ↦ by
    have hre : (ρ + w t).re = ρ.re + 2 := by simp [w]
    have hconv := LFunction_mul_truncatedMoebiusMollifier_sub_one_eq χ hX
      (s := ρ + w t) (by linarith)
    have hL_eq : χ.LFunction (ρ + w t) * truncatedMoebiusMollifier χ X (ρ + w t) =
        1 + ∑' n : ℕ, if X < n then a n * (n : ℂ) ^ (-(ρ + w t)) else 0 := by
      rw [add_comm (1 : ℂ)]; exact sub_eq_iff_eq_add.mp (by simpa only [a] using hconv)
    rw [hL_eq, add_mul, one_mul]; congr 1; rw [← tsum_mul_right]
    exact tsum_congr fun n ↦ by dsimp only [F]; split_ifs <;> simp
  have htsum_int : Integrable fun t : ℝ ↦ ∑' n : ℕ, F n t := by
    let S_32 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹
    have hL_cont : Continuous fun t : ℝ ↦ χ.LFunction (ρ + w t) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have hne : ρ + w t ≠ 1 := fun h ↦ by
          have hre := congrArg Complex.re h; simp [w] at hre; linarith
        exact ContinuousAt.comp (g := χ.LFunction)
          (differentiableAt_LFunction χ _ (.inl hne)).continuousAt
          (continuous_const.add hw_cont).continuousAt
    have hM_cont : Continuous fun t : ℝ ↦ truncatedMoebiusMollifier χ X (ρ + w t) := by
      rw [show (fun t : ℝ ↦ truncatedMoebiusMollifier χ X (ρ + w t)) = fun t ↦ ∑ m ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius m : ℂ) * χ m * (m : ℂ) ^ (-(ρ + w t)) from
        funext fun t ↦ truncatedMoebiusMollifier_def χ X (ρ + w t)]
      refine continuous_finsetSum _ fun m hm ↦ continuous_const.mul
        (continuous_iff_continuousAt.mpr fun t ↦ ?_)
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hm).1])
      exact (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hm_ne)).continuousAt.comp
        (continuous_const.add hw_cont).continuousAt
    have hsum_cont : Continuous fun t : ℝ ↦ ∑' n : ℕ, F n t := by
      rw [show (fun t : ℝ ↦ ∑' n : ℕ, F n t) = fun t ↦
          χ.LFunction (ρ + w t) * truncatedMoebiusMollifier χ X (ρ + w t) * K t - K t from
        funext fun t ↦ eq_sub_of_add_eq' (hpt t).symm]
      exact ((hL_cont.mul hM_cont).mul hK_cont).sub hK_cont
    have hdom_int : Integrable fun t : ℝ ↦ (Real.exp 4 * Y ^ 2 / 2 * S_32) * Real.exp (-t ^ 2) := by
      simpa only [neg_mul, one_mul] using (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
    refine hdom_int.mono' hsum_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    have hterm_bd : ∀ n : ℕ, ‖F n t‖ ≤
        (Real.exp 4 * Y ^ 2 / 2 * Real.exp (-t ^ 2)) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := fun n ↦ by
      have h1 := hF_bd n t; split_ifs at h1
      · exact h1.trans_eq (by ring)
      · exact h1.trans (by positivity)
    have hsumm_t : Summable fun n : ℕ ↦ ‖F n t‖ :=
      (hS32_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd
    calc ‖∑' n : ℕ, F n t‖ ≤ ∑' n : ℕ, ‖F n t‖ := norm_tsum_le_tsum_norm hsumm_t
      _ ≤ ∑' n : ℕ, (Real.exp 4 * Y ^ 2 / 2 * Real.exp (-t ^ 2)) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
          hsumm_t.tsum_le_tsum hterm_bd (hS32_sum.mul_left _)
      _ = (Real.exp 4 * Y ^ 2 / 2 * S_32) * Real.exp (-t ^ 2) := by rw [tsum_mul_left]; ring
  have hexchange : ∑' n : ℕ, ∫ t : ℝ, F n t = ∫ t : ℝ, ∑' n : ℕ, F n t :=
    MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum_norm
  have hterm_eq : ∀ n : ℕ, (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, F n t) =
      if X < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0 := fun n ↦ by
    by_cases hn : X < n
    · have hn1 : 1 ≤ n := by omega
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hF_rw : (fun t : ℝ ↦ F n t) = fun t : ℝ ↦ (a n * (n : ℂ) ^ (-ρ)) *
          ((Complex.exp (w t ^ 2) / w t) * (((n : ℝ) / Y : ℝ) : ℂ) ^ (-w t)) := by
        ext t; simp only [F, hn, ↓reduceIte, K]
        rw [show -(ρ + w t) = -ρ + (-w t) by ring, Complex.cpow_add _ _ hn_ne,
          ← cpow_neg_mul_cpow_eq_div_cpow_neg hn1 hY_pos (w t)]; ring
      rw [hF_rw, MeasureTheory.integral_const_mul, inghamCoeff_def, inghamSmoothingWeight_def]
      simp only [hn, ↓reduceIte, a, w]; ring
    · simp only [F, hn, ↓reduceIte, MeasureTheory.integral_zero, mul_zero]
  let c : ℕ → ℂ := fun n ↦ inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)
  have hc_summ : Summable fun n : ℕ ↦ if X < n then c n else 0 :=
    ((hF_sum_norm.of_norm_bounded fun n ↦
      MeasureTheory.norm_integral_le_integral_norm (F n)).mul_left _).congr hterm_eq
  have hfin_summ : Summable fun n : ℕ ↦ if n ∈ Finset.Ioc X Y₁ then c n else 0 :=
    summable_of_ne_finset_zero (s := Finset.Ioc X Y₁) fun _ h ↦ by simp [h]
  have hsplit_fun : (fun n : ℕ ↦ if X < n then c n else 0) =
      fun n ↦ (if n ∈ Finset.Ioc X Y₁ then c n else 0) + (if Y₁ < n then c n else 0) :=
    funext fun n ↦ by
      by_cases h1 : X < n <;> by_cases h2 : n ≤ Y₁ <;>
        simp [Finset.mem_Ioc, h1, h2, not_lt.mpr, Nat.lt_of_not_le]
      omega
  have htail_summ : Summable fun n : ℕ ↦ if Y₁ < n then c n else 0 := by
    rw [show (fun n : ℕ ↦ if Y₁ < n then c n else 0) =
        fun n ↦ (if X < n then c n else 0) - (if n ∈ Finset.Ioc X Y₁ then c n else 0) from
      funext fun n ↦ by rw [congrFun hsplit_fun n]; ring]
    exact hc_summ.sub hfin_summ
  have hW_inv : (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, K t) = inghamSmoothingWeight Y⁻¹ := by
    rw [inghamSmoothingWeight_eq_integral_inv (inv_pos.mpr hY_pos), inv_inv]
  have hfin_eq : (∑' n : ℕ, if n ∈ Finset.Ioc X Y₁ then c n else 0) = ∑ n ∈ Finset.Ioc X Y₁, c n :=
    (tsum_eq_sum fun _ hn ↦ by simp only [hn, ↓reduceIte]).trans
      (Finset.sum_congr rfl fun _ hn ↦ by simp only [hn, ↓reduceIte])
  calc (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, χ.LFunction (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          truncatedMoebiusMollifier χ X (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) / ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)
      = (2 * (Real.pi : ℂ))⁻¹ *
          ∫ t : ℝ, χ.LFunction (ρ + w t) * truncatedMoebiusMollifier χ X (ρ + w t) * K t := by
        simp only [w, K, mul_assoc]
    _ = (2 * (Real.pi : ℂ))⁻¹ * ((∫ t : ℝ, K t) + ∫ t : ℝ, ∑' n : ℕ, F n t) := by
        rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
          MeasureTheory.integral_add hK_int htsum_int]
    _ = inghamSmoothingWeight Y⁻¹ + ∑' n : ℕ, if X < n then c n else 0 := by
        rw [mul_add, hW_inv, ← hexchange, ← tsum_mul_left]; congr 1; exact tsum_congr hterm_eq
    _ = inghamSmoothingWeight Y⁻¹ + (∑ n ∈ Finset.Ioc X Y₁, c n) +
          ∑' n : ℕ, if Y₁ < n then c n else 0 := by
        rw [hsplit_fun, hfin_summ.tsum_add htail_summ, hfin_eq, add_assoc]

private lemma bombieri_tail_right_bound {l : ℕ} (χ : _root_.DirichletCharacter ℂ l)
    (X : ℕ) {M₀ Y η : ℝ} (hM₀ : 1 ≤ M₀) (hMY : M₀ ≤ Y) (hη_pos : 0 < η) (_hη_hi : η ≤ 1 / 8)
    {ρ : ℂ} (hρ : 1 / 2 ≤ ρ.re) :
    let Y₁ : ℕ := ⌊Y ^ (1 + η)⌋₊
    let A : ℝ := ((⌈4 / η⌉₊ + 4 : ℕ) : ℝ)
    let S₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹
    ‖∑' n : ℕ, if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0‖ ≤
      (Real.exp (A ^ 2) * S₂) * M₀⁻¹ := by
  intro Y₁ A S₂
  have hY1 : 1 ≤ Y := le_trans hM₀ hMY; have hY_pos : 0 < Y := by linarith
  have hA_eta : 4 ≤ A * η := by
    have : 4 / η ≤ A := by
      have : 4 / η ≤ (⌈4 / η⌉₊ : ℝ) := Nat.le_ceil _; dsimp only [A]; push_cast; linarith
    calc 4 = (4 / η) * η := by field_simp [hη_pos.ne']
      _ ≤ A * η := mul_le_mul_of_nonneg_right this hη_pos.le
  have hA_ge4 : 4 ≤ A := by
    have : 0 ≤ (⌈4 / η⌉₊ : ℝ) := Nat.cast_nonneg _; dsimp only [A]; push_cast; linarith
  have hS₂_sum : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hterm : ∀ n : ℕ, ‖if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0‖ ≤
      (Real.exp (A ^ 2) * M₀⁻¹) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := fun n ↦ by
    by_cases hn : Y₁ < n
    · have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hY1_lt : Y ^ (1 + η) < (n : ℝ) := (Nat.lt_of_floor_lt hn).trans_eq rfl
      have hW_bd := norm_inghamSmoothingWeight_div_le_rpow hY_pos hn1 (A := A) (by linarith)
      have hb_bd : ‖inghamCoeff X Y n‖ ≤ (n : ℝ) * (Real.exp (A ^ 2) * (Y / (n : ℝ)) ^ A) := by
        rw [inghamCoeff_def, norm_mul]
        exact mul_le_mul ((norm_inghamCoeff_divisor_part_le X n).trans
          (Nat.cast_le.mpr (Nat.card_divisors_le_self n))) hW_bd (norm_nonneg _) (Nat.cast_nonneg n)
      have hnp : ‖(n : ℂ) ^ (-ρ)‖ ≤ (n : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      have hdiv_eq : (Y / (n : ℝ)) ^ A = Y ^ A * (n : ℝ) ^ (-A) := by
        rw [Real.div_rpow hY_pos.le hn_pos.le, Real.rpow_neg hn_pos.le, div_eq_mul_inv]
      have hn_pow_eq : (n : ℝ) * (n : ℝ) ^ (-A) * (n : ℝ) ^ (-1 / 2 : ℝ) =
          (n : ℝ) ^ (5 / 2 - A) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
        calc (n : ℝ) * (n : ℝ) ^ (-A) * (n : ℝ) ^ (-1 / 2 : ℝ)
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-A) * (n : ℝ) ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((5 / 2 - A) + (-2 : ℝ)) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
          _ = (n : ℝ) ^ (5 / 2 - A) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
              rw [Real.rpow_add hn_pos, Real.rpow_neg hn_pos.le 2]
      have hn_rpow_le : (n : ℝ) ^ (5 / 2 - A) ≤ (Y ^ (1 + η)) ^ (5 / 2 - A) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hY_pos _) hY1_lt.le (by linarith)
      have hY_pow_le : Y ^ A * (Y ^ (1 + η)) ^ (5 / 2 - A) ≤ M₀⁻¹ := by
        rw [← Real.rpow_mul hY_pos.le, ← Real.rpow_add hY_pos]
        have hexp : A + (1 + η) * (5 / 2 - A) ≤ -1 := by
          linarith [(show A + (1 + η) * (5 / 2 - A) = 5 / 2 + 5 / 2 * η - A * η by ring)]
        calc Y ^ (A + (1 + η) * (5 / 2 - A)) ≤ Y ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hY1 hexp
          _ = Y⁻¹ := Real.rpow_neg_one Y
          _ ≤ M₀⁻¹ := inv_anti₀ (by linarith) hMY
      simp only [hn, ↓reduceIte, norm_mul]
      calc ‖inghamCoeff X Y n‖ * ‖χ n‖ * ‖(n : ℂ) ^ (-ρ)‖
          ≤ ((n : ℝ) * (Real.exp (A ^ 2) * (Y / (n : ℝ)) ^ A)) * 1 * (n : ℝ) ^ (-1 / 2 : ℝ) :=
            mul_le_mul (mul_le_mul hb_bd (χ.norm_le_one n) (norm_nonneg _) (by positivity))
              hnp (norm_nonneg _) (by positivity)
        _ = Real.exp (A ^ 2) *
              (Y ^ A * ((n : ℝ) * (n : ℝ) ^ (-A) * (n : ℝ) ^ (-1 / 2 : ℝ))) := by
            rw [hdiv_eq]; ring
        _ = Real.exp (A ^ 2) * (Y ^ A * (n : ℝ) ^ (5 / 2 - A) * ((n : ℝ) ^ (2 : ℝ))⁻¹) := by
            rw [hn_pow_eq]; ring
        _ ≤ Real.exp (A ^ 2) * (Y ^ A * (Y ^ (1 + η)) ^ (5 / 2 - A) * ((n : ℝ) ^ (2 : ℝ))⁻¹) := by
            gcongr
        _ ≤ (Real.exp (A ^ 2) * M₀⁻¹) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
            calc Real.exp (A ^ 2) * (Y ^ A * (Y ^ (1 + η)) ^ (5 / 2 - A) * ((n : ℝ) ^ (2 : ℝ))⁻¹)
                = Real.exp (A ^ 2) * (Y ^ A * (Y ^ (1 + η)) ^ (5 / 2 - A)) *
                    ((n : ℝ) ^ (2 : ℝ))⁻¹ := by ring
              _ ≤ Real.exp (A ^ 2) * M₀⁻¹ * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by gcongr
    · simp only [hn, ↓reduceIte, norm_zero]
      exact mul_nonneg (by positivity) (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hsumm_norm : Summable fun n : ℕ ↦
      ‖if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0‖ :=
    (hS₂_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  calc ‖∑' n : ℕ, if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0‖
      ≤ ∑' n : ℕ, ‖if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' n : ℕ, (Real.exp (A ^ 2) * M₀⁻¹) * ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
        hsumm_norm.tsum_le_tsum hterm (hS₂_sum.mul_left _)
    _ = (Real.exp (A ^ 2) * S₂) * M₀⁻¹ := by rw [tsum_mul_left]; ring

private lemma bombieri_left_line_truncation {l : ℕ} [NeZero l] (χ : _root_.DirichletCharacter ℂ l)
    {X : ℕ} {M₀ T Y σ δ C₀ A₀ B₀ : ℝ} (hC₀ : 0 < C₀) (hA₀ : 1 ≤ A₀) (hB₀ : 1 ≤ B₀)
    (hstrip_half : ∀ {q : ℕ} [NeZero q] (ψ : _root_.DirichletCharacter ℂ q) (t : ℝ),
      ‖ψ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₀ * (q : ℝ) ^ A₀ * (|t| + 4) ^ B₀)
    (hM₀ : 1 ≤ M₀) (hlM : (l : ℝ) ≤ M₀) (hTM : T ≤ M₀) (hXM : (X : ℝ) ≤ 2 * M₀) (hY : 1 ≤ Y)
    (hδ_pos : 0 < δ) (_hσ_lo : 1 / 2 + δ ≤ σ) {ρ : ℂ} (hρ_lo : σ ≤ ρ.re) (_hρ_hi : ρ.re < 1)
    (hρ_im : |ρ.im| ≤ T) :
    let V₀ : ℝ := Real.sqrt (2 * (A₀ + B₀ + 3) * Real.log (2 * M₀)) + 2
    let C_tail : ℝ :=
      4 * (C₀ * (5 : ℝ) ^ B₀ * 2 * Real.exp 1 * ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2))
    ‖(2 * (Real.pi : ℂ))⁻¹ *
        ∫ v : ℝ,
          χ.LFunction (ρ + (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
            _root_.DirichletCharacter.truncatedMoebiusMollifier χ X
              (ρ + (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
            (Complex.exp ((((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
              (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
            (Y : ℂ) ^ (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      (Real.exp 1 / (2 * Real.pi * δ)) * Y ^ (1 / 2 - σ) *
        (∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
          ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ *
          ‖_root_.DirichletCharacter.truncatedMoebiusMollifier χ X
            ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖) +
        (C_tail * δ⁻¹) * M₀⁻¹ := by
  intro V₀ C_tail
  have hV₀_nonneg : 0 ≤ V₀ := by positivity
  have hY_pos : 0 < Y := by linarith
  let a : ℝ := 1 / 2 - ρ.re
  have ha_neg : a < 0 := by dsimp only [a]; linarith
  have ha_abs : δ ≤ |a| := (by dsimp only [a]; linarith : δ ≤ -a).trans_eq (abs_of_neg ha_neg).symm
  have ha_sq : a ^ 2 ≤ 1 := by dsimp only [a]; nlinarith
  let w : ℝ → ℂ := fun v ↦ (a : ℂ) + (v : ℂ) * Complex.I
  have hρw_eq : ∀ v : ℝ, ρ + w v = (1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I := fun v ↦ by
    apply Complex.ext <;> simp [w, a]
  let L : ℝ → ℝ := fun t ↦ ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖
  let M : ℝ → ℝ := fun t ↦ ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖
  let f : ℝ → ℂ := fun v ↦
    χ.LFunction (ρ + w v) * truncatedMoebiusMollifier χ X (ρ + w v) *
      (Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v
  have hw_cont : Continuous w := by fun_prop
  have hf_cont : Continuous f := by
    have hL_c : Continuous fun v : ℝ ↦ χ.LFunction (ρ + w v) :=
      continuous_iff_continuousAt.mpr fun v ↦ by
        have hne : ρ + w v ≠ 1 := fun h ↦ by
          have := congrArg Complex.re (hρw_eq v ▸ h); norm_num at this
        exact ContinuousAt.comp (g := χ.LFunction)
          (differentiableAt_LFunction χ (ρ + w v) (.inl hne)).continuousAt
          (continuous_const.add hw_cont).continuousAt
    have hM_c : Continuous fun v : ℝ ↦ truncatedMoebiusMollifier χ X (ρ + w v) := by
      rw [show (fun v : ℝ ↦ truncatedMoebiusMollifier χ X (ρ + w v)) = fun v ↦ ∑ m ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius m : ℂ) * χ m * (m : ℂ) ^ (-(ρ + w v)) from
        funext fun v ↦ truncatedMoebiusMollifier_def χ X (ρ + w v)]
      refine continuous_finsetSum _ fun m hm ↦ continuous_const.mul
        (continuous_iff_continuousAt.mpr fun v ↦ ?_)
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hm).1])
      exact (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hm_ne)).continuousAt.comp
        (continuous_const.add hw_cont).continuousAt
    have hK_c1 : Continuous fun v : ℝ ↦ Complex.exp (w v ^ 2) / w v :=
      Continuous.div (Complex.continuous_exp.comp (hw_cont.pow 2)) hw_cont fun v h0 ↦ by
        have hre : (w v).re = 0 := by rw [h0, Complex.zero_re]
        have hwa : (w v).re = a := by simp [w]
        exact ha_neg.ne (hwa ▸ hre)
    have hK_c2 : Continuous fun v : ℝ ↦ (Y : ℂ) ^ w v :=
      continuous_iff_continuousAt.mpr fun v ↦ (DifferentiableAt.const_cpow differentiableAt_id
        (Or.inl (Complex.ofReal_ne_zero.mpr hY_pos.ne'))).continuousAt.comp hw_cont.continuousAt
    exact ((hL_c.mul hM_c).mul hK_c1).mul hK_c2
  have hK_bd : ∀ v : ℝ, ‖(Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v‖ ≤
      Real.exp 1 * δ⁻¹ * Y ^ a * Real.exp (-v ^ 2) := fun v ↦ by
    have hre : (w v).re = a := by simp [w]
    have him : (w v).im = v := by simp [w]
    have hw_ge : δ ≤ ‖w v‖ :=
      ha_abs.trans (by simpa only [hre, Real.norm_eq_abs] using Complex.abs_re_le_norm (w v))
    have hw2_re : (w v ^ 2).re = a ^ 2 - v ^ 2 := by rw [sq, Complex.mul_re, hre, him]; ring
    have hexp_a : Real.exp (a ^ 2 - v ^ 2) ≤ Real.exp 1 * Real.exp (-v ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    rw [norm_mul, norm_div, Complex.norm_exp, hw2_re,
      Complex.norm_cpow_eq_rpow_re_of_pos hY_pos, hre]
    calc (Real.exp (a ^ 2 - v ^ 2) / ‖w v‖) * Y ^ a
        ≤ (Real.exp 1 * Real.exp (-v ^ 2) / δ) * Y ^ a := by gcongr
      _ = Real.exp 1 * δ⁻¹ * Y ^ a * Real.exp (-v ^ 2) := by ring
  have hL_bd : ∀ v : ℝ, L (ρ.im + v) ≤
      C₀ * (5 : ℝ) ^ B₀ * M₀ ^ (A₀ + B₀) * (1 + |v|) ^ B₀ := fun v ↦ by
    have hlM' : (l : ℝ) ^ A₀ ≤ M₀ ^ A₀ := Real.rpow_le_rpow (Nat.cast_nonneg l) hlM (by linarith)
    have h5M : |ρ.im + v| + 4 ≤ (5 * M₀) * (1 + |v|) := by
      have h1 : |ρ.im + v| ≤ M₀ + |v| := (abs_add_le _ _).trans (by linarith)
      nlinarith [abs_nonneg v]
    have hpow : (|ρ.im + v| + 4) ^ B₀ ≤ (5 : ℝ) ^ B₀ * M₀ ^ B₀ * (1 + |v|) ^ B₀ := by
      calc (|ρ.im + v| + 4) ^ B₀ ≤ ((5 * M₀) * (1 + |v|)) ^ B₀ :=
            Real.rpow_le_rpow (by positivity) h5M (by linarith)
        _ = (5 : ℝ) ^ B₀ * M₀ ^ B₀ * (1 + |v|) ^ B₀ := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by norm_num) (by linarith)]
    calc L (ρ.im + v) ≤ C₀ * (l : ℝ) ^ A₀ * (|ρ.im + v| + 4) ^ B₀ := hstrip_half χ (ρ.im + v)
      _ ≤ C₀ * M₀ ^ A₀ * ((5 : ℝ) ^ B₀ * M₀ ^ B₀ * (1 + |v|) ^ B₀) := by gcongr
      _ = C₀ * (5 : ℝ) ^ B₀ * (M₀ ^ A₀ * M₀ ^ B₀) * (1 + |v|) ^ B₀ := by ring
      _ = C₀ * (5 : ℝ) ^ B₀ * M₀ ^ (A₀ + B₀) * (1 + |v|) ^ B₀ := by
          rw [← Real.rpow_add (by linarith)]
  have hM_bd : ∀ v : ℝ, M (ρ.im + v) ≤ 2 * M₀ := fun v ↦
    (norm_truncatedMoebiusMollifier_le χ X (by simp)).trans hXM
  have hf_norm_eq : ∀ v : ℝ, ‖f v‖ =
      L (ρ.im + v) * M (ρ.im + v) * ‖(Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v‖ :=
    fun v ↦ by simp only [f, L, M, hρw_eq v, norm_mul, mul_assoc]
  have hB_exp : ∀ v : ℝ, (1 + |v|) ^ B₀ * Real.exp (-(1 / 2 : ℝ) * v ^ 2) ≤
      (⌈B₀⌉₊.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := fun v ↦ by
    set k : ℕ := ⌈B₀⌉₊
    have h1 : (1 + |v|) ^ B₀ ≤ (1 + |v|) ^ k := Real.rpow_natCast _ k ▸
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg v]) (Nat.le_ceil B₀)
    have h2 : (1 + |v|) ^ k ≤ (k.factorial : ℝ) * Real.exp (1 + |v|) :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
        (Real.pow_div_factorial_le_exp (1 + |v|) (by positivity) k)).trans_eq (mul_comm _ _)
    have hq : 1 + |v| + (-(1 / 2 : ℝ) * v ^ 2) ≤ 2 + (-(1 / 4 : ℝ) * v ^ 2) := by
      have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v; nlinarith [sq_nonneg (1 / 2 * |v| - 1)]
    calc (1 + |v|) ^ B₀ * Real.exp (-(1 / 2 : ℝ) * v ^ 2)
        ≤ (k.factorial : ℝ) * Real.exp (1 + |v|) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
      _ = (k.factorial : ℝ) * Real.exp (1 + |v| + (-(1 / 2 : ℝ) * v ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (by positivity)
  have hf_all_bd : ∀ v : ℝ,
      ‖f v‖ ≤ (C₀ * (5 : ℝ) ^ B₀ * M₀ ^ (A₀ + B₀) * (2 * M₀) * Real.exp 1 * δ⁻¹ *
        ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2)) *
        Real.exp (-(1 / 4 : ℝ) * v ^ 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := fun v ↦ by
    have hYa : Y ^ a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY ha_neg.le
    have hexp_split : Real.exp (-v ^ 2) =
        Real.exp (-(1 / 2 : ℝ) * v ^ 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hK1 : ‖(Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v‖ ≤
        Real.exp 1 * δ⁻¹ * 1 * Real.exp (-v ^ 2) := (hK_bd v).trans (by gcongr)
    rw [hf_norm_eq v]
    calc L (ρ.im + v) * M (ρ.im + v) * ‖(Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v‖
        ≤ (C₀ * (5 : ℝ) ^ B₀ * M₀ ^ (A₀ + B₀) * (1 + |v|) ^ B₀) * (2 * M₀) *
            (Real.exp 1 * δ⁻¹ * 1 * Real.exp (-v ^ 2)) :=
          mul_le_mul (mul_le_mul (hL_bd v) (hM_bd v) (norm_nonneg _) (by positivity)) hK1
            (norm_nonneg _) (by positivity)
      _ = (C₀ * (5 : ℝ) ^ B₀ * M₀ ^ (A₀ + B₀) * (2 * M₀) * Real.exp 1 * δ⁻¹) *
            ((1 + |v|) ^ B₀ * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) *
            Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by rw [hexp_split]; ring
      _ ≤ (C₀ * (5 : ℝ) ^ B₀ * M₀ ^ (A₀ + B₀) * (2 * M₀) * Real.exp 1 * δ⁻¹) *
            ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * v ^ 2)) *
            Real.exp (-(1 / 2 : ℝ) * v ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hB_exp v) (by positivity)) (Real.exp_pos _).le
      _ = _ := by ring
  have hf_int : Integrable f := by
    have hdom : Integrable fun v : ℝ ↦ (C₀ * (5 : ℝ) ^ B₀ * M₀ ^ (A₀ + B₀) * (2 * M₀) *
        Real.exp 1 * δ⁻¹ * ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2)) *
        Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
      simpa only [neg_mul] using
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
    refine hdom.mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
    have h2 : Real.exp (-(1 / 2 : ℝ) * v ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg v])
    calc ‖f v‖ ≤ _ * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := hf_all_bd v
      _ ≤ _ * 1 := by gcongr
      _ = _ := mul_one _
  have hsplit := MeasureTheory.integral_add_compl (measurableSet_Ioc (a := -V₀) (b := V₀)) hf_int
  have hcore :
      ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ v in Set.Ioc (-V₀) V₀, f v‖ ≤
        (Real.exp 1 / (2 * Real.pi * δ)) * Y ^ (1 / 2 - σ) *
          ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v) := by
    have hYa : Y ^ a ≤ Y ^ (1 / 2 - σ) :=
      Real.rpow_le_rpow_of_exponent_le hY (by dsimp only [a]; linarith)
    have hbd_core : ∀ v : ℝ, ‖f v‖ ≤ (Real.exp 1 * δ⁻¹ * Y ^ (1 / 2 - σ)) *
        (Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v)) := fun v ↦ by
      have hK_c : ‖(Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v‖ ≤
          Real.exp 1 * δ⁻¹ * Y ^ (1 / 2 - σ) * Real.exp (-v ^ 2) := (hK_bd v).trans (by gcongr)
      rw [hf_norm_eq v]; exact (mul_le_mul_of_nonneg_left hK_c (by positivity)).trans_eq (by ring)
    have hg_cont : Continuous fun v : ℝ ↦ Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v) :=
      ((Real.continuous_exp.comp (continuous_pow 2).neg).mul
        ((continuous_norm_LFunction_half χ).comp (continuous_const.add continuous_id))).mul
        ((continuous_norm_truncatedMoebiusMollifier_half χ X).comp
          (continuous_const.add continuous_id))
    have hg_intOn : IntegrableOn (fun v : ℝ ↦ Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v))
        (Set.Ioc (-V₀) V₀) := hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hnorm_inv : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [norm_mul, hnorm_inv]
    calc (2 * Real.pi)⁻¹ * ‖∫ v in Set.Ioc (-V₀) V₀, f v‖
        ≤ (2 * Real.pi)⁻¹ * ∫ v in Set.Ioc (-V₀) V₀, ‖f v‖ := by
          gcongr; exact MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ (2 * Real.pi)⁻¹ * ∫ v in Set.Ioc (-V₀) V₀, (Real.exp 1 * δ⁻¹ * Y ^ (1 / 2 - σ)) *
            (Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v)) :=
          mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_on hf_int.norm.integrableOn
            (hg_intOn.const_mul _) measurableSet_Ioc fun v _ ↦ hbd_core v) (by positivity)
      _ = (Real.exp 1 / (2 * Real.pi * δ)) * Y ^ (1 / 2 - σ) *
            ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v) := by
          rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]; ring
  have htail :
      ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ v in (Set.Ioc (-V₀) V₀)ᶜ, f v‖ ≤ (C_tail * δ⁻¹) * M₀⁻¹ := by
    have hnorm_inv : ‖(2 * (Real.pi : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    have hexp_V₀ : Real.exp (-(1 / 2 : ℝ) * V₀ ^ 2) ≤ M₀ ^ (-(A₀ + B₀ + 3)) := by
      have harg_nn : 0 ≤ 2 * (A₀ + B₀ + 3) * Real.log (2 * M₀) := by
        have := Real.log_nonneg (by linarith : 1 ≤ 2 * M₀); positivity
      have hV₀_sq : 2 * (A₀ + B₀ + 3) * Real.log (2 * M₀) ≤ V₀ ^ 2 := by
        have hsq := Real.sq_sqrt harg_nn
        dsimp only [V₀]; nlinarith [Real.sqrt_nonneg (2 * (A₀ + B₀ + 3) * Real.log (2 * M₀))]
      calc Real.exp (-(1 / 2 : ℝ) * V₀ ^ 2)
          ≤ Real.exp (-(A₀ + B₀ + 3) * Real.log (2 * M₀)) := Real.exp_le_exp.mpr (by linarith)
        _ = (2 * M₀) ^ (-(A₀ + B₀ + 3)) := by
            rw [Real.rpow_def_of_pos (by linarith : 0 < 2 * M₀), mul_comm]
        _ ≤ M₀ ^ (-(A₀ + B₀ + 3)) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
            exact inv_anti₀ (by positivity)
              (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
    have hM_pow : M₀ ^ (A₀ + B₀) * (2 * M₀) * M₀ ^ (-(A₀ + B₀ + 3)) ≤ 2 * M₀⁻¹ := by
      have h1 : M₀ ^ (A₀ + B₀) * M₀ * M₀ ^ (-(A₀ + B₀ + 3)) = M₀ ^ (-2 : ℝ) := by
        conv_lhs => arg 1; arg 2; rw [← Real.rpow_one M₀]
        rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; congr 1; ring
      have h2 : M₀ ^ (-2 : ℝ) ≤ M₀⁻¹ :=
        (Real.rpow_le_rpow_of_exponent_le hM₀ (by norm_num)).trans_eq (Real.rpow_neg_one M₀)
      linarith [show M₀ ^ (A₀ + B₀) * (2 * M₀) * M₀ ^ (-(A₀ + B₀ + 3)) =
        2 * (M₀ ^ (A₀ + B₀) * M₀ * M₀ ^ (-(A₀ + B₀ + 3))) by ring]
    have hV₀_tail : ∀ v ∈ (Set.Ioc (-V₀) V₀)ᶜ,
        Real.exp (-(1 / 2 : ℝ) * v ^ 2) ≤ M₀ ^ (-(A₀ + B₀ + 3)) := fun v hv ↦ by
      rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
      have hV_le : V₀ ≤ |v| := hv.elim (fun h ↦ (le_neg.mpr h).trans (neg_le_abs v))
        (fun h ↦ h.le.trans (le_abs_self v))
      have hv2 : V₀ ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; exact sq_le_sq' (by linarith) hV_le
      exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_V₀
    let K_c : ℝ := C₀ * (5 : ℝ) ^ B₀ * 2 * Real.exp 1 *
      ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2) * δ⁻¹ * M₀⁻¹
    have hgauss4_int : Integrable fun v : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
      simpa only [neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
    have hgauss4_val : ∫ v : ℝ, Real.exp (-(1 / 4 : ℝ) * v ^ 2) ≤ 4 := by
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h1 : ∫ v : ℝ, Real.exp (-(1 / 4 : ℝ) * v ^ 2) = 2 * Real.sqrt Real.pi := by
        simpa only [neg_mul] using (integral_gaussian (1 / 4 : ℝ)).trans (by
          rw [div_eq_mul_inv, show (1 / 4 : ℝ)⁻¹ = 4 by norm_num, Real.sqrt_mul Real.pi_pos.le,
            hsqrt4]; ring)
      linarith [(Real.sqrt_le_sqrt Real.pi_lt_four.le).trans_eq hsqrt4]
    have hbd_tail : ∀ v ∈ (Set.Ioc (-V₀) V₀)ᶜ,
        ‖f v‖ ≤ K_c * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := fun v hv ↦ by
      have h1 := hf_all_bd v; have h2 := hV₀_tail v hv
      calc ‖f v‖ ≤ (C₀ * (5 : ℝ) ^ B₀ * M₀ ^ (A₀ + B₀) * (2 * M₀) * Real.exp 1 * δ⁻¹ *
            ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2)) *
            Real.exp (-(1 / 4 : ℝ) * v ^ 2) * M₀ ^ (-(A₀ + B₀ + 3)) := h1.trans (by gcongr)
        _ = (C₀ * (5 : ℝ) ^ B₀ * Real.exp 1 * ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2) * δ⁻¹) *
              (M₀ ^ (A₀ + B₀) * (2 * M₀) * M₀ ^ (-(A₀ + B₀ + 3))) *
              Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by ring
        _ ≤ (C₀ * (5 : ℝ) ^ B₀ * Real.exp 1 * ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2) * δ⁻¹) *
              (2 * M₀⁻¹) * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by gcongr
        _ = K_c * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by dsimp only [K_c]; ring
    rw [norm_mul]
    calc ‖(2 * (Real.pi : ℂ))⁻¹‖ * ‖∫ v in (Set.Ioc (-V₀) V₀)ᶜ, f v‖
        ≤ 1 * ∫ v in (Set.Ioc (-V₀) V₀)ᶜ, ‖f v‖ := mul_le_mul hnorm_inv
            (MeasureTheory.norm_integral_le_integral_norm _) (norm_nonneg _) zero_le_one
      _ ≤ ∫ v in (Set.Ioc (-V₀) V₀)ᶜ, K_c * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
          rw [one_mul]; exact MeasureTheory.setIntegral_mono_on hf_int.norm.integrableOn
            (hgauss4_int.const_mul K_c).integrableOn measurableSet_Ioc.compl hbd_tail
      _ ≤ K_c * ∫ v : ℝ, Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
          rw [MeasureTheory.integral_const_mul]
          exact mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_le_integral hgauss4_int
            (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)) (by positivity)
      _ ≤ K_c * 4 := by gcongr
      _ = (C_tail * δ⁻¹) * M₀⁻¹ := by dsimp only [C_tail, K_c]; ring
  calc ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ v : ℝ, f v‖
      = ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ v in Set.Ioc (-V₀) V₀, f v) +
          (2 * (Real.pi : ℂ))⁻¹ * (∫ v in (Set.Ioc (-V₀) V₀)ᶜ, f v)‖ := by rw [← hsplit, mul_add]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hcore htail)

private lemma bombieri_param_bounds {M₀ σ η : ℝ} (hM₀ : 4 ≤ M₀) (hσ_lo : 1 / 2 ≤ σ)
    (hσ_lt : σ < 1) (hη : 0 ≤ η) :
    let X : ℕ := ⌈M₀ ^ (1 / (3 - 2 * σ))⌉₊
    let Y : ℝ := M₀ ^ (2 / (3 - 2 * σ))
    let Y₁ : ℕ := ⌊Y ^ (1 + η)⌋₊
    1 ≤ X ∧ X ≤ Y₁ ∧ (X : ℝ) ≤ 2 * M₀ ∧ M₀ ≤ Y ∧ Y ≤ M₀ ^ 2 := by
  intro X Y Y₁
  have hM1 : 1 ≤ M₀ := by linarith
  have hexp1_lo : (1 / 2 : ℝ) ≤ 1 / (3 - 2 * σ) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hexp1_hi : 1 / (3 - 2 * σ) ≤ 1 := (one_div_le (by linarith) zero_lt_one).mpr (by linarith)
  have hexp2_lo : (1 : ℝ) ≤ 2 / (3 - 2 * σ) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hexp2_hi : 2 / (3 - 2 * σ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hMY : M₀ ≤ Y := by
    simpa only [Y, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM1 hexp2_lo
  have hYM2 : Y ≤ M₀ ^ 2 := by
    simpa only [Y, Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hM1 hexp2_hi
  have hM_half : (2 : ℝ) ≤ M₀ ^ (1 / 2 : ℝ) := by
    have h4 : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul (by norm_num)]; norm_num
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := h4
      _ ≤ M₀ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hM₀ (by norm_num)
  have hM_exp1_ge2 : (2 : ℝ) ≤ M₀ ^ (1 / (3 - 2 * σ)) :=
    hM_half.trans (Real.rpow_le_rpow_of_exponent_le hM1 hexp1_lo)
  have hM_exp1_leM : M₀ ^ (1 / (3 - 2 * σ)) ≤ M₀ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM1 hexp1_hi
  have hX1 : 1 ≤ X := Nat.one_le_ceil_iff.mpr (by linarith)
  have hX_lt : (X : ℝ) < M₀ ^ (1 / (3 - 2 * σ)) + 1 := Nat.ceil_lt_add_one (by linarith)
  have hX_le_2exp : (X : ℝ) ≤ 2 * M₀ ^ (1 / (3 - 2 * σ)) := by linarith
  have hX_le_Y : (X : ℝ) ≤ Y := by
    have hmul : 2 * M₀ ^ (1 / (3 - 2 * σ)) ≤ M₀ ^ (1 / (3 - 2 * σ)) * M₀ ^ (1 / (3 - 2 * σ)) :=
      mul_le_mul_of_nonneg_right hM_exp1_ge2 (by linarith)
    have hadd : M₀ ^ (1 / (3 - 2 * σ)) * M₀ ^ (1 / (3 - 2 * σ)) = Y := by
      rw [← Real.rpow_add (by linarith)]; dsimp only [Y]; congr 1; ring
    linarith
  have hY_le_Y1 : Y ≤ Y ^ (1 + η) :=
    (Real.rpow_one Y).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  exact ⟨hX1, Nat.le_floor (hX_le_Y.trans hY_le_Y1), hX_le_2exp.trans (by linarith), hMY, hYM2⟩

/-- **Parametric zero-detection dichotomy**: for every `ε > 0`, with
`δ₀ = min (1 / 8) (ε / 8)` and `η = min (1 / 8) (ε / 64)`, there exist `A₀, B₀ ≥ 1` and
`M_thresh ≥ 4` depending only on `ε` such that for every `Q ≥ 1`, `T ≥ 1`,
`1 / 2 + δ₀ ≤ σ < 1` with `M₀ := Q^2 + Q * T ≥ M_thresh`, setting
`X = ⌈M₀^(1 / (3 - 2σ))⌉₊`, `Y = M₀^(2 / (3 - 2σ))`, `Y₁ = ⌊Y^(1 + η)⌋₊`,
`V₀ = √(2 (A₀ + B₀ + 3) log (2 M₀)) + 2`, every zero `ρ` of `L(s, χ)` for a primitive character
`χ mod q` (`2 ≤ q ≤ Q`) with `σ ≤ Re ρ < 1` and `|Im ρ| ≤ T` satisfies Alternative (I) or (II). -/
theorem bombieri_zero_dichotomy {ε : ℝ} (hε : 0 < ε) :
    let δ₀ : ℝ := min (1 / 8) (ε / 8)
    let η : ℝ := min (1 / 8) (ε / 64)
    ∃ A₀ B₀ M_thresh : ℝ, 1 ≤ A₀ ∧ 1 ≤ B₀ ∧ 4 ≤ M_thresh ∧
      ∀ {Q : ℕ} {T σ : ℝ}, 1 ≤ Q → 1 ≤ T → 1 / 2 + δ₀ ≤ σ → σ < 1 →
        let M₀ : ℝ := (Q : ℝ) ^ 2 + (Q : ℝ) * T
        M_thresh ≤ M₀ →
        let X : ℕ := ⌈M₀ ^ (1 / (3 - 2 * σ))⌉₊
        let Y : ℝ := M₀ ^ (2 / (3 - 2 * σ))
        let Y₁ : ℕ := ⌊Y ^ (1 + η)⌋₊
        let V₀ : ℝ := Real.sqrt (2 * (A₀ + B₀ + 3) * Real.log (2 * M₀)) + 2
        (1 ≤ X ∧ X ≤ Y₁ ∧ (X : ℝ) ≤ 2 * M₀ ∧ M₀ ≤ Y ∧ Y ≤ M₀ ^ 2) ∧
        ∀ {q : ℕ} [NeZero q] (χ : _root_.DirichletCharacter ℂ q),
          2 ≤ q → q ≤ Q → χ.IsPrimitive →
          ∀ {ρ : ℂ}, σ ≤ ρ.re → ρ.re < 1 → |ρ.im| ≤ T → χ.LFunction ρ = 0 →
            1 / 4 ≤ ‖∑ n ∈ Finset.Ioc X Y₁,
              _root_.DirichletCharacter.inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)‖ ∨
            1 / 4 ≤ (Real.exp 1 / (2 * Real.pi * δ₀)) * Y ^ (1 / 2 - σ) *
              ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
                ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ *
                ‖_root_.DirichletCharacter.truncatedMoebiusMollifier χ X
                  ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ := by
  intro δ₀ η
  obtain ⟨C₀, A₀, B₀, hC₀, hA₀, hB₀, hstrip_half⟩ := exists_norm_LFunction_half_bound
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by linarith)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_hi : η ≤ 1 / 8 := min_le_left _ _
  let A_tail : ℝ := ((⌈4 / η⌉₊ + 4 : ℕ) : ℝ)
  let S₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹
  let C_tail_R : ℝ := Real.exp (A_tail ^ 2) * S₂
  let C_tail_L : ℝ :=
    4 * (C₀ * (5 : ℝ) ^ B₀ * 2 * Real.exp 1 * ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2))
  let M_thresh : ℝ := max 4 (2 * (Real.exp 1 + C_tail_R + C_tail_L * δ₀⁻¹))
  refine ⟨A₀, B₀, M_thresh, hA₀, hB₀, le_max_left _ _, ?_⟩
  intro Q T σ hQ hT hσ_lo hσ_lt M₀ hM_thresh X Y Y₁ V₀
  have hM4 : 4 ≤ M₀ := (le_max_left _ _).trans hM_thresh
  have hM1 : 1 ≤ M₀ := by linarith
  have hparams := bombieri_param_bounds hM4 (by linarith [hδ₀_pos] : 1 / 2 ≤ σ) hσ_lt hη_pos.le
  refine ⟨hparams, ?_⟩
  intro q _ χ hq2 hqQ hprim ρ hρ_lo hρ_hi hρ_im hL
  rcases hparams with ⟨hX1, hXY₁, hX_le_2M, hMY, _⟩
  have hY1 : 1 ≤ Y := le_trans hM1 hMY
  have hne : χ ≠ 1 := ne_one_of_isPrimitive_of_two_le hprim hq2
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
  have hqM : (q : ℝ) ≤ M₀ := by have hqQ' : (q : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hqQ; nlinarith
  have hTM : T ≤ M₀ := by nlinarith
  have hρ_half : 1 / 2 < ρ.re := by linarith
  have hexp := bombieri_right_line_expansion χ hX1 hXY₁ hY1 hρ_half.le (ρ := ρ)
  have hW_bd : ‖inghamSmoothingWeight Y⁻¹ - 1‖ ≤ Real.exp 1 * M₀⁻¹ :=
    (norm_inghamSmoothingWeight_inv_sub_one_le hY1).trans
      (mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith : 0 < M₀) hMY) (Real.exp_pos 1).le)
  have htailR := bombieri_tail_right_bound χ X hM1 hMY hη_pos hη_hi hρ_half.le (ρ := ρ)
  have hleft_shift := norm_ingham_contour_left_integral_le_of_ne_one hne X hY1 hL hρ_half hρ_hi
  have hleft_trunc := bombieri_left_line_truncation χ hC₀ hA₀ hB₀ hstrip_half hM1 hqM hTM
    hX_le_2M hY1 hδ₀_pos hσ_lo hρ_lo hρ_hi hρ_im
  set I_right : ℂ := (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ,
    χ.LFunction (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
      truncatedMoebiusMollifier χ X (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
      (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) / ((2 : ℂ) + (t : ℂ) * Complex.I)) *
      (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)
  set S_I : ℂ := ∑ n ∈ Finset.Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)
  set W_tail : ℂ := ∑' n : ℕ, if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0
  set I_II : ℝ := (Real.exp 1 / (2 * Real.pi * δ₀)) * Y ^ (1 / 2 - σ) *
    ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
      ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ *
      ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖
  have h1_eq : (1 : ℂ) = I_right - (inghamSmoothingWeight Y⁻¹ - 1) - S_I - W_tail := by
    rw [hexp]; ring
  have h1_tri : (1 : ℝ) ≤ ‖I_right‖ + ‖inghamSmoothingWeight Y⁻¹ - 1‖ + ‖S_I‖ + ‖W_tail‖ := by
    have hn1 : ‖I_right - (inghamSmoothingWeight Y⁻¹ - 1) - S_I - W_tail‖ = (1 : ℝ) := by
      simpa only [norm_one] using (congrArg norm h1_eq).symm
    have htri1 := norm_sub_le (I_right - (inghamSmoothingWeight Y⁻¹ - 1) - S_I) W_tail
    have htri2 := norm_sub_le (I_right - (inghamSmoothingWeight Y⁻¹ - 1)) S_I
    have htri3 := norm_sub_le I_right (inghamSmoothingWeight Y⁻¹ - 1)
    linarith
  have hI_right_bd : ‖I_right‖ ≤ I_II + (C_tail_L * δ₀⁻¹) * M₀⁻¹ := hleft_shift.trans hleft_trunc
  have herr_bd : (Real.exp 1 + C_tail_R + C_tail_L * δ₀⁻¹) * M₀⁻¹ ≤ 1 / 2 := by
    have hM2 : 2 * (Real.exp 1 + C_tail_R + C_tail_L * δ₀⁻¹) ≤ M₀ :=
      (le_max_right _ _).trans hM_thresh
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have hsum_ge : 1 / 2 ≤ ‖S_I‖ + I_II := by
    have : (Real.exp 1 + C_tail_R + C_tail_L * δ₀⁻¹) * M₀⁻¹ =
        Real.exp 1 * M₀⁻¹ + C_tail_R * M₀⁻¹ + (C_tail_L * δ₀⁻¹) * M₀⁻¹ := by ring
    linarith
  by_cases hI : 1 / 4 ≤ ‖S_I‖
  · exact Or.inl hI
  · exact Or.inr (by linarith)

/-! ### Section 2: Class II fourth-moment and mollifier bound -/

private lemma log_le_inv_mul_rpow {x α : ℝ} (hx : 1 ≤ x) (hα : 0 < α) :
    Real.log x ≤ α⁻¹ * x ^ α := by
  have hx_pos : 0 < x := by linarith
  have h1 : α * Real.log x ≤ Real.exp (α * Real.log x) := by
    linarith [Real.add_one_le_exp (α * Real.log x)]
  have hexp : Real.exp (α * Real.log x) = x ^ α := by rw [mul_comm, Real.rpow_def_of_pos hx_pos]
  rw [hexp] at h1
  calc Real.log x = α⁻¹ * (α * Real.log x) := by field_simp [hα.ne']
    _ ≤ α⁻¹ * x ^ α := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα.le)

private lemma log_two_mul_M_ge_one {M₀ : ℝ} (hM₀ : 4 ≤ M₀) : 1 ≤ Real.log (2 * M₀) := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp : Real.exp 1 ≤ (2 : ℝ) ^ (2 : ℕ) := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hlog := Real.log_le_log (Real.exp_pos 1) hexp
    rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog; linarith
  have hlog := Real.log_le_log (by positivity)
    (show (2 : ℝ) ^ (2 : ℕ) ≤ 2 * M₀ by norm_num; linarith)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog; linarith

private lemma sum_rpow_one_third_mul_two_thirds_le {ι : Type*} (s : Finset ι)
    {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, a i ^ (1 / 3 : ℝ) * b i ^ (2 / 3 : ℝ) ≤
      (∑ i ∈ s, a i) ^ (1 / 3 : ℝ) * (∑ i ∈ s, b i) ^ (2 / 3 : ℝ) := by
  set SA : ℝ := ∑ i ∈ s, a i; set SB : ℝ := ∑ i ∈ s, b i
  have hSA_nn : 0 ≤ SA := Finset.sum_nonneg ha; have hSB_nn : 0 ≤ SB := Finset.sum_nonneg hb
  rcases eq_or_lt_of_le hSA_nn with hSA0 | hSA_pos
  · have ha0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hSA0.symm
    have hlhs : ∑ i ∈ s, a i ^ (1 / 3 : ℝ) * b i ^ (2 / 3 : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [ha0 i hi, Real.zero_rpow (by norm_num), zero_mul]
    rw [hlhs, ← hSA0, Real.zero_rpow (by norm_num), zero_mul]
  rcases eq_or_lt_of_le hSB_nn with hSB0 | hSB_pos
  · have hb0 := (Finset.sum_eq_zero_iff_of_nonneg hb).mp hSB0.symm
    have hlhs : ∑ i ∈ s, a i ^ (1 / 3 : ℝ) * b i ^ (2 / 3 : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hb0 i hi, Real.zero_rpow (by norm_num), mul_zero]
    rw [hlhs, ← hSB0, Real.zero_rpow (by norm_num), mul_zero]
  have hsum := Finset.sum_le_sum fun i hi ↦ Real.geom_mean_le_arith_mean2_weighted
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (div_nonneg (ha i hi) hSA_nn) (div_nonneg (hb i hi) hSB_nn) (by norm_num)
  have hrhs : ∑ i ∈ s, ((1 / 3 : ℝ) * (a i / SA) + (2 / 3 : ℝ) * (b i / SB)) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
      ← Finset.sum_div, div_self hSA_pos.ne', div_self hSB_pos.ne']; norm_num
  have hlhs : ∑ i ∈ s, (a i / SA) ^ (1 / 3 : ℝ) * (b i / SB) ^ (2 / 3 : ℝ) =
      (∑ i ∈ s, a i ^ (1 / 3 : ℝ) * b i ^ (2 / 3 : ℝ)) / (SA ^ (1 / 3 : ℝ) * SB ^ (2 / 3 : ℝ)) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Real.div_rpow (ha i hi) hSA_nn, Real.div_rpow (hb i hi) hSB_nn]; ring
  rw [hlhs, hrhs, div_le_one (by positivity)] at hsum; exact hsum

private lemma intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * ∫ x in a..b, g x ^ 2 := by
  have hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  set A : ℝ := ∫ x in a..b, f x ^ 2; set B : ℝ := ∫ x in a..b, f x * g x
  set C : ℝ := ∫ x in a..b, g x ^ 2
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := fun t ↦ by
    have hnn : 0 ≤ ∫ x in a..b, (t * f x - g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    rw [show (fun x : ℝ ↦ (t * f x - g x) ^ 2) = fun x ↦
        t ^ 2 * f x ^ 2 - 2 * t * (f x * g x) + g x ^ 2 from funext fun x ↦ by ring,
      intervalIntegral.integral_add ((hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg2,
      intervalIntegral.integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn; linarith
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · by_contra hgt
    have hB_ne : B ≠ 0 := by intro h0; rw [← hA0, h0] at hgt; norm_num at hgt
    have hq := hquad ((C + 1) / (2 * B))
    rw [← hA0, zero_mul, zero_sub,
      show 2 * B * ((C + 1) / (2 * B)) = C + 1 by field_simp [hB_ne]] at hq; linarith
  · have hq := hquad (B / A)
    rw [show A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A by
        field_simp [hA_pos.ne']; ring, div_nonneg_iff] at hq
    rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

private lemma bombieri_classII_pointwise {σ Y V₀ K_δ c₀ : ℝ}
    (hY_pos : 0 < Y) (hV₀_nn : 0 ≤ V₀) (hK_δ_pos : 0 < K_δ) (hc₀_eq : c₀ = 1 / (512 * K_δ ^ 4))
    {L_fn M_fn : ℝ → ℝ} (hL_cont : Continuous L_fn) (hM_cont : Continuous M_fn) {γ : ℝ}
    (hlow : 1 / 4 ≤ K_δ * Y ^ (1 / 2 - σ) *
      ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * L_fn (γ + v) * M_fn (γ + v)) :
    c₀ ^ (1 / 3 : ℝ) ≤ Y ^ ((2 - 4 * σ) / 3) *
      (∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * L_fn (γ + v) ^ 4) ^ (1 / 3 : ℝ) *
      (∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * M_fn (γ + v) ^ 2) ^ (2 / 3 : ℝ) := by
  have hgauss_V₀ : ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) ≤ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hset : ∫ v in Set.Ioc (-V₀) V₀, Real.exp (-v ^ 2) ≤ ∫ v : ℝ, Real.exp (-v ^ 2) :=
      MeasureTheory.setIntegral_le_integral
        (by simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_sq zero_lt_one)
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    have hval : ∫ v : ℝ, Real.exp (-v ^ 2) = Real.sqrt Real.pi := by
      simpa only [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
    have hsqrt_le : Real.sqrt Real.pi ≤ 2 := (Real.sqrt_le_sqrt Real.pi_lt_four.le).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    linarith
  let I_core : ℝ := ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * L_fn (γ + v) * M_fn (γ + v)
  let I_L2 : ℝ := ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * L_fn (γ + v) ^ 2
  let I_L4 : ℝ := ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * L_fn (γ + v) ^ 4
  let I_M2 : ℝ := ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * M_fn (γ + v) ^ 2
  have hE_cont : Continuous fun v : ℝ ↦ Real.exp (-v ^ 2 / 2) :=
    Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)
  have hLg_cont : Continuous fun v : ℝ ↦ L_fn (γ + v) :=
    hL_cont.comp (continuous_const.add continuous_id)
  have hMg_cont : Continuous fun v : ℝ ↦ M_fn (γ + v) :=
    hM_cont.comp (continuous_const.add continuous_id)
  have hE_sq : ∀ v : ℝ, (Real.exp (-v ^ 2 / 2)) ^ 2 = Real.exp (-v ^ 2) := fun v ↦ by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hcs1 : I_core ^ 2 ≤ I_L2 * I_M2 := by
    have h1 := intervalIntegral_mul_sq_le (by linarith : -V₀ ≤ V₀)
      (f := fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) * L_fn (γ + x))
      (g := fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) * M_fn (γ + x))
      (hE_cont.mul hLg_cont).continuousOn (hE_cont.mul hMg_cont).continuousOn
    simpa only [mul_pow, hE_sq, show ∀ x : ℝ, (Real.exp (-x ^ 2 / 2) * L_fn (γ + x)) *
      (Real.exp (-x ^ 2 / 2) * M_fn (γ + x)) = Real.exp (-x ^ 2) * L_fn (γ + x) * M_fn (γ + x)
      from fun x ↦ by rw [← hE_sq x]; ring] using h1
  have hIL4_nn : 0 ≤ I_L4 := intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
  have hIM2_nn : 0 ≤ I_M2 := intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
  have hcs2 : I_L2 ^ 2 ≤ 2 * I_L4 := by
    have h2 := intervalIntegral_mul_sq_le (by linarith : -V₀ ≤ V₀)
      (f := fun x : ℝ ↦ Real.exp (-x ^ 2 / 2))
      (g := fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) * L_fn (γ + x) ^ 2)
      hE_cont.continuousOn (hE_cont.mul (hLg_cont.pow 2)).continuousOn
    have h2' : I_L2 ^ 2 ≤ (∫ v in (-V₀)..V₀, Real.exp (-v ^ 2)) * I_L4 := by
      simpa only [mul_pow, hE_sq, show ∀ x : ℝ, (L_fn (γ + x) ^ 2) ^ 2 = L_fn (γ + x) ^ 4 from
        fun _ ↦ by ring, show ∀ x : ℝ, Real.exp (-x ^ 2 / 2) *
          (Real.exp (-x ^ 2 / 2) * L_fn (γ + x) ^ 2) = Real.exp (-x ^ 2) * L_fn (γ + x) ^ 2 from
        fun x ↦ by rw [← hE_sq x]; ring] using h2
    exact h2'.trans (mul_le_mul_of_nonneg_right hgauss_V₀ hIL4_nn)
  have hcore_nn : 0 ≤ I_core :=
    (mul_nonneg_iff_of_pos_left (by positivity : 0 < K_δ * Y ^ (1 / 2 - σ))).mp (by linarith [hlow])
  have hI_4 : I_core ^ 4 ≤ 2 * I_L4 * I_M2 ^ 2 := by
    calc I_core ^ 4 = (I_core ^ 2) ^ 2 := by ring
      _ ≤ (I_L2 * I_M2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      _ = I_L2 ^ 2 * I_M2 ^ 2 := mul_pow _ _ 2
      _ ≤ (2 * I_L4) * I_M2 ^ 2 := mul_le_mul_of_nonneg_right hcs2 (sq_nonneg _)
      _ = 2 * I_L4 * I_M2 ^ 2 := by ring
  have hlow4 : (1 / 4 : ℝ) ^ 4 ≤ (K_δ * Y ^ (1 / 2 - σ)) ^ 4 * (2 * I_L4 * I_M2 ^ 2) :=
    (pow_le_pow_left₀ (by norm_num) hlow 4).trans_eq (mul_pow _ _ 4) |>.trans
      (mul_le_mul_of_nonneg_left hI_4 (pow_nonneg (by positivity) 4))
  have hY_pow_eq : (Y ^ (1 / 2 - σ)) ^ 4 = Y ^ (2 - 4 * σ) := by
    rw [← Real.rpow_natCast (Y ^ (1 / 2 - σ)) 4, ← Real.rpow_mul hY_pos.le]; congr 1; ring
  have hprod_ge : c₀ ≤ Y ^ (2 - 4 * σ) * I_L4 * I_M2 ^ 2 := by
    have hK_eq : (K_δ * Y ^ (1 / 2 - σ)) ^ 4 * (2 * I_L4 * I_M2 ^ 2) =
        (2 * K_δ ^ 4) * (Y ^ (2 - 4 * σ) * I_L4 * I_M2 ^ 2) := by rw [mul_pow, hY_pow_eq]; ring
    rw [hK_eq] at hlow4; rw [hc₀_eq, div_le_iff₀ (by positivity)]; linarith
  have hrpow :=
    Real.rpow_le_rpow (by rw [hc₀_eq]; positivity) hprod_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
  refine hrpow.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (sq_nonneg _), Real.mul_rpow (by positivity) hIL4_nn,
    ← Real.rpow_mul hY_pos.le, ← Real.rpow_natCast I_M2 2, ← Real.rpow_mul hIM2_nn,
    show (2 - 4 * σ) * (1 / 3 : ℝ) = (2 - 4 * σ) / 3 by ring,
    show ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 / 3 by norm_num]

private lemma sum_exp_neg_sq_le_four {R : Finset ℂ}
    (hsep : ∀ z₁ ∈ R, ∀ z₂ ∈ R, z₁ ≠ z₂ → 1 ≤ |z₁.im - z₂.im|) (u : ℝ) :
    ∑ z ∈ R, Real.exp (-(u - z.im) ^ 2) ≤ 4 := by
  classical
  have hhalf : ∀ (v₀ : ℝ) (S : Finset ℂ) (hs : ∀ z ∈ S, 0 ≤ z.im - v₀)
      (hS : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → 1 ≤ |z₁.im - z₂.im|),
      ∑ z ∈ S, Real.exp (-(v₀ - z.im) ^ 2) ≤ 2 := by
    intro v₀ S hs hS
    let kmap : ℂ → ℕ := fun z ↦ ⌊z.im - v₀⌋₊
    have hinj : Set.InjOn kmap (S : Set ℂ) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
      by_contra hne
      have hlo1 := Nat.floor_le (hs z₁ hz₁); have hhi1 := Nat.lt_floor_add_one (z₁.im - v₀)
      have hlo2 := Nat.floor_le (hs z₂ hz₂); have hhi2 := Nat.lt_floor_add_one (z₂.im - v₀)
      have hkeq : (kmap z₁ : ℝ) = (kmap z₂ : ℝ) := by exact_mod_cast heq
      have hdiff : |z₁.im - z₂.im| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith [hS z₁ hz₁ z₂ hz₂ hne]
    have hle_pow : ∀ z ∈ S, Real.exp (-(v₀ - z.im) ^ 2) ≤ Real.exp (-1) ^ kmap z := fun z hz ↦ by
      have hk_le : (kmap z : ℝ) ≤ z.im - v₀ := Nat.floor_le (hs z hz)
      have hsq1 : (kmap z : ℝ) ^ 2 ≤ (v₀ - z.im) ^ 2 := by
        nlinarith only [hk_le, (Nat.cast_nonneg (kmap z) : (0 : ℝ) ≤ (kmap z : ℝ))]
      have hk_sq : (kmap z : ℝ) ≤ (kmap z : ℝ) ^ 2 := by
        rcases eq_or_ne (kmap z) 0 with h0 | hne
        · simp [h0]
        · have hk1 : (1 : ℝ) ≤ (kmap z : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
          nlinarith only [hk1]
      calc Real.exp (-(v₀ - z.im) ^ 2) ≤ Real.exp (-(kmap z : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-1) ^ kmap z := by rw [← Real.exp_nat_mul]; congr 1; ring
    set N : ℕ := S.sup kmap + 1
    have hsub : S.image kmap ⊆ Finset.range N := fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := kmap) hz))
    have hexp_le : Real.exp (-1) ≤ 1 / 2 := by
      have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp2
    have hgeom : ∑ k ∈ Finset.range N, Real.exp (-1) ^ k ≤ 2 := by
      rw [geom_sum_eq (Real.exp_lt_one_iff.mpr (by norm_num)).ne, ← neg_div_neg_eq, neg_sub,
        neg_sub]
      have h1 : 1 - Real.exp (-1) ^ N ≤ 1 := by linarith [pow_nonneg (Real.exp_pos (-1)).le N]
      calc (1 - Real.exp (-1) ^ N) / (1 - Real.exp (-1))
          ≤ 1 / (1 - Real.exp (-1)) := div_le_div_of_nonneg_right h1 (by linarith [hexp_le])
        _ ≤ 1 / (1 / 2) := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
        _ = 2 := by norm_num
    calc ∑ z ∈ S, Real.exp (-(v₀ - z.im) ^ 2) ≤ ∑ z ∈ S, Real.exp (-1) ^ kmap z :=
          Finset.sum_le_sum hle_pow
      _ = ∑ k ∈ S.image kmap, Real.exp (-1) ^ k := (Finset.sum_image hinj).symm
      _ ≤ ∑ k ∈ Finset.range N, Real.exp (-1) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg (Real.exp_pos _).le _
      _ ≤ 2 := hgeom
  let Rpos := R.filter (fun z : ℂ ↦ u ≤ z.im); let Rneg := R.filter (fun z : ℂ ↦ z.im < u)
  have hpart : R = Rpos ∪ Rneg := by
    ext z; simp only [Rpos, Rneg, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hz ↦ by rcases le_or_gt u z.im with h | h <;> tauto,
      fun h ↦ by rcases h with h | h <;> exact h.1⟩
  have hdisj : Disjoint Rpos Rneg := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    linarith [(Finset.mem_filter.mp hz1).2, (Finset.mem_filter.mp hz2).2]
  have h1 := hhalf u Rpos (fun z hz ↦ by linarith [(Finset.mem_filter.mp hz).2])
    fun z₁ hz₁ z₂ hz₂ ↦ hsep z₁ (Finset.mem_filter.mp hz₁).1 z₂ (Finset.mem_filter.mp hz₂).1
  have h2_img : ∑ z ∈ Rneg, Real.exp (-(u - z.im) ^ 2) =
      ∑ z ∈ Rneg.image (- ·), Real.exp (-((-u) - z.im) ^ 2) := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ neg_injective h]
    exact Finset.sum_congr rfl fun z _ ↦ by simp only [Complex.neg_im]; ring_nf
  have h2 : ∑ z ∈ Rneg, Real.exp (-(u - z.im) ^ 2) ≤ 2 := by
    rw [h2_img]
    refine hhalf (-u) (Rneg.image (- ·)) (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ hne ↦ ?_)
    · rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      simp only [Complex.neg_im]; linarith [(Finset.mem_filter.mp hz).2]
    · rcases Finset.mem_image.mp hw₁ with ⟨z₁, hz₁, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨z₂, hz₂, rfl⟩
      simpa only [Complex.neg_im, neg_sub_neg, abs_sub_comm] using
        hsep z₁ (Finset.mem_filter.mp hz₁).1 z₂ (Finset.mem_filter.mp hz₂).1
          (fun h ↦ hne (congrArg Neg.neg h))
  rw [hpart, Finset.sum_union hdisj]; linarith

private lemma sum_intervalIntegral_exp_neg_sq_shift_le {R : Finset ℂ} {F : ℝ → ℝ}
    {V₀ T : ℝ} (hV₀ : 0 ≤ V₀) (_hT : 0 ≤ T) (hF_cont : Continuous F)
    (hF_nn : ∀ t : ℝ, 0 ≤ F t) (hR_im : ∀ ρ ∈ R, |ρ.im| ≤ T)
    (hsep : ∀ ρ₁ ∈ R, ∀ ρ₂ ∈ R, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) :
    ∑ ρ ∈ R, ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * F (ρ.im + v) ≤
      4 * ∫ u in (-(T + V₀))..(T + V₀), F u := by
  have hint_u : ∀ ρ ∈ R, IntervalIntegrable
      (fun u : ℝ ↦ Real.exp (-(u - ρ.im) ^ 2) * F u) volume (-(T + V₀)) (T + V₀) := fun ρ _ ↦
    ((by fun_prop : Continuous fun u : ℝ ↦
      Real.exp (-(u - ρ.im) ^ 2)).mul hF_cont).intervalIntegrable _ _
  have hle_each : ∀ ρ ∈ R, ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * F (ρ.im + v) ≤
        ∫ u in (-(T + V₀))..(T + V₀), Real.exp (-(u - ρ.im) ^ 2) * F u := fun ρ hρ ↦ by
    have hshift : ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * F (ρ.im + v) =
        ∫ u in (ρ.im - V₀)..(ρ.im + V₀), Real.exp (-(u - ρ.im) ^ 2) * F u := by
      have hfn : (fun v : ℝ ↦ Real.exp (-v ^ 2) * F (ρ.im + v)) =
          fun v ↦ Real.exp (-((v + ρ.im) - ρ.im) ^ 2) * F (v + ρ.im) :=
        funext fun v ↦ by rw [add_sub_cancel_right, add_comm ρ.im v]
      rw [hfn, intervalIntegral.integral_comp_add_right
        (fun u : ℝ ↦ Real.exp (-(u - ρ.im) ^ 2) * F u) ρ.im,
        show -V₀ + ρ.im = ρ.im - V₀ by ring, show V₀ + ρ.im = ρ.im + V₀ by ring]
    rw [hshift]; have him := abs_le.mp (hR_im ρ hρ)
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun u ↦ mul_nonneg (Real.exp_pos _).le (hF_nn u)) (hint_u ρ hρ)
  have hsum_int : ∑ ρ ∈ R, ∫ u in (-(T + V₀))..(T + V₀), Real.exp (-(u - ρ.im) ^ 2) * F u =
      ∫ u in (-(T + V₀))..(T + V₀), (∑ ρ ∈ R, Real.exp (-(u - ρ.im) ^ 2)) * F u := by
    rw [← intervalIntegral.integral_finsetSum fun ρ hρ ↦ hint_u ρ hρ]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [Finset.sum_mul]
  calc ∑ ρ ∈ R, ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * F (ρ.im + v)
      ≤ ∑ ρ ∈ R, ∫ u in (-(T + V₀))..(T + V₀), Real.exp (-(u - ρ.im) ^ 2) * F u :=
        Finset.sum_le_sum hle_each
    _ = ∫ u in (-(T + V₀))..(T + V₀), (∑ ρ ∈ R, Real.exp (-(u - ρ.im) ^ 2)) * F u := hsum_int
    _ ≤ ∫ u in (-(T + V₀))..(T + V₀), 4 * F u := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (((by fun_prop : Continuous fun u : ℝ ↦
            ∑ ρ ∈ R, Real.exp (-(u - ρ.im) ^ 2)).mul hF_cont).intervalIntegrable _ _)
          ((hF_cont.const_mul 4).intervalIntegrable _ _) fun u _ ↦
          mul_le_mul_of_nonneg_right (sum_exp_neg_sq_le_four hsep u) (hF_nn u)
    _ = 4 * ∫ u in (-(T + V₀))..(T + V₀), F u := intervalIntegral.integral_const_mul 4 F

private lemma sum_primitive_mollifier_integral_sq_le {Q X : ℕ} (hQ : 1 ≤ Q) (hX : 1 ≤ X)
    {T : ℝ} (hT : 1 ≤ T) :
    (∑ q ∈ Finset.Icc 1 Q,
      ∑ χ ∈ (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)).filter IsPrimitive,
        ∫ u in (-T)..T, ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) ≤
      132 * ((Q : ℝ) ^ 2 * T + (X : ℝ)) * (Real.log (X : ℝ) + 1) := by
  classical
  let a : ℕ → ℂ := fun n ↦ (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ))
  have hsplit : ∀ (q : ℕ) (χ : _root_.DirichletCharacter ℂ q) (u : ℝ),
      ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
        2 + 2 * ‖LargeSieve.dirichletPoly (Finset.Ioc 1 X)
          (fun n ↦ a n * χ (n : ZMod q)) u‖ ^ 2 := fun q χ u ↦ by
    have heq : truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) =
        1 + LargeSieve.dirichletPoly (Finset.Ioc 1 X) (fun n ↦ a n * χ (n : ZMod q)) u := by
      rw [truncatedMoebiusMollifier_def,
        LargeSieve.dirichletPoly_eq_sum_cpow
          (fun n hn ↦ by have := (Finset.mem_Ioc.mp hn).1; omega),
        show Finset.Icc 1 X = insert 1 (Finset.Ioc 1 X) by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega,
        Finset.sum_insert (by simp)]
      simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, map_one,
        Complex.one_cpow, mul_one]
      refine congrArg (1 + ·) (Finset.sum_congr rfl fun n hn ↦ ?_)
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)
      rw [show -((1 / 2 : ℂ) + (u : ℂ) * Complex.I) = -(1 / 2 : ℂ) + (-Complex.I * (u : ℂ)) by ring,
        Complex.cpow_add _ _ hn_ne]
      dsimp only [a]; ring
    have h1 := norm_add_le (1 : ℂ)
      (LargeSieve.dirichletPoly (Finset.Ioc 1 X) (fun n ↦ a n * χ (n : ZMod q)) u)
    have hsq : (‖(1 : ℂ)‖ + ‖LargeSieve.dirichletPoly (Finset.Ioc 1 X)
        (fun n ↦ a n * χ (n : ZMod q)) u‖) ^ 2 ≤ 2 + 2 * ‖LargeSieve.dirichletPoly (Finset.Ioc 1 X)
          (fun n ↦ a n * χ (n : ZMod q)) u‖ ^ 2 := by
      simp only [norm_one]
      nlinarith [sq_nonneg (1 - ‖LargeSieve.dirichletPoly (Finset.Ioc 1 X)
        (fun n ↦ a n * χ (n : ZMod q)) u‖)]
    exact heq ▸ (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hsq
  have hint_moll : ∀ (q : ℕ) (χ : _root_.DirichletCharacter ℂ q),
      ∫ u in (-T)..T, ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
        4 * T + 2 * ∫ u in (-T)..T,
          ‖LargeSieve.dirichletPoly (Finset.Ioc 1 X) (fun n ↦ a n * χ (n : ZMod q)) u‖ ^ 2 :=
    fun q χ ↦ by
    have hm_cont : Continuous fun u : ℝ ↦
        ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 :=
      (continuous_pow 2).comp (continuous_norm_truncatedMoebiusMollifier_half χ X)
    have hd_cont : Continuous fun u : ℝ ↦
        ‖LargeSieve.dirichletPoly (Finset.Ioc 1 X) (fun n ↦ a n * χ (n : ZMod q)) u‖ ^ 2 :=
      (continuous_pow 2).comp
        (LargeSieve.continuous_dirichletPoly (Finset.Ioc 1 X) (fun n ↦ a n * χ (n : ZMod q))).norm
    calc ∫ u in (-T)..T, ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2
        ≤ ∫ u in (-T)..T, (2 + 2 * ‖LargeSieve.dirichletPoly (Finset.Ioc 1 X)
            (fun n ↦ a n * χ (n : ZMod q)) u‖ ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith) (hm_cont.intervalIntegrable _ _)
            ((continuous_const.add (hd_cont.const_mul 2)).intervalIntegrable _ _)
            fun u _ ↦ hsplit q χ u
      _ = 4 * T + 2 * ∫ u in (-T)..T, ‖LargeSieve.dirichletPoly (Finset.Ioc 1 X)
            (fun n ↦ a n * χ (n : ZMod q)) u‖ ^ 2 := by
          rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
            ((hd_cont.const_mul 2).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const, smul_eq_mul]; ring
  have hcard_prim_sum : (∑ q ∈ Finset.Icc 1 Q,
      (((Finset.univ : Finset (_root_.DirichletCharacter ℂ q)).filter IsPrimitive).card : ℝ)) ≤
      (Q : ℝ) ^ 2 := by
    have hq_le : ∀ q ∈ Finset.Icc 1 Q,
        ((Finset.univ : Finset (_root_.DirichletCharacter ℂ q)).filter IsPrimitive).card ≤ Q :=
      fun q hq ↦ by
      have : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
      have hsub := Finset.card_filter_le (Finset.univ : Finset (_root_.DirichletCharacter ℂ q))
        IsPrimitive
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        card_eq_totient_of_hasEnoughRootsOfUnity] at hsub
      exact hsub.trans ((Nat.totient_le q).trans (Finset.mem_Icc.mp hq).2)
    have hnat : (∑ q ∈ Finset.Icc 1 Q,
        ((Finset.univ : Finset (_root_.DirichletCharacter ℂ q)).filter IsPrimitive).card) ≤ Q * Q :=
      (Finset.sum_le_sum hq_le).trans_eq (by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp)
    exact_mod_cast hnat.trans_eq (sq Q).symm
  have hsieve := PaperLib.LargeSieve.integral_largeSieve_dirichletPoly_Ioc_simple_le
    (Q := Q) (N := 1) (L := X) hQ le_rfl hX hT a
  have hdrop_tot :
      (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)).filter
          IsPrimitive, ∫ u in (-T)..T,
          ‖LargeSieve.dirichletPoly (Finset.Ioc 1 X) (fun n ↦ a n * χ (n : ZMod q)) u‖ ^ 2) ≤
        64 * ((Q : ℝ) ^ 2 * T + (X : ℝ)) * ∑ n ∈ Finset.Ioc 1 X, ‖a n‖ ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun q hq ↦ ?_) hsieve
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have htot_ge1 : (1 : ℝ) ≤ (q : ℝ) / q.totient := by
      rw [one_le_div (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1))]; exact_mod_cast Nat.totient_le q
    exact le_mul_of_one_le_left (Finset.sum_nonneg fun χ _ ↦
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _) htot_ge1
  have ha_sum : ∑ n ∈ Finset.Ioc 1 X, ‖a n‖ ^ 2 ≤ Real.log (X : ℝ) + 1 := by
    have hterm : ∀ n ∈ Finset.Ioc 1 X, ‖a n‖ ^ 2 ≤ (n : ℝ)⁻¹ := fun n hn ↦ by
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hmu : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      have hnp : ‖(n : ℂ) ^ (-(1 / 2 : ℂ))‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
      have hsq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num; exact Real.rpow_neg_one n
      dsimp only [a]; rw [norm_mul, hnp, mul_pow, hsq]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hmu) (by positivity)).trans_eq
        (one_mul _)
    calc ∑ n ∈ Finset.Ioc 1 X, ‖a n‖ ^ 2 ≤ ∑ n ∈ Finset.Ioc 1 X, (n : ℝ)⁻¹ :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ n ∈ Finset.Icc 1 X, (n : ℝ)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega,
            (Finset.mem_Ioc.mp hn).2⟩) fun _ _ _ ↦ by positivity
      _ ≤ Real.log (X : ℝ) + 1 := _root_.Nat.sum_Icc_inv_le_log_add_one hX
  have hlog_ge1 : 1 ≤ Real.log (X : ℝ) + 1 := by linarith [Real.log_natCast_nonneg X]
  have hQ2T_le : (Q : ℝ) ^ 2 * T ≤ ((Q : ℝ) ^ 2 * T + (X : ℝ)) * (Real.log (X : ℝ) + 1) :=
    (le_add_of_nonneg_right (Nat.cast_nonneg X)).trans (le_mul_of_one_le_right (by positivity)
      hlog_ge1)
  calc (∑ q ∈ Finset.Icc 1 Q,
        ∑ χ ∈ (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)).filter IsPrimitive,
          ∫ u in (-T)..T, ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2)
      ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)).filter
            IsPrimitive, (4 * T + 2 * ∫ u in (-T)..T,
              ‖LargeSieve.dirichletPoly (Finset.Ioc 1 X) (fun n ↦ a n * χ (n : ZMod q)) u‖ ^ 2) :=
        Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun χ _ ↦ hint_moll q χ
    _ = 4 * T * (∑ q ∈ Finset.Icc 1 Q,
          (((Finset.univ : Finset (_root_.DirichletCharacter ℂ q)).filter
            IsPrimitive).card : ℝ)) +
        2 * ∑ q ∈ Finset.Icc 1 Q,
            ∑ χ ∈ (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)).filter IsPrimitive,
              ∫ u in (-T)..T,
                ‖LargeSieve.dirichletPoly
                  (Finset.Ioc 1 X) (fun n ↦ a n * χ (n : ZMod q)) u‖ ^ 2 := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
          ← Finset.mul_sum]; ring
    _ ≤ 4 * T * (Q : ℝ) ^ 2 +
        2 * (64 * ((Q : ℝ) ^ 2 * T + (X : ℝ)) * ∑ n ∈ Finset.Ioc 1 X, ‖a n‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hcard_prim_sum (by positivity))
          (mul_le_mul_of_nonneg_left hdrop_tot (by norm_num))
    _ ≤ 4 * ((Q : ℝ) ^ 2 * T + (X : ℝ)) * (Real.log (X : ℝ) + 1) +
        128 * ((Q : ℝ) ^ 2 * T + (X : ℝ)) * (Real.log (X : ℝ) + 1) := by
        have h1 : 4 * T * (Q : ℝ) ^ 2 ≤
            4 * ((Q : ℝ) ^ 2 * T + (X : ℝ)) * (Real.log (X : ℝ) + 1) := by nlinarith [hQ2T_le]
        have h2 : 2 * (64 * ((Q : ℝ) ^ 2 * T + (X : ℝ)) * ∑ n ∈ Finset.Ioc 1 X, ‖a n‖ ^ 2) ≤
            128 * ((Q : ℝ) ^ 2 * T + (X : ℝ)) * (Real.log (X : ℝ) + 1) := by
          calc _ ≤ 2 * (64 * ((Q : ℝ) ^ 2 * T + (X : ℝ)) * (Real.log (X : ℝ) + 1)) := by gcongr
            _ = _ := by ring
        exact add_le_add h1 h2
    _ = 132 * ((Q : ℝ) ^ 2 * T + (X : ℝ)) * (Real.log (X : ℝ) + 1) := by ring

/-- **Class II fourth-moment and mollifier bound**: for any `ε > 0` and `A₀, B₀ ≥ 1` (with
`δ₀ = min (1 / 8) (ε / 8)`), there exists `C₂ > 0` such that any `1`-separated family `R₂(q, χ)`
(`2 ≤ q ≤ Q`, `χ` primitive) of points in `[σ, 1) × [-T, T]` satisfying Alternative (II) has
total cardinality at most `C₂ * T * M₀^(4(1 - σ)/(3 - 2σ)) * (Q * T)^(ε / 2)`. -/
theorem exists_bombieri_classTwo_le {ε A₀ B₀ : ℝ} (hε : 0 < ε) (hA₀ : 1 ≤ A₀) (hB₀ : 1 ≤ B₀) :
    let δ₀ : ℝ := min (1 / 8) (ε / 8)
    ∃ C₂ > (0 : ℝ), ∀ (Q : ℕ) {σ T : ℝ}
      (R₂ : ∀ q : ℕ, _root_.DirichletCharacter ℂ q → Finset ℂ),
      1 ≤ Q → 1 ≤ T → 1 / 2 + δ₀ ≤ σ → σ < 1 →
      let M₀ : ℝ := (Q : ℝ) ^ 2 + (Q : ℝ) * T
      4 ≤ M₀ →
      let X : ℕ := ⌈M₀ ^ (1 / (3 - 2 * σ))⌉₊
      let Y : ℝ := M₀ ^ (2 / (3 - 2 * σ))
      let V₀ : ℝ := Real.sqrt (2 * (A₀ + B₀ + 3) * Real.log (2 * M₀)) + 2
      (∀ q ∈ Finset.Icc 2 Q,
        ∀ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
            (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
          ∀ ρ ∈ R₂ q χ, σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      (∀ q ∈ Finset.Icc 2 Q,
        ∀ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
            (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
          (R₂ q χ : Set ℂ).Pairwise fun ρ₁ ρ₂ ↦ 1 ≤ |ρ₁.im - ρ₂.im|) →
      (∀ {q : ℕ} [NeZero q], q ∈ Finset.Icc 2 Q →
        ∀ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
            (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
          ∀ ρ ∈ R₂ q χ,
            1 / 4 ≤ (Real.exp 1 / (2 * Real.pi * δ₀)) * Y ^ (1 / 2 - σ) *
              ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
                ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ *
                ‖_root_.DirichletCharacter.truncatedMoebiusMollifier χ X
                  ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖) →
      (∑ q ∈ Finset.Icc 2 Q,
        ∑ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
            (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
          ((R₂ q χ).card : ℝ)) ≤
        C₂ * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ (ε / 2) := by
  intro δ₀
  let ε₁ : ℝ := min (1 / 8) (ε / 16)
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by linarith)
  have hε₁_le1 : ε₁ ≤ 1 / 8 := min_le_left _ _
  have hε₁_le2 : ε₁ ≤ ε / 16 := min_le_right _ _
  obtain ⟨C₄, hC₄, h4_bd⟩ := exists_sum_primitive_integral_norm_LFunction_fourth_le hε₁_pos
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by linarith)
  let K_δ : ℝ := Real.exp 1 / (2 * Real.pi * δ₀); have hK_δ_pos : 0 < K_δ := by positivity
  let c₀ : ℝ := 1 / (512 * K_δ ^ 4); have hc₀_pos : 0 < c₀ := by positivity
  let C_V : ℝ := (2 * (A₀ + B₀ + 3) + 4) * (4 * ε₁⁻¹)
  let C_L : ℝ := 4 * C₄ * C_V ^ (1 + ε₁); let C_log : ℝ := 1 + 4 * ε₁⁻¹
  let C_M : ℝ := 4 * 132 * (C_V + 2) * C_log
  let C₂ : ℝ := c₀ ^ (-(1 / 3 : ℝ)) * C_L ^ (1 / 3 : ℝ) * C_M ^ (2 / 3 : ℝ)
  refine ⟨C₂, by positivity, ?_⟩
  intro Q σ T R₂ hQ hT hσ_lo hσ_lt M₀ hM4 X Y V₀ hR_box hR_sep hR_low
  classical
  let P_char : ∀ q : ℕ, Finset (_root_.DirichletCharacter ℂ q) := fun q ↦
    @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
      (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q))
  rcases bombieri_param_bounds hM4 (by linarith [hδ₀_pos] : 1 / 2 ≤ σ) hσ_lt le_rfl with
    ⟨hX1, -, hX_le_2M, hMY, -⟩
  have hM1 : 1 ≤ M₀ := by linarith
  have hY_pos : 0 < Y := by linarith
  have hV₀_nn : 0 ≤ V₀ := by positivity
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
  have hQT1 : (1 : ℝ) ≤ (Q : ℝ) * T := one_le_mul_of_one_le_of_one_le hQ1 hT
  have hQ_le_QT : (Q : ℝ) ≤ (Q : ℝ) * T := le_mul_of_one_le_right (by positivity) hT
  have hM₀_le : M₀ ≤ 2 * ((Q : ℝ) * T) ^ 2 := by
    dsimp only [M₀]; nlinarith only [hQ_le_QT, hQT1, hQ1]
  have hlog_2M_bd : Real.log (2 * M₀) ≤ (4 * ε₁⁻¹) * ((Q : ℝ) * T) ^ ε₁ := by
    have hlog2 : Real.log 2 ≤ 1 :=
      (Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq
        (Real.log_exp 1)
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith only [hlog2]
    have h1 : Real.log (2 * M₀) ≤ 2 + 2 * Real.log ((Q : ℝ) * T) := by
      calc Real.log (2 * M₀) ≤ Real.log (4 * ((Q : ℝ) * T) ^ 2) :=
            Real.log_le_log (by positivity) (by linarith only [hM₀_le])
        _ = Real.log 4 + 2 * Real.log ((Q : ℝ) * T) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
        _ ≤ 2 + 2 * Real.log ((Q : ℝ) * T) := by linarith only [hlog4]
    have h3 := log_le_inv_mul_rpow hQT1 hε₁_pos
    have h2' : 1 ≤ ε₁⁻¹ * ((Q : ℝ) * T) ^ ε₁ := one_le_mul_of_one_le_of_one_le
      ((one_le_inv₀ hε₁_pos).mpr (by linarith only [hε₁_le1])) (Real.one_le_rpow hQT1 hε₁_pos.le)
    linarith only [h1, h3, h2']
  have hV₀_le : 1 + V₀ ≤ C_V * ((Q : ℝ) * T) ^ ε₁ := by
    have hlog2M_ge1 := log_two_mul_M_ge_one hM4
    have harg_nn : 0 ≤ 2 * (A₀ + B₀ + 3) * Real.log (2 * M₀) := by positivity
    have hsqrt : Real.sqrt (2 * (A₀ + B₀ + 3) * Real.log (2 * M₀)) ≤
        2 * (A₀ + B₀ + 3) * Real.log (2 * M₀) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by linarith only [harg_nn], by nlinarith only [harg_nn]⟩
    have h1V : 1 + V₀ ≤ (2 * (A₀ + B₀ + 3) + 4) * Real.log (2 * M₀) := by
      dsimp only [V₀]; nlinarith only [hsqrt, hlog2M_ge1]
    exact h1V.trans ((mul_le_mul_of_nonneg_left hlog_2M_bd (by positivity)).trans_eq
      (by dsimp only [C_V]; ring))
  let T_ext : ℝ := T + V₀
  have hT_ext1 : 1 ≤ T_ext := by dsimp only [T_ext]; linarith only [hT, hV₀_nn]
  have hT_ext_le : T_ext ≤ C_V * T * ((Q : ℝ) * T) ^ ε₁ := by
    have h1 : T_ext ≤ T * (1 + V₀) := by dsimp only [T_ext]; nlinarith only [hT, hV₀_nn]
    exact h1.trans ((mul_le_mul_of_nonneg_left hV₀_le (by positivity)).trans_eq (by ring))
  let I_L : ∀ q : ℕ, _root_.DirichletCharacter ℂ q → ℂ → ℝ := fun q χ ρ ↦
    if hq : 1 ≤ q then
      let _ : NeZero q := ⟨Nat.ne_of_gt hq⟩
      ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
        ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ ^ 4
    else 0
  let I_M : ∀ q : ℕ, _root_.DirichletCharacter ℂ q → ℂ → ℝ := fun _ χ ρ ↦
    ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
      ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ ^ 2
  let P : Finset (Σ q : ℕ, Σ _χ : _root_.DirichletCharacter ℂ q, ℂ) :=
    (Finset.Icc 2 Q).sigma fun q ↦ (P_char q).sigma (R₂ q)
  have hpt : ∀ p ∈ P, c₀ ^ (1 / 3 : ℝ) ≤ Y ^ ((2 - 4 * σ) / 3) *
      I_L p.1 p.2.1 p.2.2 ^ (1 / 3 : ℝ) * I_M p.1 p.2.1 p.2.2 ^ (2 / 3 : ℝ) := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hq, hp2⟩; rcases Finset.mem_sigma.mp hp2 with ⟨hχ, hρ⟩
    have hq1 : 1 ≤ p.1 := by have := (Finset.mem_Icc.mp hq).1; omega
    have : NeZero p.1 := ⟨Nat.ne_of_gt hq1⟩
    simpa only [I_L, hq1, ↓reduceDIte] using
      bombieri_classII_pointwise hY_pos hV₀_nn hK_δ_pos rfl (continuous_norm_LFunction_half p.2.1)
        (continuous_norm_truncatedMoebiusMollifier_half p.2.1 X) (hR_low hq p.2.1 hχ p.2.2 hρ)
  have hIL_nn : ∀ p ∈ P, 0 ≤ I_L p.1 p.2.1 p.2.2 := fun p _ ↦ by
    dsimp only [I_L]; split_ifs
    · exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
    · exact le_rfl
  have hIM_nn : ∀ p ∈ P, 0 ≤ I_M p.1 p.2.1 p.2.2 := fun _ _ ↦
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
  have hsum_P : (P.card : ℝ) * c₀ ^ (1 / 3 : ℝ) ≤
      Y ^ ((2 - 4 * σ) / 3) * (∑ p ∈ P, I_L p.1 p.2.1 p.2.2) ^ (1 / 3 : ℝ) *
        (∑ p ∈ P, I_M p.1 p.2.1 p.2.2) ^ (2 / 3 : ℝ) := by
    have hsum1 : (P.card : ℝ) * c₀ ^ (1 / 3 : ℝ) ≤ Y ^ ((2 - 4 * σ) / 3) *
        ∑ p ∈ P, I_L p.1 p.2.1 p.2.2 ^ (1 / 3 : ℝ) * I_M p.1 p.2.1 p.2.2 ^ (2 / 3 : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp ↦ (hpt p hp).trans_eq (by ring)
    exact hsum1.trans ((mul_le_mul_of_nonneg_left
      (sum_rpow_one_third_mul_two_thirds_le P hIL_nn hIM_nn)
      (Real.rpow_nonneg hY_pos.le _)).trans_eq (by ring))
  have hIL_sum : ∑ p ∈ P, I_L p.1 p.2.1 p.2.2 ≤ C_L * T * M₀ * ((Q : ℝ) * T) ^ (3 * ε₁) := by
    rw [show ∑ p ∈ P, I_L p.1 p.2.1 p.2.2 =
      ∑ q ∈ Finset.Icc 2 Q, ∑ χ ∈ P_char q, ∑ ρ ∈ R₂ q χ, I_L q χ ρ by
      dsimp only [P]; simp only [Finset.sum_sigma]]
    have hshift :
        ∑ q ∈ Finset.Icc 2 Q, ∑ χ ∈ P_char q, ∑ ρ ∈ R₂ q χ, I_L q χ ρ ≤
          4 * ∑ q ∈ (Finset.Icc 2 Q).attach, ∑ χ ∈ P_char q.1,
            let _ : NeZero q.1 := ⟨by have := (Finset.mem_Icc.mp q.2).1; omega⟩
            ∫ u in (-T_ext)..T_ext, ‖χ.LFunction ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 4 := by
      rw [Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 2 Q)
        (fun q ↦ ∑ χ ∈ P_char q, ∑ ρ ∈ R₂ q χ, I_L q χ ρ)]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      have hq1 : 1 ≤ q.1 := by have := (Finset.mem_Icc.mp q.2).1; omega
      have : NeZero q.1 := ⟨Nat.ne_of_gt hq1⟩
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun χ hχ ↦ ?_
      simp only [I_L, hq1, ↓reduceDIte]
      exact sum_intervalIntegral_exp_neg_sq_shift_le hV₀_nn (by linarith only [hT, hV₀_nn])
        (F := fun t : ℝ ↦ ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4)
        ((continuous_norm_LFunction_half χ).pow 4) (fun _ ↦ pow_nonneg (norm_nonneg _) 4)
        (fun ρ hρ ↦ (hR_box q.1 q.2 χ hχ ρ hρ).2.2) (hR_sep q.1 q.2 χ hχ)
    have h4_q : ∀ q ∈ (Finset.Icc 2 Q).attach,
        (∑ χ ∈ P_char q.1, let _ : NeZero q.1 := ⟨by have := (Finset.mem_Icc.mp q.2).1; omega⟩
          ∫ u in (-T_ext)..T_ext, ‖χ.LFunction ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 4) ≤
        C₄ * ((Q : ℝ) * T_ext) ^ (1 + ε₁) := fun q _ ↦ by
      have : NeZero q.1 := ⟨by have := (Finset.mem_Icc.mp q.2).1; omega⟩
      have hqQ : (q.1 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp q.2).2
      have h4' := @h4_bd q.1 _ (Classical.decPred _) T_ext hT_ext1
      exact h4'.trans (by gcongr)
    have hQ_card : (((Finset.Icc 2 Q).attach).card : ℝ) ≤ (Q : ℝ) := by
      rw [Finset.card_attach]
      have hcard_nat : (Finset.Icc 2 Q).card ≤ Q :=
        (Finset.card_le_card (Finset.Icc_subset_Icc_left (by norm_num : 1 ≤ 2))).trans_eq
          (by rw [Nat.card_Icc]; simp)
      exact_mod_cast hcard_nat
    have hQT_ext : ((Q : ℝ) * T_ext) ^ (1 + ε₁) ≤
        C_V ^ (1 + ε₁) * (Q : ℝ) * T * ((Q : ℝ) * T) ^ (3 * ε₁) := by
      have hQText_le : (Q : ℝ) * T_ext ≤ C_V * ((Q : ℝ) * T) * ((Q : ℝ) * T) ^ ε₁ :=
        (mul_le_mul_of_nonneg_left hT_ext_le (by positivity)).trans_eq (by ring)
      have hpow_comb : (C_V * ((Q : ℝ) * T) * ((Q : ℝ) * T) ^ ε₁) ^ (1 + ε₁) =
          C_V ^ (1 + ε₁) * ((Q : ℝ) * T) ^ (1 + 2 * ε₁ + ε₁ ^ 2) := by
        have hQT_rpow : ((Q : ℝ) * T) * ((Q : ℝ) * T) ^ ε₁ = ((Q : ℝ) * T) ^ (1 + ε₁) := by
          conv_lhs => arg 1; rw [← Real.rpow_one ((Q : ℝ) * T)]
          exact (Real.rpow_add (by positivity : 0 < (Q : ℝ) * T) _ _).symm
        rw [mul_assoc, hQT_rpow, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity)]
        congr 1; congr 1; ring
      have hexp_le : 1 + 2 * ε₁ + ε₁ ^ 2 ≤ 1 + 3 * ε₁ := by nlinarith only [hε₁_pos, hε₁_le1]
      calc ((Q : ℝ) * T_ext) ^ (1 + ε₁)
          ≤ (C_V * ((Q : ℝ) * T) * ((Q : ℝ) * T) ^ ε₁) ^ (1 + ε₁) :=
            Real.rpow_le_rpow (by positivity) hQText_le (by positivity)
        _ = C_V ^ (1 + ε₁) * ((Q : ℝ) * T) ^ (1 + 2 * ε₁ + ε₁ ^ 2) := hpow_comb
        _ ≤ C_V ^ (1 + ε₁) * ((Q : ℝ) * T) ^ (1 + 3 * ε₁) := by gcongr
        _ = C_V ^ (1 + ε₁) * (Q : ℝ) * T * ((Q : ℝ) * T) ^ (3 * ε₁) := by
            rw [Real.rpow_add (by positivity : 0 < (Q : ℝ) * T) 1 (3 * ε₁), Real.rpow_one]; ring
    have hQ2M : (Q : ℝ) ^ 2 ≤ M₀ :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg Q) (by linarith only [hT]))
    calc ∑ q ∈ Finset.Icc 2 Q, ∑ χ ∈ P_char q, ∑ ρ ∈ R₂ q χ, I_L q χ ρ
        ≤ 4 * ∑ _q ∈ (Finset.Icc 2 Q).attach, (C₄ * ((Q : ℝ) * T_ext) ^ (1 + ε₁)) :=
          hshift.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h4_q) (by norm_num))
      _ = 4 * (((Finset.Icc 2 Q).attach).card : ℝ) * C₄ * ((Q : ℝ) * T_ext) ^ (1 + ε₁) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 4 * (Q : ℝ) * C₄ * (C_V ^ (1 + ε₁) * (Q : ℝ) * T * ((Q : ℝ) * T) ^ (3 * ε₁)) := by gcongr
      _ = C_L * T * (Q : ℝ) ^ 2 * ((Q : ℝ) * T) ^ (3 * ε₁) := by dsimp only [C_L]; ring
      _ ≤ C_L * T * M₀ * ((Q : ℝ) * T) ^ (3 * ε₁) := by gcongr
  have hIM_sum : ∑ p ∈ P, I_M p.1 p.2.1 p.2.2 ≤ C_M * T * M₀ * ((Q : ℝ) * T) ^ (2 * ε₁) := by
    rw [show ∑ p ∈ P, I_M p.1 p.2.1 p.2.2 =
      ∑ q ∈ Finset.Icc 2 Q, ∑ χ ∈ P_char q, ∑ ρ ∈ R₂ q χ, I_M q χ ρ by
      dsimp only [P]; simp only [Finset.sum_sigma]]
    have hshift :
        ∑ q ∈ Finset.Icc 2 Q, ∑ χ ∈ P_char q, ∑ ρ ∈ R₂ q χ, I_M q χ ρ ≤
          4 * ∑ q ∈ Finset.Icc 1 Q,
            ∑ χ ∈ (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)).filter IsPrimitive,
              ∫ u in (-T_ext)..T_ext,
                ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 := by
      have h1 : ∑ q ∈ Finset.Icc 2 Q, ∑ χ ∈ P_char q, ∑ ρ ∈ R₂ q χ, I_M q χ ρ ≤
            4 * ∑ q ∈ Finset.Icc 2 Q, ∑ χ ∈ P_char q, ∫ u in (-T_ext)..T_ext,
              ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun χ hχ ↦ ?_
        exact sum_intervalIntegral_exp_neg_sq_shift_le hV₀_nn (by linarith only [hT, hV₀_nn])
          (F := fun u : ℝ ↦
            ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2)
          ((continuous_norm_truncatedMoebiusMollifier_half χ X).pow 2)
          (fun _ ↦ pow_nonneg (norm_nonneg _) 2)
          (fun ρ hρ ↦ (hR_box q hq χ hχ ρ hρ).2.2) (hR_sep q hq χ hχ)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_left (by norm_num : 1 ≤ 2)) fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          intervalIntegral.integral_nonneg (by linarith only [hT_ext1]) fun _ _ ↦
            sq_nonneg _).trans_eq ?_
      exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr (by ext χ; simp [P_char]) fun _ _ ↦ rfl
    have hmoll := sum_primitive_mollifier_integral_sq_le hQ hX1 hT_ext1
    have hlogX_bd : Real.log (X : ℝ) + 1 ≤ C_log * ((Q : ℝ) * T) ^ ε₁ := by
      have hlogX_le := Real.log_le_log (Nat.cast_pos.mpr hX1) hX_le_2M
      have h1_le : (1 : ℝ) ≤ 1 * ((Q : ℝ) * T) ^ ε₁ := by
        rw [one_mul]; exact Real.one_le_rpow hQT1 hε₁_pos.le
      calc Real.log (X : ℝ) + 1 ≤ Real.log (2 * M₀) + 1 := add_le_add hlogX_le le_rfl
        _ ≤ (4 * ε₁⁻¹) * ((Q : ℝ) * T) ^ ε₁ + 1 * ((Q : ℝ) * T) ^ ε₁ := add_le_add hlog_2M_bd h1_le
        _ = C_log * ((Q : ℝ) * T) ^ ε₁ := by dsimp only [C_log]; ring
    have hQT_X_bd : (Q : ℝ) ^ 2 * T_ext + (X : ℝ) ≤ (C_V + 2) * T * M₀ * ((Q : ℝ) * T) ^ ε₁ := by
      have hQ2M : (Q : ℝ) ^ 2 ≤ M₀ :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg Q) (by linarith only [hT]))
      have hX_le_TM : (X : ℝ) ≤ 2 * T * M₀ * ((Q : ℝ) * T) ^ ε₁ := by
        have h2 : 1 ≤ ((Q : ℝ) * T) ^ ε₁ := Real.one_le_rpow hQT1 hε₁_pos.le
        calc (X : ℝ) ≤ 2 * M₀ := hX_le_2M
          _ = 2 * 1 * M₀ * 1 := by ring
          _ ≤ 2 * T * M₀ * ((Q : ℝ) * T) ^ ε₁ := by gcongr
      calc (Q : ℝ) ^ 2 * T_ext + (X : ℝ)
          ≤ M₀ * (C_V * T * ((Q : ℝ) * T) ^ ε₁) + 2 * T * M₀ * ((Q : ℝ) * T) ^ ε₁ := by gcongr
        _ = (C_V + 2) * T * M₀ * ((Q : ℝ) * T) ^ ε₁ := by ring
    have hQT_2 : ((Q : ℝ) * T) ^ ε₁ * ((Q : ℝ) * T) ^ ε₁ = ((Q : ℝ) * T) ^ (2 * ε₁) := by
      rw [← Real.rpow_add (by positivity), show ε₁ + ε₁ = 2 * ε₁ by ring]
    calc ∑ q ∈ Finset.Icc 2 Q, ∑ χ ∈ P_char q, ∑ ρ ∈ R₂ q χ, I_M q χ ρ
        ≤ 4 * (132 * ((Q : ℝ) ^ 2 * T_ext + (X : ℝ)) * (Real.log (X : ℝ) + 1)) :=
          hshift.trans (mul_le_mul_of_nonneg_left hmoll (by norm_num))
      _ ≤ 4 * (132 * ((C_V + 2) * T * M₀ * ((Q : ℝ) * T) ^ ε₁) *
            (C_log * ((Q : ℝ) * T) ^ ε₁)) := by gcongr
      _ = C_M * T * M₀ * (((Q : ℝ) * T) ^ ε₁ * ((Q : ℝ) * T) ^ ε₁) := by dsimp only [C_M]; ring
      _ = C_M * T * M₀ * ((Q : ℝ) * T) ^ (2 * ε₁) := by rw [hQT_2]
  have hL_rpow : (∑ p ∈ P, I_L p.1 p.2.1 p.2.2) ^ (1 / 3 : ℝ) ≤
      C_L ^ (1 / 3 : ℝ) * (T * M₀) ^ (1 / 3 : ℝ) * ((Q : ℝ) * T) ^ ε₁ := by
    have h := Real.rpow_le_rpow (Finset.sum_nonneg hIL_nn) hIL_sum (by norm_num : (0 : ℝ) ≤ 1 / 3)
    refine h.trans_eq ?_
    rw [show C_L * T * M₀ * ((Q : ℝ) * T) ^ (3 * ε₁) = (C_L * (T * M₀)) * ((Q : ℝ) * T) ^ (3 * ε₁)
        by ring, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      show 3 * ε₁ * (1 / 3 : ℝ) = ε₁ by ring]
  have hM_rpow : (∑ p ∈ P, I_M p.1 p.2.1 p.2.2) ^ (2 / 3 : ℝ) ≤
      C_M ^ (2 / 3 : ℝ) * (T * M₀) ^ (2 / 3 : ℝ) * ((Q : ℝ) * T) ^ (4 / 3 * ε₁) := by
    have h := Real.rpow_le_rpow (Finset.sum_nonneg hIM_nn) hIM_sum (by norm_num : (0 : ℝ) ≤ 2 / 3)
    refine h.trans_eq ?_
    rw [show C_M * T * M₀ * ((Q : ℝ) * T) ^ (2 * ε₁) = (C_M * (T * M₀)) * ((Q : ℝ) * T) ^ (2 * ε₁)
        by ring, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      show 2 * ε₁ * (2 / 3 : ℝ) = 4 / 3 * ε₁ by ring]
  have hM_comb : Y ^ ((2 - 4 * σ) / 3) * M₀ ≤ M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) := by
    have h1 : Y ^ ((2 - 4 * σ) / 3) * M₀ = M₀ ^ (1 + (2 / (3 - 2 * σ)) * ((2 - 4 * σ) / 3)) := by
      dsimp only [Y]; conv_lhs => arg 2; rw [← Real.rpow_one M₀]
      rw [← Real.rpow_mul (by linarith only [hM1]), ← Real.rpow_add (by linarith only [hM1])]
      congr 1; ring
    have hexp : 1 + (2 / (3 - 2 * σ)) * ((2 - 4 * σ) / 3) ≤ 4 * (1 - σ) / (3 - 2 * σ) := by
      have h32_pos : 0 < 3 - 2 * σ := by linarith only [hσ_lt]
      refine le_of_mul_le_mul_left ?_ (by linarith only [h32_pos] : 0 < 3 * (3 - 2 * σ))
      have hlhs : 3 * (3 - 2 * σ) * (1 + 2 / (3 - 2 * σ) * ((2 - 4 * σ) / 3)) =
          3 * (3 - 2 * σ) + 2 * (2 - 4 * σ) := by field_simp [h32_pos.ne']
      have hrhs : 3 * (3 - 2 * σ) * (4 * (1 - σ) / (3 - 2 * σ)) = 12 * (1 - σ) := by
        rw [mul_assoc, mul_div_cancel₀ _ h32_pos.ne']; ring
      rw [hlhs, hrhs]; linarith only [hσ_lo, hδ₀_pos]
    exact h1 ▸ Real.rpow_le_rpow_of_exponent_le hM1 hexp
  have hQT_comb : ((Q : ℝ) * T) ^ ε₁ * ((Q : ℝ) * T) ^ (4 / 3 * ε₁) ≤ ((Q : ℝ) * T) ^ (ε / 2) := by
    rw [← Real.rpow_add (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hQT1 (by linarith only [hε₁_le2, hε₁_pos])
  have hP_card : (P.card : ℝ) = ∑ q ∈ Finset.Icc 2 Q, ∑ χ ∈ P_char q, ((R₂ q χ).card : ℝ) := by
    dsimp only [P]; simp only [Finset.card_sigma, Nat.cast_sum]
  have hTM_comb : (T * M₀) ^ (1 / 3 : ℝ) * (T * M₀) ^ (2 / 3 : ℝ) = T * M₀ := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hc_inv : c₀ ^ (1 / 3 : ℝ) * c₀ ^ (-(1 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hc₀_pos, add_neg_cancel, Real.rpow_zero]
  have hfinal_mul : (P.card : ℝ) * c₀ ^ (1 / 3 : ℝ) ≤
      c₀ ^ (1 / 3 : ℝ) *
        (C₂ * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ (ε / 2)) := by
    calc (P.card : ℝ) * c₀ ^ (1 / 3 : ℝ)
        ≤ Y ^ ((2 - 4 * σ) / 3) * (∑ p ∈ P, I_L p.1 p.2.1 p.2.2) ^ (1 / 3 : ℝ) *
            (∑ p ∈ P, I_M p.1 p.2.1 p.2.2) ^ (2 / 3 : ℝ) := hsum_P
      _ ≤ Y ^ ((2 - 4 * σ) / 3) *
            (C_L ^ (1 / 3 : ℝ) * (T * M₀) ^ (1 / 3 : ℝ) * ((Q : ℝ) * T) ^ ε₁) *
            (C_M ^ (2 / 3 : ℝ) * (T * M₀) ^ (2 / 3 : ℝ) * ((Q : ℝ) * T) ^ (4 / 3 * ε₁)) := by
          gcongr; exact Real.rpow_nonneg (Finset.sum_nonneg hIM_nn) _
      _ = C_L ^ (1 / 3 : ℝ) * C_M ^ (2 / 3 : ℝ) * T * (Y ^ ((2 - 4 * σ) / 3) * M₀) *
            (((Q : ℝ) * T) ^ ε₁ * ((Q : ℝ) * T) ^ (4 / 3 * ε₁)) := by
          calc _ = C_L ^ (1 / 3 : ℝ) * C_M ^ (2 / 3 : ℝ) * Y ^ ((2 - 4 * σ) / 3) *
                ((T * M₀) ^ (1 / 3 : ℝ) * (T * M₀) ^ (2 / 3 : ℝ)) *
                (((Q : ℝ) * T) ^ ε₁ * ((Q : ℝ) * T) ^ (4 / 3 * ε₁)) := by ring
            _ = _ := by rw [hTM_comb]; ring
      _ ≤ C_L ^ (1 / 3 : ℝ) * C_M ^ (2 / 3 : ℝ) * T *
            M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ (ε / 2) := by gcongr
      _ = c₀ ^ (1 / 3 : ℝ) *
            (C₂ * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ (ε / 2)) := by
          dsimp only [C₂]
          calc _ = (c₀ ^ (1 / 3 : ℝ) * c₀ ^ (-(1 / 3 : ℝ))) *
                (C_L ^ (1 / 3 : ℝ) * C_M ^ (2 / 3 : ℝ) * T *
                  M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ (ε / 2)) := by
                  rw [hc_inv, one_mul]
            _ = _ := by ring
  rw [← hP_card]
  exact le_of_mul_le_mul_right (hfinal_mul.trans_eq (mul_comm _ _))
    (Real.rpow_pos_of_pos hc₀_pos (1 / 3 : ℝ))

end PaperLib.DirichletCharacter
