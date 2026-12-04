/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spijker's Arc-Length Lemma and Annular Circle-Integral Invariance

This module establishes two complex-analytic tools used in matrix perturbation and Kreiss
resolvent theory:

1. **Spijker's Lemma (1991)**: for any complex polynomials `p, q : ℂ[X]` of degree at most `n`
   such that `q` has no zeros on the circle `|z| = r` (`0 < r`) and
   `‖p(z) / q(z)‖ ≤ M` on `|z| = r`, the arc length of the image curve
   `θ ↦ p(r e^{i θ}) / q(r e^{i θ})` over `[0, 2π]` satisfies
   `∫ θ in 0..2π, ‖(d/dθ)(p(r e^{i θ}) / q(r e^{i θ}))‖ ≤ 2 * π * n * M`.
   The proof is elementary under standard Lean axioms, using Cauchy–Crofton directional
   averaging, conjugated reciprocal polynomials on `|z| = r`, finite critical-point total
   variation, and Tonelli–Fubini interchange.
2. **Annular circle-integral invariance**: if `g : ℂ → E` is holomorphic on an open set `U`
   containing the closed annulus `r ≤ ‖z‖ ≤ R` (`0 < r ≤ R`), then
   `∮ z in C(0, r), g z = ∮ z in C(0, R), g z`, proved by differentiating under the integral
   sign in the radius parameter `ρ ∈ [r, R]`.

## Main declarations

- `NumericalAnalysis.EigenPerturbation.spijker_rational_arc_length_le`: Spijker's (1991) sharp
  arc-length inequality for degree-`≤ n` complex rational functions on circles.
- `NumericalAnalysis.EigenPerturbation.circleIntegral_eq_of_differentiableOn_annulus`:
  invariance of circle integrals across concentric circles inside a holomorphic annulus.
- `NumericalAnalysis.EigenPerturbation.spijker_rational_arc_length_sharpness_witness`:
  sharpness witness `p(z) = z ^ n`, `q(z) = 1` on `|z| = 1`, attaining equality `2 * π * n`.
-/

public section

open Filter MeasureTheory Polynomial Set
open scoped ComplexConjugate Topology

namespace NumericalAnalysis.EigenPerturbation

/-! ### Spijker's Lemma (1991) for Complex Rational Functions -/

section SpijkerLemma

private lemma integral_abs_cos_two_pi :
    ∫ φ in (0 : ℝ)..2 * Real.pi, |Real.cos φ| = 4 := by
  have hcont : Continuous fun φ : ℝ ↦ |Real.cos φ| := Real.continuous_cos.abs
  have h1 : ∫ φ in (0 : ℝ)..Real.pi / 2, |Real.cos φ| = 1 := by
    have hcongr :
        ∫ φ in (0 : ℝ)..Real.pi / 2, |Real.cos φ| = ∫ φ in (0 : ℝ)..Real.pi / 2, Real.cos φ := by
      refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
      rw [Set.uIcc_of_le (by positivity)] at hφ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩)
    rw [hcongr, integral_cos]
    simp
  have h2 : ∫ φ in (Real.pi / 2)..3 * Real.pi / 2, |Real.cos φ| = 2 := by
    have hcongr :
        ∫ φ in (Real.pi / 2)..3 * Real.pi / 2, |Real.cos φ| =
          ∫ φ in (Real.pi / 2)..3 * Real.pi / 2, -Real.cos φ := by
      refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
      have hneg : Real.cos φ ≤ 0 := by
        have hshift : Real.cos φ = -Real.cos (φ - Real.pi) := by
          rw [Real.cos_sub_pi]
          ring
        rw [hshift]
        exact neg_nonpos.mpr
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2]⟩)
      exact abs_of_nonpos hneg
    rw [hcongr, intervalIntegral.integral_neg, integral_cos]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    rw [hsin3, Real.sin_pi_div_two]
    norm_num
  have h3 : ∫ φ in (3 * Real.pi / 2)..2 * Real.pi, |Real.cos φ| = 1 := by
    have hcongr :
        ∫ φ in (3 * Real.pi / 2)..2 * Real.pi, |Real.cos φ| =
          ∫ φ in (3 * Real.pi / 2)..2 * Real.pi, Real.cos φ := by
      refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
      have hpos : 0 ≤ Real.cos φ := by
        have hshift : Real.cos φ = Real.cos (φ - 2 * Real.pi) := by
          rw [Real.cos_sub_two_pi]
        rw [hshift]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2, Real.pi_pos]⟩
      exact abs_of_nonneg hpos
    rw [hcongr, integral_cos]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    rw [Real.sin_two_pi, hsin3]
    norm_num
  have h12 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (Real.pi / 2))
    (hcont.intervalIntegrable (μ := volume) (Real.pi / 2) (3 * Real.pi / 2))
  have h123 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (3 * Real.pi / 2))
    (hcont.intervalIntegrable (μ := volume) (3 * Real.pi / 2) (2 * Real.pi))
  linarith

private lemma integral_abs_re_exp_neg_mul_I (w : ℂ) :
    ∫ φ in (0 : ℝ)..2 * Real.pi, |(Complex.exp (-(φ : ℂ) * Complex.I) * w).re| = 4 * ‖w‖ := by
  by_cases hw : w = 0
  · simp [hw]
  · set α : ℝ := Complex.arg w
    have hpolar : w = (‖w‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I w).symm
    have hre (φ : ℝ) :
        |(Complex.exp (-(φ : ℂ) * Complex.I) * w).re| = ‖w‖ * |Real.cos (φ - α)| := by
      conv_lhs => rw [hpolar]
      have hmul :
          Complex.exp (-(φ : ℂ) * Complex.I) * ((‖w‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) =
            (‖w‖ : ℂ) * Complex.exp (((α - φ : ℝ) : ℂ) * Complex.I) := by
        rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, abs_mul, abs_of_nonneg (norm_nonneg w),
        show α - φ = -(φ - α) by ring, Real.cos_neg]
    simp_rw [hre]
    rw [intervalIntegral.integral_const_mul]
    have hper : Function.Periodic (fun φ : ℝ ↦ |Real.cos φ|) (2 * Real.pi) := fun φ ↦ by
      simp [Real.cos_add_two_pi]
    have hshift :
        ∫ φ in (0 : ℝ)..2 * Real.pi, |Real.cos (φ - α)| =
          ∫ φ in (0 : ℝ)..2 * Real.pi, |Real.cos φ| := by
      rw [intervalIntegral.integral_comp_sub_right (fun x ↦ |Real.cos x|) α]
      simpa [sub_eq_add_neg, add_comm] using hper.intervalIntegral_add_eq (-α) 0
    rw [hshift, integral_abs_cos_two_pi]
    ring

private noncomputable def conjRecipPoly (p : ℂ[X]) (r : ℝ) (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C (star (p.coeff j) * (r : ℂ) ^ (2 * j)) * Polynomial.X ^ (n - j)

private lemma natDegree_conjRecipPoly_le (p : ℂ[X]) (r : ℝ) (n : ℕ) :
    (conjRecipPoly p r n).natDegree ≤ n :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le n j)

private lemma eval_conjRecipPoly_circleMap {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    (r θ : ℝ) :
    (conjRecipPoly p r n).eval (circleMap 0 r θ) =
      (circleMap 0 r θ) ^ n * star (p.eval (circleMap 0 r θ)) := by
  set z : ℂ := circleMap 0 r θ
  have hz_mul_star : z * star z = (r : ℂ) ^ 2 := by
    have h1 : z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      simp [z, circleMap]
    have h2 : star z = (r : ℂ) * Complex.exp ((θ : ℂ) * -Complex.I) := by
      rw [h1, Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
    rw [h2, h1]
    calc
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          ((r : ℂ) * Complex.exp ((θ : ℂ) * -Complex.I))
          = (r : ℂ) ^ 2 * (Complex.exp ((θ : ℂ) * Complex.I) *
              Complex.exp ((θ : ℂ) * -Complex.I)) := by ring
      _ = (r : ℂ) ^ 2 * Complex.exp 0 := by rw [← Complex.exp_add]; congr 2; ring
      _ = (r : ℂ) ^ 2 := by simp
  change (conjRecipPoly p r n).eval z = z ^ n * star (p.eval z)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), star_sum, Finset.mul_sum]
  rw [conjRecipPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, star_mul', star_pow]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : z ^ n * (star z) ^ j = (r : ℂ) ^ (2 * j) * z ^ (n - j) := by
    calc
      z ^ n * (star z) ^ j = z ^ (n - j + j) * (star z) ^ j := by rw [Nat.sub_add_cancel hjn]
      _ = z ^ (n - j) * (z * star z) ^ j := by rw [pow_add, mul_pow]; ring
      _ = z ^ (n - j) * ((r : ℂ) ^ 2) ^ j := by rw [hz_mul_star]
      _ = (r : ℂ) ^ (2 * j) * z ^ (n - j) := by rw [← pow_mul]; ring
  calc
    star (p.coeff j) * (r : ℂ) ^ (2 * j) * z ^ (n - j)
        = star (p.coeff j) * ((r : ℂ) ^ (2 * j) * z ^ (n - j)) := by ring
    _ = star (p.coeff j) * (z ^ n * (star z) ^ j) := by rw [hpow]
    _ = z ^ n * (star (p.coeff j) * (star z) ^ j) := by ring

private lemma injOn_circleMap_Ioo {r : ℝ} (hr : 0 < r) :
    Set.InjOn (circleMap 0 r) (Set.Ioo 0 (2 * Real.pi)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  simp only [circleMap, zero_add] at heq
  have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
    mul_left_cancel₀ hrC heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_real : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp at him
    linarith
  have hk0 : k = 0 := by
    by_contra hk_ne
    have hpi : 0 < Real.pi := Real.pi_pos
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [h₁.1, h₂.2]
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
      nlinarith [h₁.2, h₂.1]
  rw [hk0] at hk_real
  simpa using hk_real

private lemma intervalIntegral_abs_deriv_eq_abs_sub_of_ne_zero {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hdiff : ∀ θ ∈ Set.Icc a b, HasDerivAt g (deriv g θ) θ)
    (hcont : ContinuousOn (deriv g) (Set.Icc a b))
    (hne : ∀ θ ∈ Set.Ioo a b, deriv g θ ≠ 0) :
    ∫ θ in a..b, |deriv g θ| = |g b - g a| := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hftc : ∫ θ in a..b, deriv g θ = g b - g a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ hθ ↦ hdiff θ (by rwa [Set.uIcc_of_le hab] at hθ))
        (hcont.intervalIntegrable_of_Icc hab)
    have hmid_mem : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne (hne _ hmid_mem) with hneg | hpos
    · have hall_neg : ∀ θ ∈ Set.Icc a b, deriv g θ ≤ 0 := by
        intro θ hθ
        by_contra hgt
        push Not at hgt
        rcases le_or_gt θ ((a + b) / 2) with hle | hgt'
        · have hmem0 : (0 : ℝ) ∈ Set.Ioo (deriv g ((a + b) / 2)) (deriv g θ) := ⟨hneg, hgt⟩
          obtain ⟨c, hc_mem, hc0⟩ :=
            intermediate_value_Ioo' hle
              (hcont.mono fun x hx ↦ ⟨le_trans hθ.1 hx.1, le_trans hx.2 hmid_mem.2.le⟩) hmem0
          exact hne c ⟨lt_of_le_of_lt hθ.1 hc_mem.1, lt_trans hc_mem.2 hmid_mem.2⟩ hc0
        · have hmem0 : (0 : ℝ) ∈ Set.Ioo (deriv g ((a + b) / 2)) (deriv g θ) := ⟨hneg, hgt⟩
          obtain ⟨c, hc_mem, hc0⟩ :=
            intermediate_value_Ioo hgt'.le
              (hcont.mono fun x hx ↦ ⟨le_trans hmid_mem.1.le hx.1, le_trans hx.2 hθ.2⟩) hmem0
          exact hne c ⟨lt_trans hmid_mem.1 hc_mem.1, lt_of_lt_of_le hc_mem.2 hθ.2⟩ hc0
      have habs : ∫ θ in a..b, |deriv g θ| = ∫ θ in a..b, -deriv g θ := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le hab] at hθ
        exact abs_of_nonpos (hall_neg θ hθ)
      rw [habs, intervalIntegral.integral_neg, hftc]
      have hnonpos : g b - g a ≤ 0 := by
        have hpos_neg : 0 ≤ ∫ θ in a..b, -deriv g θ :=
          intervalIntegral.integral_nonneg hab (fun θ hθ ↦ neg_nonneg.mpr (hall_neg θ hθ))
        rw [intervalIntegral.integral_neg, hftc] at hpos_neg
        linarith
      rw [abs_of_nonpos hnonpos]
    · have hall_pos : ∀ θ ∈ Set.Icc a b, 0 ≤ deriv g θ := by
        intro θ hθ
        by_contra hlt'
        push Not at hlt'
        rcases le_or_gt θ ((a + b) / 2) with hle | hgt'
        · have hmem0 : (0 : ℝ) ∈ Set.Ioo (deriv g θ) (deriv g ((a + b) / 2)) := ⟨hlt', hpos⟩
          obtain ⟨c, hc_mem, hc0⟩ :=
            intermediate_value_Ioo hle
              (hcont.mono fun x hx ↦ ⟨le_trans hθ.1 hx.1, le_trans hx.2 hmid_mem.2.le⟩) hmem0
          exact hne c ⟨lt_of_le_of_lt hθ.1 hc_mem.1, lt_trans hc_mem.2 hmid_mem.2⟩ hc0
        · have hmem0 : (0 : ℝ) ∈ Set.Ioo (deriv g θ) (deriv g ((a + b) / 2)) := ⟨hlt', hpos⟩
          obtain ⟨c, hc_mem, hc0⟩ :=
            intermediate_value_Ioo' hgt'.le
              (hcont.mono fun x hx ↦ ⟨le_trans hmid_mem.1.le hx.1, le_trans hx.2 hθ.2⟩) hmem0
          exact hne c ⟨lt_trans hmid_mem.1 hc_mem.1, lt_of_lt_of_le hc_mem.2 hθ.2⟩ hc0
      have habs : ∫ θ in a..b, |deriv g θ| = ∫ θ in a..b, deriv g θ := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le hab] at hθ
        exact abs_of_nonneg (hall_pos θ hθ)
      rw [habs, hftc]
      have hnonneg : 0 ≤ g b - g a := by
        rw [← hftc]
        exact intervalIntegral.integral_nonneg hab (fun θ hθ ↦ hall_pos θ hθ)
      rw [abs_of_nonneg hnonneg]

private lemma intervalIntegral_sum_chain {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ (m : ℕ) (t : Fin (m + 1) → ℝ),
      ∫ θ in (t 0)..(t (Fin.last m)), f θ =
        ∑ j : Fin m, ∫ θ in (t j.castSucc)..(t j.succ), f θ
  | 0, t => by simp
  | m + 1, t => by
    rw [Fin.sum_univ_castSucc]
    have ih := intervalIntegral_sum_chain hf m (fun k ↦ t k.castSucc)
    simp only [Fin.castSucc_zero, ← Fin.succ_castSucc] at ih
    rw [← ih, Fin.succ_last]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) _ _) (hf.intervalIntegrable (μ := volume) _ _)).symm

private lemma integrableOn_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ j ∈ s, IntegrableOn (f j) S volume) :
    IntegrableOn (fun c ↦ ∑ j ∈ s, f j c) S volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have heq : (fun c ↦ ∑ j ∈ insert a s, f j c) = fun c ↦ f a c + ∑ j ∈ s, f j c := by
      ext c
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma setIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ j ∈ s, IntegrableOn (f j) S volume) :
    ∫ c in S, (∑ j ∈ s, f j c) = ∑ j ∈ s, ∫ c in S, f j c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun c ↦ ∑ j ∈ insert a s, f j c) = fun c ↦ f a c + ∑ j ∈ s, f j c := by
      ext c
      exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self _ _))
      (integrableOn_finset_sum_aux s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert ha]

private lemma integral_abs_deriv_le_of_finite_zeros {g : ℝ → ℝ} {M : ℝ} {N : ℕ}
    (hM : 0 ≤ M)
    (hg_diff : ∀ θ : ℝ, HasDerivAt g (deriv g θ) θ)
    (hg'_cont : Continuous (deriv g))
    (hg_bound : ∀ θ : ℝ, |g θ| ≤ M)
    (hzeros_fin : {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | deriv g θ = 0}.Finite)
    (hlevel : ∀ c : ℝ, ∀ S : Finset ℝ,
      (∀ θ ∈ S, θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) ∧ g θ = c) → S.card ≤ N) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, |deriv g θ| ≤ (N : ℝ) * (2 * M) := by
  let Z : Finset ℝ := hzeros_fin.toFinset ∪ {0, 2 * Real.pi}
  have h0Z : (0 : ℝ) ∈ Z := Finset.mem_union_right _ (by simp)
  have h2piZ : (2 * Real.pi : ℝ) ∈ Z := Finset.mem_union_right _ (by simp)
  have hZ_sub : ∀ x ∈ Z, x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact (hzeros_fin.mem_toFinset.mp hx1).1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with rfl | rfl
      · exact ⟨le_rfl, by positivity⟩
      · exact ⟨by positivity, le_rfl⟩
  let L : List ℝ := Z.sort (· ≤ ·)
  have hL_len_ge : 2 ≤ L.length := by
    have hne : (0 : ℝ) ≠ 2 * Real.pi := by positivity
    have hcard : 2 ≤ Z.card := by
      have hsub : ({0, 2 * Real.pi} : Finset ℝ) ⊆ Z := Finset.subset_union_right
      exact le_trans (by simp [hne]) (Finset.card_le_card hsub)
    simpa [L] using hcard
  obtain ⟨m, hm_len⟩ : ∃ m : ℕ, L.length = m + 1 := ⟨L.length - 1, by omega⟩
  let t : Fin (m + 1) → ℝ := fun k ↦ L[k.1]'(by omega)
  have ht_strict : StrictMono t := by
    intro i j hij
    have hle : L.Pairwise (· ≤ ·) := Z.pairwise_sort (· ≤ ·)
    have hnd : L.Nodup := Z.sort_nodup (· ≤ ·)
    have hsorted : L.Pairwise (· < ·) :=
      (hle.and hnd).imp fun {a b} ⟨hab, hne⟩ ↦ lt_of_le_of_ne hab hne
    exact List.pairwise_iff_getElem.mp hsorted i.1 j.1 (by omega) (by omega) hij
  have ht_mem (k : Fin (m + 1)) : t k ∈ Z := by
    have hmem : L[k.1]'(by omega) ∈ L := List.getElem_mem _
    exact (Finset.mem_sort (· ≤ ·)).mp hmem
  have ht0 : t 0 = 0 := by
    refine le_antisymm ?_ (hZ_sub _ (ht_mem 0)).1
    have h0L : (0 : ℝ) ∈ L := (Finset.mem_sort (· ≤ ·)).mpr h0Z
    obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem h0L
    have hi_le : 0 ≤ i := Nat.zero_le i
    rcases eq_or_lt_of_le hi_le with rfl | hlt
    · exact le_of_eq hLi
    · exact (ht_strict (show (0 : Fin (m + 1)) < ⟨i, by omega⟩ from hlt)).le.trans (le_of_eq hLi)
  have htm : t (Fin.last m) = 2 * Real.pi := by
    refine le_antisymm (hZ_sub _ (ht_mem (Fin.last m))).2 ?_
    have h2L : (2 * Real.pi : ℝ) ∈ L := (Finset.mem_sort (· ≤ ·)).mpr h2piZ
    obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem h2L
    have hi_le : i ≤ m := by omega
    rcases eq_or_lt_of_le hi_le with rfl | hlt
    · exact le_of_eq hLi.symm
    · exact (le_of_eq hLi.symm).trans
        (ht_strict (show (⟨i, by omega⟩ : Fin (m + 1)) < Fin.last m from hlt)).le
  have hno_zero (j : Fin m) : ∀ θ ∈ Set.Ioo (t j.castSucc) (t j.succ), deriv g θ ≠ 0 := by
    intro θ hθ hzero
    have hθ_Icc : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨le_trans (hZ_sub _ (ht_mem j.castSucc)).1 hθ.1.le,
        le_trans hθ.2.le (hZ_sub _ (ht_mem j.succ)).2⟩
    have hθZ : θ ∈ Z := Finset.mem_union_left _ (hzeros_fin.mem_toFinset.mpr ⟨hθ_Icc, hzero⟩)
    have hθL : θ ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hθZ
    obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem hθL
    let kf : Fin (m + 1) := ⟨k, by omega⟩
    have h1 : t j.castSucc < t kf := by simpa [t, kf, hLk] using hθ.1
    have h2 : t kf < t j.succ := by simpa [t, kf, hLk] using hθ.2
    have hk1 : j.1 < k := ht_strict.lt_iff_lt.mp h1
    have hk2 : k < j.1 + 1 := ht_strict.lt_iff_lt.mp h2
    omega
  have hchain :
      ∫ θ in (0 : ℝ)..2 * Real.pi, |deriv g θ| =
        ∑ j : Fin m, |g (t j.succ) - g (t j.castSucc)| := by
    rw [← ht0, ← htm, intervalIntegral_sum_chain hg'_cont.abs m t]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact intervalIntegral_abs_deriv_eq_abs_sub_of_ne_zero
      (ht_strict (Fin.castSucc_lt_succ (i := j))).le
      (fun θ _ ↦ hg_diff θ) hg'_cont.continuousOn (hno_zero j)
  rw [hchain]
  let a : Fin m → ℝ := fun j ↦ min (g (t j.castSucc)) (g (t j.succ))
  let b : Fin m → ℝ := fun j ↦ max (g (t j.castSucc)) (g (t j.succ))
  have hsub_Icc (j : Fin m) : Set.Ioo (a j) (b j) ⊆ Set.Icc (-M) M := by
    intro c hc
    have h1 := abs_le.mp (hg_bound (t j.castSucc))
    have h2 := abs_le.mp (hg_bound (t j.succ))
    exact ⟨le_trans (le_min h1.1 h2.1) hc.1.le, le_trans hc.2.le (max_le h1.2 h2.2)⟩
  have hind_eq (j : Fin m) :
      |g (t j.succ) - g (t j.castSucc)| =
        ∫ c in Set.Icc (-M) M, (Set.Ioo (a j) (b j)).indicator (fun _ ↦ (1 : ℝ)) c := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (hsub_Icc j), MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max))]
    rw [max_sub_min_eq_abs, abs_sub_comm]
  have hint_ind (j : Fin m) :
      IntegrableOn ((Set.Ioo (a j) (b j)).indicator (fun _ ↦ (1 : ℝ))) (Set.Icc (-M) M) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ioo
  have hsum_int :
      ∑ j : Fin m, |g (t j.succ) - g (t j.castSucc)| =
        ∫ c in Set.Icc (-M) M,
          ∑ j : Fin m, (Set.Ioo (a j) (b j)).indicator (fun _ ↦ (1 : ℝ)) c := by
    simp_rw [hind_eq]
    exact (setIntegral_finset_sum_aux Finset.univ fun j _ ↦ hint_ind j).symm
  rw [hsum_int]
  have hpt_le (c : ℝ) :
      ∑ j : Fin m, (Set.Ioo (a j) (b j)).indicator (fun _ ↦ (1 : ℝ)) c ≤ (N : ℝ) := by
    classical
    let J : Finset (Fin m) := Finset.univ.filter fun j ↦ c ∈ Set.Ioo (a j) (b j)
    have hcard_eq :
        ∑ j : Fin m, (Set.Ioo (a j) (b j)).indicator (fun _ ↦ (1 : ℝ)) c = (J.card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : c ∈ Set.Ioo (a j) (b j) <;> simp [hj]
    rw [hcard_eq]
    have hex (j : Fin m) (hj : j ∈ J) :
        ∃ θ ∈ Set.Ioo (t j.castSucc) (t j.succ), g θ = c := by
      have hc_mem : c ∈ Set.Ioo (a j) (b j) := (Finset.mem_filter.mp hj).2
      have hcont_g : ContinuousOn g (Set.Icc (t j.castSucc) (t j.succ)) :=
        fun θ _ ↦ (hg_diff θ).continuousAt.continuousWithinAt
      have hle_t : t j.castSucc ≤ t j.succ := (ht_strict (Fin.castSucc_lt_succ (i := j))).le
      rcases le_total (g (t j.castSucc)) (g (t j.succ)) with hgle | hgge
      · have hc' : c ∈ Set.Ioo (g (t j.castSucc)) (g (t j.succ)) := by
          simpa [a, b, min_eq_left hgle, max_eq_right hgle] using hc_mem
        exact intermediate_value_Ioo hle_t hcont_g hc'
      · have hc' : c ∈ Set.Ioo (g (t j.succ)) (g (t j.castSucc)) := by
          simpa [a, b, min_eq_right hgge, max_eq_left hgge] using hc_mem
        exact intermediate_value_Ioo' hle_t hcont_g hc'
    let pick : Fin m → ℝ := fun j ↦ if hj : j ∈ J then (hex j hj).choose else 0
    have hpick_mem (j : Fin m) (hj : j ∈ J) :
        pick j ∈ Set.Ioo (t j.castSucc) (t j.succ) ∧ g (pick j) = c := by
      simp only [pick, hj, ↓reduceDIte]
      exact (hex j hj).choose_spec
    have hpick_inj : Set.InjOn pick J := by
      intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      have hp1 := (hpick_mem j₁ hj₁).1
      have hp2 := (hpick_mem j₂ hj₂).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : t j₁.succ ≤ t j₂.castSucc :=
          ht_strict.monotone (show j₁.succ ≤ j₂.castSucc from hlt)
        linarith [hp1.2, hp2.1]
      · have hle : t j₂.succ ≤ t j₁.castSucc :=
          ht_strict.monotone (show j₂.succ ≤ j₁.castSucc from hgt)
        linarith [hp2.2, hp1.1]
    let S : Finset ℝ := J.image pick
    have hS_card : S.card = J.card := Finset.card_image_of_injOn hpick_inj
    have hS_prop : ∀ θ ∈ S, θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) ∧ g θ = c := by
      intro θ hθ
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hθ
      obtain ⟨hIoo, hgc⟩ := hpick_mem j hj
      refine ⟨⟨lt_of_le_of_lt (hZ_sub _ (ht_mem j.castSucc)).1 hIoo.1,
        lt_of_lt_of_le hIoo.2 (hZ_sub _ (ht_mem j.succ)).2⟩, hgc⟩
    exact_mod_cast (hS_card ▸ hlevel c S hS_prop)
  calc
    ∫ c in Set.Icc (-M) M,
        ∑ j : Fin m, (Set.Ioo (a j) (b j)).indicator (fun _ ↦ (1 : ℝ)) c
        ≤ ∫ _c in Set.Icc (-M) M, (N : ℝ) :=
      MeasureTheory.setIntegral_mono_on
        (integrableOn_finset_sum_aux Finset.univ fun j _ ↦ hint_ind j)
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
        measurableSet_Icc (fun c _ ↦ hpt_le c)
    _ = (N : ℝ) * (2 * M) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      ring

/-- **Spijker's Lemma (1991)**: for any complex polynomials `p, q : ℂ[X]` of degree at most `n`
such that `q` has no zeros on the circle `|z| = r` (`0 < r`) and `‖p(z) / q(z)‖ ≤ M` on `|z| = r`,
the arc length of the image curve `θ ↦ p(r e^{i θ}) / q(r e^{i θ})` over `[0, 2π]` is at most
`2 * π * n * M`. -/
theorem spijker_rational_arc_length_le {p q : ℂ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hq_ne : ∀ θ : ℝ, q.eval (circleMap 0 r θ) ≠ 0)
    (hbound : ∀ θ : ℝ, ‖p.eval (circleMap 0 r θ) / q.eval (circleMap 0 r θ)‖ ≤ M) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      ‖deriv (fun t : ℝ ↦ p.eval (circleMap 0 r t) / q.eval (circleMap 0 r t)) θ‖ ≤
      2 * Real.pi * (n : ℝ) * M := by
  let γ : ℝ → ℂ := fun θ ↦ p.eval (circleMap 0 r θ) / q.eval (circleMap 0 r θ)
  let W : ℂ[X] := Polynomial.X * (Polynomial.derivative p * q - p * Polynomial.derivative q)
  have hW_deg : W.natDegree ≤ 2 * n := by
    by_cases h0 : Polynomial.derivative p * q - p * Polynomial.derivative q = 0
    · simp [W, h0]
    · have hsub_deg : (Polynomial.derivative p * q - p * Polynomial.derivative q).natDegree ≤
          2 * n - 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_mul_le).trans ?_
          have h1 := Polynomial.natDegree_derivative_le p
          omega
        · refine (Polynomial.natDegree_mul_le).trans ?_
          have h1 := Polynomial.natDegree_derivative_le q
          omega
      have hpos_n : 1 ≤ 2 * n := by
        by_contra hn0
        have hn : n = 0 := by omega
        subst hn
        have hp0 : Polynomial.derivative p = 0 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp), Polynomial.derivative_C]
        have hq0 : Polynomial.derivative q = 0 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hq), Polynomial.derivative_C]
        exact h0 (by simp [hp0, hq0])
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp only [Polynomial.natDegree_X]
      omega
  have hγ_deriv (θ : ℝ) :
      HasDerivAt γ
        (Complex.I * W.eval (circleMap 0 r θ) / (q.eval (circleMap 0 r θ)) ^ 2) θ := by
    have hcm : HasDerivAt (circleMap 0 r) (circleMap 0 r θ * Complex.I) θ :=
      hasDerivAt_circleMap 0 r θ
    have hp_d : HasDerivAt (fun t ↦ p.eval (circleMap 0 r t))
        ((Polynomial.derivative p).eval (circleMap 0 r θ) * (circleMap 0 r θ * Complex.I)) θ := by
      have h1 := (p.hasDerivAt (circleMap 0 r θ)).scomp θ hcm
      exact h1.congr_deriv (by simp [smul_eq_mul, mul_comm])
    have hq_d : HasDerivAt (fun t ↦ q.eval (circleMap 0 r t))
        ((Polynomial.derivative q).eval (circleMap 0 r θ) * (circleMap 0 r θ * Complex.I)) θ := by
      have h1 := (q.hasDerivAt (circleMap 0 r θ)).scomp θ hcm
      exact h1.congr_deriv (by simp [smul_eq_mul, mul_comm])
    have hdiv := hp_d.div hq_d (hq_ne θ)
    convert hdiv using 1
    simp only [W, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub]
    ring
  have hγ'_eq (θ : ℝ) :
      deriv γ θ = Complex.I * W.eval (circleMap 0 r θ) / (q.eval (circleMap 0 r θ)) ^ 2 :=
    (hγ_deriv θ).deriv
  have hγ'_cont : Continuous (deriv γ) := by
    have heq : deriv γ = fun θ ↦
        Complex.I * W.eval (circleMap 0 r θ) / (q.eval (circleMap 0 r θ)) ^ 2 :=
      funext hγ'_eq
    have hW_cont : Continuous fun z : ℂ ↦ W.eval z :=
      continuous_iff_continuousAt.mpr fun z ↦ (W.hasDerivAt z).continuousAt
    have hq_cont : Continuous fun z : ℂ ↦ q.eval z :=
      continuous_iff_continuousAt.mpr fun z ↦ (q.hasDerivAt z).continuousAt
    rw [heq]
    exact (continuous_const.mul (hW_cont.comp (continuous_circleMap 0 r))).div
      ((hq_cont.comp (continuous_circleMap 0 r)).pow 2)
      (fun θ ↦ pow_ne_zero 2 (hq_ne θ))
  have hslice (φ : ℝ) :
      ∫ θ in (0 : ℝ)..2 * Real.pi, |(Complex.exp (-(φ : ℂ) * Complex.I) * deriv γ θ).re| ≤
        4 * (n : ℝ) * M := by
    let g : ℝ → ℝ := fun θ ↦ (Complex.exp (-(φ : ℂ) * Complex.I) * γ θ).re
    have hg_hasDeriv (θ : ℝ) :
        HasDerivAt g ((Complex.exp (-(φ : ℂ) * Complex.I) * deriv γ θ).re) θ := by
      have h1 : HasDerivAt (fun t ↦ Complex.exp (-(φ : ℂ) * Complex.I) * γ t)
          (Complex.exp (-(φ : ℂ) * Complex.I) * deriv γ θ) θ :=
        (hγ_deriv θ).const_mul _ |> fun h ↦ by rwa [← hγ'_eq θ] at h
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ h1
    have hg'_eq (θ : ℝ) : deriv g θ = (Complex.exp (-(φ : ℂ) * Complex.I) * deriv γ θ).re :=
      (hg_hasDeriv θ).deriv
    have hg'_cont : Continuous (deriv g) := by
      rw [show deriv g = fun θ ↦ (Complex.exp (-(φ : ℂ) * Complex.I) * deriv γ θ).re from
        funext hg'_eq]
      exact Complex.continuous_re.comp (continuous_const.mul hγ'_cont)
    have hg_bound (θ : ℝ) : |g θ| ≤ M := by
      calc
        |g θ| ≤ ‖Complex.exp (-(φ : ℂ) * Complex.I) * γ θ‖ := Complex.abs_re_le_norm _
        _ = ‖Complex.exp (-(φ : ℂ) * Complex.I)‖ * ‖γ θ‖ := norm_mul _ _
        _ = 1 * ‖γ θ‖ := by
          rw [show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        _ ≤ M := by simpa only [one_mul] using hbound θ
    by_cases hconst : ∀ θ : ℝ, deriv g θ = 0
    · simp_rw [← hg'_eq, hconst, abs_zero, intervalIntegral.integral_zero]
      positivity
    · push Not at hconst
      obtain ⟨θ_nz, hθ_nz⟩ := hconst
      let αc : ℂ := Complex.exp (-(φ : ℂ) * Complex.I) * Complex.I
      let H : ℂ[X] :=
        Polynomial.C αc * W * conjRecipPoly (q ^ 2) r (2 * n) +
          Polynomial.C (star αc) * conjRecipPoly W r (2 * n) * (q ^ 2)
      have hq2_deg : (q ^ 2).natDegree ≤ 2 * n :=
        (Polynomial.natDegree_pow_le).trans (by omega)
      have hH_eval (θ : ℝ) :
          H.eval (circleMap 0 r θ) =
            2 * (circleMap 0 r θ) ^ (2 * n) * ((‖q.eval (circleMap 0 r θ)‖ ^ 4 : ℝ) : ℂ) *
              ((deriv g θ : ℝ) : ℂ) := by
        set z : ℂ := circleMap 0 r θ
        have hqz : q.eval z ≠ 0 := hq_ne θ
        have hqnorm2 : q.eval z * star (q.eval z) = ((‖q.eval z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hqnorm4 : (q.eval z) ^ 2 * star ((q.eval z) ^ 2) = ((‖q.eval z‖ ^ 4 : ℝ) : ℂ) := by
          rw [star_pow, show (q.eval z) ^ 2 * (star (q.eval z)) ^ 2 =
            (q.eval z * star (q.eval z)) ^ 2 by ring, hqnorm2, ← Complex.ofReal_pow]
          congr 1; ring
        have hre_two :
            ((2 : ℂ) * ((deriv g θ : ℝ) : ℂ)) =
              αc * W.eval z / (q.eval z) ^ 2 + star (αc * W.eval z / (q.eval z) ^ 2) := by
          have h := Complex.add_conj (αc * W.eval z / (q.eval z) ^ 2)
          have hdg : deriv g θ = (αc * W.eval z / (q.eval z) ^ 2).re := by
            rw [hg'_eq θ, hγ'_eq θ]
            congr 1
            simp only [αc, z]
            ring
          rw [hdg, Complex.star_def]
          simpa [mul_comm] using h.symm
        have hq2_ev : (conjRecipPoly (q ^ 2) r (2 * n)).eval z =
            z ^ (2 * n) * star ((q ^ 2).eval z) :=
          eval_conjRecipPoly_circleMap hq2_deg r θ
        have hW_ev : (conjRecipPoly W r (2 * n)).eval z =
            z ^ (2 * n) * star (W.eval z) :=
          eval_conjRecipPoly_circleMap hW_deg r θ
        have hH_simp :
            H.eval z =
              z ^ (2 * n) * (αc * W.eval z * star ((q.eval z) ^ 2) +
                star αc * star (W.eval z) * (q.eval z) ^ 2) := by
          simp only [H, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            hq2_ev, hW_ev, Polynomial.eval_pow]
          ring
        rw [hH_simp]
        have hmul_rhs :
            2 * z ^ (2 * n) * ((‖q.eval z‖ ^ 4 : ℝ) : ℂ) * ((deriv g θ : ℝ) : ℂ) =
              z ^ (2 * n) * ((q.eval z) ^ 2 * star ((q.eval z) ^ 2)) *
                (2 * ((deriv g θ : ℝ) : ℂ)) := by
          rw [hqnorm4]; ring
        have hst : star (αc * W.eval z / (q.eval z) ^ 2) =
            star αc * star (W.eval z) / star ((q.eval z) ^ 2) := by
          rw [star_div₀, star_mul']
        rw [hmul_rhs, hre_two, hst]
        have hq2_ne : (q.eval z) ^ 2 ≠ 0 := pow_ne_zero 2 hqz
        have hqs2_ne : star ((q.eval z) ^ 2) ≠ 0 := star_ne_zero.mpr hq2_ne
        field_simp [hq2_ne, hqs2_ne]
      have hH_ne : H ≠ 0 := by
        intro hH0
        have hev := hH_eval θ_nz
        rw [hH0, Polynomial.eval_zero] at hev
        have hz_ne : circleMap 0 r θ_nz ≠ 0 := by
          simp [circleMap, hr.ne', Complex.exp_ne_zero]
        have hq_norm_ne : ((‖q.eval (circleMap 0 r θ_nz)‖ ^ 4 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (pow_ne_zero 4 (norm_ne_zero_iff.mpr (hq_ne θ_nz)))
        have hprod_ne :
            (2 : ℂ) * (circleMap 0 r θ_nz) ^ (2 * n) *
              ((‖q.eval (circleMap 0 r θ_nz)‖ ^ 4 : ℝ) : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hz_ne)) hq_norm_ne
        have hd0 : ((deriv g θ_nz : ℝ) : ℂ) = 0 :=
          (mul_eq_zero.mp hev.symm).resolve_left hprod_ne
        exact hθ_nz (Complex.ofReal_eq_zero.mp hd0)
      have hzeros_fin : {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | deriv g θ = 0}.Finite := by
        have hsub :
            {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | deriv g θ = 0} ⊆
              ({0, 2 * Real.pi} : Set ℝ) ∪
                (Set.Ioo (0 : ℝ) (2 * Real.pi) ∩ (circleMap 0 r) ⁻¹' {z : ℂ | H.eval z = 0}) := by
          intro θ ⟨hIcc, hd0⟩
          rcases eq_or_lt_of_le hIcc.1 with rfl | hgt0
          · exact Or.inl (Or.inl rfl)
          · rcases eq_or_lt_of_le hIcc.2 with rfl | hlt2pi
            · exact Or.inl (Or.inr rfl)
            · refine Or.inr ⟨⟨hgt0, hlt2pi⟩, ?_⟩
              simp [hH_eval θ, hd0]
        refine Set.Finite.subset ?_ hsub
        refine (Set.finite_singleton _ |>.union (Set.finite_singleton _)).union ?_
        have hroots_fin : {z : ℂ | H.eval z = 0}.Finite := by
          have : {z : ℂ | H.eval z = 0} = (H.roots.toFinset : Set ℂ) := by
            ext z
            simp [Polynomial.mem_roots hH_ne, Polynomial.IsRoot]
          rw [this]
          exact Finset.finite_toSet _
        exact Set.Finite.of_finite_image
          (hroots_fin.subset (Set.image_subset_iff.mpr Set.inter_subset_right))
          ((injOn_circleMap_Ioo hr).mono Set.inter_subset_left)
      have hlevel (c : ℝ) (S : Finset ℝ)
          (hS : ∀ θ ∈ S, θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) ∧ g θ = c) :
          S.card ≤ 2 * n := by
        let Rc : ℂ[X] :=
          Polynomial.C (Complex.exp (-(φ : ℂ) * Complex.I)) * p * conjRecipPoly q r n +
            Polynomial.C (Complex.exp ((φ : ℂ) * Complex.I)) * conjRecipPoly p r n * q -
            Polynomial.C ((2 * c : ℝ) : ℂ) * q * conjRecipPoly q r n
        have hRc_deg : Rc.natDegree ≤ 2 * n := by
          have hdeg_p' := natDegree_conjRecipPoly_le p r n
          have hdeg_q' := natDegree_conjRecipPoly_le q r n
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
            · have h1 := (Polynomial.natDegree_C_mul_le
                (Complex.exp (-(φ : ℂ) * Complex.I)) p).trans hp
              exact Polynomial.natDegree_mul_le.trans (by omega)
            · have h1 := (Polynomial.natDegree_C_mul_le (Complex.exp ((φ : ℂ) * Complex.I))
                (conjRecipPoly p r n)).trans hdeg_p'
              exact Polynomial.natDegree_mul_le.trans (by omega)
          · have h1 := (Polynomial.natDegree_C_mul_le ((2 * c : ℝ) : ℂ) q).trans hq
            exact Polynomial.natDegree_mul_le.trans (by omega)
        have hRc_eval (θ : ℝ) :
            Rc.eval (circleMap 0 r θ) =
              2 * (circleMap 0 r θ) ^ n * ((‖q.eval (circleMap 0 r θ)‖ ^ 2 : ℝ) : ℂ) *
                ((g θ - c : ℝ) : ℂ) := by
          set z : ℂ := circleMap 0 r θ
          have hqz : q.eval z ≠ 0 := hq_ne θ
          have hqnorm2 : q.eval z * star (q.eval z) = ((‖q.eval z‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hstar_exp : star (Complex.exp (-(φ : ℂ) * Complex.I)) =
              Complex.exp ((φ : ℂ) * Complex.I) := by
            rw [Complex.star_def, ← Complex.exp_conj]
            simp
          have hre2 :
              (2 : ℂ) * ((g θ : ℝ) : ℂ) =
                Complex.exp (-(φ : ℂ) * Complex.I) * (p.eval z / q.eval z) +
                  Complex.exp ((φ : ℂ) * Complex.I) * (star (p.eval z) / star (q.eval z)) := by
            have h := Complex.add_conj (Complex.exp (-(φ : ℂ) * Complex.I) * (p.eval z / q.eval z))
            have h1 : (2 : ℂ) * ((g θ : ℝ) : ℂ) =
                Complex.exp (-(φ : ℂ) * Complex.I) * (p.eval z / q.eval z) +
                  star (Complex.exp (-(φ : ℂ) * Complex.I) * (p.eval z / q.eval z)) := by
              rw [Complex.star_def]
              simpa [g, γ, z, mul_comm] using h.symm
            rw [h1, star_mul', star_div₀, hstar_exp]
          have hp_ev : (conjRecipPoly p r n).eval z = z ^ n * star (p.eval z) :=
            eval_conjRecipPoly_circleMap hp r θ
          have hq_ev : (conjRecipPoly q r n).eval z = z ^ n * star (q.eval z) :=
            eval_conjRecipPoly_circleMap hq r θ
          have hRc_simp :
              Rc.eval z =
                z ^ n * (Complex.exp (-(φ : ℂ) * Complex.I) * p.eval z * star (q.eval z) +
                  Complex.exp ((φ : ℂ) * Complex.I) * star (p.eval z) * q.eval z -
                  ((2 * c : ℝ) : ℂ) * q.eval z * star (q.eval z)) := by
            simp only [Rc, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_C, hp_ev, hq_ev]
            ring
          rw [hRc_simp]
          have hrhs :
              2 * z ^ n * ((‖q.eval z‖ ^ 2 : ℝ) : ℂ) * ((g θ - c : ℝ) : ℂ) =
                z ^ n * (q.eval z * star (q.eval z)) *
                  ((2 : ℂ) * ((g θ : ℝ) : ℂ) - ((2 * c : ℝ) : ℂ)) := by
            rw [hqnorm2]
            push_cast
            ring
          rw [hrhs, hre2]
          have hqs_ne : star (q.eval z) ≠ 0 := star_ne_zero.mpr hqz
          field_simp [hqz, hqs_ne]
        have hRc_ne : Rc ≠ 0 := by
          intro hRc0
          have hgc_all : ∀ θ : ℝ, g θ = c := by
            intro θ
            have hev := hRc_eval θ
            rw [hRc0, Polynomial.eval_zero] at hev
            have hz_ne : circleMap 0 r θ ≠ 0 := by
              simp [circleMap, hr.ne', Complex.exp_ne_zero]
            have hq_norm_ne : ((‖q.eval (circleMap 0 r θ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hq_ne θ)))
            have hprod_ne :
                (2 : ℂ) * (circleMap 0 r θ) ^ n *
                  ((‖q.eval (circleMap 0 r θ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
              mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hz_ne)) hq_norm_ne
            have hsub0 : ((g θ - c : ℝ) : ℂ) = 0 :=
              (mul_eq_zero.mp hev.symm).resolve_left hprod_ne
            exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsub0)
          have hd0 : deriv g θ_nz = 0 := by
            have : g = fun _ ↦ c := funext hgc_all
            rw [this, deriv_const]
          exact hθ_nz hd0
        have himg_sub : S.image (circleMap 0 r) ⊆ Rc.roots.toFinset := by
          intro z hz
          obtain ⟨θ, hθS, rfl⟩ := Finset.mem_image.mp hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hRc_ne, Polynomial.IsRoot, hRc_eval θ,
            (hS θ hθS).2]
          simp
        have hcard_img : (S.image (circleMap 0 r)).card = S.card :=
          Finset.card_image_of_injOn (injOn_circleMap_Ioo hr |>.mono fun θ hθ ↦ (hS θ hθ).1)
        calc
          S.card = (S.image (circleMap 0 r)).card := hcard_img.symm
          _ ≤ Rc.roots.toFinset.card := Finset.card_le_card himg_sub
          _ ≤ Rc.roots.card := Multiset.toFinset_card_le _
          _ ≤ Rc.natDegree := Polynomial.card_roots' Rc
          _ ≤ 2 * n := hRc_deg
      have hvar := integral_abs_deriv_le_of_finite_zeros hM
        (fun θ ↦ (hg_hasDeriv θ).congr_deriv (hg'_eq θ).symm) hg'_cont hg_bound hzeros_fin hlevel
      simp_rw [← hg'_eq]
      calc
        ∫ θ in (0 : ℝ)..2 * Real.pi, |deriv g θ| ≤ ((2 * n : ℕ) : ℝ) * (2 * M) := hvar
        _ = 4 * (n : ℝ) * M := by push_cast; ring
  let F : ℝ → ℝ → ℝ := fun θ φ ↦ |(Complex.exp (-(φ : ℂ) * Complex.I) * deriv γ θ).re|
  have hF_cont : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun p : ℝ × ℝ ↦
        (Complex.exp (-(p.2 : ℂ) * Complex.I) * deriv γ p.1).re :=
      Complex.continuous_re.comp
        ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_snd).neg.mul continuous_const)).mul
          (hγ'_cont.comp continuous_fst))
    exact h1.abs
  have hF_int :
      Integrable (Function.uncurry F)
        ((volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))).prod
          (volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi)))) := by
    have hcomp : IsCompact ((Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ (Set.Icc (0 : ℝ) (2 * Real.pi))) :=
      isCompact_Icc.prod isCompact_Icc
    have hint_Icc :
        IntegrableOn (Function.uncurry F)
          ((Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ (Set.Icc (0 : ℝ) (2 * Real.pi)))
          (volume.prod volume) :=
      hF_cont.continuousOn.integrableOn_compact hcomp
    have hsub :
        (Set.uIoc (0 : ℝ) (2 * Real.pi)) ×ˢ (Set.uIoc (0 : ℝ) (2 * Real.pi)) ⊆
          (Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      rw [Set.uIoc_of_le (by positivity)]
      exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    rw [Measure.prod_restrict]
    exact hint_Icc.mono_set hsub
  have hswap :
      ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi, F θ φ =
        ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, F θ φ := by
    have h1 := MeasureTheory.intervalIntegral_integral_swap
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (μ := volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))) hF_int
    have hpos2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    simp_rw [intervalIntegral.integral_of_le hpos2pi, Set.uIoc_of_le hpos2pi] at h1 ⊢
    exact h1
  have hLHS :
      4 * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖deriv γ θ‖ =
        ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi, F θ φ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    exact (integral_abs_re_exp_neg_mul_I (deriv γ θ)).symm
  have hRHS :
      ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, F θ φ ≤
        ∫ _φ in (0 : ℝ)..2 * Real.pi, (4 * (n : ℝ) * M) := by
    have hcont_inner : Continuous fun φ : ℝ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, F θ φ := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun φ θ ↦ F θ φ) ?_ 0 (2 * Real.pi)
      exact hF_cont.comp (continuous_snd.prodMk continuous_fst)
    exact intervalIntegral.integral_mono_on (by positivity)
      (hcont_inner.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const
      (fun φ _ ↦ hslice φ)
  have hconst_int :
      ∫ _φ in (0 : ℝ)..2 * Real.pi, (4 * (n : ℝ) * M) = 8 * Real.pi * (n : ℝ) * M := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  change ∫ θ in (0 : ℝ)..2 * Real.pi, ‖deriv γ θ‖ ≤ 2 * Real.pi * (n : ℝ) * M
  linarith

end SpijkerLemma

/-! ### Annular Circle-Integral Invariance -/

section AnnulusCircleIntegral

/-- **Annular circle-integral invariance**: if `g : ℂ → E` is holomorphic on an open set `U`
containing the closed annulus `{z | r ≤ ‖z‖ ≤ R}` with `0 < r ≤ R`, then the circle integrals of
`g` over `|z| = r` and `|z| = R` coincide. -/
theorem circleIntegral_eq_of_differentiableOn_annulus {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : ℂ → E} {U : Set ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hU : IsOpen U)
    (hann : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → z ∈ U)
    (hdiff : DifferentiableOn ℂ g U) :
    (∮ z in C((0 : ℂ), r), g z) = ∮ z in C((0 : ℂ), R), g z := by
  rcases eq_or_lt_of_le hrR with rfl | hrR_lt
  · rfl
  let F : ℝ → E := fun ρ ↦ ∮ z in C((0 : ℂ), ρ), g z
  have hF_deriv (ρ : ℝ) (hρ : ρ ∈ Set.Icc r R) : HasDerivAt F 0 ρ := by
    have hρ_pos : 0 < ρ := hr.trans_le hρ.1
    have hcomp_sphere : IsCompact (Metric.sphere (0 : ℂ) ρ) := isCompact_sphere 0 ρ
    have hsphere_sub : Metric.sphere (0 : ℂ) ρ ⊆ U := fun z hz ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hz
      exact hann z (hz ▸ hρ.1) (hz ▸ hρ.2)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ : ∃ δ > 0, ∀ w : ℂ, |‖w‖ - ρ| ≤ δ → w ∈ U := by
      have hclosed : IsClosed Uᶜ := hU.isClosed_compl
      by_cases hcompl : Uᶜ.Nonempty
      · obtain ⟨x, hxS, hxmin⟩ :=
          hcomp_sphere.exists_isMinOn (NormedSpace.sphere_nonempty.mpr hρ_pos.le)
            (Metric.continuous_infDist_pt Uᶜ).continuousOn
        obtain ⟨y, hyU, hxy⟩ := hclosed.exists_infDist_eq_dist hcompl x
        have hd_pos : 0 < dist x y := by
          rw [dist_pos]
          intro hEq
          exact hyU (hEq ▸ hsphere_sub hxS)
        refine ⟨min (dist x y / 2) (ρ / 2), lt_min (half_pos hd_pos) (half_pos hρ_pos),
          fun w hw ↦ ?_⟩
        by_contra hwU
        have hw_pos : 0 < ‖w‖ := by
          have := (abs_le.mp hw).1
          linarith [min_le_right (dist x y / 2) (ρ / 2)]
        let xw : ℂ := ((ρ / ‖w‖ : ℝ) : ℂ) * w
        have hxw_sphere : xw ∈ Metric.sphere (0 : ℂ) ρ := by
          rw [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (div_pos hρ_pos hw_pos), div_mul_cancel₀ _ hw_pos.ne']
        have hdist_xw : dist xw w = |‖w‖ - ρ| := by
          rw [dist_eq_norm]
          have : xw - w = (((ρ - ‖w‖) / ‖w‖ : ℝ) : ℂ) * w := by
            simp only [xw]
            push_cast
            field_simp [Complex.ofReal_ne_zero.mpr hw_pos.ne']
          rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
            abs_of_pos hw_pos, div_mul_cancel₀ _ hw_pos.ne', abs_sub_comm]
        have hle1 : dist x y ≤ Metric.infDist xw Uᶜ := hxy ▸ hxmin hxw_sphere
        have hle2 : Metric.infDist xw Uᶜ ≤ dist xw w := Metric.infDist_le_dist_of_mem hwU
        have hmin_le : dist xw w ≤ dist x y / 2 :=
          hdist_xw ▸ hw.trans (min_le_left _ _)
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hcompl
        refine ⟨ρ / 2, half_pos hρ_pos, fun w _ ↦ ?_⟩
        by_contra hwU
        exact Set.eq_empty_iff_forall_notMem.mp hcompl w hwU
    let δ' : ℝ := min (δ / 2) (ρ / 2)
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos hρ_pos)
    have hball_U : ∀ s ∈ Metric.ball ρ δ', ∀ θ : ℝ, circleMap 0 s θ ∈ U := by
      intro s hs θ
      have hs_pos : 0 < s := by
        have := abs_lt.mp (Metric.mem_ball.mp hs)
        linarith [min_le_right (δ / 2) (ρ / 2)]
      refine hδ_sub (circleMap 0 s θ) ?_
      rw [norm_circleMap_zero, abs_of_pos hs_pos]
      exact (Metric.mem_ball.mp hs).le.trans ((min_le_left _ _).trans (by linarith))
    let K : Set ℂ := {z : ℂ | ρ - δ' ≤ ‖z‖ ∧ ‖z‖ ≤ ρ + δ'}
    have hK_compact : IsCompact K := by
      have hsub : K ⊆ Metric.closedBall (0 : ℂ) (ρ + δ') := fun z hz ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
      have hclosed : IsClosed K :=
        (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      exact (isCompact_closedBall (0 : ℂ) (ρ + δ')).of_isClosed_subset hclosed hsub
    have hK_sub : K ⊆ U := fun z hz ↦ hδ_sub z <| by
      rw [abs_le]
      have hle : δ' ≤ δ := (min_le_left _ _).trans (by linarith)
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hg_cont_K : ContinuousOn g K := hdiff.continuousOn.mono hK_sub
    have hg'_cont_K : ContinuousOn (deriv g) K :=
      ((hdiff.analyticOnNhd hU).deriv.continuousOn).mono hK_sub
    obtain ⟨Cg, hCg⟩ := hK_compact.exists_bound_of_continuousOn hg_cont_K
    obtain ⟨Cg', hCg'⟩ := hK_compact.exists_bound_of_continuousOn hg'_cont_K
    let C : ℝ := |Cg| + (ρ + δ') * |Cg'|
    let H : ℝ → ℝ → E := fun s θ ↦
      ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) • g (circleMap 0 s θ)
    let H' : ℝ → ℝ → E := fun s θ ↦
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) • g (circleMap 0 s θ) +
        ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) •
          (Complex.exp ((θ : ℂ) * Complex.I) • deriv g (circleMap 0 s θ))
    have hH_deriv (s : ℝ) (hs : s ∈ Metric.ball ρ δ') (θ : ℝ) :
        HasDerivAt (fun t : ℝ ↦ H t θ) (H' s θ) s := by
      have hcm_d : HasDerivAt (fun t : ℝ ↦ circleMap 0 t θ)
          (Complex.exp ((θ : ℂ) * Complex.I)) s := by
        have : (fun t : ℝ ↦ circleMap 0 t θ) =
            fun t : ℝ ↦ (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
          ext t; simp [circleMap]
        rw [this]
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const
          (Complex.exp ((θ : ℂ) * Complex.I))
      have hg_d : HasDerivAt (fun t : ℝ ↦ g (circleMap 0 t θ))
          (Complex.exp ((θ : ℂ) * Complex.I) • deriv g (circleMap 0 s θ)) s := by
        have hda : HasDerivAt g (deriv g (circleMap 0 s θ)) (circleMap 0 s θ) :=
          (hdiff.differentiableAt (hU.mem_nhds (hball_U s hs θ))).hasDerivAt
        exact (hda.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hcm_d
      have hcoeff_d :
          HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)
            (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) s := by
        have := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const
          (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)
        simpa [mul_assoc] using this
      have hsm := hcoeff_d.smul hg_d
      convert hsm using 1
      simp only [H', add_comm]
    have hH'_bound (s : ℝ) (hs : s ∈ Metric.ball ρ δ') (θ : ℝ) : ‖H' s θ‖ ≤ C := by
      have hs_pos : 0 < s := by
        have := abs_lt.mp (Metric.mem_ball.mp hs)
        linarith [min_le_right (δ / 2) (ρ / 2)]
      have hmemK : circleMap 0 s θ ∈ K := by
        have hdist := abs_lt.mp (Metric.mem_ball.mp hs)
        have hnorm : ‖circleMap 0 s θ‖ = s := by
          rw [norm_circleMap_zero, abs_of_pos hs_pos]
        exact ⟨by linarith, by linarith⟩
      have hexp1 : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      have hs_le : s ≤ ρ + δ' := by
        have := abs_lt.mp (Metric.mem_ball.mp hs)
        linarith
      calc
        ‖H' s θ‖
            ≤ ‖(Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) • g (circleMap 0 s θ)‖ +
              ‖((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) •
                (Complex.exp ((θ : ℂ) * Complex.I) • deriv g (circleMap 0 s θ))‖ :=
          norm_add_le _ _
        _ = ‖g (circleMap 0 s θ)‖ + s * ‖deriv g (circleMap 0 s θ)‖ := by
          simp [norm_smul, hexp1, abs_of_pos hs_pos]
        _ ≤ |Cg| + (ρ + δ') * |Cg'| := by
          have h1 : ‖g (circleMap 0 s θ)‖ ≤ |Cg| := (hCg _ hmemK).trans (le_abs_self Cg)
          have h2 : ‖deriv g (circleMap 0 s θ)‖ ≤ |Cg'| :=
            (hCg' _ hmemK).trans (le_abs_self Cg')
          exact add_le_add h1 (mul_le_mul hs_le h2 (norm_nonneg _) (by positivity))
    have hF_eq : (fun s ↦ F s) =ᶠ[𝓝 ρ] fun s ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, H s θ := by
      filter_upwards [Metric.ball_mem_nhds ρ hδ'_pos] with s _
      simp only [F, circleIntegral, H, deriv_circleMap, circleMap, zero_add]
    have hderiv_int :
        HasDerivAt (fun s ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, H s θ)
          (∫ θ in (0 : ℝ)..2 * Real.pi, H' ρ θ) ρ := by
      have hpos2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have h_res :=
        hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := H) (F' := H')
          (s := Metric.ball ρ δ') (x₀ := ρ) (bound := fun _ ↦ C)
          (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
          (Metric.ball_mem_nhds ρ hδ'_pos)
          (by
            filter_upwards [Metric.ball_mem_nhds ρ hδ'_pos] with s hs
            have hcont : Continuous fun θ : ℝ ↦ H s θ :=
              ((continuous_const.mul (Complex.continuous_exp.comp
                (Complex.continuous_ofReal.mul continuous_const))).mul continuous_const).smul
                (hdiff.continuousOn.comp_continuous (continuous_circleMap 0 s) (hball_U s hs))
            exact hcont.aestronglyMeasurable)
          (by
            have hcont : Continuous fun θ : ℝ ↦ H ρ θ :=
              ((continuous_const.mul (Complex.continuous_exp.comp
                (Complex.continuous_ofReal.mul continuous_const))).mul continuous_const).smul
                (hdiff.continuousOn.comp_continuous (continuous_circleMap 0 ρ)
                  (hball_U ρ (Metric.mem_ball_self hδ'_pos)))
            exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (by
            have hcont : Continuous fun θ : ℝ ↦ H' ρ θ := by
              have h1 : Continuous fun θ : ℝ ↦ g (circleMap 0 ρ θ) :=
                hdiff.continuousOn.comp_continuous (continuous_circleMap 0 ρ)
                  (hball_U ρ (Metric.mem_ball_self hδ'_pos))
              have h2 : Continuous fun θ : ℝ ↦ deriv g (circleMap 0 ρ θ) :=
                ((hdiff.analyticOnNhd hU).deriv.continuousOn).comp_continuous
                  (continuous_circleMap 0 ρ) (hball_U ρ (Metric.mem_ball_self hδ'_pos))
              have hexp : Continuous fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I) :=
                Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
              exact ((hexp.mul continuous_const).smul h1).add
                (((continuous_const.mul hexp).mul continuous_const).smul (hexp.smul h2))
            exact hcont.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun θ s hs ↦ hH'_bound s hs θ)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (Filter.Eventually.of_forall fun θ s hs ↦ hH_deriv s hs θ)
      simpa only [intervalIntegral.integral_of_le hpos2pi] using h_res.2
    have hzero : ∫ θ in (0 : ℝ)..2 * Real.pi, H' ρ θ = 0 := by
      let ψ : ℝ → E := fun θ ↦ Complex.exp ((θ : ℂ) * Complex.I) • g (circleMap 0 ρ θ)
      have hψ_deriv (θ : ℝ) : HasDerivAt ψ (H' ρ θ) θ := by
        have hexp_d : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
            (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
          have h1 := (Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).scomp θ
            ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I)
          exact h1.congr_deriv (by simp [smul_eq_mul, mul_comm])
        have hg_d : HasDerivAt (fun t : ℝ ↦ g (circleMap 0 ρ t))
            ((circleMap 0 ρ θ * Complex.I) • deriv g (circleMap 0 ρ θ)) θ := by
          have hda : HasDerivAt g (deriv g (circleMap 0 ρ θ)) (circleMap 0 ρ θ) :=
            (hdiff.differentiableAt (hU.mem_nhds
              (hball_U ρ (Metric.mem_ball_self hδ'_pos) θ))).hasDerivAt
          exact (hda.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ (hasDerivAt_circleMap 0 ρ θ)
        have hsm := hexp_d.smul hg_d
        convert hsm using 1
        simp only [H', circleMap, zero_add, smul_smul]
        rw [add_comm]
        congr 2
        ring
      have hH'_cont : Continuous (H' ρ) := by
        have h1 : Continuous fun θ : ℝ ↦ g (circleMap 0 ρ θ) :=
          hdiff.continuousOn.comp_continuous (continuous_circleMap 0 ρ)
            (hball_U ρ (Metric.mem_ball_self hδ'_pos))
        have h2 : Continuous fun θ : ℝ ↦ deriv g (circleMap 0 ρ θ) :=
          ((hdiff.analyticOnNhd hU).deriv.continuousOn).comp_continuous
            (continuous_circleMap 0 ρ) (hball_U ρ (Metric.mem_ball_self hδ'_pos))
        have hexp : Continuous fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I) :=
          Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
        exact ((hexp.mul continuous_const).smul h1).add
          (((continuous_const.mul hexp).mul continuous_const).smul (hexp.smul h2))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hψ_deriv θ)
        (hH'_cont.intervalIntegrable (μ := volume) _ _)]
      have h2pi : ψ (2 * Real.pi) = ψ 0 := by
        simp [ψ, circleMap, Complex.exp_two_pi_mul_I]
      rw [h2pi, sub_self]
    rw [hzero] at hderiv_int
    exact hderiv_int.congr_of_eventuallyEq hF_eq
  have hconst : F R = F r :=
    (convex_Icc r R).is_const_of_fderivWithin_eq_zero
      (fun x hx ↦ (hF_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        have hda := (hF_deriv x hx).hasFDerivAt
        have heq : fderivWithin ℝ F (Set.Icc r R) x = fderiv ℝ F x :=
          hda.differentiableAt.hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc hrR_lt x hx)
        simp [heq, hda.fderiv])
      (Set.right_mem_Icc.mpr hrR) (Set.left_mem_Icc.mpr hrR)
  exact hconst.symm

end AnnulusCircleIntegral

/-! ### Sharpness Witness for Spijker's Lemma -/

section Witnesses

/-- Sharpness witness for Spijker's lemma: for `p(z) = z ^ n`, `q(z) = 1` on the unit circle
`|z| = 1`, the maximum modulus is `M = 1` and the arc length attains the exact upper bound
`2 * π * n`. -/
theorem spijker_rational_arc_length_sharpness_witness (n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      ‖deriv (fun t : ℝ ↦ (Polynomial.X ^ n : ℂ[X]).eval (circleMap 0 1 t) /
        (1 : ℂ[X]).eval (circleMap 0 1 t)) θ‖ = 2 * Real.pi * (n : ℝ) * 1 := by
  have hderiv (θ : ℝ) :
      deriv (fun t : ℝ ↦ (Polynomial.X ^ n : ℂ[X]).eval (circleMap 0 1 t) /
        (1 : ℂ[X]).eval (circleMap 0 1 t)) θ =
        (n : ℂ) * (circleMap 0 1 θ) ^ (n - 1) * (circleMap 0 1 θ * Complex.I) := by
    have hfun : (fun t : ℝ ↦ (Polynomial.X ^ n : ℂ[X]).eval (circleMap 0 1 t) /
        (1 : ℂ[X]).eval (circleMap 0 1 t)) = fun t : ℝ ↦ (circleMap 0 1 t) ^ n := by
      ext t
      simp
    rw [hfun]
    have hpow : HasDerivAt (fun t : ℝ ↦ (circleMap 0 1 t) ^ n)
        ((n : ℂ) * (circleMap 0 1 θ) ^ (n - 1) * (circleMap 0 1 θ * Complex.I)) θ :=
      (hasDerivAt_circleMap 0 1 θ).pow n
    exact hpow.deriv
  have hnorm (θ : ℝ) :
      ‖deriv (fun t : ℝ ↦ (Polynomial.X ^ n : ℂ[X]).eval (circleMap 0 1 t) /
        (1 : ℂ[X]).eval (circleMap 0 1 t)) θ‖ = (n : ℝ) := by
    rw [hderiv θ, norm_mul, norm_mul, norm_mul, norm_pow, norm_circleMap_zero]
    simp
  simp_rw [hnorm]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

end Witnesses

end NumericalAnalysis.EigenPerturbation
