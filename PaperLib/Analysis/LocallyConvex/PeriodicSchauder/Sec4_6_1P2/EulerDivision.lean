/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.AnalyticSchwartz
public import PaperLib.Analysis.LocallyConvex.AnalyticSchwartz.PeriodDivision

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Round

/-!
# Euler-Factor Division, Closed Range, and Diophantine Lower Bounds in `AnalyticSchwartz`

This module develops the zero-set geometry, division theorem, closed-range characterization, and
Diophantine leading-coefficient lower bounds for finite Euler products
`eulerProd c b s = ∏ k : Fin N, (1 - c k * exp (s * log (b k)))` on `AnalyticSchwartz`:

1. **Zero parameterization**: for `‖c‖ = 1` and `Real.log b ≠ 0`, the zeros of `eulerFactor c b`
   lie on `i ℝ` and are canonically bijected with `ℤ` via
   `eulerZero c b n = ((2π n / log b - arg c / log b) : ℝ) * I`.
2. **Uniform off-zero lower bound**: outside disks of radius `r₀ / 2` around the zeros
   `eulerZero c b n` (with `r₀ = min (π / (2 |log b|)) 1`), `‖eulerFactor c b s‖ ≥ η > 0`
   uniformly on all of `ℂ`.
3. **Exact division in `AnalyticSchwartz`**:
   - Single factor (`divEulerFactor`): an element `f : AnalyticSchwartz` is divisible by
     `eulerFactor c b` in `AnalyticSchwartz` iff `f (eulerZero c b n) = 0` for all `n : ℤ`, with
     explicit continuous seminorm control on the quotient.
   - Finite product (`mem_range_eulerProdCLM_iff`): `f` lies in the range of `eulerProdCLM c b`
     iff `derivEvalCLM z₀ m f = 0` for every `z₀ : ℂ` and every `m < eulerMultiplicity c b z₀`.
   - Closed range and injectivity: `LinearMap.range (eulerProdCLM c b).toLinearMap` is a closed
     submodule of `AnalyticSchwartz`, and `eulerProdCLM c b` is injective.
4. **Diophantine separation and leading-coefficient lower bounds**: under polynomial separation
   `IsDiophantineSeparated c b` of distinct zeros across the `N` lattices, the leading Taylor
   coefficient `divSubPow (eulerProdCLM c b (shiftedGaussian z₀)) z₀ M _ z₀` at every zero `z₀`
   satisfies a uniform polynomial lower bound `C₀ / (1 + ‖z₀‖) ^ d`.

## Main declarations

- `AnalyticSchwartz.phaseShift`, `AnalyticSchwartz.eulerZero`,
  `AnalyticSchwartz.eulerFactor_eq_zero_iff`, `AnalyticSchwartz.eulerZero_injective`.
- `AnalyticSchwartz.eulerFactorCLM`, `AnalyticSchwartz.divEulerFactor`,
  `AnalyticSchwartz.eulerFactorCLM_divEulerFactor`, `AnalyticSchwartz.seminorm_divEulerFactor_le`.
- `AnalyticSchwartz.mem_range_eulerProdCLM_iff`, `AnalyticSchwartz.isClosed_range_eulerProdCLM`,
  `AnalyticSchwartz.eulerProdCLM_injective`.
- `AnalyticSchwartz.IsDiophantineSeparated`,
  `AnalyticSchwartz.exists_poly_lower_bound_leading_eulerProd`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped BigOperators Nat NNReal

namespace AnalyticSchwartz

open PaperLib.AnalyticSchwartz

/-! ### Zero-set parameterization of a single Euler factor -/

/-- Phase shift `t₀ = arg c / log b` so that `c = exp (i * t₀ * log b)` whenever `‖c‖ = 1`
and `Real.log b ≠ 0`. -/
def phaseShift (c : ℂ) (b : ℝ) : ℝ :=
  Complex.arg c / Real.log b

theorem phaseShift_def (c : ℂ) (b : ℝ) : phaseShift c b = Complex.arg c / Real.log b := rfl

/-- The `n`-th zero `z_n = (2π n / log b - arg c / log b) * I` of `eulerFactor c b`. -/
def eulerZero (c : ℂ) (b : ℝ) (n : ℤ) : ℂ :=
  (((2 * Real.pi * (n : ℝ) / Real.log b - phaseShift c b : ℝ) : ℂ)) * Complex.I

theorem eulerZero_def (c : ℂ) (b : ℝ) (n : ℤ) :
    eulerZero c b n =
      (((2 * Real.pi * (n : ℝ) / Real.log b - phaseShift c b : ℝ) : ℂ)) * Complex.I := rfl

@[simp, grind =]
theorem eulerZero_re (c : ℂ) (b : ℝ) (n : ℤ) : (eulerZero c b n).re = 0 := by
  simp [eulerZero]

@[simp, grind =]
theorem eulerZero_im (c : ℂ) (b : ℝ) (n : ℤ) :
    (eulerZero c b n).im = 2 * Real.pi * (n : ℝ) / Real.log b - phaseShift c b := by
  simp [eulerZero]

theorem eulerZero_mem_closedStrip (c : ℂ) (b : ℝ) (n : ℤ) (R : ℕ) :
    eulerZero c b n ∈ closedStrip (R : ℝ) := by
  simp [mem_closedStrip_iff]

/-- If `‖c‖ = 1`, then `c = exp (arg c * I)`. -/
theorem eq_exp_arg_mul_I_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) :
    c = Complex.exp ((Complex.arg c : ℂ) * Complex.I) := by
  have h := Complex.norm_mul_exp_arg_mul_I c
  rw [hc, Complex.ofReal_one, one_mul] at h
  exact h.symm

/-- Rewriting `eulerFactor c b s` in purely exponential form when `‖c‖ = 1`. -/
theorem eulerFactor_eq_one_sub_exp {c : ℂ} (hc : ‖c‖ = 1) (b : ℝ) (s : ℂ) :
    eulerFactor c b s =
      1 - Complex.exp (s * (Real.log b : ℂ) + (Complex.arg c : ℂ) * Complex.I) := by
  rw [eulerFactor_def, Complex.exp_add, mul_comm (Complex.exp _)]
  nth_rw 1 [eq_exp_arg_mul_I_of_norm_eq_one hc]

/-- Every `eulerZero c b n` is a zero of `eulerFactor c b`. -/
@[simp]
theorem eulerFactor_eulerZero {c : ℂ} (hc : ‖c‖ = 1) {b : ℝ} (hb : Real.log b ≠ 0) (n : ℤ) :
    eulerFactor c b (eulerZero c b n) = 0 := by
  rw [eulerFactor_eq_one_sub_exp hc, sub_eq_zero]
  symm
  rw [Complex.exp_eq_one_iff]
  refine ⟨n, ?_⟩
  rw [eulerZero_def, phaseShift_def]
  have hlog : (Real.log b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  push_cast
  field_simp [hlog]
  ring

/-- Complete characterization of the zeros of `eulerFactor c b` when `‖c‖ = 1` and
`Real.log b ≠ 0`. -/
theorem eulerFactor_eq_zero_iff {c : ℂ} (hc : ‖c‖ = 1) {b : ℝ} (hb : Real.log b ≠ 0) (s : ℂ) :
    eulerFactor c b s = 0 ↔ ∃ n : ℤ, s = eulerZero c b n := by
  constructor
  · intro hs
    rw [eulerFactor_eq_one_sub_exp hc, sub_eq_zero] at hs
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hs.symm
    refine ⟨n, ?_⟩
    have hlog : (Real.log b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
    have h1 : s * (Real.log b : ℂ) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) - (Complex.arg c : ℂ) * Complex.I :=
      eq_sub_of_add_eq hn
    rw [eulerZero_def, phaseShift_def]
    apply mul_right_cancel₀ hlog
    rw [h1]
    push_cast
    field_simp [hlog]
  · rintro ⟨n, rfl⟩
    exact eulerFactor_eulerZero hc hb n

/-- Every zero of `eulerFactor c b` (with `‖c‖ = 1` and `Real.log b ≠ 0`) lies on `i ℝ`. -/
theorem re_eq_zero_of_eulerFactor_eq_zero {c : ℂ} (hc : ‖c‖ = 1) {b : ℝ} (hb : Real.log b ≠ 0)
    {s : ℂ} (hs : eulerFactor c b s = 0) : s.re = 0 := by
  obtain ⟨n, rfl⟩ := (eulerFactor_eq_zero_iff hc hb s).mp hs
  exact eulerZero_re c b n

/-- Exact distance between two zeros `eulerZero c b m` and `eulerZero c b n`. -/
theorem norm_eulerZero_sub_eulerZero (c : ℂ) (b : ℝ) (m n : ℤ) :
    ‖eulerZero c b m - eulerZero c b n‖ =
      2 * Real.pi * |(m : ℝ) - (n : ℝ)| / |Real.log b| := by
  have hdiff : eulerZero c b m - eulerZero c b n =
      (((2 * Real.pi * ((m : ℝ) - (n : ℝ)) / Real.log b : ℝ) : ℂ)) * Complex.I := by
    simp only [eulerZero_def]
    push_cast
    ring
  rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]

/-- Injectivity of `n ↦ eulerZero c b n` when `Real.log b ≠ 0`. -/
theorem eulerZero_injective (c : ℂ) {b : ℝ} (hb : Real.log b ≠ 0) :
    Function.Injective (eulerZero c b) := by
  intro m n h
  have h0 : ‖eulerZero c b m - eulerZero c b n‖ = 0 := by rw [h, sub_self, norm_zero]
  rw [norm_eulerZero_sub_eulerZero c b m n] at h0
  have hpos : 0 < 2 * Real.pi / |Real.log b| :=
    div_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr hb)
  have hmn : |(m : ℝ) - (n : ℝ)| = 0 := by
    have hmul : (2 * Real.pi / |Real.log b|) * |(m : ℝ) - (n : ℝ)| = 0 := by
      have : 2 * Real.pi * |(m : ℝ) - (n : ℝ)| / |Real.log b| =
          (2 * Real.pi / |Real.log b|) * |(m : ℝ) - (n : ℝ)| := by ring
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hpos.ne'
  have hsub : (m : ℝ) = (n : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp hmn)
  exact_mod_cast hsub

/-- Linear comparability between `1 + ‖eulerZero c b n‖` and `1 + |(n : ℝ)|`. -/
theorem norm_eulerZero_le (c : ℂ) {b : ℝ} (hb : Real.log b ≠ 0) (n : ℤ) :
    1 + ‖eulerZero c b n‖ ≤
      (1 + 2 * Real.pi / |Real.log b| + |phaseShift c b|) * (1 + |(n : ℝ)|) := by
  have hnorm : ‖eulerZero c b n‖ = |2 * Real.pi * (n : ℝ) / Real.log b - phaseShift c b| := by
    rw [eulerZero_def, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |2 * Real.pi * (n : ℝ) / Real.log b - phaseShift c b| ≤
      (2 * Real.pi / |Real.log b|) * |(n : ℝ)| + |phaseShift c b| := by
    calc |2 * Real.pi * (n : ℝ) / Real.log b - phaseShift c b|
        ≤ |2 * Real.pi * (n : ℝ) / Real.log b| + |phaseShift c b| := abs_sub _ _
      _ = (2 * Real.pi / |Real.log b|) * |(n : ℝ)| + |phaseShift c b| := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
          ring
  have hn0 : 0 ≤ |(n : ℝ)| := abs_nonneg _
  have hpi0 : 0 ≤ 2 * Real.pi / |Real.log b| := by positivity
  have hph0 : 0 ≤ |phaseShift c b| := abs_nonneg _
  rw [hnorm]
  nlinarith

/-- Reverse linear comparability: `1 + |(n : ℝ)| ≤ C * (1 + ‖eulerZero c b n‖)`. -/
theorem one_add_abs_int_le_norm_eulerZero (c : ℂ) {b : ℝ} (hb : Real.log b ≠ 0) (n : ℤ) :
    1 + |(n : ℝ)| ≤
      (1 + |Real.log b| / (2 * Real.pi) * (1 + |phaseShift c b|)) * (1 + ‖eulerZero c b n‖) := by
  have hnorm : ‖eulerZero c b n‖ = |2 * Real.pi * (n : ℝ) / Real.log b - phaseShift c b| := by
    rw [eulerZero_def, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have htri : |2 * Real.pi * (n : ℝ) / Real.log b| ≤ ‖eulerZero c b n‖ + |phaseShift c b| := by
    rw [hnorm]
    have := abs_add_le (2 * Real.pi * (n : ℝ) / Real.log b - phaseShift c b) (phaseShift c b)
    simpa [sub_add_cancel] using this
  have habs : |2 * Real.pi * (n : ℝ) / Real.log b| = (2 * Real.pi / |Real.log b|) * |(n : ℝ)| := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
    ring
  rw [habs] at htri
  have hn_le : |(n : ℝ)| ≤
      (|Real.log b| / (2 * Real.pi)) * (‖eulerZero c b n‖ + |phaseShift c b|) := by
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ |Real.log b| / (2 * Real.pi))
    have hcancel : |Real.log b| / (2 * Real.pi) * (2 * Real.pi / |Real.log b| * |(n : ℝ)|) =
        |(n : ℝ)| := by
      have h1 : |Real.log b| ≠ 0 := (abs_pos.mpr hb).ne'
      have h2 : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
      field_simp [h1, h2]
    linarith
  have hz0 : 0 ≤ ‖eulerZero c b n‖ := norm_nonneg _
  have hc0 : 0 ≤ |Real.log b| / (2 * Real.pi) := by positivity
  have hprod0 : 0 ≤ |Real.log b| / (2 * Real.pi) * |phaseShift c b| * ‖eulerZero c b n‖ := by
    positivity
  nlinarith

/-! ### Uniform lower bound on `‖eulerFactor c b s‖` away from zeros -/

/-- Exact identity `‖1 - exp(x + i θ)‖^2 = (1 - exp x)^2 + 4 * exp x * (sin (θ / 2))^2`. -/
theorem norm_one_sub_exp_sq (z : ℂ) :
    ‖1 - Complex.exp z‖ ^ 2 =
      (1 - Real.exp z.re) ^ 2 + 4 * Real.exp z.re * (Real.sin (z.im / 2)) ^ 2 := by
  have hnorm_sq : ‖1 - Complex.exp z‖ ^ 2 =
      (1 - Real.exp z.re * Real.cos z.im) ^ 2 + (Real.exp z.re * Real.sin z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_re, Complex.sub_im, Complex.one_im,
      Complex.exp_im, zero_sub, neg_mul, mul_neg, neg_neg]
    ring
  have hcs : Real.cos z.im ^ 2 + Real.sin z.im ^ 2 = 1 := by simp
  have hhalf : Real.cos z.im = 1 - 2 * Real.sin (z.im / 2) ^ 2 := by
    have h := Real.cos_two_mul (z.im / 2)
    have h2 : 2 * (z.im / 2) = z.im := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (z.im / 2)
    linarith
  rw [hnorm_sq]
  have hexpand : (1 - Real.exp z.re * Real.cos z.im) ^ 2 + (Real.exp z.re * Real.sin z.im) ^ 2 =
      1 - 2 * Real.exp z.re * Real.cos z.im +
        Real.exp z.re ^ 2 * (Real.cos z.im ^ 2 + Real.sin z.im ^ 2) := by ring
  rw [hexpand, hcs, mul_one, hhalf]
  ring

/-- Lower bound `2 * |sin(θ / 2)| ≥ (2 / π) * |θ|` for `|θ| ≤ π`, giving
`‖1 - exp (i θ)‖ ≥ (2 / π) * |θ|`. -/
theorem two_div_pi_mul_abs_le_norm_one_sub_exp_mul_I {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    2 / Real.pi * |θ| ≤ ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ := by
  have hsq := norm_one_sub_exp_sq ((θ : ℂ) * Complex.I)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, mul_one, sub_self, Real.exp_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, Complex.mul_im, add_zero] at hsq
  have habs_sin : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [abs_of_nonneg h0 ▸ hθ, Real.pi_pos])
    · rw [abs_of_nonpos h0, show -θ / 2 = -(θ / 2) by ring, Real.sin_neg, abs_of_nonpos]
      have h1 : 0 ≤ -(θ / 2) := by linarith
      have h2 : -(θ / 2) ≤ Real.pi := by linarith [abs_of_nonpos h0 ▸ hθ, Real.pi_pos]
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
      rw [Real.sin_neg] at hs
      linarith
  have hsin_lb : (2 / Real.pi) * (|θ| / 2) ≤ Real.sin (|θ| / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have h2sin : ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ = 2 * Real.sin (|θ| / 2) := by
    have hnonneg : 0 ≤ 2 * Real.sin (|θ| / 2) :=
      mul_nonneg two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_pos]))
    have hsq' : ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = (2 * Real.sin (|θ| / 2)) ^ 2 := by
      rw [hsq, ← habs_sin]
      calc 4 * Real.sin (θ / 2) ^ 2 = 4 * |Real.sin (θ / 2)| ^ 2 := by rw [sq_abs]
        _ = (2 * |Real.sin (θ / 2)|) ^ 2 := by ring
    nlinarith [norm_nonneg (1 - Complex.exp ((θ : ℂ) * Complex.I))]
  rw [h2sin]
  linarith

/-- Lower bound for `‖1 - exp z‖` whenever `|z.im| ≤ π` and `δ ≤ ‖z‖` (for `0 < δ ≤ π`). -/
theorem lower_bound_norm_one_sub_exp {z : ℂ} {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi)
    (him : |z.im| ≤ Real.pi) (hnorm : δ ≤ ‖z‖) :
    min (1 - Real.exp (-δ / 2)) (2 * Real.exp (-δ / 4) * Real.sin (δ / 4)) ≤
      ‖1 - Complex.exp z‖ := by
  by_cases hx : δ / 2 ≤ |z.re|
  · refine (min_le_left _ _).trans ?_
    have hrev : |1 - Real.exp z.re| ≤ ‖1 - Complex.exp z‖ := by
      have h1 : ‖(1 : ℂ)‖ - ‖Complex.exp z‖ ≤ ‖(1 : ℂ) - Complex.exp z‖ :=
        norm_sub_norm_le _ _
      have h2 : ‖Complex.exp z‖ - ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) - Complex.exp z‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      rw [norm_one, Complex.norm_exp] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine le_trans ?_ hrev
    rcases le_total 0 z.re with h0 | h0
    · rw [abs_of_nonneg h0] at hx
      have hexp1 : 1 ≤ Real.exp z.re := Real.one_le_exp h0
      rw [abs_of_nonpos (by linarith : 1 - Real.exp z.re ≤ 0)]
      have hmono : Real.exp (δ / 2) ≤ Real.exp z.re := Real.exp_le_exp.mpr hx
      have hsum : 2 ≤ Real.exp (-δ / 2) + Real.exp (δ / 2) := by
        have hpos : 0 < Real.exp (δ / 2) := Real.exp_pos _
        have hinv : Real.exp (-δ / 2) = (Real.exp (δ / 2))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hinv]
        have hmul : 2 * Real.exp (δ / 2) ≤ 1 + Real.exp (δ / 2) ^ 2 := by
          nlinarith [sq_nonneg (Real.exp (δ / 2) - 1)]
        have hdiv := div_le_div_of_nonneg_right hmul hpos.le
        have h1 : 2 * Real.exp (δ / 2) / Real.exp (δ / 2) = 2 := by field_simp [hpos.ne']
        have h2 : (1 + Real.exp (δ / 2) ^ 2) / Real.exp (δ / 2) =
            (Real.exp (δ / 2))⁻¹ + Real.exp (δ / 2) := by field_simp [hpos.ne']
        linarith
      linarith
    · rw [abs_of_nonpos h0] at hx
      have hexp1 : Real.exp z.re ≤ 1 := Real.exp_le_one_iff.mpr h0
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 - Real.exp z.re)]
      have hmono : Real.exp z.re ≤ Real.exp (-δ / 2) := Real.exp_le_exp.mpr (by linarith)
      linarith
  · push Not at hx
    refine (min_le_right _ _).trans ?_
    have him_ge : δ / 2 ≤ |z.im| := by
      have hre_im : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have h1 : δ ^ 2 ≤ z.re ^ 2 + z.im ^ 2 := by
        rw [← hre_im]; exact pow_le_pow_left₀ hδ0.le hnorm 2
      have h2 : z.re ^ 2 ≤ (δ / 2) ^ 2 := by
        rw [← sq_abs z.re]; exact pow_le_pow_left₀ (abs_nonneg _) hx.le 2
      have h3 : (δ / 2) ^ 2 ≤ |z.im| ^ 2 := by
        rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg z.im]
    have hsin_mono : Real.sin (δ / 4) ≤ Real.sin (|z.im| / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have hsin_pos : 0 ≤ Real.sin (δ / 4) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have habs_sin : |Real.sin (z.im / 2)| = Real.sin (|z.im| / 2) := by
      rcases le_total 0 z.im with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [abs_of_nonneg h0 ▸ him])
      · rw [abs_of_nonpos h0, show -z.im / 2 = -(z.im / 2) by ring, Real.sin_neg, abs_of_nonpos]
        have hs := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(z.im / 2))
          (by linarith [abs_of_nonpos h0 ▸ him])
        rw [Real.sin_neg] at hs
        linarith
    have hexp_ge : Real.exp (-δ / 2) ≤ Real.exp z.re := by
      apply Real.exp_le_exp.mpr
      have := (abs_lt.mp hx).1
      linarith
    have hsq := norm_one_sub_exp_sq z
    have hsq_lb : (2 * Real.exp (-δ / 4) * Real.sin (δ / 4)) ^ 2 ≤ ‖1 - Complex.exp z‖ ^ 2 := by
      have hexp_sq : Real.exp (-δ / 4) ^ 2 = Real.exp (-δ / 2) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hsin_sq : Real.sin (δ / 4) ^ 2 ≤ Real.sin (z.im / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (z.im / 2)), habs_sin]
        exact pow_le_pow_left₀ hsin_pos hsin_mono 2
      have h4 : 4 * Real.exp (-δ / 2) * Real.sin (δ / 4) ^ 2 ≤
          4 * Real.exp z.re * Real.sin (z.im / 2) ^ 2 := by
        have h1 := mul_le_mul hexp_ge hsin_sq (sq_nonneg _) (Real.exp_pos _).le
        linarith
      have hsq0 : 0 ≤ (1 - Real.exp z.re) ^ 2 := sq_nonneg _
      have hlhs : (2 * Real.exp (-δ / 4) * Real.sin (δ / 4)) ^ 2 =
          4 * Real.exp (-δ / 2) * Real.sin (δ / 4) ^ 2 := by
        calc (2 * Real.exp (-δ / 4) * Real.sin (δ / 4)) ^ 2
            = 4 * Real.exp (-δ / 4) ^ 2 * Real.sin (δ / 4) ^ 2 := by ring
          _ = 4 * Real.exp (-δ / 2) * Real.sin (δ / 4) ^ 2 := by rw [hexp_sq]
      linarith
    nlinarith [norm_nonneg (1 - Complex.exp z)]

/-- Canonical isolation radius `r₀(b) = min (π / (2 |log b|)) 1 > 0` for the zero lattice of
`eulerFactor c b`. -/
def eulerIsolRadius (b : ℝ) : ℝ :=
  min (Real.pi / (2 * |Real.log b|)) 1

theorem eulerIsolRadius_pos {b : ℝ} (hb : Real.log b ≠ 0) : 0 < eulerIsolRadius b := by
  unfold eulerIsolRadius
  exact lt_min (div_pos Real.pi_pos (mul_pos two_pos (abs_pos.mpr hb))) zero_lt_one

theorem eulerIsolRadius_le_one (b : ℝ) : eulerIsolRadius b ≤ 1 :=
  min_le_right _ _

theorem eulerIsolRadius_le_quarter_period {b : ℝ} :
    eulerIsolRadius b ≤ Real.pi / (2 * |Real.log b|) :=
  min_le_left _ _

/-- Explicit uniform positive lower bound `η(b) > 0` for `‖eulerFactor c b s‖` at all points `s`
at distance at least `eulerIsolRadius b / 2` from every zero `eulerZero c b n`. -/
def eulerOffZeroBound (b : ℝ) : ℝ :=
  let δ := eulerIsolRadius b / 2 * |Real.log b|
  min (1 - Real.exp (-δ / 2)) (2 * Real.exp (-δ / 4) * Real.sin (δ / 4))

theorem eulerOffZeroBound_pos {b : ℝ} (hb : Real.log b ≠ 0) : 0 < eulerOffZeroBound b := by
  unfold eulerOffZeroBound
  dsimp only
  set δ := eulerIsolRadius b / 2 * |Real.log b|
  have hδ0 : 0 < δ := mul_pos (half_pos (eulerIsolRadius_pos hb)) (abs_pos.mpr hb)
  have hδ_le : δ ≤ Real.pi / 4 := by
    have h1 := eulerIsolRadius_le_quarter_period (b := b)
    have habs : 0 < |Real.log b| := abs_pos.mpr hb
    calc δ = eulerIsolRadius b / 2 * |Real.log b| := rfl
      _ ≤ (Real.pi / (2 * |Real.log b|)) / 2 * |Real.log b| := by gcongr
      _ = Real.pi / 4 := by field_simp [habs.ne']; ring
  refine lt_min ?_ ?_
  · have : Real.exp (-δ / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  · exact mul_pos (mul_pos two_pos (Real.exp_pos _))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))

/-- Uniform off-zero lower bound: if `‖s - eulerZero c b n‖ ≥ eulerIsolRadius b / 2` for all
`n : ℤ`, then `eulerOffZeroBound b ≤ ‖eulerFactor c b s‖`. -/
theorem eulerOffZeroBound_le_norm_eulerFactor {c : ℂ} (hc : ‖c‖ = 1) {b : ℝ} (hb : Real.log b ≠ 0)
    {s : ℂ} (hfar : ∀ n : ℤ, eulerIsolRadius b / 2 ≤ ‖s - eulerZero c b n‖) :
    eulerOffZeroBound b ≤ ‖eulerFactor c b s‖ := by
  set θ := s.im * Real.log b + Complex.arg c
  set n : ℤ := round (θ / (2 * Real.pi))
  set w : ℂ := (s - eulerZero c b n) * (Real.log b : ℂ)
  have hexp_eq : Complex.exp (s * (Real.log b : ℂ) + (Complex.arg c : ℂ) * Complex.I) =
      Complex.exp w := by
    have hdiff : s * (Real.log b : ℂ) + (Complex.arg c : ℂ) * Complex.I - w =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      simp only [w, eulerZero_def, phaseShift_def]
      have hlog : (Real.log b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
      push_cast
      field_simp [hlog]
      ring
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n, by linear_combination hdiff⟩
  rw [eulerFactor_eq_one_sub_exp hc, hexp_eq]
  have him_eq : w.im = θ - (n : ℝ) * (2 * Real.pi) := by
    simp only [w, θ, Complex.mul_im, Complex.sub_re, eulerZero_re, sub_zero,
      Complex.ofReal_im, mul_zero, Complex.sub_im, eulerZero_im, phaseShift_def,
      Complex.ofReal_re]
    field_simp [hb]
    ring
  have him_le : |w.im| ≤ Real.pi := by
    rw [him_eq]
    have hround : |θ / (2 * Real.pi) - (n : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hmul := mul_le_mul_of_nonneg_left hround h2pi.le
    have hlhs : 2 * Real.pi * |θ / (2 * Real.pi) - (n : ℝ)| = |θ - (n : ℝ) * (2 * Real.pi)| := by
      have heq : 2 * Real.pi * (θ / (2 * Real.pi) - (n : ℝ)) = θ - (n : ℝ) * (2 * Real.pi) := by
        field_simp [h2pi.ne']
      rw [← heq, abs_mul, abs_of_pos h2pi]
    linarith
  set δ := eulerIsolRadius b / 2 * |Real.log b|
  have hδ0 : 0 < δ := mul_pos (half_pos (eulerIsolRadius_pos hb)) (abs_pos.mpr hb)
  have hδpi : δ ≤ Real.pi := by
    have h1 := eulerIsolRadius_le_quarter_period (b := b)
    have habs : 0 < |Real.log b| := abs_pos.mpr hb
    have h4 : δ ≤ Real.pi / 4 := by
      calc δ = eulerIsolRadius b / 2 * |Real.log b| := rfl
        _ ≤ (Real.pi / (2 * |Real.log b|)) / 2 * |Real.log b| := by gcongr
        _ = Real.pi / 4 := by field_simp [habs.ne']; ring
    linarith [Real.pi_pos]
  have hnorm_w : δ ≤ ‖w‖ := by
    simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hfar n) (abs_nonneg _)
  exact lower_bound_norm_one_sub_exp hδ0 hδpi him_le hnorm_w

/-! ### Exact single-factor division in `AnalyticSchwartz` -/

/-- Multiplication by a single Euler factor `1 - c * exp (s * log b)` as a continuous linear
operator on `AnalyticSchwartz`. -/
def eulerFactorCLM (c : ℂ) (b : ℝ) :
    PaperLib.AnalyticSchwartz →L[ℂ] PaperLib.AnalyticSchwartz :=
  mulVerticalBounded (eulerFactor c b) (differentiable_eulerFactor c b)
    (isBoundedOnStrips_eulerFactor c b)

@[simp, grind =]
theorem eulerFactorCLM_apply (c : ℂ) (b : ℝ) (f : PaperLib.AnalyticSchwartz) (s : ℂ) :
    eulerFactorCLM c b f s = eulerFactor c b s * f s :=
  mulVerticalBounded_apply (eulerFactor c b) (differentiable_eulerFactor c b)
    (isBoundedOnStrips_eulerFactor c b) f s

/-- Pointwise function `f(s) / (1 - c * exp(s * log b))`, filled in by `deriv f s / (-log b)` at
the zeros of `eulerFactor c b`. -/
def divEulerFactorFun (c : ℂ) (b : ℝ) (f : PaperLib.AnalyticSchwartz) (s : ℂ) : ℂ :=
  if eulerFactor c b s = 0 then deriv (f : ℂ → ℂ) s / (-(Real.log b : ℂ))
  else f s / eulerFactor c b s

/-- On `ball (eulerZero c b n) (eulerIsolRadius b)`, `divEulerFactorFun c b f` coincides with
`dslope f z₀ / dslope (eulerFactor c b) z₀`, proving entirety at every zero! -/
private lemma divEulerFactorFun_eq_dslope_div {c : ℂ} (hc : ‖c‖ = 1) {b : ℝ} (hb : Real.log b ≠ 0)
    (f : PaperLib.AnalyticSchwartz) (hf : ∀ n : ℤ, f (eulerZero c b n) = 0) (n : ℤ) {s : ℂ}
    (hs : s ∈ ball (eulerZero c b n) (eulerIsolRadius b)) :
    divEulerFactorFun c b f s =
      dslope (f : ℂ → ℂ) (eulerZero c b n) s /
        dslope (eulerFactor c b) (eulerZero c b n) s := by
  set z₀ := eulerZero c b n
  by_cases hsz : s = z₀
  · subst hsz
    have hz0 : eulerFactor c b z₀ = 0 := eulerFactor_eulerZero hc hb n
    simp only [divEulerFactorFun, hz0, ite_true, dslope_same,
      deriv_eulerFactor_eq_neg_log_of_zero hz0]
  · have hne_ef : eulerFactor c b s ≠ 0 := by
      intro h0
      obtain ⟨k, rfl⟩ := (eulerFactor_eq_zero_iff hc hb s).mp h0
      have hkn : k ≠ n := fun h ↦ hsz (congrArg (eulerZero c b) h)
      have hdist : 2 * Real.pi / |Real.log b| ≤ ‖eulerZero c b k - z₀‖ := by
        rw [norm_eulerZero_sub_eulerZero c b k n]
        have h1 : (1 : ℝ) ≤ |(k : ℝ) - (n : ℝ)| := by
          have : (1 : ℤ) ≤ |k - n| := Int.one_le_abs (sub_ne_zero.mpr hkn)
          exact_mod_cast this
        calc 2 * Real.pi / |Real.log b|
            = 2 * Real.pi * 1 / |Real.log b| := by ring
          _ ≤ 2 * Real.pi * |(k : ℝ) - (n : ℝ)| / |Real.log b| := by gcongr
      rw [mem_ball, dist_eq_norm] at hs
      have hle := eulerIsolRadius_le_quarter_period (b := b)
      have hpos : 0 < Real.pi / |Real.log b| := div_pos Real.pi_pos (abs_pos.mpr hb)
      have hhalf : Real.pi / (2 * |Real.log b|) = (1 / 2) * (Real.pi / |Real.log b|) := by ring
      have htwo : 2 * Real.pi / |Real.log b| = 2 * (Real.pi / |Real.log b|) := by ring
      linarith
    simp only [divEulerFactorFun, hne_ef, ite_false]
    rw [dslope_of_ne _ hsz, dslope_of_ne _ hsz, slope_def_field, slope_def_field,
      hf n, eulerFactor_eulerZero hc hb n, sub_zero, sub_zero]
    have hsub : s - z₀ ≠ 0 := sub_ne_zero.mpr hsz
    field_simp [hsub]

/-- `divEulerFactorFun c b f` is entire whenever `f` vanishes at every zero of `eulerFactor c b`. -/
theorem differentiable_divEulerFactorFun {c : ℂ} (hc : ‖c‖ = 1) {b : ℝ} (hb : Real.log b ≠ 0)
    (f : PaperLib.AnalyticSchwartz) (hf : ∀ n : ℤ, f (eulerZero c b n) = 0) :
    Differentiable ℂ (divEulerFactorFun c b f) := by
  intro s
  by_cases hs : eulerFactor c b s = 0
  · obtain ⟨n, rfl⟩ := (eulerFactor_eq_zero_iff hc hb s).mp hs
    set z₀ := eulerZero c b n
    have hball_mem : ball z₀ (eulerIsolRadius b) ∈ 𝓝 z₀ :=
      ball_mem_nhds z₀ (eulerIsolRadius_pos hb)
    have hcongr : divEulerFactorFun c b f =ᶠ[𝓝 z₀]
        fun w ↦ dslope (f : ℂ → ℂ) z₀ w / dslope (eulerFactor c b) z₀ w :=
      Filter.eventually_of_mem hball_mem fun w hw ↦
        divEulerFactorFun_eq_dslope_div hc hb f hf n hw
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hcongr
    have hd1 : DifferentiableAt ℂ (dslope (f : ℂ → ℂ) z₀) z₀ :=
      ((Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (mem_univ z₀))).mpr
        f.differentiable.differentiableOn).differentiableAt (isOpen_univ.mem_nhds (mem_univ z₀))
    have hd2 : DifferentiableAt ℂ (dslope (eulerFactor c b) z₀) z₀ :=
      ((Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (mem_univ z₀))).mpr
        (differentiable_eulerFactor c b).differentiableOn).differentiableAt
          (isOpen_univ.mem_nhds (mem_univ z₀))
    have hne : dslope (eulerFactor c b) z₀ z₀ ≠ 0 := by
      rw [dslope_same, deriv_eulerFactor_eq_neg_log_of_zero (eulerFactor_eulerZero hc hb n)]
      exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hb)
    exact hd1.div hd2 hne
  · have hopen : IsOpen {w : ℂ | eulerFactor c b w ≠ 0} :=
      isOpen_ne.preimage (differentiable_eulerFactor c b).continuous
    have hcongr : divEulerFactorFun c b f =ᶠ[𝓝 s] fun w ↦ f w / eulerFactor c b w :=
      Filter.eventually_of_mem (hopen.mem_nhds hs) fun w (hw : eulerFactor c b w ≠ 0) ↦ by
        simp only [divEulerFactorFun, hw, ite_false]
    exact (f.differentiable s |>.div (differentiable_eulerFactor c b s) hs).congr_of_eventuallyEq
      hcongr

/-- Uniform strip bound for `divEulerFactorFun c b f`. -/
theorem norm_divEulerFactorFun_strip_bound {c : ℂ} (hc : ‖c‖ = 1) {b : ℝ} (hb : Real.log b ≠ 0)
    (f : PaperLib.AnalyticSchwartz) (hf : ∀ n : ℤ, f (eulerZero c b n) = 0)
    (R m : ℕ) {s : ℂ} (hs : s ∈ closedStrip (R : ℝ)) :
    (1 + ‖s‖) ^ m * ‖divEulerFactorFun c b f s‖ ≤
      (eulerOffZeroBound b)⁻¹ * 3 ^ m * seminorm (R + 2, m) f := by
  have hη : 0 < eulerOffZeroBound b := eulerOffZeroBound_pos hb
  have hr₀ : 0 < eulerIsolRadius b := eulerIsolRadius_pos hb
  have hr1 : eulerIsolRadius b ≤ 1 := eulerIsolRadius_le_one b
  by_cases hfar : ∀ n : ℤ, eulerIsolRadius b / 2 ≤ ‖s - eulerZero c b n‖
  · have hlb : eulerOffZeroBound b ≤ ‖eulerFactor c b s‖ :=
      eulerOffZeroBound_le_norm_eulerFactor hc hb hfar
    have hne : eulerFactor c b s ≠ 0 := norm_pos_iff.mp (hη.trans_le hlb)
    simp only [divEulerFactorFun, hne, ite_false, norm_div]
    have hdiv : ‖f s‖ / ‖eulerFactor c b s‖ ≤ (eulerOffZeroBound b)⁻¹ * ‖f s‖ := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hη hlb) (norm_nonneg _)
    have hmono : seminorm (R, m) f ≤ seminorm (R + 2, m) f :=
      seminorm_mono (Nat.le_add_right R 2) le_rfl f
    have h13 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    calc (1 + ‖s‖) ^ m * (‖f s‖ / ‖eulerFactor c b s‖)
        ≤ (1 + ‖s‖) ^ m * ((eulerOffZeroBound b)⁻¹ * ‖f s‖) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (eulerOffZeroBound b)⁻¹ * ((1 + ‖s‖) ^ m * ‖f s‖) := by ring
      _ ≤ (eulerOffZeroBound b)⁻¹ * seminorm (R, m) f :=
          mul_le_mul_of_nonneg_left (mul_norm_le_seminorm R m f hs) (inv_nonneg.mpr hη.le)
      _ ≤ (eulerOffZeroBound b)⁻¹ * seminorm (R + 2, m) f :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hη.le)
      _ ≤ (eulerOffZeroBound b)⁻¹ * (3 ^ m * seminorm (R + 2, m) f) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (apply_nonneg _ _) h13)
            (inv_nonneg.mpr hη.le)
      _ = (eulerOffZeroBound b)⁻¹ * 3 ^ m * seminorm (R + 2, m) f := by ring
  · push Not at hfar
    obtain ⟨n₀, hn₀⟩ := hfar
    set z₀ := eulerZero c b n₀
    have hsph_far : ∀ w ∈ sphere z₀ (eulerIsolRadius b),
        ∀ k : ℤ, eulerIsolRadius b / 2 ≤ ‖w - eulerZero c b k‖ := by
      intro w hw k
      rw [mem_sphere_iff_norm] at hw
      by_cases hkn : k = n₀
      · subst hkn; linarith
      · have hsep : 2 * Real.pi / |Real.log b| ≤ ‖eulerZero c b k - z₀‖ := by
          rw [norm_eulerZero_sub_eulerZero c b k n₀]
          have h1 : (1 : ℝ) ≤ |(k : ℝ) - (n₀ : ℝ)| := by
            have : (1 : ℤ) ≤ |k - n₀| := Int.one_le_abs (sub_ne_zero.mpr hkn)
            exact_mod_cast this
          calc 2 * Real.pi / |Real.log b|
              = 2 * Real.pi * 1 / |Real.log b| := by ring
            _ ≤ 2 * Real.pi * |(k : ℝ) - (n₀ : ℝ)| / |Real.log b| := by gcongr
        have h4r : 4 * eulerIsolRadius b ≤ 2 * Real.pi / |Real.log b| := by
          have h1 := eulerIsolRadius_le_quarter_period (b := b)
          have h2 : 4 * (Real.pi / (2 * |Real.log b|)) = 2 * Real.pi / |Real.log b| := by ring
          linarith
        have htri : ‖eulerZero c b k - z₀‖ ≤ ‖w - eulerZero c b k‖ + ‖w - z₀‖ := by
          have := norm_add_le (eulerZero c b k - w) (w - z₀)
          rw [sub_add_sub_cancel, norm_sub_rev (eulerZero c b k) w] at this
          exact this
        linarith
    have hsph : ∀ w ∈ sphere z₀ (eulerIsolRadius b),
        ‖divEulerFactorFun c b f w‖ ≤
          ((eulerOffZeroBound b)⁻¹ * 3 ^ m * seminorm (R + 2, m) f) / (1 + ‖s‖) ^ m := by
      intro w hw
      have hlb := eulerOffZeroBound_le_norm_eulerFactor hc hb (hsph_far w hw)
      have hne : eulerFactor c b w ≠ 0 := norm_pos_iff.mp (hη.trans_le hlb)
      simp only [divEulerFactorFun, hne, ite_false, norm_div]
      rw [mem_sphere_iff_norm] at hw
      have hws : ‖w - s‖ ≤ 2 := by
        calc ‖w - s‖ = ‖(w - z₀) - (s - z₀)‖ := by ring_nf
          _ ≤ ‖w - z₀‖ + ‖s - z₀‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by linarith
          _ = 2 := by norm_num
      have hw_strip : w ∈ closedStrip ((R + 2 : ℕ) : ℝ) := by
        rw [mem_closedStrip_iff]
        have hre_abs : |w.re - s.re| ≤ ‖w - s‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s)
        have htri : |w.re| ≤ |w.re - s.re| + |s.re| := by
          simpa [sub_add_cancel] using abs_add_le (w.re - s.re) s.re
        push_cast
        linarith [mem_closedStrip_iff.mp hs]
      have h1s : 1 + ‖s‖ ≤ 3 * (1 + ‖w‖) := by
        have htri : ‖s‖ ≤ ‖w‖ + 2 := by
          have h1 := norm_add_le (s - w) w
          rw [sub_add_cancel, norm_sub_rev] at h1
          linarith
        linarith [norm_nonneg w]
      have hpow : (1 + ‖s‖) ^ m ≤ 3 ^ m * (1 + ‖w‖) ^ m := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h1s m
      rw [le_div_iff₀ (by positivity)]
      calc ‖f w‖ / ‖eulerFactor c b w‖ * (1 + ‖s‖) ^ m
          ≤ ((eulerOffZeroBound b)⁻¹ * ‖f w‖) * (3 ^ m * (1 + ‖w‖) ^ m) := by
            refine mul_le_mul ?_ hpow (by positivity) (by positivity)
            rw [div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_right (inv_anti₀ hη hlb) (norm_nonneg _)
        _ = (eulerOffZeroBound b)⁻¹ * 3 ^ m * ((1 + ‖w‖) ^ m * ‖f w‖) := by ring
        _ ≤ (eulerOffZeroBound b)⁻¹ * 3 ^ m * seminorm (R + 2, m) f :=
            mul_le_mul_of_nonneg_left (mul_norm_le_seminorm (R + 2) m f hw_strip) (by positivity)
    have hmax : ‖divEulerFactorFun c b f s‖ ≤
        ((eulerOffZeroBound b)⁻¹ * 3 ^ m * seminorm (R + 2, m) f) / (1 + ‖s‖) ^ m := by
      have hball_mem : s ∈ closure (ball z₀ (eulerIsolRadius b)) := by
        rw [closure_ball z₀ hr₀.ne', mem_closedBall, dist_eq_norm]
        linarith
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball z₀ (eulerIsolRadius b))
        isBounded_ball
        (differentiable_divEulerFactorFun hc hb f hf).differentiableOn.diffContOnCl
        (fun w hw ↦ hsph w ?_) hball_mem
      rw [frontier_ball z₀ hr₀.ne'] at hw
      exact hw
    have hpos : 0 < (1 + ‖s‖) ^ m := by positivity
    have hmul := (le_div_iff₀ hpos).mp hmax
    linarith

/-- Exact division by `eulerFactor c b` in `AnalyticSchwartz` when `f` vanishes on all zeros
`eulerZero c b n`. -/
def divEulerFactor {c : ℂ} (hc : ‖c‖ = 1) {b : ℝ} (hb : Real.log b ≠ 0)
    (f : PaperLib.AnalyticSchwartz) (hf : ∀ n : ℤ, f (eulerZero c b n) = 0) :
    PaperLib.AnalyticSchwartz where
  toFun := divEulerFactorFun c b f
  differentiable' := differentiable_divEulerFactorFun hc hb f hf
  rapidDecay' := fun R m ↦
    ⟨(eulerOffZeroBound b)⁻¹ * 3 ^ m * seminorm (R + 2, m) f,
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (eulerOffZeroBound_pos hb).le) (by positivity))
        (apply_nonneg _ _),
      fun _ hs ↦ norm_divEulerFactorFun_strip_bound hc hb f hf R m hs⟩

@[simp]
theorem eulerFactorCLM_divEulerFactor {c : ℂ} (hc : ‖c‖ = 1) {b : ℝ} (hb : Real.log b ≠ 0)
    (f : PaperLib.AnalyticSchwartz) (hf : ∀ n : ℤ, f (eulerZero c b n) = 0) :
    eulerFactorCLM c b (divEulerFactor hc hb f hf) = f := by
  ext s
  rw [eulerFactorCLM_apply]
  change eulerFactor c b s * divEulerFactorFun c b f s = f s
  by_cases h0 : eulerFactor c b s = 0
  · obtain ⟨n, rfl⟩ := (eulerFactor_eq_zero_iff hc hb s).mp h0
    rw [h0, zero_mul, hf n]
  · simp only [divEulerFactorFun, h0, ite_false]
    exact mul_div_cancel₀ (f s) h0

/-- Quantitative strip seminorm bound for `divEulerFactor`. -/
theorem seminorm_divEulerFactor_le {c : ℂ} (hc : ‖c‖ = 1) {b : ℝ} (hb : Real.log b ≠ 0)
    (f : PaperLib.AnalyticSchwartz) (hf : ∀ n : ℤ, f (eulerZero c b n) = 0) (R m : ℕ) :
    seminorm (R, m) (divEulerFactor hc hb f hf) ≤
      (eulerOffZeroBound b)⁻¹ * 3 ^ m * seminorm (R + 2, m) f := by
  rw [seminorm_le_iff]
  intro s hs
  exact norm_divEulerFactorFun_strip_bound hc hb f hf R m hs

/-- `eulerFactorCLM c b` is injective whenever `Real.log b ≠ 0` (since `eulerFactor c b` vanishes
only on `i ℝ`, so `f s = 0` for all `s` with `s.re ≠ 0`, hence everywhere by continuity). -/
theorem eulerFactorCLM_injective {c : ℂ} (hc : ‖c‖ = 1) {b : ℝ} (hb : Real.log b ≠ 0) :
    Function.Injective (eulerFactorCLM c b) := by
  intro f₁ f₂ h
  have hsub : eulerFactorCLM c b (f₁ - f₂) = 0 := by
    rw [map_sub, h, sub_self]
  suffices h0 : f₁ - f₂ = 0 from sub_eq_zero.mp h0
  ext s
  have hcont : Continuous (fun w : ℂ ↦ (f₁ - f₂) w) := (f₁ - f₂).continuous
  have hzero_off : ∀ w : ℂ, w.re ≠ 0 → (f₁ - f₂) w = 0 := by
    intro w hw
    have hef : eulerFactor c b w ≠ 0 :=
      fun h0 ↦ hw (re_eq_zero_of_eulerFactor_eq_zero hc hb h0)
    have hmul : eulerFactor c b w * (f₁ - f₂) w = 0 := by
      have h1 := DFunLike.congr_fun hsub w
      rw [eulerFactorCLM_apply, zero_apply] at h1
      exact h1
    exact (mul_eq_zero.mp hmul).resolve_left hef
  have htend : Tendsto (fun n : ℕ ↦ s + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 s) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h1
  have htend_val := (hcont.tendsto s).comp htend
  have hev : ∀ᶠ n : ℕ in atTop, (f₁ - f₂) (s + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) = 0 := by
    by_cases hs0 : s.re = 0
    · refine Eventually.of_forall fun n ↦ hzero_off _ ?_
      simp only [Complex.add_re, hs0, zero_add, Complex.ofReal_re]
      positivity
    · obtain ⟨N, hN⟩ := exists_nat_gt (1 / |s.re|)
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ hzero_off _ ?_⟩
      simp only [Complex.add_re, Complex.ofReal_re]
      have hsmall : 1 / ((n : ℝ) + 1) < |s.re| := by
        have hpos : 0 < |s.re| := abs_pos.mpr hs0
        have h1 : 1 / |s.re| < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hpos).mp h1
        linarith
      intro heq
      have : |s.re| = 1 / ((n : ℝ) + 1) := by
        have : s.re = -(1 / ((n : ℝ) + 1)) := by linarith
        rw [this, abs_neg, abs_of_pos (by positivity)]
      linarith
  exact tendsto_nhds_unique htend_val (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-! ### Multi-factor division theorem, closed range, and injectivity -/

/-- Clean helper: `iteratedDeriv (m + 1) ((· - z₀) * g) z₀ = (m + 1) * iteratedDeriv m g z₀`. -/
private lemma iteratedDeriv_sub_mul_at {g : ℂ → ℂ} (hg : Differentiable ℂ g) (z₀ : ℂ) (m : ℕ) :
    iteratedDeriv (m + 1) (fun s ↦ (s - z₀) * g s) z₀ =
      ((m + 1 : ℕ) : ℂ) * iteratedDeriv m g z₀ := by
  have h1 : ContDiffAt ℂ (m + 1) (fun s : ℂ ↦ s - z₀) z₀ :=
    (contDiff_id.sub contDiff_const).contDiffAt
  have heq : (fun s ↦ (s - z₀) * g s) = (fun s ↦ s - z₀) * g := rfl
  rw [heq, iteratedDeriv_mul h1 hg.contDiff.contDiffAt]
  have hd_sub : ∀ k, iteratedDeriv k (fun s : ℂ ↦ s - z₀) z₀ =
      if k = 1 then 1 else 0 := fun k ↦ by
    cases k with
    | zero => simp
    | succ k' =>
      cases k' with
      | zero =>
        simp only [zero_add, ite_true, iteratedDeriv_one]
        exact ((hasDerivAt_id z₀).sub_const z₀).deriv
      | succ k'' =>
        have hne1 : k'' + 2 ≠ 1 := by omega
        simp only [show k'' + 1 + 1 = k'' + 2 from rfl, hne1, ite_false]
        rw [iteratedDeriv_succ']
        have hd : deriv (fun s : ℂ ↦ s - z₀) = fun _ ↦ (1 : ℂ) := by
          ext w; exact ((hasDerivAt_id w).sub_const z₀).deriv
        simp [hd, iteratedDeriv_const]
  rw [Finset.sum_eq_single 1]
  · simp [hd_sub 1, Nat.choose_one_right]
  · intro k _ hk1
    simp [hd_sub k, hk1]
  · intro h1
    exact absurd (Finset.mem_range.mpr (show 1 < m + 1 + 1 by omega)) h1

/-- Equivalence between vanishing of all derivatives of order `< M` at `z₀` and
`M ≤ analyticOrderAt f z₀` for `f : AnalyticSchwartz`. -/
theorem le_analyticOrderAt_iff_forall_iteratedDeriv_eq_zero (f : PaperLib.AnalyticSchwartz)
    (z₀ : ℂ) (M : ℕ) :
    (M : ℕ∞) ≤ analyticOrderAt (f : ℂ → ℂ) z₀ ↔
      ∀ m < M, iteratedDeriv m (f : ℂ → ℂ) z₀ = 0 := by
  constructor
  · intro hM m hm
    exact iteratedDeriv_eq_zero_of_lt_analyticOrderAt f
      (lt_of_lt_of_le (by exact_mod_cast hm) hM)
  · intro hall
    induction M generalizing f with
    | zero => simp
    | succ M ih =>
      have hf0 : f z₀ = 0 := by
        simpa using hall 0 (Nat.zero_lt_succ M)
      let g := divSubOne f z₀ hf0
      have hord_f : 1 + analyticOrderAt (g : ℂ → ℂ) z₀ = analyticOrderAt (f : ℂ → ℂ) z₀ :=
        analyticOrderAt_divSubOne f z₀ hf0
      rw [← hord_f]
      have hg_le : (M : ℕ∞) ≤ analyticOrderAt (g : ℂ → ℂ) z₀ := by
        apply ih g
        intro m hm
        have hmul_eq : (f : ℂ → ℂ) = fun s ↦ (s - z₀) * g s := by
          ext s; exact (mul_sub_divSubOne f z₀ hf0 s).symm
        have hfm : iteratedDeriv (m + 1) (f : ℂ → ℂ) z₀ = 0 :=
          hall (m + 1) (Nat.succ_lt_succ hm)
        have hleib := iteratedDeriv_sub_mul_at g.differentiable z₀ m
        rw [← hmul_eq, hfm] at hleib
        have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        exact (mul_eq_zero.mp hleib.symm).resolve_left hm_ne
      have : ((M + 1 : ℕ) : ℕ∞) = 1 + (M : ℕ∞) := by push_cast; ring
      rw [this]
      exact add_le_add_right hg_le 1

/-- Multi-factor division characterization: for any finite family `(c, b)` with `‖c k‖ = 1` and
`Real.log (b k) ≠ 0`, an element `f : AnalyticSchwartz` lies in `range (eulerProdCLM c b)` iff
`derivEvalCLM z₀ m f = 0` for every `z₀ : ℂ` and every `m < eulerMultiplicity c b z₀`. -/
theorem mem_range_eulerProdCLM_iff {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0) (f : PaperLib.AnalyticSchwartz) :
    f ∈ LinearMap.range (eulerProdCLM c b).toLinearMap ↔
      ∀ z₀ : ℂ, ∀ m < eulerMultiplicity c b z₀, derivEvalCLM z₀ m f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ z₀ m hm
    rw [derivEvalCLM_apply]
    apply iteratedDeriv_eq_zero_of_lt_analyticOrderAt
    change (m : ℕ∞) <
      analyticOrderAt ((eulerProdCLM c b g : PaperLib.AnalyticSchwartz) : ℂ → ℂ) z₀
    have heq : ((eulerProdCLM c b g : PaperLib.AnalyticSchwartz) : ℂ → ℂ) =
        eulerProd c b * (g : ℂ → ℂ) := by
      ext s; exact eulerProdCLM_apply c b g s
    rw [heq, analyticOrderAt_mul ((differentiable_eulerProd c b).analyticAt z₀) (g.analyticAt z₀),
      analyticOrderAt_eulerProd hb z₀]
    exact lt_of_lt_of_le (by exact_mod_cast hm) le_self_add
  · induction N generalizing f with
    | zero =>
      intro _
      refine ⟨f, ?_⟩
      ext s
      simp [eulerProdCLM_apply, eulerProd_def]
    | succ N ih =>
      intro hall
      have h0_zero : ∀ n : ℤ, f (eulerZero (c 0) (b 0) n) = 0 := by
        intro n
        have hmult : 0 < eulerMultiplicity c b (eulerZero (c 0) (b 0) n) :=
          (eulerMultiplicity_pos_iff c b _).mpr ⟨0, eulerFactor_eulerZero (hc 0) (hb 0) n⟩
        simpa [derivEvalCLM_apply] using hall (eulerZero (c 0) (b 0) n) 0 hmult
      let f₁ : PaperLib.AnalyticSchwartz := divEulerFactor (hc 0) (hb 0) f h0_zero
      have hf_eq : eulerFactorCLM (c 0) (b 0) f₁ = f :=
        eulerFactorCLM_divEulerFactor (hc 0) (hb 0) f h0_zero
      let c' : Fin N → ℂ := fun k ↦ c k.succ
      let b' : Fin N → ℝ := fun k ↦ b k.succ
      have hf₁_vanish : ∀ z₀ : ℂ, ∀ m < eulerMultiplicity c' b' z₀, derivEvalCLM z₀ m f₁ = 0 := by
        intro z₀ m hm
        rw [derivEvalCLM_apply]
        apply iteratedDeriv_eq_zero_of_lt_analyticOrderAt
        have hmult_split : eulerMultiplicity c b z₀ =
            (if eulerFactor (c 0) (b 0) z₀ = 0 then 1 else 0) + eulerMultiplicity c' b' z₀ := by
          rw [eulerMultiplicity_eq_sum, eulerMultiplicity_eq_sum, Fin.sum_univ_succ]
        have hord_f : ((eulerMultiplicity c b z₀ : ℕ) : ℕ∞) ≤
            analyticOrderAt (f : ℂ → ℂ) z₀ :=
          (le_analyticOrderAt_iff_forall_iteratedDeriv_eq_zero f z₀ _).mpr
            fun k hk ↦ by rw [← derivEvalCLM_apply]; exact hall z₀ k hk
        have hprod_eq : (f : ℂ → ℂ) = eulerFactor (c 0) (b 0) * (f₁ : ℂ → ℂ) := by
          ext s; rw [Pi.mul_apply, ← eulerFactorCLM_apply, hf_eq]
        have hord_mul : analyticOrderAt (f : ℂ → ℂ) z₀ =
            analyticOrderAt (eulerFactor (c 0) (b 0)) z₀ + analyticOrderAt (f₁ : ℂ → ℂ) z₀ := by
          rw [hprod_eq]
          exact analyticOrderAt_mul ((differentiable_eulerFactor (c 0) (b 0)).analyticAt z₀)
            (f₁.analyticAt z₀)
        have hord_0 : analyticOrderAt (eulerFactor (c 0) (b 0)) z₀ =
            ((if eulerFactor (c 0) (b 0) z₀ = 0 then 1 else 0 : ℕ) : ℕ∞) := by
          split_ifs with h0
          · simpa using analyticOrderAt_eulerFactor_of_zero (hb 0) h0
          · simpa using analyticOrderAt_eulerFactor_of_ne_zero h0
        rw [hord_mul, hord_0, hmult_split, Nat.cast_add] at hord_f
        have hne_top : ((if eulerFactor (c 0) (b 0) z₀ = 0 then 1 else 0 : ℕ) : ℕ∞) ≠ ⊤ :=
          ENat.natCast_ne_top _
        have hord_f₁ : ((eulerMultiplicity c' b' z₀ : ℕ) : ℕ∞) ≤
            analyticOrderAt (f₁ : ℂ → ℂ) z₀ :=
          (WithTop.add_le_add_iff_left hne_top).mp hord_f
        exact lt_of_lt_of_le (by exact_mod_cast hm) hord_f₁
      obtain ⟨g, hg⟩ := ih (fun k ↦ hc k.succ) (fun k ↦ hb k.succ) f₁ hf₁_vanish
      refine ⟨g, ?_⟩
      ext s
      have hs1 := DFunLike.congr_fun hf_eq s
      have hs2 := DFunLike.congr_fun hg s
      simp only [ContinuousLinearMap.coe_coe, eulerProdCLM_apply, eulerFactorCLM_apply,
        eulerProd_def, Fin.prod_univ_succ] at hs1 hs2 ⊢
      rw [← hs1, ← hs2]
      ring

/-- The range of `eulerProdCLM c b` is a **closed** submodule of `AnalyticSchwartz`
(being the intersection of kernels of the continuous linear functionals `derivEvalCLM z₀ m`). -/
theorem isClosed_range_eulerProdCLM {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0) :
    IsClosed (LinearMap.range (eulerProdCLM c b).toLinearMap : Set PaperLib.AnalyticSchwartz) := by
  have heq : (LinearMap.range (eulerProdCLM c b).toLinearMap : Set PaperLib.AnalyticSchwartz) =
      ⋂ (z₀ : ℂ) (m : ℕ) (_ : m < eulerMultiplicity c b z₀),
        (derivEvalCLM z₀ m) ⁻¹' {0} := by
    ext f
    simp only [SetLike.mem_coe, mem_range_eulerProdCLM_iff hc hb, mem_iInter, mem_preimage,
      mem_singleton_iff]
  rw [heq]
  exact isClosed_iInter fun z₀ ↦ isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (derivEvalCLM z₀ m).continuous

/-- `eulerProdCLM c b` is injective whenever `‖c k‖ = 1` and `Real.log (b k) ≠ 0` for all `k`. -/
theorem eulerProdCLM_injective {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0) :
    Function.Injective (eulerProdCLM c b) := by
  induction N with
  | zero =>
    intro f₁ f₂ h
    ext s
    have hs := DFunLike.congr_fun h s
    simpa [eulerProdCLM_apply, eulerProd_def] using hs
  | succ N ih =>
    intro f₁ f₂ h
    have hfac : eulerFactorCLM (c 0) (b 0) (eulerProdCLM (fun k : Fin N ↦ c k.succ)
        (fun k : Fin N ↦ b k.succ) f₁) =
      eulerFactorCLM (c 0) (b 0) (eulerProdCLM (fun k : Fin N ↦ c k.succ)
        (fun k : Fin N ↦ b k.succ) f₂) := by
      ext s
      have hs := DFunLike.congr_fun h s
      simp only [eulerFactorCLM_apply, eulerProdCLM_apply, eulerProd_def,
        Fin.prod_univ_succ] at hs ⊢
      simpa [mul_assoc] using hs
    exact ih (fun k ↦ hc k.succ) (fun k ↦ hb k.succ)
      (eulerFactorCLM_injective (hc 0) (hb 0) hfac)

/-! ### Diophantine separation and polynomial lower bounds on leading Taylor coefficients -/

/-- **Diophantine separation** of the zero sets of `eulerFactor (c k) (b k)`:
there exist `C > 0` and an exponent `κ : ℕ` such that any two distinct zeros `z₁` of factor `k`
and `z₂` of factor `l` satisfy `C / (1 + ‖z₁‖) ^ κ ≤ ‖z₁ - z₂‖`. -/
def IsDiophantineSeparated {N : ℕ} (c : Fin N → ℂ) (b : Fin N → ℝ) : Prop :=
  ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    ∀ (k l : Fin N) (m n : ℤ),
      eulerZero (c k) (b k) m ≠ eulerZero (c l) (b l) n →
        C / (1 + ‖eulerZero (c k) (b k) m‖) ^ κ ≤
          ‖eulerZero (c k) (b k) m - eulerZero (c l) (b l) n‖

theorem isDiophantineSeparated_def {N : ℕ} (c : Fin N → ℂ) (b : Fin N → ℝ) :
    IsDiophantineSeparated c b =
      ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
        ∀ (k l : Fin N) (m n : ℤ),
          eulerZero (c k) (b k) m ≠ eulerZero (c l) (b l) n →
            C / (1 + ‖eulerZero (c k) (b k) m‖) ^ κ ≤
              ‖eulerZero (c k) (b k) m - eulerZero (c l) (b l) n‖ := rfl

/-- Under `IsDiophantineSeparated c b`, for any zero `z₀` of factor `k` that is NOT a zero of
factor `l`, `‖eulerFactor (c l) (b l) z₀‖` is bounded below by `C' / (1 + ‖z₀‖) ^ κ`. -/
theorem norm_eulerFactor_ge_of_diophantine {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ j, ‖c j‖ = 1) (hb : ∀ j, Real.log (b j) ≠ 0)
    {C : ℝ} {κ : ℕ}
    (hsep : ∀ (k l : Fin N) (m n : ℤ),
      eulerZero (c k) (b k) m ≠ eulerZero (c l) (b l) n →
        C / (1 + ‖eulerZero (c k) (b k) m‖) ^ κ ≤
          ‖eulerZero (c k) (b k) m - eulerZero (c l) (b l) n‖)
    {k l : Fin N} {m : ℤ}
    (hne : eulerFactor (c l) (b l) (eulerZero (c k) (b k) m) ≠ 0) :
    (2 / Real.pi * |Real.log (b l)| * C) / (1 + ‖eulerZero (c k) (b k) m‖) ^ κ ≤
      ‖eulerFactor (c l) (b l) (eulerZero (c k) (b k) m)‖ := by
  set z₀ := eulerZero (c k) (b k) m
  set θ := z₀.im * Real.log (b l) + Complex.arg (c l)
  set n : ℤ := round (θ / (2 * Real.pi))
  set α : ℝ := θ - (n : ℝ) * (2 * Real.pi)
  have hα_le : |α| ≤ Real.pi := by
    have hround : |θ / (2 * Real.pi) - (n : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hmul := mul_le_mul_of_nonneg_left hround h2pi.le
    have hlhs : 2 * Real.pi * |θ / (2 * Real.pi) - (n : ℝ)| = |α| := by
      have heq : 2 * Real.pi * (θ / (2 * Real.pi) - (n : ℝ)) = α := by
        simp only [α]; field_simp [h2pi.ne']
      rw [← heq, abs_mul, abs_of_pos h2pi]
    linarith
  have hexp_eq : eulerFactor (c l) (b l) z₀ = 1 - Complex.exp ((α : ℂ) * Complex.I) := by
    rw [eulerFactor_eq_one_sub_exp (hc l)]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨n, ?_⟩
    have hz0_eq : z₀ = (z₀.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [z₀]
    nth_rw 1 [hz0_eq]
    simp only [α, θ]
    push_cast
    ring
  have hdist_eq : |α| = |Real.log (b l)| * ‖z₀ - eulerZero (c l) (b l) n‖ := by
    have hdiff : z₀ - eulerZero (c l) (b l) n = ((α / Real.log (b l) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [z₀]
      · simp only [Complex.sub_im, eulerZero_im, phaseShift_def, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
          add_zero, α, θ]
        field_simp [hb l]
        ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div]
    have habs : |Real.log (b l)| ≠ 0 := (abs_pos.mpr (hb l)).ne'
    field_simp [habs]
  have hne_z : z₀ ≠ eulerZero (c l) (b l) n := by
    intro heq
    exact hne (heq ▸ eulerFactor_eulerZero (hc l) (hb l) n)
  have hsep_n := hsep k l m n hne_z
  rw [hexp_eq]
  calc (2 / Real.pi * |Real.log (b l)| * C) / (1 + ‖z₀‖) ^ κ
      = 2 / Real.pi * |Real.log (b l)| * (C / (1 + ‖z₀‖) ^ κ) := by ring
    _ ≤ 2 / Real.pi * |Real.log (b l)| * ‖z₀ - eulerZero (c l) (b l) n‖ :=
        mul_le_mul_of_nonneg_left hsep_n (by positivity)
    _ = 2 / Real.pi * |α| := by rw [hdist_eq]; ring
    _ ≤ ‖1 - Complex.exp ((α : ℂ) * Complex.I)‖ :=
        two_div_pi_mul_abs_le_norm_one_sub_exp_mul_I hα_le

/-- Exact value of `divSubPow (eulerProdCLM c b (shiftedGaussian z₀)) z₀ M _ z₀` at a zero `z₀`
of multiplicity `M = eulerMultiplicity c b z₀`. -/
theorem divSubPow_eulerProd_shiftedGaussian_self {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (z₀ : ℂ)
    (hle : (eulerMultiplicity c b z₀ : ℕ∞) ≤
      analyticOrderAt (eulerProdCLM c b (shiftedGaussian z₀) : ℂ → ℂ) z₀) :
    divSubPow (eulerProdCLM c b (shiftedGaussian z₀)) z₀ (eulerMultiplicity c b z₀) hle z₀ =
      (∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ eulerFactor (c k) (b k) z₀ = 0),
        (-(Real.log (b k) : ℂ))) *
      (∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ eulerFactor (c k) (b k) z₀ ≠ 0),
        eulerFactor (c k) (b k) z₀) := by
  classical
  set A := Finset.univ.filter (fun k : Fin N ↦ eulerFactor (c k) (b k) z₀ = 0)
  set B := Finset.univ.filter (fun k : Fin N ↦ eulerFactor (c k) (b k) z₀ ≠ 0)
  set M := eulerMultiplicity c b z₀
  have hM : M = A.card := by
    simp only [M, A, eulerMultiplicity_eq_sum, Finset.card_eq_sum_ones, Finset.sum_filter]
  let g := divSubPow (eulerProdCLM c b (shiftedGaussian z₀)) z₀ M hle
  let rhs : ℂ → ℂ := fun s ↦
    (∏ k ∈ A, dslope (eulerFactor (c k) (b k)) z₀ s) *
    (∏ k ∈ B, eulerFactor (c k) (b k) s) * shiftedGaussian z₀ s
  have hcont_g : ContinuousAt (g : ℂ → ℂ) z₀ := g.continuous.continuousAt
  have hcont_rhs : ContinuousAt rhs z₀ := by
    have hA : ContinuousAt (fun s ↦ ∏ k ∈ A, dslope (eulerFactor (c k) (b k)) z₀ s) z₀ :=
      (Finset.analyticAt_fun_prod A fun k _ ↦
        (differentiable_eulerFactor (c k) (b k)).analyticAt z₀ |>.dslope z₀).continuousAt
    have hB : ContinuousAt (fun s ↦ ∏ k ∈ B, eulerFactor (c k) (b k) s) z₀ :=
      (Finset.analyticAt_fun_prod B fun k _ ↦
        (differentiable_eulerFactor (c k) (b k)).analyticAt z₀).continuousAt
    exact (hA.mul hB).mul (shiftedGaussian z₀).continuous.continuousAt
  have heq_ne : ∀ s ≠ z₀, g s = rhs s := fun s hs ↦ by
    have hpow_ne : (s - z₀) ^ M ≠ 0 := pow_ne_zero M (sub_ne_zero.mpr hs)
    apply mul_left_cancel₀ hpow_ne
    rw [mul_pow_sub_divSubPow _ z₀ M hle s, eulerProdCLM_apply, eulerProd_def]
    have hpart : ∏ k : Fin N, eulerFactor (c k) (b k) s =
        (∏ k ∈ A, eulerFactor (c k) (b k) s) * (∏ k ∈ B, eulerFactor (c k) (b k) s) := by
      simpa [A, B] using
        (Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun k : Fin N ↦ eulerFactor (c k) (b k) z₀ = 0)
          (fun k ↦ eulerFactor (c k) (b k) s)).symm
    have hA_eq : ∏ k ∈ A, eulerFactor (c k) (b k) s =
        (s - z₀) ^ A.card * ∏ k ∈ A, dslope (eulerFactor (c k) (b k)) z₀ s := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk0 : eulerFactor (c k) (b k) z₀ = 0 := (Finset.mem_filter.mp hk).2
      simpa [hk0] using (sub_smul_dslope (eulerFactor (c k) (b k)) z₀ s).symm
    rw [hpart, hA_eq, hM]
    simp only [rhs]
    ring
  have hev : (g : ℂ → ℂ) =ᶠ[𝓝[≠] z₀] rhs :=
    eventually_nhdsWithin_of_forall fun s hs ↦ heq_ne s hs
  have hval : g z₀ = rhs z₀ := by
    have h1 : Tendsto (g : ℂ → ℂ) (𝓝[≠] z₀) (𝓝 (g z₀)) :=
      hcont_g.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto rhs (𝓝[≠] z₀) (𝓝 (rhs z₀)) :=
      hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h1 (h2.congr' hev.symm)
  rw [hval]
  simp only [rhs, shiftedGaussian_self, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [dslope_same, deriv_eulerFactor_eq_neg_log_of_zero (Finset.mem_filter.mp hk).2]

/-- **Polynomial lower bound on the leading Taylor coefficient** of
`eulerProdCLM c b (shiftedGaussian z₀)` at every zero `z₀`, under `IsDiophantineSeparated c b`. -/
theorem exists_poly_lower_bound_leading_eulerProd {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ j, ‖c j‖ = 1) (hb : ∀ j, Real.log (b j) ≠ 0)
    (hsep : IsDiophantineSeparated c b) :
    ∃ (C₀ : ℝ) (d : ℕ), 0 < C₀ ∧
      ∀ (k : Fin N) (m : ℤ)
        (hle : (eulerMultiplicity c b (eulerZero (c k) (b k) m) : ℕ∞) ≤
          analyticOrderAt (eulerProdCLM c b (shiftedGaussian (eulerZero (c k) (b k) m)) : ℂ → ℂ)
            (eulerZero (c k) (b k) m)),
        C₀ / (1 + ‖eulerZero (c k) (b k) m‖) ^ d ≤
          ‖divSubPow (eulerProdCLM c b (shiftedGaussian (eulerZero (c k) (b k) m)))
            (eulerZero (c k) (b k) m) (eulerMultiplicity c b (eulerZero (c k) (b k) m)) hle
            (eulerZero (c k) (b k) m)‖ := by
  classical
  obtain ⟨C, κ, hC, hsep'⟩ := hsep
  let a : Fin N → ℝ := fun j ↦ min |Real.log (b j)| (2 / Real.pi * |Real.log (b j)| * C)
  have ha_pos : ∀ j : Fin N, 0 < a j := fun j ↦
    lt_min (abs_pos.mpr (hb j))
      (mul_pos (mul_pos (div_pos two_pos Real.pi_pos) (abs_pos.mpr (hb j))) hC)
  refine ⟨∏ j : Fin N, a j, N * κ, Finset.prod_pos fun j _ ↦ ha_pos j, fun k m hle ↦ ?_⟩
  set z₀ := eulerZero (c k) (b k) m
  rw [divSubPow_eulerProd_shiftedGaussian_self z₀ hle, norm_mul, norm_prod, norm_prod]
  set A := Finset.univ.filter (fun j : Fin N ↦ eulerFactor (c j) (b j) z₀ = 0)
  set B := Finset.univ.filter (fun j : Fin N ↦ eulerFactor (c j) (b j) z₀ ≠ 0)
  have h1z : 1 ≤ 1 + ‖z₀‖ := by linarith [norm_nonneg z₀]
  have h1z_pow : 1 ≤ (1 + ‖z₀‖) ^ κ := one_le_pow₀ h1z
  have hprod_split : (∏ j : Fin N, a j / (1 + ‖z₀‖) ^ κ) =
      (∏ j : Fin N, a j) / (1 + ‖z₀‖) ^ (N * κ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm κ N]
  rw [← hprod_split]
  have hpart_lhs : (∏ j : Fin N, a j / (1 + ‖z₀‖) ^ κ) =
      (∏ j ∈ A, a j / (1 + ‖z₀‖) ^ κ) * (∏ j ∈ B, a j / (1 + ‖z₀‖) ^ κ) := by
    simpa [A, B] using
      (Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun j : Fin N ↦ eulerFactor (c j) (b j) z₀ = 0)
        (fun j ↦ a j / (1 + ‖z₀‖) ^ κ)).symm
  rw [hpart_lhs]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun j _ ↦ div_nonneg (ha_pos j).le (by positivity))
    (Finset.prod_nonneg fun j _ ↦ norm_nonneg _)
  · gcongr with j _
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_self (ha_pos j).le h1z_pow).trans (min_le_left _ _)
  · gcongr with j hj
    have hj_ne : eulerFactor (c j) (b j) z₀ ≠ 0 := (Finset.mem_filter.mp hj).2
    have hlb := norm_eulerFactor_ge_of_diophantine hc hb hsep' hj_ne
    exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans hlb

end AnalyticSchwartz
