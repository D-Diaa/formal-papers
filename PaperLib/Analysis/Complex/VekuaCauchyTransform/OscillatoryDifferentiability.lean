/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.VekuaCauchyTransform.HalfPlaneOperator
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Oscillatory Half-Plane Operators and Parameter Differentiability

This module develops the oscillatory Fourier-Laplace multiplier
`PaperLib.VekuaCauchyTransform.oscExp` and its truncated half-plane variant
`PaperLib.VekuaCauchyTransform.boundedOscExp`, defines quadratic spectral multiplication
`PaperLib.VekuaCauchyTransform.InvWeightedLp.mulSq`, and proves operator-norm Fréchet
differentiability of `x ↦ PaperLib.VekuaCauchyTransform.halfPlaneOscCLM` with respect to the real
parameter `x ≠ 0` for weight `ν = 4` data.

## Main declarations

* `PaperLib.VekuaCauchyTransform.oscExp`, `PaperLib.VekuaCauchyTransform.boundedOscExp`:
  oscillatory exponential `exp (∓ 2 * I * z * x)` and its admissible half-plane truncation.
* `PaperLib.VekuaCauchyTransform.InvWeightedLp.mulSq`: multiplication by `z ^ 2`, mapping
  `InvWeightedLp q 4 E` into `InvWeightedLp q 2 E`.
* `PaperLib.VekuaCauchyTransform.halfPlaneOscCLM`,
  `PaperLib.VekuaCauchyTransform.hasDerivAt_halfPlaneOscCLM`,
  `PaperLib.VekuaCauchyTransform.hasFDerivAt_halfPlaneOscCLM`: operator-norm differentiability in
  `x ≠ 0` for `ν = 4` data.
-/

public section

noncomputable section

namespace PaperLib.VekuaCauchyTransform

open TauCeti

open _root_.Complex MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Real PaperLib.VekuaCauchyTransform

/-! ### Oscillatory Fourier-Laplace exponentials and second-order Taylor remainder -/

/-- Oscillatory Fourier-Laplace exponential factor:
`oscExp true x z = exp (-2 * I * z * x)` and `oscExp false x z = exp (2 * I * z * x)`. -/
@[expose] def oscExp (plus : Bool) (x : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((if plus then (-2 : ℂ) else 2) * Complex.I * z * (x : ℂ))

@[simp]
theorem oscExp_zero (plus : Bool) (z : ℂ) : oscExp plus 0 z = 1 := by
  simp [oscExp]

theorem measurable_oscExp (plus : Bool) (x : ℝ) : Measurable (oscExp plus x) :=
  Complex.continuous_exp.measurable.comp
    (((measurable_const.mul measurable_id).mul measurable_const))

private theorem oscExp_exponent_re (plus : Bool) (x : ℝ) (z : ℂ) :
    ((if plus then (-2 : ℂ) else 2) * Complex.I * z * (x : ℂ)).re =
      (if plus then (2 : ℝ) else -2) * z.im * x := by
  cases plus <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]

theorem norm_oscExp_eq (plus : Bool) (x : ℝ) (z : ℂ) :
    ‖oscExp plus x z‖ = Real.exp ((if plus then (2 : ℝ) else -2) * z.im * x) := by
  rw [oscExp, Complex.norm_exp, oscExp_exponent_re]

private theorem halfPlane_im_mul_sign_pos {upper : Bool} {z : ℂ} (hz : z ∈ halfPlane upper) :
    0 < (if upper then (1 : ℝ) else -1) * z.im := by
  cases upper
  · simp only [halfPlane_false, mem_lowerHalfPlane, Bool.false_eq_true, ↓reduceIte] at hz ⊢
    linarith
  · simp only [halfPlane_true, mem_upperHalfPlane, ↓reduceIte] at hz ⊢
    linarith

private theorem oscExp_exponent_re_eq_neg_abs {plus upper : Bool} {x : ℝ}
    (hsign : (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * x ≤ 0)
    {z : ℂ} (hz : z ∈ halfPlane upper) :
    ((if plus then (-2 : ℂ) else 2) * Complex.I * z * (x : ℂ)).re =
      -2 * |x| * |z.im| := by
  rw [oscExp_exponent_re]
  have habs_z : |z.im| = (if upper then (1 : ℝ) else -1) * z.im := by
    cases upper
    · simp only [halfPlane_false, mem_lowerHalfPlane] at hz
      simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
      exact abs_of_neg hz
    · simp only [halfPlane_true, mem_upperHalfPlane] at hz
      simp only [↓reduceIte, one_mul]
      exact abs_of_pos hz
  have habs_x : |x| = -((if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * x) := by
    cases upper <;> cases plus
    · have hx : x ≤ 0 := by simpa using hsign
      rw [abs_of_nonpos hx]; simp
    · have hx : 0 ≤ x := by simpa using hsign
      rw [abs_of_nonneg hx]; simp
    · have hx : 0 ≤ x := by simpa using hsign
      rw [abs_of_nonneg hx]; simp
    · have hx : x ≤ 0 := by simpa using hsign
      rw [abs_of_nonpos hx]; simp
  rw [habs_z, habs_x]
  cases upper <;> cases plus <;> simp <;> ring

theorem norm_oscExp_le_one {plus upper : Bool} {x : ℝ}
    (hsign : (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * x ≤ 0)
    {z : ℂ} (hz : z ∈ halfPlane upper) :
    ‖oscExp plus x z‖ ≤ 1 := by
  rw [oscExp, Complex.norm_exp, oscExp_exponent_re_eq_neg_abs hsign hz, Real.exp_le_one_iff]
  have h1 : 0 ≤ |x| := abs_nonneg x
  have h2 : 0 ≤ |z.im| := abs_nonneg z.im
  nlinarith

theorem norm_oscExp_inner_le_exp {plus upper : Bool} {x : ℝ}
    (hsign : (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * x ≤ 0)
    {z : ℂ} (hz : z ∈ innerHalfDisk upper) :
    ‖oscExp plus x z‖ ≤ Real.exp (-2 * |x| * |z.im|) := by
  rw [oscExp, Complex.norm_exp,
    oscExp_exponent_re_eq_neg_abs hsign (innerHalfDisk_subset_halfPlane upper hz)]

theorem norm_oscExp_inv_le_exp {plus upper : Bool} {x : ℝ}
    (hsign : (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * x ≤ 0)
    {w : ℂ} (hw : w ∈ innerHalfDisk (!upper)) :
    ‖oscExp plus x w⁻¹‖ ≤ Real.exp (-2 * |x| * |w.im|) := by
  rw [norm_oscExp_eq, Real.exp_le_exp]
  cases upper
  · simp only [Bool.not_false, innerHalfDisk_true] at hw
    have him : w.im ≤ -(w⁻¹).im := neg_im_inv_ge_im_of_mem_upperInnerHalfDisk hw
    have hw_pos : 0 < w.im := (mem_upperInnerHalfDisk.mp hw).2
    rw [abs_of_pos hw_pos]
    cases plus
    · have hx : x ≤ 0 := by simpa using hsign
      rw [abs_of_nonpos hx]
      simp only [Bool.false_eq_true, ↓reduceIte]
      nlinarith
    · have hx : 0 ≤ x := by simpa using hsign
      rw [abs_of_nonneg hx]
      simp only [↓reduceIte]
      nlinarith
  · simp only [Bool.not_true, innerHalfDisk_false] at hw
    have him : -w.im ≤ (w⁻¹).im := im_inv_ge_neg_im_of_mem_lowerInnerHalfDisk hw
    have hw_neg : w.im < 0 := (mem_lowerInnerHalfDisk.mp hw).2
    rw [abs_of_neg hw_neg]
    cases plus
    · have hx : 0 ≤ x := by simpa using hsign
      rw [abs_of_nonneg hx]
      simp only [Bool.false_eq_true, ↓reduceIte]
      nlinarith
    · have hx : x ≤ 0 := by simpa using hsign
      rw [abs_of_nonpos hx]
      simp only [↓reduceIte]
      nlinarith

/-- Truncated oscillatory Fourier-Laplace multiplier equal to `oscExp plus x z` on the active open
half-line `(if upper then 1 else -1) * (if plus then 1 else -1) * x < 0` and `0` elsewhere. -/
@[expose] def boundedOscExp (plus upper : Bool) (x : ℝ) (z : ℂ) : ℂ := by
  classical
  exact if (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * x < 0 then
    oscExp plus x z
  else 0

theorem measurable_boundedOscExp (plus upper : Bool) (x : ℝ) :
    Measurable (boundedOscExp plus upper x) := by
  classical
  unfold boundedOscExp
  by_cases hlt : (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * x < 0
  · simp only [hlt, ↓reduceIte]
    exact measurable_oscExp plus x
  · simp only [hlt, ↓reduceIte]
    exact measurable_const

theorem norm_boundedOscExp_le_one (plus upper : Bool) (x : ℝ) :
    ∀ z ∈ halfPlane upper, ‖boundedOscExp plus upper x z‖ ≤ 1 := fun z hz ↦ by
  classical
  unfold boundedOscExp
  by_cases hlt : (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * x < 0
  · simp only [hlt, ↓reduceIte]
    exact norm_oscExp_le_one hlt.le hz
  · simp only [hlt, ↓reduceIte, norm_zero, zero_le_one]

theorem boundedOscExp_eq_oscExp {plus upper : Bool} {x : ℝ}
    (hsign : (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * x < 0) (z : ℂ) :
    boundedOscExp plus upper x z = oscExp plus x z := by
  classical
  unfold boundedOscExp
  simp only [hsign, ↓reduceIte]

theorem boundedOscExp_eq_zero {plus upper : Bool} {x : ℝ}
    (hsign : 0 ≤ (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * x) (z : ℂ) :
    boundedOscExp plus upper x z = 0 := by
  classical
  unfold boundedOscExp
  simp only [not_lt_of_ge hsign, ↓reduceIte]

private theorem norm_oscExp_sub_le (plus upper : Bool) {x₁ x₂ : ℝ}
    (h₁ : (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * x₁ ≤ 0)
    (h₂ : (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * x₂ ≤ 0)
    {z : ℂ} (hz : z ∈ halfPlane upper) :
    ‖oscExp plus x₁ z - oscExp plus x₂ z‖ ≤ 2 * ‖z‖ * |x₁ - x₂| := by
  set c : ℂ := (if plus then (-2 : ℂ) else 2) * Complex.I * z
  have hc_norm : ‖c‖ = 2 * ‖z‖ := by
    cases plus <;> simp [c]
  let φ : ℝ → ℂ := fun t ↦ oscExp plus t z
  have hderiv : ∀ t : ℝ, HasDerivAt φ (c * φ t) t := fun t ↦ by
    have hg : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    have heq : φ = fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) := rfl
    rw [heq, mul_comm]
    exact hg.cexp
  have hint : IntervalIntegrable (fun t ↦ c * φ t) volume x₂ x₁ :=
    (Continuous.mul continuous_const
      (Complex.continuous_exp.comp (continuous_const.mul
      Complex.continuous_ofReal))).intervalIntegrable
      x₂ x₁
  have hftc : oscExp plus x₁ z - oscExp plus x₂ z = ∫ t in x₂..x₁, c * φ t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint).symm
  have hbd : ∀ t ∈ Set.uIcc x₂ x₁, ‖c * φ t‖ ≤ 2 * ‖z‖ := fun t ht ↦ by
    have ht_sign : (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * t ≤ 0 := by
      rcases Set.mem_uIcc.mp ht with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · cases upper <;> cases plus <;> simp at h₁ h₂ ⊢ <;> linarith
      · cases upper <;> cases plus <;> simp at h₁ h₂ ⊢ <;> linarith
    rw [norm_mul, hc_norm]
    exact mul_le_of_le_one_right (by positivity) (norm_oscExp_le_one ht_sign hz)
  rw [hftc]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t ht ↦ hbd t (Set.uIoc_subset_uIcc ht))

private theorem sign_add_lt_zero {plus upper : Bool} {x₀ h : ℝ}
    (h₀ : (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * x₀ < 0)
    (hh : |h| ≤ |x₀| / 2) :
    (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * (x₀ + h) < 0 := by
  have habs_h : -(|x₀| / 2) ≤ h ∧ h ≤ |x₀| / 2 := abs_le.mp hh
  cases upper <;> cases plus
  · have hx : x₀ < 0 := by simpa using h₀
    rw [abs_of_neg hx] at habs_h
    simpa using (by linarith : x₀ + h < 0)
  · have hx : 0 < x₀ := by simpa using h₀
    rw [abs_of_pos hx] at habs_h
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, neg_mul, one_mul, neg_lt_zero]
    linarith
  · have hx : 0 < x₀ := by simpa using h₀
    rw [abs_of_pos hx] at habs_h
    simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, neg_mul, one_mul, neg_lt_zero]
    linarith
  · have hx : x₀ < 0 := by simpa using h₀
    rw [abs_of_neg hx] at habs_h
    simp only [↓reduceIte, mul_one, one_mul]
    linarith

private theorem norm_oscExp_taylor_rem_le (plus upper : Bool) {x₀ h : ℝ}
    (h₀ : (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * x₀ < 0)
    (hh : |h| ≤ |x₀| / 2) {z : ℂ} (hz : z ∈ halfPlane upper) :
    ‖oscExp plus (x₀ + h) z - oscExp plus x₀ z -
        (h : ℂ) * ((if plus then (-2 : ℂ) else 2) * Complex.I * z * oscExp plus x₀ z)‖ ≤
      2 * ‖z‖ ^ 2 * h ^ 2 := by
  set c₀ : ℂ := (if plus then (-2 : ℂ) else 2) * Complex.I * z * (h : ℂ)
  have hc₀_norm : ‖c₀‖ = 2 * ‖z‖ * |h| := by
    cases plus <;> simp [c₀, mul_assoc]
  let φ : ℝ → ℂ := fun t ↦ oscExp plus (x₀ + t * h) z
  have hcont : Continuous φ :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.add
        (continuous_id.mul continuous_const))))
  have hderiv : ∀ t : ℝ, HasDerivAt φ (c₀ * φ t) t := fun t ↦ by
    have hg : HasDerivAt
        (fun s : ℝ ↦ (if plus then (-2 : ℂ) else 2) * Complex.I * z * ((x₀ : ℂ) + (s : ℂ) * h))
        c₀ t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (x₀ : ℂ) + (s : ℂ) * (h : ℂ)) (h : ℂ) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (h : ℂ)).const_add (x₀ : ℂ)
      simpa [c₀, mul_assoc] using hlin.const_mul ((if plus then (-2 : ℂ) else 2) * Complex.I * z)
    convert hg.cexp using 1
    · ext s
      dsimp [φ, oscExp]
      push_cast
      ring_nf
    · dsimp [φ, oscExp]
      push_cast
      ring_nf
  have hφ_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖φ s‖ ≤ 1 := fun s hs ↦ by
    refine norm_oscExp_le_one (sign_add_lt_zero h₀ ?_).le hz
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg h) hs.2).trans hh
  have hint1 : IntervalIntegrable (fun t ↦ c₀ * φ t) volume 0 1 :=
    (continuous_const.mul hcont).intervalIntegrable 0 1
  have hrem_eq : φ 1 - φ 0 - c₀ * φ 0 = ∫ t in (0 : ℝ)..1, c₀ * (φ t - φ 0) := by
    have h1 : φ 1 - φ 0 = ∫ t in (0 : ℝ)..1, c₀ * φ t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint1).symm
    have h2 : c₀ * φ 0 = ∫ _ in (0 : ℝ)..1, c₀ * φ 0 := by
      simp
    rw [h1, h2, ← intervalIntegral.integral_sub hint1 intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have hdiff_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖c₀ * (φ t - φ 0)‖ ≤ ‖c₀‖ ^ 2 * t := fun t ht ↦ by
    have hint_t : IntervalIntegrable (fun s ↦ c₀ * φ s) volume 0 t :=
      (continuous_const.mul hcont).intervalIntegrable 0 t
    have hsub_eq : φ t - φ 0 = ∫ s in (0 : ℝ)..t, c₀ * φ s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint_t).symm
    have hinner_bd : ∀ s ∈ Set.uIcc 0 t, ‖c₀ * φ s‖ ≤ ‖c₀‖ := fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg c₀)
        (hφ_bd s ⟨hs.1, hs.2.trans ht.2⟩)
    have hφt : ‖φ t - φ 0‖ ≤ ‖c₀‖ * t := by
      rw [hsub_eq]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s hs ↦ hinner_bd s (Set.uIoc_subset_uIcc hs))
      rwa [sub_zero, abs_of_nonneg ht.1] at hle
    rw [norm_mul]
    calc ‖c₀‖ * ‖φ t - φ 0‖ ≤ ‖c₀‖ * (‖c₀‖ * t) :=
          mul_le_mul_of_nonneg_left hφt (norm_nonneg c₀)
      _ = ‖c₀‖ ^ 2 * t := by ring
  have hint_norm : IntervalIntegrable (fun t : ℝ ↦ ‖c₀‖ ^ 2 * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hle_int : ‖∫ t in (0 : ℝ)..1, c₀ * (φ t - φ 0)‖ ≤ ∫ t in (0 : ℝ)..1, ‖c₀‖ ^ 2 * t :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht ↦ hdiff_bd t ⟨ht.1.le, ht.2⟩)
      hint_norm
  have heval : ∫ t in (0 : ℝ)..1, ‖c₀‖ ^ 2 * t = 2 * ‖z‖ ^ 2 * h ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id, hc₀_norm]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_pow]
    calc (2 * ‖z‖ * |h|) ^ 2 * (1 / 2 : ℝ) = 2 * ‖z‖ ^ 2 * |h| ^ 2 := by ring
      _ = 2 * ‖z‖ ^ 2 * h ^ 2 := by rw [sq_abs]
  have hmatch : oscExp plus (x₀ + h) z - oscExp plus x₀ z -
      (h : ℂ) * ((if plus then (-2 : ℂ) else 2) * Complex.I * z * oscExp plus x₀ z) =
      φ 1 - φ 0 - c₀ * φ 0 := by
    simp only [φ, one_mul, c₀]
    ring_nf
  rw [hmatch, hrem_eq]
  exact hle_int.trans_eq heval

/-! ### Quadratic spectral multiplication `InvWeightedLp q 4 E → InvWeightedLp q 2 E` -/

section MulSq

variable {q : ℝ≥0∞} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [Fact (1 ≤ q)]

private theorem memLp_inner_mulSq (f : InvWeightedLp q 4 E) :
    MemLp (fun k : ℂ ↦ (k ^ 2) • f.toFun k) q (volume.restrict unitClosedDisk) := by
  have hae : (fun k : ℂ ↦ (k ^ 2) • f.toFun k) =ᵐ[volume.restrict unitClosedDisk]
      fun k : ℂ ↦ (k ^ 2) • (f.inner : ℂ → E) k :=
    f.toFun_ae_eq_inner.mono fun k hk ↦ by simp [hk]
  have haesm : AEStronglyMeasurable (fun k : ℂ ↦ (k ^ 2) • f.toFun k)
      (volume.restrict unitClosedDisk) :=
    ((continuous_id.pow 2).aestronglyMeasurable.smul
      (Lp.memLp f.inner).aestronglyMeasurable).congr hae.symm
  refine (Lp.memLp f.inner).mono haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_unitClosedDisk, hae] with k hk hkeq
  rw [hkeq, norm_smul, norm_pow]
  have hk1 : ‖k‖ ≤ 1 := mem_unitClosedDisk.mp hk
  have hk2 : ‖k‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg k]
  exact mul_le_of_le_one_left (norm_nonneg _) hk2

private def unitSqFactor (w : ℂ) : ℂ :=
  if w = 0 then 0 else ((‖w‖ ^ (2 : ℝ) : ℝ) : ℂ) * (w ^ 2)⁻¹

private theorem measurable_unitSqFactor : Measurable unitSqFactor :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    ((Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const 2)).mul
      (measurable_id.pow_const 2).inv)

private theorem norm_unitSqFactor_le_one (w : ℂ) : ‖unitSqFactor w‖ ≤ 1 := by
  dsimp [unitSqFactor]
  split_ifs with hw
  · simp
  · simp only [norm_mul, Complex.norm_real, norm_inv, norm_pow, Real.rpow_two,
      Real.norm_of_nonneg (sq_nonneg ‖w‖)]
    rw [mul_inv_cancel₀ (pow_ne_zero 2 (norm_pos_iff.mpr hw).ne')]

private theorem invWeight_mulSq_ae_eq (f : InvWeightedLp q 4 E) :
    invWeight 2 (fun k : ℂ ↦ (k ^ 2) • f.toFun k) =ᵐ[volume.restrict unitClosedDisk]
      fun w ↦ unitSqFactor w • (f.outer : ℂ → E) w := by
  have hae0 : ∀ᵐ w ∂(volume : Measure ℂ), w ≠ 0 := by
    rw [ae_iff]
    push Not
    exact measure_singleton 0
  filter_upwards [ae_restrict_of_ae hae0, f.invWeight_toFun_ae_eq_outer] with w hw houter
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [invWeight_def, ← houter, invWeight_def]
  dsimp [unitSqFactor]
  split_ifs with h0
  · exact absurd h0 hw
  rw [← IsScalarTower.algebraMap_smul ℂ (‖w‖ ^ (-2 : ℝ)), Complex.coe_algebraMap, smul_smul,
    smul_comm (((‖w‖ ^ (2 : ℝ) : ℝ) : ℂ) * (w ^ 2)⁻¹) (‖w‖ ^ (-4 : ℝ)),
    ← IsScalarTower.algebraMap_smul ℂ (‖w‖ ^ (-4 : ℝ)), Complex.coe_algebraMap, smul_smul]
  congr 1
  have hrp : ((‖w‖ ^ (2 : ℝ) : ℝ) : ℂ) * ((‖w‖ ^ (-4 : ℝ) : ℝ) : ℂ) =
      ((‖w‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hw_pos]
    norm_num
  calc ((‖w‖ ^ (-2 : ℝ) : ℝ) : ℂ) * (w⁻¹) ^ 2
      = ((‖w‖ ^ (-2 : ℝ) : ℝ) : ℂ) * (w ^ 2)⁻¹ := by rw [inv_pow]
    _ = (((‖w‖ ^ (2 : ℝ) : ℝ) : ℂ) * ((‖w‖ ^ (-4 : ℝ) : ℝ) : ℂ)) * (w ^ 2)⁻¹ := by rw [hrp]
    _ = ((‖w‖ ^ (-4 : ℝ) : ℝ) : ℂ) * (((‖w‖ ^ (2 : ℝ) : ℝ) : ℂ) * (w ^ 2)⁻¹) := by ring

private theorem memLp_outer_mulSq (f : InvWeightedLp q 4 E) :
    MemLp (invWeight 2 (fun k : ℂ ↦ (k ^ 2) • f.toFun k)) q
      (volume.restrict unitClosedDisk) := by
  have hae := invWeight_mulSq_ae_eq f
  have haesm : AEStronglyMeasurable (invWeight 2 (fun k : ℂ ↦ (k ^ 2) • f.toFun k))
      (volume.restrict unitClosedDisk) :=
    (measurable_unitSqFactor.aestronglyMeasurable.smul
      (Lp.memLp f.outer).aestronglyMeasurable).congr hae.symm
  refine (Lp.memLp f.outer).mono haesm ?_
  filter_upwards [hae] with w hweq
  rw [hweq, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_unitSqFactor_le_one w)

/-- Multiplication by `k ↦ k ^ 2`, mapping `InvWeightedLp q 4 E` into
`InvWeightedLp q 2 E`. -/
def InvWeightedLp.mulSq (f : InvWeightedLp q 4 E) : InvWeightedLp q 2 E :=
  InvWeightedLp.ofMemLp (fun k : ℂ ↦ (k ^ 2) • f.toFun k)
    (memLp_inner_mulSq f) (memLp_outer_mulSq f)

theorem InvWeightedLp.mulSq_toFun_ae_eq (f : InvWeightedLp q 4 E) :
    f.mulSq.toFun =ᵐ[volume] fun k : ℂ ↦ (k ^ 2) • f.toFun k :=
  InvWeightedLp.toFun_ae_eq_of_ae_eq f.mulSq (fun k : ℂ ↦ (k ^ 2) • f.toFun k)
    (f.mulSq.toFun_ae_eq_inner.trans
      (InvWeightedLp.inner_ofMemLp_ae_eq _ (memLp_inner_mulSq f) (memLp_outer_mulSq f)))
    (f.mulSq.invWeight_toFun_ae_eq_outer.trans
      (InvWeightedLp.outer_ofMemLp_ae_eq _ (memLp_inner_mulSq f) (memLp_outer_mulSq f)))

theorem InvWeightedLp.halfPlaneNorm_mulSq_le (upper : Bool) (f : InvWeightedLp q 4 E) :
    f.mulSq.halfPlaneNorm upper ≤ f.halfPlaneNorm upper := by
  rw [InvWeightedLp.halfPlaneNorm_eq, InvWeightedLp.halfPlaneNorm_eq]
  refine add_le_add ?_ ?_
  · have hae : (f.mulSq.inner : ℂ → E) =ᵐ[volume.restrict (innerHalfDisk upper)]
        fun k : ℂ ↦ (k ^ 2) • (f.inner : ℂ → E) k :=
      ae_restrict_of_ae_restrict_of_subset (innerHalfDisk_subset_unitClosedDisk upper)
        ((InvWeightedLp.inner_ofMemLp_ae_eq _ (memLp_inner_mulSq f)
          (memLp_outer_mulSq f)).trans (f.toFun_ae_eq_inner.mono fun k hk ↦ by simp [hk]))
    have hle : ∀ᵐ k ∂(volume.restrict (innerHalfDisk upper)),
        ‖(f.mulSq.inner : ℂ → E) k‖ ≤ ‖(f.inner : ℂ → E) k‖ := by
      filter_upwards [ae_restrict_mem (measurableSet_innerHalfDisk upper), hae] with k hk hkeq
      rw [hkeq, norm_smul, norm_pow]
      have hk1 : ‖k‖ ≤ 1 := mem_unitClosedDisk.mp (innerHalfDisk_subset_unitClosedDisk upper hk)
      have hk2 : ‖k‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg k]
      exact mul_le_of_le_one_left (norm_nonneg _) hk2
    have hmono : eLpNorm (f.mulSq.inner : ℂ → E) q (volume.restrict (innerHalfDisk upper)) ≤
        eLpNorm (f.inner : ℂ → E) q (volume.restrict (innerHalfDisk upper)) :=
      eLpNorm_mono_ae
        ((Lp.memLp f.mulSq.inner).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (innerHalfDisk_subset_unitClosedDisk upper)
            (le_rfl (a := (volume : Measure ℂ)))))
        hle
    exact ENNReal.toReal_mono
      ((eLpNorm_mono_measure (f.inner : ℂ → E)
        (Measure.restrict_mono (innerHalfDisk_subset_unitClosedDisk upper)
          (le_rfl (a := (volume : Measure ℂ))))).trans_lt (Lp.eLpNorm_lt_top f.inner)).ne hmono
  · have hae : (f.mulSq.outer : ℂ → E) =ᵐ[volume.restrict (innerHalfDisk (!upper))]
        fun w ↦ unitSqFactor w • (f.outer : ℂ → E) w :=
      ae_restrict_of_ae_restrict_of_subset (innerHalfDisk_subset_unitClosedDisk (!upper))
        ((InvWeightedLp.outer_ofMemLp_ae_eq _ (memLp_inner_mulSq f)
          (memLp_outer_mulSq f)).trans (invWeight_mulSq_ae_eq f))
    have hle : ∀ᵐ w ∂(volume.restrict (innerHalfDisk (!upper))),
        ‖(f.mulSq.outer : ℂ → E) w‖ ≤ ‖(f.outer : ℂ → E) w‖ := by
      filter_upwards [hae] with w hweq
      rw [hweq, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_unitSqFactor_le_one w)
    have hmono :
        eLpNorm (f.mulSq.outer : ℂ → E) q (volume.restrict (innerHalfDisk (!upper))) ≤
          eLpNorm (f.outer : ℂ → E) q (volume.restrict (innerHalfDisk (!upper))) :=
      eLpNorm_mono_ae
        ((Lp.memLp f.mulSq.outer).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (innerHalfDisk_subset_unitClosedDisk (!upper))
            (le_rfl (a := (volume : Measure ℂ)))))
        hle
    exact ENNReal.toReal_mono
      ((eLpNorm_mono_measure (f.outer : ℂ → E)
        (Measure.restrict_mono (innerHalfDisk_subset_unitClosedDisk (!upper))
          (le_rfl (a := (volume : Measure ℂ))))).trans_lt (Lp.eLpNorm_lt_top f.outer)).ne hmono

end MulSq

/-! ### Operator-norm differentiability in `x ≠ 0` for `ν = 4` data -/

section ParameterDifferentiability

/-- Oscillatory half-plane Cauchy-Green operator at physical coordinate `x : ℝ` for weight
`ν = 4` data `W`. -/
def halfPlaneOscCLM {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedSpace ℂ E₃] [IsScalarTower ℝ ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (plus upper : Bool) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (W : InvWeightedLp (ENNReal.ofReal q) 4 E₂) (x : ℝ) :
    InvWeightedLp (ENNReal.ofReal p) 0 E₁ →L[ℂ]
      HolderSpace (supercriticalHolderExponent μ hμ2) ℂ E₃ :=
  halfPlaneCauchyCLM hp1 hq1 hμ2 hpqμ upper (boundedOscExp plus upper x)
    (measurable_boundedOscExp plus upper x) (norm_boundedOscExp_le_one plus upper x)
    B (W.lowerWeight (by norm_num : (2 : ℝ) ≤ 4))

/-- Formal `x`-derivative operator for `halfPlaneOscCLM`:
`(if plus then (-2 : ℂ) else 2) * I • halfPlaneOscCLM ... (W.mulSpectral.lowerWeight ...) x`. -/
def halfPlaneOscDerivCLM {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedSpace ℂ E₃] [IsScalarTower ℝ ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (plus upper : Bool) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (W : InvWeightedLp (ENNReal.ofReal q) 4 E₂) (x : ℝ) :
    InvWeightedLp (ENNReal.ofReal p) 0 E₁ →L[ℂ]
      HolderSpace (supercriticalHolderExponent μ hμ2) ℂ E₃ :=
  ((if plus then (-2 : ℂ) else 2) * Complex.I) •
    halfPlaneCauchyCLM hp1 hq1 hμ2 hpqμ upper (boundedOscExp plus upper x)
      (measurable_boundedOscExp plus upper x) (norm_boundedOscExp_le_one plus upper x)
      B (W.mulSpectral.lowerWeight (by norm_num : (2 : ℝ) ≤ 4 - 1))

@[simp]
theorem halfPlaneOscCLM_apply {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedSpace ℂ E₃] [IsScalarTower ℝ ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (plus upper : Bool) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (W : InvWeightedLp (ENNReal.ofReal q) 4 E₂) (x : ℝ)
    (φ : InvWeightedLp (ENNReal.ofReal p) 0 E₁) (k : ℂ) :
    halfPlaneOscCLM hp1 hq1 hμ2 hpqμ plus upper B W x φ k =
      halfPlaneCauchy upper (boundedOscExp plus upper x) B φ.toFun
        (W.lowerWeight (by norm_num : (2 : ℝ) ≤ 4)).toFun k := by
  unfold halfPlaneOscCLM
  rw [halfPlaneCauchyCLM_apply]

@[simp]
theorem halfPlaneOscDerivCLM_apply {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedSpace ℂ E₃] [IsScalarTower ℝ ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (plus upper : Bool) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (W : InvWeightedLp (ENNReal.ofReal q) 4 E₂) (x : ℝ)
    (φ : InvWeightedLp (ENNReal.ofReal p) 0 E₁) (k : ℂ) :
    halfPlaneOscDerivCLM hp1 hq1 hμ2 hpqμ plus upper B W x φ k =
      ((if plus then (-2 : ℂ) else 2) * Complex.I) •
        halfPlaneCauchy upper (boundedOscExp plus upper x) B φ.toFun
          (W.mulSpectral.lowerWeight (by norm_num : (2 : ℝ) ≤ 4 - 1)).toFun k := by
  unfold halfPlaneOscDerivCLM
  rw [smul_apply, PaperLib.HolderSpace.smul_complex_apply, halfPlaneCauchyCLM_apply]

private def oscRemMult (plus upper : Bool) (x₀ h : ℝ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ halfPlane upper ∧ h ≠ 0 then
    (oscExp plus (x₀ + h) z - oscExp plus x₀ z -
      (h : ℂ) * ((if plus then (-2 : ℂ) else 2) * Complex.I * z * oscExp plus x₀ z)) /
      (2 * (h : ℂ) ^ 2 * z ^ 2)
  else 0

private theorem measurable_oscRemMult (plus upper : Bool) (x₀ h : ℝ) :
    Measurable (oscRemMult plus upper x₀ h) := by
  classical
  unfold oscRemMult
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_halfPlane upper).inter (MeasurableSet.const (h ≠ 0))
  · exact (((measurable_oscExp plus (x₀ + h)).sub (measurable_oscExp plus x₀)).sub
      (measurable_const.mul ((measurable_const.mul measurable_id).mul
        (measurable_oscExp plus x₀)))).div
      (measurable_const.mul (measurable_id.pow_const 2))

private theorem norm_oscRemMult_le_one {plus upper : Bool} {x₀ h : ℝ}
    (h₀ : (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * x₀ < 0)
    (hh : |h| ≤ |x₀| / 2) :
    ∀ z ∈ halfPlane upper, ‖oscRemMult plus upper x₀ h z‖ ≤ 1 := fun z hz ↦ by
  classical
  unfold oscRemMult
  by_cases hcond : z ∈ halfPlane upper ∧ h ≠ 0
  · simp only [hcond.1, true_and, ne_eq, hcond.2, not_false_eq_true, ↓reduceIte]
    have hz_ne : z ≠ 0 := fun h0 ↦ by
      have him := halfPlane_im_mul_sign_pos hz
      simp [h0] at him
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hh_pos : 0 < h ^ 2 := sq_pos_of_ne_zero hcond.2
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, norm_pow, div_le_one (by positivity)]
    exact (norm_oscExp_taylor_rem_le plus upper h₀ hh hz).trans_eq (by ring)
  · simp only [hcond, ↓reduceIte, norm_zero, zero_le_one]

private theorem normedSpace_real_eq_complexToReal_trace {E : Type*}
    [NormedAddCommGroup E] [instR : NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] :
    instR = NormedSpace.complexToReal := by
  have hmod : instR.toModule = (NormedSpace.complexToReal (E := E)).toModule := by
    refine Module.ext' instR.toModule (NormedSpace.complexToReal (E := E)).toModule fun r x ↦ ?_
    change r • x = (r : ℂ) • x
    nth_rw 1 [← one_smul ℂ x]
    rw [← smul_assoc r (1 : ℂ) x, Complex.real_smul, mul_one]
  cases instR
  dsimp only at hmod
  cases hmod
  rfl

/-- Operator-norm differentiability of `x ↦ halfPlaneOscCLM ... B W x` at every nonzero real `x₀`
with `(if upper then 1 else -1) * (if plus then 1 else -1) * x₀ < 0`. -/
theorem hasDerivAt_halfPlaneOscCLM {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [instR₃ : NormedSpace ℝ E₃] [NormedSpace ℂ E₃] [IsScalarTower ℝ ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (plus upper : Bool) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (W : InvWeightedLp (ENNReal.ofReal q) 4 E₂)
    {x₀ : ℝ} (hx₀ : (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * x₀ < 0) :
    HasDerivAt (halfPlaneOscCLM hp1 hq1 hμ2 hpqμ plus upper B W)
      (halfPlaneOscDerivCLM hp1 hq1 hμ2 hpqμ plus upper B W x₀) x₀ := by
  obtain ⟨C, hC_pos, hC⟩ :=
    norm_halfPlaneCauchyCLM_le (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) hp1 hq1 hμ2 hpqμ
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx₀
  have hδ_pos : 0 < |x₀| / 2 := half_pos (abs_pos.mpr hx₀_ne)
  set M : ℝ := 2 * C * ‖B‖ * ‖W‖
  have hM_nn : 0 ≤ M := by positivity
  have hdiff_bound : ∀ y : ℝ, |y - x₀| ≤ |x₀| / 2 →
      ‖halfPlaneOscCLM hp1 hq1 hμ2 hpqμ plus upper B W y -
          halfPlaneOscCLM hp1 hq1 hμ2 hpqμ plus upper B W x₀ -
          (y - x₀) • halfPlaneOscDerivCLM hp1 hq1 hμ2 hpqμ plus upper B W x₀‖ ≤
        M * ‖y - x₀‖ ^ 2 := fun y hy ↦ by
    set h : ℝ := y - x₀
    have hy_eq : y = x₀ + h := (add_sub_cancel x₀ y).symm
    have hy_sign : (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * y < 0 :=
      hy_eq ▸ sign_add_lt_zero hx₀ hy
    rcases eq_or_ne h 0 with hh0 | hh_ne
    · have hyx : y = x₀ := sub_eq_zero.mp hh0
      subst hyx
      simp [h]
    · set T_rem :=
        (2 * (h : ℂ) ^ 2) •
          halfPlaneCauchyCLM hp1 hq1 hμ2 hpqμ upper (oscRemMult plus upper x₀ h)
            (measurable_oscRemMult plus upper x₀ h)
            (norm_oscRemMult_le_one hx₀ hy) B W.mulSq
      have heq_op :
          halfPlaneOscCLM hp1 hq1 hμ2 hpqμ plus upper B W y -
            halfPlaneOscCLM hp1 hq1 hμ2 hpqμ plus upper B W x₀ -
            h • halfPlaneOscDerivCLM hp1 hq1 hμ2 hpqμ plus upper B W x₀ = T_rem := by
        ext ψ k
        simp only [sub_apply, smul_apply,
          HolderSpace.sub_apply, HolderSpace.smul_apply, PaperLib.HolderSpace.smul_complex_apply,
          halfPlaneOscCLM, halfPlaneOscDerivCLM, halfPlaneCauchyCLM_apply, T_rem]
        have hW2 : (W.lowerWeight (by norm_num : (2 : ℝ) ≤ 4)).toFun =ᵐ[volume] W.toFun :=
          W.lowerWeight_toFun_ae_eq _
        have hW3 : (W.mulSpectral.lowerWeight (by norm_num : (2 : ℝ) ≤ 4 - 1)).toFun =ᵐ[volume]
            fun z : ℂ ↦ z • W.toFun z :=
          (W.mulSpectral.lowerWeight_toFun_ae_eq _).trans
            (W.mulSpectral_toFun_ae_eq.mono fun z hz ↦ by simpa [smul_eq_mul] using hz)
        have hWsq : W.mulSq.toFun =ᵐ[volume] fun z : ℂ ↦ (z ^ 2) • W.toFun z :=
          W.mulSq_toFun_ae_eq
        have hint_y := (integrableOn_halfPlane_and_split hp1 hq1 hμ2 hpqμ upper
          (boundedOscExp plus upper y) (measurable_boundedOscExp plus upper y)
          (norm_boundedOscExp_le_one plus upper y) B ψ
          (W.lowerWeight (by norm_num : (2 : ℝ) ≤ 4)) k).1
        have hint_x₀ := (integrableOn_halfPlane_and_split hp1 hq1 hμ2 hpqμ upper
          (boundedOscExp plus upper x₀) (measurable_boundedOscExp plus upper x₀)
          (norm_boundedOscExp_le_one plus upper x₀) B ψ
          (W.lowerWeight (by norm_num : (2 : ℝ) ≤ 4)) k).1
        have hint_d := (integrableOn_halfPlane_and_split hp1 hq1 hμ2 hpqμ upper
          (boundedOscExp plus upper x₀) (measurable_boundedOscExp plus upper x₀)
          (norm_boundedOscExp_le_one plus upper x₀) B ψ
          (W.mulSpectral.lowerWeight (by norm_num : (2 : ℝ) ≤ 4 - 1)) k).1
        have hae_rem :
            (fun z ↦ (k - z)⁻¹ • (oscRemMult plus upper x₀ h z •
              B (ψ.toFun z) (W.mulSq.toFun z))) =ᵐ[volume.restrict (halfPlane upper)]
            fun z ↦ (k - z)⁻¹ • (oscRemMult plus upper x₀ h z •
              B (ψ.toFun z) ((z ^ 2) • W.toFun z)) := by
          filter_upwards [ae_restrict_of_ae hWsq] with z hz
          rw [hz]
        have hae_diff :
            (fun z ↦ ((k - z)⁻¹ • (boundedOscExp plus upper y z •
                B (ψ.toFun z) ((W.lowerWeight (by norm_num : (2 : ℝ) ≤ 4)).toFun z)) -
              (k - z)⁻¹ • (boundedOscExp plus upper x₀ z •
                B (ψ.toFun z) ((W.lowerWeight (by norm_num : (2 : ℝ) ≤ 4)).toFun z))) -
              (h : ℂ) • (((if plus then (-2 : ℂ) else 2) * Complex.I) •
                ((k - z)⁻¹ • (boundedOscExp plus upper x₀ z •
                  B (ψ.toFun z)
                    ((W.mulSpectral.lowerWeight (by norm_num : (2 : ℝ) ≤ 4 - 1)).toFun z))))) =ᵐ[
              volume.restrict (halfPlane upper)]
            fun z ↦ (2 * (h : ℂ) ^ 2) • ((k - z)⁻¹ • (oscRemMult plus upper x₀ h z •
              B (ψ.toFun z) ((z ^ 2) • W.toFun z))) := by
          filter_upwards [ae_restrict_mem (measurableSet_halfPlane upper),
            ae_restrict_of_ae hW2, ae_restrict_of_ae hW3] with z hz h2 h3
          have hz_ne : z ≠ 0 := fun h0 ↦ by
            have him := halfPlane_im_mul_sign_pos hz
            simp [h0] at him
          rw [h2, h3, boundedOscExp_eq_oscExp hy_sign, boundedOscExp_eq_oscExp hx₀]
          unfold oscRemMult
          have hden_ne : 2 * (h : ℂ) ^ 2 * z ^ 2 ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero
              (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh_ne)))
              (pow_ne_zero 2 hz_ne)
          simp only [hz, true_and, ne_eq, hh_ne, not_false_eq_true, ↓reduceIte]
          simp only [(B (ψ.toFun z)).map_smul, smul_smul, ← sub_smul]
          congr 1
          rw [← hy_eq, div_eq_mul_inv]
          cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · linear_combination
              -((k - z)⁻¹ * (oscExp false y z - oscExp false x₀ z -
                (h : ℂ) * (2 * Complex.I * z * oscExp false x₀ z))) *
              mul_inv_cancel₀ hden_ne
          · linear_combination
              -((k - z)⁻¹ * (oscExp true y z - oscExp true x₀ z -
                (h : ℂ) * (-2 * Complex.I * z * oscExp true x₀ z))) *
              mul_inv_cancel₀ hden_ne
        obtain rfl : instR₃ = NormedSpace.complexToReal :=
          normedSpace_real_eq_complexToReal_trace (E := E₃)
        simp only [halfPlaneCauchy_def]
        have hint_yx :
            IntegrableOn
              (fun a ↦ (k - a)⁻¹ • boundedOscExp plus upper y a •
                  (B (ψ.toFun a)) ((W.lowerWeight (by norm_num : (2 : ℝ) ≤ 4)).toFun a) -
                (k - a)⁻¹ • boundedOscExp plus upper x₀ a •
                  (B (ψ.toFun a)) ((W.lowerWeight (by norm_num : (2 : ℝ) ≤ 4)).toFun a))
              (halfPlane upper) volume := hint_y.sub hint_x₀
        have hint_hd :
            IntegrableOn
              (fun a ↦ ((if plus then (-2 : ℂ) else 2) * Complex.I) • (h : ℂ) •
                (k - a)⁻¹ • boundedOscExp plus upper x₀ a •
                  (B (ψ.toFun a))
                    ((W.mulSpectral.lowerWeight (by norm_num : (2 : ℝ) ≤ 4 - 1)).toFun a))
              (halfPlane upper) volume :=
          (hint_d.smul (h : ℂ)).smul ((if plus then (-2 : ℂ) else 2) * Complex.I)
        rw [← smul_sub, ← integral_sub hint_y hint_x₀,
          smul_comm h ((if plus then (-2 : ℂ) else 2) * Complex.I),
          ← IsScalarTower.algebraMap_smul ℂ h, Complex.coe_algebraMap,
          smul_comm (h : ℂ) (Real.pi : ℂ)⁻¹, ← integral_smul (h : ℂ),
          smul_comm ((if plus then (-2 : ℂ) else 2) * Complex.I) (Real.pi : ℂ)⁻¹,
          ← integral_smul ((if plus then (-2 : ℂ) else 2) * Complex.I),
          ← smul_sub, ← integral_sub hint_yx hint_hd]
        simp_rw [smul_comm ((if plus then (-2 : ℂ) else 2) * Complex.I) (h : ℂ)]
        rw [integral_congr_ae hae_diff, integral_congr_ae hae_rem, integral_smul, smul_comm]
      rw [heq_op, norm_smul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      have hop := hC upper (oscRemMult plus upper x₀ h) (measurable_oscRemMult plus upper x₀ h)
        (norm_oscRemMult_le_one hx₀ hy) B W.mulSq
      have hnorm_sq : W.mulSq.halfPlaneNorm upper ≤ ‖W‖ :=
        (W.halfPlaneNorm_mulSq_le upper).trans (W.halfPlaneNorm_le_norm upper)
      calc 2 * h ^ 2 * ‖halfPlaneCauchyCLM hp1 hq1 hμ2 hpqμ upper
            (oscRemMult plus upper x₀ h) (measurable_oscRemMult plus upper x₀ h)
            (norm_oscRemMult_le_one hx₀ hy) B W.mulSq‖
          ≤ 2 * h ^ 2 * (C * ‖B‖ * W.mulSq.halfPlaneNorm upper) := by gcongr
        _ ≤ 2 * h ^ 2 * (C * ‖B‖ * ‖W‖) := by gcongr
        _ = M * h ^ 2 := by ring
  rw [hasDerivAt_iff_tendsto, tendsto_zero_iff_norm_tendsto_zero]
  have hcont : Continuous (fun y : ℝ ↦ M * ‖y - x₀‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  have ht0 : Tendsto (fun y : ℝ ↦ M * ‖y - x₀‖) (𝓝 x₀) (𝓝 0) := by
    have h1 := (hcont.continuousAt (x := x₀)).tendsto
    simp only [sub_self, norm_zero, mul_zero] at h1
    exact h1
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht0
  filter_upwards [Metric.closedBall_mem_nhds x₀ hδ_pos] with y hy
  rw [mem_closedBall_iff_norm, Real.norm_eq_abs] at hy
  by_cases hyx : y = x₀
  · subst hyx
    simp
  · simp only [norm_mul, norm_inv, norm_norm]
    rw [← div_eq_inv_mul, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hyx)), mul_assoc, ← sq]
    exact hdiff_bound y hy

/-- Fréchet differentiability of `x ↦ halfPlaneOscCLM ... B W x` at every nonzero real `x₀`
with `(if upper then 1 else -1) * (if plus then 1 else -1) * x₀ < 0`. -/
theorem hasFDerivAt_halfPlaneOscCLM {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedSpace ℂ E₃] [IsScalarTower ℝ ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (plus upper : Bool) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (W : InvWeightedLp (ENNReal.ofReal q) 4 E₂)
    {x₀ : ℝ} (hx₀ : (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * x₀ < 0) :
    HasFDerivAt (halfPlaneOscCLM hp1 hq1 hμ2 hpqμ plus upper B W)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (halfPlaneOscDerivCLM hp1 hq1 hμ2 hpqμ plus upper B W x₀)) x₀ :=
  (hasDerivAt_halfPlaneOscCLM hp1 hq1 hμ2 hpqμ plus upper B W hx₀).hasFDerivAt

end ParameterDifferentiability

end PaperLib.VekuaCauchyTransform
