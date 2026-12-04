/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Katsevich–Tovbis Eigenfunctions: Complex Geometry and Euler Integral Representation

Develops the complex-analytic geometry of the auxiliary phase `α(z)` and amplitude `R(z)` on the
open slit right half-plane `Ω = {z : ℂ | 0 < z.re ∧ z ∉ [0, 1]}`, together with Euler's integral
representation and analytic continuation of the Katsevich–Tovbis eigenfunctions `u(z; μ)`
associated with the finite Carleman integral operator `(K ψ)(x) = ∫_0^1 ψ(y) / (x + y) dy`.

## Main declarations

* `Complex.slitRightHalfPlane`: the open slit right half-plane
  `Ω = {z : ℂ | 0 < z.re ∧ z ∉ [0, 1]}`, with openness, path-connectedness, and slit-plane
  membership lemmas.
* `Complex.carlemanPhase`, `Complex.carlemanAmp`: the phase
  `α(z) = i * log ((1 - i * (z^2 - 1)^(1/2)) / z)` and amplitude
  `R(z) = z ^ (-1/2) * (z^2 - 1) ^ (-1/4)`, with `cos (carlemanPhase z) = z⁻¹`,
  `sin (carlemanPhase z) = (z^2 - 1)^(1/2) / z`, real specializations for `x > 1`, the identity
  `carlemanAmp z = z⁻¹ * (sin (carlemanPhase z)) ^ (-1/2)`, the open-strip phase bound
  `0 < (carlemanPhase z).re < π / 2` (`Complex.re_carlemanPhase_mem_Ioo`), and the tighter sector
  bound `π / (2 * p) < (carlemanPhase ((I * y) ^ (1 / p))).re < π / 2`
  (`Complex.re_carlemanPhase_I_mul_cpow_mem_Ioo`).
* `Complex.carlemanEigenfun`: the Euler integral representation of `u(z; μ)` on `0 < z.re`,
  satisfying `carlemanEigenfun 1 μ = 1`, agreement with
  `z ^ (-1/2 + I * μ) * ₂F₁ (1/4 + I * μ / 2) (3/4 + I * μ / 2) 1 (1 - z^2)` on `‖1 - z^2‖ < 1`,
  holomorphicity on `{z : ℂ | 0 < z.re}`, continuity in `μ`, and conjugation symmetry
  `starRingEnd ℂ (carlemanEigenfun z μ) = carlemanEigenfun (starRingEnd ℂ z) (-μ)`.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set
open scoped Topology Nat Interval

namespace Complex

/-! ### Slit right half-plane, phase `α(z)`, and amplitude `R(z)` -/

/-- The open slit right half-plane `Ω = {z : ℂ | 0 < z.re ∧ z ∉ [0, 1]}`. -/
@[expose] def slitRightHalfPlane : Set ℂ :=
  {z : ℂ | 0 < z.re ∧ ¬ (z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1)}

lemma slitRightHalfPlane_def :
    slitRightHalfPlane = {z : ℂ | 0 < z.re ∧ ¬ (z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1)} := rfl

@[simp, grind =]
lemma mem_slitRightHalfPlane_iff {z : ℂ} :
    z ∈ slitRightHalfPlane ↔ 0 < z.re ∧ ¬ (z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1) := Iff.rfl

lemma mem_slitRightHalfPlane_iff_not_mem_Icc {z : ℂ} :
    z ∈ slitRightHalfPlane ↔ 0 < z.re ∧ z ∉ ((↑) '' Icc (0 : ℝ) 1) := by
  simp only [mem_slitRightHalfPlane_iff, mem_image, mem_Icc, not_exists, not_and]
  refine and_congr_right fun _ ↦ ⟨fun h x hx hxz ↦ ?_, fun h him h0 h1 ↦ ?_⟩
  · subst hxz; exact h rfl hx.1 hx.2
  · exact h z.re ⟨h0, h1⟩ (Complex.ext rfl him.symm)

lemma ofReal_mem_slitRightHalfPlane_iff {x : ℝ} :
    (x : ℂ) ∈ slitRightHalfPlane ↔ 1 < x := by
  simp only [mem_slitRightHalfPlane_iff, ofReal_re, ofReal_im, true_and, not_and, not_le]
  exact ⟨fun ⟨hx0, h⟩ ↦ h hx0.le, fun hx1 ↦ ⟨zero_lt_one.trans hx1, fun _ ↦ hx1⟩⟩

lemma slitRightHalfPlane_subset_re_pos : slitRightHalfPlane ⊆ {z : ℂ | 0 < z.re} := fun _ hz ↦ hz.1

lemma mem_slitPlane_of_mem_slitRightHalfPlane {z : ℂ} (hz : z ∈ slitRightHalfPlane) :
    z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hz.1)

lemma ne_zero_of_mem_slitRightHalfPlane {z : ℂ} (hz : z ∈ slitRightHalfPlane) : z ≠ 0 :=
  slitPlane_ne_zero (mem_slitPlane_of_mem_slitRightHalfPlane hz)

lemma sq_sub_one_mem_slitPlane_of_mem_slitRightHalfPlane {z : ℂ} (hz : z ∈ slitRightHalfPlane) :
    z ^ 2 - 1 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    have h1 : 1 < z.re := by by_contra hle; exact hz.2 ⟨him, hz.1.le, not_lt.mp hle⟩
    rw [show z = (z.re : ℂ) from Complex.ext rfl him]; norm_cast; nlinarith
  · right
    have him2 : (z ^ 2 - 1).im = 2 * z.re * z.im := by simp [sq, mul_im]; ring
    rw [him2]; exact mul_ne_zero (mul_ne_zero two_ne_zero hz.1.ne') him

lemma sq_sub_one_ne_zero_of_mem_slitRightHalfPlane {z : ℂ} (hz : z ∈ slitRightHalfPlane) :
    z ^ 2 - 1 ≠ 0 := slitPlane_ne_zero (sq_sub_one_mem_slitPlane_of_mem_slitRightHalfPlane hz)

theorem isOpen_slitRightHalfPlane : IsOpen slitRightHalfPlane := by
  rw [show slitRightHalfPlane = {z : ℂ | 0 < z.re} ∩ ((↑) '' Icc (0 : ℝ) 1)ᶜ from
    Set.ext fun _ ↦ mem_slitRightHalfPlane_iff_not_mem_Icc]
  exact (isOpen_lt continuous_const continuous_re).inter
    (isCompact_Icc.image continuous_ofReal).isClosed.isOpen_compl

theorem isPathConnected_slitRightHalfPlane : IsPathConnected slitRightHalfPlane := by
  have h2_mem : (2 : ℂ) ∈ slitRightHalfPlane := ofReal_mem_slitRightHalfPlane_iff.mpr one_lt_two
  refine ⟨2, h2_mem, fun z hz ↦ ⟨⟨⟨fun t ↦ (1 - (t : ℝ)) • (2 : ℂ) + (t : ℝ) • z, by fun_prop⟩,
    by simp, by simp⟩, fun t ↦ ?_⟩⟩
  change (1 - (t : ℝ)) • (2 : ℂ) + (t : ℝ) • z ∈ slitRightHalfPlane
  rcases eq_or_lt_of_le t.2.1 with h0 | ht0
  · rw [← h0]; simp [h2_mem]
  · by_cases him : z.im = 0
    · have hz1 : 1 < z.re := by by_contra hle; exact hz.2 ⟨him, hz.1.le, not_lt.mp hle⟩
      have hre : 1 < ((1 - (t : ℝ)) • (2 : ℂ) + (t : ℝ) • z).re := by
        simp only [add_re, smul_re, smul_eq_mul, re_ofNat]; nlinarith [t.2.2, hz1]
      exact ⟨zero_lt_one.trans hre, fun h ↦ by linarith [h.2.2]⟩
    · refine ⟨by simp only [add_re, smul_re, smul_eq_mul, re_ofNat]
                 linarith [mul_nonneg (sub_nonneg.mpr t.2.2) (by norm_num : (0 : ℝ) ≤ 2),
                   mul_pos ht0 hz.1],
        fun h ↦ mul_ne_zero ht0.ne' him
          (by simpa [add_im, smul_im, smul_eq_mul] using h.1)⟩

theorem isConnected_slitRightHalfPlane : IsConnected slitRightHalfPlane :=
  isPathConnected_slitRightHalfPlane.isConnected

theorem isPreconnected_slitRightHalfPlane : IsPreconnected slitRightHalfPlane :=
  isConnected_slitRightHalfPlane.isPreconnected

/-- The auxiliary complex phase `α(z) = i * log ((1 - i * (z^2 - 1)^(1/2)) / z)` on the slit
right half-plane, satisfying `cos (carlemanPhase z) = z⁻¹`. -/
@[expose] def carlemanPhase (z : ℂ) : ℂ :=
  I * log ((1 - I * (z ^ 2 - 1) ^ ((1 : ℂ) / 2)) / z)

lemma carlemanPhase_def (z : ℂ) :
    carlemanPhase z = I * log ((1 - I * (z ^ 2 - 1) ^ ((1 : ℂ) / 2)) / z) := rfl

private lemma one_sub_I_mul_sqrt_sq_sub_one_mul_add (z : ℂ) :
    (1 - I * (z ^ 2 - 1) ^ ((1 : ℂ) / 2)) * (1 + I * (z ^ 2 - 1) ^ ((1 : ℂ) / 2)) = z ^ 2 := by
  have hsq : ((z ^ 2 - 1) ^ ((1 : ℂ) / 2)) ^ 2 = z ^ 2 - 1 := by
    by_cases h0 : z ^ 2 - 1 = 0 <;> [simp [h0]; (rw [sq, ← cpow_add _ _ h0]; norm_num)]
  calc _ = 1 - I ^ 2 * ((z ^ 2 - 1) ^ ((1 : ℂ) / 2)) ^ 2 := by ring
    _ = z ^ 2 := by rw [I_sq, hsq]; ring

private lemma carlemanPhase_arg_ne_zero {z : ℂ} (hz : z ∈ slitRightHalfPlane) :
    (1 - I * (z ^ 2 - 1) ^ ((1 : ℂ) / 2)) / z ≠ 0 := by
  refine div_ne_zero (fun h0 ↦ ?_) (ne_zero_of_mem_slitRightHalfPlane hz)
  have h := one_sub_I_mul_sqrt_sq_sub_one_mul_add z; rw [h0, zero_mul] at h
  exact ne_zero_of_mem_slitRightHalfPlane hz (sq_eq_zero_iff.mp h.symm)

private lemma carlemanPhase_arg_inv {z : ℂ} (hz : z ∈ slitRightHalfPlane) :
    ((1 - I * (z ^ 2 - 1) ^ ((1 : ℂ) / 2)) / z)⁻¹ =
      (1 + I * (z ^ 2 - 1) ^ ((1 : ℂ) / 2)) / z := by
  have hz0 := ne_zero_of_mem_slitRightHalfPlane hz
  have hmul := one_sub_I_mul_sqrt_sq_sub_one_mul_add z
  have h1m : 1 - I * (z ^ 2 - 1) ^ ((1 : ℂ) / 2) ≠ 0 := fun h0 ↦
    hz0 (sq_eq_zero_iff.mp (by rw [h0, zero_mul] at hmul; exact hmul.symm))
  rw [inv_div]; field_simp [hz0, h1m]; exact hmul.symm

private lemma carlemanPhase_arg_add_inv {z : ℂ} (hz : z ∈ slitRightHalfPlane) :
    ((1 - I * (z ^ 2 - 1) ^ ((1 : ℂ) / 2)) / z) +
      ((1 - I * (z ^ 2 - 1) ^ ((1 : ℂ) / 2)) / z)⁻¹ = 2 / z := by
  rw [carlemanPhase_arg_inv hz]; ring

lemma carlemanPhase_arg_mem_slitPlane {z : ℂ} (hz : z ∈ slitRightHalfPlane) :
    (1 - I * (z ^ 2 - 1) ^ ((1 : ℂ) / 2)) / z ∈ slitPlane := by
  set w := (1 - I * (z ^ 2 - 1) ^ ((1 : ℂ) / 2)) / z
  rw [mem_slitPlane_iff]; by_contra hnot; push Not at hnot
  have hre : w.re < 0 := lt_of_le_of_ne hnot.1 fun h0 ↦
    carlemanPhase_arg_ne_zero hz (Complex.ext h0 hnot.2)
  have hsum_re : (w + w⁻¹).re < 0 := by
    rw [show w = (w.re : ℂ) from Complex.ext rfl hnot.2, ← ofReal_inv, ← ofReal_add, ofReal_re]
    exact add_neg hre (inv_lt_zero.mpr hre)
  have hinv_re : 0 < z⁻¹.re :=
    inv_re z ▸ div_pos hz.1 (normSq_pos.mpr (ne_zero_of_mem_slitRightHalfPlane hz))
  have h2z_re : 0 < (2 / z).re := by
    rw [div_eq_mul_inv, show (2 : ℂ) * z⁻¹ = (2 : ℝ) • z⁻¹ by simp, smul_re, smul_eq_mul]; linarith
  rw [carlemanPhase_arg_add_inv hz] at hsum_re; linarith

theorem differentiableOn_carlemanPhase : DifferentiableOn ℂ carlemanPhase slitRightHalfPlane := by
  intro z hz
  have hsq : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ 2 - 1) z := by fun_prop
  exact ((((hsq.cpow_const (sq_sub_one_mem_slitPlane_of_mem_slitRightHalfPlane hz)).const_mul I
    |>.const_sub 1).div differentiableAt_id (ne_zero_of_mem_slitRightHalfPlane hz)).clog
    (carlemanPhase_arg_mem_slitPlane hz)).const_mul I |>.differentiableWithinAt

private lemma exp_carlemanPhase_mul_I {z : ℂ} (hz : z ∈ slitRightHalfPlane) :
    exp (carlemanPhase z * I) = ((1 - I * (z ^ 2 - 1) ^ ((1 : ℂ) / 2)) / z)⁻¹ ∧
      exp (-(carlemanPhase z) * I) = (1 - I * (z ^ 2 - 1) ^ ((1 : ℂ) / 2)) / z := by
  have hw0 := carlemanPhase_arg_ne_zero hz
  refine ⟨?_, ?_⟩ <;> simp only [carlemanPhase_def]
  · rw [mul_comm I, mul_assoc, I_mul_I, mul_neg_one, exp_neg, exp_log hw0]
  · rw [neg_mul, mul_comm I, mul_assoc, I_mul_I, mul_neg_one, neg_neg, exp_log hw0]

theorem cos_carlemanPhase {z : ℂ} (hz : z ∈ slitRightHalfPlane) :
    cos (carlemanPhase z) = z⁻¹ := by
  obtain ⟨h1, h2⟩ := exp_carlemanPhase_mul_I hz
  rw [Complex.cos, h1, h2, add_comm, carlemanPhase_arg_add_inv hz]; ring

theorem sin_carlemanPhase {z : ℂ} (hz : z ∈ slitRightHalfPlane) :
    sin (carlemanPhase z) = (z ^ 2 - 1) ^ ((1 : ℂ) / 2) / z := by
  obtain ⟨h1, h2⟩ := exp_carlemanPhase_mul_I hz
  rw [Complex.sin, h1, h2, carlemanPhase_arg_inv hz,
    show (((1 - I * (z ^ 2 - 1) ^ ((1 : ℂ) / 2)) / z) -
      ((1 + I * (z ^ 2 - 1) ^ ((1 : ℂ) / 2)) / z)) * I / 2 =
      -(I * I) * ((z ^ 2 - 1) ^ ((1 : ℂ) / 2) / z) by ring, I_mul_I]; ring

theorem carlemanPhase_ofReal {x : ℝ} (hx : 1 < x) :
    carlemanPhase (x : ℂ) = (Real.arccos x⁻¹ : ℂ) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hxsq : 0 < x ^ 2 - 1 := by nlinarith
  have hsqrt : ((x : ℂ) ^ 2 - 1) ^ ((1 : ℂ) / 2) = (Real.sqrt (x ^ 2 - 1) : ℂ) := by
    rw [show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← ofReal_pow, ← ofReal_one, ← ofReal_sub, ← ofReal_cpow hxsq.le, Real.sqrt_eq_rpow]
  set θ := Real.arccos x⁻¹
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr (inv_lt_one_of_one_lt₀ hx)
  have hθ_lt : θ < π / 2 := Real.arccos_lt_pi_div_two.mpr (inv_pos.mpr hx0)
  have hcos : Real.cos θ = x⁻¹ :=
    Real.cos_arccos (by linarith [inv_pos.mpr hx0]) (inv_le_one_of_one_le₀ hx.le)
  have hsin : Real.sin θ = Real.sqrt (x ^ 2 - 1) / x := by
    rw [Real.sin_arccos, show 1 - (x⁻¹) ^ 2 = (x ^ 2 - 1) / x ^ 2 by field_simp [hx0.ne'],
      Real.sqrt_div hxsq.le, Real.sqrt_sq hx0.le]
  have hw : (1 - I * ((x : ℂ) ^ 2 - 1) ^ ((1 : ℂ) / 2)) / (x : ℂ) = exp (((-θ : ℝ) : ℂ) * I) := by
    have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
    have hsum : ((x : ℂ)⁻¹ + (Real.sqrt (x ^ 2 - 1) / x : ℝ) * I) *
        ((x : ℂ)⁻¹ - (Real.sqrt (x ^ 2 - 1) / x : ℝ) * I) = 1 := by
      push_cast
      calc _ = ((x : ℂ)⁻¹) ^ 2 - ((Real.sqrt (x ^ 2 - 1) : ℂ) ^ 2 / x ^ 2) * I ^ 2 := by ring
        _ = 1 := by
          rw [I_sq, ← ofReal_pow, Real.sq_sqrt hxsq.le]; push_cast; field_simp [hx_ne]; ring
    rw [hsqrt, ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_ofReal_mul_I, hcos, hsin,
      ofReal_inv, inv_eq_of_mul_eq_one_right hsum]
    push_cast; field_simp [hx_ne]
  rw [carlemanPhase_def, hw, log_exp (by simp; linarith) (by simp; linarith),
    ofReal_neg, show I * (-(θ : ℂ) * I) = -(I * I) * (θ : ℂ) by ring, I_mul_I]; ring

/-- **Open-strip phase bound (`lem:expbnd`)**: for every `z ∈ slitRightHalfPlane`,
`0 < (carlemanPhase z).re ∧ (carlemanPhase z).re < π / 2`. -/
theorem re_carlemanPhase_mem_Ioo {z : ℂ} (hz : z ∈ slitRightHalfPlane) :
    (carlemanPhase z).re ∈ Ioo 0 (π / 2) := by
  let f : ℂ → ℝ := fun w ↦ (carlemanPhase w).re
  have hconn := (isPathConnected_slitRightHalfPlane.image'
    (continuous_re.comp_continuousOn
      differentiableOn_carlemanPhase.continuousOn)).isConnected.isPreconnected
  have h2 : f 2 = π / 3 := by
    rw [show f 2 = (carlemanPhase ((2 : ℝ) : ℂ)).re by simp [f],
      carlemanPhase_ofReal one_lt_two, ofReal_re,
      ← show Real.cos (π / 3) = (2 : ℝ)⁻¹ by norm_num [Real.cos_pi_div_three],
      Real.arccos_cos (by positivity) (by linarith [pi_pos])]
  have h0_not : (0 : ℝ) ∉ f '' slitRightHalfPlane := by
    rintro ⟨w, hw, hw0⟩
    have hcos := cos_carlemanPhase hw
    rw [Complex.ext (by simpa [f] using hw0) (by simp : (carlemanPhase w).im =
      (((carlemanPhase w).im : ℂ) * I).im), Complex.cos_mul_I, ← Complex.ofReal_cosh] at hcos
    have hw_real : w = (((Real.cosh (carlemanPhase w).im)⁻¹ : ℝ) : ℂ) := by
      simpa only [inv_inv, ofReal_inv] using congrArg Inv.inv hcos.symm
    exact (ofReal_mem_slitRightHalfPlane_iff.not.mpr
      (not_lt.mpr (inv_le_one_of_one_le₀ (Real.one_le_cosh _)))) (hw_real ▸ hw)
  have hpi_not : π / 2 ∉ f '' slitRightHalfPlane := by
    rintro ⟨w, hw, hwpi⟩
    have hcos := cos_carlemanPhase hw
    rw [Complex.ext (by simpa [f, div_ofNat_re] using hwpi) (by simp [div_ofNat_im] :
      (carlemanPhase w).im = ((π / 2 : ℂ) + ((carlemanPhase w).im : ℂ) * I).im),
      Complex.cos_add, Complex.cos_pi_div_two, Complex.sin_pi_div_two, zero_mul, zero_sub,
      one_mul, Complex.sin_mul_I] at hcos
    have hinv_re : (w⁻¹).re = 0 := by
      rw [← hcos, neg_re, mul_re, I_re, I_im, ← Complex.ofReal_sinh, ofReal_re, ofReal_im]; ring
    linarith [inv_re w ▸ div_pos hw.1 (normSq_pos.mpr (ne_zero_of_mem_slitRightHalfPlane hw))]
  have hmem2 : π / 3 ∈ f '' slitRightHalfPlane :=
    ⟨2, ofReal_mem_slitRightHalfPlane_iff.mpr one_lt_two, h2⟩
  refine ⟨?_, ?_⟩ <;> by_contra h
  · exact h0_not (hconn.Icc_subset ⟨z, hz, rfl⟩ hmem2 ⟨not_lt.mp h, by linarith [pi_pos]⟩)
  · exact hpi_not (hconn.Icc_subset hmem2 ⟨z, hz, rfl⟩ ⟨by linarith [pi_pos], not_lt.mp h⟩)

lemma re_sin_carlemanPhase_pos {z : ℂ} (hz : z ∈ slitRightHalfPlane) :
    0 < (sin (carlemanPhase z)).re := by
  have hmem := re_carlemanPhase_mem_Ioo hz
  have hsin_eq : (sin (carlemanPhase z)).re =
      Real.sin (carlemanPhase z).re * Real.cosh (carlemanPhase z).im := by
    conv_lhs =>
      rw [← re_add_im (carlemanPhase z), sin_add, cos_mul_I, sin_mul_I, ← ofReal_sin,
        ← ofReal_cos, ← ofReal_cosh, ← ofReal_sinh]
      simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
    ring
  rw [hsin_eq]
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hmem.1 (by linarith [hmem.2, pi_pos]))
    (Real.cosh_pos _)

lemma sin_carlemanPhase_mem_slitPlane {z : ℂ} (hz : z ∈ slitRightHalfPlane) :
    sin (carlemanPhase z) ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (re_sin_carlemanPhase_pos hz))

private lemma cpow_half_re_im_pos {w : ℂ} (hw_im : 0 < w.im) :
    0 < (w ^ ((1 : ℂ) / 2)).re ∧ 0 < (w ^ ((1 : ℂ) / 2)).im := by
  have hw0 : w ≠ 0 := fun h0 ↦ hw_im.ne' (by rw [h0, zero_im])
  have harg_pos : 0 < w.arg := lt_of_le_of_ne (arg_nonneg_iff.mpr hw_im.le)
    fun h0 ↦ hw_im.ne' (arg_eq_zero_iff.mp h0.symm).2
  have harg_lt : w.arg < π := arg_lt_pi_iff.mpr (Or.inr hw_im.ne')
  have hpow : w ^ ((1 : ℂ) / 2) =
      ((Real.exp (Real.log ‖w‖ / 2) : ℝ) : ℂ) * exp (((w.arg / 2 : ℝ) : ℂ) * I) := by
    rw [cpow_def_of_ne_zero hw0, Complex.ext (by simp [log_re] : (log w).re = _)
      (by simp [log_im] : (log w).im = ((Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * I).im),
      add_mul, exp_add, ofReal_exp]
    congr 2 <;> (push_cast; ring)
  have hexp := Real.exp_pos (Real.log ‖w‖ / 2)
  have hcos := Real.cos_pos_of_mem_Ioo (x := w.arg / 2) ⟨by linarith [pi_pos], by linarith⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi (x := w.arg / 2) (by linarith) (by linarith [pi_pos])
  rw [hpow, mul_re, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  exact ⟨by linarith [mul_pos hexp hcos], by linarith [mul_pos hexp hsin]⟩

/-- **Sectorial phase bound (`lem:iyp`)**: for `y > 0` and `p > 1`, the point
`z = (I * y) ^ (1 / p)` lies in `slitRightHalfPlane` and satisfies
`π / (2 * p) < (carlemanPhase z).re < π / 2`. -/
theorem re_carlemanPhase_I_mul_cpow_mem_Ioo {y p : ℝ} (hy : 0 < y) (hp : 1 < p) :
    let z := (I * (y : ℂ)) ^ (1 / (p : ℂ))
    z ∈ slitRightHalfPlane ∧ (carlemanPhase z).re ∈ Ioo (π / (2 * p)) (π / 2) := by
  intro z
  have hp0 : 0 < p := zero_lt_one.trans hp
  have harg_Iy : (I * (y : ℂ)).arg = π / 2 := by
    rw [mul_comm]
    simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using arg_mul_cos_add_sin_mul_I hy
      (θ := π / 2) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hlog_Iy : log (I * (y : ℂ)) = (Real.log y : ℂ) + ((π / 2 : ℝ) : ℂ) * I := by
    refine Complex.ext ?_ (by rw [log_im, harg_Iy]; simp)
    rw [log_re, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hy.le]; simp
  have hz_polar : z = ((y ^ (1 / p) : ℝ) : ℂ) * exp (((π / (2 * p) : ℝ) : ℂ) * I) := by
    dsimp only [z]
    rw [cpow_def_of_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hy.ne')), hlog_Iy,
      add_mul, exp_add, Real.rpow_def_of_pos hy, ofReal_exp]
    congr 2 <;> (push_cast; ring)
  have hθ_pos : 0 < π / (2 * p) := div_pos pi_pos (by positivity)
  have hθ_lt : π / (2 * p) < π / 2 :=
    (div_lt_div_iff_of_pos_left pi_pos (by positivity) two_pos).mpr (by linarith)
  have hz_re : 0 < z.re := by
    rw [hz_polar, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_ofReal_mul_I_re]
    exact mul_pos (Real.rpow_pos_of_pos hy _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩)
  have hz_im : 0 < z.im := by
    rw [hz_polar, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, exp_ofReal_mul_I_im]
    exact mul_pos (Real.rpow_pos_of_pos hy _)
      (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [pi_pos]))
  have hz_mem : z ∈ slitRightHalfPlane := ⟨hz_re, fun h ↦ hz_im.ne' h.1⟩
  refine ⟨hz_mem, ?_, (re_carlemanPhase_mem_Ioo hz_mem).2⟩
  have hz2 : z ^ 2 = ((y ^ (2 / p) : ℝ) : ℂ) * exp (((π / p : ℝ) : ℂ) * I) := by
    rw [hz_polar, mul_pow, ← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hy.le, ← exp_nat_mul]
    push_cast; ring_nf
  have hz2_im : 0 < (z ^ 2 - 1).im := by
    rw [sub_im, one_im, sub_zero, hz2, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      exp_ofReal_mul_I_im]
    exact mul_pos (Real.rpow_pos_of_pos hy _)
      (Real.sin_pos_of_pos_of_lt_pi (div_pos pi_pos hp0) (div_lt_self pi_pos hp))
  obtain ⟨hs_re, hs_im⟩ := cpow_half_re_im_pos hz2_im
  set u := 1 - I * (z ^ 2 - 1) ^ ((1 : ℂ) / 2)
  have hu_re : 0 < u.re := by simp only [u, sub_re, one_re, I_mul_re]; linarith
  have harg_u : u.arg < 0 := arg_neg_iff.mpr (by simp only [u, sub_im, one_im, I_mul_im]; linarith)
  have hz_arg : z.arg = π / (2 * p) := by
    rw [hz_polar, exp_ofReal_mul_I, ofReal_cos, ofReal_sin]
    exact arg_mul_cos_add_sin_mul_I (Real.rpow_pos_of_pos hy _) (θ := π / (2 * p))
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  rw [show (carlemanPhase z).re = -(u / z).arg by rw [carlemanPhase_def, I_mul_re, log_im],
    arg_div_of_re_pos hu_re hz_re, hz_arg]
  linarith

/-- The amplitude factor `R(z) = z^(-1/2) * (z^2 - 1)^(-1/4)` on the slit right half-plane. -/
@[expose] def carlemanAmp (z : ℂ) : ℂ :=
  z ^ (-(1 : ℂ) / 2) * (z ^ 2 - 1) ^ (-(1 : ℂ) / 4)

lemma carlemanAmp_def (z : ℂ) :
    carlemanAmp z = z ^ (-(1 : ℂ) / 2) * (z ^ 2 - 1) ^ (-(1 : ℂ) / 4) := rfl

lemma carlemanAmp_ne_zero {z : ℂ} (hz : z ∈ slitRightHalfPlane) : carlemanAmp z ≠ 0 :=
  mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (ne_zero_of_mem_slitRightHalfPlane hz)))
    (cpow_ne_zero_iff.mpr (Or.inl (sq_sub_one_ne_zero_of_mem_slitRightHalfPlane hz)))

theorem carlemanAmp_ofReal {x : ℝ} (hx : 1 < x) :
    carlemanAmp (x : ℂ) = ((x ^ (-(1 : ℝ) / 2) * (x ^ 2 - 1) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) := by
  have hx0 : 0 ≤ x := (zero_lt_one.trans hx).le
  have hxsq : 0 ≤ x ^ 2 - 1 := by nlinarith
  rw [carlemanAmp_def, ofReal_mul, show -(1 : ℂ) / 2 = ((-(1 : ℝ) / 2 : ℝ) : ℂ) by norm_num,
    show -(1 : ℂ) / 4 = ((-(1 : ℝ) / 4 : ℝ) : ℂ) by norm_num,
    ← ofReal_cpow hx0, ← ofReal_pow, ← ofReal_one, ← ofReal_sub, ← ofReal_cpow hxsq]

private lemma frequently_ofReal_mem_nhdsNE {x₀ : ℝ} {P : ℂ → Prop}
    (hP : ∀ᶠ x : ℝ in 𝓝 x₀, P (x : ℂ)) : ∃ᶠ z : ℂ in 𝓝[≠] (x₀ : ℂ), P z := by
  have hT : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hx ↦ ofReal_inj.not.mpr hx)⟩
  exact hT.frequently (hP.filter_mono nhdsWithin_le_nhds).frequently

theorem carlemanAmp_eq_inv_mul_sin_carlemanPhase_cpow {z : ℂ} (hz : z ∈ slitRightHalfPlane) :
    carlemanAmp z = z⁻¹ * (sin (carlemanPhase z)) ^ (-(1 : ℂ) / 2) := by
  have han_l : AnalyticOnNhd ℂ carlemanAmp slitRightHalfPlane :=
    (DifferentiableOn.analyticOnNhd (fun w hw ↦ by
      have hsq : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ 2 - 1) w := by fun_prop
      exact ((differentiableAt_id.cpow_const (c := -(1 : ℂ) / 2)
        (mem_slitPlane_of_mem_slitRightHalfPlane hw)).mul (hsq.cpow_const (c := -(1 : ℂ) / 4)
        (sq_sub_one_mem_slitPlane_of_mem_slitRightHalfPlane hw))).differentiableWithinAt)
      isOpen_slitRightHalfPlane)
  have han_r : AnalyticOnNhd ℂ
      (fun w ↦ w⁻¹ * (sin (carlemanPhase w)) ^ (-(1 : ℂ) / 2)) slitRightHalfPlane :=
    (DifferentiableOn.analyticOnNhd (fun w hw ↦
      ((differentiableAt_inv (ne_zero_of_mem_slitRightHalfPlane hw)).mul
        ((differentiableAt_sin.comp w (differentiableOn_carlemanPhase.differentiableAt
          (isOpen_slitRightHalfPlane.mem_nhds hw))).cpow_const
          (sin_carlemanPhase_mem_slitPlane hw))).differentiableWithinAt)
      isOpen_slitRightHalfPlane)
  have heq_real : ∀ x : ℝ, 1 < x →
      carlemanAmp (x : ℂ) = (x : ℂ)⁻¹ * (sin (carlemanPhase (x : ℂ))) ^ (-(1 : ℂ) / 2) := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hxsq : 0 < x ^ 2 - 1 := by nlinarith
    have hsin : sin (carlemanPhase (x : ℂ)) = ((Real.sqrt (x ^ 2 - 1) / x : ℝ) : ℂ) := by
      rw [sin_carlemanPhase (ofReal_mem_slitRightHalfPlane_iff.mpr hx),
        show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← ofReal_pow, ← ofReal_one, ← ofReal_sub, ← ofReal_cpow hxsq.le, Real.sqrt_eq_rpow,
        ofReal_div]
    rw [carlemanAmp_ofReal hx, hsin, show -(1 : ℂ) / 2 = ((-1 / 2 : ℝ) : ℂ) by norm_num,
      ← ofReal_cpow (by positivity), ← ofReal_inv, ← ofReal_mul]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.div_rpow (Real.rpow_nonneg hxsq.le _) hx0.le,
      ← Real.rpow_mul hxsq.le, div_eq_mul_inv (a := (x ^ 2 - 1) ^ _),
      ← Real.rpow_neg hx0.le, ← mul_assoc, mul_comm x⁻¹, mul_assoc, ← Real.rpow_neg_one x,
      ← Real.rpow_add hx0]
    norm_num; ring
  exact han_l.eqOn_of_preconnected_of_frequently_eq han_r isPreconnected_slitRightHalfPlane
    (ofReal_mem_slitRightHalfPlane_iff.mpr one_lt_two)
    (frequently_ofReal_mem_nhdsNE ((eventually_gt_nhds one_lt_two).mono heq_real)) hz

/-! ### Euler integral definition and analytic properties of `u(z; μ)` -/

/-- The Katsevich–Tovbis eigenfunction `u(z; μ)` of the finite Carleman operator, defined on the
open right half-plane `{z : ℂ | 0 < z.re}` via Euler's integral representation. -/
@[expose] def carlemanEigenfun (z : ℂ) (μ : ℝ) : ℂ :=
  z ^ (-(1 : ℂ) / 2 + I * (μ : ℂ)) *
    (sin (3 * (π : ℂ) / 4 + I * ((π * μ / 2 : ℝ) : ℂ)) / (π : ℂ)) *
    ∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ (-(1 : ℂ) / 4 + I * ((μ / 2 : ℝ) : ℂ)) *
      (1 - (t : ℂ)) ^ (-(3 : ℂ) / 4 - I * ((μ / 2 : ℝ) : ℂ)) *
      (1 - (1 - z ^ 2) * (t : ℂ)) ^ (-(1 : ℂ) / 4 - I * ((μ / 2 : ℝ) : ℂ))

lemma carlemanEigenfun_def (z : ℂ) (μ : ℝ) :
    carlemanEigenfun z μ =
      z ^ (-(1 : ℂ) / 2 + I * (μ : ℂ)) *
        (sin (3 * (π : ℂ) / 4 + I * ((π * μ / 2 : ℝ) : ℂ)) / (π : ℂ)) *
        ∫ t in (0 : ℝ)..1,
          (t : ℂ) ^ (-(1 : ℂ) / 4 + I * ((μ / 2 : ℝ) : ℂ)) *
          (1 - (t : ℂ)) ^ (-(3 : ℂ) / 4 - I * ((μ / 2 : ℝ) : ℂ)) *
          (1 - (1 - z ^ 2) * (t : ℂ)) ^ (-(1 : ℂ) / 4 - I * ((μ / 2 : ℝ) : ℂ)) := rfl

private lemma norm_cpow_le_rpow_mul_exp {w : ℂ} (hw : w ≠ 0) (s : ℂ) :
    ‖w ^ s‖ ≤ ‖w‖ ^ s.re * Real.exp (π * |s.im|) := by
  rw [cpow_def_of_ne_zero hw, norm_exp, mul_re, log_re, log_im,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hw), ← Real.exp_add]
  have hle : -(w.arg * s.im) ≤ π * |s.im| := (le_abs_self _).trans
    (by rw [abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_right (abs_arg_le_pi w) (abs_nonneg _))
  exact Real.exp_le_exp.mpr (by linarith)

private lemma arg_ne_pi_of_mem_slitPlane {w : ℂ} (hw : w ∈ slitPlane) : w.arg ≠ π := by
  rw [Ne, arg_eq_pi_iff]; rintro ⟨hre, him⟩
  rcases mem_slitPlane_iff.mp hw with h | h <;> [linarith; exact h him]

private lemma one_sub_one_sub_sq_mul_mem_slitPlane {z : ℂ} (hz : 0 < z.re)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 - (1 - z ^ 2) * (t : ℂ) ∈ slitPlane := by
  rw [show 1 - (1 - z ^ 2) * (t : ℂ) = ((1 - t : ℝ) : ℂ) + (t : ℂ) * z ^ 2 by push_cast; ring,
    mem_slitPlane_iff]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · left; simp
  · by_cases him : z.im = 0
    · left
      rw [show z = (z.re : ℂ) from Complex.ext rfl him, add_re, ofReal_re, ← ofReal_pow,
        ← ofReal_mul, ofReal_re]
      nlinarith [sub_nonneg.mpr ht.2, mul_pos ht0 (sq_pos_of_pos hz)]
    · right
      have him2 : (((1 - t : ℝ) : ℂ) + (t : ℂ) * z ^ 2).im = t * (2 * z.re * z.im) := by
        simp only [add_im, ofReal_im, zero_add, mul_im, ofReal_re, zero_mul, add_zero, sq]; ring
      rw [him2]; exact mul_ne_zero ht0.ne' (mul_ne_zero (mul_ne_zero two_ne_zero hz.ne') him)

private lemma exists_pos_norm_le_one_sub_sq_mul {z₀ : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < z₀.re) :
    ∃ c > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.closedBall z₀ r,
      c ≤ ‖1 - (1 - z ^ 2) * (t : ℂ)‖ := by
  let S : Set (ℝ × ℝ × ℝ) :=
    Icc 0 1 ×ˢ (Icc (z₀.re - r) (z₀.re + r) ×ˢ Icc (z₀.im - r) (z₀.im + r))
  let g : ℝ × ℝ × ℝ → ℝ := fun p ↦ ‖1 - (1 - ((p.2.1 : ℂ) + I * (p.2.2 : ℂ)) ^ 2) * (p.1 : ℂ)‖
  have hcomp : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hne : S.Nonempty := ⟨(0, z₀.re, z₀.im), left_mem_Icc.mpr zero_le_one,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmk : Continuous (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + I * (q.2 : ℂ)) :=
    (continuous_ofReal.comp continuous_fst).add
      (continuous_const.mul (continuous_ofReal.comp continuous_snd))
  have hcont : Continuous g :=
    (continuous_const.sub ((continuous_const.sub ((hmk.comp continuous_snd).pow 2)).mul
      (continuous_ofReal.comp continuous_fst))).norm
  obtain ⟨⟨t₀, x₀, y₀⟩, hm, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hx₀ : 0 < ((x₀ : ℂ) + I * (y₀ : ℂ)).re := by simp; linarith [hm.2.1.1]
  refine ⟨g (t₀, x₀, y₀),
    norm_pos_iff.mpr (slitPlane_ne_zero (one_sub_one_sub_sq_mul_mem_slitPlane hx₀ hm.1)),
    fun t ht z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hre := abs_sub_le_iff.mp ((abs_re_le_norm (z - z₀)).trans hz)
  have him := abs_sub_le_iff.mp ((abs_im_le_norm (z - z₀)).trans hz)
  have hmem : (t, z.re, z.im) ∈ S := ⟨ht, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hle : g (t₀, x₀, y₀) ≤ g (t, z.re, z.im) := isMinOn_iff.mp hmin _ hmem
  simpa only [g, mul_comm I (z.im : ℂ), re_add_im] using hle

private lemma norm_ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖(x : ℂ) ^ s‖ = x ^ s.re := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), norm_exp,
    mul_re, ← ofReal_log hx.le, ofReal_re, ofReal_im, zero_mul, sub_zero, Real.rpow_def_of_pos hx]

private lemma ae_mem_Ioo_of_mem_uIoc :
    ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 := by
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)] with t ht1 ht
  exact ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩

private noncomputable def eulerBetaWeight (μ t : ℝ) : ℂ :=
  (t : ℂ) ^ (-(1 : ℂ) / 4 + I * ((μ / 2 : ℝ) : ℂ)) *
    (1 - (t : ℂ)) ^ (-(3 : ℂ) / 4 - I * ((μ / 2 : ℝ) : ℂ))

private lemma intervalIntegrable_eulerBetaWeight (μ : ℝ) :
    IntervalIntegrable (eulerBetaWeight μ) volume 0 1 := by
  convert betaIntegral_convergent (u := (3 : ℂ) / 4 + I * ((μ / 2 : ℝ) : ℂ))
    (v := (1 : ℂ) / 4 - I * ((μ / 2 : ℝ) : ℂ)) (by simp) (by simp) using 3
  simp only [eulerBetaWeight]; ring_nf

private lemma norm_eulerBetaWeight (μ : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖eulerBetaWeight μ t‖ = t ^ (-(1 : ℝ) / 4) * (1 - t) ^ (-(3 : ℝ) / 4) := by
  simp only [eulerBetaWeight, norm_mul]
  rw [norm_ofReal_cpow_of_pos ht.1, ← ofReal_one, ← ofReal_sub,
    norm_ofReal_cpow_of_pos (sub_pos.mpr ht.2)]; simp [div_ofNat_re]

private lemma intervalIntegrable_beta_kernel :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 4) * (1 - t) ^ (-(3 : ℝ) / 4)) volume 0 1 := by
  simpa only [show (3 : ℝ) / 4 - 1 = -(1 : ℝ) / 4 by norm_num,
    show (1 : ℝ) / 4 - 1 = -(3 : ℝ) / 4 by norm_num] using
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := 3 / 4) (b := 1 / 4)
      (by norm_num) (by norm_num) (u := 0) (v := 1) (by simp) (by simp)

private lemma intervalIntegrable_euler_integrand {z : ℂ} (hz : 0 < z.re) (μ : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ eulerBetaWeight μ t *
      (1 - (1 - z ^ 2) * (t : ℂ)) ^ (-(1 : ℂ) / 4 - I * ((μ / 2 : ℝ) : ℂ))) volume 0 1 :=
  (intervalIntegrable_eulerBetaWeight μ).mul_continuousOn
    (continuousOn_of_forall_continuousAt fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      exact (continuous_const.sub (continuous_const.mul continuous_ofReal)).continuousAt.cpow
        continuousAt_const (one_sub_one_sub_sq_mul_mem_slitPlane hz ht))

private lemma sin_three_pi_div_four_add_ne_zero (μ : ℝ) :
    sin (3 * (π : ℂ) / 4 + I * ((π * μ / 2 : ℝ) : ℂ)) ≠ 0 := by
  intro h0; obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp h0
  have hpi : 3 * π / 4 = (k : ℝ) * π := by
    simpa [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, div_ofNat_re] using
      congrArg Complex.re hk
  have hk_eq : (k : ℝ) = 3 / 4 := mul_right_cancel₀ pi_ne_zero (by linarith)
  have h4 : (4 * k : ℤ) = 3 := by exact_mod_cast (by linarith : (4 * k : ℝ) = 3)
  omega

/-- Normalization at `z = 1`: `carlemanEigenfun 1 μ = 1` for all `μ : ℝ`. -/
@[simp]
theorem carlemanEigenfun_one (μ : ℝ) : carlemanEigenfun 1 μ = 1 := by
  set b : ℂ := (3 : ℂ) / 4 + I * ((μ / 2 : ℝ) : ℂ)
  have hint : (∫ t in (0 : ℝ)..1, eulerBetaWeight μ t *
      (1 - (1 - (1 : ℂ) ^ 2) * (t : ℂ)) ^ (-(1 : ℂ) / 4 - I * ((μ / 2 : ℝ) : ℂ))) =
      betaIntegral b (1 - b) := by
    rw [betaIntegral]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [eulerBetaWeight, one_pow, sub_self, zero_mul, sub_zero, one_cpow, mul_one]
    congr 2 <;> simp [b] <;> ring
  have hbeta : betaIntegral b (1 - b) = (π : ℂ) / sin ((π : ℂ) * b) := by
    rw [betaIntegral_eq_Gamma_mul_div b (1 - b) (by simp [b]) (by simp [b]; norm_num),
      add_sub_cancel, Gamma_one, div_one, Gamma_mul_Gamma_one_sub]
  have hsin_eq : (π : ℂ) * b = 3 * (π : ℂ) / 4 + I * ((π * μ / 2 : ℝ) : ℂ) := by
    simp only [b]; push_cast; ring
  rw [carlemanEigenfun_def, one_cpow, one_mul]
  change (sin (3 * (π : ℂ) / 4 + I * ((π * μ / 2 : ℝ) : ℂ)) / (π : ℂ)) *
    (∫ t in (0 : ℝ)..1, eulerBetaWeight μ t *
      (1 - (1 - (1 : ℂ) ^ 2) * (t : ℂ)) ^ (-(1 : ℂ) / 4 - I * ((μ / 2 : ℝ) : ℂ))) = 1
  rw [hint, hbeta, hsin_eq, div_mul_div_comm, mul_comm (sin _) (π : ℂ),
    mul_div_mul_left _ _ (ofReal_ne_zero.mpr pi_ne_zero),
    div_self (sin_three_pi_div_four_add_ne_zero μ)]

private lemma neg_one_pow_mul_ringChoose_neg (a : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * Ring.choose (-a) n = (ascPochhammer ℂ n).eval a / (n ! : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℂ) * Ring.choose (-a) (n + 1) =
        Ring.choose (-a) n * (-a - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-a) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℂ) ^ n * (n ! : ℂ) * (-hchoose) + (a + (n : ℂ)) * hprev

private lemma hasSum_one_sub_cpow_neg (a : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / (n ! : ℂ) * w ^ n) ((1 - w) ^ (-a)) := by
  have hw_ball : -w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_neg]; exact ENNReal.ofReal_lt_one.mpr hw
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -a)).hasSum hw_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul w, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-a) n),
    neg_one_pow_mul_ringChoose_neg]

/-- Hypergeometric power-series identity on `‖1 - z ^ 2‖ < 1`:
`carlemanEigenfun z μ = z ^ (-1/2 + I * μ) * ₂F₁(1/4 + I * μ/2, 3/4 + I * μ/2; 1; 1 - z^2)`. -/
theorem carlemanEigenfun_eq_ordinaryHypergeometric {z : ℂ} (hw : ‖1 - z ^ 2‖ < 1) (μ : ℝ) :
    carlemanEigenfun z μ =
      z ^ (-(1 : ℂ) / 2 + I * (μ : ℂ)) *
        ₂F₁ ((1 : ℂ) / 4 + I * ((μ / 2 : ℝ) : ℂ))
          ((3 : ℂ) / 4 + I * ((μ / 2 : ℝ) : ℂ)) 1 (1 - z ^ 2) := by
  set a : ℂ := (1 : ℂ) / 4 + I * ((μ / 2 : ℝ) : ℂ)
  set b : ℂ := (3 : ℂ) / 4 + I * ((μ / 2 : ℝ) : ℂ)
  let c : ℕ → ℂ := fun n ↦ (ascPochhammer ℂ n).eval a / (n ! : ℂ) * (1 - z ^ 2) ^ n
  let F : ℕ → ℝ → ℂ := fun n t ↦ eulerBetaWeight μ t * (t : ℂ) ^ n * c n
  let B : ℕ → ℝ → ℝ := fun n t ↦ ‖c n‖ * (t ^ (-(1 : ℝ) / 4) * (1 - t) ^ (-(3 : ℝ) / 4))
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ι 0 1)) := fun n ↦ by
    have hwt : AEStronglyMeasurable (eulerBetaWeight μ) (volume.restrict (Ι 0 1)) := by
      rw [uIoc_of_le zero_le_one]
      exact (intervalIntegrable_eulerBetaWeight μ).1.aestronglyMeasurable
    exact (hwt.mul (Continuous.aestronglyMeasurable (by fun_prop))).mul_const (c n)
  have h_bound : ∀ n, ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ‖F n t‖ ≤ B n t := fun n ↦ by
    filter_upwards [ae_mem_Ioo_of_mem_uIoc] with t ht hmem
    have htn : ‖(t : ℂ) ^ n‖ ≤ 1 := by
      rw [norm_pow, norm_real, Real.norm_of_nonneg (ht hmem).1.le]
      exact pow_le_one₀ (ht hmem).1.le (ht hmem).2.le
    calc ‖F n t‖ = ‖eulerBetaWeight μ t‖ * ‖(t : ℂ) ^ n‖ * ‖c n‖ := by simp only [F, norm_mul]
      _ ≤ ‖eulerBetaWeight μ t‖ * 1 * ‖c n‖ := by gcongr
      _ = B n t := by simp only [B, norm_eulerBetaWeight μ (ht hmem)]; ring
  have hc_sum : Summable (fun n ↦ ‖c n‖) := by
    have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a (1 : ℂ) (1 : ℂ)
    have hmem : (‖1 - z ^ 2‖ : ℂ) ∈
        Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a (1 : ℂ) (1 : ℂ)).radius :=
      Metric.eball_subset_eball hrad (by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_real,
          Real.norm_of_nonneg (norm_nonneg _)]
        exact ENNReal.ofReal_lt_one.mpr hw)
    refine ((ordinaryHypergeometricSeries ℂ a (1 : ℂ) (1 : ℂ)).summable_norm_apply hmem).congr
      fun n ↦ ?_
    rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow, norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    simp only [c, ascPochhammer_eval_one, norm_mul, norm_pow, norm_inv, norm_div]
    field_simp [norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n ! : ℂ) ≠ 0)]
  have h_sum_B : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → Summable (fun n ↦ B n t) :=
    Eventually.of_forall fun t _ ↦ hc_sum.mul_right _
  have h_int_B : IntervalIntegrable (fun t ↦ ∑' n, B n t) volume 0 1 := by
    rw [show (fun t ↦ ∑' n, B n t) =
      fun t ↦ (∑' n, ‖c n‖) * (t ^ (-(1 : ℝ) / 4) * (1 - t) ^ (-(3 : ℝ) / 4)) from
      funext fun _ ↦ tsum_mul_right]
    exact intervalIntegrable_beta_kernel.const_mul _
  have h_lim : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → HasSum (fun n ↦ F n t)
      (eulerBetaWeight μ t * (1 - (1 - z ^ 2) * (t : ℂ)) ^ (-a)) := by
    filter_upwards [ae_mem_Ioo_of_mem_uIoc] with t ht hmem
    have hwt1 : ‖(1 - z ^ 2) * (t : ℂ)‖ < 1 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (ht hmem).1.le]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ht hmem).2.le).trans_lt hw
    exact ((hasSum_one_sub_cpow_neg a hwt1).mul_left (eulerBetaWeight μ t)).congr_fun fun n ↦ by
      simp only [F, c, mul_pow]; ring
  have hsum_int := intervalIntegral.hasSum_integral_of_dominated_convergence B hF_meas h_bound
    h_sum_B h_int_B h_lim
  have hsin_eq : (π : ℂ) * b = 3 * (π : ℂ) / 4 + I * ((π * μ / 2 : ℝ) : ℂ) := by
    simp only [b]; push_cast; ring
  have hsin_ne : sin ((π : ℂ) * b) ≠ 0 := hsin_eq ▸ sin_three_pi_div_four_add_ne_zero μ
  have hb_ne : ∀ k : ℕ, b ≠ -(k : ℂ) := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [b, add_re, div_ofNat_re, re_ofNat, mul_re, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero, neg_re, natCast_re] at hre
    have hpos : (0 : ℝ) < 3 / 4 + (k : ℝ) := by positivity
    exact hpos.ne' (by linear_combination hre)
  have hterm : HasSum (fun n : ℕ ↦ (sin ((π : ℂ) * b) / (π : ℂ)) * ∫ t in (0 : ℝ)..1, F n t)
      (₂F₁ a b 1 (1 - z ^ 2)) := by
    refine (hasSum_ordinaryHypergeometric a b 1 hw).congr_fun fun n ↦ ?_
    have hcongr : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
        F n t = ((t : ℂ) ^ ((b + n) - 1) * (1 - (t : ℂ)) ^ ((1 - b) - 1)) * c n := by
      filter_upwards [ae_mem_Ioo_of_mem_uIoc] with t ht hmem
      have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ht hmem).1.ne'
      have h1 : (t : ℂ) ^ (-(1 : ℂ) / 4 + I * ((μ / 2 : ℝ) : ℂ)) * (t : ℂ) ^ n =
          (t : ℂ) ^ ((b + n) - 1) := by
        rw [← cpow_natCast (t : ℂ) n, ← cpow_add _ _ ht_ne]; congr 1; simp only [b]; ring
      have h2 : (1 - (t : ℂ)) ^ (-(3 : ℂ) / 4 - I * ((μ / 2 : ℝ) : ℂ)) =
          (1 - (t : ℂ)) ^ ((1 - b) - 1) := by congr 1; simp only [b]; ring
      calc F n t = ((t : ℂ) ^ (-(1 : ℂ) / 4 + I * ((μ / 2 : ℝ) : ℂ)) * (t : ℂ) ^ n) *
            (1 - (t : ℂ)) ^ (-(3 : ℂ) / 4 - I * ((μ / 2 : ℝ) : ℂ)) * c n := by
              simp only [F, eulerBetaWeight]; ring
        _ = ((t : ℂ) ^ ((b + n) - 1) * (1 - (t : ℂ)) ^ ((1 - b) - 1)) * c n := by rw [h1, h2]
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_mul_const,
      show ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (b + n - 1) * (1 - (t : ℂ)) ^ (1 - b - 1) =
        betaIntegral (b + n) (1 - b) from rfl,
      betaIntegral_eq_Gamma_mul_div (b + n) (1 - b)
        (by simp only [b, add_re, div_ofNat_re, re_ofNat, mul_re, I_re, I_im, ofReal_re,
              ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, natCast_re]; positivity)
        (by simp [b]; norm_num),
      show (b + (n : ℂ)) + (1 - b) = (n : ℂ) + 1 by ring, Gamma_nat_eq_factorial,
      (div_eq_iff (Gamma_ne_zero_of_re_pos (by simp [b]))).mp (Gamma_add_nat_div_Gamma_eq b hb_ne),
      show (ascPochhammer ℂ n).eval b * Gamma b * Gamma (1 - b) =
        (ascPochhammer ℂ n).eval b * (Gamma b * Gamma (1 - b)) by ring, Gamma_mul_Gamma_one_sub]
    simp only [c, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    field_simp [ofReal_ne_zero.mpr pi_ne_zero, hsin_ne,
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n ! : ℂ) ≠ 0)]
  rw [carlemanEigenfun_def, mul_assoc, ← hsin_eq]
  congr 1
  convert (hsum_int.mul_left (sin ((π : ℂ) * b) / (π : ℂ))).unique hterm using 2
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [eulerBetaWeight, a, mul_assoc]; ring_nf

/-- Holomorphicity of `carlemanEigenfun (·) μ` on the open right half-plane `{z : ℂ | 0 < z.re}`. -/
theorem differentiableOn_carlemanEigenfun (μ : ℝ) :
    DifferentiableOn ℂ (fun z ↦ carlemanEigenfun z μ) {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀; change 0 < z₀.re at hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  have hpre : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ (-(1 : ℂ) / 2 + I * (μ : ℂ)) *
      (sin (3 * (π : ℂ) / 4 + I * ((π * μ / 2 : ℝ) : ℂ)) / (π : ℂ))) z₀ :=
    (DifferentiableAt.cpow_const differentiableAt_id
      (mem_slitPlane_iff.mpr (Or.inl hz₀))).mul_const _
  set r : ℝ := z₀.re / 2 with hr_def
  have hr : 0 < r := half_pos hz₀
  have hball_sub : Metric.closedBall z₀ r ⊆ {z : ℂ | 0 < z.re} := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre := (le_abs_self _).trans (by simpa [sub_re] using abs_re_le_norm (z₀ - z))
    rw [norm_sub_rev] at hre; change 0 < z.re
    have hr_lt : r < z₀.re := hr_def ▸ half_lt_self hz₀
    linarith
  obtain ⟨c, hc0, hc_le⟩ := exists_pos_norm_le_one_sub_sq_mul hr.le (hr_def ▸ half_lt_self hz₀)
  let a' : ℂ := -(1 : ℂ) / 4 - I * ((μ / 2 : ℝ) : ℂ)
  let F : ℂ → ℝ → ℂ := fun z t ↦ eulerBetaWeight μ t * (1 - (1 - z ^ 2) * (t : ℂ)) ^ a'
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    eulerBetaWeight μ t * (a' * (1 - (1 - z ^ 2) * (t : ℂ)) ^ (a' - 1) * (2 * z * (t : ℂ)))
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ι 0 1)) := by
    filter_upwards [isOpen_lt continuous_const continuous_re |>.mem_nhds hz₀] with z hz
    rw [uIoc_of_le zero_le_one]
    exact (intervalIntegrable_euler_integrand hz μ).1.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ι 0 1)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦
        a' * (1 - (1 - z₀ ^ 2) * (t : ℂ)) ^ (a' - 1) * (2 * z₀ * (t : ℂ))) (Icc 0 1) :=
      continuousOn_of_forall_continuousAt fun t ht ↦
        (((continuous_const.sub (continuous_const.mul continuous_ofReal)).continuousAt.cpow
          continuousAt_const (one_sub_one_sub_sq_mul_mem_slitPlane hz₀ ht)).const_mul a').mul
          (continuous_const.mul continuous_ofReal).continuousAt
    rw [uIoc_of_le zero_le_one]
    exact ((intervalIntegrable_eulerBetaWeight μ).mul_continuousOn
      (by simpa [uIcc_of_le zero_le_one] using hcont)).1.aestronglyMeasurable
  set C : ℝ := ‖a'‖ * (c ^ (-(5 : ℝ) / 4) * Real.exp (π * |a'.im|)) * (2 * (‖z₀‖ + r))
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ z ∈ Metric.ball z₀ r,
      ‖F' z t‖ ≤ C * (t ^ (-(1 : ℝ) / 4) * (1 - t) ^ (-(3 : ℝ) / 4)) := by
    filter_upwards [ae_mem_Ioo_of_mem_uIoc] with t ht hmem z hz
    obtain ⟨ht0, ht1⟩ := ht hmem
    have hz_cb : z ∈ Metric.closedBall z₀ r := Metric.ball_subset_closedBall hz
    have hzt_ne := slitPlane_ne_zero
      (one_sub_one_sub_sq_mul_mem_slitPlane (hball_sub hz_cb) ⟨ht0.le, ht1.le⟩)
    have ha'_re : (a' - 1).re = -(5 : ℝ) / 4 := by
      simp only [a', sub_re, div_ofNat_re, neg_re, one_re, mul_re, I_re, I_im, ofReal_re,
        ofReal_im, zero_mul, mul_zero, sub_zero]; norm_num
    have ha'_im : (a' - 1).im = a'.im := by simp [a']
    have hcp_bd : ‖(1 - (1 - z ^ 2) * (t : ℂ)) ^ (a' - 1)‖ ≤
        c ^ (-(5 : ℝ) / 4) * Real.exp (π * |a'.im|) := by
      refine (norm_cpow_le_rpow_mul_exp hzt_ne (a' - 1)).trans ?_
      rw [ha'_re, ha'_im]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hc0 (hc_le t ⟨ht0.le, ht1.le⟩ z hz_cb) (by norm_num))
        (Real.exp_pos _).le
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + r := by
      calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
        _ ≤ ‖z₀‖ + r := (norm_add_le _ _).trans
            (by gcongr; rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hz).le)
    have h2zt_bd : ‖2 * z * (t : ℂ)‖ ≤ 2 * (‖z₀‖ + r) := by
      rw [norm_mul, norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg ht0.le]
      exact (mul_le_mul_of_nonneg_left ht1.le (by positivity)).trans (by linarith)
    have hrest_bd : ‖a' * (1 - (1 - z ^ 2) * (t : ℂ)) ^ (a' - 1) * (2 * z * (t : ℂ))‖ ≤ C := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hcp_bd (norm_nonneg _)) h2zt_bd
        (norm_nonneg _) (by positivity)
    have hnorm_F : ‖F' z t‖ = ‖eulerBetaWeight μ t‖ *
        ‖a' * (1 - (1 - z ^ 2) * (t : ℂ)) ^ (a' - 1) * (2 * z * (t : ℂ))‖ := by simp [F']
    rw [hnorm_F, norm_eulerBetaWeight μ (ht hmem), mul_comm C]
    gcongr
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ z ∈ Metric.ball z₀ r,
      HasDerivAt (fun w ↦ F w t) (F' z t) z := by
    filter_upwards [ae_mem_Ioo_of_mem_uIoc] with t ht hmem z hz
    have hzt_slit := one_sub_one_sub_sq_mul_mem_slitPlane
      (hball_sub (Metric.ball_subset_closedBall hz)) ⟨(ht hmem).1.le, (ht hmem).2.le⟩
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - (1 - w ^ 2) * (t : ℂ)) (2 * z * (t : ℂ)) z := by
      convert ((hasDerivAt_const z (1 : ℂ)).sub (by simpa using hasDerivAt_pow 2 z)).mul_const
        (t : ℂ) |>.const_sub 1 using 1; ring
    simpa only [F, F', a'] using (HasDerivAt.cpow_const hlin hzt_slit (c := a')).const_mul _
  have hd_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hr) hF_meas (intervalIntegrable_euler_integrand hz₀ μ) hF'_meas
    h_bound (intervalIntegrable_beta_kernel.const_mul C) h_diff).2
  have heq : (fun z ↦ carlemanEigenfun z μ) = fun z ↦
      (z ^ (-(1 : ℂ) / 2 + I * (μ : ℂ)) *
        (sin (3 * (π : ℂ) / 4 + I * ((π * μ / 2 : ℝ) : ℂ)) / (π : ℂ))) *
      ∫ t in (0 : ℝ)..1, F z t :=
    funext fun _ ↦ by simp only [carlemanEigenfun_def, F, a', eulerBetaWeight, mul_assoc]
  rw [heq]; exact hpre.mul hd_int.differentiableAt

/-- Continuity of `μ ↦ carlemanEigenfun z μ` for every `z` with `0 < z.re`. -/
theorem continuous_carlemanEigenfun_param {z : ℂ} (hz : 0 < z.re) :
    Continuous (fun μ : ℝ ↦ carlemanEigenfun z μ) := by
  have hpre : Continuous (fun μ : ℝ ↦ z ^ (-(1 : ℂ) / 2 + I * (μ : ℂ)) *
      (sin (3 * (π : ℂ) / 4 + I * ((π * μ / 2 : ℝ) : ℂ)) / (π : ℂ))) :=
    (continuous_const.cpow (by fun_prop)
      fun _ ↦ mem_slitPlane_iff.mpr (Or.inl hz)).mul (by fun_prop)
  let F : ℝ → ℝ → ℂ := fun μ t ↦
    eulerBetaWeight μ t * (1 - (1 - z ^ 2) * (t : ℂ)) ^ (-(1 : ℂ) / 4 - I * ((μ / 2 : ℝ) : ℂ))
  have heq : (fun μ : ℝ ↦ carlemanEigenfun z μ) = fun μ : ℝ ↦
      (z ^ (-(1 : ℂ) / 2 + I * (μ : ℂ)) *
        (sin (3 * (π : ℂ) / 4 + I * ((π * μ / 2 : ℝ) : ℂ)) / (π : ℂ))) *
      ∫ t in (0 : ℝ)..1, F μ t :=
    funext fun _ ↦ by simp only [carlemanEigenfun_def, F, eulerBetaWeight, mul_assoc]
  rw [heq]; refine hpre.mul (continuous_iff_continuousAt.mpr fun μ₀ ↦ ?_)
  obtain ⟨c, hc0, hc_le⟩ := exists_pos_norm_le_one_sub_sq_mul (z₀ := z) (r := 0) le_rfl hz
  set C : ℝ := c ^ (-(1 : ℝ) / 4) * Real.exp (π * ((|μ₀| + 1) / 2))
  have hF_meas : ∀ᶠ μ in 𝓝 μ₀, AEStronglyMeasurable (F μ) (volume.restrict (Ι 0 1)) :=
    Eventually.of_forall fun μ ↦ by
      rw [uIoc_of_le zero_le_one]
      exact (intervalIntegrable_euler_integrand hz μ).1.aestronglyMeasurable
  have h_bound : ∀ᶠ μ in 𝓝 μ₀, ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      ‖F μ t‖ ≤ C * (t ^ (-(1 : ℝ) / 4) * (1 - t) ^ (-(3 : ℝ) / 4)) := by
    filter_upwards [Metric.ball_mem_nhds μ₀ one_pos] with μ hμ
    have hμ_abs : |μ / 2| ≤ (|μ₀| + 1) / 2 := by
      have h1 : |μ| ≤ |μ₀| + 1 := by
        calc |μ| = |μ₀ + (μ - μ₀)| := by ring_nf
          _ ≤ |μ₀| + 1 := (abs_add_le _ _).trans (by gcongr; exact (Metric.mem_ball.mp hμ).le)
      rw [abs_div, abs_two]; exact div_le_div_of_nonneg_right h1 zero_le_two
    filter_upwards [ae_mem_Ioo_of_mem_uIoc] with t ht hmem
    have hzt_ne := slitPlane_ne_zero
      (one_sub_one_sub_sq_mul_mem_slitPlane hz ⟨(ht hmem).1.le, (ht hmem).2.le⟩)
    have hzt_bd : ‖(1 - (1 - z ^ 2) * (t : ℂ)) ^ (-(1 : ℂ) / 4 - I * ((μ / 2 : ℝ) : ℂ))‖ ≤ C := by
      refine (norm_cpow_le_rpow_mul_exp hzt_ne _).trans ?_
      have hre : (-(1 : ℂ) / 4 - I * ((μ / 2 : ℝ) : ℂ)).re = -(1 : ℝ) / 4 := by
        simp [sub_re, mul_re]
      have him : |(-(1 : ℂ) / 4 - I * ((μ / 2 : ℝ) : ℂ)).im| = |μ / 2| := by
        simp [sub_im, mul_im]
      rw [hre, him]
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hc0
        (hc_le t ⟨(ht hmem).1.le, (ht hmem).2.le⟩ z (Metric.mem_closedBall_self le_rfl))
        (by norm_num)) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hμ_abs pi_pos.le))
        (Real.exp_pos _).le (by positivity)
    have hnorm_F : ‖F μ t‖ = ‖eulerBetaWeight μ t‖ *
        ‖(1 - (1 - z ^ 2) * (t : ℂ)) ^ (-(1 : ℂ) / 4 - I * ((μ / 2 : ℝ) : ℂ))‖ := by simp [F]
    rw [hnorm_F, norm_eulerBetaWeight μ (ht hmem), mul_comm C]
    exact mul_le_mul_of_nonneg_left hzt_bd
      (mul_nonneg (Real.rpow_nonneg (ht hmem).1.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr (ht hmem).2.le) _))
  have h_cont : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ContinuousAt (fun μ ↦ F μ t) μ₀ := by
    filter_upwards [ae_mem_Ioo_of_mem_uIoc] with t ht hmem
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ht hmem).1.ne'
    have h1t_ne : 1 - (t : ℂ) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr (sub_pos.mpr (ht hmem).2).ne'
    have hzt_ne := slitPlane_ne_zero
      (one_sub_one_sub_sq_mul_mem_slitPlane hz ⟨(ht hmem).1.le, (ht hmem).2.le⟩)
    exact ((ContinuousAt.const_cpow (by fun_prop) (Or.inl ht_ne)).mul
      (ContinuousAt.const_cpow (by fun_prop) (Or.inl h1t_ne))).mul
      (ContinuousAt.const_cpow (by fun_prop) (Or.inl hzt_ne))
  exact intervalIntegral.continuousAt_of_dominated_interval hF_meas h_bound
    (intervalIntegrable_beta_kernel.const_mul C) h_cont

/-- Continuity of `μ ↦ carlemanEigenfun z μ` on `[0, ∞)` for every `z` with `0 < z.re`. -/
theorem continuousOn_carlemanEigenfun_param {z : ℂ} (hz : 0 < z.re) :
    ContinuousOn (fun μ : ℝ ↦ carlemanEigenfun z μ) (Ici 0) :=
  (continuous_carlemanEigenfun_param hz).continuousOn

private lemma conj_cpow_of_slit {w : ℂ} (hw : w ∈ slitPlane) (s : ℂ) :
    starRingEnd ℂ (w ^ s) = (starRingEnd ℂ w) ^ (starRingEnd ℂ s) := by
  have h := cpow_conj w (starRingEnd ℂ s) (arg_ne_pi_of_mem_slitPlane hw)
  rw [conj_conj] at h; exact (congrArg (starRingEnd ℂ) h).trans (conj_conj _)

/-- Complex-conjugation symmetry:
`starRingEnd ℂ (carlemanEigenfun z μ) = carlemanEigenfun (starRingEnd ℂ z) (-μ)` for `0 < z.re`. -/
theorem carlemanEigenfun_conj {z : ℂ} (hz : 0 < z.re) (μ : ℝ) :
    starRingEnd ℂ (carlemanEigenfun z μ) = carlemanEigenfun (starRingEnd ℂ z) (-μ) := by
  have h1 : starRingEnd ℂ (z ^ (-(1 : ℂ) / 2 + I * (μ : ℂ))) =
      (starRingEnd ℂ z) ^ (-(1 : ℂ) / 2 + I * ((-μ : ℝ) : ℂ)) := by
    rw [conj_cpow_of_slit (mem_slitPlane_iff.mpr (Or.inl hz))]; congr 1
    simp only [map_add, map_div₀, map_neg, map_one, map_ofNat, map_mul, conj_I, conj_ofReal,
      ofReal_neg]; ring
  have h2 : starRingEnd ℂ (sin (3 * (π : ℂ) / 4 + I * ((π * μ / 2 : ℝ) : ℂ)) / (π : ℂ)) =
      sin (3 * (π : ℂ) / 4 + I * ((π * (-μ) / 2 : ℝ) : ℂ)) / (π : ℂ) := by
    rw [map_div₀, ← sin_conj]
    simp only [map_add, map_div₀, map_mul, map_ofNat, conj_ofReal, conj_I]; push_cast
    congr 2; ring
  have h3 : starRingEnd ℂ (∫ t in (0 : ℝ)..1,
      eulerBetaWeight μ t * (1 - (1 - z ^ 2) * (t : ℂ)) ^ (-(1 : ℂ) / 4 - I * ((μ / 2 : ℝ) : ℂ))) =
      ∫ t in (0 : ℝ)..1, eulerBetaWeight (-μ) t *
        (1 - (1 - (starRingEnd ℂ z) ^ 2) * (t : ℂ)) ^
          (-(1 : ℂ) / 4 - I * ((-μ / 2 : ℝ) : ℂ)) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_mem_uIoc] with t ht hmem
    obtain ⟨ht0, ht1⟩ := ht hmem
    rw [map_mul, eulerBetaWeight, map_mul, conj_cpow_of_slit (mem_slitPlane_iff.mpr (Or.inl ht0)),
      conj_cpow_of_slit (mem_slitPlane_iff.mpr (Or.inl (by simp [sub_pos.mpr ht1]))),
      conj_cpow_of_slit (one_sub_one_sub_sq_mul_mem_slitPlane hz ⟨ht0.le, ht1.le⟩)]
    simp only [eulerBetaWeight, conj_ofReal, map_sub, map_add, map_neg, map_div₀, map_one,
      map_ofNat, map_mul, map_pow, conj_I]
    push_cast; ring_nf
  rw [carlemanEigenfun_def, carlemanEigenfun_def, map_mul, map_mul, h1, h2]
  exact congrArg (_ * ·) h3

/-! ### Non-vacuity witnesses -/

example : (2 : ℂ) ∈ slitRightHalfPlane := ofReal_mem_slitRightHalfPlane_iff.mpr one_lt_two

example : (1 + I : ℂ) ∈ slitRightHalfPlane :=
  ⟨by simp, fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using h.1)⟩

example : ((1 / 2 : ℝ) : ℂ) ∉ slitRightHalfPlane :=
  ofReal_mem_slitRightHalfPlane_iff.not.mpr (by norm_num)

example : (1 : ℂ) ∉ slitRightHalfPlane := by simp

example : carlemanEigenfun 1 0 = 1 := carlemanEigenfun_one 0

end Complex
