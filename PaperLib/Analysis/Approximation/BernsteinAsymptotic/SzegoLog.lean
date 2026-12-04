/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature

import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

/-!
# Szegő Logarithmic Geometric-Mean Integral for Jacobi Weights

Extends the Jacobi weight `Polynomial.jacobiWeight` from
`PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature` with endpoint-continuity and
exponent-additivity lemmas on `[-1, 1]`, evaluates the Chebyshev cosine logarithmic integrals
`∫ θ in 0..π, log (1 ∓ cos θ) = -π * log 2`, and establishes Szegő's logarithmic geometric-mean
integral for Jacobi weights and its exponential form.

## Main declarations

* `Polynomial.jacobiWeight_zero_apply`, `Polynomial.continuousOn_jacobiWeight_Icc`,
  `Polynomial.jacobiWeight_add`: evaluation at `0`, continuity on `[-1, 1]` for nonnegative
  exponents, and exponent multiplicativity on `[-1, 1]` for `Polynomial.jacobiWeight`.
* `Real.integral_log_one_sub_cos`, `Real.integral_log_one_add_cos`:
  `∫ θ in 0..π, log (1 ∓ cos θ) = -π * log 2`.
* `Polynomial.integral_log_jacobiWeight_div_sqrt`,
  `Polynomial.exp_integral_log_jacobiWeight_div_sqrt`:
  Szegő's logarithmic geometric-mean integral for Jacobi weights and its exponential evaluation
  `2 ^ (-ρα - ρβ)`.
-/

public section

noncomputable section

open scoped Real

namespace Polynomial

/-- At `x = 0`, `jacobiWeight ρα ρβ 0 = 1`. -/
@[simp, grind =]
theorem jacobiWeight_zero_apply (ρα ρβ : ℝ) : jacobiWeight ρα ρβ 0 = 1 := by
  simp [jacobiWeight_def]

/-- For `ρα, ρβ ≥ 0`, `jacobiWeight ρα ρβ` is continuous on the closed interval `[-1, 1]`. -/
theorem continuousOn_jacobiWeight_Icc {ρα ρβ : ℝ} (hα : 0 ≤ ρα) (hβ : 0 ≤ ρβ) :
    ContinuousOn (jacobiWeight ρα ρβ) (Set.Icc (-1 : ℝ) 1) := by
  have hfun : jacobiWeight ρα ρβ = fun x : ℝ ↦ (1 - x) ^ ρα * (1 + x) ^ ρβ := by
    ext x; exact jacobiWeight_def ρα ρβ x
  rw [hfun]
  exact (((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hα).mul
    ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hβ)).continuousOn

private lemma rpow_add_of_nonneg_exp {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x ^ a * x ^ b = x ^ (a + b) := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · exact (Real.rpow_add' hx hab).symm

/-- Multiplicativity of `jacobiWeight` in nonnegative exponents on `[-1, 1]`. -/
theorem jacobiWeight_add {ρα ρβ γα γβ x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hρα : 0 ≤ ρα) (hγα : 0 ≤ γα) (hρβ : 0 ≤ ρβ) (hγβ : 0 ≤ γβ) :
    jacobiWeight ρα ρβ x * jacobiWeight γα γβ x =
      jacobiWeight (ρα + γα) (ρβ + γβ) x := by
  simp only [jacobiWeight_def]
  rw [mul_mul_mul_comm, rpow_add_of_nonneg_exp (sub_nonneg.mpr hx.2) hρα hγα,
    rpow_add_of_nonneg_exp (by linarith [hx.1]) hρβ hγβ]

end Polynomial

private lemma one_sub_cos_eq_two_mul_sin_sq (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have hcos := Real.cos_two_mul (θ / 2)
  have hsq := Real.sin_sq_add_cos_sq (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hcos
  linarith

private lemma intervalIntegrable_log_sin_half :
    IntervalIntegrable (fun θ : ℝ ↦ Real.log (Real.sin (θ / 2))) MeasureTheory.volume 0 π := by
  have h := (intervalIntegrable_log_sin (a := 0) (b := π / 2)).comp_mul_left (c := (1 / 2 : ℝ))
  simpa [mul_comm, div_eq_mul_inv] using h

private lemma ae_mem_Ioo_of_uIoc :
    ∀ᵐ θ ∂MeasureTheory.volume,
      θ ∈ Set.uIoc (0 : ℝ) π → θ ∈ Set.Ioo (0 : ℝ) π := by
  rw [MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null (fun θ hθ ↦ ?_) (MeasureTheory.measure_singleton π)
  simp only [Set.mem_ofPred_eq, not_imp, Set.uIoc_of_le Real.pi_pos.le, Set.mem_Ioc, Set.mem_Ioo,
    not_and, not_lt, Set.mem_singleton_iff] at hθ ⊢
  exact le_antisymm hθ.1.2 (hθ.2 hθ.1.1)

private lemma ae_log_one_sub_cos :
    ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc (0 : ℝ) π →
      Real.log (1 - Real.cos θ) = Real.log 2 + 2 * Real.log (Real.sin (θ / 2)) := by
  filter_upwards [ae_mem_Ioo_of_uIoc] with θ hθ_imp hmem
  have hθ := hθ_imp hmem
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  rw [one_sub_cos_eq_two_mul_sin_sq,
    Real.log_mul two_ne_zero (pow_ne_zero 2 hsin_pos.ne'), Real.log_pow]
  ring

namespace Real

private lemma integral_log_sin_half :
    ∫ θ in (0 : ℝ)..π, log (sin (θ / 2)) = -π * log 2 := by
  have hsub := intervalIntegral.integral_comp_div
    (f := fun u ↦ log (sin u)) (a := (0 : ℝ)) (b := π) (c := (2 : ℝ)) two_ne_zero
  simp only [zero_div, smul_eq_mul] at hsub
  rw [hsub, integral_log_sin_zero_pi_div_two]
  ring

/-- Exact Chebyshev logarithmic integral `∫ θ in 0..π, log (1 - cos θ) = -π * log 2`. -/
theorem integral_log_one_sub_cos :
    ∫ θ in (0 : ℝ)..π, log (1 - cos θ) = -π * log 2 := by
  rw [intervalIntegral.integral_congr_ae ae_log_one_sub_cos,
    intervalIntegral.integral_add intervalIntegrable_const
      (intervalIntegrable_log_sin_half.const_mul 2),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_log_sin_half]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- Exact Chebyshev logarithmic integral `∫ θ in 0..π, log (1 + cos θ) = -π * log 2`. -/
theorem integral_log_one_add_cos :
    ∫ θ in (0 : ℝ)..π, log (1 + cos θ) = -π * log 2 := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (f := fun θ ↦ log (1 - cos θ)) (d := π) (a := (0 : ℝ)) (b := π)
  simp only [sub_self, sub_zero] at hcomp
  have heq : (fun θ : ℝ ↦ log (1 + cos θ)) = fun θ : ℝ ↦ log (1 - cos (π - θ)) := by
    ext θ; rw [cos_pi_sub]; ring_nf
  rw [heq, hcomp, integral_log_one_sub_cos]

end Real

namespace Polynomial

open Real

private lemma intervalIntegrable_log_one_sub_cos :
    IntervalIntegrable (fun θ : ℝ ↦ log (1 - cos θ)) MeasureTheory.volume 0 π := by
  refine ((intervalIntegrable_const (c := log 2)).add
    (intervalIntegrable_log_sin_half.const_mul 2)).congr_ae ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_log_one_sub_cos] with θ hθ hmem
  exact (hθ hmem).symm

private lemma intervalIntegrable_log_one_add_cos :
    IntervalIntegrable (fun θ : ℝ ↦ log (1 + cos θ)) MeasureTheory.volume 0 π := by
  have hcomp := (intervalIntegrable_log_one_sub_cos.comp_sub_left π).symm
  simp only [sub_self, sub_zero] at hcomp
  have heq : (fun θ : ℝ ↦ log (1 + cos θ)) = fun θ : ℝ ↦ log (1 - cos (π - θ)) := by
    ext θ; rw [cos_pi_sub]; ring_nf
  rwa [heq]

/-- **Szegő's geometric-mean logarithmic integral for Jacobi weights**: for all `ρα, ρβ : ℝ`,
`(1 / π) * ∫ x in (-1)..1, log (jacobiWeight ρα ρβ x) / √(1 - x ^ 2) = -(ρα + ρβ) * log 2`. -/
theorem integral_log_jacobiWeight_div_sqrt (ρα ρβ : ℝ) :
    (1 / π) * ∫ x in (-1 : ℝ)..1, log (jacobiWeight ρα ρβ x) / √(1 - x ^ 2) =
      -(ρα + ρβ) * log 2 := by
  have h_div : (fun x : ℝ ↦ log (jacobiWeight ρα ρβ x) / √(1 - x ^ 2)) =
      fun x : ℝ ↦ log (jacobiWeight ρα ρβ x) * √((1 - x ^ 2)⁻¹) := by
    ext x; rw [sqrt_inv, div_eq_mul_inv]
  rw [h_div, ← Polynomial.Chebyshev.integral_measureT,
    Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
  have hae : ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc (0 : ℝ) π →
      log (jacobiWeight ρα ρβ (cos θ)) =
        ρα * log (1 - cos θ) + ρβ * log (1 + cos θ) := by
    filter_upwards [ae_mem_Ioo_of_uIoc] with θ hθ_imp hmem
    have hθ := hθ_imp hmem
    have hcos_lt : cos θ < 1 := by
      rw [← cos_zero]
      exact strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
    have hcos_gt : -1 < cos θ := by
      simpa using cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
    have h1 : 0 < 1 - cos θ := sub_pos.mpr hcos_lt
    have h2 : 0 < 1 + cos θ := by linarith
    rw [jacobiWeight_def, log_mul (rpow_pos_of_pos h1 ρα).ne' (rpow_pos_of_pos h2 ρβ).ne',
      log_rpow h1, log_rpow h2]
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_add (intervalIntegrable_log_one_sub_cos.const_mul ρα)
      (intervalIntegrable_log_one_add_cos.const_mul ρβ),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_log_one_sub_cos, integral_log_one_add_cos]
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp; ring

/-- Exponential form of Szegő's geometric-mean integral for Jacobi weights:
`exp ((1 / π) * ∫ x in (-1)..1, log (jacobiWeight ρα ρβ x) / √(1 - x ^ 2)) = 2 ^ (-ρα - ρβ)`. -/
theorem exp_integral_log_jacobiWeight_div_sqrt (ρα ρβ : ℝ) :
    exp ((1 / π) * ∫ x in (-1 : ℝ)..1, log (jacobiWeight ρα ρβ x) / √(1 - x ^ 2)) =
      (2 : ℝ) ^ (-ρα - ρβ) := by
  rw [integral_log_jacobiWeight_div_sqrt, rpow_def_of_pos two_pos]
  ring_nf

end Polynomial

end
