/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bernoulli-Type Superlinear Differential Inequalities and Blow-Up Lower Bounds

This module develops explicit antiderivatives, last-passage time reductions, and asymptotic
lower bounds on finite-time blow-up for superlinear scalar ordinary differential inequalities of
Bernoulli type `E'(t) ≤ A * E(t) ^ (3/2) + B * E(t) ^ 2` (`A > 0`, `B ≥ 0`), together with exact
witnesses and sharpness counterexamples:

1. **Explicit Bernoulli antiderivative and asymptotic lower bound**: the separated reciprocal
   antiderivative `ODE.bernoulliBlowUpAntideriv A B E₁ E₂` of `(A * y^(3/2) + B * y^2)⁻¹`,
   its logarithmic argument `ODE.bernoulliBlowUpLogArg`, and its `E₂ → +∞` limit
   `ODE.bernoulliBlowUpAsymptoticLB A B E₀` with `ODE.bernoulliBlowUpAsymptoticLogArg`. We prove
   explicit domain-guarded identities at `E₁ = E₂` and `B = 0`, strict positivity of
   `bernoulliBlowUpAsymptoticLB`, and strict improvement over `2 / (A * √E₀)` when `B > 0`.
2. **Antiderivative calculus and asymptotic convergence**: exact pointwise derivatives
   `ODE.hasDerivAt_bernoulliBlowUpAntideriv` and `ODE.hasDerivAt_bernoulliBlowUpAntideriv_rpow`
   on `(0, ∞)`, and convergence `ODE.tendsto_bernoulliBlowUpAntideriv_atTop` as `y → +∞`.
3. **Last-passage time and `limsup` blow-up time lower bounds**: existence of a last-passage time
   `ODE.exists_lastPassageTime_on_Icc` for continuous functions on `[a, b]` without monotonicity
   assumptions; ODI integration `ODE.bernoulliBlowUpAntideriv_le_sub_of_odi` via
   `antitoneOn_of_hasDerivWithinAt_nonpos` (requiring no integrability of `E'`); finite-time
   evaluations `ODE.bernoulliBlowUpAntideriv_le_of_blowUp` and
   `ODE.bernoulliBlowUpAntideriv_lt_of_blowUp`; and full `limsup` blow-up lower bounds
   `ODE.bernoulliBlowUpAsymptoticLB_le_of_limsup_blowUp` (in both `y * √y` and `y ^ (3/2)` forms,
   and both unbounded-reach and `ENNReal.ofReal` `Filter.limsup = ⊤` formulations), plus the
   pure-`3/2` specialization `ODE.two_div_le_of_limsup_blowUp_zero_quad` and rearranged form
   `ODE.two_div_le_sub_log_of_limsup_blowUp`.
4. **Positive witness and sharpness counterexample**: `ODE.blowUpCounterexampleTime` and
   `ODE.blowUpCounterexampleProfile` realize exact equality `tStar = 2 / (A * √E₀)` at `B = 0`
   (`ODE.exists_eq_two_div_blowUp_zero_quad`) and refute omitting the negative logarithmic term when
   `B > 0` (`ODE.exists_blowUp_lt_two_div_of_pos_quad`).

## Main declarations

* `ODE.bernoulliBlowUpLogArg`, `ODE.bernoulliBlowUpAntideriv`,
  `ODE.bernoulliBlowUpAsymptoticLogArg`, `ODE.bernoulliBlowUpAsymptoticLB`: explicit antiderivative
  and asymptotic blow-up lower bound, with `_def` and `@[simp, grind =] _apply` APIs.
* `ODE.bernoulliBlowUpAntideriv_self`, `ODE.bernoulliBlowUpAntideriv_zero_quad`,
  `ODE.bernoulliBlowUpAsymptoticLB_zero_quad`, `ODE.bernoulliBlowUpAsymptoticLogArg_pos`,
  `ODE.bernoulliBlowUpAsymptoticLogArg_lt_one`, `ODE.bernoulliBlowUpAsymptoticLB_lt_two_div`,
  `ODE.bernoulliBlowUpAsymptoticLB_pos`: algebraic specializations, signs, and strict bounds.
* `ODE.hasDerivAt_bernoulliBlowUpAntideriv`, `ODE.hasDerivAt_bernoulliBlowUpAntideriv_rpow`,
  `ODE.tendsto_bernoulliBlowUpAntideriv_atTop`: derivative and `atTop` limit laws.
* `ODE.exists_lastPassageTime_on_Icc`, `ODE.bernoulliBlowUpAntideriv_le_sub_of_odi`,
  `ODE.bernoulliBlowUpAntideriv_le_sub_of_odi_rpow`, `ODE.bernoulliBlowUpAntideriv_le_of_blowUp`,
  `ODE.bernoulliBlowUpAntideriv_le_of_blowUp_rpow`, `ODE.bernoulliBlowUpAntideriv_lt_of_blowUp`:
  last-passage and finite-time ODI bounds.
* `ODE.bernoulliBlowUpAsymptoticLB_le_of_blowUp`,
  `ODE.bernoulliBlowUpAsymptoticLB_le_of_blowUp_rpow`,
  `ODE.bernoulliBlowUpAsymptoticLB_le_of_limsup_blowUp`,
  `ODE.bernoulliBlowUpAsymptoticLB_le_of_limsup_blowUp_rpow`,
  `ODE.two_div_le_of_limsup_blowUp_zero_quad`, `ODE.two_div_le_sub_log_of_limsup_blowUp`:
  asymptotic blow-up time lower bounds under full `limsup` blow-up.
* `ODE.blowUpCounterexampleTime`, `ODE.blowUpCounterexampleProfile`,
  `ODE.hasDerivAt_blowUpCounterexampleProfile_zero_quad`,
  `ODE.exists_eq_two_div_blowUp_zero_quad`, `ODE.exists_blowUp_lt_two_div_of_pos_quad`: exact
  `B = 0` saturation witness and `B > 0` sharpness counterexample.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace ODE

/-! ### Core definitions and algebraic API -/

section CoreDefs

/-- Logarithmic argument appearing in the separated antiderivative of
`(A * y ^ (3 / 2) + B * y ^ 2)⁻¹` between `E₁` and `E₂`. -/
def bernoulliBlowUpLogArg (A B E₁ E₂ : ℝ) : ℝ :=
  E₁ * (A + B * Real.sqrt E₂) ^ 2 / (E₂ * (A + B * Real.sqrt E₁) ^ 2)

/-- Explicit defining formula for `ODE.bernoulliBlowUpLogArg`. -/
theorem bernoulliBlowUpLogArg_def (A B E₁ : ℝ) :
    bernoulliBlowUpLogArg A B E₁ = fun E₂ ↦
      E₁ * (A + B * Real.sqrt E₂) ^ 2 / (E₂ * (A + B * Real.sqrt E₁) ^ 2) := rfl

/-- Pointwise evaluation formula for `ODE.bernoulliBlowUpLogArg`. -/
@[simp, grind =]
theorem bernoulliBlowUpLogArg_apply (A B E₁ E₂ : ℝ) :
    bernoulliBlowUpLogArg A B E₁ E₂ =
      E₁ * (A + B * Real.sqrt E₂) ^ 2 / (E₂ * (A + B * Real.sqrt E₁) ^ 2) := rfl

/-- Explicit antiderivative `∫_{E₁}^{E₂} (A * y ^ (3 / 2) + B * y ^ 2)⁻¹ dy` for `A > 0`,
`B ≥ 0`, and `E₁, E₂ > 0`. -/
def bernoulliBlowUpAntideriv (A B E₁ E₂ : ℝ) : ℝ :=
  (2 / A) * (1 / Real.sqrt E₁ - 1 / Real.sqrt E₂) +
    (B / A ^ 2) * Real.log (bernoulliBlowUpLogArg A B E₁ E₂)

/-- Explicit defining formula for `ODE.bernoulliBlowUpAntideriv`. -/
theorem bernoulliBlowUpAntideriv_def (A B E₁ : ℝ) :
    bernoulliBlowUpAntideriv A B E₁ = fun E₂ ↦
      (2 / A) * (1 / Real.sqrt E₁ - 1 / Real.sqrt E₂) +
        (B / A ^ 2) * Real.log (bernoulliBlowUpLogArg A B E₁ E₂) := rfl

/-- Pointwise evaluation formula for `ODE.bernoulliBlowUpAntideriv`. -/
@[simp, grind =]
theorem bernoulliBlowUpAntideriv_apply (A B E₁ E₂ : ℝ) :
    bernoulliBlowUpAntideriv A B E₁ E₂ =
      (2 / A) * (1 / Real.sqrt E₁ - 1 / Real.sqrt E₂) +
        (B / A ^ 2) * Real.log (bernoulliBlowUpLogArg A B E₁ E₂) := rfl

/-- Limiting logarithmic argument `lim_{E₂ → +∞} bernoulliBlowUpLogArg A B E₀ E₂`. -/
def bernoulliBlowUpAsymptoticLogArg (A B E₀ : ℝ) : ℝ :=
  E₀ * B ^ 2 / (A + B * Real.sqrt E₀) ^ 2

/-- Explicit defining formula for `ODE.bernoulliBlowUpAsymptoticLogArg`. -/
theorem bernoulliBlowUpAsymptoticLogArg_def (A B : ℝ) :
    bernoulliBlowUpAsymptoticLogArg A B = fun E₀ ↦
      E₀ * B ^ 2 / (A + B * Real.sqrt E₀) ^ 2 := rfl

/-- Pointwise evaluation formula for `ODE.bernoulliBlowUpAsymptoticLogArg`. -/
@[simp, grind =]
theorem bernoulliBlowUpAsymptoticLogArg_apply (A B E₀ : ℝ) :
    bernoulliBlowUpAsymptoticLogArg A B E₀ = E₀ * B ^ 2 / (A + B * Real.sqrt E₀) ^ 2 := rfl

/-- Asymptotic blow-up time lower bound
`∫_{E₀}^{+∞} (A * y ^ (3 / 2) + B * y ^ 2)⁻¹ dy`. -/
def bernoulliBlowUpAsymptoticLB (A B E₀ : ℝ) : ℝ :=
  2 / (A * Real.sqrt E₀) + (B / A ^ 2) * Real.log (bernoulliBlowUpAsymptoticLogArg A B E₀)

/-- Explicit defining formula for `ODE.bernoulliBlowUpAsymptoticLB`. -/
theorem bernoulliBlowUpAsymptoticLB_def (A B : ℝ) :
    bernoulliBlowUpAsymptoticLB A B = fun E₀ ↦
      2 / (A * Real.sqrt E₀) +
        (B / A ^ 2) * Real.log (bernoulliBlowUpAsymptoticLogArg A B E₀) := rfl

/-- Pointwise evaluation formula for `ODE.bernoulliBlowUpAsymptoticLB`. -/
@[simp, grind =]
theorem bernoulliBlowUpAsymptoticLB_apply (A B E₀ : ℝ) :
    bernoulliBlowUpAsymptoticLB A B E₀ =
      2 / (A * Real.sqrt E₀) +
        (B / A ^ 2) * Real.log (bernoulliBlowUpAsymptoticLogArg A B E₀) := rfl

/-- Positivity of `ODE.bernoulliBlowUpLogArg` when endpoints are positive and
`A + B * √Eᵢ ≠ 0`. -/
theorem bernoulliBlowUpLogArg_pos {A B E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (h₁ : A + B * Real.sqrt E₁ ≠ 0) (h₂ : A + B * Real.sqrt E₂ ≠ 0) :
    0 < bernoulliBlowUpLogArg A B E₁ E₂ := by
  rw [bernoulliBlowUpLogArg_apply]
  exact div_pos (mul_pos hE₁ (sq_pos_of_ne_zero h₂)) (mul_pos hE₂ (sq_pos_of_ne_zero h₁))

/-- At equal positive endpoints with `A + B * √E₁ ≠ 0`, `ODE.bernoulliBlowUpLogArg`
equals `1`. -/
theorem bernoulliBlowUpLogArg_self (A B E₁ : ℝ) (hE₁ : 0 < E₁)
    (hAB : A + B * Real.sqrt E₁ ≠ 0) :
    bernoulliBlowUpLogArg A B E₁ E₁ = 1 := by
  rw [bernoulliBlowUpLogArg_apply]
  exact div_self (mul_ne_zero hE₁.ne' (pow_ne_zero 2 hAB))

/-- At equal positive endpoints with `A + B * √E₁ ≠ 0`, `ODE.bernoulliBlowUpAntideriv`
vanishes. -/
theorem bernoulliBlowUpAntideriv_self (A B E₁ : ℝ) (hE₁ : 0 < E₁)
    (hAB : A + B * Real.sqrt E₁ ≠ 0) :
    bernoulliBlowUpAntideriv A B E₁ E₁ = 0 := by
  rw [bernoulliBlowUpAntideriv_apply, bernoulliBlowUpLogArg_self A B E₁ hE₁ hAB]
  simp

/-- Specialization of `ODE.bernoulliBlowUpAntideriv` to the pure-`3/2` case `B = 0`. -/
theorem bernoulliBlowUpAntideriv_zero_quad (A E₁ E₂ : ℝ) :
    bernoulliBlowUpAntideriv A 0 E₁ E₂ =
      (2 / A) * (1 / Real.sqrt E₁ - 1 / Real.sqrt E₂) := by
  simp [bernoulliBlowUpAntideriv_apply]

/-- Specialization of `ODE.bernoulliBlowUpAsymptoticLB` to the pure-`3/2` case `B = 0`. -/
theorem bernoulliBlowUpAsymptoticLB_zero_quad (A E₀ : ℝ) :
    bernoulliBlowUpAsymptoticLB A 0 E₀ = 2 / (A * Real.sqrt E₀) := by
  simp [bernoulliBlowUpAsymptoticLB_apply]

/-- Strict positivity of `ODE.bernoulliBlowUpAsymptoticLogArg` for `A, B, E₀ > 0`. -/
theorem bernoulliBlowUpAsymptoticLogArg_pos {A B E₀ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hE₀ : 0 < E₀) :
    0 < bernoulliBlowUpAsymptoticLogArg A B E₀ := by
  rw [bernoulliBlowUpAsymptoticLogArg_apply]
  positivity

/-- The asymptotic log argument is strictly less than `1` when `A, B, E₀ > 0`. -/
theorem bernoulliBlowUpAsymptoticLogArg_lt_one {A B E₀ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hE₀ : 0 < E₀) :
    bernoulliBlowUpAsymptoticLogArg A B E₀ < 1 := by
  rw [bernoulliBlowUpAsymptoticLogArg_apply]
  have hden_pos : 0 < (A + B * Real.sqrt E₀) ^ 2 := by positivity
  rw [div_lt_one hden_pos]
  have hsq : (A + B * Real.sqrt E₀) ^ 2 =
      A ^ 2 + 2 * A * B * Real.sqrt E₀ + E₀ * B ^ 2 := by
    nlinarith [Real.sq_sqrt hE₀.le]
  have hrem : 0 < A ^ 2 + 2 * A * B * Real.sqrt E₀ := by positivity
  linarith

/-- For `B > 0`, the logarithmic correction makes `ODE.bernoulliBlowUpAsymptoticLB` strictly
smaller than the pure-`3/2` bound `2 / (A * √E₀)`. -/
theorem bernoulliBlowUpAsymptoticLB_lt_two_div {A B E₀ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hE₀ : 0 < E₀) :
    bernoulliBlowUpAsymptoticLB A B E₀ < 2 / (A * Real.sqrt E₀) := by
  rw [bernoulliBlowUpAsymptoticLB_apply]
  have hlog : Real.log (bernoulliBlowUpAsymptoticLogArg A B E₀) < 0 :=
    Real.log_neg (bernoulliBlowUpAsymptoticLogArg_pos hA hB hE₀)
      (bernoulliBlowUpAsymptoticLogArg_lt_one hA hB hE₀)
  have hpref : 0 < B / A ^ 2 := by positivity
  linarith [mul_neg_of_pos_of_neg hpref hlog]

/-- Strict positivity of `ODE.bernoulliBlowUpAsymptoticLB A B E₀` for `A > 0`, `B ≥ 0`,
and `E₀ > 0`. -/
theorem bernoulliBlowUpAsymptoticLB_pos {A B E₀ : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hE₀ : 0 < E₀) :
    0 < bernoulliBlowUpAsymptoticLB A B E₀ := by
  rcases hB.eq_or_lt with rfl | hB_pos
  · rw [bernoulliBlowUpAsymptoticLB_zero_quad]
    positivity
  · let r : ℝ := B * Real.sqrt E₀ / A
    have hr : 0 < r := by positivity
    have hsqrt : 0 < Real.sqrt E₀ := Real.sqrt_pos.mpr hE₀
    have hAB : 0 < A + B * Real.sqrt E₀ := by positivity
    have harg_eq : bernoulliBlowUpAsymptoticLogArg A B E₀ = ((1 + 1 / r) ^ 2)⁻¹ := by
      rw [bernoulliBlowUpAsymptoticLogArg_apply]
      have hr_ne : r ≠ 0 := hr.ne'
      have hsq : Real.sqrt E₀ ^ 2 = E₀ := Real.sq_sqrt hE₀.le
      dsimp only [r]
      field_simp [hA.ne', hB_pos.ne', hsqrt.ne', hAB.ne']
      rw [hsq]
      ring
    have h1r_pos : 0 < 1 + 1 / r := by positivity
    have h1r_ne : 1 + 1 / r ≠ 1 := by
      intro heq
      have : 1 / r = 0 := by linarith
      exact one_div_ne_zero hr.ne' this
    have hlog_eq : Real.log (bernoulliBlowUpAsymptoticLogArg A B E₀) =
        -2 * Real.log (1 + 1 / r) := by
      rw [harg_eq, Real.log_inv, Real.log_pow]
      ring
    have hdiff_eq : bernoulliBlowUpAsymptoticLB A B E₀ =
        (2 * B / A ^ 2) * (1 / r - Real.log (1 + 1 / r)) := by
      rw [bernoulliBlowUpAsymptoticLB_apply, hlog_eq]
      dsimp only [r]
      field_simp [hA.ne', hB_pos.ne', hsqrt.ne']
      ring
    have hlog_lt : Real.log (1 + 1 / r) < 1 / r := by
      simpa only [add_sub_cancel_left] using Real.log_lt_sub_one_of_pos h1r_pos h1r_ne
    rw [hdiff_eq]
    exact mul_pos (by positivity) (sub_pos.mpr hlog_lt)

end CoreDefs

/-! ### Antiderivative calculus and asymptotic convergence -/

section AntiderivCalculus

private lemma mul_sqrt_eq_rpow {y : ℝ} (hy : 0 ≤ y) :
    y * Real.sqrt y = y ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow]
  have h1 : (y : ℝ) = y ^ (1 : ℝ) := (Real.rpow_one y).symm
  nth_rw 1 [h1]
  rw [← Real.rpow_add_of_nonneg hy zero_le_one (by norm_num)]
  norm_num

/-- **Fundamental calculus law for `ODE.bernoulliBlowUpAntideriv`**: for `A > 0`, `B ≥ 0`,
`E₁ > 0`, and `y > 0`, the derivative of `y ↦ bernoulliBlowUpAntideriv A B E₁ y` is
`1 / (A * y * √y + B * y ^ 2)`. -/
theorem hasDerivAt_bernoulliBlowUpAntideriv {A B E₁ y : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hE₁ : 0 < E₁) (hy : 0 < y) :
    HasDerivAt (bernoulliBlowUpAntideriv A B E₁) (1 / (A * y * Real.sqrt y + B * y ^ 2)) y := by
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hAB1 : A + B * Real.sqrt E₁ ≠ 0 := (by positivity : 0 < A + B * Real.sqrt E₁).ne'
  have hABy : A + B * Real.sqrt y ≠ 0 := (by positivity : 0 < A + B * Real.sqrt y).ne'
  have hden_ne : y * (A + B * Real.sqrt E₁) ^ 2 ≠ 0 := mul_ne_zero hy.ne' (pow_ne_zero 2 hAB1)
  have harg_pos : 0 < bernoulliBlowUpLogArg A B E₁ y :=
    bernoulliBlowUpLogArg_pos hE₁ hy hAB1 hABy
  have hsqrt_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y := Real.hasDerivAt_sqrt hy.ne'
  have hinv_sqrt_d : HasDerivAt (fun s ↦ 1 / Real.sqrt s) (-(1 / (2 * y * Real.sqrt y))) y := by
    have h1 := (hasDerivAt_const y (1 : ℝ)).div hsqrt_d hsy.ne'
    refine h1.congr_deriv ?_
    field_simp [hsy.ne']
    rw [Real.sq_sqrt hy.le]
    ring
  have hterm1 : HasDerivAt (fun s ↦ (2 / A) * (1 / Real.sqrt E₁ - 1 / Real.sqrt s))
      (1 / (A * y * Real.sqrt y)) y := by
    have hsub := (hasDerivAt_const y (1 / Real.sqrt E₁)).sub hinv_sqrt_d
    refine (hsub.const_mul (2 / A)).congr_deriv ?_
    field_simp [hA.ne', hy.ne', hsy.ne']
    ring
  have hnum_d : HasDerivAt (fun s ↦ E₁ * (A + B * Real.sqrt s) ^ 2)
      (E₁ * (2 * (A + B * Real.sqrt y) * (B * (1 / (2 * Real.sqrt y))))) y := by
    have hlin : HasDerivAt (fun s ↦ A + B * Real.sqrt s) (B * (1 / (2 * Real.sqrt y))) y :=
      (hsqrt_d.const_mul B).const_add A
    have hpow := (hlin.pow 2).const_mul E₁
    refine hpow.congr_deriv ?_
    ring
  have hden_d : HasDerivAt (fun s ↦ s * (A + B * Real.sqrt E₁) ^ 2)
      ((A + B * Real.sqrt E₁) ^ 2) y := by
    simpa using (hasDerivAt_id y).mul_const ((A + B * Real.sqrt E₁) ^ 2)
  have hlog_arg_d : HasDerivAt (bernoulliBlowUpLogArg A B E₁)
      ((-A * E₁ * (A + B * Real.sqrt y)) / (y ^ 2 * (A + B * Real.sqrt E₁) ^ 2)) y := by
    rw [bernoulliBlowUpLogArg_def]
    refine (hnum_d.div hden_d hden_ne).congr_deriv ?_
    field_simp [hy.ne', hsy.ne', hAB1]
    linear_combination -B * Real.sq_sqrt hy.le
  have hlog_d : HasDerivAt (fun s ↦ Real.log (bernoulliBlowUpLogArg A B E₁ s))
      ((-A) / (y * (A + B * Real.sqrt y))) y := by
    refine (hlog_arg_d.log harg_pos.ne').congr_deriv ?_
    rw [bernoulliBlowUpLogArg_apply]
    field_simp [hE₁.ne', hy.ne', hAB1, hABy]
  have hterm2 : HasDerivAt (fun s ↦ (B / A ^ 2) * Real.log (bernoulliBlowUpLogArg A B E₁ s))
      (-B / (A * y * (A + B * Real.sqrt y))) y := by
    refine (hlog_d.const_mul (B / A ^ 2)).congr_deriv ?_
    field_simp [hA.ne', hy.ne', hABy]
  rw [bernoulliBlowUpAntideriv_def]
  refine (hterm1.add hterm2).congr_deriv ?_
  have hden_pos : 0 < A * y * Real.sqrt y + B * y ^ 2 := by positivity
  field_simp [hA.ne', hy.ne', hsy.ne', hABy, hden_pos.ne']
  linear_combination -(A * B) * Real.sq_sqrt hy.le

/-- Exponent `3 / 2` form of `ODE.hasDerivAt_bernoulliBlowUpAntideriv`. -/
theorem hasDerivAt_bernoulliBlowUpAntideriv_rpow {A B E₁ y : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hE₁ : 0 < E₁) (hy : 0 < y) :
    HasDerivAt (bernoulliBlowUpAntideriv A B E₁)
      (1 / (A * y ^ ((3 : ℝ) / 2) + B * y ^ 2)) y := by
  simpa only [← mul_sqrt_eq_rpow hy.le, mul_assoc] using
    hasDerivAt_bernoulliBlowUpAntideriv hA hB hE₁ hy

/-- **Asymptotic convergence of `ODE.bernoulliBlowUpAntideriv`**: as `E₂ → +∞`,
`bernoulliBlowUpAntideriv A B E₁ E₂` converges to `bernoulliBlowUpAsymptoticLB A B E₁`. -/
theorem tendsto_bernoulliBlowUpAntideriv_atTop {A B E₁ : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hE₁ : 0 < E₁) :
    Tendsto (bernoulliBlowUpAntideriv A B E₁) atTop
      (𝓝 (bernoulliBlowUpAsymptoticLB A B E₁)) := by
  have hsqrt_top : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  have hinv_sqrt : Tendsto (fun y : ℝ ↦ 1 / Real.sqrt y) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt_top
  have hterm1 : Tendsto (fun y : ℝ ↦ (2 / A) * (1 / Real.sqrt E₁ - 1 / Real.sqrt y))
      atTop (𝓝 (2 / (A * Real.sqrt E₁))) := by
    have hsub := (tendsto_const_nhds (x := 1 / Real.sqrt E₁)).sub hinv_sqrt
    have hmul := (tendsto_const_nhds (x := 2 / A)).mul hsub
    convert hmul using 2
    ring
  rcases hB.eq_or_lt with rfl | hB_pos
  · rw [bernoulliBlowUpAsymptoticLB_zero_quad]
    refine hterm1.congr fun y ↦ ?_
    exact (bernoulliBlowUpAntideriv_zero_quad A E₁ y).symm
  · have hA_div : Tendsto (fun y : ℝ ↦ A / Real.sqrt y + B) atTop (𝓝 B) := by
      have hdiv : Tendsto (fun y : ℝ ↦ A / Real.sqrt y) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
          tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsqrt_top)
      simpa only [zero_add] using hdiv.add tendsto_const_nhds
    have harg_lim : Tendsto (bernoulliBlowUpLogArg A B E₁) atTop
        (𝓝 (bernoulliBlowUpAsymptoticLogArg A B E₁)) := by
      have hconst_lim : Tendsto
          (fun y : ℝ ↦ (E₁ / (A + B * Real.sqrt E₁) ^ 2) * (A / Real.sqrt y + B) ^ 2)
          atTop (𝓝 ((E₁ / (A + B * Real.sqrt E₁) ^ 2) * B ^ 2)) :=
        tendsto_const_nhds.mul (hA_div.pow 2)
      have hlim_eq : (E₁ / (A + B * Real.sqrt E₁) ^ 2) * B ^ 2 =
          bernoulliBlowUpAsymptoticLogArg A B E₁ := by
        rw [bernoulliBlowUpAsymptoticLogArg_apply]
        ring
      rw [hlim_eq] at hconst_lim
      refine hconst_lim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [bernoulliBlowUpLogArg_apply]
      have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
      have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
      field_simp [hsy]
      rw [hsq]
    have hlog_arg_pos : bernoulliBlowUpAsymptoticLogArg A B E₁ ≠ 0 :=
      (bernoulliBlowUpAsymptoticLogArg_pos hA hB_pos hE₁).ne'
    have hlog_lim : Tendsto (fun y ↦ Real.log (bernoulliBlowUpLogArg A B E₁ y)) atTop
        (𝓝 (Real.log (bernoulliBlowUpAsymptoticLogArg A B E₁))) :=
      (Real.continuousAt_log hlog_arg_pos).tendsto.comp harg_lim
    rw [bernoulliBlowUpAntideriv_def, bernoulliBlowUpAsymptoticLB_apply]
    exact hterm1.add (tendsto_const_nhds.mul hlog_lim)

end AntiderivCalculus

/-! ### Last-passage time, ODI integration, and blow-up lower bounds -/

section BlowUpLowerBounds

/-- **Last-passage time on a compact interval**: if `E` is continuous on `[a, b]` (`a ≤ b`)
with `E a ≤ E b`, then there exists a last time `t₁ ∈ [a, b]` with `E t₁ = E a` and
`E a ≤ E t` for all `t ∈ [t₁, b]`. -/
theorem exists_lastPassageTime_on_Icc {E : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hE : ContinuousOn E (Icc a b)) (hle : E a ≤ E b) :
    ∃ t₁ ∈ Icc a b, E t₁ = E a ∧ ∀ t ∈ Icc t₁ b, E a ≤ E t := by
  let S : Set ℝ := Icc a b ∩ E ⁻¹' Iic (E a)
  have hS_closed : IsClosed S := hE.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨a, left_mem_Icc.2 hab, le_rfl⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2⟩
  let t₁ : ℝ := sSup S
  have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hge : ∀ t ∈ Ioc t₁ b, E a < E t := by
    intro t ht
    by_contra hnot
    have ht_mem : t ∈ S := ⟨⟨ht₁_mem.1.1.trans ht.1.le, ht.2⟩, not_lt.mp hnot⟩
    exact ht.1.not_ge (le_csSup hS_bdd ht_mem)
  have ht₁_ge : E a ≤ E t₁ := by
    rcases ht₁_mem.1.2.eq_or_lt with heq | hlt
    · simpa [heq] using hle
    · have hne : (𝓝[Ioc t₁ b] t₁).NeBot := left_nhdsWithin_Ioc_neBot hlt
      have htend : Tendsto E (𝓝[Ioc t₁ b] t₁) (𝓝 (E t₁)) :=
        (hE t₁ ht₁_mem.1).mono_left (nhdsWithin_mono t₁ fun x hx ↦
          ⟨ht₁_mem.1.1.trans hx.1.le, hx.2⟩)
      have hev : ∀ᶠ t in 𝓝[Ioc t₁ b] t₁, E a ≤ E t :=
        eventually_nhdsWithin_of_forall fun t ht ↦ (hge t ht).le
      exact ge_of_tendsto htend hev
  refine ⟨t₁, ht₁_mem.1, le_antisymm ht₁_mem.2 ht₁_ge, fun t ht ↦ ?_⟩
  rcases ht.1.eq_or_lt with rfl | hlt
  · exact ht₁_ge
  · exact (hge t ⟨hlt, ht.2⟩).le

/-- **Superlinear Bernoulli ODI integration on a compact interval**: if `E > 0` on `[t₁, t]`
(`t₁ ≤ t`), `E` is continuous on `[t₁, t]` and differentiable on `(t₁, t)` with
`E' τ ≤ A * E τ * √(E τ) + B * E τ ^ 2` (`A > 0`, `B ≥ 0`), then
`bernoulliBlowUpAntideriv A B (E t₁) (E t) ≤ t - t₁`. -/
theorem bernoulliBlowUpAntideriv_le_sub_of_odi {E E' : ℝ → ℝ} {A B t₁ t : ℝ}
    (ht : t₁ ≤ t) (hE : ContinuousOn E (Icc t₁ t)) (hE_pos : ∀ τ ∈ Icc t₁ t, 0 < E τ)
    (hE' : ∀ τ ∈ Ioo t₁ t, HasDerivAt E (E' τ) τ)
    (hodi : ∀ τ ∈ Ioo t₁ t, E' τ ≤ A * E τ * Real.sqrt (E τ) + B * E τ ^ 2)
    (hA : 0 < A) (hB : 0 ≤ B) :
    bernoulliBlowUpAntideriv A B (E t₁) (E t) ≤ t - t₁ := by
  have hE_t₁ : 0 < E t₁ := hE_pos t₁ (left_mem_Icc.2 ht)
  let Φ : ℝ → ℝ := fun τ ↦ bernoulliBlowUpAntideriv A B (E t₁) (E τ) - (τ - t₁)
  have hΦ_cont : ContinuousOn Φ (Icc t₁ t) := by
    refine ContinuousOn.sub ?_ (continuousOn_id.sub continuousOn_const)
    intro τ hτ
    have hd := hasDerivAt_bernoulliBlowUpAntideriv hA hB hE_t₁ (hE_pos τ hτ)
    exact hd.continuousAt.comp_continuousWithinAt (hE τ hτ)
  have hΦ_anti : AntitoneOn Φ (Icc t₁ t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t) hΦ_cont
      (f' := fun τ ↦ E' τ / (A * E τ * Real.sqrt (E τ) + B * E τ ^ 2) - 1) ?_ ?_
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hτ_cc : τ ∈ Icc t₁ t := Ioo_subset_Icc_self hτ
      have hderiv_ant := hasDerivAt_bernoulliBlowUpAntideriv hA hB hE_t₁ (hE_pos τ hτ_cc)
      have hcomp := hderiv_ant.comp τ (hE' τ hτ)
      have hsub := hcomp.sub ((hasDerivAt_id τ).sub_const t₁)
      exact (hsub.congr_deriv (by simp only [one_div]; ring)).hasDerivWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hτ_cc : τ ∈ Icc t₁ t := Ioo_subset_Icc_self hτ
      have hEτ : 0 < E τ := hE_pos τ hτ_cc
      have hden_pos : 0 < A * E τ * Real.sqrt (E τ) + B * E τ ^ 2 := by positivity
      exact sub_nonpos.mpr ((div_le_one hden_pos).mpr (hodi τ hτ))
  have hΦ_le := hΦ_anti (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  have hAB : A + B * Real.sqrt (E t₁) ≠ 0 :=
    (by positivity : 0 < A + B * Real.sqrt (E t₁)).ne'
  have hΦ_t₁ : Φ t₁ = 0 := by
    simp only [Φ, sub_self, sub_zero]
    exact bernoulliBlowUpAntideriv_self A B (E t₁) hE_t₁ hAB
  linarith

/-- Exponent `3 / 2` form of `ODE.bernoulliBlowUpAntideriv_le_sub_of_odi`. -/
theorem bernoulliBlowUpAntideriv_le_sub_of_odi_rpow {E E' : ℝ → ℝ} {A B t₁ t : ℝ}
    (ht : t₁ ≤ t) (hE : ContinuousOn E (Icc t₁ t)) (hE_pos : ∀ τ ∈ Icc t₁ t, 0 < E τ)
    (hE' : ∀ τ ∈ Ioo t₁ t, HasDerivAt E (E' τ) τ)
    (hodi : ∀ τ ∈ Ioo t₁ t, E' τ ≤ A * E τ ^ ((3 : ℝ) / 2) + B * E τ ^ 2)
    (hA : 0 < A) (hB : 0 ≤ B) :
    bernoulliBlowUpAntideriv A B (E t₁) (E t) ≤ t - t₁ := by
  refine bernoulliBlowUpAntideriv_le_sub_of_odi ht hE hE_pos hE' (fun τ hτ ↦ ?_) hA hB
  have hEτ : 0 ≤ E τ := (hE_pos τ (Ioo_subset_Icc_self hτ)).le
  simpa only [mul_assoc, mul_sqrt_eq_rpow hEτ] using hodi τ hτ

private lemma bernoulliBlowUpAntideriv_le_of_blowUp_aux {E E' : ℝ → ℝ} {A B tStar t : ℝ}
    (hE : ContinuousOn E (Ico 0 tStar)) (hE₀ : 0 < E 0)
    (hE' : ∀ τ ∈ Ioo 0 tStar, HasDerivAt E (E' τ) τ)
    (hodi : ∀ τ ∈ Ioo 0 tStar,
      0 < E τ → E' τ ≤ A * E τ * Real.sqrt (E τ) + B * E τ ^ 2)
    (hA : 0 < A) (hB : 0 ≤ B) (ht : t ∈ Ico 0 tStar) (hEt : E 0 ≤ E t) :
    bernoulliBlowUpAntideriv A B (E 0) (E t) ≤ t := by
  have hsub_t : Icc 0 t ⊆ Ico 0 tStar := Icc_subset_Ico_right ht.2
  obtain ⟨t₁, ht₁_mem, ht₁_eq, ht₁_ge⟩ :=
    exists_lastPassageTime_on_Icc ht.1 (hE.mono hsub_t) hEt
  have hsub_t₁ : Icc t₁ t ⊆ Icc 0 t := Icc_subset_Icc_left ht₁_mem.1
  have hsub_oo : Ioo t₁ t ⊆ Ioo 0 tStar := fun τ hτ ↦
    ⟨ht₁_mem.1.trans_lt hτ.1, hτ.2.trans ht.2⟩
  have hpos_on : ∀ τ ∈ Icc t₁ t, 0 < E τ := fun τ hτ ↦ hE₀.trans_le (ht₁_ge τ hτ)
  have hle_sub := bernoulliBlowUpAntideriv_le_sub_of_odi ht₁_mem.2
    (hE.mono (hsub_t₁.trans hsub_t)) hpos_on (fun τ hτ ↦ hE' τ (hsub_oo hτ))
    (fun τ hτ ↦ hodi τ (hsub_oo hτ) (hpos_on τ (Ioo_subset_Icc_self hτ))) hA hB
  rw [ht₁_eq] at hle_sub
  linarith [ht₁_mem.1]

/-- **Finite-time antiderivative bound along blow-up trajectories**: if `E` satisfies the
Bernoulli ODI on `(0, tStar)` with `E 0 > 0` and `E 0 ≤ E t` for `t ∈ [0, tStar)`, then
`bernoulliBlowUpAntideriv A B (E 0) (E t) ≤ t` (via the last-passage time on `[0, t]`). -/
theorem bernoulliBlowUpAntideriv_le_of_blowUp {E E' : ℝ → ℝ} {A B tStar t : ℝ}
    (hE : ContinuousOn E (Ico 0 tStar)) (hE₀ : 0 < E 0)
    (hE' : ∀ τ ∈ Ioo 0 tStar, HasDerivAt E (E' τ) τ)
    (hodi : ∀ τ ∈ Ioo 0 tStar, E' τ ≤ A * E τ * Real.sqrt (E τ) + B * E τ ^ 2)
    (hA : 0 < A) (hB : 0 ≤ B) (ht : t ∈ Ico 0 tStar) (hEt : E 0 ≤ E t) :
    bernoulliBlowUpAntideriv A B (E 0) (E t) ≤ t :=
  bernoulliBlowUpAntideriv_le_of_blowUp_aux hE hE₀ hE' (fun τ hτ _ ↦ hodi τ hτ) hA hB ht hEt

/-- Exponent `3 / 2` form of `ODE.bernoulliBlowUpAntideriv_le_of_blowUp`. -/
theorem bernoulliBlowUpAntideriv_le_of_blowUp_rpow {E E' : ℝ → ℝ} {A B tStar t : ℝ}
    (hE : ContinuousOn E (Ico 0 tStar)) (hE₀ : 0 < E 0)
    (hE' : ∀ τ ∈ Ioo 0 tStar, HasDerivAt E (E' τ) τ)
    (hodi : ∀ τ ∈ Ioo 0 tStar, E' τ ≤ A * E τ ^ ((3 : ℝ) / 2) + B * E τ ^ 2)
    (hA : 0 < A) (hB : 0 ≤ B) (ht : t ∈ Ico 0 tStar) (hEt : E 0 ≤ E t) :
    bernoulliBlowUpAntideriv A B (E 0) (E t) ≤ t :=
  bernoulliBlowUpAntideriv_le_of_blowUp_aux hE hE₀ hE'
    (fun τ hτ hpos ↦ by simpa only [mul_assoc, mul_sqrt_eq_rpow hpos.le] using hodi τ hτ)
    hA hB ht hEt

/-- Strict `< tStar` corollary of `ODE.bernoulliBlowUpAntideriv_le_of_blowUp` for
`t ∈ [0, tStar)` with `E 0 ≤ E t`. -/
theorem bernoulliBlowUpAntideriv_lt_of_blowUp {E E' : ℝ → ℝ} {A B tStar t : ℝ}
    (hE : ContinuousOn E (Ico 0 tStar)) (hE₀ : 0 < E 0)
    (hE' : ∀ τ ∈ Ioo 0 tStar, HasDerivAt E (E' τ) τ)
    (hodi : ∀ τ ∈ Ioo 0 tStar, E' τ ≤ A * E τ * Real.sqrt (E τ) + B * E τ ^ 2)
    (hA : 0 < A) (hB : 0 ≤ B) (ht : t ∈ Ico 0 tStar) (hEt : E 0 ≤ E t) :
    bernoulliBlowUpAntideriv A B (E 0) (E t) < tStar :=
  (bernoulliBlowUpAntideriv_le_of_blowUp hE hE₀ hE' hodi hA hB ht hEt).trans_lt ht.2

private lemma bernoulliBlowUpAsymptoticLB_le_of_blowUp_aux {E E' : ℝ → ℝ} {A B tStar : ℝ}
    (hE : ContinuousOn E (Ico 0 tStar)) (hE₀ : 0 < E 0)
    (hE' : ∀ τ ∈ Ioo 0 tStar, HasDerivAt E (E' τ) τ)
    (hodi : ∀ τ ∈ Ioo 0 tStar,
      0 < E τ → E' τ ≤ A * E τ * Real.sqrt (E τ) + B * E τ ^ 2)
    (hA : 0 < A) (hB : 0 ≤ B) (hblow : ∀ M : ℝ, ∃ t ∈ Ico 0 tStar, M ≤ E t) :
    bernoulliBlowUpAsymptoticLB A B (E 0) ≤ tStar := by
  by_contra hnot
  have hlt : tStar < bernoulliBlowUpAsymptoticLB A B (E 0) := lt_of_not_ge hnot
  have htend := tendsto_bernoulliBlowUpAntideriv_atTop hA hB hE₀
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htend.eventually (Ioi_mem_nhds hlt))
  obtain ⟨t, ht_mem, hEt⟩ := hblow (max M₀ (E 0))
  have hbound := bernoulliBlowUpAntideriv_le_of_blowUp_aux hE hE₀ hE' hodi hA hB ht_mem
    ((le_max_right M₀ (E 0)).trans hEt)
  have hgt : tStar < bernoulliBlowUpAntideriv A B (E 0) (E t) :=
    hM₀ (E t) ((le_max_left M₀ (E 0)).trans hEt)
  linarith [ht_mem.2]

private lemma forall_exists_le_of_limsup_eq_top {E : ℝ → ℝ} {tStar : ℝ} (htStar : 0 < tStar)
    (hlim : Filter.limsup (fun t ↦ ENNReal.ofReal (E t)) (𝓝[<] tStar) = ⊤) (M : ℝ) :
    ∃ t ∈ Ico 0 tStar, M ≤ E t := by
  let c : ℝ := max M 1
  have hc_pos : 0 < c := zero_lt_one.trans_le (le_max_right M 1)
  have hc_lt :
      ENNReal.ofReal c < Filter.limsup (fun t ↦ ENNReal.ofReal (E t)) (𝓝[<] tStar) := by
    rw [hlim]
    exact ENNReal.ofReal_lt_top
  have hfreq := Filter.frequently_lt_of_lt_limsup (h := hc_lt)
  obtain ⟨t, ht_lt, ht_mem⟩ := (hfreq.and_eventually (Ico_mem_nhdsLT htStar)).exists
  have hlt_c : c < E t := by
    by_contra hnot
    exact ht_lt.not_ge (ENNReal.ofReal_le_ofReal (not_lt.mp hnot))
  exact ⟨t, ht_mem, (le_max_left M 1).trans hlt_c.le⟩

/-- **Asymptotic Bernoulli blow-up time lower bound (unbounded-reach form)**: if `E` satisfies
`E' t ≤ A * E t * √(E t) + B * E t ^ 2` on `(0, tStar)` with `E 0 > 0`, `A > 0`, `B ≥ 0`, and
`E` reaches arbitrarily large values on `[0, tStar)`, then
`bernoulliBlowUpAsymptoticLB A B (E 0) ≤ tStar`. -/
theorem bernoulliBlowUpAsymptoticLB_le_of_blowUp {E E' : ℝ → ℝ} {A B tStar : ℝ}
    (hE : ContinuousOn E (Ico 0 tStar)) (hE₀ : 0 < E 0)
    (hE' : ∀ τ ∈ Ioo 0 tStar, HasDerivAt E (E' τ) τ)
    (hodi : ∀ τ ∈ Ioo 0 tStar, E' τ ≤ A * E τ * Real.sqrt (E τ) + B * E τ ^ 2)
    (hA : 0 < A) (hB : 0 ≤ B) (hblow : ∀ M : ℝ, ∃ t ∈ Ico 0 tStar, M ≤ E t) :
    bernoulliBlowUpAsymptoticLB A B (E 0) ≤ tStar :=
  bernoulliBlowUpAsymptoticLB_le_of_blowUp_aux hE hE₀ hE'
    (fun τ hτ _ ↦ hodi τ hτ) hA hB hblow

/-- Exponent `3 / 2` form of `ODE.bernoulliBlowUpAsymptoticLB_le_of_blowUp`. -/
theorem bernoulliBlowUpAsymptoticLB_le_of_blowUp_rpow {E E' : ℝ → ℝ} {A B tStar : ℝ}
    (hE : ContinuousOn E (Ico 0 tStar)) (hE₀ : 0 < E 0)
    (hE' : ∀ τ ∈ Ioo 0 tStar, HasDerivAt E (E' τ) τ)
    (hodi : ∀ τ ∈ Ioo 0 tStar, E' τ ≤ A * E τ ^ ((3 : ℝ) / 2) + B * E τ ^ 2)
    (hA : 0 < A) (hB : 0 ≤ B) (hblow : ∀ M : ℝ, ∃ t ∈ Ico 0 tStar, M ≤ E t) :
    bernoulliBlowUpAsymptoticLB A B (E 0) ≤ tStar :=
  bernoulliBlowUpAsymptoticLB_le_of_blowUp_aux hE hE₀ hE'
    (fun τ hτ hpos ↦ by simpa only [mul_assoc, mul_sqrt_eq_rpow hpos.le] using hodi τ hτ)
    hA hB hblow

/-- **Asymptotic Bernoulli blow-up time lower bound (`limsup = ⊤` form)**: under full `limsup`
blow-up `Filter.limsup (fun t ↦ ENNReal.ofReal (E t)) (𝓝[<] tStar) = ⊤` at `tStar > 0`,
`bernoulliBlowUpAsymptoticLB A B (E 0) ≤ tStar`. -/
theorem bernoulliBlowUpAsymptoticLB_le_of_limsup_blowUp {E E' : ℝ → ℝ} {A B tStar : ℝ}
    (htStar : 0 < tStar) (hE : ContinuousOn E (Ico 0 tStar)) (hE₀ : 0 < E 0)
    (hE' : ∀ τ ∈ Ioo 0 tStar, HasDerivAt E (E' τ) τ)
    (hodi : ∀ τ ∈ Ioo 0 tStar, E' τ ≤ A * E τ * Real.sqrt (E τ) + B * E τ ^ 2)
    (hA : 0 < A) (hB : 0 ≤ B)
    (hlim : Filter.limsup (fun t ↦ ENNReal.ofReal (E t)) (𝓝[<] tStar) = ⊤) :
    bernoulliBlowUpAsymptoticLB A B (E 0) ≤ tStar :=
  bernoulliBlowUpAsymptoticLB_le_of_blowUp hE hE₀ hE' hodi hA hB
    (forall_exists_le_of_limsup_eq_top htStar hlim)

/-- Exponent `3 / 2` form of `ODE.bernoulliBlowUpAsymptoticLB_le_of_limsup_blowUp`. -/
theorem bernoulliBlowUpAsymptoticLB_le_of_limsup_blowUp_rpow {E E' : ℝ → ℝ} {A B tStar : ℝ}
    (htStar : 0 < tStar) (hE : ContinuousOn E (Ico 0 tStar)) (hE₀ : 0 < E 0)
    (hE' : ∀ τ ∈ Ioo 0 tStar, HasDerivAt E (E' τ) τ)
    (hodi : ∀ τ ∈ Ioo 0 tStar, E' τ ≤ A * E τ ^ ((3 : ℝ) / 2) + B * E τ ^ 2)
    (hA : 0 < A) (hB : 0 ≤ B)
    (hlim : Filter.limsup (fun t ↦ ENNReal.ofReal (E t)) (𝓝[<] tStar) = ⊤) :
    bernoulliBlowUpAsymptoticLB A B (E 0) ≤ tStar :=
  bernoulliBlowUpAsymptoticLB_le_of_blowUp_rpow hE hE₀ hE' hodi hA hB
    (forall_exists_le_of_limsup_eq_top htStar hlim)

/-- **Pure-`3/2` blow-up time lower bound (`B = 0`)**: under `E' t ≤ A * E t * √(E t)` on
`(0, tStar)` and `limsup` blow-up at `tStar > 0`, `2 / (A * √(E 0)) ≤ tStar`. -/
theorem two_div_le_of_limsup_blowUp_zero_quad {E E' : ℝ → ℝ} {A tStar : ℝ}
    (htStar : 0 < tStar) (hE : ContinuousOn E (Ico 0 tStar)) (hE₀ : 0 < E 0)
    (hE' : ∀ τ ∈ Ioo 0 tStar, HasDerivAt E (E' τ) τ)
    (hodi : ∀ τ ∈ Ioo 0 tStar, E' τ ≤ A * E τ * Real.sqrt (E τ))
    (hA : 0 < A)
    (hlim : Filter.limsup (fun t ↦ ENNReal.ofReal (E t)) (𝓝[<] tStar) = ⊤) :
    2 / (A * Real.sqrt (E 0)) ≤ tStar := by
  simpa only [bernoulliBlowUpAsymptoticLB_zero_quad, zero_mul, add_zero] using
    bernoulliBlowUpAsymptoticLB_le_of_limsup_blowUp (B := 0) htStar hE hE₀ hE'
      (fun τ hτ ↦ by simpa only [zero_mul, add_zero] using hodi τ hτ) hA le_rfl hlim

/-- Exponent `3 / 2` form of `ODE.two_div_le_of_limsup_blowUp_zero_quad`. -/
theorem two_div_le_of_limsup_blowUp_zero_quad_rpow {E E' : ℝ → ℝ} {A tStar : ℝ}
    (htStar : 0 < tStar) (hE : ContinuousOn E (Ico 0 tStar)) (hE₀ : 0 < E 0)
    (hE' : ∀ τ ∈ Ioo 0 tStar, HasDerivAt E (E' τ) τ)
    (hodi : ∀ τ ∈ Ioo 0 tStar, E' τ ≤ A * E τ ^ ((3 : ℝ) / 2))
    (hA : 0 < A)
    (hlim : Filter.limsup (fun t ↦ ENNReal.ofReal (E t)) (𝓝[<] tStar) = ⊤) :
    2 / (A * Real.sqrt (E 0)) ≤ tStar := by
  simpa only [bernoulliBlowUpAsymptoticLB_zero_quad] using
    bernoulliBlowUpAsymptoticLB_le_of_limsup_blowUp_rpow (B := 0) htStar hE hE₀ hE'
      (fun τ hτ ↦ by simpa only [zero_mul, add_zero] using hodi τ hτ) hA le_rfl hlim

/-- **Rearranged Bernoulli blow-up lower bound**:
`2 / (A * √(E 0)) ≤ tStar - (B / A ^ 2) * Real.log (bernoulliBlowUpAsymptoticLogArg A B (E 0))`.
-/
theorem two_div_le_sub_log_of_limsup_blowUp {E E' : ℝ → ℝ} {A B tStar : ℝ}
    (htStar : 0 < tStar) (hE : ContinuousOn E (Ico 0 tStar)) (hE₀ : 0 < E 0)
    (hE' : ∀ τ ∈ Ioo 0 tStar, HasDerivAt E (E' τ) τ)
    (hodi : ∀ τ ∈ Ioo 0 tStar, E' τ ≤ A * E τ * Real.sqrt (E τ) + B * E τ ^ 2)
    (hA : 0 < A) (hB : 0 ≤ B)
    (hlim : Filter.limsup (fun t ↦ ENNReal.ofReal (E t)) (𝓝[<] tStar) = ⊤) :
    2 / (A * Real.sqrt (E 0)) ≤
      tStar - (B / A ^ 2) * Real.log (bernoulliBlowUpAsymptoticLogArg A B (E 0)) := by
  have hle := bernoulliBlowUpAsymptoticLB_le_of_limsup_blowUp htStar hE hE₀ hE' hodi hA hB hlim
  rw [bernoulliBlowUpAsymptoticLB_apply] at hle
  linarith

/-- Exponent `3 / 2` form of `ODE.two_div_le_sub_log_of_limsup_blowUp`. -/
theorem two_div_le_sub_log_of_limsup_blowUp_rpow {E E' : ℝ → ℝ} {A B tStar : ℝ}
    (htStar : 0 < tStar) (hE : ContinuousOn E (Ico 0 tStar)) (hE₀ : 0 < E 0)
    (hE' : ∀ τ ∈ Ioo 0 tStar, HasDerivAt E (E' τ) τ)
    (hodi : ∀ τ ∈ Ioo 0 tStar, E' τ ≤ A * E τ ^ ((3 : ℝ) / 2) + B * E τ ^ 2)
    (hA : 0 < A) (hB : 0 ≤ B)
    (hlim : Filter.limsup (fun t ↦ ENNReal.ofReal (E t)) (𝓝[<] tStar) = ⊤) :
    2 / (A * Real.sqrt (E 0)) ≤
      tStar - (B / A ^ 2) * Real.log (bernoulliBlowUpAsymptoticLogArg A B (E 0)) := by
  have hle :=
    bernoulliBlowUpAsymptoticLB_le_of_limsup_blowUp_rpow htStar hE hE₀ hE' hodi hA hB hlim
  rw [bernoulliBlowUpAsymptoticLB_apply] at hle
  linarith

end BlowUpLowerBounds

/-! ### Positive witness (`B = 0`) and sharpness counterexample (`B > 0`) -/

section Sharpness

/-- Blow-up time `2 / ((A + B * √E₀) * √E₀)` of the explicit sharpness profile
`ODE.blowUpCounterexampleProfile`. -/
def blowUpCounterexampleTime (A B E₀ : ℝ) : ℝ :=
  2 / ((A + B * Real.sqrt E₀) * Real.sqrt E₀)

/-- Explicit defining formula for `ODE.blowUpCounterexampleTime`. -/
theorem blowUpCounterexampleTime_def (A B : ℝ) :
    blowUpCounterexampleTime A B =
      fun E₀ ↦ 2 / ((A + B * Real.sqrt E₀) * Real.sqrt E₀) := rfl

/-- Pointwise evaluation formula for `ODE.blowUpCounterexampleTime`. -/
@[simp, grind =]
theorem blowUpCounterexampleTime_apply (A B E₀ : ℝ) :
    blowUpCounterexampleTime A B E₀ = 2 / ((A + B * Real.sqrt E₀) * Real.sqrt E₀) := rfl

/-- Explicit blow-up profile `E₀ / (1 - t / blowUpCounterexampleTime A B E₀) ^ 2` saturating
`B = 0` with equality and beating `2 / (A * √E₀)` whenever `B > 0`. -/
def blowUpCounterexampleProfile (A B E₀ t : ℝ) : ℝ :=
  E₀ / (1 - t / blowUpCounterexampleTime A B E₀) ^ 2

/-- Explicit defining formula for `ODE.blowUpCounterexampleProfile`. -/
theorem blowUpCounterexampleProfile_def (A B E₀ : ℝ) :
    blowUpCounterexampleProfile A B E₀ = fun t ↦
      E₀ / (1 - t / blowUpCounterexampleTime A B E₀) ^ 2 := rfl

/-- Pointwise evaluation formula for `ODE.blowUpCounterexampleProfile`. -/
@[simp, grind =]
theorem blowUpCounterexampleProfile_apply (A B E₀ t : ℝ) :
    blowUpCounterexampleProfile A B E₀ t =
      E₀ / (1 - t / blowUpCounterexampleTime A B E₀) ^ 2 := rfl

/-- Positivity of `ODE.blowUpCounterexampleTime` for `A > 0`, `B ≥ 0`, `E₀ > 0`. -/
theorem blowUpCounterexampleTime_pos {A B E₀ : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hE₀ : 0 < E₀) :
    0 < blowUpCounterexampleTime A B E₀ := by
  rw [blowUpCounterexampleTime_apply]
  have hsqrt : 0 < Real.sqrt E₀ := Real.sqrt_pos.mpr hE₀
  positivity

/-- At `B = 0`, `ODE.blowUpCounterexampleTime A 0 E₀` equals `2 / (A * √E₀)`. -/
theorem blowUpCounterexampleTime_zero_quad (A E₀ : ℝ) :
    blowUpCounterexampleTime A 0 E₀ = 2 / (A * Real.sqrt E₀) := by
  simp [blowUpCounterexampleTime_apply]

/-- Whenever `B > 0`, `ODE.blowUpCounterexampleTime A B E₀` is strictly less than
`2 / (A * √E₀)`. -/
theorem blowUpCounterexampleTime_lt_two_div {A B E₀ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hE₀ : 0 < E₀) :
    blowUpCounterexampleTime A B E₀ < 2 / (A * Real.sqrt E₀) := by
  rw [blowUpCounterexampleTime_apply]
  have hsqrt : 0 < Real.sqrt E₀ := Real.sqrt_pos.mpr hE₀
  refine div_lt_div_of_pos_left two_pos (mul_pos hA hsqrt) ?_
  have hlt : A < A + B * Real.sqrt E₀ := lt_add_of_pos_right A (mul_pos hB hsqrt)
  exact mul_lt_mul_of_pos_right hlt hsqrt

/-- Initial value `ODE.blowUpCounterexampleProfile A B E₀ 0 = E₀`. -/
theorem blowUpCounterexampleProfile_zero (A B E₀ : ℝ) :
    blowUpCounterexampleProfile A B E₀ 0 = E₀ := by
  simp [blowUpCounterexampleProfile_apply]

private lemma one_sub_div_counterexampleTime_pos {A B E₀ t : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hE₀ : 0 < E₀) (ht : t < blowUpCounterexampleTime A B E₀) :
    0 < 1 - t / blowUpCounterexampleTime A B E₀ := by
  have hT := blowUpCounterexampleTime_pos hA hB hE₀
  exact sub_pos.mpr ((div_lt_one hT).mpr ht)

/-- Continuity of `ODE.blowUpCounterexampleProfile A B E₀` on `[0, T)`. -/
theorem continuousOn_blowUpCounterexampleProfile {A B E₀ : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hE₀ : 0 < E₀) :
    ContinuousOn (blowUpCounterexampleProfile A B E₀)
      (Ico 0 (blowUpCounterexampleTime A B E₀)) := by
  rw [blowUpCounterexampleProfile_def]
  refine ContinuousOn.div continuousOn_const
    ((continuousOn_const.sub (continuousOn_id.div_const _)).pow 2) fun t ht ↦ ?_
  exact pow_ne_zero 2 (one_sub_div_counterexampleTime_pos hA hB hE₀ ht.2).ne'

/-- Lower bound `E₀ ≤ ODE.blowUpCounterexampleProfile A B E₀ t` on `[0, T)`. -/
theorem le_blowUpCounterexampleProfile {A B E₀ t : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hE₀ : 0 < E₀) (ht : t ∈ Ico 0 (blowUpCounterexampleTime A B E₀)) :
    E₀ ≤ blowUpCounterexampleProfile A B E₀ t := by
  rw [blowUpCounterexampleProfile_apply]
  have hT := blowUpCounterexampleTime_pos hA hB hE₀
  have hu_pos := one_sub_div_counterexampleTime_pos hA hB hE₀ ht.2
  have hu_le : 1 - t / blowUpCounterexampleTime A B E₀ ≤ 1 :=
    sub_le_self 1 (div_nonneg ht.1 hT.le)
  have hsq_pos : 0 < (1 - t / blowUpCounterexampleTime A B E₀) ^ 2 := sq_pos_of_pos hu_pos
  have hsq_le : (1 - t / blowUpCounterexampleTime A B E₀) ^ 2 ≤ 1 := by
    nlinarith [hu_pos.le, hu_le]
  exact (le_div_iff₀ hsq_pos).mpr (mul_le_of_le_one_right hE₀.le hsq_le)

/-- Derivative formula for `ODE.blowUpCounterexampleProfile A B E₀` at `t < T`. -/
theorem hasDerivAt_blowUpCounterexampleProfile {A B E₀ t : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hE₀ : 0 < E₀) (ht : t < blowUpCounterexampleTime A B E₀) :
    HasDerivAt (blowUpCounterexampleProfile A B E₀)
      ((A + B * Real.sqrt E₀) * Real.sqrt E₀ * E₀ /
        (1 - t / blowUpCounterexampleTime A B E₀) ^ 3) t := by
  have hu_pos := one_sub_div_counterexampleTime_pos hA hB hE₀ ht
  have hsqrt : 0 < Real.sqrt E₀ := Real.sqrt_pos.mpr hE₀
  have hAB : 0 < A + B * Real.sqrt E₀ := by positivity
  have hu_deriv : HasDerivAt (fun s ↦ 1 - s / blowUpCounterexampleTime A B E₀)
      (-1 / blowUpCounterexampleTime A B E₀) t := by
    refine ((hasDerivAt_id t).div_const _).const_sub 1 |>.congr_deriv ?_
    ring
  rw [blowUpCounterexampleProfile_def]
  refine ((hasDerivAt_const t E₀).div (hu_deriv.pow 2)
    (pow_ne_zero 2 hu_pos.ne')).congr_deriv ?_
  have hT_def : blowUpCounterexampleTime A B E₀ =
      2 / ((A + B * Real.sqrt E₀) * Real.sqrt E₀) := blowUpCounterexampleTime_apply A B E₀
  have hinv_T : 1 / blowUpCounterexampleTime A B E₀ =
      (A + B * Real.sqrt E₀) * Real.sqrt E₀ / 2 := by
    rw [hT_def]
    field_simp [hAB.ne', hsqrt.ne']
  calc
    (0 * (1 - t / blowUpCounterexampleTime A B E₀) ^ 2 -
        E₀ * (2 * (1 - t / blowUpCounterexampleTime A B E₀) ^ 1 *
          (-1 / blowUpCounterexampleTime A B E₀))) /
        ((1 - t / blowUpCounterexampleTime A B E₀) ^ 2) ^ 2
      = 2 * E₀ * (1 / blowUpCounterexampleTime A B E₀) /
          (1 - t / blowUpCounterexampleTime A B E₀) ^ 3 := by
        field_simp [hu_pos.ne']
        ring
    _ = (A + B * Real.sqrt E₀) * Real.sqrt E₀ * E₀ /
          (1 - t / blowUpCounterexampleTime A B E₀) ^ 3 := by
        rw [hinv_T]
        ring

/-- Differential inequality satisfied by `ODE.blowUpCounterexampleProfile A B E₀` on `[0, T)`. -/
theorem deriv_blowUpCounterexampleProfile_le {A B E₀ t : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hE₀ : 0 < E₀) (ht : t ∈ Ico 0 (blowUpCounterexampleTime A B E₀)) :
    (A + B * Real.sqrt E₀) * Real.sqrt E₀ * E₀ /
        (1 - t / blowUpCounterexampleTime A B E₀) ^ 3 ≤
      A * blowUpCounterexampleProfile A B E₀ t *
          Real.sqrt (blowUpCounterexampleProfile A B E₀ t) +
        B * blowUpCounterexampleProfile A B E₀ t ^ 2 := by
  have hT := blowUpCounterexampleTime_pos hA hB hE₀
  have hu_pos := one_sub_div_counterexampleTime_pos hA hB hE₀ ht.2
  have hu_le : 1 - t / blowUpCounterexampleTime A B E₀ ≤ 1 :=
    sub_le_self 1 (div_nonneg ht.1 hT.le)
  let u : ℝ := 1 - t / blowUpCounterexampleTime A B E₀
  have hsqrt_E : Real.sqrt (blowUpCounterexampleProfile A B E₀ t) = Real.sqrt E₀ / u := by
    rw [blowUpCounterexampleProfile_apply, Real.sqrt_div hE₀.le, Real.sqrt_sq hu_pos.le]
  have hE_def : blowUpCounterexampleProfile A B E₀ t = E₀ / u ^ 2 :=
    blowUpCounterexampleProfile_apply A B E₀ t
  have hterm1 : A * blowUpCounterexampleProfile A B E₀ t *
      Real.sqrt (blowUpCounterexampleProfile A B E₀ t) =
      A * Real.sqrt E₀ * E₀ / u ^ 3 := by
    rw [hsqrt_E, hE_def]
    field_simp [hu_pos.ne']
  have hterm2 : B * (Real.sqrt E₀ * Real.sqrt E₀) * E₀ / u ^ 3 ≤
      B * blowUpCounterexampleProfile A B E₀ t ^ 2 := by
    rw [hE_def, Real.mul_self_sqrt hE₀.le]
    have hpow_le : u ^ 4 ≤ u ^ 3 := by nlinarith [pow_pos hu_pos 3, hu_le]
    have hpow4_pos : 0 < u ^ 4 := pow_pos hu_pos 4
    have hinv_le : 1 / u ^ 3 ≤ 1 / u ^ 4 := one_div_le_one_div_of_le hpow4_pos hpow_le
    calc
      B * E₀ * E₀ / u ^ 3 = B * E₀ ^ 2 * (1 / u ^ 3) := by ring
      _ ≤ B * E₀ ^ 2 * (1 / u ^ 4) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = B * (E₀ / u ^ 2) ^ 2 := by field_simp [hu_pos.ne']
  rw [hterm1]
  have hsplit : (A + B * Real.sqrt E₀) * Real.sqrt E₀ * E₀ / u ^ 3 =
      A * Real.sqrt E₀ * E₀ / u ^ 3 + B * (Real.sqrt E₀ * Real.sqrt E₀) * E₀ / u ^ 3 := by
    ring
  change (A + B * Real.sqrt E₀) * Real.sqrt E₀ * E₀ / u ^ 3 ≤ _
  rw [hsplit]
  exact add_le_add le_rfl hterm2

/-- Left-limit blow-up `Tendsto ... (𝓝[<] T) atTop` of `ODE.blowUpCounterexampleProfile`. -/
theorem tendsto_blowUpCounterexampleProfile_atTop {A B E₀ : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hE₀ : 0 < E₀) :
    Tendsto (blowUpCounterexampleProfile A B E₀)
      (𝓝[<] (blowUpCounterexampleTime A B E₀)) atTop := by
  let T : ℝ := blowUpCounterexampleTime A B E₀
  have hT : 0 < T := blowUpCounterexampleTime_pos hA hB hE₀
  have hu_tend : Tendsto (fun t ↦ (1 - t / T) ^ 2) (𝓝[<] T) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦ (1 - t / T) ^ 2) := by fun_prop
      have hval : (1 - T / T) ^ 2 = 0 := by simp [div_self hT.ne']
      simpa only [hval] using (hcont.tendsto T).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < T)
      exact sq_pos_of_pos (one_sub_div_counterexampleTime_pos hA hB hE₀ ht)
  have hinv_tend := tendsto_inv_nhdsGT_zero.comp hu_tend
  refine (Tendsto.const_mul_atTop hE₀ hinv_tend).congr fun t ↦ ?_
  simp [blowUpCounterexampleProfile_apply, div_eq_mul_inv, T]

/-- `Filter.limsup = ⊤` blow-up of `ODE.blowUpCounterexampleProfile` at `T`. -/
theorem limsup_blowUpCounterexampleProfile_eq_top {A B E₀ : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hE₀ : 0 < E₀) :
    Filter.limsup (fun t ↦ ENNReal.ofReal (blowUpCounterexampleProfile A B E₀ t))
      (𝓝[<] (blowUpCounterexampleTime A B E₀)) = ⊤ :=
  (ENNReal.tendsto_ofReal_atTop.comp
    (tendsto_blowUpCounterexampleProfile_atTop hA hB hE₀)).limsup_eq

/-- Unbounded-reach blow-up of `ODE.blowUpCounterexampleProfile` on `[0, T)`. -/
theorem forall_exists_le_blowUpCounterexampleProfile {A B E₀ : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hE₀ : 0 < E₀) (M : ℝ) :
    ∃ t ∈ Ico 0 (blowUpCounterexampleTime A B E₀),
      M ≤ blowUpCounterexampleProfile A B E₀ t :=
  forall_exists_le_of_limsup_eq_top (blowUpCounterexampleTime_pos hA hB hE₀)
    (limsup_blowUpCounterexampleProfile_eq_top hA hB hE₀) M

/-- Exact ODE law `E'(t) = A * E(t) * √(E(t))` for `ODE.blowUpCounterexampleProfile A 0 E₀`
when `B = 0`. -/
theorem hasDerivAt_blowUpCounterexampleProfile_zero_quad {A E₀ t : ℝ} (hA : 0 < A)
    (hE₀ : 0 < E₀) (ht : t < blowUpCounterexampleTime A 0 E₀) :
    HasDerivAt (blowUpCounterexampleProfile A 0 E₀)
      (A * blowUpCounterexampleProfile A 0 E₀ t *
        Real.sqrt (blowUpCounterexampleProfile A 0 E₀ t)) t := by
  have hu_pos := one_sub_div_counterexampleTime_pos hA le_rfl hE₀ ht
  let u : ℝ := 1 - t / blowUpCounterexampleTime A 0 E₀
  have hsqrt_E : Real.sqrt (blowUpCounterexampleProfile A 0 E₀ t) = Real.sqrt E₀ / u := by
    rw [blowUpCounterexampleProfile_apply, Real.sqrt_div hE₀.le, Real.sqrt_sq hu_pos.le]
  refine (hasDerivAt_blowUpCounterexampleProfile hA le_rfl hE₀ ht).congr_deriv ?_
  rw [hsqrt_E, blowUpCounterexampleProfile_apply]
  change (A + 0 * Real.sqrt E₀) * Real.sqrt E₀ * E₀ / u ^ 3 =
    A * (E₀ / u ^ 2) * (Real.sqrt E₀ / u)
  field_simp [hu_pos.ne']
  ring

/-- **Positive saturation witness (`B = 0`)**: for `A > 0` and `E₀ > 0`, the explicit profile
`ODE.blowUpCounterexampleProfile A 0 E₀` solves `E'(t) = A * E(t) * √(E(t))` on `[0, tStar)`
with `E 0 = E₀` and blows up at exact time `tStar = 2 / (A * √E₀)`. -/
theorem exists_eq_two_div_blowUp_zero_quad {A E₀ : ℝ} (hA : 0 < A) (hE₀ : 0 < E₀) :
    ∃ (E E' : ℝ → ℝ) (tStar : ℝ),
      0 < tStar ∧ tStar = 2 / (A * Real.sqrt E₀) ∧
      E 0 = E₀ ∧ ContinuousOn E (Ico 0 tStar) ∧
      (∀ t ∈ Ico 0 tStar, E₀ ≤ E t) ∧
      (∀ t ∈ Ioo 0 tStar, HasDerivAt E (E' t) t ∧ E' t = A * E t * Real.sqrt (E t)) ∧
      Tendsto E (𝓝[<] tStar) atTop ∧
      Filter.limsup (fun t ↦ ENNReal.ofReal (E t)) (𝓝[<] tStar) = ⊤ ∧
      (∀ M : ℝ, ∃ t ∈ Ico 0 tStar, M ≤ E t) :=
  ⟨blowUpCounterexampleProfile A 0 E₀,
    fun t ↦ A * blowUpCounterexampleProfile A 0 E₀ t *
      Real.sqrt (blowUpCounterexampleProfile A 0 E₀ t),
    blowUpCounterexampleTime A 0 E₀,
    blowUpCounterexampleTime_pos hA le_rfl hE₀,
    blowUpCounterexampleTime_zero_quad A E₀,
    blowUpCounterexampleProfile_zero A 0 E₀,
    continuousOn_blowUpCounterexampleProfile hA le_rfl hE₀,
    fun _ ht ↦ le_blowUpCounterexampleProfile hA le_rfl hE₀ ht,
    fun _ ht ↦ ⟨hasDerivAt_blowUpCounterexampleProfile_zero_quad hA hE₀ ht.2, rfl⟩,
    tendsto_blowUpCounterexampleProfile_atTop hA le_rfl hE₀,
    limsup_blowUpCounterexampleProfile_eq_top hA le_rfl hE₀,
    forall_exists_le_blowUpCounterexampleProfile hA le_rfl hE₀⟩

/-- **Sharpness counterexample (`B > 0`)**: whenever `B > 0`, there exists a smooth positive
solution `E` of `E'(t) ≤ A * E(t) ^ (3/2) + B * E(t) ^ 2` with `E 0 = E₀` that blows up strictly
before `2 / (A * √E₀)`, refuting any attempt to drop the negative logarithmic correction in
`ODE.bernoulliBlowUpAsymptoticLB`. -/
theorem exists_blowUp_lt_two_div_of_pos_quad {A B E₀ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hE₀ : 0 < E₀) :
    ∃ (E E' : ℝ → ℝ) (tStar : ℝ),
      0 < tStar ∧ tStar < 2 / (A * Real.sqrt E₀) ∧
      E 0 = E₀ ∧ ContinuousOn E (Ico 0 tStar) ∧
      (∀ t ∈ Ico 0 tStar, E₀ ≤ E t) ∧
      (∀ t ∈ Ioo 0 tStar,
        HasDerivAt E (E' t) t ∧ E' t ≤ A * E t ^ ((3 : ℝ) / 2) + B * E t ^ 2) ∧
      Tendsto E (𝓝[<] tStar) atTop ∧
      Filter.limsup (fun t ↦ ENNReal.ofReal (E t)) (𝓝[<] tStar) = ⊤ ∧
      (∀ M : ℝ, ∃ t ∈ Ico 0 tStar, M ≤ E t) := by
  refine ⟨blowUpCounterexampleProfile A B E₀,
    fun t ↦ (A + B * Real.sqrt E₀) * Real.sqrt E₀ * E₀ /
      (1 - t / blowUpCounterexampleTime A B E₀) ^ 3,
    blowUpCounterexampleTime A B E₀,
    blowUpCounterexampleTime_pos hA hB.le hE₀,
    blowUpCounterexampleTime_lt_two_div hA hB hE₀,
    blowUpCounterexampleProfile_zero A B E₀,
    continuousOn_blowUpCounterexampleProfile hA hB.le hE₀,
    fun _ ht ↦ le_blowUpCounterexampleProfile hA hB.le hE₀ ht,
    fun t ht ↦ ⟨hasDerivAt_blowUpCounterexampleProfile hA hB.le hE₀ ht.2, ?_⟩,
    tendsto_blowUpCounterexampleProfile_atTop hA hB.le hE₀,
    limsup_blowUpCounterexampleProfile_eq_top hA hB.le hE₀,
    forall_exists_le_blowUpCounterexampleProfile hA hB.le hE₀⟩
  have hle := deriv_blowUpCounterexampleProfile_le hA hB.le hE₀ (Ioo_subset_Ico_self ht)
  have hE_nonneg : 0 ≤ blowUpCounterexampleProfile A B E₀ t :=
    hE₀.le.trans (le_blowUpCounterexampleProfile hA hB.le hE₀ (Ioo_subset_Ico_self ht))
  simpa only [mul_assoc, mul_sqrt_eq_rpow hE_nonneg] using hle

end Sharpness

end ODE
