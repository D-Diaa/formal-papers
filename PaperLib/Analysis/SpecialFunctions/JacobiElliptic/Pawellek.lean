module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition

/-!
# Pawellek Generalized Jacobi Elliptic Functions

This module develops the generalized Jacobi elliptic functions `s`, `c`, `d₁`, `d₂` introduced by
M. Pawellek (*J. Math. Phys.* 52, 113504, 2011) for real parameters `k₁, k₂` satisfying
`k₂ ^ 2 < k₁ ^ 2 < 1` (covering in particular `0 ≤ k₂ < k₁ < 1`). With scale factor
`k₂' = √(1 - k₂²)` (`Real.pawellekScale k₂`) and reduced modulus
`κ = √((k₁² - k₂²) / (1 - k₂²))` (`Real.pawellekModulus k₁ k₂`), all four defining denominators
reduce to multiples of the single positive denominator `√(1 - k₂² + k₂² sn(κ, k₂' u)²)`.

## Main declarations

* `Real.pawellekScale`, `Real.pawellekModulus`, `Real.pawellekS`, `Real.pawellekC`,
  `Real.pawellekD₁`, `Real.pawellekD₂` and their `_def` unfolding identities.
* Parameter inequalities (`Real.pawellekScale_pos`, `Real.pawellekScale_sq`,
  `Real.pawellekModulus_sq`, `Real.pawellekModulus_sq_lt_one`, `Real.pawellekModulus_pos`),
  values at zero and quarter period, parities, positivity, uniform bounds, and degeneration at
  `k₂ = 0` (`Real.pawellekS_zero_right`, `Real.pawellekC_zero_right`,
  `Real.pawellekD₁_zero_right`, `Real.pawellekD₂_zero_right`).
* Classical quotient relations (`Real.pawellekS_div_pawellekD₂`, `Real.pawellekC_div_pawellekD₂`,
  `Real.pawellekD₁_div_pawellekD₂`), all five quadratic identities, and the hyperelliptic curve
  and elliptic double cover (`Real.pawellek_hyperelliptic_curve`,
  `Real.pawellek_double_cover_elliptic`).
* Global autonomous first-order ODE system (`Real.hasDerivAt_pawellekS`,
  `Real.hasDerivAt_pawellekC`, `Real.hasDerivAt_pawellekD₁`, `Real.hasDerivAt_pawellekD₂`) and
  continuity on `ℝ`.
* Trigonometric and algebraic hyperelliptic integral inversions (`Real.pawellek_trig_integral`,
  `Real.pawellek_complete_trig_integral`, `Real.integral_pawellekS`, `Real.integral_pawellekC_sub`,
  `Real.integral_pawellekC`, `Real.integral_pawellekD₁_sub`, `Real.integral_pawellekD₁`,
  `Real.integral_pawellekD₂_sub`, `Real.integral_pawellekD₂`).
* Addition and subtraction theorems (`Real.pawellekS_add`, `Real.pawellekS_sub`,
  `Real.pawellekC_add`, `Real.pawellekC_sub`, `Real.pawellekD₁_add`, `Real.pawellekD₁_sub`,
  `Real.pawellekD₂_add`, `Real.pawellekD₂_sub`) and the concrete parameter witness
  `Real.pawellek_witness_four_fifths_three_fifths`.

## References

* M. Pawellek, *On a generalization of Jacobi's elliptic functions and the double sine-Gordon kink
  chain*, J. Math. Phys. 52 (2011), 113504.
-/

public section

namespace Real

open TauCeti.Real MeasureTheory intervalIntegral Filter Set

/-! ### Definitions -/

/-- The scale factor `k₂' = √(1 - k₂²)` associated with the secondary parameter `k₂`. -/
noncomputable def pawellekScale (k₂ : ℝ) : ℝ :=
  √(1 - k₂ ^ 2)

/-- The reduced Jacobi modulus `κ = √((k₁² - k₂²) / (1 - k₂²))`. -/
noncomputable def pawellekModulus (k₁ k₂ : ℝ) : ℝ :=
  √((k₁ ^ 2 - k₂ ^ 2) / (1 - k₂ ^ 2))

/-- Pawellek's generalized Jacobi elliptic sine function `s(u; k₁, k₂)`. -/
noncomputable def pawellekS (k₁ k₂ u : ℝ) : ℝ :=
  jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) /
    √(1 - k₂ ^ 2 + k₂ ^ 2 * jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) ^ 2)

/-- Pawellek's generalized Jacobi elliptic cosine function `c(u; k₁, k₂)`. -/
noncomputable def pawellekC (k₁ k₂ u : ℝ) : ℝ :=
  pawellekScale k₂ * jacobiCn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) /
    √(1 - k₂ ^ 2 * jacobiCn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) ^ 2)

/-- Pawellek's first generalized delta-amplitude function `d₁(u; k₁, k₂)`. -/
noncomputable def pawellekD₁ (k₁ k₂ u : ℝ) : ℝ :=
  √(k₁ ^ 2 - k₂ ^ 2) * jacobiDn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) /
    √(k₁ ^ 2 - k₂ ^ 2 * jacobiDn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) ^ 2)

/-- Pawellek's second generalized delta-amplitude function `d₂(u; k₁, k₂)`. -/
noncomputable def pawellekD₂ (k₁ k₂ u : ℝ) : ℝ :=
  √(k₁ ^ 2 - k₂ ^ 2) /
    √(k₁ ^ 2 - k₂ ^ 2 * jacobiDn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) ^ 2)

/-- Unfolding identity for `Real.pawellekScale`. -/
theorem pawellekScale_def (k₂ : ℝ) : pawellekScale k₂ = √(1 - k₂ ^ 2) := (rfl)

/-- Unfolding identity for `Real.pawellekModulus`. -/
theorem pawellekModulus_def (k₁ k₂ : ℝ) :
    pawellekModulus k₁ k₂ = √((k₁ ^ 2 - k₂ ^ 2) / (1 - k₂ ^ 2)) := (rfl)

/-- Unfolding identity for `Real.pawellekS`. -/
theorem pawellekS_def (k₁ k₂ u : ℝ) :
    pawellekS k₁ k₂ u =
      jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) /
        √(1 - k₂ ^ 2 + k₂ ^ 2 * jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) ^ 2) :=
  (rfl)

/-- Unfolding identity for `Real.pawellekC`. -/
theorem pawellekC_def (k₁ k₂ u : ℝ) :
    pawellekC k₁ k₂ u =
      pawellekScale k₂ * jacobiCn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) /
        √(1 - k₂ ^ 2 * jacobiCn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) ^ 2) := (rfl)

/-- Unfolding identity for `Real.pawellekD₁`. -/
theorem pawellekD₁_def (k₁ k₂ u : ℝ) :
    pawellekD₁ k₁ k₂ u =
      √(k₁ ^ 2 - k₂ ^ 2) * jacobiDn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) /
        √(k₁ ^ 2 - k₂ ^ 2 * jacobiDn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) ^ 2) := (rfl)

/-- Unfolding identity for `Real.pawellekD₂`. -/
theorem pawellekD₂_def (k₁ k₂ u : ℝ) :
    pawellekD₂ k₁ k₂ u =
      √(k₁ ^ 2 - k₂ ^ 2) /
        √(k₁ ^ 2 - k₂ ^ 2 * jacobiDn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) ^ 2) := (rfl)

/-! ### Parameter properties -/

/-- For `k₂ ^ 2 < 1`, the scale factor `pawellekScale k₂ = √(1 - k₂²)` is strictly positive. -/
theorem pawellekScale_pos {k₂ : ℝ} (hk₂ : k₂ ^ 2 < 1) : 0 < pawellekScale k₂ := by
  rw [pawellekScale_def]
  exact sqrt_pos.mpr (sub_pos.mpr hk₂)

/-- For `k₂ ^ 2 ≤ 1`, `pawellekScale k₂ ^ 2 = 1 - k₂ ^ 2`. -/
theorem pawellekScale_sq {k₂ : ℝ} (hk₂ : k₂ ^ 2 ≤ 1) : pawellekScale k₂ ^ 2 = 1 - k₂ ^ 2 := by
  rw [pawellekScale_def, sq_sqrt (sub_nonneg.mpr hk₂)]

@[simp]
theorem pawellekScale_zero : pawellekScale 0 = 1 := by
  simp [pawellekScale_def]

/-- For `k₂ ^ 2 ≤ k₁ ^ 2` and `k₂ ^ 2 < 1`,
`pawellekModulus k₁ k₂ ^ 2 = (k₁ ^ 2 - k₂ ^ 2) / (1 - k₂ ^ 2)`. -/
theorem pawellekModulus_sq {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 ≤ k₁ ^ 2) (hk₂ : k₂ ^ 2 < 1) :
    pawellekModulus k₁ k₂ ^ 2 = (k₁ ^ 2 - k₂ ^ 2) / (1 - k₂ ^ 2) := by
  rw [pawellekModulus_def, sq_sqrt (div_nonneg (sub_nonneg.mpr hk₂₁) (sub_nonneg.mpr hk₂.le))]

/-- For `k₂ ^ 2 ≤ k₁ ^ 2` and `k₁ ^ 2 < 1`, `pawellekModulus k₁ k₂ ^ 2 < 1`. -/
theorem pawellekModulus_sq_lt_one {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 ≤ k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) :
    pawellekModulus k₁ k₂ ^ 2 < 1 := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans_lt hk₁
  rw [pawellekModulus_sq hk₂₁ hk₂, div_lt_one (sub_pos.mpr hk₂)]
  linarith

/-- For `k₂ ^ 2 < k₁ ^ 2` and `k₂ ^ 2 < 1`, `pawellekModulus k₁ k₂` is strictly positive. -/
theorem pawellekModulus_pos {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₂ : k₂ ^ 2 < 1) :
    0 < pawellekModulus k₁ k₂ := by
  rw [pawellekModulus_def]
  exact sqrt_pos.mpr (div_pos (sub_pos.mpr hk₂₁) (sub_pos.mpr hk₂))

@[simp]
theorem pawellekModulus_zero_right (k₁ : ℝ) : pawellekModulus k₁ 0 = |k₁| := by
  simp [pawellekModulus_def, sqrt_sq_eq_abs]

/-! ### Common denominator reduction -/

private noncomputable def pawellekDenom (k₁ k₂ u : ℝ) : ℝ :=
  √(1 - k₂ ^ 2 + k₂ ^ 2 * jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) ^ 2)

private lemma pawellekDenom_sq_pos (k₁ : ℝ) {k₂ : ℝ} (hk₂ : k₂ ^ 2 < 1) (u : ℝ) :
    0 < 1 - k₂ ^ 2 + k₂ ^ 2 * jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) ^ 2 := by
  nlinarith [sq_nonneg (k₂ * jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u))]

private lemma pawellekDenom_pos (k₁ : ℝ) {k₂ : ℝ} (hk₂ : k₂ ^ 2 < 1) (u : ℝ) :
    0 < pawellekDenom k₁ k₂ u :=
  sqrt_pos.mpr (pawellekDenom_sq_pos k₁ hk₂ u)

private lemma pawellekDenom_sq (k₁ : ℝ) {k₂ : ℝ} (hk₂ : k₂ ^ 2 < 1) (u : ℝ) :
    pawellekDenom k₁ k₂ u ^ 2 =
      1 - k₂ ^ 2 + k₂ ^ 2 * jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) ^ 2 :=
  sq_sqrt (pawellekDenom_sq_pos k₁ hk₂ u).le

private lemma pawellekS_eq_div_denom (k₁ k₂ u : ℝ) :
    pawellekS k₁ k₂ u =
      jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) / pawellekDenom k₁ k₂ u := (rfl)

private lemma pawellekC_eq_div_denom (k₁ k₂ u : ℝ) :
    pawellekC k₁ k₂ u =
      pawellekScale k₂ * jacobiCn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) /
        pawellekDenom k₁ k₂ u := by
  rw [pawellekC_def, pawellekDenom]
  congr 2
  nlinarith [jacobiSn_sq_add_jacobiCn_sq (pawellekModulus k₁ k₂) (pawellekScale k₂ * u)]

private lemma pawellek_dn_radicand_eq {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (u : ℝ) :
    k₁ ^ 2 - k₂ ^ 2 * jacobiDn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) ^ 2 =
      pawellekModulus k₁ k₂ ^ 2 * pawellekDenom k₁ k₂ u ^ 2 := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  have hdn := jacobiDn_sq (pawellekModulus_sq_lt_one hk₂₁.le hk₁).le (pawellekScale k₂ * u)
  rw [hdn, pawellekDenom_sq k₁ hk₂, pawellekModulus_sq hk₂₁.le hk₂]
  have hne : 1 - k₂ ^ 2 ≠ 0 := (sub_pos.mpr hk₂).ne'
  field_simp [hne]
  ring

private lemma sqrt_sub_sq_eq_mul {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₂ : k₂ ^ 2 < 1) :
    √(k₁ ^ 2 - k₂ ^ 2) = pawellekModulus k₁ k₂ * pawellekScale k₂ := by
  rw [pawellekModulus_def, pawellekScale_def,
    ← sqrt_mul (div_nonneg (sub_nonneg.mpr hk₂₁.le) (sub_nonneg.mpr hk₂.le)),
    div_mul_cancel₀ _ (sub_pos.mpr hk₂).ne']

private lemma pawellekD₁_eq_div_denom {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (u : ℝ) :
    pawellekD₁ k₁ k₂ u =
      pawellekScale k₂ * jacobiDn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) /
        pawellekDenom k₁ k₂ u := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  have hκpos := pawellekModulus_pos hk₂₁ hk₂
  have hDpos := pawellekDenom_pos k₁ hk₂ u
  rw [pawellekD₁_def, pawellek_dn_radicand_eq hk₂₁ hk₁, sqrt_sub_sq_eq_mul hk₂₁ hk₂,
    ← mul_pow, sqrt_sq (mul_pos hκpos hDpos).le]
  field_simp [hκpos.ne', hDpos.ne']

private lemma pawellekD₂_eq_div_denom {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (u : ℝ) :
    pawellekD₂ k₁ k₂ u = pawellekScale k₂ / pawellekDenom k₁ k₂ u := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  have hκpos := pawellekModulus_pos hk₂₁ hk₂
  have hDpos := pawellekDenom_pos k₁ hk₂ u
  rw [pawellekD₂_def, pawellek_dn_radicand_eq hk₂₁ hk₁, sqrt_sub_sq_eq_mul hk₂₁ hk₂,
    ← mul_pow, sqrt_sq (mul_pos hκpos hDpos).le]
  field_simp [hκpos.ne', hDpos.ne']

/-! ### Values at zero, parity, positivity, bounds, and degeneration -/

@[simp]
theorem pawellekS_zero (k₁ k₂ : ℝ) : pawellekS k₁ k₂ 0 = 0 := by
  simp [pawellekS_def]

/-- For `k₂ ^ 2 < 1`, `pawellekC k₁ k₂ 0 = 1`. -/
theorem pawellekC_zero {k₁ k₂ : ℝ} (hk₂ : k₂ ^ 2 < 1) : pawellekC k₁ k₂ 0 = 1 := by
  rw [pawellekC_def, mul_zero, jacobiCn_zero, mul_one, one_pow, mul_one, pawellekScale_def]
  exact div_self (sqrt_pos.mpr (sub_pos.mpr hk₂)).ne'

/-- For `k₂ ^ 2 < k₁ ^ 2`, `pawellekD₁ k₁ k₂ 0 = 1`. -/
theorem pawellekD₁_zero {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) : pawellekD₁ k₁ k₂ 0 = 1 := by
  rw [pawellekD₁_def, mul_zero, jacobiDn_zero, mul_one, one_pow, mul_one]
  exact div_self (sqrt_pos.mpr (sub_pos.mpr hk₂₁)).ne'

/-- For `k₂ ^ 2 < k₁ ^ 2`, `pawellekD₂ k₁ k₂ 0 = 1`. -/
theorem pawellekD₂_zero {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) : pawellekD₂ k₁ k₂ 0 = 1 := by
  rw [pawellekD₂_def, mul_zero, jacobiDn_zero, one_pow, mul_one]
  exact div_self (sqrt_pos.mpr (sub_pos.mpr hk₂₁)).ne'

/-- `pawellekS k₁ k₂` is odd in the argument `u`. -/
@[simp]
theorem pawellekS_neg (k₁ k₂ u : ℝ) : pawellekS k₁ k₂ (-u) = -pawellekS k₁ k₂ u := by
  simp [pawellekS_def, mul_neg, neg_div]

/-- `pawellekC k₁ k₂` is even in the argument `u`. -/
@[simp]
theorem pawellekC_neg (k₁ k₂ u : ℝ) : pawellekC k₁ k₂ (-u) = pawellekC k₁ k₂ u := by
  simp [pawellekC_def, mul_neg]

/-- `pawellekD₁ k₁ k₂` is even in the argument `u`. -/
@[simp]
theorem pawellekD₁_neg (k₁ k₂ u : ℝ) : pawellekD₁ k₁ k₂ (-u) = pawellekD₁ k₁ k₂ u := by
  simp [pawellekD₁_def, mul_neg]

/-- `pawellekD₂ k₁ k₂` is even in the argument `u`. -/
@[simp]
theorem pawellekD₂_neg (k₁ k₂ u : ℝ) : pawellekD₂ k₁ k₂ (-u) = pawellekD₂ k₁ k₂ u := by
  simp [pawellekD₂_def, mul_neg]

/-- For `k₂ ^ 2 < k₁ ^ 2 < 1`, `pawellekD₁ k₁ k₂ u` is strictly positive for all `u : ℝ`. -/
theorem pawellekD₁_pos {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    0 < pawellekD₁ k₁ k₂ u := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  rw [pawellekD₁_eq_div_denom hk₂₁ hk₁]
  exact div_pos
    (mul_pos (pawellekScale_pos hk₂) (jacobiDn_pos (pawellekModulus_sq_lt_one hk₂₁.le hk₁) _))
    (pawellekDenom_pos k₁ hk₂ u)

/-- For `k₂ ^ 2 < k₁ ^ 2 < 1`, `pawellekD₂ k₁ k₂ u` is strictly positive for all `u : ℝ`. -/
theorem pawellekD₂_pos {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    0 < pawellekD₂ k₁ k₂ u := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  rw [pawellekD₂_eq_div_denom hk₂₁ hk₁]
  exact div_pos (pawellekScale_pos hk₂) (pawellekDenom_pos k₁ hk₂ u)

/-- At `k₂ = 0`, `pawellekS` reduces to `jacobiSn`. -/
@[simp]
theorem pawellekS_zero_right (k₁ u : ℝ) : pawellekS k₁ 0 u = jacobiSn k₁ u := by
  rcases abs_choice k₁ with h | h <;> simp [pawellekS_def, h]

/-- At `k₂ = 0`, `pawellekC` reduces to `jacobiCn`. -/
@[simp]
theorem pawellekC_zero_right (k₁ u : ℝ) : pawellekC k₁ 0 u = jacobiCn k₁ u := by
  rcases abs_choice k₁ with h | h <;> simp [pawellekC_def, h]

/-- At `k₂ = 0` and `k₁ ≠ 0`, `pawellekD₁` reduces to `jacobiDn`. -/
theorem pawellekD₁_zero_right {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (u : ℝ) :
    pawellekD₁ k₁ 0 u = jacobiDn k₁ u := by
  rcases abs_choice k₁ with h | h <;>
    simp [pawellekD₁_def, sqrt_sq_eq_abs, h, mul_div_cancel_left₀ _ hk₁]

/-- At `k₂ = 0` and `k₁ ≠ 0`, `pawellekD₂` degenerates to the constant `1`. -/
theorem pawellekD₂_zero_right {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (u : ℝ) :
    pawellekD₂ k₁ 0 u = 1 := by
  simp [pawellekD₂_def, sqrt_sq_eq_abs, div_self (abs_ne_zero.mpr hk₁)]

/-! ### Quotient relations to classical Jacobi elliptic functions -/

/-- Quotient relation `s(u) / d₂(u) = sn(κ, k₂' u) / k₂'`. -/
theorem pawellekS_div_pawellekD₂ {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (u : ℝ) :
    pawellekS k₁ k₂ u / pawellekD₂ k₁ k₂ u =
      jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) / pawellekScale k₂ := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  rw [pawellekS_eq_div_denom, pawellekD₂_eq_div_denom hk₂₁ hk₁]
  field_simp [(pawellekDenom_pos k₁ hk₂ u).ne', (pawellekScale_pos hk₂).ne']

/-- Quotient relation `c(u) / d₂(u) = cn(κ, k₂' u)`. -/
theorem pawellekC_div_pawellekD₂ {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (u : ℝ) :
    pawellekC k₁ k₂ u / pawellekD₂ k₁ k₂ u =
      jacobiCn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  rw [pawellekC_eq_div_denom, pawellekD₂_eq_div_denom hk₂₁ hk₁]
  field_simp [(pawellekDenom_pos k₁ hk₂ u).ne', (pawellekScale_pos hk₂).ne']

/-- Quotient relation `d₁(u) / d₂(u) = dn(κ, k₂' u)`. -/
theorem pawellekD₁_div_pawellekD₂ {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (u : ℝ) :
    pawellekD₁ k₁ k₂ u / pawellekD₂ k₁ k₂ u =
      jacobiDn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  rw [pawellekD₁_eq_div_denom hk₂₁ hk₁, pawellekD₂_eq_div_denom hk₂₁ hk₁]
  field_simp [(pawellekDenom_pos k₁ hk₂ u).ne', (pawellekScale_pos hk₂).ne']

/-! ### Quadratic algebraic identities, bounds, and hyperelliptic curve -/

/-- Fundamental Pythagorean identity `s(u)² + c(u)² = 1`. -/
theorem pawellekS_sq_add_pawellekC_sq {k₁ k₂ : ℝ} (hk₂ : k₂ ^ 2 < 1) (u : ℝ) :
    pawellekS k₁ k₂ u ^ 2 + pawellekC k₁ k₂ u ^ 2 = 1 := by
  have hD := (pawellekDenom_pos k₁ hk₂ u).ne'
  rw [pawellekS_eq_div_denom, pawellekC_eq_div_denom, div_pow, div_pow, mul_pow,
    pawellekScale_sq hk₂.le, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hD),
    pawellekDenom_sq k₁ hk₂]
  nlinarith [jacobiSn_sq_add_jacobiCn_sq (pawellekModulus k₁ k₂) (pawellekScale k₂ * u)]

/-- Quadratic relation `c(u)² = 1 - s(u)²`. -/
theorem pawellekC_sq {k₁ k₂ : ℝ} (hk₂ : k₂ ^ 2 < 1) (u : ℝ) :
    pawellekC k₁ k₂ u ^ 2 = 1 - pawellekS k₁ k₂ u ^ 2 := by
  linarith [pawellekS_sq_add_pawellekC_sq (k₁ := k₁) hk₂ u]

/-- Uniform bound `|pawellekS k₁ k₂ u| ≤ 1` for `k₂ ^ 2 < 1`. -/
theorem abs_pawellekS_le_one {k₁ k₂ : ℝ} (hk₂ : k₂ ^ 2 < 1) (u : ℝ) :
    |pawellekS k₁ k₂ u| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  linarith [pawellekS_sq_add_pawellekC_sq (k₁ := k₁) hk₂ u, sq_nonneg (pawellekC k₁ k₂ u)]

/-- Uniform bound `|pawellekC k₁ k₂ u| ≤ 1` for `k₂ ^ 2 < 1`. -/
theorem abs_pawellekC_le_one {k₁ k₂ : ℝ} (hk₂ : k₂ ^ 2 < 1) (u : ℝ) :
    |pawellekC k₁ k₂ u| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  linarith [pawellekS_sq_add_pawellekC_sq (k₁ := k₁) hk₂ u, sq_nonneg (pawellekS k₁ k₂ u)]

/-- Quadratic relation `d₁(u)² = 1 - k₁² s(u)²`. -/
theorem pawellekD₁_sq {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    pawellekD₁ k₁ k₂ u ^ 2 = 1 - k₁ ^ 2 * pawellekS k₁ k₂ u ^ 2 := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  have hD := (pawellekDenom_pos k₁ hk₂ u).ne'
  have hdn := jacobiDn_sq (pawellekModulus_sq_lt_one hk₂₁.le hk₁).le (pawellekScale k₂ * u)
  rw [pawellekD₁_eq_div_denom hk₂₁ hk₁, pawellekS_eq_div_denom, div_pow, div_pow, mul_pow,
    pawellekScale_sq hk₂.le, hdn, pawellekModulus_sq hk₂₁.le hk₂]
  have hne : 1 - k₂ ^ 2 ≠ 0 := (sub_pos.mpr hk₂).ne'
  field_simp [hD, hne]
  rw [pawellekDenom_sq k₁ hk₂]
  ring

/-- Quadratic relation `d₂(u)² = 1 - k₂² s(u)²`. -/
theorem pawellekD₂_sq {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    pawellekD₂ k₁ k₂ u ^ 2 = 1 - k₂ ^ 2 * pawellekS k₁ k₂ u ^ 2 := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  have hD := (pawellekDenom_pos k₁ hk₂ u).ne'
  rw [pawellekD₂_eq_div_denom hk₂₁ hk₁, pawellekS_eq_div_denom, div_pow, div_pow,
    pawellekScale_sq hk₂.le]
  field_simp [hD]
  rw [pawellekDenom_sq k₁ hk₂]
  ring

/-- Quadratic relation `d₁(u)² - k₁² c(u)² = 1 - k₁²`. -/
theorem pawellekD₁_sq_sub_mul_pawellekC_sq {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (u : ℝ) :
    pawellekD₁ k₁ k₂ u ^ 2 - k₁ ^ 2 * pawellekC k₁ k₂ u ^ 2 = 1 - k₁ ^ 2 := by
  rw [pawellekD₁_sq hk₂₁ hk₁, pawellekC_sq (hk₂₁.trans hk₁)]
  ring

/-- Quadratic relation `d₂(u)² - k₂² c(u)² = 1 - k₂²`. -/
theorem pawellekD₂_sq_sub_mul_pawellekC_sq {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (u : ℝ) :
    pawellekD₂ k₁ k₂ u ^ 2 - k₂ ^ 2 * pawellekC k₁ k₂ u ^ 2 = 1 - k₂ ^ 2 := by
  rw [pawellekD₂_sq hk₂₁ hk₁, pawellekC_sq (hk₂₁.trans hk₁)]
  ring

/-- Quadratic relation `k₁² d₂(u)² - k₂² d₁(u)² = k₁² - k₂²`. -/
theorem sq_mul_pawellekD₂_sq_sub_sq_mul_pawellekD₁_sq {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2)
    (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    k₁ ^ 2 * pawellekD₂ k₁ k₂ u ^ 2 - k₂ ^ 2 * pawellekD₁ k₁ k₂ u ^ 2 = k₁ ^ 2 - k₂ ^ 2 := by
  rw [pawellekD₂_sq hk₂₁ hk₁, pawellekD₁_sq hk₂₁ hk₁]
  ring

/-- Genus-two hyperelliptic curve equation satisfied by `(s(u), c(u) d₁(u) d₂(u))`:
`(c(u) d₁(u) d₂(u))² = (1 - s(u)²)(1 - k₁² s(u)²)(1 - k₂² s(u)²)`. -/
theorem pawellek_hyperelliptic_curve {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (u : ℝ) :
    (pawellekC k₁ k₂ u * pawellekD₁ k₁ k₂ u * pawellekD₂ k₁ k₂ u) ^ 2 =
      (1 - pawellekS k₁ k₂ u ^ 2) * (1 - k₁ ^ 2 * pawellekS k₁ k₂ u ^ 2) *
        (1 - k₂ ^ 2 * pawellekS k₁ k₂ u ^ 2) := by
  rw [mul_pow, mul_pow, pawellekC_sq (hk₂₁.trans hk₁), pawellekD₁_sq hk₂₁ hk₁,
    pawellekD₂_sq hk₂₁ hk₁]

/-- Algebraic double cover from `y² = (1 - x²)(1 - k₁² x²)(1 - k₂² x²)` to the elliptic quartic
`w² = z(1 - z)(1 - k₁² z)(1 - k₂² z)` via `(x, y) ↦ (x², x y)`. -/
theorem pawellek_double_cover_elliptic {k₁ k₂ x y : ℝ}
    (h : y ^ 2 = (1 - x ^ 2) * (1 - k₁ ^ 2 * x ^ 2) * (1 - k₂ ^ 2 * x ^ 2)) :
    (x * y) ^ 2 = x ^ 2 * (1 - x ^ 2) * (1 - k₁ ^ 2 * x ^ 2) * (1 - k₂ ^ 2 * x ^ 2) := by
  rw [mul_pow, h]
  ring

/-! ### Autonomous first-order differential system and continuity -/

private lemma hasDerivAt_pawellekDenom {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (u : ℝ) :
    HasDerivAt (pawellekDenom k₁ k₂)
      (k₂ ^ 2 * pawellekScale k₂ *
        jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) *
        jacobiCn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) *
        jacobiDn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) /
        pawellekDenom k₁ k₂ u) u := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  have hmul : HasDerivAt (fun v : ℝ ↦ pawellekScale k₂ * v) (pawellekScale k₂) u := by
    simpa using (hasDerivAt_id u).const_mul (pawellekScale k₂)
  have hsn := (hasDerivAt_jacobiSn (pawellekModulus_sq_lt_one hk₂₁.le hk₁)
    (pawellekScale k₂ * u)).comp u hmul
  have hrad := ((hsn.pow 2).const_mul (k₂ ^ 2)).const_add (1 - k₂ ^ 2)
  have hsqrt := hrad.sqrt (pawellekDenom_sq_pos k₁ hk₂ u).ne'
  refine hsqrt.congr_deriv ?_
  have hD := (pawellekDenom_pos k₁ hk₂ u).ne'
  change _ / (2 * pawellekDenom k₁ k₂ u) = _
  simp only [Function.comp_apply, Nat.cast_ofNat]
  field_simp [hD]
  ring

/-- First derivative of `pawellekS`: `s'(u) = c(u) d₁(u) d₂(u)` for all `u : ℝ`. -/
theorem hasDerivAt_pawellekS {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    HasDerivAt (pawellekS k₁ k₂)
      (pawellekC k₁ k₂ u * pawellekD₁ k₁ k₂ u * pawellekD₂ k₁ k₂ u) u := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  have hmul : HasDerivAt (fun v : ℝ ↦ pawellekScale k₂ * v) (pawellekScale k₂) u := by
    simpa using (hasDerivAt_id u).const_mul (pawellekScale k₂)
  have hsn := (hasDerivAt_jacobiSn (pawellekModulus_sq_lt_one hk₂₁.le hk₁)
    (pawellekScale k₂ * u)).comp u hmul
  have hdiv := hsn.fun_div (hasDerivAt_pawellekDenom hk₂₁ hk₁ u) (pawellekDenom_pos k₁ hk₂ u).ne'
  rw [show pawellekS k₁ k₂ = fun v ↦
        jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * v) / pawellekDenom k₁ k₂ v from
      funext (pawellekS_eq_div_denom k₁ k₂),
    pawellekC_eq_div_denom, pawellekD₁_eq_div_denom hk₂₁ hk₁, pawellekD₂_eq_div_denom hk₂₁ hk₁]
  refine hdiv.congr_deriv ?_
  have hD := (pawellekDenom_pos k₁ hk₂ u).ne'
  simp only [Function.comp_apply]
  field_simp [hD]
  rw [pawellekDenom_sq k₁ hk₂,
    show pawellekScale k₂ ^ 3 = pawellekScale k₂ * pawellekScale k₂ ^ 2 by ring,
    pawellekScale_sq hk₂.le]
  ring

/-- First derivative of `pawellekC`: `c'(u) = -s(u) d₁(u) d₂(u)` for all `u : ℝ`. -/
theorem hasDerivAt_pawellekC {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    HasDerivAt (pawellekC k₁ k₂)
      (-pawellekS k₁ k₂ u * pawellekD₁ k₁ k₂ u * pawellekD₂ k₁ k₂ u) u := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  have hmul : HasDerivAt (fun v : ℝ ↦ pawellekScale k₂ * v) (pawellekScale k₂) u := by
    simpa using (hasDerivAt_id u).const_mul (pawellekScale k₂)
  have hcn := ((hasDerivAt_jacobiCn (pawellekModulus_sq_lt_one hk₂₁.le hk₁)
    (pawellekScale k₂ * u)).comp u hmul).const_mul (pawellekScale k₂)
  have hdiv := hcn.fun_div (hasDerivAt_pawellekDenom hk₂₁ hk₁ u) (pawellekDenom_pos k₁ hk₂ u).ne'
  rw [show pawellekC k₁ k₂ = fun v ↦
        pawellekScale k₂ * jacobiCn (pawellekModulus k₁ k₂) (pawellekScale k₂ * v) /
          pawellekDenom k₁ k₂ v from funext (pawellekC_eq_div_denom k₁ k₂),
    pawellekS_eq_div_denom, pawellekD₁_eq_div_denom hk₂₁ hk₁, pawellekD₂_eq_div_denom hk₂₁ hk₁]
  refine hdiv.congr_deriv ?_
  have hD := (pawellekDenom_pos k₁ hk₂ u).ne'
  have hsc := jacobiSn_sq_add_jacobiCn_sq (pawellekModulus k₁ k₂) (pawellekScale k₂ * u)
  simp only [Function.comp_apply]
  field_simp [hD]
  rw [pawellekDenom_sq k₁ hk₂]
  have hc : jacobiCn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) ^ 2 =
      1 - jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) ^ 2 := by linarith
  linear_combination
    -k₂ ^ 2 * pawellekScale k₂ ^ 2 * jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) *
      jacobiDn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) * hc

/-- First derivative of `pawellekD₁`: `d₁'(u) = -k₁² s(u) c(u) d₂(u)` for all `u : ℝ`. -/
theorem hasDerivAt_pawellekD₁ {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    HasDerivAt (pawellekD₁ k₁ k₂)
      (-k₁ ^ 2 * pawellekS k₁ k₂ u * pawellekC k₁ k₂ u * pawellekD₂ k₁ k₂ u) u := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  have hmul : HasDerivAt (fun v : ℝ ↦ pawellekScale k₂ * v) (pawellekScale k₂) u := by
    simpa using (hasDerivAt_id u).const_mul (pawellekScale k₂)
  have hdn := ((hasDerivAt_jacobiDn (pawellekModulus_sq_lt_one hk₂₁.le hk₁)
    (pawellekScale k₂ * u)).comp u hmul).const_mul (pawellekScale k₂)
  have hdiv := hdn.fun_div (hasDerivAt_pawellekDenom hk₂₁ hk₁ u) (pawellekDenom_pos k₁ hk₂ u).ne'
  rw [show pawellekD₁ k₁ k₂ = fun v ↦
        pawellekScale k₂ * jacobiDn (pawellekModulus k₁ k₂) (pawellekScale k₂ * v) /
          pawellekDenom k₁ k₂ v from funext (pawellekD₁_eq_div_denom hk₂₁ hk₁),
    pawellekS_eq_div_denom, pawellekC_eq_div_denom, pawellekD₂_eq_div_denom hk₂₁ hk₁]
  refine hdiv.congr_deriv ?_
  have hD := (pawellekDenom_pos k₁ hk₂ u).ne'
  have hrad := pawellek_dn_radicand_eq hk₂₁ hk₁ u
  simp only [Function.comp_apply]
  field_simp [hD]
  linear_combination
    pawellekScale k₂ ^ 2 * jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) *
      jacobiCn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) * hrad

/-- First derivative of `pawellekD₂`: `d₂'(u) = -k₂² s(u) c(u) d₁(u)` for all `u : ℝ`. -/
theorem hasDerivAt_pawellekD₂ {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) (u : ℝ) :
    HasDerivAt (pawellekD₂ k₁ k₂)
      (-k₂ ^ 2 * pawellekS k₁ k₂ u * pawellekC k₁ k₂ u * pawellekD₁ k₁ k₂ u) u := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  have hdiv := (hasDerivAt_const u (pawellekScale k₂)).fun_div
    (hasDerivAt_pawellekDenom hk₂₁ hk₁ u) (pawellekDenom_pos k₁ hk₂ u).ne'
  rw [show pawellekD₂ k₁ k₂ = fun v ↦ pawellekScale k₂ / pawellekDenom k₁ k₂ v from
      funext (pawellekD₂_eq_div_denom hk₂₁ hk₁),
    pawellekS_eq_div_denom, pawellekC_eq_div_denom, pawellekD₁_eq_div_denom hk₂₁ hk₁]
  refine hdiv.congr_deriv ?_
  have hD := (pawellekDenom_pos k₁ hk₂ u).ne'
  field_simp [hD]
  ring

/-- Continuity of `pawellekS k₁ k₂` on `ℝ`. -/
theorem continuous_pawellekS {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) :
    Continuous (pawellekS k₁ k₂) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_pawellekS hk₂₁ hk₁ u).continuousAt

/-- Continuity of `pawellekC k₁ k₂` on `ℝ`. -/
theorem continuous_pawellekC {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) :
    Continuous (pawellekC k₁ k₂) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_pawellekC hk₂₁ hk₁ u).continuousAt

/-- Continuity of `pawellekD₁ k₁ k₂` on `ℝ`. -/
theorem continuous_pawellekD₁ {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) :
    Continuous (pawellekD₁ k₁ k₂) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_pawellekD₁ hk₂₁ hk₁ u).continuousAt

/-- Continuity of `pawellekD₂ k₁ k₂` on `ℝ`. -/
theorem continuous_pawellekD₂ {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) :
    Continuous (pawellekD₂ k₁ k₂) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_pawellekD₂ hk₂₁ hk₁ u).continuousAt

/-! ### Quarter-period values and monotone change-of-variables helpers -/

/-- Quarter-period value `pawellekS k₁ k₂ (K(κ) / k₂') = 1`. -/
theorem pawellekS_quarter_period {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) :
    pawellekS k₁ k₂ (legendreK (pawellekModulus k₁ k₂) / pawellekScale k₂) = 1 := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  rw [pawellekS_def, mul_div_cancel₀ _ (pawellekScale_pos hk₂).ne',
    jacobiSn_legendreK (pawellekModulus_sq_lt_one hk₂₁.le hk₁)]
  norm_num

/-- Quarter-period value `pawellekC k₁ k₂ (K(κ) / k₂') = 0`. -/
theorem pawellekC_quarter_period {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) :
    pawellekC k₁ k₂ (legendreK (pawellekModulus k₁ k₂) / pawellekScale k₂) = 0 := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  rw [pawellekC_def, mul_div_cancel₀ _ (pawellekScale_pos hk₂).ne',
    jacobiCn_legendreK (pawellekModulus_sq_lt_one hk₂₁.le hk₁)]
  simp

private lemma pawellekC_pos_of_abs_lt {k₁ k₂ u : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (hu : |pawellekScale k₂ * u| < legendreK (pawellekModulus k₁ k₂)) :
    0 < pawellekC k₁ k₂ u := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  have hκlt := pawellekModulus_sq_lt_one hk₂₁.le hk₁
  have hlt := abs_lt.mp hu
  have ham₁ : -(π / 2) < jacobiAm (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) := by
    rw [← jacobiAm_legendreK hκlt, ← jacobiAm_neg]
    exact strictMono_jacobiAm _ hlt.1
  have ham₂ : jacobiAm (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) < π / 2 := by
    rw [← jacobiAm_legendreK hκlt]
    exact strictMono_jacobiAm _ hlt.2
  rw [pawellekC_eq_div_denom, jacobiCn_def]
  exact div_pos (mul_pos (pawellekScale_pos hk₂) (cos_pos_of_mem_Ioo ⟨ham₁, ham₂⟩))
    (pawellekDenom_pos k₁ hk₂ u)

private lemma pawellekS_pos_of_pos_of_lt {k₁ k₂ u : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (hu0 : 0 < u) (hu : pawellekScale k₂ * u < legendreK (pawellekModulus k₁ k₂)) :
    0 < pawellekS k₁ k₂ u := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  have hκlt := pawellekModulus_sq_lt_one hk₂₁.le hk₁
  have ham₁ : 0 < jacobiAm (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) := by
    rw [← jacobiAm_zero (pawellekModulus k₁ k₂)]
    exact strictMono_jacobiAm _ (mul_pos (pawellekScale_pos hk₂) hu0)
  have ham₂ : jacobiAm (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) < π := by
    have hlt : jacobiAm (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) < π / 2 := by
      rw [← jacobiAm_legendreK hκlt]
      exact strictMono_jacobiAm _ hu
    linarith [pi_pos]
  rw [pawellekS_eq_div_denom, jacobiSn_def]
  exact div_pos (sin_pos_of_pos_of_lt_pi ham₁ ham₂) (pawellekDenom_pos k₁ hk₂ u)

private lemma abs_scale_mul_lt_of_mem_Ioo {k₁ k₂ u x : ℝ} (hk₂ : k₂ ^ 2 < 1)
    (hu : |pawellekScale k₂ * u| ≤ legendreK (pawellekModulus k₁ k₂))
    (hx : x ∈ Ioo (min 0 u) (max 0 u)) :
    |pawellekScale k₂ * x| < legendreK (pawellekModulus k₁ k₂) := by
  have hk₂' := pawellekScale_pos hk₂
  have hax : |x| < |u| := by
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [min_eq_left hu0, max_eq_right hu0] at hx
      rw [abs_of_pos hx.1, abs_of_nonneg hu0]; exact hx.2
    · rw [min_eq_right hu0.le, max_eq_left hu0.le] at hx
      rw [abs_of_neg hx.2, abs_of_neg hu0]; linarith [hx.1]
  calc |pawellekScale k₂ * x| = pawellekScale k₂ * |x| := by rw [abs_mul, abs_of_pos hk₂']
    _ < pawellekScale k₂ * |u| := mul_lt_mul_of_pos_left hax hk₂'
    _ = |pawellekScale k₂ * u| := by rw [abs_mul, abs_of_pos hk₂']
    _ ≤ legendreK (pawellekModulus k₁ k₂) := hu

private lemma pawellek_interior_pos {k₁ k₂ u₁ u₂ x : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (hu₁0 : 0 ≤ u₁) (hu₂0 : 0 ≤ u₂)
    (hu₁ : pawellekScale k₂ * u₁ ≤ legendreK (pawellekModulus k₁ k₂))
    (hu₂ : pawellekScale k₂ * u₂ ≤ legendreK (pawellekModulus k₁ k₂))
    (hx : x ∈ Ioo (min u₁ u₂) (max u₁ u₂)) :
    0 < pawellekS k₁ k₂ x ∧ 0 < pawellekC k₁ k₂ x := by
  have hk₂' := pawellekScale_pos (hk₂₁.trans hk₁)
  have hx0 : 0 < x := lt_of_le_of_lt (le_min hu₁0 hu₂0) hx.1
  have hxK : pawellekScale k₂ * x < legendreK (pawellekModulus k₁ k₂) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 hk₂') (by
      rcases le_total u₁ u₂ with h | h <;> [rwa [max_eq_right h]; rwa [max_eq_left h]])
  have habs : |pawellekScale k₂ * x| < legendreK (pawellekModulus k₁ k₂) := by
    rwa [abs_of_pos (mul_pos hk₂' hx0)]
  exact ⟨pawellekS_pos_of_pos_of_lt hk₂₁ hk₁ hx0 hxK, pawellekC_pos_of_abs_lt hk₂₁ hk₁ habs⟩

private lemma ae_mem_Ioo_of_mem_uIoc (a b : ℝ) :
    ∀ᵐ x ∂volume, x ∈ uIoc a b → x ∈ Ioo (min a b) (max a b) := by
  have hne : ∀ᵐ x ∂volume, x ≠ max a b := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with x hne hx
  exact ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩

private lemma integral_inv_sqrt_comp_nonneg {f f' g : ℝ → ℝ} {u : ℝ}
    (hf : Continuous f) (hf0 : f 0 = 0)
    (hderiv : ∀ x ∈ Ioo (min 0 u) (max 0 u), HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Ioo (min 0 u) (max 0 u), 0 < f' x)
    (hg : ∀ x ∈ Ioo (min 0 u) (max 0 u), g (f x) = f' x ^ 2) :
    ∫ t in (0 : ℝ)..f u, (√(g t))⁻¹ = u := by
  have hsub := integral_comp_mul_deriv_of_deriv_nonneg (g := fun t ↦ (√(g t))⁻¹)
    hf.continuousOn hderiv (fun x hx ↦ (hpos x hx).le)
  rw [hf0] at hsub
  rw [← hsub]
  have hcongr : ∫ x in (0 : ℝ)..u, ((fun t ↦ (√(g t))⁻¹) ∘ f) x * f' x =
      ∫ _ in (0 : ℝ)..u, (1 : ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_mem_uIoc 0 u] with x hxmem hx
    have hIoo := hxmem hx
    simp only [Function.comp_apply, hg x hIoo, sqrt_sq (hpos x hIoo).le]
    exact inv_mul_cancel₀ (hpos x hIoo).ne'
  rw [hcongr]
  simp

private lemma integral_inv_sqrt_comp_nonpos {f f' g : ℝ → ℝ} {u₁ u₂ : ℝ}
    (hf : Continuous f) (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ Ioo (min u₁ u₂) (max u₁ u₂), f' x < 0)
    (hg : ∀ x ∈ Ioo (min u₁ u₂) (max u₁ u₂), g (f x) = (-f' x) ^ 2) :
    ∫ t in f u₂..f u₁, (√(g t))⁻¹ = u₂ - u₁ := by
  have hsub := integral_comp_mul_deriv_of_deriv_nonpos (g := fun t ↦ (√(g t))⁻¹)
    hf.continuousOn (fun x _ ↦ hderiv x) (fun x hx ↦ (hneg x hx).le)
  rw [integral_symm, ← hsub]
  have hcongr : ∫ x in u₁..u₂, ((fun t ↦ (√(g t))⁻¹) ∘ f) x * f' x =
      ∫ _ in u₁..u₂, (-1 : ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_mem_uIoc u₁ u₂] with x hxmem hx
    have hIoo := hxmem hx
    have hp : 0 < -f' x := neg_pos.mpr (hneg x hIoo)
    simp only [Function.comp_apply, hg x hIoo, sqrt_sq hp.le]
    calc (-f' x)⁻¹ * f' x = -((-f' x)⁻¹ * -f' x) := by ring
      _ = -1 := by rw [inv_mul_cancel₀ hp.ne']
  rw [hcongr]
  simp

/-! ### Trigonometric and algebraic hyperelliptic integral inversions -/

/-- Trigonometric hyperelliptic integral inversion: for `|k₂' u| ≤ K(κ)`,
`∫₀^{arcsin(s(u))} ((1 - k₁² sin² θ)(1 - k₂² sin² θ))^(-1/2) dθ = u`. -/
theorem pawellek_trig_integral {k₁ k₂ u : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (hu : |pawellekScale k₂ * u| ≤ legendreK (pawellekModulus k₁ k₂)) :
    ∫ θ in (0 : ℝ)..arcsin (pawellekS k₁ k₂ u),
      (√((1 - k₁ ^ 2 * sin θ ^ 2) * (1 - k₂ ^ 2 * sin θ ^ 2)))⁻¹ = u := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  refine integral_inv_sqrt_comp_nonneg
    (f := fun v ↦ arcsin (pawellekS k₁ k₂ v))
    (f' := fun v ↦ pawellekD₁ k₁ k₂ v * pawellekD₂ k₁ k₂ v)
    (continuous_arcsin.comp (continuous_pawellekS hk₂₁ hk₁)) (by simp)
    (fun x hx ↦ ?_)
    (fun x _ ↦ mul_pos (pawellekD₁_pos hk₂₁ hk₁ x) (pawellekD₂_pos hk₂₁ hk₁ x))
    (fun x _ ↦ ?_)
  · have hc := pawellekC_pos_of_abs_lt hk₂₁ hk₁ (abs_scale_mul_lt_of_mem_Ioo hk₂ hu hx)
    have hssq : pawellekS k₁ k₂ x ^ 2 < 1 := by
      linarith [pawellekC_sq (k₁ := k₁) hk₂ x, sq_pos_of_pos hc]
    have hs1 : pawellekS k₁ k₂ x ≠ 1 := fun h ↦ by rw [h] at hssq; norm_num at hssq
    have hsm1 : pawellekS k₁ k₂ x ≠ -1 := fun h ↦ by rw [h] at hssq; norm_num at hssq
    refine ((hasDerivAt_arcsin hsm1 hs1).comp x (hasDerivAt_pawellekS hk₂₁ hk₁ x)).congr_deriv ?_
    rw [← pawellekC_sq hk₂ x, sqrt_sq hc.le]
    field_simp [hc.ne']
  · have hsle := abs_le.mp (abs_pawellekS_le_one (k₁ := k₁) hk₂ x)
    rw [sin_arcsin hsle.1 hsle.2, ← pawellekD₁_sq hk₂₁ hk₁, ← pawellekD₂_sq hk₂₁ hk₁, mul_pow]

/-- Complete trigonometric hyperelliptic integral:
`∫₀^{π/2} ((1 - k₁² sin² θ)(1 - k₂² sin² θ))^(-1/2) dθ = K(κ) / k₂'`. -/
theorem pawellek_complete_trig_integral {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) :
    ∫ θ in (0 : ℝ)..(π / 2),
      (√((1 - k₁ ^ 2 * sin θ ^ 2) * (1 - k₂ ^ 2 * sin θ ^ 2)))⁻¹ =
        legendreK (pawellekModulus k₁ k₂) / pawellekScale k₂ := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  have hKpos := legendreK_pos (pawellekModulus_sq_lt_one hk₂₁.le hk₁)
  have hbound :
      |pawellekScale k₂ * (legendreK (pawellekModulus k₁ k₂) / pawellekScale k₂)| ≤
        legendreK (pawellekModulus k₁ k₂) := by
    rw [mul_div_cancel₀ _ (pawellekScale_pos hk₂).ne', abs_of_pos hKpos]
  have h := pawellek_trig_integral hk₂₁ hk₁ hbound
  rwa [pawellekS_quarter_period hk₂₁ hk₁, arcsin_one] at h

/-- Algebraic hyperelliptic integral inversion for `pawellekS`: for `|k₂' u| ≤ K(κ)`,
`∫₀^{s(u)} ((1 - t²)(1 - k₁² t²)(1 - k₂² t²))^(-1/2) dt = u`. -/
theorem integral_pawellekS {k₁ k₂ u : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (hu : |pawellekScale k₂ * u| ≤ legendreK (pawellekModulus k₁ k₂)) :
    ∫ t in (0 : ℝ)..pawellekS k₁ k₂ u,
      (√((1 - t ^ 2) * (1 - k₁ ^ 2 * t ^ 2) * (1 - k₂ ^ 2 * t ^ 2)))⁻¹ = u :=
  integral_inv_sqrt_comp_nonneg (continuous_pawellekS hk₂₁ hk₁) (pawellekS_zero k₁ k₂)
    (fun x _ ↦ hasDerivAt_pawellekS hk₂₁ hk₁ x)
    (fun x hx ↦ mul_pos (mul_pos
      (pawellekC_pos_of_abs_lt hk₂₁ hk₁ (abs_scale_mul_lt_of_mem_Ioo (hk₂₁.trans hk₁) hu hx))
      (pawellekD₁_pos hk₂₁ hk₁ x)) (pawellekD₂_pos hk₂₁ hk₁ x))
    (fun x _ ↦ (pawellek_hyperelliptic_curve hk₂₁ hk₁ x).symm)

/-- Hyperelliptic integral difference identity for `pawellekC` on `[0, K(κ) / k₂']`. -/
theorem integral_pawellekC_sub {k₁ k₂ u₁ u₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (hu₁0 : 0 ≤ u₁) (hu₂0 : 0 ≤ u₂)
    (hu₁ : pawellekScale k₂ * u₁ ≤ legendreK (pawellekModulus k₁ k₂))
    (hu₂ : pawellekScale k₂ * u₂ ≤ legendreK (pawellekModulus k₁ k₂)) :
    ∫ t in pawellekC k₁ k₂ u₂..pawellekC k₁ k₂ u₁,
      (√((1 - t ^ 2) * (1 - k₁ ^ 2 + k₁ ^ 2 * t ^ 2) * (1 - k₂ ^ 2 + k₂ ^ 2 * t ^ 2)))⁻¹ =
        u₂ - u₁ := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  refine integral_inv_sqrt_comp_nonpos (continuous_pawellekC hk₂₁ hk₁)
    (hasDerivAt_pawellekC hk₂₁ hk₁) (fun x hx ↦ ?_) (fun x _ ↦ ?_)
  · have hp := mul_pos (mul_pos (pawellek_interior_pos hk₂₁ hk₁ hu₁0 hu₂0 hu₁ hu₂ hx).1
      (pawellekD₁_pos hk₂₁ hk₁ x)) (pawellekD₂_pos hk₂₁ hk₁ x)
    linarith
  · have hs : 1 - pawellekC k₁ k₂ x ^ 2 = pawellekS k₁ k₂ x ^ 2 := by
      linarith [pawellekS_sq_add_pawellekC_sq (k₁ := k₁) hk₂ x]
    have hd₁ : 1 - k₁ ^ 2 + k₁ ^ 2 * pawellekC k₁ k₂ x ^ 2 = pawellekD₁ k₁ k₂ x ^ 2 := by
      linarith [pawellekD₁_sq_sub_mul_pawellekC_sq hk₂₁ hk₁ x]
    have hd₂ : 1 - k₂ ^ 2 + k₂ ^ 2 * pawellekC k₁ k₂ x ^ 2 = pawellekD₂ k₁ k₂ x ^ 2 := by
      linarith [pawellekD₂_sq_sub_mul_pawellekC_sq hk₂₁ hk₁ x]
    rw [hs, hd₁, hd₂]
    ring

/-- Algebraic hyperelliptic integral inversion for `pawellekC`: for `0 ≤ u` with `k₂' u ≤ K(κ)`,
`∫_{c(u)}^1 ((1 - t²)(1 - k₁² + k₁² t²)(1 - k₂² + k₂² t²))^(-1/2) dt = u`. -/
theorem integral_pawellekC {k₁ k₂ u : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (hu0 : 0 ≤ u) (hu : pawellekScale k₂ * u ≤ legendreK (pawellekModulus k₁ k₂)) :
    ∫ t in pawellekC k₁ k₂ u..(1 : ℝ),
      (√((1 - t ^ 2) * (1 - k₁ ^ 2 + k₁ ^ 2 * t ^ 2) * (1 - k₂ ^ 2 + k₂ ^ 2 * t ^ 2)))⁻¹ = u := by
  have hK := (legendreK_pos (pawellekModulus_sq_lt_one hk₂₁.le hk₁)).le
  simpa [pawellekC_zero (hk₂₁.trans hk₁)] using
    integral_pawellekC_sub hk₂₁ hk₁ le_rfl hu0 (by simpa using hK) hu

/-- Hyperelliptic integral difference identity for `pawellekD₁` on `[0, K(κ) / k₂']`. -/
theorem integral_pawellekD₁_sub {k₁ k₂ u₁ u₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (hu₁0 : 0 ≤ u₁) (hu₂0 : 0 ≤ u₂)
    (hu₁ : pawellekScale k₂ * u₁ ≤ legendreK (pawellekModulus k₁ k₂))
    (hu₂ : pawellekScale k₂ * u₂ ≤ legendreK (pawellekModulus k₁ k₂)) :
    ∫ t in pawellekD₁ k₁ k₂ u₂..pawellekD₁ k₁ k₂ u₁,
      (√((1 - t ^ 2) * (t ^ 2 - (1 - k₁ ^ 2)) * (1 - k₂ ^ 2 / k₁ ^ 2 * (1 - t ^ 2))))⁻¹ =
        u₂ - u₁ := by
  have hk₁sq : 0 < k₁ ^ 2 := lt_of_le_of_lt (sq_nonneg k₂) hk₂₁
  have hk₁0 : k₁ ≠ 0 := by intro h; rw [h] at hk₁sq; norm_num at hk₁sq
  refine integral_inv_sqrt_comp_nonpos (continuous_pawellekD₁ hk₂₁ hk₁)
    (hasDerivAt_pawellekD₁ hk₂₁ hk₁) (fun x hx ↦ ?_) (fun x _ ↦ ?_)
  · have ⟨hs, hc⟩ := pawellek_interior_pos hk₂₁ hk₁ hu₁0 hu₂0 hu₁ hu₂ hx
    have hp := mul_pos (mul_pos (mul_pos hk₁sq hs) hc) (pawellekD₂_pos hk₂₁ hk₁ x)
    linarith
  · have hs : 1 - pawellekD₁ k₁ k₂ x ^ 2 = k₁ ^ 2 * pawellekS k₁ k₂ x ^ 2 := by
      linarith [pawellekD₁_sq hk₂₁ hk₁ x]
    have hc : pawellekD₁ k₁ k₂ x ^ 2 - (1 - k₁ ^ 2) = k₁ ^ 2 * pawellekC k₁ k₂ x ^ 2 := by
      linarith [pawellekD₁_sq_sub_mul_pawellekC_sq hk₂₁ hk₁ x]
    have hd₂ : 1 - k₂ ^ 2 / k₁ ^ 2 * (1 - pawellekD₁ k₁ k₂ x ^ 2) = pawellekD₂ k₁ k₂ x ^ 2 := by
      rw [hs, pawellekD₂_sq hk₂₁ hk₁]
      field_simp [hk₁0]
    rw [hd₂, hs, hc]
    ring

/-- Algebraic hyperelliptic integral inversion for `pawellekD₁`: for `0 ≤ u` with `k₂' u ≤ K(κ)`,
`∫_{d₁(u)}^1 ((1 - t²)(t² - (1 - k₁²))(1 - (k₂²/k₁²)(1 - t²)))^(-1/2) dt = u`. -/
theorem integral_pawellekD₁ {k₁ k₂ u : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (hu0 : 0 ≤ u) (hu : pawellekScale k₂ * u ≤ legendreK (pawellekModulus k₁ k₂)) :
    ∫ t in pawellekD₁ k₁ k₂ u..(1 : ℝ),
      (√((1 - t ^ 2) * (t ^ 2 - (1 - k₁ ^ 2)) * (1 - k₂ ^ 2 / k₁ ^ 2 * (1 - t ^ 2))))⁻¹ = u := by
  have hK := (legendreK_pos (pawellekModulus_sq_lt_one hk₂₁.le hk₁)).le
  simpa [pawellekD₁_zero hk₂₁] using
    integral_pawellekD₁_sub hk₂₁ hk₁ le_rfl hu0 (by simpa using hK) hu

/-- Hyperelliptic integral difference identity for `pawellekD₂` on `[0, K(κ) / k₂']` when
`k₂ ≠ 0`. -/
theorem integral_pawellekD₂_sub {k₁ k₂ u₁ u₂ : ℝ} (hk₂0 : k₂ ≠ 0) (hk₂₁ : k₂ ^ 2 < k₁ ^ 2)
    (hk₁ : k₁ ^ 2 < 1) (hu₁0 : 0 ≤ u₁) (hu₂0 : 0 ≤ u₂)
    (hu₁ : pawellekScale k₂ * u₁ ≤ legendreK (pawellekModulus k₁ k₂))
    (hu₂ : pawellekScale k₂ * u₂ ≤ legendreK (pawellekModulus k₁ k₂)) :
    ∫ t in pawellekD₂ k₁ k₂ u₂..pawellekD₂ k₁ k₂ u₁,
      (√((1 - t ^ 2) * (t ^ 2 - (1 - k₂ ^ 2)) * (1 - k₁ ^ 2 / k₂ ^ 2 * (1 - t ^ 2))))⁻¹ =
        u₂ - u₁ := by
  have hk₂sq : 0 < k₂ ^ 2 := sq_pos_of_ne_zero hk₂0
  refine integral_inv_sqrt_comp_nonpos (continuous_pawellekD₂ hk₂₁ hk₁)
    (hasDerivAt_pawellekD₂ hk₂₁ hk₁) (fun x hx ↦ ?_) (fun x _ ↦ ?_)
  · have ⟨hs, hc⟩ := pawellek_interior_pos hk₂₁ hk₁ hu₁0 hu₂0 hu₁ hu₂ hx
    have hp := mul_pos (mul_pos (mul_pos hk₂sq hs) hc) (pawellekD₁_pos hk₂₁ hk₁ x)
    linarith
  · have hs : 1 - pawellekD₂ k₁ k₂ x ^ 2 = k₂ ^ 2 * pawellekS k₁ k₂ x ^ 2 := by
      linarith [pawellekD₂_sq hk₂₁ hk₁ x]
    have hc : pawellekD₂ k₁ k₂ x ^ 2 - (1 - k₂ ^ 2) = k₂ ^ 2 * pawellekC k₁ k₂ x ^ 2 := by
      linarith [pawellekD₂_sq_sub_mul_pawellekC_sq hk₂₁ hk₁ x]
    have hd₁ : 1 - k₁ ^ 2 / k₂ ^ 2 * (1 - pawellekD₂ k₁ k₂ x ^ 2) = pawellekD₁ k₁ k₂ x ^ 2 := by
      rw [hs, pawellekD₁_sq hk₂₁ hk₁]
      field_simp [hk₂0]
    rw [hd₁, hs, hc]
    ring

/-- Algebraic hyperelliptic integral inversion for `pawellekD₂`: for `k₂ ≠ 0` and `0 ≤ u` with
`k₂' u ≤ K(κ)`,
`∫_{d₂(u)}^1 ((1 - t²)(t² - (1 - k₂²))(1 - (k₁²/k₂²)(1 - t²)))^(-1/2) dt = u`. -/
theorem integral_pawellekD₂ {k₁ k₂ u : ℝ} (hk₂0 : k₂ ≠ 0) (hk₂₁ : k₂ ^ 2 < k₁ ^ 2)
    (hk₁ : k₁ ^ 2 < 1) (hu0 : 0 ≤ u)
    (hu : pawellekScale k₂ * u ≤ legendreK (pawellekModulus k₁ k₂)) :
    ∫ t in pawellekD₂ k₁ k₂ u..(1 : ℝ),
      (√((1 - t ^ 2) * (t ^ 2 - (1 - k₂ ^ 2)) * (1 - k₁ ^ 2 / k₂ ^ 2 * (1 - t ^ 2))))⁻¹ = u := by
  have hK := (legendreK_pos (pawellekModulus_sq_lt_one hk₂₁.le hk₁)).le
  simpa [pawellekD₂_zero hk₂₁] using
    integral_pawellekD₂_sub hk₂0 hk₂₁ hk₁ le_rfl hu0 (by simpa using hK) hu

/-! ### Addition and subtraction theorems -/

private lemma pawellek_add_bridge {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1)
    (u v : ℝ) :
    let A := pawellekD₂ k₁ k₂ u ^ 2 * pawellekD₂ k₁ k₂ v ^ 2 -
      (k₁ ^ 2 - k₂ ^ 2) * (1 - k₂ ^ 2) * pawellekS k₁ k₂ u ^ 2 * pawellekS k₁ k₂ v ^ 2
    let B := pawellekS k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekC k₁ k₂ v * pawellekD₁ k₁ k₂ v +
      pawellekS k₁ k₂ v * pawellekD₂ k₁ k₂ v * pawellekC k₁ k₂ u * pawellekD₁ k₁ k₂ u
    0 < A ∧
      jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * (u + v)) =
        pawellekScale k₂ * B / A ∧
      jacobiCn (pawellekModulus k₁ k₂) (pawellekScale k₂ * (u + v)) =
        (pawellekC k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekC k₁ k₂ v * pawellekD₂ k₁ k₂ v -
          (1 - k₂ ^ 2) * pawellekS k₁ k₂ u * pawellekD₁ k₁ k₂ u *
            pawellekS k₁ k₂ v * pawellekD₁ k₁ k₂ v) / A ∧
      jacobiDn (pawellekModulus k₁ k₂) (pawellekScale k₂ * (u + v)) =
        (pawellekD₁ k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekD₁ k₁ k₂ v * pawellekD₂ k₁ k₂ v -
          (k₁ ^ 2 - k₂ ^ 2) * pawellekS k₁ k₂ u * pawellekC k₁ k₂ u *
            pawellekS k₁ k₂ v * pawellekC k₁ k₂ v) / A ∧
      pawellekDenom k₁ k₂ (u + v) = pawellekScale k₂ * √(A ^ 2 + k₂ ^ 2 * B ^ 2) / A := by
  have hk₂ : k₂ ^ 2 < 1 := hk₂₁.trans hk₁
  have hκlt := pawellekModulus_sq_lt_one hk₂₁.le hk₁
  have hκsq := pawellekModulus_sq hk₂₁.le hk₂
  have hk₂'pos := pawellekScale_pos hk₂
  have hk₂'sq := pawellekScale_sq hk₂.le
  have hne : 1 - k₂ ^ 2 ≠ 0 := (sub_pos.mpr hk₂).ne'
  have hd₂u := pawellekD₂_pos hk₂₁ hk₁ u
  have hd₂v := pawellekD₂_pos hk₂₁ hk₁ v
  set s₁ := pawellekS k₁ k₂ u; set c₁ := pawellekC k₁ k₂ u
  set d₁u := pawellekD₁ k₁ k₂ u; set d₂u := pawellekD₂ k₁ k₂ u
  set s₂ := pawellekS k₁ k₂ v; set c₂ := pawellekC k₁ k₂ v
  set d₁v := pawellekD₁ k₁ k₂ v; set d₂v := pawellekD₂ k₁ k₂ v
  set A := d₂u ^ 2 * d₂v ^ 2 - (k₁ ^ 2 - k₂ ^ 2) * (1 - k₂ ^ 2) * s₁ ^ 2 * s₂ ^ 2
  set B := s₁ * d₂u * c₂ * d₁v + s₂ * d₂v * c₁ * d₁u
  have hsnu : jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) =
      pawellekScale k₂ * s₁ / d₂u := by
    have h : s₁ / d₂u = jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) /
        pawellekScale k₂ := pawellekS_div_pawellekD₂ hk₂₁ hk₁ u
    field_simp [hd₂u.ne', hk₂'pos.ne'] at h ⊢; linarith
  have hsnv : jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * v) =
      pawellekScale k₂ * s₂ / d₂v := by
    have h : s₂ / d₂v = jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * v) /
        pawellekScale k₂ := pawellekS_div_pawellekD₂ hk₂₁ hk₁ v
    field_simp [hd₂v.ne', hk₂'pos.ne'] at h ⊢; linarith
  have hcnu : jacobiCn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) = c₁ / d₂u :=
    (pawellekC_div_pawellekD₂ hk₂₁ hk₁ u).symm
  have hcnv : jacobiCn (pawellekModulus k₁ k₂) (pawellekScale k₂ * v) = c₂ / d₂v :=
    (pawellekC_div_pawellekD₂ hk₂₁ hk₁ v).symm
  have hdnu : jacobiDn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) = d₁u / d₂u :=
    (pawellekD₁_div_pawellekD₂ hk₂₁ hk₁ u).symm
  have hdnv : jacobiDn (pawellekModulus k₁ k₂) (pawellekScale k₂ * v) = d₁v / d₂v :=
    (pawellekD₁_div_pawellekD₂ hk₂₁ hk₁ v).symm
  set Q := 1 - pawellekModulus k₁ k₂ ^ 2 *
    jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * u) ^ 2 *
    jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * v) ^ 2
  have hQpos : 0 < Q := one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hκlt _ _
  have hAeq : A = d₂u ^ 2 * d₂v ^ 2 * Q := by
    dsimp only [A, Q]
    rw [hsnu, hsnv, hκsq]
    field_simp [hd₂u.ne', hd₂v.ne', hne]
    rw [show pawellekScale k₂ ^ 4 = (pawellekScale k₂ ^ 2) ^ 2 by ring, hk₂'sq]
    ring
  have hApos : 0 < A := by
    rw [hAeq]
    exact mul_pos (mul_pos (sq_pos_of_pos hd₂u) (sq_pos_of_pos hd₂v)) hQpos
  have hsn_add : jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * (u + v)) =
      pawellekScale k₂ * B / A := by
    rw [mul_add, jacobiSn_add hκlt, hAeq]
    change _ / Q = _
    rw [hsnu, hsnv, hcnu, hcnv, hdnu, hdnv]
    dsimp only [B]
    field_simp [hd₂u.ne', hd₂v.ne', hQpos.ne']
  have hcn_add : jacobiCn (pawellekModulus k₁ k₂) (pawellekScale k₂ * (u + v)) =
      (c₁ * d₂u * c₂ * d₂v - (1 - k₂ ^ 2) * s₁ * d₁u * s₂ * d₁v) / A := by
    rw [mul_add, jacobiCn_add hκlt, hAeq]
    change _ / Q = _
    rw [hsnu, hsnv, hcnu, hcnv, hdnu, hdnv]
    field_simp [hd₂u.ne', hd₂v.ne', hQpos.ne']
    rw [hk₂'sq]
    ring
  have hdn_add : jacobiDn (pawellekModulus k₁ k₂) (pawellekScale k₂ * (u + v)) =
      (d₁u * d₂u * d₁v * d₂v - (k₁ ^ 2 - k₂ ^ 2) * s₁ * c₁ * s₂ * c₂) / A := by
    rw [mul_add, jacobiDn_add hκlt, hAeq]
    change _ / Q = _
    rw [hsnu, hsnv, hcnu, hcnv, hdnu, hdnv, hκsq]
    field_simp [hd₂u.ne', hd₂v.ne', hQpos.ne', hne]
    rw [hk₂'sq]
    ring
  have hdenom : pawellekDenom k₁ k₂ (u + v) = pawellekScale k₂ * √(A ^ 2 + k₂ ^ 2 * B ^ 2) / A := by
    have hrad :
        1 - k₂ ^ 2 + k₂ ^ 2 * jacobiSn (pawellekModulus k₁ k₂) (pawellekScale k₂ * (u + v)) ^ 2 =
          (pawellekScale k₂ / A) ^ 2 * (A ^ 2 + k₂ ^ 2 * B ^ 2) := by
      rw [hsn_add]
      field_simp [hApos.ne']
      rw [hk₂'sq]
      ring
    rw [pawellekDenom, hrad, sqrt_mul (sq_nonneg _), sqrt_sq (div_pos hk₂'pos hApos).le,
      div_mul_eq_mul_div]
  exact ⟨hApos, hsn_add, hcn_add, hdn_add, hdenom⟩

/-- Addition theorem for `pawellekS`. Here `(k₁² - k₂²)(1 - k₂²) = κ² k₂'⁴`. -/
theorem pawellekS_add {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) (u v : ℝ) :
    pawellekS k₁ k₂ (u + v) =
      (pawellekS k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekC k₁ k₂ v * pawellekD₁ k₁ k₂ v +
        pawellekS k₁ k₂ v * pawellekD₂ k₁ k₂ v * pawellekC k₁ k₂ u * pawellekD₁ k₁ k₂ u) /
        √((pawellekD₂ k₁ k₂ u ^ 2 * pawellekD₂ k₁ k₂ v ^ 2 -
            (k₁ ^ 2 - k₂ ^ 2) * (1 - k₂ ^ 2) *
              pawellekS k₁ k₂ u ^ 2 * pawellekS k₁ k₂ v ^ 2) ^ 2 +
          k₂ ^ 2 *
            (pawellekS k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekC k₁ k₂ v * pawellekD₁ k₁ k₂ v +
              pawellekS k₁ k₂ v * pawellekD₂ k₁ k₂ v *
                pawellekC k₁ k₂ u * pawellekD₁ k₁ k₂ u) ^ 2) := by
  have hk₂' := pawellekScale_pos (hk₂₁.trans hk₁)
  obtain ⟨hApos, hsn, _, _, hdenom⟩ := pawellek_add_bridge hk₂₁ hk₁ u v
  set A := pawellekD₂ k₁ k₂ u ^ 2 * pawellekD₂ k₁ k₂ v ^ 2 -
    (k₁ ^ 2 - k₂ ^ 2) * (1 - k₂ ^ 2) * pawellekS k₁ k₂ u ^ 2 * pawellekS k₁ k₂ v ^ 2
  set B := pawellekS k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekC k₁ k₂ v * pawellekD₁ k₁ k₂ v +
    pawellekS k₁ k₂ v * pawellekD₂ k₁ k₂ v * pawellekC k₁ k₂ u * pawellekD₁ k₁ k₂ u
  rw [pawellekS_eq_div_denom, hsn, hdenom]
  field_simp [hk₂'.ne', hApos.ne']

/-- Subtraction theorem for `pawellekS`. -/
theorem pawellekS_sub {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) (u v : ℝ) :
    pawellekS k₁ k₂ (u - v) =
      (pawellekS k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekC k₁ k₂ v * pawellekD₁ k₁ k₂ v -
        pawellekS k₁ k₂ v * pawellekD₂ k₁ k₂ v * pawellekC k₁ k₂ u * pawellekD₁ k₁ k₂ u) /
        √((pawellekD₂ k₁ k₂ u ^ 2 * pawellekD₂ k₁ k₂ v ^ 2 -
            (k₁ ^ 2 - k₂ ^ 2) * (1 - k₂ ^ 2) *
              pawellekS k₁ k₂ u ^ 2 * pawellekS k₁ k₂ v ^ 2) ^ 2 +
          k₂ ^ 2 *
            (pawellekS k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekC k₁ k₂ v * pawellekD₁ k₁ k₂ v -
              pawellekS k₁ k₂ v * pawellekD₂ k₁ k₂ v *
                pawellekC k₁ k₂ u * pawellekD₁ k₁ k₂ u) ^ 2) := by
  rw [sub_eq_add_neg, pawellekS_add hk₂₁ hk₁]
  simp only [pawellekS_neg, pawellekC_neg, pawellekD₁_neg, pawellekD₂_neg, neg_sq]
  ring_nf

/-- Addition theorem for `pawellekC`. Here `1 - k₂² = k₂'²` and
`(k₁² - k₂²)(1 - k₂²) = κ² k₂'⁴`. -/
theorem pawellekC_add {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) (u v : ℝ) :
    pawellekC k₁ k₂ (u + v) =
      (pawellekC k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekC k₁ k₂ v * pawellekD₂ k₁ k₂ v -
        (1 - k₂ ^ 2) * pawellekS k₁ k₂ u * pawellekD₁ k₁ k₂ u *
          pawellekS k₁ k₂ v * pawellekD₁ k₁ k₂ v) /
        √((pawellekD₂ k₁ k₂ u ^ 2 * pawellekD₂ k₁ k₂ v ^ 2 -
            (k₁ ^ 2 - k₂ ^ 2) * (1 - k₂ ^ 2) *
              pawellekS k₁ k₂ u ^ 2 * pawellekS k₁ k₂ v ^ 2) ^ 2 +
          k₂ ^ 2 *
            (pawellekS k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekC k₁ k₂ v * pawellekD₁ k₁ k₂ v +
              pawellekS k₁ k₂ v * pawellekD₂ k₁ k₂ v *
                pawellekC k₁ k₂ u * pawellekD₁ k₁ k₂ u) ^ 2) := by
  have hk₂' := pawellekScale_pos (hk₂₁.trans hk₁)
  obtain ⟨hApos, _, hcn, _, hdenom⟩ := pawellek_add_bridge hk₂₁ hk₁ u v
  set A := pawellekD₂ k₁ k₂ u ^ 2 * pawellekD₂ k₁ k₂ v ^ 2 -
    (k₁ ^ 2 - k₂ ^ 2) * (1 - k₂ ^ 2) * pawellekS k₁ k₂ u ^ 2 * pawellekS k₁ k₂ v ^ 2
  set B := pawellekS k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekC k₁ k₂ v * pawellekD₁ k₁ k₂ v +
    pawellekS k₁ k₂ v * pawellekD₂ k₁ k₂ v * pawellekC k₁ k₂ u * pawellekD₁ k₁ k₂ u
  rw [pawellekC_eq_div_denom, hcn, hdenom]
  field_simp [hk₂'.ne', hApos.ne']

/-- Subtraction theorem for `pawellekC`. -/
theorem pawellekC_sub {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) (u v : ℝ) :
    pawellekC k₁ k₂ (u - v) =
      (pawellekC k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekC k₁ k₂ v * pawellekD₂ k₁ k₂ v +
        (1 - k₂ ^ 2) * pawellekS k₁ k₂ u * pawellekD₁ k₁ k₂ u *
          pawellekS k₁ k₂ v * pawellekD₁ k₁ k₂ v) /
        √((pawellekD₂ k₁ k₂ u ^ 2 * pawellekD₂ k₁ k₂ v ^ 2 -
            (k₁ ^ 2 - k₂ ^ 2) * (1 - k₂ ^ 2) *
              pawellekS k₁ k₂ u ^ 2 * pawellekS k₁ k₂ v ^ 2) ^ 2 +
          k₂ ^ 2 *
            (pawellekS k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekC k₁ k₂ v * pawellekD₁ k₁ k₂ v -
              pawellekS k₁ k₂ v * pawellekD₂ k₁ k₂ v *
                pawellekC k₁ k₂ u * pawellekD₁ k₁ k₂ u) ^ 2) := by
  rw [sub_eq_add_neg, pawellekC_add hk₂₁ hk₁]
  simp only [pawellekS_neg, pawellekC_neg, pawellekD₁_neg, pawellekD₂_neg, neg_sq]
  ring_nf

/-- Addition theorem for `pawellekD₁`. Here `k₁² - k₂² = κ² k₂'²` and
`(k₁² - k₂²)(1 - k₂²) = κ² k₂'⁴`. -/
theorem pawellekD₁_add {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) (u v : ℝ) :
    pawellekD₁ k₁ k₂ (u + v) =
      (pawellekD₁ k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekD₁ k₁ k₂ v * pawellekD₂ k₁ k₂ v -
        (k₁ ^ 2 - k₂ ^ 2) * pawellekS k₁ k₂ u * pawellekC k₁ k₂ u *
          pawellekS k₁ k₂ v * pawellekC k₁ k₂ v) /
        √((pawellekD₂ k₁ k₂ u ^ 2 * pawellekD₂ k₁ k₂ v ^ 2 -
            (k₁ ^ 2 - k₂ ^ 2) * (1 - k₂ ^ 2) *
              pawellekS k₁ k₂ u ^ 2 * pawellekS k₁ k₂ v ^ 2) ^ 2 +
          k₂ ^ 2 *
            (pawellekS k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekC k₁ k₂ v * pawellekD₁ k₁ k₂ v +
              pawellekS k₁ k₂ v * pawellekD₂ k₁ k₂ v *
                pawellekC k₁ k₂ u * pawellekD₁ k₁ k₂ u) ^ 2) := by
  have hk₂' := pawellekScale_pos (hk₂₁.trans hk₁)
  obtain ⟨hApos, _, _, hdn, hdenom⟩ := pawellek_add_bridge hk₂₁ hk₁ u v
  set A := pawellekD₂ k₁ k₂ u ^ 2 * pawellekD₂ k₁ k₂ v ^ 2 -
    (k₁ ^ 2 - k₂ ^ 2) * (1 - k₂ ^ 2) * pawellekS k₁ k₂ u ^ 2 * pawellekS k₁ k₂ v ^ 2
  set B := pawellekS k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekC k₁ k₂ v * pawellekD₁ k₁ k₂ v +
    pawellekS k₁ k₂ v * pawellekD₂ k₁ k₂ v * pawellekC k₁ k₂ u * pawellekD₁ k₁ k₂ u
  rw [pawellekD₁_eq_div_denom hk₂₁ hk₁, hdn, hdenom]
  field_simp [hk₂'.ne', hApos.ne']

/-- Subtraction theorem for `pawellekD₁`. -/
theorem pawellekD₁_sub {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) (u v : ℝ) :
    pawellekD₁ k₁ k₂ (u - v) =
      (pawellekD₁ k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekD₁ k₁ k₂ v * pawellekD₂ k₁ k₂ v +
        (k₁ ^ 2 - k₂ ^ 2) * pawellekS k₁ k₂ u * pawellekC k₁ k₂ u *
          pawellekS k₁ k₂ v * pawellekC k₁ k₂ v) /
        √((pawellekD₂ k₁ k₂ u ^ 2 * pawellekD₂ k₁ k₂ v ^ 2 -
            (k₁ ^ 2 - k₂ ^ 2) * (1 - k₂ ^ 2) *
              pawellekS k₁ k₂ u ^ 2 * pawellekS k₁ k₂ v ^ 2) ^ 2 +
          k₂ ^ 2 *
            (pawellekS k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekC k₁ k₂ v * pawellekD₁ k₁ k₂ v -
              pawellekS k₁ k₂ v * pawellekD₂ k₁ k₂ v *
                pawellekC k₁ k₂ u * pawellekD₁ k₁ k₂ u) ^ 2) := by
  rw [sub_eq_add_neg, pawellekD₁_add hk₂₁ hk₁]
  simp only [pawellekS_neg, pawellekC_neg, pawellekD₁_neg, pawellekD₂_neg, neg_sq]
  ring_nf

/-- Addition theorem for `pawellekD₂`. -/
theorem pawellekD₂_add {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) (u v : ℝ) :
    pawellekD₂ k₁ k₂ (u + v) =
      (pawellekD₂ k₁ k₂ u ^ 2 * pawellekD₂ k₁ k₂ v ^ 2 -
        (k₁ ^ 2 - k₂ ^ 2) * (1 - k₂ ^ 2) * pawellekS k₁ k₂ u ^ 2 * pawellekS k₁ k₂ v ^ 2) /
        √((pawellekD₂ k₁ k₂ u ^ 2 * pawellekD₂ k₁ k₂ v ^ 2 -
            (k₁ ^ 2 - k₂ ^ 2) * (1 - k₂ ^ 2) *
              pawellekS k₁ k₂ u ^ 2 * pawellekS k₁ k₂ v ^ 2) ^ 2 +
          k₂ ^ 2 *
            (pawellekS k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekC k₁ k₂ v * pawellekD₁ k₁ k₂ v +
              pawellekS k₁ k₂ v * pawellekD₂ k₁ k₂ v *
                pawellekC k₁ k₂ u * pawellekD₁ k₁ k₂ u) ^ 2) := by
  have hk₂' := pawellekScale_pos (hk₂₁.trans hk₁)
  obtain ⟨hApos, _, _, _, hdenom⟩ := pawellek_add_bridge hk₂₁ hk₁ u v
  set A := pawellekD₂ k₁ k₂ u ^ 2 * pawellekD₂ k₁ k₂ v ^ 2 -
    (k₁ ^ 2 - k₂ ^ 2) * (1 - k₂ ^ 2) * pawellekS k₁ k₂ u ^ 2 * pawellekS k₁ k₂ v ^ 2
  set B := pawellekS k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekC k₁ k₂ v * pawellekD₁ k₁ k₂ v +
    pawellekS k₁ k₂ v * pawellekD₂ k₁ k₂ v * pawellekC k₁ k₂ u * pawellekD₁ k₁ k₂ u
  rw [pawellekD₂_eq_div_denom hk₂₁ hk₁, hdenom]
  field_simp [hk₂'.ne', hApos.ne']

/-- Subtraction theorem for `pawellekD₂`. -/
theorem pawellekD₂_sub {k₁ k₂ : ℝ} (hk₂₁ : k₂ ^ 2 < k₁ ^ 2) (hk₁ : k₁ ^ 2 < 1) (u v : ℝ) :
    pawellekD₂ k₁ k₂ (u - v) =
      (pawellekD₂ k₁ k₂ u ^ 2 * pawellekD₂ k₁ k₂ v ^ 2 -
        (k₁ ^ 2 - k₂ ^ 2) * (1 - k₂ ^ 2) * pawellekS k₁ k₂ u ^ 2 * pawellekS k₁ k₂ v ^ 2) /
        √((pawellekD₂ k₁ k₂ u ^ 2 * pawellekD₂ k₁ k₂ v ^ 2 -
            (k₁ ^ 2 - k₂ ^ 2) * (1 - k₂ ^ 2) *
              pawellekS k₁ k₂ u ^ 2 * pawellekS k₁ k₂ v ^ 2) ^ 2 +
          k₂ ^ 2 *
            (pawellekS k₁ k₂ u * pawellekD₂ k₁ k₂ u * pawellekC k₁ k₂ v * pawellekD₁ k₁ k₂ v -
              pawellekS k₁ k₂ v * pawellekD₂ k₁ k₂ v *
                pawellekC k₁ k₂ u * pawellekD₁ k₁ k₂ u) ^ 2) := by
  rw [sub_eq_add_neg, pawellekD₂_add hk₂₁ hk₁]
  simp only [pawellekS_neg, pawellekC_neg, pawellekD₁_neg, pawellekD₂_neg, neg_sq]
  ring_nf

/-! ### Concrete parameter witness -/

/-- Concrete intended-domain witness at `(k₁, k₂) = (4 / 5, 3 / 5)`: the scale factor is `4 / 5`,
the reduced modulus is `√7 / 4`, the quarter-period values satisfy `s = 1` and `c = 0`, and the
Pythagorean identity and positivity of `d₁, d₂` hold everywhere on `ℝ`. -/
theorem pawellek_witness_four_fifths_three_fifths :
    pawellekScale (3 / 5) = 4 / 5 ∧
      pawellekModulus (4 / 5) (3 / 5) = √7 / 4 ∧
      pawellekS (4 / 5) (3 / 5) (5 / 4 * legendreK (√7 / 4)) = 1 ∧
      pawellekC (4 / 5) (3 / 5) (5 / 4 * legendreK (√7 / 4)) = 0 ∧
      (∀ u : ℝ, pawellekS (4 / 5) (3 / 5) u ^ 2 + pawellekC (4 / 5) (3 / 5) u ^ 2 = 1) ∧
      (∀ u : ℝ, 0 < pawellekD₁ (4 / 5) (3 / 5) u ∧ 0 < pawellekD₂ (4 / 5) (3 / 5) u) := by
  have hk₂₁ : (3 / 5 : ℝ) ^ 2 < (4 / 5 : ℝ) ^ 2 := by norm_num
  have hk₁ : (4 / 5 : ℝ) ^ 2 < 1 := by norm_num
  have hscale : pawellekScale (3 / 5) = 4 / 5 := by
    rw [pawellekScale_def, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
  have hmod : pawellekModulus (4 / 5) (3 / 5) = √7 / 4 := by
    rw [pawellekModulus_def,
      show ((4 / 5 : ℝ) ^ 2 - (3 / 5) ^ 2) / (1 - (3 / 5) ^ 2) = 7 / 4 ^ 2 by norm_num,
      sqrt_div (by norm_num), sqrt_sq (by norm_num)]
  have hq : legendreK (pawellekModulus (4 / 5) (3 / 5)) / pawellekScale (3 / 5) =
      5 / 4 * legendreK (√7 / 4) := by rw [hscale, hmod]; ring
  refine ⟨hscale, hmod, hq ▸ pawellekS_quarter_period hk₂₁ hk₁,
    hq ▸ pawellekC_quarter_period hk₂₁ hk₁,
    fun u ↦ pawellekS_sq_add_pawellekC_sq (hk₂₁.trans hk₁) u,
    fun u ↦ ⟨pawellekD₁_pos hk₂₁ hk₁ u, pawellekD₂_pos hk₂₁ hk₁ u⟩⟩

end Real
