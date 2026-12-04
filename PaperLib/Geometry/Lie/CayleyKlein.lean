/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Analysis.Matrix.Normed

/-!
# Cayley--Klein Generalized Trigonometry, Lie Algebra, and Orthogonal Groups

This module develops the unified two-parameter Cayley--Klein trigonometric calculus and
three-dimensional matrix Lie theory parametrized by `(κ₁, κ₂) : ℝ × ℝ`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Generalized $\kappa$-trigonometric functions** (`Geometry.ckCos`, `Geometry.ckSin`,
   `Geometry.ckTan`, `Geometry.ckVersin`): regime formulas for `κ > 0`, `κ = 0`, and `κ < 0`;
   parity, Pythagorean identity `ckCos κ t ^ 2 + κ * ckSin κ t ^ 2 = 1`, nonvanishing of
   `ckCos κ t` for `κ ≤ 0`, addition and double-angle laws, versine relations, continuity, and
   exact `HasDerivAt` formulas.
2. **Cayley--Klein Lie algebra $\mathfrak{so}_{\kappa_1,\kappa_2}(3)$**: metric matrix
   `Geometry.ckMetricMatrix κ₁ κ₂ := Matrix.diagonal ![1, κ₁, κ₁ * κ₂]`, quadratic form
   `Geometry.ckForm`, `I_κ`-skew predicate `Geometry.IsCKSkewMatrix`, Lie subalgebra
   `Geometry.ckLieSubalgebra`, canonical generators `Geometry.ckP1`, `Geometry.ckP2`,
   `Geometry.ckJ12`, exact bracket relations (including opposite-sign generators), and linear
   independence over `ℝ` for all `(κ₁, κ₂)`.
3. **Cayley--Klein Lie group $\mathrm{O}_{\kappa_1,\kappa_2}(3)$ and geodesic charts**:
   `Geometry.IsCKOrthogonalMatrix`, closed subgroup `Geometry.ckOrthogonalSubgroup` of
   `Matrix.GeneralLinearGroup (Fin 3) ℝ`, `ckForm` invariance, explicit closed-form matrix
   exponentials `NormedSpace.exp (t • ckP1 κ₁) = ckExpP1Matrix κ₁ t` (and `ckP2`, `ckJ12`),
   one-parameter subgroup membership, and geodesic parallel (`Geometry.ckGeodesicParallel`)
   and geodesic polar (`Geometry.ckGeodesicPolar`) charts with transition identities.
4. **Regime witnesses**: concrete specializations in elliptic `(1, 1)`, hyperbolic `(-1, 1)`,
   Euclidean `(0, 1)`, Lorentzian `(1, -1)` and `(-1, -1)`, and fractional `(4/5, -1/2)` regimes.

## Main definitions

* `Geometry.ckCos`, `Geometry.ckSin`, `Geometry.ckTan`, `Geometry.ckVersin`: generalized
  $\kappa$-trigonometric and $\kappa$-versine functions.
* `Geometry.ckMetricMatrix`, `Geometry.ckForm`, `Geometry.IsCKSkewMatrix`,
  `Geometry.ckLieSubalgebra`, `Geometry.ckP1`, `Geometry.ckP2`, `Geometry.ckJ12`:
  the metric matrix, quadratic form, Lie subalgebra $\mathfrak{so}_{\kappa_1,\kappa_2}(3)$, and
  its three canonical generators.
* `Geometry.IsCKOrthogonalMatrix`, `Geometry.ckOrthogonalSubgroup`, `Geometry.ckExpP1Matrix`,
  `Geometry.ckExpP2Matrix`, `Geometry.ckExpJ12Matrix`, `Geometry.ckExpP1`, `Geometry.ckExpP2`,
  `Geometry.ckExpJ12`, `Geometry.ckGeodesicParallel`, `Geometry.ckGeodesicPolar`:
  the orthogonal group $\mathrm{O}_{\kappa_1,\kappa_2}(3)$, explicit generator exponentials,
  and geodesic parallel and polar coordinate charts.

## Main results

* `Geometry.ckCos_sq_add_mul_ckSin_sq`, `Geometry.ckCos_add`, `Geometry.ckSin_add`,
  `Geometry.ckCos_two_mul`, `Geometry.ckSin_two_mul`, `Geometry.hasDerivAt_ckCos`,
  `Geometry.hasDerivAt_ckSin`, `Geometry.hasDerivAt_ckVersin`, `Geometry.hasDerivAt_ckTan`:
  Pythagorean, addition, double-angle, and derivative formulas for $\kappa$-trigonometry.
* `Geometry.bracket_ckJ12_ckP1`, `Geometry.bracket_ckJ12_ckP2`, `Geometry.bracket_ckP1_ckP2`,
  `Geometry.linearIndependent_ckGenerators`: exact commutation relations and linear independence
  of the canonical generators across all `(κ₁, κ₂) : ℝ × ℝ`.
* `Geometry.isClosed_ckOrthogonalSubgroup`, `Geometry.IsCKOrthogonalMatrix.ckForm_mulVec`,
  `Geometry.exp_smul_ckP1`, `Geometry.exp_smul_ckP2`, `Geometry.exp_smul_ckJ12`,
  `Geometry.ckGeodesicParallel_eq_ckGeodesicPolar_iff`,
  `Geometry.ckTan_eq_ckTan_mul_ckCos_of_geodesic_eq`: closedness, quadratic-form invariance,
  closed-form matrix exponentials, and geodesic chart transition laws.

## References

* F. J. Herranz, R. Ortega, and M. Santander, *Trigonometry of spacetimes: a new self-dual approach
  to a curvature/signature (in)dependent trigonometry*, J. Phys. A: Math. Gen. **33** (2000),
  4525--4551, doi:10.1088/0305-4470/33/24/309.
* I. M. Yaglom, *A Simple Non-Euclidean Geometry and Its Physical Basis*, Springer-Verlag,
  New York, 1979, doi:10.1007/978-1-4612-6135-3.
* B. Rosenfeld, *Geometry of Lie Groups*, Springer, Dordrecht, 1997,
  doi:10.1007/978-1-4757-5325-7.
* M. Berger, *Geometry I*, Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-540-93815-6.

## Tags

Cayley-Klein geometry, generalized trigonometry, Lie algebra, orthogonal group, matrix exponential
-/

public section

open scoped Matrix

namespace Geometry

/-! ### 1. Generalized $\kappa$-Trigonometric Functions -/

noncomputable section Trig

/-- Generalized `κ`-cosine `C_κ(t)`: `cos(√κ · t)` for `κ > 0`, `1` for `κ = 0`, and
`cosh(√(-κ) · t)` for `κ < 0`. -/
@[expose]
def ckCos (κ t : ℝ) : ℝ :=
  if 0 < κ then Real.cos (Real.sqrt κ * t)
  else if κ = 0 then 1
  else Real.cosh (Real.sqrt (-κ) * t)

/-- Definitional unfolding of `Geometry.ckCos`. -/
theorem ckCos_def (κ t : ℝ) :
    ckCos κ t =
      if 0 < κ then Real.cos (Real.sqrt κ * t)
      else if κ = 0 then 1
      else Real.cosh (Real.sqrt (-κ) * t) := rfl

/-- Generalized `κ`-sine `S_κ(t)`: `sin(√κ · t) / √κ` for `κ > 0`, `t` for `κ = 0`, and
`sinh(√(-κ) · t) / √(-κ)` for `κ < 0`. -/
@[expose]
def ckSin (κ t : ℝ) : ℝ :=
  if 0 < κ then Real.sin (Real.sqrt κ * t) / Real.sqrt κ
  else if κ = 0 then t
  else Real.sinh (Real.sqrt (-κ) * t) / Real.sqrt (-κ)

/-- Definitional unfolding of `Geometry.ckSin`. -/
theorem ckSin_def (κ t : ℝ) :
    ckSin κ t =
      if 0 < κ then Real.sin (Real.sqrt κ * t) / Real.sqrt κ
      else if κ = 0 then t
      else Real.sinh (Real.sqrt (-κ) * t) / Real.sqrt (-κ) := rfl

/-- Generalized `κ`-tangent `T_κ(t) := S_κ(t) / C_κ(t)` (well-defined whenever `ckCos κ t ≠ 0`,
which holds automatically for all `κ ≤ 0`). -/
@[expose]
def ckTan (κ t : ℝ) : ℝ := ckSin κ t / ckCos κ t

/-- Definitional unfolding of `Geometry.ckTan`. -/
theorem ckTan_def (κ t : ℝ) : ckTan κ t = ckSin κ t / ckCos κ t := rfl

/-- Generalized `κ`-versine `V_κ(t)`: `t ^ 2 / 2` for `κ = 0` and `(1 - ckCos κ t) / κ` for
`κ ≠ 0`. -/
@[expose]
def ckVersin (κ t : ℝ) : ℝ :=
  if κ = 0 then t ^ 2 / 2 else (1 - ckCos κ t) / κ

/-- Definitional unfolding of `Geometry.ckVersin`. -/
theorem ckVersin_def (κ t : ℝ) :
    ckVersin κ t = if κ = 0 then t ^ 2 / 2 else (1 - ckCos κ t) / κ := rfl

/-- Evaluation of `ckCos κ t` in the positive-curvature regime `κ > 0`. -/
@[simp, grind =] theorem ckCos_of_pos {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    ckCos κ t = Real.cos (Real.sqrt κ * t) := by simp [ckCos_def, hκ]

/-- Evaluation of `ckCos` at zero curvature `κ = 0`. -/
@[simp, grind =] theorem ckCos_zero (t : ℝ) : ckCos 0 t = 1 := by simp [ckCos_def]

/-- Evaluation of `ckCos κ t` in the negative-curvature regime `κ < 0`. -/
@[simp, grind =] theorem ckCos_of_neg {κ : ℝ} (hκ : κ < 0) (t : ℝ) :
    ckCos κ t = Real.cosh (Real.sqrt (-κ) * t) := by
  simp [ckCos_def, hκ.not_gt, hκ.ne]

/-- Initial value `ckCos κ 0 = 1` for all `κ : ℝ`. -/
@[simp, grind =] theorem ckCos_apply_zero (κ : ℝ) : ckCos κ 0 = 1 := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ <;> simp [*]

/-- Evenness of `ckCos κ` in its second argument. -/
@[simp, grind =] theorem ckCos_neg (κ t : ℝ) : ckCos κ (-t) = ckCos κ t := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ <;> simp [*]

/-- Evaluation of `ckSin κ t` in the positive-curvature regime `κ > 0`. -/
@[simp, grind =] theorem ckSin_of_pos {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    ckSin κ t = Real.sin (Real.sqrt κ * t) / Real.sqrt κ := by simp [ckSin_def, hκ]

/-- Evaluation of `ckSin` at zero curvature `κ = 0`. -/
@[simp, grind =] theorem ckSin_zero (t : ℝ) : ckSin 0 t = t := by simp [ckSin_def]

/-- Evaluation of `ckSin κ t` in the negative-curvature regime `κ < 0`. -/
@[simp, grind =] theorem ckSin_of_neg {κ : ℝ} (hκ : κ < 0) (t : ℝ) :
    ckSin κ t = Real.sinh (Real.sqrt (-κ) * t) / Real.sqrt (-κ) := by
  simp [ckSin_def, hκ.not_gt, hκ.ne]

/-- Initial value `ckSin κ 0 = 0` for all `κ : ℝ`. -/
@[simp, grind =] theorem ckSin_apply_zero (κ : ℝ) : ckSin κ 0 = 0 := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ <;> simp [*]

/-- Oddness of `ckSin κ` in its second argument. -/
@[simp, grind =] theorem ckSin_neg (κ t : ℝ) : ckSin κ (-t) = -ckSin κ t := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ <;> simp [*, neg_div]

/-- Evaluation of `ckTan κ t` in the positive-curvature regime `κ > 0`. -/
@[simp, grind =] theorem ckTan_of_pos {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    ckTan κ t = Real.tan (Real.sqrt κ * t) / Real.sqrt κ := by
  rw [ckTan_def, ckSin_of_pos hκ, ckCos_of_pos hκ, div_right_comm, Real.tan_eq_sin_div_cos]

/-- Evaluation of `ckTan` at zero curvature `κ = 0`. -/
@[simp, grind =] theorem ckTan_zero (t : ℝ) : ckTan 0 t = t := by
  rw [ckTan_def, ckSin_zero, ckCos_zero, div_one]

/-- Evaluation of `ckTan κ t` in the negative-curvature regime `κ < 0`. -/
@[simp, grind =] theorem ckTan_of_neg {κ : ℝ} (hκ : κ < 0) (t : ℝ) :
    ckTan κ t = Real.tanh (Real.sqrt (-κ) * t) / Real.sqrt (-κ) := by
  rw [ckTan_def, ckSin_of_neg hκ, ckCos_of_neg hκ, div_right_comm, Real.tanh_eq_sinh_div_cosh]

/-- Initial value `ckTan κ 0 = 0` for all `κ : ℝ`. -/
@[simp, grind =] theorem ckTan_apply_zero (κ : ℝ) : ckTan κ 0 = 0 := by
  rw [ckTan_def, ckSin_apply_zero, zero_div]

/-- Oddness of `ckTan κ` in its second argument. -/
@[simp, grind =] theorem ckTan_neg (κ t : ℝ) : ckTan κ (-t) = -ckTan κ t := by
  rw [ckTan_def, ckTan_def, ckSin_neg, ckCos_neg, neg_div]

/-- Evaluation of `ckVersin` at zero curvature `κ = 0`. -/
@[simp, grind =] theorem ckVersin_zero (t : ℝ) : ckVersin 0 t = t ^ 2 / 2 := by
  simp [ckVersin_def]

/-- Evaluation of `ckVersin κ t` in the positive-curvature regime `κ > 0`. -/
@[simp, grind =] theorem ckVersin_of_pos {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    ckVersin κ t = (1 - Real.cos (Real.sqrt κ * t)) / κ := by
  simp [ckVersin_def, hκ.ne', hκ]

/-- Evaluation of `ckVersin κ t` in the negative-curvature regime `κ < 0`. -/
@[simp, grind =] theorem ckVersin_of_neg {κ : ℝ} (hκ : κ < 0) (t : ℝ) :
    ckVersin κ t = (1 - Real.cosh (Real.sqrt (-κ) * t)) / κ := by
  simp [ckVersin_def, hκ.ne, hκ]

/-- Unfolding of `Geometry.ckVersin` for any nonzero curvature `κ ≠ 0`. -/
theorem ckVersin_of_ne_zero {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    ckVersin κ t = (1 - ckCos κ t) / κ := by
  simp [ckVersin_def, hκ]

/-- Initial value `ckVersin κ 0 = 0` for all `κ : ℝ`. -/
@[simp, grind =] theorem ckVersin_apply_zero (κ : ℝ) : ckVersin κ 0 = 0 := by
  by_cases hκ : κ = 0
  · subst hκ; simp
  · rw [ckVersin_of_ne_zero hκ, ckCos_apply_zero, sub_self, zero_div]

/-- Evenness of `ckVersin κ` in its second argument. -/
@[simp, grind =] theorem ckVersin_neg (κ t : ℝ) : ckVersin κ (-t) = ckVersin κ t := by
  by_cases hκ : κ = 0
  · subst hκ; simp
  · rw [ckVersin_of_ne_zero hκ, ckVersin_of_ne_zero hκ, ckCos_neg]

/-- For nonpositive curvature `κ ≤ 0`, `ckCos κ t` is strictly positive everywhere on `ℝ`. -/
theorem ckCos_pos_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) (t : ℝ) : 0 < ckCos κ t := by
  rcases hκ.eq_or_lt with rfl | hneg
  · simp
  · rw [ckCos_of_neg hneg]; exact Real.cosh_pos _

/-- For nonpositive curvature `κ ≤ 0`, `ckCos κ t ≠ 0` everywhere, so `ckTan κ` has no poles. -/
theorem ckCos_ne_zero_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) (t : ℝ) : ckCos κ t ≠ 0 :=
  (ckCos_pos_of_nonpos hκ t).ne'

/-- Generalized `κ`-Pythagorean identity: `ckCos κ t ^ 2 + κ * ckSin κ t ^ 2 = 1`. -/
theorem ckCos_sq_add_mul_ckSin_sq (κ t : ℝ) : ckCos κ t ^ 2 + κ * ckSin κ t ^ 2 = 1 := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · rw [ckCos_of_neg hκ, ckSin_of_neg hκ, div_pow, Real.sq_sqrt (neg_pos.mpr hκ).le]
    have hneg : κ ≠ 0 := hκ.ne
    calc
      Real.cosh (Real.sqrt (-κ) * t) ^ 2 + κ * (Real.sinh (Real.sqrt (-κ) * t) ^ 2 / (-κ))
          = Real.cosh (Real.sqrt (-κ) * t) ^ 2 - Real.sinh (Real.sqrt (-κ) * t) ^ 2 := by
            field_simp [hneg]; ring
      _ = 1 := Real.cosh_sq_sub_sinh_sq _
  · simp
  · rw [ckCos_of_pos hκ, ckSin_of_pos hκ, div_pow, Real.sq_sqrt hκ.le]
    have hpos : κ ≠ 0 := hκ.ne'
    calc
      Real.cos (Real.sqrt κ * t) ^ 2 + κ * (Real.sin (Real.sqrt κ * t) ^ 2 / κ)
          = Real.cos (Real.sqrt κ * t) ^ 2 + Real.sin (Real.sqrt κ * t) ^ 2 := by
            field_simp [hpos]
      _ = 1 := Real.cos_sq_add_sin_sq _

/-- Generalized `κ`-versine identity `1 - ckCos κ t = κ * ckVersin κ t` for all `κ, t : ℝ`. -/
theorem one_sub_ckCos_eq_mul_ckVersin (κ t : ℝ) : 1 - ckCos κ t = κ * ckVersin κ t := by
  by_cases hκ : κ = 0
  · subst hκ; simp
  · rw [ckVersin_of_ne_zero hκ, mul_div_cancel₀ _ hκ]

/-- Addition law for `ckCos`. -/
theorem ckCos_add (κ s t : ℝ) :
    ckCos κ (s + t) = ckCos κ s * ckCos κ t - κ * ckSin κ s * ckSin κ t := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · rw [ckCos_of_neg hκ, ckCos_of_neg hκ, ckCos_of_neg hκ, ckSin_of_neg hκ, ckSin_of_neg hκ,
      mul_add, Real.cosh_add]
    have hsq : Real.sqrt (-κ) ^ 2 = -κ := Real.sq_sqrt (neg_pos.mpr hκ).le
    have hne : Real.sqrt (-κ) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hκ)).ne'
    field_simp [hne]
    rw [hsq]
    ring
  · simp
  · rw [ckCos_of_pos hκ, ckCos_of_pos hκ, ckCos_of_pos hκ, ckSin_of_pos hκ, ckSin_of_pos hκ,
      mul_add, Real.cos_add]
    have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
    have hne : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
    field_simp [hne]
    rw [hsq]
    ring

/-- Addition law for `ckSin`. -/
theorem ckSin_add (κ s t : ℝ) :
    ckSin κ (s + t) = ckSin κ s * ckCos κ t + ckCos κ s * ckSin κ t := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · rw [ckSin_of_neg hκ, ckSin_of_neg hκ, ckSin_of_neg hκ, ckCos_of_neg hκ, ckCos_of_neg hκ,
      mul_add, Real.sinh_add, add_div]
    ring
  · simp
  · rw [ckSin_of_pos hκ, ckSin_of_pos hκ, ckSin_of_pos hκ, ckCos_of_pos hκ, ckCos_of_pos hκ,
      mul_add, Real.sin_add, add_div]
    ring

/-- Subtraction law for `ckCos`. -/
theorem ckCos_sub (κ s t : ℝ) :
    ckCos κ (s - t) = ckCos κ s * ckCos κ t + κ * ckSin κ s * ckSin κ t := by
  rw [sub_eq_add_neg, ckCos_add, ckCos_neg, ckSin_neg]; ring

/-- Subtraction law for `ckSin`. -/
theorem ckSin_sub (κ s t : ℝ) :
    ckSin κ (s - t) = ckSin κ s * ckCos κ t - ckCos κ s * ckSin κ t := by
  rw [sub_eq_add_neg, ckSin_add, ckCos_neg, ckSin_neg]; ring

/-- Double-angle formula for `ckCos`. -/
theorem ckCos_two_mul (κ t : ℝ) :
    ckCos κ (2 * t) = ckCos κ t ^ 2 - κ * ckSin κ t ^ 2 := by
  rw [two_mul, ckCos_add]; ring

/-- Double-angle formula for `ckSin`. -/
theorem ckSin_two_mul (κ t : ℝ) :
    ckSin κ (2 * t) = 2 * ckSin κ t * ckCos κ t := by
  rw [two_mul, ckSin_add]; ring

/-- Half-angle versine identity `ckVersin κ (2 * t) = 2 * ckSin κ t ^ 2`. -/
theorem ckVersin_two_mul (κ t : ℝ) : ckVersin κ (2 * t) = 2 * ckSin κ t ^ 2 := by
  by_cases hκ : κ = 0
  · subst hκ
    rw [ckVersin_zero, ckSin_zero]
    ring
  · rw [ckVersin_of_ne_zero hκ, ckCos_two_mul]
    have hpy := ckCos_sq_add_mul_ckSin_sq κ t
    have hnum : 1 - (ckCos κ t ^ 2 - κ * ckSin κ t ^ 2) = κ * (2 * ckSin κ t ^ 2) := by
      linear_combination -hpy
    rw [hnum, mul_div_cancel_left₀ _ hκ]

/-- Exact derivative of `ckCos κ` at `t`: `HasDerivAt (ckCos κ) (-κ * ckSin κ t) t`. -/
theorem hasDerivAt_ckCos (κ t : ℝ) : HasDerivAt (ckCos κ) (-κ * ckSin κ t) t := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · have heq : ckCos κ = fun u ↦ Real.cosh (Real.sqrt (-κ) * u) := funext (ckCos_of_neg hκ)
    rw [heq, ckSin_of_neg hκ]
    have hd : HasDerivAt (fun u ↦ Real.sqrt (-κ) * u) (Real.sqrt (-κ)) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt (-κ))
    have hsq : Real.sqrt (-κ) ^ 2 = -κ := Real.sq_sqrt (neg_pos.mpr hκ).le
    have hne : Real.sqrt (-κ) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hκ)).ne'
    convert hd.cosh using 1
    field_simp [hne]
    rw [hsq]
    ring
  · have heq : ckCos 0 = fun _ ↦ (1 : ℝ) := funext ckCos_zero
    rw [heq]; simpa using hasDerivAt_const t (1 : ℝ)
  · have heq : ckCos κ = fun u ↦ Real.cos (Real.sqrt κ * u) := funext (ckCos_of_pos hκ)
    rw [heq, ckSin_of_pos hκ]
    have hd : HasDerivAt (fun u ↦ Real.sqrt κ * u) (Real.sqrt κ) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt κ)
    have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
    have hne : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
    convert hd.cos using 1
    field_simp [hne]
    rw [hsq]

/-- Exact derivative of `ckSin κ` at `t`: `HasDerivAt (ckSin κ) (ckCos κ t) t`. -/
theorem hasDerivAt_ckSin (κ t : ℝ) : HasDerivAt (ckSin κ) (ckCos κ t) t := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · have heq : ckSin κ = fun u ↦ Real.sinh (Real.sqrt (-κ) * u) / Real.sqrt (-κ) :=
      funext (ckSin_of_neg hκ)
    rw [heq, ckCos_of_neg hκ]
    have hd : HasDerivAt (fun u ↦ Real.sqrt (-κ) * u) (Real.sqrt (-κ)) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt (-κ))
    have hdc := hd.sinh.div_const (Real.sqrt (-κ))
    convert hdc using 1
    have hne : Real.sqrt (-κ) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hκ)).ne'
    rw [mul_div_cancel_right₀ _ hne]
  · have heq : ckSin 0 = id := funext ckSin_zero
    rw [heq, ckCos_zero]; exact hasDerivAt_id t
  · have heq : ckSin κ = fun u ↦ Real.sin (Real.sqrt κ * u) / Real.sqrt κ :=
      funext (ckSin_of_pos hκ)
    rw [heq, ckCos_of_pos hκ]
    have hd : HasDerivAt (fun u ↦ Real.sqrt κ * u) (Real.sqrt κ) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt κ)
    have hdc := hd.sin.div_const (Real.sqrt κ)
    convert hdc using 1
    have hne : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
    rw [mul_div_cancel_right₀ _ hne]

/-- Exact derivative of `ckVersin κ` at `t`: `HasDerivAt (ckVersin κ) (ckSin κ t) t`. -/
theorem hasDerivAt_ckVersin (κ t : ℝ) : HasDerivAt (ckVersin κ) (ckSin κ t) t := by
  by_cases hκ : κ = 0
  · subst hκ
    have heq : ckVersin 0 = fun u ↦ u ^ 2 / 2 := funext ckVersin_zero
    rw [heq, ckSin_zero]
    convert ((hasDerivAt_pow 2 t).div_const 2) using 1
    ring
  · have heq : ckVersin κ = fun u ↦ (1 - ckCos κ u) / κ := funext (ckVersin_of_ne_zero hκ)
    rw [heq]
    have hdc := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_ckCos κ t)).div_const κ
    convert hdc using 1
    field_simp [hκ]; ring

/-- Exact derivative of `ckTan κ` at `t` whenever `ckCos κ t ≠ 0`. -/
theorem hasDerivAt_ckTan (κ t : ℝ) (ht : ckCos κ t ≠ 0) :
    HasDerivAt (ckTan κ) (1 / ckCos κ t ^ 2) t := by
  have heq : ckTan κ = fun u ↦ ckSin κ u / ckCos κ u := funext (ckTan_def κ)
  rw [heq]
  have hd := (hasDerivAt_ckSin κ t).div (hasDerivAt_ckCos κ t) ht
  convert hd using 1
  have hpy := ckCos_sq_add_mul_ckSin_sq κ t
  linear_combination (norm := ring) -hpy / ckCos κ t ^ 2

/-- Continuity of `ckCos κ : ℝ → ℝ`. -/
@[continuity, fun_prop]
theorem continuous_ckCos (κ : ℝ) : Continuous (ckCos κ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_ckCos κ t).continuousAt

/-- Continuity of `ckSin κ : ℝ → ℝ`. -/
@[continuity, fun_prop]
theorem continuous_ckSin (κ : ℝ) : Continuous (ckSin κ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_ckSin κ t).continuousAt

/-- Continuity of `ckVersin κ : ℝ → ℝ`. -/
@[continuity, fun_prop]
theorem continuous_ckVersin (κ : ℝ) : Continuous (ckVersin κ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_ckVersin κ t).continuousAt

end Trig

/-! ### 2. Cayley--Klein Lie Algebra $\mathfrak{so}_{\kappa_1,\kappa_2}(3)$ -/

section LieAlgebra

/-- The two-parameter Cayley--Klein metric matrix `diag(1, κ₁, κ₁ * κ₂)`. -/
@[expose]
def ckMetricMatrix (κ₁ κ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, κ₁, κ₁ * κ₂]

/-- Definitional unfolding of `Geometry.ckMetricMatrix`. -/
theorem ckMetricMatrix_def (κ₁ κ₂ : ℝ) :
    ckMetricMatrix κ₁ κ₂ = Matrix.diagonal ![1, κ₁, κ₁ * κ₂] := rfl

/-- The Cayley--Klein metric matrix is symmetric. -/
@[simp, grind =] theorem ckMetricMatrix_transpose (κ₁ κ₂ : ℝ) :
    (ckMetricMatrix κ₁ κ₂)ᵀ = ckMetricMatrix κ₁ κ₂ := by
  rw [ckMetricMatrix_def, Matrix.diagonal_transpose]

/-- The `(0, 0)` diagonal entry of `ckMetricMatrix κ₁ κ₂` is `1`. -/
@[simp, grind =] theorem ckMetricMatrix_apply_zero_zero (κ₁ κ₂ : ℝ) :
    ckMetricMatrix κ₁ κ₂ 0 0 = 1 := rfl

/-- The `(1, 1)` diagonal entry of `ckMetricMatrix κ₁ κ₂` is `κ₁`. -/
@[simp, grind =] theorem ckMetricMatrix_apply_one_one (κ₁ κ₂ : ℝ) :
    ckMetricMatrix κ₁ κ₂ 1 1 = κ₁ := rfl

/-- The `(2, 2)` diagonal entry of `ckMetricMatrix κ₁ κ₂` is `κ₁ * κ₂`. -/
@[simp, grind =] theorem ckMetricMatrix_apply_two_two (κ₁ κ₂ : ℝ) :
    ckMetricMatrix κ₁ κ₂ 2 2 = κ₁ * κ₂ := rfl

/-- The Cayley--Klein quadratic form `x 0 ^ 2 + κ₁ * x 1 ^ 2 + κ₁ * κ₂ * x 2 ^ 2` on `Fin 3 → ℝ`. -/
@[expose]
def ckForm (κ₁ κ₂ : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ 2 + κ₁ * x 1 ^ 2 + κ₁ * κ₂ * x 2 ^ 2

/-- Definitional unfolding of `Geometry.ckForm`. -/
theorem ckForm_def (κ₁ κ₂ : ℝ) (x : Fin 3 → ℝ) :
    ckForm κ₁ κ₂ x = x 0 ^ 2 + κ₁ * x 1 ^ 2 + κ₁ * κ₂ * x 2 ^ 2 := rfl

/-- Matrix-bilinear expression for `ckForm`: `ckForm κ₁ κ₂ x = x ⬝ᵥ (ckMetricMatrix κ₁ κ₂ *ᵥ x)`. -/
@[simp, grind =] theorem ckForm_eq_dotProduct (κ₁ κ₂ : ℝ) (x : Fin 3 → ℝ) :
    ckForm κ₁ κ₂ x = dotProduct x (ckMetricMatrix κ₁ κ₂ *ᵥ x) := by
  rw [ckForm_def, ckMetricMatrix_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- A `3 × 3` real matrix `M` is `I_{κ₁,κ₂}`-skew if `Mᵀ * I_{κ₁,κ₂} + I_{κ₁,κ₂} * M = 0`. -/
@[expose]
def IsCKSkewMatrix (κ₁ κ₂ : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Mᵀ * ckMetricMatrix κ₁ κ₂ + ckMetricMatrix κ₁ κ₂ * M = 0

/-- Definitional unfolding of `Geometry.IsCKSkewMatrix`. -/
theorem isCKSkewMatrix_def (κ₁ κ₂ : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsCKSkewMatrix κ₁ κ₂ M = (Mᵀ * ckMetricMatrix κ₁ κ₂ + ckMetricMatrix κ₁ κ₂ * M = 0) := rfl

/-- Characterization of `Geometry.IsCKSkewMatrix`. -/
@[simp, grind =] theorem isCKSkewMatrix_iff {κ₁ κ₂ : ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ} :
    IsCKSkewMatrix κ₁ κ₂ M ↔ Mᵀ * ckMetricMatrix κ₁ κ₂ + ckMetricMatrix κ₁ κ₂ * M = 0 :=
  Iff.rfl

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Cayley--Klein Lie algebra `so_{κ₁,κ₂}(3)` as a Lie subalgebra of
`Matrix (Fin 3) (Fin 3) ℝ`. -/
@[expose]
def ckLieSubalgebra (κ₁ κ₂ : ℝ) : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := { M | IsCKSkewMatrix κ₁ κ₂ M }
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, isCKSkewMatrix_iff] at hA hB ⊢
    rw [Matrix.transpose_add, add_mul, mul_add]
    calc
      Aᵀ * ckMetricMatrix κ₁ κ₂ + Bᵀ * ckMetricMatrix κ₁ κ₂ +
          (ckMetricMatrix κ₁ κ₂ * A + ckMetricMatrix κ₁ κ₂ * B)
          = (Aᵀ * ckMetricMatrix κ₁ κ₂ + ckMetricMatrix κ₁ κ₂ * A) +
              (Bᵀ * ckMetricMatrix κ₁ κ₂ + ckMetricMatrix κ₁ κ₂ * B) := by abel
      _ = 0 := by rw [hA, hB, add_zero]
  smul_mem' c {A} hA := by
    simp only [Set.mem_ofPred_eq, isCKSkewMatrix_iff] at hA ⊢
    rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hA, smul_zero]
  lie_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, isCKSkewMatrix_iff] at hA hB ⊢
    change (A * B - B * A)ᵀ * ckMetricMatrix κ₁ κ₂ + ckMetricMatrix κ₁ κ₂ * (A * B - B * A) = 0
    have hA' : Aᵀ * ckMetricMatrix κ₁ κ₂ = -(ckMetricMatrix κ₁ κ₂ * A) :=
      eq_neg_of_add_eq_zero_left hA
    have hB' : Bᵀ * ckMetricMatrix κ₁ κ₂ = -(ckMetricMatrix κ₁ κ₂ * B) :=
      eq_neg_of_add_eq_zero_left hB
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, sub_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, hA', hB', mul_neg, mul_neg,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB', hA']
    noncomm_ring

/-- Definitional unfolding of `Geometry.ckLieSubalgebra`. -/
theorem ckLieSubalgebra_def (κ₁ κ₂ : ℝ) :
    (ckLieSubalgebra κ₁ κ₂ : Set (Matrix (Fin 3) (Fin 3) ℝ)) = { M | IsCKSkewMatrix κ₁ κ₂ M } := rfl

/-- Membership characterization for `Geometry.ckLieSubalgebra`. -/
@[simp, grind =] theorem mem_ckLieSubalgebra_iff {κ₁ κ₂ : ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ} :
    M ∈ ckLieSubalgebra κ₁ κ₂ ↔ IsCKSkewMatrix κ₁ κ₂ M := Iff.rfl

/-- Canonical translation generator `P₁(κ₁)` of `so_{κ₁,κ₂}(3)`. -/
@[expose]
def ckP1 (κ₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => -κ₁
    | 1, 0 => 1
    | _, _ => 0

/-- Definitional unfolding of `Geometry.ckP1`. -/
theorem ckP1_def (κ₁ : ℝ) :
    ckP1 κ₁ = Matrix.of (fun i j ↦ match i, j with | 0, 1 => -κ₁ | 1, 0 => 1 | _, _ => 0) := rfl

/-- Entrywise evaluation of `Geometry.ckP1`. -/
@[simp, grind =] theorem ckP1_apply (κ₁ : ℝ) (i j : Fin 3) :
    ckP1 κ₁ i j = (match i, j with | 0, 1 => -κ₁ | 1, 0 => 1 | _, _ => 0) := rfl

/-- Canonical translation generator `P₂(κ₁, κ₂)` of `so_{κ₁,κ₂}(3)`. -/
@[expose]
def ckP2 (κ₁ κ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => -κ₁ * κ₂
    | 2, 0 => 1
    | _, _ => 0

/-- Definitional unfolding of `Geometry.ckP2`. -/
theorem ckP2_def (κ₁ κ₂ : ℝ) :
    ckP2 κ₁ κ₂ =
      Matrix.of (fun i j ↦ match i, j with | 0, 2 => -κ₁ * κ₂ | 2, 0 => 1 | _, _ => 0) := rfl

/-- Entrywise evaluation of `Geometry.ckP2`. -/
@[simp, grind =] theorem ckP2_apply (κ₁ κ₂ : ℝ) (i j : Fin 3) :
    ckP2 κ₁ κ₂ i j = (match i, j with | 0, 2 => -κ₁ * κ₂ | 2, 0 => 1 | _, _ => 0) := rfl

/-- Canonical rotation generator `J₁₂(κ₂)` of `so_{κ₁,κ₂}(3)`. -/
@[expose]
def ckJ12 (κ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 1, 2 => -κ₂
    | 2, 1 => 1
    | _, _ => 0

/-- Definitional unfolding of `Geometry.ckJ12`. -/
theorem ckJ12_def (κ₂ : ℝ) :
    ckJ12 κ₂ = Matrix.of (fun i j ↦ match i, j with | 1, 2 => -κ₂ | 2, 1 => 1 | _, _ => 0) := rfl

/-- Entrywise evaluation of `Geometry.ckJ12`. -/
@[simp, grind =] theorem ckJ12_apply (κ₂ : ℝ) (i j : Fin 3) :
    ckJ12 κ₂ i j = (match i, j with | 1, 2 => -κ₂ | 2, 1 => 1 | _, _ => 0) := rfl

/-- `ckP1 κ₁` belongs to `ckLieSubalgebra κ₁ κ₂` (is `I_{κ₁,κ₂}`-skew). -/
theorem isCKSkewMatrix_ckP1 (κ₁ κ₂ : ℝ) :
    IsCKSkewMatrix κ₁ κ₂ (ckP1 κ₁) := by
  rw [isCKSkewMatrix_iff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ckMetricMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- `ckP2 κ₁ κ₂` belongs to `ckLieSubalgebra κ₁ κ₂` (is `I_{κ₁,κ₂}`-skew). -/
theorem isCKSkewMatrix_ckP2 (κ₁ κ₂ : ℝ) :
    IsCKSkewMatrix κ₁ κ₂ (ckP2 κ₁ κ₂) := by
  rw [isCKSkewMatrix_iff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ckMetricMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- `ckJ12 κ₂` belongs to `ckLieSubalgebra κ₁ κ₂` (is `I_{κ₁,κ₂}`-skew). -/
theorem isCKSkewMatrix_ckJ12 (κ₁ κ₂ : ℝ) :
    IsCKSkewMatrix κ₁ κ₂ (ckJ12 κ₂) := by
  rw [isCKSkewMatrix_iff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ckMetricMatrix_def, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]

/-- Commutator `[J₁₂(κ₂), P₁(κ₁)] = P₂(κ₁, κ₂)`. -/
@[simp, grind =] theorem bracket_ckJ12_ckP1 (κ₁ κ₂ : ℝ) :
    ⁅ckJ12 κ₂, ckP1 κ₁⁆ = ckP2 κ₁ κ₂ := by
  change ckJ12 κ₂ * ckP1 κ₁ - ckP1 κ₁ * ckJ12 κ₂ = ckP2 κ₁ κ₂
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Commutator `[J₁₂(κ₂), P₂(κ₁, κ₂)] = -κ₂ • P₁(κ₁)`. -/
@[simp, grind =] theorem bracket_ckJ12_ckP2 (κ₁ κ₂ : ℝ) :
    ⁅ckJ12 κ₂, ckP2 κ₁ κ₂⁆ = (-κ₂) • ckP1 κ₁ := by
  change ckJ12 κ₂ * ckP2 κ₁ κ₂ - ckP2 κ₁ κ₂ * ckJ12 κ₂ = (-κ₂) • ckP1 κ₁
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, mul_comm]

/-- Commutator `[P₁(κ₁), P₂(κ₁, κ₂)] = κ₁ • J₁₂(κ₂)`. -/
@[simp, grind =] theorem bracket_ckP1_ckP2 (κ₁ κ₂ : ℝ) :
    ⁅ckP1 κ₁, ckP2 κ₁ κ₂⁆ = κ₁ • ckJ12 κ₂ := by
  change ckP1 κ₁ * ckP2 κ₁ κ₂ - ckP2 κ₁ κ₂ * ckP1 κ₁ = κ₁ • ckJ12 κ₂
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Opposite-sign commutator `[-J₁₂(κ₂), -P₁(κ₁)] = -(-P₂(κ₁, κ₂))`. -/
theorem bracket_neg_ckJ12_neg_ckP1 (κ₁ κ₂ : ℝ) :
    ⁅-ckJ12 κ₂, -ckP1 κ₁⁆ = -(-ckP2 κ₁ κ₂) := by
  rw [neg_lie, lie_neg, neg_neg, bracket_ckJ12_ckP1, neg_neg]

/-- Opposite-sign commutator `[-J₁₂(κ₂), -P₂(κ₁, κ₂)] = κ₂ • (-P₁(κ₁))`. -/
theorem bracket_neg_ckJ12_neg_ckP2 (κ₁ κ₂ : ℝ) :
    ⁅-ckJ12 κ₂, -ckP2 κ₁ κ₂⁆ = κ₂ • (-ckP1 κ₁) := by
  rw [neg_lie, lie_neg, neg_neg, bracket_ckJ12_ckP2, neg_smul, smul_neg]

/-- Opposite-sign commutator `[-P₁(κ₁), -P₂(κ₁, κ₂)] = -κ₁ • (-J₁₂(κ₂))`. -/
theorem bracket_neg_ckP1_neg_ckP2 (κ₁ κ₂ : ℝ) :
    ⁅-ckP1 κ₁, -ckP2 κ₁ κ₂⁆ = -κ₁ • (-ckJ12 κ₂) := by
  rw [neg_lie, lie_neg, neg_neg, bracket_ckP1_ckP2, neg_smul, smul_neg, neg_neg]

/-- The three canonical generators `{ckP1 κ₁, ckP2 κ₁ κ₂, ckJ12 κ₂}` are linearly independent over
`ℝ` for all `(κ₁, κ₂) : ℝ × ℝ`. -/
theorem linearIndependent_ckGenerators (κ₁ κ₂ : ℝ) :
    LinearIndependent ℝ ![ckP1 κ₁, ckP2 κ₁ κ₂, ckJ12 κ₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h10 := congrFun (congrFun hg 1) 0
  have h20 := congrFun (congrFun hg 2) 0
  have h21 := congrFun (congrFun hg 2) 1
  simp only [Fin.sum_univ_three, Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ckP1_apply, ckP2_apply, ckJ12_apply, smul_eq_mul, mul_one, mul_zero, add_zero,
    zero_add] at h10 h20 h21
  fin_cases i <;> assumption

/-- Linear independence of the canonical generators inside `ckLieSubalgebra κ₁ κ₂`. -/
theorem linearIndependent_ckLieSubalgebra_generators (κ₁ κ₂ : ℝ) :
    LinearIndependent ℝ
      ![(⟨ckP1 κ₁, isCKSkewMatrix_ckP1 κ₁ κ₂⟩ : ckLieSubalgebra κ₁ κ₂),
        ⟨ckP2 κ₁ κ₂, isCKSkewMatrix_ckP2 κ₁ κ₂⟩,
        ⟨ckJ12 κ₂, isCKSkewMatrix_ckJ12 κ₁ κ₂⟩] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hval : ∑ j : Fin 3, g j • ![ckP1 κ₁, ckP2 κ₁ κ₂, ckJ12 κ₂] j = 0 := by
    simpa [Fin.sum_univ_three] using congrArg Subtype.val hg
  exact (Fintype.linearIndependent_iff.mp (linearIndependent_ckGenerators κ₁ κ₂)) g hval i

end LieAlgebra

/-! ### 3. Cayley--Klein Orthogonal Group, Exponentials, and Geodesic Charts -/

section LieGroup

/-- A `3 × 3` real matrix `g` is `I_{κ₁,κ₂}`-orthogonal if `gᵀ * I_{κ₁,κ₂} * g = I_{κ₁,κ₂}`. -/
@[expose]
def IsCKOrthogonalMatrix (κ₁ κ₂ : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  gᵀ * ckMetricMatrix κ₁ κ₂ * g = ckMetricMatrix κ₁ κ₂

/-- Definitional unfolding of `Geometry.IsCKOrthogonalMatrix`. -/
theorem isCKOrthogonalMatrix_def (κ₁ κ₂ : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    IsCKOrthogonalMatrix κ₁ κ₂ g = (gᵀ * ckMetricMatrix κ₁ κ₂ * g = ckMetricMatrix κ₁ κ₂) := rfl

/-- Characterization of `Geometry.IsCKOrthogonalMatrix`. -/
@[simp, grind =] theorem isCKOrthogonalMatrix_iff {κ₁ κ₂ : ℝ} {g : Matrix (Fin 3) (Fin 3) ℝ} :
    IsCKOrthogonalMatrix κ₁ κ₂ g ↔ gᵀ * ckMetricMatrix κ₁ κ₂ * g = ckMetricMatrix κ₁ κ₂ := Iff.rfl

/-- Every `I_{κ₁,κ₂}`-orthogonal matrix preserves the Cayley--Klein quadratic form `ckForm`. -/
theorem IsCKOrthogonalMatrix.ckForm_mulVec {κ₁ κ₂ : ℝ} {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsCKOrthogonalMatrix κ₁ κ₂ g) (v : Fin 3 → ℝ) :
    ckForm κ₁ κ₂ (g *ᵥ v) = ckForm κ₁ κ₂ v := by
  rw [ckForm_eq_dotProduct, ckForm_eq_dotProduct, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    isCKOrthogonalMatrix_iff.mp hg]

/-- The Cayley--Klein orthogonal subgroup of `Matrix.GeneralLinearGroup (Fin 3) ℝ`. -/
@[expose]
def ckOrthogonalSubgroup (κ₁ κ₂ : ℝ) : Subgroup (Matrix.GeneralLinearGroup (Fin 3) ℝ) where
  carrier := { g | IsCKOrthogonalMatrix κ₁ κ₂ (g : Matrix (Fin 3) (Fin 3) ℝ) }
  one_mem' := by simp [isCKOrthogonalMatrix_iff]
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, isCKOrthogonalMatrix_iff, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.transpose_mul] at ha hb ⊢
    calc
      (b : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (a : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
          ckMetricMatrix κ₁ κ₂ * ((a : Matrix (Fin 3) (Fin 3) ℝ) * b)
          = (b : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
              ((a : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * ckMetricMatrix κ₁ κ₂ * a) * b := by
            simp only [Matrix.mul_assoc]
      _ = (b : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * ckMetricMatrix κ₁ κ₂ * b := by rw [ha]
      _ = ckMetricMatrix κ₁ κ₂ := hb
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq, isCKOrthogonalMatrix_iff] at hg ⊢
    have hmul : (g : Matrix (Fin 3) (Fin 3) ℝ) * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) = 1 :=
      g.val_inv
    have hmulT : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
        (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
    calc
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
          ckMetricMatrix κ₁ κ₂ *
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
          = ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
              ((g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * ckMetricMatrix κ₁ κ₂ * g) *
              (g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) := by rw [hg]
      _ = (((g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
              (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) * ckMetricMatrix κ₁ κ₂ *
              ((g : Matrix (Fin 3) (Fin 3) ℝ) *
                (g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ)) := by
            simp only [Matrix.mul_assoc]
      _ = ckMetricMatrix κ₁ κ₂ := by rw [hmulT, hmul, Matrix.one_mul, Matrix.mul_one]

/-- Definitional unfolding of `Geometry.ckOrthogonalSubgroup`. -/
theorem ckOrthogonalSubgroup_def (κ₁ κ₂ : ℝ) :
    (ckOrthogonalSubgroup κ₁ κ₂ : Set (Matrix.GeneralLinearGroup (Fin 3) ℝ)) =
      { g : Matrix.GeneralLinearGroup (Fin 3) ℝ |
        IsCKOrthogonalMatrix κ₁ κ₂ (g : Matrix (Fin 3) (Fin 3) ℝ) } := rfl

/-- Membership characterization for `Geometry.ckOrthogonalSubgroup`. -/
@[simp, grind =] theorem mem_ckOrthogonalSubgroup_iff {κ₁ κ₂ : ℝ}
    {g : Matrix.GeneralLinearGroup (Fin 3) ℝ} :
    g ∈ ckOrthogonalSubgroup κ₁ κ₂ ↔
      IsCKOrthogonalMatrix κ₁ κ₂ (g : Matrix (Fin 3) (Fin 3) ℝ) := Iff.rfl

/-- `ckOrthogonalSubgroup κ₁ κ₂` is a closed subgroup of `Matrix.GeneralLinearGroup (Fin 3) ℝ`. -/
theorem isClosed_ckOrthogonalSubgroup (κ₁ κ₂ : ℝ) :
    IsClosed (ckOrthogonalSubgroup κ₁ κ₂ : Set (Matrix.GeneralLinearGroup (Fin 3) ℝ)) := by
  have hcont : Continuous fun g : Matrix.GeneralLinearGroup (Fin 3) ℝ ↦
      (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * ckMetricMatrix κ₁ κ₂ * g :=
    (Units.continuous_val.matrix_transpose.matrix_mul continuous_const).matrix_mul
      Units.continuous_val
  exact (isClosed_singleton (x := ckMetricMatrix κ₁ κ₂)).preimage hcont

/-- Explicit matrix exponential `exp (t • ckP1 κ₁)`. -/
@[expose]
noncomputable def ckExpP1Matrix (κ₁ t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => ckCos κ₁ t
    | 0, 1 => -κ₁ * ckSin κ₁ t
    | 1, 0 => ckSin κ₁ t
    | 1, 1 => ckCos κ₁ t
    | 2, 2 => 1
    | _, _ => 0

/-- Definitional unfolding of `Geometry.ckExpP1Matrix`. -/
theorem ckExpP1Matrix_def (κ₁ t : ℝ) :
    ckExpP1Matrix κ₁ t = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => ckCos κ₁ t
      | 0, 1 => -κ₁ * ckSin κ₁ t
      | 1, 0 => ckSin κ₁ t
      | 1, 1 => ckCos κ₁ t
      | 2, 2 => 1
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `Geometry.ckExpP1Matrix`. -/
@[simp, grind =] theorem ckExpP1Matrix_apply (κ₁ t : ℝ) (i j : Fin 3) :
    ckExpP1Matrix κ₁ t i j =
      (match i, j with
      | 0, 0 => ckCos κ₁ t
      | 0, 1 => -κ₁ * ckSin κ₁ t
      | 1, 0 => ckSin κ₁ t
      | 1, 1 => ckCos κ₁ t
      | 2, 2 => 1
      | _, _ => 0) := rfl

/-- Explicit matrix exponential `exp (t • ckP2 κ₁ κ₂)`. -/
@[expose]
noncomputable def ckExpP2Matrix (κ₁ κ₂ t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => ckCos (κ₁ * κ₂) t
    | 0, 2 => -(κ₁ * κ₂) * ckSin (κ₁ * κ₂) t
    | 1, 1 => 1
    | 2, 0 => ckSin (κ₁ * κ₂) t
    | 2, 2 => ckCos (κ₁ * κ₂) t
    | _, _ => 0

/-- Definitional unfolding of `Geometry.ckExpP2Matrix`. -/
theorem ckExpP2Matrix_def (κ₁ κ₂ t : ℝ) :
    ckExpP2Matrix κ₁ κ₂ t = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => ckCos (κ₁ * κ₂) t
      | 0, 2 => -(κ₁ * κ₂) * ckSin (κ₁ * κ₂) t
      | 1, 1 => 1
      | 2, 0 => ckSin (κ₁ * κ₂) t
      | 2, 2 => ckCos (κ₁ * κ₂) t
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `Geometry.ckExpP2Matrix`. -/
@[simp, grind =] theorem ckExpP2Matrix_apply (κ₁ κ₂ t : ℝ) (i j : Fin 3) :
    ckExpP2Matrix κ₁ κ₂ t i j =
      (match i, j with
      | 0, 0 => ckCos (κ₁ * κ₂) t
      | 0, 2 => -(κ₁ * κ₂) * ckSin (κ₁ * κ₂) t
      | 1, 1 => 1
      | 2, 0 => ckSin (κ₁ * κ₂) t
      | 2, 2 => ckCos (κ₁ * κ₂) t
      | _, _ => 0) := rfl

/-- Explicit matrix exponential `exp (t • ckJ12 κ₂)`. -/
@[expose]
noncomputable def ckExpJ12Matrix (κ₂ t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 1, 1 => ckCos κ₂ t
    | 1, 2 => -κ₂ * ckSin κ₂ t
    | 2, 1 => ckSin κ₂ t
    | 2, 2 => ckCos κ₂ t
    | _, _ => 0

/-- Definitional unfolding of `Geometry.ckExpJ12Matrix`. -/
theorem ckExpJ12Matrix_def (κ₂ t : ℝ) :
    ckExpJ12Matrix κ₂ t = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1
      | 1, 1 => ckCos κ₂ t
      | 1, 2 => -κ₂ * ckSin κ₂ t
      | 2, 1 => ckSin κ₂ t
      | 2, 2 => ckCos κ₂ t
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `Geometry.ckExpJ12Matrix`. -/
@[simp, grind =] theorem ckExpJ12Matrix_apply (κ₂ t : ℝ) (i j : Fin 3) :
    ckExpJ12Matrix κ₂ t i j =
      (match i, j with
      | 0, 0 => 1
      | 1, 1 => ckCos κ₂ t
      | 1, 2 => -κ₂ * ckSin κ₂ t
      | 2, 1 => ckSin κ₂ t
      | 2, 2 => ckCos κ₂ t
      | _, _ => 0) := rfl

section ExpDerivProofs

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_ckExpCurve {κ : ℝ}
    {M A B : Matrix (Fin 3) (Fin 3) ℝ} {γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hγ : ∀ u, γ u = ckCos κ u • A + ckSin κ u • M + B)
    (hode : ∀ u, (-κ * ckSin κ u) • A + ckCos κ u • M = M * γ u) (t : ℝ) :
    HasDerivAt γ (M * γ t) t := by
  have hfun : γ = fun u ↦ ckCos κ u • A + ckSin κ u • M + B := funext hγ
  have hd := (((hasDerivAt_ckCos κ t).smul_const A).fun_add
    ((hasDerivAt_ckSin κ t).smul_const M)).add_const B
  rw [← hfun, hode t] at hd
  exact hd

private lemma exp_smul_eq_of_hasDerivAt {M : Matrix (Fin 3) (Fin 3) ℝ}
    {γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (h0 : γ 0 = 1)
    (hd : ∀ t : ℝ, HasDerivAt γ (M * γ t) t) (t : ℝ) :
    NormedSpace.exp (t • M) = γ t := by
  let Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun u ↦ NormedSpace.exp (u • (-M)) * γ u
  have hΦ : ∀ u : ℝ, HasDerivAt Φ 0 u := by
    intro u
    have hexp := hasDerivAt_exp_smul_const (-M) u
    have hmul := hexp.fun_mul (hd u)
    have hzero : NormedSpace.exp (u • (-M)) * (-M) * γ u +
        NormedSpace.exp (u • (-M)) * (M * γ u) = 0 := by noncomm_ring
    dsimp only [Φ]
    rw [← hzero]
    exact hmul
  have hconst : Φ t = Φ 0 :=
    isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun u _ ↦ (hΦ u).differentiableAt.differentiableWithinAt) (fun u _ ↦ (hΦ u).deriv)
      (Set.mem_univ t) (Set.mem_univ 0)
  have hΦ0 : Φ 0 = 1 := by simp [Φ, h0]
  have hneg : t • (-M) = (-t) • M := by rw [smul_neg, neg_smul]
  have hΦt : NormedSpace.exp ((-t) • M) * γ t = 1 := by
    simpa only [Φ, hneg, hΦ0] using hconst
  have hcomm : Commute (t • M) ((-t) • M) := ((Commute.refl M).smul_left t).smul_right (-t)
  have hexp_inv : NormedSpace.exp (t • M) * NormedSpace.exp ((-t) • M) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  calc
    NormedSpace.exp (t • M) = NormedSpace.exp (t • M) * (NormedSpace.exp ((-t) • M) * γ t) := by
      rw [hΦt, Matrix.mul_one]
    _ = (NormedSpace.exp (t • M) * NormedSpace.exp ((-t) • M)) * γ t := by
      rw [Matrix.mul_assoc]
    _ = γ t := by rw [hexp_inv, Matrix.one_mul]

end ExpDerivProofs

/-- Exact matrix exponential formula for `ckP1`:
`NormedSpace.exp (t • ckP1 κ₁) = ckExpP1Matrix κ₁ t`. -/
theorem exp_smul_ckP1 (κ₁ t : ℝ) :
    NormedSpace.exp (t • ckP1 κ₁) = ckExpP1Matrix κ₁ t := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 0, 1]
  refine exp_smul_eq_of_hasDerivAt ?_ ?_ t
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · refine hasDerivAt_ckExpCurve (κ := κ₁) (A := A) (B := B) (fun u ↦ ?_) (fun u ↦ ?_)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, mul_comm]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]

/-- Exact matrix exponential formula for `ckP2`:
`NormedSpace.exp (t • ckP2 κ₁ κ₂) = ckExpP2Matrix κ₁ κ₂ t`. -/
theorem exp_smul_ckP2 (κ₁ κ₂ t : ℝ) :
    NormedSpace.exp (t • ckP2 κ₁ κ₂) = ckExpP2Matrix κ₁ κ₂ t := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 1]
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 1, 0]
  refine exp_smul_eq_of_hasDerivAt ?_ ?_ t
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · refine hasDerivAt_ckExpCurve (κ := κ₁ * κ₂) (A := A) (B := B) (fun u ↦ ?_) (fun u ↦ ?_)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, mul_comm]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]

/-- Exact matrix exponential formula for `ckJ12`:
`NormedSpace.exp (t • ckJ12 κ₂) = ckExpJ12Matrix κ₂ t`. -/
theorem exp_smul_ckJ12 (κ₂ t : ℝ) :
    NormedSpace.exp (t • ckJ12 κ₂) = ckExpJ12Matrix κ₂ t := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 1, 1]
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
  refine exp_smul_eq_of_hasDerivAt ?_ ?_ t
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · refine hasDerivAt_ckExpCurve (κ := κ₂) (A := A) (B := B) (fun u ↦ ?_) (fun u ↦ ?_)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, mul_comm]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]

/-- One-parameter composition law for `ckExpP1Matrix`. -/
theorem ckExpP1Matrix_mul (κ₁ s t : ℝ) :
    ckExpP1Matrix κ₁ s * ckExpP1Matrix κ₁ t = ckExpP1Matrix κ₁ (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, ckCos_add, ckSin_add] <;> ring

/-- One-parameter composition law for `ckExpP2Matrix`. -/
theorem ckExpP2Matrix_mul (κ₁ κ₂ s t : ℝ) :
    ckExpP2Matrix κ₁ κ₂ s * ckExpP2Matrix κ₁ κ₂ t = ckExpP2Matrix κ₁ κ₂ (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, ckCos_add, ckSin_add] <;> ring

/-- One-parameter composition law for `ckExpJ12Matrix`. -/
theorem ckExpJ12Matrix_mul (κ₂ s t : ℝ) :
    ckExpJ12Matrix κ₂ s * ckExpJ12Matrix κ₂ t = ckExpJ12Matrix κ₂ (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, ckCos_add, ckSin_add] <;> ring

/-- Evaluation of `ckExpP1Matrix` at `t = 0` yields the identity matrix. -/
@[simp, grind =] theorem ckExpP1Matrix_zero (κ₁ : ℝ) : ckExpP1Matrix κ₁ 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Evaluation of `ckExpP2Matrix` at `t = 0` yields the identity matrix. -/
@[simp, grind =] theorem ckExpP2Matrix_zero (κ₁ κ₂ : ℝ) : ckExpP2Matrix κ₁ κ₂ 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Evaluation of `ckExpJ12Matrix` at `t = 0` yields the identity matrix. -/
@[simp, grind =] theorem ckExpJ12Matrix_zero (κ₂ : ℝ) : ckExpJ12Matrix κ₂ 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `ckExpP1Matrix κ₁ t` is `I_{κ₁,κ₂}`-orthogonal for all `κ₁, κ₂, t : ℝ`. -/
theorem isCKOrthogonalMatrix_ckExpP1Matrix (κ₁ κ₂ t : ℝ) :
    IsCKOrthogonalMatrix κ₁ κ₂ (ckExpP1Matrix κ₁ t) := by
  have hpy := ckCos_sq_add_mul_ckSin_sq κ₁ t
  rw [isCKOrthogonalMatrix_iff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ckMetricMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination (norm := ring) hpy
  · ring
  · ring
  · linear_combination (norm := ring) κ₁ * hpy

/-- `ckExpP2Matrix κ₁ κ₂ t` is `I_{κ₁,κ₂}`-orthogonal for all `κ₁, κ₂, t : ℝ`. -/
theorem isCKOrthogonalMatrix_ckExpP2Matrix (κ₁ κ₂ t : ℝ) :
    IsCKOrthogonalMatrix κ₁ κ₂ (ckExpP2Matrix κ₁ κ₂ t) := by
  have hpy := ckCos_sq_add_mul_ckSin_sq (κ₁ * κ₂) t
  rw [isCKOrthogonalMatrix_iff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ckMetricMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination (norm := ring) hpy
  · ring
  · ring
  · linear_combination (norm := ring) (κ₁ * κ₂) * hpy

/-- `ckExpJ12Matrix κ₂ t` is `I_{κ₁,κ₂}`-orthogonal for all `κ₁, κ₂, t : ℝ`. -/
theorem isCKOrthogonalMatrix_ckExpJ12Matrix (κ₁ κ₂ t : ℝ) :
    IsCKOrthogonalMatrix κ₁ κ₂ (ckExpJ12Matrix κ₂ t) := by
  have hpy := ckCos_sq_add_mul_ckSin_sq κ₂ t
  rw [isCKOrthogonalMatrix_iff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ckMetricMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination (norm := ring) κ₁ * hpy
  · ring
  · ring
  · linear_combination (norm := ring) (κ₁ * κ₂) * hpy

/-- Bundled element of `GL(3, ℝ)` representing `exp (t • ckP1 κ₁)`. -/
@[expose]
noncomputable def ckExpP1 (κ₁ t : ℝ) : Matrix.GeneralLinearGroup (Fin 3) ℝ where
  val := ckExpP1Matrix κ₁ t
  inv := ckExpP1Matrix κ₁ (-t)
  val_inv := by rw [ckExpP1Matrix_mul, add_neg_cancel, ckExpP1Matrix_zero]
  inv_val := by rw [ckExpP1Matrix_mul, neg_add_cancel, ckExpP1Matrix_zero]

/-- Underlying matrix of `Geometry.ckExpP1`. -/
@[simp, grind =] theorem coe_ckExpP1 (κ₁ t : ℝ) :
    (ckExpP1 κ₁ t : Matrix (Fin 3) (Fin 3) ℝ) = ckExpP1Matrix κ₁ t := rfl

/-- Bundled element of `GL(3, ℝ)` representing `exp (t • ckP2 κ₁ κ₂)`. -/
@[expose]
noncomputable def ckExpP2 (κ₁ κ₂ t : ℝ) : Matrix.GeneralLinearGroup (Fin 3) ℝ where
  val := ckExpP2Matrix κ₁ κ₂ t
  inv := ckExpP2Matrix κ₁ κ₂ (-t)
  val_inv := by rw [ckExpP2Matrix_mul, add_neg_cancel, ckExpP2Matrix_zero]
  inv_val := by rw [ckExpP2Matrix_mul, neg_add_cancel, ckExpP2Matrix_zero]

/-- Underlying matrix of `Geometry.ckExpP2`. -/
@[simp, grind =] theorem coe_ckExpP2 (κ₁ κ₂ t : ℝ) :
    (ckExpP2 κ₁ κ₂ t : Matrix (Fin 3) (Fin 3) ℝ) = ckExpP2Matrix κ₁ κ₂ t := rfl

/-- Bundled element of `GL(3, ℝ)` representing `exp (t • ckJ12 κ₂)`. -/
@[expose]
noncomputable def ckExpJ12 (κ₂ t : ℝ) : Matrix.GeneralLinearGroup (Fin 3) ℝ where
  val := ckExpJ12Matrix κ₂ t
  inv := ckExpJ12Matrix κ₂ (-t)
  val_inv := by rw [ckExpJ12Matrix_mul, add_neg_cancel, ckExpJ12Matrix_zero]
  inv_val := by rw [ckExpJ12Matrix_mul, neg_add_cancel, ckExpJ12Matrix_zero]

/-- Underlying matrix of `Geometry.ckExpJ12`. -/
@[simp, grind =] theorem coe_ckExpJ12 (κ₂ t : ℝ) :
    (ckExpJ12 κ₂ t : Matrix (Fin 3) (Fin 3) ℝ) = ckExpJ12Matrix κ₂ t := rfl

/-- `ckExpP1 κ₁ t` lies in `ckOrthogonalSubgroup κ₁ κ₂` for all `κ₁, κ₂, t : ℝ`. -/
theorem ckExpP1_mem_ckOrthogonalSubgroup (κ₁ κ₂ t : ℝ) :
    ckExpP1 κ₁ t ∈ ckOrthogonalSubgroup κ₁ κ₂ :=
  isCKOrthogonalMatrix_ckExpP1Matrix κ₁ κ₂ t

/-- `ckExpP2 κ₁ κ₂ t` lies in `ckOrthogonalSubgroup κ₁ κ₂` for all `κ₁, κ₂, t : ℝ`. -/
theorem ckExpP2_mem_ckOrthogonalSubgroup (κ₁ κ₂ t : ℝ) :
    ckExpP2 κ₁ κ₂ t ∈ ckOrthogonalSubgroup κ₁ κ₂ :=
  isCKOrthogonalMatrix_ckExpP2Matrix κ₁ κ₂ t

/-- `ckExpJ12 κ₂ t` lies in `ckOrthogonalSubgroup κ₁ κ₂` for all `κ₁, κ₂, t : ℝ`. -/
theorem ckExpJ12_mem_ckOrthogonalSubgroup (κ₁ κ₂ t : ℝ) :
    ckExpJ12 κ₂ t ∈ ckOrthogonalSubgroup κ₁ κ₂ :=
  isCKOrthogonalMatrix_ckExpJ12Matrix κ₁ κ₂ t

/-- The rotation one-parameter subgroup `exp(φ J₁₂)` stabilizes the basepoint `![1, 0, 0]`. -/
@[simp, grind =] theorem ckExpJ12Matrix_mulVec_origin (κ₂ φ : ℝ) :
    ckExpJ12Matrix κ₂ φ *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Geodesic parallel chart `(x, y) ↦ exp(x P₁) *ᵥ (exp(y P₂) *ᵥ ![1, 0, 0])`. -/
@[expose]
noncomputable def ckGeodesicParallel (κ₁ κ₂ x y : ℝ) : Fin 3 → ℝ :=
  ckExpP1Matrix κ₁ x *ᵥ (ckExpP2Matrix κ₁ κ₂ y *ᵥ ![1, 0, 0])

/-- Definitional unfolding of `Geometry.ckGeodesicParallel`. -/
theorem ckGeodesicParallel_def (κ₁ κ₂ x y : ℝ) :
    ckGeodesicParallel κ₁ κ₂ x y =
      ckExpP1Matrix κ₁ x *ᵥ (ckExpP2Matrix κ₁ κ₂ y *ᵥ ![1, 0, 0]) := rfl

/-- Explicit coordinate formula for `ckGeodesicParallel`. -/
@[simp, grind =] theorem ckGeodesicParallel_eq (κ₁ κ₂ x y : ℝ) :
    ckGeodesicParallel κ₁ κ₂ x y =
      ![ckCos κ₁ x * ckCos (κ₁ * κ₂) y, ckSin κ₁ x * ckCos (κ₁ * κ₂) y, ckSin (κ₁ * κ₂) y] := by
  rw [ckGeodesicParallel_def]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Geodesic polar chart `(r, φ) ↦ exp(φ J₁₂) *ᵥ (exp(r P₁) *ᵥ ![1, 0, 0])`. -/
@[expose]
noncomputable def ckGeodesicPolar (κ₁ κ₂ r φ : ℝ) : Fin 3 → ℝ :=
  ckExpJ12Matrix κ₂ φ *ᵥ (ckExpP1Matrix κ₁ r *ᵥ ![1, 0, 0])

/-- Definitional unfolding of `Geometry.ckGeodesicPolar`. -/
theorem ckGeodesicPolar_def (κ₁ κ₂ r φ : ℝ) :
    ckGeodesicPolar κ₁ κ₂ r φ =
      ckExpJ12Matrix κ₂ φ *ᵥ (ckExpP1Matrix κ₁ r *ᵥ ![1, 0, 0]) := rfl

/-- Explicit coordinate formula for `ckGeodesicPolar`. -/
@[simp, grind =] theorem ckGeodesicPolar_eq (κ₁ κ₂ r φ : ℝ) :
    ckGeodesicPolar κ₁ κ₂ r φ =
      ![ckCos κ₁ r, ckSin κ₁ r * ckCos κ₂ φ, ckSin κ₁ r * ckSin κ₂ φ] := by
  rw [ckGeodesicPolar_def]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

/-- The geodesic parallel chart lands in `{v | ckForm κ₁ κ₂ v = 1}`. -/
theorem ckForm_ckGeodesicParallel (κ₁ κ₂ x y : ℝ) :
    ckForm κ₁ κ₂ (ckGeodesicParallel κ₁ κ₂ x y) = 1 := by
  rw [ckGeodesicParallel_def,
    (isCKOrthogonalMatrix_ckExpP1Matrix κ₁ κ₂ x).ckForm_mulVec,
    (isCKOrthogonalMatrix_ckExpP2Matrix κ₁ κ₂ y).ckForm_mulVec, ckForm_def]
  simp

/-- The geodesic polar chart lands in `{v | ckForm κ₁ κ₂ v = 1}`. -/
theorem ckForm_ckGeodesicPolar (κ₁ κ₂ r φ : ℝ) :
    ckForm κ₁ κ₂ (ckGeodesicPolar κ₁ κ₂ r φ) = 1 := by
  rw [ckGeodesicPolar_def,
    (isCKOrthogonalMatrix_ckExpJ12Matrix κ₁ κ₂ φ).ckForm_mulVec,
    (isCKOrthogonalMatrix_ckExpP1Matrix κ₁ κ₂ r).ckForm_mulVec, ckForm_def]
  simp

/-- Along the `y = 0` / `φ = 0` axis, the geodesic parallel and polar charts agree. -/
theorem ckGeodesicParallel_zero_right (κ₁ κ₂ r : ℝ) :
    ckGeodesicParallel κ₁ κ₂ r 0 = ckGeodesicPolar κ₁ κ₂ r 0 := by
  simp

/-- Component characterization of equality between geodesic parallel and geodesic polar points. -/
theorem ckGeodesicParallel_eq_ckGeodesicPolar_iff (κ₁ κ₂ x y r φ : ℝ) :
    ckGeodesicParallel κ₁ κ₂ x y = ckGeodesicPolar κ₁ κ₂ r φ ↔
      ckCos κ₁ x * ckCos (κ₁ * κ₂) y = ckCos κ₁ r ∧
      ckSin κ₁ x * ckCos (κ₁ * κ₂) y = ckSin κ₁ r * ckCos κ₂ φ ∧
      ckSin (κ₁ * κ₂) y = ckSin κ₁ r * ckSin κ₂ φ := by
  rw [ckGeodesicParallel_eq, ckGeodesicPolar_eq]
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩
  ext i
  fin_cases i <;> simpa using ‹_›

/-- Cayley--Klein right-triangle tangent law connecting parallel and polar coordinates when
`ckCos κ₁ r ≠ 0` and `ckCos (κ₁ * κ₂) y ≠ 0`. -/
theorem ckTan_eq_ckTan_mul_ckCos_of_geodesic_eq {κ₁ κ₂ x y r φ : ℝ}
    (h : ckGeodesicParallel κ₁ κ₂ x y = ckGeodesicPolar κ₁ κ₂ r φ)
    (hr : ckCos κ₁ r ≠ 0) (hy : ckCos (κ₁ * κ₂) y ≠ 0) :
    ckTan κ₁ x = ckTan κ₁ r * ckCos κ₂ φ := by
  obtain ⟨h0, h1, _⟩ := (ckGeodesicParallel_eq_ckGeodesicPolar_iff κ₁ κ₂ x y r φ).mp h
  have hx : ckCos κ₁ x ≠ 0 := by
    intro hx0
    rw [hx0, zero_mul] at h0
    exact hr h0.symm
  rw [ckTan_def, ckTan_def]
  calc
    ckSin κ₁ x / ckCos κ₁ x
        = (ckSin κ₁ x * ckCos (κ₁ * κ₂) y) / (ckCos κ₁ x * ckCos (κ₁ * κ₂) y) := by
          field_simp [hx, hy]
    _ = (ckSin κ₁ r * ckCos κ₂ φ) / ckCos κ₁ r := by rw [h0, h1]
    _ = ckSin κ₁ r / ckCos κ₁ r * ckCos κ₂ φ := by ring

end LieGroup

/-! ### 4. Non-Trivial Witnesses Across Curvature and Signature Regimes -/

section Witnesses

/-- The commutator `[P₁(κ₁), P₂(κ₁, κ₂)]` vanishes if and only if `κ₁ = 0`. -/
theorem bracket_ckP1_ckP2_eq_zero_iff (κ₁ κ₂ : ℝ) :
    ⁅ckP1 κ₁, ckP2 κ₁ κ₂⁆ = 0 ↔ κ₁ = 0 := by
  rw [bracket_ckP1_ckP2]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h21 := congrFun (congrFun h 2) 1
  simpa using h21

/-- Elliptic / spherical `(1, 1)` witness: positive-definite form invariance, non-commuting
translation bracket `[P₁(1), P₂(1, 1)] = J₁₂(1) ≠ 0`, and unit-sphere polar coordinates. -/
theorem elliptic_witness (t φ : ℝ) (v : Fin 3 → ℝ) :
    ckForm 1 1 (ckExpP1Matrix 1 t *ᵥ v) = ckForm 1 1 v ∧
    ⁅ckP1 1, ckP2 1 1⁆ ≠ 0 ∧
    ckGeodesicPolar 1 1 t φ = ![Real.cos t, Real.sin t * Real.cos φ, Real.sin t * Real.sin φ] := by
  refine ⟨(isCKOrthogonalMatrix_ckExpP1Matrix 1 1 t).ckForm_mulVec v, ?_, ?_⟩
  · rw [ne_eq, bracket_ckP1_ckP2_eq_zero_iff]; norm_num
  · simp

/-- Hyperbolic `(-1, 1)` witness: Minkowski form invariance, non-commuting translation bracket,
and hyperboloid sheet geodesic polar coordinates. -/
theorem hyperbolic_witness (r φ : ℝ) (v : Fin 3 → ℝ) :
    ckForm (-1) 1 (ckExpP2Matrix (-1) 1 r *ᵥ v) = ckForm (-1) 1 v ∧
    ⁅ckP1 (-1), ckP2 (-1) 1⁆ ≠ 0 ∧
    ckGeodesicPolar (-1) 1 r φ =
      ![Real.cosh r, Real.sinh r * Real.cos φ, Real.sinh r * Real.sin φ] := by
  refine ⟨(isCKOrthogonalMatrix_ckExpP2Matrix (-1) 1 r).ckForm_mulVec v, ?_, ?_⟩
  · rw [ne_eq, bracket_ckP1_ckP2_eq_zero_iff]; norm_num
  · simp

/-- Euclidean `(0, 1)` witness: degenerate form invariance, commuting translations
`[P₁(0), P₂(0, 1)] = 0`, non-commuting rotation-translation bracket `[J₁₂(1), P₁(0)] ≠ 0`, and
Cartesian/polar charts. -/
theorem euclidean_witness (x y r φ : ℝ) (v : Fin 3 → ℝ) :
    ckForm 0 1 (ckExpP1Matrix 0 x *ᵥ v) = ckForm 0 1 v ∧
    ⁅ckP1 0, ckP2 0 1⁆ = 0 ∧
    ⁅ckJ12 1, ckP1 0⁆ ≠ 0 ∧
    ckGeodesicParallel 0 1 x y = ![1, x, y] ∧
    ckGeodesicPolar 0 1 r φ = ![1, r * Real.cos φ, r * Real.sin φ] := by
  refine ⟨(isCKOrthogonalMatrix_ckExpP1Matrix 0 1 x).ckForm_mulVec v, ?_, ?_, ?_, ?_⟩
  · rw [bracket_ckP1_ckP2_eq_zero_iff]
  · rw [bracket_ckJ12_ckP1]; intro h
    have h20 := congrFun (congrFun h 2) 0
    simp at h20
  · simp
  · simp

/-- Lorentzian / 2D de Sitter `(1, -1)` witness: `(+, +, -)` form invariance and non-commuting
translation bracket. -/
theorem deSitter_witness (t : ℝ) (v : Fin 3 → ℝ) :
    ckForm 1 (-1) (ckExpP1Matrix 1 t *ᵥ v) = ckForm 1 (-1) v ∧
    ckForm 1 (-1) (ckExpJ12Matrix (-1) t *ᵥ v) = ckForm 1 (-1) v ∧
    ⁅ckP1 1, ckP2 1 (-1)⁆ ≠ 0 := by
  refine ⟨(isCKOrthogonalMatrix_ckExpP1Matrix 1 (-1) t).ckForm_mulVec v,
    (isCKOrthogonalMatrix_ckExpJ12Matrix 1 (-1) t).ckForm_mulVec v, ?_⟩
  rw [ne_eq, bracket_ckP1_ckP2_eq_zero_iff]; norm_num

/-- Lorentzian / 2D anti-de Sitter `(-1, -1)` witness: `(+, -, +)` form invariance and
non-commuting translation bracket. -/
theorem antiDeSitter_witness (t : ℝ) (v : Fin 3 → ℝ) :
    ckForm (-1) (-1) (ckExpP2Matrix (-1) (-1) t *ᵥ v) = ckForm (-1) (-1) v ∧
    ckForm (-1) (-1) (ckExpJ12Matrix (-1) t *ᵥ v) = ckForm (-1) (-1) v ∧
    ⁅ckP1 (-1), ckP2 (-1) (-1)⁆ ≠ 0 := by
  refine ⟨(isCKOrthogonalMatrix_ckExpP2Matrix (-1) (-1) t).ckForm_mulVec v,
    (isCKOrthogonalMatrix_ckExpJ12Matrix (-1) (-1) t).ckForm_mulVec v, ?_⟩
  rw [ne_eq, bracket_ckP1_ckP2_eq_zero_iff]; norm_num

/-- Fractional non-unit `(4/5, -1/2)` witness: form invariance under `P₁`, `P₂`, and `J₁₂` flows
and non-commuting bracket `[P₁(4/5), P₂(4/5, -1/2)] ≠ 0`. -/
theorem fractional_witness (t s : ℝ) (v : Fin 3 → ℝ) :
    ckForm (4 / 5) (-1 / 2) (ckExpP1Matrix (4 / 5) t *ᵥ v) = ckForm (4 / 5) (-1 / 2) v ∧
    ckForm (4 / 5) (-1 / 2) (ckExpP2Matrix (4 / 5) (-1 / 2) s *ᵥ v) = ckForm (4 / 5) (-1 / 2) v ∧
    ⁅ckP1 (4 / 5), ckP2 (4 / 5) (-1 / 2)⁆ ≠ 0 := by
  refine ⟨(isCKOrthogonalMatrix_ckExpP1Matrix (4 / 5) (-1 / 2) t).ckForm_mulVec v,
    (isCKOrthogonalMatrix_ckExpP2Matrix (4 / 5) (-1 / 2) s).ckForm_mulVec v, ?_⟩
  rw [ne_eq, bracket_ckP1_ckP2_eq_zero_iff]; norm_num

end Witnesses

end Geometry
