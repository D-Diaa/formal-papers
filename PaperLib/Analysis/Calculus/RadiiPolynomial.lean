/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.OrzechProperty
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.RCLike.TangentCone
import Mathlib.RingTheory.FiniteType

/-!
# The Radii-Polynomial Newton–Kantorovich Theorem on Banach Spaces

This module develops the domain-agnostic **radii-polynomial** (parametrized Newton–Kantorovich)
a posteriori validation framework on Banach spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$,
together with the Neumann-series and block commutative-ring Orzech injectivity criteria for
approximate linear inverses and non-vacuity and hypothesis-sharpness witnesses under standard Lean
axioms.

Given a $C^1$ nonlinear map $F : X \to Y$ from a Banach space $X$ to a normed space $Y$, a base
point $x_0 \in X$, and an injective continuous linear operator $A : Y \to_L X$ approximating
$DF(x_0)^{-1}$, one studies fixed points of $T_A(x) = x - A(F(x))$ under quantitative bounds
$\|A(F(x_0))\| \le Y_0$, $\|\mathrm{id}_X - A \circ DF(x_0)\| \le Z_1$, and
$\|A \circ (DF(x) - DF(x_0))\| \le Z_2 \|x - x_0\|$. Under $Z_1 < 1$ and
$2 Y_0 Z_2 < (1 - Z_1)^2$, the scalar *radii polynomial*
$p(r) = \frac{1}{2} Z_2 r^2 - (1 - Z_1) r + Y_0$ is non-positive and $Z_2 r < 1 - Z_1$ holds on a
non-empty half-open validation interval starting at the rationalized pole-free minimal radius
$r_{\min}(Y_0, Z_1, Z_2) = 2 Y_0 / (1 - Z_1 + \sqrt{(1 - Z_1)^2 - 2 Y_0 Z_2})$, which remains
well-defined even at $Z_2 = 0$. On every closed ball $\overline{B(x_0, r)}$ in this interval,
$T_A$ is a self-mapping contraction of constant $Z_1 + Z_2 r < 1$, yielding a unique zero $x^*$ of
$F$ in $\overline{B(x_0, r)}$.

## Main declarations

* `RadiiPolynomial.radiiPoly`, `RadiiPolynomial.radiiDiscriminant`, `RadiiPolynomial.radiiMin`,
  `RadiiPolynomial.radiiMin_eq_div`, `RadiiPolynomial.radiiPoly_radiiMin_eq_zero`,
  `RadiiPolynomial.nonneg_and_radiiPoly_le_zero_and_mul_lt_iff`,
  `RadiiPolynomial.radiiPoly_le_zero_and_mul_lt_iff_div`: scalar radii polynomial, pole-free
  smaller root, and root-interval characterizations.
* `RadiiPolynomial.radiiNewtonMap`, `RadiiPolynomial.norm_comp_sub_fderiv_le_half_mul_sq`,
  `RadiiPolynomial.norm_radiiNewtonMap_sub_le`, `RadiiPolynomial.mapsTo_radiiNewtonMap_closedBall`,
  `RadiiPolynomial.contractingWith_radiiNewtonMap_closedBall`: parametrized Newton operator, sharp
  $\frac{1}{2}$ quadratic bound, closed-ball invariance, and contraction.
* `RadiiPolynomial.existsUnique_zero_of_hasFDerivWithinAt_radiiPoly`,
  `RadiiPolynomial.existsUnique_zero_of_contDiffOn_radiiMin`,
  `RadiiPolynomial.existsUnique_zero_of_contDiff_radiiMin`,
  `RadiiPolynomial.existsUnique_zero_of_contDiff_radiiDiv`,
  `RadiiPolynomial.exists_zero_closedBall_radiiMin_and_unique_of_lt_min`,
  `RadiiPolynomial.exists_zero_closedBall_radiiMin_and_unique_of_mul_lt`: local and global
  radii-polynomial Newton–Kantorovich theorems and minimal-radius open-ball uniqueness.
* `ContinuousLinearMap.equivOfNormIdSubLtOne`,
  `ContinuousLinearMap.bijective_of_norm_id_sub_lt_one`,
  `ContinuousLinearMap.surjective_of_norm_id_sub_lt_one_of_range_subset`,
  `ContinuousLinearMap.surjective_of_norm_id_sub_comp_lt_one`,
  `OrzechProperty.injective_of_surjective_of_equiv_prod`,
  `LinearMap.injective_of_surjective_of_finite_prod_intertwine`,
  `ContinuousLinearMap.injective_of_norm_id_sub_comp_lt_one_of_finite_prod`: Neumann-series
  surjectivity and block commutative-ring Orzech injectivity criteria.
* `RadiiPolynomial.existsUnique_radiiPoly_sqrt_two_witness`,
  `RadiiPolynomial.radiiPoly_sharpness_discriminant_sq_add_one`,
  `RadiiPolynomial.radiiPoly_sharpness_injective_fst`,
  `RadiiPolynomial.radiiPoly_sharpness_upper_radius_sq_sub`: enclosure of $\sqrt{2}$ and
  hypothesis-sharpness counterexamples.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff ENNReal NNReal

namespace RadiiPolynomial

/-! ### 1. Scalar Radii Polynomial & Pole-Free Validation Radii -/

section ScalarRadiiPolynomial

/-- The scalar *radii polynomial* $p(r) = \frac{1}{2} Z_2 r^2 - (1 - Z_1) r + Y$ governing
closed-ball invariance and contraction of a parametrized Newton operator. -/
def radiiPoly (Y Z₁ Z₂ r : ℝ) : ℝ := (1 / 2) * Z₂ * r ^ 2 - (1 - Z₁) * r + Y

/-- Defining formula for `radiiPoly`. -/
theorem radiiPoly_def (Y Z₁ Z₂ r : ℝ) :
    radiiPoly Y Z₁ Z₂ r = (1 / 2) * Z₂ * r ^ 2 - (1 - Z₁) * r + Y := rfl

@[simp, grind =]
theorem radiiPoly_zero (Y Z₁ Z₂ : ℝ) : radiiPoly Y Z₁ Z₂ 0 = Y := by simp [radiiPoly_def]

/-- When $Z_2 = 0$, `radiiPoly` reduces to the affine function $-(1 - Z_1) r + Y$. -/
theorem radiiPoly_zero_quad (Y Z₁ r : ℝ) : radiiPoly Y Z₁ 0 r = -(1 - Z₁) * r + Y := by
  rw [radiiPoly_def]; ring

/-- Continuity of `radiiPoly Y Z₁ Z₂` on $\mathbb{R}$. -/
theorem continuous_radiiPoly (Y Z₁ Z₂ : ℝ) : Continuous (radiiPoly Y Z₁ Z₂) := by
  rw [show radiiPoly Y Z₁ Z₂ = fun r ↦ (1 / 2) * Z₂ * r ^ 2 - (1 - Z₁) * r + Y from rfl]
  fun_prop

/-- Exact derivative of `radiiPoly Y Z₁ Z₂` at any $r \in \mathbb{R}$. -/
theorem hasDerivAt_radiiPoly (Y Z₁ Z₂ r : ℝ) :
    HasDerivAt (radiiPoly Y Z₁ Z₂) (Z₂ * r - (1 - Z₁)) r := by
  have hsq : HasDerivAt (fun t : ℝ ↦ (1 / 2) * Z₂ * t ^ 2) (Z₂ * r) r := by
    convert (hasDerivAt_pow 2 r).const_mul ((1 / 2) * Z₂) using 1; ring
  have hlin : HasDerivAt (fun t : ℝ ↦ (1 - Z₁) * t) (1 - Z₁) r := by
    simpa using (hasDerivAt_id r).const_mul (1 - Z₁)
  exact (hsq.sub hlin).add_const Y

/-- Evaluation of `deriv (radiiPoly Y Z₁ Z₂)` at $r \in \mathbb{R}$. -/
theorem deriv_radiiPoly (Y Z₁ Z₂ r : ℝ) : deriv (radiiPoly Y Z₁ Z₂) r = Z₂ * r - (1 - Z₁) :=
  (hasDerivAt_radiiPoly Y Z₁ Z₂ r).deriv

/-- For $Z_2 \ge 0$, `radiiPoly Y Z₁ Z₂` is convex on $\mathbb{R}$. -/
theorem convexOn_radiiPoly {Y Z₁ Z₂ : ℝ} (hZ₂ : 0 ≤ Z₂) :
    ConvexOn ℝ univ (radiiPoly Y Z₁ Z₂) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [radiiPoly_def, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  have hdiff :
      a * ((1 / 2) * Z₂ * x ^ 2 - (1 - Z₁) * x + Y) +
        b * ((1 / 2) * Z₂ * y ^ 2 - (1 - Z₁) * y + Y) -
        ((1 / 2) * Z₂ * (a * x + b * y) ^ 2 - (1 - Z₁) * (a * x + b * y) + Y) =
      (1 / 2) * Z₂ * a * b * (x - y) ^ 2 := by rw [hb_eq]; ring
  have hnonneg : 0 ≤ (1 / 2) * Z₂ * a * b * (x - y) ^ 2 := by positivity
  linarith

/-- For $Z_2 > 0$, `radiiPoly Y Z₁ Z₂` is strictly convex on $\mathbb{R}$. -/
theorem strictConvexOn_radiiPoly {Y Z₁ Z₂ : ℝ} (hZ₂ : 0 < Z₂) :
    StrictConvexOn ℝ univ (radiiPoly Y Z₁ Z₂) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [radiiPoly_def, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  have hdiff :
      a * ((1 / 2) * Z₂ * x ^ 2 - (1 - Z₁) * x + Y) +
        b * ((1 / 2) * Z₂ * y ^ 2 - (1 - Z₁) * y + Y) -
        ((1 / 2) * Z₂ * (a * x + b * y) ^ 2 - (1 - Z₁) * (a * x + b * y) + Y) =
      (1 / 2) * Z₂ * a * b * (x - y) ^ 2 := by rw [hb_eq]; ring
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hxy)
  have hpos : 0 < (1 / 2) * Z₂ * a * b * (x - y) ^ 2 := by positivity
  linarith

/-- Discriminant $(1 - Z_1)^2 - 2 Y Z_2$ of the scalar radii polynomial `radiiPoly Y Z₁ Z₂`. -/
def radiiDiscriminant (Y Z₁ Z₂ : ℝ) : ℝ := (1 - Z₁) ^ 2 - 2 * Y * Z₂

/-- Defining formula for `radiiDiscriminant`. -/
theorem radiiDiscriminant_def (Y Z₁ Z₂ : ℝ) :
    radiiDiscriminant Y Z₁ Z₂ = (1 - Z₁) ^ 2 - 2 * Y * Z₂ := rfl

@[simp, grind =]
theorem radiiDiscriminant_zero_left (Z₁ Z₂ : ℝ) : radiiDiscriminant 0 Z₁ Z₂ = (1 - Z₁) ^ 2 := by
  simp [radiiDiscriminant_def]

@[simp, grind =]
theorem radiiDiscriminant_zero_right (Y Z₁ : ℝ) : radiiDiscriminant Y Z₁ 0 = (1 - Z₁) ^ 2 := by
  simp [radiiDiscriminant_def]

/-- Non-negativity of `radiiDiscriminant` when $2 Y Z_2 \le (1 - Z_1)^2$. -/
theorem radiiDiscriminant_nonneg {Y Z₁ Z₂ : ℝ} (hdisc : 2 * Y * Z₂ ≤ (1 - Z₁) ^ 2) :
    0 ≤ radiiDiscriminant Y Z₁ Z₂ := sub_nonneg.2 hdisc

/-- Strict positivity of `radiiDiscriminant` when $2 Y Z_2 < (1 - Z_1)^2$. -/
theorem radiiDiscriminant_pos {Y Z₁ Z₂ : ℝ} (hdisc : 2 * Y * Z₂ < (1 - Z₁) ^ 2) :
    0 < radiiDiscriminant Y Z₁ Z₂ := sub_pos.2 hdisc

/-- Rationalized pole-free minimal validation radius
$r_{\min}(Y, Z_1, Z_2) = 2 Y / (1 - Z_1 + \sqrt{(1 - Z_1)^2 - 2 Y Z_2})$, which has positive
denominator whenever $Z_1 < 1$ (including $Z_2 = 0$). -/
def radiiMin (Y Z₁ Z₂ : ℝ) : ℝ :=
  2 * Y / (1 - Z₁ + Real.sqrt ((1 - Z₁) ^ 2 - 2 * Y * Z₂))

/-- Defining formula for `radiiMin`. -/
theorem radiiMin_def (Y Z₁ Z₂ : ℝ) :
    radiiMin Y Z₁ Z₂ = 2 * Y / (1 - Z₁ + Real.sqrt ((1 - Z₁) ^ 2 - 2 * Y * Z₂)) := rfl

/-- Representation of `radiiMin` in terms of `radiiDiscriminant`. -/
theorem radiiMin_eq_div_radiiDiscriminant (Y Z₁ Z₂ : ℝ) :
    radiiMin Y Z₁ Z₂ = 2 * Y / (1 - Z₁ + Real.sqrt (radiiDiscriminant Y Z₁ Z₂)) := rfl

@[simp, grind =]
theorem radiiMin_zero_left (Z₁ Z₂ : ℝ) : radiiMin 0 Z₁ Z₂ = 0 := by simp [radiiMin_def]

/-- Strict positivity of the denominator of `radiiMin` whenever $Z_1 < 1$. -/
theorem radiiMin_denom_pos {Y Z₁ Z₂ : ℝ} (hZ₁ : Z₁ < 1) :
    0 < 1 - Z₁ + Real.sqrt ((1 - Z₁) ^ 2 - 2 * Y * Z₂) :=
  add_pos_of_pos_of_nonneg (sub_pos.2 hZ₁) (Real.sqrt_nonneg _)

/-- At $Z_2 = 0$ with $Z_1 < 1$, `radiiMin Y Z₁ 0` equals the affine radius $Y / (1 - Z_1)$. -/
theorem radiiMin_zero_right {Y Z₁ : ℝ} (hZ₁ : Z₁ < 1) : radiiMin Y Z₁ 0 = Y / (1 - Z₁) := by
  have hb : 0 < 1 - Z₁ := sub_pos.2 hZ₁
  rw [radiiMin_def, mul_zero, sub_zero, Real.sqrt_sq hb.le]
  field_simp [hb.ne']; ring

/-- Non-negativity of `radiiMin Y Z₁ Z₂` for $Y \ge 0$ and $Z_1 < 1$. -/
theorem radiiMin_nonneg {Y Z₁ Z₂ : ℝ} (hY : 0 ≤ Y) (hZ₁ : Z₁ < 1) : 0 ≤ radiiMin Y Z₁ Z₂ :=
  div_nonneg (by positivity) (radiiMin_denom_pos hZ₁).le

/-- Strict positivity of `radiiMin Y Z₁ Z₂` for $Y > 0$ and $Z_1 < 1$. -/
theorem radiiMin_pos {Y Z₁ Z₂ : ℝ} (hY : 0 < Y) (hZ₁ : Z₁ < 1) : 0 < radiiMin Y Z₁ Z₂ :=
  div_pos (by positivity) (radiiMin_denom_pos hZ₁)

/-- Pole-free product identity $Z_2 \cdot r_{\min}(Y, Z_1, Z_2) = 1 - Z_1 - \sqrt{\Delta}$, valid
for all $Z_2 \in \mathbb{R}$ whenever $Z_1 < 1$ and $2 Y Z_2 \le (1 - Z_1)^2$. -/
theorem mul_radiiMin_eq {Y Z₁ Z₂ : ℝ} (hZ₁ : Z₁ < 1) (hdisc : 2 * Y * Z₂ ≤ (1 - Z₁) ^ 2) :
    Z₂ * radiiMin Y Z₁ Z₂ = 1 - Z₁ - Real.sqrt ((1 - Z₁) ^ 2 - 2 * Y * Z₂) := by
  set s := Real.sqrt ((1 - Z₁) ^ 2 - 2 * Y * Z₂)
  have hd : 0 < 1 - Z₁ + s := radiiMin_denom_pos hZ₁
  have hsq : s ^ 2 = (1 - Z₁) ^ 2 - 2 * Y * Z₂ := Real.sq_sqrt (sub_nonneg.2 hdisc)
  rw [radiiMin_def, mul_div_assoc', div_eq_iff hd.ne']
  have hprod : (1 - Z₁ - s) * (1 - Z₁ + s) = (1 - Z₁) ^ 2 - s ^ 2 := by ring
  linarith

/-- Strict contraction inequality $Z_2 \cdot r_{\min}(Y, Z_1, Z_2) < 1 - Z_1$ whenever $Z_1 < 1$
and $2 Y Z_2 < (1 - Z_1)^2$. -/
theorem mul_radiiMin_lt {Y Z₁ Z₂ : ℝ} (hZ₁ : Z₁ < 1) (hdisc : 2 * Y * Z₂ < (1 - Z₁) ^ 2) :
    Z₂ * radiiMin Y Z₁ Z₂ < 1 - Z₁ := by
  rw [mul_radiiMin_eq hZ₁ hdisc.le]
  linarith [Real.sqrt_pos.2 (sub_pos.2 hdisc)]

/-- When $Z_2 > 0$, $Z_1 < 1$, and $2 Y Z_2 \le (1 - Z_1)^2$, `radiiMin` coincides with the
standard quadratic root $\bigl(1 - Z_1 - \sqrt{(1 - Z_1)^2 - 2 Y Z_2}\bigr) / Z_2$. -/
theorem radiiMin_eq_div {Y Z₁ Z₂ : ℝ} (hZ₁ : Z₁ < 1) (hZ₂ : 0 < Z₂)
    (hdisc : 2 * Y * Z₂ ≤ (1 - Z₁) ^ 2) :
    radiiMin Y Z₁ Z₂ = (1 - Z₁ - Real.sqrt ((1 - Z₁) ^ 2 - 2 * Y * Z₂)) / Z₂ := by
  rw [eq_div_iff hZ₂.ne', mul_comm]
  exact mul_radiiMin_eq hZ₁ hdisc

/-- When $Z_2 > 0$, $Z_1 < 1$, and $2 Y Z_2 < (1 - Z_1)^2$, `radiiMin Y Z₁ Z₂ < (1 - Z₁) / Z₂`. -/
theorem radiiMin_lt_div {Y Z₁ Z₂ : ℝ} (hZ₁ : Z₁ < 1) (hZ₂ : 0 < Z₂)
    (hdisc : 2 * Y * Z₂ < (1 - Z₁) ^ 2) :
    radiiMin Y Z₁ Z₂ < (1 - Z₁) / Z₂ := by
  rw [lt_div_iff₀' hZ₂]; exact mul_radiiMin_lt hZ₁ hdisc

/-- `radiiMin Y Z₁ Z₂` is an exact root of `radiiPoly Y Z₁ Z₂` for every $Z_2 \in \mathbb{R}$
(including $Z_2 = 0$) whenever $Z_1 < 1$ and $2 Y Z_2 \le (1 - Z_1)^2$. -/
theorem radiiPoly_radiiMin_eq_zero {Y Z₁ Z₂ : ℝ} (hZ₁ : Z₁ < 1)
    (hdisc : 2 * Y * Z₂ ≤ (1 - Z₁) ^ 2) :
    radiiPoly Y Z₁ Z₂ (radiiMin Y Z₁ Z₂) = 0 := by
  set s := Real.sqrt ((1 - Z₁) ^ 2 - 2 * Y * Z₂)
  set d := 1 - Z₁ + s
  have hd : 0 < d := radiiMin_denom_pos hZ₁
  have hsq : s ^ 2 = (1 - Z₁) ^ 2 - 2 * Y * Z₂ := Real.sq_sqrt (sub_nonneg.2 hdisc)
  have hmul : d * radiiMin Y Z₁ Z₂ = 2 * Y := mul_div_cancel₀ _ hd.ne'
  apply mul_left_cancel₀ (sq_pos_of_pos hd).ne'
  rw [mul_zero, radiiPoly_def]
  have h_expand :
      d ^ 2 * ((1 / 2) * Z₂ * radiiMin Y Z₁ Z₂ ^ 2 - (1 - Z₁) * radiiMin Y Z₁ Z₂ + Y) =
      (1 / 2) * Z₂ * (d * radiiMin Y Z₁ Z₂) ^ 2 -
        (1 - Z₁) * d * (d * radiiMin Y Z₁ Z₂) + Y * d ^ 2 := by ring
  rw [h_expand, hmul]
  have h_ident :
      (1 / 2) * Z₂ * (2 * Y) ^ 2 - (1 - Z₁) * (1 - Z₁ + s) * (2 * Y) + Y * (1 - Z₁ + s) ^ 2 =
      Y * (s ^ 2 - ((1 - Z₁) ^ 2 - 2 * Y * Z₂)) := by ring
  change (1 / 2) * Z₂ * (2 * Y) ^ 2 - (1 - Z₁) * (1 - Z₁ + s) * (2 * Y) +
    Y * (1 - Z₁ + s) ^ 2 = 0
  rw [h_ident, hsq, sub_self, mul_zero]

/-- Exact linear-factor identity $p(r) = (r - r_{\min})(\frac{1}{2} Z_2 (r + r_{\min}) - (1 - Z_1))$
around `radiiMin` whenever $Z_1 < 1$ and $2 Y Z_2 \le (1 - Z_1)^2$. -/
theorem radiiPoly_eq_mul_sub_radiiMin {Y Z₁ Z₂ : ℝ} (hZ₁ : Z₁ < 1)
    (hdisc : 2 * Y * Z₂ ≤ (1 - Z₁) ^ 2) (r : ℝ) :
    radiiPoly Y Z₁ Z₂ r =
      (r - radiiMin Y Z₁ Z₂) * ((1 / 2) * Z₂ * (r + radiiMin Y Z₁ Z₂) - (1 - Z₁)) := by
  calc
    radiiPoly Y Z₁ Z₂ r = radiiPoly Y Z₁ Z₂ r - radiiPoly Y Z₁ Z₂ (radiiMin Y Z₁ Z₂) := by
      rw [radiiPoly_radiiMin_eq_zero hZ₁ hdisc, sub_zero]
    _ = (r - radiiMin Y Z₁ Z₂) * ((1 / 2) * Z₂ * (r + radiiMin Y Z₁ Z₂) - (1 - Z₁)) := by
      simp only [radiiPoly_def]; ring

/-- Pole-free characterization of the radii-polynomial validation inequalities (valid for all
$Z_2 \in \mathbb{R}$, including $Z_2 = 0$): under $Z_1 < 1$ and $2 Y Z_2 \le (1 - Z_1)^2$,
$p(r) \le 0 \land Z_2 r < 1 - Z_1 \iff r_{\min} \le r \land Z_2 r < 1 - Z_1$. -/
theorem radiiPoly_le_zero_and_mul_lt_iff {Y Z₁ Z₂ r : ℝ} (hZ₁ : Z₁ < 1)
    (hdisc : 2 * Y * Z₂ ≤ (1 - Z₁) ^ 2) :
    radiiPoly Y Z₁ Z₂ r ≤ 0 ∧ Z₂ * r < 1 - Z₁ ↔ radiiMin Y Z₁ Z₂ ≤ r ∧ Z₂ * r < 1 - Z₁ := by
  refine and_congr_left fun hr_lt ↦ ?_
  rw [radiiPoly_eq_mul_sub_radiiMin hZ₁ hdisc r]
  have hmul_min : Z₂ * radiiMin Y Z₁ Z₂ ≤ 1 - Z₁ := by
    rw [mul_radiiMin_eq hZ₁ hdisc]
    linarith [Real.sqrt_nonneg ((1 - Z₁) ^ 2 - 2 * Y * Z₂)]
  have hfac_neg : (1 / 2) * Z₂ * (r + radiiMin Y Z₁ Z₂) - (1 - Z₁) < 0 := by linarith
  rw [mul_nonpos_iff]
  refine ⟨?_, fun hr_ge ↦ Or.inl ⟨sub_nonneg.2 hr_ge, hfac_neg.le⟩⟩
  rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith

/-- Pole-free root-interval characterization including $0 \le r$ (valid for all $Z_2$, including
$Z_2 = 0$) when $Y \ge 0$, $Z_1 < 1$, and $2 Y Z_2 \le (1 - Z_1)^2$. -/
theorem nonneg_and_radiiPoly_le_zero_and_mul_lt_iff {Y Z₁ Z₂ r : ℝ}
    (hY : 0 ≤ Y) (hZ₁ : Z₁ < 1) (hdisc : 2 * Y * Z₂ ≤ (1 - Z₁) ^ 2) :
    0 ≤ r ∧ radiiPoly Y Z₁ Z₂ r ≤ 0 ∧ Z₂ * r < 1 - Z₁ ↔
      radiiMin Y Z₁ Z₂ ≤ r ∧ Z₂ * r < 1 - Z₁ := by
  rw [radiiPoly_le_zero_and_mul_lt_iff hZ₁ hdisc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(radiiMin_nonneg hY hZ₁).trans h.1, h⟩⟩

/-- Strict negativity of `radiiPoly` inside the contraction region $Z_2 r < 1 - Z_1$: under
$Z_1 < 1$ and $2 Y Z_2 \le (1 - Z_1)^2$, $p(r) < 0 \iff r_{\min} < r$. -/
theorem radiiPoly_neg_iff_of_mul_lt {Y Z₁ Z₂ r : ℝ} (hZ₁ : Z₁ < 1)
    (hdisc : 2 * Y * Z₂ ≤ (1 - Z₁) ^ 2) (hr : Z₂ * r < 1 - Z₁) :
    radiiPoly Y Z₁ Z₂ r < 0 ↔ radiiMin Y Z₁ Z₂ < r := by
  rw [radiiPoly_eq_mul_sub_radiiMin hZ₁ hdisc r]
  have hmul_min : Z₂ * radiiMin Y Z₁ Z₂ ≤ 1 - Z₁ := by
    rw [mul_radiiMin_eq hZ₁ hdisc]
    linarith [Real.sqrt_nonneg ((1 - Z₁) ^ 2 - 2 * Y * Z₂)]
  have hfac_neg : (1 / 2) * Z₂ * (r + radiiMin Y Z₁ Z₂) - (1 - Z₁) < 0 := by linarith
  rw [mul_neg_iff]
  refine ⟨?_, fun hr_gt ↦ Or.inl ⟨sub_pos.2 hr_gt, hfac_neg⟩⟩
  rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith

/-- Division-bound characterization of the radii-polynomial validation interval for $Z_2 > 0$:
under $Z_1 < 1$, $Z_2 > 0$, and $2 Y Z_2 \le (1 - Z_1)^2$, $p(r) \le 0$ and $Z_2 r < 1 - Z_1$ hold
if and only if $(1 - Z_1 - \sqrt{(1 - Z_1)^2 - 2 Y Z_2}) / Z_2 \le r < (1 - Z_1) / Z_2$. -/
theorem radiiPoly_le_zero_and_mul_lt_iff_div {Y Z₁ Z₂ r : ℝ}
    (hZ₁ : Z₁ < 1) (hZ₂ : 0 < Z₂) (hdisc : 2 * Y * Z₂ ≤ (1 - Z₁) ^ 2) :
    radiiPoly Y Z₁ Z₂ r ≤ 0 ∧ Z₂ * r < 1 - Z₁ ↔
      (1 - Z₁ - Real.sqrt ((1 - Z₁) ^ 2 - 2 * Y * Z₂)) / Z₂ ≤ r ∧ r < (1 - Z₁) / Z₂ := by
  rw [radiiPoly_le_zero_and_mul_lt_iff hZ₁ hdisc, radiiMin_eq_div hZ₁ hZ₂ hdisc, lt_div_iff₀' hZ₂]

/-- Division-bound characterization including $0 \le r$ for $Y \ge 0$, $Z_1 < 1$, $Z_2 > 0$, and
$2 Y Z_2 \le (1 - Z_1)^2$. -/
theorem nonneg_and_radiiPoly_le_zero_and_mul_lt_iff_div {Y Z₁ Z₂ r : ℝ}
    (hY : 0 ≤ Y) (hZ₁ : Z₁ < 1) (hZ₂ : 0 < Z₂) (hdisc : 2 * Y * Z₂ ≤ (1 - Z₁) ^ 2) :
    0 ≤ r ∧ radiiPoly Y Z₁ Z₂ r ≤ 0 ∧ Z₂ * r < 1 - Z₁ ↔
      (1 - Z₁ - Real.sqrt ((1 - Z₁) ^ 2 - 2 * Y * Z₂)) / Z₂ ≤ r ∧ r < (1 - Z₁) / Z₂ := by
  rw [nonneg_and_radiiPoly_le_zero_and_mul_lt_iff hY hZ₁ hdisc, radiiMin_eq_div hZ₁ hZ₂ hdisc,
    lt_div_iff₀' hZ₂]

/-- When $(1 - Z_1)^2 < 2 Y Z_2$ and $Z_2 > 0$, `radiiPoly Y Z₁ Z₂` is strictly positive on
$\mathbb{R}$. -/
theorem radiiPoly_pos_of_lt_two_mul_mul {Y Z₁ Z₂ : ℝ} (hZ₂ : 0 < Z₂)
    (hdisc : (1 - Z₁) ^ 2 < 2 * Y * Z₂) (r : ℝ) : 0 < radiiPoly Y Z₁ Z₂ r := by
  have hsq : 2 * Z₂ * radiiPoly Y Z₁ Z₂ r =
      (Z₂ * r - (1 - Z₁)) ^ 2 + (2 * Y * Z₂ - (1 - Z₁) ^ 2) := by rw [radiiPoly_def]; ring
  have hpos : 0 < 2 * Z₂ * radiiPoly Y Z₁ Z₂ r := by
    rw [hsq]; nlinarith [sq_nonneg (Z₂ * r - (1 - Z₁))]
  exact pos_of_mul_pos_right hpos (by positivity)

end ScalarRadiiPolynomial

/-! ### 2. Parametrized Newton Operator & Contraction on Closed Balls -/

section RadiiNewtonDefs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The *parametrized Newton operator* $T_A(x) = x - A(F(x))$ associated with a continuous linear
approximate inverse $A : Y \to_L X$ and a map $F : X \to Y$. -/
def radiiNewtonMap (A : Y →L[𝕜] X) (F : X → Y) (x : X) : X := x - A (F x)

/-- Function-level defining formula for `radiiNewtonMap`. -/
theorem radiiNewtonMap_def (A : Y →L[𝕜] X) (F : X → Y) :
    radiiNewtonMap A F = fun x ↦ x - A (F x) := rfl

@[simp, grind =]
theorem radiiNewtonMap_apply (A : Y →L[𝕜] X) (F : X → Y) (x : X) :
    radiiNewtonMap A F x = x - A (F x) := rfl

/-- When $A$ is injective, `radiiNewtonMap A F x = x` holds if and only if $F(x) = 0$. -/
theorem radiiNewtonMap_eq_self_iff {A : Y →L[𝕜] X} (hA : Injective A) {F : X → Y} {x : X} :
    radiiNewtonMap A F x = x ↔ F x = 0 := by
  rw [radiiNewtonMap_apply, sub_eq_self, map_eq_zero_iff A hA]

/-- Fixed points of `radiiNewtonMap A F` coincide with zeros of $F$ whenever $A$ is injective. -/
theorem isFixedPt_radiiNewtonMap_iff {A : Y →L[𝕜] X} (hA : Injective A) {F : X → Y} {x : X} :
    IsFixedPt (radiiNewtonMap A F) x ↔ F x = 0 :=
  radiiNewtonMap_eq_self_iff hA

/-- Fréchet derivative of `radiiNewtonMap A F` within $s$ at $x$. -/
theorem hasFDerivWithinAt_radiiNewtonMap (A : Y →L[𝕜] X) {F : X → Y} {F' : X →L[𝕜] Y}
    {s : Set X} {x : X} (hF : HasFDerivWithinAt F F' s x) :
    HasFDerivWithinAt (radiiNewtonMap A F) (ContinuousLinearMap.id 𝕜 X - A.comp F') s x :=
  (hasFDerivWithinAt_id x s).sub (A.hasFDerivAt.comp_hasFDerivWithinAt x hF)

/-- Fréchet derivative of `radiiNewtonMap A F` at $x$. -/
theorem hasFDerivAt_radiiNewtonMap (A : Y →L[𝕜] X) {F : X → Y} {F' : X →L[𝕜] Y} {x : X}
    (hF : HasFDerivAt F F' x) :
    HasFDerivAt (radiiNewtonMap A F) (ContinuousLinearMap.id 𝕜 X - A.comp F') x :=
  (hasFDerivAt_id x).sub (A.hasFDerivAt.comp x hF)

end RadiiNewtonDefs

section RadiiNewtonEstimates

variable {𝕜 : Type*} [RCLike 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Sharp quadratic Taylor remainder bound for $A \circ F$ on `closedBall x₀ r`: if $F$ has Fréchet
derivative $F'(z)$ within `closedBall x₀ r` at every $z \in \overline{B(x_0, r)}$ and
$\|A \circ (F'(z) - F'(x_0))\| \le Z_2 \|z - x_0\|$ on `closedBall x₀ r`, then every
$x \in \overline{B(x_0, r)}$ satisfies
$\|A(F(x)) - A(F(x_0)) - A(F'(x_0)(x - x_0))\| \le \frac{1}{2} Z_2 \|x - x_0\|^2$. -/
theorem norm_comp_sub_fderiv_le_half_mul_sq {A : Y →L[𝕜] X} {F : X → Y}
    {F' : X → X →L[𝕜] Y} {x₀ x : X} {Z₂ r : ℝ} (hx : x ∈ closedBall x₀ r)
    (hderiv : ∀ z ∈ closedBall x₀ r, HasFDerivWithinAt F (F' z) (closedBall x₀ r) z)
    (hZ₂ : ∀ z ∈ closedBall x₀ r, ‖A.comp (F' z - F' x₀)‖ ≤ Z₂ * ‖z - x₀‖) :
    ‖A (F x) - A (F x₀) - A (F' x₀ (x - x₀))‖ ≤ (1 / 2) * Z₂ * ‖x - x₀‖ ^ 2 := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
  have hr : 0 ≤ r := dist_nonneg.trans (mem_closedBall.1 hx)
  set g : ℝ → X := (AffineMap.lineMap x₀ x : ℝ → X)
  have hseg : MapsTo g (Icc (0 : ℝ) 1) (closedBall x₀ r) :=
    (convex_closedBall x₀ r).mapsTo_lineMap (mem_closedBall_self hr) hx
  let ψ : ℝ → X := fun t ↦ A (F (g t)) - A (F x₀) - t • A (F' x₀ (x - x₀))
  let ψ' : ℝ → X := fun t ↦ (A.comp (F' (g t) - F' x₀)) (x - x₀)
  have hψderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' t) (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hAF : HasFDerivWithinAt (fun z ↦ A (F z)) (A.comp (F' (g t))) (closedBall x₀ r) (g t) :=
      A.hasFDerivAt.comp_hasFDerivWithinAt (g t) (hderiv (g t) (hseg ht))
    have h1 : HasDerivWithinAt (fun τ : ℝ ↦ A (F (g τ))) (A (F' (g t) (x - x₀)))
        (Icc (0 : ℝ) 1) t := by
      simpa [Function.comp_def] using
        (HasFDerivWithinAt.restrictScalars ℝ hAF).comp_hasDerivWithinAt
          t AffineMap.hasDerivWithinAt_lineMap hseg
    have h3 : HasDerivWithinAt (fun τ : ℝ ↦ τ • A (F' x₀ (x - x₀))) (A (F' x₀ (x - x₀)))
        (Icc (0 : ℝ) 1) t := by
      simpa using (hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).smul_const (A (F' x₀ (x - x₀)))
    convert (h1.sub_const (A (F x₀))).sub h3 using 1
    simp [ψ']
  have hψcont : ContinuousOn ψ (Icc (0 : ℝ) 1) := fun t ht ↦ (hψderiv t ht).continuousWithinAt
  have hψright : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' t) (Ici t) t := fun t ht ↦
    (hψderiv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  let B : ℝ → ℝ := fun t ↦ (1 / 2) * Z₂ * ‖x - x₀‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ Z₂ * ‖x - x₀‖ ^ 2 * t
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    convert (hasDerivAt_pow 2 t).const_mul ((1 / 2) * Z₂ * ‖x - x₀‖ ^ 2) using 1
    simp only [B']; ring
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖ψ' t‖ ≤ B' t := by
    intro t ht
    have hgt_sub : g t - x₀ = t • (x - x₀) := by simp [g, AffineMap.lineMap_apply_module']
    have hgt_norm : ‖g t - x₀‖ = t * ‖x - x₀‖ := by
      rw [hgt_sub, norm_smul, Real.norm_of_nonneg ht.1]
    calc
      ‖ψ' t‖ ≤ ‖A.comp (F' (g t) - F' x₀)‖ * ‖x - x₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Z₂ * ‖g t - x₀‖) * ‖x - x₀‖ :=
        mul_le_mul_of_nonneg_right (hZ₂ (g t) (hseg (Ico_subset_Icc_self ht))) (norm_nonneg _)
      _ = B' t := by rw [hgt_norm]; simp only [B']; ring
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    hψcont hψright (by simp [ψ, g, B]) hB hbound (right_mem_Icc.2 zero_le_one)
  simpa [ψ, g, B] using h1

/-- Sharp $\frac{1}{2}$ quadratic bound for `radiiNewtonMap A F` on `closedBall x₀ r`: every
$x \in \overline{B(x_0, r)}$ satisfies
$\|T_A(x) - x_0\| \le Y_0 + Z_1 \|x - x_0\| + \frac{1}{2} Z_2 \|x - x_0\|^2$. -/
theorem norm_radiiNewtonMap_sub_le {A : Y →L[𝕜] X} {F : X → Y}
    {F' : X → X →L[𝕜] Y} {x₀ x : X} {Y₀ Z₁ Z₂ r : ℝ}
    (hderiv : ∀ z ∈ closedBall x₀ r, HasFDerivWithinAt F (F' z) (closedBall x₀ r) z)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀) (hZ₁ : ‖ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)‖ ≤ Z₁)
    (hZ₂ : ∀ z ∈ closedBall x₀ r, ‖A.comp (F' z - F' x₀)‖ ≤ Z₂ * ‖z - x₀‖)
    (hx : x ∈ closedBall x₀ r) :
    ‖radiiNewtonMap A F x - x₀‖ ≤ Y₀ + Z₁ * ‖x - x₀‖ + (1 / 2) * Z₂ * ‖x - x₀‖ ^ 2 := by
  have hrem := norm_comp_sub_fderiv_le_half_mul_sq hx hderiv hZ₂
  have hlin : ‖(ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)) (x - x₀)‖ ≤ Z₁ * ‖x - x₀‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hZ₁ (norm_nonneg _))
  have hdecomp : radiiNewtonMap A F x - x₀ =
      -A (F x₀) + (ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)) (x - x₀) -
        (A (F x) - A (F x₀) - A (F' x₀ (x - x₀))) := by
    simp only [radiiNewtonMap_apply, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]; abel
  calc
    ‖radiiNewtonMap A F x - x₀‖
      = ‖-A (F x₀) + (ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)) (x - x₀) -
          (A (F x) - A (F x₀) - A (F' x₀ (x - x₀)))‖ := by rw [hdecomp]
    _ ≤ ‖-A (F x₀) + (ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)) (x - x₀)‖ +
          ‖A (F x) - A (F x₀) - A (F' x₀ (x - x₀))‖ := norm_sub_le _ _
    _ ≤ ‖-A (F x₀)‖ + ‖(ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)) (x - x₀)‖ +
          ‖A (F x) - A (F x₀) - A (F' x₀ (x - x₀))‖ := by
        linarith [norm_add_le (-A (F x₀))
          ((ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)) (x - x₀))]
    _ = ‖A (F x₀)‖ + ‖(ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)) (x - x₀)‖ +
          ‖A (F x) - A (F x₀) - A (F' x₀ (x - x₀))‖ := by rw [norm_neg]
    _ ≤ Y₀ + Z₁ * ‖x - x₀‖ + (1 / 2) * Z₂ * ‖x - x₀‖ ^ 2 := by linarith

/-- Closed-ball self-mapping property: when `radiiPoly Y₀ Z₁ Z₂ r ≤ 0` and $Z_2 \ge 0$,
`radiiNewtonMap A F` maps `closedBall x₀ r` into itself. -/
theorem mapsTo_radiiNewtonMap_closedBall {A : Y →L[𝕜] X} {F : X → Y}
    {F' : X → X →L[𝕜] Y} {x₀ : X} {Y₀ Z₁ Z₂ r : ℝ}
    (hderiv : ∀ z ∈ closedBall x₀ r, HasFDerivWithinAt F (F' z) (closedBall x₀ r) z)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀) (hZ₁ : ‖ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)‖ ≤ Z₁)
    (hZ₂nonneg : 0 ≤ Z₂)
    (hZ₂ : ∀ z ∈ closedBall x₀ r, ‖A.comp (F' z - F' x₀)‖ ≤ Z₂ * ‖z - x₀‖)
    (hpoly : radiiPoly Y₀ Z₁ Z₂ r ≤ 0) :
    MapsTo (radiiNewtonMap A F) (closedBall x₀ r) (closedBall x₀ r) := by
  intro x hx
  have hxr : ‖x - x₀‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hx
  have hstep := norm_radiiNewtonMap_sub_le hderiv hY₀ hZ₁ hZ₂ hx
  rw [mem_closedBall, dist_eq_norm]
  rw [radiiPoly_def] at hpoly
  have hlin_le : Z₁ * ‖x - x₀‖ ≤ Z₁ * r :=
    mul_le_mul_of_nonneg_left hxr ((norm_nonneg _).trans hZ₁)
  have hquad_le : (1 / 2) * Z₂ * ‖x - x₀‖ ^ 2 ≤ (1 / 2) * Z₂ * r ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxr 2) (by positivity)
  linarith

/-- Strict open-ball mapping property: when `radiiPoly Y₀ Z₁ Z₂ r < 0` and $Z_2 \ge 0$,
`radiiNewtonMap A F` maps `closedBall x₀ r` strictly into `ball x₀ r`. -/
theorem mapsTo_radiiNewtonMap_ball_of_neg {A : Y →L[𝕜] X} {F : X → Y}
    {F' : X → X →L[𝕜] Y} {x₀ : X} {Y₀ Z₁ Z₂ r : ℝ}
    (hderiv : ∀ z ∈ closedBall x₀ r, HasFDerivWithinAt F (F' z) (closedBall x₀ r) z)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀) (hZ₁ : ‖ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)‖ ≤ Z₁)
    (hZ₂nonneg : 0 ≤ Z₂)
    (hZ₂ : ∀ z ∈ closedBall x₀ r, ‖A.comp (F' z - F' x₀)‖ ≤ Z₂ * ‖z - x₀‖)
    (hpoly : radiiPoly Y₀ Z₁ Z₂ r < 0) :
    MapsTo (radiiNewtonMap A F) (closedBall x₀ r) (ball x₀ r) := by
  intro x hx
  have hxr : ‖x - x₀‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hx
  have hstep := norm_radiiNewtonMap_sub_le hderiv hY₀ hZ₁ hZ₂ hx
  rw [mem_ball, dist_eq_norm]
  rw [radiiPoly_def] at hpoly
  have hlin_le : Z₁ * ‖x - x₀‖ ≤ Z₁ * r :=
    mul_le_mul_of_nonneg_left hxr ((norm_nonneg _).trans hZ₁)
  have hquad_le : (1 / 2) * Z₂ * ‖x - x₀‖ ^ 2 ≤ (1 / 2) * Z₂ * r ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxr 2) (by positivity)
  linarith

/-- Pointwise operator-norm bound on $\mathrm{id}_X - A \circ F'(x)$ across `closedBall x₀ r`. -/
theorem norm_id_sub_comp_fderiv_le {A : Y →L[𝕜] X} {F' : X → X →L[𝕜] Y} {x₀ x : X} {Z₁ Z₂ r : ℝ}
    (hZ₁ : ‖ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)‖ ≤ Z₁) (hZ₂nonneg : 0 ≤ Z₂)
    (hZ₂ : ∀ z ∈ closedBall x₀ r, ‖A.comp (F' z - F' x₀)‖ ≤ Z₂ * ‖z - x₀‖)
    (hx : x ∈ closedBall x₀ r) :
    ‖ContinuousLinearMap.id 𝕜 X - A.comp (F' x)‖ ≤ Z₁ + Z₂ * r := by
  have hxr : ‖x - x₀‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hx
  have hsplit : ContinuousLinearMap.id 𝕜 X - A.comp (F' x) =
      (ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)) - A.comp (F' x - F' x₀) := by
    ext v; simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, map_sub]; abel
  calc
    ‖ContinuousLinearMap.id 𝕜 X - A.comp (F' x)‖
      = ‖(ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)) - A.comp (F' x - F' x₀)‖ := by rw [hsplit]
    _ ≤ ‖ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)‖ + ‖A.comp (F' x - F' x₀)‖ := norm_sub_le _ _
    _ ≤ Z₁ + Z₂ * ‖x - x₀‖ := add_le_add hZ₁ (hZ₂ x hx)
    _ ≤ Z₁ + Z₂ * r := add_le_add_right (mul_le_mul_of_nonneg_left hxr hZ₂nonneg) Z₁

/-- Mean-value Lipschitz estimate for `radiiNewtonMap A F` on `closedBall x₀ r` with constant
$Z_1 + Z_2 r$. -/
theorem norm_radiiNewtonMap_sub_radiiNewtonMap_le {A : Y →L[𝕜] X} {F : X → Y}
    {F' : X → X →L[𝕜] Y} {x₀ x₁ x₂ : X} {Z₁ Z₂ r : ℝ}
    (hderiv : ∀ z ∈ closedBall x₀ r, HasFDerivWithinAt F (F' z) (closedBall x₀ r) z)
    (hZ₁ : ‖ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)‖ ≤ Z₁) (hZ₂nonneg : 0 ≤ Z₂)
    (hZ₂ : ∀ z ∈ closedBall x₀ r, ‖A.comp (F' z - F' x₀)‖ ≤ Z₂ * ‖z - x₀‖)
    (hx₁ : x₁ ∈ closedBall x₀ r) (hx₂ : x₂ ∈ closedBall x₀ r) :
    ‖radiiNewtonMap A F x₁ - radiiNewtonMap A F x₂‖ ≤ (Z₁ + Z₂ * r) * ‖x₁ - x₂‖ := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  exact (convex_closedBall x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ hasFDerivWithinAt_radiiNewtonMap A (hderiv z hz))
    (fun z hz ↦ norm_id_sub_comp_fderiv_le hZ₁ hZ₂nonneg hZ₂ hz) hx₂ hx₁

/-- `LipschitzOnWith` bound for `radiiNewtonMap A F` on `closedBall x₀ r`. -/
theorem lipschitzOnWith_radiiNewtonMap_closedBall {A : Y →L[𝕜] X} {F : X → Y}
    {F' : X → X →L[𝕜] Y} {x₀ : X} {Z₁ Z₂ r : ℝ} (hr : 0 ≤ r)
    (hderiv : ∀ z ∈ closedBall x₀ r, HasFDerivWithinAt F (F' z) (closedBall x₀ r) z)
    (hZ₁ : ‖ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)‖ ≤ Z₁) (hZ₂nonneg : 0 ≤ Z₂)
    (hZ₂ : ∀ z ∈ closedBall x₀ r, ‖A.comp (F' z - F' x₀)‖ ≤ Z₂ * ‖z - x₀‖) :
    LipschitzOnWith ⟨Z₁ + Z₂ * r, add_nonneg ((norm_nonneg _).trans hZ₁) (by positivity)⟩
      (radiiNewtonMap A F) (closedBall x₀ r) := by
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_radiiNewtonMap_sub_radiiNewtonMap_le hderiv hZ₁ hZ₂nonneg hZ₂ hx₁ hx₂

/-- When `radiiPoly Y₀ Z₁ Z₂ r ≤ 0` and $Z_2 r < 1 - Z_1$, the restriction of `radiiNewtonMap A F`
to `closedBall x₀ r` is a Banach contraction with constant $Z_1 + Z_2 r < 1$. -/
theorem contractingWith_radiiNewtonMap_closedBall {A : Y →L[𝕜] X} {F : X → Y}
    {F' : X → X →L[𝕜] Y} {x₀ : X} {Y₀ Z₁ Z₂ r : ℝ} (hr : 0 ≤ r)
    (hderiv : ∀ z ∈ closedBall x₀ r, HasFDerivWithinAt F (F' z) (closedBall x₀ r) z)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀) (hZ₁ : ‖ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)‖ ≤ Z₁)
    (hZ₂nonneg : 0 ≤ Z₂)
    (hZ₂ : ∀ z ∈ closedBall x₀ r, ‖A.comp (F' z - F' x₀)‖ ≤ Z₂ * ‖z - x₀‖)
    (hpoly : radiiPoly Y₀ Z₁ Z₂ r ≤ 0) (hcontr : Z₂ * r < 1 - Z₁) :
    ContractingWith ⟨Z₁ + Z₂ * r, add_nonneg ((norm_nonneg _).trans hZ₁) (by positivity)⟩
      ((mapsTo_radiiNewtonMap_closedBall hderiv hY₀ hZ₁ hZ₂nonneg hZ₂ hpoly).restrict
        (radiiNewtonMap A F) (closedBall x₀ r) (closedBall x₀ r)) := by
  have hlip := lipschitzOnWith_radiiNewtonMap_closedBall hr hderiv hZ₁ hZ₂nonneg hZ₂
  refine ⟨?_, hlip.mapsToRestrict
    (mapsTo_radiiNewtonMap_closedBall hderiv hY₀ hZ₁ hZ₂nonneg hZ₂ hpoly)⟩
  change Z₁ + Z₂ * r < 1; linarith

end RadiiNewtonEstimates

/-! ### 3. Main Radii-Polynomial Newton–Kantorovich Theorems -/

section MainRadiiPolynomialTheorems

variable {𝕜 : Type*} [RCLike 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- General radii-polynomial existence and uniqueness theorem on `closedBall x₀ r` formulated in
terms of `HasFDerivWithinAt`, `radiiPoly Y₀ Z₁ Z₂ r ≤ 0`, and $Z_2 r < 1 - Z_1$. -/
theorem existsUnique_zero_of_hasFDerivWithinAt_radiiPoly {A : Y →L[𝕜] X} {F : X → Y}
    {F' : X → X →L[𝕜] Y} {x₀ : X} {Y₀ Z₁ Z₂ r : ℝ} (hA : Injective A) (hr : 0 ≤ r)
    (hderiv : ∀ z ∈ closedBall x₀ r, HasFDerivWithinAt F (F' z) (closedBall x₀ r) z)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀) (hZ₁ : ‖ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)‖ ≤ Z₁)
    (hZ₂nonneg : 0 ≤ Z₂)
    (hZ₂ : ∀ z ∈ closedBall x₀ r, ‖A.comp (F' z - F' x₀)‖ ≤ Z₂ * ‖z - x₀‖)
    (hpoly : radiiPoly Y₀ Z₁ Z₂ r ≤ 0) (hcontr : Z₂ * r < 1 - Z₁) :
    ∃! x, x ∈ closedBall x₀ r ∧ F x = 0 := by
  have hmaps := mapsTo_radiiNewtonMap_closedBall hderiv hY₀ hZ₁ hZ₂nonneg hZ₂ hpoly
  have hK := contractingWith_radiiNewtonMap_closedBall
    hr hderiv hY₀ hZ₁ hZ₂nonneg hZ₂ hpoly hcontr
  obtain ⟨xStar, hxStar_mem, hxStar_fix, -, -⟩ :=
    hK.exists_fixedPoint' isClosed_closedBall.isComplete hmaps (mem_closedBall_self hr)
      (edist_ne_top _ _)
  refine ⟨xStar, ⟨hxStar_mem, (isFixedPt_radiiNewtonMap_iff hA).1 hxStar_fix⟩, ?_⟩
  rintro x ⟨hx_mem, hFx⟩
  have hx_fix : radiiNewtonMap A F x = x := (radiiNewtonMap_eq_self_iff hA).2 hFx
  have hxStar_eq : radiiNewtonMap A F xStar = xStar := hxStar_fix
  have hdist :=
    norm_radiiNewtonMap_sub_radiiNewtonMap_le hderiv hZ₁ hZ₂nonneg hZ₂ hx_mem hxStar_mem
  rw [hx_fix, hxStar_eq] at hdist
  have hlt : Z₁ + Z₂ * r < 1 := by linarith
  have hzero : ‖x - xStar‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (x - xStar)]) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 hzero)

/-- Pole-free `HasFDerivWithinAt` radii-polynomial theorem on `closedBall x₀ r` for all $Z_2 \ge 0$
(including $Z_2 = 0$), parameterized by `radiiMin Y₀ Z₁ Z₂ ≤ r` and $Z_2 r < 1 - Z_1$. -/
theorem existsUnique_zero_of_hasFDerivWithinAt_radiiMin {A : Y →L[𝕜] X} {F : X → Y}
    {F' : X → X →L[𝕜] Y} {x₀ : X} {Y₀ Z₁ Z₂ r : ℝ} (hA : Injective A)
    (hderiv : ∀ z ∈ closedBall x₀ r, HasFDerivWithinAt F (F' z) (closedBall x₀ r) z)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀) (hZ₁ : ‖ContinuousLinearMap.id 𝕜 X - A.comp (F' x₀)‖ ≤ Z₁)
    (hZ₂nonneg : 0 ≤ Z₂)
    (hZ₂ : ∀ z ∈ closedBall x₀ r, ‖A.comp (F' z - F' x₀)‖ ≤ Z₂ * ‖z - x₀‖)
    (hZ₁lt : Z₁ < 1) (hdisc : 2 * Y₀ * Z₂ ≤ (1 - Z₁) ^ 2)
    (hr_min : radiiMin Y₀ Z₁ Z₂ ≤ r) (hcontr : Z₂ * r < 1 - Z₁) :
    ∃! x, x ∈ closedBall x₀ r ∧ F x = 0 := by
  obtain ⟨hr, hpoly, _⟩ := (nonneg_and_radiiPoly_le_zero_and_mul_lt_iff
    ((norm_nonneg _).trans hY₀) hZ₁lt hdisc).2 ⟨hr_min, hcontr⟩
  exact existsUnique_zero_of_hasFDerivWithinAt_radiiPoly
    hA hr hderiv hY₀ hZ₁ hZ₂nonneg hZ₂ hpoly hcontr

omit [CompleteSpace X] in
/-- Every closed ball of strictly positive radius $r > 0$ in a normed space over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ satisfies `UniqueDiffOn 𝕜 (closedBall x₀ r)`. -/
theorem uniqueDiffOn_closedBall_of_pos (x₀ : X) {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn 𝕜 (closedBall x₀ r) := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  exact uniqueDiffOn_convex_of_isRCLikeNormedField (convex_closedBall x₀ r)
    ⟨x₀, interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hr)⟩

/-- Local `ContDiffOn` pole-free radii-polynomial Newton–Kantorovich theorem on `closedBall x₀ r`,
valid for all $Z_2 \ge 0$ (including $Z_2 = 0$) with $Z_1 < 1$, $2 Y_0 Z_2 < (1 - Z_1)^2$,
`radiiMin Y₀ Z₁ Z₂ ≤ r`, and $Z_2 r < 1 - Z_1$. -/
theorem existsUnique_zero_of_contDiffOn_radiiMin {A : Y →L[𝕜] X} {F : X → Y}
    {x₀ : X} {Y₀ Z₁ Z₂ r : ℝ} (hF : ContDiffOn 𝕜 1 F (closedBall x₀ r)) (hA : Injective A)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀)
    (hZ₁ : ‖ContinuousLinearMap.id 𝕜 X - A.comp (fderivWithin 𝕜 F (closedBall x₀ r) x₀)‖ ≤ Z₁)
    (hZ₂nonneg : 0 ≤ Z₂)
    (hZ₂ : ∀ z ∈ closedBall x₀ r,
      ‖A.comp (fderivWithin 𝕜 F (closedBall x₀ r) z -
        fderivWithin 𝕜 F (closedBall x₀ r) x₀)‖ ≤ Z₂ * ‖z - x₀‖)
    (hZ₁lt : Z₁ < 1) (hdisc : 2 * Y₀ * Z₂ < (1 - Z₁) ^ 2)
    (hr_min : radiiMin Y₀ Z₁ Z₂ ≤ r) (hcontr : Z₂ * r < 1 - Z₁) :
    ∃! x, x ∈ closedBall x₀ r ∧ F x = 0 := by
  have hY₀nonneg : 0 ≤ Y₀ := (norm_nonneg _).trans hY₀
  have hr_nonneg : 0 ≤ r := (radiiMin_nonneg hY₀nonneg hZ₁lt).trans hr_min
  rcases eq_or_lt_of_le hr_nonneg with rfl | hr_pos
  · have hmin_zero : radiiMin Y₀ Z₁ Z₂ ≤ 0 := hr_min
    have hd_pos := radiiMin_denom_pos (Y := Y₀) (Z₂ := Z₂) hZ₁lt
    rw [radiiMin_def, div_nonpos_iff] at hmin_zero
    have hY₀zero : Y₀ = 0 := by rcases hmin_zero with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
    have hF0 : F x₀ = 0 := (map_eq_zero_iff A hA).1 (norm_le_zero_iff.1 (hY₀.trans hY₀zero.le))
    exact ⟨x₀, ⟨mem_closedBall_self le_rfl, hF0⟩, fun x ⟨hx, _⟩ ↦ by simpa using hx⟩
  · exact existsUnique_zero_of_hasFDerivWithinAt_radiiMin hA
      (fun z hz ↦ (hF.differentiableOn_one z hz).hasFDerivWithinAt)
      hY₀ hZ₁ hZ₂nonneg hZ₂ hZ₁lt hdisc.le hr_min hcontr

/-- Global $C^1$ pole-free radii-polynomial Newton–Kantorovich theorem with extended-real domain
radius $r^* \in (0, \infty]$ (covering finite radii and $r^* = \top$), valid for all $Z_2 \ge 0$. -/
theorem existsUnique_zero_of_contDiff_radiiMin {A : Y →L[𝕜] X} {F : X → Y}
    {x₀ : X} {Y₀ Z₁ Z₂ r : ℝ} {rStar : ℝ≥0∞} (hF : ContDiff 𝕜 1 F) (hA : Injective A)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀) (hZ₁ : ‖ContinuousLinearMap.id 𝕜 X - A.comp (fderiv 𝕜 F x₀)‖ ≤ Z₁)
    (hZ₂nonneg : 0 ≤ Z₂)
    (hZ₂ : ∀ x : X, ENNReal.ofReal ‖x - x₀‖ ≤ rStar →
      ‖A.comp (fderiv 𝕜 F x - fderiv 𝕜 F x₀)‖ ≤ Z₂ * ‖x - x₀‖)
    (hZ₁lt : Z₁ < 1) (hdisc : 2 * Y₀ * Z₂ < (1 - Z₁) ^ 2)
    (hr_min : radiiMin Y₀ Z₁ Z₂ ≤ r) (hcontr : Z₂ * r < 1 - Z₁)
    (hr_star : ENNReal.ofReal r ≤ rStar) :
    ∃! x, x ∈ closedBall x₀ r ∧ F x = 0 := by
  refine existsUnique_zero_of_hasFDerivWithinAt_radiiMin hA
    (fun z _ ↦ (hF.differentiable_one z).hasFDerivAt.hasFDerivWithinAt) hY₀ hZ₁ hZ₂nonneg ?_
    hZ₁lt hdisc.le hr_min hcontr
  intro z hz
  have hzr : ‖z - x₀‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hz
  exact hZ₂ z ((ENNReal.ofReal_le_ofReal hzr).trans hr_star)

/-- Global $C^1$ division-bound radii-polynomial Newton–Kantorovich theorem for $Z_2 > 0$ and
$r^* \in (0, \infty]$: whenever $Z_1 < 1$, $2 Y_0 Z_2 < (1 - Z_1)^2$,
$(1 - Z_1 - \sqrt{(1 - Z_1)^2 - 2 Y_0 Z_2}) / Z_2 \le r$, and
$\mathrm{ofReal}(r) < \min(\mathrm{ofReal}((1 - Z_1) / Z_2), r^*)$, $F$ has a unique zero in
`closedBall x₀ r`. -/
theorem existsUnique_zero_of_contDiff_radiiDiv {A : Y →L[𝕜] X} {F : X → Y}
    {x₀ : X} {Y₀ Z₁ Z₂ r : ℝ} {rStar : ℝ≥0∞} (hF : ContDiff 𝕜 1 F) (hA : Injective A)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀) (hZ₁ : ‖ContinuousLinearMap.id 𝕜 X - A.comp (fderiv 𝕜 F x₀)‖ ≤ Z₁)
    (hZ₂pos : 0 < Z₂)
    (hZ₂ : ∀ x : X, ENNReal.ofReal ‖x - x₀‖ ≤ rStar →
      ‖A.comp (fderiv 𝕜 F x - fderiv 𝕜 F x₀)‖ ≤ Z₂ * ‖x - x₀‖)
    (hZ₁lt : Z₁ < 1) (hdisc : 2 * Y₀ * Z₂ < (1 - Z₁) ^ 2)
    (hr_low : (1 - Z₁ - Real.sqrt ((1 - Z₁) ^ 2 - 2 * Y₀ * Z₂)) / Z₂ ≤ r)
    (hr_high : ENNReal.ofReal r < min (ENNReal.ofReal ((1 - Z₁) / Z₂)) rStar) :
    ∃! x, x ∈ closedBall x₀ r ∧ F x = 0 := by
  have hr_min : radiiMin Y₀ Z₁ Z₂ ≤ r := by rwa [radiiMin_eq_div hZ₁lt hZ₂pos hdisc.le]
  have hr_lt_div : r < (1 - Z₁) / Z₂ :=
    (ENNReal.ofReal_lt_ofReal_iff (div_pos (sub_pos.2 hZ₁lt) hZ₂pos)).1 (lt_min_iff.1 hr_high).1
  exact existsUnique_zero_of_contDiff_radiiMin hF hA hY₀ hZ₁ hZ₂pos.le hZ₂ hZ₁lt hdisc
    hr_min ((lt_div_iff₀' hZ₂pos).1 hr_lt_div) (lt_min_iff.1 hr_high).2.le

/-- Minimal-radius localization and maximal open-ball uniqueness for $Z_2 > 0$ and
$r^* \in (0, \infty]$: assuming $\mathrm{ofReal}(r_{\min}) \le r^*$ (automatic when $r^* = \top$),
there exists $x^* \in \overline{B(x_0, r_{\min})}$ with $F(x^*) = 0$, unique among all $x \in X$
satisfying $\mathrm{ofReal}(\|x - x_0\|) < \min(\mathrm{ofReal}((1 - Z_1) / Z_2), r^*)$. -/
theorem exists_zero_closedBall_radiiMin_and_unique_of_lt_min {A : Y →L[𝕜] X} {F : X → Y}
    {x₀ : X} {Y₀ Z₁ Z₂ : ℝ} {rStar : ℝ≥0∞} (hF : ContDiff 𝕜 1 F) (hA : Injective A)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀) (hZ₁ : ‖ContinuousLinearMap.id 𝕜 X - A.comp (fderiv 𝕜 F x₀)‖ ≤ Z₁)
    (hZ₂pos : 0 < Z₂)
    (hZ₂ : ∀ x : X, ENNReal.ofReal ‖x - x₀‖ ≤ rStar →
      ‖A.comp (fderiv 𝕜 F x - fderiv 𝕜 F x₀)‖ ≤ Z₂ * ‖x - x₀‖)
    (hZ₁lt : Z₁ < 1) (hdisc : 2 * Y₀ * Z₂ < (1 - Z₁) ^ 2)
    (hrStar : ENNReal.ofReal (radiiMin Y₀ Z₁ Z₂) ≤ rStar) :
    ∃ xStar ∈ closedBall x₀ (radiiMin Y₀ Z₁ Z₂), F xStar = 0 ∧
      ∀ x : X, ENNReal.ofReal ‖x - x₀‖ < min (ENNReal.ofReal ((1 - Z₁) / Z₂)) rStar →
        F x = 0 → x = xStar := by
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_zero⟩, -⟩ :=
    existsUnique_zero_of_contDiff_radiiMin hF hA hY₀ hZ₁ hZ₂pos.le hZ₂ hZ₁lt hdisc
      le_rfl (mul_radiiMin_lt hZ₁lt hdisc) hrStar
  refine ⟨xStar, hxStar_mem, hxStar_zero, fun x hx_lt hFx ↦ ?_⟩
  set r' := max (radiiMin Y₀ Z₁ Z₂) ‖x - x₀‖
  have hrmin' : radiiMin Y₀ Z₁ Z₂ ≤ r' := le_max_left _ _
  have hx_lt_div : ‖x - x₀‖ < (1 - Z₁) / Z₂ :=
    (ENNReal.ofReal_lt_ofReal_iff (div_pos (sub_pos.2 hZ₁lt) hZ₂pos)).1 (lt_min_iff.1 hx_lt).1
  have hrcontr' : Z₂ * r' < 1 - Z₁ :=
    (lt_div_iff₀' hZ₂pos).1 (max_lt (radiiMin_lt_div hZ₁lt hZ₂pos hdisc) hx_lt_div)
  have hrstar' : ENNReal.ofReal r' ≤ rStar := by
    rw [ENNReal.ofReal_max]; exact max_le hrStar (lt_min_iff.1 hx_lt).2.le
  obtain ⟨z, -, hz_uniq⟩ := existsUnique_zero_of_contDiff_radiiMin hF hA hY₀ hZ₁ hZ₂pos.le hZ₂
    hZ₁lt hdisc hrmin' hrcontr' hrstar'
  have hx_eq : x = z := hz_uniq x ⟨by simp [r', mem_closedBall, dist_eq_norm], hFx⟩
  have hxStar_eq : xStar = z :=
    hz_uniq xStar ⟨closedBall_subset_closedBall hrmin' hxStar_mem, hxStar_zero⟩
  exact hx_eq.trans hxStar_eq.symm

/-- Pole-free global ($r^* = +\infty$) minimal-radius localization and uniqueness theorem, valid
for all $Z_2 \ge 0$ (including $Z_2 = 0$, where uniqueness holds on all of $X$). -/
theorem exists_zero_closedBall_radiiMin_and_unique_of_mul_lt {A : Y →L[𝕜] X} {F : X → Y}
    {x₀ : X} {Y₀ Z₁ Z₂ : ℝ} (hF : ContDiff 𝕜 1 F) (hA : Injective A)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀) (hZ₁ : ‖ContinuousLinearMap.id 𝕜 X - A.comp (fderiv 𝕜 F x₀)‖ ≤ Z₁)
    (hZ₂nonneg : 0 ≤ Z₂)
    (hZ₂ : ∀ x : X, ‖A.comp (fderiv 𝕜 F x - fderiv 𝕜 F x₀)‖ ≤ Z₂ * ‖x - x₀‖)
    (hZ₁lt : Z₁ < 1) (hdisc : 2 * Y₀ * Z₂ < (1 - Z₁) ^ 2) :
    ∃ xStar ∈ closedBall x₀ (radiiMin Y₀ Z₁ Z₂), F xStar = 0 ∧
      ∀ x : X, Z₂ * ‖x - x₀‖ < 1 - Z₁ → F x = 0 → x = xStar := by
  have hZ₂' : ∀ x : X, ENNReal.ofReal ‖x - x₀‖ ≤ (⊤ : ℝ≥0∞) →
      ‖A.comp (fderiv 𝕜 F x - fderiv 𝕜 F x₀)‖ ≤ Z₂ * ‖x - x₀‖ := fun x _ ↦ hZ₂ x
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_zero⟩, -⟩ :=
    existsUnique_zero_of_contDiff_radiiMin hF hA hY₀ hZ₁ hZ₂nonneg hZ₂' hZ₁lt hdisc
      le_rfl (mul_radiiMin_lt hZ₁lt hdisc) le_top
  refine ⟨xStar, hxStar_mem, hxStar_zero, fun x hx_mul hFx ↦ ?_⟩
  set r' := max (radiiMin Y₀ Z₁ Z₂) ‖x - x₀‖
  have hrmin' : radiiMin Y₀ Z₁ Z₂ ≤ r' := le_max_left _ _
  have hrcontr' : Z₂ * r' < 1 - Z₁ := by
    rcases max_choice (radiiMin Y₀ Z₁ Z₂) ‖x - x₀‖ with hr' | hr'
    · rw [show r' = radiiMin Y₀ Z₁ Z₂ from hr']; exact mul_radiiMin_lt hZ₁lt hdisc
    · rw [show r' = ‖x - x₀‖ from hr']; exact hx_mul
  obtain ⟨z, -, hz_uniq⟩ := existsUnique_zero_of_contDiff_radiiMin hF hA hY₀ hZ₁ hZ₂nonneg hZ₂'
    hZ₁lt hdisc hrmin' hrcontr' le_top
  have hx_eq : x = z := hz_uniq x ⟨by simp [r', mem_closedBall, dist_eq_norm], hFx⟩
  have hxStar_eq : xStar = z :=
    hz_uniq xStar ⟨closedBall_subset_closedBall hrmin' hxStar_mem, hxStar_zero⟩
  exact hx_eq.trans hxStar_eq.symm

end MainRadiiPolynomialTheorems

end RadiiPolynomial

/-! ### 4. Block Finite-Rank Commutative-Ring + Tail Injectivity Criterion (Orzech + Neumann) -/

section NeumannAndOrzechInjectivity

namespace ContinuousLinearMap

section NeumannInvertibility

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- Neumann-series continuous linear equivalence on a Banach space $X$: any $B : X \to_L X$
satisfying $\|\mathrm{id}_X - B\| < 1$ is a topological linear automorphism `X ≃L[𝕜] X`. -/
def equivOfNormIdSubLtOne (B : X →L[𝕜] X) (hB : ‖ContinuousLinearMap.id 𝕜 X - B‖ < 1) :
    X ≃L[𝕜] X :=
  ContinuousLinearEquiv.unitsEquiv 𝕜 X (Units.oneSub (1 - B) hB)

@[simp, grind =]
theorem equivOfNormIdSubLtOne_apply (B : X →L[𝕜] X)
    (hB : ‖ContinuousLinearMap.id 𝕜 X - B‖ < 1) (x : X) :
    equivOfNormIdSubLtOne B hB x = B x := by simp [equivOfNormIdSubLtOne]

/-- In any Banach space $X$, if $B : X \to_L X$ satisfies $\|\mathrm{id}_X - B\| < 1$, then $B$ is
bijective. -/
theorem bijective_of_norm_id_sub_lt_one {B : X →L[𝕜] X}
    (hB : ‖ContinuousLinearMap.id 𝕜 X - B‖ < 1) : Bijective B := by
  have heq : (equivOfNormIdSubLtOne B hB : X → X) = B := funext (equivOfNormIdSubLtOne_apply B hB)
  exact heq ▸ (equivOfNormIdSubLtOne B hB).bijective

/-- If $B : X \to_L X$ on a Banach space $X$ satisfies $\|\mathrm{id}_X - B\| < 1$ and
$\mathrm{range}(B) \subseteq \mathrm{range}(A)$, then $A : Y \to X$ is surjective. -/
theorem surjective_of_norm_id_sub_lt_one_of_range_subset {Y : Type*} {A : Y → X}
    {B : X →L[𝕜] X} (hB : ‖ContinuousLinearMap.id 𝕜 X - B‖ < 1) (hrange : range B ⊆ range A) :
    Surjective A := fun x ↦ by
  obtain ⟨z, rfl⟩ := (bijective_of_norm_id_sub_lt_one hB).2 x
  exact hrange (mem_range_self z)

/-- If $A : Y \to_L X$ and $T : X \to_L Y$ satisfy $\|\mathrm{id}_X - A \circ T\| < 1$ on a Banach
space $X$, then $A$ is surjective. -/
theorem surjective_of_norm_id_sub_comp_lt_one
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {A : Y →L[𝕜] X} {T : X →L[𝕜] Y}
    (hAT : ‖ContinuousLinearMap.id 𝕜 X - A.comp T‖ < 1) : Surjective A :=
  surjective_of_norm_id_sub_lt_one_of_range_subset hAT <| by rintro _ ⟨x, rfl⟩; exact ⟨T x, rfl⟩

end NeumannInvertibility

end ContinuousLinearMap

/-- General block Orzech + tail injectivity criterion: if $R$ satisfies `OrzechProperty`, $M$ is a
finitely generated $R$-module, and bijections $e_Y : Y \simeq M \times Y_2$ and
$e_X : X \simeq M \times X_2$ intertwine $A : Y \to X$ with $(A_1, A_2)$ where $A_1 : M \to_R M$ is
$R$-linear and $A_2 : Y_2 \to X_2$ is injective, then surjectivity of $A$ implies injectivity. -/
theorem OrzechProperty.injective_of_surjective_of_equiv_prod
    {R : Type*} [Semiring R] [OrzechProperty R]
    {M : Type*} [AddCommMonoid M] [Module R M] [Module.Finite R M]
    {Y X Y₂ X₂ : Type*} {A : Y → X} (eY : Y ≃ M × Y₂) (eX : X ≃ M × X₂)
    {A₁ : M →ₗ[R] M} {A₂ : Y₂ → X₂} (hinter : ∀ y, eX (A y) = (A₁ (eY y).1, A₂ (eY y).2))
    (hA₂ : Injective A₂) (hsurj : Surjective A) : Injective A := by
  rcases isEmpty_or_nonempty Y₂ with hY₂_empty | hY₂_ne
  · intro y₁ _ _; exact isEmptyElim (eY y₁).2
  · obtain ⟨y₂₀⟩ := hY₂_ne
    have hsurj₁ : Surjective A₁ := fun m ↦ by
      obtain ⟨y, hy⟩ := hsurj (eX.symm (m, A₂ y₂₀))
      have hpair : (A₁ (eY y).1, A₂ (eY y).2) = (m, A₂ y₂₀) := by
        rw [← hinter y, hy, eX.apply_symm_apply]
      exact ⟨(eY y).1, (Prod.mk.inj hpair).1⟩
    have hinj₁ : Injective A₁ := OrzechProperty.injective_of_surjective_endomorphism A₁ hsurj₁
    intro y y' hyy'
    have hpair : (A₁ (eY y).1, A₂ (eY y).2) = (A₁ (eY y').1, A₂ (eY y').2) := by
      rw [← hinter y, ← hinter y', hyy']
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpair
    exact eY.injective (Prod.ext (hinj₁ h1) (hA₂ h2))

/-- Block finite-rank commutative-ring + tail injectivity criterion: over any commutative ring $R$
and finite index type $\iota$, if linear equivalences $e_Y : Y \simeq_R (\iota \to R) \times Y_2$
and $e_X : X \simeq_R (\iota \to R) \times X_2$ intertwine $A : Y \to_R X$ with $(A_1, A_2)$ where
$A_1 : (\iota \to R) \to_R (\iota \to R)$ is $R$-linear and $A_2$ is injective, then surjectivity
of $A$ implies injectivity of $A$. -/
theorem LinearMap.injective_of_surjective_of_finite_prod_intertwine
    {R : Type*} [CommRing R] {ι : Type*} [Finite ι] {Y X Y₂ X₂ : Type*}
    [AddCommMonoid Y] [Module R Y] [AddCommMonoid X] [Module R X]
    [AddCommMonoid Y₂] [Module R Y₂] [AddCommMonoid X₂] [Module R X₂]
    {A : Y →ₗ[R] X} (eY : Y ≃ₗ[R] (ι → R) × Y₂) (eX : X ≃ₗ[R] (ι → R) × X₂)
    {A₁ : (ι → R) →ₗ[R] (ι → R)} {A₂ : Y₂ → X₂}
    (hinter : ∀ y, eX (A y) = (A₁ (eY y).1, A₂ (eY y).2))
    (hA₂ : Injective A₂) (hsurj : Surjective A) : Injective A :=
  OrzechProperty.injective_of_surjective_of_equiv_prod eY.toEquiv eX.toEquiv hinter hA₂ hsurj

/-- Bijectivity form of `LinearMap.injective_of_surjective_of_finite_prod_intertwine`. -/
theorem LinearMap.bijective_of_surjective_of_finite_prod_intertwine
    {R : Type*} [CommRing R] {ι : Type*} [Finite ι] {Y X Y₂ X₂ : Type*}
    [AddCommMonoid Y] [Module R Y] [AddCommMonoid X] [Module R X]
    [AddCommMonoid Y₂] [Module R Y₂] [AddCommMonoid X₂] [Module R X₂]
    {A : Y →ₗ[R] X} (eY : Y ≃ₗ[R] (ι → R) × Y₂) (eX : X ≃ₗ[R] (ι → R) × X₂)
    {A₁ : (ι → R) →ₗ[R] (ι → R)} {A₂ : Y₂ → X₂}
    (hinter : ∀ y, eX (A y) = (A₁ (eY y).1, A₂ (eY y).2))
    (hA₂ : Injective A₂) (hsurj : Surjective A) : Bijective A :=
  ⟨LinearMap.injective_of_surjective_of_finite_prod_intertwine eY eX hinter hA₂ hsurj, hsurj⟩

/-- Combined Banach-space Neumann + block commutative-ring Orzech injectivity criterion when
$\|\mathrm{id}_X - A \circ T\| < 1$. -/
theorem ContinuousLinearMap.injective_of_norm_id_sub_comp_lt_one_of_finite_prod
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {R : Type*} [CommRing R] {ι : Type*} [Finite ι] {Y₂ X₂ : Type*}
    {A : Y →L[𝕜] X} {T : X →L[𝕜] Y} (hAT : ‖ContinuousLinearMap.id 𝕜 X - A.comp T‖ < 1)
    (eY : Y ≃ (ι → R) × Y₂) (eX : X ≃ (ι → R) × X₂)
    {A₁ : (ι → R) →ₗ[R] (ι → R)} {A₂ : Y₂ → X₂}
    (hinter : ∀ y, eX (A y) = (A₁ (eY y).1, A₂ (eY y).2)) (hA₂ : Injective A₂) : Injective A :=
  OrzechProperty.injective_of_surjective_of_equiv_prod eY eX hinter hA₂
    (ContinuousLinearMap.surjective_of_norm_id_sub_comp_lt_one hAT)

end NeumannAndOrzechInjectivity

namespace RadiiPolynomial

/-! ### 5. Non-Vacuity & Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Derivative computation helper for the scalar quadratic $x \mapsto x^2 + c$ on $\mathbb{R}$. -/
private lemma fderiv_sq_add_const (c x : ℝ) :
    fderiv ℝ (fun t : ℝ ↦ t ^ 2 + c) x = (2 * x) • ContinuousLinearMap.id ℝ ℝ := by
  have h : HasDerivAt (fun t : ℝ ↦ t ^ 2 + c) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const c
  ext; simp [h.hasFDerivAt.fderiv, mul_comm]

/-- Positive non-vacuity witness on $\mathbb{R}$: applying `existsUnique_zero_of_contDiff_radiiMin`
and `exists_zero_closedBall_radiiMin_and_unique_of_mul_lt` to $F(x) = x^2 - 2$ at $x_0 = 3/2$ with
$A = \frac{1}{3}\,\mathrm{id}_{\mathbb{R}}$ ($Y_0 = 1/12$, $Z_1 = 0$, $Z_2 = 2/3$) encloses
$\sqrt{2}$ in `closedBall (3 / 2) (1 / 11)` and within `radiiMin (1 / 12) 0 (2 / 3)` of $3/2$. -/
theorem existsUnique_radiiPoly_sqrt_two_witness :
    (∃! x : ℝ, x ∈ closedBall (3 / 2 : ℝ) (1 / 11 : ℝ) ∧ x ^ 2 - 2 = 0) ∧
      |Real.sqrt 2 - (3 / 2 : ℝ)| ≤ radiiMin (1 / 12) 0 (2 / 3) ∧
      radiiMin (1 / 12) 0 (2 / 3) ≤ (1 / 11 : ℝ) := by
  let F : ℝ → ℝ := fun x ↦ x ^ 2 + (-2 : ℝ)
  let A : ℝ →L[ℝ] ℝ := (1 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hF_eq : ∀ x : ℝ, F x = x ^ 2 - 2 := fun x ↦ by simp [F, sub_eq_add_neg]
  have hF_smooth : ContDiff ℝ 1 F := (contDiff_id.pow 2).add contDiff_const
  have hA_inj : Injective A := fun u v huv ↦ by
    have h1 : (1 / 3 : ℝ) * u = (1 / 3 : ℝ) * v := by simpa [A] using huv
    linarith
  have hY₀ : ‖A (F (3 / 2 : ℝ))‖ ≤ (1 / 12 : ℝ) := by
    simp only [A, F, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, Real.norm_eq_abs]; norm_num
  have hfderiv : ∀ x : ℝ, fderiv ℝ F x = (2 * x) • ContinuousLinearMap.id ℝ ℝ :=
    fun x ↦ fderiv_sq_add_const (-2) x
  have hfderiv0 : fderiv ℝ F (3 / 2 : ℝ) = (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [hfderiv (3 / 2)]; congr 1; norm_num
  have hZ₁ : ‖ContinuousLinearMap.id ℝ ℝ - A.comp (fderiv ℝ F (3 / 2 : ℝ))‖ ≤ (0 : ℝ) := by
    have hzero : ContinuousLinearMap.id ℝ ℝ - A.comp (fderiv ℝ F (3 / 2 : ℝ)) = 0 := by
      ext; simp [hfderiv0, A]
    rw [hzero, norm_zero]
  have hZ₂ : ∀ x : ℝ, ‖A.comp (fderiv ℝ F x - fderiv ℝ F (3 / 2 : ℝ))‖ ≤
      (2 / 3 : ℝ) * ‖x - (3 / 2 : ℝ)‖ := fun x ↦ by
    have hcomp : A.comp (fderiv ℝ F x - fderiv ℝ F (3 / 2 : ℝ)) =
        ((2 / 3 : ℝ) * (x - 3 / 2)) • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp only [hfderiv x, hfderiv0, A, ContinuousLinearMap.comp_apply,
        FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]; ring
    rw [hcomp, norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_mul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  have hZ₁lt : (0 : ℝ) < 1 := zero_lt_one
  have hdisc : 2 * (1 / 12 : ℝ) * (2 / 3 : ℝ) < (1 - (0 : ℝ)) ^ 2 := by norm_num
  have hpoly_11 : radiiPoly (1 / 12) 0 (2 / 3) (1 / 11) ≤ 0 := by rw [radiiPoly_def]; norm_num
  have hcontr_11 : (2 / 3 : ℝ) * (1 / 11 : ℝ) < 1 - (0 : ℝ) := by norm_num
  have hr_min_le : radiiMin (1 / 12) 0 (2 / 3) ≤ (1 / 11 : ℝ) :=
    ((radiiPoly_le_zero_and_mul_lt_iff hZ₁lt hdisc.le).1 ⟨hpoly_11, hcontr_11⟩).1
  have hex_11 := existsUnique_zero_of_contDiff_radiiMin (rStar := ⊤)
    hF_smooth hA_inj hY₀ hZ₁ (by norm_num) (fun x _ ↦ hZ₂ x) hZ₁lt hdisc
    hr_min_le hcontr_11 le_top
  obtain ⟨xStar, hxStar_mem, _, hxStar_uniq⟩ :=
    exists_zero_closedBall_radiiMin_and_unique_of_mul_lt
      hF_smooth hA_inj hY₀ hZ₁ (by norm_num) hZ₂ hZ₁lt hdisc
  have hsqrt_F : F (Real.sqrt 2) = 0 := by rw [hF_eq, Real.sq_sqrt (by norm_num), sub_self]
  have hsqrt_lt : (2 / 3 : ℝ) * ‖Real.sqrt 2 - (3 / 2 : ℝ)‖ < 1 - (0 : ℝ) := by
    have habs : |Real.sqrt 2 - (3 / 2 : ℝ)| < (1 / 2 : ℝ) := by
      rw [abs_lt]
      have hlow : (1 : ℝ) < Real.sqrt 2 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hhigh : Real.sqrt 2 < (2 : ℝ) := by
        have h4 : Real.sqrt (2 ^ 2) = (2 : ℝ) := Real.sqrt_sq (by norm_num)
        rw [← h4]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      constructor <;> linarith
    rw [Real.norm_eq_abs]; linarith
  have hsqrt_dist : |Real.sqrt 2 - (3 / 2 : ℝ)| ≤ radiiMin (1 / 12) 0 (2 / 3) := by
    rw [hxStar_uniq (Real.sqrt 2) hsqrt_lt hsqrt_F]
    simpa [mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hxStar_mem
  exact ⟨by simpa only [hF_eq] using hex_11, hsqrt_dist, hr_min_le⟩

/-- Sharpness of the discriminant condition $2 Y_0 Z_2 < (1 - Z_1)^2$: for $F(x) = x^2 + 1$ on
$\mathbb{R}$ at $x_0 = 1$ with injective $A = \frac{1}{2}\,\mathrm{id}$, every other hypothesis of
`existsUnique_zero_of_contDiff_radiiMin` holds ($Y_0 = 1$, $Z_1 = 0 < 1$, $Z_2 = 1 > 0$), while
$2 Y_0 Z_2 = 2 > 1 = (1 - Z_1)^2$ and $F$ has no real zero. -/
theorem radiiPoly_sharpness_discriminant_sq_add_one :
    let F : ℝ → ℝ := fun x ↦ x ^ 2 + 1
    let A : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    ContDiff ℝ 1 F ∧ Injective A ∧ ‖A (F 1)‖ ≤ (1 : ℝ) ∧
      ‖ContinuousLinearMap.id ℝ ℝ - A.comp (fderiv ℝ F 1)‖ ≤ (0 : ℝ) ∧
      (∀ x : ℝ, ‖A.comp (fderiv ℝ F x - fderiv ℝ F 1)‖ ≤ (1 : ℝ) * ‖x - 1‖) ∧
      (∀ x : ℝ, F x ≠ 0) := by
  dsimp only
  refine ⟨(contDiff_id.pow 2).add contDiff_const, ?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · intro u v huv
    have h1 : (1 / 2 : ℝ) * u = (1 / 2 : ℝ) * v := by simpa using huv
    linarith
  · simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, Real.norm_eq_abs]; norm_num
  · have hzero : ContinuousLinearMap.id ℝ ℝ -
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).comp
          (fderiv ℝ (fun x : ℝ ↦ x ^ 2 + 1) 1) = 0 := by ext; simp [fderiv_sq_add_const 1 1]
    rw [hzero, norm_zero]
  · intro x
    have hcomp : ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).comp
        (fderiv ℝ (fun t : ℝ ↦ t ^ 2 + 1) x - fderiv ℝ (fun t : ℝ ↦ t ^ 2 + 1) 1) =
        (x - 1) • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp only [fderiv_sq_add_const 1 x, fderiv_sq_add_const 1 1,
        ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
    rw [hcomp, norm_smul, ContinuousLinearMap.norm_id, mul_one, one_mul]
  · nlinarith [sq_nonneg x]

/-- Sharpness of `Function.Injective A`: for $F(x) = (x, 1)$ at $x_0 = 0$ and the non-injective
projection $A = \mathrm{fst}$, all quantitative bounds hold with $Y_0 = Z_1 = Z_2 = 0$ and
`radiiNewtonMap A F 0 = 0`, yet $F$ has no zero anywhere in $\mathbb{R}$. -/
theorem radiiPoly_sharpness_injective_fst :
    let F : ℝ → ℝ × ℝ := fun x ↦ (x, 1)
    let A : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    ContDiff ℝ 1 F ∧ ¬ Injective A ∧ ‖A (F 0)‖ ≤ (0 : ℝ) ∧
      ‖ContinuousLinearMap.id ℝ ℝ - A.comp (fderiv ℝ F 0)‖ ≤ (0 : ℝ) ∧
      (∀ x : ℝ, ‖A.comp (fderiv ℝ F x - fderiv ℝ F 0)‖ ≤ (0 : ℝ) * ‖x - 0‖) ∧
      radiiNewtonMap A F 0 = 0 ∧ (∀ x : ℝ, F x ≠ 0) := by
  dsimp only
  have hfderiv : ∀ x : ℝ,
      fderiv ℝ (fun t : ℝ ↦ (t, (1 : ℝ))) x = ContinuousLinearMap.inl ℝ ℝ ℝ := fun x ↦
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (1 : ℝ) x)).fderiv
  refine ⟨contDiff_id.prodMk contDiff_const, ?_, by simp, ?_,
    fun x ↦ by simp [hfderiv x, hfderiv 0], by simp, fun x hx ↦ one_ne_zero (Prod.mk.inj hx).2⟩
  · intro hinj
    have h01 : ((0 : ℝ), (0 : ℝ)) = ((0 : ℝ), (1 : ℝ)) := hinj rfl
    exact zero_ne_one (Prod.mk.inj h01).2
  · have hzero : ContinuousLinearMap.id ℝ ℝ -
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ (fun t : ℝ ↦ (t, (1 : ℝ))) 0) = 0 := by
      ext; simp [hfderiv 0]
    rw [hzero, norm_zero]

/-- Sharpness of the strict upper bound $r < (1 - Z_1) / Z_2$: for $F(x) = x^2 - x$ at $x_0 = 0$
with $A = -\mathrm{id}_{\mathbb{R}}$, the global bounds hold with $Y_0 = 0$, $Z_1 = 0 < 1$, and
$Z_2 = 2 > 0$ ($(1 - Z_1) / Z_2 = 1/2$), and `radiiPoly 0 0 2 1 = 0 ≤ 0`, yet `closedBall 0 1`
contains two distinct zeros $0$ and $1$ of $F$. -/
theorem radiiPoly_sharpness_upper_radius_sq_sub :
    let F : ℝ → ℝ := fun x ↦ x ^ 2 - x
    let A : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
    ContDiff ℝ 1 F ∧ Injective A ∧ ‖A (F 0)‖ ≤ (0 : ℝ) ∧
      ‖ContinuousLinearMap.id ℝ ℝ - A.comp (fderiv ℝ F 0)‖ ≤ (0 : ℝ) ∧
      (∀ x : ℝ, ‖A.comp (fderiv ℝ F x - fderiv ℝ F 0)‖ ≤ (2 : ℝ) * ‖x - 0‖) ∧
      radiiPoly 0 0 2 1 = 0 ∧ (0 : ℝ) ∈ closedBall (0 : ℝ) 1 ∧ (1 : ℝ) ∈ closedBall (0 : ℝ) 1 ∧
      F 0 = 0 ∧ F 1 = 0 ∧ (0 : ℝ) ≠ 1 := by
  dsimp only
  have hfderiv : ∀ x : ℝ,
      fderiv ℝ (fun t : ℝ ↦ t ^ 2 - t) x = (2 * x - 1) • ContinuousLinearMap.id ℝ ℝ := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h : HasDerivAt (fun t : ℝ ↦ t ^ 2 - t) (2 * x - 1) x := h1.sub (hasDerivAt_id' x)
    ext; simp [h.hasFDerivAt.fderiv, mul_comm]
  refine ⟨(contDiff_id.pow 2).sub contDiff_id, ?_, by simp, ?_, ?_,
    by rw [radiiPoly_def]; norm_num, by simp, by simp, by norm_num, by norm_num, zero_ne_one⟩
  · intro u v huv; have h1 : -u = -v := by simpa using huv
    linarith
  · have hzero : ContinuousLinearMap.id ℝ ℝ -
        (-ContinuousLinearMap.id ℝ ℝ).comp (fderiv ℝ (fun t : ℝ ↦ t ^ 2 - t) 0) = 0 := by
      ext; simp [hfderiv 0]
    rw [hzero, norm_zero]
  · intro x
    have hcomp : (-ContinuousLinearMap.id ℝ ℝ).comp
        (fderiv ℝ (fun t : ℝ ↦ t ^ 2 - t) x - fderiv ℝ (fun t : ℝ ↦ t ^ 2 - t) 0) =
        (-(2 * x)) • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp only [hfderiv x, hfderiv 0, ContinuousLinearMap.comp_apply,
        FunLike.coe_neg, Pi.neg_apply, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
    rw [hcomp, norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_neg, norm_mul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), sub_zero]

end Witnesses

end RadiiPolynomial

end
