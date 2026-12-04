module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Analysis.Calculus.ContDiff.GlueHalfLine
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Piecewise Cubic Hermite Splines and $C^2$ Clamped Cubic Splines

One-dimensional cubic Hermite panel interpolation, globally $C^1$ piecewise cubic Hermite
splines, globally $C^2$ clamped cubic splines via the strictly diagonally dominant tridiagonal slope
system, existence and uniqueness, and exactness on polynomials of degree at most $3$.

## Main declarations

* `NumericalAnalysis.hermiteCubicPanelPoly`, `NumericalAnalysis.natDegree_hermiteCubicPanelPoly_le`,
  `NumericalAnalysis.eval_hermiteCubicPanelPoly_left`,
  `NumericalAnalysis.eval_hermiteCubicPanelPoly_right`,
  `NumericalAnalysis.eval_derivative_hermiteCubicPanelPoly_left`,
  `NumericalAnalysis.eval_derivative_hermiteCubicPanelPoly_right`,
  `NumericalAnalysis.eval_secondDerivative_hermiteCubicPanelPoly_left`,
  `NumericalAnalysis.eval_secondDerivative_hermiteCubicPanelPoly_right`,
  `NumericalAnalysis.eq_hermiteCubicPanelPoly_of_natDegree_le_three`,
  `NumericalAnalysis.hermiteCubicPanel`, `NumericalAnalysis.abs_sub_hermiteCubicPanel_of_slopes_le`
* `NumericalAnalysis.activeCubicPanel`, `NumericalAnalysis.piecewiseCubicHermite`,
  `NumericalAnalysis.piecewiseCubicHermite_eq_panel`,
  `NumericalAnalysis.piecewiseCubicHermite_eq_panel_zero_of_le`,
  `NumericalAnalysis.piecewiseCubicHermite_eq_panel_last_of_ge`,
  `NumericalAnalysis.piecewiseCubicHermite_node`,
  `NumericalAnalysis.contDiff_one_piecewiseCubicHermite`,
  `NumericalAnalysis.hasDerivAt_piecewiseCubicHermite_node`
* `NumericalAnalysis.splineSlopeMu`, `NumericalAnalysis.splineSlopeLambda`,
  `NumericalAnalysis.extendSlopes`, `NumericalAnalysis.splineSlopeOperator`,
  `NumericalAnalysis.splineSlopeRHS`, `NumericalAnalysis.exists_abs_le_splineSlopeOperator`,
  `NumericalAnalysis.abs_le_max_splineSlopeOperator`,
  `NumericalAnalysis.injective_splineSlopeOperator`,
  `NumericalAnalysis.bijective_splineSlopeOperator`, `NumericalAnalysis.existsUnique_splineSlopes`,
  `NumericalAnalysis.splineSlopes`
* `NumericalAnalysis.clampedCubicSpline`, `NumericalAnalysis.clampedCubicSplineFn`,
  `NumericalAnalysis.IsClampedCubicSplineOn`, `NumericalAnalysis.contDiff_two_clampedCubicSpline`,
  `NumericalAnalysis.isClampedCubicSplineOn_clampedCubicSpline`,
  `NumericalAnalysis.exists_panel_mem_Icc`, `NumericalAnalysis.eqOn_of_isClampedCubicSplineOn`,
  `NumericalAnalysis.clampedCubicSplineFn_eqOn_of_natDegree_le_three`
-/

@[expose] public section

open Filter Set Topology
open scoped Polynomial

namespace NumericalAnalysis

/-! ### 1. Local Cubic Hermite Panel Interpolant -/

section HermitePanel

/-- Cubic Hermite interpolating polynomial on `[x₀, x₁]` with nodal values `y₀, y₁` and nodal
derivatives `m₀, m₁`. -/
noncomputable def hermiteCubicPanelPoly (x₀ x₁ y₀ y₁ m₀ m₁ : ℝ) : ℝ[X] :=
  let u := (Polynomial.X - Polynomial.C x₀) * Polynomial.C (x₁ - x₀)⁻¹
  let h := x₁ - x₀
  Polynomial.C y₀ * (Polynomial.C 1 + Polynomial.C 2 * u) * (Polynomial.C 1 - u) ^ 2 +
    Polynomial.C y₁ * (Polynomial.C 3 - Polynomial.C 2 * u) * u ^ 2 +
    Polynomial.C (h * m₀) * u * (Polynomial.C 1 - u) ^ 2 -
    Polynomial.C (h * m₁) * u ^ 2 * (Polynomial.C 1 - u)

/-- Definitional unfolding of `NumericalAnalysis.hermiteCubicPanelPoly`. -/
theorem hermiteCubicPanelPoly_def (x₀ x₁ y₀ y₁ m₀ m₁ : ℝ) :
    hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁ =
      let u := (Polynomial.X - Polynomial.C x₀) * Polynomial.C (x₁ - x₀)⁻¹
      let h := x₁ - x₀
      Polynomial.C y₀ * (Polynomial.C 1 + Polynomial.C 2 * u) * (Polynomial.C 1 - u) ^ 2 +
        Polynomial.C y₁ * (Polynomial.C 3 - Polynomial.C 2 * u) * u ^ 2 +
        Polynomial.C (h * m₀) * u * (Polynomial.C 1 - u) ^ 2 -
        Polynomial.C (h * m₁) * u ^ 2 * (Polynomial.C 1 - u) := rfl

private lemma natDegree_unitCoord_le (x₀ x₁ : ℝ) :
    ((Polynomial.X - Polynomial.C x₀) * Polynomial.C (x₁ - x₀)⁻¹).natDegree ≤ 1 := by
  have h1 : (Polynomial.X - Polynomial.C x₀).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le Polynomial.X (Polynomial.C x₀)).trans (by simp)
  exact (Polynomial.natDegree_mul_le).trans (by simp)

/-- `hermiteCubicPanelPoly` has degree at most `3`. -/
theorem natDegree_hermiteCubicPanelPoly_le (x₀ x₁ y₀ y₁ m₀ m₁ : ℝ) :
    (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).natDegree ≤ 3 := by
  unfold hermiteCubicPanelPoly
  set u := (Polynomial.X - Polynomial.C x₀) * Polynomial.C (x₁ - x₀)⁻¹
  have hu : u.natDegree ≤ 1 := natDegree_unitCoord_le x₀ x₁
  have hC : ∀ (c : ℝ) {p : ℝ[X]} {d : ℕ}, p.natDegree ≤ d → (Polynomial.C c * p).natDegree ≤ d :=
    fun c {p} {d} hp ↦ (Polynomial.natDegree_mul_le).trans (by simpa using hp)
  have hlin : ∀ (a b : ℝ) {p : ℝ[X]}, p.natDegree ≤ 1 →
      (Polynomial.C a - Polynomial.C b * p).natDegree ≤ 1 := fun a b {p} hp ↦
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (hC b hp))
  have h1u : (Polynomial.C 1 - u).natDegree ≤ 1 := by simpa using hlin 1 1 hu
  have h2u : (Polynomial.C 1 + Polynomial.C 2 * u).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (hC 2 hu))
  have h3u : (Polynomial.C 3 - Polynomial.C 2 * u).natDegree ≤ 1 := hlin 3 2 hu
  have hu2 : (u ^ 2).natDegree ≤ 2 := (Polynomial.natDegree_pow_le).trans (by omega)
  have h1u2 : ((Polynomial.C 1 - u) ^ 2).natDegree ≤ 2 :=
    (Polynomial.natDegree_pow_le).trans (by omega)
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_mul_le).trans (add_le_add (hC y₀ h2u) h1u2))
      ((Polynomial.natDegree_mul_le).trans (add_le_add (hC y₁ h3u) hu2))))
      ((Polynomial.natDegree_mul_le).trans (add_le_add (hC _ hu) h1u2))))
    ((Polynomial.natDegree_mul_le).trans (add_le_add (hC _ hu2) h1u)))

/-- Left endpoint value of `hermiteCubicPanelPoly`: `P(x₀) = y₀`. -/
@[simp, grind =]
theorem eval_hermiteCubicPanelPoly_left (x₀ x₁ y₀ y₁ m₀ m₁ : ℝ) :
    (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).eval x₀ = y₀ := by
  simp [hermiteCubicPanelPoly]

/-- Right endpoint value of `hermiteCubicPanelPoly`: `P(x₁) = y₁` when `x₀ ≠ x₁`. -/
theorem eval_hermiteCubicPanelPoly_right {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) (y₀ y₁ m₀ m₁ : ℝ) :
    (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).eval x₁ = y₁ := by
  simp [hermiteCubicPanelPoly, mul_inv_cancel₀ (sub_ne_zero.mpr hx.symm)]; norm_num

private lemma hermiteCubicPanelPoly_deriv1 (x₀ x₁ y₀ y₁ m₀ m₁ : ℝ) :
    (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).derivative =
      let u := (Polynomial.X - Polynomial.C x₀) * Polynomial.C (x₁ - x₀)⁻¹
      let h := x₁ - x₀
      Polynomial.C h⁻¹ *
        (Polynomial.C y₀ * (Polynomial.C 2 * (Polynomial.C 1 - u) ^ 2 -
            Polynomial.C 2 * (Polynomial.C 1 + Polynomial.C 2 * u) * (Polynomial.C 1 - u)) +
          Polynomial.C y₁ * (-Polynomial.C 2 * u ^ 2 +
            Polynomial.C 2 * (Polynomial.C 3 - Polynomial.C 2 * u) * u) +
          Polynomial.C (h * m₀) * ((Polynomial.C 1 - u) ^ 2 -
            Polynomial.C 2 * u * (Polynomial.C 1 - u)) -
          Polynomial.C (h * m₁) * (Polynomial.C 2 * u * (Polynomial.C 1 - u) - u ^ 2)) := by
  unfold hermiteCubicPanelPoly
  simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_pow, Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.C_ofNat, Polynomial.derivative_ofNat, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one]
  ring

private lemma hermiteCubicPanelPoly_deriv2 (x₀ x₁ y₀ y₁ m₀ m₁ : ℝ) :
    (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).derivative.derivative =
      let u := (Polynomial.X - Polynomial.C x₀) * Polynomial.C (x₁ - x₀)⁻¹
      let h := x₁ - x₀
      Polynomial.C ((h⁻¹) ^ 2) *
        (Polynomial.C y₀ * (-Polynomial.C 6 + Polynomial.C 12 * u) +
          Polynomial.C y₁ * (Polynomial.C 6 - Polynomial.C 12 * u) +
          Polynomial.C (h * m₀) * (-Polynomial.C 4 + Polynomial.C 6 * u) +
          Polynomial.C (h * m₁) * (-Polynomial.C 2 + Polynomial.C 6 * u)) := by
  rw [hermiteCubicPanelPoly_deriv1]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_pow, Polynomial.derivative_neg, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.C_ofNat,
    Polynomial.derivative_ofNat, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
    Polynomial.C_pow, map_one]
  ring

/-- Left endpoint first derivative of `hermiteCubicPanelPoly`: `P'(x₀) = m₀` when `x₀ ≠ x₁`. -/
theorem eval_derivative_hermiteCubicPanelPoly_left {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁)
    (y₀ y₁ m₀ m₁ : ℝ) :
    (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).derivative.eval x₀ = m₀ := by
  have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [hermiteCubicPanelPoly_deriv1]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, sub_self, zero_mul]
  field_simp [hne]; ring

/-- Right endpoint first derivative of `hermiteCubicPanelPoly`: `P'(x₁) = m₁` when `x₀ ≠ x₁`. -/
theorem eval_derivative_hermiteCubicPanelPoly_right {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁)
    (y₀ y₁ m₀ m₁ : ℝ) :
    (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).derivative.eval x₁ = m₁ := by
  have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [hermiteCubicPanelPoly_deriv1]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, mul_inv_cancel₀ hne]
  field_simp [hne]; ring

/-- Exact second derivative of `hermiteCubicPanelPoly` at the left endpoint `x₀`. -/
theorem eval_secondDerivative_hermiteCubicPanelPoly_left {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁)
    (y₀ y₁ m₀ m₁ : ℝ) :
    (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).derivative.derivative.eval x₀ =
      (6 * (y₁ - y₀) / (x₁ - x₀) - 4 * m₀ - 2 * m₁) / (x₁ - x₀) := by
  have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [hermiteCubicPanelPoly_deriv2]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
    Polynomial.eval_C, Polynomial.eval_X, sub_self, zero_mul]
  field_simp [hne]; ring

/-- Exact second derivative of `hermiteCubicPanelPoly` at the right endpoint `x₁`. -/
theorem eval_secondDerivative_hermiteCubicPanelPoly_right {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁)
    (y₀ y₁ m₀ m₁ : ℝ) :
    (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).derivative.derivative.eval x₁ =
      (-6 * (y₁ - y₀) / (x₁ - x₀) + 2 * m₀ + 4 * m₁) / (x₁ - x₀) := by
  have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [hermiteCubicPanelPoly_deriv2]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
    Polynomial.eval_C, Polynomial.eval_X, mul_inv_cancel₀ hne]
  field_simp [hne]; ring

private lemma pow_two_dvd_of_eval_zero {p : ℝ[X]} {r : ℝ}
    (hp : p.eval r = 0) (hp' : p.derivative.eval r = 0) :
    (Polynomial.X - Polynomial.C r) ^ 2 ∣ p := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hp
  have hq0 : q.eval r = 0 := by
    have hd := congrArg (fun f : ℝ[X] ↦ f.eval r) (congrArg Polynomial.derivative hq)
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self] at hd
    linarith [hp']
  obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
  exact ⟨s, by rw [hq, hs]; ring⟩

/-- Uniqueness of cubic Hermite polynomial interpolation: any polynomial of degree at most `3`
matching values and derivatives at two distinct points `x₀ ≠ x₁` equals `hermiteCubicPanelPoly`. -/
theorem eq_hermiteCubicPanelPoly_of_natDegree_le_three {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) {p : ℝ[X]}
    (hpdeg : p.natDegree ≤ 3) {y₀ y₁ m₀ m₁ : ℝ}
    (h0 : p.eval x₀ = y₀) (h1 : p.eval x₁ = y₁)
    (hm0 : p.derivative.eval x₀ = m₀) (hm1 : p.derivative.eval x₁ = m₁) :
    p = hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁ := by
  set d := p - hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁
  have hd_deg : d.natDegree ≤ 3 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hpdeg (natDegree_hermiteCubicPanelPoly_le ..))
  have hdvd0 : (Polynomial.X - Polynomial.C x₀) ^ 2 ∣ d :=
    pow_two_dvd_of_eval_zero (by simp [d, h0])
      (by simp [d, hm0, eval_derivative_hermiteCubicPanelPoly_left hx])
  have hdvd1 : (Polynomial.X - Polynomial.C x₁) ^ 2 ∣ d :=
    pow_two_dvd_of_eval_zero (by simp [d, h1, eval_hermiteCubicPanelPoly_right hx])
      (by simp [d, hm1, eval_derivative_hermiteCubicPanelPoly_right hx])
  have hcop : IsCoprime (Polynomial.X - Polynomial.C x₀) (Polynomial.X - Polynomial.C x₁) :=
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub <| by
      simpa using isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx)
  by_contra hne
  have hdeg_le :=
    Polynomial.natDegree_le_of_dvd (hcop.pow.mul_dvd hdvd0 hdvd1) (sub_ne_zero.mpr hne)
  have hdeg4 : ((Polynomial.X - Polynomial.C x₀) ^ 2 *
      (Polynomial.X - Polynomial.C x₁) ^ 2).natDegree = 4 := by
    rw [Polynomial.natDegree_mul ((Polynomial.monic_X_sub_C x₀).pow 2).ne_zero
        ((Polynomial.monic_X_sub_C x₁).pow 2).ne_zero,
      Polynomial.natDegree_pow, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  omega

/-- Local cubic Hermite panel interpolant evaluated at `t : ℝ`. -/
noncomputable def hermiteCubicPanel (x₀ x₁ y₀ y₁ m₀ m₁ t : ℝ) : ℝ :=
  (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).eval t

theorem hermiteCubicPanel_def (x₀ x₁ y₀ y₁ m₀ m₁ t : ℝ) :
    hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁ t =
      (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).eval t := rfl

@[simp, grind =]
theorem hermiteCubicPanel_left (x₀ x₁ y₀ y₁ m₀ m₁ : ℝ) :
    hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁ x₀ = y₀ :=
  eval_hermiteCubicPanelPoly_left x₀ x₁ y₀ y₁ m₀ m₁

theorem hermiteCubicPanel_right {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) (y₀ y₁ m₀ m₁ : ℝ) :
    hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁ x₁ = y₁ :=
  eval_hermiteCubicPanelPoly_right hx y₀ y₁ m₀ m₁

private lemma hermiteCubicPanel_eq_eval_fun (x₀ x₁ y₀ y₁ m₀ m₁ : ℝ) :
    hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁ =
      fun t ↦ (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).eval t := rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `hermiteCubicPanel`. -/
theorem contDiff_hermiteCubicPanel (x₀ x₁ y₀ y₁ m₀ m₁ : ℝ) :
    ContDiff ℝ ⊤ (hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁) := by
  rw [hermiteCubicPanel_eq_eval_fun]
  exact Polynomial.contDiff_aeval (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁) ⊤

/-- Analytic derivative of `hermiteCubicPanel` at any point `t : ℝ`. -/
theorem hasDerivAt_hermiteCubicPanel (x₀ x₁ y₀ y₁ m₀ m₁ t : ℝ) :
    HasDerivAt (hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁)
      ((hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).derivative.eval t) t :=
  (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).hasDerivAt t

/-- Left endpoint derivative of `hermiteCubicPanel` when `x₀ ≠ x₁`. -/
theorem deriv_hermiteCubicPanel_left {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) (y₀ y₁ m₀ m₁ : ℝ) :
    deriv (hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁) x₀ = m₀ := by
  rw [(hasDerivAt_hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁ x₀).deriv,
    eval_derivative_hermiteCubicPanelPoly_left hx]

/-- Right endpoint derivative of `hermiteCubicPanel` when `x₀ ≠ x₁`. -/
theorem deriv_hermiteCubicPanel_right {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) (y₀ y₁ m₀ m₁ : ℝ) :
    deriv (hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁) x₁ = m₁ := by
  rw [(hasDerivAt_hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁ x₁).deriv,
    eval_derivative_hermiteCubicPanelPoly_right hx]

/-- Exact second derivative of `hermiteCubicPanel` at `x₀` when `x₀ ≠ x₁`. -/
theorem iteratedDeriv_two_hermiteCubicPanel_left {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) (y₀ y₁ m₀ m₁ : ℝ) :
    iteratedDeriv 2 (hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁) x₀ =
      (6 * (y₁ - y₀) / (x₁ - x₀) - 4 * m₀ - 2 * m₁) / (x₁ - x₀) := by
  rw [hermiteCubicPanel_eq_eval_fun, Polynomial.iteratedDeriv]
  simpa [Function.iterate_succ, Function.iterate_zero] using
    eval_secondDerivative_hermiteCubicPanelPoly_left hx y₀ y₁ m₀ m₁

/-- Exact second derivative of `hermiteCubicPanel` at `x₁` when `x₀ ≠ x₁`. -/
theorem iteratedDeriv_two_hermiteCubicPanel_right {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) (y₀ y₁ m₀ m₁ : ℝ) :
    iteratedDeriv 2 (hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁) x₁ =
      (-6 * (y₁ - y₀) / (x₁ - x₀) + 2 * m₀ + 4 * m₁) / (x₁ - x₀) := by
  rw [hermiteCubicPanel_eq_eval_fun, Polynomial.iteratedDeriv]
  simpa [Function.iterate_succ, Function.iterate_zero] using
    eval_secondDerivative_hermiteCubicPanelPoly_right hx y₀ y₁ m₀ m₁

/-- Slope stability of `hermiteCubicPanel` on `[x₀, x₁]`: changing endpoint slopes from `m₀, m₁`
to `m₀', m₁'` perturbs values on `[x₀, x₁]` by at most
`(x₁ - x₀) / 4 * max |m₀ - m₀'| |m₁ - m₁'|`. -/
theorem abs_sub_hermiteCubicPanel_of_slopes_le {x₀ x₁ : ℝ} (hx : x₀ < x₁)
    (y₀ y₁ m₀ m₁ m₀' m₁' : ℝ) {t : ℝ} (ht : t ∈ Icc x₀ x₁) :
    |hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁ t - hermiteCubicPanel x₀ x₁ y₀ y₁ m₀' m₁' t| ≤
      (x₁ - x₀) / 4 * max |m₀ - m₀'| |m₁ - m₁'| := by
  set h := x₁ - x₀
  have hh : 0 < h := sub_pos.mpr hx
  set u := (t - x₀) * h⁻¹
  have hu0 : 0 ≤ u := mul_nonneg (sub_nonneg.mpr ht.1) (inv_nonneg.mpr hh.le)
  have hu1 : u ≤ 1 := by dsimp only [u]; rw [← div_eq_mul_inv, div_le_one hh]; linarith [ht.2]
  have hdiff : hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁ t -
      hermiteCubicPanel x₀ x₁ y₀ y₁ m₀' m₁' t =
      h * (m₀ - m₀') * (u * (1 - u) ^ 2) - h * (m₁ - m₁') * (u ^ 2 * (1 - u)) := by
    simp only [hermiteCubicPanel_def, hermiteCubicPanelPoly_def,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    dsimp only [u, h]; ring
  set M := max |m₀ - m₀'| |m₁ - m₁'|
  have hw0 : 0 ≤ u * (1 - u) ^ 2 := mul_nonneg hu0 (sq_nonneg _)
  have hw1 : 0 ≤ u ^ 2 * (1 - u) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu1)
  have hquad : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * u - 1)]
  calc |hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁ t - hermiteCubicPanel x₀ x₁ y₀ y₁ m₀' m₁' t|
      = |h * (m₀ - m₀') * (u * (1 - u) ^ 2) - h * (m₁ - m₁') * (u ^ 2 * (1 - u))| := by
        rw [hdiff]
    _ ≤ |h * (m₀ - m₀') * (u * (1 - u) ^ 2)| + |h * (m₁ - m₁') * (u ^ 2 * (1 - u))| :=
        abs_sub _ _
    _ = h * |m₀ - m₀'| * (u * (1 - u) ^ 2) + h * |m₁ - m₁'| * (u ^ 2 * (1 - u)) := by
        simp only [abs_mul, abs_of_pos hh, abs_of_nonneg hw0, abs_of_nonneg hw1]
    _ ≤ h * M * (u * (1 - u) ^ 2) + h * M * (u ^ 2 * (1 - u)) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = h * M * (u * (1 - u)) := by ring
    _ ≤ h * M * (1 / 4) := by gcongr
    _ = (x₁ - x₀) / 4 * M := by ring

end HermitePanel

/-! ### 2. Piecewise Cubic Hermite Splines -/

section PiecewiseHermite

/-- Active panel index in `Fin N` for evaluating a piecewise cubic Hermite spline at `t : ℝ`
relative to `x : Fin (N + 1) → ℝ` (`1 ≤ N`). Selects the first panel `i` with `t < x i.succ`,
falling back to `⟨N - 1, _⟩` when `x ⟨N - 1, _⟩ ≤ t`. -/
noncomputable def activeCubicPanel {N : ℕ} (hN : 1 ≤ N) (x : Fin (N + 1) → ℝ) (t : ℝ) : Fin N :=
  let S := Finset.univ.filter fun i : Fin N ↦ t < x i.succ
  if hS : S.Nonempty then S.min' hS else ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩

theorem activeCubicPanel_def {N : ℕ} (hN : 1 ≤ N) (x : Fin (N + 1) → ℝ) (t : ℝ) :
    activeCubicPanel hN x t =
      let S := Finset.univ.filter fun i : Fin N ↦ t < x i.succ
      if hS : S.Nonempty then S.min' hS else ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := rfl

/-- Piecewise cubic Hermite spline for partition `x`, nodal values `y`, and nodal slopes `m`. -/
noncomputable def piecewiseCubicHermite {N : ℕ} (x y m : Fin (N + 1) → ℝ) (t : ℝ) : ℝ :=
  if hN : 1 ≤ N then
    let i := activeCubicPanel hN x t
    hermiteCubicPanel (x i.castSucc) (x i.succ) (y i.castSucc) (y i.succ)
      (m i.castSucc) (m i.succ) t
  else y 0

theorem piecewiseCubicHermite_def {N : ℕ} (x y m : Fin (N + 1) → ℝ) (t : ℝ) :
    piecewiseCubicHermite x y m t =
      if hN : 1 ≤ N then
        let i := activeCubicPanel hN x t
        hermiteCubicPanel (x i.castSucc) (x i.succ) (y i.castSucc) (y i.succ)
          (m i.castSucc) (m i.succ) t
      else y 0 := rfl

private lemma activeCubicPanel_eq_of_Ico {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {i : Fin N} {t : ℝ} (ht_lt : t < x i.succ)
    (ht_ge : i.1 = 0 ∨ x i.castSucc ≤ t) :
    activeCubicPanel hN x t = i := by
  classical
  let S := Finset.univ.filter fun j : Fin N ↦ t < x j.succ
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht_lt⟩
  have hS : S.Nonempty := ⟨i, hiS⟩
  rw [activeCubicPanel_def]
  change (if hS' : S.Nonempty then S.min' hS' else _) = i
  rw [dite_eq_left_of_eq_true (eq_true hS)]
  apply le_antisymm (Finset.min'_le S i hiS)
  by_contra hlt
  push Not at hlt
  have hmin_lt : t < x (S.min' hS).succ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  rcases ht_ge with hi0 | _
  · exact absurd (Fin.lt_def.mp hlt) (by omega)
  · have hsucc_le : (S.min' hS).succ ≤ i.castSucc :=
      Fin.le_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; exact Fin.lt_def.mp hlt)
    linarith [hx.monotone hsucc_le]

private lemma activeCubicPanel_eq_last_of_ge {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {t : ℝ} (ht : x ⟨N - 1, by omega⟩ ≤ t) :
    activeCubicPanel hN x t = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by
  classical
  let S := Finset.univ.filter fun j : Fin N ↦ t < x j.succ
  rw [activeCubicPanel_def]
  change (if hS' : S.Nonempty then S.min' hS' else _) = ⟨N - 1, _⟩
  split_ifs with hS
  · apply le_antisymm (Fin.le_def.mpr (by have := (S.min' hS).isLt; dsimp; omega))
    by_contra hlt
    push Not at hlt
    have hmin_lt : t < x (S.min' hS).succ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hlt_val : (S.min' hS).1 < N - 1 := Fin.lt_def.mp hlt
    have hsucc_le : (S.min' hS).succ ≤ ⟨N - 1, by omega⟩ :=
      Fin.le_def.mpr (by simp only [Fin.val_succ]; omega)
    linarith [hx.monotone hsucc_le]
  · rfl

/-- On panel `[x i.castSucc, x i.succ]`, `piecewiseCubicHermite` matches `hermiteCubicPanel`. -/
theorem piecewiseCubicHermite_eq_panel {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y m : Fin (N + 1) → ℝ) (i : Fin N) {t : ℝ}
    (ht : t ∈ Icc (x i.castSucc) (x i.succ)) :
    piecewiseCubicHermite x y m t =
      hermiteCubicPanel (x i.castSucc) (x i.succ) (y i.castSucc) (y i.succ)
        (m i.castSucc) (m i.succ) t := by
  rw [piecewiseCubicHermite_def, dite_eq_left_of_eq_true (eq_true hN)]
  dsimp only
  rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
  · rw [activeCubicPanel_eq_of_Ico hN hx ht_lt (Or.inr ht.1)]
  · by_cases hi : i.1 + 1 = N
    · have hi_eq : i = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
      have hge : x ⟨N - 1, by omega⟩ ≤ x i.succ :=
        hx.monotone (Fin.le_def.mpr (by simp [Fin.val_succ]; omega))
      rw [activeCubicPanel_eq_last_of_ge hN hx hge, ← hi_eq]
    · let i' : Fin N := ⟨i.1 + 1, by omega⟩
      have hcast : i'.castSucc = i.succ := Fin.ext rfl
      have ht_lt : x i.succ < x i'.succ := hx (Fin.lt_def.mpr (by simp [i']))
      rw [activeCubicPanel_eq_of_Ico hN hx ht_lt (Or.inr (le_of_eq (congrArg x hcast).symm)),
        hcast, hermiteCubicPanel_left, hermiteCubicPanel_right (hx i.castSucc_lt_succ).ne]

/-- On `(-∞, x ⟨1, _⟩]`, `piecewiseCubicHermite` matches the initial panel `0`. -/
theorem piecewiseCubicHermite_eq_panel_zero_of_le {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y m : Fin (N + 1) → ℝ) {t : ℝ} (ht : t ≤ x ⟨1, by omega⟩) :
    piecewiseCubicHermite x y m t =
      hermiteCubicPanel (x 0) (x ⟨1, by omega⟩) (y 0) (y ⟨1, by omega⟩)
        (m 0) (m ⟨1, by omega⟩) t := by
  rw [piecewiseCubicHermite_def, dite_eq_left_of_eq_true (eq_true hN)]
  dsimp only
  let i0 : Fin N := ⟨0, hN⟩
  have h0_cast : i0.castSucc = 0 := Fin.ext rfl
  have h0_succ : i0.succ = ⟨1, by omega⟩ := Fin.ext rfl
  rcases lt_or_eq_of_le ht with ht_lt | rfl
  · rw [activeCubicPanel_eq_of_Ico hN hx (i := i0) (h0_succ ▸ ht_lt) (Or.inl rfl),
      h0_cast, h0_succ]
  · by_cases hN1 : N = 1
    · subst hN1
      have hlast : activeCubicPanel (le_refl 1) x (x ⟨1, by omega⟩) = i0 :=
        activeCubicPanel_eq_last_of_ge (le_refl 1) hx (hx.monotone (by simp))
      rw [hlast, h0_cast, h0_succ]
    · let i1 : Fin N := ⟨1, by omega⟩
      have hi1_cast : i1.castSucc = ⟨1, by omega⟩ := Fin.ext rfl
      have ht_lt : x ⟨1, by omega⟩ < x i1.succ := hx (Fin.lt_def.mpr (by simp [i1]))
      rw [activeCubicPanel_eq_of_Ico hN hx ht_lt (Or.inr (le_of_eq (congrArg x hi1_cast).symm)),
        hi1_cast, hermiteCubicPanel_left,
        hermiteCubicPanel_right (hx (Fin.lt_def.mpr (by simp))).ne]

/-- On `[x ⟨N - 1, _⟩, ∞)`, `piecewiseCubicHermite` matches the final panel `N - 1`. -/
theorem piecewiseCubicHermite_eq_panel_last_of_ge {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y m : Fin (N + 1) → ℝ) {t : ℝ} (ht : x ⟨N - 1, by omega⟩ ≤ t) :
    piecewiseCubicHermite x y m t =
      hermiteCubicPanel (x ⟨N - 1, by omega⟩) (x (Fin.last N)) (y ⟨N - 1, by omega⟩)
        (y (Fin.last N)) (m ⟨N - 1, by omega⟩) (m (Fin.last N)) t := by
  rw [piecewiseCubicHermite_def, dite_eq_left_of_eq_true (eq_true hN)]
  dsimp only
  rw [activeCubicPanel_eq_last_of_ge hN hx ht]
  have hcast : (⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ : Fin N).castSucc = ⟨N - 1, by omega⟩ :=
    Fin.ext rfl
  have hsucc : (⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ : Fin N).succ = Fin.last N :=
    Fin.ext (by simp; omega)
  rw [hcast, hsucc]

/-- Nodal interpolation identity for `piecewiseCubicHermite`. -/
@[simp]
theorem piecewiseCubicHermite_node {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y m : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    piecewiseCubicHermite x y m (x k) = y k := by
  by_cases hk : k.1 < N
  · let i : Fin N := ⟨k.1, hk⟩
    have hic : i.castSucc = k := Fin.ext rfl
    have hmem : x k ∈ Icc (x i.castSucc) (x i.succ) := by
      rw [← hic]; exact ⟨le_rfl, hx.monotone (Fin.le_def.mpr (by simp [Fin.val_succ]))⟩
    rw [piecewiseCubicHermite_eq_panel hN hx y m i hmem, hic, hermiteCubicPanel_left]
  · obtain rfl : k = Fin.last N := Fin.ext (by have := k.isLt; simp; omega)
    rw [piecewiseCubicHermite_eq_panel_last_of_ge hN hx y m
        (hx.monotone (Fin.le_def.mpr (by simp))),
      hermiteCubicPanel_right (hx (Fin.lt_def.mpr (by simp; omega))).ne]

private noncomputable def glueCubicPanels {N : ℕ} (hN : 1 ≤ N) (x y m : Fin (N + 1) → ℝ) :
    (k : ℕ) → k < N → ℝ → ℝ
  | 0, _ => hermiteCubicPanel (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)
      (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) (m ⟨0, by omega⟩) (m ⟨1, by omega⟩)
  | k + 1, _ => fun t ↦
      if t ≤ x ⟨k + 1, by omega⟩ then glueCubicPanels hN x y m k (by omega) t
      else hermiteCubicPanel (x ⟨k + 1, by omega⟩) (x ⟨k + 2, by omega⟩)
        (y ⟨k + 1, by omega⟩) (y ⟨k + 2, by omega⟩) (m ⟨k + 1, by omega⟩) (m ⟨k + 2, by omega⟩) t

private lemma glueCubicPanels_eq_right {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y m : Fin (N + 1) → ℝ) :
    ∀ (k : ℕ) (hk : k < N) {t : ℝ}, x ⟨k, by omega⟩ ≤ t →
      glueCubicPanels hN x y m k hk t =
        hermiteCubicPanel (x ⟨k, by omega⟩) (x ⟨k + 1, by omega⟩)
          (y ⟨k, by omega⟩) (y ⟨k + 1, by omega⟩) (m ⟨k, by omega⟩) (m ⟨k + 1, by omega⟩) t
  | 0, _, _, _ => rfl
  | k + 1, _, t, ht => by
    dsimp [glueCubicPanels]
    split_ifs with hle
    · obtain rfl : t = x ⟨k + 1, by omega⟩ := le_antisymm hle ht
      rw [glueCubicPanels_eq_right hN hx y m k (by omega) (hx.monotone (Fin.le_def.mpr (by simp))),
        hermiteCubicPanel_right (hx (Fin.lt_def.mpr (by simp))).ne, hermiteCubicPanel_left]
    · rfl

private lemma glueCubicPanels_eq_panel {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y m : Fin (N + 1) → ℝ) :
    ∀ (k : ℕ) (hk : k < N) (i : ℕ) (hi : i ≤ k) {t : ℝ},
      (t ∈ Icc (x ⟨i, by omega⟩) (x ⟨i + 1, by omega⟩) ∨ (i = 0 ∧ t ≤ x ⟨1, by omega⟩)) →
      glueCubicPanels hN x y m k hk t =
        hermiteCubicPanel (x ⟨i, by omega⟩) (x ⟨i + 1, by omega⟩)
          (y ⟨i, by omega⟩) (y ⟨i + 1, by omega⟩) (m ⟨i, by omega⟩) (m ⟨i + 1, by omega⟩) t
  | 0, _, 0, _, _, _ => rfl
  | k + 1, hk, i, hi, t, ht => by
    rcases eq_or_lt_of_le hi with rfl | hik
    · rcases ht with ht | ⟨h0, _⟩
      · exact glueCubicPanels_eq_right hN hx y m (k + 1) hk ht.1
      · omega
    · dsimp [glueCubicPanels]
      have hle : t ≤ x ⟨k + 1, by omega⟩ := by
        rcases ht with ht | ⟨rfl, ht⟩
        · exact ht.2.trans (hx.monotone (Fin.le_def.mpr (by dsimp; omega)))
        · exact ht.trans (hx.monotone (Fin.le_def.mpr (by dsimp; omega)))
      split_ifs with h
      · exact glueCubicPanels_eq_panel hN hx y m k (by omega) i (by omega) ht
      · exact absurd hle h

private lemma piecewiseCubicHermite_eq_glueCubicPanels {N : ℕ} (hN : 1 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (y m : Fin (N + 1) → ℝ) (t : ℝ) :
    piecewiseCubicHermite x y m t = glueCubicPanels hN x y m (N - 1) (by omega) t := by
  by_cases ht0 : t ≤ x ⟨1, by omega⟩
  · rw [piecewiseCubicHermite_eq_panel_zero_of_le hN hx y m ht0,
      glueCubicPanels_eq_panel hN hx y m (N - 1) (by omega) 0 (Nat.zero_le _) (Or.inr ⟨rfl, ht0⟩)]
    rfl
  · by_cases htN : x ⟨N - 1, by omega⟩ ≤ t
    · rw [piecewiseCubicHermite_eq_panel_last_of_ge hN hx y m htN,
        glueCubicPanels_eq_right hN hx y m (N - 1) (by omega) htN]
      have hlast : (⟨N - 1 + 1, by omega⟩ : Fin (N + 1)) = Fin.last N := Fin.ext (by dsimp; omega)
      rw [hlast]
    · push Not at ht0 htN
      let S := Finset.univ.filter fun i : Fin N ↦ t < x i.succ
      have hS : S.Nonempty := ⟨⟨N - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le htN (hx.monotone (Fin.le_def.mpr (by dsimp [Fin.val_succ]; omega)))⟩⟩
      let i := S.min' hS
      have hi_lt : t < x i.succ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      have hi_ge : x i.castSucc ≤ t := by
        by_cases hi0 : i.1 = 0
        · have hi_eq : i.castSucc = 0 := Fin.ext hi0
          have hx01 : x 0 ≤ x ⟨1, by omega⟩ :=
            hx.monotone (Fin.le_def.mpr (by change (0 : ℕ) ≤ 1; omega))
          rw [hi_eq]; linarith
        · let j : Fin N := ⟨i.1 - 1, by omega⟩
          have hj_not : j ∉ S := fun hm ↦ (Finset.min'_le S j hm).not_gt
            (Fin.lt_def.mpr (by dsimp [j]; omega))
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj_not
          have hj_eq : j.succ = i.castSucc := Fin.ext (by
            simp only [Fin.val_succ, Fin.val_castSucc]; dsimp [j]; omega)
          exact hj_eq ▸ hj_not
      have hmem : t ∈ Icc (x i.castSucc) (x i.succ) := ⟨hi_ge, hi_lt.le⟩
      rw [piecewiseCubicHermite_eq_panel hN hx y m i hmem,
        glueCubicPanels_eq_panel hN hx y m (N - 1) (by omega) i.1 (by omega) (Or.inl hmem)]
      rfl

private lemma contDiff_if_le_of_iteratedDeriv_eq {n : ℕ} {c : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hmatch : ∀ i ≤ n, iteratedDeriv i f c = iteratedDeriv i g c) :
    ContDiff ℝ n (fun t ↦ if t ≤ c then f t else g t) := by
  have heq : (fun t ↦ if t ≤ c then f t else g t) =
      fun t ↦ (fun u ↦ if 0 ≤ u then g (u + c) else f (u + c)) (t - c) := by
    ext t
    rcases lt_trichotomy t c with hlt | rfl | hgt
    · simp [hlt.le, show ¬(0 ≤ t - c) by linarith]
    · simpa using hmatch 0 (Nat.zero_le n)
    · simp [show ¬(t ≤ c) by linarith, show (0 : ℝ) ≤ t - c by linarith]
  rw [heq]
  refine (ContDiff.if_nonneg (hg.comp (contDiff_id.add contDiff_const))
    (hf.comp (contDiff_id.add contDiff_const)) fun i hi ↦ ?_).comp
    (contDiff_id.sub contDiff_const)
  have h1 := congrFun (iteratedDeriv_comp_add_const i g c) 0
  have h2 := congrFun (iteratedDeriv_comp_add_const i f c) 0
  dsimp only [Function.comp_def, id_eq] at h1 h2 ⊢
  rw [h1, h2, zero_add]
  exact (hmatch i hi).symm

private lemma contDiff_glueCubicPanels {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y m : Fin (N + 1) → ℝ) {n : ℕ}
    (hmatch : ∀ (j : ℕ) (hj : j + 1 < N) (i : ℕ), i ≤ n →
      iteratedDeriv i (hermiteCubicPanel (x ⟨j, by omega⟩) (x ⟨j + 1, by omega⟩)
        (y ⟨j, by omega⟩) (y ⟨j + 1, by omega⟩) (m ⟨j, by omega⟩) (m ⟨j + 1, by omega⟩))
        (x ⟨j + 1, by omega⟩) =
      iteratedDeriv i (hermiteCubicPanel (x ⟨j + 1, by omega⟩) (x ⟨j + 2, by omega⟩)
        (y ⟨j + 1, by omega⟩) (y ⟨j + 2, by omega⟩) (m ⟨j + 1, by omega⟩) (m ⟨j + 2, by omega⟩))
        (x ⟨j + 1, by omega⟩)) :
    ∀ (k : ℕ) (hk : k < N), ContDiff ℝ n (glueCubicPanels hN x y m k hk)
  | 0, _ => (contDiff_hermiteCubicPanel ..).of_le le_top
  | k + 1, hk => by
    refine contDiff_if_le_of_iteratedDeriv_eq
      (contDiff_glueCubicPanels hN hx y m hmatch k (by omega))
      ((contDiff_hermiteCubicPanel ..).of_le le_top) fun i hi ↦ ?_
    have hk_lt : x ⟨k, by omega⟩ < x ⟨k + 1, by omega⟩ := hx (Fin.lt_def.mpr (by simp))
    have hev : glueCubicPanels hN x y m k (by omega) =ᶠ[𝓝 (x ⟨k + 1, by omega⟩)]
        hermiteCubicPanel (x ⟨k, by omega⟩) (x ⟨k + 1, by omega⟩)
          (y ⟨k, by omega⟩) (y ⟨k + 1, by omega⟩) (m ⟨k, by omega⟩) (m ⟨k + 1, by omega⟩) :=
      Filter.eventually_of_mem (eventually_gt_nhds hk_lt) fun _ hz ↦
        glueCubicPanels_eq_right hN hx y m k (by omega) hz.le
    rw [hev.iteratedDeriv_eq i]
    exact hmatch k hk i hi

/-- Global `C^1` regularity on `ℝ` of `piecewiseCubicHermite` for any strictly increasing
partition `x` with `1 ≤ N` and any nodal values/slopes `y, m`. -/
theorem contDiff_one_piecewiseCubicHermite {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y m : Fin (N + 1) → ℝ) :
    ContDiff ℝ 1 (piecewiseCubicHermite x y m) := by
  rw [show piecewiseCubicHermite x y m = glueCubicPanels hN x y m (N - 1) (by omega) from
    funext (piecewiseCubicHermite_eq_glueCubicPanels hN hx y m)]
  have hcd : ContDiff ℝ (1 : ℕ) (glueCubicPanels hN x y m (N - 1) (by omega)) := by
    refine contDiff_glueCubicPanels (n := 1) hN hx y m (fun j hj i hi ↦ ?_) (N - 1) (by omega)
    have hne1 : x ⟨j, by omega⟩ ≠ x ⟨j + 1, by omega⟩ := (hx (Fin.lt_def.mpr (by simp))).ne
    have hne2 : x ⟨j + 1, by omega⟩ ≠ x ⟨j + 2, by omega⟩ := (hx (Fin.lt_def.mpr (by simp))).ne
    by_cases hi0 : i = 0
    · subst hi0
      simp only [iteratedDeriv_zero, hermiteCubicPanel_right hne1, hermiteCubicPanel_left]
    · obtain rfl : i = 1 := by omega
      simp only [iteratedDeriv_one, deriv_hermiteCubicPanel_right hne1,
        deriv_hermiteCubicPanel_left hne2]
  exact_mod_cast hcd

/-- Derivative of `piecewiseCubicHermite` at every node `x k` equals `m k`. -/
theorem hasDerivAt_piecewiseCubicHermite_node {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y m : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    HasDerivAt (piecewiseCubicHermite x y m) (m k) (x k) := by
  by_cases hk0 : k.1 = 0
  · obtain rfl : k = 0 := Fin.ext hk0
    have hlt : x 0 < x ⟨1, by omega⟩ := hx (Fin.lt_def.mpr (by simp))
    have hev : piecewiseCubicHermite x y m =ᶠ[𝓝 (x 0)]
        hermiteCubicPanel (x 0) (x ⟨1, by omega⟩) (y 0) (y ⟨1, by omega⟩)
          (m 0) (m ⟨1, by omega⟩) :=
      Filter.eventually_of_mem (eventually_lt_nhds hlt) fun _ ht ↦
        piecewiseCubicHermite_eq_panel_zero_of_le hN hx y m ht.le
    exact ((hasDerivAt_hermiteCubicPanel ..).congr_of_eventuallyEq hev).congr_deriv
      (eval_derivative_hermiteCubicPanelPoly_left hlt.ne _ _ _ _)
  · by_cases hkN : k.1 = N
    · obtain rfl : k = Fin.last N := Fin.ext hkN
      have hlt : x ⟨N - 1, by omega⟩ < x (Fin.last N) :=
        hx (Fin.lt_def.mpr (by simp; omega))
      have hev : piecewiseCubicHermite x y m =ᶠ[𝓝 (x (Fin.last N))]
          hermiteCubicPanel (x ⟨N - 1, by omega⟩) (x (Fin.last N)) (y ⟨N - 1, by omega⟩)
            (y (Fin.last N)) (m ⟨N - 1, by omega⟩) (m (Fin.last N)) :=
        Filter.eventually_of_mem (eventually_gt_nhds hlt) fun _ ht ↦
          piecewiseCubicHermite_eq_panel_last_of_ge hN hx y m ht.le
      exact ((hasDerivAt_hermiteCubicPanel ..).congr_of_eventuallyEq hev).congr_deriv
        (eval_derivative_hermiteCubicPanelPoly_right hlt.ne _ _ _ _)
    · have hC1 := (contDiff_one_piecewiseCubicHermite hN hx y m).differentiable one_ne_zero (x k)
      let i : Fin N := ⟨k.1, by omega⟩
      have hic : i.castSucc = k := Fin.ext rfl
      have hw : HasDerivWithinAt (piecewiseCubicHermite x y m) (m k)
          (Icc (x i.castSucc) (x i.succ)) (x k) := by
        have hd := (hasDerivAt_hermiteCubicPanel (x i.castSucc) (x i.succ) (y i.castSucc)
          (y i.succ) (m i.castSucc) (m i.succ) (x k)).hasDerivWithinAt
          (s := Icc (x i.castSucc) (x i.succ))
        rw [← hic, eval_derivative_hermiteCubicPanelPoly_left (hx i.castSucc_lt_succ).ne] at hd
        refine hd.congr (fun _ ht ↦ piecewiseCubicHermite_eq_panel hN hx y m i ht) ?_
        rw [hic, piecewiseCubicHermite_node hN hx y m k, ← hic, hermiteCubicPanel_left]
      have huniq := uniqueDiffOn_Icc (hx i.castSucc_lt_succ) (x k)
        (hic ▸ left_mem_Icc.mpr (hx i.castSucc_lt_succ).le)
      exact (hw.derivWithin huniq ▸ hC1.derivWithin huniq ▸ hC1.hasDerivAt)

end PiecewiseHermite

/-! ### 3. Tridiagonal Slope System and Strict Diagonal Dominance Maximum Principle -/

section SlopeSystem

/-- Left weight `μ_j = (x_{j+2} - x_{j+1}) / (x_{j+2} - x_j)` at interior node `j + 1`. -/
noncomputable def splineSlopeMu {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin (N - 1)) : ℝ :=
  (x ⟨j.1 + 2, by omega⟩ - x ⟨j.1 + 1, by omega⟩) /
    (x ⟨j.1 + 2, by omega⟩ - x ⟨j.1, by omega⟩)

/-- Right weight `λ_j = (x_{j+1} - x_j) / (x_{j+2} - x_j)` at interior node `j + 1`. -/
noncomputable def splineSlopeLambda {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin (N - 1)) : ℝ :=
  (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) /
    (x ⟨j.1 + 2, by omega⟩ - x ⟨j.1, by omega⟩)

theorem splineSlopeMu_def {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin (N - 1)) :
    splineSlopeMu x j = (x ⟨j.1 + 2, by omega⟩ - x ⟨j.1 + 1, by omega⟩) /
      (x ⟨j.1 + 2, by omega⟩ - x ⟨j.1, by omega⟩) := rfl

theorem splineSlopeLambda_def {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin (N - 1)) :
    splineSlopeLambda x j = (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) /
      (x ⟨j.1 + 2, by omega⟩ - x ⟨j.1, by omega⟩) := rfl

/-- Strict positivity of `splineSlopeMu` when `x` is strictly increasing. -/
theorem splineSlopeMu_pos {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (j : Fin (N - 1)) :
    0 < splineSlopeMu x j :=
  div_pos (sub_pos.mpr (hx (Fin.lt_def.mpr (by simp))))
    (sub_pos.mpr (hx (Fin.lt_def.mpr (by simp))))

/-- Strict positivity of `splineSlopeLambda` when `x` is strictly increasing. -/
theorem splineSlopeLambda_pos {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (j : Fin (N - 1)) :
    0 < splineSlopeLambda x j :=
  div_pos (sub_pos.mpr (hx (Fin.lt_def.mpr (by simp))))
    (sub_pos.mpr (hx (Fin.lt_def.mpr (by simp))))

/-- Partition of unity `μ_j + λ_j = 1` when `x` is strictly increasing. -/
@[simp, grind =]
theorem splineSlopeMu_add_splineSlopeLambda {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (j : Fin (N - 1)) :
    splineSlopeMu x j + splineSlopeLambda x j = 1 := by
  have hne : x ⟨j.1 + 2, by omega⟩ - x ⟨j.1, by omega⟩ ≠ 0 :=
    (sub_pos.mpr (hx (Fin.lt_def.mpr (by simp)))).ne'
  rw [splineSlopeMu_def, splineSlopeLambda_def, ← add_div]; field_simp [hne]; ring

/-- Extend interior slopes `mInt : Fin (N - 1) → ℝ` with clamped boundary slopes `df₀, dfN` to all
`N + 1` nodes `Fin (N + 1)`. -/
def extendSlopes {N : ℕ} (df₀ dfN : ℝ) (mInt : Fin (N - 1) → ℝ) (k : Fin (N + 1)) : ℝ :=
  if hk0 : k.1 = 0 then df₀ else if hkN : k.1 = N then dfN else mInt ⟨k.1 - 1, by omega⟩

theorem extendSlopes_def {N : ℕ} (df₀ dfN : ℝ) (mInt : Fin (N - 1) → ℝ) (k : Fin (N + 1)) :
    extendSlopes df₀ dfN mInt k =
      if hk0 : k.1 = 0 then df₀ else if hkN : k.1 = N then dfN else mInt ⟨k.1 - 1, by omega⟩ :=
  rfl

@[simp, grind =]
theorem extendSlopes_zero {N : ℕ} (df₀ dfN : ℝ) (mInt : Fin (N - 1) → ℝ) :
    extendSlopes df₀ dfN mInt 0 = df₀ := by simp [extendSlopes_def]

@[simp, grind =]
theorem extendSlopes_last {N : ℕ} (hN : 1 ≤ N) (df₀ dfN : ℝ) (mInt : Fin (N - 1) → ℝ) :
    extendSlopes df₀ dfN mInt (Fin.last N) = dfN := by
  have h0 : N ≠ 0 := by omega
  simp [extendSlopes_def, h0]

@[simp, grind =]
theorem extendSlopes_interior {N : ℕ} (df₀ dfN : ℝ) (mInt : Fin (N - 1) → ℝ) (j : Fin (N - 1)) :
    extendSlopes df₀ dfN mInt ⟨j.1 + 1, by omega⟩ = mInt j := by
  have hN : j.1 + 1 ≠ N := by omega
  simp [extendSlopes_def, hN]

private lemma extendSlopes_split {N : ℕ} (df₀ dfN : ℝ) (mInt : Fin (N - 1) → ℝ)
    (k : Fin (N + 1)) :
    extendSlopes df₀ dfN mInt k =
      extendSlopes 0 0 mInt k + extendSlopes df₀ dfN (0 : Fin (N - 1) → ℝ) k := by
  simp only [extendSlopes_def]; split_ifs <;> simp

private lemma extendSlopes_zero_add {N : ℕ} (u v : Fin (N - 1) → ℝ) (k : Fin (N + 1)) :
    extendSlopes 0 0 (u + v) k = extendSlopes 0 0 u k + extendSlopes 0 0 v k := by
  simp only [extendSlopes_def, Pi.add_apply]; split_ifs <;> simp

private lemma extendSlopes_zero_smul {N : ℕ} (c : ℝ) (u : Fin (N - 1) → ℝ) (k : Fin (N + 1)) :
    extendSlopes 0 0 (c • u) k = c * extendSlopes 0 0 u k := by
  simp only [extendSlopes_def, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- Tridiagonal linear operator on interior nodal slopes `Fin (N - 1) → ℝ` enforcing `C^2`
continuity of a clamped cubic spline at every interior knot. -/
noncomputable def splineSlopeOperator {N : ℕ} (x : Fin (N + 1) → ℝ) :
    (Fin (N - 1) → ℝ) →ₗ[ℝ] (Fin (N - 1) → ℝ) where
  toFun mInt j :=
    splineSlopeMu x j * extendSlopes 0 0 mInt ⟨j.1, by omega⟩ +
      2 * mInt j +
      splineSlopeLambda x j * extendSlopes 0 0 mInt ⟨j.1 + 2, by omega⟩
  map_add' u v := by ext j; simp only [Pi.add_apply, extendSlopes_zero_add]; ring
  map_smul' c u := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, extendSlopes_zero_smul]; ring

@[simp, grind =]
theorem splineSlopeOperator_apply {N : ℕ} (x : Fin (N + 1) → ℝ) (mInt : Fin (N - 1) → ℝ)
    (j : Fin (N - 1)) :
    splineSlopeOperator x mInt j =
      splineSlopeMu x j * extendSlopes 0 0 mInt ⟨j.1, by omega⟩ +
        2 * mInt j +
        splineSlopeLambda x j * extendSlopes 0 0 mInt ⟨j.1 + 2, by omega⟩ := rfl

/-- Right-hand side of the clamped cubic spline slope system for partition `x`, nodal values `y`,
and boundary derivatives `df₀, dfN`. -/
noncomputable def splineSlopeRHS {N : ℕ} (x y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) :
    Fin (N - 1) → ℝ := fun j ↦
  3 * splineSlopeMu x j * ((y ⟨j.1 + 1, by omega⟩ - y ⟨j.1, by omega⟩) /
      (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩)) +
    3 * splineSlopeLambda x j * ((y ⟨j.1 + 2, by omega⟩ - y ⟨j.1 + 1, by omega⟩) /
      (x ⟨j.1 + 2, by omega⟩ - x ⟨j.1 + 1, by omega⟩)) -
    (splineSlopeMu x j * extendSlopes df₀ dfN (0 : Fin (N - 1) → ℝ) ⟨j.1, by omega⟩ +
      splineSlopeLambda x j * extendSlopes df₀ dfN (0 : Fin (N - 1) → ℝ) ⟨j.1 + 2, by omega⟩)

@[simp, grind =]
theorem splineSlopeRHS_apply {N : ℕ} (x y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) (j : Fin (N - 1)) :
    splineSlopeRHS x y df₀ dfN j =
      3 * splineSlopeMu x j * ((y ⟨j.1 + 1, by omega⟩ - y ⟨j.1, by omega⟩) /
          (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩)) +
        3 * splineSlopeLambda x j * ((y ⟨j.1 + 2, by omega⟩ - y ⟨j.1 + 1, by omega⟩) /
          (x ⟨j.1 + 2, by omega⟩ - x ⟨j.1 + 1, by omega⟩)) -
        (splineSlopeMu x j * extendSlopes df₀ dfN (0 : Fin (N - 1) → ℝ) ⟨j.1, by omega⟩ +
          splineSlopeLambda x j *
            extendSlopes df₀ dfN (0 : Fin (N - 1) → ℝ) ⟨j.1 + 2, by omega⟩) := rfl

/-- Equivalence between `splineSlopeOperator x mInt = splineSlopeRHS x y df₀ dfN` and matching of
left and right panel second derivatives at every interior knot. -/
theorem splineSlopeOperator_eq_splineSlopeRHS_iff {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) (mInt : Fin (N - 1) → ℝ) :
    splineSlopeOperator x mInt = splineSlopeRHS x y df₀ dfN ↔
      ∀ j : Fin (N - 1),
        let m := extendSlopes df₀ dfN mInt
        (hermiteCubicPanelPoly (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)
          (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩)
          (m ⟨j.1, by omega⟩) (m ⟨j.1 + 1, by omega⟩)).derivative.derivative.eval
            (x ⟨j.1 + 1, by omega⟩) =
        (hermiteCubicPanelPoly (x ⟨j.1 + 1, by omega⟩) (x ⟨j.1 + 2, by omega⟩)
          (y ⟨j.1 + 1, by omega⟩) (y ⟨j.1 + 2, by omega⟩)
          (m ⟨j.1 + 1, by omega⟩) (m ⟨j.1 + 2, by omega⟩)).derivative.derivative.eval
            (x ⟨j.1 + 1, by omega⟩) := by
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  dsimp only
  have h1 : x ⟨j.1, by omega⟩ ≠ x ⟨j.1 + 1, by omega⟩ := (hx (Fin.lt_def.mpr (by simp))).ne
  have h2 : x ⟨j.1 + 1, by omega⟩ ≠ x ⟨j.1 + 2, by omega⟩ := (hx (Fin.lt_def.mpr (by simp))).ne
  have hL_pos : 0 < x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩ :=
    sub_pos.mpr (hx (Fin.lt_def.mpr (by simp)))
  have hR_pos : 0 < x ⟨j.1 + 2, by omega⟩ - x ⟨j.1 + 1, by omega⟩ :=
    sub_pos.mpr (hx (Fin.lt_def.mpr (by simp)))
  have hT_pos : 0 < x ⟨j.1 + 2, by omega⟩ - x ⟨j.1, by omega⟩ := by linarith
  rw [eval_secondDerivative_hermiteCubicPanelPoly_right h1,
    eval_secondDerivative_hermiteCubicPanelPoly_left h2]
  simp only [splineSlopeOperator_apply, splineSlopeRHS_apply, splineSlopeMu_def,
    splineSlopeLambda_def, extendSlopes_split df₀ dfN mInt ⟨j.1, by omega⟩,
    extendSlopes_interior df₀ dfN mInt j, extendSlopes_split df₀ dfN mInt ⟨j.1 + 2, by omega⟩]
  constructor
  · intro heq
    have hmul := congrArg (fun z ↦ 2 * ((x ⟨j.1 + 2, by omega⟩ - x ⟨j.1, by omega⟩) /
      ((x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) *
        (x ⟨j.1 + 2, by omega⟩ - x ⟨j.1 + 1, by omega⟩))) * z) heq
    field_simp [hL_pos.ne', hR_pos.ne', hT_pos.ne'] at hmul ⊢; linarith
  · intro heq
    have hmul := congrArg (fun z ↦ ((x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) *
      (x ⟨j.1 + 2, by omega⟩ - x ⟨j.1 + 1, by omega⟩)) /
      (2 * (x ⟨j.1 + 2, by omega⟩ - x ⟨j.1, by omega⟩)) * z) heq
    field_simp [hL_pos.ne', hR_pos.ne', hT_pos.ne'] at hmul ⊢; linarith

/-- Strict diagonal dominance maximum principle (componentwise existence form): every entry `|e j|`
is bounded by some entry `|(splineSlopeOperator x e) k|`. -/
theorem exists_abs_le_splineSlopeOperator {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (e : Fin (N - 1) → ℝ) (j : Fin (N - 1)) :
    ∃ k : Fin (N - 1), |e j| ≤ |(splineSlopeOperator x e) k| := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k ↦ |e k|) ⟨j, Finset.mem_univ j⟩
  refine ⟨k₀, (hk₀ j (Finset.mem_univ j)).trans ?_⟩
  have hext : ∀ a : Fin (N + 1), |extendSlopes 0 0 e a| ≤ |e k₀| := fun a ↦ by
    by_cases hk0 : a.1 = 0
    · simp [extendSlopes_def, hk0]
    · by_cases hkN : a.1 = N
      · simp [extendSlopes_def, hkN]
      · simp [extendSlopes_def, hk0, hkN, hk₀ _ (Finset.mem_univ _)]
  have hrow : 2 * e k₀ = (splineSlopeOperator x e) k₀ -
      (splineSlopeMu x k₀ * extendSlopes 0 0 e ⟨k₀.1, by omega⟩ +
        splineSlopeLambda x k₀ * extendSlopes 0 0 e ⟨k₀.1 + 2, by omega⟩) := by
    simp only [splineSlopeOperator_apply]; ring
  have hmu := splineSlopeMu_pos hx k₀
  have hlam := splineSlopeLambda_pos hx k₀
  have htri : |splineSlopeMu x k₀ * extendSlopes 0 0 e ⟨k₀.1, by omega⟩ +
      splineSlopeLambda x k₀ * extendSlopes 0 0 e ⟨k₀.1 + 2, by omega⟩| ≤ |e k₀| :=
    calc _ ≤ splineSlopeMu x k₀ * |extendSlopes 0 0 e ⟨k₀.1, by omega⟩| +
              splineSlopeLambda x k₀ * |extendSlopes 0 0 e ⟨k₀.1 + 2, by omega⟩| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos hmu, abs_of_pos hlam])
      _ ≤ splineSlopeMu x k₀ * |e k₀| + splineSlopeLambda x k₀ * |e k₀| :=
          add_le_add (mul_le_mul_of_nonneg_left (hext _) hmu.le)
            (mul_le_mul_of_nonneg_left (hext _) hlam.le)
      _ = |e k₀| := by rw [← add_mul, splineSlopeMu_add_splineSlopeLambda hx k₀, one_mul]
  have h2 : 2 * |e k₀| ≤ |(splineSlopeOperator x e) k₀| + |e k₀| :=
    calc 2 * |e k₀| = |2 * e k₀| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ |(splineSlopeOperator x e) k₀| +
            |splineSlopeMu x k₀ * extendSlopes 0 0 e ⟨k₀.1, by omega⟩ +
              splineSlopeLambda x k₀ * extendSlopes 0 0 e ⟨k₀.1 + 2, by omega⟩| :=
          hrow ▸ abs_sub _ _
      _ ≤ |(splineSlopeOperator x e) k₀| + |e k₀| := add_le_add_right htri _
  linarith

/-- Maximum-norm diagonal dominance estimate for `splineSlopeOperator`. -/
theorem abs_le_max_splineSlopeOperator {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (e : Fin (N - 1) → ℝ) (j : Fin (N - 1)) :
    |e j| ≤ Finset.univ.sup' ⟨j, Finset.mem_univ j⟩ (fun k ↦ |(splineSlopeOperator x e) k|) :=
  let ⟨k, hk⟩ := exists_abs_le_splineSlopeOperator hx e j
  hk.trans (Finset.le_sup' (fun k ↦ |(splineSlopeOperator x e) k|) (Finset.mem_univ k))

/-- If every entry of `splineSlopeOperator x e` is bounded by `M`, then every entry of `e` is
bounded by `M`. -/
theorem abs_le_of_forall_abs_splineSlopeOperator_le {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (e : Fin (N - 1) → ℝ) {M : ℝ}
    (hM : ∀ k : Fin (N - 1), |(splineSlopeOperator x e) k| ≤ M) (j : Fin (N - 1)) :
    |e j| ≤ M :=
  let ⟨k, hk⟩ := exists_abs_le_splineSlopeOperator hx e j
  hk.trans (hM k)

/-- Injectivity of `splineSlopeOperator x` whenever `x` is strictly increasing. -/
theorem injective_splineSlopeOperator {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) :
    Function.Injective (splineSlopeOperator x) := by
  rw [injective_iff_map_eq_zero]
  intro e he; ext j
  exact abs_nonpos_iff.mp
    (abs_le_of_forall_abs_splineSlopeOperator_le hx e (M := 0) (fun k ↦ by rw [he]; simp) j)

/-- Bijectivity of `splineSlopeOperator x` on `Fin (N - 1) → ℝ` whenever `x` is strictly
increasing. -/
theorem bijective_splineSlopeOperator {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) :
    Function.Bijective (splineSlopeOperator x) :=
  ⟨injective_splineSlopeOperator hx,
    LinearMap.injective_iff_surjective.mp (injective_splineSlopeOperator hx)⟩

/-- Unique solvability of the clamped cubic spline interior slope system. -/
theorem existsUnique_splineSlopes {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) :
    ∃! mInt : Fin (N - 1) → ℝ, splineSlopeOperator x mInt = splineSlopeRHS x y df₀ dfN :=
  (bijective_splineSlopeOperator hx).existsUnique (splineSlopeRHS x y df₀ dfN)

/-- Canonical interior nodal slopes of the clamped cubic spline (returning `0` if `x` is not
strictly increasing). -/
noncomputable def splineSlopes {N : ℕ} (x y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) :
    Fin (N - 1) → ℝ :=
  if hx : StrictMono x then
    (LinearEquiv.ofBijective (splineSlopeOperator x) (bijective_splineSlopeOperator hx)).symm
      (splineSlopeRHS x y df₀ dfN)
  else 0

/-- `splineSlopes` solves `splineSlopeOperator x mInt = splineSlopeRHS x y df₀ dfN`. -/
theorem splineSlopeOperator_splineSlopes {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) :
    splineSlopeOperator x (splineSlopes x y df₀ dfN) = splineSlopeRHS x y df₀ dfN := by
  simp only [splineSlopes, dite_eq_left_of_eq_true (eq_true hx)]
  exact (LinearEquiv.ofBijective (splineSlopeOperator x)
    (bijective_splineSlopeOperator hx)).apply_symm_apply _

/-- Any solution to `splineSlopeOperator x mInt = splineSlopeRHS x y df₀ dfN` equals
`splineSlopes`. -/
theorem eq_splineSlopes_of_splineSlopeOperator_eq {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {y : Fin (N + 1) → ℝ} {df₀ dfN : ℝ} {mInt : Fin (N - 1) → ℝ}
    (hm : splineSlopeOperator x mInt = splineSlopeRHS x y df₀ dfN) :
    mInt = splineSlopes x y df₀ dfN :=
  injective_splineSlopeOperator hx (hm.trans (splineSlopeOperator_splineSlopes hx y df₀ dfN).symm)

/-- The `C^2` clamped cubic spline interpolating `(x k, y k)` with endpoint derivatives `df₀, dfN`.
-/
noncomputable def clampedCubicSpline {N : ℕ} (x y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) : ℝ → ℝ :=
  piecewiseCubicHermite x y (extendSlopes df₀ dfN (splineSlopes x y df₀ dfN))

theorem clampedCubicSpline_def {N : ℕ} (x y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) :
    clampedCubicSpline x y df₀ dfN =
      piecewiseCubicHermite x y (extendSlopes df₀ dfN (splineSlopes x y df₀ dfN)) := rfl

/-- The `C^2` clamped cubic spline interpolating a function `f : ℝ → ℝ` at nodes `x` with clamped
endpoint derivatives `deriv f (x 0)` and `deriv f (x (Fin.last N))`. -/
noncomputable def clampedCubicSplineFn {N : ℕ} (x : Fin (N + 1) → ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  clampedCubicSpline x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N)))

theorem clampedCubicSplineFn_def {N : ℕ} (x : Fin (N + 1) → ℝ) (f : ℝ → ℝ) :
    clampedCubicSplineFn x f =
      clampedCubicSpline x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N))) := rfl

@[simp]
theorem clampedCubicSpline_node {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) (k : Fin (N + 1)) :
    clampedCubicSpline x y df₀ dfN (x k) = y k :=
  piecewiseCubicHermite_node hN hx y _ k

@[simp]
theorem clampedCubicSplineFn_node {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (f : ℝ → ℝ) (k : Fin (N + 1)) :
    clampedCubicSplineFn x f (x k) = f (x k) :=
  clampedCubicSpline_node hN hx (f ∘ x) _ _ k

end SlopeSystem

/-! ### 4. Verification of `IsClampedCubicSplineOn`, Uniqueness, and Cubic Exactness -/

section ClampedCubicSplineProperties

/-- Predicate characterizing a `C^2` clamped cubic spline interpolant on `[x 0, x (Fin.last N)]`
with nodal values `y` and endpoint derivatives `df₀, dfN`. -/
def IsClampedCubicSplineOn {N : ℕ} (x y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) (s : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 s (Icc (x 0) (x (Fin.last N))) ∧
    (∀ i : Fin N, ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
      ∀ t ∈ Icc (x i.castSucc) (x i.succ), s t = p.eval t) ∧
    (∀ k : Fin (N + 1), s (x k) = y k) ∧
    HasDerivWithinAt s df₀ (Icc (x 0) (x (Fin.last N))) (x 0) ∧
    HasDerivWithinAt s dfN (Icc (x 0) (x (Fin.last N))) (x (Fin.last N))

theorem isClampedCubicSplineOn_def {N : ℕ} (x y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) (s : ℝ → ℝ) :
    IsClampedCubicSplineOn x y df₀ dfN s =
      (ContDiffOn ℝ 2 s (Icc (x 0) (x (Fin.last N))) ∧
        (∀ i : Fin N, ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
          ∀ t ∈ Icc (x i.castSucc) (x i.succ), s t = p.eval t) ∧
        (∀ k : Fin (N + 1), s (x k) = y k) ∧
        HasDerivWithinAt s df₀ (Icc (x 0) (x (Fin.last N))) (x 0) ∧
        HasDerivWithinAt s dfN (Icc (x 0) (x (Fin.last N))) (x (Fin.last N))) := rfl

/-- `clampedCubicSpline x y df₀ dfN` is globally `C^2` on all of `ℝ` for `1 ≤ N` and strictly
increasing `x`. -/
theorem contDiff_two_clampedCubicSpline {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) :
    ContDiff ℝ 2 (clampedCubicSpline x y df₀ dfN) := by
  let m := extendSlopes df₀ dfN (splineSlopes x y df₀ dfN)
  rw [show clampedCubicSpline x y df₀ dfN = glueCubicPanels hN x y m (N - 1) (by omega) from
    funext (piecewiseCubicHermite_eq_glueCubicPanels hN hx y m)]
  have h2match := (splineSlopeOperator_eq_splineSlopeRHS_iff hx y df₀ dfN
    (splineSlopes x y df₀ dfN)).mp (splineSlopeOperator_splineSlopes hx y df₀ dfN)
  have hcd : ContDiff ℝ (2 : ℕ) (glueCubicPanels hN x y m (N - 1) (by omega)) := by
    refine contDiff_glueCubicPanels (n := 2) hN hx y m (fun j hj i hi ↦ ?_) (N - 1) (by omega)
    have hne1 : x ⟨j, by omega⟩ ≠ x ⟨j + 1, by omega⟩ := (hx (Fin.lt_def.mpr (by simp))).ne
    have hne2 : x ⟨j + 1, by omega⟩ ≠ x ⟨j + 2, by omega⟩ := (hx (Fin.lt_def.mpr (by simp))).ne
    by_cases hi0 : i = 0
    · subst hi0
      simp only [iteratedDeriv_zero, hermiteCubicPanel_right hne1, hermiteCubicPanel_left]
    · by_cases hi1 : i = 1
      · subst hi1
        simp only [iteratedDeriv_one, deriv_hermiteCubicPanel_right hne1,
          deriv_hermiteCubicPanel_left hne2]
      · obtain rfl : i = 2 := by omega
        have h2m := h2match ⟨j, by omega⟩
        dsimp only at h2m
        rw [hermiteCubicPanel_eq_eval_fun, hermiteCubicPanel_eq_eval_fun,
          Polynomial.iteratedDeriv, Polynomial.iteratedDeriv]
        simpa [Function.iterate_succ, Function.iterate_zero] using h2m
  exact_mod_cast hcd

/-- Existence verification: `clampedCubicSpline x y df₀ dfN` satisfies `IsClampedCubicSplineOn`.
-/
theorem isClampedCubicSplineOn_clampedCubicSpline {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) :
    IsClampedCubicSplineOn x y df₀ dfN (clampedCubicSpline x y df₀ dfN) := by
  let m := extendSlopes df₀ dfN (splineSlopes x y df₀ dfN)
  refine ⟨(contDiff_two_clampedCubicSpline hN hx y df₀ dfN).contDiffOn, ?_, ?_, ?_, ?_⟩
  · exact fun i ↦ ⟨hermiteCubicPanelPoly (x i.castSucc) (x i.succ) (y i.castSucc) (y i.succ)
        (m i.castSucc) (m i.succ), natDegree_hermiteCubicPanelPoly_le .., fun t ht ↦
      piecewiseCubicHermite_eq_panel hN hx y m i ht⟩
  · exact clampedCubicSpline_node hN hx y df₀ dfN
  · simpa [m, clampedCubicSpline_def] using
      (hasDerivAt_piecewiseCubicHermite_node hN hx y m 0).hasDerivWithinAt
  · simpa [m, clampedCubicSpline_def, extendSlopes_last hN] using
      (hasDerivAt_piecewiseCubicHermite_node hN hx y m (Fin.last N)).hasDerivWithinAt

/-- Locate a panel `i : Fin N` containing `t ∈ [x 0, x (Fin.last N)]`. -/
theorem exists_panel_mem_Icc {N : ℕ} (hN : 1 ≤ N) (x : Fin (N + 1) → ℝ)
    {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last N))) :
    ∃ i : Fin N, t ∈ Icc (x i.castSucc) (x i.succ) := by
  classical
  let S := Finset.univ.filter fun i : Fin N ↦ t ≤ x i.succ
  have hS : S.Nonempty := ⟨⟨N - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have hlast : (⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ : Fin N).succ = Fin.last N :=
      Fin.ext (by simp; omega)
    exact hlast ▸ ht.2⟩⟩
  let i := S.min' hS
  refine ⟨i, ?_, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2⟩
  by_cases hi0 : i.1 = 0
  · simpa [show i.castSucc = 0 from Fin.ext hi0] using ht.1
  · let j : Fin N := ⟨i.1 - 1, by omega⟩
    have hj_not : j ∉ S := fun hm ↦ (Finset.min'_le S j hm).not_gt
      (Fin.lt_def.mpr (by dsimp [j]; omega))
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj_not
    have hj_eq : j.succ = i.castSucc := Fin.ext (by
      simp only [Fin.val_succ, Fin.val_castSucc]; dsimp [j]; omega)
    exact hj_eq ▸ hj_not.le

/-- Uniqueness of clamped cubic splines: every `s` satisfying `IsClampedCubicSplineOn x y df₀ dfN`
agrees with `clampedCubicSpline x y df₀ dfN` on `[x 0, x (Fin.last N)]`. -/
theorem eqOn_of_isClampedCubicSplineOn {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {y : Fin (N + 1) → ℝ} {df₀ dfN : ℝ} {s : ℝ → ℝ}
    (hs : IsClampedCubicSplineOn x y df₀ dfN s) :
    EqOn s (clampedCubicSpline x y df₀ dfN) (Icc (x 0) (x (Fin.last N))) := by
  rcases hs with ⟨hsC2, hspoly, hsnode, hsd0, hsdN⟩
  let I := Icc (x 0) (x (Fin.last N))
  have hx0N : x 0 < x (Fin.last N) := hx (Fin.lt_def.mpr (by simp; omega))
  have hIuniq : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hx0N
  let m : Fin (N + 1) → ℝ := fun k ↦ derivWithin s I (x k)
  have hm0 : m 0 = df₀ := hsd0.derivWithin (hIuniq (x 0) (left_mem_Icc.mpr hx0N.le))
  have hmN : m (Fin.last N) = dfN :=
    hsdN.derivWithin (hIuniq (x (Fin.last N)) (right_mem_Icc.mpr hx0N.le))
  have hpanel : ∀ i : Fin N, ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
      (∀ t ∈ Icc (x i.castSucc) (x i.succ), s t = p.eval t) ∧
      (∀ t ∈ Icc (x i.castSucc) (x i.succ), derivWithin s I t = p.derivative.eval t) ∧
      (∀ t ∈ Icc (x i.castSucc) (x i.succ),
        derivWithin (derivWithin s I) I t = p.derivative.derivative.eval t) := by
    intro i
    obtain ⟨p, hpdeg, hpeq⟩ := hspoly i
    have hxi : x i.castSucc < x i.succ := hx i.castSucc_lt_succ
    have hJuniq : UniqueDiffOn ℝ (Icc (x i.castSucc) (x i.succ)) := uniqueDiffOn_Icc hxi
    have hJI : Icc (x i.castSucc) (x i.succ) ⊆ I :=
      Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
    have hderiv1 : ∀ t ∈ Icc (x i.castSucc) (x i.succ),
        derivWithin s I t = p.derivative.eval t := fun t ht ↦ by
      have hs_d := ((hsC2.differentiableOn (by norm_num)) t (hJI ht)).hasDerivWithinAt.mono hJI
      have hp_d := (p.hasDerivWithinAt t _).congr (fun u hu ↦ hpeq u hu) (hpeq t ht)
      exact (hs_d.derivWithin (hJuniq t ht)).symm.trans (hp_d.derivWithin (hJuniq t ht))
    have hderiv2 : ∀ t ∈ Icc (x i.castSucc) (x i.succ),
        derivWithin (derivWithin s I) I t = p.derivative.derivative.eval t := fun t ht ↦ by
      have hs1_diff : DifferentiableOn ℝ (derivWithin s I) I :=
        (hsC2.derivWithin hIuniq (by norm_num)).differentiableOn one_ne_zero
      have hs2_d := (hs1_diff t (hJI ht)).hasDerivWithinAt.mono hJI
      have hp2_d := (p.derivative.hasDerivWithinAt t _).congr
        (fun u hu ↦ hderiv1 u hu) (hderiv1 t ht)
      exact (hs2_d.derivWithin (hJuniq t ht)).symm.trans (hp2_d.derivWithin (hJuniq t ht))
    exact ⟨p, hpdeg, hpeq, hderiv1, hderiv2⟩
  choose p hpdeg hpeq hpderiv1 hpderiv2 using hpanel
  have hppoly : ∀ i : Fin N, p i = hermiteCubicPanelPoly (x i.castSucc) (x i.succ)
      (y i.castSucc) (y i.succ) (m i.castSucc) (m i.succ) := fun i ↦ by
    have hxi : x i.castSucc < x i.succ := hx i.castSucc_lt_succ
    exact eq_hermiteCubicPanelPoly_of_natDegree_le_three hxi.ne (hpdeg i)
      ((hpeq i _ (left_mem_Icc.mpr hxi.le)).symm.trans (hsnode i.castSucc))
      ((hpeq i _ (right_mem_Icc.mpr hxi.le)).symm.trans (hsnode i.succ))
      ((hpderiv1 i _ (left_mem_Icc.mpr hxi.le)).symm)
      ((hpderiv1 i _ (right_mem_Icc.mpr hxi.le)).symm)
  let mInt : Fin (N - 1) → ℝ := fun j ↦ m ⟨j.1 + 1, by omega⟩
  have hm_eq : m = extendSlopes df₀ dfN mInt := by
    ext k; simp only [extendSlopes_def]
    split_ifs with hk0 hkN
    · rw [show k = 0 from Fin.ext hk0, hm0]
    · rw [show k = Fin.last N from Fin.ext hkN, hmN]
    · exact congrArg m (Fin.ext (by simp; omega))
  have hmInt_eq : mInt = splineSlopes x y df₀ dfN := by
    refine eq_splineSlopes_of_splineSlopeOperator_eq hx ?_
    rw [splineSlopeOperator_eq_splineSlopeRHS_iff hx y df₀ dfN mInt]
    intro j
    let iL : Fin N := ⟨j.1, by omega⟩
    let iR : Fin N := ⟨j.1 + 1, by omega⟩
    have hiL_succ : iL.succ = ⟨j.1 + 1, by omega⟩ := Fin.ext rfl
    have hiR_cast : iR.castSucc = ⟨j.1 + 1, by omega⟩ := Fin.ext rfl
    have hcL0 : iL.castSucc = ⟨j.1, by omega⟩ := Fin.ext rfl
    have hcR1 : iR.succ = ⟨j.1 + 2, by omega⟩ := Fin.ext rfl
    have heq2 :=
      (hpderiv2 iL _ (hiL_succ ▸ right_mem_Icc.mpr (hx iL.castSucc_lt_succ).le)).symm.trans
        (hpderiv2 iR _ (hiR_cast ▸ left_mem_Icc.mpr (hx iR.castSucc_lt_succ).le))
    rw [hppoly iL, hppoly iR, hcL0, hiL_succ, hiR_cast, hcR1, hm_eq] at heq2
    exact heq2
  intro t ht
  obtain ⟨i, hi⟩ := exists_panel_mem_Icc hN x ht
  rw [hpeq i t hi, hppoly i, hm_eq, hmInt_eq]
  exact (piecewiseCubicHermite_eq_panel hN hx y _ i hi).symm

/-- Exactness on cubics: for any polynomial `p` of degree at most `3`, `clampedCubicSplineFn x
(fun t ↦ p.eval t)` agrees with `p.eval` on `[x 0, x (Fin.last N)]`. -/
theorem clampedCubicSplineFn_eqOn_of_natDegree_le_three {N : ℕ} (hN : 1 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : StrictMono x) {p : ℝ[X]} (hp : p.natDegree ≤ 3) :
    EqOn (clampedCubicSplineFn x (fun t ↦ p.eval t)) (fun t ↦ p.eval t)
      (Icc (x 0) (x (Fin.last N))) := by
  have hspline : IsClampedCubicSplineOn x ((fun t ↦ p.eval t) ∘ x)
      (deriv (fun t ↦ p.eval t) (x 0)) (deriv (fun t ↦ p.eval t) (x (Fin.last N)))
      (fun t ↦ p.eval t) :=
    ⟨(p.contDiff_aeval (𝕜 := ℝ) 2).contDiffOn, fun _ ↦ ⟨p, hp, fun _ _ ↦ rfl⟩, fun _ ↦ rfl,
      by simpa [Polynomial.deriv] using (p.hasDerivAt (x 0)).hasDerivWithinAt,
      by simpa [Polynomial.deriv] using (p.hasDerivAt (x (Fin.last N))).hasDerivWithinAt⟩
  exact (eqOn_of_isClampedCubicSplineOn hN hx hspline).symm

end ClampedCubicSplineProperties

end NumericalAnalysis

