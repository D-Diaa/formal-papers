module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Two-Point Radical Hermite Interpolation on Compact Intervals

This module develops two-point radical Hermite interpolation on a compact interval `[a, b]`
using the endpoint square-root coordinates `leftRadical a r = √(r - a)` and
`rightRadical b r = √(b - r)`, truncated half-integer power expansions of order `K`, explicit
even-degree blending polynomials `blendPoly K Δ t` solving the lower-triangular cancellation
system, uniform and asymptotic cancellation estimates on `t ^ 2 ≤ Δ`, single-radical polynomial
representations, and derivative-vanishing and `(r - a) ^ (-1 / 2)` / `(b - r) ^ (-1 / 2)`
bounds for single-radical remainder polynomials.

## Main declarations

* `NumericalAnalysis.RadicalHermite.leftRadical`,
  `NumericalAnalysis.RadicalHermite.rightRadical`: endpoint square-root coordinates on `[a, b]`,
  with `leftRadical_sq`, `rightRadical_sq`, `leftRadical_sq_add_rightRadical_sq`,
  `leftRadical_eq_sqrt_sub_rightRadical_sq`, `rightRadical_eq_sqrt_sub_leftRadical_sq`,
  `continuousOn_leftRadical`, `continuousOn_rightRadical`, `hasDerivAt_leftRadical`,
  `hasDerivAt_rightRadical`, `contDiffOn_leftRadical_Ioi`, and `contDiffOn_rightRadical_Iio`.
* `NumericalAnalysis.RadicalHermite.halfPowerExpansion`: truncated half-integer power expansion
  of order `K`, with `halfPowerExpansion_zero_eval`, `halfPowerExpansion_zero_order`,
  `continuous_halfPowerExpansion`, `contDiff_halfPowerExpansion`, and
  `halfPowerExpansion_eq_poly_eval`.
* `NumericalAnalysis.RadicalHermite.blendCoeff`, `NumericalAnalysis.RadicalHermite.blendPoly`,
  `NumericalAnalysis.RadicalHermite.blendTriangularRow`: blending polynomial coefficients,
  the even blending polynomial `blendPoly K Δ t`, `exists_poly_blendPoly_eq`,
  `vandermonde_half_nat`, `blendCoeff_solves_triangular`,
  `existsUnique_blendCoeff_triangular`, `one_add_rpow_mul_blendPoly_isBigO`, and
  `exists_const_abs_one_add_rpow_mul_blendPoly_le`.
* `NumericalAnalysis.RadicalHermite.leftRadicalHermite`,
  `NumericalAnalysis.RadicalHermite.rightRadicalHermite`,
  `NumericalAnalysis.RadicalHermite.radicalHermite`: two-point radical Hermite interpolant with
  endpoint values `radicalHermite_left_eq`, `radicalHermite_right_eq`, single-radical
  representations `exists_poly_leftRadicalHermite_eq`,
  `exists_poly_rightRadicalHermite_eq`, `continuousOn_radicalHermite`,
  `contDiffOn_radicalHermite_Ioo`, endpoint matching `radicalHermite_sub_leftExpansion_isBigO`,
  `radicalHermite_sub_rightExpansion_isBigO`,
  `tendsto_iteratedDeriv_radicalHermite_sub_leftExpansion_nhdsGT`,
  `tendsto_iteratedDeriv_radicalHermite_sub_rightExpansion_nhdsLT`, and single-radical
  remainder derivative vanishing and `(r - a) ^ (-1 / 2)` / `(b - r) ^ (-1 / 2)` bounds.
-/

@[expose] public section

open Filter Set Topology
open scoped Nat Polynomial

namespace NumericalAnalysis.RadicalHermite

/-! ### 1. Radical Interval Coordinates -/

section RadicalCoordinates

/-- Left endpoint radical coordinate `√(r - a)` on `[a, b]`. -/
noncomputable def leftRadical (a r : ℝ) : ℝ := √(r - a)

/-- Right endpoint radical coordinate `√(b - r)` on `[a, b]`. -/
noncomputable def rightRadical (b r : ℝ) : ℝ := √(b - r)

/-- Definition unfolding lemma for `leftRadical`. -/
theorem leftRadical_def (a r : ℝ) : leftRadical a r = √(r - a) := rfl

/-- Definition unfolding lemma for `rightRadical`. -/
theorem rightRadical_def (b r : ℝ) : rightRadical b r = √(b - r) := rfl

/-- Value of `leftRadical a` at the left endpoint `a`. -/
@[simp, grind =]
theorem leftRadical_self (a : ℝ) : leftRadical a a = 0 := by
  simp [leftRadical]

/-- Value of `rightRadical b` at the right endpoint `b`. -/
@[simp, grind =]
theorem rightRadical_self (b : ℝ) : rightRadical b b = 0 := by
  simp [rightRadical]

/-- `leftRadical a r` is always nonnegative. -/
@[simp]
theorem leftRadical_nonneg (a r : ℝ) : 0 ≤ leftRadical a r :=
  Real.sqrt_nonneg _

/-- `rightRadical b r` is always nonnegative. -/
@[simp]
theorem rightRadical_nonneg (b r : ℝ) : 0 ≤ rightRadical b r :=
  Real.sqrt_nonneg _

/-- Strict positivity of `leftRadical a r` when `a < r`. -/
theorem leftRadical_pos {a r : ℝ} (h : a < r) : 0 < leftRadical a r :=
  Real.sqrt_pos.mpr (sub_pos.mpr h)

/-- Strict positivity of `rightRadical b r` when `r < b`. -/
theorem rightRadical_pos {b r : ℝ} (h : r < b) : 0 < rightRadical b r :=
  Real.sqrt_pos.mpr (sub_pos.mpr h)

/-- Reflection identity `rightRadical b r = leftRadical (-b) (-r)`. -/
private lemma rightRadical_eq_leftRadical_neg (b r : ℝ) :
    rightRadical b r = leftRadical (-b) (-r) := by
  simp [leftRadical, rightRadical, sub_eq_add_neg, add_comm]

/-- Square of `leftRadical a r` for `a ≤ r`. -/
theorem leftRadical_sq {a r : ℝ} (h : a ≤ r) : leftRadical a r ^ 2 = r - a :=
  Real.sq_sqrt (sub_nonneg.mpr h)

/-- Square of `rightRadical b r` for `r ≤ b`. -/
theorem rightRadical_sq {b r : ℝ} (h : r ≤ b) : rightRadical b r ^ 2 = b - r :=
  Real.sq_sqrt (sub_nonneg.mpr h)

/-- Pythagorean identity `leftRadical a r ^ 2 + rightRadical b r ^ 2 = b - a` on `[a, b]`. -/
theorem leftRadical_sq_add_rightRadical_sq {a b r : ℝ} (ha : a ≤ r) (hb : r ≤ b) :
    leftRadical a r ^ 2 + rightRadical b r ^ 2 = b - a := by
  rw [leftRadical_sq ha, rightRadical_sq hb]
  ring

/-- Expression of `leftRadical a r` in terms of `rightRadical b r` for `r ≤ b`. -/
theorem leftRadical_eq_sqrt_sub_rightRadical_sq {a b r : ℝ} (hb : r ≤ b) :
    leftRadical a r = √((b - a) - rightRadical b r ^ 2) := by
  rw [rightRadical_sq hb, leftRadical_def]
  ring_nf

/-- Expression of `rightRadical b r` in terms of `leftRadical a r` for `a ≤ r`. -/
theorem rightRadical_eq_sqrt_sub_leftRadical_sq {a b r : ℝ} (ha : a ≤ r) :
    rightRadical b r = √((b - a) - leftRadical a r ^ 2) := by
  rw [leftRadical_sq ha, rightRadical_def]
  ring_nf

/-- Global continuity of `leftRadical a`. -/
theorem continuous_leftRadical (a : ℝ) : Continuous (leftRadical a) :=
  Real.continuous_sqrt.comp (continuous_id.sub continuous_const)

/-- Global continuity of `rightRadical b`. -/
theorem continuous_rightRadical (b : ℝ) : Continuous (rightRadical b) :=
  Real.continuous_sqrt.comp (continuous_const.sub continuous_id)

/-- Continuity of `leftRadical a` on any subset `s : Set ℝ`. -/
theorem continuousOn_leftRadical (a : ℝ) {s : Set ℝ} : ContinuousOn (leftRadical a) s :=
  (continuous_leftRadical a).continuousOn

/-- Continuity of `rightRadical b` on any subset `s : Set ℝ`. -/
theorem continuousOn_rightRadical (b : ℝ) {s : Set ℝ} : ContinuousOn (rightRadical b) s :=
  (continuous_rightRadical b).continuousOn

/-- Derivative of `leftRadical a` at `r` for `a < r`. -/
theorem hasDerivAt_leftRadical {a r : ℝ} (h : a < r) :
    HasDerivAt (leftRadical a) (1 / (2 * leftRadical a r)) r := by
  have hd := ((hasDerivAt_id r).sub_const a).sqrt (sub_ne_zero.mpr h.ne')
  change HasDerivAt (fun y ↦ √(y - a)) (1 / (2 * √(r - a))) r
  simpa using hd

/-- Derivative of `rightRadical b` at `r` for `r < b`. -/
theorem hasDerivAt_rightRadical {b r : ℝ} (h : r < b) :
    HasDerivAt (rightRadical b) (-1 / (2 * rightRadical b r)) r := by
  have hne : (fun _ : ℝ ↦ b) r - id r ≠ 0 := sub_ne_zero.mpr h.ne.symm
  have hd := ((hasDerivAt_const r b).sub (hasDerivAt_id r)).sqrt hne
  change HasDerivAt (fun y ↦ √(b - y)) (-1 / (2 * √(b - r))) r
  simpa [neg_div] using hd

/-- Smoothness of `leftRadical a` on `(a, ∞)`. -/
theorem contDiffOn_leftRadical_Ioi (a : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (leftRadical a) (Set.Ioi a) :=
  (contDiffOn_id.sub contDiffOn_const).sqrt fun _ hr ↦ sub_ne_zero.mpr (Set.mem_Ioi.mp hr).ne'

/-- Smoothness of `rightRadical b` on `(-∞, b)`. -/
theorem contDiffOn_rightRadical_Iio (b : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (rightRadical b) (Set.Iio b) :=
  (contDiffOn_const.sub contDiffOn_id).sqrt
    fun x hx ↦ (sub_ne_zero.mpr (Set.mem_Iio.mp hx).ne.symm : (fun _ : ℝ ↦ b) x - id x ≠ 0)

end RadicalCoordinates

/-! ### 2. Half-Integer Power Expansions -/

section HalfPowerExpansion

/-- Truncated half-integer power expansion
`∑ j ∈ Finset.range (K + 1), (a j * t ^ (2 * j) + b j * t ^ (2 * j + 1))`. -/
def halfPowerExpansion (K : ℕ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K + 1), (a j * t ^ (2 * j) + b j * t ^ (2 * j + 1))

/-- Definition unfolding lemma for `halfPowerExpansion`. -/
theorem halfPowerExpansion_def (K : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    halfPowerExpansion K a b t =
      ∑ j ∈ Finset.range (K + 1), (a j * t ^ (2 * j) + b j * t ^ (2 * j + 1)) := rfl

/-- Evaluation of `halfPowerExpansion K a b` at `0`. -/
@[simp, grind =]
theorem halfPowerExpansion_zero_eval (K : ℕ) (a b : ℕ → ℝ) :
    halfPowerExpansion K a b 0 = a 0 := by
  rw [halfPowerExpansion_def, Finset.sum_range_succ']
  simp

/-- Zeroth-order half-integer power expansion `halfPowerExpansion 0 a b t = a 0 + b 0 * t`. -/
@[simp, grind =]
theorem halfPowerExpansion_zero_order (a b : ℕ → ℝ) (t : ℝ) :
    halfPowerExpansion 0 a b t = a 0 + b 0 * t := by
  simp [halfPowerExpansion]

/-- Global continuity of `halfPowerExpansion K a b`. -/
theorem continuous_halfPowerExpansion (K : ℕ) (a b : ℕ → ℝ) :
    Continuous (halfPowerExpansion K a b) := by
  unfold halfPowerExpansion
  fun_prop

/-- Global smoothness of `halfPowerExpansion K a b`. -/
theorem contDiff_halfPowerExpansion (K : ℕ) (a b : ℕ → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (halfPowerExpansion K a b) := by
  unfold halfPowerExpansion
  refine ContDiff.sum fun j _ ↦ ?_
  exact (contDiff_const.mul (contDiff_id.pow (2 * j))).add
    (contDiff_const.mul (contDiff_id.pow (2 * j + 1)))

/-- Evaluation of `halfPowerExpansion K a b` as an explicit polynomial in `ℝ[X]`. -/
theorem halfPowerExpansion_eq_poly_eval (K : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    halfPowerExpansion K a b t =
      (∑ j ∈ Finset.range (K + 1),
        (Polynomial.C (a j) * Polynomial.X ^ (2 * j) +
          Polynomial.C (b j) * Polynomial.X ^ (2 * j + 1))).eval t := by
  rw [halfPowerExpansion_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Polynomial representation of `halfPowerExpansion K a b` with degree at most `2 * K + 1`. -/
theorem exists_poly_halfPowerExpansion_eq (K : ℕ) (a b : ℕ → ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ 2 * K + 1 ∧
      ∀ t : ℝ, halfPowerExpansion K a b t = P.eval t := by
  refine ⟨∑ j ∈ Finset.range (K + 1),
    (Polynomial.C (a j) * Polynomial.X ^ (2 * j) +
      Polynomial.C (b j) * Polynomial.X ^ (2 * j + 1)), ?_,
    fun t ↦ halfPowerExpansion_eq_poly_eval K a b t⟩
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine (Polynomial.natDegree_add_le
    (Polynomial.C (a j) * Polynomial.X ^ (2 * j))
    (Polynomial.C (b j) * Polynomial.X ^ (2 * j + 1))).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_X_pow_le (R := ℝ) (a j) (2 * j)).trans
      (Nat.le_succ_of_le (Nat.mul_le_mul_left 2 hjK))
  · exact (Polynomial.natDegree_C_mul_X_pow_le (R := ℝ) (b j) (2 * j + 1)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hjK) 1)

end HalfPowerExpansion

/-! ### 3. Blending Polynomial and Triangular System -/

section BlendingPolynomial

/-- Coefficient `blendCoeff K l Δ` of `t ^ (2 * l)` in the order-`K` blending polynomial on an
interval of length `Δ`. -/
noncomputable def blendCoeff (K l : ℕ) (Δ : ℝ) : ℝ :=
  -(Δ ^ (-((K : ℝ) + 1 / 2 + l)) *
    (∏ m ∈ Finset.range l, ((K : ℝ) + 1 / 2 + m)) / (l ! : ℝ))

/-- Even-degree blending polynomial `blendPoly K Δ t` of degree at most `2 * K` in `t`. -/
noncomputable def blendPoly (K : ℕ) (Δ t : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (K + 1), blendCoeff K l Δ * t ^ (2 * l)

/-- Definition unfolding lemma for `blendCoeff`. -/
theorem blendCoeff_def (K l : ℕ) (Δ : ℝ) :
    blendCoeff K l Δ =
      -(Δ ^ (-((K : ℝ) + 1 / 2 + l)) *
        (∏ m ∈ Finset.range l, ((K : ℝ) + 1 / 2 + m)) / (l ! : ℝ)) := rfl

/-- Definition unfolding lemma for `blendPoly`. -/
theorem blendPoly_def (K : ℕ) (Δ t : ℝ) :
    blendPoly K Δ t = ∑ l ∈ Finset.range (K + 1), blendCoeff K l Δ * t ^ (2 * l) := rfl

/-- Constant coefficient `blendCoeff K 0 Δ = -(Δ ^ (-((K : ℝ) + 1 / 2)))`. -/
@[simp, grind =]
theorem blendCoeff_zero (K : ℕ) (Δ : ℝ) :
    blendCoeff K 0 Δ = -(Δ ^ (-((K : ℝ) + 1 / 2))) := by
  simp [blendCoeff]

private lemma rpow_neg_nat_add_half_of_neg {Δ : ℝ} (hΔ : Δ < 0) (n : ℕ) :
    Δ ^ (-((n : ℝ) + 1 / 2)) = 0 := by
  rw [Real.rpow_def_of_neg hΔ]
  have hcos : Real.cos (-((n : ℝ) + 1 / 2) * Real.pi) = 0 := by
    have harg : -((n : ℝ) + 1 / 2) * Real.pi = -((n : ℝ) * Real.pi + Real.pi / 2) := by ring
    rw [harg, Real.cos_neg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  rw [hcos, mul_zero]

/-- Multiplicative recurrence for `blendCoeff K (l + 1) Δ`. -/
theorem blendCoeff_succ (K l : ℕ) (Δ : ℝ) :
    blendCoeff K (l + 1) Δ =
      blendCoeff K l Δ * ((K : ℝ) + 1 / 2 + l) / (Δ * (l + 1)) := by
  rcases lt_trichotomy Δ 0 with hΔ | rfl | hΔ
  · have h1 : Δ ^ (-((K : ℝ) + 1 / 2 + (l + 1 : ℕ))) = 0 := by
      rw [show -((K : ℝ) + 1 / 2 + (l + 1 : ℕ)) = -(((K + l + 1 : ℕ) : ℝ) + 1 / 2) by
        push_cast; ring]
      exact rpow_neg_nat_add_half_of_neg hΔ (K + l + 1)
    have h2 : Δ ^ (-((K : ℝ) + 1 / 2 + l)) = 0 := by
      rw [show -((K : ℝ) + 1 / 2 + l) = -(((K + l : ℕ) : ℝ) + 1 / 2) by push_cast; ring]
      exact rpow_neg_nat_add_half_of_neg hΔ (K + l)
    rw [blendCoeff_def, blendCoeff_def, h1, h2]
    simp
  · have h1 : -((K : ℝ) + 1 / 2 + (l + 1 : ℕ)) ≠ 0 := neg_ne_zero.mpr (by positivity)
    have h2 : -((K : ℝ) + 1 / 2 + l) ≠ 0 := neg_ne_zero.mpr (by positivity)
    rw [blendCoeff_def, blendCoeff_def, Real.zero_rpow h1, Real.zero_rpow h2]
    simp
  · rw [blendCoeff_def, blendCoeff_def,
      show -((K : ℝ) + 1 / 2 + (l + 1 : ℕ)) = -((K : ℝ) + 1 / 2 + l) + (-1 : ℝ) by
        push_cast; ring,
      Real.rpow_add hΔ, Real.rpow_neg_one, Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    field_simp

/-- Zeroth-order blending polynomial `blendPoly 0 Δ t = -(Δ ^ (-(1 / 2 : ℝ)))`. -/
@[simp, grind =]
theorem blendPoly_zero_order (Δ t : ℝ) :
    blendPoly 0 Δ t = -(Δ ^ (-(1 / 2 : ℝ))) := by
  simp [blendPoly]

/-- Value of `blendPoly K Δ` at `t = 0`. -/
@[simp, grind =]
theorem blendPoly_zero_eval (K : ℕ) (Δ : ℝ) :
    blendPoly K Δ 0 = -(Δ ^ (-((K : ℝ) + 1 / 2))) := by
  rw [blendPoly_def, Finset.sum_range_succ']
  simp

/-- Global continuity of `blendPoly K Δ`. -/
theorem continuous_blendPoly (K : ℕ) (Δ : ℝ) : Continuous (blendPoly K Δ) := by
  unfold blendPoly
  fun_prop

/-- Global smoothness of `blendPoly K Δ`. -/
theorem contDiff_blendPoly (K : ℕ) (Δ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (blendPoly K Δ) := by
  unfold blendPoly
  exact ContDiff.sum fun l _ ↦ contDiff_const.mul (contDiff_id.pow (2 * l))

/-- Representation of `blendPoly K Δ t` as `P.eval (t ^ 2)` for a polynomial `P` of degree
at most `K`. -/
theorem exists_poly_blendPoly_eq (K : ℕ) (Δ : ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ K ∧ ∀ t : ℝ, blendPoly K Δ t = P.eval (t ^ 2) := by
  refine ⟨∑ l ∈ Finset.range (K + 1), Polynomial.C (blendCoeff K l Δ) * Polynomial.X ^ l,
    ?_, fun t ↦ ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
  · rw [blendPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [← pow_mul]

/-- Row `h` of the lower-triangular linear system determining the blending polynomial coefficients
`p 0, ..., p K`. -/
noncomputable def blendTriangularRow (K : ℕ) (Δ : ℝ) (p : ℕ → ℝ) (h : ℕ) : ℝ :=
  (if h = 0 then (1 : ℝ) else 0) +
    ∑ l ∈ Finset.range (h + 1),
      (-1 : ℝ) ^ (h - l) * p l * Δ ^ ((K : ℝ) + 1 / 2 - (h - l)) *
        ∑ q ∈ Finset.range (min K (h - l) + 1),
          ((Nat.choose K q : ℝ) * Ring.choose (1 / 2 : ℝ) (h - q - l))

/-- Definition unfolding lemma for `blendTriangularRow`. -/
theorem blendTriangularRow_def (K : ℕ) (Δ : ℝ) (p : ℕ → ℝ) (h : ℕ) :
    blendTriangularRow K Δ p h =
      (if h = 0 then (1 : ℝ) else 0) +
        ∑ l ∈ Finset.range (h + 1),
          (-1 : ℝ) ^ (h - l) * p l * Δ ^ ((K : ℝ) + 1 / 2 - (h - l)) *
            ∑ q ∈ Finset.range (min K (h - l) + 1),
              ((Nat.choose K q : ℝ) * Ring.choose (1 / 2 : ℝ) (h - q - l)) := rfl

/-- Chu--Vandermonde identity specializing `Ring.choose ((K : ℝ) + 1 / 2) s` to a truncated sum
of `Nat.choose K q * Ring.choose (1 / 2 : ℝ) (s - q)`. -/
theorem vandermonde_half_nat (K s : ℕ) :
    ∑ q ∈ Finset.range (min K s + 1),
      ((Nat.choose K q : ℝ) * Ring.choose (1 / 2 : ℝ) (s - q)) =
      Ring.choose ((K : ℝ) + 1 / 2) s := by
  rw [Ring.add_choose_eq s (Commute.all (K : ℝ) (1 / 2 : ℝ)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ Ring.choose (K : ℝ) i * Ring.choose (1 / 2 : ℝ) j) s]
  simp only [Ring.choose_natCast]
  refine Finset.sum_subset (Finset.range_mono (by omega : min K s + 1 ≤ s + 1)) ?_
  intro q hq hqnot
  rw [Finset.mem_range] at hq hqnot
  simp [Nat.choose_eq_zero_of_lt (by omega : K < q)]

private lemma ring_choose_succ_real (x : ℝ) (l : ℕ) :
    Ring.choose x (l + 1) = Ring.choose x l * (x - l) / (l + 1) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose x (l + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose x l
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, h2, Nat.factorial_succ] at h1
  simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one,
    pow_zero, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
  have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
  apply mul_right_cancel₀ hl1
  rw [div_mul_cancel₀ _ hl1]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))
  linarith

private lemma neg_one_pow_mul_choose_neg (α : ℝ) (l : ℕ) :
    (-1 : ℝ) ^ l * Ring.choose (-α) l =
      (∏ m ∈ Finset.range l, (α + m)) / (l ! : ℝ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', mul_assoc, ring_choose_succ_real, Finset.prod_range_succ, Nat.factorial_succ]
    have hmul : (-1 : ℝ) * ((-1 : ℝ) ^ l * (Ring.choose (-α) l * (-α - l) / (l + 1))) =
        ((-1 : ℝ) ^ l * Ring.choose (-α) l) * (α + l) / (l + 1) := by ring
    rw [hmul, ih]
    have hfact : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hfact, hl1]

private lemma blendCoeff_eq_choose (K l : ℕ) (Δ : ℝ) :
    blendCoeff K l Δ =
      -(Δ ^ (-((K : ℝ) + 1 / 2 + l)) * ((-1 : ℝ) ^ l * Ring.choose (-((K : ℝ) + 1 / 2)) l)) := by
  rw [blendCoeff_def, neg_one_pow_mul_choose_neg, mul_div_assoc]

private lemma blendCoeff_solves_triangular_all (K h : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    blendTriangularRow K Δ (blendCoeff K · Δ) h = 0 := by
  rw [blendTriangularRow_def]
  set α : ℝ := (K : ℝ) + 1 / 2
  have hterm : ∀ l ∈ Finset.range (h + 1),
      (-1 : ℝ) ^ (h - l) * blendCoeff K l Δ * Δ ^ (α - ((h : ℝ) - l)) *
        ∑ q ∈ Finset.range (min K (h - l) + 1),
          ((Nat.choose K q : ℝ) * Ring.choose (1 / 2 : ℝ) (h - q - l)) =
        -((-1 : ℝ) ^ h * Δ ^ (-(h : ℝ))) *
          (Ring.choose (-α) l * Ring.choose α (h - l)) := by
    intro l hl
    have hlh : l ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hinner : ∑ q ∈ Finset.range (min K (h - l) + 1),
        ((Nat.choose K q : ℝ) * Ring.choose (1 / 2 : ℝ) (h - q - l)) =
        Ring.choose α (h - l) := by
      simp_rw [Nat.sub_right_comm h _ l]
      exact vandermonde_half_nat K (h - l)
    rw [hinner, blendCoeff_eq_choose]
    have hsign : (-1 : ℝ) ^ (h - l) * (-1 : ℝ) ^ l = (-1 : ℝ) ^ h := by
      rw [← pow_add, Nat.sub_add_cancel hlh]
    have hrpow : Δ ^ (-(α + l)) * Δ ^ (α - ((h : ℝ) - l)) = Δ ^ (-(h : ℝ)) := by
      rw [← Real.rpow_add hΔ]
      congr 1
      ring
    calc
      (-1 : ℝ) ^ (h - l) * -(Δ ^ (-(α + l)) * ((-1 : ℝ) ^ l * Ring.choose (-α) l)) *
          Δ ^ (α - ((h : ℝ) - l)) * Ring.choose α (h - l)
        = -(((-1 : ℝ) ^ (h - l) * (-1 : ℝ) ^ l) *
            (Δ ^ (-(α + l)) * Δ ^ (α - ((h : ℝ) - l))) *
            (Ring.choose (-α) l * Ring.choose α (h - l))) := by ring
      _ = -((-1 : ℝ) ^ h * Δ ^ (-(h : ℝ))) *
            (Ring.choose (-α) l * Ring.choose α (h - l)) := by
          rw [hsign, hrpow, neg_mul]
  have hsum : ∑ l ∈ Finset.range (h + 1),
      (-1 : ℝ) ^ (h - l) * blendCoeff K l Δ * Δ ^ (α - ((h : ℝ) - l)) *
        ∑ q ∈ Finset.range (min K (h - l) + 1),
          ((Nat.choose K q : ℝ) * Ring.choose (1 / 2 : ℝ) (h - q - l)) =
      -((-1 : ℝ) ^ h * Δ ^ (-(h : ℝ))) * Ring.choose (0 : ℝ) h := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ Ring.choose (-α) i * Ring.choose α j) h,
      ← Ring.add_choose_eq h (Commute.all (-α) α), neg_add_cancel]
  rw [hsum, Ring.choose_zero_ite ℝ h]
  by_cases hh0 : h = 0 <;> simp [hh0]

/-- `blendCoeff K · Δ` solves `blendTriangularRow K Δ p h = 0` for all `h ≤ K` when `0 < Δ`. -/
theorem blendCoeff_solves_triangular (K h : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (_hh : h ≤ K) :
    blendTriangularRow K Δ (blendCoeff K · Δ) h = 0 :=
  blendCoeff_solves_triangular_all K h hΔ

/-- Any sequence `p : ℕ → ℝ` solving `blendTriangularRow K Δ p h = 0` for all `h ≤ K` agrees with
`blendCoeff K · Δ` on `0, ..., K` when `0 < Δ`. -/
theorem eq_blendCoeff_of_triangular {K : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {p : ℕ → ℝ}
    (hp : ∀ h ≤ K, blendTriangularRow K Δ p h = 0) {l : ℕ} (hl : l ≤ K) :
    p l = blendCoeff K l Δ := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    have hp_l := hp l hl
    have hb_l := blendCoeff_solves_triangular K l hΔ hl
    rw [blendTriangularRow_def, Finset.sum_range_succ] at hp_l hb_l
    have hprefix : ∑ m ∈ Finset.range l,
        (-1 : ℝ) ^ (l - m) * p m * Δ ^ ((K : ℝ) + 1 / 2 - (l - m)) *
          ∑ q ∈ Finset.range (min K (l - m) + 1),
            ((Nat.choose K q : ℝ) * Ring.choose (1 / 2 : ℝ) (l - q - m)) =
        ∑ m ∈ Finset.range l,
          (-1 : ℝ) ^ (l - m) * blendCoeff K m Δ * Δ ^ ((K : ℝ) + 1 / 2 - (l - m)) *
            ∑ q ∈ Finset.range (min K (l - m) + 1),
              ((Nat.choose K q : ℝ) * Ring.choose (1 / 2 : ℝ) (l - q - m)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hml : m < l := Finset.mem_range.mp hm
      rw [ih m hml (hml.le.trans hl)]
    rw [hprefix] at hp_l
    have hdiag : (-1 : ℝ) ^ (l - l) * p l * Δ ^ ((K : ℝ) + 1 / 2 - (l - l)) *
        ∑ q ∈ Finset.range (min K (l - l) + 1),
          ((Nat.choose K q : ℝ) * Ring.choose (1 / 2 : ℝ) (l - q - l)) =
        (-1 : ℝ) ^ (l - l) * blendCoeff K l Δ * Δ ^ ((K : ℝ) + 1 / 2 - (l - l)) *
          ∑ q ∈ Finset.range (min K (l - l) + 1),
            ((Nat.choose K q : ℝ) * Ring.choose (1 / 2 : ℝ) (l - q - l)) := by
      linarith
    simp only [Nat.sub_self, pow_zero, one_mul, min_zero, zero_add, Finset.range_one,
      Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one] at hdiag
    have h0 : l - 0 - l = 0 := by omega
    rw [h0, Ring.choose_zero_right, mul_one, mul_one] at hdiag
    exact mul_right_cancel₀ (Real.rpow_pos_of_pos hΔ _).ne' hdiag

/-- Existence and uniqueness of the `(K + 1)`-tuple `(p 0, ..., p K)` solving the triangular
system `blendTriangularRow K Δ p h = 0` for `0 < Δ`. -/
theorem existsUnique_blendCoeff_triangular (K : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃! p : Fin (K + 1) → ℝ, ∀ h : Fin (K + 1),
      blendTriangularRow K Δ (fun l ↦ if hl : l < K + 1 then p ⟨l, hl⟩ else 0) h.1 = 0 := by
  refine ⟨fun l ↦ blendCoeff K l.1 Δ, fun h ↦ ?_, fun p hp ↦ ?_⟩
  · rw [← blendCoeff_solves_triangular K h.1 hΔ (Nat.lt_succ_iff.mp h.2),
      blendTriangularRow_def, blendTriangularRow_def]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlK : l < K + 1 := (Finset.mem_range.mp hl).trans_le h.2
    simp only [hlK, ↓reduceDIte]
  · ext l
    have hp' : ∀ h ≤ K,
        blendTriangularRow K Δ (fun m ↦ if hm : m < K + 1 then p ⟨m, hm⟩ else 0) h = 0 :=
      fun h hh ↦ hp ⟨h, Nat.lt_succ_of_le hh⟩
    simpa [l.2] using eq_blendCoeff_of_triangular hΔ hp' (Nat.lt_succ_iff.mp l.2)

private lemma blendPoly_eq_rpow_mul_sum {K : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (t : ℝ) :
    blendPoly K Δ t =
      -(Δ ^ (-((K : ℝ) + 1 / 2))) *
        ∑ l ∈ Finset.range (K + 1),
          Ring.choose (-((K : ℝ) + 1 / 2)) l * (-(t ^ 2 / Δ)) ^ l := by
  rw [blendPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [blendCoeff_eq_choose]
  have hrpow : Δ ^ (-((K : ℝ) + 1 / 2 + l)) = Δ ^ (-((K : ℝ) + 1 / 2)) * (Δ⁻¹) ^ l := by
    have hexp : -((K : ℝ) + 1 / 2 + l) = -((K : ℝ) + 1 / 2) + (-(l : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_add hΔ, Real.rpow_intCast, zpow_neg, zpow_natCast, inv_pow]
  rw [hrpow]
  have hpow : (-(t ^ 2 / Δ)) ^ l = (-1 : ℝ) ^ l * (Δ⁻¹) ^ l * t ^ (2 * l) := by
    rw [neg_pow, div_pow, ← pow_mul, div_eq_mul_inv, inv_pow]
    ring
  rw [hpow]
  ring

private lemma one_sub_binomial_poly_mul_isBigO (α : ℝ) (K : ℕ) :
    (fun u : ℝ ↦ 1 - (∑ k ∈ Finset.range (K + 1), Ring.choose α k * u ^ k) *
      (∑ l ∈ Finset.range (K + 1), Ring.choose (-α) l * u ^ l))
      =O[𝓝 0] fun u ↦ u ^ (K + 1) := by
  set S := Finset.range (K + 1) ×ˢ Finset.range (K + 1)
  set S₁ := S.filter fun x : ℕ × ℕ ↦ x.1 + x.2 ≤ K
  set S₂ := S.filter fun x : ℕ × ℕ ↦ ¬ (x.1 + x.2 ≤ K)
  have hprod : ∀ u : ℝ,
      (∑ k ∈ Finset.range (K + 1), Ring.choose α k * u ^ k) *
        (∑ l ∈ Finset.range (K + 1), Ring.choose (-α) l * u ^ l) =
        1 + u ^ (K + 1) * ∑ x ∈ S₂,
          (Ring.choose α x.1 * Ring.choose (-α) x.2) * u ^ (x.1 + x.2 - (K + 1)) := by
    intro u
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hsum_eq : ∑ x ∈ S, (Ring.choose α x.1 * u ^ x.1) * (Ring.choose (-α) x.2 * u ^ x.2) =
        ∑ x ∈ S, (Ring.choose α x.1 * Ring.choose (-α) x.2) * u ^ (x.1 + x.2) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [pow_add]; ring
    rw [hsum_eq, ← Finset.sum_filter_add_sum_filter_not S (fun x : ℕ × ℕ ↦ x.1 + x.2 ≤ K)]
    congr 1
    · have hS₁ : S₁ = (Finset.range (K + 1)).biUnion Finset.antidiagonal := by
        ext ⟨k, l⟩
        simp only [S₁, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal, Nat.lt_succ_iff]
        exact ⟨fun ⟨⟨_, _⟩, hkl⟩ ↦ ⟨k + l, hkl, rfl⟩,
          fun ⟨h, hh, hkl⟩ ↦ ⟨⟨by omega, by omega⟩, hkl ▸ hh⟩⟩
      have hdisj : Set.PairwiseDisjoint (Finset.range (K + 1) : Set ℕ) Finset.antidiagonal := by
        intro h₁ _ h₂ _ hne
        refine Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ ?_
        simp only [Finset.HasAntidiagonal.mem_antidiagonal] at ha₁ ha₂
        exact hne (ha₁.symm.trans ha₂)
      change ∑ x ∈ S₁, (Ring.choose α x.1 * Ring.choose (-α) x.2) * u ^ (x.1 + x.2) = 1
      rw [hS₁, Finset.sum_biUnion hdisj]
      have hanti : ∀ h ∈ Finset.range (K + 1),
          (∑ x ∈ Finset.antidiagonal h,
            (Ring.choose α x.1 * Ring.choose (-α) x.2) * u ^ (x.1 + x.2)) =
            (if h = 0 then (1 : ℝ) else 0) * u ^ h := by
        intro h _
        have hpow : ∀ x ∈ Finset.antidiagonal h,
            (Ring.choose α x.1 * Ring.choose (-α) x.2) * u ^ (x.1 + x.2) =
              (Ring.choose α x.1 * Ring.choose (-α) x.2) * u ^ h := fun x hx ↦ by
          rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
        rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul,
          ← Ring.add_choose_eq h (Commute.all α (-α)), add_neg_cancel, Ring.choose_zero_ite ℝ h]
      rw [Finset.sum_congr rfl hanti, Finset.sum_range_succ']
      simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hle : K + 1 ≤ x.1 + x.2 := by
        have := (Finset.mem_filter.mp hx).2
        omega
      nth_rw 1 [(Nat.add_sub_of_le hle).symm, pow_add]
      ring
  have hQ_bd : (fun u : ℝ ↦
      -(∑ x ∈ S₂, (Ring.choose α x.1 * Ring.choose (-α) x.2) * u ^ (x.1 + x.2 - (K + 1))))
      =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
    have hc : Continuous fun u : ℝ ↦
        -(∑ x ∈ S₂, (Ring.choose α x.1 * Ring.choose (-α) x.2) * u ^ (x.1 + x.2 - (K + 1))) := by
      fun_prop
    exact hc.continuousAt.isBigO_one ℝ
  have ho : (fun u : ℝ ↦ u ^ (K + 1) *
      -(∑ x ∈ S₂, (Ring.choose α x.1 * Ring.choose (-α) x.2) * u ^ (x.1 + x.2 - (K + 1))))
      =O[𝓝 0] fun u ↦ u ^ (K + 1) := by
    simpa using (Asymptotics.isBigO_refl (fun u : ℝ ↦ u ^ (K + 1)) (𝓝 0)).mul hQ_bd
  refine ho.congr' (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [hprod u]
  ring

private lemma one_add_rpow_mul_binomial_poly_isBigO (α : ℝ) (K : ℕ) :
    (fun u : ℝ ↦ 1 - (1 + u) ^ α *
      (∑ l ∈ Finset.range (K + 1), Ring.choose (-α) l * u ^ l))
      =O[𝓝 0] fun u ↦ u ^ (K + 1) := by
  set P₁ : ℝ → ℝ := fun u ↦ ∑ k ∈ Finset.range (K + 1), Ring.choose α k * u ^ k
  set P₂ : ℝ → ℝ := fun u ↦ ∑ l ∈ Finset.range (K + 1), Ring.choose (-α) l * u ^ l
  have hser : (fun u : ℝ ↦ (1 + u) ^ α - P₁ u) =O[𝓝 0] fun u ↦ u ^ (K + 1) := by
    have hps := (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := α)).isBigO_sub_partialSum_pow
      (K + 1)
    have hnorm : (fun u : ℝ ↦ ‖u‖ ^ (K + 1)) =O[𝓝 0] fun u ↦ u ^ (K + 1) := by
      rw [Asymptotics.isBigO_iff]
      exact ⟨1, Eventually.of_forall fun u ↦ by simp [norm_pow]⟩
    refine Asymptotics.IsBigO.trans (hps.congr' (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl)
      hnorm
    simp only [zero_add, FormalMultilinearSeries.partialSum, binomialSeries_apply,
      List.ofFn_const, List.prod_replicate, smul_eq_mul, P₁]
  have hP₂ : Continuous P₂ := by
    unfold P₂
    fun_prop
  have hrem : (fun u : ℝ ↦ ((1 + u) ^ α - P₁ u) * P₂ u) =O[𝓝 0] fun u ↦ u ^ (K + 1) := by
    simpa using hser.mul (hP₂.continuousAt.isBigO_one ℝ)
  refine ((one_sub_binomial_poly_mul_isBigO α K).sub hrem).congr'
    (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
  dsimp [P₁, P₂]
  ring

/-- Asymptotic cancellation of `1 + (Δ - t ^ 2) ^ ((K : ℝ) + 1 / 2) * blendPoly K Δ t` as
`t → 0` for `0 < Δ`. -/
theorem one_add_rpow_mul_blendPoly_isBigO (K : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (fun t ↦ 1 + (Δ - t ^ 2) ^ ((K : ℝ) + 1 / 2) * blendPoly K Δ t)
      =O[𝓝 0] fun t ↦ t ^ (2 * K + 2) := by
  have hu_tendsto : Tendsto (fun t : ℝ ↦ -(t ^ 2 / Δ)) (𝓝 0) (𝓝 0) := by
    convert (by fun_prop : Continuous fun t : ℝ ↦ -(t ^ 2 / Δ)).continuousAt.tendsto
    simp
  have hcomp := (one_add_rpow_mul_binomial_poly_isBigO ((K : ℝ) + 1 / 2) K).comp_tendsto
    hu_tendsto
  have hpow : (fun t : ℝ ↦ (-(t ^ 2 / Δ)) ^ (K + 1)) =O[𝓝 0] fun t ↦ t ^ (2 * K + 2) := by
    have heq : (fun t : ℝ ↦ (-(t ^ 2 / Δ)) ^ (K + 1)) =
        fun t : ℝ ↦ (-Δ⁻¹) ^ (K + 1) * t ^ (2 * K + 2) := by
      ext t
      have h1 : (-Δ⁻¹) ^ (K + 1) = (-1 : ℝ) ^ (K + 1) * (Δ ^ (K + 1))⁻¹ := by
        rw [neg_pow, inv_pow]
      rw [neg_pow, div_pow, ← pow_mul, show 2 * (K + 1) = 2 * K + 2 by ring, h1]
      ring
    rw [heq]
    exact Asymptotics.isBigO_const_mul_self _ _ _
  have h_ev : (fun t ↦ 1 - (1 + -(t ^ 2 / Δ)) ^ ((K : ℝ) + 1 / 2) *
        ∑ l ∈ Finset.range (K + 1),
          Ring.choose (-((K : ℝ) + 1 / 2)) l * (-(t ^ 2 / Δ)) ^ l) =ᶠ[𝓝 0]
      fun t ↦ 1 + (Δ - t ^ 2) ^ ((K : ℝ) + 1 / 2) * blendPoly K Δ t := by
    have hopen : IsOpen {t : ℝ | t ^ 2 < Δ} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds (by simpa using hΔ)] with t ht
    have hsub : Δ - t ^ 2 = Δ * (1 + -(t ^ 2 / Δ)) := by
      rw [mul_add, mul_one, mul_neg, mul_div_cancel₀ _ hΔ.ne', sub_eq_add_neg]
    have h1u : 0 ≤ 1 + -(t ^ 2 / Δ) := by linarith [(div_le_one hΔ).mpr ht.le]
    have hcancel : Δ ^ ((K : ℝ) + 1 / 2) * -(Δ ^ (-((K : ℝ) + 1 / 2))) = -1 := by
      rw [mul_neg, ← Real.rpow_add hΔ, add_neg_cancel, Real.rpow_zero]
    rw [blendPoly_eq_rpow_mul_sum hΔ t, hsub, Real.mul_rpow hΔ.le h1u]
    calc
      1 - (1 + -(t ^ 2 / Δ)) ^ ((K : ℝ) + 1 / 2) *
          ∑ l ∈ Finset.range (K + 1), Ring.choose (-((K : ℝ) + 1 / 2)) l * (-(t ^ 2 / Δ)) ^ l
        = 1 + (Δ ^ ((K : ℝ) + 1 / 2) * -(Δ ^ (-((K : ℝ) + 1 / 2)))) *
            ((1 + -(t ^ 2 / Δ)) ^ ((K : ℝ) + 1 / 2) *
              ∑ l ∈ Finset.range (K + 1),
                Ring.choose (-((K : ℝ) + 1 / 2)) l * (-(t ^ 2 / Δ)) ^ l) := by
            rw [hcancel]; ring
      _ = 1 + Δ ^ ((K : ℝ) + 1 / 2) * (1 + -(t ^ 2 / Δ)) ^ ((K : ℝ) + 1 / 2) *
            (-(Δ ^ (-((K : ℝ) + 1 / 2))) *
              ∑ l ∈ Finset.range (K + 1),
                Ring.choose (-((K : ℝ) + 1 / 2)) l * (-(t ^ 2 / Δ)) ^ l) := by ring
  exact (hcomp.trans hpow).congr' h_ev EventuallyEq.rfl

/-- Quantitative cancellation bound `|1 + (Δ - t ^ 2) ^ ((K : ℝ) + 1 / 2) * blendPoly K Δ t| ≤
C * t ^ (2 * K + 2)` uniformly for `t ^ 2 ≤ Δ` when `0 < Δ`. -/
theorem exists_const_abs_one_add_rpow_mul_blendPoly_le (K : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C ≥ 0, ∀ t, t ^ 2 ≤ Δ →
      |1 + (Δ - t ^ 2) ^ ((K : ℝ) + 1 / 2) * blendPoly K Δ t| ≤ C * t ^ (2 * K + 2) := by
  set f : ℝ → ℝ := fun t ↦ |1 + (Δ - t ^ 2) ^ ((K : ℝ) + 1 / 2) * blendPoly K Δ t|
  obtain ⟨C₁, hball⟩ := (one_add_rpow_mul_blendPoly_isBigO K hΔ).bound
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hball
  have hpow_nonneg : ∀ t : ℝ, 0 ≤ t ^ (2 * K + 2) :=
    fun t ↦ Even.pow_nonneg (even_two_mul (K + 1)) t
  have h_near : ∀ t : ℝ, |t| < δ → f t ≤ max C₁ 0 * t ^ (2 * K + 2) := by
    intro t ht
    have hle := hδ (by simpa [Real.dist_eq] using ht : t ∈ Metric.ball (0 : ℝ) δ)
    change |1 + (Δ - t ^ 2) ^ ((K : ℝ) + 1 / 2) * blendPoly K Δ t| ≤ C₁ * |t ^ (2 * K + 2)| at hle
    rw [abs_of_nonneg (hpow_nonneg t)] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (hpow_nonneg t))
  set S : Set ℝ := Set.Icc (-√Δ) (-δ) ∪ Set.Icc δ √Δ
  have hmem_S : ∀ t : ℝ, δ ≤ |t| → t ^ 2 ≤ Δ → t ∈ S := by
    intro t hle_abs ht
    have habs_le : |t| ≤ √Δ := Real.abs_le_sqrt ht
    rcases le_total 0 t with ht0 | ht0
    · exact Or.inr ⟨by rwa [abs_of_nonneg ht0] at hle_abs, by rwa [abs_of_nonneg ht0] at habs_le⟩
    · rw [abs_of_nonpos ht0] at hle_abs habs_le; exact Or.inl ⟨by linarith, by linarith⟩
  by_cases hS_ne : S.Nonempty
  · have hf_cont : Continuous f :=
      (continuous_const.add (((Real.continuous_rpow_const (by positivity)).comp
        (continuous_const.sub (continuous_id.pow 2))).mul (continuous_blendPoly K Δ))).abs
    obtain ⟨t₀, _, ht₀_max⟩ := (isCompact_Icc.union isCompact_Icc).exists_isMaxOn
      hS_ne hf_cont.continuousOn
    set C₂ : ℝ := f t₀ / δ ^ (2 * K + 2)
    have hC₂_nonneg : 0 ≤ C₂ := div_nonneg (abs_nonneg _) (pow_nonneg hδ_pos.le _)
    refine ⟨max (max C₁ 0) C₂, le_trans (le_max_right _ _) (le_max_left _ _), fun t ht ↦ ?_⟩
    by_cases hlt : |t| < δ
    · exact (h_near t hlt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpow_nonneg t))
    · have hle_abs : δ ≤ |t| := not_lt.mp hlt
      have hpow_ge : δ ^ (2 * K + 2) ≤ t ^ (2 * K + 2) :=
        (pow_le_pow_left₀ hδ_pos.le hle_abs _).trans_eq
          (by rw [show 2 * K + 2 = 2 * (K + 1) by ring, pow_mul, pow_mul, sq_abs])
      have hC₂_le : f t ≤ C₂ * t ^ (2 * K + 2) :=
        (ht₀_max (hmem_S t hle_abs ht)).trans
          ((by dsimp [C₂]; rw [div_mul_cancel₀ _ (pow_pos hδ_pos _).ne'] :
            f t₀ = C₂ * δ ^ (2 * K + 2)).le.trans (mul_le_mul_of_nonneg_left hpow_ge hC₂_nonneg))
      exact hC₂_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hpow_nonneg t))
  · exact ⟨max C₁ 0, le_max_right C₁ 0, fun t ht ↦
      h_near t (by by_contra! hle_abs; exact hS_ne ⟨t, hmem_S t hle_abs ht⟩)⟩

end BlendingPolynomial

/-! ### 4. Two-Point Radical Hermite Interpolant and Remainder Bounds -/

section RadicalHermiteInterpolant

/-- Left endpoint component of the order-`K` two-point radical Hermite interpolant on `[a, b]`. -/
noncomputable def leftRadicalHermite (K : ℕ) (a b : ℝ) (aL bL : ℕ → ℝ) (r : ℝ) : ℝ :=
  (1 + leftRadical a r ^ (2 * K + 1) * blendPoly K (b - a) (rightRadical b r)) *
    halfPowerExpansion K aL bL (leftRadical a r)

/-- Right endpoint component of the order-`K` two-point radical Hermite interpolant on `[a, b]`. -/
noncomputable def rightRadicalHermite (K : ℕ) (a b : ℝ) (aR bR : ℕ → ℝ) (r : ℝ) : ℝ :=
  (1 + rightRadical b r ^ (2 * K + 1) * blendPoly K (b - a) (leftRadical a r)) *
    halfPowerExpansion K aR bR (rightRadical b r)

/-- Order-`K` two-point radical Hermite interpolant on `[a, b]` matching left half-integer
expansion `(aL, bL)` at `a` and right half-integer expansion `(aR, bR)` at `b`. -/
noncomputable def radicalHermite (K : ℕ) (a b : ℝ) (aL bL aR bR : ℕ → ℝ) (r : ℝ) : ℝ :=
  leftRadicalHermite K a b aL bL r + rightRadicalHermite K a b aR bR r

/-- Definition unfolding lemma for `leftRadicalHermite`. -/
theorem leftRadicalHermite_def (K : ℕ) (a b : ℝ) (aL bL : ℕ → ℝ) (r : ℝ) :
    leftRadicalHermite K a b aL bL r =
      (1 + leftRadical a r ^ (2 * K + 1) * blendPoly K (b - a) (rightRadical b r)) *
        halfPowerExpansion K aL bL (leftRadical a r) := rfl

/-- Definition unfolding lemma for `rightRadicalHermite`. -/
theorem rightRadicalHermite_def (K : ℕ) (a b : ℝ) (aR bR : ℕ → ℝ) (r : ℝ) :
    rightRadicalHermite K a b aR bR r =
      (1 + rightRadical b r ^ (2 * K + 1) * blendPoly K (b - a) (leftRadical a r)) *
        halfPowerExpansion K aR bR (rightRadical b r) := rfl

/-- Definition unfolding lemma for `radicalHermite`. -/
theorem radicalHermite_def (K : ℕ) (a b : ℝ) (aL bL aR bR : ℕ → ℝ) (r : ℝ) :
    radicalHermite K a b aL bL aR bR r =
      leftRadicalHermite K a b aL bL r + rightRadicalHermite K a b aR bR r := rfl

private lemma rightRadicalHermite_eq_leftRadicalHermite_neg
    (K : ℕ) (a b : ℝ) (aR bR : ℕ → ℝ) (r : ℝ) :
    rightRadicalHermite K a b aR bR r = leftRadicalHermite K (-b) (-a) aR bR (-r) := by
  simp only [rightRadicalHermite_def, leftRadicalHermite_def,
    rightRadical_eq_leftRadical_neg b r]
  rw [show leftRadical a r = rightRadical (-a) (-r) by
      simp [leftRadical, rightRadical, sub_eq_add_neg, add_comm],
    show (-a : ℝ) - (-b) = b - a by ring]

private lemma leftRadical_pow_odd_eq_rpow {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    √x ^ (2 * K + 1) = x ^ ((K : ℝ) + 1 / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1; push_cast; ring

/-- Value of `leftRadicalHermite` at the left endpoint `a`. -/
@[simp]
theorem leftRadicalHermite_left (K : ℕ) (a b : ℝ) (aL bL : ℕ → ℝ) :
    leftRadicalHermite K a b aL bL a = aL 0 := by simp [leftRadicalHermite]

/-- Value of `rightRadicalHermite` at the right endpoint `b`. -/
@[simp]
theorem rightRadicalHermite_right (K : ℕ) (a b : ℝ) (aR bR : ℕ → ℝ) :
    rightRadicalHermite K a b aR bR b = aR 0 := by
  rw [rightRadicalHermite_eq_leftRadicalHermite_neg, leftRadicalHermite_left]

/-- Vanishing of `leftRadicalHermite` at the right endpoint `b` when `a < b`. -/
theorem leftRadicalHermite_right (K : ℕ) {a b : ℝ} (hab : a < b) (aL bL : ℕ → ℝ) :
    leftRadicalHermite K a b aL bL b = 0 := by
  have hΔ : 0 < b - a := sub_pos.mpr hab
  rw [leftRadicalHermite_def, rightRadical_self, blendPoly_zero_eval, leftRadical_def,
    leftRadical_pow_odd_eq_rpow hΔ.le K,
    show 1 + (b - a) ^ ((K : ℝ) + 1 / 2) * -((b - a) ^ (-((K : ℝ) + 1 / 2))) = 0 by
      rw [mul_neg, ← Real.rpow_add hΔ, add_neg_cancel, Real.rpow_zero, add_neg_cancel],
    zero_mul]

/-- Vanishing of `rightRadicalHermite` at the left endpoint `a` when `a < b`. -/
theorem rightRadicalHermite_left (K : ℕ) {a b : ℝ} (hab : a < b) (aR bR : ℕ → ℝ) :
    rightRadicalHermite K a b aR bR a = 0 := by
  rw [rightRadicalHermite_eq_leftRadicalHermite_neg]
  exact leftRadicalHermite_right K (neg_lt_neg hab) aR bR

/-- Left endpoint value `radicalHermite K a b aL bL aR bR a = aL 0` for `a < b`. -/
theorem radicalHermite_left_eq (K : ℕ) {a b : ℝ} (hab : a < b) (aL bL aR bR : ℕ → ℝ) :
    radicalHermite K a b aL bL aR bR a = aL 0 := by
  rw [radicalHermite_def, leftRadicalHermite_left, rightRadicalHermite_left K hab, add_zero]

/-- Right endpoint value `radicalHermite K a b aL bL aR bR b = aR 0` for `a < b`. -/
theorem radicalHermite_right_eq (K : ℕ) {a b : ℝ} (hab : a < b) (aL bL aR bR : ℕ → ℝ) :
    radicalHermite K a b aL bL aR bR b = aR 0 := by
  rw [radicalHermite_def, leftRadicalHermite_right K hab, rightRadicalHermite_right, zero_add]

private lemma exists_poly_leftRadicalHermite_sub_expansion (K : ℕ) (a b : ℝ) (aL bL : ℕ → ℝ) :
    ∃ S : ℝ[X], S.natDegree ≤ 4 * K + 1 ∧
      ∀ r ∈ Set.Icc a b,
        leftRadicalHermite K a b aL bL r - halfPowerExpansion K aL bL (leftRadical a r) =
          leftRadical a r ^ (2 * K + 1) * S.eval (leftRadical a r) := by
  obtain ⟨Q, hQ_deg, hQ_eval⟩ := exists_poly_blendPoly_eq K (b - a)
  obtain ⟨H, hH_deg, hH_eval⟩ := exists_poly_halfPowerExpansion_eq K aL bL
  set Q₁ : ℝ[X] := Q.comp (Polynomial.C (b - a) - Polynomial.X ^ 2)
  refine ⟨Q₁ * H, ?_, fun r hr ↦ ?_⟩
  · have hsub_deg : (Polynomial.C (b - a) - Polynomial.X ^ 2).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le
        (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 2)
        (Polynomial.natDegree_X_pow_le (R := ℝ) 2))
    have hQ₁_deg : Q₁.natDegree ≤ 2 * K :=
      Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul hQ_deg hsub_deg).trans (by ring_nf; rfl))
    exact (Polynomial.natDegree_mul_le).trans
      ((Nat.add_le_add hQ₁_deg hH_deg).trans (by omega))
  · have hsq : rightRadical b r ^ 2 = (b - a) - leftRadical a r ^ 2 := by
      linarith [leftRadical_sq_add_rightRadical_sq hr.1 hr.2]
    rw [leftRadicalHermite_def, hQ_eval, hsq, hH_eval]; simp [Q₁]; ring

/-- Single-radical polynomial representation of `leftRadicalHermite` on `[a, b]`. -/
theorem exists_poly_leftRadicalHermite_eq (K : ℕ) (a b : ℝ) (aL bL : ℕ → ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ 6 * K + 2 ∧
      ∀ r ∈ Set.Icc a b, leftRadicalHermite K a b aL bL r = P.eval (leftRadical a r) := by
  obtain ⟨H, hH_deg, hH_eval⟩ := exists_poly_halfPowerExpansion_eq K aL bL
  obtain ⟨S, hS_deg, hS_eval⟩ := exists_poly_leftRadicalHermite_sub_expansion K a b aL bL
  refine ⟨H + Polynomial.X ^ (2 * K + 1) * S, ?_, fun r hr ↦ ?_⟩
  · exact (Polynomial.natDegree_add_le _ _).trans (max_le (Nat.le_trans hH_deg (by omega))
      ((Polynomial.natDegree_mul_le).trans ((Nat.add_le_add
        (Polynomial.natDegree_X_pow_le (R := ℝ) (2 * K + 1)) hS_deg).trans (by omega))))
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← hH_eval, ← hS_eval r hr]; ring

/-- Single-radical polynomial representation of `rightRadicalHermite` on `[a, b]`. -/
theorem exists_poly_rightRadicalHermite_eq (K : ℕ) (a b : ℝ) (aR bR : ℕ → ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ 6 * K + 2 ∧
      ∀ r ∈ Set.Icc a b, rightRadicalHermite K a b aR bR r = P.eval (rightRadical b r) := by
  obtain ⟨P, hP_deg, hP_eval⟩ := exists_poly_leftRadicalHermite_eq K (-b) (-a) aR bR
  refine ⟨P, hP_deg, fun r hr ↦ ?_⟩
  rw [rightRadicalHermite_eq_leftRadicalHermite_neg, rightRadical_eq_leftRadical_neg]
  exact hP_eval (-r) ⟨neg_le_neg hr.2, neg_le_neg hr.1⟩

/-- Global continuity of `radicalHermite`. -/
theorem continuous_radicalHermite (K : ℕ) (a b : ℝ) (aL bL aR bR : ℕ → ℝ) :
    Continuous (radicalHermite K a b aL bL aR bR) :=
  ((continuous_const.add (((continuous_leftRadical a).pow (2 * K + 1)).mul
    ((continuous_blendPoly K (b - a)).comp (continuous_rightRadical b)))).mul
    ((continuous_halfPowerExpansion K aL bL).comp (continuous_leftRadical a))).add
    ((continuous_const.add (((continuous_rightRadical b).pow (2 * K + 1)).mul
      ((continuous_blendPoly K (b - a)).comp (continuous_leftRadical a)))).mul
      ((continuous_halfPowerExpansion K aR bR).comp (continuous_rightRadical b)))

/-- Continuity of `radicalHermite` on any subset `s : Set ℝ`. -/
theorem continuousOn_radicalHermite (K : ℕ) (a b : ℝ) (aL bL aR bR : ℕ → ℝ) {s : Set ℝ} :
    ContinuousOn (radicalHermite K a b aL bL aR bR) s :=
  (continuous_radicalHermite K a b aL bL aR bR).continuousOn

/-- Smoothness of `radicalHermite` on the open interval `(a, b)`. -/
theorem contDiffOn_radicalHermite_Ioo (K : ℕ) (a b : ℝ) (aL bL aR bR : ℕ → ℝ)
    {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (radicalHermite K a b aL bL aR bR) (Set.Ioo a b) := by
  have hL : ContDiffOn ℝ n (leftRadical a) (Set.Ioo a b) :=
    (contDiffOn_leftRadical_Ioi a).mono Set.Ioo_subset_Ioi_self
  have hR : ContDiffOn ℝ n (rightRadical b) (Set.Ioo a b) :=
    (contDiffOn_rightRadical_Iio b).mono Set.Ioo_subset_Iio_self
  have hleft : ContDiffOn ℝ n (leftRadicalHermite K a b aL bL) (Set.Ioo a b) := by
    unfold leftRadicalHermite
    exact (contDiffOn_const.add ((hL.pow (2 * K + 1)).mul
      ((contDiff_blendPoly K (b - a)).comp_contDiffOn hR))).mul
      ((contDiff_halfPowerExpansion K aL bL).comp_contDiffOn hL)
  have hright : ContDiffOn ℝ n (rightRadicalHermite K a b aR bR) (Set.Ioo a b) := by
    unfold rightRadicalHermite
    exact (contDiffOn_const.add ((hR.pow (2 * K + 1)).mul
      ((contDiff_blendPoly K (b - a)).comp_contDiffOn hL))).mul
      ((contDiff_halfPowerExpansion K aR bR).comp_contDiffOn hR)
  exact hleft.add hright

private lemma exists_const_abs_rightRadicalHermite_le
    (K : ℕ) {a b : ℝ} (hab : a < b) (aR bR : ℕ → ℝ) :
    ∃ M ≥ 0, ∀ r ∈ Set.Icc a b,
      |rightRadicalHermite K a b aR bR r| ≤ M * (r - a) ^ (K + 1) := by
  obtain ⟨C₁, hC₁_nonneg, hC₁⟩ :=
    exists_const_abs_one_add_rpow_mul_blendPoly_le K (sub_pos.mpr hab)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_halfPowerExpansion K aR bR).comp (continuous_rightRadical b)).continuousOn
  refine ⟨C₁ * max M₂ 0, mul_nonneg hC₁_nonneg (le_max_right M₂ 0), fun r hr ↦ ?_⟩
  rw [rightRadicalHermite_def, abs_mul]
  have hbr_eq : rightRadical b r ^ (2 * K + 1) =
      ((b - a) - leftRadical a r ^ 2) ^ ((K : ℝ) + 1 / 2) := by
    rw [rightRadical_def, leftRadical_pow_odd_eq_rpow (sub_nonneg.mpr hr.2) K,
      leftRadical_sq hr.1]
    ring_nf
  have hblend_le : |1 + rightRadical b r ^ (2 * K + 1) * blendPoly K (b - a) (leftRadical a r)| ≤
      C₁ * (r - a) ^ (K + 1) := by
    rw [hbr_eq]
    have hle := hC₁ (leftRadical a r) (by rw [leftRadical_sq hr.1]; linarith [hr.2])
    rwa [show leftRadical a r ^ (2 * K + 2) = (r - a) ^ (K + 1) by
      rw [show 2 * K + 2 = 2 * (K + 1) by ring, pow_mul, leftRadical_sq hr.1]] at hle
  exact (mul_le_mul hblend_le ((hM₂ r hr).trans (le_max_left M₂ 0)) (abs_nonneg _)
    (mul_nonneg hC₁_nonneg (pow_nonneg (sub_nonneg.mpr hr.1) _))).trans_eq (by ring)

/-- Left endpoint asymptotic matching of `radicalHermite` to `halfPowerExpansion K aL bL`
up to `O((r - a) ^ ((K : ℝ) + 1 / 2))` as `r → a⁺`. -/
theorem radicalHermite_sub_leftExpansion_isBigO (K : ℕ) {a b : ℝ} (hab : a < b)
    (aL bL aR bR : ℕ → ℝ) :
    (fun r ↦ radicalHermite K a b aL bL aR bR r -
      halfPowerExpansion K aL bL (leftRadical a r))
      =O[𝓝[≥] a] fun r ↦ (r - a) ^ ((K : ℝ) + 1 / 2) := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((continuous_blendPoly K (b - a)).comp (continuous_rightRadical b)).continuousOn.mul
      ((continuous_halfPowerExpansion K aL bL).comp (continuous_leftRadical a)).continuousOn)
  obtain ⟨M₂, hM₂_nonneg, hM₂⟩ := exists_const_abs_rightRadicalHermite_le K hab aR bR
  set M : ℝ := max M₁ 0 + M₂ * (b - a) ^ (1 / 2 : ℝ)
  rw [Asymptotics.isBigO_iff]
  refine ⟨M, ?_⟩
  filter_upwards [inter_mem_nhdsWithin (Set.Ici a) (isOpen_Iio.mem_nhds hab)] with r hr_ico
  have hr : r ∈ Set.Icc a b := ⟨hr_ico.1, hr_ico.2.le⟩
  have hra_nonneg : 0 ≤ r - a := sub_nonneg.mpr hr.1
  have hrpow_nonneg : 0 ≤ (r - a) ^ ((K : ℝ) + 1 / 2) := Real.rpow_nonneg hra_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrpow_nonneg,
    show radicalHermite K a b aL bL aR bR r - halfPowerExpansion K aL bL (leftRadical a r) =
      leftRadical a r ^ (2 * K + 1) *
        (blendPoly K (b - a) (rightRadical b r) * halfPowerExpansion K aL bL (leftRadical a r)) +
      rightRadicalHermite K a b aR bR r by rw [radicalHermite_def, leftRadicalHermite_def]; ring]
  have hterm1 : |leftRadical a r ^ (2 * K + 1) *
      (blendPoly K (b - a) (rightRadical b r) * halfPowerExpansion K aL bL (leftRadical a r))| ≤
      max M₁ 0 * (r - a) ^ ((K : ℝ) + 1 / 2) := by
    rw [abs_mul, leftRadical_def, leftRadical_pow_odd_eq_rpow hra_nonneg K,
      abs_of_nonneg hrpow_nonneg, mul_comm ((r - a) ^ ((K : ℝ) + 1 / 2))]
    exact mul_le_mul_of_nonneg_right ((hM₁ r hr).trans (le_max_left M₁ 0)) hrpow_nonneg
  have hrpow_split : (r - a) ^ (K + 1) ≤
      (b - a) ^ (1 / 2 : ℝ) * (r - a) ^ ((K : ℝ) + 1 / 2) := by
    have hle_half : (r - a) ^ (1 / 2 : ℝ) ≤ (b - a) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hra_nonneg (by linarith [hr.2]) (by positivity)
    rcases eq_or_lt_of_le hra_nonneg with hra0 | hra_pos
    · rw [← hra0, zero_pow (Nat.succ_ne_zero K)]; positivity
    · rw [← Real.rpow_natCast (r - a) (K + 1), Nat.cast_add, Nat.cast_one,
        show (K + 1 : ℝ) = ((K : ℝ) + 1 / 2) + (1 / 2 : ℝ) by ring, Real.rpow_add hra_pos,
        mul_comm]
      exact mul_le_mul_of_nonneg_right hle_half hrpow_nonneg
  have hterm2 : |rightRadicalHermite K a b aR bR r| ≤
      (M₂ * (b - a) ^ (1 / 2 : ℝ)) * (r - a) ^ ((K : ℝ) + 1 / 2) :=
    (hM₂ r hr).trans ((mul_le_mul_of_nonneg_left hrpow_split hM₂_nonneg).trans_eq (by ring))
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by dsimp [M]; ring))

/-- Right endpoint asymptotic matching of `radicalHermite` to `halfPowerExpansion K aR bR`
up to `O((b - r) ^ ((K : ℝ) + 1 / 2))` as `r → b⁻`. -/
theorem radicalHermite_sub_rightExpansion_isBigO (K : ℕ) {a b : ℝ} (hab : a < b)
    (aL bL aR bR : ℕ → ℝ) :
    (fun r ↦ radicalHermite K a b aL bL aR bR r -
      halfPowerExpansion K aR bR (rightRadical b r))
      =O[𝓝[≤] b] fun r ↦ (b - r) ^ ((K : ℝ) + 1 / 2) := by
  have hleft := radicalHermite_sub_leftExpansion_isBigO K (neg_lt_neg hab) aR bR aL bL
  have htend : Tendsto (fun r : ℝ ↦ -r) (𝓝[≤] b) (𝓝[≥] (-b)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hr ↦ neg_le_neg hr⟩
  refine (hleft.comp_tendsto htend).congr'
    (Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun r ↦ ?_)
  · dsimp [Function.comp_def]
    have hL_sym : leftRadicalHermite K a b aL bL r =
        rightRadicalHermite K (-b) (-a) aL bL (-r) := by
      rw [rightRadicalHermite_eq_leftRadicalHermite_neg, neg_neg, neg_neg, neg_neg]
    rw [radicalHermite_def, radicalHermite_def,
      add_comm (leftRadicalHermite K (-b) (-a) aR bR (-r)),
      ← rightRadicalHermite_eq_leftRadicalHermite_neg, hL_sym, rightRadical_eq_leftRadical_neg]
  · simp [sub_eq_add_neg, add_comm]

/-- Decomposition of
`leftRadicalHermite K a b aL bL r - halfPowerExpansion K aL bL (leftRadical a r)` on `[a, b]` as a
single-radical remainder polynomial with powers `2 * K + 1 ≤ m ≤ 6 * K + 2`. -/
theorem exists_coeffs_leftRadicalHermite_sub_halfPowerExpansion (K : ℕ) (a b : ℝ)
    (aL bL : ℕ → ℝ) :
    ∃ c : ℕ → ℝ, ∀ r ∈ Set.Icc a b,
      leftRadicalHermite K a b aL bL r - halfPowerExpansion K aL bL (leftRadical a r) =
        ∑ m ∈ Finset.Icc (2 * K + 1) (6 * K + 2), c m * leftRadical a r ^ m := by
  obtain ⟨S, hS_deg, hS_eval⟩ := exists_poly_leftRadicalHermite_sub_expansion K a b aL bL
  refine ⟨fun m ↦ S.coeff (m - (2 * K + 1)), fun r hr ↦ ?_⟩
  rw [hS_eval r hr, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hS_deg), Finset.mul_sum]
  refine Finset.sum_bij' (fun k _ ↦ k + (2 * K + 1)) (fun m _ ↦ m - (2 * K + 1))
    (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
    (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega)
    (fun k _ ↦ Nat.add_sub_cancel k _)
    (fun m hm ↦ Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1)
    (fun k _ ↦ by simp only [Nat.add_sub_cancel, pow_add]; ring)

/-- Decomposition of
`rightRadicalHermite K a b aR bR r - halfPowerExpansion K aR bR (rightRadical b r)` on `[a, b]` as a
single-radical remainder polynomial with powers `2 * K + 1 ≤ m ≤ 6 * K + 2`. -/
theorem exists_coeffs_rightRadicalHermite_sub_halfPowerExpansion (K : ℕ) (a b : ℝ)
    (aR bR : ℕ → ℝ) :
    ∃ c : ℕ → ℝ, ∀ r ∈ Set.Icc a b,
      rightRadicalHermite K a b aR bR r - halfPowerExpansion K aR bR (rightRadical b r) =
        ∑ m ∈ Finset.Icc (2 * K + 1) (6 * K + 2), c m * rightRadical b r ^ m := by
  obtain ⟨c, hc⟩ := exists_coeffs_leftRadicalHermite_sub_halfPowerExpansion K (-b) (-a) aR bR
  refine ⟨c, fun r hr ↦ ?_⟩
  rw [rightRadicalHermite_eq_leftRadicalHermite_neg, rightRadical_eq_leftRadical_neg]
  exact hc (-r) ⟨neg_le_neg hr.2, neg_le_neg hr.1⟩

private lemma iteratedDeriv_rpow_const_of_pos (α : ℝ) (j : ℕ) :
    Set.EqOn (iteratedDeriv j (fun x : ℝ ↦ x ^ α))
      (fun x : ℝ ↦ (∏ i ∈ Finset.range j, (α - i)) * x ^ (α - j)) (Set.Ioi 0) := by
  induction j with
  | zero => intro x _; simp
  | succ j ih =>
    intro x hx
    have hd : HasDerivAt (fun y : ℝ ↦ (∏ i ∈ Finset.range j, (α - i)) * y ^ (α - j))
        ((∏ i ∈ Finset.range j, (α - i)) * (1 * (α - j) * x ^ ((α - j) - 1))) x :=
      ((hasDerivAt_id x).rpow_const (Or.inl (ne_of_gt hx))).const_mul _
    rw [iteratedDeriv_succ, (ih.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx)).deriv_eq,
      hd.deriv, Finset.prod_range_succ]
    push_cast; ring_nf

private lemma leftRadical_pow_eqOn_Ioi (a : ℝ) (m : ℕ) :
    Set.EqOn (fun r ↦ leftRadical a r ^ m) (fun r ↦ (r - a) ^ ((m : ℝ) / 2)) (Set.Ioi a) :=
  fun r hr ↦ by
    dsimp only
    rw [leftRadical_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (sub_pos.mpr hr).le, one_div_mul_eq_div]

/-- Exact `j`-th derivative of `r ↦ leftRadical a r ^ m` on `(a, ∞)`. -/
theorem iteratedDeriv_leftRadical_pow_Ioi (a : ℝ) (m j : ℕ) :
    Set.EqOn (iteratedDeriv j (fun r ↦ leftRadical a r ^ m))
      (fun r ↦ (∏ i ∈ Finset.range j, ((m : ℝ) / 2 - i)) * (r - a) ^ ((m : ℝ) / 2 - j))
      (Set.Ioi a) := fun r hr ↦ by
  rw [(leftRadical_pow_eqOn_Ioi a m).iteratedDeriv_of_isOpen isOpen_Ioi j hr,
    iteratedDeriv_comp_sub_const j (fun x : ℝ ↦ x ^ ((m : ℝ) / 2)) a]
  exact iteratedDeriv_rpow_const_of_pos ((m : ℝ) / 2) j (sub_pos.mpr hr)

/-- Exact `j`-th derivative of `r ↦ rightRadical b r ^ m` on `(-∞, b)`. -/
theorem iteratedDeriv_rightRadical_pow_Iio (b : ℝ) (m j : ℕ) :
    Set.EqOn (iteratedDeriv j (fun r ↦ rightRadical b r ^ m))
      (fun r ↦ (-1 : ℝ) ^ j * (∏ i ∈ Finset.range j, ((m : ℝ) / 2 - i)) *
        (b - r) ^ ((m : ℝ) / 2 - j))
      (Set.Iio b) := fun r hr ↦ by
  have heq : (fun x ↦ rightRadical b x ^ m) = fun x ↦ leftRadical (-b) (-x) ^ m := by
    ext x; rw [rightRadical_eq_leftRadical_neg]
  rw [heq, iteratedDeriv_comp_neg j (fun x ↦ leftRadical (-b) x ^ m) r,
    iteratedDeriv_leftRadical_pow_Ioi (-b) m j (neg_lt_neg hr)]
  simp [sub_eq_add_neg, add_comm, mul_assoc]

/-- Exact `j`-th derivative of a single-radical left remainder polynomial
`∑ m ∈ Finset.Icc (2 * K + 1) N, c m * leftRadical a r ^ m` on `(a, ∞)`. -/
theorem iteratedDeriv_leftRadicalRemainder_eq (K N j : ℕ) (c : ℕ → ℝ) (a : ℝ) :
    Set.EqOn
      (iteratedDeriv j (fun r ↦ ∑ m ∈ Finset.Icc (2 * K + 1) N, c m * leftRadical a r ^ m))
      (fun r ↦ ∑ m ∈ Finset.Icc (2 * K + 1) N,
        c m * (∏ i ∈ Finset.range j, ((m : ℝ) / 2 - i)) * (r - a) ^ ((m : ℝ) / 2 - j))
      (Set.Ioi a) := fun r hr ↦ by
  rw [iteratedDeriv_fun_sum fun m _ ↦ contDiffAt_const.mul
    ((contDiffOn_leftRadical_Ioi a).pow m |>.contDiffAt (isOpen_Ioi.mem_nhds hr))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_leftRadical_pow_Ioi a m j hr]; ring

/-- Exact `j`-th derivative of a single-radical right remainder polynomial
`∑ m ∈ Finset.Icc (2 * K + 1) N, c m * rightRadical b r ^ m` on `(-∞, b)`. -/
theorem iteratedDeriv_rightRadicalRemainder_eq (K N j : ℕ) (c : ℕ → ℝ) (b : ℝ) :
    Set.EqOn
      (iteratedDeriv j (fun r ↦ ∑ m ∈ Finset.Icc (2 * K + 1) N, c m * rightRadical b r ^ m))
      (fun r ↦ ∑ m ∈ Finset.Icc (2 * K + 1) N,
        (-1 : ℝ) ^ j * c m * (∏ i ∈ Finset.range j, ((m : ℝ) / 2 - i)) *
          (b - r) ^ ((m : ℝ) / 2 - j))
      (Set.Iio b) := fun r hr ↦ by
  rw [iteratedDeriv_fun_sum fun m _ ↦ contDiffAt_const.mul
    ((contDiffOn_rightRadical_Iio b).pow m |>.contDiffAt (isOpen_Iio.mem_nhds hr))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_rightRadical_pow_Iio b m j hr]; ring

/-- Vanishing of the `j`-th derivative (`j ≤ K`) of a single-radical left remainder polynomial as
`r → a⁺`. -/
theorem tendsto_iteratedDeriv_leftRadicalRemainder_nhdsGT (K N j : ℕ) (hj : j ≤ K)
    (c : ℕ → ℝ) (a : ℝ) :
    Tendsto
      (iteratedDeriv j (fun r ↦ ∑ m ∈ Finset.Icc (2 * K + 1) N, c m * leftRadical a r ^ m))
      (𝓝[>] a) (𝓝 0) := by
  have hsum : ∀ s : Finset ℕ, (∀ m ∈ s, 2 * K + 1 ≤ m) →
      Tendsto (fun r ↦ ∑ m ∈ s,
        c m * (∏ i ∈ Finset.range j, ((m : ℝ) / 2 - i)) * (r - a) ^ ((m : ℝ) / 2 - j))
        (𝓝[>] a) (𝓝 0) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert m s hms ih =>
      simp only [Finset.sum_insert hms]
      rw [← add_zero (0 : ℝ)]
      refine Tendsto.add ?_ (ih fun m' hm' ↦ hs m' (Finset.mem_insert_of_mem hm'))
      have hm_ge : 2 * K + 1 ≤ m := hs m (Finset.mem_insert_self m s)
      have hexp_pos : 0 < (m : ℝ) / 2 - j := by
        have : (2 * j + 1 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 * j + 1 ≤ m)
        linarith
      have hrpow : Tendsto (fun r ↦ (r - a) ^ ((m : ℝ) / 2 - j)) (𝓝[>] a) (𝓝 0) := by
        have hsub : Tendsto (fun r : ℝ ↦ r - a) (𝓝[>] a) (𝓝 0) := by
          have hc : ContinuousAt (fun r : ℝ ↦ r - a) a := continuousAt_id.sub continuousAt_const
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        rw [← Real.zero_rpow hexp_pos.ne']
        exact (Real.continuous_rpow_const hexp_pos.le).continuousAt.tendsto.comp hsub
      simpa using hrpow.const_mul (c m * ∏ i ∈ Finset.range j, ((m : ℝ) / 2 - i))
  refine (hsum (Finset.Icc (2 * K + 1) N) fun m hm ↦ (Finset.mem_Icc.mp hm).1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (iteratedDeriv_leftRadicalRemainder_eq K N j c a hr).symm

/-- Vanishing of the `j`-th derivative (`j ≤ K`) of a single-radical right remainder polynomial as
`r → b⁻`. -/
theorem tendsto_iteratedDeriv_rightRadicalRemainder_nhdsLT (K N j : ℕ) (hj : j ≤ K)
    (c : ℕ → ℝ) (b : ℝ) :
    Tendsto
      (iteratedDeriv j (fun r ↦ ∑ m ∈ Finset.Icc (2 * K + 1) N, c m * rightRadical b r ^ m))
      (𝓝[<] b) (𝓝 0) := by
  have hleft := tendsto_iteratedDeriv_leftRadicalRemainder_nhdsGT K N j hj c (-b)
  have htend : Tendsto (fun r : ℝ ↦ -r) (𝓝[<] b) (𝓝[>] (-b)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hr ↦ neg_lt_neg hr⟩
  have hcomp := (hleft.comp htend).const_mul ((-1 : ℝ) ^ j)
  rw [mul_zero] at hcomp
  refine hcomp.congr' (Eventually.of_forall fun r ↦ ?_)
  dsimp [Function.comp_def]
  have heq : (fun x ↦ ∑ m ∈ Finset.Icc (2 * K + 1) N, c m * rightRadical b x ^ m) =
      fun x ↦ ∑ m ∈ Finset.Icc (2 * K + 1) N, c m * leftRadical (-b) (-x) ^ m := by
    ext x; simp_rw [rightRadical_eq_leftRadical_neg]
  rw [heq, iteratedDeriv_comp_neg j
    (fun x ↦ ∑ m ∈ Finset.Icc (2 * K + 1) N, c m * leftRadical (-b) x ^ m) r, smul_eq_mul]

private lemma exists_const_abs_iteratedDeriv_leftRadicalRemainder_rpow_le
    (K N j : ℕ) (α : ℝ) (hα : ∀ m ∈ Finset.Icc (2 * K + 1) N, (j : ℝ) + α ≤ (m : ℝ) / 2)
    (c : ℕ → ℝ) (a b : ℝ) :
    ∃ C ≥ 0, ∀ r ∈ Set.Ioo a b,
      |iteratedDeriv j (fun x ↦ ∑ m ∈ Finset.Icc (2 * K + 1) N, c m * leftRadical a x ^ m) r| ≤
        C * (r - a) ^ α := by
  refine ⟨∑ m ∈ Finset.Icc (2 * K + 1) N,
      |c m * ∏ i ∈ Finset.range j, ((m : ℝ) / 2 - i)| *
        (max (b - a) 0) ^ ((m : ℝ) / 2 - (j + α)),
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (le_max_right _ _) _),
    fun r hr ↦ ?_⟩
  rw [iteratedDeriv_leftRadicalRemainder_eq K N j c a hr.1, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  have hrem_nonneg : 0 ≤ (m : ℝ) / 2 - (j + α) := sub_nonneg.mpr (hα m hm)
  have hra_pos : 0 < r - a := sub_pos.mpr hr.1
  rw [abs_mul, show (m : ℝ) / 2 - j = α + ((m : ℝ) / 2 - (j + α)) by ring, Real.rpow_add hra_pos,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hra_pos.le _) (Real.rpow_nonneg hra_pos.le _))]
  have hle_max : (r - a) ^ ((m : ℝ) / 2 - (j + α)) ≤
      (max (b - a) 0) ^ ((m : ℝ) / 2 - (j + α)) :=
    Real.rpow_le_rpow hra_pos.le
      ((by linarith [hr.2] : r - a ≤ b - a).trans (le_max_left (b - a) (0 : ℝ))) hrem_nonneg
  calc
    |c m * ∏ i ∈ Finset.range j, ((m : ℝ) / 2 - i)| *
        ((r - a) ^ α * (r - a) ^ ((m : ℝ) / 2 - (j + α)))
      = |c m * ∏ i ∈ Finset.range j, ((m : ℝ) / 2 - i)| *
          (r - a) ^ ((m : ℝ) / 2 - (j + α)) * (r - a) ^ α := by ring
    _ ≤ |c m * ∏ i ∈ Finset.range j, ((m : ℝ) / 2 - i)| *
          (max (b - a) 0) ^ ((m : ℝ) / 2 - (j + α)) * (r - a) ^ α := by gcongr

private lemma exists_const_abs_iteratedDeriv_rightRadicalRemainder_rpow_le
    (K N j : ℕ) (α : ℝ) (hα : ∀ m ∈ Finset.Icc (2 * K + 1) N, (j : ℝ) + α ≤ (m : ℝ) / 2)
    (c : ℕ → ℝ) (a b : ℝ) :
    ∃ C ≥ 0, ∀ r ∈ Set.Ioo a b,
      |iteratedDeriv j (fun x ↦ ∑ m ∈ Finset.Icc (2 * K + 1) N, c m * rightRadical b x ^ m) r| ≤
        C * (b - r) ^ α := by
  obtain ⟨C, hC_nonneg, hC⟩ :=
    exists_const_abs_iteratedDeriv_leftRadicalRemainder_rpow_le K N j α hα c (-b) (-a)
  refine ⟨C, hC_nonneg, fun r hr ↦ ?_⟩
  have heq : (fun x ↦ ∑ m ∈ Finset.Icc (2 * K + 1) N, c m * rightRadical b x ^ m) =
      fun x ↦ ∑ m ∈ Finset.Icc (2 * K + 1) N, c m * leftRadical (-b) (-x) ^ m := by
    ext x; simp_rw [rightRadical_eq_leftRadical_neg]
  rw [heq, iteratedDeriv_comp_neg j
    (fun x ↦ ∑ m ∈ Finset.Icc (2 * K + 1) N, c m * leftRadical (-b) x ^ m) r,
    smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  simpa [sub_eq_add_neg, add_comm] using hC (-r) ⟨neg_lt_neg hr.2, neg_lt_neg hr.1⟩

/-- `(r - a) ^ (1 / 2)` bound on `(a, b)` for the `j`-th derivative (`j ≤ K`) of a single-radical
left remainder polynomial. -/
theorem exists_const_abs_iteratedDeriv_leftRadicalRemainder_sqrt_le (K N j : ℕ) (hj : j ≤ K)
    (c : ℕ → ℝ) (a b : ℝ) :
    ∃ C ≥ 0, ∀ r ∈ Set.Ioo a b,
      |iteratedDeriv j (fun x ↦ ∑ m ∈ Finset.Icc (2 * K + 1) N, c m * leftRadical a x ^ m) r| ≤
        C * (r - a) ^ (1 / 2 : ℝ) :=
  exists_const_abs_iteratedDeriv_leftRadicalRemainder_rpow_le K N j (1 / 2 : ℝ) (fun m hm ↦ by
    have : (2 * j + 1 : ℝ) ≤ m := by
      exact_mod_cast (by have := (Finset.mem_Icc.mp hm).1; omega : 2 * j + 1 ≤ m)
    linarith) c a b

/-- `(b - r) ^ (1 / 2)` bound on `(a, b)` for the `j`-th derivative (`j ≤ K`) of a single-radical
right remainder polynomial. -/
theorem exists_const_abs_iteratedDeriv_rightRadicalRemainder_sqrt_le (K N j : ℕ) (hj : j ≤ K)
    (c : ℕ → ℝ) (a b : ℝ) :
    ∃ C ≥ 0, ∀ r ∈ Set.Ioo a b,
      |iteratedDeriv j (fun x ↦ ∑ m ∈ Finset.Icc (2 * K + 1) N, c m * rightRadical b x ^ m) r| ≤
        C * (b - r) ^ (1 / 2 : ℝ) :=
  exists_const_abs_iteratedDeriv_rightRadicalRemainder_rpow_le K N j (1 / 2 : ℝ) (fun m hm ↦ by
    have : (2 * j + 1 : ℝ) ≤ m := by
      exact_mod_cast (by have := (Finset.mem_Icc.mp hm).1; omega : 2 * j + 1 ≤ m)
    linarith) c a b

/-- `(r - a) ^ (-1 / 2)` bound on `(a, b)` for the `j`-th derivative (`j ≤ K + 1`) of a
single-radical left remainder polynomial. -/
theorem exists_const_abs_iteratedDeriv_leftRadicalRemainder_inv_sqrt_le (K N j : ℕ)
    (hj : j ≤ K + 1) (c : ℕ → ℝ) (a b : ℝ) :
    ∃ C ≥ 0, ∀ r ∈ Set.Ioo a b,
      |iteratedDeriv j (fun x ↦ ∑ m ∈ Finset.Icc (2 * K + 1) N, c m * leftRadical a x ^ m) r| ≤
        C * (r - a) ^ (-(1 / 2 : ℝ)) :=
  exists_const_abs_iteratedDeriv_leftRadicalRemainder_rpow_le K N j (-(1 / 2 : ℝ)) (fun m hm ↦ by
    have : (2 * j : ℝ) ≤ m + 1 := by
      exact_mod_cast (by have := (Finset.mem_Icc.mp hm).1; omega : 2 * j ≤ m + 1)
    linarith) c a b

/-- `(b - r) ^ (-1 / 2)` bound on `(a, b)` for the `j`-th derivative (`j ≤ K + 1`) of a
single-radical right remainder polynomial. -/
theorem exists_const_abs_iteratedDeriv_rightRadicalRemainder_inv_sqrt_le (K N j : ℕ)
    (hj : j ≤ K + 1) (c : ℕ → ℝ) (a b : ℝ) :
    ∃ C ≥ 0, ∀ r ∈ Set.Ioo a b,
      |iteratedDeriv j (fun x ↦ ∑ m ∈ Finset.Icc (2 * K + 1) N, c m * rightRadical b x ^ m) r| ≤
        C * (b - r) ^ (-(1 / 2 : ℝ)) :=
  exists_const_abs_iteratedDeriv_rightRadicalRemainder_rpow_le K N j (-(1 / 2 : ℝ)) (fun m hm ↦ by
    have : (2 * j : ℝ) ≤ m + 1 := by
      exact_mod_cast (by have := (Finset.mem_Icc.mp hm).1; omega : 2 * j ≤ m + 1)
    linarith) c a b

private lemma poly_isLittleO_pow_self {K : ℕ} {a : ℝ} {d : ℕ → ℝ}
    (hd : (fun r : ℝ ↦ ∑ k ∈ Finset.range (K + 1), d k * (r - a) ^ k) =o[𝓝[>] a]
      fun r ↦ (r - a) ^ K) {k : ℕ} (hk : k ≤ K) : d k = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    set P : ℝ → ℝ := fun r ↦
      ∑ m ∈ Finset.range (K + 1), if m < k then 0 else d m * (r - a) ^ (m - k)
    have hP_cont : Continuous P :=
      ContDiff.continuous (ContDiff.sum (𝕜 := ℝ) (n := ⊤) fun m _ ↦ by
        split_ifs
        · exact contDiff_const
        · exact contDiff_const.mul ((contDiff_id.sub contDiff_const).pow _))
    have hPa : P a = d k := by
      dsimp [P]
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk
        split_ifs with hlt
        · rfl
        · simp [zero_pow (by omega : 0 < m - k).ne']
      · exact fun hk_mem ↦ False.elim (hk_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    have hpow_O : (fun r : ℝ ↦ ((r - a) ^ k)⁻¹ * (r - a) ^ K) =O[𝓝[>] a] fun _ ↦ (1 : ℝ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (by linarith : a < a + 1)] with r hr
      have hra_pos : 0 < r - a := sub_pos.mpr hr.1
      have hpow : (r - a) ^ K = (r - a) ^ k * (r - a) ^ (K - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      have heq : ((r - a) ^ k)⁻¹ * (r - a) ^ K = (r - a) ^ (K - k) := by
        rw [hpow, ← mul_assoc, inv_mul_cancel₀ (pow_pos hra_pos k).ne', one_mul]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, heq,
        abs_of_nonneg (pow_nonneg hra_pos.le _)]
      exact pow_le_one₀ hra_pos.le (by linarith [hr.2])
    have hinv_tend : Tendsto
        (fun r ↦ ((r - a) ^ k)⁻¹ * ∑ m ∈ Finset.range (K + 1), d m * (r - a) ^ m)
        (𝓝[>] a) (𝓝 0) :=
      (Asymptotics.isLittleO_one_iff (E''' := ℝ) (F := ℝ)).mp
        (((Asymptotics.isBigO_refl (fun r : ℝ ↦ ((r - a) ^ k)⁻¹) (𝓝[>] a)).mul_isLittleO
          hd).trans_isBigO hpow_O)
    have hcongr : (fun r ↦ ((r - a) ^ k)⁻¹ * ∑ m ∈ Finset.range (K + 1), d m * (r - a) ^ m)
        =ᶠ[𝓝[>] a] P := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hra_pos : 0 < r - a := sub_pos.mpr hr
      dsimp [P]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hlt
      · rw [ih m hlt (hlt.le.trans hk), zero_mul, mul_zero]
      · have hpow : (r - a) ^ m = (r - a) ^ k * (r - a) ^ (m - k) := by
          rw [← pow_add, Nat.add_sub_of_le (not_lt.mp hlt)]
        rw [hpow]
        field_simp [(pow_pos hra_pos k).ne']
    rw [← hPa]
    exact tendsto_nhds_unique (hP_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hinv_tend.congr' hcongr)

/-- Vanishing of the `j`-th derivative (`j ≤ K`) of `rightRadicalHermite K a b aR bR` as
`r → a⁺` when `a < b`. -/
theorem tendsto_iteratedDeriv_rightRadicalHermite_nhdsGT (K j : ℕ) (hj : j ≤ K)
    {a b : ℝ} (hab : a < b) (aR bR : ℕ → ℝ) :
    Tendsto (iteratedDeriv j (rightRadicalHermite K a b aR bR)) (𝓝[>] a) (𝓝 0) := by
  set g : ℝ → ℝ := fun r ↦
    (1 + rightRadical b r ^ (2 * K + 1) *
      ∑ l ∈ Finset.range (K + 1), blendCoeff K l (b - a) * (r - a) ^ l) *
      halfPowerExpansion K aR bR (rightRadical b r)
  have hg_smooth : ContDiffOn ℝ ⊤ g (Set.Iio b) := by
    have hR : ContDiffOn ℝ ⊤ (rightRadical b) (Set.Iio b) := contDiffOn_rightRadical_Iio b
    have hsum : ContDiff ℝ ⊤ fun r : ℝ ↦
        ∑ l ∈ Finset.range (K + 1), blendCoeff K l (b - a) * (r - a) ^ l :=
      ContDiff.sum fun l _ ↦ contDiff_const.mul ((contDiff_id.sub contDiff_const).pow l)
    exact (contDiffOn_const.add ((hR.pow (2 * K + 1)).mul hsum.contDiffOn)).mul
      ((contDiff_halfPowerExpansion K aR bR).comp_contDiffOn hR)
  have hg_eq : Set.EqOn (rightRadicalHermite K a b aR bR) g (Set.Ico a b) := fun r hr ↦ by
    rw [rightRadicalHermite_def]
    congr 3
    rw [blendPoly_def]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [pow_mul, leftRadical_sq hr.1]
  obtain ⟨M₀, _, hM₀⟩ := exists_const_abs_rightRadicalHermite_le K hab aR bR
  have hg_K : ContDiffOn ℝ K g (Set.Ico a b) :=
    (hg_smooth.mono Set.Ico_subset_Iio_self).of_le le_top
  have htaylor := (taylor_isLittleO (convex_Ico a b) (Set.left_mem_Ico.mpr hab) hg_K).mono
    (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hab) Set.Ioo_subset_Ico_self))
  have hg_o : g =o[𝓝[>] a] fun r ↦ (r - a) ^ K := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    set M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hab (by linarith [div_pos hc hM_pos] : a < a + c / M))]
      with r hr
    have hr_ico : r ∈ Set.Ico a b := ⟨hr.1.le, hr.2.trans_le (min_le_left _ _)⟩
    have hra_pos : 0 < r - a := sub_pos.mpr hr.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hra_pos.le K),
      ← hg_eq hr_ico]
    calc
      |rightRadicalHermite K a b aR bR r| ≤ M₀ * (r - a) ^ (K + 1) :=
        hM₀ r ⟨hr_ico.1, hr_ico.2.le⟩
      _ ≤ M * (r - a) ^ (K + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hra_pos.le _)
      _ = (M * (r - a)) * (r - a) ^ K := by rw [pow_succ']; ring
      _ ≤ c * (r - a) ^ K :=
        mul_le_mul_of_nonneg_right ((mul_lt_mul_of_pos_left
          (by linarith [hr.2.trans_le (min_le_right _ _)] : r - a < c / M) hM_pos).le.trans
          (by rw [mul_div_cancel₀ _ hM_pos.ne'])) (pow_nonneg hra_pos.le K)
  have hpoly_o : (fun r ↦ ∑ k ∈ Finset.range (K + 1),
      ((k ! : ℝ)⁻¹ * iteratedDerivWithin k g (Set.Ico a b) a) * (r - a) ^ k)
      =o[𝓝[>] a] fun r ↦ (r - a) ^ K := by
    refine (hg_o.sub htaylor).congr' (Eventually.of_forall fun r ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [sub_sub_cancel, taylor_within_apply]
    simp only [smul_eq_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    ring
  have hj_within : iteratedDerivWithin j g (Set.Ico a b) a = 0 :=
    (mul_eq_zero.mp (poly_isLittleO_pow_self hpoly_o hj)).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)))
  have hj_at : iteratedDeriv j g a = 0 := by
    rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ico a b)
      ((hg_smooth.contDiffAt (isOpen_Iio.mem_nhds hab)).of_le le_top)
      (Set.left_mem_Ico.mpr hab), hj_within]
  have hev : iteratedDerivWithin j g (Set.Iio b) =ᶠ[𝓝 a] iteratedDeriv j g :=
    Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hab) fun x hx ↦
      iteratedDerivWithin_eq_iteratedDeriv isOpen_Iio.uniqueDiffOn
        ((hg_smooth.contDiffAt (isOpen_Iio.mem_nhds hx)).of_le le_top) hx
  have hj_cont : ContinuousAt (iteratedDeriv j g) a :=
    ((hg_smooth.continuousOn_iteratedDerivWithin le_top isOpen_Iio.uniqueDiffOn).continuousAt
      (isOpen_Iio.mem_nhds hab)).congr hev
  refine (by rw [← hj_at]; exact hj_cont.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (iteratedDeriv j g) (𝓝[>] a) (𝓝 0)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with r hr
  exact (hg_eq.mono Set.Ioo_subset_Ico_self).iteratedDeriv_of_isOpen isOpen_Ioo j hr |>.symm

/-- Vanishing of the `j`-th derivative (`j ≤ K`) of `leftRadicalHermite K a b aL bL` as
`r → b⁻` when `a < b`. -/
theorem tendsto_iteratedDeriv_leftRadicalHermite_nhdsLT (K j : ℕ) (hj : j ≤ K)
    {a b : ℝ} (hab : a < b) (aL bL : ℕ → ℝ) :
    Tendsto (iteratedDeriv j (leftRadicalHermite K a b aL bL)) (𝓝[<] b) (𝓝 0) := by
  have hright := tendsto_iteratedDeriv_rightRadicalHermite_nhdsGT K j hj (neg_lt_neg hab) aL bL
  have htend : Tendsto (fun r : ℝ ↦ -r) (𝓝[<] b) (𝓝[>] (-b)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hr ↦ neg_lt_neg hr⟩
  have heq : (fun r ↦ (-1 : ℝ) ^ j *
      iteratedDeriv j (rightRadicalHermite K (-b) (-a) aL bL) (-r)) =
      iteratedDeriv j (leftRadicalHermite K a b aL bL) := by
    ext r
    have hL : leftRadicalHermite K a b aL bL =
        fun x ↦ rightRadicalHermite K (-b) (-a) aL bL (-x) := by
      ext x; rw [rightRadicalHermite_eq_leftRadicalHermite_neg, neg_neg, neg_neg, neg_neg]
    rw [hL, iteratedDeriv_comp_neg j (rightRadicalHermite K (-b) (-a) aL bL) r, smul_eq_mul]
  rw [← heq]
  simpa using (hright.comp htend).const_mul ((-1 : ℝ) ^ j)

/-- Vanishing of the `j`-th derivative (`j ≤ K`) of
`r ↦ radicalHermite K a b aL bL aR bR r - halfPowerExpansion K aL bL (leftRadical a r)` as
`r → a⁺` when `a < b`. -/
theorem tendsto_iteratedDeriv_radicalHermite_sub_leftExpansion_nhdsGT (K j : ℕ) (hj : j ≤ K)
    {a b : ℝ} (hab : a < b) (aL bL aR bR : ℕ → ℝ) :
    Tendsto (iteratedDeriv j (fun r ↦ radicalHermite K a b aL bL aR bR r -
      halfPowerExpansion K aL bL (leftRadical a r))) (𝓝[>] a) (𝓝 0) := by
  obtain ⟨c, hc⟩ := exists_coeffs_leftRadicalHermite_sub_halfPowerExpansion K a b aL bL
  set remL : ℝ → ℝ := fun r ↦ ∑ m ∈ Finset.Icc (2 * K + 1) (6 * K + 2), c m * leftRadical a r ^ m
  have hsubIoi : Set.Ioo a b ⊆ Set.Ioi a := Set.Ioo_subset_Ioi_self
  have hsubIio : Set.Ioo a b ⊆ Set.Iio b := Set.Ioo_subset_Iio_self
  have hremL_cd : ContDiffOn ℝ j remL (Set.Ioo a b) :=
    ContDiffOn.sum fun m _ ↦ contDiffOn_const.mul
      (((contDiffOn_leftRadical_Ioi a (n := j)).mono hsubIoi).pow m)
  have hright_cd : ContDiffOn ℝ j (rightRadicalHermite K a b aR bR) (Set.Ioo a b) := by
    unfold rightRadicalHermite
    have hL := (contDiffOn_leftRadical_Ioi a (n := j)).mono hsubIoi
    have hR := (contDiffOn_rightRadical_Iio b (n := j)).mono hsubIio
    exact (contDiffOn_const.add ((hR.pow (2 * K + 1)).mul
      ((contDiff_blendPoly K (b - a)).comp_contDiffOn hL))).mul
      ((contDiff_halfPowerExpansion K aR bR).comp_contDiffOn hR)
  have hadd := (tendsto_iteratedDeriv_leftRadicalRemainder_nhdsGT K (6 * K + 2) j hj c a).add
    (tendsto_iteratedDeriv_rightRadicalHermite_nhdsGT K j hj hab aR bR)
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with r hr
  have heq : Set.EqOn
      (fun x ↦ radicalHermite K a b aL bL aR bR x - halfPowerExpansion K aL bL (leftRadical a x))
      (fun x ↦ remL x + rightRadicalHermite K a b aR bR x) (Set.Ioo a b) := fun x hx ↦ by
    dsimp only; rw [radicalHermite_def, add_sub_right_comm, hc x ⟨hx.1.le, hx.2.le⟩]
  rw [heq.iteratedDeriv_of_isOpen isOpen_Ioo j hr]
  exact (iteratedDeriv_add (hremL_cd.contDiffAt (isOpen_Ioo.mem_nhds hr))
    (hright_cd.contDiffAt (isOpen_Ioo.mem_nhds hr))).symm

/-- Vanishing of the `j`-th derivative (`j ≤ K`) of
`r ↦ radicalHermite K a b aL bL aR bR r - halfPowerExpansion K aR bR (rightRadical b r)` as
`r → b⁻` when `a < b`. -/
theorem tendsto_iteratedDeriv_radicalHermite_sub_rightExpansion_nhdsLT (K j : ℕ) (hj : j ≤ K)
    {a b : ℝ} (hab : a < b) (aL bL aR bR : ℕ → ℝ) :
    Tendsto (iteratedDeriv j (fun r ↦ radicalHermite K a b aL bL aR bR r -
      halfPowerExpansion K aR bR (rightRadical b r))) (𝓝[<] b) (𝓝 0) := by
  have hleft := tendsto_iteratedDeriv_radicalHermite_sub_leftExpansion_nhdsGT K j hj
    (neg_lt_neg hab) aR bR aL bL
  have htend : Tendsto (fun r : ℝ ↦ -r) (𝓝[<] b) (𝓝[>] (-b)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hr ↦ neg_lt_neg hr⟩
  set fNeg : ℝ → ℝ := fun x ↦
    radicalHermite K (-b) (-a) aR bR aL bL x - halfPowerExpansion K aR bR (leftRadical (-b) x)
  have heq : (fun r ↦ (-1 : ℝ) ^ j * iteratedDeriv j fNeg (-r)) =
      iteratedDeriv j (fun x ↦ radicalHermite K a b aL bL aR bR x -
        halfPowerExpansion K aR bR (rightRadical b x)) := by
    ext r
    have hsub : (fun x ↦ radicalHermite K a b aL bL aR bR x -
        halfPowerExpansion K aR bR (rightRadical b x)) = fun x ↦ fNeg (-x) := by
      ext x
      have hL_sym : leftRadicalHermite K a b aL bL x =
          rightRadicalHermite K (-b) (-a) aL bL (-x) := by
        rw [rightRadicalHermite_eq_leftRadicalHermite_neg, neg_neg, neg_neg, neg_neg]
      dsimp [fNeg]
      rw [radicalHermite_def, radicalHermite_def,
        add_comm (leftRadicalHermite K (-b) (-a) aR bR (-x)),
        ← rightRadicalHermite_eq_leftRadicalHermite_neg, hL_sym, rightRadical_eq_leftRadical_neg]
    rw [hsub, iteratedDeriv_comp_neg j fNeg r, smul_eq_mul]
  rw [← heq]
  simpa using (hleft.comp htend).const_mul ((-1 : ℝ) ^ j)

end RadicalHermiteInterpolant

end NumericalAnalysis.RadicalHermite
