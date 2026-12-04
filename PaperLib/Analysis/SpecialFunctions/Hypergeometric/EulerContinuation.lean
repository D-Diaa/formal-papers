module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Euler Integral Analytic Continuation of Gauss's Real Hypergeometric Function

This module develops the classical real analytic continuation of Gauss's ordinary hypergeometric
function `ordinaryHypergeometric` (`₂F₁`) across the half-line `(-∞, 1)` via Euler's Beta integral
(Abramowitz and Stegun 1964, 15.3.1, 15.3.3, 15.3.4; Olver et al., NIST DLMF 15.6.1, 15.8.1):

1. **Definition, sharp integrability, and special values**:
   - `Real.eulerHypergeometric` (`(Γ(c) / (Γ(b) * Γ(c - b))) * ∫ t in (0, 1), t ^ (b - 1) *`
     `(1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)`), together with its set-integral and
     interval-integral unfolding lemmas (`Real.eulerHypergeometric_def`,
     `Real.eulerHypergeometric_eq_intervalIntegral`);
   - integrability (`Real.intervalIntegrable_eulerHypergeometricIntegrand`,
     `Real.integrableOn_eulerHypergeometricIntegrand`) and sharp characterization
     `Real.integrableOn_eulerHypergeometricIntegrand_iff` on `x < 1`;
   - Beta-integral inversion (`Real.integral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow`,
     `Real.intervalIntegral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow`) and closed-form values at
     `x = 0` (`Real.eulerHypergeometric_zero_right`), `a = 0`
     (`Real.eulerHypergeometric_zero_left`), and `x = 1` (`Real.eulerHypergeometric_one`).
2. **Series agreement and Pfaff and Euler transformations**:
   - agreement `Real.eulerHypergeometric_eq_ordinaryHypergeometric` with `ordinaryHypergeometric`
     on the convergence interval `|x| < 1`;
   - Pfaff's integral transformation `Real.eulerHypergeometric_pfaff_transform` across `x < 1` and
     the convergent power-series Pfaff representation `Real.eulerHypergeometric_eq_pfaff` on
     `x < 1 / 2`;
   - Euler's transformation `Real.eulerHypergeometric_euler_transform` across `x < 1` via the
     Möbius involution `u ↦ (1 - u) / (1 - x * u)` on `(0, 1)`, closed-form binomial reduction
     `Real.eulerHypergeometric_self_left` at `a = c`, and upper-parameter symmetry
     `Real.eulerHypergeometric_symm` across `x < 1` when `0 < a < c` and `0 < b < c`.
3. **Joint continuity in parameters and argument**:
   - pointwise continuity `Real.continuousAt_eulerHypergeometric_uncurry`, domain continuity
     `Real.continuousOn_eulerHypergeometric_uncurry` on
     `{(a, b, c, x) | 0 < b ∧ 0 < c - b ∧ x < 1}`, and parameterized composition
     `Real.continuousOn_eulerHypergeometric` via dominated convergence.
4. **Sharpness examples and explicit evaluations**:
   - explicit evaluation `Real.eulerHypergeometric_two_one_two_neg_two` (`1 / 3`) outside the unit
     disk at `x = -2`, non-agreement
     `Real.eulerHypergeometric_two_one_two_neg_two_ne_ordinaryHypergeometric` showing sharpness of
     `|x| < 1`, and boundary non-integrability
     `Real.not_integrableOn_eulerHypergeometricIntegrand_one` at `x = 1` showing sharpness of
     `x < 1`.

## Main declarations

* `Real.eulerHypergeometric`, `Real.eulerHypergeometric_def`,
  `Real.eulerHypergeometric_eq_intervalIntegral`.
* `Real.intervalIntegrable_eulerHypergeometricIntegrand`,
  `Real.integrableOn_eulerHypergeometricIntegrand`,
  `Real.integrableOn_eulerHypergeometricIntegrand_iff`,
  `Real.integral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow`,
  `Real.intervalIntegral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow`,
  `Real.eulerHypergeometric_zero_right`, `Real.eulerHypergeometric_zero_left`,
  `Real.eulerHypergeometric_one`.
* `Real.eulerHypergeometric_eq_ordinaryHypergeometric`,
  `Real.eulerHypergeometric_pfaff_transform`, `Real.eulerHypergeometric_eq_pfaff`,
  `Real.eulerHypergeometric_euler_transform`, `Real.eulerHypergeometric_self_left`,
  `Real.eulerHypergeometric_symm`.
* `Real.continuousAt_eulerHypergeometric_uncurry`,
  `Real.continuousOn_eulerHypergeometric_uncurry`, `Real.continuousOn_eulerHypergeometric`.
* `Real.eulerHypergeometric_two_one_two_neg_two`,
  `Real.eulerHypergeometric_two_one_two_neg_two_ne_ordinaryHypergeometric`,
  `Real.not_integrableOn_eulerHypergeometricIntegrand_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Real

/-! ### 1. Definition, Sharp Integrability, and Special Evaluations -/

/-- Euler's integral continuation of Gauss's hypergeometric function `₂F₁(a, b; c; x)` on `x < 1`
for `0 < b` and `0 < c - b`:
`(Γ(c) / (Γ(b) * Γ(c - b))) * ∫ t in Set.Ioo 0 1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) *`
`(1 - x * t) ^ (-a)`. -/
noncomputable def eulerHypergeometric (a b c x : ℝ) : ℝ :=
  Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) *
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)

/-- Explicit Beta-integral unfolding formula for `Real.eulerHypergeometric` over `(0, 1)`. -/
theorem eulerHypergeometric_def (a b c x : ℝ) :
    eulerHypergeometric a b c x =
      Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) *
        ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a) := by
  rfl

/-- Interval-integral formulation of `Real.eulerHypergeometric` over `0..1`. -/
theorem eulerHypergeometric_eq_intervalIntegral (a b c x : ℝ) :
    eulerHypergeometric a b c x =
      Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) *
        ∫ t in (0 : ℝ)..1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a) := by
  rw [eulerHypergeometric_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

private lemma one_sub_mul_pos_of_lt_one {x t : ℝ} (hx : x < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < 1 - x * t := by
  cases le_or_gt x 0 <;> nlinarith

/-- Interval integrability of the Euler hypergeometric integrand on `0..1` for `0 < b`,
`0 < c - b`, and `x < 1`. -/
theorem intervalIntegrable_eulerHypergeometricIntegrand (a : ℝ) {b c x : ℝ}
    (hb : 0 < b) (hcb : 0 < c - b) (hx : x < 1) :
    IntervalIntegrable
      (fun t : ℝ ↦ t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)) volume 0 1 := by
  have hbeta : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (b - 1) * (1 - t) ^ (c - b - 1)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hb, hcb⟩)
  refine hbeta.mul_continuousOn ?_
  refine (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).rpow_const
    fun t ht ↦ Or.inl ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact (one_sub_mul_pos_of_lt_one hx ht.1 ht.2).ne'

/-- Lebesgue integrability of the Euler hypergeometric integrand on `(0, 1)` for `0 < b`,
`0 < c - b`, and `x < 1`. -/
theorem integrableOn_eulerHypergeometricIntegrand (a : ℝ) {b c x : ℝ}
    (hb : 0 < b) (hcb : 0 < c - b) (hx : x < 1) :
    IntegrableOn
      (fun t : ℝ ↦ t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)) (Set.Ioo 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (intervalIntegrable_eulerHypergeometricIntegrand a hb hcb hx)

/-- **Sharp integrability criterion** for the Euler hypergeometric integrand on `(0, 1)` when
`x < 1`: integrability holds if and only if `0 < b` and `0 < c - b`. -/
theorem integrableOn_eulerHypergeometricIntegrand_iff (a : ℝ) {b c x : ℝ} (hx : x < 1) :
    IntegrableOn
      (fun t : ℝ ↦ t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)) (Set.Ioo 0 1) ↔
      0 < b ∧ 0 < c - b := by
  refine ⟨fun h ↦ ?_, fun ⟨hb, hcb⟩ ↦ integrableOn_eulerHypergeometricIntegrand a hb hcb hx⟩
  have hI : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr h
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - x * t) ^ a) (Set.uIcc 0 1) := by
    refine (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).rpow_const
      fun t ht ↦ Or.inl ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (one_sub_mul_pos_of_lt_one hx ht.1 ht.2).ne'
  have hprod := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (hI.mul_continuousOn hcont)
  refine TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mp
    (hprod.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo)
  have hpos : 0 < 1 - x * t := one_sub_mul_pos_of_lt_one hx ht.1.le ht.2.le
  dsimp only
  rw [mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, mul_one]

/-- Evaluation of the unnormalized Euler Beta-type integral on `(0, 1)` in terms of
`Real.eulerHypergeometric` for `0 < b` and `0 < c - b` (whose integrand is integrable whenever
`x < 1` by `Real.integrableOn_eulerHypergeometricIntegrand`). -/
theorem integral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow (a : ℝ) {b c x : ℝ}
    (hb : 0 < b) (hcb : 0 < c - b) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a) =
      Real.Gamma b * Real.Gamma (c - b) / Real.Gamma c * eulerHypergeometric a b c x := by
  have hc : 0 < c := by linarith
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hGcb : Real.Gamma (c - b) ≠ 0 := (Real.Gamma_pos_of_pos hcb).ne'
  have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  rw [eulerHypergeometric_def, ← mul_assoc]
  have h1 : Real.Gamma b * Real.Gamma (c - b) / Real.Gamma c *
      (Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))) = 1 := by
    field_simp [hGb, hGcb, hGc]
  rw [h1, one_mul]

/-- Interval-integral evaluation over `0..1` of the unnormalized Euler Beta-type integral in terms
of `Real.eulerHypergeometric` for `0 < b` and `0 < c - b`. -/
theorem intervalIntegral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow (a : ℝ) {b c x : ℝ}
    (hb : 0 < b) (hcb : 0 < c - b) :
    ∫ t in (0 : ℝ)..1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a) =
      Real.Gamma b * Real.Gamma (c - b) / Real.Gamma c * eulerHypergeometric a b c x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow a hb hcb]

/-- At `x = 0`, `Real.eulerHypergeometric a b c 0 = 1` whenever `0 < b` and `0 < c - b`. -/
@[simp]
theorem eulerHypergeometric_zero_right (a : ℝ) {b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b) :
    eulerHypergeometric a b c 0 = 1 := by
  have hc : 0 < c := by linarith
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hGcb : Real.Gamma (c - b) ≠ 0 := (Real.Gamma_pos_of_pos hcb).ne'
  have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  rw [eulerHypergeometric_def]
  simp only [zero_mul, sub_zero, one_rpow, mul_one]
  rw [betaIntegral_eq_gamma_div hb hcb, show b + (c - b) = c by ring]
  field_simp [hGb, hGcb, hGc]

/-- At `a = 0`, `Real.eulerHypergeometric 0 b c x = 1` whenever `0 < b` and `0 < c - b`. -/
@[simp]
theorem eulerHypergeometric_zero_left {b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b) (x : ℝ) :
    eulerHypergeometric 0 b c x = 1 := by
  have hc : 0 < c := by linarith
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hGcb : Real.Gamma (c - b) ≠ 0 := (Real.Gamma_pos_of_pos hcb).ne'
  have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  rw [eulerHypergeometric_def]
  simp only [neg_zero, rpow_zero, mul_one]
  rw [betaIntegral_eq_gamma_div hb hcb, show b + (c - b) = c by ring]
  field_simp [hGb, hGcb, hGc]

/-- **Gauss's unit-argument evaluation for `Real.eulerHypergeometric`**: when `0 < b`, `0 < c - b`,
and `0 < c - a - b`,
`eulerHypergeometric a b c 1 = Γ(c) * Γ(c - a - b) / (Γ(c - a) * Γ(c - b))`. -/
theorem eulerHypergeometric_one {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 0 < c - a - b) :
    eulerHypergeometric a b c 1 =
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
  have hca : 0 < c - a := by linarith
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hGcb : Real.Gamma (c - b) ≠ 0 := (Real.Gamma_pos_of_pos hcb).ne'
  have hGca : Real.Gamma (c - a) ≠ 0 := (Real.Gamma_pos_of_pos hca).ne'
  rw [eulerHypergeometric_def]
  have hint : (∫ t in Set.Ioo (0 : ℝ) 1,
        t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - 1 * t) ^ (-a)) =
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (b - 1) * (1 - t) ^ (c - a - b - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    rw [one_mul, mul_assoc, ← Real.rpow_add h1t]
    congr 2; ring
  rw [hint, betaIntegral_eq_gamma_div hb hcab, show b + (c - a - b) = c - a by ring]
  field_simp [hGb, hGcb, hGca]

/-! ### 2. Series Agreement and Pfaff and Euler Transformations -/

/-- **Agreement with Gauss's power series on `(-1, 1)`**: for `0 < b`, `0 < c - b`, and `|x| < 1`,
`Real.eulerHypergeometric a b c x = ordinaryHypergeometric a b c x`. -/
theorem eulerHypergeometric_eq_ordinaryHypergeometric (a : ℝ) {b c x : ℝ}
    (hb : 0 < b) (hcb : 0 < c - b) (hx : |x| < 1) :
    eulerHypergeometric a b c x = ordinaryHypergeometric a b c x := by
  have hbc : b < c := sub_pos.mp hcb
  rw [ordinaryHypergeometric_symm a b c x,
    ordinaryHypergeometric_eq_euler_integral a hb hbc hx,
    eulerHypergeometric_eq_intervalIntegral]

/-- **Pfaff's integral transformation on `(-∞, 1)`**: for `a, b, c : ℝ` and `x < 1` (with both
integrands Lebesgue integrable whenever `0 < b` and `0 < c - b`),
`eulerHypergeometric a b c x = (1 - x) ^ (-a) * eulerHypergeometric a (c - b) c (x / (x - 1))`. -/
theorem eulerHypergeometric_pfaff_transform (a : ℝ) {b c x : ℝ} (hx : x < 1) :
    eulerHypergeometric a b c x =
      (1 - x) ^ (-a) * eulerHypergeometric a (c - b) c (x / (x - 1)) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  have hx1 : x - 1 ≠ 0 := by linarith
  have hy_lt : x / (x - 1) < 1 := by
    have h1y : 1 - x / (x - 1) = 1 / (1 - x) := by
      rw [eq_div_iff h1x.ne', sub_mul, one_mul,
        show x / (x - 1) * (1 - x) = -(x / (x - 1) * (x - 1)) by ring,
        div_mul_cancel₀ x hx1]
      ring
    linarith [div_pos zero_lt_one h1x]
  rw [eulerHypergeometric_eq_intervalIntegral, eulerHypergeometric_def]
  have hrefl := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ ↦ t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)) (1 : ℝ)
  rw [sub_self, sub_zero] at hrefl
  rw [← hrefl, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hcongr : (∫ s in Set.Ioo (0 : ℝ) 1,
        (1 - s) ^ (b - 1) * (1 - (1 - s)) ^ (c - b - 1) * (1 - x * (1 - s)) ^ (-a)) =
      (1 - x) ^ (-a) * ∫ s in Set.Ioo (0 : ℝ) 1,
        s ^ (c - b - 1) * (1 - s) ^ (c - (c - b) - 1) * (1 - x / (x - 1) * s) ^ (-a) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have h1ys : 0 < 1 - x / (x - 1) * s := one_sub_mul_pos_of_lt_one hy_lt hs.1.le hs.2.le
    have hfac : 1 - x * (1 - s) = (1 - x) * (1 - x / (x - 1) * s) := by
      have hmul : (1 - x) * (x / (x - 1)) = -x := by
        rw [show (1 - x) * (x / (x - 1)) = -(x / (x - 1) * (x - 1)) by ring,
          div_mul_cancel₀ x hx1]
      linear_combination s * hmul
    rw [sub_sub_cancel, show c - (c - b) - 1 = b - 1 by ring, hfac,
      Real.mul_rpow h1x.le h1ys.le]
    ring
  rw [hcongr, show c - (c - b) = b by ring]
  ring

/-- **Pfaff analytic continuation representation on `(-∞, 1 / 2)`**: for `0 < b`, `0 < c - b`, and
`x < 1 / 2`, `|x / (x - 1)| < 1` and
`eulerHypergeometric a b c x = (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1))`.
-/
theorem eulerHypergeometric_eq_pfaff (a : ℝ) {b c x : ℝ}
    (hb : 0 < b) (hcb : 0 < c - b) (hx : x < 1 / 2) :
    eulerHypergeometric a b c x =
      (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) := by
  have hx1 : x < 1 := by linarith
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hy : |x / (x - 1)| < 1 := by
    rw [abs_div, abs_of_neg (by linarith : x - 1 < 0), neg_sub, div_lt_one h1x, abs_lt]
    exact ⟨by linarith, by linarith⟩
  rw [eulerHypergeometric_pfaff_transform a hx1,
    eulerHypergeometric_eq_ordinaryHypergeometric a hcb (by ring_nf; exact hb) hy]

/-- **Euler's transformation on `(-∞, 1)`**: for `a, b, c : ℝ` and `x < 1` (with both integrands
Lebesgue integrable whenever `0 < b` and `0 < c - b`),
`eulerHypergeometric a b c x = (1 - x) ^ (c - a - b) * eulerHypergeometric (c - a) (c - b) c x`. -/
theorem eulerHypergeometric_euler_transform (a : ℝ) {b c x : ℝ} (hx : x < 1) :
    eulerHypergeometric a b c x =
      (1 - x) ^ (c - a - b) * eulerHypergeometric (c - a) (c - b) c x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  let ψ : ℝ → ℝ := fun u ↦ (1 - u) / (1 - x * u)
  let ψ' : ℝ → ℝ := fun u ↦ -(1 - x) / (1 - x * u) ^ 2
  have h1ψ_eq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 1 - ψ u = (1 - x) * u / (1 - x * u) := by
    intro u hu
    have hden : 0 < 1 - x * u := one_sub_mul_pos_of_lt_one hx hu.1.le hu.2.le
    dsimp only [ψ]
    rw [eq_div_iff hden.ne', sub_mul, one_mul, div_mul_cancel₀ _ hden.ne']
    ring
  have hxψ_eq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 1 - x * ψ u = (1 - x) / (1 - x * u) := by
    intro u hu
    have hden : 0 < 1 - x * u := one_sub_mul_pos_of_lt_one hx hu.1.le hu.2.le
    dsimp only [ψ]
    rw [eq_div_iff hden.ne', sub_mul, one_mul,
      show x * ((1 - u) / (1 - x * u)) * (1 - x * u) =
        x * ((1 - u) / (1 - x * u) * (1 - x * u)) by ring,
      div_mul_cancel₀ _ hden.ne']
    ring
  have hmaps : Set.MapsTo ψ (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1) := by
    intro u hu
    have hden : 0 < 1 - x * u := one_sub_mul_pos_of_lt_one hx hu.1.le hu.2.le
    refine ⟨div_pos (sub_pos.mpr hu.2) hden, ?_⟩
    rw [div_lt_one hden]
    nlinarith [hu.1]
  have hinv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ψ (ψ u) = u := by
    intro u hu
    have hden : 0 < 1 - x * u := one_sub_mul_pos_of_lt_one hx hu.1.le hu.2.le
    change (1 - ψ u) / (1 - x * ψ u) = u
    rw [h1ψ_eq u hu, hxψ_eq u hu, div_div_div_cancel_right₀ hden.ne',
      mul_div_cancel_left₀ u h1x.ne']
  have hinj : Set.InjOn ψ (Set.Ioo (0 : ℝ) 1) := by
    intro u hu v hv huv
    rw [← hinv u hu, huv, hinv v hv]
  have himg : ψ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    refine Subset.antisymm hmaps.image_subset fun t ht ↦ ⟨ψ t, hmaps ht, hinv t ht⟩
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' u) (Set.Ioo 0 1) u := by
    intro u hu
    have hden : 0 < 1 - x * u := one_sub_mul_pos_of_lt_one hx hu.1.le hu.2.le
    have h1 := (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    have h2 := (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).const_mul x)
    exact ((h1.fun_div h2 hden.ne').congr_deriv (by dsimp only [ψ', id]; ring)).hasDerivWithinAt
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hderiv hinj (fun t : ℝ ↦ t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a))
  rw [himg] at hjac
  rw [eulerHypergeometric_def, eulerHypergeometric_def, hjac]
  have hcongr : (∫ u in Set.Ioo (0 : ℝ) 1,
        |ψ' u| • (ψ u ^ (b - 1) * (1 - ψ u) ^ (c - b - 1) * (1 - x * ψ u) ^ (-a))) =
      (1 - x) ^ (c - a - b) * ∫ u in Set.Ioo (0 : ℝ) 1,
        u ^ (c - b - 1) * (1 - u) ^ (c - (c - b) - 1) * (1 - x * u) ^ (-(c - a)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hden : 0 < 1 - x * u := one_sub_mul_pos_of_lt_one hx hu0.le hu.2.le
    have habs : |ψ' u| = (1 - x) * (1 - x * u) ^ (-2 : ℝ) := by
      have hpos : 0 < (1 - x) / (1 - x * u) ^ 2 := by positivity
      have hsq : ((1 - x * u) ^ 2)⁻¹ = (1 - x * u) ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast (1 - x * u) 2, ← Real.rpow_neg hden.le]; norm_num
      dsimp only [ψ']
      rw [neg_div, abs_neg, abs_of_pos hpos, div_eq_mul_inv, hsq]
    have hx_pow : (1 - x) ^ (c - b - 1) * (1 - x) ^ (-a) * (1 - x) = (1 - x) ^ (c - a - b) := by
      rw [← Real.rpow_add h1x, ← Real.rpow_add_one h1x.ne']
      congr 1; ring
    have hden_pow : ((1 - x * u) ^ (b - 1))⁻¹ * ((1 - x * u) ^ (c - b - 1))⁻¹ *
        ((1 - x * u) ^ (-a))⁻¹ * (1 - x * u) ^ (-2 : ℝ) = (1 - x * u) ^ (-(c - a)) := by
      rw [← Real.rpow_neg hden.le, ← Real.rpow_neg hden.le, ← Real.rpow_neg hden.le,
        ← Real.rpow_add hden, ← Real.rpow_add hden, ← Real.rpow_add hden]
      congr 1; ring
    simp only [smul_eq_mul]
    rw [habs, h1ψ_eq u hu, hxψ_eq u hu]
    dsimp only [ψ]
    rw [Real.div_rpow h1u.le hden.le, Real.div_rpow (mul_pos h1x hu0).le hden.le,
      Real.mul_rpow h1x.le hu0.le, Real.div_rpow h1x.le hden.le,
      show c - (c - b) - 1 = b - 1 by ring]
    simp only [div_eq_mul_inv]
    linear_combination
      u ^ (c - b - 1) * (1 - u) ^ (b - 1) * (1 - x * u) ^ (-(c - a)) * hx_pow +
      (1 - x) ^ (c - b - 1) * (1 - x) ^ (-a) * (1 - x) * u ^ (c - b - 1) *
        (1 - u) ^ (b - 1) * hden_pow
  rw [hcongr, show c - (c - b) = b by ring]
  ring

/-- **Binomial reduction at `a = c`**: for `0 < b`, `0 < c - b`, and `x < 1`,
`Real.eulerHypergeometric c b c x = (1 - x) ^ (-b)`. -/
theorem eulerHypergeometric_self_left {b c x : ℝ} (hb : 0 < b) (hcb : 0 < c - b) (hx : x < 1) :
    eulerHypergeometric c b c x = (1 - x) ^ (-b) := by
  rw [eulerHypergeometric_euler_transform c hx, sub_self, zero_sub,
    eulerHypergeometric_zero_left hcb (by ring_nf; exact hb) x, mul_one]

/-- **Upper-parameter symmetry across `(-∞, 1)`**: when `0 < a`, `0 < c - a`, `0 < b`,
`0 < c - b`, and `x < 1`, `eulerHypergeometric a b c x = eulerHypergeometric b a c x`. -/
theorem eulerHypergeometric_symm {a b c x : ℝ}
    (ha : 0 < a) (hca : 0 < c - a) (hb : 0 < b) (hcb : 0 < c - b) (hx : x < 1) :
    eulerHypergeometric a b c x = eulerHypergeometric b a c x := by
  by_cases habs : |x| < 1
  · rw [eulerHypergeometric_eq_ordinaryHypergeometric a hb hcb habs,
      eulerHypergeometric_eq_ordinaryHypergeometric b ha hca habs,
      ordinaryHypergeometric_symm]
  · have hx_half : x < 1 / 2 := by
      rcases le_or_gt 0 x with hx0 | hx0
      · exfalso; exact habs (by rw [abs_of_nonneg hx0]; exact hx)
      · linarith
    have h1x : 0 < 1 - x := sub_pos.mpr hx
    have hx1 : x - 1 ≠ 0 := by linarith
    set y : ℝ := x / (x - 1)
    have hy : |y| < 1 := by
      rw [abs_div, abs_of_neg (by linarith : x - 1 < 0), neg_sub, div_lt_one h1x, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hc_ne : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by
      have hc : 0 < c := by linarith
      positivity
    have h1y : 1 - y = (1 - x)⁻¹ := by
      dsimp only [y]
      rw [← one_div, eq_div_iff h1x.ne', sub_mul, one_mul,
        show x / (x - 1) * (1 - x) = -(x / (x - 1) * (x - 1)) by ring,
        div_mul_cancel₀ x hx1]
      ring
    have hrpow : (1 - x) ^ (-a) * (1 - y) ^ (c - a - (c - b)) = (1 - x) ^ (-b) := by
      rw [h1y, Real.inv_rpow h1x.le, ← Real.rpow_neg h1x.le, ← Real.rpow_add h1x]
      congr 1; ring
    rw [eulerHypergeometric_eq_pfaff a hb hcb hx_half,
      eulerHypergeometric_eq_pfaff b ha hca hx_half,
      show x / (x - 1) = y from rfl,
      ordinaryHypergeometric_euler_transform a (c - b) hc_ne hy,
      show c - (c - b) = b by ring, ordinaryHypergeometric_symm (c - a) b c y,
      ← mul_assoc, hrpow]

/-! ### 3. Joint Continuity in Parameters and Argument -/

private lemma rpow_le_max_of_mem_Icc {u r m U A : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hU1 : 1 ≤ U) (hmu : m ≤ u) (huU : u ≤ U)
    (hr : -A ≤ r ∧ r ≤ A) :
    u ^ r ≤ max (U ^ A) (m ^ (-A)) := by
  have hu0 : 0 < u := hm0.trans_le hmu
  rcases le_or_gt 0 r with hr0 | hr0
  · refine le_trans ?_ (le_max_left _ _)
    exact (Real.rpow_le_rpow hu0.le huU hr0).trans
      (Real.rpow_le_rpow_of_exponent_le hU1 hr.2)
  · refine le_trans ?_ (le_max_right _ _)
    have h1 : u ^ r ≤ m ^ r := by
      rw [← neg_neg r, Real.rpow_neg hu0.le, Real.rpow_neg hm0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hm0 _)
        (Real.rpow_le_rpow hm0.le hmu (by linarith))
    exact h1.trans (Real.rpow_le_rpow_of_exponent_ge hm0 hm1 hr.1)

/-- **Joint pointwise continuity of `Real.eulerHypergeometric`** at any `(a, b, c, x)` with
`0 < b`, `0 < c - b`, and `x < 1`. -/
theorem continuousAt_eulerHypergeometric_uncurry {p : ℝ × ℝ × ℝ × ℝ}
    (hb : 0 < p.2.1) (hcb : 0 < p.2.2.1 - p.2.1) (hx : p.2.2.2 < 1) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ eulerHypergeometric q.1 q.2.1 q.2.2.1 q.2.2.2) p := by
  rcases p with ⟨a₀, b₀, c₀, x₀⟩
  dsimp only at hb hcb hx
  have hc₀ : 0 < c₀ := by linarith
  have hGc_cont : ContinuousAt
      (fun q : ℝ × ℝ × ℝ × ℝ ↦ Real.Gamma q.2.2.1) (a₀, b₀, c₀, x₀) :=
    (Real.differentiableAt_Gamma fun m _ ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt
  have hGb_cont : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ Real.Gamma q.2.1) (a₀, b₀, c₀, x₀) :=
    (Real.differentiableAt_Gamma fun m _ ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
      (continuous_fst.comp continuous_snd).continuousAt
  have hGcb_cont : ContinuousAt
      (fun q : ℝ × ℝ × ℝ × ℝ ↦ Real.Gamma (q.2.2.1 - q.2.1)) (a₀, b₀, c₀, x₀) :=
    (Real.differentiableAt_Gamma fun m _ ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_fst.comp continuous_snd)).continuousAt
  have hpref : ContinuousAt
      (fun q : ℝ × ℝ × ℝ × ℝ ↦
        Real.Gamma q.2.2.1 / (Real.Gamma q.2.1 * Real.Gamma (q.2.2.1 - q.2.1)))
      (a₀, b₀, c₀, x₀) :=
    hGc_cont.div (hGb_cont.mul hGcb_cont)
      (mul_ne_zero (Real.Gamma_pos_of_pos hb).ne' (Real.Gamma_pos_of_pos hcb).ne')
  let aMax : ℝ := |a₀| + 1
  let b₁ : ℝ := b₀ / 2
  let d₁ : ℝ := (c₀ - b₀) / 2
  let xMax : ℝ := |x₀| + 1
  let x₁ : ℝ := (x₀ + 1) / 2
  have hb₁ : 0 < b₁ := by positivity
  have hd₁ : 0 < d₁ := by positivity
  have hx₁ : x₁ < 1 := by dsimp only [x₁]; linarith
  let m : ℝ := min 1 (1 - x₁)
  have hm0 : 0 < m := lt_min zero_lt_one (sub_pos.mpr hx₁)
  have hm1 : m ≤ 1 := min_le_left _ _
  let M : ℝ := max ((1 + xMax) ^ aMax) (m ^ (-aMax))
  let F : ℝ × ℝ × ℝ × ℝ → ℝ → ℝ := fun q t ↦
    t ^ (q.2.1 - 1) * (1 - t) ^ (q.2.2.1 - q.2.1 - 1) * (1 - q.2.2.2 * t) ^ (-q.1)
  let V : Set (ℝ × ℝ × ℝ × ℝ) :=
    {q | |q.1| < aMax ∧ b₁ < q.2.1 ∧ d₁ < q.2.2.1 - q.2.1 ∧ -xMax < q.2.2.2 ∧ q.2.2.2 < x₁}
  have hV_open : IsOpen V := by
    simp only [V, Set.ofPred_and]
    refine (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter ?_
    refine (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter ?_
    refine (isOpen_lt continuous_const
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_fst.comp continuous_snd))).inter ?_
    exact (isOpen_lt continuous_const
      (continuous_snd.comp (continuous_snd.comp continuous_snd))).inter
      (isOpen_lt (continuous_snd.comp (continuous_snd.comp continuous_snd)) continuous_const)
  have hpV : (a₀, b₀, c₀, x₀) ∈ V := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [aMax]; linarith
    · dsimp only [b₁]; linarith
    · dsimp only [d₁]; linarith
    · dsimp only [xMax]; linarith [neg_abs_le x₀]
    · dsimp only [x₁]; linarith
  have hV_nhds : V ∈ 𝓝 (a₀, b₀, c₀, x₀) := hV_open.mem_nhds hpV
  have hint_cont : ContinuousAt
      (fun q : ℝ × ℝ × ℝ × ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, F q t) (a₀, b₀, c₀, x₀) := by
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun t : ℝ ↦ M * (t ^ (b₁ - 1) * (1 - t) ^ (d₁ - 1))) ?_ ?_ ?_ ?_
    · filter_upwards [hV_nhds] with q hq
      exact (integrableOn_eulerHypergeometricIntegrand q.1 (hb₁.trans hq.2.1)
        (hd₁.trans hq.2.2.1) (hq.2.2.2.2.trans hx₁)).aestronglyMeasurable
    · filter_upwards [hV_nhds] with q hq
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
      have ht0 : 0 < t := ht.1
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hxt : 0 < 1 - q.2.2.2 * t :=
        one_sub_mul_pos_of_lt_one (hq.2.2.2.2.trans hx₁) ht0.le ht.2.le
      have hF_nn : 0 ≤ F q t := by
        dsimp only [F]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hF_nn]
      have htb : t ^ (q.2.1 - 1) ≤ t ^ (b₁ - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 ht.2.le (by linarith [hq.2.1])
      have htd : (1 - t) ^ (q.2.2.1 - q.2.1 - 1) ≤ (1 - t) ^ (d₁ - 1) :=
        Real.rpow_le_rpow_of_exponent_ge h1t (by linarith) (by linarith [hq.2.2.1])
      have hm_le : m ≤ 1 - q.2.2.2 * t := by
        have hm1x : m ≤ 1 - x₁ := min_le_right _ _
        nlinarith [hq.2.2.2.2]
      have hle_U : 1 - q.2.2.2 * t ≤ 1 + xMax := by
        have hX0 : 0 ≤ xMax := by dsimp only [xMax]; positivity
        nlinarith [hq.2.2.2.1]
      have hA_bounds : -aMax ≤ -q.1 ∧ -q.1 ≤ aMax := by
        have := abs_lt.mp hq.1
        exact ⟨by linarith, by linarith⟩
      have hpow_M : (1 - q.2.2.2 * t) ^ (-q.1) ≤ M :=
        rpow_le_max_of_mem_Icc hm0 hm1 (by dsimp only [xMax]; linarith [abs_nonneg x₀])
          hm_le hle_U hA_bounds
      calc
        F q t = (t ^ (q.2.1 - 1) * (1 - t) ^ (q.2.2.1 - q.2.1 - 1)) *
            (1 - q.2.2.2 * t) ^ (-q.1) := rfl
        _ ≤ (t ^ (b₁ - 1) * (1 - t) ^ (d₁ - 1)) * M := by
          gcongr
        _ = M * (t ^ (b₁ - 1) * (1 - t) ^ (d₁ - 1)) := mul_comm _ _
    · exact (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hb₁, hd₁⟩).const_mul M
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
      have ht0 : t ≠ 0 := ht.1.ne'
      have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
      have hxt0 : 1 - x₀ * t ≠ 0 := (one_sub_mul_pos_of_lt_one hx ht.1.le ht.2.le).ne'
      have c1 : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ t ^ (q.2.1 - 1)) (a₀, b₀, c₀, x₀) :=
        continuousAt_const.rpow
          ((continuous_fst.comp continuous_snd).sub continuous_const).continuousAt (Or.inl ht0)
      have c2 : ContinuousAt
          (fun q : ℝ × ℝ × ℝ × ℝ ↦ (1 - t) ^ (q.2.2.1 - q.2.1 - 1)) (a₀, b₀, c₀, x₀) :=
        continuousAt_const.rpow
          (((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
            (continuous_fst.comp continuous_snd)).sub continuous_const).continuousAt (Or.inl h1t)
      have c3 : ContinuousAt
          (fun q : ℝ × ℝ × ℝ × ℝ ↦ (1 - q.2.2.2 * t) ^ (-q.1)) (a₀, b₀, c₀, x₀) :=
        (continuous_const.sub
          ((continuous_snd.comp (continuous_snd.comp continuous_snd)).mul
            continuous_const)).continuousAt.rpow
          continuous_fst.neg.continuousAt (Or.inl hxt0)
      exact (c1.mul c2).mul c3
  have heq : (fun q : ℝ × ℝ × ℝ × ℝ ↦ eulerHypergeometric q.1 q.2.1 q.2.2.1 q.2.2.2) =
      fun q ↦ Real.Gamma q.2.2.1 / (Real.Gamma q.2.1 * Real.Gamma (q.2.2.1 - q.2.1)) *
        ∫ t in Set.Ioo (0 : ℝ) 1, F q t := by
    ext q
    exact eulerHypergeometric_def q.1 q.2.1 q.2.2.1 q.2.2.2
  rw [heq]
  exact hpref.fun_mul hint_cont

/-- **Joint continuity of `Real.eulerHypergeometric`** on the open domain
`{(a, b, c, x) | 0 < b ∧ 0 < c - b ∧ x < 1}`. -/
theorem continuousOn_eulerHypergeometric_uncurry :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ eulerHypergeometric p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p : ℝ × ℝ × ℝ × ℝ | 0 < p.2.1 ∧ 0 < p.2.2.1 - p.2.1 ∧ p.2.2.2 < 1} :=
  fun _ hp ↦ (continuousAt_eulerHypergeometric_uncurry hp.1 hp.2.1 hp.2.2).continuousWithinAt

/-- **Parameterized continuity of `Real.eulerHypergeometric`** on any subset `s` of a topological
space `X` along parameter maps satisfying `0 < b u`, `0 < c u - b u`, and `x u < 1` on `s`. -/
theorem continuousOn_eulerHypergeometric {X : Type*} [TopologicalSpace X]
    {a b c x : X → ℝ} {s : Set X}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s)
    (hc : ContinuousOn c s) (hx : ContinuousOn x s)
    (hb_pos : ∀ u ∈ s, 0 < b u) (hcb_pos : ∀ u ∈ s, 0 < c u - b u)
    (hx_lt : ∀ u ∈ s, x u < 1) :
    ContinuousOn (fun u ↦ eulerHypergeometric (a u) (b u) (c u) (x u)) s :=
  continuousOn_eulerHypergeometric_uncurry.comp
    (ha.prodMk (hb.prodMk (hc.prodMk hx)))
    fun u hu ↦ ⟨hb_pos u hu, hcb_pos u hu, hx_lt u hu⟩

/-! ### 4. Explicit Continuation Outside the Unit Disk and Sharpness Examples -/

/-- Explicit evaluation outside the convergence disk (`|-2| = 2 > 1`):
`Real.eulerHypergeometric 2 1 2 (-2) = 1 / 3`. -/
theorem eulerHypergeometric_two_one_two_neg_two :
    eulerHypergeometric 2 1 2 (-2) = 1 / 3 := by
  rw [eulerHypergeometric_self_left zero_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma ascPochhammer_eval_two_ne_zero (n : ℕ) : (ascPochhammer ℝ n).eval (2 : ℝ) ≠ 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih (by positivity)

/-- **Sharpness of `|x| < 1` in `Real.eulerHypergeometric_eq_ordinaryHypergeometric`**:
at `(a, b, c, x) = (2, 1, 2, -2)` (outside the open unit disk), Euler's integral continuation
equals `1 / 3`, whereas `ordinaryHypergeometric 2 1 2 (-2)` diverges and takes default value `0`. -/
theorem eulerHypergeometric_two_one_two_neg_two_ne_ordinaryHypergeometric :
    eulerHypergeometric 2 1 2 (-2) ≠ ordinaryHypergeometric (2 : ℝ) 1 2 (-2) := by
  have hord : ordinaryHypergeometric (2 : ℝ) 1 2 (-2 : ℝ) = 0 := by
    rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
    have hterm : (fun n : ℕ ↦
          ((n !⁻¹ : ℝ) * (ascPochhammer ℝ n).eval 2 * (ascPochhammer ℝ n).eval 1 *
            ((ascPochhammer ℝ n).eval 2)⁻¹) • (-2 : ℝ) ^ n) =
        fun n : ℕ ↦ (-2 : ℝ) ^ n := by
      ext n
      have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hp2 : (ascPochhammer ℝ n).eval (2 : ℝ) ≠ 0 := ascPochhammer_eval_two_ne_zero n
      rw [smul_eq_mul, ascPochhammer_eval_one]
      field_simp [hfac, hp2]
    rw [hterm]
    refine tsum_eq_zero_of_not_summable fun hs ↦ ?_
    have hlim : Tendsto (fun n : ℕ ↦ ‖(-2 : ℝ) ^ n‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hs.tendsto_atTop_zero
    have hge : ∀ n : ℕ, (1 : ℝ) ≤ ‖(-2 : ℝ) ^ n‖ := fun n ↦ by
      rw [norm_pow, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num]
      exact one_le_pow₀ (by norm_num)
    linarith [ge_of_tendsto' hlim hge]
  rw [eulerHypergeometric_two_one_two_neg_two, hord]
  norm_num

/-- **Sharpness of `x < 1` in `Real.integrableOn_eulerHypergeometricIntegrand`**: at
`(a, b, c, x) = (1, 1, 2, 1)` (where `0 < b` and `0 < c - b`, on the boundary `x = 1`), the
Euler integrand `t ↦ (1 - t) ^ (-1)` is not integrable on `(0, 1)`. -/
theorem not_integrableOn_eulerHypergeometricIntegrand_one :
    ¬ IntegrableOn
      (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((2 : ℝ) - 1 - 1) * (1 - 1 * t) ^ (-(1 : ℝ)))
      (Set.Ioo 0 1) := by
  intro h
  have hbeta : IntegrableOn (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((0 : ℝ) - 1))
      (Set.Ioo 0 1) := by
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    norm_num
  have hpos := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mp hbeta).2
  linarith

end Real

end
