/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Elementary Real, Power-Sum, and Cauchy–Schwarz Inequalities

This module collects ready-to-use plain-`ℝ` analytic inequalities tailored for PDE, probability,
optimization, and harmonic analysis proofs without requiring callers to route through `ℝ≥0` or
`ℝ≥0∞` coercions. All theorems are proved unconditionally under standard Lean axioms.

## Main results

### 1. ε-Young and Peter–Paul Absorption
* `PaperLib.Analysis.MeanInequalities.eps_young_sq`,
  `PaperLib.Analysis.MeanInequalities.abs_mul_le_eps_young_sq`,
  `PaperLib.Analysis.MeanInequalities.abs_mul_le_half_eps_young_sq`,
  `PaperLib.Analysis.MeanInequalities.two_mul_le_eps_young_sq`: quadratic ε-Young inequalities.
* `PaperLib.Analysis.MeanInequalities.eps_young_rpow`,
  `PaperLib.Analysis.MeanInequalities.eps_young_rpow_of_inv_add_inv`,
  `PaperLib.Analysis.MeanInequalities.abs_mul_le_eps_young_rpow`: general `L^p` ε-Young bounds for
  Hölder conjugate exponents.
* `PaperLib.Analysis.MeanInequalities.absorb_linear_of_sq`,
  `PaperLib.Analysis.MeanInequalities.add_sq_le_eps`,
  `PaperLib.Analysis.MeanInequalities.sub_sq_ge_eps`,
  `PaperLib.Analysis.MeanInequalities.absorb_rpow`: Peter–Paul absorption and ε-perturbation
  inequalities.

### 2. Two-Sided `(a + b)^p` and Finite Power-Sum Inequalities
* `PaperLib.Analysis.MeanInequalities.add_rpow_le_two_rpow_mul_of_one_le`,
  `PaperLib.Analysis.MeanInequalities.add_rpow_le_two_rpow_mul`,
  `PaperLib.Analysis.MeanInequalities.two_rpow_mul_le_add_rpow_of_le_one`,
  `PaperLib.Analysis.MeanInequalities.min_rpow_mul_le_add_rpow`,
  `PaperLib.Analysis.MeanInequalities.abs_add_rpow_le_two_rpow_mul`: sharp two-sided power-sum
  comparisons for `(a + b) ^ p`.
* `PaperLib.Analysis.MeanInequalities.abs_sum_rpow_le_card_mul_sum_rpow`,
  `PaperLib.Analysis.MeanInequalities.sum_rpow_le_sum_rpow_of_le_one`,
  `PaperLib.Analysis.MeanInequalities.sum_rpow_le_sum_rpow_of_nonempty`,
  `PaperLib.Analysis.MeanInequalities.sum_rpow_le_rpow_sum_of_one_le`: signed and sub/superadditive
  finite power-sum inequalities.

### 3. Weighted Finite and Integral Cauchy–Schwarz Inequalities
* `PaperLib.Analysis.MeanInequalities.weighted_cauchy_schwarz_sq`,
  `PaperLib.Analysis.MeanInequalities.weighted_cauchy_schwarz`: weighted finite Cauchy–Schwarz
  inequalities.
* `PaperLib.Analysis.MeanInequalities.integrable_mul_of_integrable_sq`,
  `PaperLib.Analysis.MeanInequalities.sq_integral_mul_le_integral_sq_mul`,
  `PaperLib.Analysis.MeanInequalities.integral_mul_le_sqrt_integral_sq`,
  `PaperLib.Analysis.MeanInequalities.integral_abs_mul_le_sqrt_integral_sq`: plain-`ℝ` Bochner
  integral Cauchy–Schwarz inequalities.
* `PaperLib.Analysis.MeanInequalities.sq_setIntegral_mul_le`,
  `PaperLib.Analysis.MeanInequalities.sq_setIntegral_le_meas_mul_integral_sq`,
  `PaperLib.Analysis.MeanInequalities.sq_intervalIntegral_mul_le`,
  `PaperLib.Analysis.MeanInequalities.intervalIntegral_mul_le_sqrt_integral_sq`,
  `PaperLib.Analysis.MeanInequalities.sq_intervalIntegral_le_sub_mul_integral_sq`: set-integral and
  interval-integral Cauchy–Schwarz inequalities.

### 4. Sharp `log(1 + x)` and `1 - exp(-x)` Bounds
* `PaperLib.Analysis.MeanInequalities.div_one_add_le_log_one_add`,
  `PaperLib.Analysis.MeanInequalities.log_one_add_le`,
  `PaperLib.Analysis.MeanInequalities.log_one_add_sandwich`,
  `PaperLib.Analysis.MeanInequalities.sub_sq_div_two_le_log_one_add`,
  `PaperLib.Analysis.MeanInequalities.log_one_add_le_sub_sq_div_two_add_cube`,
  `PaperLib.Analysis.MeanInequalities.log_one_sub_le_neg`: rational and Taylor bounds for
  `Real.log (1 + x)` and `Real.log (1 - x)`.
* `PaperLib.Analysis.MeanInequalities.one_sub_exp_neg_le`,
  `PaperLib.Analysis.MeanInequalities.sub_sq_div_two_le_one_sub_exp_neg`,
  `PaperLib.Analysis.MeanInequalities.div_one_add_le_one_sub_exp_neg`,
  `PaperLib.Analysis.MeanInequalities.one_sub_exp_neg_sandwich`: rational and Taylor bounds for
  `1 - Real.exp (-x)`.
* `PaperLib.Analysis.MeanInequalities.exists_pos_rpow_lt`,
  `PaperLib.Analysis.MeanInequalities.abs_log_div_le_of_sq_bounds`,
  `PaperLib.Analysis.MeanInequalities.abs_log_sub_le_of_one_le`: small-argument power bound and
  logarithmic ratio/Lipschitz perturbation bounds.

## References

* D. S. Mitrinović, *Analytic Inequalities* (1970), Grundlehren der mathematischen
  Wissenschaften 165, Springer, doi:10.1007/978-3-642-99970-3.
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, Chapters 3–4, ISBN 978-0-521-83378-3.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), 3rd ed., McGraw-Hill Book Company,
  Chapter 3, ISBN 0-07-100276-6.

## Tags

Young inequality, Peter-Paul inequality, Cauchy-Schwarz, power mean, logarithm, exponential
-/

public section

open MeasureTheory Finset

namespace PaperLib.Analysis.MeanInequalities

/-! ### 1. ε-Young and Peter–Paul Absorption -/

/-- Quadratic ε-Young (Peter–Paul) inequality: for any `ε > 0`,
`a * b ≤ ε * a ^ 2 + b ^ 2 / (4 * ε)`. -/
theorem eps_young_sq {a b ε : ℝ} (hε : 0 < ε) :
    a * b ≤ ε * a ^ 2 + b ^ 2 / (4 * ε) := by
  have hsq : 0 ≤ (2 * ε * a - b) ^ 2 := sq_nonneg _
  have h4ε : 0 < 4 * ε := by positivity
  have hdiv : 0 ≤ (2 * ε * a - b) ^ 2 / (4 * ε) := div_nonneg hsq h4ε.le
  have hrew : (2 * ε * a - b) ^ 2 / (4 * ε) = ε * a ^ 2 + b ^ 2 / (4 * ε) - a * b := by
    field_simp [hε.ne']
    ring
  linarith

/-- Absolute-value quadratic ε-Young inequality: for any `ε > 0`,
`|a * b| ≤ ε * a ^ 2 + b ^ 2 / (4 * ε)`. -/
theorem abs_mul_le_eps_young_sq {a b ε : ℝ} (hε : 0 < ε) :
    |a * b| ≤ ε * a ^ 2 + b ^ 2 / (4 * ε) := by
  rw [abs_mul]
  simpa only [sq_abs] using eps_young_sq (a := |a|) (b := |b|) hε

/-- Half-weighted absolute-value quadratic ε-Young inequality: for any `ε > 0`,
`|a * b| ≤ (ε / 2) * a ^ 2 + b ^ 2 / (2 * ε)`. -/
theorem abs_mul_le_half_eps_young_sq {a b ε : ℝ} (hε : 0 < ε) :
    |a * b| ≤ (ε / 2) * a ^ 2 + b ^ 2 / (2 * ε) := by
  have h := abs_mul_le_eps_young_sq (a := a) (b := b) (half_pos hε)
  have hmul : 4 * (ε / 2) = 2 * ε := by ring
  simpa only [hmul] using h

/-- Scaled quadratic ε-Young inequality: for any `ε > 0`,
`2 * a * b ≤ ε * a ^ 2 + b ^ 2 / ε`. -/
theorem two_mul_le_eps_young_sq {a b ε : ℝ} (hε : 0 < ε) :
    2 * a * b ≤ ε * a ^ 2 + b ^ 2 / ε := by
  have hsq : 0 ≤ (ε * a - b) ^ 2 := sq_nonneg _
  have hdiv : 0 ≤ (ε * a - b) ^ 2 / ε := div_nonneg hsq hε.le
  have hrew : (ε * a - b) ^ 2 / ε = ε * a ^ 2 + b ^ 2 / ε - 2 * a * b := by
    field_simp [hε.ne']
    ring
  linarith

/-- General `L^p` ε-Young inequality for Hölder conjugate exponents `p, q` and `ε > 0`:
`a * b ≤ ε * a ^ p + (p * ε) ^ (-(q / p)) / q * b ^ q`. -/
theorem eps_young_rpow {a b p q ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpq : p.HolderConjugate q) (hε : 0 < ε) :
    a * b ≤ ε * a ^ p + (p * ε) ^ (-(q / p)) / q * b ^ q := by
  have hp : 0 < p := hpq.pos
  have hpe : 0 < p * ε := mul_pos hp hε
  set c : ℝ := (p * ε) ^ (1 / p)
  have hc : 0 < c := Real.rpow_pos_of_pos hpe (1 / p)
  have hmul : a * b = (c * a) * (b / c) := by
    field_simp [hc.ne']
  rw [hmul]
  have hy := Real.young_inequality_of_nonneg (mul_nonneg hc.le ha)
    (div_nonneg hb hc.le) hpq
  have hcp : c ^ p = p * ε := by
    dsimp [c]
    rw [← Real.rpow_mul hpe.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hterm1 : (c * a) ^ p / p = ε * a ^ p := by
    rw [Real.mul_rpow hc.le ha, hcp]
    field_simp [hp.ne']
  have hcq_inv : (c ^ q)⁻¹ = (p * ε) ^ (-(q / p)) := by
    rw [← Real.rpow_neg hc.le]
    dsimp [c]
    rw [← Real.rpow_mul hpe.le]
    congr 1
    ring
  have hterm2 : (b / c) ^ q / q = (p * ε) ^ (-(q / p)) / q * b ^ q := by
    rw [Real.div_rpow hb hc.le, div_eq_mul_inv (b ^ q), hcq_inv]
    ring
  linarith

/-- General `L^p` ε-Young inequality taking explicit hypotheses `1 < p`, `1 < q`, and
`1 / p + 1 / q = 1`. -/
theorem eps_young_rpow_of_inv_add_inv {a b p q ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) (hε : 0 < ε) :
    a * b ≤ ε * a ^ p + (p * ε) ^ (-(q / p)) / q * b ^ q := by
  have hconj : p.HolderConjugate q :=
    { inv_add_inv_eq_inv := by simpa only [one_div, inv_one] using hpq
      left_pos := zero_lt_one.trans hp
      right_pos := zero_lt_one.trans hq }
  exact eps_young_rpow ha hb hconj hε

/-- Absolute-value `L^p` ε-Young inequality for Hölder conjugate exponents `p, q` and `ε > 0`. -/
theorem abs_mul_le_eps_young_rpow {a b p q ε : ℝ}
    (hpq : p.HolderConjugate q) (hε : 0 < ε) :
    |a * b| ≤ ε * |a| ^ p + (p * ε) ^ (-(q / p)) / q * |b| ^ q := by
  rw [abs_mul]
  exact eps_young_rpow (abs_nonneg a) (abs_nonneg b) hpq hε

/-- Peter–Paul absorption of a linear term into a quadratic coercive term:
if `c > 0` and `c * x ^ 2 ≤ A * x + B`, then `(c / 2) * x ^ 2 ≤ A ^ 2 / (2 * c) + B`. -/
theorem absorb_linear_of_sq {x A B c : ℝ} (hc : 0 < c)
    (h : c * x ^ 2 ≤ A * x + B) :
    (c / 2) * x ^ 2 ≤ A ^ 2 / (2 * c) + B := by
  have hy := eps_young_sq (a := x) (b := A) (half_pos hc)
  have hmul : 4 * (c / 2) = 2 * c := by ring
  rw [hmul] at hy
  linarith

/-- ε-perturbation upper bound for the square of a sum: for any `ε > 0`,
`(x + y) ^ 2 ≤ (1 + ε) * x ^ 2 + (1 + ε⁻¹) * y ^ 2`. -/
theorem add_sq_le_eps {x y ε : ℝ} (hε : 0 < ε) :
    (x + y) ^ 2 ≤ (1 + ε) * x ^ 2 + (1 + ε⁻¹) * y ^ 2 := by
  have h2 := two_mul_le_eps_young_sq (a := x) (b := y) hε
  have hdiv : y ^ 2 / ε = ε⁻¹ * y ^ 2 := by rw [div_eq_mul_inv, mul_comm]
  linarith

/-- ε-perturbation lower bound for the square of a sum: for any `ε > 0`,
`(1 - ε) * x ^ 2 - (ε⁻¹ - 1) * y ^ 2 ≤ (x + y) ^ 2`. -/
theorem sub_sq_ge_eps {x y ε : ℝ} (hε : 0 < ε) :
    (1 - ε) * x ^ 2 - (ε⁻¹ - 1) * y ^ 2 ≤ (x + y) ^ 2 := by
  have h2 := two_mul_le_eps_young_sq (a := -x) (b := y) hε
  have hdiv : y ^ 2 / ε = ε⁻¹ * y ^ 2 := by rw [div_eq_mul_inv, mul_comm]
  nlinarith

/-- Peter–Paul absorption of a linear term into a `p`-homogeneous coercive term:
if `x ≥ 0`, `A ≥ 0`, `c > 0`, `p.HolderConjugate q`, and `c * x ^ p ≤ A * x + B`, then
`(c / 2) * x ^ p ≤ (p * (c / 2)) ^ (-(q / p)) / q * A ^ q + B`. -/
theorem absorb_rpow {x A B c p q : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hc : 0 < c)
    (hpq : p.HolderConjugate q) (h : c * x ^ p ≤ A * x + B) :
    (c / 2) * x ^ p ≤ (p * (c / 2)) ^ (-(q / p)) / q * A ^ q + B := by
  have hy := eps_young_rpow hx hA hpq (half_pos hc)
  linarith

/-! ### 2. Two-Sided `(a + b)^p` and Finite Power-Sum Inequalities -/

/-- Upper power-sum bound for `p ≥ 1`: for `a, b ≥ 0` and `1 ≤ p`,
`(a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p)`. -/
theorem add_rpow_le_two_rpow_mul_of_one_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hp

/-- Unified upper power-sum bound for all `p ≥ 0`: for `a, b ≥ 0` and `0 ≤ p`,
`(a + b) ^ p ≤ max 1 (2 ^ (p - 1)) * (a ^ p + b ^ p)`. -/
theorem add_rpow_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ max 1 ((2 : ℝ) ^ (p - 1)) * (a ^ p + b ^ p) := by
  rcases le_total p 1 with hp1 | hp1
  · have h2le : (2 : ℝ) ^ (p - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (sub_nonpos.mpr hp1)
    rw [max_eq_left h2le, one_mul]
    exact Real.rpow_add_le_add_rpow ha hb hp hp1
  · have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (p - 1) :=
      Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hp1)
    rw [max_eq_right h1le]
    exact add_rpow_le_two_rpow_mul_of_one_le ha hb hp1

/-- Lower power-sum bound for `0 ≤ p ≤ 1`: for `a, b ≥ 0` and `0 ≤ p ≤ 1`,
`2 ^ (p - 1) * (a ^ p + b ^ p) ≤ (a + b) ^ p`. -/
theorem two_rpow_mul_le_add_rpow_of_le_one {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) ≤ (a + b) ^ p := by
  have hconc := (Real.concaveOn_rpow hp0 hp1).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hhalf : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = (a + b) / 2 := by
    simp only [smul_eq_mul]
    ring
  rw [hhalf] at hconc
  simp only [smul_eq_mul] at hconc
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hmul := mul_le_mul_of_nonneg_left hconc h2p.le
  have hrhs : (2 : ℝ) ^ p * ((a + b) / 2) ^ p = (a + b) ^ p := by
    rw [Real.div_rpow (add_nonneg ha hb) (by norm_num)]
    field_simp [h2p.ne']
  have hlhs : (2 : ℝ) ^ p * (1 / 2 * a ^ p + 1 / 2 * b ^ p) =
      (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
    have h2sub : (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p / 2 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [h2sub]
    ring
  linarith

/-- Unified lower power-sum bound for all `p ≥ 0`: for `a, b ≥ 0` and `0 ≤ p`,
`min 1 (2 ^ (p - 1)) * (a ^ p + b ^ p) ≤ (a + b) ^ p`. -/
theorem min_rpow_mul_le_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    min 1 ((2 : ℝ) ^ (p - 1)) * (a ^ p + b ^ p) ≤ (a + b) ^ p := by
  rcases le_total p 1 with hp1 | hp1
  · have h2le : (2 : ℝ) ^ (p - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (sub_nonpos.mpr hp1)
    rw [min_eq_right h2le]
    exact two_rpow_mul_le_add_rpow_of_le_one ha hb hp hp1
  · have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (p - 1) :=
      Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hp1)
    rw [min_eq_left h1le, one_mul]
    exact Real.add_rpow_le_rpow_add ha hb hp1

/-- Unified upper power-sum bound for signed reals: for any `a, b : ℝ` and `0 ≤ p`,
`|a + b| ^ p ≤ max 1 (2 ^ (p - 1)) * (|a| ^ p + |b| ^ p)`. -/
theorem abs_add_rpow_le_two_rpow_mul {a b p : ℝ} (hp : 0 ≤ p) :
    |a + b| ^ p ≤ max 1 ((2 : ℝ) ^ (p - 1)) * (|a| ^ p + |b| ^ p) := by
  calc
    |a + b| ^ p ≤ (|a| + |b|) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) hp
    _ ≤ max 1 ((2 : ℝ) ^ (p - 1)) * (|a| ^ p + |b| ^ p) :=
      add_rpow_le_two_rpow_mul (abs_nonneg a) (abs_nonneg b) hp

/-- Signed finite-sum convexity inequality for `p ≥ 1`:
`|∑ i ∈ s, f i| ^ p ≤ s.card ^ (p - 1) * ∑ i ∈ s, |f i| ^ p`. -/
theorem abs_sum_rpow_le_card_mul_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) {p : ℝ}
    (hp : 1 ≤ p) :
    |∑ i ∈ s, f i| ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, |f i| ^ p := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  calc
    |∑ i ∈ s, f i| ^ p ≤ (∑ i ∈ s, |f i|) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs f s) hp0
    _ ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, |f i| ^ p :=
      Real.rpow_sum_le_const_mul_sum_rpow s f hp

/-- Subadditivity of finite sums for `0 < p ≤ 1`: for nonnegative `f` on `s`,
`(∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p`. Note that `0 < p` guards the empty-sum
case `s = ∅`, where `0 ^ (0 : ℝ) = 1 > 0`. -/
theorem sum_rpow_le_sum_rpow_of_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Real.zero_rpow hp0.ne', le_refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    calc
      (f a + ∑ i ∈ s, f i) ^ p ≤ f a ^ p + (∑ i ∈ s, f i) ^ p :=
        Real.rpow_add_le_add_rpow hfa hsum hp0.le hp1
      _ ≤ f a ^ p + ∑ i ∈ s, f i ^ p := add_le_add_right (ih hfs) _

/-- Subadditivity of nonempty finite sums for `0 ≤ p ≤ 1`, including the endpoint `p = 0`. -/
theorem sum_rpow_le_sum_rpow_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  rcases hp0.eq_or_lt with rfl | hpos
  · simp only [Real.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hs.card_pos
  · exact sum_rpow_le_sum_rpow_of_le_one s hpos hp1 hf

/-- Superadditivity of finite sums for `p ≥ 1`: for nonnegative `f` on `s`,
`∑ i ∈ s, f i ^ p ≤ (∑ i ∈ s, f i) ^ p`. -/
theorem sum_rpow_le_rpow_sum_of_one_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Real.zero_rpow hp0.ne', le_refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    calc
      f a ^ p + ∑ i ∈ s, f i ^ p ≤ f a ^ p + (∑ i ∈ s, f i) ^ p :=
        add_le_add_right (ih hfs) _
      _ ≤ (f a + ∑ i ∈ s, f i) ^ p := Real.add_rpow_le_rpow_add hfa hsum hp

/-! ### 3. Weighted Finite and Integral Cauchy–Schwarz Inequalities -/

/-- Weighted finite Cauchy–Schwarz inequality in squared form: for nonnegative weights `w` on `s`,
`(∑ i ∈ s, w i * f i * g i) ^ 2 ≤ (∑ i ∈ s, w i * f i ^ 2) * (∑ i ∈ s, w i * g i ^ 2)`. -/
theorem weighted_cauchy_schwarz_sq {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (f g : ι → ℝ) :
    (∑ i ∈ s, w i * f i * g i) ^ 2 ≤
      (∑ i ∈ s, w i * f i ^ 2) * (∑ i ∈ s, w i * g i ^ 2) :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _))
    (fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _))
    fun _ _ ↦ le_of_eq (by ring)

/-- Weighted finite Cauchy–Schwarz inequality in square-root form. -/
theorem weighted_cauchy_schwarz {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (f g : ι → ℝ) :
    |∑ i ∈ s, w i * f i * g i| ≤
      Real.sqrt (∑ i ∈ s, w i * f i ^ 2) * Real.sqrt (∑ i ∈ s, w i * g i ^ 2) := by
  have hwf : 0 ≤ ∑ i ∈ s, w i * f i ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hwf]
  exact Real.sqrt_le_sqrt (weighted_cauchy_schwarz_sq s hw f g)

/-- Product of two square-integrable a.e.-strongly-measurable real functions is integrable. -/
theorem integrable_mul_of_integrable_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ) :
    Integrable (fun x ↦ f x * g x) μ :=
  ((memLp_two_iff_integrable_sq hf_meas).2 hf).integrable_mul
    ((memLp_two_iff_integrable_sq hg_meas).2 hg)

/-- Plain-`ℝ` integral Cauchy–Schwarz inequality in squared form. -/
theorem sq_integral_mul_le_integral_sq_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) :=
  TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    ((memLp_two_iff_integrable_sq hf_meas).2 hf)
    ((memLp_two_iff_integrable_sq hg_meas).2 hg)

/-- Plain-`ℝ` integral Cauchy–Schwarz inequality in square-root form. -/
theorem integral_mul_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hA : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg (f x)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hA]
  exact Real.sqrt_le_sqrt (sq_integral_mul_le_integral_sq_mul hf_meas hg_meas hf hg)

/-- Plain-`ℝ` integral Cauchy–Schwarz inequality for `∫ |f x * g x| ∂μ`. -/
theorem integral_abs_mul_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ) :
    ∫ x, |f x * g x| ∂μ ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hfabs : AEStronglyMeasurable (fun x ↦ |f x|) μ := by
    simpa only [Real.norm_eq_abs] using hf_meas.norm
  have hgabs : AEStronglyMeasurable (fun x ↦ |g x|) μ := by
    simpa only [Real.norm_eq_abs] using hg_meas.norm
  have hf2 : Integrable (fun x ↦ |f x| ^ 2) μ := by simpa only [sq_abs] using hf
  have hg2 : Integrable (fun x ↦ |g x| ^ 2) μ := by simpa only [sq_abs] using hg
  have hcs := integral_mul_le_sqrt_integral_sq hfabs hgabs hf2 hg2
  have hnonneg : 0 ≤ ∫ x, |f x| * |g x| ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [abs_of_nonneg hnonneg] at hcs
  simpa only [abs_mul, sq_abs] using hcs

/-- Set-integral Cauchy–Schwarz inequality in squared form. -/
theorem sq_setIntegral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f g : α → ℝ} (hf_meas : AEStronglyMeasurable f (μ.restrict s))
    (hg_meas : AEStronglyMeasurable g (μ.restrict s))
    (hf : IntegrableOn (fun x ↦ f x ^ 2) s μ) (hg : IntegrableOn (fun x ↦ g x ^ 2) s μ) :
    (∫ x in s, f x * g x ∂μ) ^ 2 ≤
      (∫ x in s, f x ^ 2 ∂μ) * (∫ x in s, g x ^ 2 ∂μ) :=
  sq_integral_mul_le_integral_sq_mul hf_meas hg_meas hf hg

/-- Set-integral Jensen/Cauchy–Schwarz bound on a finite-measure set (`μ s ≠ ⊤`):
`(∫ x in s, f x ∂μ) ^ 2 ≤ μ.real s * ∫ x in s, f x ^ 2 ∂μ`. -/
theorem sq_setIntegral_le_meas_mul_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : μ s ≠ ⊤) {f : α → ℝ}
    (hf_meas : AEStronglyMeasurable f (μ.restrict s))
    (hf : IntegrableOn (fun x ↦ f x ^ 2) s μ) :
    (∫ x in s, f x ∂μ) ^ 2 ≤ μ.real s * ∫ x in s, f x ^ 2 ∂μ := by
  have h1_int : IntegrableOn (fun _ : α ↦ (1 : ℝ) ^ 2) s μ := by
    simpa only [one_pow] using integrableOn_const (μ := μ) (s := s) (C := (1 : ℝ)) hs
  have hcs := sq_setIntegral_mul_le hf_meas aestronglyMeasurable_const hf h1_int
  have hconst : ∫ _ in s, (1 : ℝ) ^ 2 ∂μ = μ.real s := by
    simp only [one_pow, integral_const, MeasurableSet.univ, measureReal_restrict_apply,
      Set.univ_inter, smul_eq_mul, mul_one]
  rw [hconst, mul_comm (∫ x in s, f x ^ 2 ∂μ)] at hcs
  simpa only [mul_one] using hcs

/-- Interval-integral Cauchy–Schwarz inequality in squared form (valid for arbitrary
endpoints `a, b : ℝ`, using `Set.uIoc a b`). -/
theorem sq_intervalIntegral_mul_le {a b : ℝ} {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (μ.restrict (Set.uIoc a b)))
    (hg_meas : AEStronglyMeasurable g (μ.restrict (Set.uIoc a b)))
    (hf : IntegrableOn (fun x ↦ f x ^ 2) (Set.uIoc a b) μ)
    (hg : IntegrableOn (fun x ↦ g x ^ 2) (Set.uIoc a b) μ) :
    (∫ x in a..b, f x * g x ∂μ) ^ 2 ≤
      (∫ x in a..b, f x ^ 2 ∂μ) * (∫ x in a..b, g x ^ 2 ∂μ) := by
  rcases le_total a b with hab | hba
  · rw [Set.uIoc_of_le hab] at hf_meas hg_meas hf hg
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab]
    exact sq_setIntegral_mul_le hf_meas hg_meas hf hg
  · rw [Set.uIoc_of_ge hba] at hf_meas hg_meas hf hg
    rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm b a,
      intervalIntegral.integral_symm b a, neg_sq, neg_mul_neg,
      intervalIntegral.integral_of_le hba, intervalIntegral.integral_of_le hba,
      intervalIntegral.integral_of_le hba]
    exact sq_setIntegral_mul_le hf_meas hg_meas hf hg

/-- Interval-integral Cauchy–Schwarz inequality in square-root form for `a ≤ b`. -/
theorem intervalIntegral_mul_le_sqrt_integral_sq {a b : ℝ} (hab : a ≤ b) {μ : Measure ℝ}
    {f g : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (μ.restrict (Set.Ioc a b)))
    (hg_meas : AEStronglyMeasurable g (μ.restrict (Set.Ioc a b)))
    (hf : IntegrableOn (fun x ↦ f x ^ 2) (Set.Ioc a b) μ)
    (hg : IntegrableOn (fun x ↦ g x ^ 2) (Set.Ioc a b) μ) :
    |∫ x in a..b, f x * g x ∂μ| ≤
      Real.sqrt (∫ x in a..b, f x ^ 2 ∂μ) * Real.sqrt (∫ x in a..b, g x ^ 2 ∂μ) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  exact integral_mul_le_sqrt_integral_sq hf_meas hg_meas hf hg

/-- Lebesgue interval-integral Cauchy–Schwarz bound for `a ≤ b`:
`(∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2`. -/
theorem sq_intervalIntegral_le_sub_mul_integral_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
    (hf : IntegrableOn (fun x ↦ f x ^ 2) (Set.Ioc a b) volume) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  have hs : volume (Set.Ioc a b) ≠ ⊤ := by simp only [Real.volume_Ioc, ne_eq,
    ENNReal.ofReal_ne_top, not_false_eq_true]
  have hcs := sq_setIntegral_le_meas_mul_integral_sq hs hf_meas hf
  have hvol : volume.real (Set.Ioc a b) = b - a := by
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rwa [hvol] at hcs

/-! ### 4. Sharp `log(1 + x)` and `1 - exp(-x)` Bounds -/

private lemma nonneg_of_zero_le_deriv_on_Ici {g g' : ℝ → ℝ} (hg0 : g 0 = 0)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' t) t)
    (hnn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ g' t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ g x := by
  have hcont : ContinuousOn g (Set.Ici 0) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ici 0)) := fun t ht ↦
    (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff fun t ht ↦ by
      rw [(hderiv t (interior_subset ht)).deriv]
      exact hnn t (interior_subset ht)
  simpa only [hg0] using hmono Set.self_mem_Ici hx hx

/-- Lower bound `x / (1 + x) ≤ log (1 + x)` for `x > -1`. -/
theorem div_one_add_le_log_one_add {x : ℝ} (hx : -1 < x) :
    x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by
    field_simp [hpos.ne']
    ring
  rwa [heq] at h

/-- Upper bound `log (1 + x) ≤ x` for `x > -1`. -/
theorem log_one_add_le {x : ℝ} (hx : -1 < x) :
    Real.log (1 + x) ≤ x := by
  have hpos : 0 < 1 + x := by linarith
  linarith [Real.log_le_sub_one_of_pos hpos]

/-- Two-sided sandwich bound `x / (1 + x) ≤ log (1 + x) ≤ x` for `x > -1`. -/
theorem log_one_add_sandwich {x : ℝ} (hx : -1 < x) :
    x / (1 + x) ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x :=
  ⟨div_one_add_le_log_one_add hx, log_one_add_le hx⟩

/-- Second-order Taylor lower bound `x - x ^ 2 / 2 ≤ log (1 + x)` for `x ≥ 0`. -/
theorem sub_sq_div_two_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hnonneg : 0 ≤ g x := nonneg_of_zero_le_deriv_on_Ici (g' := fun t ↦ t ^ 2 / (1 + t))
    (by simp [g])
    (fun t ht ↦ by
      have hpos : 0 < 1 + t := by linarith [Set.mem_Ici.mp ht]
      have h1 : HasDerivAt (fun u ↦ Real.log (1 + u)) (1 / (1 + t)) t := by
        have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
        simpa using hlin.log hpos.ne'
      have h2 : HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2) (1 - t) t := by
        have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2)
        exact (hasDerivAt_id t).sub hsq
      convert h1.sub h2 using 1
      field_simp [hpos.ne']
      ring)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
      positivity)
    hx
  dsimp only [g] at hnonneg
  linarith

/-- Third-order Taylor upper bound `log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3` for `x ≥ 0`. -/
theorem log_one_add_le_sub_sq_div_two_add_cube {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let g : ℝ → ℝ := fun t ↦ (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)
  have hnonneg : 0 ≤ g x := nonneg_of_zero_le_deriv_on_Ici (g' := fun t ↦ t ^ 3 / (1 + t))
    (by simp [g])
    (fun t ht ↦ by
      have hpos : 0 < 1 + t := by linarith [Set.mem_Ici.mp ht]
      have h1 : HasDerivAt (fun u ↦ Real.log (1 + u)) (1 / (1 + t)) t := by
        have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
        simpa using hlin.log hpos.ne'
      have h2 : HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2 + u ^ 3 / 3) (1 - t + t ^ 2) t := by
        have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2)
        have hcu : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (t ^ 2) t := by
          have h3 := (hasDerivAt_pow 3 t).div_const 3
          convert h3 using 1
          ring
        exact ((hasDerivAt_id t).sub hsq).add hcu
      convert h2.sub h1 using 1
      field_simp [hpos.ne']
      ring)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
      positivity)
    hx
  dsimp only [g] at hnonneg
  linarith

/-- Reflected logarithm bound `log (1 - x) ≤ -x` for `x < 1`. -/
theorem log_one_sub_le_neg {x : ℝ} (hx : x < 1) :
    Real.log (1 - x) ≤ -x := by
  have h := log_one_add_le (x := -x) (by linarith)
  simpa only [sub_eq_add_neg] using h

/-- First-order upper bound `1 - exp (-x) ≤ x` for all `x : ℝ`. -/
theorem one_sub_exp_neg_le {x : ℝ} :
    1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

/-- Second-order Taylor lower bound `x - x ^ 2 / 2 ≤ 1 - exp (-x)` for `x ≥ 0`. -/
theorem sub_sq_div_two_le_one_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) := by
  let g : ℝ → ℝ := fun t ↦ (1 - Real.exp (-t)) - (t - t ^ 2 / 2)
  have hnonneg : 0 ≤ g x := nonneg_of_zero_le_deriv_on_Ici (g' := fun t ↦ Real.exp (-t) - (1 - t))
    (by simp [g])
    (fun t _ ↦ by
      have hexp : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-t)) t := by
        have hneg : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := (hasDerivAt_id t).neg
        have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-t) * (-1)) t := hneg.exp
        convert h1.const_sub 1 using 1
        ring
      have hpoly : HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2) (1 - t) t := by
        have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2)
        exact (hasDerivAt_id t).sub hsq
      exact hexp.sub hpoly)
    (fun t _ ↦ by linarith [Real.add_one_le_exp (-t)])
    hx
  dsimp only [g] at hnonneg
  linarith

/-- Rational lower bound `x / (1 + x) ≤ 1 - exp (-x)` for `x > -1`. -/
theorem div_one_add_le_one_sub_exp_neg {x : ℝ} (hx : -1 < x) :
    x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have hpos : 0 < 1 + x := by linarith
  have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hinv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos hexp
  have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by
    field_simp [hpos.ne']
    ring
  linarith

/-- Two-sided sandwich bound `x / (1 + x) ≤ 1 - exp (-x) ≤ x` for `x > -1`. -/
theorem one_sub_exp_neg_sandwich {x : ℝ} (hx : -1 < x) :
    x / (1 + x) ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x :=
  ⟨div_one_add_le_one_sub_exp_neg hx, one_sub_exp_neg_le⟩

/-- Small-argument power bound: for `C ≥ 0`, `p > 0`, and `t > 0`, there exists `r > 0` such that
`C * s ^ p < t` for all `s ∈ (0, r]`. -/
theorem exists_pos_rpow_lt {C p t : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → s ≤ r → C * s ^ p < t := by
  have hC1 : 0 < C + 1 := by linarith
  have hq : 0 < t / (C + 1) := div_pos ht hC1
  refine ⟨(t / (C + 1)) ^ (1 / p), Real.rpow_pos_of_pos hq (1 / p), fun s hs hsr ↦ ?_⟩
  have hrp : ((t / (C + 1)) ^ (1 / p)) ^ p = t / (C + 1) := by
    rw [← Real.rpow_mul hq.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hsp : s ^ p ≤ t / (C + 1) := by
    calc
      s ^ p ≤ ((t / (C + 1)) ^ (1 / p)) ^ p := Real.rpow_le_rpow hs.le hsr hp.le
      _ = t / (C + 1) := hrp
  calc
    C * s ^ p ≤ C * (t / (C + 1)) := mul_le_mul_of_nonneg_left hsp hC
    _ < (C + 1) * (t / (C + 1)) := mul_lt_mul_of_pos_right (by linarith) hq
    _ = t := mul_div_cancel₀ t hC1.ne'

/-- Logarithmic ratio bound from quadratic multiplicative sandwiching: if `a > 0`, `0 ≤ η ≤ 1 / 2`,
and `(1 - η) ^ 2 * a ≤ b ≤ (1 + η) ^ 2 * a`, then `0 < b` and `|Real.log (b / a)| ≤ 8 * η`. -/
theorem abs_log_div_le_of_sq_bounds {a b η : ℝ} (ha : 0 < a) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hlo : (1 - η) ^ 2 * a ≤ b) (hhi : b ≤ (1 + η) ^ 2 * a) :
    0 < b ∧ |Real.log (b / a)| ≤ 8 * η := by
  have h1m : 0 < 1 - η := by linarith
  have h1p : 0 < 1 + η := by linarith
  have hsq_pos : 0 < (1 - η) ^ 2 := sq_pos_of_pos h1m
  have hb : 0 < b := lt_of_lt_of_le (mul_pos hsq_pos ha) hlo
  refine ⟨hb, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hdiv_lo : (1 - η) ^ 2 ≤ b / a := (le_div_iff₀ ha).mpr hlo
    have hlog_lo : Real.log ((1 - η) ^ 2) ≤ Real.log (b / a) :=
      Real.log_le_log hsq_pos hdiv_lo
    have hpow : Real.log ((1 - η) ^ 2) = 2 * Real.log (1 - η) := by
      simpa only [Nat.cast_ofNat] using Real.log_pow (1 - η) 2
    have hsub : -η / (1 - η) ≤ Real.log (1 - η) := by
      have h := div_one_add_le_log_one_add (x := -η) (by linarith)
      simpa only [← sub_eq_add_neg] using h
    have hrat : -(2 * η) ≤ -η / (1 - η) := by
      rw [le_div_iff₀ h1m]
      nlinarith
    linarith
  · have hdiv_hi : b / a ≤ (1 + η) ^ 2 := (div_le_iff₀ ha).mpr hhi
    have hlog_hi : Real.log (b / a) ≤ Real.log ((1 + η) ^ 2) :=
      Real.log_le_log (div_pos hb ha) hdiv_hi
    have hpow : Real.log ((1 + η) ^ 2) = 2 * Real.log (1 + η) := by
      simpa only [Nat.cast_ofNat] using Real.log_pow (1 + η) 2
    have hadd : Real.log (1 + η) ≤ η := log_one_add_le (by linarith)
    linarith

private lemma log_sub_le_sub_of_one_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    Real.log y - Real.log x ≤ y - x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hdiv : y / x = 1 + (y - x) / x := by
    field_simp [hx0.ne']
    ring
  have hnonneg : 0 ≤ (y - x) / x := div_nonneg (sub_nonneg.mpr hxy) hx0.le
  calc
    Real.log y - Real.log x = Real.log (y / x) := (Real.log_div hy0.ne' hx0.ne').symm
    _ = Real.log (1 + (y - x) / x) := by rw [hdiv]
    _ ≤ (y - x) / x := log_one_add_le (by linarith)
    _ ≤ y - x := div_le_self (sub_nonneg.mpr hxy) hx

/-- `1`-Lipschitz property of `Real.log` on `[1, ∞)`: for `1 ≤ a` and `1 ≤ b`,
`|Real.log a - Real.log b| ≤ |a - b|`. -/
theorem abs_log_sub_le_of_one_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha0 hab)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact log_sub_le_sub_of_one_le ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb0 hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact log_sub_le_sub_of_one_le hb hba

/-! ### 5. Non-Degenerate Equality and Sharpness Witnesses -/

-- Equality witness for `eps_young_sq` at `a = 3`, `b = 2`, `ε = 1 / 3` (`b = 2 * ε * a`).
example : (3 : ℝ) * 2 = (1 / 3 : ℝ) * 3 ^ 2 + 2 ^ 2 / (4 * (1 / 3)) := by
  norm_num

-- Equality witness for `eps_young_rpow` at `p = 3`, `q = 3 / 2`, `ε = 64 / 3`, `a = 2`, `b = 256`.
example :
    (3 : ℝ).HolderConjugate (3 / 2) ∧
      (2 : ℝ) * 256 =
        (64 / 3 : ℝ) * (2 : ℝ) ^ (3 : ℝ) +
          ((3 : ℝ) * (64 / 3)) ^ (-((3 / 2 : ℝ) / 3)) / (3 / 2) * (256 : ℝ) ^ (3 / 2 : ℝ) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  have h64 : ((3 : ℝ) * (64 / 3)) ^ (-((3 / 2 : ℝ) / 3)) = 1 / 8 := by
    have hbase : (3 : ℝ) * (64 / 3) = (8 : ℝ) ^ (2 : ℝ) := by norm_num
    have hexp : -((3 / 2 : ℝ) / 3) = -(1 / 2 : ℝ) := by norm_num
    rw [hbase, hexp, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num
  have h256 : (256 : ℝ) ^ (3 / 2 : ℝ) = 4096 := by
    have hbase : (256 : ℝ) = (16 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [hbase, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
    norm_num
  rw [h64, h256]
  norm_num

-- Equality witness for `add_rpow_le_two_rpow_mul` at `a = 3`, `b = 3`, `p = 3`.
example :
    ((3 : ℝ) + 3) ^ (3 : ℝ) =
      max 1 ((2 : ℝ) ^ ((3 : ℝ) - 1)) * ((3 : ℝ) ^ (3 : ℝ) + (3 : ℝ) ^ (3 : ℝ)) := by
  norm_num

-- Strict separation witness for `log_one_add_sandwich` at `x = 1`.
example : (1 : ℝ) / (1 + 1) < Real.log (1 + 1) ∧ Real.log (1 + 1) < 1 := by
  have hgt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have htwo : (1 : ℝ) + 1 = 2 := by norm_num
  rw [htwo]
  exact ⟨by linarith, by linarith⟩

-- Active integral witness for `sq_intervalIntegral_mul_le` and
-- `sq_intervalIntegral_le_sub_mul_integral_sq` on `[0, 1]` with `f x = 1` and `g x = x`.
example :
    (∫ x in (0 : ℝ)..1, (1 : ℝ) * x) ^ 2 <
      (∫ _ in (0 : ℝ)..1, (1 : ℝ) ^ 2) * (∫ x in (0 : ℝ)..1, x ^ 2) := by
  have h1 : ∫ x in (0 : ℝ)..1, (1 : ℝ) * x = 1 / 2 := by simp
  have h2 : ∫ _ in (0 : ℝ)..1, (1 : ℝ) ^ 2 = 1 := by simp
  have h3 : ∫ x in (0 : ℝ)..1, x ^ 2 = 1 / 3 := by
    rw [integral_pow]
    norm_num
  rw [h1, h2, h3]
  norm_num

-- Non-degenerate witnesses for `exists_pos_rpow_lt`, `abs_log_div_le_of_sq_bounds`,
-- and `abs_log_sub_le_of_one_le`.
example :
    (∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → s ≤ r → (2 : ℝ) * s ^ (2 : ℝ) < 1) ∧
      ((0 : ℝ) < 3 ∧ |Real.log ((3 : ℝ) / 2)| ≤ 8 * (1 / 4 : ℝ)) ∧
      |Real.log (1 : ℝ) - Real.log 2| < |(1 : ℝ) - 2| := by
  refine ⟨exists_pos_rpow_lt (by norm_num) (by norm_num) (by norm_num),
    abs_log_div_le_of_sq_bounds (a := 2) (b := 3) (η := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  have hlt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_one, zero_sub, abs_neg, abs_of_pos hpos]
  norm_num
  linarith

end PaperLib.Analysis.MeanInequalities
