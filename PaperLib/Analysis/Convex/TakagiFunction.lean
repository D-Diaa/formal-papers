/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Nearest-Integer Distance and Generalized Takagi-Type Functions

This module develops the real nearest-integer distance function `Real.distToInt` and the two
classical one-parameter families of generalized Takagi-type functions `Real.takagiT` (Hazy--Pales)
and `Real.takagiS` (Tabor--Tabor) used in approximate convexity and approximate Hermite--Hadamard
theory:
$$T_q(x) = \sum_{n=0}^{\infty} \frac{\bigl(2\,d_{\mathbb{Z}}(2^n x)\bigr)^q}{2^n}, \qquad
  S_q(x) = \sum_{n=0}^{\infty} \frac{d_{\mathbb{Z}}(2^n x)}{2^{nq - 1}}.$$
Both families generalize the classical Takagi blancmange function $T_1 = S_1$ and coincide again
with the quadratic parabola $4 x (1 - x)$ on $[0, 1]$ at $q = 2$, while differing at every other
exponent $q \in (0, \infty) \setminus \{1, 2\}$.

## Main declarations

* `Real.distToInt`: distance from a real number to the nearest integer, $|x - \mathrm{round}(x)|$,
  with its metric identification `Real.distToInt_eq_infDist`, periodicity, symmetry, continuity,
  measurability, and piecewise-linear formulas on $[0, 1/2]$ and $[1/2, 1]$.
* `Real.takagiT`, `Real.takagiS`: the two generalized Takagi-type series, together with termwise
  summability, uniform bounds, periodicity, symmetry, special values at $0, 1/2, 1$, continuity
  via the Weierstrass M-test, and their self-similar functional equations
  `Real.takagiT_eq_add_half` and `Real.takagiS_eq_add_div_rpow`.
* `Real.takagiT_one_eq_takagiS_one`, `Real.takagiT_two_eq_on_Icc`, `Real.takagiS_two_eq_on_Icc`,
  `Real.takagiT_two_eq_takagiS_two`: exact coincidences at $q = 1$ and $q = 2$.
* `Real.hasSum_integral_Icc_takagiT_mul`, `Real.hasSum_integral_Icc_takagiS_mul`: term-by-term
  integration against any weight $\rho \in L^1([0, 1])$.
* `Real.integral_Icc_takagiT`, `Real.integral_Icc_takagiS`: exact unit-interval integrals
  $2 / (q + 1)$ and $2^q / (2^{q + 1} - 2)$ for $q > 0$.
* `Real.two_div_add_one_lt_two_rpow_div`, `Real.two_rpow_div_lt_two_div_add_one`,
  `Real.two_div_add_one_eq_two_rpow_div_iff`: sharp comparison of the two integral constants on
  $(0, 1) \cup (2, \infty)$ versus $(1, 2)$.
* `Real.takagiT_ne_takagiS`, `Real.takagiT_three_ne_takagiS_three`: sharpness witnesses showing
  $T_q \neq S_q$ for all $q > 0$ with $q \notin \{1, 2\}$.
-/

public section

open MeasureTheory Set

namespace Real

/-! ### Nearest-integer distance `Real.distToInt` -/

/-- Distance from a real number `x` to the nearest integer, defined via `round x`. -/
noncomputable def distToInt (x : ℝ) : ℝ := |x - round x|

/-- Definitional unfolding lemma for `Real.distToInt`. -/
theorem distToInt_def (x : ℝ) : distToInt x = |x - round x| := by rfl

/-- The nearest-integer distance is nonnegative. -/
theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

/-- The nearest-integer distance is at most `1 / 2`. -/
theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

/-- Expresses `distToInt x` as `min (Int.fract x) (1 - Int.fract x)`. -/
theorem distToInt_eq_min_fract (x : ℝ) : distToInt x = min (Int.fract x) (1 - Int.fract x) :=
  abs_sub_round_eq_min x

/-- Identification of `distToInt x` with the metric distance from `x` to the integer lattice `ℤ`. -/
theorem distToInt_eq_infDist (x : ℝ) :
    distToInt x = Metric.infDist x (Set.range (Int.cast : ℤ → ℝ)) := by
  apply le_antisymm
  · have hne : (Set.range (Int.cast : ℤ → ℝ)).Nonempty := ⟨0, 0, Int.cast_zero⟩
    refine (Metric.le_infDist hne).mpr ?_
    rintro _ ⟨z, rfl⟩
    simpa only [distToInt, Real.dist_eq] using round_le x z
  · simpa only [distToInt, Real.dist_eq] using
      Metric.infDist_le_dist_of_mem (x := x) (s := Set.range (Int.cast : ℤ → ℝ)) ⟨round x, rfl⟩

@[simp]
theorem distToInt_intCast (n : ℤ) : distToInt (n : ℝ) = 0 := by
  simp [distToInt]

@[simp]
theorem distToInt_zero : distToInt 0 = 0 := by
  simp [distToInt]

@[simp]
theorem distToInt_one : distToInt 1 = 0 := by
  simp [distToInt]

@[simp]
theorem distToInt_two_inv : distToInt (2⁻¹ : ℝ) = 2⁻¹ := by
  rw [distToInt, round_two_inv]
  norm_num

/-- At `1 / 2`, the nearest-integer distance equals `1 / 2`. -/
theorem distToInt_half : distToInt (1 / 2) = 1 / 2 := by
  simpa only [one_div] using distToInt_two_inv

@[simp]
theorem distToInt_add_intCast (x : ℝ) (n : ℤ) : distToInt (x + n) = distToInt x := by
  simp [distToInt, round_add_intCast]

/-- The nearest-integer distance is `1`-periodic. -/
theorem distToInt_periodic : Function.Periodic distToInt 1 := fun x ↦ by
  simpa only [Int.cast_one] using distToInt_add_intCast x 1

@[simp]
theorem distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  have hle : ∀ y : ℝ, distToInt (-y) ≤ distToInt y := fun y ↦ by
    calc distToInt (-y) = |-y - round (-y)| := rfl
      _ ≤ |-y - ((-round y : ℤ) : ℝ)| := round_le (-y) (-round y)
      _ = |-(y - round y)| := by push_cast; ring_nf
      _ = distToInt y := abs_neg _
  exact le_antisymm (hle x) (by simpa only [neg_neg] using hle (-x))

/-- Symmetry of `distToInt` about `1 / 2`: `distToInt (1 - x) = distToInt x`. -/
theorem distToInt_one_sub (x : ℝ) : distToInt (1 - x) = distToInt x := by
  rw [show (1 : ℝ) - x = -x + (1 : ℤ) by push_cast; ring, distToInt_add_intCast, distToInt_neg]

/-- On `[0, 1 / 2]`, the nearest-integer distance agrees with the identity. -/
theorem distToInt_eq_of_mem_Icc_zero_half {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    distToInt x = x := by
  rw [distToInt_eq_min_fract, Int.fract_eq_self.mpr ⟨hx.1, by linarith [hx.2]⟩]
  exact min_eq_left (by linarith [hx.2])

/-- On `[1 / 2, 1]`, the nearest-integer distance agrees with `1 - x`. -/
theorem distToInt_eq_of_mem_Icc_half_one {x : ℝ} (hx : x ∈ Icc ((1 : ℝ) / 2) 1) :
    distToInt x = 1 - x := by
  rw [← distToInt_one_sub]
  exact distToInt_eq_of_mem_Icc_zero_half ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- The nearest-integer distance is `1`-Lipschitz. -/
theorem lipschitzWith_distToInt : LipschitzWith 1 distToInt := by
  have h : distToInt = fun x ↦ Metric.infDist x (Set.range (Int.cast : ℤ → ℝ)) :=
    funext distToInt_eq_infDist
  rw [h]
  exact Metric.lipschitz_infDist_pt _

/-- The nearest-integer distance is continuous on `ℝ`. -/
theorem continuous_distToInt : Continuous distToInt :=
  lipschitzWith_distToInt.continuous

/-- The nearest-integer distance is Borel measurable on `ℝ`. -/
theorem measurable_distToInt : Measurable distToInt :=
  continuous_distToInt.measurable

/-- The nearest-integer distance vanishes precisely at the integers. -/
theorem distToInt_eq_zero_iff {x : ℝ} : distToInt x = 0 ↔ ∃ n : ℤ, (n : ℝ) = x := by
  constructor
  · intro hx
    rw [distToInt, abs_eq_zero, sub_eq_zero] at hx
    exact ⟨round x, hx.symm⟩
  · rintro ⟨n, rfl⟩
    exact distToInt_intCast n

/-- Dyadic evaluation of `2 * distToInt (2 ^ n * (1 / 2))`: equals `1` at `n = 0` and `0` for
`n ≥ 1`. -/
theorem two_mul_distToInt_dyadic_half (n : ℕ) :
    2 * distToInt ((2 : ℝ) ^ n * (1 / 2)) = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    rw [pow_zero, one_mul, distToInt_half]
    norm_num
  | succ m =>
    have hpow : (2 : ℝ) ^ (m + 1) * (1 / 2) = (((2 ^ m : ℕ) : ℤ) : ℝ) := by
      push_cast
      rw [pow_succ]
      ring
    rw [hpow, distToInt_intCast]
    simp

/-! ### Generalized Takagi-type functions `Real.takagiT` and `Real.takagiS` -/

/-- The Hazy--Pales generalized Takagi-type function
`T_q(x) = ∑' n : ℕ, (2 * distToInt (2 ^ n * x)) ^ q / 2 ^ n`. -/
noncomputable def takagiT (q x : ℝ) : ℝ :=
  ∑' n : ℕ, (2 * distToInt ((2 : ℝ) ^ n * x)) ^ q / (2 : ℝ) ^ n

/-- The Tabor--Tabor generalized Takagi-type function
`S_q(x) = ∑' n : ℕ, distToInt (2 ^ n * x) / 2 ^ (n * q - 1)`. -/
noncomputable def takagiS (q x : ℝ) : ℝ :=
  ∑' n : ℕ, distToInt ((2 : ℝ) ^ n * x) / (2 : ℝ) ^ ((n : ℝ) * q - 1)

/-- Definitional unfolding lemma for `Real.takagiT`. -/
theorem takagiT_def (q x : ℝ) :
    takagiT q x = ∑' n : ℕ, (2 * distToInt ((2 : ℝ) ^ n * x)) ^ q / (2 : ℝ) ^ n := by rfl

/-- Definitional unfolding lemma for `Real.takagiS`. -/
theorem takagiS_def (q x : ℝ) :
    takagiS q x = ∑' n : ℕ, distToInt ((2 : ℝ) ^ n * x) / (2 : ℝ) ^ ((n : ℝ) * q - 1) := by rfl

private lemma two_mul_distToInt_nonneg (x : ℝ) : 0 ≤ 2 * distToInt x :=
  mul_nonneg zero_le_two (distToInt_nonneg x)

private lemma two_mul_distToInt_le_one (x : ℝ) : 2 * distToInt x ≤ 1 := by
  linarith [distToInt_le_half x]

private lemma takagiT_term_nonneg (q x : ℝ) (n : ℕ) :
    0 ≤ (2 * distToInt ((2 : ℝ) ^ n * x)) ^ q / (2 : ℝ) ^ n :=
  div_nonneg (rpow_nonneg (two_mul_distToInt_nonneg _) q) (by positivity)

private lemma takagiT_term_le {q : ℝ} (hq : 0 ≤ q) (x : ℝ) (n : ℕ) :
    (2 * distToInt ((2 : ℝ) ^ n * x)) ^ q / (2 : ℝ) ^ n ≤ ((1 : ℝ) / 2) ^ n := by
  have h1 : (2 * distToInt ((2 : ℝ) ^ n * x)) ^ q ≤ 1 :=
    rpow_le_one (two_mul_distToInt_nonneg _) (two_mul_distToInt_le_one _) hq
  rw [one_div, inv_pow, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) h1

private lemma takagiS_term_nonneg (q x : ℝ) (n : ℕ) :
    0 ≤ distToInt ((2 : ℝ) ^ n * x) / (2 : ℝ) ^ ((n : ℝ) * q - 1) :=
  div_nonneg (distToInt_nonneg _) (rpow_nonneg zero_le_two _)

private lemma takagiS_term_eq (q x : ℝ) (n : ℕ) :
    distToInt ((2 : ℝ) ^ n * x) / (2 : ℝ) ^ ((n : ℝ) * q - 1) =
      (2 * distToInt ((2 : ℝ) ^ n * x)) * ((2 : ℝ) ^ (-q)) ^ n := by
  have hpos : (0 : ℝ) < 2 := two_pos
  rw [rpow_sub hpos, rpow_one, div_div_eq_mul_div, mul_comm (distToInt _), div_eq_mul_inv,
    ← rpow_neg hpos.le, ← rpow_mul_natCast hpos.le]
  congr 2
  ring

private lemma takagiS_term_le (q x : ℝ) (n : ℕ) :
    distToInt ((2 : ℝ) ^ n * x) / (2 : ℝ) ^ ((n : ℝ) * q - 1) ≤ ((2 : ℝ) ^ (-q)) ^ n := by
  rw [takagiS_term_eq]
  exact mul_le_of_le_one_left (by positivity) (two_mul_distToInt_le_one _)

private lemma two_rpow_neg_lt_one {q : ℝ} (hq : 0 < q) : (2 : ℝ) ^ (-q) < 1 := by
  rw [rpow_neg zero_le_two]
  exact inv_lt_one_of_one_lt₀ (one_lt_rpow one_lt_two hq)

private lemma tsum_two_rpow_neg_eq {q : ℝ} (hq : 0 < q) :
    (∑' n : ℕ, ((2 : ℝ) ^ (-q)) ^ n) = (2 : ℝ) ^ q / ((2 : ℝ) ^ q - 1) := by
  rw [tsum_geometric_of_lt_one (by positivity) (two_rpow_neg_lt_one hq)]
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := rpow_pos_of_pos two_pos q
  have h2q_gt : 1 < (2 : ℝ) ^ q := one_lt_rpow one_lt_two hq
  rw [rpow_neg zero_le_two]
  field_simp [h2q_pos.ne', (sub_pos.mpr h2q_gt).ne']

/-- For `0 ≤ q`, the defining series of `Real.takagiT q x` is summable at every `x : ℝ`. -/
theorem summable_takagiT_term {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    Summable fun n : ℕ ↦ (2 * distToInt ((2 : ℝ) ^ n * x)) ^ q / (2 : ℝ) ^ n :=
  Summable.of_nonneg_of_le (takagiT_term_nonneg q x) (takagiT_term_le hq x)
    summable_geometric_two

/-- For `0 < q`, the defining series of `Real.takagiS q x` is summable at every `x : ℝ`. -/
theorem summable_takagiS_term {q : ℝ} (hq : 0 < q) (x : ℝ) :
    Summable fun n : ℕ ↦ distToInt ((2 : ℝ) ^ n * x) / (2 : ℝ) ^ ((n : ℝ) * q - 1) :=
  Summable.of_nonneg_of_le (takagiS_term_nonneg q x) (takagiS_term_le q x)
    (summable_geometric_of_lt_one (by positivity) (two_rpow_neg_lt_one hq))

/-- `Real.takagiT q x` is nonnegative for all `q, x : ℝ`. -/
theorem takagiT_nonneg (q x : ℝ) : 0 ≤ takagiT q x :=
  tsum_nonneg (takagiT_term_nonneg q x)

/-- `Real.takagiS q x` is nonnegative for all `q, x : ℝ`. -/
theorem takagiS_nonneg (q x : ℝ) : 0 ≤ takagiS q x :=
  tsum_nonneg (takagiS_term_nonneg q x)

/-- Uniform upper bound `takagiT q x ≤ 2` for `0 ≤ q`. -/
theorem takagiT_le_two {q : ℝ} (hq : 0 ≤ q) (x : ℝ) : takagiT q x ≤ 2 := by
  calc takagiT q x
      ≤ ∑' n : ℕ, ((1 : ℝ) / 2) ^ n :=
        (summable_takagiT_term hq x).tsum_le_tsum (takagiT_term_le hq x) summable_geometric_two
    _ = 2 := tsum_geometric_two

/-- Uniform upper bound `takagiS q x ≤ 2 ^ q / (2 ^ q - 1)` for `0 < q`. -/
theorem takagiS_le {q : ℝ} (hq : 0 < q) (x : ℝ) :
    takagiS q x ≤ (2 : ℝ) ^ q / ((2 : ℝ) ^ q - 1) := by
  calc takagiS q x
      ≤ ∑' n : ℕ, ((2 : ℝ) ^ (-q)) ^ n :=
        (summable_takagiS_term hq x).tsum_le_tsum (takagiS_term_le q x)
          (summable_geometric_of_lt_one (by positivity) (two_rpow_neg_lt_one hq))
    _ = (2 : ℝ) ^ q / ((2 : ℝ) ^ q - 1) := tsum_two_rpow_neg_eq hq

/-- `Real.takagiT q` is `1`-periodic for every `q : ℝ`. -/
theorem takagiT_periodic (q : ℝ) : Function.Periodic (takagiT q) 1 := fun x ↦ by
  unfold takagiT
  refine tsum_congr fun n ↦ ?_
  have harg : (2 : ℝ) ^ n * (x + 1) = (2 : ℝ) ^ n * x + (((2 ^ n : ℕ) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [harg, distToInt_add_intCast]

/-- `Real.takagiS q` is `1`-periodic for every `q : ℝ`. -/
theorem takagiS_periodic (q : ℝ) : Function.Periodic (takagiS q) 1 := fun x ↦ by
  unfold takagiS
  refine tsum_congr fun n ↦ ?_
  have harg : (2 : ℝ) ^ n * (x + 1) = (2 : ℝ) ^ n * x + (((2 ^ n : ℕ) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [harg, distToInt_add_intCast]

@[simp]
theorem takagiT_neg (q x : ℝ) : takagiT q (-x) = takagiT q x := by
  unfold takagiT
  refine tsum_congr fun n ↦ ?_
  rw [mul_neg, distToInt_neg]

@[simp]
theorem takagiS_neg (q x : ℝ) : takagiS q (-x) = takagiS q x := by
  unfold takagiS
  refine tsum_congr fun n ↦ ?_
  rw [mul_neg, distToInt_neg]

/-- Symmetry of `Real.takagiT q` about `1 / 2`: `takagiT q (1 - x) = takagiT q x`. -/
theorem takagiT_one_sub (q x : ℝ) : takagiT q (1 - x) = takagiT q x := by
  rw [show (1 : ℝ) - x = -x + 1 by ring, takagiT_periodic q (-x), takagiT_neg]

/-- Symmetry of `Real.takagiS q` about `1 / 2`: `takagiS q (1 - x) = takagiS q x`. -/
theorem takagiS_one_sub (q x : ℝ) : takagiS q (1 - x) = takagiS q x := by
  rw [show (1 : ℝ) - x = -x + 1 by ring, takagiS_periodic q (-x), takagiS_neg]

@[simp]
theorem takagiT_zero {q : ℝ} (hq : 0 < q) : takagiT q 0 = 0 := by
  simp [takagiT, zero_rpow hq.ne']

@[simp]
theorem takagiS_zero (q : ℝ) : takagiS q 0 = 0 := by
  simp [takagiS]

@[simp]
theorem takagiT_one {q : ℝ} (hq : 0 < q) : takagiT q 1 = 0 := by
  simpa only [zero_add] using (takagiT_periodic q 0).trans (takagiT_zero hq)

@[simp]
theorem takagiS_one (q : ℝ) : takagiS q 1 = 0 := by
  simpa only [zero_add] using (takagiS_periodic q 0).trans (takagiS_zero q)

/-- For `q > 0`, `Real.takagiT q (1 / 2) = 1`. -/
theorem takagiT_half {q : ℝ} (hq : 0 < q) : takagiT q (1 / 2) = 1 := by
  unfold takagiT
  have hterm : ∀ n : ℕ,
      (2 * distToInt ((2 : ℝ) ^ n * (1 / 2))) ^ q / (2 : ℝ) ^ n = if n = 0 then 1 else 0 := by
    intro n
    rw [two_mul_distToInt_dyadic_half n]
    split_ifs with hn
    · simp [hn]
    · simp [zero_rpow hq.ne']
  simp_rw [hterm]
  simp

@[simp]
theorem takagiT_two_inv {q : ℝ} (hq : 0 < q) : takagiT q (2⁻¹ : ℝ) = 1 := by
  simpa only [one_div] using takagiT_half hq

/-- For every `q : ℝ`, `Real.takagiS q (1 / 2) = 1`. -/
theorem takagiS_half (q : ℝ) : takagiS q (1 / 2) = 1 := by
  unfold takagiS
  have hterm : ∀ n : ℕ,
      distToInt ((2 : ℝ) ^ n * (1 / 2)) / (2 : ℝ) ^ ((n : ℝ) * q - 1) =
        if n = 0 then 1 else 0 := by
    intro n
    rw [takagiS_term_eq, two_mul_distToInt_dyadic_half n]
    split_ifs with hn
    · simp [hn]
    · simp
  simp_rw [hterm]
  simp

@[simp]
theorem takagiS_two_inv (q : ℝ) : takagiS q (2⁻¹ : ℝ) = 1 := by
  simpa only [one_div] using takagiS_half q

/-- For `0 ≤ q`, `Real.takagiT q` is continuous on `ℝ` by the Weierstrass M-test. -/
theorem continuous_takagiT {q : ℝ} (hq : 0 ≤ q) : Continuous (takagiT q) := by
  refine continuous_tsum (u := fun n : ℕ ↦ ((1 : ℝ) / 2) ^ n) ?_ summable_geometric_two ?_
  · intro n
    have hbase : Continuous fun x : ℝ ↦ 2 * distToInt ((2 : ℝ) ^ n * x) :=
      continuous_const.mul (continuous_distToInt.comp (continuous_const.mul continuous_id))
    exact ((continuous_rpow_const hq).comp hbase).div_const _
  · intro n x
    rw [Real.norm_of_nonneg (takagiT_term_nonneg q x n)]
    exact takagiT_term_le hq x n

/-- For `0 < q`, `Real.takagiS q` is continuous on `ℝ` by the Weierstrass M-test. -/
theorem continuous_takagiS {q : ℝ} (hq : 0 < q) : Continuous (takagiS q) := by
  refine continuous_tsum (u := fun n : ℕ ↦ ((2 : ℝ) ^ (-q)) ^ n) ?_
    (summable_geometric_of_lt_one (by positivity) (two_rpow_neg_lt_one hq)) ?_
  · intro n
    exact (continuous_distToInt.comp (continuous_const.mul continuous_id)).div_const _
  · intro n x
    rw [Real.norm_of_nonneg (takagiS_term_nonneg q x n)]
    exact takagiS_term_le q x n

/-! ### Self-similar functional equations and exact coincidences -/

/-- Self-similar functional equation for `Real.takagiT`: for `0 ≤ q`,
`takagiT q x = (2 * distToInt x) ^ q + takagiT q (2 * x) / 2`. -/
theorem takagiT_eq_add_half {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    takagiT q x = (2 * distToInt x) ^ q + takagiT q (2 * x) / 2 := by
  rw [takagiT_def, (summable_takagiT_term hq x).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, div_one]
  congr 1
  rw [takagiT_def, ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  have harg : (2 : ℝ) ^ (n + 1) * x = (2 : ℝ) ^ n * (2 * x) := by rw [pow_succ]; ring
  rw [harg, pow_succ, div_div]

/-- Self-similar functional equation for `Real.takagiS`: for `0 < q`,
`takagiS q x = 2 * distToInt x + takagiS q (2 * x) / 2 ^ q`. -/
theorem takagiS_eq_add_div_rpow {q : ℝ} (hq : 0 < q) (x : ℝ) :
    takagiS q x = 2 * distToInt x + takagiS q (2 * x) / (2 : ℝ) ^ q := by
  rw [takagiS_def, (summable_takagiS_term hq x).tsum_eq_zero_add]
  have h0 : distToInt ((2 : ℝ) ^ 0 * x) / (2 : ℝ) ^ (((0 : ℕ) : ℝ) * q - 1) = 2 * distToInt x := by
    rw [takagiS_term_eq]
    simp
  rw [h0]
  congr 1
  rw [takagiS_def, ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  have harg : (2 : ℝ) ^ (n + 1) * x = (2 : ℝ) ^ n * (2 * x) := by rw [pow_succ]; ring
  have hexp : ((n + 1 : ℕ) : ℝ) * q - 1 = (n : ℝ) * q - 1 + q := by push_cast; ring
  rw [harg, hexp, rpow_add two_pos, div_div]

/-- At `q = 1`, the two generalized Takagi-type functions coincide identically (the classical
Takagi blancmange function). -/
theorem takagiT_one_eq_takagiS_one : takagiT 1 = takagiS 1 := by
  funext x
  unfold takagiT takagiS
  refine tsum_congr fun n ↦ ?_
  rw [rpow_one, takagiS_term_eq]
  have hpow : ((2 : ℝ) ^ (-(1 : ℝ))) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
    rw [rpow_neg_one, inv_pow]
  rw [hpow, div_eq_mul_inv]

private lemma eq_of_bounded_self_similar {f g : ℝ → ℝ} {r C : ℝ} (hr : 1 < r)
    (hC : ∀ x, |f x - g x| ≤ C)
    (hfeq : ∀ x, f x - g x = (f (2 * x) - g (2 * x)) / r) :
    ∀ x, f x = g x := by
  have hiter : ∀ (n : ℕ) (x : ℝ),
      f x - g x = (f ((2 : ℝ) ^ n * x) - g ((2 : ℝ) ^ n * x)) / r ^ n := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have harg : (2 : ℝ) ^ n * (2 * x) = (2 : ℝ) ^ (n + 1) * x := by rw [pow_succ]; ring
      rw [hfeq x, ih (2 * x), div_div, ← pow_succ, harg]
  intro x
  have hbound : ∀ n : ℕ, |f x - g x| ≤ C * (r⁻¹) ^ n := by
    intro n
    rw [hiter n x, abs_div, abs_of_pos (pow_pos (zero_lt_one.trans hr) n), div_eq_mul_inv, inv_pow]
    exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
  have htend : Filter.Tendsto (fun n : ℕ ↦ C * (r⁻¹) ^ n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans hr).le)
        (inv_lt_one_of_one_lt₀ hr)).const_mul C
  have hle : |f x - g x| ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

private lemma four_mul_distToInt_mul_one_sub_two_mul (x : ℝ) :
    4 * distToInt (2 * x) * (1 - distToInt (2 * x)) =
      8 * distToInt x * (1 - 2 * distToInt x) := by
  let u : ℝ := distToInt x
  have hu0 : 0 ≤ u := distToInt_nonneg x
  have hu1 : u ≤ 1 / 2 := distToInt_le_half x
  have hdist : distToInt (2 * x) = distToInt (2 * u) := by
    rcases le_or_gt (round x : ℝ) x with hx | hx
    · have hu_eq : u = x - round x := abs_of_nonneg (sub_nonneg.mpr hx)
      have harg : 2 * x = 2 * u + ((2 * round x : ℤ) : ℝ) := by
        rw [hu_eq]; push_cast; ring
      rw [harg, distToInt_add_intCast]
    · have hu_eq : u = (round x : ℝ) - x := by
        rw [show u = |x - round x| from rfl, abs_of_neg (sub_neg.mpr hx), neg_sub]
      have harg : 2 * x = -(2 * u) + ((2 * round x : ℤ) : ℝ) := by
        rw [hu_eq]; push_cast; ring
      rw [harg, distToInt_add_intCast, distToInt_neg]
  rw [hdist]
  rcases le_or_gt (2 * u) (1 / 2) with h2u | h2u
  · rw [distToInt_eq_of_mem_Icc_zero_half ⟨by linarith, h2u⟩]
    ring
  · rw [distToInt_eq_of_mem_Icc_half_one ⟨h2u.le, by linarith⟩]
    ring

private lemma takagiT_two_eq (x : ℝ) :
    takagiT 2 x = 4 * distToInt x * (1 - distToInt x) := by
  refine eq_of_bounded_self_similar (f := takagiT 2)
    (g := fun y ↦ 4 * distToInt y * (1 - distToInt y)) (r := 2) (C := 3) one_lt_two ?_ ?_ x
  · intro y
    have hT0 : 0 ≤ takagiT 2 y := takagiT_nonneg 2 y
    have hT2 : takagiT 2 y ≤ 2 := takagiT_le_two (by norm_num) y
    have hd0 : 0 ≤ distToInt y := distToInt_nonneg y
    have hd1 : distToInt y ≤ 1 / 2 := distToInt_le_half y
    have hq0 : 0 ≤ 4 * distToInt y * (1 - distToInt y) := by nlinarith
    have hq1 : 4 * distToInt y * (1 - distToInt y) ≤ 1 := by nlinarith
    rw [abs_le]
    constructor <;> linarith
  · intro y
    rw [takagiT_eq_add_half (by norm_num : (0 : ℝ) ≤ 2) y,
      four_mul_distToInt_mul_one_sub_two_mul y]
    rw [show ((2 : ℝ) * distToInt y) ^ (2 : ℝ) = (2 * distToInt y) ^ (2 : ℕ) by norm_cast]
    ring

private lemma takagiS_two_eq (x : ℝ) :
    takagiS 2 x = 4 * distToInt x * (1 - distToInt x) := by
  refine eq_of_bounded_self_similar (f := takagiS 2)
    (g := fun y ↦ 4 * distToInt y * (1 - distToInt y)) (r := 4) (C := 3) (by norm_num) ?_ ?_ x
  · intro y
    have hS0 : 0 ≤ takagiS 2 y := takagiS_nonneg 2 y
    have hS2 : takagiS 2 y ≤ 4 / 3 := by
      have h := takagiS_le (by norm_num : (0 : ℝ) < 2) y
      norm_num at h
      linarith
    have hd0 : 0 ≤ distToInt y := distToInt_nonneg y
    have hd1 : distToInt y ≤ 1 / 2 := distToInt_le_half y
    have hq0 : 0 ≤ 4 * distToInt y * (1 - distToInt y) := by nlinarith
    have hq1 : 4 * distToInt y * (1 - distToInt y) ≤ 1 := by nlinarith
    rw [abs_le]
    constructor <;> linarith
  · intro y
    rw [takagiS_eq_add_div_rpow (by norm_num : (0 : ℝ) < 2) y,
      four_mul_distToInt_mul_one_sub_two_mul y]
    rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    ring

/-- On `[0, 1]`, `Real.takagiT 2` equals the quadratic parabola `4 * x * (1 - x)`. -/
theorem takagiT_two_eq_on_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    takagiT 2 x = 4 * x * (1 - x) := by
  rw [takagiT_two_eq]
  rcases le_or_gt x (1 / 2) with h | h
  · rw [distToInt_eq_of_mem_Icc_zero_half ⟨hx.1, h⟩]
  · rw [distToInt_eq_of_mem_Icc_half_one ⟨h.le, hx.2⟩]
    ring

/-- On `[0, 1]`, `Real.takagiS 2` equals the quadratic parabola `4 * x * (1 - x)`. -/
theorem takagiS_two_eq_on_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    takagiS 2 x = 4 * x * (1 - x) := by
  rw [takagiS_two_eq]
  rcases le_or_gt x (1 / 2) with h | h
  · rw [distToInt_eq_of_mem_Icc_zero_half ⟨hx.1, h⟩]
  · rw [distToInt_eq_of_mem_Icc_half_one ⟨h.le, hx.2⟩]
    ring

/-- At `q = 2`, the two generalized Takagi-type functions coincide identically on `ℝ`. -/
theorem takagiT_two_eq_takagiS_two : takagiT 2 = takagiS 2 := by
  funext x
  rw [takagiT_two_eq, takagiS_two_eq]

/-! ### Weighted series Fubini and exact unit-interval integrals -/

/-- Term-by-term integration of `Real.takagiT q` against any weight `ρ ∈ L¹([0, 1])` for `0 ≤ q`. -/
theorem hasSum_integral_Icc_takagiT_mul {q : ℝ} (hq : 0 ≤ q) {ρ : ℝ → ℝ}
    (hρ : IntegrableOn ρ (Icc (0 : ℝ) 1) volume) :
    HasSum
      (fun n : ℕ ↦
        (∫ t in Icc (0 : ℝ) 1, (2 * distToInt ((2 : ℝ) ^ n * t)) ^ q * ρ t) / (2 : ℝ) ^ n)
      (∫ t in Icc (0 : ℝ) 1, takagiT q t * ρ t) := by
  have hmain := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Icc (0 : ℝ) 1))
    (F := fun (n : ℕ) (t : ℝ) ↦ ((2 * distToInt ((2 : ℝ) ^ n * t)) ^ q / (2 : ℝ) ^ n) * ρ t)
    (f := fun t ↦ takagiT q t * ρ t)
    (bound := fun (n : ℕ) (t : ℝ) ↦ ((1 : ℝ) / 2) ^ n * ‖ρ t‖)
    (fun n ↦ by
      have hc : Continuous fun t : ℝ ↦ (2 * distToInt ((2 : ℝ) ^ n * t)) ^ q / (2 : ℝ) ^ n :=
        ((continuous_rpow_const hq).comp
          (continuous_const.mul
            (continuous_distToInt.comp (continuous_const.mul continuous_id)))).div_const _
      exact hc.aestronglyMeasurable.mul hρ.aestronglyMeasurable)
    (fun n ↦ Filter.Eventually.of_forall fun t ↦ by
      rw [norm_mul, Real.norm_of_nonneg (takagiT_term_nonneg q t n)]
      exact mul_le_mul_of_nonneg_right (takagiT_term_le hq t n) (norm_nonneg _))
    (Filter.Eventually.of_forall fun t ↦ summable_geometric_two.mul_right ‖ρ t‖)
    (by
      have hsum : (fun t ↦ ∑' n : ℕ, ((1 : ℝ) / 2) ^ n * ‖ρ t‖) = fun t ↦ 2 * ‖ρ t‖ := by
        funext t
        rw [tsum_mul_right, tsum_geometric_two]
      rw [hsum]
      exact hρ.norm.const_mul 2)
    (Filter.Eventually.of_forall fun t ↦ (summable_takagiT_term hq t).hasSum.mul_right (ρ t))
  refine hmain.congr_fun fun n ↦ ?_
  simp_rw [div_mul_eq_mul_div, integral_div]

/-- Term-by-term integration of `Real.takagiS q` against any weight `ρ ∈ L¹([0, 1])` for `0 < q`. -/
theorem hasSum_integral_Icc_takagiS_mul {q : ℝ} (hq : 0 < q) {ρ : ℝ → ℝ}
    (hρ : IntegrableOn ρ (Icc (0 : ℝ) 1) volume) :
    HasSum
      (fun n : ℕ ↦
        (∫ t in Icc (0 : ℝ) 1, distToInt ((2 : ℝ) ^ n * t) * ρ t) /
          (2 : ℝ) ^ ((n : ℝ) * q - 1))
      (∫ t in Icc (0 : ℝ) 1, takagiS q t * ρ t) := by
  have hgeom : Summable fun n : ℕ ↦ ((2 : ℝ) ^ (-q)) ^ n :=
    summable_geometric_of_lt_one (by positivity) (two_rpow_neg_lt_one hq)
  have hmain := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Icc (0 : ℝ) 1))
    (F := fun (n : ℕ) (t : ℝ) ↦
      (distToInt ((2 : ℝ) ^ n * t) / (2 : ℝ) ^ ((n : ℝ) * q - 1)) * ρ t)
    (f := fun t ↦ takagiS q t * ρ t)
    (bound := fun (n : ℕ) (t : ℝ) ↦ ((2 : ℝ) ^ (-q)) ^ n * ‖ρ t‖)
    (fun n ↦ by
      have hc : Continuous fun t : ℝ ↦
          distToInt ((2 : ℝ) ^ n * t) / (2 : ℝ) ^ ((n : ℝ) * q - 1) :=
        (continuous_distToInt.comp (continuous_const.mul continuous_id)).div_const _
      exact hc.aestronglyMeasurable.mul hρ.aestronglyMeasurable)
    (fun n ↦ Filter.Eventually.of_forall fun t ↦ by
      rw [norm_mul, Real.norm_of_nonneg (takagiS_term_nonneg q t n)]
      exact mul_le_mul_of_nonneg_right (takagiS_term_le q t n) (norm_nonneg _))
    (Filter.Eventually.of_forall fun t ↦ hgeom.mul_right ‖ρ t‖)
    (by
      have hsum : (fun t ↦ ∑' n : ℕ, ((2 : ℝ) ^ (-q)) ^ n * ‖ρ t‖) =
          fun t ↦ ((2 : ℝ) ^ q / ((2 : ℝ) ^ q - 1)) * ‖ρ t‖ := by
        funext t
        rw [tsum_mul_right, tsum_two_rpow_neg_eq hq]
      rw [hsum]
      exact hρ.norm.const_mul _)
    (Filter.Eventually.of_forall fun t ↦ (summable_takagiS_term hq t).hasSum.mul_right (ρ t))
  refine hmain.congr_fun fun n ↦ ?_
  simp_rw [div_mul_eq_mul_div, integral_div]

private lemma intervalIntegral_periodic_mul_two_pow {g : ℝ → ℝ} (hg_per : Function.Periodic g 1)
    (hg_cont : Continuous g) (n : ℕ) :
    (∫ t in (0 : ℝ)..1, g ((2 : ℝ) ^ n * t)) = ∫ t in (0 : ℝ)..1, g t := by
  have hc : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left g hc]
  simp only [mul_zero, mul_one, smul_eq_mul]
  have hper := hg_per.intervalIntegral_add_zsmul_eq (2 ^ n : ℕ) 0
    (fun a b ↦ hg_cont.intervalIntegrable a b)
  simp only [zero_add, zsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow,
    Int.cast_ofNat, mul_one] at hper
  rw [hper, inv_mul_cancel_left₀ hc]

private lemma integral_Icc_two_mul_distToInt_rpow {q : ℝ} (hq : 0 < q) (n : ℕ) :
    (∫ t in Icc (0 : ℝ) 1, (2 * distToInt ((2 : ℝ) ^ n * t)) ^ q) = 1 / (q + 1) := by
  have hq1_ne : q + 1 ≠ 0 := by linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hper : Function.Periodic (fun t : ℝ ↦ (2 * distToInt t) ^ q) 1 := fun t ↦ by
    simp [distToInt_periodic t]
  have hcont : Continuous fun t : ℝ ↦ (2 * distToInt t) ^ q :=
    (continuous_rpow_const hq.le).comp (continuous_const.mul continuous_distToInt)
  rw [intervalIntegral_periodic_mul_two_pow hper hcont n]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := (1 : ℝ) / 2) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hleft : (∫ t in (0 : ℝ)..(1 / 2), (2 * distToInt t) ^ q) = 1 / (2 * (q + 1)) := by
    have hcongr : (∫ t in (0 : ℝ)..(1 / 2), (2 * distToInt t) ^ q) =
        ∫ t in (0 : ℝ)..(1 / 2), (2 * t) ^ q := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      rw [distToInt_eq_of_mem_Icc_zero_half ht]
    rw [hcongr, intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ u ^ q) two_ne_zero]
    simp only [mul_zero, show (2 : ℝ) * (1 / 2) = 1 by norm_num, smul_eq_mul]
    rw [integral_rpow (Or.inl (by linarith)), one_rpow, zero_rpow hq1_ne]
    field_simp [hq1_ne]
    ring
  have hright : (∫ t in ((1 : ℝ) / 2)..1, (2 * distToInt t) ^ q) = 1 / (2 * (q + 1)) := by
    have hcongr : (∫ t in ((1 : ℝ) / 2)..1, (2 * distToInt t) ^ q) =
        ∫ t in ((1 : ℝ) / 2)..1, (2 * (1 - t)) ^ q := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)] at ht
      rw [distToInt_eq_of_mem_Icc_half_one ht]
    rw [hcongr, show (fun t : ℝ ↦ (2 * (1 - t)) ^ q) = fun t : ℝ ↦ ((-2) * t + 2) ^ q by
      funext t; ring_nf]
    rw [intervalIntegral.integral_comp_mul_add (fun u : ℝ ↦ u ^ q) (by norm_num : (-2 : ℝ) ≠ 0) 2]
    rw [show (-2 : ℝ) * (1 / 2) + 2 = 1 by norm_num, show (-2 : ℝ) * 1 + 2 = 0 by norm_num,
      intervalIntegral.integral_symm, integral_rpow (Or.inl (by linarith)), one_rpow,
      zero_rpow hq1_ne]
    simp only [smul_eq_mul]
    field_simp [hq1_ne]
    ring
  rw [hleft, hright]
  field_simp [hq1_ne]
  ring

/-- Exact unit-interval integral of `Real.takagiT q`: for `q > 0`,
`∫ t in Icc 0 1, takagiT q t = 2 / (q + 1)`. -/
theorem integral_Icc_takagiT {q : ℝ} (hq : 0 < q) :
    (∫ t in Icc (0 : ℝ) 1, takagiT q t) = 2 / (q + 1) := by
  have hsum := hasSum_integral_Icc_takagiT_mul hq.le
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ)))
  simp only [mul_one] at hsum
  have hterm : (fun n : ℕ ↦ (∫ t in Icc (0 : ℝ) 1, (2 * distToInt ((2 : ℝ) ^ n * t)) ^ q) /
      (2 : ℝ) ^ n) = fun n : ℕ ↦ (1 / (q + 1)) * ((1 : ℝ) / 2) ^ n := by
    funext n
    rw [integral_Icc_two_mul_distToInt_rpow hq n, div_eq_mul_inv, one_div (2 : ℝ), inv_pow]
  rw [hterm] at hsum
  have hval : HasSum (fun n : ℕ ↦ (1 / (q + 1)) * ((1 : ℝ) / 2) ^ n) (2 / (q + 1)) := by
    have h := (summable_geometric_two.hasSum).mul_left (1 / (q + 1))
    rw [tsum_geometric_two] at h
    simpa only [one_div_mul_eq_div] using h
  exact hsum.unique hval

/-- Exact unit-interval integral of `Real.takagiS q`: for `q > 0`,
`∫ t in Icc 0 1, takagiS q t = 2 ^ q / (2 ^ (q + 1) - 2)`. -/
theorem integral_Icc_takagiS {q : ℝ} (hq : 0 < q) :
    (∫ t in Icc (0 : ℝ) 1, takagiS q t) = (2 : ℝ) ^ q / ((2 : ℝ) ^ (q + 1) - 2) := by
  have hsum := hasSum_integral_Icc_takagiS_mul hq
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ)))
  simp only [mul_one] at hsum
  have hdist : ∀ n : ℕ, (∫ t in Icc (0 : ℝ) 1, distToInt ((2 : ℝ) ^ n * t)) = 1 / 4 := by
    intro n
    have h1 := integral_Icc_two_mul_distToInt_rpow zero_lt_one n
    simp only [rpow_one, integral_const_mul] at h1
    linarith
  have hterm : (fun n : ℕ ↦ (∫ t in Icc (0 : ℝ) 1, distToInt ((2 : ℝ) ^ n * t)) /
      (2 : ℝ) ^ ((n : ℝ) * q - 1)) = fun n : ℕ ↦ (1 / 2 : ℝ) * ((2 : ℝ) ^ (-q)) ^ n := by
    funext n
    rw [hdist n, rpow_sub two_pos, rpow_one, div_div_eq_mul_div, div_eq_mul_inv,
      ← rpow_neg zero_le_two, ← rpow_mul_natCast zero_le_two]
    have hexp : -((n : ℝ) * q) = (-q) * (n : ℝ) := by ring
    rw [hexp]
    norm_num
  rw [hterm] at hsum
  have hgeom : Summable fun n : ℕ ↦ ((2 : ℝ) ^ (-q)) ^ n :=
    summable_geometric_of_lt_one (by positivity) (two_rpow_neg_lt_one hq)
  have hval : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * ((2 : ℝ) ^ (-q)) ^ n)
      ((2 : ℝ) ^ q / ((2 : ℝ) ^ (q + 1) - 2)) := by
    have h := hgeom.hasSum.mul_left (1 / 2 : ℝ)
    rw [tsum_two_rpow_neg_eq hq] at h
    convert h using 1
    rw [rpow_add two_pos, rpow_one]
    have h2q_gt : 1 < (2 : ℝ) ^ q := one_lt_rpow one_lt_two hq
    field_simp [(sub_pos.mpr h2q_gt).ne']
  exact hsum.unique hval

/-! ### Constant comparison and sharpness witnesses -/

private lemma strictConvexOn_two_rpow_two_sub_add :
    StrictConvexOn ℝ univ (fun q : ℝ ↦ (2 : ℝ) ^ (2 - q) + q - 3) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hne : (2 - x) * Real.log 2 ≠ (2 - y) * Real.log 2 := by
    intro h
    exact hxy (by nlinarith [mul_right_cancel₀ hlog.ne' h])
  have hexp := strictConvexOn_exp.2 (mem_univ ((2 - x) * Real.log 2))
    (mem_univ ((2 - y) * Real.log 2)) hne ha hb hab
  have hrpow : ∀ t : ℝ, (2 : ℝ) ^ (2 - t) = Real.exp ((2 - t) * Real.log 2) := fun t ↦ by
    rw [rpow_def_of_pos two_pos, mul_comm]
  simp only [smul_eq_mul] at hexp ⊢
  rw [hrpow, hrpow, hrpow]
  have hlin : (2 - (a * x + b * y)) * Real.log 2 =
      a * ((2 - x) * Real.log 2) + b * ((2 - y) * Real.log 2) := by
    have h2 : (2 : ℝ) = a * 2 + b * 2 := by linarith
    calc (2 - (a * x + b * y)) * Real.log 2
        = ((a * 2 + b * 2) - (a * x + b * y)) * Real.log 2 := by rw [← h2]
      _ = a * ((2 - x) * Real.log 2) + b * ((2 - y) * Real.log 2) := by ring
  rw [hlin]
  linarith

private lemma two_div_add_one_lt_iff_pos_aux {q : ℝ} (hq : 0 < q) :
    2 / (q + 1) < (2 : ℝ) ^ q / ((2 : ℝ) ^ (q + 1) - 2) ↔
      0 < (2 : ℝ) ^ (2 - q) + q - 3 := by
  have hq1 : 0 < q + 1 := by linarith
  have h2q : 0 < (2 : ℝ) ^ q := rpow_pos_of_pos two_pos q
  have hden : 0 < (2 : ℝ) ^ (q + 1) - 2 := by
    rw [rpow_add two_pos, rpow_one]
    linarith [one_lt_rpow one_lt_two hq]
  rw [div_lt_div_iff₀ hq1 hden, rpow_add two_pos, rpow_one]
  have hmul : (2 : ℝ) ^ (2 - q) * (2 : ℝ) ^ q = 4 := by
    rw [← rpow_add two_pos]
    norm_num
  constructor
  · intro h
    have h' : 0 < (4 - (3 - q) * (2 : ℝ) ^ q) := by linarith
    have h'' : 0 < ((2 : ℝ) ^ (2 - q) + q - 3) * (2 : ℝ) ^ q := by
      calc 0 < 4 - (3 - q) * (2 : ℝ) ^ q := h'
        _ = (2 : ℝ) ^ (2 - q) * (2 : ℝ) ^ q - (3 - q) * (2 : ℝ) ^ q := by rw [hmul]
        _ = ((2 : ℝ) ^ (2 - q) + q - 3) * (2 : ℝ) ^ q := by ring
    exact pos_of_mul_pos_left h'' h2q.le
  · intro h
    have h'' : 0 < ((2 : ℝ) ^ (2 - q) + q - 3) * (2 : ℝ) ^ q := mul_pos h h2q
    have h' : 0 < 4 - (3 - q) * (2 : ℝ) ^ q := by
      calc 0 < ((2 : ℝ) ^ (2 - q) + q - 3) * (2 : ℝ) ^ q := h''
        _ = (2 : ℝ) ^ (2 - q) * (2 : ℝ) ^ q - (3 - q) * (2 : ℝ) ^ q := by ring
        _ = 4 - (3 - q) * (2 : ℝ) ^ q := by rw [hmul]
    linarith

private lemma two_rpow_div_lt_iff_neg_aux {q : ℝ} (hq : 0 < q) :
    (2 : ℝ) ^ q / ((2 : ℝ) ^ (q + 1) - 2) < 2 / (q + 1) ↔
      (2 : ℝ) ^ (2 - q) + q - 3 < 0 := by
  have hq1 : 0 < q + 1 := by linarith
  have h2q : 0 < (2 : ℝ) ^ q := rpow_pos_of_pos two_pos q
  have hden : 0 < (2 : ℝ) ^ (q + 1) - 2 := by
    rw [rpow_add two_pos, rpow_one]
    linarith [one_lt_rpow one_lt_two hq]
  rw [div_lt_div_iff₀ hden hq1, rpow_add two_pos, rpow_one]
  have hmul : (2 : ℝ) ^ (2 - q) * (2 : ℝ) ^ q = 4 := by
    rw [← rpow_add two_pos]
    norm_num
  constructor
  · intro h
    have h'' : ((2 : ℝ) ^ (2 - q) + q - 3) * (2 : ℝ) ^ q < 0 := by
      calc ((2 : ℝ) ^ (2 - q) + q - 3) * (2 : ℝ) ^ q
          = (2 : ℝ) ^ (2 - q) * (2 : ℝ) ^ q - (3 - q) * (2 : ℝ) ^ q := by ring
        _ = 4 - (3 - q) * (2 : ℝ) ^ q := by rw [hmul]
        _ < 0 := by linarith
    exact neg_of_mul_neg_left h'' h2q.le
  · intro h
    have h'' : ((2 : ℝ) ^ (2 - q) + q - 3) * (2 : ℝ) ^ q < 0 := mul_neg_of_neg_of_pos h h2q
    have h' : 4 - (3 - q) * (2 : ℝ) ^ q < 0 := by
      calc 4 - (3 - q) * (2 : ℝ) ^ q
          = (2 : ℝ) ^ (2 - q) * (2 : ℝ) ^ q - (3 - q) * (2 : ℝ) ^ q := by rw [hmul]
        _ = ((2 : ℝ) ^ (2 - q) + q - 3) * (2 : ℝ) ^ q := by ring
        _ < 0 := h''
    linarith

/-- For `q ∈ (0, 1) ∪ (2, ∞)`, the `T_q` integral constant `2 / (q + 1)` is strictly smaller
than the `S_q` integral constant `2 ^ q / (2 ^ (q + 1) - 2)`. -/
theorem two_div_add_one_lt_two_rpow_div {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1 ∪ Ioi 2) :
    2 / (q + 1) < (2 : ℝ) ^ q / ((2 : ℝ) ^ (q + 1) - 2) := by
  have hconv := strictConvexOn_two_rpow_two_sub_add
  have h1 : (2 : ℝ) ^ (2 - (1 : ℝ)) + 1 - 3 = 0 := by norm_num
  have h2 : (2 : ℝ) ^ (2 - (2 : ℝ)) + 2 - 3 = 0 := by norm_num
  rcases hq with ⟨hq0, hq1⟩ | hq2
  · rw [two_div_add_one_lt_iff_pos_aux hq0]
    have ha : 0 < (1 : ℝ) / (2 - q) := div_pos zero_lt_one (by linarith)
    have hb : 0 < (1 - q) / (2 - q) := div_pos (by linarith) (by linarith)
    have hab : (1 : ℝ) / (2 - q) + (1 - q) / (2 - q) = 1 := by
      field_simp [(show 2 - q ≠ 0 by linarith)]
      ring
    have hpt := hconv.2 (mem_univ q) (mem_univ (2 : ℝ)) (by linarith) ha hb hab
    have hcomb : (1 : ℝ) / (2 - q) * q + (1 - q) / (2 - q) * 2 = 1 := by
      field_simp [(show 2 - q ≠ 0 by linarith)]
      ring
    simp only [smul_eq_mul] at hpt
    rw [hcomb, h1, h2, mul_zero, add_zero] at hpt
    exact pos_of_mul_pos_right hpt ha.le
  · rw [mem_Ioi] at hq2
    have hq0 : 0 < q := by linarith
    rw [two_div_add_one_lt_iff_pos_aux hq0]
    have ha : 0 < (q - 2) / (q - 1) := div_pos (by linarith) (by linarith)
    have hb : 0 < (1 : ℝ) / (q - 1) := div_pos zero_lt_one (by linarith)
    have hab : (q - 2) / (q - 1) + (1 : ℝ) / (q - 1) = 1 := by
      field_simp [(show q - 1 ≠ 0 by linarith)]
      ring
    have hpt := hconv.2 (mem_univ (1 : ℝ)) (mem_univ q) (by linarith) ha hb hab
    have hcomb : (q - 2) / (q - 1) * 1 + (1 : ℝ) / (q - 1) * q = 2 := by
      field_simp [(show q - 1 ≠ 0 by linarith)]
      ring
    simp only [smul_eq_mul] at hpt
    rw [hcomb, h1, h2, mul_zero, zero_add] at hpt
    exact pos_of_mul_pos_right hpt hb.le

/-- For `q ∈ (1, 2)`, the `S_q` integral constant `2 ^ q / (2 ^ (q + 1) - 2)` is strictly smaller
than the `T_q` integral constant `2 / (q + 1)`. -/
theorem two_rpow_div_lt_two_div_add_one {q : ℝ} (hq : q ∈ Ioo (1 : ℝ) 2) :
    (2 : ℝ) ^ q / ((2 : ℝ) ^ (q + 1) - 2) < 2 / (q + 1) := by
  have hq0 : 0 < q := by linarith [hq.1]
  rw [two_rpow_div_lt_iff_neg_aux hq0]
  have hconv := strictConvexOn_two_rpow_two_sub_add
  have h1 : (2 : ℝ) ^ (2 - (1 : ℝ)) + 1 - 3 = 0 := by norm_num
  have h2 : (2 : ℝ) ^ (2 - (2 : ℝ)) + 2 - 3 = 0 := by norm_num
  have hpt := hconv.2 (mem_univ (1 : ℝ)) (mem_univ (2 : ℝ)) (by norm_num)
    (by linarith [hq.2] : 0 < 2 - q) (by linarith [hq.1] : 0 < q - 1) (by ring)
  simp only [smul_eq_mul] at hpt
  rw [show (2 - q) * 1 + (q - 1) * 2 = q by ring, h1, h2] at hpt
  linarith

/-- For `q > 0`, the two integral constants `2 / (q + 1)` and `2 ^ q / (2 ^ (q + 1) - 2)` agree
if and only if `q = 1` or `q = 2`. -/
theorem two_div_add_one_eq_two_rpow_div_iff {q : ℝ} (hq : 0 < q) :
    2 / (q + 1) = (2 : ℝ) ^ q / ((2 : ℝ) ^ (q + 1) - 2) ↔ q = 1 ∨ q = 2 := by
  constructor
  · intro heq
    rcases lt_trichotomy q 1 with h1 | rfl | h1
    · exact absurd heq (ne_of_lt (two_div_add_one_lt_two_rpow_div (Or.inl ⟨hq, h1⟩)))
    · exact Or.inl rfl
    · rcases lt_trichotomy q 2 with h2 | rfl | h2
      · exact absurd heq.symm (ne_of_lt (two_rpow_div_lt_two_div_add_one ⟨h1, h2⟩))
      · exact Or.inr rfl
      · exact absurd heq (ne_of_lt (two_div_add_one_lt_two_rpow_div (Or.inr h2)))
  · rintro (rfl | rfl) <;> norm_num

/-- Sharpness of the coincidences at `q = 1` and `q = 2`: for every `q > 0` with `q ∉ {1, 2}`,
`Real.takagiT q ≠ Real.takagiS q`. -/
theorem takagiT_ne_takagiS {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (hq2 : q ≠ 2) :
    takagiT q ≠ takagiS q := by
  intro heq
  have hint : (∫ t in Icc (0 : ℝ) 1, takagiT q t) = ∫ t in Icc (0 : ℝ) 1, takagiS q t := by
    rw [heq]
  rw [integral_Icc_takagiT hq, integral_Icc_takagiS hq,
    two_div_add_one_eq_two_rpow_div_iff hq] at hint
  exact hint.elim hq1 hq2

/-- Concrete sharpness witness at `q = 3`: `Real.takagiT 3 ≠ Real.takagiS 3`. -/
theorem takagiT_three_ne_takagiS_three : takagiT 3 ≠ takagiS 3 :=
  takagiT_ne_takagiS (by norm_num) (by norm_num) (by norm_num)

end Real
