/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Partial Geometric Sums and Generalized Fibonacci Reciprocal Roots

This module develops the real-analysis theory of the partial geometric sums
`Real.geomSum n y = ∑ k ∈ Finset.Icc 1 n, y ^ k` and their unique positive unit-level roots
`Real.geomSumRoot n` (for `1 ≤ n`), whose reciprocals `(Real.geomSumRoot n)⁻¹` are the dominant
generalized Fibonacci ($n$-bonacci) constants solving `u ^ n = ∑ k ∈ Finset.range n, u ^ k`.

For every `n ≥ 1`, `Real.geomSum n` is continuous, differentiable, and strictly increasing on
`[0, ∞)` with `Real.geomSum n (1 / 2) = 1 - (1 / 2) ^ n < 1 ≤ n = Real.geomSum n 1`, yielding a
unique positive root `r = Real.geomSumRoot n ∈ (1 / 2, 1]` that cleanly characterizes the threshold
inequalities `Real.geomSum n y < 1 ↔ y < Real.geomSumRoot n` on `[0, ∞)`. Using the division-free
characteristic identity `(Real.geomSum n y - 1) * (y - 1) = y ^ (n + 1) - 2 * y + 1`, we obtain
`2 * Real.geomSumRoot n - 1 = (Real.geomSumRoot n) ^ (n + 1)`, strict antitonicity of
`Real.geomSumRoot` on `Set.Ici 1`, the explicit golden-ratio identification
`(Real.geomSumRoot 2)⁻¹ = Real.goldenRatio`, exponential convergence `Real.geomSumRoot n → 1 / 2`,
and the reciprocal $n$-bonacci characterization `(Real.geomSumRoot n)⁻¹ → 2`.

## Main declarations

* `Real.geomSum`: the partial geometric sum `∑ k ∈ Finset.Icc 1 n, y ^ k`.
* `Real.geomSum_succ_eq_mul`: the multiplicative recurrence
  `geomSum (n + 1) y = y * (1 + geomSum n y)`.
* `Real.geomSum_eq_div`, `Real.geomSum_sub_one_eq_div`: closed rational expressions for
  `geomSum n y` and `geomSum n y - 1` when `y ≠ 1`.
* `Real.strictMonoOn_geomSum`, `Real.hasDerivAt_geomSum`: strict monotonicity on `Set.Ici 0` and
  exact derivative of `geomSum n`.
* `Real.existsUnique_geomSum_eq_one`, `Real.existsUnique_geomSum_eq_one_Ioc`: existence and
  uniqueness of the unit-level root in `(0, ∞)` and `(1 / 2, 1]`.
* `Real.geomSumRoot`: the canonical positive root of `geomSum n y = 1` for `1 ≤ n` (totalized to
  `0` at `n = 0`).
* `Real.geomSum_lt_one_iff`, `Real.geomSum_le_one_iff`, `Real.one_lt_geomSum_iff`,
  `Real.one_le_geomSum_iff`: threshold equivalences comparing `geomSum n y` with `1` on `[0, ∞)`.
* `Real.geomSumRoot_one`, `Real.geomSumRoot_two`, `Real.inv_geomSumRoot_two`: exact values
  `geomSumRoot 1 = 1`, `geomSumRoot 2 = (√5 - 1) / 2`, and `(geomSumRoot 2)⁻¹ = Real.goldenRatio`.
* `Real.geomSumRoot_strictAnti`, `Real.geomSumRoot_pow_eq`, `Real.geomSumRoot_sub_half_eq`,
  `Real.tendsto_geomSumRoot_atTop`: strict antitonicity, closed characteristic equation, and
  exponential convergence to `1 / 2`.
* `Real.inv_geomSumRoot_pow_eq_sum`, `Real.eq_inv_geomSumRoot_iff`,
  `Real.tendsto_inv_geomSumRoot_atTop`: generalized Fibonacci ($n$-bonacci) reciprocal
  characterization and convergence to `2`.
* `Real.geomSumRoot_two_mem_Ioo_approx`, `Real.geomSumRoot_three_mem_Ioo_approx`,
  `Real.one_lt_geomSum_two_three_fourths`: concrete numerical brackets and negative sub-unit
  witness.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

/-! ### Partial geometric sums -/

section GeomSum

/-- The `n`-th partial geometric sum starting at exponent `1`, namely
`∑ k ∈ Finset.Icc 1 n, y ^ k`. -/
def geomSum (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, y ^ k

/-- Definitional expansion of `Real.geomSum`. -/
theorem geomSum_def (n : ℕ) (y : ℝ) :
    geomSum n y = ∑ k ∈ Finset.Icc 1 n, y ^ k := rfl

@[simp]
theorem geomSum_zero (y : ℝ) : geomSum 0 y = 0 := by
  simp [geomSum_def]

@[simp]
theorem geomSum_one (y : ℝ) : geomSum 1 y = y := by
  simp [geomSum_def]

/-- Additive step identity `geomSum (n + 1) y = geomSum n y + y ^ (n + 1)`. -/
theorem geomSum_succ (n : ℕ) (y : ℝ) :
    geomSum (n + 1) y = geomSum n y + y ^ (n + 1) := by
  simp only [geomSum_def]
  rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n))]

/-- Zero-indexed `Finset.range` representation `geomSum n y = ∑ k ∈ Finset.range n, y ^ (k + 1)`. -/
theorem geomSum_eq_sum_range (n : ℕ) (y : ℝ) :
    geomSum n y = ∑ k ∈ Finset.range n, y ^ (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [geomSum_succ, ih, Finset.sum_range_succ]

/-- Multiplicative recurrence `geomSum (n + 1) y = y * (1 + geomSum n y)`. -/
theorem geomSum_succ_eq_mul (n : ℕ) (y : ℝ) :
    geomSum (n + 1) y = y * (1 + geomSum n y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      geomSum (n + 1 + 1) y = geomSum (n + 1) y + y ^ (n + 1 + 1) := geomSum_succ (n + 1) y
      _ = y * (1 + geomSum n y) + y ^ (n + 1 + 1) := by rw [ih]
      _ = y * (1 + (geomSum n y + y ^ (n + 1))) := by ring
      _ = y * (1 + geomSum (n + 1) y) := by rw [geomSum_succ]

@[simp]
theorem geomSum_zero_arg (n : ℕ) : geomSum n 0 = 0 := by
  rw [geomSum_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
  exact zero_pow hk0

@[simp]
theorem geomSum_one_arg (n : ℕ) : geomSum n 1 = n := by
  simp [geomSum_def]

/-- Dyadic evaluation `geomSum n (1 / 2) = 1 - (1 / 2) ^ n`. -/
theorem geomSum_half (n : ℕ) :
    geomSum n (1 / 2) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [geomSum_succ, ih]
    ring

/-- Division-free closed form `geomSum n y * (1 - y) = y * (1 - y ^ n)`. -/
theorem geomSum_mul_one_sub (n : ℕ) (y : ℝ) :
    geomSum n y * (1 - y) = y * (1 - y ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [geomSum_succ, add_mul, ih]
    ring

/-- Closed rational expression for `geomSum n y` when `y ≠ 1`. -/
theorem geomSum_eq_div {n : ℕ} {y : ℝ} (hy : y ≠ 1) :
    geomSum n y = y * (1 - y ^ n) / (1 - y) := by
  have h1 : (1 : ℝ) - y ≠ 0 := sub_ne_zero.mpr hy.symm
  exact eq_div_of_mul_eq h1 (geomSum_mul_one_sub n y)

/-- Division-free characteristic identity
`(geomSum n y - 1) * (y - 1) = y ^ (n + 1) - 2 * y + 1`. -/
theorem geomSum_sub_one_mul (n : ℕ) (y : ℝ) :
    (geomSum n y - 1) * (y - 1) = y ^ (n + 1) - 2 * y + 1 := by
  have h := geomSum_mul_one_sub n y
  linear_combination -h

/-- Closed rational expression for `geomSum n y - 1` when `y ≠ 1`. -/
theorem geomSum_sub_one_eq_div {n : ℕ} {y : ℝ} (hy : y ≠ 1) :
    geomSum n y - 1 = (y ^ (n + 1) - 2 * y + 1) / (y - 1) := by
  have h1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy
  exact eq_div_of_mul_eq h1 (geomSum_sub_one_mul n y)

/-- `geomSum n y` is nonnegative for `0 ≤ y`. -/
theorem geomSum_nonneg {n : ℕ} {y : ℝ} (hy : 0 ≤ y) : 0 ≤ geomSum n y := by
  rw [geomSum_def]
  exact Finset.sum_nonneg fun k _ ↦ pow_nonneg hy k

/-- `geomSum n y` is strictly positive for `1 ≤ n` and `0 < y`. -/
theorem geomSum_pos {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) : 0 < geomSum n y := by
  rw [geomSum_def]
  exact Finset.sum_pos (fun k _ ↦ pow_pos hy k) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩

/-- Exact derivative of `geomSum n` at any `y : ℝ`. -/
theorem hasDerivAt_geomSum (n : ℕ) (y : ℝ) :
    HasDerivAt (geomSum n) (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * y ^ (k - 1)) y := by
  have h : geomSum n = fun x ↦ ∑ k ∈ Finset.Icc 1 n, x ^ k := rfl
  rw [h]
  exact HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_pow k y

/-- Every partial geometric sum `geomSum n` is continuous on `ℝ`. -/
theorem continuous_geomSum (n : ℕ) : Continuous (geomSum n) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_geomSum n y).continuousAt

/-- For `1 ≤ n`, `geomSum n` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_geomSum {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (geomSum n) (Set.Ici 0) := by
  intro x hx y _ hxy
  rw [geomSum_def, geomSum_def]
  refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩ fun k hk ↦ ?_
  have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
  exact pow_lt_pow_left₀ hxy hx hk0

/-- For `0 ≤ y`, `geomSum n y` is monotone in the summation index `n`. -/
theorem geomSum_mono_index {m n : ℕ} (hmn : m ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    geomSum m y ≤ geomSum n y := by
  rw [geomSum_def, geomSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
    fun k _ _ ↦ pow_nonneg hy k

/-- For `0 < y`, `geomSum n y` is strictly increasing in the summation index `n`. -/
theorem geomSum_strictMono_index {m n : ℕ} (hmn : m < n) {y : ℝ} (hy : 0 < y) :
    geomSum m y < geomSum n y := by
  calc
    geomSum m y < geomSum m y + y ^ (m + 1) := lt_add_of_pos_right _ (pow_pos hy (m + 1))
    _ = geomSum (m + 1) y := (geomSum_succ m y).symm
    _ ≤ geomSum n y := geomSum_mono_index hmn hy.le

end GeomSum

/-! ### Existence, uniqueness, and canonical unit-level root -/

section GeomSumRoot

/-- For every `1 ≤ n`, there exists a unique `y ∈ Set.Ioc (1 / 2) 1` with `geomSum n y = 1`. -/
theorem existsUnique_geomSum_eq_one_Ioc {n : ℕ} (hn : 1 ≤ n) :
    ∃! y : ℝ, y ∈ Set.Ioc (1 / 2 : ℝ) 1 ∧ geomSum n y = 1 := by
  have hhalf_lt : geomSum n (1 / 2) < 1 := by
    rw [geomSum_half]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
  have hone_ge : (1 : ℝ) ≤ geomSum n 1 := by
    rw [geomSum_one_arg]
    exact_mod_cast hn
  have hmem : (1 : ℝ) ∈ Set.Icc (geomSum n (1 / 2)) (geomSum n 1) :=
    ⟨hhalf_lt.le, hone_ge⟩
  obtain ⟨y, hy_Icc, hy_eq⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) (continuous_geomSum n).continuousOn hmem
  have hy_gt : (1 / 2 : ℝ) < y := by
    refine lt_of_le_of_ne hy_Icc.1 ?_
    intro heq
    rw [heq, hy_eq] at hhalf_lt
    exact lt_irrefl 1 hhalf_lt
  refine ⟨y, ⟨⟨hy_gt, hy_Icc.2⟩, hy_eq⟩, fun z ⟨hz_Ioc, hz_eq⟩ ↦ ?_⟩
  have h_inj := (strictMonoOn_geomSum hn).injOn
  exact h_inj (Set.mem_Ici.mpr (by linarith [hz_Ioc.1])) (Set.mem_Ici.mpr (by linarith))
    (hz_eq.trans hy_eq.symm)

/-- For every `1 ≤ n`, there exists a unique positive real number `y` with `geomSum n y = 1`. -/
theorem existsUnique_geomSum_eq_one {n : ℕ} (hn : 1 ≤ n) :
    ∃! y : ℝ, 0 < y ∧ geomSum n y = 1 := by
  obtain ⟨y, ⟨hy_Ioc, hy_eq⟩, _⟩ := existsUnique_geomSum_eq_one_Ioc hn
  have hy_pos : 0 < y := by linarith [hy_Ioc.1]
  refine ⟨y, ⟨hy_pos, hy_eq⟩, fun z ⟨hz_pos, hz_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_geomSum hn).injOn hz_pos.le hy_pos.le (hz_eq.trans hy_eq.symm)

/-- For `1 ≤ n`, the unique positive real root `y` of `geomSum n y = 1` (i.e.
`∑ k ∈ Finset.Icc 1 n, y ^ k = 1`), totalized to `0` at `n = 0`. -/
noncomputable def geomSumRoot (n : ℕ) : ℝ :=
  if h : 1 ≤ n then Classical.choose (existsUnique_geomSum_eq_one h).exists else 0

/-- For `1 ≤ n`, `geomSumRoot n` is strictly positive. -/
theorem geomSumRoot_pos {n : ℕ} (hn : 1 ≤ n) : 0 < geomSumRoot n := by
  simp only [geomSumRoot, hn, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_geomSum_eq_one hn).exists).1

/-- For `1 ≤ n`, `geomSumRoot n` satisfies the unit-level equation
`geomSum n (geomSumRoot n) = 1`. -/
theorem geomSum_geomSumRoot {n : ℕ} (hn : 1 ≤ n) :
    geomSum n (geomSumRoot n) = 1 := by
  simp only [geomSumRoot, hn, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_geomSum_eq_one hn).exists).2

/-- Uniqueness characterization: for `1 ≤ n` and `0 < y`, `y = geomSumRoot n` if and only if
`geomSum n y = 1`. -/
theorem eq_geomSumRoot_iff {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) :
    y = geomSumRoot n ↔ geomSum n y = 1 := by
  constructor
  · rintro rfl
    exact geomSum_geomSumRoot hn
  · intro h
    exact (existsUnique_geomSum_eq_one hn).unique ⟨hy, h⟩
      ⟨geomSumRoot_pos hn, geomSum_geomSumRoot hn⟩

/-- Strict lower threshold equivalence: for `1 ≤ n` and `0 ≤ y`,
`geomSum n y < 1 ↔ y < geomSumRoot n`. -/
theorem geomSum_lt_one_iff {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    geomSum n y < 1 ↔ y < geomSumRoot n := by
  rw [← geomSum_geomSumRoot hn]
  exact (strictMonoOn_geomSum hn).lt_iff_lt hy (geomSumRoot_pos hn).le

/-- Non-strict lower threshold equivalence: for `1 ≤ n` and `0 ≤ y`,
`geomSum n y ≤ 1 ↔ y ≤ geomSumRoot n`. -/
theorem geomSum_le_one_iff {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    geomSum n y ≤ 1 ↔ y ≤ geomSumRoot n := by
  rw [← geomSum_geomSumRoot hn]
  exact (strictMonoOn_geomSum hn).le_iff_le hy (geomSumRoot_pos hn).le

/-- Strict upper threshold equivalence: for `1 ≤ n` and `0 ≤ y`,
`1 < geomSum n y ↔ geomSumRoot n < y`. -/
theorem one_lt_geomSum_iff {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    1 < geomSum n y ↔ geomSumRoot n < y := by
  rw [← geomSum_geomSumRoot hn]
  exact (strictMonoOn_geomSum hn).lt_iff_lt (geomSumRoot_pos hn).le hy

/-- Non-strict upper threshold equivalence: for `1 ≤ n` and `0 ≤ y`,
`1 ≤ geomSum n y ↔ geomSumRoot n ≤ y`. -/
theorem one_le_geomSum_iff {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    1 ≤ geomSum n y ↔ geomSumRoot n ≤ y := by
  rw [← geomSum_geomSumRoot hn]
  exact (strictMonoOn_geomSum hn).le_iff_le (geomSumRoot_pos hn).le hy

@[simp]
theorem geomSumRoot_one : geomSumRoot 1 = 1 :=
  ((eq_geomSumRoot_iff le_rfl one_pos).mpr (by simp)).symm

/-- Exact value of the quadratic root: `geomSumRoot 2 = (√5 - 1) / 2`. -/
theorem geomSumRoot_two : geomSumRoot 2 = (Real.sqrt 5 - 1) / 2 := by
  have hsqrt : (1 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hpos : 0 < (Real.sqrt 5 - 1) / 2 := by linarith
  refine ((eq_geomSumRoot_iff (by omega) hpos).mpr ?_).symm
  rw [geomSum_succ, geomSum_one]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  nlinarith [hsq]

/-- The quadratic root `geomSumRoot 2` is the reciprocal of the golden ratio. -/
theorem geomSumRoot_two_eq_inv_goldenRatio :
    geomSumRoot 2 = Real.goldenRatio⁻¹ := by
  rw [geomSumRoot_two, Real.inv_goldenRatio, Real.goldenConj]
  ring

/-- The reciprocal of `geomSumRoot 2` equals `Real.goldenRatio`. -/
theorem inv_geomSumRoot_two : (geomSumRoot 2)⁻¹ = Real.goldenRatio := by
  rw [geomSumRoot_two_eq_inv_goldenRatio, inv_inv]

/-- Lower bound `(1 / 2 : ℝ) < geomSumRoot n` for every `1 ≤ n`. -/
theorem half_lt_geomSumRoot {n : ℕ} (hn : 1 ≤ n) : (1 / 2 : ℝ) < geomSumRoot n := by
  refine (geomSum_lt_one_iff hn (by norm_num)).mp ?_
  rw [geomSum_half]
  linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]

/-- Upper bound `geomSumRoot n ≤ 1` for every `1 ≤ n`. -/
theorem geomSumRoot_le_one {n : ℕ} (hn : 1 ≤ n) : geomSumRoot n ≤ 1 := by
  refine (one_le_geomSum_iff hn zero_le_one).mp ?_
  rw [geomSum_one_arg]
  exact_mod_cast hn

/-- Strict upper bound `geomSumRoot n < 1` for every `2 ≤ n`. -/
theorem geomSumRoot_lt_one {n : ℕ} (hn : 2 ≤ n) : geomSumRoot n < 1 := by
  refine (one_lt_geomSum_iff (by omega) zero_le_one).mp ?_
  rw [geomSum_one_arg]
  exact_mod_cast hn

/-- For every `1 ≤ n`, `geomSumRoot n ∈ Set.Ioc (1 / 2) 1`. -/
theorem geomSumRoot_mem_Ioc {n : ℕ} (hn : 1 ≤ n) :
    geomSumRoot n ∈ Set.Ioc (1 / 2 : ℝ) 1 :=
  ⟨half_lt_geomSumRoot hn, geomSumRoot_le_one hn⟩

/-- For every `2 ≤ n`, `geomSumRoot n ∈ Set.Ioo (1 / 2) 1`. -/
theorem geomSumRoot_mem_Ioo {n : ℕ} (hn : 2 ≤ n) :
    geomSumRoot n ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
  ⟨half_lt_geomSumRoot (by omega), geomSumRoot_lt_one hn⟩

/-- Strict single-step decrease `geomSumRoot (n + 1) < geomSumRoot n` for every `1 ≤ n`. -/
theorem geomSumRoot_succ_lt {n : ℕ} (hn : 1 ≤ n) :
    geomSumRoot (n + 1) < geomSumRoot n := by
  refine (one_lt_geomSum_iff (by omega) (geomSumRoot_pos hn).le).mp ?_
  rw [geomSum_succ, geomSum_geomSumRoot hn]
  exact lt_add_of_pos_right 1 (pow_pos (geomSumRoot_pos hn) (n + 1))

/-- The root sequence `geomSumRoot` is strictly antitone on `Set.Ici 1`. -/
theorem geomSumRoot_strictAnti : StrictAntiOn geomSumRoot (Set.Ici 1) := by
  intro m hm n _ hmn
  have hm1 : 1 ≤ m := hm
  have hn1 : 1 ≤ n := hm1.trans hmn.le
  refine (one_lt_geomSum_iff hn1 (geomSumRoot_pos hm1).le).mp ?_
  rw [← geomSum_geomSumRoot hm1]
  exact geomSum_strictMono_index hmn (geomSumRoot_pos hm1)

/-- Closed characteristic equation `2 * geomSumRoot n - 1 = (geomSumRoot n) ^ (n + 1)` for
all `1 ≤ n`. -/
theorem geomSumRoot_pow_eq {n : ℕ} (hn : 1 ≤ n) :
    2 * geomSumRoot n - 1 = (geomSumRoot n) ^ (n + 1) := by
  have h := geomSum_sub_one_mul n (geomSumRoot n)
  rw [geomSum_geomSumRoot hn] at h
  linarith

/-- Exact gap above `1 / 2`: `geomSumRoot n - 1 / 2 = (geomSumRoot n) ^ (n + 1) / 2` for
all `1 ≤ n`. -/
theorem geomSumRoot_sub_half_eq {n : ℕ} (hn : 1 ≤ n) :
    geomSumRoot n - 1 / 2 = (geomSumRoot n) ^ (n + 1) / 2 := by
  linarith [geomSumRoot_pow_eq hn]

/-- Quantitative exponential upper bound on the gap `geomSumRoot n - 1 / 2` for `2 ≤ n`. -/
theorem geomSumRoot_sub_half_le {n : ℕ} (hn : 2 ≤ n) :
    geomSumRoot n - 1 / 2 ≤ (geomSumRoot 2) ^ (n + 1) / 2 := by
  have hn1 : 1 ≤ n := by omega
  rw [geomSumRoot_sub_half_eq hn1]
  have hle : geomSumRoot n ≤ geomSumRoot 2 :=
    geomSumRoot_strictAnti.antitoneOn (Set.mem_Ici.mpr (by omega)) hn1 hn
  have hpow : (geomSumRoot n) ^ (n + 1) ≤ (geomSumRoot 2) ^ (n + 1) :=
    pow_le_pow_left₀ (geomSumRoot_pos hn1).le hle (n + 1)
  linarith

/-- The root sequence `geomSumRoot n` converges to `1 / 2` as `n → ∞`. -/
theorem tendsto_geomSumRoot_atTop :
    Filter.Tendsto geomSumRoot Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (geomSumRoot 2) ^ (n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (geomSumRoot_pos (by omega)).le
      (geomSumRoot_lt_one le_rfl)).comp (tendsto_add_atTop_nat 1)
  have hupper : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + (geomSumRoot 2) ^ (n + 1) / 2)
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have h := (hpow.div_const (2 : ℝ)).const_add (1 / 2 : ℝ)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (half_lt_geomSumRoot hn).le⟩
  · refine Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
    linarith [geomSumRoot_sub_half_le hn]

end GeomSumRoot

/-! ### Generalized Fibonacci ($n$-bonacci) reciprocal characterization -/

section NBonacci

private lemma inv_pow_mul_sum_range_eq_geomSum (n : ℕ) {u : ℝ} (hu : u ≠ 0) :
    u⁻¹ ^ n * (∑ k ∈ Finset.range n, u ^ k) = geomSum n u⁻¹ := by
  rw [geomSum_eq_sum_range, Finset.mul_sum]
  calc
    ∑ k ∈ Finset.range n, u⁻¹ ^ n * u ^ k
        = ∑ k ∈ Finset.range n, u⁻¹ ^ (n - k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := (Finset.mem_range.mp hk).le
          have hsplit : n = (n - k) + k := (Nat.sub_add_cancel hkn).symm
          conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hu, one_pow,
            mul_one]
    _ = ∑ k ∈ Finset.range n, u⁻¹ ^ (n - 1 - k + 1) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk' : k < n := Finset.mem_range.mp hk
          congr 1
          omega
    _ = ∑ k ∈ Finset.range n, u⁻¹ ^ (k + 1) :=
          Finset.sum_range_reflect (fun k ↦ u⁻¹ ^ (k + 1)) n

/-- Uniqueness characterization of the generalized Fibonacci ($n$-bonacci) constant: for `1 ≤ n`
and `0 < u`, `u = (geomSumRoot n)⁻¹` if and only if `u ^ n = ∑ k ∈ Finset.range n, u ^ k`. -/
theorem eq_inv_geomSumRoot_iff {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u) :
    u = (geomSumRoot n)⁻¹ ↔ u ^ n = ∑ k ∈ Finset.range n, u ^ k := by
  have hu_ne : u ≠ 0 := hu.ne'
  have hpow_ne : u ^ n ≠ 0 := pow_ne_zero n hu_ne
  have hinv_eq : u = (geomSumRoot n)⁻¹ ↔ u⁻¹ = geomSumRoot n := by
    constructor
    · rintro rfl
      exact inv_inv _
    · intro h
      rw [← h, inv_inv]
  rw [hinv_eq, eq_geomSumRoot_iff hn (inv_pos.mpr hu),
    ← inv_pow_mul_sum_range_eq_geomSum n hu_ne, inv_pow]
  constructor
  · intro h
    have hmul := congrArg (fun x ↦ u ^ n * x) h
    rw [← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul, mul_one] at hmul
    exact hmul.symm
  · intro h
    rw [← h, inv_mul_cancel₀ hpow_ne]

/-- For every `1 ≤ n`, the reciprocal `u = (geomSumRoot n)⁻¹` solves the generalized Fibonacci
($n$-bonacci) characteristic equation `u ^ n = ∑ k ∈ Finset.range n, u ^ k`. -/
theorem inv_geomSumRoot_pow_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    (geomSumRoot n)⁻¹ ^ n = ∑ k ∈ Finset.range n, (geomSumRoot n)⁻¹ ^ k :=
  (eq_inv_geomSumRoot_iff hn (inv_pos.mpr (geomSumRoot_pos hn))).mp rfl

/-- Lower bound `1 ≤ (geomSumRoot n)⁻¹` for every `1 ≤ n`. -/
theorem one_le_inv_geomSumRoot {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (geomSumRoot n)⁻¹ :=
  one_le_inv₀ (geomSumRoot_pos hn) |>.mpr (geomSumRoot_le_one hn)

/-- Strict lower bound `1 < (geomSumRoot n)⁻¹` for every `2 ≤ n`. -/
theorem one_lt_inv_geomSumRoot {n : ℕ} (hn : 2 ≤ n) : 1 < (geomSumRoot n)⁻¹ :=
  one_lt_inv₀ (geomSumRoot_pos (by omega)) |>.mpr (geomSumRoot_lt_one hn)

/-- Strict upper bound `(geomSumRoot n)⁻¹ < 2` for every `1 ≤ n`. -/
theorem inv_geomSumRoot_lt_two {n : ℕ} (hn : 1 ≤ n) : (geomSumRoot n)⁻¹ < 2 := by
  rw [inv_lt_comm₀ (geomSumRoot_pos hn) two_pos]
  simpa [one_div] using half_lt_geomSumRoot hn

/-- For every `1 ≤ n`, `(geomSumRoot n)⁻¹ ∈ Set.Ico 1 2`. -/
theorem inv_geomSumRoot_mem_Ico {n : ℕ} (hn : 1 ≤ n) :
    (geomSumRoot n)⁻¹ ∈ Set.Ico (1 : ℝ) 2 :=
  ⟨one_le_inv_geomSumRoot hn, inv_geomSumRoot_lt_two hn⟩

/-- The reciprocal sequence `fun n ↦ (geomSumRoot n)⁻¹` is strictly increasing on `Set.Ici 1`. -/
theorem inv_geomSumRoot_strictMono :
    StrictMonoOn (fun n ↦ (geomSumRoot n)⁻¹) (Set.Ici 1) := by
  intro m hm n hn hmn
  exact inv_strictAnti₀ (geomSumRoot_pos hn) (geomSumRoot_strictAnti hm hn hmn)

/-- The generalized Fibonacci constant sequence `(geomSumRoot n)⁻¹` converges to `2` as `n → ∞`. -/
theorem tendsto_inv_geomSumRoot_atTop :
    Filter.Tendsto (fun n ↦ (geomSumRoot n)⁻¹) Filter.atTop (nhds (2 : ℝ)) := by
  have h := tendsto_geomSumRoot_atTop.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
  simpa using h

end NBonacci

/-! ### Nontrivial numerical and sharpness witnesses -/

section Witnesses

/-- Numerical bracket `0.618 < geomSumRoot 2 < 0.619` for the quadratic (golden-ratio reciprocal)
root. -/
theorem geomSumRoot_two_mem_Ioo_approx :
    (618 / 1000 : ℝ) < geomSumRoot 2 ∧ geomSumRoot 2 < (619 / 1000 : ℝ) := by
  constructor
  · refine (geomSum_lt_one_iff (by omega) (by norm_num)).mp ?_
    rw [geomSum_succ, geomSum_one]
    norm_num
  · refine (one_lt_geomSum_iff (by omega) (by norm_num)).mp ?_
    rw [geomSum_succ, geomSum_one]
    norm_num

/-- Numerical bracket `0.543 < geomSumRoot 3 < 0.544` for the cubic (tribonacci reciprocal)
root. -/
theorem geomSumRoot_three_mem_Ioo_approx :
    (543 / 1000 : ℝ) < geomSumRoot 3 ∧ geomSumRoot 3 < (544 / 1000 : ℝ) := by
  constructor
  · refine (geomSum_lt_one_iff (by omega) (by norm_num)).mp ?_
    rw [geomSum_succ, geomSum_succ, geomSum_one]
    norm_num
  · refine (one_lt_geomSum_iff (by omega) (by norm_num)).mp ?_
    rw [geomSum_succ, geomSum_succ, geomSum_one]
    norm_num

/-- Negative sub-unit witness: `3 / 4 < 1`, yet `geomSum 2 (3 / 4) > 1`. -/
theorem one_lt_geomSum_two_three_fourths :
    1 < geomSum 2 (3 / 4) ∧ (3 / 4 : ℝ) < 1 := by
  refine ⟨?_, by norm_num⟩
  rw [geomSum_succ, geomSum_one]
  norm_num

end Witnesses

end Real
