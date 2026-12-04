module

public import PaperLib.Order.Partition.KernelPartition
public import PaperLib.Probability.Distributions.BinomialMoments
public import PaperLib.Probability.Distributions.NoncentralLimit
public import PaperLib.Probability.Moments.Central

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# Factorial Moments, Partition Sums, and Shape Parameters of Binomial Laws

This module develops falling-factorial moments, Stirling and kernel-partition moment expansions,
recursive raw-moment identities, explicit low-order raw and central moments, and exact skewness
and Pearson kurtosis formulas for the real-cast binomial distribution `Bin(ℝ, n, p)`:

1. **Integrability and falling-factorial moments**:
   `Bin(ℝ, n, p)` is finitely supported on `{0, ..., n}`, hence belongs to `L^q` for every finite
   exponent `q : ℝ≥0` (`ProbabilityTheory.memLp_id_map_cast_binomial`), and its `k`-th
   falling-factorial moment equals `(n.descFactorial k : ℝ) * (p : ℝ) ^ k`
   (`ProbabilityTheory.factorialMoment_id_map_cast_binomial`).
2. **Stirling, kernel-partition, and recursive moment identities**:
   Stirling second-kind expansion
   (`ProbabilityTheory.moment_id_map_cast_binomial_eq_sum_stirlingSecond`), fiberwise sum over
   `Finpartition (Finset.univ : Finset (Fin k))`
   (`ProbabilityTheory.moment_id_map_cast_binomial_eq_sum_finpartition`), and Pascal-type degree
   recurrence from `Bin(ℝ, n, p)` to `Bin(ℝ, n + 1, p)`
   (`ProbabilityTheory.moment_id_map_cast_binomial_recurrence`).
3. **Explicit low-order raw and central moments**:
   closed-form expressions for the first four raw moments
   (`ProbabilityTheory.moment_id_map_cast_binomial_one`,
   `ProbabilityTheory.moment_id_map_cast_binomial_two`,
   `ProbabilityTheory.moment_id_map_cast_binomial_three`,
   `ProbabilityTheory.moment_id_map_cast_binomial_four`) and second through fourth central moments
   (`ProbabilityTheory.centralMoment_id_map_cast_binomial_two`,
   `ProbabilityTheory.centralMoment_id_map_cast_binomial_three`,
   `ProbabilityTheory.centralMoment_id_map_cast_binomial_four`).
4. **Skewness, Pearson kurtosis, and non-vacuity witness**:
   exact formulas for `skewness id Bin(ℝ, n, p)` and
   `centralMoment id 4 Bin(ℝ, n, p) / variance id Bin(ℝ, n, p) ^ 2` (plus excess kurtosis) for
   non-degenerate parameters `1 ≤ n` and `0 < (p : ℝ) < 1`, together with a concrete witness on
   `Bin(ℝ, 4, 1 / 3)` (`ProbabilityTheory.exists_binomial_skewness_kurtosis_witness`).

## Main declarations

- `ProbabilityTheory.memLp_id_map_cast_binomial`
- `ProbabilityTheory.factorialMoment_id_map_cast_binomial`
- `ProbabilityTheory.moment_id_map_cast_binomial_eq_sum_stirlingSecond`
- `ProbabilityTheory.moment_id_map_cast_binomial_eq_sum_finpartition`
- `ProbabilityTheory.moment_id_map_cast_binomial_recurrence`
- `ProbabilityTheory.moment_id_map_cast_binomial_one`
- `ProbabilityTheory.moment_id_map_cast_binomial_two`
- `ProbabilityTheory.moment_id_map_cast_binomial_three`
- `ProbabilityTheory.moment_id_map_cast_binomial_four`
- `ProbabilityTheory.centralMoment_id_map_cast_binomial_two`
- `ProbabilityTheory.centralMoment_id_map_cast_binomial_three`
- `ProbabilityTheory.centralMoment_id_map_cast_binomial_four`
- `ProbabilityTheory.skewness_id_map_cast_binomial`
- `ProbabilityTheory.centralMoment_four_div_variance_sq_binomial`
- `ProbabilityTheory.centralMoment_four_div_variance_sq_binomial_sub_three`
- `ProbabilityTheory.exists_binomial_skewness_kurtosis_witness`
-/

public section

open Finset MeasureTheory
open scoped NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### Private probability-measure and falling-factorial helpers -/

private lemma isProbabilityMeasure_map_cast_binomial (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure Bin(ℝ, n, p) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

private lemma descFactorial_succ_eq_mul_pred (m k : ℕ) :
    m.descFactorial (k + 1) = m * (m - 1).descFactorial k := by
  cases m with
  | zero => simp
  | succ m => exact Nat.succ_descFactorial_succ m k

private lemma natCast_descFactorial_succ (n k : ℕ) :
    (n.descFactorial (k + 1) : ℝ) = ((n : ℝ) - (k : ℝ)) * (n.descFactorial k : ℝ) := by
  rcases le_or_gt k n with h | h
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h]
  · have h1 : n < k + 1 := Nat.lt_succ_of_lt h
    rw [Nat.descFactorial_of_lt h, Nat.descFactorial_of_lt h1]
    simp

private lemma natCast_descFactorial_two (n : ℕ) :
    (n.descFactorial 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rw [natCast_descFactorial_succ, Nat.descFactorial_one, Nat.cast_one]
  ring

private lemma natCast_descFactorial_three (n : ℕ) :
    (n.descFactorial 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  rw [natCast_descFactorial_succ, natCast_descFactorial_two]
  push_cast
  ring

private lemma natCast_descFactorial_four (n : ℕ) :
    (n.descFactorial 4 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
  rw [natCast_descFactorial_succ, natCast_descFactorial_three]
  push_cast
  ring

/-! ### `L^q` membership and falling-factorial moments -/

/-- Every finite-order `L^q` norm (`q : ℝ≥0`) of the identity coordinate on `Bin(ℝ, n, p)` is
finite, since `Bin(n, p)` is almost surely bounded by `n`. -/
theorem memLp_id_map_cast_binomial (n : ℕ) (p : unitInterval) (q : ℝ≥0) :
    MemLp (id : ℝ → ℝ) q Bin(ℝ, n, p) := by
  let _ : IsProbabilityMeasure Bin(ℝ, n, p) := isProbabilityMeasure_map_cast_binomial n p
  refine MemLp.of_bound aestronglyMeasurable_id (n : ℝ) ?_
  have hle : ∀ᵐ k : ℕ ∂Bin(n, p), k ≤ n :=
    ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, p)))
  simp only [id_eq]
  rw [ae_map_iff Measurable.of_discrete.aemeasurable
    (measurableSet_le measurable_norm measurable_const)]
  filter_upwards [hle] with k hk
  simpa [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] using
    (Nat.cast_le (α := ℝ)).mpr hk

/-- **Falling-factorial moments of `Bin(ℝ, n, p)`**: for all `n, k : ℕ` and `p : unitInterval`,
`factorialMoment id k Bin(ℝ, n, p) = (n.descFactorial k : ℝ) * (p : ℝ) ^ k`. -/
@[simp, grind =]
theorem factorialMoment_id_map_cast_binomial (n : ℕ) (p : unitInterval) (k : ℕ) :
    factorialMoment id k Bin(ℝ, n, p) = (n.descFactorial k : ℝ) * (p : ℝ) ^ k := by
  rw [factorialMoment_def]
  simp only [id_eq]
  rw [integral_map Measurable.of_discrete.aemeasurable
    (descPochhammer ℝ k).continuous.aestronglyMeasurable]
  simp_rw [descPochhammer_eval_eq_descFactorial]
  induction k generalizing n with
  | zero =>
    simp
  | succ k ih =>
    cases n with
    | zero =>
      rw [binomial_zero, integral_dirac]
      simp
    | succ n =>
      have hstep : (fun m : ℕ ↦ (m.descFactorial (k + 1) : ℝ)) =
          fun m : ℕ ↦ (m : ℝ) * ((m - 1).descFactorial k : ℝ) := by
        funext m
        exact_mod_cast descFactorial_succ_eq_mul_pred m k
      rw [hstep, integral_mul_binomial]
      simp only [Nat.add_sub_cancel]
      rw [ih n, Nat.succ_descFactorial_succ, Nat.cast_mul, pow_succ']
      ring

/-! ### Stirling, kernel-partition, and recursive raw-moment expansions -/

/-- **Stirling second-kind expansion of binomial raw moments**:
`moment id k Bin(ℝ, n, p) = ∑ j ≤ k, S(k, j) * (n.descFactorial j * p ^ j)`. -/
theorem moment_id_map_cast_binomial_eq_sum_stirlingSecond (n : ℕ) (p : unitInterval) (k : ℕ) :
    moment id k Bin(ℝ, n, p) =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.stirlingSecond k j : ℝ) * ((n.descFactorial j : ℝ) * (p : ℝ) ^ j) := by
  rw [moment_eq_sum_stirlingSecond_factorialMoment fun j _ ↦ integrable_map_cast_binomial _]
  simp_rw [factorialMoment_id_map_cast_binomial]

/-- **Kernel-partition expansion of binomial raw moments**:
`moment id k Bin(ℝ, n, p)` equals the sum over all set partitions `π` of `Fin k` of
`(n.descFactorial #π.parts : ℝ) * (p : ℝ) ^ #π.parts`. -/
theorem moment_id_map_cast_binomial_eq_sum_finpartition (n : ℕ) (p : unitInterval) (k : ℕ) :
    moment id k Bin(ℝ, n, p) =
      ∑ π : Finpartition (Finset.univ : Finset (Fin k)),
        (n.descFactorial #π.parts : ℝ) * (p : ℝ) ^ #π.parts := by
  have hsum := Finpartition.sum_comp_card_parts_mul (ι := Fin k)
    fun j ↦ (n.descFactorial j : ℝ) * (p : ℝ) ^ j
  simp only [Fintype.card_fin] at hsum
  rw [moment_id_map_cast_binomial_eq_sum_stirlingSecond, hsum]

/-- **Pascal-type raw-moment recurrence for binomial distributions**:
`moment id (k + 1) Bin(ℝ, n + 1, p) = (n + 1) * p * ∑ j ≤ k, C(k, j) * moment id j Bin(ℝ, n, p)`.
-/
theorem moment_id_map_cast_binomial_recurrence (n : ℕ) (p : unitInterval) (k : ℕ) :
    moment id (k + 1) Bin(ℝ, n + 1, p) =
      ((n + 1 : ℕ) : ℝ) * (p : ℝ) *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * moment id j Bin(ℝ, n, p) := by
  have hmap (m ℓ : ℕ) :
      moment id ℓ Bin(ℝ, m, p) = ∫ j : ℕ, (j : ℝ) ^ ℓ ∂Bin(m, p) := by
    rw [moment_def, integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
    simp only [Pi.pow_apply, id_eq]
  rw [hmap (n + 1) (k + 1), integral_pow_succ_binomial]
  have hexp : (fun m : ℕ ↦ ((m : ℝ) + 1) ^ k) =
      fun m : ℕ ↦ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (m : ℝ) ^ j := by
    funext m
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [one_pow, mul_one, mul_comm]
  rw [hexp, integral_finsetSum (Finset.range (k + 1)) fun j _ ↦ integrable_binomial _]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, hmap n j]

/-! ### Explicit low-order raw and central moments -/

/-- Exact first raw moment (mean) of `Bin(ℝ, n, p)`: `n * p`. -/
theorem moment_id_map_cast_binomial_one (n : ℕ) (p : unitInterval) :
    moment id 1 Bin(ℝ, n, p) = (n : ℝ) * (p : ℝ) := by
  rw [← factorialMoment_one, factorialMoment_id_map_cast_binomial, Nat.descFactorial_one, pow_one]

/-- Exact second raw moment of `Bin(ℝ, n, p)`: `n * p * (1 - p) + (n * p) ^ 2`. -/
theorem moment_id_map_cast_binomial_two (n : ℕ) (p : unitInterval) :
    moment id 2 Bin(ℝ, n, p) = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + ((n : ℝ) * (p : ℝ)) ^ 2 := by
  rw [moment_id_map_cast_binomial_eq_sum_stirlingSecond]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [Nat.descFactorial_zero, Nat.descFactorial_one, natCast_descFactorial_two]
  norm_num [Nat.stirlingSecond]
  ring

/-- Exact third raw moment of `Bin(ℝ, n, p)`:
`n * (n - 1) * (n - 2) * p ^ 3 + 3 * n * (n - 1) * p ^ 2 + n * p`. -/
theorem moment_id_map_cast_binomial_three (n : ℕ) (p : unitInterval) :
    moment id 3 Bin(ℝ, n, p) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (p : ℝ) ^ 3 +
        3 * (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 + (n : ℝ) * (p : ℝ) := by
  rw [moment_id_map_cast_binomial_eq_sum_stirlingSecond]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  rw [Nat.descFactorial_zero, Nat.descFactorial_one, natCast_descFactorial_two,
    natCast_descFactorial_three]
  norm_num [Nat.stirlingSecond]
  ring

/-- Exact fourth raw moment of `Bin(ℝ, n, p)`:
`n * (n - 1) * (n - 2) * (n - 3) * p ^ 4 + 6 * n * (n - 1) * (n - 2) * p ^ 3 +
7 * n * (n - 1) * p ^ 2 + n * p`. -/
theorem moment_id_map_cast_binomial_four (n : ℕ) (p : unitInterval) :
    moment id 4 Bin(ℝ, n, p) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (p : ℝ) ^ 4 +
        6 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (p : ℝ) ^ 3 +
        7 * (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 + (n : ℝ) * (p : ℝ) := by
  rw [moment_id_map_cast_binomial_eq_sum_stirlingSecond]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  rw [Nat.descFactorial_zero, Nat.descFactorial_one, natCast_descFactorial_two,
    natCast_descFactorial_three, natCast_descFactorial_four]
  norm_num [Nat.stirlingSecond]
  ring

/-- Exact second central moment (variance) of `Bin(ℝ, n, p)`: `n * p * (1 - p)`. -/
theorem centralMoment_id_map_cast_binomial_two (n : ℕ) (p : unitInterval) :
    centralMoment id 2 Bin(ℝ, n, p) = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  let _ : IsProbabilityMeasure Bin(ℝ, n, p) := isProbabilityMeasure_map_cast_binomial n p
  have hLp : MemLp (id : ℝ → ℝ) 2 Bin(ℝ, n, p) := by
    simpa only [ENNReal.coe_ofNat] using memLp_id_map_cast_binomial n p 2
  rw [centralMoment_two_eq hLp, moment_id_map_cast_binomial_two, moment_id_map_cast_binomial_one]
  ring

/-- Exact third central moment of `Bin(ℝ, n, p)`: `n * p * (1 - p) * (1 - 2 * p)`. -/
theorem centralMoment_id_map_cast_binomial_three (n : ℕ) (p : unitInterval) :
    centralMoment id 3 Bin(ℝ, n, p) =
      (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * (1 - 2 * (p : ℝ)) := by
  let _ : IsProbabilityMeasure Bin(ℝ, n, p) := isProbabilityMeasure_map_cast_binomial n p
  have hLp : MemLp (id : ℝ → ℝ) 3 Bin(ℝ, n, p) := by
    simpa only [ENNReal.coe_ofNat] using memLp_id_map_cast_binomial n p 3
  rw [centralMoment_three_eq hLp, moment_id_map_cast_binomial_three,
    moment_id_map_cast_binomial_two, moment_id_map_cast_binomial_one]
  ring

/-- Exact fourth central moment of `Bin(ℝ, n, p)`:
`n * p * (1 - p) * (1 + (3 * n - 6) * p * (1 - p))`. -/
theorem centralMoment_id_map_cast_binomial_four (n : ℕ) (p : unitInterval) :
    centralMoment id 4 Bin(ℝ, n, p) =
      (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * (1 + (3 * (n : ℝ) - 6) * (p : ℝ) * (1 - (p : ℝ))) := by
  let _ : IsProbabilityMeasure Bin(ℝ, n, p) := isProbabilityMeasure_map_cast_binomial n p
  have hLp : MemLp (id : ℝ → ℝ) 4 Bin(ℝ, n, p) := by
    simpa only [ENNReal.coe_ofNat] using memLp_id_map_cast_binomial n p 4
  rw [centralMoment_four_eq hLp, moment_id_map_cast_binomial_four,
    moment_id_map_cast_binomial_three, moment_id_map_cast_binomial_two,
    moment_id_map_cast_binomial_one]
  ring

/-! ### Skewness, Pearson kurtosis, and non-vacuity witness -/

/-- Exact skewness of `Bin(ℝ, n, p)` for non-degenerate parameters `1 ≤ n` and `0 < p < 1`:
`(1 - 2 * p) / √(n * p * (1 - p))`. -/
theorem skewness_id_map_cast_binomial {n : ℕ} {p : unitInterval} (hn : 1 ≤ n)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    skewness id Bin(ℝ, n, p) =
      (1 - 2 * (p : ℝ)) / Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  let v : ℝ := (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  have hv_pos : 0 < v := mul_pos (mul_pos hn_pos hp0) h1p_pos
  have hvar : variance id Bin(ℝ, n, p) = v := by
    rw [← centralMoment_two_eq_variance aemeasurable_id, centralMoment_id_map_cast_binomial_two]
  have hrpow : v ^ (3 / 2 : ℝ) = v * Real.sqrt v := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hv_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [skewness_def, centralMoment_id_map_cast_binomial_three, hvar, hrpow]
  change (v * (1 - 2 * (p : ℝ))) / (v * Real.sqrt v) = _
  exact mul_div_mul_left _ _ hv_pos.ne'

/-- Exact Pearson kurtosis of `Bin(ℝ, n, p)` for non-degenerate parameters `1 ≤ n` and
`0 < p < 1`: `3 + (1 - 6 * p * (1 - p)) / (n * p * (1 - p))`. -/
theorem centralMoment_four_div_variance_sq_binomial {n : ℕ} {p : unitInterval} (hn : 1 ≤ n)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    centralMoment id 4 Bin(ℝ, n, p) / variance id Bin(ℝ, n, p) ^ 2 =
      3 + (1 - 6 * (p : ℝ) * (1 - (p : ℝ))) / ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  let v : ℝ := (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  have hv_pos : 0 < v := mul_pos (mul_pos hn_pos hp0) h1p_pos
  have hvar : variance id Bin(ℝ, n, p) = v := by
    rw [← centralMoment_two_eq_variance aemeasurable_id, centralMoment_id_map_cast_binomial_two]
  rw [centralMoment_id_map_cast_binomial_four, hvar]
  change (v * (1 + (3 * (n : ℝ) - 6) * (p : ℝ) * (1 - (p : ℝ)))) / v ^ 2 =
    3 + (1 - 6 * (p : ℝ) * (1 - (p : ℝ))) / v
  field_simp [hv_pos.ne']
  dsimp only [v]
  ring

/-- Exact excess kurtosis of `Bin(ℝ, n, p)` for non-degenerate parameters `1 ≤ n` and `0 < p < 1`:
`(1 - 6 * p * (1 - p)) / (n * p * (1 - p))`. -/
theorem centralMoment_four_div_variance_sq_binomial_sub_three {n : ℕ} {p : unitInterval}
    (hn : 1 ≤ n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    centralMoment id 4 Bin(ℝ, n, p) / variance id Bin(ℝ, n, p) ^ 2 - 3 =
      (1 - 6 * (p : ℝ) * (1 - (p : ℝ))) / ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  rw [centralMoment_four_div_variance_sq_binomial hn hp0 hp1]
  ring

/-- Non-vacuity witness on `Bin(ℝ, 4, 1 / 3)`: the variance `8 / 9` is strictly positive, the
skewness equals `1 / (2 * √2)`, and the Pearson kurtosis equals `21 / 8 ≠ 3`. -/
theorem exists_binomial_skewness_kurtosis_witness :
    ∃ p : unitInterval, (p : ℝ) = 1 / 3 ∧
      0 < variance id Bin(ℝ, 4, p) ∧
      skewness id Bin(ℝ, 4, p) = 1 / (2 * Real.sqrt 2) ∧
      centralMoment id 4 Bin(ℝ, 4, p) / variance id Bin(ℝ, 4, p) ^ 2 = 21 / 8 ∧
      centralMoment id 4 Bin(ℝ, 4, p) / variance id Bin(ℝ, 4, p) ^ 2 ≠ 3 := by
  let p : unitInterval := ⟨1 / 3, by norm_num⟩
  have hp_val : (p : ℝ) = 1 / 3 := rfl
  have hp0 : 0 < (p : ℝ) := by norm_num [hp_val]
  have hp1 : (p : ℝ) < 1 := by norm_num [hp_val]
  have hn : 1 ≤ (4 : ℕ) := by decide
  have hvar_pos : 0 < variance id Bin(ℝ, 4, p) := by
    rw [← centralMoment_two_eq_variance aemeasurable_id, centralMoment_id_map_cast_binomial_two]
    norm_num [hp_val]
  have hskew : skewness id Bin(ℝ, 4, p) = 1 / (2 * Real.sqrt 2) := by
    rw [skewness_id_map_cast_binomial hn hp0 hp1, hp_val]
    have hnum : ((4 : ℕ) : ℝ) * (1 / 3) * (1 - 1 / 3) = (2 / 3 : ℝ) ^ 2 * 2 := by norm_num
    rw [hnum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hsq2]
    norm_num
  have hkurt : centralMoment id 4 Bin(ℝ, 4, p) / variance id Bin(ℝ, 4, p) ^ 2 = 21 / 8 := by
    rw [centralMoment_four_div_variance_sq_binomial hn hp0 hp1, hp_val]
    norm_num
  refine ⟨p, hp_val, hvar_pos, hskew, hkurt, ?_⟩
  rw [hkurt]
  norm_num

end ProbabilityTheory
