module

public import PaperLib.Probability.Distributions.FourParamBeta
public import PaperLib.Probability.Distributions.NoncentralLimit
public import PaperLib.Probability.Moments.Central
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.BetaBinomial.Basic

import PaperLib.Probability.Distributions.PoissonFactorialLimit
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.BetaBinomial.Moments

/-!
# Beta--Binomial Falling-Factorial Moments, Third Central Moment, and Skewness

This module develops closed-form combinatorial and higher-moment identities for the Euler Beta
function and the Beta--Binomial distribution `TauCeti.Probability.betaBinomialMeasure`:

1. **Pascal recurrence and Chu--Vandermonde Beta identity**:
   - `ProbabilityTheory.beta_add_one_right_add_add_one_left`:
     `beta a (b + 1) + beta (a + 1) b = beta a b`.
   - `ProbabilityTheory.sum_choose_mul_beta_eq`:
     `∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) * beta (s + a) (n - s + b) = beta a b`.
2. **Exact falling-factorial moments of `betaBinomialMeasure n a b`**:
   - `ProbabilityTheory.factorialMoment_natCast_betaBinomialMeasure` and
     `ProbabilityTheory.factorialMoment_natCast_betaBinomialMeasure_eq_prod`, together with
     pushforward versions on `(betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)` and explicit
     order `1, 2, 3, 4` formulas valid for all `n : ℕ`.
3. **Third raw/central moments and `ProbabilityTheory.skewness`**:
   - `ProbabilityTheory.skewness_id_betaMeasure_eq_betaSkewness` and
     `ProbabilityTheory.skewness_id_betaMeasure`: bridging `ProbabilityTheory.skewness` on
     `betaMeasure a b` to `ProbabilityTheory.betaSkewness` from `FourParamBeta`.
   - `ProbabilityTheory.integral_cube_id_map_cast_betaBinomialMeasure`,
     `ProbabilityTheory.centralMoment_three_id_map_cast_betaBinomialMeasure`,
     `ProbabilityTheory.skewness_id_map_cast_betaBinomialMeasure`, and `HasLaw` bridges.
4. **Symmetry vanishing and concrete witness**:
   - `ProbabilityTheory.skewness_id_map_cast_betaBinomialMeasure_self` at `a = b`, and
     `ProbabilityTheory.betaBinomial_one_one_two_skewness_witness` at `n = 1, a = 1, b = 2`.

All results use only standard Lean axioms.

## Main declarations

- `ProbabilityTheory.beta_add_one_right_add_add_one_left`,
  `ProbabilityTheory.sum_choose_mul_beta_eq`
- `ProbabilityTheory.factorialMoment_natCast_betaBinomialMeasure`,
  `ProbabilityTheory.factorialMoment_natCast_betaBinomialMeasure_eq_prod`,
  `ProbabilityTheory.factorialMoment_id_map_cast_betaBinomialMeasure`,
  `ProbabilityTheory.factorialMoment_id_map_cast_betaBinomialMeasure_eq_prod`,
  `ProbabilityTheory.factorialMoment_natCast_betaBinomialMeasure_one`,
  `ProbabilityTheory.factorialMoment_natCast_betaBinomialMeasure_two`,
  `ProbabilityTheory.factorialMoment_natCast_betaBinomialMeasure_three`,
  `ProbabilityTheory.factorialMoment_natCast_betaBinomialMeasure_four`
- `ProbabilityTheory.skewness_id_betaMeasure_eq_betaSkewness`,
  `ProbabilityTheory.skewness_id_betaMeasure`,
  `ProbabilityTheory.integral_cube_id_map_cast_betaBinomialMeasure`,
  `ProbabilityTheory.integral_cube_of_hasLaw_betaBinomialMeasure`,
  `ProbabilityTheory.centralMoment_three_id_map_cast_betaBinomialMeasure`,
  `ProbabilityTheory.skewness_id_map_cast_betaBinomialMeasure`,
  `ProbabilityTheory.factorialMoment_of_hasLaw_betaBinomialMeasure`,
  `ProbabilityTheory.centralMoment_three_of_hasLaw_betaBinomialMeasure`,
  `ProbabilityTheory.skewness_of_hasLaw_betaBinomialMeasure`
- `ProbabilityTheory.skewness_id_map_cast_betaBinomialMeasure_self`,
  `ProbabilityTheory.betaBinomial_one_one_two_skewness_witness`
-/

public section

open Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Pascal recurrence and Chu--Vandermonde Beta identity -/

section BetaChuVandermonde

/-- Pascal recurrence for Euler's Beta function:
`beta a (b + 1) + beta (a + 1) b = beta a b` for `0 < a` and `0 < b`. -/
theorem beta_add_one_right_add_add_one_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    beta a (b + 1) + beta (a + 1) b = beta a b := by
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hba : b + a ≠ 0 := by rw [add_comm]; exact hab
  have hr : beta a (b + 1) = b / (a + b) * beta a b := by
    rw [beta_comm a (b + 1), beta_add_one_left hb.ne' hba, beta_comm b a, add_comm b a]
  have hl : beta (a + 1) b = a / (a + b) * beta a b := beta_add_one_left ha.ne' hab
  rw [hr, hl]
  field_simp
  ring

/-- Discrete Chu--Vandermonde / binomial-weighted Beta summation identity: for all `n : ℕ` and
`0 < a, 0 < b`, `∑ s ∈ range (n + 1), (n.choose s : ℝ) * beta (s + a) (n - s + b) = beta a b`. -/
theorem sum_choose_mul_beta_eq (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) * beta (s + a) (n - s + b) = beta a b := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
          ((n + 1).choose (k + 1) : ℝ) * beta ((k + 1 : ℕ) + a) ((n + 1 : ℕ) - (k + 1 : ℕ) + b) =
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * beta ((k : ℝ) + (a + 1)) (n - k + b)) +
        (∑ k ∈ Finset.range (n + 1),
          (n.choose (k + 1) : ℝ) * beta ((k + 1 : ℕ) + a) (n - k + b)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ]
      push_cast
      have harg1 : (k : ℝ) + 1 + a = (k : ℝ) + (a + 1) := by ring
      have harg2 : (n : ℝ) + 1 - ((k : ℝ) + 1) + b = (n : ℝ) - (k : ℝ) + b := by ring
      rw [harg1, harg2, add_mul]
    have hfirst :
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * beta ((k : ℝ) + (a + 1)) (n - k + b) =
          beta (a + 1) b :=
      ih (by positivity) hb
    have hsecond :
        (∑ k ∈ Finset.range (n + 1),
          (n.choose (k + 1) : ℝ) * beta ((k + 1 : ℕ) + a) (n - k + b)) +
          ((n + 1).choose 0 : ℝ) * beta ((0 : ℕ) + a) ((n + 1 : ℕ) - (0 : ℕ) + b) =
        ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) * beta (s + a) (n - s + (b + 1)) := by
      rw [Finset.sum_range_succ _ n, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero,
        Nat.choose_zero_right, Nat.cast_one, one_mul, Finset.sum_range_succ' _ n]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have harg : (n : ℝ) - (k : ℝ) + b = (n : ℝ) - ((k + 1 : ℕ) : ℝ) + (b + 1) := by
          push_cast; ring
        rw [harg]
      · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, zero_add,
          sub_zero, Nat.cast_add]
        ring_nf
    have hsecond_val :
        ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) * beta (s + a) (n - s + (b + 1)) =
          beta a (b + 1) :=
      ih ha (by positivity)
    rw [hsplit, add_assoc, hfirst, hsecond, hsecond_val, add_comm,
      beta_add_one_right_add_add_one_left ha hb]

end BetaChuVandermonde

/-! ### 2. Falling-factorial moments of `betaBinomialMeasure n a b` -/

section FactorialMoments

private lemma beta_add_natCast_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    beta (a + k) b / beta a b = ∏ i ∈ Finset.range k, (a + i) / (a + b + i) := by
  induction k with
  | zero => simp [(beta_pos ha hb).ne']
  | succ k ih =>
    have hstep : beta (a + (k + 1 : ℕ)) b = (a + k) / (a + b + k) * beta (a + k) b := by
      have ha1 : a + (k + 1 : ℕ) = (a + k) + 1 := by push_cast; ring
      have hab1 : a + k + b = a + b + k := by ring
      rw [ha1, beta_add_one_left (by positivity) (by positivity), hab1]
    rw [Finset.prod_range_succ, hstep, mul_div_assoc, ih, mul_comm]

/-- Exact `k`-th falling-factorial moment of `betaBinomialMeasure n a b` in Beta-function form,
valid for all `n, k : ℕ` and `0 < a, 0 < b`. -/
theorem factorialMoment_natCast_betaBinomialMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n k : ℕ) :
    factorialMoment (Nat.cast : ℕ → ℝ) k (betaBinomialMeasure n a b) =
      (n.descFactorial k : ℝ) * beta (a + k) b / beta a b := by
  rw [show (Nat.cast : ℕ → ℝ) = fun m : ℕ ↦ (m : ℝ) from rfl, factorialMoment_natCast,
    integral_betaBinomialMeasure_eq_integral ha hb n]
  have hbin (p : ℝ) :
      ∫ m : ℕ, (m.descFactorial k : ℝ) ∂binomial n (Set.projIcc 0 1 zero_le_one p) =
        (n.descFactorial k : ℝ) * (Set.projIcc 0 1 zero_le_one p : ℝ) ^ k := by
    rw [← factorialMoment_natCast, factorialMoment_natCast_binomial]
  simp_rw [hbin]
  have hae :
      (fun p : ℝ ↦ (n.descFactorial k : ℝ) * (Set.projIcc 0 1 zero_le_one p : ℝ) ^ k) =ᵐ[
          betaMeasure a b]
        fun p : ℝ ↦ (n.descFactorial k : ℝ) * p ^ k := by
    filter_upwards [ae_mem_Ioo_betaMeasure a b] with p hp
    rw [Set.projIcc_of_mem zero_le_one ⟨hp.1.le, hp.2.le⟩]
  rw [integral_congr_ae hae, integral_const_mul]
  have hbeta_pow : ∫ p : ℝ, p ^ k ∂betaMeasure a b = beta (a + k) b / beta a b := by
    have hak : 0 < a + (k : ℝ) := by positivity
    simpa only [Real.rpow_natCast, Real.rpow_zero, mul_one, add_zero] using
      integral_rpow_mul_one_sub_rpow_betaMeasure (q := (k : ℝ)) (s := 0)
        ha hb hak (by simpa using hb)
  rw [hbeta_pow, mul_div_assoc']

/-- Exact `k`-th falling-factorial moment of `betaBinomialMeasure n a b` in finite-product form,
valid for all `n, k : ℕ` and `0 < a, 0 < b`. -/
theorem factorialMoment_natCast_betaBinomialMeasure_eq_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n k : ℕ) :
    factorialMoment (Nat.cast : ℕ → ℝ) k (betaBinomialMeasure n a b) =
      (n.descFactorial k : ℝ) * ∏ i ∈ Finset.range k, (a + i) / (a + b + i) := by
  rw [factorialMoment_natCast_betaBinomialMeasure ha hb n k, mul_div_assoc,
    beta_add_natCast_div ha hb k]

/-- Exact `k`-th falling-factorial moment of the real-cast pushforward
`(betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)` in Beta-function form. -/
theorem factorialMoment_id_map_cast_betaBinomialMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n k : ℕ) :
    factorialMoment id k ((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) =
      (n.descFactorial k : ℝ) * beta (a + k) b / beta a b := by
  have hid :
      IdentDistrib id (Nat.cast : ℕ → ℝ)
        ((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) (betaBinomialMeasure n a b) :=
    HasLaw.id.identDistrib (hasLaw_map Measurable.of_discrete.aemeasurable)
  rw [factorialMoment_identDistrib hid k, factorialMoment_natCast_betaBinomialMeasure ha hb n k]

/-- Exact `k`-th falling-factorial moment of `(betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)`
in finite-product form. -/
theorem factorialMoment_id_map_cast_betaBinomialMeasure_eq_prod {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (n k : ℕ) :
    factorialMoment id k ((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) =
      (n.descFactorial k : ℝ) * ∏ i ∈ Finset.range k, (a + i) / (a + b + i) := by
  rw [factorialMoment_id_map_cast_betaBinomialMeasure ha hb n k, mul_div_assoc,
    beta_add_natCast_div ha hb k]

private lemma descFactorial_cast_eq_prod (n k : ℕ) :
    (n.descFactorial k : ℝ) = ∏ i ∈ Finset.range k, ((n : ℝ) - i) := by
  rw [← descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_prod_range]

/-- First falling-factorial moment of `betaBinomialMeasure n a b` for all `n : ℕ`. -/
theorem factorialMoment_natCast_betaBinomialMeasure_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) :
    factorialMoment (Nat.cast : ℕ → ℝ) 1 (betaBinomialMeasure n a b) = (n : ℝ) * a / (a + b) := by
  rw [factorialMoment_natCast_betaBinomialMeasure_eq_prod ha hb n 1, descFactorial_cast_eq_prod]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, sub_zero, add_zero,
    one_mul]
  ring

/-- Second falling-factorial moment of `betaBinomialMeasure n a b` for all `n : ℕ`. -/
theorem factorialMoment_natCast_betaBinomialMeasure_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) :
    factorialMoment (Nat.cast : ℕ → ℝ) 2 (betaBinomialMeasure n a b) =
      (n : ℝ) * ((n : ℝ) - 1) * a * (a + 1) / ((a + b) * (a + b + 1)) := by
  rw [factorialMoment_natCast_betaBinomialMeasure_eq_prod ha hb n 2, descFactorial_cast_eq_prod]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one,
    sub_zero, add_zero, one_mul]
  have hab : a + b ≠ 0 := by positivity
  have hab1 : a + b + 1 ≠ 0 := by positivity
  field_simp

/-- Third falling-factorial moment of `betaBinomialMeasure n a b` for all `n : ℕ`. -/
theorem factorialMoment_natCast_betaBinomialMeasure_three {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) :
    factorialMoment (Nat.cast : ℕ → ℝ) 3 (betaBinomialMeasure n a b) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * a * (a + 1) * (a + 2) /
        ((a + b) * (a + b + 1) * (a + b + 2)) := by
  rw [factorialMoment_natCast_betaBinomialMeasure_eq_prod ha hb n 3, descFactorial_cast_eq_prod]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, sub_zero, add_zero, one_mul]
  have hab : a + b ≠ 0 := by positivity
  have hab1 : a + b + 1 ≠ 0 := by positivity
  have hab2 : a + b + 2 ≠ 0 := by positivity
  field_simp

/-- Fourth falling-factorial moment of `betaBinomialMeasure n a b` for all `n : ℕ`. -/
theorem factorialMoment_natCast_betaBinomialMeasure_four {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) :
    factorialMoment (Nat.cast : ℕ → ℝ) 4 (betaBinomialMeasure n a b) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * a * (a + 1) * (a + 2) * (a + 3) /
        ((a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by
  rw [factorialMoment_natCast_betaBinomialMeasure_eq_prod ha hb n 4, descFactorial_cast_eq_prod]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, sub_zero, add_zero, one_mul]
  have hab : a + b ≠ 0 := by positivity
  have hab1 : a + b + 1 ≠ 0 := by positivity
  have hab2 : a + b + 2 ≠ 0 := by positivity
  have hab3 : a + b + 3 ≠ 0 := by positivity
  field_simp

end FactorialMoments

/-! ### 3. Third raw/central moments, Beta skewness bridge, and `HasLaw` transfers -/

section ThirdMomentAndSkewness

private lemma rpow_three_halves_eq_sqrt_pow_three {v : ℝ} (hv : 0 ≤ v) :
    v ^ (3 / 2 : ℝ) = (√v) ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (v ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hv]
  norm_num

/-- Bridge between `ProbabilityTheory.skewness` on `betaMeasure a b` and `betaSkewness a b` from
`PaperLib.Probability.Distributions.FourParamBeta`. -/
theorem skewness_id_betaMeasure_eq_betaSkewness {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    skewness id (betaMeasure a b) = betaSkewness a b := by
  rw [skewness_def, rpow_three_halves_eq_sqrt_pow_three (variance_nonneg id (betaMeasure a b))]
  exact centralMoment_three_div_sqrt_variance_cube_betaMeasure ha hb

/-- Exact closed-form skewness of `betaMeasure a b` for `0 < a` and `0 < b`. -/
theorem skewness_id_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    skewness id (betaMeasure a b) = 2 * (b - a) * √(a + b + 1) / ((a + b + 2) * √(a * b)) := by
  rw [skewness_id_betaMeasure_eq_betaSkewness ha hb, betaSkewness_def]

private lemma memLp_id_map_cast_betaBinomialMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    (p : ℝ≥0∞) : MemLp (id : ℝ → ℝ) p ((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) := by
  let _ := isProbabilityMeasure_betaBinomialMeasure ha hb n
  have _ : IsProbabilityMeasure ((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  refine MemLp.of_bound aestronglyMeasurable_id (n : ℝ) ?_
  simp only [id_eq]
  rw [ae_map_iff Measurable.of_discrete.aemeasurable
    (measurableSet_le measurable_norm measurable_const)]
  filter_upwards [ae_le_betaBinomialMeasure n a b] with k hk
  simpa [Real.norm_of_nonneg (Nat.cast_nonneg k)] using hk

/-- Exact third raw moment of the real-cast pushforward
`(betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)`. -/
theorem integral_cube_id_map_cast_betaBinomialMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) :
    ∫ x : ℝ, x ^ 3 ∂((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) =
      (n : ℝ) * a / (a + b) +
        3 * ((n : ℝ) * ((n : ℝ) - 1) * a * (a + 1) / ((a + b) * (a + b + 1))) +
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * a * (a + 1) * (a + 2) /
          ((a + b) * (a + b + 1) * (a + b + 2)) := by
  have hpow :
      ∀ k ≤ 3, Integrable (fun x : ℝ ↦ (id x) ^ k)
        ((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) :=
    fun k _ ↦ integrable_map_cast_betaBinomialMeasure _ n a b
  have hmom := moment_eq_sum_stirlingSecond_factorialMoment hpow
  rw [moment_def] at hmom
  simp only [Pi.pow_apply, id_eq] at hmom
  have hid :
      ∀ k, factorialMoment id k ((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) =
        factorialMoment (Nat.cast : ℕ → ℝ) k (betaBinomialMeasure n a b) := by
    intro k
    exact factorialMoment_identDistrib
      (HasLaw.id.identDistrib (hasLaw_map Measurable.of_discrete.aemeasurable)) k
  rw [hmom]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hid, Nat.stirlingSecond]
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul]
  rw [factorialMoment_natCast_betaBinomialMeasure_one ha hb n,
    factorialMoment_natCast_betaBinomialMeasure_two ha hb n,
    factorialMoment_natCast_betaBinomialMeasure_three ha hb n]
  ring

/-- Exact third central moment of `(betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)` for
`0 < a`, `0 < b`, and all `n : ℕ`. -/
theorem centralMoment_three_id_map_cast_betaBinomialMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) :
    centralMoment id 3 ((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) =
      (n : ℝ) * a * b * (a + b + n) * (b - a) * (2 * n + a + b) /
        ((a + b) ^ 3 * (a + b + 1) * (a + b + 2)) := by
  let _ := isProbabilityMeasure_betaBinomialMeasure ha hb n
  have _ : IsProbabilityMeasure ((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hmem : MemLp (id : ℝ → ℝ) 3 ((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) :=
    memLp_id_map_cast_betaBinomialMeasure ha hb n 3
  rw [centralMoment_three_eq hmem, moment_one, moment_def, moment_def]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_id_map_cast_betaBinomialMeasure ha hb n,
    integral_sq_id_map_cast_betaBinomialMeasure ha hb n,
    integral_cube_id_map_cast_betaBinomialMeasure ha hb n]
  have hab : a + b ≠ 0 := by positivity
  have hab1 : a + b + 1 ≠ 0 := by positivity
  have hab2 : a + b + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Exact skewness of `(betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)` for `0 < a`, `0 < b`,
and `1 ≤ n`. -/
theorem skewness_id_map_cast_betaBinomialMeasure {a b : ℝ} {n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : 1 ≤ n) :
    skewness id ((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) =
      (2 * (n : ℝ) + a + b) * (b - a) / (a + b + 2) *
        √((a + b + 1) / ((n : ℝ) * a * b * ((n : ℝ) + a + b))) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hvar_eq :
      variance id ((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) =
        (n : ℝ) * a * b * ((n : ℝ) + a + b) / ((a + b) ^ 2 * (a + b + 1)) := by
    rw [variance_id_map_cast_betaBinomialMeasure ha hb n]
    have hab : a + b ≠ 0 := by positivity
    have hab1 : a + b + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hvar_pos : 0 < variance id ((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) := by
    rw [hvar_eq]; positivity
  rw [skewness_def, rpow_three_halves_eq_sqrt_pow_three hvar_pos.le,
    centralMoment_three_id_map_cast_betaBinomialMeasure ha hb n, hvar_eq]
  have hsqrt :
      √((n : ℝ) * a * b * ((n : ℝ) + a + b) / ((a + b) ^ 2 * (a + b + 1))) =
        √((n : ℝ) * a * b * ((n : ℝ) + a + b)) / ((a + b) * √(a + b + 1)) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsqrt_rhs :
      √((a + b + 1) / ((n : ℝ) * a * b * ((n : ℝ) + a + b))) =
        √(a + b + 1) / √((n : ℝ) * a * b * ((n : ℝ) + a + b)) :=
    Real.sqrt_div (by positivity) _
  rw [hsqrt, hsqrt_rhs, pow_succ]
  have hab : a + b ≠ 0 := by positivity
  have hab1 : a + b + 1 ≠ 0 := by positivity
  have hab2 : a + b + 2 ≠ 0 := by positivity
  have hn_ab_pos : 0 < (n : ℝ) * a * b * ((n : ℝ) + a + b) := by positivity
  have hsq1 :
      √((n : ℝ) * a * b * ((n : ℝ) + a + b)) ^ 2 = (n : ℝ) * a * b * ((n : ℝ) + a + b) :=
    Real.sq_sqrt hn_ab_pos.le
  have hsq2 : √(a + b + 1) ^ 2 = a + b + 1 := Real.sq_sqrt (by positivity)
  have hne1 : √((n : ℝ) * a * b * ((n : ℝ) + a + b)) ≠ 0 := (Real.sqrt_pos.mpr hn_ab_pos).ne'
  have hne2 : √(a + b + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp
  rw [hsq1, hsq2]
  ring

private lemma centralMoment_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {ν : Measure ℝ} (hX : HasLaw X ν P) (k : ℕ) :
    centralMoment X k P = centralMoment id k ν := by
  have hmean : ∫ ω, X ω ∂P = ∫ y, y ∂ν := hX.integral_eq
  have hid := hX.identDistrib HasLaw.id
  have hm : Measurable (fun y : ℝ ↦ (y - ∫ z, z ∂ν) ^ k) :=
    (measurable_id.sub_const _).pow_const k
  simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, id_eq, hmean]
  exact (hid.comp hm).integral_eq

/-- Falling-factorial moment of a natural-valued Beta--Binomial random variable, after real
casting. -/
theorem factorialMoment_of_hasLaw_betaBinomialMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {a b : ℝ} {n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hX : HasLaw X (betaBinomialMeasure n a b) P) (k : ℕ) :
    factorialMoment (fun ω ↦ (X ω : ℝ)) k P =
      (n.descFactorial k : ℝ) * beta (a + k) b / beta a b := by
  have hcast :
      HasLaw (fun ω ↦ (X ω : ℝ)) ((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map Measurable.of_discrete.aemeasurable).comp hX
  rw [factorialMoment_identDistrib (hcast.identDistrib HasLaw.id) k,
    factorialMoment_id_map_cast_betaBinomialMeasure ha hb n k]

/-- Third raw moment of a natural-valued Beta--Binomial random variable, after real casting. -/
theorem integral_cube_of_hasLaw_betaBinomialMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {a b : ℝ} {n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hX : HasLaw X (betaBinomialMeasure n a b) P) :
    ∫ ω, (X ω : ℝ) ^ 3 ∂P =
      (n : ℝ) * a / (a + b) +
        3 * ((n : ℝ) * ((n : ℝ) - 1) * a * (a + 1) / ((a + b) * (a + b + 1))) +
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * a * (a + 1) * (a + 2) /
          ((a + b) * (a + b + 1) * (a + b + 2)) := by
  have hcast :
      HasLaw (fun ω ↦ (X ω : ℝ)) ((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map Measurable.of_discrete.aemeasurable).comp hX
  have hid := hcast.identDistrib HasLaw.id
  have hpow : ∫ ω, (X ω : ℝ) ^ 3 ∂P =
      ∫ x : ℝ, x ^ 3 ∂((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) :=
    (hid.comp (measurable_id.pow_const 3)).integral_eq
  rw [hpow, integral_cube_id_map_cast_betaBinomialMeasure ha hb n]

/-- Third central moment of a natural-valued Beta--Binomial random variable, after real
casting. -/
theorem centralMoment_three_of_hasLaw_betaBinomialMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {a b : ℝ} {n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hX : HasLaw X (betaBinomialMeasure n a b) P) :
    centralMoment (fun ω ↦ (X ω : ℝ)) 3 P =
      (n : ℝ) * a * b * (a + b + n) * (b - a) * (2 * n + a + b) /
        ((a + b) ^ 3 * (a + b + 1) * (a + b + 2)) := by
  have hcast :
      HasLaw (fun ω ↦ (X ω : ℝ)) ((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map Measurable.of_discrete.aemeasurable).comp hX
  rw [centralMoment_eq_of_hasLaw hcast 3,
    centralMoment_three_id_map_cast_betaBinomialMeasure ha hb n]

/-- Skewness of a natural-valued Beta--Binomial random variable, after real casting. -/
theorem skewness_of_hasLaw_betaBinomialMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {a b : ℝ} {n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 1 ≤ n)
    (hX : HasLaw X (betaBinomialMeasure n a b) P) :
    skewness (fun ω ↦ (X ω : ℝ)) P =
      (2 * (n : ℝ) + a + b) * (b - a) / (a + b + 2) *
        √((a + b + 1) / ((n : ℝ) * a * b * ((n : ℝ) + a + b))) := by
  have hcast :
      HasLaw (fun ω ↦ (X ω : ℝ)) ((betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map Measurable.of_discrete.aemeasurable).comp hX
  rw [skewness_def, centralMoment_eq_of_hasLaw hcast 3, hcast.variance_eq,
    ← skewness_def, skewness_id_map_cast_betaBinomialMeasure ha hb hn]

end ThirdMomentAndSkewness

/-! ### 4. Symmetry vanishing and concrete non-vacuity witness -/

section Witnesses

/-- Every symmetric Beta--Binomial law (`a = b`) has zero skewness for all `n : ℕ` and `a : ℝ`. -/
theorem skewness_id_map_cast_betaBinomialMeasure_self (n : ℕ) (a : ℝ) :
    skewness id ((betaBinomialMeasure n a a).map (Nat.cast : ℕ → ℝ)) = 0 := by
  rw [skewness_def]
  by_cases ha : 0 < a
  · rw [centralMoment_three_id_map_cast_betaBinomialMeasure ha ha n, sub_self, mul_zero, zero_mul,
      zero_div, zero_div]
  · have hinv : ¬(0 < a ∧ 0 < a) := fun h ↦ ha h.1
    rw [betaBinomialMeasure_eq_zero_of_invalid hinv, Measure.map_zero, centralMoment_zero_measure,
      zero_div]

/-- Concrete non-vacuity witness at `n = 1, a = 1, b = 2`: `betaBinomialMeasure 1 1 2` pushed
forward to `ℝ` is a probability measure with positive variance `2 / 9`, positive third central
moment `2 / 27`, and positive skewness `1 / √2`. -/
theorem betaBinomial_one_one_two_skewness_witness :
    IsProbabilityMeasure ((betaBinomialMeasure 1 1 2).map (Nat.cast : ℕ → ℝ)) ∧
      variance id ((betaBinomialMeasure 1 1 2).map (Nat.cast : ℕ → ℝ)) = 2 / 9 ∧
      0 < variance id ((betaBinomialMeasure 1 1 2).map (Nat.cast : ℕ → ℝ)) ∧
      centralMoment id 3 ((betaBinomialMeasure 1 1 2).map (Nat.cast : ℕ → ℝ)) = 2 / 27 ∧
      0 < centralMoment id 3 ((betaBinomialMeasure 1 1 2).map (Nat.cast : ℕ → ℝ)) ∧
      skewness id ((betaBinomialMeasure 1 1 2).map (Nat.cast : ℕ → ℝ)) = 1 / √2 ∧
      0 < skewness id ((betaBinomialMeasure 1 1 2).map (Nat.cast : ℕ → ℝ)) := by
  have ha : (0 : ℝ) < 1 := zero_lt_one
  have hb : (0 : ℝ) < 2 := zero_lt_two
  let _ := isProbabilityMeasure_betaBinomialMeasure ha hb 1
  have hprob : IsProbabilityMeasure ((betaBinomialMeasure 1 1 2).map (Nat.cast : ℕ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hvar : variance id ((betaBinomialMeasure 1 1 2).map (Nat.cast : ℕ → ℝ)) = 2 / 9 := by
    rw [variance_id_map_cast_betaBinomialMeasure ha hb 1]
    norm_num
  have hcm3 :
      centralMoment id 3 ((betaBinomialMeasure 1 1 2).map (Nat.cast : ℕ → ℝ)) = 2 / 27 := by
    rw [centralMoment_three_id_map_cast_betaBinomialMeasure ha hb 1]
    norm_num
  have hskew : skewness id ((betaBinomialMeasure 1 1 2).map (Nat.cast : ℕ → ℝ)) = 1 / √2 := by
    rw [skewness_id_map_cast_betaBinomialMeasure ha hb (le_refl 1)]
    norm_num [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  refine ⟨hprob, hvar, ?_, hcm3, ?_, hskew, ?_⟩
  · rw [hvar]; norm_num
  · rw [hcm3]; norm_num
  · rw [hskew]; positivity

end Witnesses

end ProbabilityTheory
