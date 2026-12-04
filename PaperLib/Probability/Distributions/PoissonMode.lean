module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson Modal Probabilities, Mean Absolute Deviation, and Binomial–Poisson Ratio Bounds

This module develops point-mass, modal, and mean-absolute-deviation bounds for the Poisson
distribution `ProbabilityTheory.poissonMeasure` (`Po(r)`) and the binomial distribution
`ProbabilityTheory.binomial` (`Bin(n, p)`), proved strictly under standard Lean axioms following
Johnson, Kemp, and Kotz (2005), *Univariate Discrete Distributions* (3rd ed.), Chapter 4;
Robbins (1955), *Amer. Math. Monthly* 62(1), 26–29; Crow (1958), *Biometrika* 45(3–4), 556–559;
and Devroye (1986), *Non-Uniform Random Variate Generation*, Chapter X:

1. **Mode of the Poisson distribution**:
   `Po(r).real {k} ≤ Po(r).real {⌊(r : ℝ)⌋₊}` for every `r : ℝ≥0` and `k : ℕ`
   (`ProbabilityTheory.poissonMeasure_real_singleton_le_floor`).
2. **Robbins–Stirling bounds for diagonal and modal Poisson point masses**:
   two-sided `1 / √(2πn)` bounds for `Po(n).real {n}` when `1 ≤ n`
   (`ProbabilityTheory.poissonMeasure_real_self_le`,
   `ProbabilityTheory.le_poissonMeasure_real_self`) and modal bounds for
   `Po(r).real {⌊(r : ℝ)⌋₊}` when `1 ≤ r` (`ProbabilityTheory.poissonMeasure_real_floor_le`,
   `ProbabilityTheory.le_poissonMeasure_real_floor`,
   `ProbabilityTheory.poissonMeasure_real_floor_le_inv_sqrt_pi_mul`).
3. **Mean absolute deviation of the Poisson distribution**:
   Crow's exact closed-form identity
   `∫ n, |(n : ℝ) - r| ∂Po(r) = 2 * r ^ (⌊r⌋₊ + 1) / (⌊r⌋₊)! * exp (-r)`
   (`ProbabilityTheory.integral_abs_sub_poissonMeasure`) together with non-asymptotic lower and
   upper square-root bounds for `1 ≤ r`
   (`ProbabilityTheory.le_integral_abs_sub_poissonMeasure`,
   `ProbabilityTheory.integral_abs_sub_poissonMeasure_le`).
4. **Binomial maximal point-mass antitonicity and Devroye's Binomial–Poisson ratio bound**:
   antitonicity of `n ↦ ⨆ j, Bin(n, p).real {j}`
   (`ProbabilityTheory.antitone_iSup_binomial_real_singleton`), Devroye's sharp pointwise
   domination of `Bin(n, p).real {i}` by `Po((n + 1) * p).real {i}` with constant `√(π / e)`
   (`ProbabilityTheory.binomial_real_singleton_le_mul_poissonMeasure_real`), the uniform modal
   binomial bound `Bin(n, p).real {i} ≤ exp (1 / 12) / √(π * n * p * (1 - p))`
   (`ProbabilityTheory.binomial_real_singleton_le_exp_div_sqrt_pi`), and a sharpness witness
   showing that the factor `√(π / e)` cannot be omitted
   (`ProbabilityTheory.exists_binomial_poisson_ratio_gt_without_sqrt_pi_div_e`).

## Main declarations

- `ProbabilityTheory.poissonMeasure_real_singleton_le_floor`: mode of `Po(r)` at `⌊(r : ℝ)⌋₊`.
- `ProbabilityTheory.poissonMeasure_real_self_le`,
  `ProbabilityTheory.le_poissonMeasure_real_self`,
  `ProbabilityTheory.poissonMeasure_real_floor_le`,
  `ProbabilityTheory.le_poissonMeasure_real_floor`,
  `ProbabilityTheory.poissonMeasure_real_floor_le_inv_sqrt_pi_mul`: Robbins–Stirling upper and
  lower bounds for diagonal and modal Poisson probabilities.
- `ProbabilityTheory.integral_abs_sub_poissonMeasure`,
  `ProbabilityTheory.le_integral_abs_sub_poissonMeasure`,
  `ProbabilityTheory.integral_abs_sub_poissonMeasure_le`: Crow's identity and two-sided bounds
  for the Poisson mean absolute deviation.
- `ProbabilityTheory.antitone_iSup_binomial_real_singleton`: trial-count antitonicity of the
  maximal binomial point mass.
- `ProbabilityTheory.binomial_real_singleton_le_mul_poissonMeasure_real`,
  `ProbabilityTheory.binomial_real_singleton_le_exp_div_sqrt_pi`,
  `ProbabilityTheory.exists_binomial_poisson_ratio_gt_without_sqrt_pi_div_e`: Devroye's
  pointwise Binomial-to-Poisson ratio bound, uniform binomial point-mass bound, and sharpness
  witness.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-! ### Mode of the Poisson distribution -/

private lemma poissonMeasure_real_singleton_succ (r : ℝ≥0) (j : ℕ) :
    Po(r).real {j + 1} = ((r : ℝ) / ((j + 1 : ℕ) : ℝ)) * Po(r).real {j} := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, pow_succ, Nat.factorial_succ]
  push_cast
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hj]

private lemma poissonMeasure_real_le_of_le_floor (r : ℝ≥0) {k m : ℕ}
    (hkm : k ≤ m) (hm : m ≤ ⌊(r : ℝ)⌋₊) :
    Po(r).real {k} ≤ Po(r).real {m} := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (r : ℝ) := (Nat.cast_le.mpr hm).trans (Nat.floor_le r.2)
    have hdiv : 1 ≤ (r : ℝ) / ((j + 1 : ℕ) : ℝ) := (one_le_div (by positivity)).mpr hj_le
    exact (ih (Nat.le_of_succ_le hm)).trans
      ((le_mul_of_one_le_left measureReal_nonneg hdiv).trans_eq
        (poissonMeasure_real_singleton_succ r j).symm)

private lemma poissonMeasure_real_le_of_floor_le (r : ℝ≥0) {k : ℕ} (hk : ⌊(r : ℝ)⌋₊ ≤ k) :
    Po(r).real {k} ≤ Po(r).real {⌊(r : ℝ)⌋₊} := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have hr_le : (r : ℝ) ≤ ((j + 1 : ℕ) : ℝ) :=
      (Nat.lt_floor_add_one (r : ℝ)).le.trans (by exact_mod_cast Nat.add_le_add_right hj 1)
    have hdiv : (r : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hr_le
    rw [poissonMeasure_real_singleton_succ]
    exact (mul_le_of_le_one_left measureReal_nonneg hdiv).trans ih

/-- For every rate `r ≥ 0` and every `k : ℕ`, the Poisson point mass `Po(r).real {k}` is bounded
above by the modal point mass at `⌊(r : ℝ)⌋₊`. -/
theorem poissonMeasure_real_singleton_le_floor (r : ℝ≥0) (k : ℕ) :
    Po(r).real {k} ≤ Po(r).real {⌊(r : ℝ)⌋₊} := by
  rcases le_total k ⌊(r : ℝ)⌋₊ with hk | hk
  · exact poissonMeasure_real_le_of_le_floor r hk le_rfl
  · exact poissonMeasure_real_le_of_floor_le r hk

/-! ### Robbins–Stirling bounds for diagonal and modal Poisson probabilities -/

private lemma exp_neg_nat_mul_pow_eq (n : ℕ) :
    Real.exp (-(n : ℝ)) * (n : ℝ) ^ n = ((n : ℝ) / Real.exp 1) ^ n := by
  rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg, inv_mul_eq_div]

/-- For every integer `n ≥ 1`, the diagonal Poisson probability `Po(n).real {n}` satisfies
`Po(n).real {n} ≤ 1 / √(2πn)`. -/
theorem poissonMeasure_real_self_le {n : ℕ} (hn : 1 ≤ n) :
    Po((n : ℝ≥0)).real {n} ≤ 1 / Real.sqrt (2 * Real.pi * n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * n) := Real.sqrt_pos.mpr (by positivity)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hexp_gt : 1 ≤ Real.exp (1 / (12 * (n : ℝ) + 1)) := Real.one_le_exp (by positivity)
  have hlt :
      Real.sqrt (2 * Real.pi * n) * (Real.exp (-(n : ℝ)) * (n : ℝ) ^ n) < (n.factorial : ℝ) := by
    rw [exp_neg_nat_mul_pow_eq]
    exact (le_mul_of_one_le_right (by positivity) hexp_gt).trans_lt
      (Real.stirling_robbins_lt_factorial hn)
  rw [poissonMeasure_real_singleton, NNReal.coe_natCast, div_le_div_iff₀ hfac_pos hsqrt_pos]
  linarith

/-- For every integer `n ≥ 1`, the diagonal Poisson probability `Po(n).real {n}` satisfies
`exp (-1 / (12n)) / √(2πn) ≤ Po(n).real {n}`. -/
theorem le_poissonMeasure_real_self {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(1 / (12 * (n : ℝ)))) / Real.sqrt (2 * Real.pi * n) ≤
      Po((n : ℝ≥0)).real {n} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * n) := Real.sqrt_pos.mpr (by positivity)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hmul := mul_lt_mul_of_pos_right (Real.factorial_lt_stirling_robbins hn)
    (Real.exp_pos (-(1 / (12 * (n : ℝ)))))
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
    ← exp_neg_nat_mul_pow_eq] at hmul
  rw [poissonMeasure_real_singleton, NNReal.coe_natCast, div_le_div_iff₀ hsqrt_pos hfac_pos]
  linarith

private lemma one_le_floor_of_one_le {r : ℝ≥0} (hr : 1 ≤ r) : 1 ≤ ⌊(r : ℝ)⌋₊ :=
  Nat.le_floor (by exact_mod_cast hr)

private lemma poissonMeasure_real_floor_eq_mul {r : ℝ≥0} (hr : 1 ≤ r) :
    Po(r).real {⌊(r : ℝ)⌋₊} =
      Po((⌊(r : ℝ)⌋₊ : ℝ≥0)).real {⌊(r : ℝ)⌋₊} *
        ((1 + ((r : ℝ) - (⌊(r : ℝ)⌋₊ : ℝ)) / (⌊(r : ℝ)⌋₊ : ℝ)) ^ ⌊(r : ℝ)⌋₊ *
          Real.exp (-((r : ℝ) - (⌊(r : ℝ)⌋₊ : ℝ)))) := by
  set m : ℕ := ⌊(r : ℝ)⌋₊
  have hm_ne : (m : ℝ) ≠ 0 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mp (one_le_floor_of_one_le hr)
  have hpow : (r : ℝ) ^ m = (m : ℝ) ^ m * (1 + ((r : ℝ) - (m : ℝ)) / (m : ℝ)) ^ m := by
    rw [← mul_pow]; congr 1; field_simp [hm_ne]; ring
  have hexp : Real.exp (-(r : ℝ)) =
      Real.exp (-(m : ℝ)) * Real.exp (-((r : ℝ) - (m : ℝ))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, NNReal.coe_natCast, hexp, hpow]
  ring

/-- For every rate `r ≥ 1`, the modal Poisson probability at `m = ⌊(r : ℝ)⌋₊` satisfies
`Po(r).real {m} ≤ 1 / √(2πm)`. -/
theorem poissonMeasure_real_floor_le {r : ℝ≥0} (hr : 1 ≤ r) :
    Po(r).real {⌊(r : ℝ)⌋₊} ≤ 1 / Real.sqrt (2 * Real.pi * (⌊(r : ℝ)⌋₊ : ℝ)) := by
  set m : ℕ := ⌊(r : ℝ)⌋₊
  have hm1 : 1 ≤ m := one_le_floor_of_one_le hr
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  set δ : ℝ := (r : ℝ) - (m : ℝ)
  have hδ_nonneg : 0 ≤ δ := sub_nonneg.mpr (Nat.floor_le r.2)
  have h1_le : 1 + δ / (m : ℝ) ≤ Real.exp (δ / (m : ℝ)) := by
    linarith [Real.add_one_le_exp (δ / (m : ℝ))]
  have hpow_le : (1 + δ / (m : ℝ)) ^ m ≤ Real.exp δ := by
    refine (pow_le_pow_left₀ (by positivity) h1_le m).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; field_simp [hm_pos.ne']
  have hfac_le : (1 + δ / (m : ℝ)) ^ m * Real.exp (-δ) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; simp
  rw [poissonMeasure_real_floor_eq_mul hr]
  exact (mul_le_of_le_one_right measureReal_nonneg hfac_le).trans (poissonMeasure_real_self_le hm1)

private lemma le_poissonMeasure_real_floor_tight {r : ℝ≥0} (hr : 1 ≤ r) :
    Real.exp (-(13 / 12 : ℝ)) / Real.sqrt (2 * Real.pi * (⌊(r : ℝ)⌋₊ : ℝ)) ≤
      Po(r).real {⌊(r : ℝ)⌋₊} := by
  set m : ℕ := ⌊(r : ℝ)⌋₊
  have hm1 : 1 ≤ m := one_le_floor_of_one_le hr
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  set δ : ℝ := (r : ℝ) - (m : ℝ)
  have hδ_nonneg : 0 ≤ δ := sub_nonneg.mpr (Nat.floor_le r.2)
  have hδ_lt : δ < 1 := by dsimp [δ, m]; linarith [Nat.lt_floor_add_one (r : ℝ)]
  have hpow_ge : 1 ≤ (1 + δ / (m : ℝ)) ^ m :=
    one_le_pow₀ (by linarith [div_nonneg hδ_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ))])
  have hfac_ge : Real.exp (-1) ≤ (1 + δ / (m : ℝ)) ^ m * Real.exp (-δ) := by
    simpa using mul_le_mul hpow_ge (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (by positivity)
  have h12 : -(1 / 12 : ℝ) ≤ -(1 / (12 * (m : ℝ))) := by
    have hdiv : 1 / (12 * (m : ℝ)) ≤ 1 / 12 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hself :
      Real.exp (-(1 / 12 : ℝ)) / Real.sqrt (2 * Real.pi * (m : ℝ)) ≤ Po((m : ℝ≥0)).real {m} :=
    (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h12) (Real.sqrt_nonneg _)).trans
      (le_poissonMeasure_real_self hm1)
  rw [poissonMeasure_real_floor_eq_mul hr]
  have hsplit : Real.exp (-(13 / 12 : ℝ)) / Real.sqrt (2 * Real.pi * (m : ℝ)) =
      (Real.exp (-(1 / 12 : ℝ)) / Real.sqrt (2 * Real.pi * (m : ℝ))) * Real.exp (-1) := by
    rw [div_mul_eq_mul_div, ← Real.exp_add]; norm_num
  rw [hsplit]
  exact mul_le_mul hself hfac_ge (Real.exp_pos _).le measureReal_nonneg

/-- For every rate `r ≥ 1`, the modal Poisson probability at `m = ⌊(r : ℝ)⌋₊` satisfies
`exp (-2) / √(2πm) ≤ Po(r).real {m}`. -/
theorem le_poissonMeasure_real_floor {r : ℝ≥0} (hr : 1 ≤ r) :
    Real.exp (-2) / Real.sqrt (2 * Real.pi * (⌊(r : ℝ)⌋₊ : ℝ)) ≤ Po(r).real {⌊(r : ℝ)⌋₊} :=
  (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) (Real.sqrt_nonneg _)).trans
    (le_poissonMeasure_real_floor_tight hr)

/-- For every rate `r ≥ 1`, the modal Poisson probability at `⌊(r : ℝ)⌋₊` satisfies
`Po(r).real {⌊(r : ℝ)⌋₊} ≤ 1 / √(πr)`. -/
theorem poissonMeasure_real_floor_le_inv_sqrt_pi_mul {r : ℝ≥0} (hr : 1 ≤ r) :
    Po(r).real {⌊(r : ℝ)⌋₊} ≤ 1 / Real.sqrt (Real.pi * (r : ℝ)) := by
  set m : ℕ := ⌊(r : ℝ)⌋₊
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast one_le_floor_of_one_le hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hr)
  have hr_le : (r : ℝ) ≤ 2 * (m : ℝ) := by linarith [Nat.lt_floor_add_one (r : ℝ)]
  have hpi_le : Real.pi * (r : ℝ) ≤ 2 * Real.pi * (m : ℝ) := by nlinarith [Real.pi_pos]
  exact (poissonMeasure_real_floor_le hr).trans
    (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hpi_le))

/-! ### Mean absolute deviation of the Poisson distribution -/

private lemma sum_poissonMeasure_mul_sub_eq (r : ℝ≥0) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), Po(r).real {j} * ((r : ℝ) - (j : ℝ)) =
      (r : ℝ) ^ (k + 1) / (k.factorial : ℝ) * Real.exp (-(r : ℝ)) := by
  induction k with
  | zero => simp [poissonMeasure_real_singleton]; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, poissonMeasure_real_singleton, Nat.factorial_succ]
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hk1, hfac]; ring

/-- **Crow's mean-absolute-deviation identity**: for every rate `r ≥ 0`, the mean absolute
deviation of `Po(r)` about its mean `r` equals `2 * r ^ (⌊r⌋₊ + 1) / (⌊r⌋₊)! * exp (-r)`. -/
theorem integral_abs_sub_poissonMeasure (r : ℝ≥0) :
    (∫ n : ℕ, |(n : ℝ) - (r : ℝ)| ∂Po(r)) =
      2 * (r : ℝ) ^ (⌊(r : ℝ)⌋₊ + 1) / (⌊(r : ℝ)⌋₊.factorial : ℝ) * Real.exp (-(r : ℝ)) := by
  set m : ℕ := ⌊(r : ℝ)⌋₊
  let g : ℕ → ℝ := fun n ↦ if n ≤ m then (r : ℝ) - (n : ℝ) else 0
  have h_eq : ∀ n : ℕ, |(n : ℝ) - (r : ℝ)| = ((n : ℝ) - (r : ℝ)) + 2 * g n := by
    intro n; dsimp [g]; split_ifs with hnm
    · rw [abs_of_nonpos (by linarith [(Nat.cast_le.mpr hnm).trans (Nat.floor_le r.2)])]; ring
    · have hrn : (r : ℝ) ≤ (n : ℝ) :=
        (Nat.lt_floor_add_one (r : ℝ)).le.trans (by exact_mod_cast Nat.lt_of_not_ge hnm)
      rw [abs_of_nonneg (by linarith)]; ring
  have hint_nat : Integrable (fun n : ℕ ↦ (n : ℝ)) Po(r) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
  have hint_sub : Integrable (fun n : ℕ ↦ (n : ℝ) - (r : ℝ)) Po(r) :=
    hint_nat.sub (integrable_const (r : ℝ))
  have hint_g : Integrable g Po(r) := by
    rw [integrable_poissonMeasure_iff]
    refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun n hn ↦ ?_
    have hnm : ¬ n ≤ m := fun hle ↦ hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    simp [g, hnm]
  have hint_zero : (∫ n : ℕ, ((n : ℝ) - (r : ℝ)) ∂Po(r)) = 0 := by
    rw [integral_sub hint_nat (integrable_const (r : ℝ)),
      TauCeti.Probability.integral_natCast_poissonMeasure, integral_const, probReal_univ, one_smul,
      sub_self]
  have hint_g_val :
      (∫ n : ℕ, g n ∂Po(r)) = ∑ j ∈ Finset.range (m + 1), Po(r).real {j} * ((r : ℝ) - (j : ℝ)) := by
    rw [integral_poissonMeasure]; simp only [smul_eq_mul]
    rw [tsum_eq_sum (s := Finset.range (m + 1))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [g, Nat.le_of_lt_succ (Finset.mem_range.mp hj), poissonMeasure_real_singleton]
    · intro n hn
      simp [g, show ¬ n ≤ m from fun hle ↦ hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))]
  simp_rw [h_eq]
  rw [integral_add hint_sub (hint_g.const_mul 2), integral_const_mul, hint_zero, zero_add,
    hint_g_val, sum_poissonMeasure_mul_sub_eq]
  ring

private lemma integral_abs_sub_poissonMeasure_eq_mul_floor (r : ℝ≥0) :
    (∫ n : ℕ, |(n : ℝ) - (r : ℝ)| ∂Po(r)) = 2 * (r : ℝ) * Po(r).real {⌊(r : ℝ)⌋₊} := by
  rw [integral_abs_sub_poissonMeasure, poissonMeasure_real_singleton, pow_succ]; ring

/-- For every rate `r ≥ 1`, the mean absolute deviation of `Po(r)` satisfies
`(2 / e ^ 2) * √(2r / π) ≤ ∫ n, |(n : ℝ) - r| ∂Po(r)`. -/
theorem le_integral_abs_sub_poissonMeasure {r : ℝ≥0} (hr : 1 ≤ r) :
    2 / Real.exp 2 * Real.sqrt (2 / Real.pi * (r : ℝ)) ≤
      ∫ n : ℕ, |(n : ℝ) - (r : ℝ)| ∂Po(r) := by
  set m : ℕ := ⌊(r : ℝ)⌋₊
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast one_le_floor_of_one_le hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hr)
  have hm_le : (m : ℝ) ≤ (r : ℝ) := Nat.floor_le r.2
  have hsqrt_le : Real.sqrt (2 * Real.pi * (m : ℝ)) ≤ Real.sqrt (2 * Real.pi * (r : ℝ)) :=
    Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
  have hpo_ge : Real.exp (-(13 / 12 : ℝ)) / Real.sqrt (2 * Real.pi * (r : ℝ)) ≤ Po(r).real {m} :=
    (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.mpr (by positivity))
      hsqrt_le).trans (le_poissonMeasure_real_floor_tight hr)
  have hconst : 2 / Real.exp 2 ≤ Real.exp (-(13 / 12 : ℝ)) := by
    rw [div_le_iff₀ (Real.exp_pos 2), ← Real.exp_add]
    have h1 : (35 / 24 : ℝ) ≤ Real.exp (11 / 24 : ℝ) := by
      linarith [Real.add_one_le_exp (11 / 24 : ℝ)]
    have h2 : (35 / 24 : ℝ) ^ 2 ≤ Real.exp (-(13 / 12 : ℝ) + 2) := by
      refine (pow_le_pow_left₀ (by norm_num) h1 2).trans_eq ?_
      rw [sq, ← Real.exp_add]; congr 1; norm_num
    linarith [show (2 : ℝ) ≤ (35 / 24 : ℝ) ^ 2 by norm_num]
  have hratio :
      2 * (r : ℝ) / Real.sqrt (2 * Real.pi * (r : ℝ)) = Real.sqrt (2 / Real.pi * (r : ℝ)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (r : ℝ) / Real.sqrt (2 * Real.pi * (r : ℝ)))]
    congr 1; rw [div_pow, Real.sq_sqrt (by positivity)]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi_ne, hr_pos.ne']
  rw [integral_abs_sub_poissonMeasure_eq_mul_floor, ← hratio]
  calc
    2 / Real.exp 2 * (2 * (r : ℝ) / Real.sqrt (2 * Real.pi * (r : ℝ)))
        ≤ Real.exp (-(13 / 12 : ℝ)) * (2 * (r : ℝ) / Real.sqrt (2 * Real.pi * (r : ℝ))) :=
      mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = 2 * (r : ℝ) * (Real.exp (-(13 / 12 : ℝ)) / Real.sqrt (2 * Real.pi * (r : ℝ))) := by ring
    _ ≤ 2 * (r : ℝ) * Po(r).real {m} := mul_le_mul_of_nonneg_left hpo_ge (by positivity)

/-- For every rate `r ≥ 1`, the mean absolute deviation of `Po(r)` satisfies
`∫ n, |(n : ℝ) - r| ∂Po(r) ≤ √(2r / π) + √(2 / (π * ⌊r⌋₊))`. -/
theorem integral_abs_sub_poissonMeasure_le {r : ℝ≥0} (hr : 1 ≤ r) :
    (∫ n : ℕ, |(n : ℝ) - (r : ℝ)| ∂Po(r)) ≤
      Real.sqrt (2 / Real.pi * (r : ℝ)) + Real.sqrt (2 / (Real.pi * (⌊(r : ℝ)⌋₊ : ℝ))) := by
  set m : ℕ := ⌊(r : ℝ)⌋₊
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast one_le_floor_of_one_le hr
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hr_le : (r : ℝ) ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one (r : ℝ)).le
  have hm_le : (m : ℝ) ≤ (r : ℝ) := Nat.floor_le r.2
  have hterm1 :
      2 * (m : ℝ) / Real.sqrt (2 * Real.pi * (m : ℝ)) = Real.sqrt (2 / Real.pi * (m : ℝ)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (m : ℝ) / Real.sqrt (2 * Real.pi * (m : ℝ)))]
    congr 1; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hpi_ne, hm_pos.ne']
  have hterm2 :
      2 / Real.sqrt (2 * Real.pi * (m : ℝ)) = Real.sqrt (2 / (Real.pi * (m : ℝ))) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / Real.sqrt (2 * Real.pi * (m : ℝ)))]
    congr 1; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hpi_ne, hm_pos.ne']
  rw [integral_abs_sub_poissonMeasure_eq_mul_floor]
  calc
    2 * (r : ℝ) * Po(r).real {m}
        ≤ 2 * (r : ℝ) * (1 / Real.sqrt (2 * Real.pi * (m : ℝ))) :=
      mul_le_mul_of_nonneg_left (poissonMeasure_real_floor_le hr) (by positivity)
    _ ≤ 2 * ((m : ℝ) + 1) / Real.sqrt (2 * Real.pi * (m : ℝ)) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    _ = 2 * (m : ℝ) / Real.sqrt (2 * Real.pi * (m : ℝ)) +
          2 / Real.sqrt (2 * Real.pi * (m : ℝ)) := by ring
    _ = Real.sqrt (2 / Real.pi * (m : ℝ)) + Real.sqrt (2 / (Real.pi * (m : ℝ))) := by
      rw [hterm1, hterm2]
    _ ≤ Real.sqrt (2 / Real.pi * (r : ℝ)) + Real.sqrt (2 / (Real.pi * (m : ℝ))) := by gcongr

/-! ### Binomial maximal point-mass antitonicity and Devroye's Binomial–Poisson ratio bound -/

private lemma measureReal_le_one {μ : Measure ℕ} [IsProbabilityMeasure μ] (s : Set ℕ) :
    μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma binomial_real_succ_succ (a j : ℕ) (p : unitInterval) :
    Bin(a + 1, p).real {j + 1} =
      (p : ℝ) * Bin(a, p).real {j} + (1 - (p : ℝ)) * Bin(a, p).real {j + 1} := by
  by_cases hja : j + 1 ≤ a
  · have hsub : a - j = a - (j + 1) + 1 := by omega
    rw [binomial_real_singleton, binomial_real_singleton, binomial_real_singleton,
      Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, hsub, pow_succ, pow_succ]
    push_cast; ring
  · rw [binomial_real_singleton, binomial_real_singleton, binomial_real_singleton,
      Nat.choose_succ_succ, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hja),
      Nat.succ_sub_succ_eq_sub, pow_succ]
    push_cast; ring

/-- For every `p ∈ [0, 1]`, the maximal binomial point mass `n ↦ ⨆ j : ℕ, Bin(n, p).real {j}` is
antitone in `n : ℕ`. -/
theorem antitone_iSup_binomial_real_singleton (p : unitInterval) :
    Antitone (fun n : ℕ ↦ ⨆ j : ℕ, Bin(n, p).real {j}) := by
  refine antitone_nat_of_succ_le fun a ↦ ?_
  have hbdd : BddAbove (Set.range fun i : ℕ ↦ Bin(a, p).real {i}) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact measureReal_le_one {i}⟩
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  refine ciSup_le fun j ↦ ?_
  cases j with
  | zero =>
    rw [binomial_real_zero]
    exact (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ a)).trans
      ((binomial_real_zero a p).symm.trans_le (le_ciSup hbdd 0))
  | succ j =>
    rw [binomial_real_succ_succ]
    calc
      (p : ℝ) * Bin(a, p).real {j} + (1 - (p : ℝ)) * Bin(a, p).real {j + 1}
          ≤ (p : ℝ) * (⨆ i : ℕ, Bin(a, p).real {i}) +
              (1 - (p : ℝ)) * (⨆ i : ℕ, Bin(a, p).real {i}) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_ciSup hbdd j) hp0)
          (mul_le_mul_of_nonneg_left (le_ciSup hbdd (j + 1)) (by linarith))
      _ = ⨆ i : ℕ, Bin(a, p).real {i} := by ring

private lemma odd_pow_le_four_pow_mul_sq_factorial_mul_exp (m : ℕ) :
    ((2 * m + 1 : ℕ) : ℝ) ^ (2 * m + 1) ≤
      (4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 * Real.exp (2 * (m : ℝ)) := by
  have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (7.38 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
  match m with
  | 0 => norm_num
  | 1 =>
    norm_num [Nat.factorial]
    have hexp : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [hexp]; linarith
  | 2 =>
    norm_num [Nat.factorial]
    have he4 : (54.4 : ℝ) < (Real.exp 1) ^ 4 := by
      have h4 : (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 := by ring
      rw [h4]; nlinarith
    have hexp : Real.exp 4 = (Real.exp 1) ^ 4 := by
      have h4 : (Real.exp 1) ^ 4 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by ring
      rw [h4, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
    rw [hexp]; linarith
  | 3 =>
    norm_num [Nat.factorial]
    have he4 : (54.4 : ℝ) < (Real.exp 1) ^ 4 := by
      have h4 : (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 := by ring
      rw [h4]; nlinarith
    have he6 : (401 : ℝ) < (Real.exp 1) ^ 6 := by
      have h6 : (Real.exp 1) ^ 6 = (Real.exp 1) ^ 4 * (Real.exp 1) ^ 2 := by ring
      rw [h6]; nlinarith
    have hexp : Real.exp 6 = (Real.exp 1) ^ 6 := by
      have h6 : (Real.exp 1) ^ 6 =
          Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by ring
      rw [h6, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      norm_num
    rw [hexp]; linarith
  | m + 4 =>
    set k : ℕ := m + 4
    have hk4 : 4 ≤ k := Nat.le_add_left 4 m
    have hk1 : 1 ≤ k := by omega
    have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hexp_gt : 1 ≤ Real.exp (1 / (12 * (k : ℝ) + 1)) := Real.one_le_exp (by positivity)
    have hfac_gt : Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) :=
      (le_mul_of_one_le_right (by positivity) hexp_gt).trans
        (Real.stirling_robbins_lt_factorial hk1).le
    have hfac_sq :
        2 * Real.pi * (k : ℝ) * (2 * (k : ℝ)) ^ (2 * k) ≤
          (4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 * Real.exp (2 * (k : ℝ)) := by
      have hrew :
          (4 : ℝ) ^ k * (Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) ^ 2 *
              Real.exp (2 * (k : ℝ)) =
            2 * Real.pi * (k : ℝ) * (2 * (k : ℝ)) ^ (2 * k) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm k 2, div_pow,
          ← Real.exp_nat_mul]
        have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
        have hexp_eq : Real.exp (((2 * k : ℕ) : ℝ) * 1) = Real.exp (2 * (k : ℝ)) := by
          push_cast; ring_nf
        rw [h4k, hexp_eq, mul_pow]
        field_simp [(Real.exp_pos (2 * (k : ℝ))).ne']
      rw [← hrew]
      gcongr
    have h1_exp : (1 + 1 / (2 * (k : ℝ))) ^ (2 * k) ≤ Real.exp 1 := by
      have hle : 1 + 1 / (2 * (k : ℝ)) ≤ Real.exp (1 / (2 * (k : ℝ))) := by
        linarith [Real.add_one_le_exp (1 / (2 * (k : ℝ)))]
      refine (pow_le_pow_left₀ (by positivity) hle (2 * k)).trans_eq ?_
      rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp [hk_pos.ne']
    have hlin : (2 * (k : ℝ) + 1) * Real.exp 1 ≤ 2 * Real.pi * (k : ℝ) := by
      nlinarith [Real.pi_gt_d4, Real.exp_one_lt_d9]
    have hpow_id :
        ((2 * k + 1 : ℕ) : ℝ) ^ (2 * k + 1) =
          (2 * (k : ℝ) + 1) * (1 + 1 / (2 * (k : ℝ))) ^ (2 * k) * (2 * (k : ℝ)) ^ (2 * k) := by
      push_cast; rw [pow_succ, mul_assoc, ← mul_pow]
      have h2k_ne : (2 : ℝ) * (k : ℝ) ≠ 0 := by positivity
      have hinner : (1 + 1 / (2 * (k : ℝ))) * (2 * (k : ℝ)) = 2 * (k : ℝ) + 1 := by
        field_simp [h2k_ne]
      rw [hinner]; ring
    rw [hpow_id]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_exp (by positivity))
      (by positivity)).trans ((mul_le_mul_of_nonneg_right hlin (by positivity)).trans hfac_sq)

private lemma sqrt_two_pi_mul_poissonMeasure_real_le (μ : ℝ≥0) (m : ℕ) :
    Real.sqrt (2 * Real.pi * (μ : ℝ)) * Po(μ).real {m} ≤ Real.sqrt (Real.pi / Real.exp 1) := by
  by_cases hμ0 : μ = 0
  · subst hμ0; simp
  · have hμ_pos : 0 < μ := pos_iff_ne_zero.mpr hμ0
    set x : ℝ := (μ : ℝ)
    have hx_pos : 0 < x := by exact_mod_cast hμ_pos
    set y : ℝ := 2 * x
    have hy_pos : 0 < y := by positivity
    have h2m1_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    have hy_exp : y / ((2 * m + 1 : ℕ) : ℝ) ≤ Real.exp (y / ((2 * m + 1 : ℕ) : ℝ) - 1) := by
      linarith [Real.add_one_le_exp (y / ((2 * m + 1 : ℕ) : ℝ) - 1)]
    have hy_pow :
        (y / ((2 * m + 1 : ℕ) : ℝ)) ^ (2 * m + 1) ≤ Real.exp (y - ((2 * m + 1 : ℕ) : ℝ)) := by
      refine (pow_le_pow_left₀ (by positivity) hy_exp (2 * m + 1)).trans_eq ?_
      rw [← Real.exp_nat_mul]; congr 1; field_simp [h2m1_pos.ne']
    rw [div_pow, div_le_iff₀ (by positivity)] at hy_pow
    have hy_bound :
        y ^ (2 * m + 1) * Real.exp (1 - y) ≤
          ((2 * m + 1 : ℕ) : ℝ) ^ (2 * m + 1) * Real.exp (-(2 * (m : ℝ))) := by
      refine (mul_le_mul_of_nonneg_right hy_pow (Real.exp_pos (1 - y)).le).trans_eq ?_
      have hexp_eq :
          Real.exp (y - ((2 * m + 1 : ℕ) : ℝ)) * Real.exp (1 - y) =
            Real.exp (-(2 * (m : ℝ))) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      calc
        Real.exp (y - ((2 * m + 1 : ℕ) : ℝ)) * ((2 * m + 1 : ℕ) : ℝ) ^ (2 * m + 1) *
              Real.exp (1 - y)
            = ((2 * m + 1 : ℕ) : ℝ) ^ (2 * m + 1) *
                (Real.exp (y - ((2 * m + 1 : ℕ) : ℝ)) * Real.exp (1 - y)) := by ring
        _ = ((2 * m + 1 : ℕ) : ℝ) ^ (2 * m + 1) * Real.exp (-(2 * (m : ℝ))) := by rw [hexp_eq]
    have hy_fac : y ^ (2 * m + 1) * Real.exp (1 - y) ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 := by
      refine hy_bound.trans ((mul_le_mul_of_nonneg_right
        (odd_pow_le_four_pow_mul_sq_factorial_mul_exp m) (Real.exp_pos _).le).trans_eq ?_)
      rw [mul_assoc, ← Real.exp_add]; simp
    have hsq_le :
        (Real.sqrt (2 * Real.pi * x) * Po(μ).real {m}) ^ 2 ≤
          (Real.sqrt (Real.pi / Real.exp 1)) ^ 2 := by
      rw [poissonMeasure_real_singleton, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      have hfac_ne : (m.factorial : ℝ) ≠ 0 := by positivity
      have h4m : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
      have hy_pow_eq : y ^ (2 * m + 1) = 2 * (2 : ℝ) ^ (2 * m) * x * (x ^ m) ^ 2 := by
        dsimp [y]; rw [mul_pow, pow_succ, ← pow_mul, Nat.mul_comm m 2]; ring
      have hexp_eq : Real.exp (1 - y) = Real.exp 1 * (Real.exp (-x)) ^ 2 := by
        dsimp [y]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hrew_lhs :
          2 * Real.pi * x * (Real.exp (-x) * x ^ m / (m.factorial : ℝ)) ^ 2 =
            Real.pi / Real.exp 1 *
              (y ^ (2 * m + 1) * Real.exp (1 - y) / ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2)) := by
        rw [h4m, hy_pow_eq, hexp_eq]; field_simp [hfac_ne, (Real.exp_pos 1).ne']
      rw [hrew_lhs]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hy_fac)
    exact le_of_sq_le_sq hsq_le (Real.sqrt_nonneg _)

/-- **Devroye's Binomial-to-Poisson ratio bound**: for every `n ≥ 1`, `p ∈ [0, 1)`, and `i : ℕ`,
`Bin(n, p).real {i}` is bounded above by
`√(π / e) * exp (1 / (12 * (n + 1))) / √(1 - p) * Po((n + 1) * p).real {i}`. -/
theorem binomial_real_singleton_le_mul_poissonMeasure_real {n : ℕ} (hn : 1 ≤ n)
    (p : unitInterval) (hp1 : (p : ℝ) < 1) (i : ℕ) :
    Bin(n, p).real {i} ≤
      Real.sqrt (Real.pi / Real.exp 1) * Real.exp (1 / (12 * ((n + 1 : ℕ) : ℝ))) /
        Real.sqrt (1 - (p : ℝ)) *
        Po(((n + 1 : ℝ≥0) * ⟨(p : ℝ), p.2.1⟩)).real {i} := by
  by_cases hin : n < i
  · rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hin]
    simp only [CharP.cast_eq_zero, zero_mul]; positivity
  · have hi_le : i ≤ n := Nat.le_of_not_gt hin
    rcases eq_or_lt_of_le p.2.1 with hp0 | hp0
    · have hp_zero : p = 0 := Subtype.ext hp0.symm
      subst hp_zero
      have hpz : ((0 : unitInterval) : ℝ) = 0 := rfl
      cases i with
      | zero =>
        have hμ0 :
            ((n + 1 : ℝ≥0) * ⟨((0 : unitInterval) : ℝ), (0 : unitInterval).2.1⟩) = 0 := by
          change ((n + 1 : ℝ≥0) * 0) = 0; simp
        rw [binomial_real_zero, hμ0, poissonMeasure_real_singleton]
        simp only [hpz, NNReal.coe_zero, sub_zero, one_pow, Real.sqrt_one, div_one, neg_zero,
          Real.exp_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
        have hsqrt1 : 1 ≤ Real.sqrt (Real.pi / Real.exp 1) := by
          simpa using Real.sqrt_le_sqrt
            ((one_le_div (Real.exp_pos 1)).mpr (Real.exp_one_lt_three.le.trans Real.pi_gt_three.le))
        have hexp1 : 1 ≤ Real.exp (1 / (12 * ((n + 1 : ℕ) : ℝ))) := Real.one_le_exp (by positivity)
        nlinarith
      | succ i =>
        rw [binomial_real_singleton]
        simp only [hpz, zero_pow (Nat.succ_ne_zero i), mul_zero, zero_mul]
        positivity
    · set m : ℕ := n - i
      set N : ℝ := ((n + 1 : ℕ) : ℝ)
      have hN_pos : 0 < N := by positivity
      have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
      let μ₁ : ℝ≥0 := (n + 1 : ℝ≥0) * ⟨(p : ℝ), p.2.1⟩
      let μ₂ : ℝ≥0 := ⟨N * (1 - (p : ℝ)), by positivity⟩
      have hμ₁_coe : (μ₁ : ℝ) = N * (p : ℝ) := by dsimp [μ₁, N]; push_cast; rfl
      have hμ₂_coe : (μ₂ : ℝ) = N * (1 - (p : ℝ)) := rfl
      have hchoose :
          (n.choose i : ℝ) * (i.factorial : ℝ) * (m.factorial : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi_le
      have hN_fac : ((n + 1).factorial : ℝ) = N * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]; dsimp [N]; push_cast; rfl
      have hexact :
          Bin(n, p).real {i} =
            (((n + 1).factorial : ℝ) / N ^ (n + 1) * Real.exp N) *
              Po(μ₁).real {i} * Po(μ₂).real {m} := by
        have hden_ne : N ^ (n + 1) * (i.factorial : ℝ) * (m.factorial : ℝ) ≠ 0 := by positivity
        refine mul_right_cancel₀ hden_ne ?_
        rw [binomial_real_singleton, poissonMeasure_real_singleton, poissonMeasure_real_singleton,
          hμ₁_coe, hμ₂_coe, hN_fac, mul_pow, mul_pow, pow_succ']
        have him : N ^ i * N ^ m = N ^ n := by rw [← pow_add, Nat.add_sub_of_le hi_le]
        have hexp_sum :
            Real.exp N * Real.exp (-(N * (p : ℝ))) * Real.exp (-(N * (1 - (p : ℝ)))) = 1 := by
          rw [← Real.exp_add, ← Real.exp_add]
          have h0 : N + -(N * (p : ℝ)) + -(N * (1 - (p : ℝ))) = 0 := by ring
          rw [h0, Real.exp_zero]
        have hrhs_simp :
            (N * (n.factorial : ℝ) / (N * N ^ n) * Real.exp N *
                (Real.exp (-(N * (p : ℝ))) * (N ^ i * (p : ℝ) ^ i) / (i.factorial : ℝ)) *
                (Real.exp (-(N * (1 - (p : ℝ)))) * (N ^ m * (1 - (p : ℝ)) ^ m) /
                  (m.factorial : ℝ))) *
              (N * N ^ n * (i.factorial : ℝ) * (m.factorial : ℝ)) =
            N * (n.factorial : ℝ) * (N ^ i * N ^ m) *
              (Real.exp N * Real.exp (-(N * (p : ℝ))) * Real.exp (-(N * (1 - (p : ℝ))))) *
              (p : ℝ) ^ i * (1 - (p : ℝ)) ^ m := by
          have hi_fac : (i.factorial : ℝ) ≠ 0 := by positivity
          have hm_fac : (m.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hi_fac, hm_fac, hN_pos.ne']
        rw [hrhs_simp, him, hexp_sum, mul_one, ← hchoose]
        ring
      have hst_N :
          ((n + 1).factorial : ℝ) / N ^ (n + 1) * Real.exp N ≤
            Real.sqrt (2 * Real.pi * N) * Real.exp (1 / (12 * N)) := by
        have hlt := Real.factorial_lt_stirling_robbins (Nat.le_add_left 1 n)
        rw [← exp_neg_nat_mul_pow_eq (n + 1)] at hlt
        dsimp [N] at *
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        refine (mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos N).le).trans_eq ?_
        have hcancel : Real.exp (-N) * Real.exp N = 1 := by rw [← Real.exp_add]; simp
        calc
          Real.sqrt (2 * Real.pi * N) * (Real.exp (-N) * N ^ (n + 1)) *
                Real.exp (1 / (12 * N)) * Real.exp N
              = Real.sqrt (2 * Real.pi * N) * Real.exp (1 / (12 * N)) * N ^ (n + 1) *
                  (Real.exp (-N) * Real.exp N) := by ring
          _ = Real.sqrt (2 * Real.pi * N) * Real.exp (1 / (12 * N)) * N ^ (n + 1) := by
                rw [hcancel, mul_one]
      have hsqrt_split :
          Real.sqrt (2 * Real.pi * N) =
            Real.sqrt (2 * Real.pi * (μ₂ : ℝ)) / Real.sqrt (1 - (p : ℝ)) := by
        rw [eq_div_iff (Real.sqrt_pos.mpr h1p_pos).ne', ← Real.sqrt_mul (by positivity)]
        congr 1; rw [hμ₂_coe]; ring
      rw [hexact]
      calc
        (((n + 1).factorial : ℝ) / N ^ (n + 1) * Real.exp N) * Po(μ₁).real {i} * Po(μ₂).real {m}
            ≤ (Real.sqrt (2 * Real.pi * N) * Real.exp (1 / (12 * N))) *
                Po(μ₁).real {i} * Po(μ₂).real {m} := by gcongr
        _ = (Real.sqrt (2 * Real.pi * (μ₂ : ℝ)) * Po(μ₂).real {m}) *
              Real.exp (1 / (12 * N)) / Real.sqrt (1 - (p : ℝ)) * Po(μ₁).real {i} := by
              rw [hsqrt_split]; ring
        _ ≤ Real.sqrt (Real.pi / Real.exp 1) * Real.exp (1 / (12 * N)) /
              Real.sqrt (1 - (p : ℝ)) * Po(μ₁).real {i} := by
              gcongr; exact sqrt_two_pi_mul_poissonMeasure_real_le μ₂ m

private lemma binomial_real_singleton_le_div_sqrt_of_half_le {n : ℕ} (hn : 1 ≤ n)
    (p : unitInterval) (hp_half : (1 / 2 : ℝ) ≤ (p : ℝ)) (hp1 : (p : ℝ) < 1) (i : ℕ) :
    Bin(n, p).real {i} ≤
      Real.exp (1 / 12) / Real.sqrt (Real.pi * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hp_prod_le : (p : ℝ) * (1 - (p : ℝ)) ≤ 1 / 4 := by nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
  let μ₁ : ℝ≥0 := (n + 1 : ℝ≥0) * ⟨(p : ℝ), p.2.1⟩
  have hμ₁_coe : (μ₁ : ℝ) = ((n + 1 : ℕ) : ℝ) * (p : ℝ) := by dsimp [μ₁]; push_cast; rfl
  by_cases hμ2 : 2 ≤ (μ₁ : ℝ)
  · set m : ℕ := ⌊(μ₁ : ℝ)⌋₊
    have hm_two_thirds : (2 / 3 : ℝ) * (μ₁ : ℝ) ≤ (m : ℝ) := by
      by_cases hμ3 : (μ₁ : ℝ) < 3
      · have hm2_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_floor hμ2
        linarith
      · linarith [Nat.lt_floor_add_one (μ₁ : ℝ)]
    have hμ1 : 1 ≤ μ₁ := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (μ₁ : ℝ))
    have hpo_le : Po(μ₁).real {i} ≤ 1 / Real.sqrt (2 * Real.pi * (m : ℝ)) :=
      (poissonMeasure_real_singleton_le_floor μ₁ i).trans (poissonMeasure_real_floor_le hμ1)
    have hden_ge :
        Real.sqrt (4 / 3 : ℝ) * Real.sqrt (Real.pi * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤
          Real.sqrt (1 - (p : ℝ)) * Real.sqrt (2 * Real.pi * (m : ℝ)) := by
      rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul h1p_pos.le]
      refine Real.sqrt_le_sqrt ?_
      have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have h1 :
          (4 / 3 : ℝ) * (Real.pi * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤
            (4 / 3 : ℝ) * (Real.pi * (μ₁ : ℝ) * (1 - (p : ℝ))) := by
        rw [hμ₁_coe, mul_assoc Real.pi]; gcongr
      have h2 :
          (4 / 3 : ℝ) * (Real.pi * (μ₁ : ℝ) * (1 - (p : ℝ))) ≤
            (1 - (p : ℝ)) * (2 * Real.pi * (m : ℝ)) := by
        have hpi_pos : 0 < Real.pi * (1 - (p : ℝ)) := mul_pos Real.pi_pos h1p_pos
        nlinarith
      exact h1.trans h2
    have hconst_le : Real.sqrt (Real.pi / Real.exp 1) ≤ Real.sqrt (4 / 3 : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.pi_lt_d2, Real.exp_one_gt_d9]
    have hexp_le : Real.exp (1 / (12 * ((n + 1 : ℕ) : ℝ))) ≤ Real.exp (1 / 12) := by
      refine Real.exp_le_exp.mpr ?_
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    calc
      Bin(n, p).real {i}
          ≤ Real.sqrt (Real.pi / Real.exp 1) * Real.exp (1 / (12 * ((n + 1 : ℕ) : ℝ))) /
              Real.sqrt (1 - (p : ℝ)) * Po(μ₁).real {i} :=
        binomial_real_singleton_le_mul_poissonMeasure_real hn p hp1 i
      _ ≤ Real.sqrt (Real.pi / Real.exp 1) * Real.exp (1 / 12) /
            Real.sqrt (1 - (p : ℝ)) * (1 / Real.sqrt (2 * Real.pi * (m : ℝ))) := by gcongr
      _ = (Real.sqrt (Real.pi / Real.exp 1) * Real.exp (1 / 12)) /
            (Real.sqrt (1 - (p : ℝ)) * Real.sqrt (2 * Real.pi * (m : ℝ))) := by ring
      _ ≤ (Real.sqrt (4 / 3 : ℝ) * Real.exp (1 / 12)) /
            (Real.sqrt (4 / 3 : ℝ) *
              Real.sqrt (Real.pi * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hconst_le (by positivity))
          (by positivity) hden_ge
      _ = Real.exp (1 / 12) / Real.sqrt (Real.pi * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :=
        mul_div_mul_left _ _ (by positivity)
  · have hμ_lt : ((n + 1 : ℕ) : ℝ) * (p : ℝ) < 2 := hμ₁_coe ▸ lt_of_not_ge hμ2
    have hn_le2 : n ≤ 2 := by
      by_contra hn3
      have hn4 : (4 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.lt_of_not_ge hn3)
      nlinarith
    have hexp_ge1 : 1 ≤ Real.exp (1 / 12) := Real.one_le_exp (by norm_num)
    have hpi_p : Real.pi * ((p : ℝ) * (1 - (p : ℝ))) ≤ Real.pi * (1 / 4) :=
      mul_le_mul_of_nonneg_left hp_prod_le Real.pi_pos.le
    interval_cases n
    · have hden_le1 :
          Real.sqrt (Real.pi * ((1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤ 1 := by
        rw [Real.sqrt_le_one]; push_cast; linarith [Real.pi_lt_four]
      have hrhs_ge1 :
          1 ≤ Real.exp (1 / 12) /
            Real.sqrt (Real.pi * ((1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :=
        (one_le_div (Real.sqrt_pos.mpr (by positivity))).mpr (hden_le1.trans hexp_ge1)
      exact (measureReal_le_one {i}).trans hrhs_ge1
    · have hp_lt : (p : ℝ) < 2 / 3 := by push_cast at hμ_lt; linarith
      have hden_le2 :
          Real.sqrt (Real.pi * ((2 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        refine Real.sqrt_le_sqrt ?_
        push_cast; linarith [Real.pi_lt_four]
      have hrhs_ge_half :
          (1 / 2 : ℝ) ≤ Real.exp (1 / 12) /
            Real.sqrt (Real.pi * ((2 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :=
        div_le_div₀ (by positivity) hexp_ge1 (Real.sqrt_pos.mpr (by positivity)) hden_le2
      have hlhs_le_half : Bin(2, p).real {i} ≤ 1 / 2 := by
        rcases lt_or_ge i 3 with hi3 | hi3
        · interval_cases i
          · rw [binomial_real_zero]; nlinarith
          · rw [binomial_real_singleton]; norm_num; nlinarith
          · rw [binomial_real_self]; nlinarith
        · rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (by omega : 2 < i)]; norm_num
      exact hlhs_le_half.trans hrhs_ge_half

/-- **Uniform inverse-square-root bound for binomial point masses**: for every `n ≥ 1`,
`p ∈ (0, 1)`, and `i : ℕ`, `Bin(n, p).real {i} ≤ exp (1 / 12) / √(π * n * p * (1 - p))`. -/
theorem binomial_real_singleton_le_exp_div_sqrt_pi {n : ℕ} (hn : 1 ≤ n) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (i : ℕ) :
    Bin(n, p).real {i} ≤
      Real.exp (1 / 12) / Real.sqrt (Real.pi * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  by_cases hin : n < i
  · rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hin]
    simp only [CharP.cast_eq_zero, zero_mul]; positivity
  · have hi_le : i ≤ n := Nat.le_of_not_gt hin
    by_cases hp_half : (1 / 2 : ℝ) ≤ (p : ℝ)
    · exact binomial_real_singleton_le_div_sqrt_of_half_le hn p hp_half hp1 i
    · let q : unitInterval := unitInterval.symm p
      have hq_coe : (q : ℝ) = 1 - (p : ℝ) := rfl
      have hsymm : Bin(n, p).real {i} = Bin(n, q).real {n - i} := by
        rw [binomial_real_singleton, binomial_real_singleton, hq_coe,
          Nat.choose_symm hi_le, Nat.sub_sub_self hi_le]; ring
      have hrhs :
          Real.pi * (n : ℝ) * (q : ℝ) * (1 - (q : ℝ)) =
            Real.pi * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by rw [hq_coe]; ring
      rw [hsymm, ← hrhs]
      exact binomial_real_singleton_le_div_sqrt_of_half_le hn q
        (by rw [hq_coe]; linarith) (by rw [hq_coe]; linarith) (n - i)

/-- **Sharpness of the factor `√(π / e)` in Devroye's Binomial-to-Poisson ratio bound**: at
`n = 2`, `p = 1 / 2`, and `i = 1`, omitting the prefactor `√(π / e)` makes the right-hand side
strictly smaller than `Bin(2, 1 / 2).real {1} = 1 / 2`. -/
theorem exists_binomial_poisson_ratio_gt_without_sqrt_pi_div_e :
    ∃ (n : ℕ) (p : unitInterval) (i : ℕ),
      1 ≤ n ∧ (p : ℝ) < 1 ∧
        Real.exp (1 / (12 * ((n + 1 : ℕ) : ℝ))) / Real.sqrt (1 - (p : ℝ)) *
            Po(((n + 1 : ℝ≥0) * ⟨(p : ℝ), p.2.1⟩)).real {i} <
          Bin(n, p).real {i} := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨2, p, 1, by decide, by change (1 / 2 : ℝ) < 1; norm_num, ?_⟩
  have hbin : Bin(2, p).real {1} = 1 / 2 := by
    rw [binomial_real_singleton]
    change ((2 : ℕ).choose 1 : ℝ) * (1 / 2 : ℝ) ^ 1 * (1 - (1 / 2 : ℝ)) ^ (2 - 1) = 1 / 2
    norm_num
  have hpo :
      Po(((((2 : ℕ) : ℝ≥0) + 1) * ⟨(p : ℝ), p.2.1⟩)).real {1} =
        (3 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ)) := by
    rw [poissonMeasure_real_singleton]
    change Real.exp (-(((((2 : ℕ) : ℝ≥0) + 1) * (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ)) *
        (((((2 : ℕ) : ℝ≥0) + 1) * (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ) ^ 1 / ((1 : ℕ).factorial : ℝ) =
      (3 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ))
    push_cast; norm_num; ring
  rw [hbin, hpo]
  change Real.exp (1 / (12 * ((2 + 1 : ℕ) : ℝ))) / Real.sqrt (1 - (1 / 2 : ℝ)) *
      ((3 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ))) < 1 / 2
  have hexp_18 : (18 : ℝ) < Real.exp (53 / 18 : ℝ) := by
    have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he3 : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ he_gt (by norm_num) (by decide)
    norm_num at he3
    have h17_18 : (17 / 18 : ℝ) ≤ Real.exp (-(1 / 18 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 18 : ℝ))]
    have hexp_decomp : Real.exp (53 / 18 : ℝ) = Real.exp 3 * Real.exp (-(1 / 18 : ℝ)) := by
      rw [← Real.exp_add]; norm_num
    rw [hexp_decomp]; nlinarith
  have hlhs_sq :
      (Real.exp (1 / (12 * ((2 + 1 : ℕ) : ℝ))) / Real.sqrt (1 - (1 / 2 : ℝ)) *
          ((3 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ)))) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub, mul_pow, div_pow, Real.sq_sqrt (by norm_num), mul_pow]
    have hexp_sq :
        (Real.exp (1 / (12 * ((2 + 1 : ℕ) : ℝ)))) ^ 2 * (Real.exp (-(3 / 2 : ℝ))) ^ 2 =
          (Real.exp (53 / 18 : ℝ))⁻¹ := by
      rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg]
      congr 1; push_cast; norm_num
    have hrew :
        (Real.exp (1 / (12 * ((2 + 1 : ℕ) : ℝ)))) ^ 2 / (1 / 2 : ℝ) *
            ((3 / 2 : ℝ) ^ 2 * (Real.exp (-(3 / 2 : ℝ))) ^ 2) =
          (9 / 2 : ℝ) / Real.exp (53 / 18 : ℝ) := by
      calc
        (Real.exp (1 / (12 * ((2 + 1 : ℕ) : ℝ)))) ^ 2 / (1 / 2 : ℝ) *
              ((3 / 2 : ℝ) ^ 2 * (Real.exp (-(3 / 2 : ℝ))) ^ 2)
            = (9 / 2 : ℝ) *
                ((Real.exp (1 / (12 * ((2 + 1 : ℕ) : ℝ)))) ^ 2 *
                  (Real.exp (-(3 / 2 : ℝ))) ^ 2) := by ring
        _ = (9 / 2 : ℝ) * (Real.exp (53 / 18 : ℝ))⁻¹ := by rw [hexp_sq]
        _ = (9 / 2 : ℝ) / Real.exp (53 / 18 : ℝ) := by ring
    rw [hrew, div_lt_iff₀ (Real.exp_pos _)]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlhs_sq

end ProbabilityTheory
