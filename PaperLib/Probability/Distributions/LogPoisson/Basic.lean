module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Log-Poisson Distributions, Calibrated Moments, and She–Leveque Intermittency Exponents

Develops the moment calculus of log-Poisson random variables and pushforward laws on `ℝ` built on
`ProbabilityTheory.poissonMeasure`:

1. **Core definitions**: `PaperLib.ProbabilityTheory.logPoissonSample` (`j ↦ b ^ γ * β ^ j`),
   pushforward law `PaperLib.ProbabilityTheory.logPoissonLaw`, unit-mean calibrated rate
   `PaperLib.ProbabilityTheory.logPoissonCalibratedRate` (`-(γ * Real.log b) / (β - 1)`), and
   She–Leveque intermittency exponents (`PaperLib.ProbabilityTheory.sheLevequeExponent`,
   `PaperLib.ProbabilityTheory.twoChannelSheLevequeExponent`,
   `PaperLib.ProbabilityTheory.multiSheLevequeExponent`).
2. **Uncalibrated moments**: `∫ j, β ^ j ∂poissonMeasure r = Real.exp ((β - 1) * r)` for all
   `β : ℝ` (including `β ≤ 0`), plus integer and real-power (`rpow`) log-Poisson moments.
3. **Calibrated moments and She–Leveque scaling**: unit mean, exact integer moments
   `b ^ (γ * (n - (β ^ n - 1) / (β - 1)))` for `0 < b` and `β ≠ 1`, strict second-moment bound
   `> 1` when `r ≠ 0`, and opposite-sign scaling `b ^ sheLevequeExponent γ β n`.
4. **Logarithmic expectation and Jensen bound**: calibrated log-expectation `≤ 0` (strictly `< 0`
   when `r ≠ 0`).
5. **Independent multi-channel products**: moment factorization and She–Leveque scaling for
   independent pairs (`IndepFun`), mutually independent families (`iIndepFun`), finite product
   Poisson spaces (`Measure.pi`), and infinite product Poisson spaces (`Measure.infinitePi`).
6. **Sharpness witnesses**: calibrated benchmark at `(Real.exp 1, -1, 2, 1)`, sign-flip witness
   `Real.exp 3 ≠ Real.exp 1`, and failure of unit mean off `logPoissonCalibratedRate`.

## Main declarations

* `PaperLib.ProbabilityTheory.logPoissonSample`, `PaperLib.ProbabilityTheory.logPoissonLaw`,
  `PaperLib.ProbabilityTheory.logPoissonCalibratedRate`,
  `PaperLib.ProbabilityTheory.sheLevequeExponent`,
  `PaperLib.ProbabilityTheory.twoChannelSheLevequeExponent`,
  `PaperLib.ProbabilityTheory.multiSheLevequeExponent`
* `PaperLib.ProbabilityTheory.integrable_pow_poissonMeasure`,
  `PaperLib.ProbabilityTheory.integral_pow_poissonMeasure`,
  `PaperLib.ProbabilityTheory.integral_pow_logPoissonSample`,
  `PaperLib.ProbabilityTheory.integral_pow_logPoissonLaw`,
  `PaperLib.ProbabilityTheory.integral_rpow_logPoissonSample`,
  `PaperLib.ProbabilityTheory.integral_rpow_logPoissonLaw`
* `PaperLib.ProbabilityTheory.integral_logPoissonSample_calibrated_eq_one`,
  `PaperLib.ProbabilityTheory.integral_id_logPoissonLaw_calibrated_eq_one`,
  `PaperLib.ProbabilityTheory.integral_pow_logPoissonSample_calibrated`,
  `PaperLib.ProbabilityTheory.one_lt_integral_sq_logPoissonSample_calibrated`,
  `PaperLib.ProbabilityTheory.mul_pow_integral_pow_logPoissonSample_neg_calibrated`
* `PaperLib.ProbabilityTheory.integrable_natCast_poissonMeasure`,
  `PaperLib.ProbabilityTheory.integral_log_logPoissonSample`,
  `PaperLib.ProbabilityTheory.integral_log_logPoissonSample_calibrated_nonpos`,
  `PaperLib.ProbabilityTheory.integral_log_logPoissonSample_calibrated_neg`
* `PaperLib.ProbabilityTheory.integral_pow_mul_logPoissonSample_of_indepFun`,
  `PaperLib.ProbabilityTheory.mul_pow_integral_pow_mul_logPoissonSample_neg_calibrated_of_indepFun`,
  `PaperLib.ProbabilityTheory.integral_pow_prod_logPoissonSample_pi`,
  `PaperLib.ProbabilityTheory.mul_pow_integral_pow_prod_logPoissonSample_neg_calibrated_pi`,
  `PaperLib.ProbabilityTheory.integral_prod_rpow_pi`,
  `PaperLib.ProbabilityTheory.integral_prod_rpow_infinitePi`
* `PaperLib.ProbabilityTheory.mul_sq_integral_sq_logPoissonSample_exp_one_ne_rpow_sheLeveque`,
  `PaperLib.ProbabilityTheory.integral_logPoissonSample_eq_one_iff`,
  `PaperLib.ProbabilityTheory.integral_logPoissonSample_ne_one_of_ne_calibratedRate`,
  `PaperLib.ProbabilityTheory.integral_logPoissonSample_exp_one_rate_two_ne_one`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat

namespace PaperLib.ProbabilityTheory

/-! ### 1. Log-Poisson sample map, pushforward law, calibrated rate, and She–Leveque exponents -/

section Defs

/-- The log-Poisson sample map sending a discrete jump count `j : ℕ` to `b ^ γ * β ^ j`. -/
def logPoissonSample (b γ β : ℝ) (j : ℕ) : ℝ := b ^ γ * β ^ j

theorem logPoissonSample_def (b γ β : ℝ) :
    logPoissonSample b γ β = fun j ↦ b ^ γ * β ^ j := (rfl)

@[grind =]
theorem logPoissonSample_apply (b γ β : ℝ) (j : ℕ) : logPoissonSample b γ β j = b ^ γ * β ^ j :=
  (rfl)

@[simp, grind =]
theorem logPoissonSample_zero (b γ β : ℝ) : logPoissonSample b γ β 0 = b ^ γ := by
  simp [logPoissonSample_apply]

@[simp, grind =]
theorem logPoissonSample_one_beta (b γ : ℝ) (j : ℕ) : logPoissonSample b γ 1 j = b ^ γ := by
  simp [logPoissonSample_apply]

@[simp, grind =]
theorem logPoissonSample_one_base (γ β : ℝ) (j : ℕ) : logPoissonSample 1 γ β j = β ^ j := by
  simp [logPoissonSample_apply]

@[simp, grind =]
theorem logPoissonSample_zero_gamma (b β : ℝ) (j : ℕ) : logPoissonSample b 0 β j = β ^ j := by
  simp [logPoissonSample_apply]

/-- When `0 < b` and `0 < β`, every sample value `logPoissonSample b γ β j` is positive. -/
theorem logPoissonSample_pos {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) (γ : ℝ) (j : ℕ) :
    0 < logPoissonSample b γ β j :=
  mul_pos (rpow_pos_of_pos hb γ) (pow_pos hβ j)

/-- `logPoissonSample b γ β` is Borel measurable from `ℕ` to `ℝ`. -/
@[fun_prop]
theorem measurable_logPoissonSample (b γ β : ℝ) : Measurable (logPoissonSample b γ β) :=
  .of_discrete

/-- The log-Poisson probability measure on `ℝ`, defined as the pushforward of `poissonMeasure r`
along `logPoissonSample b γ β`. -/
def logPoissonLaw (b γ β : ℝ) (r : ℝ≥0) : Measure ℝ :=
  (poissonMeasure r).map (logPoissonSample b γ β)

theorem logPoissonLaw_def (b γ β : ℝ) (r : ℝ≥0) :
    logPoissonLaw b γ β r = (poissonMeasure r).map (logPoissonSample b γ β) := (rfl)

/-- `logPoissonLaw b γ β r` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureLogPoissonLaw (b γ β : ℝ) (r : ℝ≥0) :
    IsProbabilityMeasure (logPoissonLaw b γ β r) :=
  ⟨by rw [logPoissonLaw_def, Measure.map_apply (measurable_logPoissonSample b γ β) .univ]; simp⟩

/-- Under `poissonMeasure r`, `logPoissonSample b γ β` has law `logPoissonLaw b γ β r`. -/
theorem hasLaw_logPoissonSample (b γ β : ℝ) (r : ℝ≥0) :
    HasLaw (logPoissonSample b γ β) (logPoissonLaw b γ β r) (poissonMeasure r) where
  aemeasurable := (measurable_logPoissonSample b γ β).aemeasurable
  map_eq := rfl

@[simp]
theorem logPoissonLaw_zero_rate (b γ β : ℝ) : logPoissonLaw b γ β 0 = Measure.dirac (b ^ γ) := by
  rw [logPoissonLaw_def, TauCeti.Probability.poissonMeasure_zero,
    Measure.map_dirac' (measurable_logPoissonSample b γ β), logPoissonSample_zero]

/-- The unit-mean calibrated Poisson rate `-(γ * Real.log b) / (β - 1)` for `0 < b` and `β ≠ 1`. -/
def logPoissonCalibratedRate (b γ β : ℝ) : ℝ := -(γ * Real.log b) / (β - 1)

theorem logPoissonCalibratedRate_def (b γ β : ℝ) :
    logPoissonCalibratedRate b γ β = -(γ * Real.log b) / (β - 1) := (rfl)

@[simp]
theorem logPoissonCalibratedRate_one_base (γ β : ℝ) : logPoissonCalibratedRate 1 γ β = 0 := by
  simp [logPoissonCalibratedRate_def]

@[simp]
theorem logPoissonCalibratedRate_zero_gamma (b β : ℝ) : logPoissonCalibratedRate b 0 β = 0 := by
  simp [logPoissonCalibratedRate_def]

/-- Negating `γ` yields the physical-space calibrated rate `γ * Real.log b / (β - 1)`. -/
theorem logPoissonCalibratedRate_neg_gamma (b γ β : ℝ) :
    logPoissonCalibratedRate b (-γ) β = γ * Real.log b / (β - 1) := by
  rw [logPoissonCalibratedRate_def]; ring

/-- Single-channel She–Leveque intermittency exponent
`n * (1 - γ) + γ * ((β ^ n - 1) / (β - 1))` (intended for `β ≠ 1`). -/
def sheLevequeExponent (γ β : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (1 - γ) + γ * ((β ^ n - 1) / (β - 1))

theorem sheLevequeExponent_def (γ β : ℝ) (n : ℕ) :
    sheLevequeExponent γ β n = (n : ℝ) * (1 - γ) + γ * ((β ^ n - 1) / (β - 1)) := (rfl)

@[simp]
theorem sheLevequeExponent_zero (γ β : ℝ) : sheLevequeExponent γ β 0 = 0 := by
  simp [sheLevequeExponent_def]

@[simp]
theorem sheLevequeExponent_one (γ : ℝ) {β : ℝ} (hβ : β ≠ 1) : sheLevequeExponent γ β 1 = 1 := by
  rw [sheLevequeExponent_def, Nat.cast_one, pow_one, div_self (sub_ne_zero.mpr hβ)]; ring

/-- At moment order `2` with `β ≠ 1`, `sheLevequeExponent γ β 2 = 2 + γ * (β - 1)`. -/
theorem sheLevequeExponent_two (γ : ℝ) {β : ℝ} (hβ : β ≠ 1) :
    sheLevequeExponent γ β 2 = 2 + γ * (β - 1) := by
  have hdiv : (β ^ 2 - 1) / (β - 1) = β + 1 := by
    rw [show β ^ 2 - 1 = (β + 1) * (β - 1) by ring, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hβ)]
  rw [sheLevequeExponent_def, Nat.cast_ofNat, hdiv]; ring

/-- Two-channel She–Leveque intermittency exponent
`n * (1 - γ₁ - γ₂) + γ₁ * ((β₁ ^ n - 1) / (β₁ - 1)) + γ₂ * ((β₂ ^ n - 1) / (β₂ - 1))`. -/
def twoChannelSheLevequeExponent (γ₁ γ₂ β₁ β₂ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (1 - γ₁ - γ₂) + γ₁ * ((β₁ ^ n - 1) / (β₁ - 1)) + γ₂ * ((β₂ ^ n - 1) / (β₂ - 1))

theorem twoChannelSheLevequeExponent_def (γ₁ γ₂ β₁ β₂ : ℝ) (n : ℕ) :
    twoChannelSheLevequeExponent γ₁ γ₂ β₁ β₂ n =
      (n : ℝ) * (1 - γ₁ - γ₂) + γ₁ * ((β₁ ^ n - 1) / (β₁ - 1)) +
        γ₂ * ((β₂ ^ n - 1) / (β₂ - 1)) := (rfl)

@[simp]
theorem twoChannelSheLevequeExponent_zero (γ₁ γ₂ β₁ β₂ : ℝ) :
    twoChannelSheLevequeExponent γ₁ γ₂ β₁ β₂ 0 = 0 := by
  simp [twoChannelSheLevequeExponent_def]

@[simp]
theorem twoChannelSheLevequeExponent_one (γ₁ γ₂ : ℝ) {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ≠ 1) (hβ₂ : β₂ ≠ 1) :
    twoChannelSheLevequeExponent γ₁ γ₂ β₁ β₂ 1 = 1 := by
  rw [twoChannelSheLevequeExponent_def, Nat.cast_one, pow_one, pow_one,
    div_self (sub_ne_zero.mpr hβ₁), div_self (sub_ne_zero.mpr hβ₂)]; ring

@[simp]
theorem twoChannelSheLevequeExponent_two (γ₁ γ₂ : ℝ) {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ≠ 1) (hβ₂ : β₂ ≠ 1) :
    twoChannelSheLevequeExponent γ₁ γ₂ β₁ β₂ 2 = 2 + γ₁ * (β₁ - 1) + γ₂ * (β₂ - 1) := by
  have hdiv₁ : (β₁ ^ 2 - 1) / (β₁ - 1) = β₁ + 1 := by
    rw [show β₁ ^ 2 - 1 = (β₁ + 1) * (β₁ - 1) by ring,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr hβ₁)]
  have hdiv₂ : (β₂ ^ 2 - 1) / (β₂ - 1) = β₂ + 1 := by
    rw [show β₂ ^ 2 - 1 = (β₂ + 1) * (β₂ - 1) by ring,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr hβ₂)]
  rw [twoChannelSheLevequeExponent_def, Nat.cast_ofNat, hdiv₁, hdiv₂]; ring

/-- Finite-family multi-channel She–Leveque exponent over `s : Finset ι`:
`n * (1 - ∑ i ∈ s, γ i) + ∑ i ∈ s, γ i * ((β i ^ n - 1) / (β i - 1))`. -/
def multiSheLevequeExponent {ι : Type*} (s : Finset ι) (γ β : ι → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (1 - ∑ i ∈ s, γ i) + ∑ i ∈ s, γ i * ((β i ^ n - 1) / (β i - 1))

theorem multiSheLevequeExponent_def {ι : Type*} (s : Finset ι) (γ β : ι → ℝ) (n : ℕ) :
    multiSheLevequeExponent s γ β n =
      (n : ℝ) * (1 - ∑ i ∈ s, γ i) + ∑ i ∈ s, γ i * ((β i ^ n - 1) / (β i - 1)) := (rfl)

@[simp]
theorem multiSheLevequeExponent_empty {ι : Type*} (γ β : ι → ℝ) (n : ℕ) :
    multiSheLevequeExponent (∅ : Finset ι) γ β n = n := by
  simp [multiSheLevequeExponent_def]

@[simp]
theorem multiSheLevequeExponent_singleton {ι : Type*} (i : ι) (γ β : ι → ℝ) (n : ℕ) :
    multiSheLevequeExponent {i} γ β n = sheLevequeExponent (γ i) (β i) n := by
  simp [multiSheLevequeExponent_def, sheLevequeExponent_def]

/-- Over a two-element `Finset.cons` pair (`i ≠ j`), `multiSheLevequeExponent` agrees with
`twoChannelSheLevequeExponent`. -/
theorem multiSheLevequeExponent_cons_singleton {ι : Type*} {i j : ι} (hij : i ≠ j)
    (γ β : ι → ℝ) (n : ℕ) :
    multiSheLevequeExponent (Finset.cons i {j} (Finset.notMem_singleton.mpr hij)) γ β n =
      twoChannelSheLevequeExponent (γ i) (γ j) (β i) (β j) n := by
  rw [multiSheLevequeExponent_def, twoChannelSheLevequeExponent_def,
    Finset.sum_cons, Finset.sum_singleton, Finset.sum_cons, Finset.sum_singleton]; ring

@[simp]
theorem multiSheLevequeExponent_zero {ι : Type*} (s : Finset ι) (γ β : ι → ℝ) :
    multiSheLevequeExponent s γ β 0 = 0 := by
  simp [multiSheLevequeExponent_def]

@[simp]
theorem multiSheLevequeExponent_one {ι : Type*} (s : Finset ι) (γ : ι → ℝ) {β : ι → ℝ}
    (hβ : ∀ i ∈ s, β i ≠ 1) : multiSheLevequeExponent s γ β 1 = 1 := by
  rw [multiSheLevequeExponent_def, Nat.cast_one]
  have hsum : ∑ i ∈ s, γ i * ((β i ^ 1 - 1) / (β i - 1)) = ∑ i ∈ s, γ i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [pow_one, div_self (sub_ne_zero.mpr (hβ i hi)), mul_one]
  rw [hsum]; ring

/-- At moment order `2` when `β i ≠ 1` for all `i ∈ s`,
`multiSheLevequeExponent s γ β 2 = 2 + ∑ i ∈ s, γ i * (β i - 1)`. -/
theorem multiSheLevequeExponent_two {ι : Type*} (s : Finset ι) (γ : ι → ℝ) {β : ι → ℝ}
    (hβ : ∀ i ∈ s, β i ≠ 1) :
    multiSheLevequeExponent s γ β 2 = 2 + ∑ i ∈ s, γ i * (β i - 1) := by
  rw [multiSheLevequeExponent_def, Nat.cast_ofNat]
  have hsum : ∑ i ∈ s, γ i * ((β i ^ 2 - 1) / (β i - 1)) = ∑ i ∈ s, (γ i * (β i - 1) + 2 * γ i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [show β i ^ 2 - 1 = (β i + 1) * (β i - 1) by ring,
        mul_div_cancel_right₀ _ (sub_ne_zero.mpr (hβ i hi))]; ring
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

end Defs

/-! ### 2. Poisson geometric power identity and uncalibrated log-Poisson moments -/

section UncalibratedMoments

/-- For every `r : ℝ≥0` and `β : ℝ` (including `β ≤ 0`), `j ↦ β ^ j` is integrable under
`poissonMeasure r`. -/
theorem integrable_pow_poissonMeasure (r : ℝ≥0) (β : ℝ) :
    Integrable (fun j : ℕ ↦ β ^ j) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  refine ((NormedSpace.expSeries_div_hasSum_exp (‖β‖ * (r : ℝ))).summable.mul_left
    (Real.exp (-r))).congr fun j ↦ ?_
  rw [norm_pow, mul_pow]; ring

/-- Exact geometric power moment of `poissonMeasure r` for all `β : ℝ` (including `β ≤ 0`):
`∫ j, β ^ j ∂poissonMeasure r = Real.exp ((β - 1) * r)`. -/
theorem integral_pow_poissonMeasure (r : ℝ≥0) (β : ℝ) :
    (∫ j, β ^ j ∂poissonMeasure r) = Real.exp ((β - 1) * (r : ℝ)) := by
  rw [integral_poissonMeasure r (fun j : ℕ ↦ β ^ j)]
  have hsum := (NormedSpace.expSeries_div_hasSum_exp (β * (r : ℝ))).mul_left (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ] at hsum
  have hcongr : (fun j : ℕ ↦ (Real.exp (-r) * (r : ℝ) ^ j / (j)!) • β ^ j) =
      fun j : ℕ ↦ Real.exp (-r) * ((β * (r : ℝ)) ^ j / (j)!) := by
    funext j; rw [smul_eq_mul, mul_pow]; ring
  rw [hcongr, hsum.tsum_eq, ← Real.exp_add]; congr 1; ring

/-- Every integer power `(logPoissonSample b γ β ·) ^ n` is integrable under `poissonMeasure r`. -/
theorem integrable_pow_logPoissonSample (b γ β : ℝ) (r : ℝ≥0) (n : ℕ) :
    Integrable (fun j ↦ (logPoissonSample b γ β j) ^ n) (poissonMeasure r) := by
  have heq : (fun j ↦ (logPoissonSample b γ β j) ^ n) = fun j ↦ (b ^ γ) ^ n * (β ^ n) ^ j := by
    funext j; rw [logPoissonSample_apply, mul_pow, pow_right_comm]
  rw [heq]
  exact (integrable_pow_poissonMeasure r (β ^ n)).const_mul ((b ^ γ) ^ n)

/-- `logPoissonSample b γ β` is integrable under `poissonMeasure r`. -/
theorem integrable_logPoissonSample (b γ β : ℝ) (r : ℝ≥0) :
    Integrable (logPoissonSample b γ β) (poissonMeasure r) := by
  simpa only [pow_one] using integrable_pow_logPoissonSample b γ β r 1

/-- Every monomial `x ↦ x ^ n` is integrable under `logPoissonLaw b γ β r`. -/
theorem integrable_pow_logPoissonLaw (b γ β : ℝ) (r : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (logPoissonLaw b γ β r) := by
  rw [logPoissonLaw_def, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact integrable_pow_logPoissonSample b γ β r n

/-- Uncalibrated expectation of `logPoissonSample b γ β` under `poissonMeasure r`. -/
theorem integral_logPoissonSample (b γ β : ℝ) (r : ℝ≥0) :
    (∫ j, logPoissonSample b γ β j ∂poissonMeasure r) =
      b ^ γ * Real.exp ((β - 1) * (r : ℝ)) := by
  simp_rw [logPoissonSample_apply]; rw [integral_const_mul, integral_pow_poissonMeasure]

/-- Uncalibrated mean of `logPoissonLaw b γ β r`. -/
theorem integral_id_logPoissonLaw (b γ β : ℝ) (r : ℝ≥0) :
    (∫ x, x ∂logPoissonLaw b γ β r) = b ^ γ * Real.exp ((β - 1) * (r : ℝ)) := by
  rw [logPoissonLaw_def, integral_map (by fun_prop) (by fun_prop)]
  exact integral_logPoissonSample b γ β r

/-- Exact uncalibrated `n`-th moment of `logPoissonSample b γ β` under `poissonMeasure r` for
`0 < b` and arbitrary `β : ℝ` (including `β ≤ 0`). -/
theorem integral_pow_logPoissonSample {b : ℝ} (hb : 0 < b) (γ β : ℝ) (r : ℝ≥0) (n : ℕ) :
    (∫ j, (logPoissonSample b γ β j) ^ n ∂poissonMeasure r) =
      b ^ ((n : ℝ) * γ) * Real.exp ((β ^ n - 1) * (r : ℝ)) := by
  have heq : (fun j ↦ (logPoissonSample b γ β j) ^ n) =
      fun j ↦ b ^ ((n : ℝ) * γ) * (β ^ n) ^ j := by
    funext j
    rw [logPoissonSample_apply, mul_pow, ← rpow_natCast (b ^ γ) n, ← rpow_mul hb.le,
      mul_comm γ (n : ℝ), pow_right_comm]
  rw [heq, integral_const_mul, integral_pow_poissonMeasure]

/-- Exact uncalibrated `n`-th moment of `logPoissonLaw b γ β r` for `0 < b` and arbitrary `β : ℝ`.
-/
theorem integral_pow_logPoissonLaw {b : ℝ} (hb : 0 < b) (γ β : ℝ) (r : ℝ≥0) (n : ℕ) :
    (∫ x, x ^ n ∂logPoissonLaw b γ β r) =
      b ^ ((n : ℝ) * γ) * Real.exp ((β ^ n - 1) * (r : ℝ)) := by
  rw [logPoissonLaw_def, integral_map (by fun_prop) (by fun_prop)]
  exact integral_pow_logPoissonSample hb γ β r n

private lemma logPoissonSample_rpow_eq {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) (γ p : ℝ) (j : ℕ) :
    (logPoissonSample b γ β j) ^ p = b ^ (p * γ) * (β ^ p) ^ j := by
  rw [logPoissonSample_apply, mul_rpow (rpow_pos_of_pos hb γ).le (pow_pos hβ j).le,
    ← rpow_mul hb.le, mul_comm γ p, ← rpow_natCast β j, ← rpow_mul hβ.le, mul_comm (j : ℝ) p,
    rpow_mul hβ.le, rpow_natCast]

/-- For `0 < b`, `0 < β`, and `p : ℝ`, `j ↦ (logPoissonSample b γ β j) ^ p` is integrable under
`poissonMeasure r`. -/
theorem integrable_rpow_logPoissonSample {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) (γ : ℝ)
    (r : ℝ≥0) (p : ℝ) :
    Integrable (fun j ↦ (logPoissonSample b γ β j) ^ p) (poissonMeasure r) := by
  simp_rw [logPoissonSample_rpow_eq hb hβ γ p]
  exact (integrable_pow_poissonMeasure r (β ^ p)).const_mul (b ^ (p * γ))

/-- Exact real-power `p`-th moment of `logPoissonSample b γ β` under `poissonMeasure r` for
`0 < b` and `0 < β`. -/
theorem integral_rpow_logPoissonSample {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) (γ : ℝ)
    (r : ℝ≥0) (p : ℝ) :
    (∫ j, (logPoissonSample b γ β j) ^ p ∂poissonMeasure r) =
      b ^ (p * γ) * Real.exp ((β ^ p - 1) * (r : ℝ)) := by
  simp_rw [logPoissonSample_rpow_eq hb hβ γ p]; rw [integral_const_mul, integral_pow_poissonMeasure]

/-- Exact real-power `p`-th moment of `logPoissonLaw b γ β r` for `0 < b` and `0 < β`. -/
theorem integral_rpow_logPoissonLaw {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) (γ : ℝ)
    (r : ℝ≥0) (p : ℝ) :
    (∫ x, x ^ p ∂logPoissonLaw b γ β r) =
      b ^ (p * γ) * Real.exp ((β ^ p - 1) * (r : ℝ)) := by
  rw [logPoissonLaw_def, integral_map (by fun_prop) (by fun_prop)]
  exact integral_rpow_logPoissonSample hb hβ γ r p

end UncalibratedMoments

/-! ### 3. Calibrated moments, strict variance positivity, and She–Leveque scaling -/

section CalibratedMoments

private lemma mul_sub_one_eq_of_calibratedRate {b γ β r : ℝ} (hβ : β ≠ 1)
    (hr : r = logPoissonCalibratedRate b γ β) :
    (β - 1) * r = -(γ * Real.log b) := by
  rw [hr, logPoissonCalibratedRate_def, mul_div_cancel₀ _ (sub_ne_zero.mpr hβ)]

/-- Under `(r : ℝ) = logPoissonCalibratedRate b γ β` with `0 < b` and `β ≠ 1`,
`logPoissonSample b γ β` has unit expectation under `poissonMeasure r`. -/
theorem integral_logPoissonSample_calibrated_eq_one {b : ℝ} (hb : 0 < b) (γ : ℝ) {β : ℝ}
    (hβ : β ≠ 1) {r : ℝ≥0} (hr : (r : ℝ) = logPoissonCalibratedRate b γ β) :
    (∫ j, logPoissonSample b γ β j ∂poissonMeasure r) = 1 := by
  have hcal := mul_sub_one_eq_of_calibratedRate hβ hr
  rw [integral_logPoissonSample, rpow_def_of_pos hb, hcal, ← Real.exp_add]
  have hzero : Real.log b * γ + -(γ * Real.log b) = 0 := by ring
  rw [hzero, Real.exp_zero]

/-- Under `(r : ℝ) = logPoissonCalibratedRate b γ β` with `0 < b` and `β ≠ 1`,
`logPoissonLaw b γ β r` has expectation `1`. -/
theorem integral_id_logPoissonLaw_calibrated_eq_one {b : ℝ} (hb : 0 < b) (γ : ℝ) {β : ℝ}
    (hβ : β ≠ 1) {r : ℝ≥0} (hr : (r : ℝ) = logPoissonCalibratedRate b γ β) :
    (∫ x, x ∂logPoissonLaw b γ β r) = 1 := by
  rw [integral_id_logPoissonLaw, ← integral_logPoissonSample]
  exact integral_logPoissonSample_calibrated_eq_one hb γ hβ hr

/-- Calibrated `n`-th moment of `logPoissonSample b γ β` under `poissonMeasure r` for `0 < b`,
`β ≠ 1` (including `β ≤ 0`), and `(r : ℝ) = logPoissonCalibratedRate b γ β`. -/
theorem integral_pow_logPoissonSample_calibrated {b : ℝ} (hb : 0 < b) (γ : ℝ) {β : ℝ}
    (hβ : β ≠ 1) {r : ℝ≥0} (hr : (r : ℝ) = logPoissonCalibratedRate b γ β) (n : ℕ) :
    (∫ j, (logPoissonSample b γ β j) ^ n ∂poissonMeasure r) =
      b ^ (γ * ((n : ℝ) - (β ^ n - 1) / (β - 1))) := by
  have hcal := mul_sub_one_eq_of_calibratedRate hβ hr
  have hexp : (β ^ n - 1) * (r : ℝ) = ((β ^ n - 1) / (β - 1)) * (-(γ * Real.log b)) := by
    calc
      (β ^ n - 1) * (r : ℝ) = ((β ^ n - 1) / (β - 1) * (β - 1)) * (r : ℝ) := by
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hβ)]
      _ = ((β ^ n - 1) / (β - 1)) * ((β - 1) * (r : ℝ)) := mul_assoc _ _ _
      _ = ((β ^ n - 1) / (β - 1)) * (-(γ * Real.log b)) := by rw [hcal]
  rw [integral_pow_logPoissonSample hb, hexp, rpow_def_of_pos hb, rpow_def_of_pos hb,
    ← Real.exp_add]
  congr 1; ring

/-- Calibrated `n`-th moment of `logPoissonLaw b γ β r` for `0 < b`, `β ≠ 1`, and
`(r : ℝ) = logPoissonCalibratedRate b γ β`. -/
theorem integral_pow_logPoissonLaw_calibrated {b : ℝ} (hb : 0 < b) (γ : ℝ) {β : ℝ}
    (hβ : β ≠ 1) {r : ℝ≥0} (hr : (r : ℝ) = logPoissonCalibratedRate b γ β) (n : ℕ) :
    (∫ x, x ^ n ∂logPoissonLaw b γ β r) =
      b ^ (γ * ((n : ℝ) - (β ^ n - 1) / (β - 1))) := by
  rw [integral_pow_logPoissonLaw hb, ← integral_pow_logPoissonSample hb]
  exact integral_pow_logPoissonSample_calibrated hb γ hβ hr n

/-- Calibrated second moment of `logPoissonSample b γ β` for `0 < b` and `β ≠ 1`:
`∫ j, (logPoissonSample b γ β j) ^ 2 ∂poissonMeasure r = b ^ (γ * (1 - β))`. -/
theorem integral_sq_logPoissonSample_calibrated {b : ℝ} (hb : 0 < b) (γ : ℝ) {β : ℝ}
    (hβ : β ≠ 1) {r : ℝ≥0} (hr : (r : ℝ) = logPoissonCalibratedRate b γ β) :
    (∫ j, (logPoissonSample b γ β j) ^ 2 ∂poissonMeasure r) = b ^ (γ * (1 - β)) := by
  rw [integral_pow_logPoissonSample_calibrated hb γ hβ hr 2]
  have hdiv : (β ^ 2 - 1) / (β - 1) = β + 1 := by
    rw [show β ^ 2 - 1 = (β + 1) * (β - 1) by ring, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hβ)]
  rw [Nat.cast_ofNat, hdiv]; congr 1; ring

/-- Strict variance positivity in second-moment form: when `0 < b`, `β ≠ 1`,
`(r : ℝ) = logPoissonCalibratedRate b γ β`, and `r ≠ 0`, the calibrated second moment strictly
exceeds `1`. -/
theorem one_lt_integral_sq_logPoissonSample_calibrated {b : ℝ} (hb : 0 < b) (γ : ℝ) {β : ℝ}
    (hβ : β ≠ 1) {r : ℝ≥0} (hr : (r : ℝ) = logPoissonCalibratedRate b γ β) (hr0 : r ≠ 0) :
    1 < ∫ j, (logPoissonSample b γ β j) ^ 2 ∂poissonMeasure r := by
  rw [integral_sq_logPoissonSample_calibrated hb γ hβ hr, rpow_def_of_pos hb, one_lt_exp_iff]
  have hcal := mul_sub_one_eq_of_calibratedRate hβ hr
  have hpos_r : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
  have hsq : Real.log b * (γ * (1 - β)) = (r : ℝ) * (β - 1) ^ 2 := by
    calc
      Real.log b * (γ * (1 - β)) = (-(γ * Real.log b)) * (β - 1) := by ring
      _ = ((β - 1) * (r : ℝ)) * (β - 1) := by rw [hcal]
      _ = (r : ℝ) * (β - 1) ^ 2 := by ring
  rw [hsq]
  exact mul_pos hpos_r (sq_pos_of_ne_zero (sub_ne_zero.mpr hβ))

/-- Opposite-sign physical-space She–Leveque structure-function scaling: for `0 < b`, `β ≠ 1`, and
`(r : ℝ) = γ * Real.log b / (β - 1)`,
`b ^ n * ∫ j, (logPoissonSample b (-γ) β j) ^ n ∂poissonMeasure r = b ^ sheLevequeExponent γ β n`.
-/
theorem mul_pow_integral_pow_logPoissonSample_neg_calibrated {b : ℝ} (hb : 0 < b) (γ : ℝ)
    {β : ℝ} (hβ : β ≠ 1) {r : ℝ≥0} (hr : (r : ℝ) = γ * Real.log b / (β - 1)) (n : ℕ) :
    b ^ n * (∫ j, (logPoissonSample b (-γ) β j) ^ n ∂poissonMeasure r) =
      b ^ (sheLevequeExponent γ β n) := by
  have hr' : (r : ℝ) = logPoissonCalibratedRate b (-γ) β := by
    rw [logPoissonCalibratedRate_neg_gamma, hr]
  rw [integral_pow_logPoissonSample_calibrated hb (-γ) hβ hr' n, ← rpow_natCast b n,
    ← rpow_add hb, sheLevequeExponent_def]
  congr 1; ring

end CalibratedMoments

/-! ### 4. Poisson mean, logarithmic expectation, and strict Jensen bound -/

section LogarithmicJensen

/-- The count observable `j ↦ (j : ℝ)` is integrable with respect to `poissonMeasure r`. -/
theorem integrable_natCast_poissonMeasure (r : ℝ≥0) :
    Integrable (fun j : ℕ ↦ (j : ℝ)) (poissonMeasure r) := by
  refine (integrable_pow_poissonMeasure r 2).mono (.of_discrete) (Filter.Eventually.of_forall ?_)
  intro j
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact_mod_cast j.lt_two_pow_self.le

/-- Pointwise logarithm of `logPoissonSample b γ β j` when `0 < b` and `0 < β`. -/
theorem log_logPoissonSample {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) (γ : ℝ) (j : ℕ) :
    Real.log (logPoissonSample b γ β j) = γ * Real.log b + (j : ℝ) * Real.log β := by
  rw [logPoissonSample_apply, Real.log_mul (rpow_pos_of_pos hb γ).ne' (pow_pos hβ j).ne',
    Real.log_rpow hb, Real.log_pow]

/-- When `0 < b` and `0 < β`, `j ↦ Real.log (logPoissonSample b γ β j)` is integrable under
`poissonMeasure r`. -/
theorem integrable_log_logPoissonSample {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) (γ : ℝ)
    (r : ℝ≥0) :
    Integrable (fun j ↦ Real.log (logPoissonSample b γ β j)) (poissonMeasure r) := by
  simp_rw [log_logPoissonSample hb hβ γ]
  exact (integrable_const (γ * Real.log b)).add
    ((integrable_natCast_poissonMeasure r).mul_const (Real.log β))

/-- Exact logarithmic expectation of `logPoissonSample b γ β` under `poissonMeasure r` for
`0 < b` and `0 < β`. -/
theorem integral_log_logPoissonSample {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) (γ : ℝ) (r : ℝ≥0) :
    (∫ j, Real.log (logPoissonSample b γ β j) ∂poissonMeasure r) =
      γ * Real.log b + (r : ℝ) * Real.log β := by
  simp_rw [log_logPoissonSample hb hβ γ]
  rw [integral_add (integrable_const _) ((integrable_natCast_poissonMeasure r).mul_const _),
    integral_const, probReal_univ, one_smul, integral_mul_const,
    TauCeti.Probability.integral_natCast_poissonMeasure]

/-- Under unit-mean calibration `(r : ℝ) = logPoissonCalibratedRate b γ β` with `0 < b`, `0 < β`,
and `β ≠ 1`, the expected logarithm equals `(r : ℝ) * (Real.log β - (β - 1))`. -/
theorem integral_log_logPoissonSample_calibrated {b β : ℝ} (hb : 0 < b) (hβ : 0 < β)
    (hβ1 : β ≠ 1) (γ : ℝ) {r : ℝ≥0} (hr : (r : ℝ) = logPoissonCalibratedRate b γ β) :
    (∫ j, Real.log (logPoissonSample b γ β j) ∂poissonMeasure r) =
      (r : ℝ) * (Real.log β - (β - 1)) := by
  have hcal := mul_sub_one_eq_of_calibratedRate hβ1 hr
  rw [integral_log_logPoissonSample hb hβ γ r]; linarith

/-- Calibrated Jensen nonpositivity: when `0 < b`, `0 < β`, `β ≠ 1`, and
`(r : ℝ) = logPoissonCalibratedRate b γ β`,
`∫ j, Real.log (logPoissonSample b γ β j) ∂poissonMeasure r ≤ 0`. -/
theorem integral_log_logPoissonSample_calibrated_nonpos {b β : ℝ} (hb : 0 < b) (hβ : 0 < β)
    (hβ1 : β ≠ 1) (γ : ℝ) {r : ℝ≥0} (hr : (r : ℝ) = logPoissonCalibratedRate b γ β) :
    (∫ j, Real.log (logPoissonSample b γ β j) ∂poissonMeasure r) ≤ 0 := by
  rw [integral_log_logPoissonSample_calibrated hb hβ hβ1 γ hr]
  exact mul_nonpos_of_nonneg_of_nonpos r.coe_nonneg (sub_nonpos.mpr (Real.log_le_sub_one_of_pos hβ))

/-- Strict calibrated Jensen negativity: when `0 < b`, `0 < β`, `β ≠ 1`,
`(r : ℝ) = logPoissonCalibratedRate b γ β`, and `r ≠ 0`,
`∫ j, Real.log (logPoissonSample b γ β j) ∂poissonMeasure r < 0`. -/
theorem integral_log_logPoissonSample_calibrated_neg {b β : ℝ} (hb : 0 < b) (hβ : 0 < β)
    (hβ1 : β ≠ 1) (γ : ℝ) {r : ℝ≥0} (hr : (r : ℝ) = logPoissonCalibratedRate b γ β)
    (hr0 : r ≠ 0) :
    (∫ j, Real.log (logPoissonSample b γ β j) ∂poissonMeasure r) < 0 := by
  rw [integral_log_logPoissonSample_calibrated hb hβ hβ1 γ hr]
  have hpos_r : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
  have hlt : Real.log β < β - 1 := by
    rw [Real.log_lt_iff_lt_exp hβ]
    linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hβ1)]
  exact mul_neg_of_pos_of_neg hpos_r (sub_neg.mpr hlt)

end LogarithmicJensen

/-! ### 5. Independent two-channel and finite-family log-Poisson product moments -/

section TwoChannelProduct

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For two independent Poisson random variables `N₁` and `N₂` on `(Ω, P)`, every integer power of
the two-channel log-Poisson product is `P`-integrable. -/
theorem integrable_pow_mul_logPoissonSample_of_indepFun {N₁ N₂ : Ω → ℕ} {r₁ r₂ : ℝ≥0}
    (hN₁ : HasLaw N₁ (poissonMeasure r₁) P) (hN₂ : HasLaw N₂ (poissonMeasure r₂) P)
    (hindep : IndepFun N₁ N₂ P) (b γ₁ γ₂ β₁ β₂ : ℝ) (n : ℕ) :
    Integrable (fun ω ↦
      (logPoissonSample b γ₁ β₁ (N₁ ω) * logPoissonSample b γ₂ β₂ (N₂ ω)) ^ n) P := by
  let f₁ : ℕ → ℝ := fun j ↦ (logPoissonSample b γ₁ β₁ j) ^ n
  let f₂ : ℕ → ℝ := fun j ↦ (logPoissonSample b γ₂ β₂ j) ^ n
  have hint₁ : Integrable (f₁ ∘ N₁) P :=
    hN₁.integrable_comp (integrable_pow_logPoissonSample b γ₁ β₁ r₁ n)
  have hint₂ : Integrable (f₂ ∘ N₂) P :=
    hN₂.integrable_comp (integrable_pow_logPoissonSample b γ₂ β₂ r₂ n)
  have hind : IndepFun (f₁ ∘ N₁) (f₂ ∘ N₂) P :=
    hindep.comp (Measurable.of_discrete (f := f₁)) (Measurable.of_discrete (f := f₂))
  exact (hind.integrable_mul hint₁ hint₂).congr
    (Filter.Eventually.of_forall fun ω ↦ (mul_pow _ _ _).symm)

private lemma integral_pow_mul_logPoissonSample_factor {N₁ N₂ : Ω → ℕ} {r₁ r₂ : ℝ≥0}
    (hN₁ : HasLaw N₁ (poissonMeasure r₁) P) (hN₂ : HasLaw N₂ (poissonMeasure r₂) P)
    (hindep : IndepFun N₁ N₂ P) (b γ₁ γ₂ β₁ β₂ : ℝ) (n : ℕ) :
    (∫ ω, (logPoissonSample b γ₁ β₁ (N₁ ω) * logPoissonSample b γ₂ β₂ (N₂ ω)) ^ n ∂P) =
      (∫ j, (logPoissonSample b γ₁ β₁ j) ^ n ∂poissonMeasure r₁) *
        (∫ j, (logPoissonSample b γ₂ β₂ j) ^ n ∂poissonMeasure r₂) := by
  simp_rw [mul_pow]
  let f₁ : ℕ → ℝ := fun j ↦ (logPoissonSample b γ₁ β₁ j) ^ n
  let f₂ : ℕ → ℝ := fun j ↦ (logPoissonSample b γ₂ β₂ j) ^ n
  change (∫ ω, f₁ (N₁ ω) * f₂ (N₂ ω) ∂P) =
    (∫ j, f₁ j ∂poissonMeasure r₁) * (∫ j, f₂ j ∂poissonMeasure r₂)
  rw [hindep.integral_fun_comp_mul_comp hN₁.aemeasurable hN₂.aemeasurable
    (Measurable.of_discrete).aestronglyMeasurable (Measurable.of_discrete).aestronglyMeasurable]
  congr 1
  · exact hN₁.integral_comp (f := f₁) (Measurable.of_discrete).aestronglyMeasurable
  · exact hN₂.integral_comp (f := f₂) (Measurable.of_discrete).aestronglyMeasurable

/-- Exact `n`-th moment of the product of two independent log-Poisson channels on `(Ω, P)` for
`0 < b` and arbitrary `β₁, β₂ : ℝ`. -/
theorem integral_pow_mul_logPoissonSample_of_indepFun {N₁ N₂ : Ω → ℕ} {r₁ r₂ : ℝ≥0}
    (hN₁ : HasLaw N₁ (poissonMeasure r₁) P) (hN₂ : HasLaw N₂ (poissonMeasure r₂) P)
    (hindep : IndepFun N₁ N₂ P) {b : ℝ} (hb : 0 < b) (γ₁ γ₂ β₁ β₂ : ℝ) (n : ℕ) :
    (∫ ω, (logPoissonSample b γ₁ β₁ (N₁ ω) * logPoissonSample b γ₂ β₂ (N₂ ω)) ^ n ∂P) =
      b ^ ((n : ℝ) * (γ₁ + γ₂)) *
        Real.exp ((β₁ ^ n - 1) * (r₁ : ℝ) + (β₂ ^ n - 1) * (r₂ : ℝ)) := by
  rw [integral_pow_mul_logPoissonSample_factor hN₁ hN₂ hindep b γ₁ γ₂ β₁ β₂ n,
    integral_pow_logPoissonSample hb γ₁ β₁ r₁ n, integral_pow_logPoissonSample hb γ₂ β₂ r₂ n]
  calc
    (b ^ ((n : ℝ) * γ₁) * Real.exp ((β₁ ^ n - 1) * (r₁ : ℝ))) *
        (b ^ ((n : ℝ) * γ₂) * Real.exp ((β₂ ^ n - 1) * (r₂ : ℝ))) =
        (b ^ ((n : ℝ) * γ₁) * b ^ ((n : ℝ) * γ₂)) *
          (Real.exp ((β₁ ^ n - 1) * (r₁ : ℝ)) * Real.exp ((β₂ ^ n - 1) * (r₂ : ℝ))) := by ring
    _ = b ^ ((n : ℝ) * (γ₁ + γ₂)) *
        Real.exp ((β₁ ^ n - 1) * (r₁ : ℝ) + (β₂ ^ n - 1) * (r₂ : ℝ)) := by
      rw [← rpow_add hb, ← mul_add, ← Real.exp_add]

/-- Calibrated two-channel She–Leveque structure-function scaling for two independent Poisson
random variables `N₁, N₂` on `(Ω, P)` when `0 < b`, `β₁ ≠ 1`, `β₂ ≠ 1`,
`(r₁ : ℝ) = γ₁ * Real.log b / (β₁ - 1)`, and `(r₂ : ℝ) = γ₂ * Real.log b / (β₂ - 1)`. -/
theorem mul_pow_integral_pow_mul_logPoissonSample_neg_calibrated_of_indepFun {N₁ N₂ : Ω → ℕ}
    {r₁ r₂ : ℝ≥0} (hN₁ : HasLaw N₁ (poissonMeasure r₁) P)
    (hN₂ : HasLaw N₂ (poissonMeasure r₂) P) (hindep : IndepFun N₁ N₂ P) {b : ℝ} (hb : 0 < b)
    (γ₁ γ₂ : ℝ) {β₁ β₂ : ℝ} (hβ₁ : β₁ ≠ 1) (hβ₂ : β₂ ≠ 1)
    (hr₁ : (r₁ : ℝ) = γ₁ * Real.log b / (β₁ - 1))
    (hr₂ : (r₂ : ℝ) = γ₂ * Real.log b / (β₂ - 1)) (n : ℕ) :
    b ^ n * (∫ ω, (logPoissonSample b (-γ₁) β₁ (N₁ ω) *
        logPoissonSample b (-γ₂) β₂ (N₂ ω)) ^ n ∂P) =
      b ^ (twoChannelSheLevequeExponent γ₁ γ₂ β₁ β₂ n) := by
  have hr₁' : (r₁ : ℝ) = logPoissonCalibratedRate b (-γ₁) β₁ := by
    rw [logPoissonCalibratedRate_neg_gamma, hr₁]
  have hr₂' : (r₂ : ℝ) = logPoissonCalibratedRate b (-γ₂) β₂ := by
    rw [logPoissonCalibratedRate_neg_gamma, hr₂]
  rw [integral_pow_mul_logPoissonSample_factor hN₁ hN₂ hindep b (-γ₁) (-γ₂) β₁ β₂ n,
    integral_pow_logPoissonSample_calibrated hb (-γ₁) hβ₁ hr₁' n,
    integral_pow_logPoissonSample_calibrated hb (-γ₂) hβ₂ hr₂' n,
    ← rpow_natCast b n, ← mul_assoc, ← rpow_add hb, ← rpow_add hb,
    twoChannelSheLevequeExponent_def]
  congr 1; ring

end TwoChannelProduct

section FiniteFamilyProduct

/-- Integrability of `∏ i ∈ s, f i (N i ω)` along a mutually independent family `N : ι → Ω → ℕ`
with Poisson marginals on `s`. -/
theorem integrable_finset_prod_of_iIndepFun_poissonMeasure {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ι → Ω → ℕ} (hindep : iIndepFun N P) (s : Finset ι) {r : ι → ℝ≥0}
    (hlaw : ∀ i ∈ s, HasLaw (N i) (poissonMeasure (r i)) P) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) (poissonMeasure (r i))) :
    Integrable (fun ω ↦ ∏ i ∈ s, f i (N i ω)) P := by
  have hind_s : iIndepFun (fun (i : ↥s) ω ↦ N i.1 ω) P := hindep.precomp Subtype.val_injective
  have hpi : HasLaw (fun ω (i : ↥s) ↦ N i.1 ω)
      (Measure.pi (fun i : ↥s ↦ poissonMeasure (r i.1))) P :=
    hind_s.hasLaw_pi (fun i ↦ hlaw i.1 i.2)
  have hint_pi : Integrable (fun x : ↥s → ℕ ↦ ∏ i : ↥s, f i.1 (x i))
      (Measure.pi (fun i : ↥s ↦ poissonMeasure (r i.1))) :=
    Integrable.fintype_prod (fun i ↦ hf i.1 i.2)
  exact (hpi.integrable_fun_comp hint_pi).congr
    (Filter.Eventually.of_forall fun ω ↦ Finset.prod_coe_sort s (fun i ↦ f i (N i ω)))

/-- Factorization of `∫ ω, (∏ i ∈ s, f i (N i ω)) ∂P` along a mutually independent family
`N : ι → Ω → ℕ` with Poisson marginals on `s : Finset ι` (for arbitrary `ι : Type*`). -/
theorem integral_finset_prod_of_iIndepFun_poissonMeasure {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ι → Ω → ℕ} (hindep : iIndepFun N P) (s : Finset ι) {r : ι → ℝ≥0}
    (hlaw : ∀ i ∈ s, HasLaw (N i) (poissonMeasure (r i)) P) (f : ι → ℕ → ℝ) :
    (∫ ω, (∏ i ∈ s, f i (N i ω)) ∂P) = ∏ i ∈ s, ∫ j, f i j ∂poissonMeasure (r i) := by
  have hindep_s : iIndepFun (fun (i : ↥s) ω ↦ N i.1 ω) P := hindep.precomp Subtype.val_injective
  have hmN : ∀ i : ↥s, AEMeasurable (fun ω ↦ N i.1 ω) P := fun i ↦ (hlaw i.1 i.2).aemeasurable
  have hmf : ∀ i : ↥s, AEStronglyMeasurable (f i.1) (P.map (fun ω ↦ N i.1 ω)) := fun _ ↦
    (Measurable.of_discrete).aestronglyMeasurable
  have hprod := hindep_s.integral_fun_prod_comp (f := fun i : ↥s ↦ f i.1) hmN hmf
  rw [← Finset.prod_coe_sort s (fun i ↦ ∫ j, f i j ∂poissonMeasure (r i))]
  calc
    (∫ ω, (∏ i ∈ s, f i (N i ω)) ∂P) = ∫ ω, (∏ i : ↥s, f i.1 (N i.1 ω)) ∂P := by
      congr with ω; exact (Finset.prod_coe_sort s (fun i ↦ f i (N i ω))).symm
    _ = ∏ i : ↥s, ∫ ω, f i.1 (N i.1 ω) ∂P := hprod
    _ = ∏ i : ↥s, ∫ j, f i.1 j ∂poissonMeasure (r i.1) :=
      Finset.prod_congr rfl fun i _ ↦
        (hlaw i.1 i.2).integral_comp (f := f i.1) (Measurable.of_discrete).aestronglyMeasurable

private lemma prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) {b : ℝ} (hb : 0 < b)
    (a : ι → ℝ) : (∏ i ∈ s, b ^ (a i)) = b ^ (∑ i ∈ s, a i) := by
  calc
    (∏ i ∈ s, b ^ (a i)) = ∏ i ∈ s, Real.exp (Real.log b * a i) :=
      Finset.prod_congr rfl fun _ _ ↦ rpow_def_of_pos hb _
    _ = Real.exp (∑ i ∈ s, Real.log b * a i) := (Real.exp_sum s _).symm
    _ = b ^ (∑ i ∈ s, a i) := by rw [rpow_def_of_pos hb, Finset.mul_sum]

/-- Exact `n`-th moment of a finite product of mutually independent log-Poisson channels on
`(Ω, P)` over `s : Finset ι` (with no finiteness assumption on `ι`). -/
theorem integral_pow_prod_logPoissonSample_of_iIndepFun {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ι → Ω → ℕ} (hindep : iIndepFun N P) (s : Finset ι) {r : ι → ℝ≥0}
    (hlaw : ∀ i ∈ s, HasLaw (N i) (poissonMeasure (r i)) P) {b : ℝ} (hb : 0 < b)
    (γ β : ι → ℝ) (n : ℕ) :
    (∫ ω, (∏ i ∈ s, logPoissonSample b (γ i) (β i) (N i ω)) ^ n ∂P) =
      b ^ ((n : ℝ) * ∑ i ∈ s, γ i) * Real.exp (∑ i ∈ s, (β i ^ n - 1) * (r i : ℝ)) := by
  simp_rw [← Finset.prod_pow]
  rw [integral_finset_prod_of_iIndepFun_poissonMeasure hindep s hlaw
    (fun i j ↦ (logPoissonSample b (γ i) (β i) j) ^ n)]
  have hterm : (∏ i ∈ s, ∫ j, (logPoissonSample b (γ i) (β i) j) ^ n ∂poissonMeasure (r i)) =
      ∏ i ∈ s, (b ^ ((n : ℝ) * γ i) * Real.exp ((β i ^ n - 1) * (r i : ℝ))) :=
    Finset.prod_congr rfl fun i _ ↦ integral_pow_logPoissonSample hb (γ i) (β i) (r i) n
  rw [hterm, Finset.prod_mul_distrib, prod_rpow_eq_rpow_sum s hb, ← Finset.mul_sum, Real.exp_sum]

/-- Calibrated multi-channel She–Leveque scaling for a finite product of mutually independent
log-Poisson channels over `s : Finset ι`. -/
theorem mul_pow_integral_pow_prod_logPoissonSample_neg_calibrated_of_iIndepFun {ι Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : ι → Ω → ℕ} (hindep : iIndepFun N P) (s : Finset ι)
    {r : ι → ℝ≥0} (hlaw : ∀ i ∈ s, HasLaw (N i) (poissonMeasure (r i)) P) {b : ℝ} (hb : 0 < b)
    (γ : ι → ℝ) {β : ι → ℝ} (hβ : ∀ i ∈ s, β i ≠ 1)
    (hr : ∀ i ∈ s, (r i : ℝ) = γ i * Real.log b / (β i - 1)) (n : ℕ) :
    b ^ n * (∫ ω, (∏ i ∈ s, logPoissonSample b (-γ i) (β i) (N i ω)) ^ n ∂P) =
      b ^ (multiSheLevequeExponent s γ β n) := by
  simp_rw [← Finset.prod_pow]
  rw [integral_finset_prod_of_iIndepFun_poissonMeasure hindep s hlaw
    (fun i j ↦ (logPoissonSample b (-γ i) (β i) j) ^ n)]
  have hterm : (∏ i ∈ s, ∫ j, (logPoissonSample b (-γ i) (β i) j) ^ n ∂poissonMeasure (r i)) =
      ∏ i ∈ s, b ^ ((-γ i) * ((n : ℝ) - (β i ^ n - 1) / (β i - 1))) :=
    Finset.prod_congr rfl fun i hi ↦ by
      have hri' : (r i : ℝ) = logPoissonCalibratedRate b (-γ i) (β i) := by
        rw [logPoissonCalibratedRate_neg_gamma, hr i hi]
      exact integral_pow_logPoissonSample_calibrated hb (-γ i) (hβ i hi) hri' n
  rw [hterm, prod_rpow_eq_rpow_sum s hb, ← rpow_natCast b n, ← rpow_add hb,
    multiSheLevequeExponent_def]
  congr 1
  have hsum : (∑ i ∈ s, (-γ i) * ((n : ℝ) - (β i ^ n - 1) / (β i - 1))) =
      -(n : ℝ) * (∑ i ∈ s, γ i) + ∑ i ∈ s, γ i * ((β i ^ n - 1) / (β i - 1)) := by
    calc
      (∑ i ∈ s, (-γ i) * ((n : ℝ) - (β i ^ n - 1) / (β i - 1))) =
          ∑ i ∈ s, (-(n : ℝ) * γ i + γ i * ((β i ^ n - 1) / (β i - 1))) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = -(n : ℝ) * (∑ i ∈ s, γ i) + ∑ i ∈ s, γ i * ((β i ^ n - 1) / (β i - 1)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]; ring

/-- Fractional-power multi-scale product expectation along a mutually independent Poisson family:
for `0 < k i` (`i ∈ s`) and `0 < β`,
`∫ ω, ∏ i ∈ s, ((k i) ^ γ * β ^ (N i ω)) ^ α ∂P = (∏ i ∈ s, (k i) ^ (α * γ)) *
Real.exp ((β ^ α - 1) * ∑ i ∈ s, r i)`. -/
theorem integral_prod_rpow_of_iIndepFun {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ι → Ω → ℕ} (hindep : iIndepFun N P) (s : Finset ι) {r : ι → ℝ≥0}
    (hlaw : ∀ i ∈ s, HasLaw (N i) (poissonMeasure (r i)) P) {k : ι → ℝ}
    (hk : ∀ i ∈ s, 0 < k i) (γ : ℝ) {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    (∫ ω, (∏ i ∈ s, ((k i) ^ γ * β ^ (N i ω)) ^ α) ∂P) =
      (∏ i ∈ s, (k i) ^ (α * γ)) * Real.exp ((β ^ α - 1) * ∑ i ∈ s, (r i : ℝ)) := by
  rw [integral_finset_prod_of_iIndepFun_poissonMeasure hindep s hlaw
    (fun i j ↦ ((k i) ^ γ * β ^ j) ^ α)]
  have hterm : (∏ i ∈ s, ∫ j, ((k i) ^ γ * β ^ j) ^ α ∂poissonMeasure (r i)) =
      ∏ i ∈ s, ((k i) ^ (α * γ) * Real.exp ((β ^ α - 1) * (r i : ℝ))) :=
    Finset.prod_congr rfl fun i hi ↦ integral_rpow_logPoissonSample (hk i hi) hβ γ (r i) α
  rw [hterm, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]

private lemma iIndepFun_eval_pi_poissonMeasure {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) :
    iIndepFun (fun i (ω : ι → ℕ) ↦ ω i) (Measure.pi (fun i ↦ poissonMeasure (r i))) :=
  iIndepFun_pi (X := fun _ (j : ℕ) ↦ j) (fun _ ↦ aemeasurable_id)

private lemma hasLaw_eval_pi_poissonMeasure {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) (i : ι) :
    HasLaw (fun ω : ι → ℕ ↦ ω i) (poissonMeasure (r i))
      (Measure.pi (fun i : ι ↦ poissonMeasure (r i))) :=
  (measurePreserving_eval (fun i : ι ↦ poissonMeasure (r i)) i).hasLaw

/-- Integrability of `(∏ i ∈ s, logPoissonSample b (γ i) (β i) (ω i)) ^ n` on
`Measure.pi (fun i : ι ↦ poissonMeasure (r i))`. -/
theorem integrable_pow_prod_logPoissonSample_pi {ι : Type*} [Fintype ι] (r : ι → ℝ≥0)
    (s : Finset ι) (b : ℝ) (γ β : ι → ℝ) (n : ℕ) :
    Integrable (fun ω : ι → ℕ ↦ (∏ i ∈ s, logPoissonSample b (γ i) (β i) (ω i)) ^ n)
      (Measure.pi (fun i : ι ↦ poissonMeasure (r i))) := by
  simp_rw [← Finset.prod_pow]
  exact integrable_finset_prod_of_iIndepFun_poissonMeasure (iIndepFun_eval_pi_poissonMeasure r) s
    (fun i _ ↦ hasLaw_eval_pi_poissonMeasure r i)
    (fun i _ ↦ integrable_pow_logPoissonSample b (γ i) (β i) (r i) n)

/-- Exact `n`-th moment of a finite-subset log-Poisson product on
`Measure.pi (fun i : ι ↦ poissonMeasure (r i))` via `ProbabilityTheory.iIndepFun_pi`. -/
theorem integral_pow_prod_logPoissonSample_pi {ι : Type*} [Fintype ι] (r : ι → ℝ≥0)
    (s : Finset ι) {b : ℝ} (hb : 0 < b) (γ β : ι → ℝ) (n : ℕ) :
    (∫ ω, (∏ i ∈ s, logPoissonSample b (γ i) (β i) (ω i)) ^ n
        ∂Measure.pi (fun i : ι ↦ poissonMeasure (r i))) =
      b ^ ((n : ℝ) * ∑ i ∈ s, γ i) * Real.exp (∑ i ∈ s, (β i ^ n - 1) * (r i : ℝ)) :=
  integral_pow_prod_logPoissonSample_of_iIndepFun (iIndepFun_eval_pi_poissonMeasure r) s
    (fun i _ ↦ hasLaw_eval_pi_poissonMeasure r i) hb γ β n

/-- Calibrated multi-channel She–Leveque scaling on `Measure.pi (fun i : ι ↦ poissonMeasure (r i))`.
-/
theorem mul_pow_integral_pow_prod_logPoissonSample_neg_calibrated_pi {ι : Type*} [Fintype ι]
    (r : ι → ℝ≥0) (s : Finset ι) {b : ℝ} (hb : 0 < b) (γ : ι → ℝ) {β : ι → ℝ}
    (hβ : ∀ i ∈ s, β i ≠ 1) (hr : ∀ i ∈ s, (r i : ℝ) = γ i * Real.log b / (β i - 1)) (n : ℕ) :
    b ^ n * (∫ ω, (∏ i ∈ s, logPoissonSample b (-γ i) (β i) (ω i)) ^ n
        ∂Measure.pi (fun i : ι ↦ poissonMeasure (r i))) =
      b ^ (multiSheLevequeExponent s γ β n) :=
  mul_pow_integral_pow_prod_logPoissonSample_neg_calibrated_of_iIndepFun
    (iIndepFun_eval_pi_poissonMeasure r) s (fun i _ ↦ hasLaw_eval_pi_poissonMeasure r i)
    hb γ hβ hr n

/-- Integrability of `∏ i ∈ s, ((k i) ^ γ * β ^ (ω i)) ^ α` on
`Measure.pi (fun i : ι ↦ poissonMeasure (r i))` when `0 < k i` (`i ∈ s`) and `0 < β`. -/
theorem integrable_prod_rpow_pi {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) (s : Finset ι)
    {k : ι → ℝ} (hk : ∀ i ∈ s, 0 < k i) (γ : ℝ) {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    Integrable (fun ω : ι → ℕ ↦ ∏ i ∈ s, ((k i) ^ γ * β ^ (ω i)) ^ α)
      (Measure.pi (fun i : ι ↦ poissonMeasure (r i))) :=
  integrable_finset_prod_of_iIndepFun_poissonMeasure (iIndepFun_eval_pi_poissonMeasure r) s
    (fun i _ ↦ hasLaw_eval_pi_poissonMeasure r i)
    (fun i hi ↦ integrable_rpow_logPoissonSample (hk i hi) hβ γ (r i) α)

/-- Fractional-power multi-scale product moment identity on
`Measure.pi (fun i : ι ↦ poissonMeasure (r i))` via `ProbabilityTheory.iIndepFun_pi`: for
`0 < k i` (`i ∈ s`) and `0 < β`,
`∫ ω, ∏ i ∈ s, ((k i) ^ γ * β ^ (ω i)) ^ α ∂Measure.pi (fun i ↦ poissonMeasure (r i)) =
(∏ i ∈ s, (k i) ^ (α * γ)) * Real.exp ((β ^ α - 1) * ∑ i ∈ s, r i)`. -/
theorem integral_prod_rpow_pi {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) (s : Finset ι)
    {k : ι → ℝ} (hk : ∀ i ∈ s, 0 < k i) (γ : ℝ) {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    (∫ ω, (∏ i ∈ s, ((k i) ^ γ * β ^ (ω i)) ^ α)
        ∂Measure.pi (fun i : ι ↦ poissonMeasure (r i))) =
      (∏ i ∈ s, (k i) ^ (α * γ)) * Real.exp ((β ^ α - 1) * ∑ i ∈ s, (r i : ℝ)) :=
  integral_prod_rpow_of_iIndepFun (iIndepFun_eval_pi_poissonMeasure r) s
    (fun i _ ↦ hasLaw_eval_pi_poissonMeasure r i) hk γ hβ α

/-- Fractional-power multi-scale product moment identity on the infinite product Poisson space
`Measure.infinitePi (fun i : ι ↦ poissonMeasure (r i))` over an arbitrary index type `ι : Type*`
(without `[Fintype ι]`). -/
theorem integral_prod_rpow_infinitePi {ι : Type*} (r : ι → ℝ≥0) (s : Finset ι)
    {k : ι → ℝ} (hk : ∀ i ∈ s, 0 < k i) (γ : ℝ) {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    (∫ ω, (∏ i ∈ s, ((k i) ^ γ * β ^ (ω i)) ^ α)
        ∂Measure.infinitePi (fun i : ι ↦ poissonMeasure (r i))) =
      (∏ i ∈ s, (k i) ^ (α * γ)) * Real.exp ((β ^ α - 1) * ∑ i ∈ s, (r i : ℝ)) := by
  have hindep : iIndepFun (fun i (ω : ι → ℕ) ↦ ω i)
      (Measure.infinitePi (fun i : ι ↦ poissonMeasure (r i))) :=
    iIndepFun_infinitePi (P := fun i : ι ↦ poissonMeasure (r i))
      (X := fun _ (j : ℕ) ↦ j) (fun _ ↦ measurable_id)
  have hlaw : ∀ i ∈ s, HasLaw (fun ω : ι → ℕ ↦ ω i) (poissonMeasure (r i))
      (Measure.infinitePi (fun i : ι ↦ poissonMeasure (r i))) := fun i _ ↦
    (measurePreserving_eval_infinitePi (fun i : ι ↦ poissonMeasure (r i)) i).hasLaw
  exact integral_prod_rpow_of_iIndepFun hindep s hlaw hk γ hβ α

end FiniteFamilyProduct

/-! ### 6. Concrete benchmark and hypothesis-sharpness witnesses -/

section SharpnessWitnesses

@[simp]
theorem logPoissonCalibratedRate_exp_one_neg_one_two :
    logPoissonCalibratedRate (Real.exp 1) (-1) 2 = 1 := by
  rw [logPoissonCalibratedRate_def, Real.log_exp]; norm_num

/-- Positive benchmark witness on `poissonMeasure 1` at `(b, γ, β) = (Real.exp 1, -1, 2)`:
unit mean, exact second moment `Real.exp 1 > 1`, and negative logarithmic expectation
`Real.log 2 - 1 < 0`. -/
private theorem integral_logPoissonSample_exp_one_calibrated_witness :
    (∫ j, logPoissonSample (Real.exp 1) (-1) 2 j ∂poissonMeasure 1) = 1 ∧
      (∫ j, (logPoissonSample (Real.exp 1) (-1) 2 j) ^ 2 ∂poissonMeasure 1) = Real.exp 1 ∧
      1 < Real.exp 1 ∧
      (∫ j, Real.log (logPoissonSample (Real.exp 1) (-1) 2 j) ∂poissonMeasure 1) =
        Real.log 2 - 1 ∧
      Real.log 2 - 1 < 0 := by
  have hb : 0 < Real.exp 1 := Real.exp_pos 1
  have hβ : (2 : ℝ) ≠ 1 := by norm_num
  have hr : ((1 : ℝ≥0) : ℝ) = logPoissonCalibratedRate (Real.exp 1) (-1) 2 := by simp
  refine ⟨integral_logPoissonSample_calibrated_eq_one hb (-1) hβ hr, ?_, ?_, ?_, ?_⟩
  · rw [integral_sq_logPoissonSample_calibrated hb (-1) hβ hr]; norm_num
  · exact Real.one_lt_exp_iff.mpr one_pos
  · rw [integral_log_logPoissonSample hb (by norm_num) (-1) 1, Real.log_exp, NNReal.coe_one]; ring
  · have hlog :=
      integral_log_logPoissonSample_calibrated_neg hb (by norm_num) hβ (-1) hr one_ne_zero
    rw [integral_log_logPoissonSample hb (by norm_num) (-1) 1, Real.log_exp, NNReal.coe_one] at hlog
    linarith

/-- Sign-flip sharpness witness: at `(b, γ, β) = (Real.exp 1, -1, 2)` on `poissonMeasure 1`,
`b ^ 2 * ∫ j, (logPoissonSample b γ β j) ^ 2 ∂poissonMeasure 1 = Real.exp 3` whereas
`b ^ sheLevequeExponent γ β 2 = Real.exp 1`, and `Real.exp 3 ≠ Real.exp 1`. -/
theorem mul_sq_integral_sq_logPoissonSample_exp_one_ne_rpow_sheLeveque :
    (Real.exp 1) ^ 2 * (∫ j, (logPoissonSample (Real.exp 1) (-1) 2 j) ^ 2 ∂poissonMeasure 1) =
        Real.exp 3 ∧
      (Real.exp 1) ^ (sheLevequeExponent (-1) 2 2) = Real.exp 1 ∧
      (Real.exp 1) ^ 2 * (∫ j, (logPoissonSample (Real.exp 1) (-1) 2 j) ^ 2 ∂poissonMeasure 1) ≠
        (Real.exp 1) ^ (sheLevequeExponent (-1) 2 2) := by
  have hsq : (∫ j, (logPoissonSample (Real.exp 1) (-1) 2 j) ^ 2 ∂poissonMeasure 1) = Real.exp 1 :=
    integral_logPoissonSample_exp_one_calibrated_witness.2.1
  have hlhs :
      (Real.exp 1) ^ 2 * (∫ j, (logPoissonSample (Real.exp 1) (-1) 2 j) ^ 2 ∂poissonMeasure 1) =
        Real.exp 3 := by
    rw [hsq, sq, mul_assoc, ← Real.exp_add, ← Real.exp_add]; norm_num
  have hrhs : (Real.exp 1) ^ (sheLevequeExponent (-1) 2 2) = Real.exp 1 := by
    rw [sheLevequeExponent_two (-1) (by norm_num)]; norm_num
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  exact Real.exp_injective.ne (by norm_num)

/-- Exact characterization of unit mean: for `0 < b`, `β ≠ 1`, and any `r : ℝ≥0`,
`∫ j, logPoissonSample b γ β j ∂poissonMeasure r = 1` holds if and only if
`(r : ℝ) = logPoissonCalibratedRate b γ β`. -/
theorem integral_logPoissonSample_eq_one_iff {b : ℝ} (hb : 0 < b) (γ : ℝ) {β : ℝ} (hβ : β ≠ 1)
    (r : ℝ≥0) :
    (∫ j, logPoissonSample b γ β j ∂poissonMeasure r) = 1 ↔
      (r : ℝ) = logPoissonCalibratedRate b γ β := by
  rw [integral_logPoissonSample, rpow_def_of_pos hb, ← Real.exp_add, Real.exp_eq_one_iff,
    logPoissonCalibratedRate_def, eq_div_iff (sub_ne_zero.mpr hβ)]
  constructor <;> intro h <;> linarith

/-- Sharpness of unit-mean calibration: whenever `0 < b`, `β ≠ 1`, and
`(r : ℝ) ≠ logPoissonCalibratedRate b γ β`, the expectation of `logPoissonSample b γ β` under
`poissonMeasure r` is not equal to `1`. -/
theorem integral_logPoissonSample_ne_one_of_ne_calibratedRate {b : ℝ} (hb : 0 < b) (γ : ℝ)
    {β : ℝ} (hβ : β ≠ 1) {r : ℝ≥0} (hr : (r : ℝ) ≠ logPoissonCalibratedRate b γ β) :
    (∫ j, logPoissonSample b γ β j ∂poissonMeasure r) ≠ 1 :=
  mt (integral_logPoissonSample_eq_one_iff hb γ hβ r).mp hr

/-- Concrete off-calibration witness: at `(b, γ, β) = (Real.exp 1, -1, 2)` and uncalibrated rate
`r = 2 ≠ 1`, the expectation equals `Real.exp 1 ≠ 1`. -/
theorem integral_logPoissonSample_exp_one_rate_two_ne_one :
    (∫ j, logPoissonSample (Real.exp 1) (-1) 2 j ∂poissonMeasure 2) = Real.exp 1 ∧
      (∫ j, logPoissonSample (Real.exp 1) (-1) 2 j ∂poissonMeasure 2) ≠ 1 := by
  have hval : (∫ j, logPoissonSample (Real.exp 1) (-1) 2 j ∂poissonMeasure 2) = Real.exp 1 := by
    rw [integral_logPoissonSample, rpow_neg_one, ← Real.exp_neg, ← Real.exp_add]
    congr 1; norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  exact (Real.one_lt_exp_iff.mpr one_pos).ne'

end SharpnessWitnesses

end PaperLib.ProbabilityTheory
