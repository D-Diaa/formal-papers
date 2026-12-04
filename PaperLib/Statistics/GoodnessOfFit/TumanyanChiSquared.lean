module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Categorical.Basic
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Tumanyan's Growing-Cells Chi-Squared Asymptotics

For multinomial count vectors `N r ~ multinomialMeasure (n r) (p r)` over finite cell types `ι r`
whose cardinalities `k r = Fintype.card (ι r)` diverge along a countably generated filter `l`,
Tumanyan's theorem (1956) establishes asymptotic standard normality of the normalized Pearson
chi-squared statistic
`(∑ i, (N_i - n p_i)^2 / (n p_i) - (k - 1)) / √(2 (k - 1))`
under the sharp uniform expected-count condition `min_i n p_i → ∞`.

The proof proceeds completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) via:
1. exact 1st–4th factorial and central moments of the Poisson distribution together with a uniform
   exponential-moment bound yielding `∫ |((k : ℝ) - r) / √r| ^ m ∂Po(r) ≤ m! * 2 exp 1` for
   all `r ≥ 1` and `m : ℕ`;
2. a Poissonized Lyapunov central limit theorem (`δ = 2`) for independent Poisson cell counts;
3. an `L¹` multinomial perturbation bound for independent multinomial vectors and a Poisson-to-
   multinomial coupling on `poissonMeasure n × Measure.infinitePi (fun _ ↦ categoricalMeasure p)`
   yielding `L¹` vanishing of the normalized chi-squared coupling discrepancy, combined with
   Markov's inequality and metric Slutsky transfer across countably generated filters.

## Main declarations

* `Statistics.tumanyanNormalizedChiSq`, `Statistics.tumanyanNormalizedChiSq_def`,
  `Statistics.tumanyanNormalizedChiSq_comp_equiv`: normalized growing-cells chi-squared statistic
  and reindexing invariance.
* `Statistics.integral_sub_pow_four_poissonMeasure`,
  `Statistics.integral_exp_mul_sub_div_sqrt_poissonMeasure_le`,
  `Statistics.integral_abs_sub_div_sqrt_pow_poissonMeasure_le`: exact fourth central moment and
  uniform standardized exponential and power-moment bounds for Poisson distributions.
* `Statistics.tendstoInDistribution_poissonized_chiSq`: Poissonized growing-cells Lyapunov CLT.
* `Statistics.integral_abs_chiSqSum_add_sub_multinomialMeasure_le`: `L¹` perturbation bound for
  sums of independent multinomial count vectors.
* `Statistics.tendstoInDistribution_tumanyanNormalizedChiSq_multinomialMeasure`,
  `Statistics.tendstoInDistribution_tumanyanNormalizedChiSq`: Tumanyan's theorem for canonical
  multinomial laws and arbitrary `HasLaw` multinomial random vectors along countably generated
  filters.
* `Statistics.exists_tumanyanNormalizedChiSq_witness`: active non-vacuity witness on uniform
  growing finite types `Fin (r + 2)` with `n r = (r + 2) ^ 2`.
-/

@[expose] public section

open Convexity Filter MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal Nat NNReal Topology

namespace Statistics

/-! ### Normalized Growing-Cells Chi-Squared Statistic -/

section Definition

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- Tumanyan's normalized growing-cells Pearson chi-squared statistic
`((∑ i, ((N i : ℝ) - n * p i)^2 / (n * p i)) - (|ι| - 1)) / √(2 * (|ι| - 1))`. -/
noncomputable def tumanyanNormalizedChiSq (n : ℕ) (N : ι → ℕ) (p : ι → ℝ) : ℝ :=
  ((∑ i, ((N i : ℝ) - (n : ℝ) * p i) ^ 2 / ((n : ℝ) * p i)) -
    ((Fintype.card ι : ℝ) - 1)) /
    Real.sqrt (2 * ((Fintype.card ι : ℝ) - 1))

/-- Definitional unfolding of `Statistics.tumanyanNormalizedChiSq`. -/
theorem tumanyanNormalizedChiSq_def (n : ℕ) (N : ι → ℕ) (p : ι → ℝ) :
    tumanyanNormalizedChiSq n N p =
      ((∑ i, ((N i : ℝ) - (n : ℝ) * p i) ^ 2 / ((n : ℝ) * p i)) -
        ((Fintype.card ι : ℝ) - 1)) /
        Real.sqrt (2 * ((Fintype.card ι : ℝ) - 1)) := rfl

/-- Reindexing invariance of `Statistics.tumanyanNormalizedChiSq` under equivalences of finite
cell types. -/
theorem tumanyanNormalizedChiSq_comp_equiv (e : ι' ≃ ι) (n : ℕ) (N : ι → ℕ) (p : ι → ℝ) :
    tumanyanNormalizedChiSq n (N ∘ e) (p ∘ e) = tumanyanNormalizedChiSq n N p := by
  simp only [tumanyanNormalizedChiSq_def, Function.comp_apply, Fintype.card_congr e]
  rw [Fintype.sum_equiv e _ (fun i ↦ ((N i : ℝ) - (n : ℝ) * p i) ^ 2 / ((n : ℝ) * p i))
    fun _ ↦ rfl]

private lemma measurable_chiSqSum (n : ℕ) (p : ι → ℝ) :
    Measurable fun K : ι → ℕ ↦ ∑ i, ((K i : ℝ) - (n : ℝ) * p i) ^ 2 / ((n : ℝ) * p i) :=
  Finset.measurable_sum _ fun i _ ↦
    (((measurable_from_nat.comp (measurable_pi_apply i)).sub_const _).pow_const 2).div_const _

private lemma measurable_tumanyanNormalizedChiSq (n : ℕ) (p : ι → ℝ) :
    Measurable fun K : ι → ℕ ↦ tumanyanNormalizedChiSq n K p := by
  simp only [tumanyanNormalizedChiSq_def]
  exact ((measurable_chiSqSum n p).sub_const _).div_const _

end Definition

/-! ### Exact Centered Poisson Moments and Uniform Standardized Exponential Bound -/

section PoissonMoments

private lemma integrable_descFactorial_poissonMeasure (r : ℝ≥0) (m : ℕ) :
    Integrable (fun k : ℕ ↦ (k.descFactorial m : ℝ)) (poissonMeasure r) := by
  refine (TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r
    (Nat.cast_nonneg m)).mono' (by fun_prop) (.of_forall fun k ↦ ?_)
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.rpow_natCast]
  exact_mod_cast Nat.descFactorial_le_pow k m

private lemma integral_descFactorial_poissonMeasure (r : ℝ≥0) (m : ℕ) :
    ∫ k : ℕ, (k.descFactorial m : ℝ) ∂poissonMeasure r = (r : ℝ) ^ m := by
  rw [integral_poissonMeasure]
  simpa only [smul_eq_mul] using
    (TauCeti.Probability.hasSum_descFactorial_poissonMeasure r m).tsum_eq

private lemma integrable_natCast_pow_poissonMeasure (r : ℝ≥0) (m : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ m) (poissonMeasure r) := by
  simpa only [Real.rpow_natCast] using
    TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (Nat.cast_nonneg m)

private lemma sub_pow_four_eq_desc (k : ℕ) (r : ℝ) :
    ((k : ℝ) - r) ^ 4 = (k.descFactorial 4 : ℝ) + (6 - 4 * r) * (k.descFactorial 3 : ℝ) +
      (7 - 12 * r + 6 * r ^ 2) * (k.descFactorial 2 : ℝ) +
      (1 - 4 * r + 6 * r ^ 2 - 4 * r ^ 3) * (k.descFactorial 1 : ℝ) + r ^ 4 := by
  by_cases hk : k < 4
  · interval_cases k <;> norm_num [Nat.descFactorial_succ] <;> ring
  · have h4 : k.descFactorial 4 = (k - 3) * ((k - 2) * ((k - 1) * k)) := by
      simp [Nat.descFactorial_succ]
    have h3 : k.descFactorial 3 = (k - 2) * ((k - 1) * k) := by simp [Nat.descFactorial_succ]
    have h2 : k.descFactorial 2 = (k - 1) * k := by simp [Nat.descFactorial_succ]
    have h1 : k.descFactorial 1 = k := Nat.descFactorial_one k
    rw [h4, h3, h2, h1]
    push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k),
      Nat.cast_sub (by omega : 3 ≤ k)]
    ring

private lemma integral_sub_pow_two_poissonMeasure (r : ℝ≥0) :
    ∫ k : ℕ, ((k : ℝ) - (r : ℝ)) ^ 2 ∂poissonMeasure r = (r : ℝ) := by
  have hvar := TauCeti.Probability.variance_natCast_poissonMeasure r
  rw [variance_eq_integral (by fun_prop), TauCeti.Probability.integral_natCast_poissonMeasure]
    at hvar
  exact hvar

/-- Exact fourth central moment of a Poisson count `k ~ poissonMeasure r`:
`∫ ((k : ℝ) - r) ^ 4 ∂poissonMeasure r = 3 * r ^ 2 + r`. -/
theorem integral_sub_pow_four_poissonMeasure (r : ℝ≥0) :
    ∫ k : ℕ, ((k : ℝ) - (r : ℝ)) ^ 4 ∂poissonMeasure r = 3 * (r : ℝ) ^ 2 + (r : ℝ) := by
  have hd4 := integrable_descFactorial_poissonMeasure r 4
  have hd3 := (integrable_descFactorial_poissonMeasure r 3).const_mul (6 - 4 * (r : ℝ))
  have hd2 := (integrable_descFactorial_poissonMeasure r 2).const_mul
    (7 - 12 * (r : ℝ) + 6 * (r : ℝ) ^ 2)
  have hd1 := (integrable_descFactorial_poissonMeasure r 1).const_mul
    (1 - 4 * (r : ℝ) + 6 * (r : ℝ) ^ 2 - 4 * (r : ℝ) ^ 3)
  have hd0 := integrable_const (μ := poissonMeasure r) ((r : ℝ) ^ 4)
  have hd43 : Integrable (fun k : ℕ ↦ (k.descFactorial 4 : ℝ) +
      (6 - 4 * (r : ℝ)) * (k.descFactorial 3 : ℝ)) (poissonMeasure r) := hd4.add hd3
  have hd432 : Integrable (fun k : ℕ ↦ (k.descFactorial 4 : ℝ) +
      (6 - 4 * (r : ℝ)) * (k.descFactorial 3 : ℝ) +
      (7 - 12 * (r : ℝ) + 6 * (r : ℝ) ^ 2) * (k.descFactorial 2 : ℝ)) (poissonMeasure r) :=
    hd43.add hd2
  have hd4321 : Integrable (fun k : ℕ ↦ (k.descFactorial 4 : ℝ) +
      (6 - 4 * (r : ℝ)) * (k.descFactorial 3 : ℝ) +
      (7 - 12 * (r : ℝ) + 6 * (r : ℝ) ^ 2) * (k.descFactorial 2 : ℝ) +
      (1 - 4 * (r : ℝ) + 6 * (r : ℝ) ^ 2 - 4 * (r : ℝ) ^ 3) * (k.descFactorial 1 : ℝ))
      (poissonMeasure r) := hd432.add hd1
  simp_rw [sub_pow_four_eq_desc _ (r : ℝ)]
  rw [integral_add hd4321 hd0, integral_add hd432 hd1, integral_add hd43 hd2, integral_add hd4 hd3,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
    one_smul, integral_descFactorial_poissonMeasure, integral_descFactorial_poissonMeasure,
    integral_descFactorial_poissonMeasure, integral_descFactorial_poissonMeasure]
  ring

private lemma integrable_exp_mul_sub_div_sqrt_poissonMeasure (r : ℝ≥0) (t : ℝ) :
    Integrable (fun k : ℕ ↦ Real.exp (t * (((k : ℝ) - (r : ℝ)) / Real.sqrt (r : ℝ))))
      (poissonMeasure r) := by
  let u : ℝ := t / Real.sqrt (r : ℝ)
  have hint : Integrable (fun k : ℕ ↦ Real.exp (u * (k : ℝ))) (poissonMeasure r) :=
    (integrable_map_measure (f := (Nat.cast : ℕ → ℝ)) (by fun_prop) (by fun_prop)).1
      (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r u)
  have heq : (fun k : ℕ ↦ Real.exp (t * (((k : ℝ) - (r : ℝ)) / Real.sqrt (r : ℝ)))) =
      fun k : ℕ ↦ Real.exp (-((r : ℝ) * u)) * Real.exp (u * (k : ℝ)) := by
    ext k; rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
  rw [heq]; exact hint.const_mul _

/-- Uniform exponential moment bound for standardized Poisson random variables: whenever `1 ≤ r`
and `|t| ≤ 1`, `∫ exp (t * ((k - r) / √r)) ∂poissonMeasure r ≤ exp 1`. -/
theorem integral_exp_mul_sub_div_sqrt_poissonMeasure_le {r : ℝ≥0} (hr : 1 ≤ (r : ℝ))
    {t : ℝ} (ht : |t| ≤ 1) :
    ∫ k : ℕ, Real.exp (t * (((k : ℝ) - (r : ℝ)) / Real.sqrt (r : ℝ))) ∂poissonMeasure r ≤
      Real.exp 1 := by
  let u : ℝ := t / Real.sqrt (r : ℝ)
  have hr_pos : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one hr
  have hsqrt_ge : 1 ≤ Real.sqrt (r : ℝ) := by simpa using Real.sqrt_le_sqrt hr
  have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := lt_of_lt_of_le zero_lt_one hsqrt_ge
  have hu_abs : |u| ≤ 1 := by
    dsimp only [u]; rw [abs_div, abs_of_pos hsqrt_pos]
    exact (div_le_div_of_nonneg_right ht hsqrt_pos.le).trans
      (div_le_one_of_le₀ hsqrt_ge hsqrt_pos.le)
  have hexp_eval :
      ∫ k : ℕ, Real.exp (t * (((k : ℝ) - (r : ℝ)) / Real.sqrt (r : ℝ))) ∂poissonMeasure r =
        Real.exp ((r : ℝ) * (Real.exp u - 1 - u)) := by
    have hrew : (fun k : ℕ ↦ Real.exp (t * (((k : ℝ) - (r : ℝ)) / Real.sqrt (r : ℝ)))) =
        fun k : ℕ ↦ Real.exp (-((r : ℝ) * u)) * Real.exp (u * (k : ℝ)) := by
      ext k; rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
    have hmgf : ∫ k : ℕ, Real.exp (u * (k : ℝ)) ∂poissonMeasure r =
        Real.exp ((r : ℝ) * (Real.exp u - 1)) := by
      have h1 := congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure r) u
      rw [mgf, integral_map (by fun_prop) (by fun_prop)] at h1
      exact h1
    rw [hrew, integral_const_mul, hmgf, ← Real.exp_add]; congr 1; ring
  rw [hexp_eval, Real.exp_le_exp]
  have hquad : Real.exp u - 1 - u ≤ u ^ 2 :=
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hu_abs)
  have hu_sq : u ^ 2 ≤ (r : ℝ)⁻¹ := by
    dsimp only [u]; rw [div_pow, Real.sq_sqrt hr_pos.le, ← sq_abs t, ← one_div]
    exact div_le_div_of_nonneg_right (by nlinarith [abs_nonneg t]) hr_pos.le
  calc (r : ℝ) * (Real.exp u - 1 - u)
      ≤ (r : ℝ) * (r : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (hquad.trans hu_sq) hr_pos.le
    _ = 1 := mul_inv_cancel₀ hr_pos.ne'

private lemma abs_pow_le_factorial_mul_exp_add {x : ℝ} (m : ℕ) :
    |x| ^ m ≤ (m.factorial : ℝ) * (Real.exp (1 * x) + Real.exp (-1 * x)) := by
  have hfac : (0 : ℝ) < m.factorial := by positivity
  have h1 : |x| ^ m ≤ (m.factorial : ℝ) * Real.exp |x| :=
    ((div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) m)).trans_eq
      (mul_comm _ _)
  have h2 : Real.exp |x| ≤ Real.exp (1 * x) + Real.exp (-1 * x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, one_mul]; linarith [Real.exp_pos (-1 * x)]
    · rw [abs_of_nonpos hx, neg_one_mul]; linarith [Real.exp_pos (1 * x)]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hfac.le)

private lemma integrable_abs_sub_div_sqrt_pow_poissonMeasure (r : ℝ≥0) (m : ℕ) :
    Integrable (fun k : ℕ ↦ |((k : ℝ) - (r : ℝ)) / Real.sqrt (r : ℝ)| ^ m)
      (poissonMeasure r) := by
  have hdom : Integrable (fun k : ℕ ↦ (m.factorial : ℝ) *
      (Real.exp (1 * (((k : ℝ) - (r : ℝ)) / Real.sqrt (r : ℝ))) +
        Real.exp (-1 * (((k : ℝ) - (r : ℝ)) / Real.sqrt (r : ℝ))))) (poissonMeasure r) :=
    ((integrable_exp_mul_sub_div_sqrt_poissonMeasure r 1).add
      (integrable_exp_mul_sub_div_sqrt_poissonMeasure r (-1))).const_mul _
  exact hdom.mono' (by fun_prop) (.of_forall fun k ↦ by
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact abs_pow_le_factorial_mul_exp_add m)

/-- Uniform standardized moment bound for Poisson counts: for every `r ≥ 1` and `m : ℕ`,
`∫ |((k : ℝ) - r) / √r| ^ m ∂poissonMeasure r ≤ m! * (2 * exp 1)`. -/
theorem integral_abs_sub_div_sqrt_pow_poissonMeasure_le {r : ℝ≥0} (hr : 1 ≤ (r : ℝ)) (m : ℕ) :
    ∫ k : ℕ, |((k : ℝ) - (r : ℝ)) / Real.sqrt (r : ℝ)| ^ m ∂poissonMeasure r ≤
      (m.factorial : ℝ) * (2 * Real.exp 1) := by
  have hint_pos := integrable_exp_mul_sub_div_sqrt_poissonMeasure r 1
  have hint_neg := integrable_exp_mul_sub_div_sqrt_poissonMeasure r (-1)
  have hdom : Integrable (fun k : ℕ ↦ (m.factorial : ℝ) *
      (Real.exp (1 * (((k : ℝ) - (r : ℝ)) / Real.sqrt (r : ℝ))) +
        Real.exp (-1 * (((k : ℝ) - (r : ℝ)) / Real.sqrt (r : ℝ))))) (poissonMeasure r) :=
    (hint_pos.add hint_neg).const_mul _
  refine (integral_mono (integrable_abs_sub_div_sqrt_pow_poissonMeasure r m) hdom
    fun k ↦ abs_pow_le_factorial_mul_exp_add m).trans ?_
  rw [integral_const_mul, integral_add hint_pos hint_neg]
  have hb1 := integral_exp_mul_sub_div_sqrt_poissonMeasure_le hr (t := 1) (by norm_num)
  have hb2 := integral_exp_mul_sub_div_sqrt_poissonMeasure_le hr (t := -1) (by norm_num)
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end PoissonMoments

/-! ### Poissonized Growing-Cells Lyapunov Central Limit Theorem -/

section PoissonizedCLT

private lemma sub_one_pow_four_le {a : ℝ} (ha : 0 ≤ a) : (a - 1) ^ 4 ≤ 8 * (a ^ 4 + 1) := by
  have h1 : (a - 1) ^ 4 ≤ (a + 1) ^ 4 := by
    have hsq : (a - 1) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (a - 1), sq_nonneg (a + 1)]
  have h2 : 8 * (a ^ 4 + 1) - (a + 1) ^ 4 = (a - 1) ^ 2 * (7 * a ^ 2 + 10 * a + 7) := by ring
  have h3 : 0 ≤ (a - 1) ^ 2 * (7 * a ^ 2 + 10 * a + 7) := mul_nonneg (sq_nonneg _) (by positivity)
  linarith

private lemma integrable_sub_sq_poissonMeasure (r : ℝ≥0) :
    Integrable (fun m : ℕ ↦ ((m : ℝ) - (r : ℝ)) ^ 2) (poissonMeasure r) := by
  refine ((integrable_natCast_pow_poissonMeasure r 2).const_mul 2 |>.add
    (integrable_const (2 * (r : ℝ) ^ 2))).mono' (by fun_prop) (.of_forall fun m ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg ((m : ℝ) + r)]

private lemma integrable_sub_pow_four_poissonMeasure (r : ℝ≥0) :
    Integrable (fun m : ℕ ↦ ((m : ℝ) - (r : ℝ)) ^ 4) (poissonMeasure r) := by
  refine ((integrable_natCast_pow_poissonMeasure r 4).const_mul 8 |>.add
    (integrable_const (8 * (r : ℝ) ^ 4))).mono' (by fun_prop) (.of_forall fun m ↦ ?_)
  rw [Real.norm_of_nonneg (Even.pow_nonneg (by decide) _)]; dsimp only [Pi.add_apply]
  have hsq1 : ((m : ℝ) - r) ^ 2 ≤ 2 * ((m : ℝ) ^ 2 + (r : ℝ) ^ 2) := by
    nlinarith [sq_nonneg ((m : ℝ) + r)]
  have hsq2 : ((m : ℝ) ^ 2 + (r : ℝ) ^ 2) ^ 2 ≤ 2 * ((m : ℝ) ^ 4 + (r : ℝ) ^ 4) := by
    nlinarith [sq_nonneg ((m : ℝ) ^ 2 - (r : ℝ) ^ 2)]
  have hsq3 : (((m : ℝ) - r) ^ 2) ^ 2 ≤ (2 * ((m : ℝ) ^ 2 + (r : ℝ) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) hsq1 2
  linarith [show ((m : ℝ) - r) ^ 4 = (((m : ℝ) - r) ^ 2) ^ 2 by ring]

private lemma integral_poisson_stdSq_sub_one (r : ℝ≥0) (hr : 0 < (r : ℝ)) (c : ℝ) :
    ∫ m : ℕ, (((m : ℝ) - (r : ℝ)) ^ 2 / (r : ℝ) - 1) / c ∂poissonMeasure r = 0 := by
  rw [integral_div,
    integral_sub ((integrable_sub_sq_poissonMeasure r).div_const _) (integrable_const 1),
    integral_div, integral_sub_pow_two_poissonMeasure, div_self hr.ne', integral_const,
    probReal_univ, one_smul, sub_self, zero_div]

private lemma integral_poisson_stdSq_sub_one_sq (r : ℝ≥0) (hr : 0 < (r : ℝ))
    {k : ℝ} (hk : 0 < k) :
    ∫ m : ℕ, ((((m : ℝ) - (r : ℝ)) ^ 2 / (r : ℝ) - 1) / Real.sqrt (2 * k)) ^ 2
        ∂poissonMeasure r =
      k⁻¹ + (2 * k * (r : ℝ))⁻¹ := by
  have hrew : (fun m : ℕ ↦ ((((m : ℝ) - r) ^ 2 / (r : ℝ) - 1) / Real.sqrt (2 * k)) ^ 2) =
      fun m : ℕ ↦ (((m : ℝ) - r) ^ 4 / (r : ℝ) ^ 2 -
        2 * (((m : ℝ) - r) ^ 2 / (r : ℝ)) + 1) / (2 * k) := by
    ext m; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  have hi4 := (integrable_sub_pow_four_poissonMeasure r).div_const ((r : ℝ) ^ 2)
  have hi2 := ((integrable_sub_sq_poissonMeasure r).div_const (r : ℝ)).const_mul 2
  have hi42 : Integrable (fun m : ℕ ↦ ((m : ℝ) - r) ^ 4 / (r : ℝ) ^ 2 -
      2 * (((m : ℝ) - r) ^ 2 / (r : ℝ))) (poissonMeasure r) := hi4.sub hi2
  rw [hrew, integral_div, integral_add hi42 (integrable_const 1), integral_sub hi4 hi2,
    integral_div, integral_sub_pow_four_poissonMeasure, integral_const_mul, integral_div,
    integral_sub_pow_two_poissonMeasure, integral_const, probReal_univ, one_smul]
  field_simp [hr.ne', hk.ne']; ring

/-- **Poissonized growing-cells Lyapunov CLT**: under independent Poisson cell counts
`y_i ~ poissonMeasure (n r * p r i)` with `Fintype.card (ι r) → ∞` and uniform expected-count
growth `∀ C, ∀ᶠ r, ∀ i, C ≤ n r * p r i`, the centered and normalized chi-squared sum converges
in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_poissonized_chiSq
    {ι : ℕ → Type*} [∀ r, Fintype (ι r)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (n : ℕ → ℕ) (p : ∀ r, StdSimplex ℝ≥0 (ι r)) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hcard : Tendsto (fun r ↦ Fintype.card (ι r)) atTop atTop)
    (hnp : ∀ C : ℝ, ∀ᶠ r in atTop, ∀ i : ι r, C ≤ (n r : ℝ) * (p r).weights i) :
    TendstoInDistribution
      (fun r (y : ι r → ℕ) ↦
        ((∑ i, ((y i : ℝ) - (n r : ℝ) * (p r).weights i) ^ 2 /
          ((n r : ℝ) * (p r).weights i)) - (Fintype.card (ι r) : ℝ)) /
          Real.sqrt (2 * (Fintype.card (ι r) : ℝ)))
      atTop Z (fun r ↦ Measure.pi fun i ↦ poissonMeasure ((n r : ℝ≥0) * (p r).weights i)) P' := by
  classical
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((hcard.eventually (eventually_ge_atTop 2)).and (hnp 1))
  let k : ℕ → ℕ := fun r ↦ Fintype.card (ι r)
  let e : ∀ r, Fin (k r) ≃ ι r := fun r ↦ (Fintype.equivFin (ι r)).symm
  let Q : ∀ r, Measure (ι r → ℕ) :=
    fun r ↦ Measure.pi fun i ↦ poissonMeasure ((n r : ℝ≥0) * (p r).weights i)
  let term (r : ℕ) (i : ι r) (m : ℕ) : ℝ :=
    (((m : ℝ) - (n r : ℝ) * (p r).weights i) ^ 2 /
      ((n r : ℝ) * (p r).weights i) - 1) / Real.sqrt (2 * (k r : ℝ))
  let X (r j : ℕ) (y : ι r → ℕ) : ℝ :=
    if hr : R₀ ≤ r then if hj : j < k r then term r (e r ⟨j, hj⟩) (y (e r ⟨j, hj⟩)) else 0
    else 0
  have hQ_eval : ∀ r (i : ι r),
      MeasurePreserving (fun y : ι r → ℕ ↦ y i) (Q r)
        (poissonMeasure ((n r : ℝ≥0) * (p r).weights i)) :=
    fun r i ↦ measurePreserving_eval (fun j ↦ poissonMeasure ((n r : ℝ≥0) * (p r).weights j)) i
  have hmeas : ∀ r, ∀ j < k r, AEStronglyMeasurable (X r j) (Q r) := by
    intro r j hj
    by_cases hr : R₀ ≤ r
    · simp only [X, hr, hj, ↓reduceDIte, term]
      have hcoord : Measurable fun y : ι r → ℕ ↦ (y (e r ⟨j, hj⟩) : ℝ) :=
        measurable_from_nat.comp (measurable_pi_apply (e r ⟨j, hj⟩))
      exact ((((hcoord.sub measurable_const).pow_const 2).div_const _).sub
        measurable_const).div_const _ |>.aestronglyMeasurable
    · simp only [X, hr, ↓reduceDIte]; exact aestronglyMeasurable_const
  have hint_m8 (r : ℕ) (i : ι r) :
      Integrable (fun y : ι r → ℕ ↦
        |((y i : ℝ) - (n r : ℝ) * (p r).weights i) /
          Real.sqrt ((n r : ℝ) * (p r).weights i)| ^ 8) (Q r) := by
    have hint_po :=
      integrable_abs_sub_div_sqrt_pow_poissonMeasure ((n r : ℝ≥0) * (p r).weights i) 8
    have hg : AEStronglyMeasurable (fun m : ℕ ↦
        |((m : ℝ) - (n r : ℝ) * (p r).weights i) /
          Real.sqrt ((n r : ℝ) * (p r).weights i)| ^ 8) ((Q r).map (fun y ↦ y i)) :=
      Measurable.of_discrete.aestronglyMeasurable
    refine (integrable_map_measure hg (measurable_pi_apply i).aemeasurable).1 ?_
    rw [(hQ_eval r i).map_eq]
    simpa only [NNReal.coe_mul, NNReal.coe_natCast] using hint_po
  have hX_pow4_le (r j : ℕ) (hr : R₀ ≤ r) (hj : j < k r) (y : ι r → ℕ) :
      |X r j y| ^ (2 + (2 : ℝ)) ≤
        (8 * (|((y (e r ⟨j, hj⟩) : ℝ) - (n r : ℝ) * (p r).weights (e r ⟨j, hj⟩)) /
          Real.sqrt ((n r : ℝ) * (p r).weights (e r ⟨j, hj⟩))| ^ 8 + 1)) /
            (2 * (k r : ℝ)) ^ 2 := by
    let i := e r ⟨j, hj⟩
    let lam : ℝ := (n r : ℝ) * (p r).weights i
    let W : ℝ := ((y i : ℝ) - lam) / Real.sqrt lam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((hR₀ r hr).2 i)
    have hW_sq : W ^ 2 = ((y i : ℝ) - lam) ^ 2 / lam := by
      dsimp only [W]; rw [div_pow, Real.sq_sqrt hlam_pos.le]
    have hX_eq : X r j y = (W ^ 2 - 1) / Real.sqrt (2 * (k r : ℝ)) := by
      simp only [X, hr, hj, ↓reduceDIte, term, i, lam, hW_sq]
    have hpow : |X r j y| ^ (2 + (2 : ℝ)) = X r j y ^ 4 := by
      rw [show (2 : ℝ) + 2 = (4 : ℕ) by norm_num, Real.rpow_natCast,
        ← Even.pow_abs (by decide) (X r j y)]
    have hsq_sq : Real.sqrt (2 * (k r : ℝ)) ^ 4 = (2 * (k r : ℝ)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    have hW8 : (W ^ 2) ^ 4 = |W| ^ 8 := by rw [← pow_mul, ← Even.pow_abs (by decide)]
    rw [hpow, hX_eq, div_pow, hsq_sq]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    simpa only [W, lam, hW8] using sub_one_pow_four_le (sq_nonneg W)
  have hint : ∀ r, ∀ j < k r, Integrable (fun y ↦ |X r j y| ^ (2 + (2 : ℝ))) (Q r) := by
    intro r j hj
    by_cases hr : R₀ ≤ r
    · have hdom : Integrable (fun y : ι r → ℕ ↦
          (8 * (|((y (e r ⟨j, hj⟩) : ℝ) - (n r : ℝ) * (p r).weights (e r ⟨j, hj⟩)) /
            Real.sqrt ((n r : ℝ) * (p r).weights (e r ⟨j, hj⟩))| ^ 8 + 1)) /
              (2 * (k r : ℝ)) ^ 2) (Q r) :=
        (((hint_m8 r (e r ⟨j, hj⟩)).add (integrable_const 1)).const_mul 8).div_const _
      exact hdom.mono'
        ((continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num))).comp_aestronglyMeasurable
          (hmeas r j hj))
        (.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact hX_pow4_le r j hr hj y)
    · have h0 : (fun y : ι r → ℕ ↦ |X r j y| ^ (2 + (2 : ℝ))) = fun _ ↦ 0 := by
        ext y; simp [X, hr]
      rw [h0]; exact integrable_zero _ _ _
  let M₈ : ℝ := 2 * ((Nat.factorial 8 : ℝ) * (2 * Real.exp 1) + 1)
  have hlyap : Tendsto (fun r ↦ ∑ j ∈ Finset.range (k r),
      ∫ y, |X r j y| ^ (2 + (2 : ℝ)) ∂Q r) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun r ↦ Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_
      ((tendsto_const_nhds (x := M₈)).div_atTop (tendsto_natCast_atTop_atTop.comp hcard))
    filter_upwards [eventually_ge_atTop R₀] with r hr
    have hk_pos : (0 : ℝ) < k r := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (hR₀ r hr).1)
    have hterm_le : ∀ j ∈ Finset.range (k r),
        ∫ y, |X r j y| ^ (2 + (2 : ℝ)) ∂Q r ≤ M₈ / (k r : ℝ) ^ 2 := fun j hj ↦ by
      have hj' : j < k r := Finset.mem_range.mp hj
      let i := e r ⟨j, hj'⟩
      have hlam_ge : 1 ≤ (n r : ℝ) * (p r).weights i := (hR₀ r hr).2 i
      have hdom : Integrable (fun y : ι r → ℕ ↦
          (8 * (|((y i : ℝ) - (n r : ℝ) * (p r).weights i) /
            Real.sqrt ((n r : ℝ) * (p r).weights i)| ^ 8 + 1)) / (2 * (k r : ℝ)) ^ 2) (Q r) :=
        (((hint_m8 r i).add (integrable_const 1)).const_mul 8).div_const _
      have hm8_int : ∫ y : ι r → ℕ, |((y i : ℝ) - (n r : ℝ) * (p r).weights i) /
          Real.sqrt ((n r : ℝ) * (p r).weights i)| ^ 8 ∂Q r ≤
          (Nat.factorial 8 : ℝ) * (2 * Real.exp 1) := by
        rw [show ∫ y : ι r → ℕ, |((y i : ℝ) - (n r : ℝ) * (p r).weights i) /
              Real.sqrt ((n r : ℝ) * (p r).weights i)| ^ 8 ∂Q r =
            ∫ m : ℕ, |((m : ℝ) - ((n r : ℝ≥0) * (p r).weights i : ℝ≥0)) /
              Real.sqrt ((n r : ℝ≥0) * (p r).weights i : ℝ≥0)| ^ 8
                ∂poissonMeasure ((n r : ℝ≥0) * (p r).weights i) by
          rw [← (hQ_eval r i).map_eq, integral_map (measurable_pi_apply i).aemeasurable
            Measurable.of_discrete.aestronglyMeasurable]
          simp only [NNReal.coe_mul, NNReal.coe_natCast]]
        exact integral_abs_sub_div_sqrt_pow_poissonMeasure_le
          (by simpa [NNReal.coe_mul, NNReal.coe_natCast] using hlam_ge) 8
      refine (integral_mono (hint r j hj') hdom (fun y ↦ hX_pow4_le r j hr hj' y)).trans ?_
      rw [integral_div, integral_const_mul, integral_add (hint_m8 r i) (integrable_const 1),
        integral_const, probReal_univ, one_smul]
      have hnum : 8 * ((∫ y : ι r → ℕ, |((y i : ℝ) - (n r : ℝ) * (p r).weights i) /
          Real.sqrt ((n r : ℝ) * (p r).weights i)| ^ 8 ∂Q r) + 1) ≤ 4 * M₈ := by
        dsimp only [M₈]; linarith
      calc (8 * ((∫ y : ι r → ℕ, |((y i : ℝ) - (n r : ℝ) * (p r).weights i) /
              Real.sqrt ((n r : ℝ) * (p r).weights i)| ^ 8 ∂Q r) + 1)) /
            (2 * (k r : ℝ)) ^ 2
          ≤ (4 * M₈) / (2 * (k r : ℝ)) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = M₈ / (k r : ℝ) ^ 2 := by ring
    calc ∑ j ∈ Finset.range (k r), ∫ y, |X r j y| ^ (2 + (2 : ℝ)) ∂Q r
        ≤ ∑ _j ∈ Finset.range (k r), M₈ / (k r : ℝ) ^ 2 := Finset.sum_le_sum hterm_le
      _ = M₈ / (k r : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hk_pos.ne']
  have hindep : ∀ r, iIndepFun ((Finset.range (k r)).restrict (X r)) (Q r) := by
    intro r
    have hpi : iIndepFun (fun (i : ι r) (y : ι r → ℕ) ↦ y i) (Q r) :=
      iIndepFun_pi (μ := fun i ↦ poissonMeasure ((n r : ℝ≥0) * (p r).weights i))
        (X := fun _ ↦ (id : ℕ → ℕ)) (fun _ ↦ aemeasurable_id)
    let idx (j : Finset.range (k r)) : ι r := e r ⟨j.1, Finset.mem_range.mp j.2⟩
    have hidx_inj : Function.Injective idx := fun a b hab ↦
      Subtype.ext (Fin.mk.inj ((e r).injective hab))
    let g (j : Finset.range (k r)) (m : ℕ) : ℝ := if R₀ ≤ r then term r (idx j) m else 0
    have hcomp := (hpi.precomp hidx_inj).comp g (fun _ ↦ measurable_from_nat)
    have hfun : ((Finset.range (k r)).restrict (X r)) = fun j y ↦ g j (y (idx j)) := by
      funext j y
      simp only [Finset.restrict, X, g, idx, Finset.mem_range.mp j.2, ↓reduceDIte]
      split_ifs <;> rfl
    rwa [hfun]
  have hmean_term (r : ℕ) (hr : R₀ ≤ r) (i : ι r) :
      ∫ y : ι r → ℕ, term r i (y i) ∂Q r = 0 := by
    have hlam_pos : 0 < (n r : ℝ) * (p r).weights i := lt_of_lt_of_le zero_lt_one ((hR₀ r hr).2 i)
    rw [show ∫ y : ι r → ℕ, term r i (y i) ∂Q r =
        ∫ m : ℕ, (((m : ℝ) - ((n r : ℝ≥0) * (p r).weights i : ℝ≥0)) ^ 2 /
          ((n r : ℝ≥0) * (p r).weights i : ℝ≥0) - 1) / Real.sqrt (2 * (k r : ℝ))
            ∂poissonMeasure ((n r : ℝ≥0) * (p r).weights i) by
      rw [← (hQ_eval r i).map_eq, integral_map (measurable_pi_apply i).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
      simp only [term, NNReal.coe_mul, NNReal.coe_natCast]]
    exact integral_poisson_stdSq_sub_one _ (by simpa using hlam_pos) _
  have hmean : ∀ r, ∀ j < k r, ∫ y, X r j y ∂Q r = 0 := fun r j hj ↦ by
    by_cases hr : R₀ ≤ r
    · simp only [X, hr, hj, ↓reduceDIte]; exact hmean_term r hr _
    · simp only [X, hr, ↓reduceDIte, integral_zero]
  have hvar_term (r : ℕ) (hr : R₀ ≤ r) (i : ι r) :
      ∫ y : ι r → ℕ, term r i (y i) ^ 2 ∂Q r =
        (k r : ℝ)⁻¹ + (2 * (k r : ℝ) * ((n r : ℝ) * (p r).weights i))⁻¹ := by
    have hlam_pos : 0 < (n r : ℝ) * (p r).weights i := lt_of_lt_of_le zero_lt_one ((hR₀ r hr).2 i)
    have hk_pos : 0 < (k r : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (hR₀ r hr).1)
    rw [show ∫ y : ι r → ℕ, term r i (y i) ^ 2 ∂Q r =
        ∫ m : ℕ, ((((m : ℝ) - ((n r : ℝ≥0) * (p r).weights i : ℝ≥0)) ^ 2 /
          ((n r : ℝ≥0) * (p r).weights i : ℝ≥0) - 1) / Real.sqrt (2 * (k r : ℝ))) ^ 2
            ∂poissonMeasure ((n r : ℝ≥0) * (p r).weights i) by
      rw [← (hQ_eval r i).map_eq, integral_map (measurable_pi_apply i).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
      simp only [term, NNReal.coe_mul, NNReal.coe_natCast],
      integral_poisson_stdSq_sub_one_sq _ (by simpa using hlam_pos) hk_pos]
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
  have hvar : Tendsto (fun r ↦ ∑ j ∈ Finset.range (k r), ∫ y, X r j y ^ 2 ∂Q r)
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    rw [NNReal.coe_one, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hnp (ε⁻¹))
    filter_upwards [eventually_ge_atTop (max R₀ R₁)] with r hr
    have hr0 : R₀ ≤ r := (le_max_left _ _).trans hr
    have hr1 : R₁ ≤ r := (le_max_right _ _).trans hr
    have hk_pos : 0 < (k r : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (hR₀ r hr0).1)
    have hsum_eq : ∑ j ∈ Finset.range (k r), ∫ y, X r j y ^ 2 ∂Q r =
        1 + (2 * (k r : ℝ))⁻¹ * ∑ i : ι r, ((n r : ℝ) * (p r).weights i)⁻¹ := by
      calc ∑ j ∈ Finset.range (k r), ∫ y, X r j y ^ 2 ∂Q r
          = ∑ j : Fin (k r), ∫ y, X r j y ^ 2 ∂Q r := (Fin.sum_univ_eq_sum_range _ _).symm
        _ = ∑ j : Fin (k r),
              ((k r : ℝ)⁻¹ + (2 * (k r : ℝ))⁻¹ * ((n r : ℝ) * (p r).weights (e r j))⁻¹) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [X, hr0, j.isLt, ↓reduceDIte]; rw [hvar_term r hr0]; ring
        _ = 1 + (2 * (k r : ℝ))⁻¹ * ∑ i : ι r, ((n r : ℝ) * (p r).weights i)⁻¹ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne', ← Finset.mul_sum,
                (e r).sum_comp fun i ↦ ((n r : ℝ) * (p r).weights i)⁻¹]
    rw [hsum_eq, Real.dist_eq, add_sub_cancel_left]
    have hinv_le (i : ι r) : ((n r : ℝ) * (p r).weights i)⁻¹ ≤ ε :=
      (inv_le_comm₀ (lt_of_lt_of_le (inv_pos.mpr hε) (hR₁ r hr1 i)) hε).mpr (hR₁ r hr1 i)
    have hsum_le : ∑ i : ι r, ((n r : ℝ) * (p r).weights i)⁻¹ ≤ (k r : ℝ) * ε :=
      (Finset.sum_le_sum fun i _ ↦ hinv_le i).trans_eq (by simp [k])
    rw [abs_of_nonneg (by positivity)]
    calc (2 * (k r : ℝ))⁻¹ * ∑ i : ι r, ((n r : ℝ) * (p r).weights i)⁻¹
        ≤ (2 * (k r : ℝ))⁻¹ * ((k r : ℝ) * ε) := by gcongr
      _ = ε / 2 := by field_simp [hk_pos.ne']
      _ < ε := half_lt_self hε
  have hclt := ProbabilityTheory.tendstoInDistribution_sum_of_lyapunov (δ := 2) (by norm_num)
    hmeas hint hlyap hindep hmean hvar hZ
  refine hclt.congr' (fun r ↦ ?_) ?_ EventuallyEq.rfl
  · refine (Finset.aemeasurable_fun_sum _ fun i _ ↦ ?_).sub_const _ |>.div_const _
    exact (((measurable_from_nat.comp (measurable_pi_apply i)).sub_const _).pow_const 2).div_const
      _ |>.aemeasurable
  · filter_upwards [eventually_ge_atTop R₀] with r hr
    refine Eventually.of_forall fun y ↦ ?_
    calc ∑ j ∈ Finset.range (k r), X r j y
        = ∑ j : Fin (k r), term r (e r j) (y (e r j)) := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ ↦ by simp [X, hr, j.isLt]
      _ = ∑ i : ι r, term r i (y i) := (e r).sum_comp fun i ↦ term r i (y i)
      _ = ((∑ i : ι r, ((y i : ℝ) - (n r : ℝ) * (p r).weights i) ^ 2 /
            ((n r : ℝ) * (p r).weights i)) - (k r : ℝ)) / Real.sqrt (2 * (k r : ℝ)) := by
            simp only [term, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, mul_one, k]

end PoissonizedCLT

/-! ### Unified Independent-Multinomial Perturbation Bound -/

section MultinomialPerturbation

private lemma integrable_prod_multinomialMeasure {ι : Type*} [Fintype ι]
    (n₁ n₂ : ℕ) (p : StdSimplex ℝ≥0 ι) {f : (ι → ℕ) × (ι → ℕ) → ℝ}
    (hf : AEStronglyMeasurable f ((multinomialMeasure n₁ p).prod (multinomialMeasure n₂ p))) :
    Integrable f ((multinomialMeasure n₁ p).prod (multinomialMeasure n₂ p)) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n₁ p
  let _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n₂ p
  refine (integrable_prod_iff hf).mpr ⟨.of_forall fun x ↦ ?_, ?_⟩
  · exact TauCeti.Probability.integrable_multinomialMeasure (fun y ↦ f (x, y)) n₂ p
  · exact TauCeti.Probability.integrable_multinomialMeasure
      (fun x ↦ ∫ y, ‖f (x, y)‖ ∂multinomialMeasure n₂ p) n₁ p

private lemma ae_sum_eq_multinomialMeasure {ι : Type*} [Fintype ι]
    (n : ℕ) (p : StdSimplex ℝ≥0 ι) :
    ∀ᵐ k ∂multinomialMeasure n p, ∑ i, k i = n := by
  let _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n p
  rw [ae_iff]
  have hs : MeasurableSet {k : ι → ℕ | ∑ i, k i = n} :=
    measurableSet_eq_fun (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const
  rw [show {k : ι → ℕ | ¬ ∑ i, k i = n} = {k : ι → ℕ | ∑ i, k i = n}ᶜ from rfl,
    prob_compl_eq_zero_iff hs, TauCeti.Probability.multinomialMeasure_sum_eq]

private lemma integral_sq_sum_mul_sub_multinomialMeasure_le {ι : Type*} [Fintype ι]
    (n₂ : ℕ) (p : StdSimplex ℝ≥0 ι) (w : ι → ℝ) :
    ∫ B : ι → ℕ, (∑ i, w i * ((B i : ℝ) - (n₂ : ℝ) * p.weights i)) ^ 2
        ∂multinomialMeasure n₂ p ≤
      (n₂ : ℝ) * ∑ i, w i ^ 2 * (p.weights i : ℝ) := by
  classical
  let μ₂ := multinomialMeasure n₂ p
  let _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n₂ p
  have hmem (i : ι) : MemLp (fun B : ι → ℕ ↦ w i * (B i : ℝ)) 2 μ₂ :=
    (memLp_two_iff_integrable_sq
      ((measurable_from_nat.comp (measurable_pi_apply i)).const_mul _).aestronglyMeasurable).mpr
      (TauCeti.Probability.integrable_multinomialMeasure _ n₂ p)
  have hsum_meas : Measurable fun B : ι → ℕ ↦ ∑ i, w i * (B i : ℝ) :=
    Finset.measurable_sum _ fun i _ ↦
      (measurable_from_nat.comp (measurable_pi_apply i)).const_mul _
  have hsum_mean : ∫ B : ι → ℕ, (∑ i, w i * (B i : ℝ)) ∂μ₂ =
      ∑ i, w i * ((n₂ : ℝ) * (p.weights i : ℝ)) := by
    rw [integral_finsetSum _ fun i _ ↦ (hmem i).integrable one_le_two]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, TauCeti.Probability.integral_cast_apply_multinomialMeasure]
  have hvar_eq : ∫ B : ι → ℕ, (∑ i, w i * ((B i : ℝ) - (n₂ : ℝ) * p.weights i)) ^ 2 ∂μ₂ =
      Var[fun B : ι → ℕ ↦ ∑ i, w i * (B i : ℝ); μ₂] := by
    rw [variance_eq_integral hsum_meas.aemeasurable, hsum_mean]
    refine integral_congr_ae (.of_forall fun B ↦ ?_)
    dsimp only
    rw [← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hvar_eq, variance_fun_sum hmem]
  have hcov : ∑ i : ι, ∑ j : ι, cov[fun B : ι → ℕ ↦ w i * (B i : ℝ),
        fun B : ι → ℕ ↦ w j * (B j : ℝ); μ₂] =
      (n₂ : ℝ) * ∑ i, w i ^ 2 * (p.weights i : ℝ) -
        (n₂ : ℝ) * (∑ i, w i * (p.weights i : ℝ)) ^ 2 := by
    simp_rw [covariance_const_mul_left, covariance_const_mul_right]
    dsimp only [μ₂]
    simp_rw [TauCeti.Probability.covariance_cast_apply_multinomialMeasure]
    have hdiag : ∑ i : ι, ∑ j : ι, w i * (w j * ((n₂ : ℝ) *
        ((if i = j then (p.weights i : ℝ) else 0) - (p.weights i : ℝ) * p.weights j))) =
        (n₂ : ℝ) * ∑ i, ∑ j, ((if i = j then w i * w j * (p.weights i : ℝ) else 0) -
          w i * w j * ((p.weights i : ℝ) * p.weights j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
    rw [hdiag]; simp_rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_sub]
    have h1 : (∑ i : ι, w i * w i * (p.weights i : ℝ)) = ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : (∑ i : ι, ∑ j : ι, w i * w j * ((p.weights i : ℝ) * p.weights j)) =
        (∑ i : ι, w i * (p.weights i : ℝ)) ^ 2 := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [h1, h2]
  rw [hcov]
  linarith [show 0 ≤ (n₂ : ℝ) * (∑ i, w i * (p.weights i : ℝ)) ^ 2 by positivity]

/-- **Unified independent-multinomial `L¹` perturbation bound**: for independent count vectors
`z.1 ~ multinomialMeasure n₁ p` and `z.2 ~ multinomialMeasure n₂ p` with `1 ≤ n`, `n₁ ≤ n`,
`n ≤ n₁ + n₂`, `2 ≤ Fintype.card ι`, and strictly positive cell weights `∀ i, 0 < p.weights i`,
the `L¹` discrepancy between the chi-squared sums of `z.1 + z.2` and `z.1` is bounded by
`2 * √((n₂ / n) * (|ι| - 1)) + 2 * n₂^2 / n + |ι| * n₂ / n + n₂^2 / n`. -/
theorem integral_abs_chiSqSum_add_sub_multinomialMeasure_le
    {ι : Type*} [Fintype ι] {n n₁ n₂ : ℕ}
    (hn : 1 ≤ n) (hn₁ : n₁ ≤ n) (hn_sum : n ≤ n₁ + n₂) (hk : 2 ≤ Fintype.card ι)
    (p : StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i) :
    ∫ z : (ι → ℕ) × (ι → ℕ),
        |(∑ i, (((z.1 + z.2) i : ℝ) - (n : ℝ) * p.weights i) ^ 2 / ((n : ℝ) * p.weights i)) -
          ∑ i, ((z.1 i : ℝ) - (n : ℝ) * p.weights i) ^ 2 / ((n : ℝ) * p.weights i)|
        ∂((multinomialMeasure n₁ p).prod (multinomialMeasure n₂ p)) ≤
      2 * Real.sqrt (((n₂ : ℝ) / (n : ℝ)) * ((Fintype.card ι : ℝ) - 1)) +
        2 * (n₂ : ℝ) ^ 2 / (n : ℝ) + ((Fintype.card ι : ℝ) * (n₂ : ℝ)) / (n : ℝ) +
        (n₂ : ℝ) ^ 2 / (n : ℝ) := by
  classical
  let μ₁ := multinomialMeasure n₁ p
  let μ₂ := multinomialMeasure n₂ p
  let μ := μ₁.prod μ₂
  let _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n₁ p
  let _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n₂ p
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp_pos : ∀ i : ι, (0 : ℝ) < p.weights i := fun i ↦ NNReal.coe_pos.mpr (hp i)
  have hsum_p : ∑ i : ι, (p.weights i : ℝ) = 1 := p.sum_coe_weights
  let v (i : ι) (A : ι → ℕ) : ℝ :=
    ((A i : ℝ) - (n₁ : ℝ) * p.weights i) / ((n : ℝ) * p.weights i)
  let C (z : (ι → ℕ) × (ι → ℕ)) : ℝ :=
    ∑ i, v i z.1 * ((z.2 i : ℝ) - (n₂ : ℝ) * p.weights i)
  let Q (B : ι → ℕ) : ℝ := ∑ i, (B i : ℝ) ^ 2 / ((n : ℝ) * p.weights i)
  have hv_meas (i : ι) : Measurable (v i) :=
    ((measurable_from_nat.comp (measurable_pi_apply i)).sub_const _).div_const _
  have hC_meas : Measurable C := Finset.measurable_sum _ fun i _ ↦
    ((hv_meas i).comp measurable_fst).mul
      ((measurable_from_nat.comp ((measurable_pi_apply i).comp measurable_snd)).sub_const _)
  have hQ_meas : Measurable Q := Finset.measurable_sum _ fun i _ ↦
    ((measurable_from_nat.comp (measurable_pi_apply i)).pow_const 2).div_const _
  have hadd_meas : Measurable fun z : (ι → ℕ) × (ι → ℕ) ↦ z.1 + z.2 :=
    measurable_pi_iff.2 fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).add
        ((measurable_pi_apply i).comp measurable_snd)
  have hLHS_meas : Measurable fun z : (ι → ℕ) × (ι → ℕ) ↦
      |(∑ i, (((z.1 + z.2) i : ℝ) - (n : ℝ) * p.weights i) ^ 2 / ((n : ℝ) * p.weights i)) -
        ∑ i, ((z.1 i : ℝ) - (n : ℝ) * p.weights i) ^ 2 / ((n : ℝ) * p.weights i)| :=
    continuous_abs.measurable.comp
      (((measurable_chiSqSum n _).comp hadd_meas).sub
        ((measurable_chiSqSum n _).comp measurable_fst))
  have hpoint : ∀ᵐ z ∂μ,
      |(∑ i, (((z.1 + z.2) i : ℝ) - (n : ℝ) * p.weights i) ^ 2 / ((n : ℝ) * p.weights i)) -
        ∑ i, ((z.1 i : ℝ) - (n : ℝ) * p.weights i) ^ 2 / ((n : ℝ) * p.weights i)| ≤
      2 * |C z| + 2 * (n₂ : ℝ) ^ 2 / (n : ℝ) + Q z.2 := by
    have hA : ∀ᵐ z ∂μ, ∑ i, z.1 i = n₁ :=
      measurePreserving_fst.quasiMeasurePreserving.ae (ae_sum_eq_multinomialMeasure n₁ p)
    have hB : ∀ᵐ z ∂μ, ∑ i, z.2 i = n₂ :=
      measurePreserving_snd.quasiMeasurePreserving.ae (ae_sum_eq_multinomialMeasure n₂ p)
    filter_upwards [hA, hB] with z hz1 hz2
    have hsumA : ∑ i : ι, (z.1 i : ℝ) = n₁ := by exact_mod_cast hz1
    have hsumB : ∑ i : ι, (z.2 i : ℝ) = n₂ := by exact_mod_cast hz2
    have hv_p : ∑ i : ι, v i z.1 * (p.weights i : ℝ) = 0 := by
      have hterm : ∀ i : ι, v i z.1 * (p.weights i : ℝ) =
          ((z.1 i : ℝ) - (n₁ : ℝ) * p.weights i) / (n : ℝ) := fun i ↦ by
        dsimp only [v]; field_simp [(hp_pos i).ne', hn_pos.ne']
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumA,
        hsum_p, mul_one, sub_self, zero_div]
    have hdiff_id : (∑ i, (((z.1 + z.2) i : ℝ) - (n : ℝ) * p.weights i) ^ 2 /
          ((n : ℝ) * p.weights i)) -
        ∑ i, ((z.1 i : ℝ) - (n : ℝ) * p.weights i) ^ 2 / ((n : ℝ) * p.weights i) =
        2 * C z + 2 * (n₂ : ℝ) * (((n₁ : ℝ) - (n : ℝ)) / (n : ℝ)) + Q z.2 := by
      rw [← Finset.sum_sub_distrib]
      have hsplit : ∀ i : ι,
          (((z.1 + z.2) i : ℝ) - (n : ℝ) * p.weights i) ^ 2 / ((n : ℝ) * p.weights i) -
            ((z.1 i : ℝ) - (n : ℝ) * p.weights i) ^ 2 / ((n : ℝ) * p.weights i) =
          2 * (v i z.1 * ((z.2 i : ℝ) - (n₂ : ℝ) * p.weights i)) +
            2 * (n₂ : ℝ) * (v i z.1 * p.weights i) +
            2 * (((n₁ : ℝ) - (n : ℝ)) / (n : ℝ)) * (z.2 i : ℝ) +
            (z.2 i : ℝ) ^ 2 / ((n : ℝ) * p.weights i) := fun i ↦ by
        simp only [Pi.add_apply, Nat.cast_add, v]; field_simp [(hp_pos i).ne', hn_pos.ne']; ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hv_p, mul_zero, add_zero, hsumB]
      dsimp only [C, Q]; ring
    rw [hdiff_id]
    have hQ_nn : 0 ≤ Q z.2 := Finset.sum_nonneg fun i _ ↦ by positivity
    have hmid : |2 * (n₂ : ℝ) * (((n₁ : ℝ) - (n : ℝ)) / (n : ℝ))| ≤ 2 * (n₂ : ℝ) ^ 2 / (n : ℝ) := by
      have hdiff_le : |(n₁ : ℝ) - (n : ℝ)| ≤ (n₂ : ℝ) := by
        have h1 : (n₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn₁
        have h2 : (n : ℝ) ≤ (n₁ : ℝ) + (n₂ : ℝ) := by exact_mod_cast hn_sum
        rw [abs_of_nonpos (sub_nonpos.mpr h1)]; linarith
      calc |2 * (n₂ : ℝ) * (((n₁ : ℝ) - (n : ℝ)) / (n : ℝ))|
          = (2 * (n₂ : ℝ) / (n : ℝ)) * |(n₁ : ℝ) - (n : ℝ)| := by
              rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (by norm_num),
                abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hn_pos]; ring
        _ ≤ (2 * (n₂ : ℝ) / (n : ℝ)) * (n₂ : ℝ) :=
              mul_le_mul_of_nonneg_left hdiff_le (by positivity)
        _ = 2 * (n₂ : ℝ) ^ 2 / (n : ℝ) := by ring
    calc |2 * C z + 2 * (n₂ : ℝ) * (((n₁ : ℝ) - (n : ℝ)) / (n : ℝ)) + Q z.2|
        ≤ |2 * C z + 2 * (n₂ : ℝ) * (((n₁ : ℝ) - (n : ℝ)) / (n : ℝ))| + |Q z.2| := abs_add_le _ _
      _ ≤ |2 * C z| + |2 * (n₂ : ℝ) * (((n₁ : ℝ) - (n : ℝ)) / (n : ℝ))| + Q z.2 := by
            rw [abs_of_nonneg hQ_nn]
            linarith [abs_add_le (2 * C z) (2 * (n₂ : ℝ) * (((n₁ : ℝ) - (n : ℝ)) / (n : ℝ)))]
      _ ≤ 2 * |C z| + 2 * (n₂ : ℝ) ^ 2 / (n : ℝ) + Q z.2 := by
            rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
  have hC_int : Integrable (fun z ↦ 2 * |C z|) μ :=
    integrable_prod_multinomialMeasure n₁ n₂ p
      ((continuous_abs.measurable.comp hC_meas).const_mul 2).aestronglyMeasurable
  have hQ_int : Integrable (fun z : (ι → ℕ) × (ι → ℕ) ↦ Q z.2) μ :=
    integrable_prod_multinomialMeasure n₁ n₂ p (hQ_meas.comp measurable_snd).aestronglyMeasurable
  have hLHS_int : Integrable (fun z : (ι → ℕ) × (ι → ℕ) ↦
      |(∑ i, (((z.1 + z.2) i : ℝ) - (n : ℝ) * p.weights i) ^ 2 / ((n : ℝ) * p.weights i)) -
        ∑ i, ((z.1 i : ℝ) - (n : ℝ) * p.weights i) ^ 2 / ((n : ℝ) * p.weights i)|) μ :=
    integrable_prod_multinomialMeasure n₁ n₂ p hLHS_meas.aestronglyMeasurable
  have hRHS_int : Integrable (fun z : (ι → ℕ) × (ι → ℕ) ↦
      2 * |C z| + 2 * (n₂ : ℝ) ^ 2 / (n : ℝ) + Q z.2) μ :=
    (hC_int.add (integrable_const _)).add hQ_int
  have hC_sq_bound : ∫ z, C z ^ 2 ∂μ ≤ ((n₂ : ℝ) / (n : ℝ)) * ((Fintype.card ι : ℝ) - 1) := by
    have hC2_int : Integrable (fun z ↦ C z ^ 2) μ :=
      integrable_prod_multinomialMeasure n₁ n₂ p (hC_meas.pow_const 2).aestronglyMeasurable
    rw [integral_prod _ hC2_int]
    have hinner (A : ι → ℕ) : ∫ B : ι → ℕ, C (A, B) ^ 2 ∂μ₂ ≤
        (n₂ : ℝ) * ∑ i, v i A ^ 2 * (p.weights i : ℝ) :=
      integral_sq_sum_mul_sub_multinomialMeasure_le n₂ p (fun i ↦ v i A)
    have hint_in : Integrable (fun A : ι → ℕ ↦ ∫ B : ι → ℕ, C (A, B) ^ 2 ∂μ₂) μ₁ :=
      TauCeti.Probability.integrable_multinomialMeasure _ n₁ p
    have hint_out : Integrable (fun A : ι → ℕ ↦
        (n₂ : ℝ) * ∑ i, v i A ^ 2 * (p.weights i : ℝ)) μ₁ :=
      TauCeti.Probability.integrable_multinomialMeasure _ n₁ p
    refine (integral_mono hint_in hint_out hinner).trans ?_
    rw [integral_const_mul,
      integral_finsetSum _ fun i _ ↦ TauCeti.Probability.integrable_multinomialMeasure _ n₁ p]
    have hcoord (i : ι) : ∫ A : ι → ℕ, v i A ^ 2 * (p.weights i : ℝ) ∂μ₁ =
        (n₁ : ℝ) * (1 - (p.weights i : ℝ)) / (n : ℝ) ^ 2 := by
      have hrew : (fun A : ι → ℕ ↦ v i A ^ 2 * (p.weights i : ℝ)) =
          fun A ↦ ((A i : ℝ) - (n₁ : ℝ) * p.weights i) ^ 2 / ((n : ℝ) ^ 2 * p.weights i) := by
        ext A; dsimp only [v]; field_simp [(hp_pos i).ne', hn_pos.ne']
      have hvar_i : ∫ A : ι → ℕ, ((A i : ℝ) - (n₁ : ℝ) * p.weights i) ^ 2 ∂μ₁ =
          (n₁ : ℝ) * (p.weights i : ℝ) * (1 - p.weights i) := by
        have hA_meas : Measurable fun A : ι → ℕ ↦ (A i : ℝ) :=
          measurable_from_nat.comp (measurable_pi_apply i)
        have hv := TauCeti.Probability.covariance_cast_apply_multinomialMeasure n₁ p i i
        rw [covariance_self hA_meas.aemeasurable, variance_eq_integral hA_meas.aemeasurable,
          TauCeti.Probability.integral_cast_apply_multinomialMeasure] at hv
        simp only [↓reduceIte] at hv; linarith
      rw [hrew, integral_div, hvar_i]; field_simp [(hp_pos i).ne', hn_pos.ne']
    simp_rw [hcoord, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, hsum_p]
    have hk_ge1 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hk
      linarith
    have hn1_le : (n₁ : ℝ) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hn₁) hn_pos.le
    calc (n₂ : ℝ) * ((n₁ : ℝ) * ((Fintype.card ι : ℝ) - 1) / (n : ℝ) ^ 2)
        = ((n₂ : ℝ) / (n : ℝ)) * ((n₁ : ℝ) / (n : ℝ)) * ((Fintype.card ι : ℝ) - 1) := by
            field_simp [hn_pos.ne']
      _ ≤ ((n₂ : ℝ) / (n : ℝ)) * 1 * ((Fintype.card ι : ℝ) - 1) := by gcongr
      _ = ((n₂ : ℝ) / (n : ℝ)) * ((Fintype.card ι : ℝ) - 1) := by ring
  have hC_abs_bound : ∫ z, |C z| ∂μ ≤
      Real.sqrt (((n₂ : ℝ) / (n : ℝ)) * ((Fintype.card ι : ℝ) - 1)) := by
    have hvar_nn : 0 ≤ Var[fun z ↦ |C z|; μ] := variance_nonneg _ _
    have hC_abs_meas : Measurable fun z ↦ |C z| := continuous_abs.measurable.comp hC_meas
    have hmem : MemLp (fun z ↦ |C z|) 2 μ :=
      (memLp_two_iff_integrable_sq hC_abs_meas.aestronglyMeasurable).mpr
        (integrable_prod_multinomialMeasure n₁ n₂ p
          (hC_abs_meas.pow_const 2).aestronglyMeasurable)
    rw [variance_eq_sub hmem] at hvar_nn
    have hsq : (∫ z, |C z| ∂μ) ^ 2 ≤ ∫ z, C z ^ 2 ∂μ := by
      simpa only [Pi.pow_apply, sq_abs] using sub_nonneg.mp hvar_nn
    exact Real.le_sqrt_of_sq_le (hsq.trans hC_sq_bound)
  have hQ_bound : ∫ z : (ι → ℕ) × (ι → ℕ), Q z.2 ∂μ ≤
      ((Fintype.card ι : ℝ) * (n₂ : ℝ)) / (n : ℝ) + (n₂ : ℝ) ^ 2 / (n : ℝ) := by
    rw [integral_prod _ hQ_int]; simp_rw [integral_const, probReal_univ, one_smul]; dsimp only [Q]
    rw [integral_finsetSum _ fun i _ ↦ TauCeti.Probability.integrable_multinomialMeasure _ n₂ p]
    have hB2 (i : ι) : ∫ B : ι → ℕ, (B i : ℝ) ^ 2 / ((n : ℝ) * p.weights i) ∂μ₂ ≤
        (n₂ : ℝ) / (n : ℝ) + (n₂ : ℝ) ^ 2 * (p.weights i : ℝ) / (n : ℝ) := by
      have hB_meas : Measurable fun B : ι → ℕ ↦ (B i : ℝ) :=
        measurable_from_nat.comp (measurable_pi_apply i)
      have hmem : MemLp (fun B : ι → ℕ ↦ (B i : ℝ)) 2 μ₂ :=
        (memLp_two_iff_integrable_sq hB_meas.aestronglyMeasurable).mpr
          (TauCeti.Probability.integrable_multinomialMeasure _ n₂ p)
      have hvar_eq := variance_eq_sub hmem
      have hvar_val : Var[fun B : ι → ℕ ↦ (B i : ℝ); μ₂] =
          (n₂ : ℝ) * (p.weights i : ℝ) * (1 - p.weights i) := by
        have hv := TauCeti.Probability.covariance_cast_apply_multinomialMeasure n₂ p i i
        rw [covariance_self hB_meas.aemeasurable] at hv
        dsimp only [μ₂]; rw [hv]; simp only [↓reduceIte]; ring
      have hmean_val : ∫ B : ι → ℕ, (B i : ℝ) ∂μ₂ = (n₂ : ℝ) * (p.weights i : ℝ) :=
        TauCeti.Probability.integral_cast_apply_multinomialMeasure n₂ p i
      have hsq_eq : ∫ B : ι → ℕ, (B i : ℝ) ^ 2 ∂μ₂ =
          (n₂ : ℝ) * (p.weights i : ℝ) * (1 - p.weights i) +
            (n₂ : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2 := by
        simp only [Pi.pow_apply] at hvar_eq
        rw [hvar_val, hmean_val] at hvar_eq
        linarith
      rw [integral_div, hsq_eq]
      have h1sub : 1 - (p.weights i : ℝ) ≤ 1 := by linarith [(hp_pos i).le]
      calc ((n₂ : ℝ) * (p.weights i : ℝ) * (1 - p.weights i) +
              (n₂ : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2) / ((n : ℝ) * p.weights i)
          = (n₂ : ℝ) * (1 - p.weights i) / (n : ℝ) +
              (n₂ : ℝ) ^ 2 * (p.weights i : ℝ) / (n : ℝ) := by
              field_simp [(hp_pos i).ne', hn_pos.ne']
        _ ≤ (n₂ : ℝ) * 1 / (n : ℝ) + (n₂ : ℝ) ^ 2 * (p.weights i : ℝ) / (n : ℝ) := by gcongr
        _ = (n₂ : ℝ) / (n : ℝ) + (n₂ : ℝ) ^ 2 * (p.weights i : ℝ) / (n : ℝ) := by ring
    refine (Finset.sum_le_sum fun i _ ↦ hB2 i).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_div, ← Finset.mul_sum, hsum_p, mul_one]; ring
  refine (integral_mono_ae hLHS_int hRHS_int hpoint).trans ?_
  have hC_add : Integrable (fun z : (ι → ℕ) × (ι → ℕ) ↦ 2 * |C z| + 2 * (n₂ : ℝ) ^ 2 / (n : ℝ)) μ :=
    hC_int.add (integrable_const _)
  rw [integral_add hC_add hQ_int, integral_add hC_int (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  linarith

end MultinomialPerturbation

/-! ### Poisson–Multinomial Coupling and Tumanyan's Theorem -/

section TumanyanMain

private lemma measurable_count_finset {ι : Type*} [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (S : Finset ℕ) :
    Measurable fun (x : ℕ → ι) (i : ι) ↦ (S.filter fun j ↦ x j = i).card := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  have heq : (fun x : ℕ → ι ↦ (S.filter fun j ↦ x j = i).card) =
      fun x ↦ ∑ j ∈ S, if x j = i then 1 else 0 := by ext x; rw [Finset.card_filter]
  rw [heq]
  exact Finset.measurable_sum _ fun j _ ↦
    measurable_const.ite
      ((measurable_pi_apply j : Measurable fun x : ℕ → ι ↦ x j) (measurableSet_singleton i))
      measurable_const

private lemma measurable_count_range_prod {ι : Type*} [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] :
    Measurable fun (ω : ℕ × (ℕ → ι)) (i : ι) ↦
      ((Finset.range ω.1).filter fun j ↦ ω.2 j = i).card := by
  refine measurable_pi_iff.2 fun i ↦ fun s _ ↦ ?_
  have hpre : (fun ω : ℕ × (ℕ → ι) ↦ ((Finset.range ω.1).filter fun j ↦ ω.2 j = i).card) ⁻¹' s =
      ⋃ m : ℕ, (Prod.fst ⁻¹' {m}) ∩ (Prod.snd ⁻¹'
        ((fun x : ℕ → ι ↦ ((Finset.range m).filter fun j ↦ x j = i).card) ⁻¹' s)) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨ω.1, rfl, h⟩, fun ⟨m, hm, hx⟩ ↦ hm ▸ hx⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦ (measurable_fst (measurableSet_singleton m)).inter
    (measurable_snd (((measurable_pi_apply i).comp (measurable_count_finset (Finset.range m)))
      (.of_discrete)))

private lemma hasLaw_count_range_multinomialMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ) (p : StdSimplex ℝ≥0 ι) :
    HasLaw (fun (ω : ℕ × (ℕ → ι)) (i : ι) ↦ ((Finset.range n).filter fun j ↦ ω.2 j = i).card)
      (multinomialMeasure n p)
      ((poissonMeasure n).prod (Measure.infinitePi fun _ : ℕ ↦ categoricalMeasure p)) := by
  let μ_cat : Measure (ℕ → ι) := Measure.infinitePi fun _ : ℕ ↦ categoricalMeasure p
  have hind_cat : iIndepFun (fun (j : ℕ) (x : ℕ → ι) ↦ x j) μ_cat :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hX_cat (j : ℕ) : HasLaw (fun x : ℕ → ι ↦ x j) (categoricalMeasure p) μ_cat :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ categoricalMeasure p) j).hasLaw
  have hN₀ : HasLaw (fun (x : ℕ → ι) (i : ι) ↦ ((Finset.range n).filter fun j ↦ x j = i).card)
      (multinomialMeasure n p) μ_cat := by
    simpa only [Finset.card_range] using
      hind_cat.hasLaw_card_filter_multinomialMeasure hX_cat (Finset.range n)
  exact hN₀.comp (measurePreserving_snd (μ := poissonMeasure n) (ν := μ_cat)).hasLaw

private lemma integrable_chiSqSum_of_hasLaw_pi_poisson {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ι → ℕ}
    {n : ℕ} {p : StdSimplex ℝ≥0 ι}
    (hY : HasLaw Y (Measure.pi fun i ↦ poissonMeasure ((n : ℝ≥0) * p.weights i)) μ) :
    Integrable (fun ω ↦ ∑ i, ((Y ω i : ℝ) - (n : ℝ) * p.weights i) ^ 2 /
      ((n : ℝ) * p.weights i)) μ := by
  refine integrable_finsetSum _ fun i _ ↦ ?_
  have hi_law : HasLaw (fun ω ↦ Y ω i) (poissonMeasure ((n : ℝ≥0) * p.weights i)) μ :=
    (measurePreserving_eval (fun j ↦ poissonMeasure ((n : ℝ≥0) * p.weights j)) i).hasLaw.comp hY
  have hi_int : Integrable (fun m : ℕ ↦
      ((m : ℝ) - (n : ℝ) * p.weights i) ^ 2 / ((n : ℝ) * p.weights i))
      (poissonMeasure ((n : ℝ≥0) * p.weights i)) := by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast] using
      (integrable_sub_sq_poissonMeasure ((n : ℝ≥0) * p.weights i)).div_const _
  rw [← hi_law.map_eq] at hi_int
  exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hi_law.aemeasurable).1
    hi_int

private lemma integrable_chiSqSum_of_hasLaw_multinomial {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} {N : Ω → ι → ℕ}
    {n : ℕ} {p : StdSimplex ℝ≥0 ι} (hN : HasLaw N (multinomialMeasure n p) μ) :
    Integrable (fun ω ↦ ∑ i, ((N ω i : ℝ) - (n : ℝ) * p.weights i) ^ 2 /
      ((n : ℝ) * p.weights i)) μ := by
  have hm := TauCeti.Probability.integrable_multinomialMeasure
    (fun K : ι → ℕ ↦ ∑ i, ((K i : ℝ) - (n : ℝ) * p.weights i) ^ 2 / ((n : ℝ) * p.weights i))
    n p
  rw [← hN.map_eq] at hm
  exact (integrable_map_measure
    (measurable_chiSqSum n (fun i ↦ (p.weights i : ℝ))).aestronglyMeasurable hN.aemeasurable).1 hm

private lemma indepFun_count_finset {ι : Type*} [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {μ : Measure (ℕ → ι)}
    (hind : iIndepFun (fun (j : ℕ) (x : ℕ → ι) ↦ x j) μ)
    {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂) :
    IndepFun (fun (x : ℕ → ι) (i : ι) ↦ (S₁.filter fun j ↦ x j = i).card)
      (fun (x : ℕ → ι) (i : ι) ↦ (S₂.filter fun j ↦ x j = i).card) μ := by
  have hind_fin := hind.indepFun_finset S₁ S₂ hdisj (fun j ↦ measurable_pi_apply j)
  let cnt (S : Finset ℕ) (u : S → ι) (i : ι) : ℕ :=
    (Finset.univ.filter fun j : S ↦ u j = i).card
  have hcnt_meas (S : Finset ℕ) : Measurable (cnt S) := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    have heq : (fun u : S → ι ↦ cnt S u i) = fun u ↦ ∑ j : S, if u j = i then 1 else 0 := by
      ext u; simp only [cnt]; rw [Finset.card_filter]
    rw [heq]
    exact Finset.measurable_sum _ fun j _ ↦
      measurable_const.ite
        ((measurable_pi_apply j : Measurable fun u : S → ι ↦ u j) (measurableSet_singleton i))
        measurable_const
  have hcnt_eq (S : Finset ℕ) :
      (fun x : ℕ → ι ↦ cnt S (fun j : S ↦ x j)) =
        fun x i ↦ (S.filter fun j ↦ x j = i).card := by
    ext x i; simp only [cnt]; rw [Finset.card_filter, Finset.card_filter]
    exact Finset.sum_coe_sort S (fun j ↦ if x j = i then (1 : ℕ) else 0)
  rw [← hcnt_eq S₁, ← hcnt_eq S₂]
  exact hind_fin.comp (hcnt_meas S₁) (hcnt_meas S₂)

private lemma integral_abs_chiSqSum_poissonCoupling_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {n : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ Fintype.card ι)
    (p : StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i) :
    let μ_c := (poissonMeasure n).prod (Measure.infinitePi fun _ : ℕ ↦ categoricalMeasure p)
    let Y : ℕ × (ℕ → ι) → ι → ℕ :=
      fun ω i ↦ ((Finset.range ω.1).filter fun j ↦ ω.2 j = i).card
    let N : ℕ × (ℕ → ι) → ι → ℕ :=
      fun ω i ↦ ((Finset.range n).filter fun j ↦ ω.2 j = i).card
    ∫ ω, |(∑ i, ((Y ω i : ℝ) - (n : ℝ) * p.weights i) ^ 2 / ((n : ℝ) * p.weights i)) -
        ∑ i, ((N ω i : ℝ) - (n : ℝ) * p.weights i) ^ 2 / ((n : ℝ) * p.weights i)| ∂μ_c ≤
      2 * Real.sqrt ((Fintype.card ι : ℝ) - 1) * (n : ℝ) ^ (-(1 / 4 : ℝ)) +
        3 + (Fintype.card ι : ℝ) / Real.sqrt (n : ℝ) := by
  classical
  let μ_cat : Measure (ℕ → ι) := Measure.infinitePi fun _ : ℕ ↦ categoricalMeasure p
  let μ_c : Measure (ℕ × (ℕ → ι)) := (poissonMeasure n).prod μ_cat
  let Y : ℕ × (ℕ → ι) → ι → ℕ := fun ω i ↦ ((Finset.range ω.1).filter fun j ↦ ω.2 j = i).card
  let N : ℕ × (ℕ → ι) → ι → ℕ := fun ω i ↦ ((Finset.range n).filter fun j ↦ ω.2 j = i).card
  let T (K : ι → ℕ) : ℝ := ∑ i, ((K i : ℝ) - (n : ℝ) * p.weights i) ^ 2 / ((n : ℝ) * p.weights i)
  have hT_meas : Measurable T := measurable_chiSqSum n (fun i ↦ (p.weights i : ℝ))
  have hY_law : HasLaw Y (Measure.pi fun i ↦ poissonMeasure ((n : ℝ≥0) * p.weights i)) μ_c :=
    ⟨measurable_count_range_prod.aemeasurable,
      TauCeti.Probability.map_card_filter_prod_poissonMeasure n p⟩
  have hN_law : HasLaw N (multinomialMeasure n p) μ_c :=
    hasLaw_count_range_multinomialMeasure n p
  have hdiff_int : Integrable (fun ω ↦ |T (Y ω) - T (N ω)|) μ_c :=
    ((integrable_chiSqSum_of_hasLaw_pi_poisson hY_law).sub
      (integrable_chiSqSum_of_hasLaw_multinomial hN_law)).abs
  change ∫ ω, |T (Y ω) - T (N ω)| ∂μ_c ≤ _
  rw [integral_prod _ hdiff_int]
  have hinner_bound (m : ℕ) :
      ∫ x : ℕ → ι, |T (fun i ↦ ((Finset.range m).filter fun j ↦ x j = i).card) -
          T (fun i ↦ ((Finset.range n).filter fun j ↦ x j = i).card)| ∂μ_cat ≤
        2 * Real.sqrt ((|(m : ℝ) - (n : ℝ)| / (n : ℝ)) * ((Fintype.card ι : ℝ) - 1)) +
          3 * ((m : ℝ) - (n : ℝ)) ^ 2 / (n : ℝ) +
          (Fintype.card ι : ℝ) * |(m : ℝ) - (n : ℝ)| / (n : ℝ) := by
    let S₁ : Finset ℕ := Finset.range (min m n)
    let S₂ : Finset ℕ := Finset.Ico (min m n) (max m n)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [S₁, S₂, Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    have hunion : S₁ ∪ S₂ = Finset.range (max m n) := by
      dsimp only [S₁, S₂]; rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (min_le_max : min m n ≤ max m n)
    let c₁ (x : ℕ → ι) (i : ι) : ℕ := (S₁.filter fun j ↦ x j = i).card
    let c₂ (x : ℕ → ι) (i : ι) : ℕ := (S₂.filter fun j ↦ x j = i).card
    have hsplit_max (x : ℕ → ι) :
        (fun i ↦ ((Finset.range (max m n)).filter fun j ↦ x j = i).card) = c₁ x + c₂ x := by
      ext i; simp only [Pi.add_apply, c₁, c₂, ← hunion, Finset.filter_union]
      exact Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    have hintegrand (x : ℕ → ι) :
        |T (fun i ↦ ((Finset.range m).filter fun j ↦ x j = i).card) -
            T (fun i ↦ ((Finset.range n).filter fun j ↦ x j = i).card)| =
          |T (c₁ x + c₂ x) - T (c₁ x)| := by
      rcases le_total m n with hmn | hnm
      · rw [show (fun i ↦ ((Finset.range m).filter fun j ↦ x j = i).card) = c₁ x by
            simp [c₁, S₁, min_eq_left hmn],
          show (fun i ↦ ((Finset.range n).filter fun j ↦ x j = i).card) = c₁ x + c₂ x by
            simpa [max_eq_right hmn] using hsplit_max x, abs_sub_comm]
      · rw [show (fun i ↦ ((Finset.range n).filter fun j ↦ x j = i).card) = c₁ x by
            simp [c₁, S₁, min_eq_right hnm],
          show (fun i ↦ ((Finset.range m).filter fun j ↦ x j = i).card) = c₁ x + c₂ x by
            simpa [max_eq_left hnm] using hsplit_max x]
    simp_rw [hintegrand]
    have hind_cat : iIndepFun (fun (j : ℕ) (x : ℕ → ι) ↦ x j) μ_cat :=
      iIndepFun_infinitePi (fun _ ↦ measurable_id)
    have hX_cat (j : ℕ) : HasLaw (fun x : ℕ → ι ↦ x j) (categoricalMeasure p) μ_cat :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ categoricalMeasure p) j).hasLaw
    have hL₁ : HasLaw c₁ (multinomialMeasure S₁.card p) μ_cat :=
      hind_cat.hasLaw_card_filter_multinomialMeasure hX_cat S₁
    have hL₂ : HasLaw c₂ (multinomialMeasure S₂.card p) μ_cat :=
      hind_cat.hasLaw_card_filter_multinomialMeasure hX_cat S₂
    have hjoint : μ_cat.map (fun x ↦ (c₁ x, c₂ x)) =
        (multinomialMeasure S₁.card p).prod (multinomialMeasure S₂.card p) := by
      rw [(indepFun_count_finset hind_cat hdisj).map_prod_eq_prod_map_map hL₁.aemeasurable
        hL₂.aemeasurable, hL₁.map_eq, hL₂.map_eq]
    have hadd_meas : Measurable fun z : (ι → ℕ) × (ι → ℕ) ↦ z.1 + z.2 :=
      measurable_pi_iff.2 fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).add
          ((measurable_pi_apply i).comp measurable_snd)
    have hmap_int : ∫ x : ℕ → ι, |T (c₁ x + c₂ x) - T (c₁ x)| ∂μ_cat =
        ∫ z : (ι → ℕ) × (ι → ℕ), |T (z.1 + z.2) - T z.1|
          ∂((multinomialMeasure S₁.card p).prod (multinomialMeasure S₂.card p)) := by
      have hg : AEStronglyMeasurable
          (fun z : (ι → ℕ) × (ι → ℕ) ↦ |T (z.1 + z.2) - T z.1|)
          ((multinomialMeasure S₁.card p).prod (multinomialMeasure S₂.card p)) :=
        (continuous_abs.measurable.comp ((hT_meas.comp hadd_meas).sub
          (hT_meas.comp measurable_fst))).aestronglyMeasurable
      rw [← hjoint] at hg ⊢
      exact (integral_map ((hL₁.aemeasurable).prodMk hL₂.aemeasurable) hg).symm
    rw [hmap_int]
    have hcard₁ : S₁.card = min m n := Finset.card_range _
    have hcard₂ : S₂.card = max m n - min m n := Nat.card_Ico _ _
    have hn₁ : S₁.card ≤ n := hcard₁ ▸ min_le_right m n
    have hn_sum : n ≤ S₁.card + S₂.card := by
      rw [hcard₁, hcard₂, Nat.add_sub_cancel' (min_le_max : min m n ≤ max m n)]
      exact le_max_right m n
    have hpert := integral_abs_chiSqSum_add_sub_multinomialMeasure_le hn hn₁ hn_sum hk p hp
    have hcast₂ : (S₂.card : ℝ) = |(m : ℝ) - (n : ℝ)| := by
      rw [hcard₂]
      rcases le_total m n with hmn | hnm
      · rw [min_eq_left hmn, max_eq_right hmn, Nat.cast_sub hmn,
          abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hmn))]; ring
      · rw [min_eq_right hnm, max_eq_left hnm, Nat.cast_sub hnm,
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnm))]
    refine hpert.trans_eq ?_
    rw [hcast₂, show |(m : ℝ) - (n : ℝ)| ^ 2 = ((m : ℝ) - (n : ℝ)) ^ 2 from sq_abs _]; ring
  have houter_int : Integrable (fun m : ℕ ↦
      ∫ x : ℕ → ι, |T (fun i ↦ ((Finset.range m).filter fun j ↦ x j = i).card) -
        T (fun i ↦ ((Finset.range n).filter fun j ↦ x j = i).card)| ∂μ_cat) (poissonMeasure n) :=
    hdiff_int.integral_prod_left
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hint_abs : Integrable (fun m : ℕ ↦ |(m : ℝ) - (n : ℝ)|) (poissonMeasure n) :=
    ((integrable_natCast_pow_poissonMeasure n 1).congr (.of_forall fun m ↦ by simp) |>.sub
      (integrable_const _)).abs
  have h_abs_int : ∫ m : ℕ, |(m : ℝ) - (n : ℝ)| ∂poissonMeasure n ≤ Real.sqrt (n : ℝ) := by
    have hvar_nn : 0 ≤ Var[fun m : ℕ ↦ |(m : ℝ) - (n : ℝ)|; poissonMeasure n] := variance_nonneg _ _
    have hmem : MemLp (fun m : ℕ ↦ |(m : ℝ) - (n : ℝ)|) 2 (poissonMeasure n) :=
      (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr <|
        (integrable_sub_sq_poissonMeasure n).congr (.of_forall fun _ ↦ (sq_abs _).symm)
    rw [variance_eq_sub hmem] at hvar_nn
    have hsq : (∫ m : ℕ, |(m : ℝ) - (n : ℝ)| ∂poissonMeasure n) ^ 2 ≤
        ∫ m : ℕ, ((m : ℝ) - (n : ℝ)) ^ 2 ∂poissonMeasure n := by
      simpa only [Pi.pow_apply, sq_abs] using sub_nonneg.mp hvar_nn
    exact Real.le_sqrt_of_sq_le (hsq.trans_eq (integral_sub_pow_two_poissonMeasure n))
  have h_sqrt_le (m : ℕ) :
      2 * Real.sqrt ((|(m : ℝ) - (n : ℝ)| / (n : ℝ)) * ((Fintype.card ι : ℝ) - 1)) ≤
        Real.sqrt ((Fintype.card ι : ℝ) - 1) * (n : ℝ) ^ (-(1 / 4 : ℝ)) *
          (1 + |(m : ℝ) - (n : ℝ)| / Real.sqrt (n : ℝ)) := by
    have hk_nn : 0 ≤ (Fintype.card ι : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hk
      linarith
    let z := Real.sqrt (|(m : ℝ) - (n : ℝ)| / Real.sqrt (n : ℝ))
    have hz_sq : z ^ 2 = |(m : ℝ) - (n : ℝ)| / Real.sqrt (n : ℝ) := Real.sq_sqrt (by positivity)
    have hn14 : ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt (n : ℝ))⁻¹ := by
      rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le,
        show (-(1 / 4 : ℝ)) * 2 = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
    have hid : Real.sqrt ((|(m : ℝ) - (n : ℝ)| / (n : ℝ)) * ((Fintype.card ι : ℝ) - 1)) =
        Real.sqrt ((Fintype.card ι : ℝ) - 1) * ((n : ℝ) ^ (-(1 / 4 : ℝ)) * z) := by
      rw [mul_comm, Real.sqrt_mul hk_nn]
      congr 1; refine (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2 ?_
      calc |(m : ℝ) - (n : ℝ)| / (n : ℝ)
          = ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * z ^ 2 := by
              rw [hn14, hz_sq]; field_simp [hsqrt_n_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
        _ = ((n : ℝ) ^ (-(1 / 4 : ℝ)) * z) * ((n : ℝ) ^ (-(1 / 4 : ℝ)) * z) := by ring
    have ham : 2 * z ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (1 - z)]
    rw [hid, ← hz_sq]
    calc 2 * (Real.sqrt ((Fintype.card ι : ℝ) - 1) * ((n : ℝ) ^ (-(1 / 4 : ℝ)) * z))
        = Real.sqrt ((Fintype.card ι : ℝ) - 1) * (n : ℝ) ^ (-(1 / 4 : ℝ)) * (2 * z) := by ring
      _ ≤ Real.sqrt ((Fintype.card ι : ℝ) - 1) * (n : ℝ) ^ (-(1 / 4 : ℝ)) * (1 + z ^ 2) := by
          gcongr
  let t1 (m : ℕ) : ℝ := Real.sqrt ((Fintype.card ι : ℝ) - 1) * (n : ℝ) ^ (-(1 / 4 : ℝ)) *
    (1 + |(m : ℝ) - (n : ℝ)| / Real.sqrt (n : ℝ))
  let t2 (m : ℕ) : ℝ := 3 * ((m : ℝ) - (n : ℝ)) ^ 2 / (n : ℝ)
  let t3 (m : ℕ) : ℝ := (Fintype.card ι : ℝ) * |(m : ℝ) - (n : ℝ)| / (n : ℝ)
  have hint_t1 : Integrable t1 (poissonMeasure n) :=
    ((integrable_const 1).add (hint_abs.div_const _)).const_mul _
  have hint_t2 : Integrable t2 (poissonMeasure n) :=
    ((integrable_sub_sq_poissonMeasure n).const_mul 3).div_const _
  have hint_t3 : Integrable t3 (poissonMeasure n) := (hint_abs.const_mul _).div_const _
  have hint12 : Integrable (fun m ↦ t1 m + t2 m) (poissonMeasure n) := hint_t1.add hint_t2
  have hint123 : Integrable (fun m ↦ t1 m + t2 m + t3 m) (poissonMeasure n) := hint12.add hint_t3
  refine (integral_mono houter_int hint123 fun m ↦
    (hinner_bound m).trans (by linarith [h_sqrt_le m])).trans ?_
  rw [integral_add hint12 hint_t3, integral_add hint_t1 hint_t2]
  dsimp only [t1, t2, t3]
  have hvar_n : ∫ m : ℕ, ((m : ℝ) - (n : ℝ)) ^ 2 ∂poissonMeasure n = (n : ℝ) := by
    simpa only [NNReal.coe_natCast] using integral_sub_pow_two_poissonMeasure (n : ℝ≥0)
  rw [integral_const_mul, integral_add (integrable_const 1) (hint_abs.div_const _),
    integral_const, probReal_univ, one_smul, integral_div, integral_div, integral_const_mul,
    hvar_n, integral_div, integral_const_mul]
  have h1 : 1 + (∫ m : ℕ, |(m : ℝ) - (n : ℝ)| ∂poissonMeasure n) / Real.sqrt (n : ℝ) ≤ 2 := by
    linarith [(div_le_one hsqrt_n_pos).mpr h_abs_int]
  have h2 : 3 * (n : ℝ) / (n : ℝ) = 3 := by field_simp [hn_pos.ne']
  have h3 : (Fintype.card ι : ℝ) * (∫ m : ℕ, |(m : ℝ) - (n : ℝ)| ∂poissonMeasure n) / (n : ℝ) ≤
      (Fintype.card ι : ℝ) / Real.sqrt (n : ℝ) := by
    calc (Fintype.card ι : ℝ) * (∫ m : ℕ, |(m : ℝ) - (n : ℝ)| ∂poissonMeasure n) / (n : ℝ)
        ≤ (Fintype.card ι : ℝ) * Real.sqrt (n : ℝ) / (n : ℝ) := by gcongr
      _ = (Fintype.card ι : ℝ) * Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
            rw [Real.mul_self_sqrt hn_pos.le]
      _ = (Fintype.card ι : ℝ) / Real.sqrt (n : ℝ) := by field_simp [hsqrt_n_pos.ne']
  have hk_nn : 0 ≤ Real.sqrt ((Fintype.card ι : ℝ) - 1) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  linarith [mul_le_mul_of_nonneg_left h1 hk_nn]

private lemma tendstoInDistribution_tumanyanNormalizedChiSq_atTop
    {ι : ℕ → Type*} [∀ r, Fintype (ι r)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (n : ℕ → ℕ) (p : ∀ r, StdSimplex ℝ≥0 (ι r)) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hcard : Tendsto (fun r ↦ Fintype.card (ι r)) atTop atTop)
    (hnp : ∀ C : ℝ, ∀ᶠ r in atTop, ∀ i : ι r, C ≤ (n r : ℝ) * (p r).weights i) :
    let _ := fun r ↦ TauCeti.Probability.isProbabilityMeasure_multinomialMeasure (n r) (p r)
    TendstoInDistribution
      (fun r (N : ι r → ℕ) ↦ tumanyanNormalizedChiSq (n r) N (fun i ↦ ((p r).weights i : ℝ)))
      atTop Z (fun r ↦ multinomialMeasure (n r) (p r)) P' := by
  classical
  let _ := fun r ↦ TauCeti.Probability.isProbabilityMeasure_multinomialMeasure (n r) (p r)
  let Q : ∀ r, Measure (ι r → ℕ) :=
    fun r ↦ Measure.pi fun i ↦ poissonMeasure ((n r : ℝ≥0) * (p r).weights i)
  let k : ℕ → ℕ := fun r ↦ Fintype.card (ι r)
  let T (r : ℕ) (K : ι r → ℕ) : ℝ :=
    ∑ i, ((K i : ℝ) - (n r : ℝ) * (p r).weights i) ^ 2 / ((n r : ℝ) * (p r).weights i)
  have hpo_clt := tendstoInDistribution_poissonized_chiSq n p hZ hcard hnp
  let a (r : ℕ) : ℝ := Real.sqrt ((k r : ℝ) / ((k r : ℝ) - 1))
  let b (r : ℕ) : ℝ := (Real.sqrt (2 * ((k r : ℝ) - 1)))⁻¹
  have hcard_real : Tendsto (fun r ↦ (k r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hcard
  have ha_lim : Tendsto a atTop (𝓝 1) := by
    have hinv : Tendsto (fun r ↦ (1 - ((k r : ℝ))⁻¹)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero, inv_one, Function.comp_def] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp hcard_real)).inv₀ (by norm_num)
    have hratio : Tendsto (fun r ↦ (k r : ℝ) / ((k r : ℝ) - 1)) atTop (𝓝 1) := by
      refine hinv.congr' ?_
      filter_upwards [hcard.eventually (eventually_ge_atTop 2)] with r hr
      have hk_ge : (2 : ℝ) ≤ (k r : ℝ) := by exact_mod_cast hr
      field_simp [show (k r : ℝ) ≠ 0 by linarith, show (k r : ℝ) - 1 ≠ 0 by linarith]
    simpa only [Real.sqrt_one] using hratio.sqrt
  have hb_lim : Tendsto b atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <| tendsto_sqrt_atTop.comp <|
      (tendsto_atTop_add_const_right _ (-1) hcard_real).const_mul_atTop zero_lt_two
  have hpo_tum_eq : ∀ᶠ r in atTop, ∀ y : ι r → ℕ,
      tumanyanNormalizedChiSq (n r) y (fun i ↦ ((p r).weights i : ℝ)) =
        a r * ((T r y - (k r : ℝ)) / Real.sqrt (2 * (k r : ℝ))) + b r := by
    filter_upwards [hcard.eventually (eventually_ge_atTop 2)] with r hr y
    have hk_ge : (2 : ℝ) ≤ (k r : ℝ) := by exact_mod_cast hr
    have hk1_pos : 0 < (k r : ℝ) - 1 := by linarith
    have hk_pos : 0 < (k r : ℝ) := by linarith
    have hsqrt_ratio : a r / Real.sqrt (2 * (k r : ℝ)) = b r := by
      dsimp only [a, b]
      rw [Real.sqrt_div hk_pos.le, div_div, ← Real.sqrt_mul hk1_pos.le,
        show ((k r : ℝ) - 1) * (2 * (k r : ℝ)) = (k r : ℝ) * (2 * ((k r : ℝ) - 1)) by ring,
        Real.sqrt_mul hk_pos.le]
      field_simp [(Real.sqrt_pos.mpr hk_pos).ne',
        (Real.sqrt_pos.mpr (by linarith : 0 < 2 * ((k r : ℝ) - 1))).ne']
    rw [tumanyanNormalizedChiSq_def]; dsimp only [T, k]
    rw [show (∑ i, ((y i : ℝ) - (n r : ℝ) * (p r).weights i) ^ 2 /
          ((n r : ℝ) * (p r).weights i) - ((Fintype.card (ι r) : ℝ) - 1)) /
          Real.sqrt (2 * ((Fintype.card (ι r) : ℝ) - 1)) =
        (∑ i, ((y i : ℝ) - (n r : ℝ) * (p r).weights i) ^ 2 /
          ((n r : ℝ) * (p r).weights i) - (k r : ℝ)) * (a r / Real.sqrt (2 * (k r : ℝ))) + b r by
      rw [hsqrt_ratio]; dsimp only [b]; rw [div_eq_mul_inv]; ring]
    ring
  have hpo_ab : TendstoInDistribution
      (fun r (y : ι r → ℕ) ↦ a r * ((T r y - (k r : ℝ)) / Real.sqrt (2 * (k r : ℝ))) + b r)
      atTop Z Q P' := by
    have hW_lim : ∀ ε : ℝ, 0 < ε → Tendsto (fun r ↦ (Q r).real
        {y : ι r → ℕ | ε ≤ dist (a r, b r) ((1 : ℝ), (0 : ℝ))}) atTop (𝓝 0) := by
      intro ε hε
      refine tendsto_const_nhds.congr' <|
        ((ha_lim.prodMk_nhds hb_lim).eventually (Metric.ball_mem_nhds _ hε)).mono fun r hr ↦ ?_
      have hlt : dist (a r, b r) ((1 : ℝ), (0 : ℝ)) < ε := by simpa [dist_comm] using hr
      dsimp only
      rw [Set.eq_empty_of_forall_notMem
          (s := {y : ι r → ℕ | ε ≤ dist (a r, b r) ((1 : ℝ), (0 : ℝ))})
          fun _ hge ↦ not_lt_of_ge hge hlt, measureReal_empty]
    have hcomp := hpo_clt.continuous_comp_prodMk_of_tendsto_measure_dist_ge (E' := ℝ × ℝ)
      (g := fun q : ℝ × (ℝ × ℝ) ↦ q.2.1 * q.1 + q.2.2) (by fun_prop)
      (fun _ ↦ aemeasurable_const) hW_lim
    refine hcomp.congr' (fun r ↦ ?_) (Eventually.of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
      (.of_forall fun ω' ↦ by simp)
    exact ((((measurable_chiSqSum (n r) (fun i ↦ ((p r).weights i : ℝ))).sub_const _).div_const
      _).const_mul _).add_const _ |>.aemeasurable
  have htum_meas (r : ℕ) :
      Measurable (fun K : ι r → ℕ ↦
        tumanyanNormalizedChiSq (n r) K (fun i ↦ ((p r).weights i : ℝ))) :=
    measurable_tumanyanNormalizedChiSq (n r) (fun i ↦ ((p r).weights i : ℝ))
  have hpo_tum : TendstoInDistribution
      (fun r (y : ι r → ℕ) ↦ tumanyanNormalizedChiSq (n r) y (fun i ↦ ((p r).weights i : ℝ)))
      atTop Z Q P' :=
    hpo_ab.congr' (fun r ↦ (htum_meas r).aemeasurable)
      (hpo_tum_eq.mono fun r hr ↦ .of_forall fun y ↦ (hr y).symm) EventuallyEq.rfl
  let _ : ∀ r, MeasurableSpace (ι r) := fun _ ↦ ⊤
  have _ : ∀ r, MeasurableSingletonClass (ι r) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let μ_c (r : ℕ) : Measure (ℕ × (ℕ → ι r)) :=
    (poissonMeasure (n r)).prod (Measure.infinitePi fun _ : ℕ ↦ categoricalMeasure (p r))
  have _ (r : ℕ) : IsProbabilityMeasure (μ_c r) := by dsimp only [μ_c]; infer_instance
  let Y_c (r : ℕ) (ω : ℕ × (ℕ → ι r)) (i : ι r) : ℕ :=
    ((Finset.range ω.1).filter fun j ↦ ω.2 j = i).card
  let N_c (r : ℕ) (ω : ℕ × (ℕ → ι r)) (i : ι r) : ℕ :=
    ((Finset.range (n r)).filter fun j ↦ ω.2 j = i).card
  let X_c (r : ℕ) (ω : ℕ × (ℕ → ι r)) : ℝ :=
    tumanyanNormalizedChiSq (n r) (Y_c r ω) (fun i ↦ ((p r).weights i : ℝ))
  let W_c (r : ℕ) (ω : ℕ × (ℕ → ι r)) : ℝ :=
    tumanyanNormalizedChiSq (n r) (N_c r ω) (fun i ↦ ((p r).weights i : ℝ))
  have hY_meas (r : ℕ) : Measurable (Y_c r) := measurable_count_range_prod
  have hN_meas (r : ℕ) : Measurable (N_c r) :=
    (measurable_count_finset (Finset.range (n r))).comp measurable_snd
  have hY_law (r : ℕ) : HasLaw (Y_c r) (Q r) (μ_c r) :=
    ⟨(hY_meas r).aemeasurable, TauCeti.Probability.map_card_filter_prod_poissonMeasure (n r) (p r)⟩
  have hN_law (r : ℕ) : HasLaw (N_c r) (multinomialMeasure (n r) (p r)) (μ_c r) :=
    hasLaw_count_range_multinomialMeasure (n r) (p r)
  have hX_clt : TendstoInDistribution X_c atTop Z μ_c P' := by
    refine ⟨fun r ↦ (htum_meas r).comp (hY_meas r) |>.aemeasurable, hZ.aemeasurable, ?_⟩
    have hmap_eq : (fun r ↦ (⟨(μ_c r).map (X_c r), inferInstance⟩ : ProbabilityMeasure ℝ)) =
        fun r ↦ ⟨(Q r).map (fun K ↦
          tumanyanNormalizedChiSq (n r) K (fun i ↦ ((p r).weights i : ℝ))), inferInstance⟩ := by
      funext r; refine Subtype.ext ?_; dsimp only [X_c]
      rw [← (hY_law r).map_eq, Measure.map_map (htum_meas r) (hY_meas r)]; rfl
    rw [hmap_eq]; exact hpo_tum.tendsto
  have hL1_zero : Tendsto (fun r ↦ ∫ ω, |W_c r ω - X_c r ω| ∂(μ_c r)) atTop (𝓝 0) := by
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp ((hcard.eventually (eventually_ge_atTop 2)).and (hnp 1))
    have hn_ev : Tendsto (fun r ↦ (n r : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hcard_real
      filter_upwards [eventually_ge_atTop R₁] with r hr
      have h1 : ∑ i : ι r, (1 : ℝ) ≤ ∑ i : ι r, (n r : ℝ) * (p r).weights i :=
        Finset.sum_le_sum fun i _ ↦ (hR₁ r hr).2 i
      simpa [← Finset.mul_sum, (p r).sum_coe_weights] using h1
    have h_k_div_n_zero : Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (hnp ((ε / 2)⁻¹))
      filter_upwards [eventually_ge_atTop (max R₁ R₂)] with r hr
      have hk_pos : (0 : ℝ) < k r :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (hR₁ r ((le_max_left _ _).trans hr)).1)
      have hn_ge : (k r : ℝ) * (ε / 2)⁻¹ ≤ (n r : ℝ) := by
        have hsum : ∑ i : ι r, (ε / 2)⁻¹ ≤ ∑ i : ι r, (n r : ℝ) * (p r).weights i :=
          Finset.sum_le_sum fun i _ ↦ hR₂ r ((le_max_right _ _).trans hr) i
        simpa [← Finset.mul_sum, (p r).sum_coe_weights, k] using hsum
      have hn_pos : (0 : ℝ) < n r :=
        lt_of_lt_of_le (mul_pos hk_pos (inv_pos.mpr (half_pos hε))) hn_ge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      calc (k r : ℝ) / (n r : ℝ) ≤ (k r : ℝ) / ((k r : ℝ) * (ε / 2)⁻¹) := by gcongr
        _ = ε / 2 := by field_simp [hk_pos.ne', hε.ne']
        _ < ε := half_lt_self hε
    have hbound_zero : Tendsto (fun r ↦ Real.sqrt 2 * (n r : ℝ) ^ (-(1 / 4 : ℝ)) +
        3 / Real.sqrt (2 * ((k r : ℝ) - 1)) + Real.sqrt ((k r : ℝ) / (n r : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r ↦ Real.sqrt 2 * (n r : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hn_ev).const_mul
          (Real.sqrt 2)
      have h2 : Tendsto (fun r ↦ 3 / Real.sqrt (2 * ((k r : ℝ) - 1))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop <| tendsto_sqrt_atTop.comp <|
          (tendsto_atTop_add_const_right _ (-1) hcard_real).const_mul_atTop zero_lt_two
      convert (h1.add h2).add h_k_div_n_zero.sqrt using 1; simp
    refine squeeze_zero' (Eventually.of_forall fun r ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      ?_ hbound_zero
    filter_upwards [eventually_ge_atTop R₁] with r hr
    have hk_ge : 2 ≤ k r := (hR₁ r hr).1
    have hp_pos : ∀ i : ι r, 0 < (p r).weights i := fun i ↦ by
      have : (0 : ℝ) < (n r : ℝ) * (p r).weights i := lt_of_lt_of_le zero_lt_one ((hR₁ r hr).2 i)
      exact NNReal.coe_pos.mp (pos_of_mul_pos_right this (Nat.cast_nonneg _))
    have hn_pos_nat : 1 ≤ n r := by
      have hsum : ∑ i : ι r, (1 : ℝ) ≤ ∑ i : ι r, (n r : ℝ) * (p r).weights i :=
        Finset.sum_le_sum fun i _ ↦ (hR₁ r hr).2 i
      have hk_le_n : (k r : ℝ) ≤ (n r : ℝ) := by
        simpa [← Finset.mul_sum, (p r).sum_coe_weights, k] using hsum
      exact_mod_cast (by exact_mod_cast (by omega : 1 ≤ k r) : (1 : ℝ) ≤ k r).trans hk_le_n
    have hcoup := integral_abs_chiSqSum_poissonCoupling_le hn_pos_nat hk_ge (p r) hp_pos
    have hk_real : (2 : ℝ) ≤ (k r : ℝ) := by exact_mod_cast hk_ge
    have hdenom_pos : 0 < Real.sqrt (2 * ((k r : ℝ) - 1)) := Real.sqrt_pos.mpr (by linarith)
    have hdiff_eq (ω : ℕ × (ℕ → ι r)) :
        |W_c r ω - X_c r ω| = |T r (Y_c r ω) - T r (N_c r ω)| /
          Real.sqrt (2 * ((k r : ℝ) - 1)) := by
      dsimp only [W_c, X_c, tumanyanNormalizedChiSq, T, k]
      rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hdenom_pos, abs_sub_comm]
    simp_rw [hdiff_eq, integral_div]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsk1 : Real.sqrt ((k r : ℝ) - 1) ≠ 0 :=
      (Real.sqrt_pos.mpr (by linarith : 0 < (k r : ℝ) - 1)).ne'
    have ht1 : 2 * Real.sqrt ((k r : ℝ) - 1) * (n r : ℝ) ^ (-(1 / 4 : ℝ)) /
        Real.sqrt (2 * ((k r : ℝ) - 1)) = Real.sqrt 2 * (n r : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_mul zero_le_two]; field_simp [hs2, hsk1]; rw [Real.sq_sqrt zero_le_two]
    have ht3 : (k r : ℝ) / Real.sqrt (n r : ℝ) / Real.sqrt (2 * ((k r : ℝ) - 1)) ≤
        Real.sqrt ((k r : ℝ) / (n r : ℝ)) := by
      have hk_sqrt_le : Real.sqrt (k r : ℝ) ≤ Real.sqrt (2 * ((k r : ℝ) - 1)) :=
        Real.sqrt_le_sqrt (by linarith)
      have hn_pos : (0 : ℝ) < n r := Nat.cast_pos.mpr hn_pos_nat
      rw [Real.sqrt_div (Nat.cast_nonneg _), div_div, div_le_div_iff₀
        (mul_pos (Real.sqrt_pos.mpr hn_pos) hdenom_pos) (Real.sqrt_pos.mpr hn_pos)]
      calc (k r : ℝ) * Real.sqrt (n r : ℝ)
          = (Real.sqrt (k r : ℝ) * Real.sqrt (k r : ℝ)) * Real.sqrt (n r : ℝ) := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
        _ ≤ (Real.sqrt (k r : ℝ) * Real.sqrt (2 * ((k r : ℝ) - 1))) * Real.sqrt (n r : ℝ) := by
              gcongr
        _ = Real.sqrt (k r : ℝ) * (Real.sqrt (n r : ℝ) * Real.sqrt (2 * ((k r : ℝ) - 1))) := by
              ring
    have hdiv := div_le_div_of_nonneg_right hcoup hdenom_pos.le
    rw [add_div, add_div, ht1] at hdiv; linarith
  have hprob_zero : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun r ↦ (μ_c r).real {ω | ε ≤ dist (W_c r ω) (X_c r ω)}) atTop (𝓝 0) := by
    intro ε hε
    have hint_diff (r : ℕ) : Integrable (fun ω ↦ |W_c r ω - X_c r ω|) (μ_c r) := by
      have hdiv (ω : ℕ × (ℕ → ι r)) : |W_c r ω - X_c r ω| =
          |(T r (N_c r ω) - T r (Y_c r ω)) / Real.sqrt (2 * ((k r : ℝ) - 1))| := by
        dsimp only [W_c, X_c, tumanyanNormalizedChiSq, T, k]; congr 1; ring
      simp_rw [hdiv]
      exact (((integrable_chiSqSum_of_hasLaw_multinomial (hN_law r)).sub
        (integrable_chiSqSum_of_hasLaw_pi_poisson (hY_law r))).div_const _).abs
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun r ↦ ?_)
      (by simpa using hL1_zero.const_mul ε⁻¹)
    have hmark := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
      (hint_diff r) ε
    simp_rw [Real.dist_eq]; exact (le_inv_mul_iff₀ hε).mpr hmark
  have hW_clt := tendstoInDistribution_of_tendsto_measure_dist_ge hX_clt
    (fun r ↦ (htum_meas r).comp (hN_meas r) |>.aemeasurable) hprob_zero
  refine ⟨fun r ↦ (htum_meas r).aemeasurable, hZ.aemeasurable, ?_⟩
  have hmap_eq : (fun r ↦ (⟨(multinomialMeasure (n r) (p r)).map
      (fun K ↦ tumanyanNormalizedChiSq (n r) K (fun i ↦ ((p r).weights i : ℝ))),
        inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun r ↦ ⟨(μ_c r).map (W_c r), inferInstance⟩ := by
    funext r; refine Subtype.ext ?_; dsimp only [W_c]
    rw [← (hN_law r).map_eq, Measure.map_map (htum_meas r) (hN_meas r)]; rfl
  rw [hmap_eq]; exact hW_clt.tendsto

/-- **Tumanyan's growing-cells chi-squared theorem (canonical multinomial laws)**: along any
countably generated filter `l` on an index type `J`, if the cell counts `Fintype.card (ι r)` tend
to `∞` and `∀ C : ℝ, ∀ᶠ r in l, ∀ i : ι r, C ≤ (n r : ℝ) * (p r).weights i`, then
`tumanyanNormalizedChiSq (n r) N (p r)` under `multinomialMeasure (n r) (p r)` converges in
distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_tumanyanNormalizedChiSq_multinomialMeasure
    {J : Type*} {l : Filter J} [l.IsCountablyGenerated]
    {ι : J → Type*} [∀ r, Fintype (ι r)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (n : J → ℕ) (p : ∀ r, StdSimplex ℝ≥0 (ι r)) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hcard : Tendsto (fun r ↦ Fintype.card (ι r)) l atTop)
    (hnp : ∀ C : ℝ, ∀ᶠ r in l, ∀ i : ι r, C ≤ (n r : ℝ) * (p r).weights i) :
    let _ := fun r ↦ TauCeti.Probability.isProbabilityMeasure_multinomialMeasure (n r) (p r)
    TendstoInDistribution
      (fun r (N : ι r → ℕ) ↦ tumanyanNormalizedChiSq (n r) N (fun i ↦ ((p r).weights i : ℝ)))
      l Z (fun r ↦ multinomialMeasure (n r) (p r)) P' := by
  classical
  let _ := fun r ↦ TauCeti.Probability.isProbabilityMeasure_multinomialMeasure (n r) (p r)
  have hmeas (r : J) : AEMeasurable
      (fun N : ι r → ℕ ↦ tumanyanNormalizedChiSq (n r) N (fun i ↦ ((p r).weights i : ℝ)))
      (multinomialMeasure (n r) (p r)) :=
    (measurable_tumanyanNormalizedChiSq (n r) (fun i ↦ ((p r).weights i : ℝ))).aemeasurable
  refine (tendstoInDistribution_iff_forall_seq_tendsto hmeas hZ.aemeasurable).mpr fun u hu ↦ ?_
  exact tendstoInDistribution_tumanyanNormalizedChiSq_atTop (fun m ↦ n (u m)) (fun m ↦ p (u m))
    hZ (hcard.comp hu) fun C ↦ hu.eventually (hnp C)

/-- **Tumanyan's growing-cells chi-squared theorem (general `HasLaw` form)**: for arbitrary
multinomial random vectors `N r : Ω r → ι r → ℕ` with
`HasLaw (N r) (multinomialMeasure (n r) (p r)) (P r)` along a countably generated filter `l`, if
`Fintype.card (ι r) → ∞` and `∀ C : ℝ, ∀ᶠ r in l, ∀ i : ι r, C ≤ (n r : ℝ) * (p r).weights i`,
then `tumanyanNormalizedChiSq (n r) (N r ω) (p r)` converges in distribution to
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_tumanyanNormalizedChiSq
    {J : Type*} {l : Filter J} [l.IsCountablyGenerated]
    {ι : J → Type*} [∀ r, Fintype (ι r)]
    {Ω : J → Type*} [∀ r, MeasurableSpace (Ω r)]
    {P : ∀ r, Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (n : J → ℕ) (N : ∀ r, Ω r → ι r → ℕ) (p : ∀ r, StdSimplex ℝ≥0 (ι r)) {Z : Ω' → ℝ}
    (hN : ∀ r, HasLaw (N r) (multinomialMeasure (n r) (p r)) (P r))
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hcard : Tendsto (fun r ↦ Fintype.card (ι r)) l atTop)
    (hnp : ∀ C : ℝ, ∀ᶠ r in l, ∀ i : ι r, C ≤ (n r : ℝ) * (p r).weights i) :
    TendstoInDistribution
      (fun r ω ↦ tumanyanNormalizedChiSq (n r) (N r ω) (fun i ↦ ((p r).weights i : ℝ)))
      l Z P P' := by
  let _ := fun r ↦ TauCeti.Probability.isProbabilityMeasure_multinomialMeasure (n r) (p r)
  have hcanon := tendstoInDistribution_tumanyanNormalizedChiSq_multinomialMeasure n p hZ hcard hnp
  have htum_meas (r : J) :
      Measurable (fun K : ι r → ℕ ↦
        tumanyanNormalizedChiSq (n r) K (fun i ↦ ((p r).weights i : ℝ))) :=
    measurable_tumanyanNormalizedChiSq (n r) (fun i ↦ ((p r).weights i : ℝ))
  refine ⟨fun r ↦ (htum_meas r).comp_aemeasurable (hN r).aemeasurable, hZ.aemeasurable, ?_⟩
  have hmap_eq : (fun r ↦ (⟨(P r).map (fun ω ↦
      tumanyanNormalizedChiSq (n r) (N r ω) (fun i ↦ ((p r).weights i : ℝ))),
        inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun r ↦ ⟨(multinomialMeasure (n r) (p r)).map (fun K ↦
        tumanyanNormalizedChiSq (n r) K (fun i ↦ ((p r).weights i : ℝ))), inferInstance⟩ := by
    funext r; refine Subtype.ext ?_; dsimp only
    rw [← (hN r).map_eq, AEMeasurable.map_map_of_aemeasurable (htum_meas r).aemeasurable
      (hN r).aemeasurable]; rfl
  rw [hmap_eq]; exact hcanon.tendsto

/-- Active non-vacuity witness for
`Statistics.tendstoInDistribution_tumanyanNormalizedChiSq_multinomialMeasure`:
the uniform probability vectors on `Fin (r + 2)` with sample sizes `n r = (r + 2) ^ 2` satisfy
diverging cell counts, uniform expected-count growth
`∀ C, ∀ᶠ r, ∀ i, C ≤ (n r : ℝ) * (p r).weights i`,
and convergence in distribution of `tumanyanNormalizedChiSq` to `gaussianReal 0 1`. -/
theorem exists_tumanyanNormalizedChiSq_witness :
    ∃ (ι : ℕ → Type) (_ : ∀ r, Fintype (ι r)) (n : ℕ → ℕ)
      (p : ∀ r, StdSimplex ℝ≥0 (ι r)),
      (∀ r, Nontrivial (ι r)) ∧
      Tendsto (fun r ↦ Fintype.card (ι r)) atTop atTop ∧
      (∀ C : ℝ, ∀ᶠ r in atTop, ∀ i : ι r, C ≤ (n r : ℝ) * (p r).weights i) ∧
      (let _ := fun r ↦ TauCeti.Probability.isProbabilityMeasure_multinomialMeasure (n r) (p r);
        TendstoInDistribution
          (fun r (N : ι r → ℕ) ↦
            tumanyanNormalizedChiSq (n r) N (fun i ↦ ((p r).weights i : ℝ)))
          atTop (id : ℝ → ℝ) (fun r ↦ multinomialMeasure (n r) (p r)) (gaussianReal 0 1)) := by
  let ι : ℕ → Type := fun r ↦ Fin (r + 2)
  let n : ℕ → ℕ := fun r ↦ (r + 2) ^ 2
  let p : ∀ r, StdSimplex ℝ≥0 (ι r) := fun r ↦
    { weights := Finsupp.equivFunOnFinite.symm fun _ : Fin (r + 2) ↦ ((r : ℝ≥0) + 2)⁻¹
      nonneg := fun _ ↦ by positivity
      total := by
        dsimp only [ι]
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
        exact mul_inv_cancel₀ (by positivity) }
  have hcard : Tendsto (fun r ↦ Fintype.card (ι r)) atTop atTop := by
    simp only [ι, Fintype.card_fin]
    exact tendsto_atTop_mono (fun r ↦ Nat.le_add_right r 2) tendsto_id
  have hnp : ∀ C : ℝ, ∀ᶠ r in atTop, ∀ i : ι r, C ≤ (n r : ℝ) * (p r).weights i := by
    intro C
    filter_upwards [eventually_ge_atTop (Nat.ceil C)] with r hr i
    have hval : (n r : ℝ) * (p r).weights i = (r : ℝ) + 2 := by
      dsimp only [n, p, ι]; rw [Finsupp.coe_equivFunOnFinite_symm]; push_cast
      field_simp [(by positivity : (0 : ℝ) < (r : ℝ) + 2).ne']
    rw [hval]; linarith [(Nat.le_ceil C).trans (Nat.cast_le.mpr hr)]
  exact ⟨ι, inferInstance, n, p, fun r ↦ Fin.nontrivial_iff_two_le.mpr (by omega), hcard, hnp,
    tendstoInDistribution_tumanyanNormalizedChiSq_multinomialMeasure n p HasLaw.id hcard hnp⟩

end TumanyanMain

end Statistics
