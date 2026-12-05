/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Resampling.Bootstrap
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Multinomial.Basic

import PaperLib.Probability.Distributions.GammaMedian.ChenRubin
import PaperLib.Probability.Distributions.MultinomialSubsampling
import PaperLib.Probability.Distributions.PoissonBinomialMedian.JogdeoSamuels
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Distributions.Categorical.Basic
import TauCeti.Probability.Distributions.Multinomial.Poisson
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.SmallRate
import TauCeti.Probability.Distributions.Poisson.Sum
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Poisson Median Bounds, Monotone Poisson Approximation, and Factorial Tail Estimates

Non-asymptotic median inequalities for integer-rate Poisson distributions, the Mitzenmacher–Upfal
monotone and antitone Poisson approximation bounds for multinomial balls-into-bins distributions
(including Lebesgue and Bochner expectation forms and max-load box/union corollaries),
non-asymptotic Stirling factorial and Poisson point-mass/tail bounds, concrete `[Nontrivial]`
and sharpness witnesses on `Fin 2`, Poisson parity identities, and process-level Poissonization
of i.i.d. multinomial sampling (proved under standard Lean axioms).

1. **Poisson median bounds**: for every `m : ℕ`, both `Po(m) (Set.Iic m) > 1 / 2` (proved by
   bridging the Chen–Rubin Gamma median bounds in
   `PaperLib.Probability.Distributions.GammaMedian.ChenRubin` with the exact Poisson–Gamma tail
   identity in `TauCeti.Probability.Distributions.Poisson.Tail`) and `Po(m) (Set.Ici m) > 1 / 2`
   (lifting `ProbabilityTheory.poissonMeasure_real_Ici_gt_half` from
   `PaperLib.Probability.Distributions.PoissonBinomialMedian.JogdeoSamuels`).
2. **Monotone and antitone Poisson approximation (Mitzenmacher–Upfal Corollary 5.11)**: via
   Poissonization (`TauCeti.Probability.bind_poissonMeasure_multinomialMeasure`) and sample-size
   monotonicity (`ProbabilityTheory.integral_multinomialMeasure_mono_size`), for every upward-closed
   or downward-closed event `E : Set (ι → ℕ)` and simplex `p : Convexity.StdSimplex ℝ≥0 ι`,
   `multinomialMeasure m p E ≤ 2 * (Measure.pi fun i ↦ Po(m * p.weights i)) E`, specializing to
   `ProbabilityTheory.uniformStdSimplex ι` with rate `m / Fintype.card ι`, together with layer-cake
   expectation inequalities and balls-into-bins max-load tail corollaries.
3. **Factorial and Poisson point-mass/tail bounds**: non-asymptotic Stirling bounds
   `k! ≤ e * √k * (k / e) ^ k` (`1 ≤ k`), `(k / e) ^ k ≤ k!`, and matching Poisson lower and
   upper bounds for singletons and upper tails `Set.Ici k`.
4. **Concrete `[Nontrivial]` and sharpness witnesses**: exact `Po(1)` median evaluations
   `Po(1).real (Set.Iic 1) = 2 / e > 1 / 2` and `Po(1).real (Set.Ici 1) = 1 - e⁻¹ > 1 / 2`, plus
   explicit monotone (`m = 2`) and antitone (`m = 1`) witnesses on `Fin 2` showing that factor `2`
   cannot be replaced by any constant `≤ 1`.
5. **Poisson parity identities (Mitzenmacher–Upfal Section 5.4)**: exact closed forms
   `Po(r).real {k | Even k} = (1 + exp (-2 * r)) / 2` and
   `Po(r).real {k | Odd k} = (1 - exp (-2 * r)) / 2`, `HasLaw` random-variable forms, half-mass
   bounds, `r = 0` boundary values, and `r → ∞` convergence to `1 / 2`.
6. **Poissonization of multinomial sampling (Mitzenmacher–Upfal Section 5.4, Theorem 5.6)**:
   for an i.i.d. sequence `X : ℕ → Ω → ι` with law `D` and an independent `Po(t)` count `N`,
   the histogram `H ω i = {j ∈ Finset.range (N ω) | X j ω = i}.card` is measurable /
   `AEMeasurable`, has joint law equal to both the Poisson mixture of multinomial measures and
   `Measure.pi fun i ↦ Po((D {i}).toNNReal * t)`, has mutually independent
   `Po((D {i}).toNNReal * t)` coordinates, satisfies the canonical product-space realization on
   `Po(t) × Measure.infinitePi fun _ ↦ D`, and yields exact marginal and joint even-parity
   probabilities for Poissonized multinomial counts.

## Main declarations

- `ProbabilityTheory.poissonMeasure_real_Iic_gt_half`,
  `ProbabilityTheory.poissonMeasure_Iic_gt_half`,
  `ProbabilityTheory.poissonMeasure_Ici_gt_half`: Poisson median lower bounds for all `m : ℕ`
  (reusing `ProbabilityTheory.poissonMeasure_real_Ici_gt_half` from
  `PaperLib.Probability.Distributions.PoissonBinomialMedian.JogdeoSamuels`).
- `ProbabilityTheory.multinomialMeasure_le_of_le_of_monotone`,
  `ProbabilityTheory.multinomialMeasure_real_le_of_le_of_monotone`,
  `ProbabilityTheory.multinomialMeasure_le_of_le_of_antitone`,
  `ProbabilityTheory.multinomialMeasure_real_le_of_le_of_antitone`: sample-size monotonicity for
  upward-closed and downward-closed count events.
- `ProbabilityTheory.multinomialMeasure_le_two_mul_pi_poissonMeasure_mul_weights_of_monotone`,
  `ProbabilityTheory.multinomialMeasure_real_le_two_mul_pi_poissonMeasure_mul_weights_of_monotone`,
  `ProbabilityTheory.multinomialMeasure_le_two_mul_pi_poissonMeasure_mul_weights_of_antitone`,
  `ProbabilityTheory.multinomialMeasure_real_le_two_mul_pi_poissonMeasure_mul_weights_of_antitone`:
  general-simplex monotone and antitone Poisson approximation bounds.
- `ProbabilityTheory.multinomialMeasure_le_two_mul_pi_poissonMeasure_of_monotone`,
  `ProbabilityTheory.multinomialMeasure_real_le_two_mul_pi_poissonMeasure_of_monotone`,
  `ProbabilityTheory.multinomialMeasure_le_two_mul_pi_poissonMeasure_of_antitone`,
  `ProbabilityTheory.multinomialMeasure_real_le_two_mul_pi_poissonMeasure_of_antitone`:
  uniform-simplex monotone and antitone Poisson approximation bounds (Mitzenmacher–Upfal
  Corollary 5.11).
- `ProbabilityTheory.HasLaw.measure_le_two_mul_pi_poissonMeasure_of_monotone`,
  `ProbabilityTheory.HasLaw.measureReal_le_two_mul_pi_poissonMeasure_of_monotone`,
  `ProbabilityTheory.HasLaw.measure_le_two_mul_pi_poissonMeasure_of_antitone`,
  `ProbabilityTheory.HasLaw.measureReal_le_two_mul_pi_poissonMeasure_of_antitone`:
  random-variable (`HasLaw`) monotone and antitone Poisson approximation corollaries.
- `ProbabilityTheory.lintegral_multinomialMeasure_le_two_mul_pi_poissonMeasure_of_monotone`,
  `ProbabilityTheory.integral_multinomialMeasure_le_two_mul_pi_poissonMeasure_of_monotone`,
  `ProbabilityTheory.lintegral_multinomialMeasure_le_two_mul_pi_poissonMeasure_of_antitone`,
  `ProbabilityTheory.integral_multinomialMeasure_le_two_mul_pi_poissonMeasure_of_antitone`:
  monotone and antitone expectation Poisson approximation inequalities.
- `ProbabilityTheory.multinomialMeasure_uniform_forall_lt_le`,
  `ProbabilityTheory.multinomialMeasure_uniform_real_forall_lt_le_exp`,
  `ProbabilityTheory.multinomialMeasure_uniform_real_exists_le_le`:
  uniform balls-into-bins max-load Poisson approximation bounds.
- `ProbabilityTheory.factorial_le_exp_one_mul_sqrt_mul_pow`,
  `ProbabilityTheory.factorial_le_exp_one_mul_sqrt_add_one_mul_pow`,
  `ProbabilityTheory.factorial_le_exp_one_mul_rpow_mul_exp_neg`,
  `ProbabilityTheory.div_exp_one_pow_le_factorial`,
  `ProbabilityTheory.poissonMeasure_real_singleton_ge`,
  `ProbabilityTheory.poissonMeasure_real_Ici_ge`,
  `ProbabilityTheory.poissonMeasure_real_Ici_le_div_sqrt`,
  `ProbabilityTheory.poissonMeasure_real_Ici_le_pow`: non-asymptotic Stirling and Poisson bounds.
- `ProbabilityTheory.poissonMeasure_one_real_Iic_one`,
  `ProbabilityTheory.half_lt_poissonMeasure_one_real_Iic_one`,
  `ProbabilityTheory.poissonMeasure_one_real_Ici_one`,
  `ProbabilityTheory.half_lt_poissonMeasure_one_real_Ici_one`,
  `ProbabilityTheory.multinomialMeasure_two_uniform_fin_two_both_pos_witness`,
  `ProbabilityTheory.multinomialMeasure_one_uniform_fin_two_sum_le_witness`:
  concrete `Po(1)` median and `Fin 2` non-vacuity and sharpness witnesses.
- `PaperLib.ProbabilityTheory.poissonMeasure_real_even`,
  `PaperLib.ProbabilityTheory.poissonMeasure_real_odd`,
  `PaperLib.ProbabilityTheory.poissonMeasure_even`,
  `PaperLib.ProbabilityTheory.poissonMeasure_odd`,
  `PaperLib.ProbabilityTheory.HasLaw.measureReal_even_poissonMeasure`,
  `PaperLib.ProbabilityTheory.HasLaw.measureReal_odd_poissonMeasure`,
  `PaperLib.ProbabilityTheory.half_lt_poissonMeasure_real_even`,
  `PaperLib.ProbabilityTheory.poissonMeasure_real_even_le_one`,
  `PaperLib.ProbabilityTheory.poissonMeasure_real_odd_nonneg`,
  `PaperLib.ProbabilityTheory.poissonMeasure_real_odd_lt_half`,
  `PaperLib.ProbabilityTheory.poissonMeasure_zero_real_even`,
  `PaperLib.ProbabilityTheory.poissonMeasure_zero_real_odd`,
  `PaperLib.ProbabilityTheory.tendsto_poissonMeasure_real_even_atTop`,
  `PaperLib.ProbabilityTheory.tendsto_poissonMeasure_real_odd_atTop`: Poisson parity identities,
  bounds, and large-rate limits.
- `PaperLib.ProbabilityTheory.stdSimplexOfMeasure`,
  `PaperLib.ProbabilityTheory.measurable_poissonizedHistogram`,
  `PaperLib.ProbabilityTheory.aemeasurable_poissonizedHistogram`,
  `PaperLib.ProbabilityTheory.hasLaw_poissonizedHistogram_sum_multinomialMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_poissonizedHistogram_pi_poissonMeasure`,
  `PaperLib.ProbabilityTheory.iIndepFun_poissonizedHistogram`,
  `PaperLib.ProbabilityTheory.hasLaw_poissonizedHistogram_coord`,
  `PaperLib.ProbabilityTheory.measureReal_poissonizedHistogram_coord_eq`,
  `PaperLib.ProbabilityTheory.hasLaw_poissonizedHistogram_prod_infinitePi`,
  `PaperLib.ProbabilityTheory.iIndepFun_poissonizedHistogram_prod_infinitePi`,
  `PaperLib.ProbabilityTheory.hasLaw_poissonizedHistogram_coord_prod_infinitePi`:
  Poissonization of multinomial sampling and canonical product-space realization.
- `PaperLib.ProbabilityTheory.measureReal_even_poissonizedHistogram_coord`,
  `PaperLib.ProbabilityTheory.measureReal_odd_poissonizedHistogram_coord`,
  `PaperLib.ProbabilityTheory.iIndepSet_even_poissonizedHistogram`,
  `PaperLib.ProbabilityTheory.measureReal_forall_even_poissonizedHistogram`:
  marginal and joint parity probabilities for Poissonized multinomial histogram counts.

## References

- Michael Mitzenmacher and Eli Upfal, *Probability and Computing: Randomized Algorithms and
  Probabilistic Analysis*, Cambridge University Press, 2005 (2nd ed. 2017),
  DOI `10.1017/cbo9780511813603`, Section 5.4, Theorem 5.6 and Corollary 5.11.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

/-! ### 1. Poisson median bounds -/

section PoissonMedian

private lemma one_half_lt_of_measureReal_gt_half {μ : Measure ℕ} {s : Set ℕ}
    (hfin : μ s ≠ ⊤) (h : (1 / 2 : ℝ) < μ.real s) : (1 / 2 : ℝ≥0∞) < μ s := by
  rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def]
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by simp
  rw [hhalf]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) h)).mpr h

/-- For every `m : ℕ`, the Poisson distribution of rate `m` assigns strictly more than `1 / 2`
mass to `{k : ℕ | k ≤ m}`. -/
theorem poissonMeasure_real_Iic_gt_half (m : ℕ) : (1 / 2 : ℝ) < Po(m).real (Set.Iic m) := by
  rw [TauCeti.Probability.poissonMeasure_real_Iic]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hlt : (m : ℝ) < TauCeti.inverseRegularizedGamma ((m : ℝ) + 1) (1 / 2) := by
    have hcr := sub_one_third_lt_inverseRegularizedGamma_one_half hm1
    linarith
  have hgam : TauCeti.regularizedGamma ((m : ℝ) + 1) (m : ℝ) < 1 / 2 :=
    (TauCeti.lt_inverseRegularizedGamma_iff hm1 hhalf).mp hlt
  have hcoe : ((m : ℝ≥0) : ℝ) = (m : ℝ) := by simp
  rw [hcoe]
  linarith

/-- Extended-nonnegative version of `ProbabilityTheory.poissonMeasure_real_Iic_gt_half`: for
every `m : ℕ`, `(1 / 2 : ℝ≥0∞) < Po(m) (Set.Iic m)`. -/
theorem poissonMeasure_Iic_gt_half (m : ℕ) : (1 / 2 : ℝ≥0∞) < Po(m) (Set.Iic m) :=
  one_half_lt_of_measureReal_gt_half (measure_ne_top _ _) (poissonMeasure_real_Iic_gt_half m)

/-- Extended-nonnegative upper-tail Poisson median inequality, lifting
`ProbabilityTheory.poissonMeasure_real_Ici_gt_half` to `ℝ≥0∞`: for every `m : ℕ`,
`(1 / 2 : ℝ≥0∞) < Po(m) (Set.Ici m)`. -/
theorem poissonMeasure_Ici_gt_half (m : ℕ) : (1 / 2 : ℝ≥0∞) < Po(m) (Set.Ici m) :=
  one_half_lt_of_measureReal_gt_half (measure_ne_top _ _) (poissonMeasure_real_Ici_gt_half m)

end PoissonMedian

/-! ### 2. Monotone and antitone Poisson approximation (Mitzenmacher–Upfal Corollary 5.11) -/

section MonotonePoissonApprox

private lemma measurableSet_of_fintype_nat {ι : Type*} [Finite ι] (E : Set (ι → ℕ)) :
    MeasurableSet E :=
  (Set.to_countable E).measurableSet

/-- Sample-size monotonicity for upward-closed events under multinomial distributions
(`.real` form). -/
theorem multinomialMeasure_real_le_of_le_of_monotone {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) {E : Set (ι → ℕ)}
    (hE : ∀ ⦃x y : ι → ℕ⦄, x ≤ y → x ∈ E → y ∈ E) {m k : ℕ} (hmk : m ≤ k) :
    (multinomialMeasure m p).real E ≤ (multinomialMeasure k p).real E := by
  have hEm : MeasurableSet E := measurableSet_of_fintype_nat E
  have hmono : Monotone (E.indicator (1 : (ι → ℕ) → ℝ)) := by
    intro x y hxy
    by_cases hx : x ∈ E
    · simp [hx, hE hxy hx]
    · by_cases hy : y ∈ E
      · simp [hx, hy]
      · simp [hx, hy]
  simpa only [integral_indicator_one hEm] using
    integral_multinomialMeasure_mono_size p hmk hmono

/-- Sample-size monotonicity for upward-closed events under multinomial distributions
(`ℝ≥0∞` form). -/
theorem multinomialMeasure_le_of_le_of_monotone {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) {E : Set (ι → ℕ)}
    (hE : ∀ ⦃x y : ι → ℕ⦄, x ≤ y → x ∈ E → y ∈ E) {m k : ℕ} (hmk : m ≤ k) :
    multinomialMeasure m p E ≤ multinomialMeasure k p E := by
  let _ := isProbabilityMeasure_multinomialMeasure m p
  let _ := isProbabilityMeasure_multinomialMeasure k p
  rw [← ENNReal.ofReal_toReal (measure_ne_top (multinomialMeasure m p) E),
    ← ENNReal.ofReal_toReal (measure_ne_top (multinomialMeasure k p) E)]
  simp only [← measureReal_def]
  exact ENNReal.ofReal_le_ofReal (multinomialMeasure_real_le_of_le_of_monotone p hE hmk)

/-- Sample-size antitonicity for downward-closed events under multinomial distributions
(`.real` form). -/
theorem multinomialMeasure_real_le_of_le_of_antitone {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) {E : Set (ι → ℕ)}
    (hE : ∀ ⦃x y : ι → ℕ⦄, x ≤ y → y ∈ E → x ∈ E) {m k : ℕ} (hkm : k ≤ m) :
    (multinomialMeasure m p).real E ≤ (multinomialMeasure k p).real E := by
  have hEm : MeasurableSet E := measurableSet_of_fintype_nat E
  have hmono : Monotone (fun x : ι → ℕ ↦ -(E.indicator (1 : (ι → ℕ) → ℝ) x)) := by
    intro x y hxy
    by_cases hy : y ∈ E
    · simp [hy, hE hxy hy]
    · by_cases hx : x ∈ E
      · simp [hx, hy]
      · simp [hx, hy]
  have hint := integral_multinomialMeasure_mono_size p hkm hmono
  simp only [integral_neg, integral_indicator_one hEm] at hint
  linarith

/-- Sample-size antitonicity for downward-closed events under multinomial distributions
(`ℝ≥0∞` form). -/
theorem multinomialMeasure_le_of_le_of_antitone {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) {E : Set (ι → ℕ)}
    (hE : ∀ ⦃x y : ι → ℕ⦄, x ≤ y → y ∈ E → x ∈ E) {m k : ℕ} (hkm : k ≤ m) :
    multinomialMeasure m p E ≤ multinomialMeasure k p E := by
  let _ := isProbabilityMeasure_multinomialMeasure m p
  let _ := isProbabilityMeasure_multinomialMeasure k p
  rw [← ENNReal.ofReal_toReal (measure_ne_top (multinomialMeasure m p) E),
    ← ENNReal.ofReal_toReal (measure_ne_top (multinomialMeasure k p) E)]
  simp only [← measureReal_def]
  exact ENNReal.ofReal_le_ofReal (multinomialMeasure_real_le_of_le_of_antitone p hE hkm)

private lemma mul_multinomialMeasure_le_pi_poissonMeasure_of_forall {ι : Type*} [Fintype ι]
    (m : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) (E : Set (ι → ℕ)) {S : Set ℕ}
    (hSm : MeasurableSet S)
    (hS : ∀ k ∈ S, multinomialMeasure m p E ≤ multinomialMeasure k p E) :
    Po(m) S * multinomialMeasure m p E ≤
      (Measure.pi fun i : ι ↦ Po((m : ℝ≥0) * p.weights i)) E := by
  have hEm : MeasurableSet E := measurableSet_of_fintype_nat E
  have hpi : (Measure.pi fun i : ι ↦ Po((m : ℝ≥0) * p.weights i)) E =
      ∑' k : ℕ, Po(m) {k} * multinomialMeasure k p E := by
    rw [← bind_poissonMeasure_multinomialMeasure (m : ℝ≥0) p,
      Measure.bind_apply hEm (.of_discrete), lintegral_countable']
    refine tsum_congr fun k ↦ ?_
    rw [mul_comm]
  have hS_sum : Po(m) S = ∑' k : ℕ, S.indicator (fun j ↦ Po(m) {j}) k := by
    rw [← lintegral_indicator_one hSm, lintegral_countable']
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k ∈ S <;> simp [hk]
  rw [hpi, hS_sum, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun k ↦ ?_
  by_cases hk : k ∈ S
  · rw [Set.indicator_of_mem hk]
    exact mul_le_mul' le_rfl (hS k hk)
  · simp [hk]

private lemma two_mul_ge_of_half_lt_mul {a b c : ℝ≥0∞}
    (hb : (1 / 2 : ℝ≥0∞) < b) (hbc : b * a ≤ c) : a ≤ 2 * c := by
  have hhalf : (1 / 2 : ℝ≥0∞) * a ≤ c :=
    calc (1 / 2 : ℝ≥0∞) * a ≤ b * a := by gcongr
      _ ≤ c := hbc
  calc a = ((2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) * a := by
        rw [show (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 by
          rw [one_div]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ = 2 * ((1 / 2 : ℝ≥0∞) * a) := mul_assoc _ _ _
    _ ≤ 2 * c := by gcongr

private lemma measureReal_le_two_mul_of_le {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure ν]
    {E : Set α} (h : μ E ≤ 2 * ν E) : μ.real E ≤ 2 * ν.real E := by
  have hfin : 2 * ν E ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ E)
  have hreal := ENNReal.toReal_mono hfin h
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofNat] using hreal

/-- **General-simplex monotone Poisson approximation (Mitzenmacher–Upfal Corollary 5.11)**:
if `E : Set (ι → ℕ)` is upward-closed under the coordinatewise order, then
`multinomialMeasure m p E ≤ 2 * (Measure.pi fun i ↦ Po(m * p.weights i)) E`. -/
theorem multinomialMeasure_le_two_mul_pi_poissonMeasure_mul_weights_of_monotone
    {ι : Type*} [Fintype ι] (m : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) {E : Set (ι → ℕ)}
    (hE : ∀ ⦃x y : ι → ℕ⦄, x ≤ y → x ∈ E → y ∈ E) :
    multinomialMeasure m p E ≤ 2 * (Measure.pi fun i : ι ↦ Po((m : ℝ≥0) * p.weights i)) E :=
  two_mul_ge_of_half_lt_mul (poissonMeasure_Ici_gt_half m)
    (mul_multinomialMeasure_le_pi_poissonMeasure_of_forall m p E measurableSet_Ici fun _ hk ↦
      multinomialMeasure_le_of_le_of_monotone p hE hk)

/-- Real-valued form of
`ProbabilityTheory.multinomialMeasure_le_two_mul_pi_poissonMeasure_mul_weights_of_monotone`. -/
theorem multinomialMeasure_real_le_two_mul_pi_poissonMeasure_mul_weights_of_monotone
    {ι : Type*} [Fintype ι] (m : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) {E : Set (ι → ℕ)}
    (hE : ∀ ⦃x y : ι → ℕ⦄, x ≤ y → x ∈ E → y ∈ E) :
    (multinomialMeasure m p).real E ≤
      2 * (Measure.pi fun i : ι ↦ Po((m : ℝ≥0) * p.weights i)).real E := by
  let _ := isProbabilityMeasure_multinomialMeasure m p
  exact measureReal_le_two_mul_of_le
    (multinomialMeasure_le_two_mul_pi_poissonMeasure_mul_weights_of_monotone m p hE)

/-- **General-simplex antitone Poisson approximation (Mitzenmacher–Upfal Corollary 5.11)**:
if `E : Set (ι → ℕ)` is downward-closed under the coordinatewise order, then
`multinomialMeasure m p E ≤ 2 * (Measure.pi fun i ↦ Po(m * p.weights i)) E`. -/
theorem multinomialMeasure_le_two_mul_pi_poissonMeasure_mul_weights_of_antitone
    {ι : Type*} [Fintype ι] (m : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) {E : Set (ι → ℕ)}
    (hE : ∀ ⦃x y : ι → ℕ⦄, x ≤ y → y ∈ E → x ∈ E) :
    multinomialMeasure m p E ≤ 2 * (Measure.pi fun i : ι ↦ Po((m : ℝ≥0) * p.weights i)) E :=
  two_mul_ge_of_half_lt_mul (poissonMeasure_Iic_gt_half m)
    (mul_multinomialMeasure_le_pi_poissonMeasure_of_forall m p E measurableSet_Iic fun _ hk ↦
      multinomialMeasure_le_of_le_of_antitone p hE hk)

/-- Real-valued form of
`ProbabilityTheory.multinomialMeasure_le_two_mul_pi_poissonMeasure_mul_weights_of_antitone`. -/
theorem multinomialMeasure_real_le_two_mul_pi_poissonMeasure_mul_weights_of_antitone
    {ι : Type*} [Fintype ι] (m : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) {E : Set (ι → ℕ)}
    (hE : ∀ ⦃x y : ι → ℕ⦄, x ≤ y → y ∈ E → x ∈ E) :
    (multinomialMeasure m p).real E ≤
      2 * (Measure.pi fun i : ι ↦ Po((m : ℝ≥0) * p.weights i)).real E := by
  let _ := isProbabilityMeasure_multinomialMeasure m p
  exact measureReal_le_two_mul_of_le
    (multinomialMeasure_le_two_mul_pi_poissonMeasure_mul_weights_of_antitone m p hE)

private lemma pi_poissonMeasure_uniform_eq {ι : Type*} [Fintype ι] [Nonempty ι] (m : ℕ) :
    (Measure.pi fun i : ι ↦ Po((m : ℝ≥0) * (uniformStdSimplex ι).weights i)) =
      Measure.pi fun _ : ι ↦ Po((m : ℝ≥0) / Fintype.card ι) := by
  refine congrArg Measure.pi (funext fun i ↦ ?_)
  rw [uniformStdSimplex_weights, div_eq_mul_inv]

/-- **Uniform-simplex monotone Poisson approximation (Mitzenmacher–Upfal Corollary 5.11)**:
if `E : Set (ι → ℕ)` is upward-closed under the coordinatewise order, then
`multinomialMeasure m (uniformStdSimplex ι) E ≤ 2 * (Measure.pi fun _ ↦ Po(m / card ι)) E`. -/
theorem multinomialMeasure_le_two_mul_pi_poissonMeasure_of_monotone
    {ι : Type*} [Fintype ι] [Nonempty ι] (m : ℕ) {E : Set (ι → ℕ)}
    (hE : ∀ ⦃x y : ι → ℕ⦄, x ≤ y → x ∈ E → y ∈ E) :
    multinomialMeasure m (uniformStdSimplex ι) E ≤
      2 * (Measure.pi fun _ : ι ↦ Po((m : ℝ≥0) / Fintype.card ι)) E := by
  rw [← pi_poissonMeasure_uniform_eq]
  exact multinomialMeasure_le_two_mul_pi_poissonMeasure_mul_weights_of_monotone
    m (uniformStdSimplex ι) hE

/-- Real-valued form of
`ProbabilityTheory.multinomialMeasure_le_two_mul_pi_poissonMeasure_of_monotone`. -/
theorem multinomialMeasure_real_le_two_mul_pi_poissonMeasure_of_monotone
    {ι : Type*} [Fintype ι] [Nonempty ι] (m : ℕ) {E : Set (ι → ℕ)}
    (hE : ∀ ⦃x y : ι → ℕ⦄, x ≤ y → x ∈ E → y ∈ E) :
    (multinomialMeasure m (uniformStdSimplex ι)).real E ≤
      2 * (Measure.pi fun _ : ι ↦ Po((m : ℝ≥0) / Fintype.card ι)).real E := by
  rw [← pi_poissonMeasure_uniform_eq]
  exact multinomialMeasure_real_le_two_mul_pi_poissonMeasure_mul_weights_of_monotone
    m (uniformStdSimplex ι) hE

/-- **Uniform-simplex antitone Poisson approximation (Mitzenmacher–Upfal Corollary 5.11)**:
if `E : Set (ι → ℕ)` is downward-closed under the coordinatewise order, then
`multinomialMeasure m (uniformStdSimplex ι) E ≤ 2 * (Measure.pi fun _ ↦ Po(m / card ι)) E`. -/
theorem multinomialMeasure_le_two_mul_pi_poissonMeasure_of_antitone
    {ι : Type*} [Fintype ι] [Nonempty ι] (m : ℕ) {E : Set (ι → ℕ)}
    (hE : ∀ ⦃x y : ι → ℕ⦄, x ≤ y → y ∈ E → x ∈ E) :
    multinomialMeasure m (uniformStdSimplex ι) E ≤
      2 * (Measure.pi fun _ : ι ↦ Po((m : ℝ≥0) / Fintype.card ι)) E := by
  rw [← pi_poissonMeasure_uniform_eq]
  exact multinomialMeasure_le_two_mul_pi_poissonMeasure_mul_weights_of_antitone
    m (uniformStdSimplex ι) hE

/-- Real-valued form of
`ProbabilityTheory.multinomialMeasure_le_two_mul_pi_poissonMeasure_of_antitone`. -/
theorem multinomialMeasure_real_le_two_mul_pi_poissonMeasure_of_antitone
    {ι : Type*} [Fintype ι] [Nonempty ι] (m : ℕ) {E : Set (ι → ℕ)}
    (hE : ∀ ⦃x y : ι → ℕ⦄, x ≤ y → y ∈ E → x ∈ E) :
    (multinomialMeasure m (uniformStdSimplex ι)).real E ≤
      2 * (Measure.pi fun _ : ι ↦ Po((m : ℝ≥0) / Fintype.card ι)).real E := by
  rw [← pi_poissonMeasure_uniform_eq]
  exact multinomialMeasure_real_le_two_mul_pi_poissonMeasure_mul_weights_of_antitone
    m (uniformStdSimplex ι) hE

/-- Random-variable (`HasLaw`) `ℝ≥0∞` form of uniform-simplex monotone Poisson approximation. -/
theorem HasLaw.measure_le_two_mul_pi_poissonMeasure_of_monotone
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {X : Ω → ι → ℕ} {m : ℕ} (hX : HasLaw X (multinomialMeasure m (uniformStdSimplex ι)) P)
    {E : Set (ι → ℕ)} (hE : ∀ ⦃x y : ι → ℕ⦄, x ≤ y → x ∈ E → y ∈ E) :
    P {ω | X ω ∈ E} ≤
      2 * (Measure.pi fun _ : ι ↦ Po((m : ℝ≥0) / Fintype.card ι)) E := by
  rw [hX.measure_eq (p := fun x ↦ x ∈ E) (measurableSet_of_fintype_nat E)]
  exact multinomialMeasure_le_two_mul_pi_poissonMeasure_of_monotone m hE

/-- Random-variable (`HasLaw`) `.real` form of uniform-simplex monotone Poisson approximation. -/
theorem HasLaw.measureReal_le_two_mul_pi_poissonMeasure_of_monotone
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {X : Ω → ι → ℕ} {m : ℕ} (hX : HasLaw X (multinomialMeasure m (uniformStdSimplex ι)) P)
    {E : Set (ι → ℕ)} (hE : ∀ ⦃x y : ι → ℕ⦄, x ≤ y → x ∈ E → y ∈ E) :
    P.real {ω | X ω ∈ E} ≤
      2 * (Measure.pi fun _ : ι ↦ Po((m : ℝ≥0) / Fintype.card ι)).real E := by
  rw [hX.measureReal_eq (p := fun x ↦ x ∈ E) (measurableSet_of_fintype_nat E)]
  exact multinomialMeasure_real_le_two_mul_pi_poissonMeasure_of_monotone m hE

/-- Random-variable (`HasLaw`) `ℝ≥0∞` form of uniform-simplex antitone Poisson approximation. -/
theorem HasLaw.measure_le_two_mul_pi_poissonMeasure_of_antitone
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {X : Ω → ι → ℕ} {m : ℕ} (hX : HasLaw X (multinomialMeasure m (uniformStdSimplex ι)) P)
    {E : Set (ι → ℕ)} (hE : ∀ ⦃x y : ι → ℕ⦄, x ≤ y → y ∈ E → x ∈ E) :
    P {ω | X ω ∈ E} ≤
      2 * (Measure.pi fun _ : ι ↦ Po((m : ℝ≥0) / Fintype.card ι)) E := by
  rw [hX.measure_eq (p := fun x ↦ x ∈ E) (measurableSet_of_fintype_nat E)]
  exact multinomialMeasure_le_two_mul_pi_poissonMeasure_of_antitone m hE

/-- Random-variable (`HasLaw`) `.real` form of uniform-simplex antitone Poisson approximation. -/
theorem HasLaw.measureReal_le_two_mul_pi_poissonMeasure_of_antitone
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {X : Ω → ι → ℕ} {m : ℕ} (hX : HasLaw X (multinomialMeasure m (uniformStdSimplex ι)) P)
    {E : Set (ι → ℕ)} (hE : ∀ ⦃x y : ι → ℕ⦄, x ≤ y → y ∈ E → x ∈ E) :
    P.real {ω | X ω ∈ E} ≤
      2 * (Measure.pi fun _ : ι ↦ Po((m : ℝ≥0) / Fintype.card ι)).real E := by
  rw [hX.measureReal_eq (p := fun x ↦ x ∈ E) (measurableSet_of_fintype_nat E)]
  exact multinomialMeasure_real_le_two_mul_pi_poissonMeasure_of_antitone m hE

/-! #### Expectation and max-load corollaries -/

private lemma lintegral_ofReal_le_two_mul_of_superlevel {ι : Type*} [Finite ι]
    {μ ν : Measure (ι → ℕ)} {f : (ι → ℕ) → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hlevel : ∀ t : ℝ, μ {x | t ≤ f x} ≤ 2 * ν {x | t ≤ f x}) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ 2 * ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
  have hm : AEMeasurable f μ := Measurable.of_discrete.aemeasurable
  have hmν : AEMeasurable f ν := Measurable.of_discrete.aemeasurable
  rw [lintegral_eq_lintegral_meas_le μ (ae_of_all _ hf_nonneg) hm,
    lintegral_eq_lintegral_meas_le ν (ae_of_all _ hf_nonneg) hmν, ← lintegral_const_mul' 2 _
      (by norm_num)]
  exact setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t _ ↦ hlevel t)

private lemma integral_le_two_mul_of_lintegral {ι : Type*} [Finite ι]
    {μ ν : Measure (ι → ℕ)} {f : (ι → ℕ) → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f ν)
    (hle : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ 2 * ∫⁻ x, ENNReal.ofReal (f x) ∂ν) :
    ∫ x, f x ∂μ ≤ 2 * ∫ x, f x ∂ν := by
  have hf_int_μ : Integrable f μ := by
    have hfin : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤ :=
      hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf_int.lintegral_lt_top)
    refine ⟨StronglyMeasurable.of_discrete.aestronglyMeasurable, ?_⟩
    have hnorm : (fun x ↦ ‖f x‖ₑ) = fun x ↦ ENNReal.ofReal (f x) := by
      ext x
      exact Real.eNorm_of_nonneg (hf_nonneg x)
    simpa [HasFiniteIntegral, hnorm] using hfin
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nonneg) hf_int_μ.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nonneg) hf_int.aestronglyMeasurable]
  have hfinν : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≠ ⊤ := hf_int.lintegral_lt_top.ne
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfinν) hle
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using hreal

/-- Lebesgue-integral uniform-simplex Poisson approximation for nonnegative `Monotone`
observables `f : (ι → ℕ) → ℝ`. -/
theorem lintegral_multinomialMeasure_le_two_mul_pi_poissonMeasure_of_monotone
    {ι : Type*} [Fintype ι] [Nonempty ι] (m : ℕ) {f : (ι → ℕ) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_mono : Monotone f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂multinomialMeasure m (uniformStdSimplex ι) ≤
      2 * ∫⁻ x, ENNReal.ofReal (f x)
        ∂(Measure.pi fun _ : ι ↦ Po((m : ℝ≥0) / Fintype.card ι)) :=
  lintegral_ofReal_le_two_mul_of_superlevel hf_nonneg fun _t ↦
    multinomialMeasure_le_two_mul_pi_poissonMeasure_of_monotone m fun _ _ hxy hx ↦
      le_trans hx (hf_mono hxy)

/-- Bochner-integral uniform-simplex Poisson approximation for nonnegative integrable `Monotone`
observables `f : (ι → ℕ) → ℝ`. -/
theorem integral_multinomialMeasure_le_two_mul_pi_poissonMeasure_of_monotone
    {ι : Type*} [Fintype ι] [Nonempty ι] (m : ℕ) {f : (ι → ℕ) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_mono : Monotone f)
    (hf_int : Integrable f (Measure.pi fun _ : ι ↦ Po((m : ℝ≥0) / Fintype.card ι))) :
    ∫ x, f x ∂multinomialMeasure m (uniformStdSimplex ι) ≤
      2 * ∫ x, f x ∂(Measure.pi fun _ : ι ↦ Po((m : ℝ≥0) / Fintype.card ι)) :=
  integral_le_two_mul_of_lintegral hf_nonneg hf_int
    (lintegral_multinomialMeasure_le_two_mul_pi_poissonMeasure_of_monotone m hf_nonneg hf_mono)

/-- Lebesgue-integral uniform-simplex Poisson approximation for nonnegative `Antitone`
observables `f : (ι → ℕ) → ℝ`. -/
theorem lintegral_multinomialMeasure_le_two_mul_pi_poissonMeasure_of_antitone
    {ι : Type*} [Fintype ι] [Nonempty ι] (m : ℕ) {f : (ι → ℕ) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_anti : Antitone f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂multinomialMeasure m (uniformStdSimplex ι) ≤
      2 * ∫⁻ x, ENNReal.ofReal (f x)
        ∂(Measure.pi fun _ : ι ↦ Po((m : ℝ≥0) / Fintype.card ι)) :=
  lintegral_ofReal_le_two_mul_of_superlevel hf_nonneg fun _t ↦
    multinomialMeasure_le_two_mul_pi_poissonMeasure_of_antitone m fun _ _ hxy hy ↦
      le_trans hy (hf_anti hxy)

/-- Bochner-integral uniform-simplex Poisson approximation for nonnegative integrable `Antitone`
observables `f : (ι → ℕ) → ℝ`. -/
theorem integral_multinomialMeasure_le_two_mul_pi_poissonMeasure_of_antitone
    {ι : Type*} [Fintype ι] [Nonempty ι] (m : ℕ) {f : (ι → ℕ) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_anti : Antitone f)
    (hf_int : Integrable f (Measure.pi fun _ : ι ↦ Po((m : ℝ≥0) / Fintype.card ι))) :
    ∫ x, f x ∂multinomialMeasure m (uniformStdSimplex ι) ≤
      2 * ∫ x, f x ∂(Measure.pi fun _ : ι ↦ Po((m : ℝ≥0) / Fintype.card ι)) :=
  integral_le_two_mul_of_lintegral hf_nonneg hf_int
    (lintegral_multinomialMeasure_le_two_mul_pi_poissonMeasure_of_antitone m hf_nonneg hf_anti)

/-- Upper bound on the probability that all uniform multinomial counts are strictly below `k`, in
terms of the `|ι|`-th power of the independent Poisson lower tail. -/
theorem multinomialMeasure_uniform_forall_lt_le
    {ι : Type*} [Fintype ι] [Nonempty ι] (m k : ℕ) :
    multinomialMeasure m (uniformStdSimplex ι) {w : ι → ℕ | ∀ i, w i < k} ≤
      2 * (Po((m : ℝ≥0) / Fintype.card ι) (Set.Iio k)) ^ Fintype.card ι := by
  have hanti : ∀ ⦃x y : ι → ℕ⦄, x ≤ y → y ∈ {w : ι → ℕ | ∀ i, w i < k} →
      x ∈ {w : ι → ℕ | ∀ i, w i < k} :=
    fun _ _ hxy hy i ↦ lt_of_le_of_lt (hxy i) (hy i)
  have hpi_eq : {w : ι → ℕ | ∀ i, w i < k} = Set.univ.pi (fun _ : ι ↦ Set.Iio k) := by
    ext w; simp
  have hprod : (Measure.pi fun _ : ι ↦ Po((m : ℝ≥0) / Fintype.card ι))
      {w : ι → ℕ | ∀ i, w i < k} =
      (Po((m : ℝ≥0) / Fintype.card ι) (Set.Iio k)) ^ Fintype.card ι := by
    rw [hpi_eq, Measure.pi_pi]
    simp
  simpa only [hprod] using
    multinomialMeasure_le_two_mul_pi_poissonMeasure_of_antitone (ι := ι) m hanti

/-- Exponential upper bound on the probability that all uniform multinomial counts are strictly
below `k`: `2 * exp (-|ι| * Po(m / |ι|).real (Set.Ici k))`. -/
theorem multinomialMeasure_uniform_real_forall_lt_le_exp
    {ι : Type*} [Fintype ι] [Nonempty ι] (m k : ℕ) :
    (multinomialMeasure m (uniformStdSimplex ι)).real {w : ι → ℕ | ∀ i, w i < k} ≤
      2 * Real.exp (-(Fintype.card ι : ℝ) *
        Po((m : ℝ≥0) / Fintype.card ι).real (Set.Ici k)) := by
  let _ := isProbabilityMeasure_multinomialMeasure m (uniformStdSimplex ι)
  let r : ℝ≥0 := (m : ℝ≥0) / Fintype.card ι
  have hreal : (multinomialMeasure m (uniformStdSimplex ι)).real {w : ι → ℕ | ∀ i, w i < k} ≤
      2 * (Po(r).real (Set.Iio k)) ^ Fintype.card ι := by
    have h := ENNReal.toReal_mono (by finiteness)
      (multinomialMeasure_uniform_forall_lt_le (ι := ι) m k)
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_pow] using h
  have hcompl : (Set.Iio k : Set ℕ) = (Set.Ici k)ᶜ := by
    ext j; simp only [Set.mem_Iio, Set.mem_compl_iff, Set.mem_Ici, not_le]
  have hIio : Po(r).real (Set.Iio k) = 1 - Po(r).real (Set.Ici k) := by
    rw [hcompl, probReal_compl_eq_one_sub measurableSet_Ici]
  have hexp1 : Po(r).real (Set.Iio k) ≤ Real.exp (-Po(r).real (Set.Ici k)) := by
    rw [hIio]
    exact Real.one_sub_le_exp_neg _
  have hpow : (Po(r).real (Set.Iio k)) ^ Fintype.card ι ≤
      Real.exp (-(Fintype.card ι : ℝ) * Po(r).real (Set.Ici k)) := by
    calc (Po(r).real (Set.Iio k)) ^ Fintype.card ι
        ≤ (Real.exp (-Po(r).real (Set.Ici k))) ^ Fintype.card ι :=
          pow_le_pow_left₀ measureReal_nonneg hexp1 _
      _ = Real.exp ((Fintype.card ι : ℝ) * (-Po(r).real (Set.Ici k))) :=
          (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(Fintype.card ι : ℝ) * Po(r).real (Set.Ici k)) := by ring_nf
  exact hreal.trans (mul_le_mul_of_nonneg_left hpow zero_le_two)

/-- Union bound via monotone Poisson approximation for the maximum uniform multinomial count:
`(multinomialMeasure m (uniformStdSimplex ι)).real {w | ∃ i, k ≤ w i} ≤
  2 * |ι| * Po(m/|ι|).real [k, ∞)`. -/
theorem multinomialMeasure_uniform_real_exists_le_le
    {ι : Type*} [Fintype ι] [Nonempty ι] (m k : ℕ) :
    (multinomialMeasure m (uniformStdSimplex ι)).real {w : ι → ℕ | ∃ i, k ≤ w i} ≤
      2 * (Fintype.card ι : ℝ) * Po((m : ℝ≥0) / Fintype.card ι).real (Set.Ici k) := by
  have hmono : ∀ ⦃x y : ι → ℕ⦄, x ≤ y → x ∈ {w : ι → ℕ | ∃ i, k ≤ w i} →
      y ∈ {w : ι → ℕ | ∃ i, k ≤ w i} := by
    rintro x y hxy ⟨i, hi⟩
    exact ⟨i, hi.trans (hxy i)⟩
  have happrox := multinomialMeasure_real_le_two_mul_pi_poissonMeasure_of_monotone (ι := ι) m hmono
  let μ := Measure.pi fun _ : ι ↦ Po((m : ℝ≥0) / Fintype.card ι)
  have hunion : {w : ι → ℕ | ∃ i, k ≤ w i} = ⋃ i : ι, {w : ι → ℕ | k ≤ w i} := by
    ext w; simp
  have heval : ∀ i : ι, μ.real {w : ι → ℕ | k ≤ w i} =
      Po((m : ℝ≥0) / Fintype.card ι).real (Set.Ici k) := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : ι ↦ Po((m : ℝ≥0) / Fintype.card ι)) i
    have hpre : Function.eval i ⁻¹' Set.Ici k = {w : ι → ℕ | k ≤ w i} := rfl
    rw [← hmp.measureReal_preimage measurableSet_Ici.nullMeasurableSet, hpre]
  have hub : μ.real {w : ι → ℕ | ∃ i, k ≤ w i} ≤
      (Fintype.card ι : ℝ) * Po((m : ℝ≥0) / Fintype.card ι).real (Set.Ici k) := by
    rw [hunion]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    simp [heval]
  calc (multinomialMeasure m (uniformStdSimplex ι)).real {w : ι → ℕ | ∃ i, k ≤ w i}
      ≤ 2 * μ.real {w : ι → ℕ | ∃ i, k ≤ w i} := happrox
    _ ≤ 2 * ((Fintype.card ι : ℝ) * Po((m : ℝ≥0) / Fintype.card ι).real (Set.Ici k)) :=
        mul_le_mul_of_nonneg_left hub zero_le_two
    _ = 2 * (Fintype.card ι : ℝ) * Po((m : ℝ≥0) / Fintype.card ι).real (Set.Ici k) := by ring

end MonotonePoissonApprox

/-! ### 3. Non-asymptotic Stirling and Poisson point-mass / tail bounds -/

section StirlingPoissonBounds

/-- Non-asymptotic Stirling upper bound for `k!`: for every `k ≥ 1`,
`(k ! : ℝ) ≤ Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k`. -/
theorem factorial_le_exp_one_mul_sqrt_mul_pow {k : ℕ} (hk : 1 ≤ k) :
    (k ! : ℝ) ≤ Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hant : Stirling.stirlingSeq (j + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le j)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at hant
  refine hant.trans_eq ?_
  rw [Real.sqrt_mul zero_le_two]
  field_simp [show (Real.sqrt 2 : ℝ) ≠ 0 by positivity]

/-- All-`k` non-asymptotic Stirling upper bound for `k!`: for every `k : ℕ`,
`(k ! : ℝ) ≤ Real.exp 1 * Real.sqrt (k + 1) * ((k : ℝ) / Real.exp 1) ^ k`. -/
theorem factorial_le_exp_one_mul_sqrt_add_one_mul_pow (k : ℕ) :
    (k ! : ℝ) ≤ Real.exp 1 * Real.sqrt (k + 1) * ((k : ℝ) / Real.exp 1) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add, Real.sqrt_one, mul_one,
      zero_div, pow_zero]
    linarith [Real.exp_one_gt_two]
  · refine (factorial_le_exp_one_mul_sqrt_mul_pow hk).trans ?_
    gcongr
    linarith

/-- Exponential-`rpow` form of the non-asymptotic Stirling upper bound for `k!`: for every
`k ≥ 1`, `(k ! : ℝ) ≤ Real.exp 1 * (k : ℝ) ^ ((k : ℝ) + 1 / 2) * Real.exp (-(k : ℝ))`. -/
theorem factorial_le_exp_one_mul_rpow_mul_exp_neg {k : ℕ} (hk : 1 ≤ k) :
    (k ! : ℝ) ≤ Real.exp 1 * (k : ℝ) ^ ((k : ℝ) + 1 / 2) * Real.exp (-(k : ℝ)) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine (factorial_le_exp_one_mul_sqrt_mul_pow hk).trans_eq ?_
  rw [Real.rpow_add hk0, Real.rpow_natCast, Real.sqrt_eq_rpow, div_pow, ← Real.exp_nat_mul,
    mul_one, Real.exp_neg, div_eq_mul_inv]
  ring

/-- Elementary Stirling lower bound for `k!`: for every `k : ℕ`,
`((k : ℝ) / Real.exp 1) ^ k ≤ (k ! : ℝ)`. -/
theorem div_exp_one_pow_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k ! : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * k) := by
      rw [Real.one_le_sqrt]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [Real.two_le_pi]
    calc ((k : ℝ) / Real.exp 1) ^ k
        = 1 * ((k : ℝ) / Real.exp 1) ^ k := (one_mul _).symm
      _ ≤ Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k :=
          mul_le_mul_of_nonneg_right hpi (by positivity)
      _ ≤ (k ! : ℝ) := Stirling.le_factorial_stirling k

/-- Non-asymptotic Poisson single-point lower bound: for every `r : ℝ≥0` and `k ≥ 1`,
`Real.exp (-r) / (Real.exp 1 * Real.sqrt k) * (r * Real.exp 1 / k) ^ k ≤ Po(r).real {k}`. -/
theorem poissonMeasure_real_singleton_ge {r : ℝ≥0} {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-(r : ℝ)) / (Real.exp 1 * Real.sqrt k) * ((r : ℝ) * Real.exp 1 / k) ^ k ≤
      Po(r).real {k} := by
  rw [poissonMeasure_real_singleton]
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hfac := factorial_le_exp_one_mul_sqrt_mul_pow hk
  have hid :
      Real.exp (-(r : ℝ)) / (Real.exp 1 * Real.sqrt k) * ((r : ℝ) * Real.exp 1 / k) ^ k =
        Real.exp (-(r : ℝ)) * (r : ℝ) ^ k /
          (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) := by
    rw [mul_div_assoc, div_pow, mul_pow, div_pow]
    field_simp
  rw [hid]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac

/-- Non-asymptotic Poisson upper-tail lower bound: for every `r : ℝ≥0` and `k ≥ 1`,
`Real.exp (-r) / (Real.exp 1 * Real.sqrt k) * (r * Real.exp 1 / k) ^ k ≤ Po(r).real (Set.Ici k)`. -/
theorem poissonMeasure_real_Ici_ge {r : ℝ≥0} {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-(r : ℝ)) / (Real.exp 1 * Real.sqrt k) * ((r : ℝ) * Real.exp 1 / k) ^ k ≤
      Po(r).real (Set.Ici k) :=
  (poissonMeasure_real_singleton_ge hk).trans
    (measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)))

/-- Non-asymptotic Stirling upper bound on the Poisson upper tail: for every `r : ℝ≥0` and
`k ≥ 1`, `Po(r).real (Set.Ici k) ≤ ((r : ℝ) * Real.exp 1 / k) ^ k / Real.sqrt (2 * π * k)`. -/
theorem poissonMeasure_real_Ici_le_div_sqrt {r : ℝ≥0} {k : ℕ} (hk : 1 ≤ k) :
    Po(r).real (Set.Ici k) ≤ ((r : ℝ) * Real.exp 1 / k) ^ k / Real.sqrt (2 * Real.pi * k) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have htail := TauCeti.Probability.poissonMeasure_real_Ici_le r k
  have hst := Stirling.le_factorial_stirling k
  have hst_pos : 0 < Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k := by positivity
  have hid :
      (r : ℝ) ^ k / (Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) =
        ((r : ℝ) * Real.exp 1 / k) ^ k / Real.sqrt (2 * Real.pi * k) := by
    simp only [div_pow, mul_pow]
    field_simp
  exact htail.trans ((div_le_div_of_nonneg_left (by positivity) hst_pos hst).trans_eq hid)

/-- Elementary Stirling upper bound on the Poisson upper tail: for every `r : ℝ≥0` and `k ≥ 1`,
`Po(r).real (Set.Ici k) ≤ ((r : ℝ) * Real.exp 1 / k) ^ k`. -/
theorem poissonMeasure_real_Ici_le_pow {r : ℝ≥0} {k : ℕ} (hk : 1 ≤ k) :
    Po(r).real (Set.Ici k) ≤ ((r : ℝ) * Real.exp 1 / k) ^ k := by
  have htail := TauCeti.Probability.poissonMeasure_real_Ici_le r k
  have hst := div_exp_one_pow_le_factorial k
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpos : (0 : ℝ) < ((k : ℝ) / Real.exp 1) ^ k := by positivity
  have hid : (r : ℝ) ^ k / ((k : ℝ) / Real.exp 1) ^ k = ((r : ℝ) * Real.exp 1 / k) ^ k := by
    simp only [div_pow, mul_pow]
    field_simp
  exact htail.trans ((div_le_div_of_nonneg_left (by positivity) hpos hst).trans_eq hid)

end StirlingPoissonBounds

/-! ### 4. Concrete `Po(1)` median and `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

/-- Exact closed form for the lower median tail of `Po(1)`:
`Po(1).real (Set.Iic 1) = 2 / Real.exp 1`. -/
theorem poissonMeasure_one_real_Iic_one : Po(1).real (Set.Iic 1) = 2 / Real.exp 1 := by
  have hsplit : (Set.Iic (1 : ℕ)) = {0} ∪ {1} := by
    ext k
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff]
    omega
  rw [hsplit, measureReal_union (Set.disjoint_singleton.mpr (by decide)) .of_discrete,
    poissonMeasure_real_singleton, poissonMeasure_real_singleton]
  simp only [NNReal.coe_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_one, Nat.factorial_one, Real.exp_neg]
  ring

/-- Concrete `Po(1)` median check: `(1 / 2 : ℝ) < 2 / Real.exp 1 = Po(1).real (Set.Iic 1)`. -/
theorem half_lt_poissonMeasure_one_real_Iic_one : (1 / 2 : ℝ) < Po(1).real (Set.Iic 1) := by
  rw [poissonMeasure_one_real_Iic_one, lt_div_iff₀ (Real.exp_pos 1)]
  linarith [Real.exp_one_lt_three]

/-- Exact closed form for the upper median tail of `Po(1)`:
`Po(1).real (Set.Ici 1) = 1 - Real.exp (-1)`. -/
theorem poissonMeasure_one_real_Ici_one : Po(1).real (Set.Ici 1) = 1 - Real.exp (-1) := by
  have hcompl : (Set.Ici (1 : ℕ)) = ({0} : Set ℕ)ᶜ := by
    ext k
    simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_singleton_iff]
    omega
  rw [hcompl, probReal_compl_eq_one_sub .of_discrete, poissonMeasure_real_singleton]
  simp

/-- Concrete `Po(1)` upper median check:
`(1 / 2 : ℝ) < 1 - Real.exp (-1) = Po(1).real (Set.Ici 1)`. -/
theorem half_lt_poissonMeasure_one_real_Ici_one : (1 / 2 : ℝ) < Po(1).real (Set.Ici 1) := by
  rw [poissonMeasure_one_real_Ici_one]
  linarith [Real.exp_neg_one_lt_half]

/-- **Concrete `[Nontrivial]` monotone witness and sharpness on `Fin 2`**: for `m = 2` balls and
the upward-closed event `E = {w : Fin 2 → ℕ | 1 ≤ w 0 ∧ 1 ≤ w 1}` (both bins nonempty),
- `(multinomialMeasure 2 (uniformStdSimplex (Fin 2))).real E = 1 / 2`,
- `(Measure.pi fun _ : Fin 2 ↦ Po((2 : ℝ≥0) / Fintype.card (Fin 2))).real E = (1 - exp (-1)) ^ 2`,
- `(Measure.pi ...).real E < (multinomialMeasure 2 ...).real E`, showing no constant `≤ 1` can
  replace the factor `2` in `multinomialMeasure_real_le_two_mul_pi_poissonMeasure_of_monotone`. -/
theorem multinomialMeasure_two_uniform_fin_two_both_pos_witness :
    let E : Set (Fin 2 → ℕ) := {w | 1 ≤ w 0 ∧ 1 ≤ w 1}
    let μ := multinomialMeasure 2 (uniformStdSimplex (Fin 2))
    let ν := Measure.pi fun _ : Fin 2 ↦ Po((2 : ℝ≥0) / Fintype.card (Fin 2))
    (∀ ⦃x y : Fin 2 → ℕ⦄, x ≤ y → x ∈ E → y ∈ E) ∧
      μ.real E = 1 / 2 ∧ ν.real E = (1 - Real.exp (-1)) ^ 2 ∧
      ν.real E < μ.real E ∧ μ.real E ≤ 2 * ν.real E := by
  intro E μ ν
  have hmono : ∀ ⦃x y : Fin 2 → ℕ⦄, x ≤ y → x ∈ E → y ∈ E :=
    fun x y hxy hx ↦ ⟨hx.1.trans (hxy 0), hx.2.trans (hxy 1)⟩
  let w11 : Fin 2 → ℕ := ![1, 1]
  have hμ_E : μ.real E = 1 / 2 := by
    have hsingle : (μ : Measure (Fin 2 → ℕ)) E = μ {w11} := by
      have hunion : {w11} ∪ (E \ {w11}) = E := by
        refine Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr ?_)
        simp [E, w11]
      have hzero : μ (E \ {w11}) = 0 := by
        let _ := isProbabilityMeasure_multinomialMeasure 2 (uniformStdSimplex (Fin 2))
        have hsupp : μ {w : Fin 2 → ℕ | ∑ i, w i = 2}ᶜ = 0 :=
          (prob_compl_eq_zero_iff (measurableSet_of_fintype_nat _)).mpr
            (multinomialMeasure_sum_eq 2 (uniformStdSimplex (Fin 2)))
        refine measure_mono_null (fun w hw ↦ ?_) hsupp
        intro hsum
        rw [Set.mem_ofPred_eq, Fin.sum_univ_two] at hsum
        have ⟨h0, h1⟩ : 1 ≤ w 0 ∧ 1 ≤ w 1 := hw.1
        have hne : w ≠ w11 := hw.2
        have hw0 : w 0 = 1 := by omega
        have hw1 : w 1 = 1 := by omega
        apply hne
        ext i
        fin_cases i <;> simp [w11, hw0, hw1]
      rw [← hunion, measure_union disjoint_sdiff_self_right (measurableSet_of_fintype_nat _),
        hzero, add_zero]
    rw [measureReal_def, hsingle, ← measureReal_def, multinomialMeasure_real_singleton]
    have hsum11 : ∑ i : Fin 2, w11 i = 2 := by simp [w11, Fin.sum_univ_two]
    rw [ite_eq_left hsum11, Fin.prod_univ_two]
    simp [w11, uniformStdSimplex_weights]
  have hν_E : ν.real E = (1 - Real.exp (-1)) ^ 2 := by
    have hpi_eq : E = Set.univ.pi (fun _ : Fin 2 ↦ Set.Ici 1) := by
      ext w
      simp only [E, Set.mem_univ_pi, Set.mem_Ici, Fin.forall_fin_two, Set.mem_ofPred_eq]
    have hrate : (2 : ℝ≥0) / Fintype.card (Fin 2) = 1 := by simp
    have hprod : ν E = (Po(1) (Set.Ici 1)) ^ 2 := by
      dsimp [ν]
      rw [hpi_eq, Measure.pi_pi, hrate]
      simp
    rw [measureReal_def, hprod, ENNReal.toReal_pow, ← measureReal_def,
      poissonMeasure_one_real_Ici_one]
  have hlt : ν.real E < μ.real E := by
    rw [hμ_E, hν_E]
    have hexp_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      simpa using Real.exp_one_lt_three
    have hsub_nonneg : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (by
      rw [Real.exp_neg]
      exact inv_le_one_of_one_le₀ (by linarith [Real.exp_one_gt_two]))
    have hsub_lt : 1 - Real.exp (-1) < 2 / 3 := by linarith
    have hsq : (1 - Real.exp (-1)) ^ 2 < (2 / 3 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hsub_lt hsub_nonneg (by norm_num)
    linarith
  exact ⟨hmono, hμ_E, hν_E, hlt,
    multinomialMeasure_real_le_two_mul_pi_poissonMeasure_of_monotone 2 hmono⟩

/-- **Concrete `[Nontrivial]` antitone witness and sharpness on `Fin 2`**: for `m = 1` ball and
the downward-closed event `E' = {w : Fin 2 → ℕ | w 0 + w 1 ≤ 1}`,
- `(multinomialMeasure 1 (uniformStdSimplex (Fin 2))).real E' = 1`,
- `(Measure.pi fun _ : Fin 2 ↦ Po((1 : ℝ≥0) / Fintype.card (Fin 2))).real E' = 2 / Real.exp 1`,
- `(Measure.pi ...).real E' < (multinomialMeasure 1 ...).real E'`, showing no constant `≤ 1` can
  replace the factor `2` in `multinomialMeasure_real_le_two_mul_pi_poissonMeasure_of_antitone`. -/
theorem multinomialMeasure_one_uniform_fin_two_sum_le_witness :
    let E' : Set (Fin 2 → ℕ) := {w | w 0 + w 1 ≤ 1}
    let μ := multinomialMeasure 1 (uniformStdSimplex (Fin 2))
    let ν := Measure.pi fun _ : Fin 2 ↦ Po((1 : ℝ≥0) / Fintype.card (Fin 2))
    (∀ ⦃x y : Fin 2 → ℕ⦄, x ≤ y → y ∈ E' → x ∈ E') ∧
      μ.real E' = 1 ∧ ν.real E' = 2 / Real.exp 1 ∧
      ν.real E' < μ.real E' ∧ μ.real E' ≤ 2 * ν.real E' := by
  intro E' μ ν
  have hanti : ∀ ⦃x y : Fin 2 → ℕ⦄, x ≤ y → y ∈ E' → x ∈ E' :=
    fun x y hxy hy ↦ (add_le_add (hxy 0) (hxy 1)).trans hy
  have hμ_E : μ.real E' = 1 := by
    let _ := isProbabilityMeasure_multinomialMeasure 1 (uniformStdSimplex (Fin 2))
    have hsub : {w : Fin 2 → ℕ | ∑ i, w i = 1} ⊆ E' := fun w hw ↦ by
      rw [Set.mem_ofPred_eq, Fin.sum_univ_two] at hw
      exact le_of_eq hw
    have h1 : (μ : Measure (Fin 2 → ℕ)) E' = 1 :=
      le_antisymm prob_le_one
        ((multinomialMeasure_sum_eq 1 (uniformStdSimplex (Fin 2))).symm.trans_le
          (measure_mono hsub))
    simp [measureReal_def, h1]
  have hν_E : ν.real E' = 2 / Real.exp 1 := by
    have hmap := TauCeti.Probability.map_sum_pi_poissonMeasure
      (fun _ : Fin 2 ↦ (1 : ℝ≥0) / Fintype.card (Fin 2))
    have hrate : (∑ _ : Fin 2, (1 : ℝ≥0) / Fintype.card (Fin 2)) = 1 := by
      simp [Finset.sum_const]
    have hpre : (fun w : Fin 2 → ℕ ↦ ∑ i, w i) ⁻¹' Set.Iic 1 = E' := by
      ext w
      simp [E', Fin.sum_univ_two]
    have hmeas : ν E' = Po(1) (Set.Iic 1) := by
      calc ν E' = (ν.map fun w : Fin 2 → ℕ ↦ ∑ i, w i) (Set.Iic 1) := by
            rw [Measure.map_apply (.of_discrete) measurableSet_Iic, hpre]
        _ = Po(1) (Set.Iic 1) := by
            dsimp [ν]
            rw [hmap, hrate]
    rw [measureReal_def, hmeas, ← measureReal_def, poissonMeasure_one_real_Iic_one]
  have hlt : ν.real E' < μ.real E' := by
    rw [hμ_E, hν_E, div_lt_one (Real.exp_pos 1)]
    exact Real.exp_one_gt_two
  have hbound : μ.real E' ≤ 2 * ν.real E' := by
    have h := multinomialMeasure_real_le_two_mul_pi_poissonMeasure_of_antitone 1 hanti
    simpa only [Nat.cast_one] using h
  exact ⟨hanti, hμ_E, hν_E, hlt, hbound⟩

end Witnesses

end ProbabilityTheory

end

end

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Nat

namespace PaperLib.ProbabilityTheory

/-! ### 5. Poisson parity identities -/

section PoissonParity

private lemma measureReal_poissonMeasure_eq_tsum (r : ℝ≥0) (S : Set ℕ) :
    Po(r).real S = ∑' k : ℕ, S.indicator (fun j ↦ Po(r).real {j}) k := by
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  have hENN : Po(r) S = ∑' k : ℕ, S.indicator (fun j ↦ Po(r) {j}) k := by
    rw [← lintegral_indicator_one hS, lintegral_countable']
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k ∈ S <;> simp [hk]
  rw [measureReal_def, hENN, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun k ↦ ?_
    by_cases hk : k ∈ S <;> simp [hk, measureReal_def]
  · intro k
    by_cases hk : k ∈ S
    · simpa only [Set.indicator_of_mem hk] using measure_ne_top (Po(r)) {k}
    · simp [hk]

private lemma hasSum_poissonMeasure_real_singleton (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ Po(r).real {k}) 1 := by
  simpa only [← poissonMeasure_real_singleton r] using hasSum_one_poissonMeasure r

private lemma hasSum_neg_one_pow_mul_poissonMeasure_real_singleton (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * Po(r).real {k}) (Real.exp (-2 * (r : ℝ))) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp (-(r : ℝ))
  rw [← Real.exp_eq_exp_ℝ] at hexp
  have hmul := hexp.mul_left (Real.exp (-(r : ℝ)))
  have hrhs : Real.exp (-(r : ℝ)) * Real.exp (-(r : ℝ)) = Real.exp (-2 * (r : ℝ)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hrhs] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [poissonMeasure_real_singleton]
  rw [show (-(r : ℝ)) ^ k = (-1 : ℝ) ^ k * (r : ℝ) ^ k by rw [← mul_pow]; ring_nf]
  ring

/-- Exact closed form for the even-parity probability of `Po(r)`:
`Po(r).real {k : ℕ | Even k} = (1 + Real.exp (-2 * r)) / 2`. -/
theorem poissonMeasure_real_even (r : ℝ≥0) :
    Po(r).real {k : ℕ | Even k} = (1 + Real.exp (-2 * (r : ℝ))) / 2 := by
  have h1 := hasSum_poissonMeasure_real_singleton r
  have h2 := hasSum_neg_one_pow_mul_poissonMeasure_real_singleton r
  have hadd := (h1.add h2).div_const 2
  have hcongr : HasSum (fun k : ℕ ↦ Set.indicator {k : ℕ | Even k} (fun j ↦ Po(r).real {j}) k)
      ((1 + Real.exp (-2 * (r : ℝ))) / 2) := by
    refine hadd.congr_fun fun k ↦ ?_
    rcases Nat.even_or_odd k with hk | hk
    · simp only [Set.mem_ofPred_eq, hk, Set.indicator_of_mem, hk.neg_one_pow]
      ring
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hk
      simp [hne, hk.neg_one_pow]
  rw [measureReal_poissonMeasure_eq_tsum, hcongr.tsum_eq]

/-- Exact closed form for the odd-parity probability of `Po(r)`:
`Po(r).real {k : ℕ | Odd k} = (1 - Real.exp (-2 * r)) / 2`. -/
theorem poissonMeasure_real_odd (r : ℝ≥0) :
    Po(r).real {k : ℕ | Odd k} = (1 - Real.exp (-2 * (r : ℝ))) / 2 := by
  have h1 := hasSum_poissonMeasure_real_singleton r
  have h2 := hasSum_neg_one_pow_mul_poissonMeasure_real_singleton r
  have hsub := (h1.sub h2).div_const 2
  have hcongr : HasSum (fun k : ℕ ↦ Set.indicator {k : ℕ | Odd k} (fun j ↦ Po(r).real {j}) k)
      ((1 - Real.exp (-2 * (r : ℝ))) / 2) := by
    refine hsub.congr_fun fun k ↦ ?_
    rcases Nat.even_or_odd k with hk | hk
    · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
      simp [hno, hk.neg_one_pow]
    · simp only [Set.mem_ofPred_eq, hk, Set.indicator_of_mem, hk.neg_one_pow]
      ring
  rw [measureReal_poissonMeasure_eq_tsum, hcongr.tsum_eq]

/-- Extended-nonnegative form of `PaperLib.ProbabilityTheory.poissonMeasure_real_even`. -/
theorem poissonMeasure_even (r : ℝ≥0) :
    Po(r) {k : ℕ | Even k} = ENNReal.ofReal ((1 + Real.exp (-2 * (r : ℝ))) / 2) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, poissonMeasure_real_even]

/-- Extended-nonnegative form of `PaperLib.ProbabilityTheory.poissonMeasure_real_odd`. -/
theorem poissonMeasure_odd (r : ℝ≥0) :
    Po(r) {k : ℕ | Odd k} = ENNReal.ofReal ((1 - Real.exp (-2 * (r : ℝ))) / 2) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, poissonMeasure_real_odd]

/-- Random-variable (`HasLaw`) even-parity identity for a `Po(r)` random variable `X`. -/
theorem HasLaw.measureReal_even_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0} (hX : HasLaw X (Po(r)) P) :
    P.real {ω | Even (X ω)} = (1 + Real.exp (-2 * (r : ℝ))) / 2 := by
  rw [hX.measureReal_eq .of_discrete, poissonMeasure_real_even]

/-- Random-variable (`HasLaw`) odd-parity identity for a `Po(r)` random variable `X`. -/
theorem HasLaw.measureReal_odd_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0} (hX : HasLaw X (Po(r)) P) :
    P.real {ω | Odd (X ω)} = (1 - Real.exp (-2 * (r : ℝ))) / 2 := by
  rw [hX.measureReal_eq .of_discrete, poissonMeasure_real_odd]

/-- For every `r : ℝ≥0`, the even-parity probability of `Po(r)` strictly exceeds `1 / 2`. -/
theorem half_lt_poissonMeasure_real_even (r : ℝ≥0) :
    (1 / 2 : ℝ) < Po(r).real {k : ℕ | Even k} := by
  rw [poissonMeasure_real_even]
  have hexp : 0 < Real.exp (-2 * (r : ℝ)) := Real.exp_pos _
  linarith

/-- For every `r : ℝ≥0`, the even-parity probability of `Po(r)` is at most `1`. -/
theorem poissonMeasure_real_even_le_one (r : ℝ≥0) :
    Po(r).real {k : ℕ | Even k} ≤ 1 := by
  rw [poissonMeasure_real_even]
  have hexp : Real.exp (-2 * (r : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [r.coe_nonneg])
  linarith

/-- For every `r : ℝ≥0`, the odd-parity probability of `Po(r)` is nonnegative. -/
theorem poissonMeasure_real_odd_nonneg (r : ℝ≥0) :
    0 ≤ Po(r).real {k : ℕ | Odd k} :=
  measureReal_nonneg

/-- For every `r : ℝ≥0`, the odd-parity probability of `Po(r)` is strictly less than `1 / 2`. -/
theorem poissonMeasure_real_odd_lt_half (r : ℝ≥0) :
    Po(r).real {k : ℕ | Odd k} < 1 / 2 := by
  rw [poissonMeasure_real_odd]
  have hexp : 0 < Real.exp (-2 * (r : ℝ)) := Real.exp_pos _
  linarith

/-- At rate `0`, `Po(0)` puts probability `1` on even integers. -/
theorem poissonMeasure_zero_real_even : Po(0).real {k : ℕ | Even k} = 1 := by
  simp only [poissonMeasure_real_even, NNReal.coe_zero, mul_zero, Real.exp_zero]
  norm_num

/-- At rate `0`, `Po(0)` puts probability `0` on odd integers. -/
theorem poissonMeasure_zero_real_odd : Po(0).real {k : ℕ | Odd k} = 0 := by
  simp only [poissonMeasure_real_odd, NNReal.coe_zero, mul_zero, Real.exp_zero]
  norm_num

private lemma tendsto_exp_neg_two_mul_atTop :
    Filter.Tendsto (fun r : ℝ≥0 ↦ Real.exp (-2 * (r : ℝ))) Filter.atTop (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have hcoe : Filter.Tendsto (fun r : ℝ≥0 ↦ (r : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨⟨max b 0, le_max_right _ _⟩, fun _ hr ↦ le_trans (le_max_left _ _) hr⟩
  exact Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) hcoe

/-- As the rate `r → ∞`, the even-parity probability of `Po(r)` converges to `1 / 2`. -/
theorem tendsto_poissonMeasure_real_even_atTop :
    Filter.Tendsto (fun r : ℝ≥0 ↦ Po(r).real {k : ℕ | Even k})
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  simp only [poissonMeasure_real_even]
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_exp_neg_two_mul_atTop).div_const 2
  simpa using h

/-- As the rate `r → ∞`, the odd-parity probability of `Po(r)` converges to `1 / 2`. -/
theorem tendsto_poissonMeasure_real_odd_atTop :
    Filter.Tendsto (fun r : ℝ≥0 ↦ Po(r).real {k : ℕ | Odd k})
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  simp only [poissonMeasure_real_odd]
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_two_mul_atTop).div_const 2
  simpa using h

end PoissonParity

/-! ### 6. Poissonization of multinomial sampling (Mitzenmacher–Upfal Section 5.4, Theorem 5.6) -/

section PoissonizationOfMultinomial

/-- The standard simplex of singleton masses `(D {i}).toNNReal` associated with a probability
measure `D` on a finite measurable space `ι`. -/
@[expose]
def stdSimplexOfMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (D : Measure ι) [IsProbabilityMeasure D] : Convexity.StdSimplex ℝ≥0 ι where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦ (D {i}).toNNReal
  nonneg _ := NNReal.coe_nonneg _
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), ← ENNReal.coe_inj]
    push_cast
    have hsum : (∑ i : ι, ((D {i}).toNNReal : ℝ≥0∞)) = ∑ i : ι, D {i} :=
      Finset.sum_congr rfl fun i _ ↦ ENNReal.coe_toNNReal (measure_ne_top D {i})
    have hcoe : (∑ i : ι, (((Finsupp.equivFunOnFinite.symm fun j ↦ (D {j}).toNNReal) i : ℝ≥0) :
        ℝ≥0∞)) = ∑ i : ι, ((D {i}).toNNReal : ℝ≥0∞) := rfl
    have huniv : (⋃ i : ι, ({i} : Set ι)) = Set.univ := by
      ext i
      simp
    rw [hcoe, hsum, ← measure_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun i _ ↦ measurableSet_singleton i)]
    simp [huniv]

/-- Coordinate weight formula for `PaperLib.ProbabilityTheory.stdSimplexOfMeasure`. -/
@[simp]
theorem stdSimplexOfMeasure_weights {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (D : Measure ι) [IsProbabilityMeasure D] (i : ι) :
    (stdSimplexOfMeasure D).weights i = (D {i}).toNNReal :=
  rfl

/-- Real-valued coordinate weight formula for
`PaperLib.ProbabilityTheory.stdSimplexOfMeasure`. -/
theorem stdSimplexOfMeasure_weights_coe {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (D : Measure ι) [IsProbabilityMeasure D] (i : ι) :
    ((stdSimplexOfMeasure D).weights i : ℝ) = D.real {i} := by
  rw [stdSimplexOfMeasure_weights, measureReal_def, ENNReal.coe_toNNReal_eq_toReal]

/-- The categorical measure induced by `stdSimplexOfMeasure D` recovers `D`. -/
theorem categoricalMeasure_stdSimplexOfMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (D : Measure ι) [IsProbabilityMeasure D] :
    categoricalMeasure (stdSimplexOfMeasure D) = D := by
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [categoricalMeasure_singleton, stdSimplexOfMeasure_weights,
    ENNReal.coe_toNNReal (measure_ne_top D {i})]

/-- Measurability of the Poissonized histogram count map when `N` and every `X j` are measurable. -/
theorem measurable_poissonizedHistogram {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {N : Ω → ℕ} {X : ℕ → Ω → ι} (hN : Measurable N) (hX : ∀ j : ℕ, Measurable (X j)) :
    Measurable (fun ω (i : ι) ↦ {j ∈ Finset.range (N ω) | X j ω = i}.card) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_to_countable' fun m ↦ ?_
  have heq : (fun ω ↦ {j ∈ Finset.range (N ω) | X j ω = i}.card) ⁻¹' {m} =
      ⋃ n : ℕ, ((N ⁻¹' {n}) ∩ {ω | {j ∈ Finset.range n | X j ω = i}.card = m}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨N ω, rfl, h⟩, fun ⟨_, hn, h⟩ ↦ hn ▸ h⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ (hN (measurableSet_singleton n)).inter ?_
  have hcard : Measurable (fun ω ↦ {j ∈ Finset.range n | X j ω = i}.card) := by
    have hfn : (fun ω ↦ {j ∈ Finset.range n | X j ω = i}.card) =
        fun ω ↦ ∑ j ∈ Finset.range n, if X j ω = i then 1 else 0 := by
      ext ω
      rw [Finset.card_filter]
    rw [hfn]
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    exact Measurable.ite ((hX j) (measurableSet_singleton i)) measurable_const measurable_const
  exact hcard (measurableSet_singleton m)

/-- A.e.-measurability of the Poissonized histogram count map when `N` and every `X j` are
a.e.-measurable. -/
theorem aemeasurable_poissonizedHistogram {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {N : Ω → ℕ} {X : ℕ → Ω → ι}
    (hN : AEMeasurable N P) (hX : ∀ j : ℕ, AEMeasurable (X j) P) :
    AEMeasurable (fun ω (i : ι) ↦ {j ∈ Finset.range (N ω) | X j ω = i}.card) P := by
  have haeN : N =ᵐ[P] hN.mk N := hN.ae_eq_mk
  have haeX : ∀ᵐ ω ∂P, ∀ j : ℕ, X j ω = (hX j).mk (X j) ω :=
    ae_all_iff.mpr fun j ↦ (hX j).ae_eq_mk
  refine ⟨fun ω i ↦ {j ∈ Finset.range (hN.mk N ω) | (hX j).mk (X j) ω = i}.card,
    measurable_poissonizedHistogram hN.measurable_mk (fun j ↦ (hX j).measurable_mk), ?_⟩
  filter_upwards [haeN, haeX] with ω hNω hXω
  ext i
  simp [hNω, hXω]

/-- Identification of the `Po(t)`-bind of multinomial distributions with the `Measure.sum`
mixture `∑' n, Po(t) {n} • multinomialMeasure n p`. -/
theorem bind_poissonMeasure_multinomialMeasure_eq_sum {ι : Type*} [Fintype ι]
    (t : ℝ≥0) (p : Convexity.StdSimplex ℝ≥0 ι) :
    (Po(t)).bind (fun n ↦ multinomialMeasure n p) =
      Measure.sum (fun n : ℕ ↦ Po(t) {n} • multinomialMeasure n p) := by
  ext s hs
  rw [Measure.bind_apply hs .of_discrete, Measure.sum_apply _ hs, lintegral_countable']
  refine tsum_congr fun n ↦ ?_
  rw [smul_apply, smul_eq_mul, mul_comm]

/-- **Poissonization of multinomial sampling (mixture law)**: for an i.i.d. sequence `X` with
law `D` and an independent `Po(t)` sample size `N`, the histogram counts have law equal to the
Poisson mixture of multinomial distributions. -/
theorem hasLaw_poissonizedHistogram_sum_multinomialMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {D : Measure ι} [IsProbabilityMeasure D] {t : ℝ≥0}
    {X : ℕ → Ω → ι} {N : Ω → ℕ}
    (hX_indep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) D P)
    (hN_law : HasLaw N (Po(t)) P) (hIndep : IndepFun N (fun ω j ↦ X j ω) P) :
    HasLaw (fun ω (i : ι) ↦ {j ∈ Finset.range (N ω) | X j ω = i}.card)
      (Measure.sum (fun n : ℕ ↦ Po(t) {n} • multinomialMeasure n (stdSimplexOfMeasure D))) P := by
  have hX_cat : ∀ j : ℕ, HasLaw (X j) (categoricalMeasure (stdSimplexOfMeasure D)) P := by
    intro j
    rw [categoricalMeasure_stdSimplexOfMeasure]
    exact hX_law j
  have hbind := hX_indep.hasLaw_card_filter_bind_multinomialMeasure hX_cat hN_law hIndep
  rwa [bind_poissonMeasure_multinomialMeasure_eq_sum] at hbind

/-- **Poissonization of multinomial sampling (joint product Poisson law, Mitzenmacher–Upfal
Theorem 5.6)**: for an i.i.d. sequence `X` with law `D` and an independent `Po(t)` sample size
`N`, the histogram counts have joint law `Measure.pi fun i ↦ Po((D {i}).toNNReal * t)`. -/
theorem hasLaw_poissonizedHistogram_pi_poissonMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {D : Measure ι} [IsProbabilityMeasure D] {t : ℝ≥0}
    {X : ℕ → Ω → ι} {N : Ω → ℕ}
    (hX_indep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) D P)
    (hN_law : HasLaw N (Po(t)) P) (hIndep : IndepFun N (fun ω j ↦ X j ω) P) :
    HasLaw (fun ω (i : ι) ↦ {j ∈ Finset.range (N ω) | X j ω = i}.card)
      (Measure.pi fun i : ι ↦ Po((D {i}).toNNReal * t)) P := by
  have hX_cat : ∀ j : ℕ, HasLaw (X j) (categoricalMeasure (stdSimplexOfMeasure D)) P := by
    intro j
    rw [categoricalMeasure_stdSimplexOfMeasure]
    exact hX_law j
  have hpi := hX_indep.hasLaw_card_filter_pi_poissonMeasure hX_cat hN_law hIndep
  simpa only [stdSimplexOfMeasure_weights, mul_comm t] using hpi

/-- **Poissonization of multinomial sampling (mutual independence)**: the coordinate histogram
counts `(fun ω ↦ {j ∈ Finset.range (N ω) | X j ω = i}.card)` (`i : ι`) are mutually
independent under `P`. -/
theorem iIndepFun_poissonizedHistogram {Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {D : Measure ι} [IsProbabilityMeasure D] {t : ℝ≥0}
    {X : ℕ → Ω → ι} {N : Ω → ℕ}
    (hX_indep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) D P)
    (hN_law : HasLaw N (Po(t)) P) (hIndep : IndepFun N (fun ω j ↦ X j ω) P) :
    iIndepFun (fun (i : ι) (ω : Ω) ↦ {j ∈ Finset.range (N ω) | X j ω = i}.card) P := by
  let _ := Fintype.ofFinite ι
  have hX_cat : ∀ j : ℕ, HasLaw (X j) (categoricalMeasure (stdSimplexOfMeasure D)) P := by
    intro j
    rw [categoricalMeasure_stdSimplexOfMeasure]
    exact hX_law j
  exact hX_indep.iIndepFun_card_filter_of_hasLaw_poissonMeasure hX_cat hN_law hIndep

/-- **Poissonization of multinomial sampling (marginal laws)**: for each `i : ι`, the coordinate
histogram count has law `Po((D {i}).toNNReal * t)`. -/
theorem hasLaw_poissonizedHistogram_coord {Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {D : Measure ι} [IsProbabilityMeasure D] {t : ℝ≥0}
    {X : ℕ → Ω → ι} {N : Ω → ℕ}
    (hX_indep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) D P)
    (hN_law : HasLaw N (Po(t)) P) (hIndep : IndepFun N (fun ω j ↦ X j ω) P) (i : ι) :
    HasLaw (fun ω ↦ {j ∈ Finset.range (N ω) | X j ω = i}.card)
      (Po((D {i}).toNNReal * t)) P := by
  let _ := Fintype.ofFinite ι
  have hH := hasLaw_poissonizedHistogram_pi_poissonMeasure hX_indep hX_law hN_law hIndep
  exact (measurePreserving_eval (fun j : ι ↦ Po((D {j}).toNNReal * t)) i).hasLaw.comp hH

/-- Explicit point-mass probability for each Poissonized multinomial histogram coordinate. -/
theorem measureReal_poissonizedHistogram_coord_eq {Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {D : Measure ι} [IsProbabilityMeasure D] {t : ℝ≥0}
    {X : ℕ → Ω → ι} {N : Ω → ℕ}
    (hX_indep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) D P)
    (hN_law : HasLaw N (Po(t)) P) (hIndep : IndepFun N (fun ω j ↦ X j ω) P) (i : ι) (k : ℕ) :
    P.real {ω | {j ∈ Finset.range (N ω) | X j ω = i}.card = k} =
      Real.exp (-(D.real {i} * (t : ℝ))) * (D.real {i} * (t : ℝ)) ^ k / (k ! : ℝ) := by
  have hcoord := hasLaw_poissonizedHistogram_coord hX_indep hX_law hN_law hIndep i
  rw [hcoord.measureReal_eq (measurableSet_singleton k), Set.ofPred_eq_eq_singleton,
    poissonMeasure_real_singleton]
  simp only [NNReal.coe_mul, measureReal_def, ENNReal.coe_toNNReal_eq_toReal]

/-- Canonical product-space Poissonization: on `Po(t) × Measure.infinitePi (fun _ ↦ D)`,
the canonical histogram has joint law `Measure.pi fun i ↦ Po((D {i}).toNNReal * t)`. -/
theorem hasLaw_poissonizedHistogram_prod_infinitePi {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (D : Measure ι) [IsProbabilityMeasure D]
    (t : ℝ≥0) :
    HasLaw (fun (z : ℕ × (ℕ → ι)) (i : ι) ↦ {j ∈ Finset.range z.1 | z.2 j = i}.card)
      (Measure.pi fun i : ι ↦ Po((D {i}).toNNReal * t))
      ((Po(t)).prod (Measure.infinitePi fun _ : ℕ ↦ D)) := by
  refine ⟨?_, ?_⟩
  · exact (measurable_poissonizedHistogram measurable_fst
      (fun j ↦ (measurable_pi_apply j).comp measurable_snd)).aemeasurable
  · have hmap := map_card_filter_prod_poissonMeasure t (stdSimplexOfMeasure D)
    rw [categoricalMeasure_stdSimplexOfMeasure] at hmap
    simpa only [stdSimplexOfMeasure_weights, mul_comm t] using hmap

/-- Marginal Poisson laws for the canonical product-space histogram counts. -/
theorem hasLaw_poissonizedHistogram_coord_prod_infinitePi {ι : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (D : Measure ι) [IsProbabilityMeasure D]
    (t : ℝ≥0) (i : ι) :
    HasLaw (fun (z : ℕ × (ℕ → ι)) ↦ {j ∈ Finset.range z.1 | z.2 j = i}.card)
      (Po((D {i}).toNNReal * t))
      ((Po(t)).prod (Measure.infinitePi fun _ : ℕ ↦ D)) := by
  let _ := Fintype.ofFinite ι
  exact (measurePreserving_eval (fun j : ι ↦ Po((D {j}).toNNReal * t)) i).hasLaw.comp
    (hasLaw_poissonizedHistogram_prod_infinitePi D t)

/-- Mutual independence of the canonical product-space histogram coordinates. -/
theorem iIndepFun_poissonizedHistogram_prod_infinitePi {ι : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (D : Measure ι) [IsProbabilityMeasure D]
    (t : ℝ≥0) :
    iIndepFun (fun (i : ι) (z : ℕ × (ℕ → ι)) ↦ {j ∈ Finset.range z.1 | z.2 j = i}.card)
      ((Po(t)).prod (Measure.infinitePi fun _ : ℕ ↦ D)) := by
  let _ := Fintype.ofFinite ι
  exact (iIndepFun_iff_hasLaw_pi_pi
    (hasLaw_poissonizedHistogram_coord_prod_infinitePi D t)).mpr
    (hasLaw_poissonizedHistogram_prod_infinitePi D t)

/-! #### Parity of Poissonized multinomial histogram counts -/

/-- Exact marginal even-parity probability for a Poissonized multinomial histogram count. -/
theorem measureReal_even_poissonizedHistogram_coord {Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {D : Measure ι} [IsProbabilityMeasure D] {t : ℝ≥0}
    {X : ℕ → Ω → ι} {N : Ω → ℕ}
    (hX_indep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) D P)
    (hN_law : HasLaw N (Po(t)) P) (hIndep : IndepFun N (fun ω j ↦ X j ω) P) (i : ι) :
    P.real {ω | Even {j ∈ Finset.range (N ω) | X j ω = i}.card} =
      (1 + Real.exp (-2 * (D.real {i} * (t : ℝ)))) / 2 := by
  have hcoord := hasLaw_poissonizedHistogram_coord hX_indep hX_law hN_law hIndep i
  rw [HasLaw.measureReal_even_poissonMeasure hcoord]
  simp only [NNReal.coe_mul, measureReal_def, ENNReal.coe_toNNReal_eq_toReal]

/-- Exact marginal odd-parity probability for a Poissonized multinomial histogram count. -/
theorem measureReal_odd_poissonizedHistogram_coord {Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {D : Measure ι} [IsProbabilityMeasure D] {t : ℝ≥0}
    {X : ℕ → Ω → ι} {N : Ω → ℕ}
    (hX_indep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) D P)
    (hN_law : HasLaw N (Po(t)) P) (hIndep : IndepFun N (fun ω j ↦ X j ω) P) (i : ι) :
    P.real {ω | Odd {j ∈ Finset.range (N ω) | X j ω = i}.card} =
      (1 - Real.exp (-2 * (D.real {i} * (t : ℝ)))) / 2 := by
  have hcoord := hasLaw_poissonizedHistogram_coord hX_indep hX_law hN_law hIndep i
  rw [HasLaw.measureReal_odd_poissonMeasure hcoord]
  simp only [NNReal.coe_mul, measureReal_def, ENNReal.coe_toNNReal_eq_toReal]

/-- Mutual independence of the even-parity events `{ω | Even H_i(ω)}` under Poissonization. -/
theorem iIndepSet_even_poissonizedHistogram {Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {D : Measure ι} [IsProbabilityMeasure D] {t : ℝ≥0}
    {X : ℕ → Ω → ι} {N : Ω → ℕ}
    (hX_indep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) D P)
    (hN_law : HasLaw N (Po(t)) P) (hIndep : IndepFun N (fun ω j ↦ X j ω) P) :
    iIndepSet (fun i : ι ↦ {ω | Even {j ∈ Finset.range (N ω) | X j ω = i}.card}) P := by
  have hH_indep := iIndepFun_poissonizedHistogram hX_indep hX_law hN_law hIndep
  change Kernel.iIndep
    (fun i ↦ MeasurableSpace.generateFrom
      {{ω | Even {j ∈ Finset.range (N ω) | X j ω = i}.card}}) _ _
  refine Kernel.iIndep_of_iIndep_of_le hH_indep.iIndep fun i ↦ ?_
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ rfl
  exact ⟨{k : ℕ | Even k}, .of_discrete, rfl⟩

/-- Exact joint probability that every Poissonized multinomial histogram count is even. -/
theorem measureReal_forall_even_poissonizedHistogram {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {D : Measure ι} [IsProbabilityMeasure D] {t : ℝ≥0}
    {X : ℕ → Ω → ι} {N : Ω → ℕ}
    (hX_indep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) D P)
    (hN_law : HasLaw N (Po(t)) P) (hIndep : IndepFun N (fun ω j ↦ X j ω) P) :
    P.real {ω | ∀ i : ι, Even {j ∈ Finset.range (N ω) | X j ω = i}.card} =
      ∏ i : ι, (1 + Real.exp (-2 * (D.real {i} * (t : ℝ)))) / 2 := by
  have hH := hasLaw_poissonizedHistogram_pi_poissonMeasure hX_indep hX_law hN_law hIndep
  have hset : {ω | ∀ i : ι, Even {j ∈ Finset.range (N ω) | X j ω = i}.card} =
      (fun ω (i : ι) ↦ {j ∈ Finset.range (N ω) | X j ω = i}.card) ⁻¹'
        Set.pi Set.univ (fun _ : ι ↦ {k : ℕ | Even k}) := by
    ext ω
    simp
  have hmeas : MeasurableSet (Set.pi (Set.univ : Set ι) fun _ : ι ↦ {k : ℕ | Even k}) :=
    MeasurableSet.univ_pi fun _ ↦ .of_discrete
  rw [measureReal_def, hset, ← Measure.map_apply_of_aemeasurable hH.aemeasurable hmeas,
    hH.map_eq, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, poissonMeasure_real_even]
  simp only [NNReal.coe_mul, measureReal_def, ENNReal.coe_toNNReal_eq_toReal]

/-- Two-bin Poissonized parity and deterministic-sample separation witness on `Fin 2`. -/
example :
    let D : Measure (Fin 2) := categoricalMeasure (uniformStdSimplex (Fin 2))
    let Pcan : Measure (ℕ × (ℕ → Fin 2)) := (Po(1)).prod (Measure.infinitePi fun _ : ℕ ↦ D)
    D.real {0} = 1 / 2 ∧ D.real {1} = 1 / 2 ∧
      Pcan.real {z | Even {j ∈ Finset.range z.1 | z.2 j = 0}.card} =
        (1 + Real.exp (-1)) / 2 ∧
      Pcan.real {z | ∀ i : Fin 2, Even {j ∈ Finset.range z.1 | z.2 j = i}.card} =
        ((1 + Real.exp (-1)) / 2) ^ 2 ∧
      0 < Pcan.real {z | ∀ i : Fin 2, Even {j ∈ Finset.range z.1 | z.2 j = i}.card} ∧
      (∀ x : ℕ → Fin 2,
        {j ∈ Finset.range 1 | x j = 0}.card + {j ∈ Finset.range 1 | x j = 1}.card = 1 ∧
        ¬ (Even {j ∈ Finset.range 1 | x j = 0}.card ∧
            Even {j ∈ Finset.range 1 | x j = 1}.card)) ∧
      (Measure.infinitePi fun _ : ℕ ↦ D).real
        {x | ∀ i : Fin 2, Even {j ∈ Finset.range 1 | x j = i}.card} = 0 := by
  dsimp only
  let D : Measure (Fin 2) := categoricalMeasure (uniformStdSimplex (Fin 2))
  let Pcan : Measure (ℕ × (ℕ → Fin 2)) := (Po(1)).prod (Measure.infinitePi fun _ : ℕ ↦ D)
  have hD0 : D.real {0} = 1 / 2 := by
    rw [categoricalMeasure_real_singleton, uniformStdSimplex_weights]
    norm_num
  have hD1 : D.real {1} = 1 / 2 := by
    rw [categoricalMeasure_real_singleton, uniformStdSimplex_weights]
    norm_num
  have hcoord0 : Pcan.real {z | Even {j ∈ Finset.range z.1 | z.2 j = 0}.card} =
      (1 + Real.exp (-1)) / 2 := by
    have h0 := HasLaw.measureReal_even_poissonMeasure
      (hasLaw_poissonizedHistogram_coord_prod_infinitePi D 1 0)
    have hr0 : (((D {0}).toNNReal * (1 : ℝ≥0) : ℝ≥0) : ℝ) = 1 / 2 := by
      rw [mul_one, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def, hD0]
    rw [hr0] at h0
    simpa only [show (-2 : ℝ) * (1 / 2) = -1 by ring] using h0
  have hjoint : Pcan.real {z | ∀ i : Fin 2, Even {j ∈ Finset.range z.1 | z.2 j = i}.card} =
      ((1 + Real.exp (-1)) / 2) ^ 2 := by
    have hH := hasLaw_poissonizedHistogram_prod_infinitePi D 1
    have hset : {z : ℕ × (ℕ → Fin 2) |
          ∀ i : Fin 2, Even {j ∈ Finset.range z.1 | z.2 j = i}.card} =
        (fun (z : ℕ × (ℕ → Fin 2)) (i : Fin 2) ↦
          {j ∈ Finset.range z.1 | z.2 j = i}.card) ⁻¹'
          Set.pi Set.univ (fun _ : Fin 2 ↦ {k : ℕ | Even k}) := by
      ext z
      simp
    have hmeas : MeasurableSet (Set.pi (Set.univ : Set (Fin 2)) fun _ : Fin 2 ↦
        {k : ℕ | Even k}) :=
      MeasurableSet.univ_pi fun _ ↦ .of_discrete
    rw [measureReal_def, hset, ← Measure.map_apply_of_aemeasurable hH.aemeasurable hmeas,
      hH.map_eq, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_two]
    have hm0 : (Po((D {0}).toNNReal * 1) {k : ℕ | Even k}).toReal =
        (1 + Real.exp (-1)) / 2 := by
      rw [← measureReal_def, poissonMeasure_real_even, NNReal.coe_mul, NNReal.coe_one, mul_one,
        ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def, hD0]
      norm_num
    have hm1 : (Po((D {1}).toNNReal * 1) {k : ℕ | Even k}).toReal =
        (1 + Real.exp (-1)) / 2 := by
      rw [← measureReal_def, poissonMeasure_real_even, NNReal.coe_mul, NNReal.coe_one, mul_one,
        ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def, hD1]
      norm_num
    rw [hm0, hm1, sq]
  have hpos : 0 < Pcan.real {z | ∀ i : Fin 2, Even {j ∈ Finset.range z.1 | z.2 j = i}.card} := by
    rw [hjoint]
    positivity
  refine ⟨hD0, hD1, hcoord0, hjoint, hpos, ?_, ?_⟩
  · intro x
    have hsum : {j ∈ Finset.range 1 | x j = 0}.card +
        {j ∈ Finset.range 1 | x j = 1}.card = 1 := by
      by_cases hx : x 0 = 0
      · simp [Finset.range_one, Finset.filter_singleton, hx]
      · have hx1 : x 0 = 1 := by omega
        simp [Finset.range_one, Finset.filter_singleton, hx1]
    refine ⟨hsum, ?_⟩
    rintro ⟨h0, h1⟩
    have he := h0.add h1
    rw [hsum] at he
    exact Nat.not_even_one he
  · have hemp : {x : ℕ → Fin 2 |
        ∀ i : Fin 2, Even {j ∈ Finset.range 1 | x j = i}.card} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      by_cases hx : x 0 = 0
      · exact ⟨0, by simp [Finset.range_one, Finset.filter_singleton, hx]⟩
      · have hx1 : x 0 = 1 := by omega
        exact ⟨1, by simp [Finset.range_one, Finset.filter_singleton, hx1]⟩
    rw [hemp]
    simp

end PoissonizationOfMultinomial

end PaperLib.ProbabilityTheory

end

end

