/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Resampling.Bootstrap
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic

import PaperLib.Probability.Distributions.GammaMedian.ChenRubin
import PaperLib.Probability.Distributions.MultinomialSubsampling
import PaperLib.Probability.Distributions.PoissonBinomialMedian.JogdeoSamuels
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Distributions.Multinomial.Poisson
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.SmallRate
import TauCeti.Probability.Distributions.Poisson.Sum
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Poisson Median Bounds, Monotone Poisson Approximation, and Factorial Tail Estimates

Non-asymptotic median inequalities for integer-rate Poisson distributions, the Mitzenmacher–Upfal
monotone and antitone Poisson approximation bounds for multinomial balls-into-bins distributions
(including Lebesgue and Bochner expectation forms and max-load box/union corollaries),
non-asymptotic Stirling factorial and Poisson point-mass/tail bounds, and concrete `[Nontrivial]`
and sharpness witnesses on `Fin 2`.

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
