module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Hoeffding's Additive Concentration Inequality for Fair Bernoulli Sums and `Bin(n, 1/2)`

This module develops Hoeffding's additive sub-Gaussian moment-generating and tail concentration
inequalities for fair Bernoulli random variables (`p = 1/2`), finite sums of mutually independent
fair Bernoulli random variables, and fair binomial laws `Bin(n, 1/2)` and `Bin(ℝ, n, 1/2)`:

- **Centered fair Bernoulli sub-Gaussianity and variance-proxy optimality**:
  If `X` has law `Ber((1 : ℝ), 0, ⟨1 / 2, _⟩)` (or `Ber((1 : ℕ), 0, ⟨1 / 2, _⟩)` cast to `ℝ`)
  under `P`, then `ω ↦ X ω - 1 / 2` lies in `[-1 / 2, 1 / 2]` almost surely with expectation `0`,
  so Hoeffding's lemma yields `HasSubgaussianMGF (fun ω ↦ X ω - 1 / 2) (1 / 4 : ℝ≥0) P`.
  Moreover, `Var[fun ω ↦ X ω - 1 / 2; P] = 1 / 4 ≤ c` forces `(1 / 4 : ℝ≥0) ≤ c` for every valid
  sub-Gaussian variance proxy `c`.
- **Additive Hoeffding inequality for independent fair Bernoulli sums**:
  For a finite subset `s : Finset ι` of mutually independent fair Bernoulli variables `(X i)`, the
  centered sum has `HasSubgaussianMGF` with variance proxy `(s.card : ℝ≥0) * (1 / 4)`, yielding the
  two-sided tail bound `P.real {ω | t ≤ |∑ i ∈ s, (X i ω : ℝ) - (s.card : ℝ) / 2|} ≤
  2 * Real.exp (-2 * t ^ 2 / (s.card : ℝ))` for all `t ≥ 0` (including `s = ∅`, where the
  totalized bound equals `2 ≥ 1`), as well as strict-tail and factor-free one-sided bounds.
- **Fair binomial specializations (`Bin(n, 1/2)` and `Bin(ℝ, n, 1/2)`)**:
  Transfer along `hasLaw_sum_pi_bernoulliMeasure (Fin n) ⟨1 / 2, _⟩` establishes optimal
  `((n : ℝ≥0) * (1 / 4))`-sub-Gaussianity and additive Hoeffding tail bounds for every
  `HasLaw X Bin(n, ⟨1 / 2, _⟩) P`, `HasLaw Y Bin(ℝ, n, ⟨1 / 2, _⟩) P`, and `Bin(n, ⟨1 / 2, _⟩)`
  directly, for all `n : ℕ` (including `n = 0`).
- **Non-vacuity and variance-proxy sharpness witnesses**:
  Concrete `[Nontrivial]` witnesses on `Bin(2, 1/2)` and `Fin 2 → ℕ` at threshold `t = 1`
  exhibiting exact deviation mass `0 < 1 / 2 < 2 * Real.exp (-1) < 1`, together with explicit
  sub-Gaussian proxy failure on `Ber((1 : ℝ), 0, ⟨1 / 2, _⟩)` whenever `c < 1 / 4`.

## Main declarations

- `ProbabilityTheory.hasSubgaussianMGF_sub_half_of_hasLaw_bernoulli`,
  `ProbabilityTheory.hasSubgaussianMGF_natCast_sub_half_of_hasLaw_bernoulli`,
  `ProbabilityTheory.le_of_hasSubgaussianMGF_sub_half_of_hasLaw_bernoulli`: centered fair
  Bernoulli sub-Gaussianity and variance-proxy lower bound.
- `ProbabilityTheory.hasSubgaussianMGF_sum_sub_half_of_iIndepFun`,
  `ProbabilityTheory.hasSubgaussianMGF_sum_natCast_sub_half_of_iIndepFun`,
  `ProbabilityTheory.measureReal_abs_sum_sub_half_ge_le_of_iIndepFun_bernoulli`,
  `ProbabilityTheory.measureReal_abs_sub_half_ge_le_of_iIndepFun_bernoulli`,
  `ProbabilityTheory.measureReal_abs_sub_half_gt_le_of_iIndepFun_bernoulli`,
  `ProbabilityTheory.measureReal_sub_half_ge_le_of_iIndepFun_bernoulli`,
  `ProbabilityTheory.measureReal_sub_half_le_neg_le_of_iIndepFun_bernoulli`: independent fair
  Bernoulli sum sub-Gaussianity and additive Hoeffding tail bounds.
- `ProbabilityTheory.hasSubgaussianMGF_sub_half_of_hasLaw_binomial`,
  `ProbabilityTheory.le_of_hasSubgaussianMGF_sub_half_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_abs_sub_half_ge_le_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_abs_sub_half_gt_le_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_sub_half_ge_le_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_sub_half_le_neg_le_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_abs_sub_half_ge_le_of_hasLaw_map_cast_binomial`,
  `ProbabilityTheory.binomial_half_measureReal_abs_sub_ge_le`,
  `ProbabilityTheory.binomial_half_measureReal_abs_sub_gt_le`,
  `ProbabilityTheory.binomial_half_measureReal_sub_ge_le`,
  `ProbabilityTheory.binomial_half_measureReal_sub_le_neg_le`,
  `ProbabilityTheory.binomial_real_half_measureReal_abs_sub_ge_le`: additive Hoeffding bounds for
  `Bin(n, 1/2)` and `Bin(ℝ, n, 1/2)`.
- `ProbabilityTheory.exists_nontrivial_binomial_hoeffding_witness`,
  `ProbabilityTheory.not_hasSubgaussianMGF_bernoulli_sub_half_of_lt`: non-vacuity and sharpness
  witnesses.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### Centered fair Bernoulli sub-Gaussianity and variance-proxy optimality -/

section FairBernoulli

/-- **Centered fair Bernoulli sub-Gaussianity**: if `X : Ω → ℝ` has law `Ber((1 : ℝ), 0, 1/2)`
under `P`, then `ω ↦ X ω - 1 / 2` has a sub-Gaussian MGF with variance proxy `1 / 4`. -/
theorem hasSubgaussianMGF_sub_half_of_hasLaw_bernoulli
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X Ber((1 : ℝ), 0, ⟨1 / 2, by norm_num⟩) P) :
    HasSubgaussianMGF (fun ω ↦ X ω - 1 / 2) (1 / 4 : ℝ≥0) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmeas : AEMeasurable (fun ω ↦ X ω - 1 / 2) P := hX.aemeasurable.sub_const _
  have h01 : ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1 := by
    have hm : MeasurableSet {x : ℝ | ¬ (x = 0 ∨ x = 1)} :=
      ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton (1 : ℝ))).compl
    have h0 : P {ω | ¬ (X ω = 0 ∨ X ω = 1)} = 0 := by
      rw [hX.measure_eq hm]
      exact bernoulliMeasure_apply_of_notMem_of_notMem _ hm (by simp) (by simp)
    exact ae_iff.mpr h0
  have hmem : ∀ᵐ ω ∂P, X ω - 1 / 2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    filter_upwards [h01] with ω hω
    rcases hω with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  have hintX : Integrable X P := hX.integrable (integrable_bernoulliMeasure (1 : ℝ) 0 _ id)
  have hmeanX : ∫ ω, X ω ∂P = 1 / 2 := by
    simpa using TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hX
  have hmean : ∫ ω, (X ω - 1 / 2) ∂P = 0 := by
    rw [integral_sub hintX (integrable_const _), integral_const, probReal_univ, one_smul,
      hmeanX, sub_self]
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hmeas hmem hmean
  have hparam : (‖(1 / 2 : ℝ) - (-1 / 2 : ℝ)‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by
    ext
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat, NNReal.coe_one]
    norm_num
  rwa [hparam] at hsub

/-- **Centered fair native Bernoulli sub-Gaussianity**: if `X : Ω → ℕ` has law
`Ber((1 : ℕ), 0, 1/2)` under `P`, then `ω ↦ (X ω : ℝ) - 1 / 2` has a sub-Gaussian MGF with
variance proxy `1 / 4`. -/
theorem hasSubgaussianMGF_natCast_sub_half_of_hasLaw_bernoulli
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    (hX : HasLaw X Ber((1 : ℕ), 0, ⟨1 / 2, by norm_num⟩) P) :
    HasSubgaussianMGF (fun ω ↦ (X ω : ℝ) - 1 / 2) (1 / 4 : ℝ≥0) P :=
  hasSubgaussianMGF_sub_half_of_hasLaw_bernoulli
    ((TauCeti.Probability.hasLaw_natCast_bernoulliMeasure _).fun_comp hX)

/-- **Optimality of the fair Bernoulli variance proxy**: any sub-Gaussian variance proxy `c` for
`ω ↦ X ω - 1 / 2` when `X` has law `Ber((1 : ℝ), 0, 1/2)` satisfies `1 / 4 ≤ c`. -/
theorem le_of_hasSubgaussianMGF_sub_half_of_hasLaw_bernoulli
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasLaw X Ber((1 : ℝ), 0, ⟨1 / 2, by norm_num⟩) P)
    (hsub : HasSubgaussianMGF (fun ω ↦ X ω - 1 / 2) c P) :
    (1 / 4 : ℝ≥0) ≤ c := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hvar_sub : Var[fun ω ↦ X ω - 1 / 2; P] = 1 / 4 := by
    rw [variance_sub_const hX.aemeasurable.aestronglyMeasurable]
    have hvar := TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure hX
    norm_num at hvar
    exact hvar
  have hle : (1 / 4 : ℝ) ≤ (c : ℝ) := hvar_sub ▸ hsub.variance_le
  exact_mod_cast hle

end FairBernoulli

/-! ### Additive Hoeffding bounds for mutually independent fair Bernoulli sums -/

section FairBernoulliSums

/-- **Sub-Gaussian MGF for sums of independent fair real Bernoulli variables**: for finite
`s : Finset ι`, mutually independent `X : ι → Ω → ℝ`, and
`∀ i ∈ s, HasLaw (X i) Ber((1 : ℝ), 0, 1/2) P`, the centered sum
`ω ↦ ∑ i ∈ s, (X i ω - 1 / 2)` is sub-Gaussian with proxy `(s.card : ℝ≥0) * 1 / 4`. -/
theorem hasSubgaussianMGF_sum_sub_half_of_iIndepFun
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → ℝ}
    (hIndep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, HasLaw (X i) Ber((1 : ℝ), 0, ⟨1 / 2, by norm_num⟩) P) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, (X i ω - 1 / 2)) ((s.card : ℝ≥0) * (1 / 4)) P := by
  have hIndep' : iIndepFun (fun i ω ↦ X i ω - 1 / 2) P :=
    hIndep.comp (fun _ x ↦ x - 1 / 2) fun _ ↦ measurable_id.sub_const _
  have hsub := HasSubgaussianMGF.sum_of_iIndepFun hIndep' (c := fun _ ↦ (1 / 4 : ℝ≥0))
    fun i hi ↦ hasSubgaussianMGF_sub_half_of_hasLaw_bernoulli (hX i hi)
  simpa [Finset.sum_const, nsmul_eq_mul] using hsub

/-- **Sub-Gaussian MGF for sums of independent fair native Bernoulli variables**: for finite
`s : Finset ι`, mutually independent `X : ι → Ω → ℕ`, and `∀ i ∈ s, HasLaw (X i) Ber(1, 0, 1/2) P`,
`ω ↦ ∑ i ∈ s, ((X i ω : ℝ) - 1 / 2)` is sub-Gaussian with proxy `(s.card : ℝ≥0) * (1 / 4)`. -/
theorem hasSubgaussianMGF_sum_natCast_sub_half_of_iIndepFun
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → ℕ}
    (hIndep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, HasLaw (X i) Ber((1 : ℕ), 0, ⟨1 / 2, by norm_num⟩) P) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, ((X i ω : ℝ) - 1 / 2))
      ((s.card : ℝ≥0) * (1 / 4)) P := by
  have hIndep' : iIndepFun (fun i ω ↦ (X i ω : ℝ)) P :=
    hIndep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) fun _ ↦ Measurable.of_discrete
  exact hasSubgaussianMGF_sum_sub_half_of_iIndepFun hIndep' fun i hi ↦
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure _).fun_comp (hX i hi)

private lemma hasSubgaussianMGF_sum_sub_card_div_two
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → ℝ}
    (hIndep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, HasLaw (X i) Ber((1 : ℝ), 0, ⟨1 / 2, by norm_num⟩) P) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, X i ω - (s.card : ℝ) / 2)
      ((s.card : ℝ≥0) * (1 / 4)) P := by
  refine (hasSubgaussianMGF_sum_sub_half_of_iIndepFun hIndep hX).congr (.of_forall fun ω ↦ ?_)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma two_mul_card_mul_quarter (n : ℕ) :
    2 * (((n : ℝ≥0) * (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ) = (n : ℝ) / 2 := by
  simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]
  ring

/-- **Two-sided additive Hoeffding inequality for independent fair real Bernoulli sums**:
for finite `s : Finset ι` and `0 ≤ t`,
`P.real {ω | t ≤ |∑ i ∈ s, X i ω - (s.card : ℝ) / 2|} ≤ 2 * Real.exp (-2 * t ^ 2 / (s.card : ℝ))`
(including `s = ∅`, where the bound is `2 ≥ 1`). -/
theorem measureReal_abs_sum_sub_half_ge_le_of_iIndepFun_bernoulli
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → ℝ}
    (hIndep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, HasLaw (X i) Ber((1 : ℝ), 0, ⟨1 / 2, by norm_num⟩) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ i ∈ s, X i ω - (s.card : ℝ) / 2|} ≤
      2 * Real.exp (-2 * t ^ 2 / (s.card : ℝ)) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.card_empty, Nat.cast_zero, div_zero, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  · have hcard_pos : (0 : ℝ≥0) < (s.card : ℝ≥0) := Nat.cast_pos.mpr hs.card_pos
    have hc_pos : (0 : ℝ≥0) < (s.card : ℝ≥0) * (1 / 4 : ℝ≥0) := mul_pos hcard_pos (by norm_num)
    have htail := (hasSubgaussianMGF_sum_sub_card_div_two hIndep hX).measure_abs_ge_le hc_pos ht
    refine htail.trans_eq ?_
    congr 2
    rw [two_mul_card_mul_quarter]
    have hne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
    field_simp [hne]

/-- **Two-sided additive Hoeffding inequality for independent fair native Bernoulli sums**:
for finite `s : Finset ι` and `0 ≤ t`,
`P.real {ω | t ≤ |∑ i ∈ s, (X i ω : ℝ) - (s.card : ℝ) / 2|} ≤
  2 * Real.exp (-2 * t ^ 2 / (s.card : ℝ))`. -/
theorem measureReal_abs_sub_half_ge_le_of_iIndepFun_bernoulli
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → ℕ}
    (hIndep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, HasLaw (X i) Ber((1 : ℕ), 0, ⟨1 / 2, by norm_num⟩) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ i ∈ s, (X i ω : ℝ) - (s.card : ℝ) / 2|} ≤
      2 * Real.exp (-2 * t ^ 2 / (s.card : ℝ)) := by
  have hIndep' : iIndepFun (fun i ω ↦ (X i ω : ℝ)) P :=
    hIndep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) fun _ ↦ Measurable.of_discrete
  exact measureReal_abs_sum_sub_half_ge_le_of_iIndepFun_bernoulli hIndep'
    (fun i hi ↦ (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure _).fun_comp (hX i hi)) ht

/-- **Strict two-sided additive Hoeffding inequality for independent fair native Bernoulli sums**:
for finite `s : Finset ι` and `0 ≤ t`,
`P.real {ω | t < |∑ i ∈ s, (X i ω : ℝ) - (s.card : ℝ) / 2|} ≤
  2 * Real.exp (-2 * t ^ 2 / (s.card : ℝ))`. -/
theorem measureReal_abs_sub_half_gt_le_of_iIndepFun_bernoulli
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → ℕ}
    (hIndep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, HasLaw (X i) Ber((1 : ℕ), 0, ⟨1 / 2, by norm_num⟩) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |∑ i ∈ s, (X i ω : ℝ) - (s.card : ℝ) / 2|} ≤
      2 * Real.exp (-2 * t ^ 2 / (s.card : ℝ)) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hsub : {ω | t < |∑ i ∈ s, (X i ω : ℝ) - (s.card : ℝ) / 2|} ⊆
      {ω | t ≤ |∑ i ∈ s, (X i ω : ℝ) - (s.card : ℝ) / 2|} := fun _ (hω : _ < _) ↦ hω.le
  exact (measureReal_mono hsub).trans
    (measureReal_abs_sub_half_ge_le_of_iIndepFun_bernoulli hIndep hX ht)

/-- **One-sided upper-tail additive Hoeffding inequality for independent fair native Bernoulli
sums**: for finite `s : Finset ι` and `0 ≤ t`,
`P.real {ω | t ≤ ∑ i ∈ s, (X i ω : ℝ) - (s.card : ℝ) / 2} ≤
  Real.exp (-2 * t ^ 2 / (s.card : ℝ))`. -/
theorem measureReal_sub_half_ge_le_of_iIndepFun_bernoulli
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → ℕ}
    (hIndep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, HasLaw (X i) Ber((1 : ℕ), 0, ⟨1 / 2, by norm_num⟩) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ i ∈ s, (X i ω : ℝ) - (s.card : ℝ) / 2} ≤
      Real.exp (-2 * t ^ 2 / (s.card : ℝ)) := by
  have hIndep' : iIndepFun (fun i ω ↦ (X i ω : ℝ)) P :=
    hIndep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) fun _ ↦ Measurable.of_discrete
  have hsg := hasSubgaussianMGF_sum_sub_card_div_two hIndep' fun i hi ↦
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure _).fun_comp (hX i hi)
  refine (hsg.measure_ge_le ht).trans_eq ?_
  rw [two_mul_card_mul_quarter]
  rcases eq_or_ne s.card 0 with h0 | hne
  · simp [h0]
  · have hner : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    congr 1; field_simp [hner]

/-- **One-sided lower-tail additive Hoeffding inequality for independent fair native Bernoulli
sums**: for finite `s : Finset ι` and `0 ≤ t`,
`P.real {ω | ∑ i ∈ s, (X i ω : ℝ) - (s.card : ℝ) / 2 ≤ -t} ≤
  Real.exp (-2 * t ^ 2 / (s.card : ℝ))`. -/
theorem measureReal_sub_half_le_neg_le_of_iIndepFun_bernoulli
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → ℕ}
    (hIndep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, HasLaw (X i) Ber((1 : ℕ), 0, ⟨1 / 2, by norm_num⟩) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∑ i ∈ s, (X i ω : ℝ) - (s.card : ℝ) / 2 ≤ -t} ≤
      Real.exp (-2 * t ^ 2 / (s.card : ℝ)) := by
  have hIndep' : iIndepFun (fun i ω ↦ (X i ω : ℝ)) P :=
    hIndep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) fun _ ↦ Measurable.of_discrete
  have hsg := (hasSubgaussianMGF_sum_sub_card_div_two hIndep' fun i hi ↦
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure _).fun_comp (hX i hi)).neg
  have hset : {ω | ∑ i ∈ s, (X i ω : ℝ) - (s.card : ℝ) / 2 ≤ -t} =
      {ω | t ≤ -(∑ i ∈ s, (X i ω : ℝ) - (s.card : ℝ) / 2)} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  refine (hsg.measure_ge_le ht).trans_eq ?_
  rw [two_mul_card_mul_quarter]
  rcases eq_or_ne s.card 0 with h0 | hne
  · simp [h0]
  · have hner : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    congr 1; field_simp [hner]

end FairBernoulliSums

/-! ### Fair binomial (`Bin(n, 1/2)` and `Bin(ℝ, n, 1/2)`) Hoeffding inequalities -/

section FairBinomial

private lemma hasLaw_sum_fairBernoulliProd (n : ℕ) :
    HasLaw (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, ω i) Bin(n, ⟨1 / 2, by norm_num⟩)
      (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, ⟨1 / 2, by norm_num⟩)) := by
  simpa [Fintype.card_fin] using
    hasLaw_sum_pi_bernoulliMeasure (Fin n) ⟨1 / 2, by norm_num⟩

/-- **Sub-Gaussian MGF for centered `Bin(n, 1/2)` variables**: if `X : Ω → ℕ` has law
`Bin(n, 1/2)` under `P`, then `ω ↦ (X ω : ℝ) - (n : ℝ) / 2` has a sub-Gaussian MGF with variance
proxy `(n : ℝ≥0) * (1 / 4)`. -/
theorem hasSubgaussianMGF_sub_half_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ} {n : ℕ}
    (hX : HasLaw X Bin(n, ⟨1 / 2, by norm_num⟩) P) :
    HasSubgaussianMGF (fun ω ↦ (X ω : ℝ) - (n : ℝ) / 2) ((n : ℝ≥0) * (1 / 4)) P := by
  let μ : Measure (Fin n → ℕ) :=
    Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, ⟨1 / 2, by norm_num⟩)
  have hprod_sg :
      HasSubgaussianMGF (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, ((ω i : ℝ) - 1 / 2))
        (((Finset.univ : Finset (Fin n)).card : ℝ≥0) * (1 / 4)) μ :=
    hasSubgaussianMGF_sum_natCast_sub_half_of_iIndepFun
      (iIndepFun_eval_pi_bernoulliMeasure (Fin n) ⟨1 / 2, by norm_num⟩)
      fun i _ ↦ hasLaw_eval_pi_bernoulliMeasure ⟨1 / 2, by norm_num⟩ i
  rw [Finset.card_fin] at hprod_sg
  have hprod_sg' :
      HasSubgaussianMGF (fun ω : Fin n → ℕ ↦ ((∑ i : Fin n, ω i : ℕ) : ℝ) - (n : ℝ) / 2)
        ((n : ℝ≥0) * (1 / 4)) μ := by
    refine hprod_sg.congr (.of_forall fun ω ↦ ?_)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Nat.cast_sum]
    ring
  have hf : Measurable (fun k : ℕ ↦ (k : ℝ) - (n : ℝ) / 2) := .of_discrete
  have hsum := hasLaw_sum_fairBernoulliProd n
  have hident : IdentDistrib
      (fun ω : Fin n → ℕ ↦ ((∑ i : Fin n, ω i : ℕ) : ℝ) - (n : ℝ) / 2)
      (fun ω : Ω ↦ (X ω : ℝ) - (n : ℝ) / 2) μ P := by
    refine ⟨hf.aemeasurable.comp_aemeasurable hsum.aemeasurable,
      hf.aemeasurable.comp_aemeasurable hX.aemeasurable, ?_⟩
    change μ.map ((fun k : ℕ ↦ (k : ℝ) - (n : ℝ) / 2) ∘ fun ω : Fin n → ℕ ↦ ∑ i : Fin n, ω i) =
      P.map ((fun k : ℕ ↦ (k : ℝ) - (n : ℝ) / 2) ∘ X)
    rw [← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hsum.aemeasurable,
      ← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hX.aemeasurable,
      hsum.map_eq, hX.map_eq]
  exact hprod_sg'.congr_identDistrib hident

/-- **Optimality of the `Bin(n, 1/2)` variance proxy**: any sub-Gaussian variance proxy `c` for
`ω ↦ (X ω : ℝ) - (n : ℝ) / 2` when `X` has law `Bin(n, 1/2)` satisfies `(n : ℝ≥0) * (1 / 4) ≤ c`. -/
theorem le_of_hasSubgaussianMGF_sub_half_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {c : ℝ≥0}
    (hX : HasLaw X Bin(n, ⟨1 / 2, by norm_num⟩) P)
    (hsub : HasSubgaussianMGF (fun ω ↦ (X ω : ℝ) - (n : ℝ) / 2) c P) :
    (n : ℝ≥0) * (1 / 4) ≤ c := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hnatCast :
      HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, ⟨1 / 2, by norm_num⟩) Bin(n, ⟨1 / 2, by norm_num⟩) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hcast : HasLaw (fun ω ↦ (X ω : ℝ)) Bin(ℝ, n, ⟨1 / 2, by norm_num⟩) P :=
    hnatCast.fun_comp hX
  have hvar_sub : Var[fun ω ↦ (X ω : ℝ) - (n : ℝ) / 2; P] = (n : ℝ) / 4 := by
    rw [variance_sub_const hcast.aemeasurable.aestronglyMeasurable]
    have hvar := TauCeti.Probability.variance_of_hasLaw_binomial hcast
    change Var[fun ω ↦ (X ω : ℝ); P] = (1 / 2 : ℝ) * (1 - 1 / 2) * n at hvar
    linarith
  have hle : (n : ℝ) / 4 ≤ (c : ℝ) := hvar_sub ▸ hsub.variance_le
  have hle' : (((n : ℝ≥0) * (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ) ≤ (c : ℝ) := by
    simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    linarith
  exact_mod_cast hle'

/-- **Two-sided additive Hoeffding inequality for `HasLaw X Bin(n, 1/2) P`**: for every `n : ℕ`
(including `n = 0`) and every `t ≥ 0`,
`P.real {ω | t ≤ |(X ω : ℝ) - (n : ℝ) / 2|} ≤ 2 * Real.exp (-2 * t ^ 2 / (n : ℝ))`. -/
theorem measureReal_abs_sub_half_ge_le_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ} {n : ℕ}
    (hX : HasLaw X Bin(n, ⟨1 / 2, by norm_num⟩) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(X ω : ℝ) - (n : ℝ) / 2|} ≤ 2 * Real.exp (-2 * t ^ 2 / (n : ℝ)) := by
  have hsum := hasLaw_sum_fairBernoulliProd n
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ t ≤ |(k : ℝ) - (n : ℝ) / 2|) MeasurableSet.of_discrete,
    ← hsum.measureReal_eq (p := fun k : ℕ ↦ t ≤ |(k : ℝ) - (n : ℝ) / 2|) MeasurableSet.of_discrete]
  have hbound := measureReal_abs_sub_half_ge_le_of_iIndepFun_bernoulli
    (iIndepFun_eval_pi_bernoulliMeasure (Fin n) ⟨1 / 2, by norm_num⟩) (s := Finset.univ)
    (fun i _ ↦ hasLaw_eval_pi_bernoulliMeasure ⟨1 / 2, by norm_num⟩ i) ht
  simpa [Nat.cast_sum, Finset.card_fin] using hbound

/-- **Strict two-sided additive Hoeffding inequality for `HasLaw X Bin(n, 1/2) P`**: for every
`n : ℕ` and `t ≥ 0`,
`P.real {ω | t < |(X ω : ℝ) - (n : ℝ) / 2|} ≤ 2 * Real.exp (-2 * t ^ 2 / (n : ℝ))`. -/
theorem measureReal_abs_sub_half_gt_le_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ} {n : ℕ}
    (hX : HasLaw X Bin(n, ⟨1 / 2, by norm_num⟩) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |(X ω : ℝ) - (n : ℝ) / 2|} ≤ 2 * Real.exp (-2 * t ^ 2 / (n : ℝ)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hsub : {ω | t < |(X ω : ℝ) - (n : ℝ) / 2|} ⊆
      {ω | t ≤ |(X ω : ℝ) - (n : ℝ) / 2|} := fun _ (hω : _ < _) ↦ hω.le
  exact (measureReal_mono hsub).trans (measureReal_abs_sub_half_ge_le_of_hasLaw_binomial hX ht)

/-- **One-sided upper-tail additive Hoeffding inequality for `HasLaw X Bin(n, 1/2) P`**: for every
`n : ℕ` and `t ≥ 0`,
`P.real {ω | t ≤ (X ω : ℝ) - (n : ℝ) / 2} ≤ Real.exp (-2 * t ^ 2 / (n : ℝ))`. -/
theorem measureReal_sub_half_ge_le_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ} {n : ℕ}
    (hX : HasLaw X Bin(n, ⟨1 / 2, by norm_num⟩) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ (X ω : ℝ) - (n : ℝ) / 2} ≤ Real.exp (-2 * t ^ 2 / (n : ℝ)) := by
  have hsum := hasLaw_sum_fairBernoulliProd n
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ t ≤ (k : ℝ) - (n : ℝ) / 2) MeasurableSet.of_discrete,
    ← hsum.measureReal_eq (p := fun k : ℕ ↦ t ≤ (k : ℝ) - (n : ℝ) / 2) MeasurableSet.of_discrete]
  have hbound := measureReal_sub_half_ge_le_of_iIndepFun_bernoulli
    (iIndepFun_eval_pi_bernoulliMeasure (Fin n) ⟨1 / 2, by norm_num⟩) (s := Finset.univ)
    (fun i _ ↦ hasLaw_eval_pi_bernoulliMeasure ⟨1 / 2, by norm_num⟩ i) ht
  simpa [Nat.cast_sum, Finset.card_fin] using hbound

/-- **One-sided lower-tail additive Hoeffding inequality for `HasLaw X Bin(n, 1/2) P`**: for every
`n : ℕ` and `t ≥ 0`,
`P.real {ω | (X ω : ℝ) - (n : ℝ) / 2 ≤ -t} ≤ Real.exp (-2 * t ^ 2 / (n : ℝ))`. -/
theorem measureReal_sub_half_le_neg_le_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ} {n : ℕ}
    (hX : HasLaw X Bin(n, ⟨1 / 2, by norm_num⟩) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (X ω : ℝ) - (n : ℝ) / 2 ≤ -t} ≤ Real.exp (-2 * t ^ 2 / (n : ℝ)) := by
  have hsum := hasLaw_sum_fairBernoulliProd n
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ (k : ℝ) - (n : ℝ) / 2 ≤ -t) MeasurableSet.of_discrete,
    ← hsum.measureReal_eq (p := fun k : ℕ ↦ (k : ℝ) - (n : ℝ) / 2 ≤ -t) MeasurableSet.of_discrete]
  have hbound := measureReal_sub_half_le_neg_le_of_iIndepFun_bernoulli
    (iIndepFun_eval_pi_bernoulliMeasure (Fin n) ⟨1 / 2, by norm_num⟩) (s := Finset.univ)
    (fun i _ ↦ hasLaw_eval_pi_bernoulliMeasure ⟨1 / 2, by norm_num⟩ i) ht
  simpa [Nat.cast_sum, Finset.card_fin] using hbound

/-- **Two-sided additive Hoeffding inequality directly on `Bin(n, 1/2)`**: for every `n : ℕ` and
`t ≥ 0`, `Bin(n, 1/2).real {k : ℕ | t ≤ |(k : ℝ) - (n : ℝ) / 2|} ≤
  2 * Real.exp (-2 * t ^ 2 / (n : ℝ))`. -/
theorem binomial_half_measureReal_abs_sub_ge_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Bin(n, ⟨1 / 2, by norm_num⟩).real {k : ℕ | t ≤ |(k : ℝ) - (n : ℝ) / 2|} ≤
      2 * Real.exp (-2 * t ^ 2 / (n : ℝ)) :=
  measureReal_abs_sub_half_ge_le_of_hasLaw_binomial HasLaw.id ht

/-- **Strict two-sided additive Hoeffding inequality directly on `Bin(n, 1/2)`**. -/
theorem binomial_half_measureReal_abs_sub_gt_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Bin(n, ⟨1 / 2, by norm_num⟩).real {k : ℕ | t < |(k : ℝ) - (n : ℝ) / 2|} ≤
      2 * Real.exp (-2 * t ^ 2 / (n : ℝ)) :=
  measureReal_abs_sub_half_gt_le_of_hasLaw_binomial HasLaw.id ht

/-- **One-sided upper-tail additive Hoeffding inequality directly on `Bin(n, 1/2)`**. -/
theorem binomial_half_measureReal_sub_ge_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Bin(n, ⟨1 / 2, by norm_num⟩).real {k : ℕ | t ≤ (k : ℝ) - (n : ℝ) / 2} ≤
      Real.exp (-2 * t ^ 2 / (n : ℝ)) :=
  measureReal_sub_half_ge_le_of_hasLaw_binomial HasLaw.id ht

/-- **One-sided lower-tail additive Hoeffding inequality directly on `Bin(n, 1/2)`**. -/
theorem binomial_half_measureReal_sub_le_neg_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Bin(n, ⟨1 / 2, by norm_num⟩).real {k : ℕ | (k : ℝ) - (n : ℝ) / 2 ≤ -t} ≤
      Real.exp (-2 * t ^ 2 / (n : ℝ)) :=
  measureReal_sub_half_le_neg_le_of_hasLaw_binomial HasLaw.id ht

/-- **Two-sided additive Hoeffding inequality for `HasLaw Y Bin(ℝ, n, 1/2) P`**: for every `n : ℕ`
and `t ≥ 0`, `P.real {ω | t ≤ |Y ω - (n : ℝ) / 2|} ≤ 2 * Real.exp (-2 * t ^ 2 / (n : ℝ))`. -/
theorem measureReal_abs_sub_half_ge_le_of_hasLaw_map_cast_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ} {n : ℕ}
    (hY : HasLaw Y Bin(ℝ, n, ⟨1 / 2, by norm_num⟩) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |Y ω - (n : ℝ) / 2|} ≤ 2 * Real.exp (-2 * t ^ 2 / (n : ℝ)) := by
  have hm : MeasurableSet {y : ℝ | t ≤ |y - (n : ℝ) / 2|} :=
    measurableSet_le measurable_const (by fun_prop)
  rw [hY.measureReal_eq hm, map_measureReal_apply .of_discrete hm]
  exact binomial_half_measureReal_abs_sub_ge_le n ht

/-- **Two-sided additive Hoeffding inequality directly on `Bin(ℝ, n, 1/2)`**. -/
theorem binomial_real_half_measureReal_abs_sub_ge_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Bin(ℝ, n, ⟨1 / 2, by norm_num⟩).real {y : ℝ | t ≤ |y - (n : ℝ) / 2|} ≤
      2 * Real.exp (-2 * t ^ 2 / (n : ℝ)) :=
  measureReal_abs_sub_half_ge_le_of_hasLaw_map_cast_binomial HasLaw.id ht

end FairBinomial

/-! ### Non-vacuity and variance-proxy sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness on `Bin(2, 1/2)` and `Fin 2 → ℕ`**: at threshold `t = 1`, the exact
two-sided deviation probability is `1 / 2 > 0`, strictly bounded by Hoeffding's nontrivial
exponential bound `2 * Real.exp (-1) < 1`. -/
theorem exists_nontrivial_binomial_hoeffding_witness :
    ∃ p : unitInterval,
      p = ⟨1 / 2, by norm_num⟩ ∧
      Nontrivial ℕ ∧ Nontrivial (Fin 2 → ℕ) ∧
      HasLaw (fun ω : Fin 2 → ℕ ↦ ∑ i : Fin 2, ω i) Bin(2, p)
        (Measure.pi fun _ : Fin 2 ↦ Ber((1 : ℕ), 0, p)) ∧
      HasSubgaussianMGF (fun ω : Fin 2 → ℕ ↦ ∑ i : Fin 2, ((ω i : ℝ) - 1 / 2))
        ((2 : ℝ≥0) * (1 / 4)) (Measure.pi fun _ : Fin 2 ↦ Ber((1 : ℕ), 0, p)) ∧
      Bin(2, p).real {k : ℕ | (1 : ℝ) ≤ |(k : ℝ) - (2 : ℝ) / 2|} = 1 / 2 ∧
      (0 : ℝ) < Bin(2, p).real {k : ℕ | (1 : ℝ) ≤ |(k : ℝ) - (2 : ℝ) / 2|} ∧
      Bin(2, p).real {k : ℕ | (1 : ℝ) ≤ |(k : ℝ) - (2 : ℝ) / 2|} <
        2 * Real.exp (-2 * (1 : ℝ) ^ 2 / (2 : ℝ)) ∧
      2 * Real.exp (-2 * (1 : ℝ) ^ 2 / (2 : ℝ)) < 1 := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hsum : HasLaw (fun ω : Fin 2 → ℕ ↦ ∑ i : Fin 2, ω i) Bin(2, p)
      (Measure.pi fun _ : Fin 2 ↦ Ber((1 : ℕ), 0, p)) := by
    simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin 2) p
  have hsg : HasSubgaussianMGF (fun ω : Fin 2 → ℕ ↦ ∑ i : Fin 2, ((ω i : ℝ) - 1 / 2))
      ((2 : ℝ≥0) * (1 / 4)) (Measure.pi fun _ : Fin 2 ↦ Ber((1 : ℕ), 0, p)) := by
    simpa [Finset.card_fin] using hasSubgaussianMGF_sum_natCast_sub_half_of_iIndepFun
      (iIndepFun_eval_pi_bernoulliMeasure (Fin 2) p)
      (s := Finset.univ) fun i _ ↦ hasLaw_eval_pi_bernoulliMeasure p i
  have hae : ∀ᵐ k ∂Bin(2, p), k ≤ 2 := ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(2, p)))
  have hcongr : ({k : ℕ | (1 : ℝ) ≤ |(k : ℝ) - (2 : ℝ) / 2|} : Set ℕ) =ᵐ[Bin(2, p)]
      ({0, 2} : Set ℕ) := by
    filter_upwards [hae] with k hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases k with _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · omega
  have hdisj : Disjoint ({0} : Set ℕ) {2} := by simp
  have hmass : Bin(2, p).real {k : ℕ | (1 : ℝ) ≤ |(k : ℝ) - (2 : ℝ) / 2|} = 1 / 2 := by
    rw [measureReal_congr hcongr, show ({0, 2} : Set ℕ) = {0} ∪ {2} from rfl,
      measureReal_union hdisj .of_discrete, binomial_real_zero, binomial_real_self]
    change (1 - (1 / 2 : ℝ)) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 / 2
    norm_num
  have hlt_exp : (1 / 2 : ℝ) < 2 * Real.exp (-2 * (1 : ℝ) ^ 2 / (2 : ℝ)) := by
    rw [show (-2 * (1 : ℝ) ^ 2 / (2 : ℝ)) = -1 by norm_num]
    linarith [Real.exp_neg_one_gt_d9]
  have hexp_lt_one : 2 * Real.exp (-2 * (1 : ℝ) ^ 2 / (2 : ℝ)) < 1 := by
    rw [show (-2 * (1 : ℝ) ^ 2 / (2 : ℝ)) = -1 by norm_num]
    linarith [Real.exp_neg_one_lt_half]
  refine ⟨p, rfl, inferInstance, inferInstance, hsum, hsg, hmass, ?_, ?_, hexp_lt_one⟩
  · rw [hmass]; norm_num
  · rwa [hmass]

/-- **Variance-proxy sharpness witness**: under `Ber((1 : ℝ), 0, 1/2)`, no variance proxy
`c < 1 / 4` can witness `HasSubgaussianMGF (fun x : ℝ ↦ x - 1 / 2) c`. -/
theorem not_hasSubgaussianMGF_bernoulli_sub_half_of_lt {c : ℝ≥0} (hc : c < (1 / 4 : ℝ≥0)) :
    ¬ HasSubgaussianMGF (fun x : ℝ ↦ x - 1 / 2) c
      Ber((1 : ℝ), 0, ⟨1 / 2, by norm_num⟩) := by
  intro hsub
  exact hc.not_ge (le_of_hasSubgaussianMGF_sub_half_of_hasLaw_bernoulli HasLaw.id hsub)

end Witnesses

end ProbabilityTheory
