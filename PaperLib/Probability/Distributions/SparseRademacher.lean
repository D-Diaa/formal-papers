module

public import PaperLib.Probability.Moments.SubWeibullMoments
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support

/-!
# Sparse Rademacher Distributions, Bernoulli-Rademacher Products, and Sub-Weibull Growth

This module develops the one-parameter sparse Rademacher family
`ProbabilityTheory.sparseRademacherMeasure ρ` on `ℝ`, assigning mass `ρ / 2` to `-1`, `1 - ρ` to
`0`, and `ρ / 2` to `1` for `ρ ∈ [0, 1]` (with `ρ = 0` recovering `Measure.dirac 0` and `ρ = 1`
recovering `TauCeti.Probability.rademacherMeasure`).

Specifically:
1. **Sparse Rademacher measure and normalization**: total definition
   `sparseRademacherMeasure`, unfolding formula, boundary identities (`ρ = 0` and `ρ = 1`),
   convex mixture relation to `TauCeti.Probability.rademacherMeasure`, finiteness, probability
   characterization `isProbabilityMeasure_sparseRademacherMeasure_iff`, symmetry under negation,
   singleton masses, and set evaluation.
2. **Support, almost-sure bounds, and uniqueness**: topological support across all parameter
   regimes, almost-sure membership in `{-1, 0, 1}` and bound `|x| ≤ 1`, Bochner integrability,
   `L^q` membership, and characterization of measures on `{-1, 0, 1}` by their atom masses.
3. **Moments, variance, CDF, transforms, and tail growth**: exact integration formula, raw power
   moments, absolute power and real-power moments, mean `0`, variance `ρ`, cumulative distribution
   function, MGF `1 + ρ * (Real.cosh t - 1)`, CGF, characteristic function, sub-Gaussian MGF
   bound with variance proxy `1`, and sub-Weibull moment growth `HasSubWeibullMoments` of scale
   `1` and every positive order `φ > 0`.
4. **Product realization and `HasLaw` transfer**: realization of `sparseRademacherMeasure p` as
   the product law `(bernoulliMeasure 1 0 ⟨p, hp⟩).prod TauCeti.Probability.rademacherMeasure`
   pushed forward along `(x, y) ↦ x * y`, independent-product random-variable realization, and
   `HasLaw` transfer lemmas.
5. **Non-vacuity and sharpness witnesses**: interior witness at `ρ = 1 / 2`, out-of-range
   witnesses `ρ = 2` and `ρ = -1`, and degenerate boundary witnesses `ρ = 0` and `ρ = 1`.

## Main declarations

* `ProbabilityTheory.sparseRademacherMeasure`, `ProbabilityTheory.sparseRademacherMeasure_def`,
  `ProbabilityTheory.sparseRademacherMeasure_zero`, `ProbabilityTheory.sparseRademacherMeasure_one`,
  `ProbabilityTheory.sparseRademacherMeasure_eq_smul_rademacherMeasure_add_dirac`.
* `ProbabilityTheory.sparseRademacherMeasure_univ`,
  `ProbabilityTheory.sparseRademacherMeasure_ne_zero`,
  `ProbabilityTheory.isProbabilityMeasure_sparseRademacherMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_sparseRademacherMeasure_iff`,
  `ProbabilityTheory.sparseRademacherMeasure_map_neg`,
  `ProbabilityTheory.sparseRademacherMeasure_singleton`,
  `ProbabilityTheory.sparseRademacherMeasure_apply`.
* `ProbabilityTheory.support_sparseRademacherMeasure`,
  `ProbabilityTheory.support_sparseRademacherMeasure_of_le_zero`,
  `ProbabilityTheory.support_sparseRademacherMeasure_of_one_le`,
  `ProbabilityTheory.support_sparseRademacherMeasure_eq_if`,
  `ProbabilityTheory.support_sparseRademacherMeasure_subset`,
  `ProbabilityTheory.ae_mem_triple_sparseRademacherMeasure`,
  `ProbabilityTheory.ae_abs_le_one_sparseRademacherMeasure`,
  `ProbabilityTheory.ae_pow_three_eq_id_sparseRademacherMeasure`,
  `ProbabilityTheory.integrable_sparseRademacherMeasure`,
  `ProbabilityTheory.memLp_id_sparseRademacherMeasure`,
  `ProbabilityTheory.eq_sparseRademacherMeasure`.
* `ProbabilityTheory.integral_sparseRademacherMeasure`,
  `ProbabilityTheory.integral_pow_sparseRademacherMeasure`,
  `ProbabilityTheory.integral_id_sparseRademacherMeasure`,
  `ProbabilityTheory.integral_abs_pow_sparseRademacherMeasure`,
  `ProbabilityTheory.integral_abs_rpow_sparseRademacherMeasure`,
  `ProbabilityTheory.variance_id_sparseRademacherMeasure`,
  `ProbabilityTheory.cdf_sparseRademacherMeasure`,
  `ProbabilityTheory.integrableExpSet_id_sparseRademacherMeasure`,
  `ProbabilityTheory.mgf_id_sparseRademacherMeasure`,
  `ProbabilityTheory.mgf_id_sparseRademacherMeasure_pos`,
  `ProbabilityTheory.cgf_id_sparseRademacherMeasure`,
  `ProbabilityTheory.charFun_sparseRademacherMeasure`,
  `ProbabilityTheory.hasSubgaussianMGF_id_sparseRademacherMeasure`,
  `ProbabilityTheory.hasSubWeibullMoments_id_sparseRademacherMeasure`.
* `ProbabilityTheory.prod_bernoulliMeasure_rademacherMeasure_map_mul`,
  `ProbabilityTheory.IndepFun.hasLaw_mul_bernoulli_rademacher`,
  `ProbabilityTheory.ae_mem_triple_of_hasLaw_sparseRademacherMeasure`,
  `ProbabilityTheory.ae_abs_le_one_of_hasLaw_sparseRademacherMeasure`,
  `ProbabilityTheory.integrable_of_hasLaw_sparseRademacherMeasure`,
  `ProbabilityTheory.integral_of_hasLaw_sparseRademacherMeasure`,
  `ProbabilityTheory.integral_pow_of_hasLaw_sparseRademacherMeasure`,
  `ProbabilityTheory.integral_abs_pow_of_hasLaw_sparseRademacherMeasure`,
  `ProbabilityTheory.variance_of_hasLaw_sparseRademacherMeasure`,
  `ProbabilityTheory.hasSubWeibullMoments_of_hasLaw_sparseRademacherMeasure`.
* `ProbabilityTheory.sparseRademacherMeasure_half_witness`,
  `ProbabilityTheory.not_isProbabilityMeasure_sparseRademacherMeasure_two`,
  `ProbabilityTheory.not_isProbabilityMeasure_sparseRademacherMeasure_neg_one`,
  `ProbabilityTheory.sparseRademacherMeasure_zero_boundary_witness`,
  `ProbabilityTheory.sparseRademacherMeasure_one_boundary_witness`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace ProbabilityTheory

/-! ### 1. Sparse Rademacher law: definition, normalization, and symmetry -/

/-- The sparse Rademacher measure on `ℝ` with sparsity parameter `ρ : ℝ`, assigning mass
`ENNReal.ofReal (ρ / 2)` to `-1`, `ENNReal.ofReal (1 - ρ)` to `0`, and
`ENNReal.ofReal (ρ / 2)` to `1`.

For `ρ ∈ [0, 1]`, this is a symmetric probability measure with mean `0` and variance `ρ`;
at `ρ = 0` it collapses to `Measure.dirac 0`, and at `ρ = 1` it recovers
`TauCeti.Probability.rademacherMeasure`. Outside `[0, 1]`, the total mass strictly exceeds `1`. -/
def sparseRademacherMeasure (ρ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (ρ / 2) • Measure.dirac (-1) +
    ENNReal.ofReal (1 - ρ) • Measure.dirac 0 +
    ENNReal.ofReal (ρ / 2) • Measure.dirac 1

/-- Definitional unfolding formula for `sparseRademacherMeasure ρ`. -/
theorem sparseRademacherMeasure_def (ρ : ℝ) :
    sparseRademacherMeasure ρ =
      ENNReal.ofReal (ρ / 2) • Measure.dirac (-1) +
        ENNReal.ofReal (1 - ρ) • Measure.dirac 0 +
        ENNReal.ofReal (ρ / 2) • Measure.dirac 1 := by
  rfl

/-- At `ρ = 0`, `sparseRademacherMeasure 0` collapses to the Dirac mass at `0`. -/
@[simp]
theorem sparseRademacherMeasure_zero :
    sparseRademacherMeasure 0 = Measure.dirac (0 : ℝ) := by
  rw [sparseRademacherMeasure_def]
  norm_num

/-- At `ρ = 1`, `sparseRademacherMeasure 1` coincides with `TauCeti.Probability.rademacherMeasure`.
-/
@[simp]
theorem sparseRademacherMeasure_one :
    sparseRademacherMeasure 1 = TauCeti.Probability.rademacherMeasure := by
  rw [sparseRademacherMeasure_def, TauCeti.Probability.rademacherMeasure_eq,
    ENNReal.smul_def, ENNReal.smul_def, ENNReal.coe_nnreal_eq]
  norm_num

/-- Decomposition of `sparseRademacherMeasure ρ` as a mixture of
`TauCeti.Probability.rademacherMeasure` and `Measure.dirac 0`. -/
theorem sparseRademacherMeasure_eq_smul_rademacherMeasure_add_dirac (ρ : ℝ) :
    sparseRademacherMeasure ρ =
      ENNReal.ofReal ρ • TauCeti.Probability.rademacherMeasure +
        ENNReal.ofReal (1 - ρ) • Measure.dirac 0 := by
  have hhalf_coe (m : Measure ℝ) :
      (1 / 2 : ℝ≥0) • m = ENNReal.ofReal (1 / 2 : ℝ) • m := by
    rw [ENNReal.smul_def, ENNReal.coe_nnreal_eq]
    norm_num
  rw [sparseRademacherMeasure_def, TauCeti.Probability.rademacherMeasure_eq, smul_add,
    hhalf_coe, hhalf_coe, smul_smul, smul_smul]
  have hhalf : ENNReal.ofReal ρ * ENNReal.ofReal (1 / 2 : ℝ) = ENNReal.ofReal (ρ / 2) := by
    rw [← ENNReal.ofReal_mul' (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    ring
  rw [hhalf]
  abel

/-- Every `sparseRademacherMeasure ρ` is a finite measure on `ℝ`. -/
instance isFiniteMeasure_sparseRademacherMeasure (ρ : ℝ) :
    IsFiniteMeasure (sparseRademacherMeasure ρ) := by
  rw [sparseRademacherMeasure_def]
  exact ⟨by
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩,
        ENNReal.ofReal_lt_top⟩⟩

/-- Total mass of `sparseRademacherMeasure ρ`. -/
theorem sparseRademacherMeasure_univ (ρ : ℝ) :
    sparseRademacherMeasure ρ Set.univ =
      ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (1 - ρ) + ENNReal.ofReal (ρ / 2) := by
  rw [sparseRademacherMeasure_def]
  simp

/-- `sparseRademacherMeasure ρ` is never the zero measure for any `ρ : ℝ`. -/
theorem sparseRademacherMeasure_ne_zero (ρ : ℝ) : sparseRademacherMeasure ρ ≠ 0 := by
  intro h0
  have huniv : sparseRademacherMeasure ρ Set.univ = 0 := by simp [h0]
  rw [sparseRademacherMeasure_univ] at huniv
  rcases add_eq_zero.mp huniv with ⟨h12, h3⟩
  rcases add_eq_zero.mp h12 with ⟨_, h2⟩
  rw [ENNReal.ofReal_eq_zero] at h2 h3
  linarith

/-- For `ρ ∈ [0, 1]`, `sparseRademacherMeasure ρ` is a probability measure. -/
theorem isProbabilityMeasure_sparseRademacherMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (sparseRademacherMeasure ρ) := by
  constructor
  rw [sparseRademacherMeasure_univ,
    ← ENNReal.ofReal_add (by linarith [hρ.1]) (by linarith [hρ.2]),
    ← ENNReal.ofReal_add (by linarith [hρ.1, hρ.2]) (by linarith [hρ.1]),
    show ρ / 2 + (1 - ρ) + ρ / 2 = 1 by ring, ENNReal.ofReal_one]

/-- `sparseRademacherMeasure ρ` is a probability measure if and only if `ρ ∈ [0, 1]`. -/
@[simp]
theorem isProbabilityMeasure_sparseRademacherMeasure_iff {ρ : ℝ} :
    IsProbabilityMeasure (sparseRademacherMeasure ρ) ↔ ρ ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · intro hprob
    have huniv : sparseRademacherMeasure ρ Set.univ = 1 := hprob.measure_univ
    rw [sparseRademacherMeasure_univ] at huniv
    by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · have hzero : ENNReal.ofReal (ρ / 2) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
      have hone : (1 : ℝ≥0∞) < ENNReal.ofReal (1 - ρ) := by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
        linarith
      rw [hzero, zero_add, add_zero] at huniv
      exact hone.ne' huniv
    · have hzero : ENNReal.ofReal (1 - ρ) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
      have hadd : ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) = ENNReal.ofReal ρ := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        ring
      have hone : (1 : ℝ≥0∞) < ENNReal.ofReal ρ := by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
        exact hgt
      rw [hzero, add_zero, hadd] at huniv
      exact hone.ne' huniv
  · exact isProbabilityMeasure_sparseRademacherMeasure

/-- `sparseRademacherMeasure ρ` is symmetric under negation `x ↦ -x` for every `ρ : ℝ`. -/
@[simp]
theorem sparseRademacherMeasure_map_neg (ρ : ℝ) :
    (sparseRademacherMeasure ρ).map (fun x : ℝ ↦ -x) = sparseRademacherMeasure ρ := by
  rw [sparseRademacherMeasure_def, Measure.map_add _ _ measurable_neg,
    Measure.map_add _ _ measurable_neg,
    Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg,
    Measure.map_dirac' measurable_neg]
  simp only [neg_neg, neg_zero]
  abel

/-- Singleton masses of `sparseRademacherMeasure ρ`. -/
@[simp, grind =]
theorem sparseRademacherMeasure_singleton (ρ x : ℝ) :
    sparseRademacherMeasure ρ {x} =
      if x = -1 then ENNReal.ofReal (ρ / 2)
      else if x = 0 then ENNReal.ofReal (1 - ρ)
      else if x = 1 then ENNReal.ofReal (ρ / 2)
      else 0 := by
  rw [sparseRademacherMeasure_def]
  simp only [add_apply, smul_apply, MeasurableSet.singleton, Measure.dirac_apply', smul_eq_mul]
  by_cases hneg : x = -1
  · subst x
    simp [show (-1 : ℝ) ≠ 1 by norm_num]
  · by_cases hzero : x = 0
    · subst x
      simp [show (0 : ℝ) ≠ -1 by norm_num]
    · by_cases hpos : x = 1
      · subst x
        simp [show (1 : ℝ) ≠ -1 by norm_num, show (1 : ℝ) ≠ 0 by norm_num]
      · simp [hneg, hzero, hpos]

/-- Mass assigned by `sparseRademacherMeasure ρ` to `{-1}`. -/
theorem sparseRademacherMeasure_singleton_neg_one (ρ : ℝ) :
    sparseRademacherMeasure ρ {(-1 : ℝ)} = ENNReal.ofReal (ρ / 2) := by
  simp

/-- Mass assigned by `sparseRademacherMeasure ρ` to `{0}`. -/
theorem sparseRademacherMeasure_singleton_zero (ρ : ℝ) :
    sparseRademacherMeasure ρ {(0 : ℝ)} = ENNReal.ofReal (1 - ρ) := by
  simp [show (0 : ℝ) ≠ -1 by norm_num]

/-- Mass assigned by `sparseRademacherMeasure ρ` to `{1}`. -/
theorem sparseRademacherMeasure_singleton_one (ρ : ℝ) :
    sparseRademacherMeasure ρ {(1 : ℝ)} = ENNReal.ofReal (ρ / 2) := by
  simp [show (1 : ℝ) ≠ -1 by norm_num, show (1 : ℝ) ≠ 0 by norm_num]

/-- Evaluation of `sparseRademacherMeasure ρ` on an arbitrary measurable set `s`. -/
theorem sparseRademacherMeasure_apply (ρ : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    [DecidablePred (· ∈ s)] :
    sparseRademacherMeasure ρ s =
      (if (-1 : ℝ) ∈ s then ENNReal.ofReal (ρ / 2) else 0) +
        (if (0 : ℝ) ∈ s then ENNReal.ofReal (1 - ρ) else 0) +
        (if (1 : ℝ) ∈ s then ENNReal.ofReal (ρ / 2) else 0) := by
  rw [sparseRademacherMeasure_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases hm1 : (-1 : ℝ) ∈ s <;> by_cases hz : (0 : ℝ) ∈ s <;>
    by_cases hp1 : (1 : ℝ) ∈ s <;> simp [hm1, hz, hp1]

/-! ### 2. Support, almost-everywhere bounds, integrability, and uniqueness -/

/-- For `ρ ∈ (0, 1)`, the topological support of `sparseRademacherMeasure ρ` is `{-1, 0, 1}`. -/
theorem support_sparseRademacherMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    (sparseRademacherMeasure ρ).support = {(-1 : ℝ), 0, 1} := by
  have h1 : ENNReal.ofReal (ρ / 2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith [hρ.1])
  have h2 : ENNReal.ofReal (1 - ρ) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith [hρ.2])
  rw [sparseRademacherMeasure_def, Measure.support_add, Measure.support_add,
    Measure.support_smul_measure _ _ h1, Measure.support_smul_measure _ _ h2,
    Measure.support_smul_measure _ _ h1, Measure.support_dirac, Measure.support_dirac,
    Measure.support_dirac, closure_singleton, closure_singleton, closure_singleton]
  ext x
  simp
  tauto

/-- For `ρ ≤ 0`, the topological support of `sparseRademacherMeasure ρ` is `{0}`. -/
theorem support_sparseRademacherMeasure_of_le_zero {ρ : ℝ} (hρ : ρ ≤ 0) :
    (sparseRademacherMeasure ρ).support = {(0 : ℝ)} := by
  have h1 : ENNReal.ofReal (ρ / 2) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
  have h2 : ENNReal.ofReal (1 - ρ) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  rw [sparseRademacherMeasure_def]
  simp_rw [h1, zero_smul]
  rw [zero_add, add_zero, Measure.support_smul_measure _ _ h2, Measure.support_dirac,
    closure_singleton]

/-- For `1 ≤ ρ`, the topological support of `sparseRademacherMeasure ρ` is `{-1, 1}`. -/
theorem support_sparseRademacherMeasure_of_one_le {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (sparseRademacherMeasure ρ).support = {(-1 : ℝ), 1} := by
  have h1 : ENNReal.ofReal (ρ / 2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have h2 : ENNReal.ofReal (1 - ρ) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
  rw [sparseRademacherMeasure_def, h2, zero_smul, add_zero, Measure.support_add,
    Measure.support_smul_measure _ _ h1, Measure.support_smul_measure _ _ h1,
    Measure.support_dirac, Measure.support_dirac, closure_singleton, closure_singleton]
  ext x
  simp
  tauto

/-- Complete piecewise formula for the topological support of `sparseRademacherMeasure ρ`. -/
@[simp]
theorem support_sparseRademacherMeasure_eq_if (ρ : ℝ) :
    (sparseRademacherMeasure ρ).support =
      if ρ ≤ 0 then {(0 : ℝ)}
      else if 1 ≤ ρ then {(-1 : ℝ), 1}
      else {(-1 : ℝ), 0, 1} := by
  split_ifs with hle hge
  · exact support_sparseRademacherMeasure_of_le_zero hle
  · exact support_sparseRademacherMeasure_of_one_le hge
  · exact support_sparseRademacherMeasure ⟨lt_of_not_ge hle, lt_of_not_ge hge⟩

/-- For every `ρ : ℝ`, the topological support of `sparseRademacherMeasure ρ` is contained in
`{-1, 0, 1}`. -/
theorem support_sparseRademacherMeasure_subset (ρ : ℝ) :
    (sparseRademacherMeasure ρ).support ⊆ {(-1 : ℝ), 0, 1} := by
  rw [support_sparseRademacherMeasure_eq_if]
  split_ifs <;> intro x hx <;> simp at hx ⊢ <;> tauto

/-- A sample from `sparseRademacherMeasure ρ` lies in `{-1, 0, 1}` almost everywhere. -/
theorem ae_mem_triple_sparseRademacherMeasure (ρ : ℝ) :
    ∀ᵐ x ∂sparseRademacherMeasure ρ, x ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) := by
  rw [ae_iff, sparseRademacherMeasure_def]
  simp

/-- Almost everywhere under `sparseRademacherMeasure ρ`, `|x| ≤ 1`. -/
theorem ae_abs_le_one_sparseRademacherMeasure (ρ : ℝ) :
    ∀ᵐ x ∂sparseRademacherMeasure ρ, |x| ≤ 1 := by
  filter_upwards [ae_mem_triple_sparseRademacherMeasure ρ] with x hx
  rcases hx with rfl | rfl | rfl <;> norm_num

/-- Almost everywhere under `sparseRademacherMeasure ρ`, `x ^ 3 = x`. -/
theorem ae_pow_three_eq_id_sparseRademacherMeasure (ρ : ℝ) :
    ∀ᵐ x ∂sparseRademacherMeasure ρ, x ^ 3 = x := by
  filter_upwards [ae_mem_triple_sparseRademacherMeasure ρ] with x hx
  rcases hx with rfl | rfl | rfl <;> norm_num

/-- Every function into a normed additive commutative group is integrable under
`sparseRademacherMeasure ρ`. -/
@[simp]
theorem integrable_sparseRademacherMeasure {E : Type*} [NormedAddCommGroup E]
    (ρ : ℝ) (f : ℝ → E) :
    Integrable f (sparseRademacherMeasure ρ) := by
  rw [sparseRademacherMeasure_def]
  exact (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)

/-- The identity map belongs to `L^q` under `sparseRademacherMeasure ρ` for every `q`. -/
theorem memLp_id_sparseRademacherMeasure (ρ : ℝ) (q : ℝ≥0∞) :
    MemLp (id : ℝ → ℝ) q (sparseRademacherMeasure ρ) := by
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [ae_abs_le_one_sparseRademacherMeasure ρ] with x hx
  simpa [Real.norm_eq_abs] using hx

/-- Uniqueness criterion: any measure `ν` on `ℝ` carried almost everywhere by `{-1, 0, 1}` with
the same singleton masses at `-1`, `0`, and `1` as `sparseRademacherMeasure ρ` equals
`sparseRademacherMeasure ρ`. -/
theorem eq_sparseRademacherMeasure {ν : Measure ℝ} {ρ : ℝ}
    (hsupp : ∀ᵐ x ∂ν, x ∈ ({(-1 : ℝ), 0, 1} : Set ℝ))
    (hneg : ν {(-1 : ℝ)} = ENNReal.ofReal (ρ / 2))
    (hzero : ν {(0 : ℝ)} = ENNReal.ofReal (1 - ρ))
    (hpos : ν {(1 : ℝ)} = ENNReal.ofReal (ρ / 2)) :
    ν = sparseRademacherMeasure ρ := by
  classical
  ext s hs
  have hs_ν : s =ᵐ[ν] s ∩ ({(-1 : ℝ), 0, 1} : Set ℝ) := by
    filter_upwards [hsupp] with x hx
    simp [hx]
  have hs_sprad : s =ᵐ[sparseRademacherMeasure ρ] s ∩ ({(-1 : ℝ), 0, 1} : Set ℝ) := by
    filter_upwards [ae_mem_triple_sparseRademacherMeasure ρ] with x hx
    simp [hx]
  rw [measure_congr hs_ν, measure_congr hs_sprad]
  have hinter : s ∩ ({(-1 : ℝ), 0, 1} : Set ℝ) =
      (if (-1 : ℝ) ∈ s then {(-1 : ℝ)} else (∅ : Set ℝ)) ∪
        ((if (0 : ℝ) ∈ s then {(0 : ℝ)} else (∅ : Set ℝ)) ∪
          (if (1 : ℝ) ∈ s then {(1 : ℝ)} else (∅ : Set ℝ))) := by
    ext x
    by_cases hm1 : (-1 : ℝ) ∈ s <;> by_cases hz : (0 : ℝ) ∈ s <;>
      by_cases hp1 : (1 : ℝ) ∈ s
    all_goals
      simp only [hm1, hz, hp1, ↓reduceIte, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_union, Set.mem_empty_iff_false, or_false, false_or]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl⟩ <;> simp_all
      · intro hx
        rcases hx with rfl | rfl | rfl <;> simp_all
  have hdisj01 : Disjoint (if (0 : ℝ) ∈ s then {(0 : ℝ)} else (∅ : Set ℝ))
      (if (1 : ℝ) ∈ s then {(1 : ℝ)} else (∅ : Set ℝ)) := by
    by_cases hz : (0 : ℝ) ∈ s <;> by_cases hp1 : (1 : ℝ) ∈ s <;> simp [hz, hp1]
  have hdisj_neg : Disjoint (if (-1 : ℝ) ∈ s then {(-1 : ℝ)} else (∅ : Set ℝ))
      ((if (0 : ℝ) ∈ s then {(0 : ℝ)} else (∅ : Set ℝ)) ∪
        (if (1 : ℝ) ∈ s then {(1 : ℝ)} else (∅ : Set ℝ))) := by
    by_cases hm1 : (-1 : ℝ) ∈ s <;> by_cases hz : (0 : ℝ) ∈ s <;>
      by_cases hp1 : (1 : ℝ) ∈ s <;>
      simp [hm1, hz, hp1, show (-1 : ℝ) ≠ 0 by norm_num, show (-1 : ℝ) ≠ 1 by norm_num]
  have hm0 : MeasurableSet (if (0 : ℝ) ∈ s then {(0 : ℝ)} else (∅ : Set ℝ)) := by
    split_ifs <;> simp
  have hm1 : MeasurableSet (if (1 : ℝ) ∈ s then {(1 : ℝ)} else (∅ : Set ℝ)) := by
    split_ifs <;> simp
  rw [hinter, measure_union hdisj_neg (hm0.union hm1), measure_union hdisj01 hm1,
    measure_union hdisj_neg (hm0.union hm1), measure_union hdisj01 hm1]
  have hneg' : ν (if (-1 : ℝ) ∈ s then {(-1 : ℝ)} else (∅ : Set ℝ)) =
      sparseRademacherMeasure ρ (if (-1 : ℝ) ∈ s then {(-1 : ℝ)} else (∅ : Set ℝ)) := by
    split_ifs <;> simp [hneg]
  have hzero' : ν (if (0 : ℝ) ∈ s then {(0 : ℝ)} else (∅ : Set ℝ)) =
      sparseRademacherMeasure ρ (if (0 : ℝ) ∈ s then {(0 : ℝ)} else (∅ : Set ℝ)) := by
    split_ifs <;> simp [hzero, show (0 : ℝ) ≠ -1 by norm_num]
  have hpos' : ν (if (1 : ℝ) ∈ s then {(1 : ℝ)} else (∅ : Set ℝ)) =
      sparseRademacherMeasure ρ (if (1 : ℝ) ∈ s then {(1 : ℝ)} else (∅ : Set ℝ)) := by
    split_ifs <;> simp [hpos, show (1 : ℝ) ≠ -1 by norm_num, show (1 : ℝ) ≠ 0 by norm_num]
  rw [hneg', hzero', hpos']

/-! ### 3. Integration, moments, variance, CDF, transforms, and tail growth -/

/-- Integration against `sparseRademacherMeasure ρ` for `ρ ∈ [0, 1]`. -/
theorem integral_sparseRademacherMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (f : ℝ → E) :
    ∫ x, f x ∂sparseRademacherMeasure ρ =
      (ρ / 2) • f (-1) + (1 - ρ) • f 0 + (ρ / 2) • f 1 := by
  have hi1 : Integrable f (ENNReal.ofReal (ρ / 2) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have hi2 : Integrable f (ENNReal.ofReal (1 - ρ) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have hi3 : Integrable f (ENNReal.ofReal (ρ / 2) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  rw [sparseRademacherMeasure_def, integral_add_measure (hi1.add_measure hi2) hi3,
    integral_add_measure hi1 hi2]
  simp only [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (by linarith [hρ.1] : 0 ≤ ρ / 2),
    ENNReal.toReal_ofReal (by linarith [hρ.2] : 0 ≤ 1 - ρ)]

/-- Natural power moments of `sparseRademacherMeasure ρ` for `ρ ∈ [0, 1]`: `1` at `m = 0`,
`ρ` for positive even `m`, and `0` for odd `m`. -/
@[simp]
theorem integral_pow_sparseRademacherMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    ∫ x : ℝ, x ^ m ∂sparseRademacherMeasure ρ =
      if m = 0 then 1 else if Even m then ρ else 0 := by
  rw [integral_sparseRademacherMeasure hρ]
  cases m with
  | zero =>
    simp only [↓reduceIte, pow_zero, smul_eq_mul, mul_one]
    ring
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_pow (Nat.succ_ne_zero k),
      smul_eq_mul, one_pow, mul_one, neg_one_pow_eq_ite]
    split_ifs <;> ring

/-- Mean of `sparseRademacherMeasure ρ` for `ρ ∈ [0, 1]`: `∫ x, x ∂sparseRademacherMeasure ρ = 0`.
-/
@[simp]
theorem integral_id_sparseRademacherMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, x ∂sparseRademacherMeasure ρ = 0 := by
  simpa using integral_pow_sparseRademacherMeasure hρ 1

/-- Natural absolute moments of `sparseRademacherMeasure ρ` for `ρ ∈ [0, 1]`: `1` at `m = 0` and
`ρ` for `m ≥ 1`. -/
@[simp]
theorem integral_abs_pow_sparseRademacherMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    ∫ x : ℝ, |x| ^ m ∂sparseRademacherMeasure ρ = if m = 0 then 1 else ρ := by
  rw [integral_sparseRademacherMeasure hρ]
  cases m with
  | zero =>
    simp only [↓reduceIte, pow_zero, smul_eq_mul, mul_one]
    ring
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, abs_zero, zero_pow (Nat.succ_ne_zero k),
      smul_eq_mul, abs_neg, abs_one, one_pow, mul_one]
    ring

/-- Real-power absolute moments of `sparseRademacherMeasure ρ` for `ρ ∈ [0, 1]` and `0 < p`. -/
theorem integral_abs_rpow_sparseRademacherMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    {p : ℝ} (hp : 0 < p) :
    ∫ x : ℝ, |x| ^ p ∂sparseRademacherMeasure ρ = ρ := by
  rw [integral_sparseRademacherMeasure hρ]
  simp only [abs_zero, Real.zero_rpow hp.ne', smul_eq_mul, abs_neg, abs_one,
    Real.one_rpow, mul_one]
  ring

/-- Variance of `sparseRademacherMeasure ρ` for `ρ ∈ [0, 1]`:
`Var[id; sparseRademacherMeasure ρ] = ρ`. -/
@[simp]
theorem variance_id_sparseRademacherMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    Var[id; sparseRademacherMeasure ρ] = ρ := by
  rw [variance_eq_integral aemeasurable_id]
  simp only [id_eq, integral_id_sparseRademacherMeasure hρ, sub_zero]
  rw [integral_pow_sparseRademacherMeasure hρ 2]
  simp

/-- Closed-form cumulative distribution function of `sparseRademacherMeasure ρ` for
`ρ ∈ [0, 1]`. -/
@[simp]
theorem cdf_sparseRademacherMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    cdf (sparseRademacherMeasure ρ) x =
      if x < -1 then 0 else if x < 0 then ρ / 2 else if x < 1 then 1 - ρ / 2 else 1 := by
  classical
  let _ : IsProbabilityMeasure (sparseRademacherMeasure ρ) :=
    isProbabilityMeasure_sparseRademacherMeasure hρ
  rw [cdf_eq_real, measureReal_def, sparseRademacherMeasure_apply ρ measurableSet_Iic]
  have hnn1 : 0 ≤ ρ / 2 := by linarith [hρ.1]
  have hnn2 : 0 ≤ 1 - ρ := by linarith [hρ.2]
  by_cases h1 : x < -1
  · have hm1 : (-1 : ℝ) ∉ Set.Iic x := by simp [h1]
    have hz : (0 : ℝ) ∉ Set.Iic x := by simp only [Set.mem_Iic, not_le]; linarith
    have hp1 : (1 : ℝ) ∉ Set.Iic x := by simp only [Set.mem_Iic, not_le]; linarith
    simp [h1, hm1, hz, hp1]
  · have hm1 : (-1 : ℝ) ∈ Set.Iic x := by simp [le_of_not_gt h1]
    by_cases h2 : x < 0
    · have hz : (0 : ℝ) ∉ Set.Iic x := by simp [h2]
      have hp1 : (1 : ℝ) ∉ Set.Iic x := by simp only [Set.mem_Iic, not_le]; linarith
      simp [h1, h2, hm1, hz, hp1, ENNReal.toReal_ofReal hnn1]
    · have hz : (0 : ℝ) ∈ Set.Iic x := by simp [le_of_not_gt h2]
      by_cases h3 : x < 1
      · have hp1 : (1 : ℝ) ∉ Set.Iic x := by simp [h3]
        simp only [h1, h2, h3, ↓reduceIte, hm1, hz, hp1, add_zero]
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2]
        ring
      · have hp1 : (1 : ℝ) ∈ Set.Iic x := by simp [le_of_not_gt h3]
        have hsum : ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (1 - ρ) +
            ENNReal.ofReal (ρ / 2) = 1 := by
          rw [← sparseRademacherMeasure_univ]
          exact (isProbabilityMeasure_sparseRademacherMeasure hρ).measure_univ
        simp [h1, h2, h3, hm1, hz, hp1, hsum]

/-- Exponential integrability domain of `sparseRademacherMeasure ρ` is all of `ℝ`. -/
@[simp]
theorem integrableExpSet_id_sparseRademacherMeasure (ρ : ℝ) :
    integrableExpSet id (sparseRademacherMeasure ρ) = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true, id_eq]
  exact integrable_sparseRademacherMeasure ρ _

/-- Moment-generating function of `sparseRademacherMeasure ρ` for `ρ ∈ [0, 1]`. -/
@[simp]
theorem mgf_id_sparseRademacherMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf id (sparseRademacherMeasure ρ) t = 1 + ρ * (Real.cosh t - 1) := by
  rw [mgf, integral_sparseRademacherMeasure hρ, Real.cosh_eq]
  simp only [id_eq, smul_eq_mul, mul_neg_one, mul_zero, Real.exp_zero, mul_one]
  ring

/-- The moment-generating function of `sparseRademacherMeasure ρ` is strictly positive for
`ρ ∈ [0, 1]`. -/
theorem mgf_id_sparseRademacherMeasure_pos {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    0 < mgf id (sparseRademacherMeasure ρ) t := by
  rw [mgf_id_sparseRademacherMeasure hρ]
  have h1cosh : 1 ≤ Real.cosh t := by
    linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t), Real.cosh_eq t]
  have hcosh : 0 ≤ Real.cosh t - 1 := sub_nonneg.mpr h1cosh
  linarith [mul_nonneg hρ.1 hcosh]

/-- Cumulant-generating function of `sparseRademacherMeasure ρ` for `ρ ∈ [0, 1]`. -/
@[simp]
theorem cgf_id_sparseRademacherMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    cgf id (sparseRademacherMeasure ρ) t = Real.log (1 + ρ * (Real.cosh t - 1)) := by
  rw [cgf, mgf_id_sparseRademacherMeasure hρ]

/-- Characteristic function of `sparseRademacherMeasure ρ` for `ρ ∈ [0, 1]`. -/
@[simp]
theorem charFun_sparseRademacherMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    charFun (sparseRademacherMeasure ρ) t = ((1 + ρ * (Real.cos t - 1) : ℝ) : ℂ) := by
  rw [charFun_apply_real, integral_sparseRademacherMeasure hρ]
  have hm1 : Complex.exp (↑t * ↑(-1 : ℝ) * Complex.I) =
      Complex.cos t - Complex.sin t * Complex.I := by
    rw [show (↑t * ↑(-1 : ℝ) * Complex.I : ℂ) = ↑(-t) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    ring
  have hp1 : Complex.exp (↑t * ↑(1 : ℝ) * Complex.I) =
      Complex.cos t + Complex.sin t * Complex.I := by
    rw [show (↑t * ↑(1 : ℝ) * Complex.I : ℂ) = ↑t * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
  have h0 : Complex.exp (↑t * ↑(0 : ℝ) * Complex.I) = 1 := by simp
  rw [hm1, hp1, h0, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- For `ρ ∈ [0, 1]`, the identity map under `sparseRademacherMeasure ρ` has sub-Gaussian MGF
with variance proxy `1`. -/
theorem hasSubgaussianMGF_id_sparseRademacherMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    HasSubgaussianMGF id 1 (sparseRademacherMeasure ρ) where
  integrable_exp_mul _ := integrable_sparseRademacherMeasure ρ _
  mgf_le t := by
    rw [mgf_id_sparseRademacherMeasure hρ]
    have h1cosh : 1 ≤ Real.cosh t := by
      linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t), Real.cosh_eq t]
    have hcosh : 0 ≤ Real.cosh t - 1 := sub_nonneg.mpr h1cosh
    have hle : 1 + ρ * (Real.cosh t - 1) ≤ Real.cosh t := by
      linarith [mul_le_of_le_one_left hcosh hρ.2]
    exact hle.trans (by simpa using Real.cosh_le_exp_half_sq t)

/-- For `ρ ∈ [0, 1]` and every order `φ > 0`, the identity map under `sparseRademacherMeasure ρ`
has sub-Weibull moments of scale `1` and order `φ`. -/
theorem hasSubWeibullMoments_id_sparseRademacherMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    {φ : ℝ} (hφ : 0 < φ) :
    HasSubWeibullMoments id (sparseRademacherMeasure ρ) 1 φ :=
  HasSubWeibullMoments.of_ae_abs_le
    (isProbabilityMeasure_sparseRademacherMeasure hρ).measure_univ.le
    measurable_id.aemeasurable zero_lt_one hφ
    (ae_abs_le_one_sparseRademacherMeasure ρ)

/-! ### 4. Product realization (`Bernoulli * Rademacher`) and `HasLaw` transfer lemmas -/

/-- **Bernoulli–Rademacher product realization:** for `p ∈ [0, 1]`, pushing the product measure
`bernoulliMeasure 1 0 ⟨p, hp⟩ ×ˢ TauCeti.Probability.rademacherMeasure` forward along
`(x, y) ↦ x * y` yields `sparseRademacherMeasure p`. -/
theorem prod_bernoulliMeasure_rademacherMeasure_map_mul {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ((ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨p, hp⟩).prod
      TauCeti.Probability.rademacherMeasure).map (fun x : ℝ × ℝ ↦ x.1 * x.2) =
      sparseRademacherMeasure p := by
  let q : unitInterval := ⟨p, hp⟩
  have hber : ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) q =
      ENNReal.ofReal p • Measure.dirac (1 : ℝ) +
        ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) := by
    rw [bernoulliMeasure_def, ENNReal.smul_def, ENNReal.smul_def,
      ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq]
    simp [q]
  have hrad : TauCeti.Probability.rademacherMeasure =
      ENNReal.ofReal (1 / 2) • Measure.dirac (-1 : ℝ) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ) := by
    rw [TauCeti.Probability.rademacherMeasure_eq, ENNReal.smul_def, ENNReal.smul_def,
      ENNReal.coe_nnreal_eq]
    norm_num
  have hmul : Measurable (fun x : ℝ × ℝ ↦ x.1 * x.2) := measurable_fst.mul measurable_snd
  have hp_half : ENNReal.ofReal p * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (p / 2) := by
    rw [← ENNReal.ofReal_mul hp.1]
    congr 1
    ring
  have h1p_half : ENNReal.ofReal (1 - p) * ENNReal.ofReal (1 / 2) +
      ENNReal.ofReal (1 - p) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 - p) := by
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hp.2),
      ← ENNReal.ofReal_add (by linarith [hp.2]) (by linarith [hp.2])]
    congr 1
    ring
  rw [show (⟨p, hp⟩ : unitInterval) = q by rfl, hber, hrad, Measure.add_prod,
    Measure.prod_add, Measure.prod_add, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.prod_smul_left, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_smul_right, Measure.prod_smul_right, Measure.prod_smul_right,
    Measure.dirac_prod_dirac, Measure.dirac_prod_dirac, Measure.dirac_prod_dirac,
    Measure.dirac_prod_dirac]
  simp only [Measure.map_add _ _ hmul, Measure.map_smul _ hmul.aemeasurable,
    Measure.map_dirac' hmul]
  simp only [one_mul, zero_mul, smul_smul, hp_half]
  rw [← add_smul, h1p_half, sparseRademacherMeasure_def]
  abel

/-- If `B ∼ bernoulliMeasure 1 0 ⟨p, hp⟩` and `ε ∼ TauCeti.Probability.rademacherMeasure` are
independent random variables, then `B * ε` has law `sparseRademacherMeasure p`. -/
theorem IndepFun.hasLaw_mul_bernoulli_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B ε : Ω → ℝ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hB : HasLaw B (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨p, hp⟩) P)
    (hε : HasLaw ε TauCeti.Probability.rademacherMeasure P) (hBε : B ⟂ᵢ[P] ε) :
    HasLaw (fun ω ↦ B ω * ε ω) (sparseRademacherMeasure p) P := by
  have : IsFiniteMeasure P := hB.isFiniteMeasure
  have hprod : HasLaw (fun ω ↦ (B ω, ε ω))
      ((ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨p, hp⟩).prod
        TauCeti.Probability.rademacherMeasure) P := by
    refine ⟨hB.aemeasurable.prodMk hε.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hε.aemeasurable).mp hBε,
      hB.map_eq, hε.map_eq]
  have hmap : HasLaw (fun x : ℝ × ℝ ↦ x.1 * x.2) (sparseRademacherMeasure p)
      ((ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨p, hp⟩).prod
        TauCeti.Probability.rademacherMeasure) :=
    ⟨(measurable_fst.mul measurable_snd).aemeasurable,
      prod_bernoulliMeasure_rademacherMeasure_map_mul hp⟩
  exact hmap.fun_comp hprod

section HasLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {ρ : ℝ}

/-- A random variable with law `sparseRademacherMeasure ρ` takes values in `{-1, 0, 1}` almost
surely. -/
theorem ae_mem_triple_of_hasLaw_sparseRademacherMeasure
    (hX : HasLaw X (sparseRademacherMeasure ρ) P) :
    ∀ᵐ ω ∂P, X ω ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) := by
  have hset : MeasurableSet ({(-1 : ℝ), 0, 1} : Set ℝ) :=
    (measurableSet_singleton (-1)).union
      ((measurableSet_singleton 0).union (measurableSet_singleton 1))
  have hae : ∀ᵐ x ∂P.map X, x ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) := by
    rw [hX.map_eq]
    exact ae_mem_triple_sparseRademacherMeasure ρ
  exact (ae_map_iff hX.aemeasurable hset).1 hae

/-- A random variable with law `sparseRademacherMeasure ρ` satisfies `|X ω| ≤ 1` almost surely. -/
theorem ae_abs_le_one_of_hasLaw_sparseRademacherMeasure
    (hX : HasLaw X (sparseRademacherMeasure ρ) P) :
    ∀ᵐ ω ∂P, |X ω| ≤ 1 := by
  filter_upwards [ae_mem_triple_of_hasLaw_sparseRademacherMeasure hX] with ω hω
  rcases hω with h | h | h <;> rw [h] <;> norm_num

/-- A random variable with law `sparseRademacherMeasure ρ` is Bochner integrable. -/
theorem integrable_of_hasLaw_sparseRademacherMeasure
    (hX : HasLaw X (sparseRademacherMeasure ρ) P) :
    Integrable X P :=
  hX.integrable (integrable_sparseRademacherMeasure ρ (id : ℝ → ℝ))

/-- Expectation of a random variable with law `sparseRademacherMeasure ρ` (`ρ ∈ [0, 1]`). -/
theorem integral_of_hasLaw_sparseRademacherMeasure (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hX : HasLaw X (sparseRademacherMeasure ρ) P) :
    P[X] = 0 := by
  rw [hX.integral_eq, integral_id_sparseRademacherMeasure hρ]

/-- Raw natural power moments of a random variable with law `sparseRademacherMeasure ρ`
(`ρ ∈ [0, 1]`). -/
theorem integral_pow_of_hasLaw_sparseRademacherMeasure (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hX : HasLaw X (sparseRademacherMeasure ρ) P) (m : ℕ) :
    P[fun ω ↦ X ω ^ m] = if m = 0 then 1 else if Even m then ρ else 0 := by
  rw [← Function.comp_def (fun x : ℝ ↦ x ^ m) X,
    hX.integral_comp ((continuous_pow m).measurable.aestronglyMeasurable),
    integral_pow_sparseRademacherMeasure hρ m]

/-- Absolute natural power moments of a random variable with law `sparseRademacherMeasure ρ`
(`ρ ∈ [0, 1]`). -/
theorem integral_abs_pow_of_hasLaw_sparseRademacherMeasure (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hX : HasLaw X (sparseRademacherMeasure ρ) P) (m : ℕ) :
    P[fun ω ↦ |X ω| ^ m] = if m = 0 then 1 else ρ := by
  rw [← Function.comp_def (fun x : ℝ ↦ |x| ^ m) X,
    hX.integral_comp ((continuous_abs.measurable.pow_const m).aestronglyMeasurable),
    integral_abs_pow_sparseRademacherMeasure hρ m]

/-- Variance of a random variable with law `sparseRademacherMeasure ρ` (`ρ ∈ [0, 1]`). -/
theorem variance_of_hasLaw_sparseRademacherMeasure (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hX : HasLaw X (sparseRademacherMeasure ρ) P) :
    Var[X; P] = ρ := by
  rw [hX.variance_eq, variance_id_sparseRademacherMeasure hρ]

/-- Any random variable with law `sparseRademacherMeasure ρ` (`ρ ∈ [0, 1]`) has sub-Weibull
moments of scale `1` and every positive order `φ > 0`. -/
theorem hasSubWeibullMoments_of_hasLaw_sparseRademacherMeasure
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hX : HasLaw X (sparseRademacherMeasure ρ) P)
    {φ : ℝ} (hφ : 0 < φ) :
    HasSubWeibullMoments X P 1 φ := by
  have : IsProbabilityMeasure P := by
    have _ : IsProbabilityMeasure (sparseRademacherMeasure ρ) :=
      isProbabilityMeasure_sparseRademacherMeasure hρ
    exact hX.isProbabilityMeasure
  exact HasSubWeibullMoments.of_ae_abs_le measure_univ.le hX.aemeasurable zero_lt_one hφ
    (ae_abs_le_one_of_hasLaw_sparseRademacherMeasure hX)

end HasLaw

/-! ### 5. Non-vacuity and boundary sharpness witnesses -/

/-- Positive non-vacuity witness at `ρ = 1 / 2`: `sparseRademacherMeasure (1 / 2)` is a
probability measure with mean `0`, second moment `1 / 2`, variance `1 / 2`, reflection symmetry,
support `{-1, 0, 1}`, and sub-Weibull moments `(K = 1, φ = 2)`. -/
theorem sparseRademacherMeasure_half_witness :
    IsProbabilityMeasure (sparseRademacherMeasure (1 / 2)) ∧
      (∫ x, x ∂sparseRademacherMeasure (1 / 2) = 0) ∧
      (∫ x : ℝ, x ^ 2 ∂sparseRademacherMeasure (1 / 2) = 1 / 2) ∧
      (Var[id; sparseRademacherMeasure (1 / 2)] = 1 / 2) ∧
      ((sparseRademacherMeasure (1 / 2)).map (fun x : ℝ ↦ -x) =
        sparseRademacherMeasure (1 / 2)) ∧
      ((sparseRademacherMeasure (1 / 2)).support = {(-1 : ℝ), 0, 1}) ∧
      HasSubWeibullMoments id (sparseRademacherMeasure (1 / 2)) 1 2 := by
  have hρ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hρ_open : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨isProbabilityMeasure_sparseRademacherMeasure hρ,
    integral_id_sparseRademacherMeasure hρ, ?_,
    variance_id_sparseRademacherMeasure hρ,
    sparseRademacherMeasure_map_neg (1 / 2),
    support_sparseRademacherMeasure hρ_open,
    hasSubWeibullMoments_id_sparseRademacherMeasure hρ (by norm_num)⟩
  rw [integral_pow_sparseRademacherMeasure hρ 2]
  simp

/-- Sharpness witness above `1`: at `ρ = 2`, `sparseRademacherMeasure 2` fails to be a
probability measure. -/
theorem not_isProbabilityMeasure_sparseRademacherMeasure_two :
    ¬ IsProbabilityMeasure (sparseRademacherMeasure 2) := by
  simp

/-- Sharpness witness below `0`: at `ρ = -1`, `sparseRademacherMeasure (-1)` fails to be a
probability measure. -/
theorem not_isProbabilityMeasure_sparseRademacherMeasure_neg_one :
    ¬ IsProbabilityMeasure (sparseRademacherMeasure (-1)) := by
  simp

/-- Degenerate boundary witness at `ρ = 0`: `sparseRademacherMeasure 0` collapses to
`Measure.dirac 0`, has variance `0`, and has support `{0} ≠ {-1, 0, 1}`. -/
theorem sparseRademacherMeasure_zero_boundary_witness :
    sparseRademacherMeasure 0 = Measure.dirac (0 : ℝ) ∧
      Var[id; sparseRademacherMeasure 0] = 0 ∧
      (sparseRademacherMeasure 0).support = {(0 : ℝ)} ∧
      (sparseRademacherMeasure 0).support ≠ {(-1 : ℝ), 0, 1} := by
  have hρ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hne : ({(0 : ℝ)} : Set ℝ) ≠ {(-1 : ℝ), 0, 1} := by
    intro heq
    have hmem : (1 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) := by
      rw [heq]
      exact Set.mem_insert_of_mem (-1 : ℝ) (Set.mem_insert_of_mem (0 : ℝ) (Set.mem_singleton 1))
    norm_num at hmem
  refine ⟨sparseRademacherMeasure_zero, variance_id_sparseRademacherMeasure hρ,
    support_sparseRademacherMeasure_of_le_zero le_rfl, ?_⟩
  rwa [support_sparseRademacherMeasure_of_le_zero le_rfl]

/-- Symmetric boundary witness at `ρ = 1`: `sparseRademacherMeasure 1` recovers
`TauCeti.Probability.rademacherMeasure`, has variance `1`, and has support `{-1, 1} ≠ {-1, 0, 1}`.
-/
theorem sparseRademacherMeasure_one_boundary_witness :
    sparseRademacherMeasure 1 = TauCeti.Probability.rademacherMeasure ∧
      Var[id; sparseRademacherMeasure 1] = 1 ∧
      (sparseRademacherMeasure 1).support = {(-1 : ℝ), 1} ∧
      (sparseRademacherMeasure 1).support ≠ {(-1 : ℝ), 0, 1} := by
  have hρ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hne : ({(-1 : ℝ), 1} : Set ℝ) ≠ {(-1 : ℝ), 0, 1} := by
    intro heq
    have hmem : (0 : ℝ) ∈ ({(-1 : ℝ), 1} : Set ℝ) := by
      rw [heq]
      exact Set.mem_insert_of_mem (-1 : ℝ) (Set.mem_insert (0 : ℝ) {(1 : ℝ)})
    norm_num at hmem
  refine ⟨sparseRademacherMeasure_one, variance_id_sparseRademacherMeasure hρ,
    support_sparseRademacherMeasure_of_one_le le_rfl, ?_⟩
  rwa [support_sparseRademacherMeasure_of_one_le le_rfl]

end ProbabilityTheory
end
