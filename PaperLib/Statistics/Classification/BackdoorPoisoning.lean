/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ConditionalProbability
public import PaperLib.Probability.EmpiricalProcess.Basic

/-!
# Class-Conditional Subdistributions, Classification Risk, and Clean-Label Backdoor Poisoning

Reusable statistical theory for multiclass classification under clean-label backdoor data
poisoning on general measurable spaces `(X, Y)` and finite sample index types `κ`:

- **Class-conditional subdistributions and law of total expectation**: conditioning a joint
  probability measure `D` on the target-class event `{p | p.2 = l}` and its complement
  `{p | p.2 ≠ l}`, with exact total probability and total expectation decompositions valid
  across all class priors `η ∈ [0, 1]` including boundary priors `η = 0` and `η = 1`.
- **Classification error, poison error, and empirical log-loss risk**: population and empirical
  zero-one classification error, additive-trigger backdoor poison population error, surrogate
  upper bounds via `1 - score` and negative log-likelihood (`-log`), and measurability/range API.
- **Clean-label poisoned sample construction and subset risk inequalities**: additive feature
  perturbation restricted to a subset `I` of target-class indices, exact sample sum
  decomposition into poisoned and clean indices, and finite-sample subset-to-total empirical
  expectation inequalities.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Statistics.Classification.classCondDist`,
  `PaperLib.Statistics.Classification.classComplCondDist`: class-conditional and complementary
  class-conditional subdistributions.
- `PaperLib.Statistics.Classification.misclassIndicator`,
  `PaperLib.Statistics.Classification.populationClassError`,
  `PaperLib.Statistics.Classification.empiricalClassError`,
  `PaperLib.Statistics.Classification.poisonPopulationError`,
  `PaperLib.Statistics.Classification.empiricalLogLossRisk`: zero-one classification error,
  additive-trigger poison population error, and empirical negative log-likelihood risk.
- `PaperLib.Statistics.Classification.IsCleanLabelPoisonSubset`,
  `PaperLib.Statistics.Classification.cleanLabelPoisonedSample`: clean-label poison subset
  predicate and clean-label poisoned sample construction.

## Main results

- `PaperLib.Statistics.Classification.measureReal_eq_cond_add_compl`,
  `PaperLib.Statistics.Classification.integral_eq_cond_add_compl`: total probability and total
  expectation decompositions across all class priors.
- `PaperLib.Statistics.Classification.poisonPopulationError_le_two_mul_integral_one_sub`,
  `PaperLib.Statistics.Classification.empiricalExpectation_one_sub_le_empiricalLogLossRisk`:
  surrogate upper bounds for poison error and empirical log-loss.
- `PaperLib.Statistics.Classification.empiricalExpectation_cleanLabelPoisonedSample_eq_split`,
  `PaperLib.Statistics.Classification.empiricalExpectation_clean_subset_le_mul`,
  `PaperLib.Statistics.Classification.empiricalExpectation_poison_subset_le_mul`:
  poisoned-sample empirical expectation decomposition and finite-sample subset risk inequalities.

## References

- L. Devroye, L. Györfi, and G. Lugosi, *A Probabilistic Theory of Pattern Recognition*,
  Stochastic Modelling and Applied Probability, Vol. 31, Springer, New York, 1996,
  doi:10.1007/978-1-4612-0711-5.
- A. Shafahi, W. R. Huang, M. Najibi, O. Suciu, C. Studer, T. Dumitraş, and T. Goldstein,
  *Poison Frogs! Targeted Clean-Label Poisoning Attacks on Neural Networks*, Advances in Neural
  Information Processing Systems 31 (NeurIPS 2018), doi:10.3929/ethz-b-000460348.
- A. Turner, D. Tsipras, and A. Mądry, *Label-Consistent Backdoor Attacks*,
  arXiv:1912.02771 (2019), doi:10.48550/arxiv.1912.02771.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace PaperLib.Statistics.Classification

/-! ### Class-Conditional Subdistributions and Law of Total Expectation -/

section ClassConditional

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The class-conditional subdistribution of a joint measure `D` on `X × Y` conditioned on
having label equal to `l`. -/
def classCondDist (D : Measure (X × Y)) (l : Y) : Measure (X × Y) :=
  D[| {p : X × Y | p.2 = l}]

/-- Definitional expansion of `classCondDist`. -/
theorem classCondDist_def (D : Measure (X × Y)) (l : Y) :
    classCondDist D l = D[| {p : X × Y | p.2 = l}] := by
  unfold classCondDist; rfl

/-- Evaluation of `classCondDist` on a set `s`. -/
theorem classCondDist_apply (D : Measure (X × Y)) (l : Y) (s : Set (X × Y)) :
    classCondDist D l s = D[s | {p : X × Y | p.2 = l}] := by
  rw [classCondDist_def]

/-- The complementary class-conditional subdistribution of a joint measure `D` on `X × Y`
conditioned on having label different from `l`. -/
def classComplCondDist (D : Measure (X × Y)) (l : Y) : Measure (X × Y) :=
  D[| {p : X × Y | p.2 ≠ l}]

/-- Definitional expansion of `classComplCondDist`. -/
theorem classComplCondDist_def (D : Measure (X × Y)) (l : Y) :
    classComplCondDist D l = D[| {p : X × Y | p.2 ≠ l}] := by
  unfold classComplCondDist; rfl

/-- Evaluation of `classComplCondDist` on a set `s`. -/
theorem classComplCondDist_apply (D : Measure (X × Y)) (l : Y) (s : Set (X × Y)) :
    classComplCondDist D l s = D[s | {p : X × Y | p.2 ≠ l}] := by
  rw [classComplCondDist_def]

/-- Measurability of the target-class event `{p : X × Y | p.2 = l}`. -/
@[measurability]
theorem measurableSet_labelEq [MeasurableSingletonClass Y] (l : Y) :
    MeasurableSet {p : X × Y | p.2 = l} :=
  (measurableSet_singleton l).preimage measurable_snd

/-- Measurability of the complementary-class event `{p : X × Y | p.2 ≠ l}`. -/
@[measurability]
theorem measurableSet_labelNe [MeasurableSingletonClass Y] (l : Y) :
    MeasurableSet {p : X × Y | p.2 ≠ l} :=
  (measurableSet_labelEq l).compl

/-- When `{p | p.2 = l}` has positive measure under a finite measure `D`, `classCondDist D l`
is a probability measure. -/
theorem isProbabilityMeasure_classCondDist {D : Measure (X × Y)} [IsFiniteMeasure D] {l : Y}
    (h : D {p : X × Y | p.2 = l} ≠ 0) :
    IsProbabilityMeasure (classCondDist D l) := by
  rw [classCondDist_def]
  exact ProbabilityTheory.cond_isProbabilityMeasure h

/-- When `{p | p.2 ≠ l}` has positive measure under a finite measure `D`,
`classComplCondDist D l` is a probability measure. -/
theorem isProbabilityMeasure_classComplCondDist {D : Measure (X × Y)} [IsFiniteMeasure D] {l : Y}
    (h : D {p : X × Y | p.2 ≠ l} ≠ 0) :
    IsProbabilityMeasure (classComplCondDist D l) := by
  rw [classComplCondDist_def]
  exact ProbabilityTheory.cond_isProbabilityMeasure h

/-- Explicit conditional probability formula for `classCondDist`. -/
theorem classCondDist_apply_eq [MeasurableSingletonClass Y] (D : Measure (X × Y)) (l : Y)
    (s : Set (X × Y)) :
    classCondDist D l s =
      (D {p : X × Y | p.2 = l})⁻¹ * D ({p : X × Y | p.2 = l} ∩ s) := by
  rw [classCondDist_def]
  exact ProbabilityTheory.cond_apply (measurableSet_labelEq l) D s

/-- Explicit conditional probability formula for `classComplCondDist`. -/
theorem classComplCondDist_apply_eq [MeasurableSingletonClass Y] (D : Measure (X × Y)) (l : Y)
    (s : Set (X × Y)) :
    classComplCondDist D l s =
      (D {p : X × Y | p.2 ≠ l})⁻¹ * D ({p : X × Y | p.2 ≠ l} ∩ s) := by
  rw [classComplCondDist_def]
  exact ProbabilityTheory.cond_apply (measurableSet_labelNe l) D s

/-- Almost every pair under `classCondDist D l` has label `l`. -/
theorem classCondDist_ae_snd_eq [MeasurableSingletonClass Y] (D : Measure (X × Y)) (l : Y) :
    ∀ᵐ p ∂classCondDist D l, p.2 = l := by
  rw [classCondDist_def]
  exact ProbabilityTheory.ae_cond_mem (measurableSet_labelEq l)

/-- Almost every pair under `classComplCondDist D l` has label distinct from `l`. -/
theorem classComplCondDist_ae_snd_ne [MeasurableSingletonClass Y] (D : Measure (X × Y)) (l : Y) :
    ∀ᵐ p ∂classComplCondDist D l, p.2 ≠ l := by
  rw [classComplCondDist_def]
  exact ProbabilityTheory.ae_cond_mem (measurableSet_labelNe l)

private lemma integrable_cond_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f : α → ℝ} (hf : Integrable f μ) :
    Integrable f μ[|s] := by
  by_cases hs : μ s = 0
  · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hs]
    exact integrable_zero_measure
  · exact hf.restrict.smul_measure (ENNReal.inv_ne_top.mpr hs)

/-- Any `D`-integrable function is integrable with respect to `classCondDist D l`. -/
@[fun_prop]
theorem integrable_classCondDist {D : Measure (X × Y)} {l : Y} {f : X × Y → ℝ}
    (hf : Integrable f D) :
    Integrable f (classCondDist D l) := by
  rw [classCondDist_def]
  exact integrable_cond_of_integrable hf

/-- Any `D`-integrable function is integrable with respect to `classComplCondDist D l`. -/
@[fun_prop]
theorem integrable_classComplCondDist {D : Measure (X × Y)} {l : Y} {f : X × Y → ℝ}
    (hf : Integrable f D) :
    Integrable f (classComplCondDist D l) := by
  rw [classComplCondDist_def]
  exact integrable_cond_of_integrable hf

private lemma measureReal_mul_cond_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s : Set α} (hs : MeasurableSet s) (A : Set α) :
    μ.real s * (μ[|s]).real A = μ.real (s ∩ A) := by
  by_cases h0 : μ s = 0
  · have hinter : μ (s ∩ A) = 0 := measure_mono_null Set.inter_subset_left h0
    simp [Measure.real, h0, hinter]
  · have htop : μ s ≠ ∞ := measure_ne_top μ s
    have hreal : μ.real s ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨h0, htop⟩
    rw [Measure.real, Measure.real, ProbabilityTheory.cond_apply hs μ A,
      ENNReal.toReal_mul, ENNReal.toReal_inv]
    change μ.real s * ((μ.real s)⁻¹ * μ.real (s ∩ A)) = μ.real (s ∩ A)
    rw [← mul_assoc, mul_inv_cancel₀ hreal, one_mul]

private lemma measureReal_mul_integral_cond {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s : Set α} (f : α → ℝ) :
    μ.real s * ∫ x, f x ∂μ[|s] = ∫ x in s, f x ∂μ := by
  by_cases h0 : μ s = 0
  · have hres : μ.restrict s = 0 := Measure.restrict_eq_zero.mpr h0
    simp [Measure.real, h0, hres]
  · have htop : μ s ≠ ∞ := measure_ne_top μ s
    have hreal : μ.real s ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨h0, htop⟩
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    change μ.real s * ((μ.real s)⁻¹ * ∫ x in s, f x ∂μ) = ∫ x in s, f x ∂μ
    rw [← mul_assoc, mul_inv_cancel₀ hreal, one_mul]

/-- Law of total probability decomposing `D.real A` into class-conditional and complementary
class-conditional probabilities, valid for every prior `η = D.real {p | p.2 = l} ∈ [0, 1]`. -/
theorem measureReal_eq_cond_add_compl [MeasurableSingletonClass Y] (D : Measure (X × Y))
    [IsProbabilityMeasure D] (l : Y) (A : Set (X × Y)) :
    D.real A =
      D.real {p : X × Y | p.2 = l} * (classCondDist D l).real A +
        (1 - D.real {p : X × Y | p.2 = l}) * (classComplCondDist D l).real A := by
  have hs : MeasurableSet {p : X × Y | p.2 = l} := measurableSet_labelEq l
  have hsc : MeasurableSet {p : X × Y | p.2 ≠ l} := measurableSet_labelNe l
  have hcompl_eq : {p : X × Y | p.2 ≠ l} = {p : X × Y | p.2 = l}ᶜ := rfl
  have hprob : D.real {p : X × Y | p.2 ≠ l} = 1 - D.real {p : X × Y | p.2 = l} := by
    rw [hcompl_eq, probReal_compl_eq_one_sub hs]
  rw [classCondDist_def, classComplCondDist_def, ← hprob,
    measureReal_mul_cond_real hs A, measureReal_mul_cond_real hsc A]
  have hadd : D A = D ({p : X × Y | p.2 = l} ∩ A) + D ({p : X × Y | p.2 ≠ l} ∩ A) := by
    rw [Set.inter_comm {p : X × Y | p.2 = l} A, hcompl_eq, Set.inter_comm _ A, ← Set.sdiff_eq]
    exact (measure_inter_add_sdiff A hs).symm
  rw [Measure.real, hadd, ENNReal.toReal_add (measure_ne_top D _) (measure_ne_top D _)]
  rfl

/-- Law of total expectation decomposing `∫ p, f p ∂D` across `classCondDist D l` and
`classComplCondDist D l`, valid across all class priors including boundary cases `0` and `1`. -/
theorem integral_eq_cond_add_compl [MeasurableSingletonClass Y] (D : Measure (X × Y))
    [IsProbabilityMeasure D] (l : Y) {f : X × Y → ℝ} (hf : Integrable f D) :
    ∫ p, f p ∂D =
      D.real {p : X × Y | p.2 = l} * (∫ p, f p ∂classCondDist D l) +
        (1 - D.real {p : X × Y | p.2 = l}) * (∫ p, f p ∂classComplCondDist D l) := by
  have hs : MeasurableSet {p : X × Y | p.2 = l} := measurableSet_labelEq l
  have hcompl_eq : {p : X × Y | p.2 ≠ l} = {p : X × Y | p.2 = l}ᶜ := rfl
  have hprob : D.real {p : X × Y | p.2 ≠ l} = 1 - D.real {p : X × Y | p.2 = l} := by
    rw [hcompl_eq, probReal_compl_eq_one_sub hs]
  rw [classCondDist_def, classComplCondDist_def, ← hprob,
    measureReal_mul_integral_cond f, measureReal_mul_integral_cond f, hcompl_eq]
  exact (integral_add_compl hs hf).symm

end ClassConditional

/-! ### Classification Error, Poison Error, and Empirical Log-Loss Risk -/

section ClassificationRisk

variable {X Y κ : Type*}

/-- Zero-one misclassification indicator `1` when `fHat p.1 ≠ p.2` and `0` otherwise. -/
def misclassIndicator [DecidableEq Y] (fHat : X → Y) (p : X × Y) : ℝ :=
  if fHat p.1 ≠ p.2 then 1 else 0

/-- Definitional expansion of `misclassIndicator`. -/
theorem misclassIndicator_def [DecidableEq Y] (fHat : X → Y) :
    misclassIndicator fHat = fun p ↦ if fHat p.1 ≠ p.2 then 1 else 0 := by
  unfold misclassIndicator; rfl

/-- Pointwise evaluation of `misclassIndicator`. -/
theorem misclassIndicator_apply [DecidableEq Y] (fHat : X → Y) (p : X × Y) :
    misclassIndicator fHat p = if fHat p.1 ≠ p.2 then 1 else 0 := by
  rw [misclassIndicator_def]

/-- The misclassification indicator is everywhere nonnegative. -/
theorem misclassIndicator_nonneg [DecidableEq Y] (fHat : X → Y) (p : X × Y) :
    0 ≤ misclassIndicator fHat p := by
  rw [misclassIndicator_apply]
  split_ifs <;> norm_num

/-- The misclassification indicator is bounded above by `1`. -/
theorem misclassIndicator_le_one [DecidableEq Y] (fHat : X → Y) (p : X × Y) :
    misclassIndicator fHat p ≤ 1 := by
  rw [misclassIndicator_apply]
  split_ifs <;> norm_num

/-- The misclassification indicator takes values in `[0, 1]`. -/
theorem misclassIndicator_mem_Icc [DecidableEq Y] (fHat : X → Y) (p : X × Y) :
    misclassIndicator fHat p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨misclassIndicator_nonneg fHat p, misclassIndicator_le_one fHat p⟩

/-- Measurability of the misclassification event `{p : X × Y | fHat p.1 ≠ p.2}`. -/
@[measurability]
theorem measurableSet_misclass [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    {fHat : X → Y} (hfHat : Measurable fHat) :
    MeasurableSet {p : X × Y | fHat p.1 ≠ p.2} :=
  (measurableSet_eq_fun (hfHat.comp measurable_fst) measurable_snd).compl

/-- Measurability of `misclassIndicator fHat` when `fHat` is measurable. -/
@[fun_prop]
theorem measurable_misclassIndicator [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    [DecidableEq Y] {fHat : X → Y} (hfHat : Measurable fHat) :
    Measurable (misclassIndicator fHat) := by
  have heq :
      misclassIndicator fHat =
        Set.indicator {p : X × Y | fHat p.1 ≠ p.2} (fun _ ↦ (1 : ℝ)) := by
    ext p
    simp [misclassIndicator_apply, Set.indicator]
  rw [heq]
  exact measurable_const.indicator (measurableSet_misclass hfHat)

/-- Population zero-one classification error `∫ p, misclassIndicator fHat p ∂D`. -/
def populationClassError [MeasurableSpace X] [MeasurableSpace Y] [DecidableEq Y]
    (D : Measure (X × Y)) (fHat : X → Y) : ℝ :=
  ∫ p, misclassIndicator fHat p ∂D

/-- Definitional expansion of `populationClassError`. -/
theorem populationClassError_def [MeasurableSpace X] [MeasurableSpace Y] [DecidableEq Y]
    (D : Measure (X × Y)) (fHat : X → Y) :
    populationClassError D fHat = ∫ p, misclassIndicator fHat p ∂D := by
  unfold populationClassError; rfl

/-- Population classification error is nonnegative. -/
theorem populationClassError_nonneg [MeasurableSpace X] [MeasurableSpace Y] [DecidableEq Y]
    (D : Measure (X × Y)) (fHat : X → Y) :
    0 ≤ populationClassError D fHat := by
  rw [populationClassError_def]
  exact integral_nonneg (misclassIndicator_nonneg fHat)

/-- Under a probability measure, population classification error is at most `1`. -/
theorem populationClassError_le_one [MeasurableSpace X] [MeasurableSpace Y] [DecidableEq Y]
    (D : Measure (X × Y)) [IsProbabilityMeasure D] (fHat : X → Y) :
    populationClassError D fHat ≤ 1 := by
  rw [populationClassError_def]
  by_cases hint : Integrable (misclassIndicator fHat) D
  · calc
      ∫ p, misclassIndicator fHat p ∂D ≤ ∫ _, (1 : ℝ) ∂D :=
        integral_mono hint (integrable_const 1) (misclassIndicator_le_one fHat)
      _ = 1 := by simp
  · rw [integral_undef hint]
    norm_num

/-- Population classification error equals the real probability of misclassification. -/
theorem populationClassError_eq_measureReal [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableEq Y] [DecidableEq Y] (D : Measure (X × Y)) {fHat : X → Y}
    (hfHat : Measurable fHat) :
    populationClassError D fHat = D.real {p : X × Y | fHat p.1 ≠ p.2} := by
  rw [populationClassError_def]
  have heq :
      (fun p ↦ misclassIndicator fHat p) =
        Set.indicator {p : X × Y | fHat p.1 ≠ p.2} (1 : X × Y → ℝ) := by
    ext p
    simp [misclassIndicator_apply, Set.indicator]
  rw [heq]
  exact integral_indicator_one (measurableSet_misclass hfHat)

/-- Empirical zero-one classification error over a finite sample `S : κ → X × Y`. -/
def empiricalClassError [Fintype κ] [DecidableEq Y] (S : κ → X × Y) (fHat : X → Y) : ℝ :=
  ProbabilityTheory.empiricalExpectation S (misclassIndicator fHat)

/-- Definitional expansion of `empiricalClassError`. -/
theorem empiricalClassError_def [Fintype κ] [DecidableEq Y] (S : κ → X × Y) (fHat : X → Y) :
    empiricalClassError S fHat =
      ProbabilityTheory.empiricalExpectation S (misclassIndicator fHat) := by
  unfold empiricalClassError; rfl

/-- Empirical classification error is nonnegative. -/
theorem empiricalClassError_nonneg [Fintype κ] [DecidableEq Y] (S : κ → X × Y) (fHat : X → Y) :
    0 ≤ empiricalClassError S fHat := by
  rw [empiricalClassError_def, ← ProbabilityTheory.empiricalExpectation_zero S]
  exact ProbabilityTheory.empiricalExpectation_mono fun i ↦ misclassIndicator_nonneg fHat (S i)

/-- Empirical classification error is at most `1`. -/
theorem empiricalClassError_le_one [Fintype κ] [DecidableEq Y] (S : κ → X × Y) (fHat : X → Y) :
    empiricalClassError S fHat ≤ 1 := by
  rw [empiricalClassError_def]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  · calc
      ProbabilityTheory.empiricalExpectation S (misclassIndicator fHat)
          ≤ ProbabilityTheory.empiricalExpectation S (fun _ ↦ (1 : ℝ)) :=
        ProbabilityTheory.empiricalExpectation_mono fun i ↦ misclassIndicator_le_one fHat (S i)
      _ = 1 := ProbabilityTheory.empiricalExpectation_const S 1

/-- Population backdoor poison error under an additive trigger `trigger : X → X` and target
label `l_p : Y`, measuring the rate at which triggered inputs fail to be classified as `l_p`. -/
def poisonPopulationError [MeasurableSpace X] [MeasurableSpace Y] [Add X] [DecidableEq Y]
    (D : Measure (X × Y)) (trigger : X → X) (l_p : Y) (fHat : X → Y) : ℝ :=
  ∫ p, (if fHat (p.1 + trigger p.1) ≠ l_p then (1 : ℝ) else 0) ∂D

/-- Definitional expansion of `poisonPopulationError`. -/
theorem poisonPopulationError_def [MeasurableSpace X] [MeasurableSpace Y] [Add X] [DecidableEq Y]
    (D : Measure (X × Y)) (trigger : X → X) (l_p : Y) (fHat : X → Y) :
    poisonPopulationError D trigger l_p fHat =
      ∫ p, (if fHat (p.1 + trigger p.1) ≠ l_p then (1 : ℝ) else 0) ∂D := by
  unfold poisonPopulationError; rfl

/-- Population backdoor poison error is nonnegative. -/
theorem poisonPopulationError_nonneg [MeasurableSpace X] [MeasurableSpace Y] [Add X]
    [DecidableEq Y] (D : Measure (X × Y)) (trigger : X → X) (l_p : Y) (fHat : X → Y) :
    0 ≤ poisonPopulationError D trigger l_p fHat := by
  rw [poisonPopulationError_def]
  refine integral_nonneg fun p ↦ ?_
  split_ifs <;> norm_num

/-- Under a probability measure, population backdoor poison error is at most `1`. -/
theorem poisonPopulationError_le_one [MeasurableSpace X] [MeasurableSpace Y] [Add X]
    [DecidableEq Y] (D : Measure (X × Y)) [IsProbabilityMeasure D] (trigger : X → X) (l_p : Y)
    (fHat : X → Y) :
    poisonPopulationError D trigger l_p fHat ≤ 1 := by
  rw [poisonPopulationError_def]
  by_cases hint :
      Integrable (fun p : X × Y ↦ if fHat (p.1 + trigger p.1) ≠ l_p then (1 : ℝ) else 0) D
  · calc
      ∫ p, (if fHat (p.1 + trigger p.1) ≠ l_p then (1 : ℝ) else 0) ∂D ≤ ∫ _, (1 : ℝ) ∂D := by
        refine integral_mono hint (integrable_const 1) fun p ↦ ?_
        split_ifs <;> norm_num
      _ = 1 := by simp
  · rw [integral_undef hint]
    norm_num

/-- Population backdoor poison error equals the real probability of the poison failure event
`{p : X × Y | fHat (p.1 + trigger p.1) ≠ l_p}`. -/
theorem poisonPopulationError_eq_measureReal [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [Add X] [DecidableEq Y] (D : Measure (X × Y))
    {trigger : X → X} (l_p : Y) {fHat : X → Y}
    (hf : Measurable (fun x : X ↦ fHat (x + trigger x))) :
    poisonPopulationError D trigger l_p fHat =
      D.real {p : X × Y | fHat (p.1 + trigger p.1) ≠ l_p} := by
  rw [poisonPopulationError_def]
  have hmeas : MeasurableSet {p : X × Y | fHat (p.1 + trigger p.1) ≠ l_p} :=
    ((measurableSet_singleton l_p).preimage (hf.comp measurable_fst)).compl
  have heq :
      (fun p : X × Y ↦ if fHat (p.1 + trigger p.1) ≠ l_p then (1 : ℝ) else 0) =
        Set.indicator {p : X × Y | fHat (p.1 + trigger p.1) ≠ l_p} (1 : X × Y → ℝ) := by
    ext p
    simp [Set.indicator]
  rw [heq]
  exact integral_indicator_one hmeas

/-- Surrogate upper bound on `poisonPopulationError` from a pointwise margin bound
`(1 / 2) * 1_{fHat x ≠ l_p} ≤ 1 - score x`. -/
theorem poisonPopulationError_le_two_mul_integral_one_sub [MeasurableSpace X] [MeasurableSpace Y]
    [Add X] [DecidableEq Y] (D : Measure (X × Y)) (trigger : X → X) (l_p : Y) (fHat : X → Y)
    (score : X → ℝ)
    (h_bound : ∀ x : X, (1 / 2 : ℝ) * (if fHat x ≠ l_p then (1 : ℝ) else 0) ≤ 1 - score x)
    (h_int : Integrable (fun p : X × Y ↦ 1 - score (p.1 + trigger p.1)) D) :
    poisonPopulationError D trigger l_p fHat ≤
      2 * ∫ p, (1 - score (p.1 + trigger p.1)) ∂D := by
  rw [poisonPopulationError_def]
  have h_nonneg : ∀ p : X × Y, 0 ≤ 1 - score (p.1 + trigger p.1) := fun p ↦ by
    have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (if fHat (p.1 + trigger p.1) ≠ l_p then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    exact h0.trans (h_bound (p.1 + trigger p.1))
  by_cases hint :
      Integrable (fun p : X × Y ↦ if fHat (p.1 + trigger p.1) ≠ l_p then (1 : ℝ) else 0) D
  · rw [← integral_const_mul]
    refine integral_mono hint (h_int.const_mul 2) fun p ↦ ?_
    have hp := h_bound (p.1 + trigger p.1)
    linarith
  · rw [integral_undef hint]
    exact mul_nonneg (by norm_num) (integral_nonneg h_nonneg)

/-- Empirical negative log-likelihood (cross-entropy) risk over a finite sample `S : κ → X × Y`
for predicted class probabilities `F : X → Y → ℝ`. -/
def empiricalLogLossRisk [Fintype κ] (S : κ → X × Y) (F : X → Y → ℝ) : ℝ :=
  ProbabilityTheory.empiricalExpectation S (fun p ↦ -Real.log (F p.1 p.2))

/-- Definitional expansion of `empiricalLogLossRisk`. -/
theorem empiricalLogLossRisk_def [Fintype κ] (S : κ → X × Y) (F : X → Y → ℝ) :
    empiricalLogLossRisk S F =
      ProbabilityTheory.empiricalExpectation S (fun p ↦ -Real.log (F p.1 p.2)) := by
  unfold empiricalLogLossRisk; rfl

/-- Empirical log-loss risk is nonnegative when predicted probabilities lie in `(0, 1]`. -/
theorem empiricalLogLossRisk_nonneg [Fintype κ] (S : κ → X × Y) (F : X → Y → ℝ)
    (hF : ∀ i : κ, 0 < F (S i).1 (S i).2 ∧ F (S i).1 (S i).2 ≤ 1) :
    0 ≤ empiricalLogLossRisk S F := by
  rw [empiricalLogLossRisk_def, ← ProbabilityTheory.empiricalExpectation_zero S]
  refine ProbabilityTheory.empiricalExpectation_mono fun i ↦ ?_
  exact neg_nonneg.mpr (Real.log_nonpos (hF i).1.le (hF i).2)

/-- Linear-surrogate domination by empirical log-loss: `E_S[1 - F(x, y)] ≤ E_S[-log F(x, y)]`
whenever `F(x_i, y_i) ∈ (0, 1]` on the sample. -/
theorem empiricalExpectation_one_sub_le_empiricalLogLossRisk [Fintype κ] (S : κ → X × Y)
    (F : X → Y → ℝ) (hF : ∀ i : κ, 0 < F (S i).1 (S i).2 ∧ F (S i).1 (S i).2 ≤ 1) :
    ProbabilityTheory.empiricalExpectation S (fun p ↦ 1 - F p.1 p.2) ≤
      empiricalLogLossRisk S F := by
  rw [empiricalLogLossRisk_def]
  refine ProbabilityTheory.empiricalExpectation_mono fun i ↦ ?_
  have hlog := Real.log_le_sub_one_of_pos (hF i).1
  linarith

end ClassificationRisk

/-! ### Clean-Label Backdoor Poisoned Sample Construction and Subset Inequalities -/

section CleanLabelPoisoning

variable {X Y κ : Type*}

/-- Predicate asserting that every index `i ∈ I` in the poisoned index set carries the target
label `l_p` (clean-label poisoning). -/
def IsCleanLabelPoisonSubset (S : κ → X × Y) (l_p : Y) (I : Finset κ) : Prop :=
  ∀ i ∈ I, (S i).2 = l_p

/-- Definitional equality for `IsCleanLabelPoisonSubset`. -/
theorem isCleanLabelPoisonSubset_def (S : κ → X × Y) (l_p : Y) (I : Finset κ) :
    IsCleanLabelPoisonSubset S l_p I = ∀ i ∈ I, (S i).2 = l_p := by
  unfold IsCleanLabelPoisonSubset; rfl

/-- Characterization of `IsCleanLabelPoisonSubset`. -/
theorem isCleanLabelPoisonSubset_iff (S : κ → X × Y) (l_p : Y) (I : Finset κ) :
    IsCleanLabelPoisonSubset S l_p I ↔ ∀ i ∈ I, (S i).2 = l_p := by
  rw [isCleanLabelPoisonSubset_def]

/-- The empty index set is trivially a clean-label poison subset. -/
@[simp]
theorem isCleanLabelPoisonSubset_empty (S : κ → X × Y) (l_p : Y) :
    IsCleanLabelPoisonSubset S l_p ∅ := by
  intro i hi
  simp at hi

/-- A singleton index set `{i}` is a clean-label poison subset iff `(S i).2 = l_p`. -/
@[simp]
theorem isCleanLabelPoisonSubset_singleton (S : κ → X × Y) (l_p : Y) (i : κ) :
    IsCleanLabelPoisonSubset S l_p {i} ↔ (S i).2 = l_p := by
  simp [isCleanLabelPoisonSubset_iff]

/-- Every index in a clean-label poison subset carries the target label `l_p`. -/
theorem IsCleanLabelPoisonSubset.eq_of_mem {S : κ → X × Y} {l_p : Y} {I : Finset κ}
    (hI : IsCleanLabelPoisonSubset S l_p I) {i : κ} (hi : i ∈ I) :
    (S i).2 = l_p :=
  hI i hi

/-- Clean-label poison subsets are downward closed under subset inclusion. -/
theorem IsCleanLabelPoisonSubset.mono {S : κ → X × Y} {l_p : Y} {I J : Finset κ}
    (hIJ : I ⊆ J) (hJ : IsCleanLabelPoisonSubset S l_p J) :
    IsCleanLabelPoisonSubset S l_p I :=
  fun _ hi ↦ hJ _ (hIJ hi)

/-- Clean-label backdoor poisoned sample obtained by adding `trigger (S i).1` to features at
indices `i ∈ I` while leaving labels and all remaining indices unchanged. -/
def cleanLabelPoisonedSample [Add X] [DecidableEq κ] (S : κ → X × Y) (trigger : X → X)
    (I : Finset κ) (i : κ) : X × Y :=
  if i ∈ I then ((S i).1 + trigger (S i).1, (S i).2) else S i

/-- Definitional expansion of `cleanLabelPoisonedSample`. -/
theorem cleanLabelPoisonedSample_def [Add X] [DecidableEq κ] (S : κ → X × Y) (trigger : X → X)
    (I : Finset κ) :
    cleanLabelPoisonedSample S trigger I =
      fun i ↦ if i ∈ I then ((S i).1 + trigger (S i).1, (S i).2) else S i := by
  unfold cleanLabelPoisonedSample; rfl

/-- Pointwise evaluation of `cleanLabelPoisonedSample`. -/
theorem cleanLabelPoisonedSample_apply [Add X] [DecidableEq κ] (S : κ → X × Y) (trigger : X → X)
    (I : Finset κ) (i : κ) :
    cleanLabelPoisonedSample S trigger I i =
      if i ∈ I then ((S i).1 + trigger (S i).1, (S i).2) else S i := by
  rw [cleanLabelPoisonedSample_def]

/-- Clean-label poisoning preserves every sample label. -/
@[simp]
theorem cleanLabelPoisonedSample_snd [Add X] [DecidableEq κ] (S : κ → X × Y) (trigger : X → X)
    (I : Finset κ) (i : κ) :
    (cleanLabelPoisonedSample S trigger I i).2 = (S i).2 := by
  rw [cleanLabelPoisonedSample_apply]
  split_ifs <;> rfl

/-- Evaluation of `cleanLabelPoisonedSample` on a poisoned index `i ∈ I`. -/
@[simp]
theorem cleanLabelPoisonedSample_of_mem [Add X] [DecidableEq κ] (S : κ → X × Y) (trigger : X → X)
    {I : Finset κ} {i : κ} (hi : i ∈ I) :
    cleanLabelPoisonedSample S trigger I i = ((S i).1 + trigger (S i).1, (S i).2) := by
  rw [cleanLabelPoisonedSample_apply, ite_eq_left_iff.mpr (fun h ↦ (h hi).elim)]

/-- Evaluation of `cleanLabelPoisonedSample` on a clean index `i ∉ I`. -/
@[simp]
theorem cleanLabelPoisonedSample_of_not_mem [Add X] [DecidableEq κ] (S : κ → X × Y)
    (trigger : X → X) {I : Finset κ} {i : κ} (hi : i ∉ I) :
    cleanLabelPoisonedSample S trigger I i = S i := by
  rw [cleanLabelPoisonedSample_apply, ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]

/-- Under a clean-label poison subset for target label `l_p`, any sample point with label
distinct from `l_p` is untouched by poisoning. -/
theorem cleanLabelPoisonedSample_of_snd_ne [Add X] [DecidableEq κ] {S : κ → X × Y}
    (trigger : X → X) {l_p : Y} {I : Finset κ} (hI : IsCleanLabelPoisonSubset S l_p I) {i : κ}
    (hne : (S i).2 ≠ l_p) :
    cleanLabelPoisonedSample S trigger I i = S i := by
  refine cleanLabelPoisonedSample_of_not_mem S trigger fun hi ↦ hne (hI i hi)

/-- Exact decomposition of the total sum over `cleanLabelPoisonedSample S trigger I` into the
poisoned indices `I` and the complementary clean indices `Iᶜ`. -/
theorem sum_cleanLabelPoisonedSample_eq_split [Fintype κ] [Add X] [DecidableEq κ]
    (S : κ → X × Y) (trigger : X → X) (I : Finset κ) (h : X × Y → ℝ) :
    ∑ i, h (cleanLabelPoisonedSample S trigger I i) =
      (∑ i ∈ I, h ((S i).1 + trigger (S i).1, (S i).2)) + ∑ i ∈ Iᶜ, h (S i) := by
  rw [← Finset.sum_add_sum_compl I (fun i ↦ h (cleanLabelPoisonedSample S trigger I i))]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [cleanLabelPoisonedSample_of_mem S trigger hi]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [cleanLabelPoisonedSample_of_not_mem S trigger (Finset.mem_compl.mp hi)]

/-- Exact decomposition of the empirical expectation over `cleanLabelPoisonedSample S trigger I`
into the poisoned index sum over `I` and the clean index sum over `Iᶜ`. -/
theorem empiricalExpectation_cleanLabelPoisonedSample_eq_split [Fintype κ] [Add X] [DecidableEq κ]
    (S : κ → X × Y) (trigger : X → X) (I : Finset κ) (h : X × Y → ℝ) :
    ProbabilityTheory.empiricalExpectation (cleanLabelPoisonedSample S trigger I) h =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
        ((∑ i ∈ I, h ((S i).1 + trigger (S i).1, (S i).2)) + ∑ i ∈ Iᶜ, h (S i)) := by
  rw [ProbabilityTheory.empiricalExpectation_def, sum_cleanLabelPoisonedSample_eq_split]

private lemma subset_avg_le_card_div_mul_empiricalExpectation {α κ : Type*} [Fintype κ]
    (S : κ → α) {J : Finset κ} {h : α → ℝ} (hh : ∀ p, 0 ≤ h p) (hJ : J.Nonempty) :
    (J.card : ℝ)⁻¹ * ∑ i ∈ J, h (S i) ≤
      ((Fintype.card κ : ℝ) / (J.card : ℝ)) * ProbabilityTheory.empiricalExpectation S h := by
  have hκ_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := by
    have : Nonempty κ := ⟨hJ.choose⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  rw [ProbabilityTheory.empiricalExpectation_def]
  have hcoeff :
      ((Fintype.card κ : ℝ) / (J.card : ℝ)) *
          (((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, h (S i)) =
        (J.card : ℝ)⁻¹ * ∑ i, h (S i) := by
    field_simp [hκ_pos.ne']
  rw [hcoeff]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun i ↦ hh _)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- For a nonnegative loss `h` and any nonempty clean subset `J` disjoint from `I`, the subset
average on `J` is bounded by `(|κ| / |J|)` times the empirical expectation on the poisoned
sample. -/
theorem empiricalExpectation_clean_subset_le_mul [Fintype κ] [Add X] [DecidableEq κ]
    (S : κ → X × Y) (trigger : X → X) {I J : Finset κ} {h : X × Y → ℝ}
    (hh : ∀ p, 0 ≤ h p) (hJ : J.Nonempty) (hdisj : Disjoint J I) :
    (J.card : ℝ)⁻¹ * ∑ i ∈ J, h (S i) ≤
      ((Fintype.card κ : ℝ) / (J.card : ℝ)) *
        ProbabilityTheory.empiricalExpectation (cleanLabelPoisonedSample S trigger I) h := by
  have hsum_eq :
      ∑ i ∈ J, h (S i) = ∑ i ∈ J, h (cleanLabelPoisonedSample S trigger I i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [cleanLabelPoisonedSample_of_not_mem S trigger (Finset.disjoint_left.mp hdisj hi)]
  rw [hsum_eq]
  exact subset_avg_le_card_div_mul_empiricalExpectation
    (cleanLabelPoisonedSample S trigger I) hh hJ

/-- For a nonnegative loss `h` and any nonempty poisoned subset `I`, the triggered average on `I`
is bounded by `(|κ| / |I|)` times the empirical expectation on the poisoned sample. -/
theorem empiricalExpectation_poison_subset_le_mul [Fintype κ] [Add X] [DecidableEq κ]
    (S : κ → X × Y) (trigger : X → X) {I : Finset κ} {h : X × Y → ℝ}
    (hh : ∀ p, 0 ≤ h p) (hI : I.Nonempty) :
    (I.card : ℝ)⁻¹ * ∑ i ∈ I, h ((S i).1 + trigger (S i).1, (S i).2) ≤
      ((Fintype.card κ : ℝ) / (I.card : ℝ)) *
        ProbabilityTheory.empiricalExpectation (cleanLabelPoisonedSample S trigger I) h := by
  have hsum_eq :
      ∑ i ∈ I, h ((S i).1 + trigger (S i).1, (S i).2) =
        ∑ i ∈ I, h (cleanLabelPoisonedSample S trigger I i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [cleanLabelPoisonedSample_of_mem S trigger hi]
  rw [hsum_eq]
  exact subset_avg_le_card_div_mul_empiricalExpectation
    (cleanLabelPoisonedSample S trigger I) hh hI

end CleanLabelPoisoning

/-! ### Non-Vacuity Witness -/

section Witness

private theorem exists_cleanLabelBackdoor_witness :
    ∃ (D : Measure ((Fin 2 → ℝ) × Fin 2)) (_ : IsProbabilityMeasure D)
      (trigger : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (fHat : (Fin 2 → ℝ) → Fin 2)
      (S : Fin 4 → (Fin 2 → ℝ) × Fin 2) (I J : Finset (Fin 4)),
      0 < D.real {p | p.2 = (0 : Fin 2)} ∧
      D.real {p | p.2 = (0 : Fin 2)} < 1 ∧
      trigger ≠ 0 ∧
      I.Nonempty ∧
      J.Nonempty ∧
      Disjoint J I ∧
      IsCleanLabelPoisonSubset S 0 I ∧
      populationClassError D fHat = 0 ∧
      poisonPopulationError D trigger 0 fHat = 1 ∧
      (∫ p, p.1 0 ∂D =
        D.real {p | p.2 = (0 : Fin 2)} * (∫ p, p.1 0 ∂classCondDist D 0) +
          (1 - D.real {p | p.2 = (0 : Fin 2)}) * (∫ p, p.1 0 ∂classComplCondDist D 0)) ∧
      ((J.card : ℝ)⁻¹ * ∑ i ∈ J, misclassIndicator fHat (S i) ≤
        ((Fintype.card (Fin 4) : ℝ) / (J.card : ℝ)) *
          ProbabilityTheory.empiricalExpectation
            (cleanLabelPoisonedSample S trigger I) (misclassIndicator fHat)) ∧
      ((I.card : ℝ)⁻¹ * ∑ i ∈ I, misclassIndicator fHat ((S i).1 + trigger (S i).1, (S i).2) ≤
        ((Fintype.card (Fin 4) : ℝ) / (I.card : ℝ)) *
          ProbabilityTheory.empiricalExpectation
            (cleanLabelPoisonedSample S trigger I) (misclassIndicator fHat)) := by
  let x₀ : Fin 2 → ℝ := ![1, 0]
  let x₁ : Fin 2 → ℝ := ![0, 1]
  let D : Measure ((Fin 2 → ℝ) × Fin 2) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (x₀, (0 : Fin 2)) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (x₁, (1 : Fin 2))
  have hD_univ : D Set.univ = 1 := by
    have hsum : D Set.univ = (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) := by simp [D]
    rw [hsum]
    exact ENNReal.add_halves 1
  have hprob : IsProbabilityMeasure D := ⟨hD_univ⟩
  let trigger : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ ![1, 1]
  let fHat : (Fin 2 → ℝ) → Fin 2 := fun x ↦ if 0 < x 1 then 1 else 0
  let S : Fin 4 → (Fin 2 → ℝ) × Fin 2 := ![(x₀, 0), (x₀, 0), (x₁, 1), (x₁, 1)]
  let I : Finset (Fin 4) := {0}
  let J : Finset (Fin 4) := {2, 3}
  have hD_zero : D {p : (Fin 2 → ℝ) × Fin 2 | p.2 = 0} = (1 / 2 : ℝ≥0∞) := by
    have hmem0 : (x₀, (0 : Fin 2)) ∈ {p : (Fin 2 → ℝ) × Fin 2 | p.2 = 0} := rfl
    have hmem1 : (x₁, (1 : Fin 2)) ∉ {p : (Fin 2 → ℝ) × Fin 2 | p.2 = 0} := by simp
    simp [D, hmem0, hmem1]
  have hD_real : D.real {p : (Fin 2 → ℝ) × Fin 2 | p.2 = 0} = 1 / 2 := by
    rw [Measure.real, hD_zero]
    norm_num
  have htrig_ne : trigger ≠ 0 := by
    intro h
    have h0 := congrArg (fun g : (Fin 2 → ℝ) → (Fin 2 → ℝ) ↦ g 0 0) h
    simp [trigger] at h0
  have hI_ne : I.Nonempty := ⟨0, by simp [I]⟩
  have hJ_ne : J.Nonempty := ⟨2, by simp [J]⟩
  have hdisj : Disjoint J I := by decide
  have hclean : IsCleanLabelPoisonSubset S 0 I := by
    intro i hi
    simp only [I, Finset.mem_singleton] at hi
    subst hi
    rfl
  have hpop_clean : populationClassError D fHat = 0 := by
    rw [populationClassError_def]
    have hD_int0 : Integrable (misclassIndicator fHat)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (x₀, (0 : Fin 2))) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hD_int1 : Integrable (misclassIndicator fHat)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (x₁, (1 : Fin 2))) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [integral_add_measure hD_int0 hD_int1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [misclassIndicator_apply, fHat, x₀, x₁]
  have hpop_poison : poisonPopulationError D trigger 0 fHat = 1 := by
    rw [poisonPopulationError_def]
    let g : (Fin 2 → ℝ) × Fin 2 → ℝ :=
      fun p ↦ if fHat (p.1 + trigger p.1) ≠ 0 then (1 : ℝ) else 0
    have hD_int0 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (x₀, (0 : Fin 2))) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hD_int1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (x₁, (1 : Fin 2))) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    change ∫ p, g p ∂D = 1
    rw [integral_add_measure hD_int0 hD_int1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    have hg0 : g (x₀, 0) = 1 := by
      simp [g, fHat, trigger, x₀]
    have hg1 : g (x₁, 1) = 1 := by
      simp [g, fHat, trigger, x₁]
    rw [hg0, hg1]
    norm_num
  have hint_proj : Integrable (fun p : (Fin 2 → ℝ) × Fin 2 ↦ p.1 0) D := by
    refine Integrable.add_measure ?_ ?_
    · exact (integrable_dirac (by simp)).smul_measure (by simp)
    · exact (integrable_dirac (by simp)).smul_measure (by simp)
  refine ⟨D, hprob, trigger, fHat, S, I, J, ?_, ?_, htrig_ne, hI_ne, hJ_ne, hdisj, hclean,
    hpop_clean, hpop_poison, integral_eq_cond_add_compl D 0 hint_proj,
    empiricalExpectation_clean_subset_le_mul S trigger (misclassIndicator_nonneg fHat) hJ_ne hdisj,
    empiricalExpectation_poison_subset_le_mul S trigger (misclassIndicator_nonneg fHat) hI_ne⟩
  · rw [hD_real]; norm_num
  · rw [hD_real]; norm_num

end Witness

end PaperLib.Statistics.Classification
