module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

import TauCeti.MeasureTheory.Integral.Lebesgue.Dirac
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Finite Weighted Dirac Combinations

Develops the theory of finite nonnegative linear combinations of Dirac point masses on an
arbitrary measurable space `α`, parameterized by an index set `ι`, a finite subset `s : Finset ι`
(or `[Fintype ι]`), a node map `σ : ι → α` (not assumed injective), and a real weight function
`ρ : ι → ℝ` clamped to its positive part via `ENNReal.ofReal (ρ i)`.

Clamping negative and zero weights through `ENNReal.ofReal` allows arbitrary real weights without
carrying sign hypotheses at definition time, while yielding exact positive-part formulas
(`max (ρ i) 0`) for Lebesgue and Bochner integrals that specialize cleanly when `∀ i ∈ s, 0 ≤ ρ i`.

## Main declarations

- **Core definitions**: `MeasureTheory.weightedDiracFinsetSum`, `MeasureTheory.weightedDiracSum`,
  and definitional/algebraic clamping lemmas (`weightedDiracFinsetSum_def`, `weightedDiracSum_def`,
  `weightedDiracFinsetSum_max_zero`, `weightedDiracFinsetSum_eq_zero_of_nonpos`,
  `weightedDiracFinsetSum_ones`, `weightedDiracFinsetSum_smul`,
  `weightedDiracFinsetSum_add_weights`).
- **Evaluation, total mass & finiteness**: `MeasureTheory.weightedDiracFinsetSum_apply`,
  `MeasureTheory.weightedDiracSum_apply`, `MeasureTheory.weightedDiracFinsetSum_univ`,
  `MeasureTheory.weightedDiracSum_univ`, `MeasureTheory.weightedDiracFinsetSum_real_univ`,
  `MeasureTheory.instIsFiniteMeasureWeightedDiracFinsetSum`,
  `MeasureTheory.instIsFiniteMeasureWeightedDiracSum`,
  `MeasureTheory.isProbabilityMeasure_weightedDiracSum`.
- **Almost everywhere & support**: `MeasureTheory.ae_weightedDiracFinsetSum_iff_of_measurableSet`,
  `MeasureTheory.ae_weightedDiracFinsetSum_iff`, `MeasureTheory.ae_weightedDiracSum_iff`,
  `MeasureTheory.ae_mem_range_weightedDiracSum`,
  `MeasureTheory.restrict_weightedDiracFinsetSum_eq_self`.
- **Lebesgue integration**: `MeasureTheory.lintegral_weightedDiracFinsetSum`,
  `MeasureTheory.lintegral_weightedDiracSum`, `MeasureTheory.lintegral_weightedDiracFinsetSum_ones`,
  `MeasureTheory.setLIntegral_weightedDiracFinsetSum`.
- **Bochner integrability & exact integrals**: `MeasureTheory.integrable_weightedDiracFinsetSum`,
  `MeasureTheory.integrable_weightedDiracSum`, `MeasureTheory.integral_weightedDiracFinsetSum`,
  `MeasureTheory.integral_weightedDiracSum`,
  `MeasureTheory.integral_weightedDiracFinsetSum_of_nonneg`,
  `MeasureTheory.integral_weightedDiracSum_of_nonneg`,
  `MeasureTheory.setIntegral_weightedDiracFinsetSum`,
  `MeasureTheory.setIntegral_weightedDiracSum`,
  `MeasureTheory.setIntegral_weightedDiracFinsetSum_of_subset`,
  `MeasureTheory.setIntegral_weightedDiracSum_of_subset`.
- **Pushforward & invariance**: `MeasureTheory.map_weightedDiracFinsetSum_of_aemeasurable`,
  `MeasureTheory.map_weightedDiracFinsetSum`, `MeasureTheory.map_weightedDiracSum`,
  `MeasureTheory.weightedDiracSum_comp_equiv`,
  `MeasureTheory.measurePreserving_weightedDiracSum_of_perm`,
  `MeasureTheory.measurePreserving_star_weightedDiracSum_of_perm`.
- **Concrete witnesses**: `MeasureTheory.isProbabilityMeasure_weightedDiracSum_conjPair`,
  `MeasureTheory.measurePreserving_star_weightedDiracSum_conjPair`,
  `MeasureTheory.integral_id_weightedDiracSum_conjPair`,
  `MeasureTheory.integral_sq_weightedDiracSum_conjPair`,
  `MeasureTheory.weightedDiracSum_duplicate_apply_singleton`,
  `MeasureTheory.weightedDiracSum_negWeight_univ`,
  `MeasureTheory.ae_eq_one_weightedDiracSum_negWeight`,
  `MeasureTheory.integral_one_weightedDiracSum_negWeight_ne_signedSum`.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Definitions and basic algebraic identities -/

section Basic

variable {ι α : Type*} [MeasurableSpace α]

/-- Finite weighted Dirac combination measure indexed by a finite set `s : Finset ι`,
with node map `σ : ι → α` and real weights `ρ : ι → ℝ` clamped to `[0, ∞]` via `ENNReal.ofReal`.
Non-positive weights (`ρ i ≤ 0`) contribute `0`, and repeated nodes accumulate additively. -/
def weightedDiracFinsetSum (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ) : Measure α :=
  ∑ i ∈ s, ENNReal.ofReal (ρ i) • Measure.dirac (σ i)

/-- Finite weighted Dirac combination measure indexed by a finite type `[Fintype ι]`,
defined as `weightedDiracFinsetSum Finset.univ σ ρ`. -/
def weightedDiracSum [Fintype ι] (σ : ι → α) (ρ : ι → ℝ) : Measure α :=
  weightedDiracFinsetSum Finset.univ σ ρ

/-- Definitional expansion of `weightedDiracFinsetSum`. -/
theorem weightedDiracFinsetSum_def (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ) :
    weightedDiracFinsetSum s σ ρ = ∑ i ∈ s, ENNReal.ofReal (ρ i) • Measure.dirac (σ i) := rfl

/-- Definitional expansion of `weightedDiracSum` in terms of `weightedDiracFinsetSum`. -/
theorem weightedDiracSum_def [Fintype ι] (σ : ι → α) (ρ : ι → ℝ) :
    weightedDiracSum σ ρ = weightedDiracFinsetSum Finset.univ σ ρ := rfl

/-- Expansion of `weightedDiracSum` as a sum over all indices. -/
theorem weightedDiracSum_eq_sum [Fintype ι] (σ : ι → α) (ρ : ι → ℝ) :
    weightedDiracSum σ ρ = ∑ i, ENNReal.ofReal (ρ i) • Measure.dirac (σ i) := rfl

/-- The empty weighted Dirac combination is the zero measure. -/
@[simp, grind =]
theorem weightedDiracFinsetSum_empty (σ : ι → α) (ρ : ι → ℝ) :
    weightedDiracFinsetSum (∅ : Finset ι) σ ρ = 0 := by
  simp [weightedDiracFinsetSum]

/-- A singleton weighted Dirac combination is a single scaled Dirac measure. -/
@[simp, grind =]
theorem weightedDiracFinsetSum_singleton (i : ι) (σ : ι → α) (ρ : ι → ℝ) :
    weightedDiracFinsetSum {i} σ ρ = ENNReal.ofReal (ρ i) • Measure.dirac (σ i) := by
  simp [weightedDiracFinsetSum]

/-- Inserting a fresh index splits off the corresponding weighted Dirac mass. -/
theorem weightedDiracFinsetSum_insert [DecidableEq ι] {i : ι} {s : Finset ι} (hi : i ∉ s)
    (σ : ι → α) (ρ : ι → ℝ) :
    weightedDiracFinsetSum (insert i s) σ ρ =
      ENNReal.ofReal (ρ i) • Measure.dirac (σ i) + weightedDiracFinsetSum s σ ρ := by
  simp [weightedDiracFinsetSum, Finset.sum_insert hi]

/-- A weighted Dirac combination over a disjoint union splits additively. -/
theorem weightedDiracFinsetSum_union [DecidableEq ι] {s t : Finset ι} (h : Disjoint s t)
    (σ : ι → α) (ρ : ι → ℝ) :
    weightedDiracFinsetSum (s ∪ t) σ ρ =
      weightedDiracFinsetSum s σ ρ + weightedDiracFinsetSum t σ ρ := by
  simp [weightedDiracFinsetSum, Finset.sum_union h]

private lemma ofReal_max_zero (r : ℝ) : ENNReal.ofReal (max r 0) = ENNReal.ofReal r := by
  by_cases hr : 0 ≤ r
  · rw [max_eq_left hr]
  · rw [max_eq_right (le_of_not_ge hr), ENNReal.ofReal_zero,
      ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hr)]

/-- Replacing real weights by their positive parts leaves `weightedDiracFinsetSum` unchanged. -/
@[simp]
theorem weightedDiracFinsetSum_max_zero (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ) :
    weightedDiracFinsetSum s σ (fun i ↦ max (ρ i) 0) = weightedDiracFinsetSum s σ ρ := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ofReal_max_zero]

/-- Replacing real weights by their positive parts leaves `weightedDiracSum` unchanged. -/
@[simp]
theorem weightedDiracSum_max_zero [Fintype ι] (σ : ι → α) (ρ : ι → ℝ) :
    weightedDiracSum σ (fun i ↦ max (ρ i) 0) = weightedDiracSum σ ρ :=
  weightedDiracFinsetSum_max_zero Finset.univ σ ρ

/-- Zero weights produce the zero measure for `weightedDiracFinsetSum`. -/
@[simp, grind =]
theorem weightedDiracFinsetSum_zero_weights (s : Finset ι) (σ : ι → α) :
    weightedDiracFinsetSum s σ 0 = 0 := by
  simp [weightedDiracFinsetSum]

/-- Zero weights produce the zero measure for `weightedDiracSum`. -/
@[simp, grind =]
theorem weightedDiracSum_zero_weights [Fintype ι] (σ : ι → α) :
    weightedDiracSum σ 0 = 0 := by
  simp [weightedDiracSum]

/-- If every weight on `s` is non-positive, `weightedDiracFinsetSum` is the zero measure. -/
theorem weightedDiracFinsetSum_eq_zero_of_nonpos {s : Finset ι} {σ : ι → α} {ρ : ι → ℝ}
    (hρ : ∀ i ∈ s, ρ i ≤ 0) : weightedDiracFinsetSum s σ ρ = 0 := by
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [ENNReal.ofReal_eq_zero.mpr (hρ i hi), zero_smul]

/-- If every weight is non-positive, `weightedDiracSum` is the zero measure. -/
theorem weightedDiracSum_eq_zero_of_nonpos [Fintype ι] {σ : ι → α} {ρ : ι → ℝ}
    (hρ : ∀ i, ρ i ≤ 0) : weightedDiracSum σ ρ = 0 :=
  weightedDiracFinsetSum_eq_zero_of_nonpos fun i _ ↦ hρ i

/-- Dropping indices whose weights are non-positive leaves `weightedDiracFinsetSum` unchanged. -/
theorem weightedDiracFinsetSum_eq_of_nonpos_diff {s t : Finset ι} (hts : t ⊆ s)
    (σ : ι → α) (ρ : ι → ℝ) (h : ∀ i ∈ s, i ∉ t → ρ i ≤ 0) :
    weightedDiracFinsetSum s σ ρ = weightedDiracFinsetSum t σ ρ := by
  symm
  refine Finset.sum_subset hts fun i his hit ↦ ?_
  rw [ENNReal.ofReal_eq_zero.mpr (h i his hit), zero_smul]

/-- With constant weight `1`, `weightedDiracFinsetSum` is the unweighted sum of Dirac measures. -/
theorem weightedDiracFinsetSum_ones (s : Finset ι) (σ : ι → α) :
    weightedDiracFinsetSum s σ (fun _ ↦ 1) = ∑ i ∈ s, Measure.dirac (σ i) := by
  simp [weightedDiracFinsetSum]

/-- Congruence for `weightedDiracFinsetSum` when nodes and weights agree on `s`. -/
theorem weightedDiracFinsetSum_congr {s : Finset ι} {σ₁ σ₂ : ι → α} {ρ₁ ρ₂ : ι → ℝ}
    (hσ : ∀ i ∈ s, σ₁ i = σ₂ i) (hρ : ∀ i ∈ s, ρ₁ i = ρ₂ i) :
    weightedDiracFinsetSum s σ₁ ρ₁ = weightedDiracFinsetSum s σ₂ ρ₂ :=
  Finset.sum_congr rfl fun i hi ↦ by rw [hσ i hi, hρ i hi]

/-- Scaling weights by a nonnegative constant scales `weightedDiracFinsetSum` accordingly. -/
theorem weightedDiracFinsetSum_smul {c : ℝ} (hc : 0 ≤ c) (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ) :
    weightedDiracFinsetSum s σ (fun i ↦ c * ρ i) =
      ENNReal.ofReal c • weightedDiracFinsetSum s σ ρ := by
  rw [weightedDiracFinsetSum, weightedDiracFinsetSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_mul hc, smul_smul]

/-- For nonnegative weight functions, `weightedDiracFinsetSum` is additive in the weights. -/
theorem weightedDiracFinsetSum_add_weights {s : Finset ι} (σ : ι → α) {ρ₁ ρ₂ : ι → ℝ}
    (h₁ : ∀ i ∈ s, 0 ≤ ρ₁ i) (h₂ : ∀ i ∈ s, 0 ≤ ρ₂ i) :
    weightedDiracFinsetSum s σ (fun i ↦ ρ₁ i + ρ₂ i) =
      weightedDiracFinsetSum s σ ρ₁ + weightedDiracFinsetSum s σ ρ₂ := by
  rw [weightedDiracFinsetSum, weightedDiracFinsetSum, weightedDiracFinsetSum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [ENNReal.ofReal_add (h₁ i hi) (h₂ i hi), add_smul]

end Basic

/-! ### Evaluation, total mass, finiteness, and probability normalization -/

section Apply

variable {ι α : Type*} [MeasurableSpace α]

/-- Evaluation of `weightedDiracFinsetSum` on a measurable set `A`. -/
theorem weightedDiracFinsetSum_apply (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ)
    {A : Set α} (hA : MeasurableSet A) :
    weightedDiracFinsetSum s σ ρ A = ∑ i ∈ s, ENNReal.ofReal (ρ i) * A.indicator 1 (σ i) := by
  simp [weightedDiracFinsetSum, Measure.dirac_apply' _ hA]

/-- Evaluation of `weightedDiracSum` on a measurable set `A`. -/
theorem weightedDiracSum_apply [Fintype ι] (σ : ι → α) (ρ : ι → ℝ)
    {A : Set α} (hA : MeasurableSet A) :
    weightedDiracSum σ ρ A = ∑ i, ENNReal.ofReal (ρ i) * A.indicator 1 (σ i) :=
  weightedDiracFinsetSum_apply Finset.univ σ ρ hA

/-- Evaluation of `weightedDiracFinsetSum` on an arbitrary set when singletons are measurable. -/
theorem weightedDiracFinsetSum_apply_of_measurableSingleton [MeasurableSingletonClass α]
    (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ) (A : Set α) :
    weightedDiracFinsetSum s σ ρ A = ∑ i ∈ s, ENNReal.ofReal (ρ i) * A.indicator 1 (σ i) := by
  simp [weightedDiracFinsetSum, Measure.dirac_apply]

/-- Evaluation of `weightedDiracSum` on an arbitrary set when singletons are measurable. -/
theorem weightedDiracSum_apply_of_measurableSingleton [Fintype ι] [MeasurableSingletonClass α]
    (σ : ι → α) (ρ : ι → ℝ) (A : Set α) :
    weightedDiracSum σ ρ A = ∑ i, ENNReal.ofReal (ρ i) * A.indicator 1 (σ i) :=
  weightedDiracFinsetSum_apply_of_measurableSingleton Finset.univ σ ρ A

/-- Total mass of `weightedDiracFinsetSum` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem weightedDiracFinsetSum_univ (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ) :
    weightedDiracFinsetSum s σ ρ Set.univ = ∑ i ∈ s, ENNReal.ofReal (ρ i) := by
  simp [weightedDiracFinsetSum_apply _ _ _ MeasurableSet.univ]

/-- Total mass of `weightedDiracSum` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem weightedDiracSum_univ [Fintype ι] (σ : ι → α) (ρ : ι → ℝ) :
    weightedDiracSum σ ρ Set.univ = ∑ i, ENNReal.ofReal (ρ i) :=
  weightedDiracFinsetSum_univ Finset.univ σ ρ

/-- Total mass of `weightedDiracFinsetSum` when all weights on `s` are nonnegative. -/
theorem weightedDiracFinsetSum_univ_of_nonneg {s : Finset ι} (σ : ι → α) {ρ : ι → ℝ}
    (hρ : ∀ i ∈ s, 0 ≤ ρ i) :
    weightedDiracFinsetSum s σ ρ Set.univ = ENNReal.ofReal (∑ i ∈ s, ρ i) := by
  rw [weightedDiracFinsetSum_univ, ENNReal.ofReal_sum_of_nonneg hρ]

/-- Total mass of `weightedDiracSum` when all weights are nonnegative. -/
theorem weightedDiracSum_univ_of_nonneg [Fintype ι] (σ : ι → α) {ρ : ι → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) :
    weightedDiracSum σ ρ Set.univ = ENNReal.ofReal (∑ i, ρ i) :=
  weightedDiracFinsetSum_univ_of_nonneg σ fun i _ ↦ hρ i

/-- Every finite weighted Dirac combination is a finite measure. -/
instance instIsFiniteMeasureWeightedDiracFinsetSum (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ) :
    IsFiniteMeasure (weightedDiracFinsetSum s σ ρ) :=
  ⟨by
    rw [weightedDiracFinsetSum_univ]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩

/-- Every `weightedDiracSum` over a finite index type is a finite measure. -/
instance instIsFiniteMeasureWeightedDiracSum [Fintype ι] (σ : ι → α) (ρ : ι → ℝ) :
    IsFiniteMeasure (weightedDiracSum σ ρ) :=
  instIsFiniteMeasureWeightedDiracFinsetSum Finset.univ σ ρ

/-- Real-valued total mass of `weightedDiracFinsetSum`. -/
@[simp, grind =]
theorem weightedDiracFinsetSum_real_univ (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ) :
    (weightedDiracFinsetSum s σ ρ).real Set.univ = ∑ i ∈ s, max (ρ i) 0 := by
  rw [measureReal_def, weightedDiracFinsetSum_univ,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_ofReal'

/-- Real-valued total mass of `weightedDiracSum`. -/
@[simp, grind =]
theorem weightedDiracSum_real_univ [Fintype ι] (σ : ι → α) (ρ : ι → ℝ) :
    (weightedDiracSum σ ρ).real Set.univ = ∑ i, max (ρ i) 0 :=
  weightedDiracFinsetSum_real_univ Finset.univ σ ρ

/-- Real-valued total mass of `weightedDiracFinsetSum` under nonnegative weights. -/
theorem weightedDiracFinsetSum_real_univ_of_nonneg {s : Finset ι} (σ : ι → α) {ρ : ι → ℝ}
    (hρ : ∀ i ∈ s, 0 ≤ ρ i) :
    (weightedDiracFinsetSum s σ ρ).real Set.univ = ∑ i ∈ s, ρ i := by
  rw [weightedDiracFinsetSum_real_univ]
  exact Finset.sum_congr rfl fun i hi ↦ max_eq_left (hρ i hi)

/-- Real-valued total mass of `weightedDiracSum` under nonnegative weights. -/
theorem weightedDiracSum_real_univ_of_nonneg [Fintype ι] (σ : ι → α) {ρ : ι → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) :
    (weightedDiracSum σ ρ).real Set.univ = ∑ i, ρ i :=
  weightedDiracFinsetSum_real_univ_of_nonneg σ fun i _ ↦ hρ i

/-- A `weightedDiracSum` with nonnegative real weights summing to `1` is a probability measure. -/
theorem isProbabilityMeasure_weightedDiracSum [Fintype ι] (σ : ι → α) {ρ : ι → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (hsum : ∑ i, ρ i = 1) :
    IsProbabilityMeasure (weightedDiracSum σ ρ) := by
  have hnn : ∑ i, (ρ i).toNNReal = 1 := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, Real.coe_toNNReal', NNReal.coe_one]
    exact (Finset.sum_congr rfl fun i _ ↦ max_eq_left (hρ i)).trans hsum
  have heq : weightedDiracSum σ ρ = ∑ i, (ρ i).toNNReal • Measure.dirac (σ i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal, ENNReal.smul_def]
  rw [heq]
  exact TauCeti.isProbabilityMeasure_sum_smul_dirac hnn σ

end Apply

/-! ### Almost everywhere characterization and support -/

section Support

variable {ι α : Type*} [MeasurableSpace α]

private lemma ae_ofReal_smul_measure_iff {r : ℝ} (hr : 0 < r) {μ : Measure α} {p : α → Prop} :
    (∀ᵐ x ∂(ENNReal.ofReal r • μ), p x) ↔ ∀ᵐ x ∂μ, p x := by
  simp [ae_iff, (ENNReal.ofReal_pos.mpr hr).ne']

/-- Almost everywhere characterization for a measurable predicate `P` without requiring
`[MeasurableSingletonClass α]`. -/
theorem ae_weightedDiracFinsetSum_iff_of_measurableSet {s : Finset ι} {σ : ι → α} {ρ : ι → ℝ}
    {P : α → Prop} (hP : MeasurableSet {x | P x}) :
    (∀ᵐ x ∂weightedDiracFinsetSum s σ ρ, P x) ↔ ∀ i ∈ s, 0 < ρ i → P (σ i) := by
  rw [weightedDiracFinsetSum, ae_finsetSum_measure_iff]
  refine forall₂_congr fun i _ ↦ ?_
  by_cases hpos : 0 < ρ i
  · simp [hpos, ae_dirac_iff hP]
  · simp [hpos, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hpos)]

/-- Almost everywhere characterization for `weightedDiracFinsetSum` when singletons are measurable:
no measurability assumption on `P` is needed. -/
@[simp, grind =]
theorem ae_weightedDiracFinsetSum_iff [MeasurableSingletonClass α] {s : Finset ι} {σ : ι → α}
    {ρ : ι → ℝ} {P : α → Prop} :
    (∀ᵐ x ∂weightedDiracFinsetSum s σ ρ, P x) ↔ ∀ i ∈ s, 0 < ρ i → P (σ i) := by
  rw [weightedDiracFinsetSum, ae_finsetSum_measure_iff]
  refine forall₂_congr fun i _ ↦ ?_
  by_cases hpos : 0 < ρ i
  · simp [hpos]
  · simp [hpos, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hpos)]

/-- Almost everywhere characterization for `weightedDiracSum` when singletons are measurable. -/
@[simp, grind =]
theorem ae_weightedDiracSum_iff [Fintype ι] [MeasurableSingletonClass α] {σ : ι → α} {ρ : ι → ℝ}
    {P : α → Prop} :
    (∀ᵐ x ∂weightedDiracSum σ ρ, P x) ↔ ∀ i, 0 < ρ i → P (σ i) := by
  simp [weightedDiracSum]

/-- Almost every point under `weightedDiracFinsetSum` is a node `σ i` with `i ∈ s` and `0 < ρ i`. -/
theorem ae_exists_pos_eq_weightedDiracFinsetSum [MeasurableSingletonClass α]
    (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ) :
    ∀ᵐ x ∂weightedDiracFinsetSum s σ ρ, ∃ i ∈ s, 0 < ρ i ∧ x = σ i :=
  ae_weightedDiracFinsetSum_iff.mpr fun i hi hpos ↦ ⟨i, hi, hpos, rfl⟩

/-- Almost every point under `weightedDiracSum` lies in `Set.range σ`. -/
theorem ae_mem_range_weightedDiracSum [Fintype ι] [MeasurableSingletonClass α]
    (σ : ι → α) (ρ : ι → ℝ) :
    ∀ᵐ x ∂weightedDiracSum σ ρ, x ∈ Set.range σ :=
  ae_weightedDiracSum_iff.mpr fun i _ ↦ ⟨i, rfl⟩

/-- A `weightedDiracFinsetSum` vanishes on any measurable set avoiding all positively weighted
nodes. -/
theorem weightedDiracFinsetSum_eq_zero_of_disjoint {s : Finset ι} {σ : ι → α} {ρ : ι → ℝ}
    {A : Set α} (hA : MeasurableSet A) (hdisj : ∀ i ∈ s, 0 < ρ i → σ i ∉ A) :
    weightedDiracFinsetSum s σ ρ A = 0 := by
  rw [weightedDiracFinsetSum_apply _ _ _ hA]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  by_cases hpos : 0 < ρ i
  · rw [Set.indicator_of_notMem (hdisj i hi hpos), mul_zero]
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hpos), zero_mul]

/-- Restricting `weightedDiracFinsetSum` to a measurable set containing all positively weighted
nodes leaves the measure unchanged. -/
theorem restrict_weightedDiracFinsetSum_eq_self {s : Finset ι} {σ : ι → α} {ρ : ι → ℝ}
    {S : Set α} (hS : MeasurableSet S) (hsub : ∀ i ∈ s, 0 < ρ i → σ i ∈ S) :
    (weightedDiracFinsetSum s σ ρ).restrict S = weightedDiracFinsetSum s σ ρ := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  exact ae_weightedDiracFinsetSum_iff_of_measurableSet hS |>.mpr hsub

/-- Restricting `weightedDiracSum` to a measurable set containing all positively weighted nodes
leaves the measure unchanged. -/
theorem restrict_weightedDiracSum_eq_self [Fintype ι] {σ : ι → α} {ρ : ι → ℝ}
    {S : Set α} (hS : MeasurableSet S) (hsub : ∀ i, 0 < ρ i → σ i ∈ S) :
    (weightedDiracSum σ ρ).restrict S = weightedDiracSum σ ρ :=
  restrict_weightedDiracFinsetSum_eq_self hS fun i _ ↦ hsub i

end Support

/-! ### Lebesgue integration -/

section LIntegral

variable {ι α : Type*} [MeasurableSpace α]

/-- Lebesgue integral of a measurable `ℝ≥0∞`-valued function against `weightedDiracFinsetSum`. -/
theorem lintegral_weightedDiracFinsetSum (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂weightedDiracFinsetSum s σ ρ) = ∑ i ∈ s, ENNReal.ofReal (ρ i) * f (σ i) := by
  simp [weightedDiracFinsetSum, lintegral_finsetSum_measure, lintegral_dirac' _ hf]

/-- Lebesgue integral of a measurable `ℝ≥0∞`-valued function against `weightedDiracSum`. -/
theorem lintegral_weightedDiracSum [Fintype ι] (σ : ι → α) (ρ : ι → ℝ)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂weightedDiracSum σ ρ) = ∑ i, ENNReal.ofReal (ρ i) * f (σ i) :=
  lintegral_weightedDiracFinsetSum Finset.univ σ ρ hf

/-- Lebesgue integral of an arbitrary `ℝ≥0∞`-valued function against `weightedDiracFinsetSum`
when singletons are measurable. -/
theorem lintegral_weightedDiracFinsetSum_of_measurableSingleton [MeasurableSingletonClass α]
    (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ) (f : α → ℝ≥0∞) :
    (∫⁻ x, f x ∂weightedDiracFinsetSum s σ ρ) = ∑ i ∈ s, ENNReal.ofReal (ρ i) * f (σ i) := by
  simp [weightedDiracFinsetSum, lintegral_finsetSum_measure]

/-- Lebesgue integral of an arbitrary `ℝ≥0∞`-valued function against `weightedDiracSum` when
singletons are measurable. -/
theorem lintegral_weightedDiracSum_of_measurableSingleton [Fintype ι] [MeasurableSingletonClass α]
    (σ : ι → α) (ρ : ι → ℝ) (f : α → ℝ≥0∞) :
    (∫⁻ x, f x ∂weightedDiracSum σ ρ) = ∑ i, ENNReal.ofReal (ρ i) * f (σ i) :=
  lintegral_weightedDiracFinsetSum_of_measurableSingleton Finset.univ σ ρ f

/-- Unit-weight specialization linking directly to `MeasureTheory.lintegral_finsetSum_dirac`. -/
theorem lintegral_weightedDiracFinsetSum_ones (s : Finset ι) (σ : ι → α)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂weightedDiracFinsetSum s σ (fun _ ↦ 1)) = ∑ i ∈ s, f (σ i) := by
  rw [weightedDiracFinsetSum_ones]
  exact lintegral_finsetSum_dirac s σ hf

/-- Set Lebesgue integral of a measurable `ℝ≥0∞`-valued function over a measurable set `S`. -/
theorem setLIntegral_weightedDiracFinsetSum (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ)
    {S : Set α} (hS : MeasurableSet S) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in S, f x ∂weightedDiracFinsetSum s σ ρ) =
      ∑ i ∈ s, ENNReal.ofReal (ρ i) * S.indicator f (σ i) := by
  rw [← lintegral_indicator hS]
  exact lintegral_weightedDiracFinsetSum s σ ρ (hf.indicator hS)

end LIntegral

/-! ### Bochner integrability and exact integral formulas -/

section Bochner

variable {ι α E : Type*} [MeasurableSpace α]

/-- Every strongly measurable function into a seminormed additive commutative group is Bochner
integrable against `weightedDiracFinsetSum`, without requiring `[MeasurableSingletonClass α]`. -/
theorem integrable_weightedDiracFinsetSum' [SeminormedAddCommGroup E]
    (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ) {f : α → E} (hf : StronglyMeasurable f) :
    Integrable f (weightedDiracFinsetSum s σ ρ) := by
  rw [weightedDiracFinsetSum, integrable_finsetSum_measure]
  intro i _
  exact (integrable_dirac' hf (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top

/-- When singletons are measurable, every function into a seminormed additive commutative group
is Bochner integrable against `weightedDiracFinsetSum`. -/
theorem integrable_weightedDiracFinsetSum [MeasurableSingletonClass α] [SeminormedAddCommGroup E]
    (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ) (f : α → E) :
    Integrable f (weightedDiracFinsetSum s σ ρ) := by
  rw [weightedDiracFinsetSum, integrable_finsetSum_measure]
  intro i _
  exact (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top

/-- Every strongly measurable function is Bochner integrable against `weightedDiracSum`. -/
theorem integrable_weightedDiracSum' [Fintype ι] [SeminormedAddCommGroup E]
    (σ : ι → α) (ρ : ι → ℝ) {f : α → E} (hf : StronglyMeasurable f) :
    Integrable f (weightedDiracSum σ ρ) :=
  integrable_weightedDiracFinsetSum' Finset.univ σ ρ hf

/-- When singletons are measurable, every function is Bochner integrable against
`weightedDiracSum`. -/
theorem integrable_weightedDiracSum [Fintype ι] [MeasurableSingletonClass α]
    [SeminormedAddCommGroup E] (σ : ι → α) (ρ : ι → ℝ) (f : α → E) :
    Integrable f (weightedDiracSum σ ρ) :=
  integrable_weightedDiracFinsetSum Finset.univ σ ρ f

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- General Bochner integral formula against `weightedDiracFinsetSum` for strongly measurable `f`,
with no sign hypothesis on `ρ`. -/
theorem integral_weightedDiracFinsetSum' (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ)
    {f : α → E} (hf : StronglyMeasurable f) :
    ∫ x, f x ∂weightedDiracFinsetSum s σ ρ = ∑ i ∈ s, max (ρ i) 0 • f (σ i) := by
  rw [weightedDiracFinsetSum,
    integral_finsetSum_measure fun i _ ↦
      (integrable_dirac' hf eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal', integral_dirac' _ _ hf]

/-- General Bochner integral formula against `weightedDiracFinsetSum` when singletons are
measurable, with no measurability hypothesis on `f` and no sign hypothesis on `ρ`. -/
theorem integral_weightedDiracFinsetSum [MeasurableSingletonClass α]
    (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ) (f : α → E) :
    ∫ x, f x ∂weightedDiracFinsetSum s σ ρ = ∑ i ∈ s, max (ρ i) 0 • f (σ i) := by
  rw [weightedDiracFinsetSum,
    integral_finsetSum_measure fun i _ ↦
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal', integral_dirac]

/-- General Bochner integral formula against `weightedDiracSum` for strongly measurable `f`. -/
theorem integral_weightedDiracSum' [Fintype ι] (σ : ι → α) (ρ : ι → ℝ)
    {f : α → E} (hf : StronglyMeasurable f) :
    ∫ x, f x ∂weightedDiracSum σ ρ = ∑ i, max (ρ i) 0 • f (σ i) :=
  integral_weightedDiracFinsetSum' Finset.univ σ ρ hf

/-- General Bochner integral formula against `weightedDiracSum` when singletons are measurable. -/
theorem integral_weightedDiracSum [Fintype ι] [MeasurableSingletonClass α]
    (σ : ι → α) (ρ : ι → ℝ) (f : α → E) :
    ∫ x, f x ∂weightedDiracSum σ ρ = ∑ i, max (ρ i) 0 • f (σ i) :=
  integral_weightedDiracFinsetSum Finset.univ σ ρ f

/-- Bochner integral against `weightedDiracFinsetSum` for strongly measurable `f` and nonnegative
weights. -/
theorem integral_weightedDiracFinsetSum_of_nonneg' {s : Finset ι} (σ : ι → α) {ρ : ι → ℝ}
    (hρ : ∀ i ∈ s, 0 ≤ ρ i) {f : α → E} (hf : StronglyMeasurable f) :
    ∫ x, f x ∂weightedDiracFinsetSum s σ ρ = ∑ i ∈ s, ρ i • f (σ i) := by
  rw [integral_weightedDiracFinsetSum' s σ ρ hf]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [max_eq_left (hρ i hi)]

/-- Bochner integral against `weightedDiracFinsetSum` for nonnegative weights when singletons are
measurable. -/
theorem integral_weightedDiracFinsetSum_of_nonneg [MeasurableSingletonClass α]
    {s : Finset ι} (σ : ι → α) {ρ : ι → ℝ} (hρ : ∀ i ∈ s, 0 ≤ ρ i) (f : α → E) :
    ∫ x, f x ∂weightedDiracFinsetSum s σ ρ = ∑ i ∈ s, ρ i • f (σ i) := by
  rw [integral_weightedDiracFinsetSum s σ ρ f]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [max_eq_left (hρ i hi)]

/-- Bochner integral against `weightedDiracSum` for strongly measurable `f` and nonnegative
weights. -/
theorem integral_weightedDiracSum_of_nonneg' [Fintype ι] (σ : ι → α) {ρ : ι → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) {f : α → E} (hf : StronglyMeasurable f) :
    ∫ x, f x ∂weightedDiracSum σ ρ = ∑ i, ρ i • f (σ i) :=
  integral_weightedDiracFinsetSum_of_nonneg' σ (fun i _ ↦ hρ i) hf

/-- Bochner integral against `weightedDiracSum` for nonnegative weights when singletons are
measurable. -/
theorem integral_weightedDiracSum_of_nonneg [Fintype ι] [MeasurableSingletonClass α]
    (σ : ι → α) {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (f : α → E) :
    ∫ x, f x ∂weightedDiracSum σ ρ = ∑ i, ρ i • f (σ i) :=
  integral_weightedDiracFinsetSum_of_nonneg σ (fun i _ ↦ hρ i) f

/-- Set Bochner integral against `weightedDiracFinsetSum` over a measurable set `S` for strongly
measurable `f`. -/
theorem setIntegral_weightedDiracFinsetSum' (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ)
    {S : Set α} (hS : MeasurableSet S) {f : α → E} (hf : StronglyMeasurable f) :
    ∫ x in S, f x ∂weightedDiracFinsetSum s σ ρ =
      ∑ i ∈ s, max (ρ i) 0 • S.indicator f (σ i) := by
  rw [← integral_indicator hS]
  exact integral_weightedDiracFinsetSum' s σ ρ (hf.indicator hS)

/-- Set Bochner integral against `weightedDiracFinsetSum` over a measurable set `S` when
singletons are measurable. -/
theorem setIntegral_weightedDiracFinsetSum [MeasurableSingletonClass α]
    (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ) {S : Set α} (hS : MeasurableSet S) (f : α → E) :
    ∫ x in S, f x ∂weightedDiracFinsetSum s σ ρ =
      ∑ i ∈ s, max (ρ i) 0 • S.indicator f (σ i) := by
  rw [← integral_indicator hS]
  exact integral_weightedDiracFinsetSum s σ ρ (S.indicator f)

/-- Set Bochner integral against `weightedDiracFinsetSum` under nonnegative weights for strongly
measurable `f`. -/
theorem setIntegral_weightedDiracFinsetSum_of_nonneg' {s : Finset ι} (σ : ι → α) {ρ : ι → ℝ}
    (hρ : ∀ i ∈ s, 0 ≤ ρ i) {S : Set α} (hS : MeasurableSet S)
    {f : α → E} (hf : StronglyMeasurable f) :
    ∫ x in S, f x ∂weightedDiracFinsetSum s σ ρ = ∑ i ∈ s, ρ i • S.indicator f (σ i) := by
  rw [setIntegral_weightedDiracFinsetSum' s σ ρ hS hf]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [max_eq_left (hρ i hi)]

/-- Set Bochner integral against `weightedDiracFinsetSum` under nonnegative weights when
singletons are measurable. -/
theorem setIntegral_weightedDiracFinsetSum_of_nonneg [MeasurableSingletonClass α]
    {s : Finset ι} (σ : ι → α) {ρ : ι → ℝ} (hρ : ∀ i ∈ s, 0 ≤ ρ i)
    {S : Set α} (hS : MeasurableSet S) (f : α → E) :
    ∫ x in S, f x ∂weightedDiracFinsetSum s σ ρ = ∑ i ∈ s, ρ i • S.indicator f (σ i) := by
  rw [setIntegral_weightedDiracFinsetSum s σ ρ hS f]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [max_eq_left (hρ i hi)]

/-- Set Bochner integral over a measurable set containing all positively weighted nodes, for
strongly measurable `f`. -/
theorem setIntegral_weightedDiracFinsetSum_of_subset' {s : Finset ι} (σ : ι → α) (ρ : ι → ℝ)
    {S : Set α} (hS : MeasurableSet S) (hsub : ∀ i ∈ s, 0 < ρ i → σ i ∈ S)
    {f : α → E} (hf : StronglyMeasurable f) :
    ∫ x in S, f x ∂weightedDiracFinsetSum s σ ρ = ∑ i ∈ s, max (ρ i) 0 • f (σ i) := by
  rw [restrict_weightedDiracFinsetSum_eq_self hS hsub,
    integral_weightedDiracFinsetSum' s σ ρ hf]

/-- Set Bochner integral over a measurable set containing all positively weighted nodes, when
singletons are measurable. -/
theorem setIntegral_weightedDiracFinsetSum_of_subset [MeasurableSingletonClass α]
    {s : Finset ι} (σ : ι → α) (ρ : ι → ℝ) {S : Set α} (hS : MeasurableSet S)
    (hsub : ∀ i ∈ s, 0 < ρ i → σ i ∈ S) (f : α → E) :
    ∫ x in S, f x ∂weightedDiracFinsetSum s σ ρ = ∑ i ∈ s, max (ρ i) 0 • f (σ i) := by
  rw [restrict_weightedDiracFinsetSum_eq_self hS hsub,
    integral_weightedDiracFinsetSum s σ ρ f]

/-- Set Bochner integral over a measurable set containing all positively weighted nodes, under
nonnegative weights. -/
theorem setIntegral_weightedDiracFinsetSum_of_subset_of_nonneg [MeasurableSingletonClass α]
    {s : Finset ι} (σ : ι → α) {ρ : ι → ℝ} (hρ : ∀ i ∈ s, 0 ≤ ρ i) {S : Set α}
    (hS : MeasurableSet S) (hsub : ∀ i ∈ s, 0 < ρ i → σ i ∈ S) (f : α → E) :
    ∫ x in S, f x ∂weightedDiracFinsetSum s σ ρ = ∑ i ∈ s, ρ i • f (σ i) := by
  rw [restrict_weightedDiracFinsetSum_eq_self hS hsub,
    integral_weightedDiracFinsetSum_of_nonneg σ hρ f]

/-- Set Bochner integral against `weightedDiracSum` over a measurable set `S` for strongly
measurable `f`. -/
theorem setIntegral_weightedDiracSum' [Fintype ι] (σ : ι → α) (ρ : ι → ℝ)
    {S : Set α} (hS : MeasurableSet S) {f : α → E} (hf : StronglyMeasurable f) :
    ∫ x in S, f x ∂weightedDiracSum σ ρ = ∑ i, max (ρ i) 0 • S.indicator f (σ i) :=
  setIntegral_weightedDiracFinsetSum' Finset.univ σ ρ hS hf

/-- Set Bochner integral against `weightedDiracSum` over a measurable set `S` when singletons are
measurable. -/
theorem setIntegral_weightedDiracSum [Fintype ι] [MeasurableSingletonClass α]
    (σ : ι → α) (ρ : ι → ℝ) {S : Set α} (hS : MeasurableSet S) (f : α → E) :
    ∫ x in S, f x ∂weightedDiracSum σ ρ = ∑ i, max (ρ i) 0 • S.indicator f (σ i) :=
  setIntegral_weightedDiracFinsetSum Finset.univ σ ρ hS f

/-- Set Bochner integral against `weightedDiracSum` under nonnegative weights when singletons are
measurable. -/
theorem setIntegral_weightedDiracSum_of_nonneg [Fintype ι] [MeasurableSingletonClass α]
    (σ : ι → α) {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {S : Set α} (hS : MeasurableSet S) (f : α → E) :
    ∫ x in S, f x ∂weightedDiracSum σ ρ = ∑ i, ρ i • S.indicator f (σ i) :=
  setIntegral_weightedDiracFinsetSum_of_nonneg σ (fun i _ ↦ hρ i) hS f

/-- Set Bochner integral against `weightedDiracSum` over a measurable set containing all positively
weighted nodes. -/
theorem setIntegral_weightedDiracSum_of_subset [Fintype ι] [MeasurableSingletonClass α]
    (σ : ι → α) (ρ : ι → ℝ) {S : Set α} (hS : MeasurableSet S)
    (hsub : ∀ i, 0 < ρ i → σ i ∈ S) (f : α → E) :
    ∫ x in S, f x ∂weightedDiracSum σ ρ = ∑ i, max (ρ i) 0 • f (σ i) :=
  setIntegral_weightedDiracFinsetSum_of_subset σ ρ hS (fun i _ ↦ hsub i) f

/-- Set Bochner integral against `weightedDiracSum` over a measurable set containing all positively
weighted nodes, under nonnegative weights. -/
theorem setIntegral_weightedDiracSum_of_subset_of_nonneg [Fintype ι] [MeasurableSingletonClass α]
    (σ : ι → α) {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {S : Set α} (hS : MeasurableSet S)
    (hsub : ∀ i, 0 < ρ i → σ i ∈ S) (f : α → E) :
    ∫ x in S, f x ∂weightedDiracSum σ ρ = ∑ i, ρ i • f (σ i) :=
  setIntegral_weightedDiracFinsetSum_of_subset_of_nonneg σ (fun i _ ↦ hρ i) hS
    (fun i _ ↦ hsub i) f

end Bochner

/-! ### Pushforwards, permutation invariance, and complex conjugation -/

section Pushforward

variable {ι κ α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Pushforward of `weightedDiracFinsetSum` along an almost everywhere measurable map,
reusing `Measure.map_dirac_of_aemeasurable`. -/
theorem map_weightedDiracFinsetSum_of_aemeasurable (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ)
    {g : α → β} (hg : AEMeasurable g (weightedDiracFinsetSum s σ ρ)) :
    (weightedDiracFinsetSum s σ ρ).map g = weightedDiracFinsetSum s (g ∘ σ) ρ := by
  have hg_term : ∀ i ∈ s, AEMeasurable g (ENNReal.ofReal (ρ i) • Measure.dirac (σ i)) := by
    intro i hi
    exact hg.mono_measure (Finset.single_le_sum (f := fun j ↦
      ENNReal.ofReal (ρ j) • Measure.dirac (σ j)) (fun _ _ ↦ Measure.zero_le _) hi)
  calc (weightedDiracFinsetSum s σ ρ).map g
      = ∑ i ∈ s, (ENNReal.ofReal (ρ i) • Measure.dirac (σ i)).map g := by
          ext A hA
          rw [Measure.map_apply_of_aemeasurable hg hA, weightedDiracFinsetSum,
            FunLike.coe_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply]
          exact Finset.sum_congr rfl fun i hi ↦
            (Measure.map_apply_of_aemeasurable (hg_term i hi) hA).symm
    _ = weightedDiracFinsetSum s (g ∘ σ) ρ := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          by_cases hpos : 0 < ρ i
          · have hgi : AEMeasurable g (Measure.dirac (σ i)) := by
              obtain ⟨g', hm, hae⟩ := hg_term i hi
              exact ⟨g', hm, (ae_ofReal_smul_measure_iff hpos).mp hae⟩
            rw [Measure.map_smul _ hgi, Measure.map_dirac_of_aemeasurable hgi, Function.comp_apply]
          · have hzero : ENNReal.ofReal (ρ i) = 0 := ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hpos)
            simp [hzero]

/-- Pushforward of `weightedDiracFinsetSum` along a measurable map. -/
theorem map_weightedDiracFinsetSum (s : Finset ι) (σ : ι → α) (ρ : ι → ℝ)
    {g : α → β} (hg : Measurable g) :
    (weightedDiracFinsetSum s σ ρ).map g = weightedDiracFinsetSum s (g ∘ σ) ρ :=
  map_weightedDiracFinsetSum_of_aemeasurable s σ ρ hg.aemeasurable

/-- Pushforward of `weightedDiracSum` along a measurable map. -/
theorem map_weightedDiracSum [Fintype ι] (σ : ι → α) (ρ : ι → ℝ)
    {g : α → β} (hg : Measurable g) :
    (weightedDiracSum σ ρ).map g = weightedDiracSum (g ∘ σ) ρ :=
  map_weightedDiracFinsetSum Finset.univ σ ρ hg

/-- Reindexing `weightedDiracSum` along a bijection `e : κ ≃ ι` leaves the measure unchanged. -/
theorem weightedDiracSum_comp_equiv [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (σ : ι → α) (ρ : ι → ℝ) :
    weightedDiracSum (σ ∘ e) (ρ ∘ e) = weightedDiracSum σ ρ := by
  simpa [weightedDiracSum, weightedDiracFinsetSum] using
    Equiv.sum_comp e (fun i ↦ ENNReal.ofReal (ρ i) • Measure.dirac (σ i))

/-- A measurable self-map `g : α → α` that permutes the nodes of `weightedDiracSum` while
preserving their weights is measure-preserving. -/
theorem measurePreserving_weightedDiracSum_of_perm [Fintype ι] {σ : ι → α} {ρ : ι → ℝ}
    {g : α → α} (hg : Measurable g) (τ : Equiv.Perm ι)
    (hσ : ∀ i, g (σ i) = σ (τ i)) (hρ : ∀ i, ρ (τ i) = ρ i) :
    MeasurePreserving g (weightedDiracSum σ ρ) (weightedDiracSum σ ρ) := by
  refine ⟨hg, ?_⟩
  rw [map_weightedDiracSum σ ρ hg]
  have h1 : g ∘ σ = σ ∘ τ := funext hσ
  have h2 : ρ = ρ ∘ τ := funext fun i ↦ (hρ i).symm
  conv_lhs => rw [h1, h2]
  exact weightedDiracSum_comp_equiv τ σ ρ

/-- Complex conjugation `star : ℂ → ℂ` preserves any `weightedDiracSum` on `ℂ` whose nodes and
weights are invariant under an index permutation. -/
theorem measurePreserving_star_weightedDiracSum_of_perm [Fintype ι] {σ : ι → ℂ} {ρ : ι → ℝ}
    (τ : Equiv.Perm ι) (hσ : ∀ i, star (σ i) = σ (τ i)) (hρ : ∀ i, ρ (τ i) = ρ i) :
    MeasurePreserving (star : ℂ → ℂ) (weightedDiracSum σ ρ) (weightedDiracSum σ ρ) :=
  measurePreserving_weightedDiracSum_of_perm continuous_star.measurable τ hσ hρ

end Pushforward

/-! ### Concrete witnesses and non-vacuity -/

section Witnesses

/-- The symmetric conjugate-pair measure `(1/2) δ_i + (1/2) δ_{-i}` on `ℂ` is a probability
measure. -/
theorem isProbabilityMeasure_weightedDiracSum_conjPair :
    IsProbabilityMeasure
      (weightedDiracSum ![Complex.I, -Complex.I] (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) := by
  refine isProbabilityMeasure_weightedDiracSum _ (fun _ ↦ by norm_num) ?_
  norm_num [Fin.sum_univ_two]

/-- Non-vacuity witness: the conjugate-pair weighted Dirac sum on `ℂ` is nonzero. -/
theorem weightedDiracSum_conjPair_ne_zero :
    weightedDiracSum ![Complex.I, -Complex.I] (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ≠ 0 := by
  have := isProbabilityMeasure_weightedDiracSum_conjPair
  exact IsProbabilityMeasure.ne_zero _

/-- Complex conjugation preserves the conjugate-pair weighted Dirac sum on `ℂ`. -/
theorem measurePreserving_star_weightedDiracSum_conjPair :
    MeasurePreserving (star : ℂ → ℂ)
      (weightedDiracSum ![Complex.I, -Complex.I] (fun _ : Fin 2 ↦ (1 / 2 : ℝ)))
      (weightedDiracSum ![Complex.I, -Complex.I] (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) := by
  refine measurePreserving_star_weightedDiracSum_of_perm (Equiv.swap (0 : Fin 2) 1) ?_ ?_
  · intro i
    fin_cases i <;> simp
  · intro _
    rfl

/-- First moment of the conjugate-pair measure on `ℂ`: `∫ z, z = 0`. -/
theorem integral_id_weightedDiracSum_conjPair :
    ∫ z : ℂ, z ∂weightedDiracSum ![Complex.I, -Complex.I] (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 0 := by
  rw [integral_weightedDiracSum_of_nonneg _ (fun _ ↦ by norm_num)]
  simp [Fin.sum_univ_two]

/-- Second moment of the conjugate-pair measure on `ℂ`: `∫ z, z ^ 2 = -1`. -/
theorem integral_sq_weightedDiracSum_conjPair :
    ∫ z : ℂ, z ^ 2 ∂weightedDiracSum ![Complex.I, -Complex.I] (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) =
      -1 := by
  rw [integral_weightedDiracSum_of_nonneg _ (fun _ ↦ by norm_num)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq, Complex.I_sq,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- Duplicate-node additivity witness: two copies of node `1 : ℝ` with weights `2` and `3`
accumulate to mass `5` at `{1}`. -/
theorem weightedDiracSum_duplicate_apply_singleton :
    weightedDiracSum (fun _ : Fin 2 ↦ (1 : ℝ)) ![2, 3] ({1} : Set ℝ) = ENNReal.ofReal 5 := by
  rw [weightedDiracSum_apply_of_measurableSingleton, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.indicator_of_mem (Set.mem_singleton _),
    Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Negative-weight clamping witness: a weight of `-2` at `0` is clamped to `0`, leaving total
mass `3` from the positive weight at `1`. -/
theorem weightedDiracSum_negWeight_univ :
    weightedDiracSum (![(0 : ℝ), 1]) ![-2, 3] Set.univ = ENNReal.ofReal 3 := by
  rw [weightedDiracSum_univ, Fin.sum_univ_two]
  simp [ENNReal.ofReal_eq_zero.mpr (show (-2 : ℝ) ≤ 0 by norm_num)]

/-- Almost everywhere witness for negative-weight clamping: the node `0` with weight `-2` carries
zero mass, so `x = 1` holds almost everywhere. -/
theorem ae_eq_one_weightedDiracSum_negWeight :
    ∀ᵐ x ∂weightedDiracSum (![(0 : ℝ), 1]) ![-2, 3], x = 1 := by
  rw [ae_weightedDiracSum_iff]
  intro i hi
  fin_cases i
  · exfalso; norm_num at hi
  · rfl

/-- Bochner integral witness for negative-weight clamping: `∫ 1 = max (-2) 0 + max 3 0 = 3`. -/
theorem integral_one_weightedDiracSum_negWeight :
    ∫ _ : ℝ, (1 : ℝ) ∂weightedDiracSum (![(0 : ℝ), 1]) ![-2, 3] = 3 := by
  rw [integral_weightedDiracSum, Fin.sum_univ_two]
  norm_num

/-- Sharpness witness: dropping the nonnegativity hypothesis `0 ≤ ρ i` invalidates the unclamped
integral formula `∫ 1 = ∑ i, ρ i • 1` (`3 ≠ -2 + 3 = 1`). -/
theorem integral_one_weightedDiracSum_negWeight_ne_signedSum :
    (∫ _ : ℝ, (1 : ℝ) ∂weightedDiracSum (![(0 : ℝ), 1]) ![-2, 3]) ≠
      ∑ i : Fin 2, (![-2, 3] : Fin 2 → ℝ) i • (1 : ℝ) := by
  rw [integral_one_weightedDiracSum_negWeight, Fin.sum_univ_two]
  norm_num

end Witnesses

end MeasureTheory
