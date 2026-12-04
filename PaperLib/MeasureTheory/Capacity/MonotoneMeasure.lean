module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Monotone and Sub-Additive Set Functions on Measurable Spaces

This module defines extended-nonnegative-real monotone measures and sub-additive monotone
measures on measurable spaces, together with continuity from below, continuity at `∅`, continuity
from above, finite disjoint sub-additivity, and bridges from `MeasureTheory.Measure`.

## Main declarations

- `MeasureTheory.IsMonotoneMeasure`: predicate for set functions `μ : Set X → ℝ≥0∞` vanishing on
  `∅` and order-preserving on measurable sets, with `_def`, `_iff`, `.map_empty`, `.mono`, and
  `isMonotoneMeasure_toMeasure`.
- `MeasureTheory.IsSubadditiveMeasure`: predicate for monotone measures satisfying
  `μ (A ∪ B) ≤ μ A + μ B` on disjoint measurable sets, with `.biUnion_le_sum` and
  `isSubadditiveMeasure_toMeasure`.
- `MeasureTheory.IsContinuousFromBelow`, `MeasureTheory.IsContinuousAtEmpty`,
  `MeasureTheory.IsContinuousFromAbove`: sequential continuity conditions on measurable sets,
  with `IsContinuousFromAbove.isContinuousAtEmpty` and bridges from `MeasureTheory.Measure`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

section SetFunctions

variable {X : Type*} [MeasurableSpace X]

/-- An extended-nonnegative-real set function `μ : Set X → ℝ≥0∞` on a measurable space is a
*monotone measure* if `μ ∅ = 0` and `μ A ≤ μ B` whenever `A ⊆ B` are measurable sets. -/
def IsMonotoneMeasure (μ : Set X → ℝ≥0∞) : Prop :=
  μ ∅ = 0 ∧ ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → μ A ≤ μ B

/-- Definitional unfolding of `MeasureTheory.IsMonotoneMeasure`. -/
theorem isMonotoneMeasure_def (μ : Set X → ℝ≥0∞) :
    IsMonotoneMeasure μ ↔
      μ ∅ = 0 ∧ ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → μ A ≤ μ B :=
  Iff.rfl

/-- Logical characterization of `MeasureTheory.IsMonotoneMeasure`. -/
@[simp, grind =]
theorem isMonotoneMeasure_iff {μ : Set X → ℝ≥0∞} :
    IsMonotoneMeasure μ ↔
      μ ∅ = 0 ∧ ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → μ A ≤ μ B :=
  Iff.rfl

/-- A monotone measure vanishes on the empty set. -/
theorem IsMonotoneMeasure.map_empty {μ : Set X → ℝ≥0∞} (hμ : IsMonotoneMeasure μ) : μ ∅ = 0 :=
  hμ.1

/-- Monotonicity of a monotone measure on measurable sets. -/
theorem IsMonotoneMeasure.mono {μ : Set X → ℝ≥0∞} (hμ : IsMonotoneMeasure μ) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) : μ A ≤ μ B :=
  hμ.2 hA hB hAB

/-- Any `MeasureTheory.Measure` induces a monotone measure. -/
theorem isMonotoneMeasure_toMeasure (μ : Measure X) : IsMonotoneMeasure (fun A ↦ μ A) :=
  ⟨measure_empty, fun _ _ _ _ hAB ↦ measure_mono hAB⟩

/-- A monotone measure `μ` is *sub-additive* if `μ (A ∪ B) ≤ μ A + μ B` for all disjoint
measurable sets `A` and `B`. -/
def IsSubadditiveMeasure (μ : Set X → ℝ≥0∞) : Prop :=
  IsMonotoneMeasure μ ∧
    ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B → Disjoint A B → μ (A ∪ B) ≤ μ A + μ B

/-- Definitional unfolding of `MeasureTheory.IsSubadditiveMeasure`. -/
theorem isSubadditiveMeasure_def (μ : Set X → ℝ≥0∞) :
    IsSubadditiveMeasure μ ↔
      IsMonotoneMeasure μ ∧
        ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B → Disjoint A B → μ (A ∪ B) ≤ μ A + μ B :=
  Iff.rfl

/-- Logical characterization of `MeasureTheory.IsSubadditiveMeasure`. -/
@[simp, grind =]
theorem isSubadditiveMeasure_iff {μ : Set X → ℝ≥0∞} :
    IsSubadditiveMeasure μ ↔
      IsMonotoneMeasure μ ∧
        ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B → Disjoint A B → μ (A ∪ B) ≤ μ A + μ B :=
  Iff.rfl

/-- Every sub-additive monotone measure is a monotone measure. -/
theorem IsSubadditiveMeasure.isMonotoneMeasure {μ : Set X → ℝ≥0∞} (hμ : IsSubadditiveMeasure μ) :
    IsMonotoneMeasure μ :=
  hμ.1

/-- Binary disjoint sub-additivity extracted from `MeasureTheory.IsSubadditiveMeasure`. -/
theorem IsSubadditiveMeasure.subadditive {μ : Set X → ℝ≥0∞} (hμ : IsSubadditiveMeasure μ)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    μ (A ∪ B) ≤ μ A + μ B :=
  hμ.2 hA hB hAB

/-- Finite disjoint sub-additivity for a sub-additive monotone measure. -/
theorem IsSubadditiveMeasure.biUnion_le_sum {ι : Type*} {μ : Set X → ℝ≥0∞}
    (hμ : IsSubadditiveMeasure μ) (s : Finset ι) (A : ι → Set X)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hdisj : (s : Set ι).PairwiseDisjoint A) :
    μ (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ (A i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [hμ.isMonotoneMeasure.map_empty]
  | cons a t ha ih =>
    have hunion_eq : (⋃ i ∈ (Finset.cons a t ha), A i) = A a ∪ ⋃ i ∈ t, A i := by
      ext x; simp
    rw [hunion_eq, Finset.sum_cons]
    have ha_meas : MeasurableSet (A a) := hA a (Finset.mem_cons_self a t)
    have ht_meas : ∀ i ∈ t, MeasurableSet (A i) := fun i hi ↦ hA i (Finset.mem_cons_of_mem hi)
    have ht_union_meas : MeasurableSet (⋃ i ∈ t, A i) :=
      Finset.measurableSet_biUnion t ht_meas
    have hdisj_at : Disjoint (A a) (⋃ i ∈ t, A i) := by
      rw [disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_cons_self a t) (Finset.mem_cons_of_mem hi)
        (fun h ↦ ha (h ▸ hi))
    have ht_disj : (t : Set ι).PairwiseDisjoint A :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_cons _))
    exact (hμ.subadditive ha_meas ht_union_meas hdisj_at).trans
      (add_le_add le_rfl (ih ht_meas ht_disj))

/-- Any `MeasureTheory.Measure` induces a sub-additive monotone measure. -/
theorem isSubadditiveMeasure_toMeasure (μ : Measure X) : IsSubadditiveMeasure (fun A ↦ μ A) :=
  ⟨isMonotoneMeasure_toMeasure μ, fun _ _ _ _ _ ↦ measure_union_le _ _⟩

/-- A set function `μ` is *continuous from below* if `μ (A n) → μ (⋃ n, A n)` for every
increasing sequence of measurable sets `A`. -/
def IsContinuousFromBelow (μ : Set X → ℝ≥0∞) : Prop :=
  ∀ (A : ℕ → Set X), (∀ n, MeasurableSet (A n)) → Monotone A →
    Tendsto (fun n ↦ μ (A n)) atTop (nhds (μ (⋃ n, A n)))

/-- Definitional unfolding of `MeasureTheory.IsContinuousFromBelow`. -/
theorem isContinuousFromBelow_def (μ : Set X → ℝ≥0∞) :
    IsContinuousFromBelow μ ↔
      ∀ (A : ℕ → Set X), (∀ n, MeasurableSet (A n)) → Monotone A →
        Tendsto (fun n ↦ μ (A n)) atTop (nhds (μ (⋃ n, A n))) :=
  Iff.rfl

/-- Logical characterization of `MeasureTheory.IsContinuousFromBelow`. -/
@[simp, grind =]
theorem isContinuousFromBelow_iff {μ : Set X → ℝ≥0∞} :
    IsContinuousFromBelow μ ↔
      ∀ (A : ℕ → Set X), (∀ n, MeasurableSet (A n)) → Monotone A →
        Tendsto (fun n ↦ μ (A n)) atTop (nhds (μ (⋃ n, A n))) :=
  Iff.rfl

/-- Any `MeasureTheory.Measure` is continuous from below. -/
theorem isContinuousFromBelow_toMeasure (μ : Measure X) : IsContinuousFromBelow (fun A ↦ μ A) :=
  fun _ _ hm ↦ tendsto_measure_iUnion_atTop hm

/-- A set function `μ` is *continuous at `∅`* if `μ (A n) → 0` for every decreasing sequence of
measurable sets `A` with empty intersection. -/
def IsContinuousAtEmpty (μ : Set X → ℝ≥0∞) : Prop :=
  ∀ (A : ℕ → Set X), (∀ n, MeasurableSet (A n)) → Antitone A → (⋂ n, A n) = ∅ →
    Tendsto (fun n ↦ μ (A n)) atTop (nhds 0)

/-- Definitional unfolding of `MeasureTheory.IsContinuousAtEmpty`. -/
theorem isContinuousAtEmpty_def (μ : Set X → ℝ≥0∞) :
    IsContinuousAtEmpty μ ↔
      ∀ (A : ℕ → Set X), (∀ n, MeasurableSet (A n)) → Antitone A → (⋂ n, A n) = ∅ →
        Tendsto (fun n ↦ μ (A n)) atTop (nhds 0) :=
  Iff.rfl

/-- Logical characterization of `MeasureTheory.IsContinuousAtEmpty`. -/
@[simp, grind =]
theorem isContinuousAtEmpty_iff {μ : Set X → ℝ≥0∞} :
    IsContinuousAtEmpty μ ↔
      ∀ (A : ℕ → Set X), (∀ n, MeasurableSet (A n)) → Antitone A → (⋂ n, A n) = ∅ →
        Tendsto (fun n ↦ μ (A n)) atTop (nhds 0) :=
  Iff.rfl

/-- Any finite `MeasureTheory.Measure` is continuous at `∅`. -/
theorem isContinuousAtEmpty_toMeasure (μ : Measure X) [IsFiniteMeasure μ] :
    IsContinuousAtEmpty (fun A ↦ μ A) := by
  intro A hA hanti hempty
  have h := tendsto_measure_iInter_atTop (fun n ↦ (hA n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top μ (A 0)⟩
  simpa only [Function.comp_def, hempty, measure_empty] using h

/-- A set function `μ` is *continuous from above* if `μ (A n) → μ (⋂ n, A n)` for every
decreasing sequence of measurable sets `A`. -/
def IsContinuousFromAbove (μ : Set X → ℝ≥0∞) : Prop :=
  ∀ (A : ℕ → Set X), (∀ n, MeasurableSet (A n)) → Antitone A →
    Tendsto (fun n ↦ μ (A n)) atTop (nhds (μ (⋂ n, A n)))

/-- Definitional unfolding of `MeasureTheory.IsContinuousFromAbove`. -/
theorem isContinuousFromAbove_def (μ : Set X → ℝ≥0∞) :
    IsContinuousFromAbove μ ↔
      ∀ (A : ℕ → Set X), (∀ n, MeasurableSet (A n)) → Antitone A →
        Tendsto (fun n ↦ μ (A n)) atTop (nhds (μ (⋂ n, A n))) :=
  Iff.rfl

/-- Logical characterization of `MeasureTheory.IsContinuousFromAbove`. -/
@[simp, grind =]
theorem isContinuousFromAbove_iff {μ : Set X → ℝ≥0∞} :
    IsContinuousFromAbove μ ↔
      ∀ (A : ℕ → Set X), (∀ n, MeasurableSet (A n)) → Antitone A →
        Tendsto (fun n ↦ μ (A n)) atTop (nhds (μ (⋂ n, A n))) :=
  Iff.rfl

/-- Continuity from above of a monotone measure implies continuity at `∅`. -/
theorem IsContinuousFromAbove.isContinuousAtEmpty {μ : Set X → ℝ≥0∞}
    (hμ : IsMonotoneMeasure μ) (habove : IsContinuousFromAbove μ) : IsContinuousAtEmpty μ := by
  intro A hA hanti hempty
  simpa only [hempty, hμ.map_empty] using habove A hA hanti

end SetFunctions

end MeasureTheory
