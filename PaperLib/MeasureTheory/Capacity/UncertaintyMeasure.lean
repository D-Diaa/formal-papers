module

public import PaperLib.MeasureTheory.Capacity.ChoquetIntegral
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Liu Uncertainty Measures and Choquet Expectation Inequalities

This module develops Liu's axiomatic uncertainty measures on measurable spaces: normalized,
self-dual, monotone, countably subadditive real-valued set functions on a measurable space,
together with their connection to monotone capacities (`MeasureTheory.IsMonotoneCapacity`),
probability measures (`MeasureTheory.ProbabilityMeasure`), the Borel–Cantelli lemma for
countably subadditive set functions, and Markov's inequality for the Choquet integral
(`MeasureTheory.choquetIntegral`).

## Main declarations

- `MeasureTheory.IsUncertaintyMeasure`: predicate characterizing Liu's four axioms (normality,
  duality, monotonicity, and countable subadditivity) on measurable sets.
- `MeasureTheory.isUncertaintyMeasure_def`, `MeasureTheory.isUncertaintyMeasure_iff`:
  definitional and logical characterizations.
- `MeasureTheory.IsUncertaintyMeasure.measure_univ`, `measure_empty`, `isMonotoneCapacity`,
  `nonneg`, `le_one`, `measure_compl`, `measure_eq_one_iff_compl_eq_zero`,
  `measure_union_le`, `measure_biUnion_finset_le`, `measure_iUnion_le_of_le`: fundamental
  set-function API.
- `MeasureTheory.IsUncertaintyMeasure.borel_cantelli`: Borel–Cantelli lemma for countably
  subadditive uncertainty measures.
- `MeasureTheory.IsUncertaintyMeasure.mul_measure_le_choquetIntegral`: generalized Markov
  inequality for the Choquet expectation of nonnegative measurable functions.
- `MeasureTheory.isUncertaintyMeasure_measureReal`, `MeasureTheory.isUncertaintyMeasure_dirac`:
  canonical probability-measure and Dirac instances.
-/

public section

open Filter Set

namespace MeasureTheory

/-- A real-valued set function `M : Set α → ℝ` on a measurable space is an *uncertainty measure*
(in the sense of Liu's uncertainty theory) if it satisfies normality (`M univ = 1`), duality
(`M A + M Aᶜ = 1` for measurable `A`), monotonicity (`M A ≤ M B` for measurable `A ⊆ B`), and
countable subadditivity (`M (⋃ n, A n) ≤ ∑' n, M (A n)` for summable sequences of measurable
sets). -/
def IsUncertaintyMeasure {α : Type*} [MeasurableSpace α] (M : Set α → ℝ) : Prop :=
  M univ = 1 ∧
    (∀ ⦃A : Set α⦄, MeasurableSet A → M A + M Aᶜ = 1) ∧
    (∀ ⦃A B : Set α⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → M A ≤ M B) ∧
    (∀ (A : ℕ → Set α), (∀ n, MeasurableSet (A n)) → Summable (fun n ↦ M (A n)) →
      M (⋃ n, A n) ≤ ∑' n, M (A n))

/-- Definitional unfolding of `MeasureTheory.IsUncertaintyMeasure`. -/
theorem isUncertaintyMeasure_def {α : Type*} [MeasurableSpace α] (M : Set α → ℝ) :
    IsUncertaintyMeasure M ↔
      M univ = 1 ∧
        (∀ ⦃A : Set α⦄, MeasurableSet A → M A + M Aᶜ = 1) ∧
        (∀ ⦃A B : Set α⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → M A ≤ M B) ∧
        (∀ (A : ℕ → Set α), (∀ n, MeasurableSet (A n)) → Summable (fun n ↦ M (A n)) →
          M (⋃ n, A n) ≤ ∑' n, M (A n)) :=
  Iff.rfl

/-- Logical characterization of `MeasureTheory.IsUncertaintyMeasure`. -/
@[simp, grind =]
theorem isUncertaintyMeasure_iff {α : Type*} [MeasurableSpace α] {M : Set α → ℝ} :
    IsUncertaintyMeasure M ↔
      M univ = 1 ∧
        (∀ ⦃A : Set α⦄, MeasurableSet A → M A + M Aᶜ = 1) ∧
        (∀ ⦃A B : Set α⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → M A ≤ M B) ∧
        (∀ (A : ℕ → Set α), (∀ n, MeasurableSet (A n)) → Summable (fun n ↦ M (A n)) →
          M (⋃ n, A n) ≤ ∑' n, M (A n)) :=
  Iff.rfl

section UncertaintyAPI

variable {α : Type*} [MeasurableSpace α] {M : Set α → ℝ}

/-- An uncertainty measure assigns value `1` to the whole space `Set.univ`. -/
theorem IsUncertaintyMeasure.measure_univ (hM : IsUncertaintyMeasure M) : M univ = 1 :=
  hM.1

/-- Duality law `M A + M Aᶜ = 1` for measurable events. -/
theorem IsUncertaintyMeasure.measure_add_compl (hM : IsUncertaintyMeasure M) {A : Set α}
    (hA : MeasurableSet A) : M A + M Aᶜ = 1 :=
  hM.2.1 hA

/-- Monotonicity of an uncertainty measure on measurable events. -/
theorem IsUncertaintyMeasure.mono (hM : IsUncertaintyMeasure M) {A B : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) : M A ≤ M B :=
  hM.2.2.1 hA hB hAB

/-- Countable subadditivity of an uncertainty measure on measurable events. -/
theorem IsUncertaintyMeasure.measure_iUnion_le (hM : IsUncertaintyMeasure M) (A : ℕ → Set α)
    (hA : ∀ n, MeasurableSet (A n)) (hsum : Summable (fun n ↦ M (A n))) :
    M (⋃ n, A n) ≤ ∑' n, M (A n) :=
  hM.2.2.2 A hA hsum

/-- An uncertainty measure vanishes on the empty set. -/
theorem IsUncertaintyMeasure.measure_empty (hM : IsUncertaintyMeasure M) : M ∅ = 0 := by
  have h := hM.measure_add_compl MeasurableSet.univ
  rw [compl_univ, hM.measure_univ] at h
  linarith

/-- Every uncertainty measure is a monotone capacity in the sense of
`MeasureTheory.IsMonotoneCapacity`. -/
theorem IsUncertaintyMeasure.isMonotoneCapacity (hM : IsUncertaintyMeasure M) :
    IsMonotoneCapacity M :=
  ⟨hM.measure_empty, fun _ _ hA hB hAB ↦ hM.mono hA hB hAB⟩

/-- An uncertainty measure is nonnegative on measurable events. -/
theorem IsUncertaintyMeasure.nonneg (hM : IsUncertaintyMeasure M) {A : Set α}
    (hA : MeasurableSet A) : 0 ≤ M A :=
  hM.isMonotoneCapacity.nonneg hA

/-- An uncertainty measure is bounded above by `1` on measurable events. -/
theorem IsUncertaintyMeasure.le_one (hM : IsUncertaintyMeasure M) {A : Set α}
    (hA : MeasurableSet A) : M A ≤ 1 := by
  simpa only [hM.measure_univ] using hM.mono hA MeasurableSet.univ (subset_univ A)

/-- Complement formula `M Aᶜ = 1 - M A` for measurable events. -/
theorem IsUncertaintyMeasure.measure_compl (hM : IsUncertaintyMeasure M) {A : Set α}
    (hA : MeasurableSet A) : M Aᶜ = 1 - M A := by
  linarith [hM.measure_add_compl hA]

/-- A measurable event has uncertainty `1` if and only if its complement has uncertainty `0`. -/
theorem IsUncertaintyMeasure.measure_eq_one_iff_compl_eq_zero (hM : IsUncertaintyMeasure M)
    {A : Set α} (hA : MeasurableSet A) : M A = 1 ↔ M Aᶜ = 0 := by
  rw [hM.measure_compl hA]
  constructor <;> intro h <;> linarith

/-- Finite subadditivity `M (A ∪ B) ≤ M A + M B` for measurable events. -/
theorem IsUncertaintyMeasure.measure_union_le (hM : IsUncertaintyMeasure M) {A B : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : M (A ∪ B) ≤ M A + M B := by
  let S : ℕ → Set α
    | 0 => A
    | 1 => B
    | _ + 2 => ∅
  have hS_meas : ∀ n, MeasurableSet (S n)
    | 0 => hA
    | 1 => hB
    | _ + 2 => MeasurableSet.empty
  have hS_union : (⋃ n, S n) = A ∪ B := by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨_ | _ | n, hx⟩
      · exact Or.inl hx
      · exact Or.inr hx
      · exact False.elim hx
    · rintro (hx | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
  have hS_zero : ∀ n ∉ ({0, 1} : Finset ℕ), M (S n) = 0 := by
    intro n hn
    rcases n with _ | _ | n
    · simp at hn
    · simp at hn
    · exact hM.measure_empty
  have hS_sum : Summable (fun n ↦ M (S n)) := summable_of_ne_finset_zero hS_zero
  have hle := hM.measure_iUnion_le S hS_meas hS_sum
  rw [hS_union, tsum_eq_sum hS_zero] at hle
  simpa [S] using hle

/-- Finite subadditivity over an arbitrary `Finset` of measurable events. -/
theorem IsUncertaintyMeasure.measure_biUnion_finset_le (hM : IsUncertaintyMeasure M) {ι : Type*}
    (s : Finset ι) (A : ι → Set α) (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    M (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, M (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [hM.measure_empty]
  | insert a t ha ih =>
    have ha_meas : MeasurableSet (A a) := hA a (Finset.mem_insert_self a t)
    have ht_meas : ∀ i ∈ t, MeasurableSet (A i) :=
      fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    have hUnion : (⋃ i ∈ insert a t, A i) = A a ∪ ⋃ i ∈ t, A i := by
      ext x; simp
    rw [hUnion, Finset.sum_insert ha]
    exact (hM.measure_union_le ha_meas (Finset.measurableSet_biUnion t ht_meas)).trans
      (add_le_add le_rfl (ih ht_meas))

/-- Comparison form of countable subadditivity: if `M (A n) ≤ a n` for all `n` and `a` is
summable, then `M (⋃ n, A n) ≤ ∑' n, a n`. -/
theorem IsUncertaintyMeasure.measure_iUnion_le_of_le (hM : IsUncertaintyMeasure M) (A : ℕ → Set α)
    (hA : ∀ n, MeasurableSet (A n)) {a : ℕ → ℝ} (ha : Summable a) (hle : ∀ n, M (A n) ≤ a n) :
    M (⋃ n, A n) ≤ ∑' n, a n := by
  have hsumM : Summable (fun n ↦ M (A n)) :=
    Summable.of_nonneg_of_le (fun n ↦ hM.nonneg (hA n)) hle ha
  exact (hM.measure_iUnion_le A hA hsumM).trans (Summable.tsum_le_tsum hle hsumM ha)

/-- **Borel–Cantelli lemma** for countably subadditive uncertainty measures: if
`∑' n, M (E n)` converges, then `M (⋂ m, ⋃ n ≥ m, E n) = 0`. -/
theorem IsUncertaintyMeasure.borel_cantelli (hM : IsUncertaintyMeasure M) (E : ℕ → Set α)
    (hE : ∀ n, MeasurableSet (E n)) (hsum : Summable (fun n ↦ M (E n))) :
    M (⋂ m, ⋃ n ≥ m, E n) = 0 := by
  set B : Set α := ⋂ m, ⋃ n ≥ m, E n
  have hB_meas : MeasurableSet B :=
    MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hE n
  have hB_nonneg : 0 ≤ M B := hM.nonneg hB_meas
  have h_le_tail : ∀ m : ℕ, M B ≤ ∑' k : ℕ, M (E (k + m)) := by
    intro m
    have hsub : B ⊆ ⋃ k : ℕ, E (k + m) := by
      intro x hx
      rw [mem_iInter] at hx
      obtain ⟨n, hnm, hxn⟩ := by simpa using hx m
      refine mem_iUnion.mpr ⟨n - m, ?_⟩
      rwa [Nat.sub_add_cancel hnm]
    have hUnion_meas : MeasurableSet (⋃ k : ℕ, E (k + m)) :=
      MeasurableSet.iUnion fun k ↦ hE (k + m)
    have hsum_shift : Summable (fun k : ℕ ↦ M (E (k + m))) :=
      (summable_nat_add_iff m).mpr hsum
    exact (hM.mono hB_meas hUnion_meas hsub).trans
      (hM.measure_iUnion_le (fun k ↦ E (k + m)) (fun k ↦ hE (k + m)) hsum_shift)
  have h_tendsto : Tendsto (fun m : ℕ ↦ ∑' k : ℕ, M (E (k + m))) atTop (nhds 0) := by
    have h_eq : (fun m : ℕ ↦ ∑' k : ℕ, M (E (k + m))) =
        fun m : ℕ ↦ (∑' i : ℕ, M (E i)) - ∑ i ∈ Finset.range m, M (E i) := by
      ext m
      linarith [hsum.sum_add_tsum_nat_add m]
    rw [h_eq]
    simpa [sub_self] using
      (tendsto_const_nhds (x := ∑' i : ℕ, M (E i))).sub hsum.hasSum.tendsto_sum_nat
  have hB_le_zero : M B ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds h_tendsto (Eventually.of_forall h_le_tail)
  exact le_antisymm hB_le_zero hB_nonneg

/-- **Generalized Markov / Chebyshev inequality** for Choquet expectation with respect to an
uncertainty measure: for any nonnegative measurable function `X` with integrable superlevel
function on `(0, ∞)` and any `t > 0`, `t * M {x | t ≤ X x} ≤ choquetIntegral M X`. -/
theorem IsUncertaintyMeasure.mul_measure_le_choquetIntegral (hM : IsUncertaintyMeasure M)
    {X : α → ℝ} (hX_meas : Measurable X) (hX_nonneg : ∀ x, 0 ≤ X x)
    (hX_int : IntegrableOn (fun r : ℝ ↦ M {x | r ≤ X x}) (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    t * M {x | t ≤ X x} ≤ choquetIntegral M X := by
  rw [choquetIntegral_eq_integral_of_nonneg hX_nonneg]
  have h_sub : Ioc 0 t ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have h_int_Ioc : IntegrableOn (fun r : ℝ ↦ M {x | r ≤ X x}) (Ioc 0 t) :=
    hX_int.mono_set h_sub
  have h_const_int : IntegrableOn (fun _ : ℝ ↦ M {x | t ≤ X x}) (Ioc 0 t) :=
    integrableOn_const (by simp)
  have h_mono : ∀ r ∈ Ioc 0 t, M {x | t ≤ X x} ≤ M {x | r ≤ X x} := by
    intro r hr
    refine hM.mono (measurableSet_le measurable_const hX_meas)
      (measurableSet_le measurable_const hX_meas) fun x hx ↦ ?_
    exact hr.2.trans hx
  have h1 : ∫ _ in Ioc 0 t, M {x | t ≤ X x} ≤ ∫ r in Ioc 0 t, M {x | r ≤ X x} :=
    setIntegral_mono_on h_const_int h_int_Ioc measurableSet_Ioc h_mono
  have h2 : ∫ r in Ioc 0 t, M {x | r ≤ X x} ≤ ∫ r in Ioi 0, M {x | r ≤ X x} := by
    refine setIntegral_mono_set hX_int (Eventually.of_forall fun r ↦ ?_) h_sub.eventuallySubset
    exact hM.nonneg (measurableSet_le measurable_const hX_meas)
  have h_lhs : ∫ _ in Ioc 0 t, M {x | t ≤ X x} = t * M {x | t ≤ X x} := by
    simp [ht.le]
  linarith

end UncertaintyAPI

/-! ### Canonical Instances -/

/-- Every probability measure `μ` induces an uncertainty measure `μ.real` on measurable events. -/
theorem isUncertaintyMeasure_measureReal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : IsUncertaintyMeasure μ.real := by
  refine ⟨by simp, fun A hA ↦ ?_, fun _ _ _ _ hAB ↦ measureReal_mono hAB,
    fun A _ hsum ↦ ?_⟩
  · have h := measureReal_add_measureReal_compl (μ := μ) hA
    simpa using h
  · have h_ne_top : ∀ n, μ (A n) ≠ ⊤ := fun _ ↦ measure_ne_top μ _
    have h_ofReal_eq : (fun n ↦ ENNReal.ofReal (μ.real (A n))) = fun n ↦ μ (A n) := by
      ext n
      exact ENNReal.ofReal_toReal (h_ne_top n)
    have h_tsum_eq : (∑' n, μ (A n)) = ENNReal.ofReal (∑' n, μ.real (A n)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum, h_ofReal_eq]
    have h_le_ennreal : μ (⋃ n, A n) ≤ ∑' n, μ (A n) := measure_iUnion_le A
    have h_tsum_ne_top : (∑' n, μ (A n)) ≠ ⊤ := by
      rw [h_tsum_eq]
      exact ENNReal.ofReal_ne_top
    calc μ.real (⋃ n, A n)
        = (μ (⋃ n, A n)).toReal := rfl
      _ ≤ (∑' n, μ (A n)).toReal := ENNReal.toReal_mono h_tsum_ne_top h_le_ennreal
      _ = ∑' n, μ.real (A n) := ENNReal.tsum_toReal_eq h_ne_top

/-- The Dirac set function `A ↦ Set.indicator A 1 x₀` concentrated at `x₀ : α` is an
uncertainty measure. -/
theorem isUncertaintyMeasure_dirac {α : Type*} [MeasurableSpace α] (x₀ : α) :
    IsUncertaintyMeasure (fun A : Set α ↦ A.indicator (fun _ ↦ (1 : ℝ)) x₀) := by
  refine ⟨by simp, fun A _ ↦ ?_, fun A B _ _ hAB ↦ ?_, fun A _ hsum ↦ ?_⟩
  · by_cases hx : x₀ ∈ A
    · simp [hx]
    · simp [hx]
  · by_cases hx : x₀ ∈ A
    · simp [hx, hAB hx]
    · by_cases hxB : x₀ ∈ B <;> simp [hx, hxB]
  · dsimp only
    by_cases hx : x₀ ∈ ⋃ n, A n
    · rw [indicator_of_mem hx]
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hx
      have h_nonneg : ∀ n, 0 ≤ (A n).indicator (fun _ ↦ (1 : ℝ)) x₀ :=
        fun n ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have h_single : (A n₀).indicator (fun _ ↦ (1 : ℝ)) x₀ = 1 := indicator_of_mem hn₀ _
      calc (1 : ℝ)
          = (A n₀).indicator (fun _ ↦ (1 : ℝ)) x₀ := h_single.symm
        _ ≤ ∑' n, (A n).indicator (fun _ ↦ (1 : ℝ)) x₀ := hsum.le_tsum n₀ (fun n _ ↦ h_nonneg n)
    · rw [indicator_of_notMem hx]
      exact tsum_nonneg fun n ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _

end MeasureTheory
