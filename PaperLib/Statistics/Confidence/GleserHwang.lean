module

public import Mathlib.Order.Partition.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.MeasureTheory.Integral.Scheffe

/-!
# Partitioned Confidence Sets, Size Diameter, and the Gleser–Hwang Nonexistence Theorem

Measure-theoretic theory of partitioned confidence sets, extended-real confidence set diameter,
and the Gleser–Hwang nonexistence theorem for finite-diameter confidence procedures, together with
its finite mixture-concentration extension, the Bahadur–Savage convex-mixture mean theorem, and an
infinite-dimensional Gaussian location-mixture realization on `(ℝ, volume)`.

Given a measurable sample space `Ω`, a family of probability measures `M : Set (Measure Ω)`, and a
partition `Γ : Partition M`:
- `PaperLib.Statistics.fiberPartition M g` partitions `M` into the nonempty level fibers of
  `g : Measure Ω → Θ`, and `PaperLib.Statistics.fiberSize g normΘ` evaluates `normΘ ∘ g`
  choice-independently on each fiber.
- `PaperLib.Statistics.IsConfidenceSet Γ R α`, `PaperLib.Statistics.confidenceErrorSup Γ R`,
  `PaperLib.Statistics.HasConfidenceSize Γ R α`, and `PaperLib.Statistics.acceptedParts Γ R ω`
  formalize partitioned confidence sets, worst-case Type I error, exact size, and outer-measure
  coverage `1 - α ≤ P.real ((R π)ᶜ)`.
- `PaperLib.Statistics.confidenceDiameter Γ size R ω : ℝ≥0∞`,
  `PaperLib.Statistics.HasInfiniteDiameterPosProbAt P Γ size R`, and
  `PaperLib.Statistics.HasInfiniteDiameterPosProb M Γ size R` formalize confidence diameter in
  `[0, ∞]` and positive-probability infinite diameter.
- `PaperLib.Statistics.gleser_hwang_of_tendsto_l1`, `PaperLib.Statistics.gleser_hwang`, and
  `PaperLib.Statistics.gleser_hwang_of_support` establish the Gleser–Hwang nonexistence theorem
  under `L¹(μ)` and `μ`-almost everywhere limits, paired with level-`1` sharpness
  (`PaperLib.Statistics.not_hasInfiniteDiameterPosProb_at_level_one`).
- `PaperLib.Statistics.gleser_hwang_mixture`,
  `PaperLib.Statistics.gleser_hwang_mixture_of_components`,
  `PaperLib.Statistics.gleser_hwang_mixture_of_support`,
  `PaperLib.Statistics.gleser_hwang_mixture_of_components_support`, and
  `PaperLib.Statistics.gleser_hwang_mixture_fin` extend Gleser–Hwang to finite mixtures
  concentrating on an active subset `K' : Finset κ`.
- `PaperLib.Statistics.bahadur_savage_mean` and `PaperLib.Statistics.bahadur_savage_mean_real`
  prove infinite confidence diameter for the mean on convex density families, instantiated
  concretely on `PaperLib.Statistics.gaussianUnitConvexMeasures`.

## Main declarations

- `PaperLib.Statistics.fiberPartition`, `PaperLib.Statistics.fiberSize`,
  `PaperLib.Statistics.mem_fiberPartition_iff`, `PaperLib.Statistics.partOf_fiberPartition`,
  `PaperLib.Statistics.rel_fiberPartition_iff`, `PaperLib.Statistics.fiberSize_eq_of_mem`,
  `PaperLib.Statistics.fiberSize_partOf_fiberPartition`.
- `PaperLib.Statistics.confidenceErrorSup`, `PaperLib.Statistics.IsConfidenceSet`,
  `PaperLib.Statistics.HasConfidenceSize`, `PaperLib.Statistics.acceptedParts`,
  `PaperLib.Statistics.isConfidenceSet_iff_confidenceErrorSup_le`,
  `PaperLib.Statistics.hasConfidenceSize_iff_confidenceErrorSup_eq`,
  `PaperLib.Statistics.one_sub_le_measureReal_compl_of_isConfidenceSet`,
  `PaperLib.Statistics.measureReal_acceptedParts_eq_one_sub`.
- `PaperLib.Statistics.confidenceDiameter`, `PaperLib.Statistics.HasInfiniteDiameterPosProbAt`,
  `PaperLib.Statistics.HasInfiniteDiameterPosProb`,
  `PaperLib.Statistics.le_confidenceDiameter_of_notMem`,
  `PaperLib.Statistics.compl_subset_setOf_le_confidenceDiameter`,
  `PaperLib.Statistics.setOf_confidenceDiameter_eq_top_eq_iInter`.
- `PaperLib.Statistics.not_hasInfiniteDiameterPosProb_at_level_one`,
  `PaperLib.Statistics.isProbabilityMeasure_withDensity_of_integral_eq_one`,
  `PaperLib.Statistics.integrable_and_integral_eq_one_of_isProbabilityMeasure_withDensity`,
  `PaperLib.Statistics.measureReal_withDensity_eq_setIntegral`,
  `PaperLib.Statistics.absolutelyContinuous_withDensity_of_support_subset`,
  `PaperLib.Statistics.tendsto_setIntegral_ge_of_tendsto_l1`,
  `PaperLib.Statistics.tendsto_setIntegral_ge_of_ae_tendsto`.
- `PaperLib.Statistics.gleser_hwang_of_tendsto_l1`, `PaperLib.Statistics.gleser_hwang`,
  `PaperLib.Statistics.gleser_hwang_of_support`, `PaperLib.Statistics.gleser_hwang_mixture`,
  `PaperLib.Statistics.gleser_hwang_mixture_of_components`,
  `PaperLib.Statistics.gleser_hwang_mixture_of_support`,
  `PaperLib.Statistics.gleser_hwang_mixture_of_components_support`,
  `PaperLib.Statistics.gleser_hwang_mixture_fin`.
- `PaperLib.Statistics.bahadur_savage_mean`, `PaperLib.Statistics.bahadur_savage_mean_real`,
  `PaperLib.Statistics.gaussianUnitConvexDensities`,
  `PaperLib.Statistics.gaussianUnitConvexMeasures`,
  `PaperLib.Statistics.hasInfiniteDiameterPosProb_gaussianUnitConvexMeasures`.

## References

- L. J. Gleser and J. T. Hwang, *The Nonexistence of 100(1 - α)% Confidence Sets of Finite Expected
  Diameter in Errors-in-Variables and Related Models* (1987), The Annals of Statistics,
  `doi:10.1214/aos/1176350597`.
- R. R. Bahadur and L. J. Savage, *The Nonexistence of Certain Statistical Procedures in
  Nonparametric Problems* (1956), The Annals of Mathematical Statistics,
  `doi:10.1214/aoms/1177728077`.
- E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses* (2005), Springer,
  `doi:10.1007/0-387-27605-x`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.Statistics

/-! ### 1. Parameter Fiber Partitions and Fiber Size Functions -/

section FiberPartition

variable {Ω Θ : Type*} [MeasurableSpace Ω]

/-- The partition of a family of measures `M` into nonempty level fibers `{P ∈ M | g P = t}` of a
parameter functional `g : Measure Ω → Θ`. -/
def fiberPartition (M : Set (Measure Ω)) (g : Measure Ω → Θ) : Partition M :=
  Partition.removeBot {π : Set (Measure Ω) | ∃ t : Θ, π = {P ∈ M | g P = t}}
    (by
      rw [sSupIndep_iff_pairwiseDisjoint]
      rintro π₁ ⟨t₁, rfl⟩ π₂ ⟨t₂, rfl⟩ hne
      exact Set.disjoint_left.mpr fun P ⟨_, hg₁⟩ ⟨_, hg₂⟩ ↦ hne (by rw [hg₁.symm.trans hg₂]))
    (by
      ext P
      simp only [sSup_eq_sUnion, mem_sUnion, mem_ofPred_eq]
      exact ⟨fun ⟨_, ⟨_, rfl⟩, hP⟩ ↦ hP.1,
        fun hP ↦ ⟨{Q ∈ M | g Q = g P}, ⟨g P, rfl⟩, ⟨hP, rfl⟩⟩⟩)

/-- Definitional characterization of the parts of `PaperLib.Statistics.fiberPartition`. -/
theorem fiberPartition_parts_eq (M : Set (Measure Ω)) (g : Measure Ω → Θ) :
    (fiberPartition M g : Set (Set (Measure Ω))) =
      {π : Set (Measure Ω) | ∃ t : Θ, π = {P ∈ M | g P = t}} \ {⊥} := by rfl

@[grind =]
theorem mem_fiberPartition_iff {M : Set (Measure Ω)} {g : Measure Ω → Θ} {π : Set (Measure Ω)} :
    π ∈ fiberPartition M g ↔ (∃ t : Θ, π = {P ∈ M | g P = t}) ∧ π.Nonempty := by
  change π ∈ (fiberPartition M g : Set (Set (Measure Ω))) ↔ _
  rw [fiberPartition_parts_eq, Set.mem_sdiff, mem_singleton_iff, mem_ofPred_eq, bot_eq_empty,
    ← ne_eq, ← nonempty_iff_ne_empty]

/-- A subset `π` belongs to `fiberPartition M g` iff it is the fiber through some `P ∈ M`. -/
theorem mem_fiberPartition_iff_exists_mem {M : Set (Measure Ω)} {g : Measure Ω → Θ}
    {π : Set (Measure Ω)} :
    π ∈ fiberPartition M g ↔ ∃ P ∈ M, π = {Q ∈ M | g Q = g P} := by
  rw [mem_fiberPartition_iff]
  refine ⟨fun ⟨⟨_, hπ⟩, P, hP⟩ ↦ ?_, fun ⟨P, hP, hπ⟩ ↦ ⟨⟨g P, hπ⟩, ⟨P, hπ ▸ ⟨hP, rfl⟩⟩⟩⟩
  have hP' : P ∈ M ∧ g P = _ := hπ ▸ hP
  exact ⟨P, hP'.1, by rw [hπ, hP'.2]⟩

/-- Any two measures belonging to the same part of `fiberPartition M g` have equal `g`-values. -/
theorem eq_of_mem_fiberPartition {M : Set (Measure Ω)} {g : Measure Ω → Θ} {π : Set (Measure Ω)}
    (hπ : π ∈ fiberPartition M g) {P Q : Measure Ω} (hP : P ∈ π) (hQ : Q ∈ π) : g P = g Q := by
  obtain ⟨⟨_, hπ_eq⟩, -⟩ := mem_fiberPartition_iff.mp hπ
  have hP' : P ∈ M ∧ g P = _ := hπ_eq ▸ hP
  have hQ' : Q ∈ M ∧ g Q = _ := hπ_eq ▸ hQ
  exact hP'.2.trans hQ'.2.symm

@[simp, grind =]
theorem partOf_fiberPartition {M : Set (Measure Ω)} (g : Measure Ω → Θ) {P : Measure Ω}
    (hP : P ∈ M) :
    (fiberPartition M g).partOf P = {Q ∈ M | g Q = g P} := by
  symm
  exact (fiberPartition M g).eq_partOf_of_mem
    (mem_fiberPartition_iff.mpr ⟨⟨g P, rfl⟩, ⟨P, hP, rfl⟩⟩) ⟨hP, rfl⟩

@[grind =]
theorem rel_fiberPartition_iff {M : Set (Measure Ω)} {g : Measure Ω → Θ} {P Q : Measure Ω} :
    (fiberPartition M g).Rel P Q ↔ P ∈ M ∧ Q ∈ M ∧ g P = g Q := by
  refine ⟨fun ⟨π, hπ, hPπ, hQπ⟩ ↦ ⟨(fiberPartition M g).subset_of_mem hπ hPπ,
    (fiberPartition M g).subset_of_mem hπ hQπ, eq_of_mem_fiberPartition hπ hPπ hQπ⟩, ?_⟩
  rintro ⟨hP, hQ, hg⟩
  exact ⟨{R ∈ M | g R = g P}, mem_fiberPartition_iff.mpr ⟨⟨g P, rfl⟩, ⟨P, hP, rfl⟩⟩,
    ⟨hP, rfl⟩, ⟨hQ, hg.symm⟩⟩

/-- The size of a fiber `π` induced by `g : Measure Ω → Θ` and `normΘ : Θ → ℝ`, taking value `0`
on `∅`. On every part of `fiberPartition M g`, its value is independent of representative choice. -/
noncomputable def fiberSize (g : Measure Ω → Θ) (normΘ : Θ → ℝ) (π : Set (Measure Ω)) : ℝ :=
  @dite _ π.Nonempty (Classical.propDecidable _) (fun h ↦ normΘ (g h.some)) (fun _ ↦ 0)

/-- Definitional unfolding of `PaperLib.Statistics.fiberSize`. -/
theorem fiberSize_def (g : Measure Ω → Θ) (normΘ : Θ → ℝ) (π : Set (Measure Ω)) :
    fiberSize g normΘ π =
      @dite _ π.Nonempty (Classical.propDecidable _) (fun h ↦ normΘ (g h.some)) (fun _ ↦ 0) := by
  rfl

@[simp, grind =]
theorem fiberSize_empty (g : Measure Ω → Θ) (normΘ : Θ → ℝ) : fiberSize g normΘ ∅ = 0 := by
  classical simp [fiberSize_def]

/-- If `normΘ` is nonnegative everywhere, then `fiberSize g normΘ` is nonnegative on all sets. -/
theorem fiberSize_nonneg {g : Measure Ω → Θ} {normΘ : Θ → ℝ} (hnorm : ∀ t, 0 ≤ normΘ t)
    (π : Set (Measure Ω)) : 0 ≤ fiberSize g normΘ π := by
  classical
  rw [fiberSize_def]
  split_ifs
  · exact hnorm _
  · exact le_rfl

/-- Choice-independent evaluation of `fiberSize` on any fiber `π ∈ fiberPartition M g` at
`P ∈ π`. -/
theorem fiberSize_eq_of_mem {M : Set (Measure Ω)} {g : Measure Ω → Θ} (normΘ : Θ → ℝ)
    {π : Set (Measure Ω)} (hπ : π ∈ fiberPartition M g) {P : Measure Ω} (hP : P ∈ π) :
    fiberSize g normΘ π = normΘ (g P) := by
  classical
  have hne : π.Nonempty := ⟨P, hP⟩
  rw [fiberSize_def]
  simp only [hne, ↓reduceDIte]
  exact congrArg normΘ (eq_of_mem_fiberPartition hπ hne.some_mem hP)

/-- On any explicit fiber `{Q ∈ M | g Q = g P}` with `P ∈ M`, `fiberSize` evaluates to
`normΘ (g P)`. -/
theorem fiberSize_setOf_eq {M : Set (Measure Ω)} (g : Measure Ω → Θ) (normΘ : Θ → ℝ)
    {P : Measure Ω} (hP : P ∈ M) :
    fiberSize g normΘ {Q ∈ M | g Q = g P} = normΘ (g P) :=
  fiberSize_eq_of_mem normΘ (mem_fiberPartition_iff.mpr ⟨⟨g P, rfl⟩, ⟨P, hP, rfl⟩⟩) ⟨hP, rfl⟩

/-- The fiber size of the part of `fiberPartition M g` containing `P ∈ M` equals `normΘ (g P)`. -/
@[grind =]
theorem fiberSize_partOf_fiberPartition {M : Set (Measure Ω)} (g : Measure Ω → Θ)
    (normΘ : Θ → ℝ) {P : Measure Ω} (hP : P ∈ M) :
    fiberSize g normΘ ((fiberPartition M g).partOf P) = normΘ (g P) := by
  rw [partOf_fiberPartition g hP, fiberSize_setOf_eq g normΘ hP]

end FiberPartition

/-! ### 2. Partitioned Confidence Sets, Error Supremum, Size, and Coverage Duality -/

section ConfidenceSets

variable {Ω : Type*} [MeasurableSpace Ω] {M : Set (Measure Ω)}

/-- The worst-case Type I error supremum `sup_{π ∈ Γ} sup_{P ∈ π} P.real (R π)` over `Γ`. -/
noncomputable def confidenceErrorSup (Γ : Partition M) (R : Set (Measure Ω) → Set Ω) : ℝ :=
  sSup ((fun π ↦ sSup ((fun P : Measure Ω ↦ P.real (R π)) '' π)) '' (Γ : Set (Set (Measure Ω))))

/-- Definitional unfolding of `PaperLib.Statistics.confidenceErrorSup`. -/
theorem confidenceErrorSup_def (Γ : Partition M) (R : Set (Measure Ω) → Set Ω) :
    confidenceErrorSup Γ R =
      sSup ((fun π ↦ sSup ((fun P : Measure Ω ↦ P.real (R π)) '' π)) ''
        (Γ : Set (Set (Measure Ω)))) := by rfl

/-- A family of rejection sets `R` is a partitioned confidence set of error level `α` with respect
to `Γ : Partition M` if `P.real (R π) ≤ α` for every `π ∈ Γ` and `P ∈ π`. -/
def IsConfidenceSet (Γ : Partition M) (R : Set (Measure Ω) → Set Ω) (α : ℝ) : Prop :=
  ∀ π ∈ Γ, ∀ P ∈ π, P.real (R π) ≤ α

/-- Definitional unfolding of `PaperLib.Statistics.IsConfidenceSet`. -/
theorem isConfidenceSet_def (Γ : Partition M) (R : Set (Measure Ω) → Set Ω) (α : ℝ) :
    IsConfidenceSet Γ R α = (∀ π ∈ Γ, ∀ P ∈ π, P.real (R π) ≤ α) := by rfl

@[grind =]
theorem isConfidenceSet_iff {Γ : Partition M} {R : Set (Measure Ω) → Set Ω} {α : ℝ} :
    IsConfidenceSet Γ R α ↔ ∀ π ∈ Γ, ∀ P ∈ π, P.real (R π) ≤ α := Iff.rfl

/-- Monotonicity of `IsConfidenceSet` in the error level `α`. -/
theorem IsConfidenceSet.mono {Γ : Partition M} {R : Set (Measure Ω) → Set Ω} {α β : ℝ}
    (hR : IsConfidenceSet Γ R α) (hαβ : α ≤ β) : IsConfidenceSet Γ R β :=
  fun π hπ P hP ↦ (hR π hπ P hP).trans hαβ

private lemma bddAbove_inner_error {Γ : Partition M} (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (R : Set (Measure Ω) → Set Ω) {π : Set (Measure Ω)} (hπ : π ∈ Γ) :
    BddAbove ((fun P : Measure Ω ↦ P.real (R π)) '' π) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have := hProb P (Γ.subset_of_mem hπ hP)
  exact (measureReal_mono (subset_univ (R π))).trans_eq probReal_univ

private lemma bddAbove_outer_error (Γ : Partition M) (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (R : Set (Measure Ω) → Set Ω) :
    BddAbove ((fun π ↦ sSup ((fun P : Measure Ω ↦ P.real (R π)) '' π)) ''
      (Γ : Set (Set (Measure Ω)))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  refine csSup_le ((Γ.nonempty_of_mem hπ).image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  have := hProb P (Γ.subset_of_mem hπ hP)
  exact (measureReal_mono (subset_univ (R π))).trans_eq probReal_univ

/-- For any family `M` of probability measures, every rejection probability `P.real (R π)`
(`π ∈ Γ`, `P ∈ π`) is bounded above by `confidenceErrorSup Γ R`. -/
theorem measureReal_le_confidenceErrorSup {Γ : Partition M}
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) {R : Set (Measure Ω) → Set Ω}
    {π : Set (Measure Ω)} (hπ : π ∈ Γ) {P : Measure Ω} (hP : P ∈ π) :
    P.real (R π) ≤ confidenceErrorSup Γ R :=
  (le_csSup (bddAbove_inner_error hProb R hπ) ⟨P, hP, rfl⟩).trans
    (le_csSup (bddAbove_outer_error Γ hProb R) ⟨π, hπ, rfl⟩)

/-- When `M` is a nonempty family of probability measures, `0 ≤ confidenceErrorSup Γ R`. -/
theorem confidenceErrorSup_nonneg (hM : M.Nonempty) (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (Γ : Partition M) (R : Set (Measure Ω) → Set Ω) : 0 ≤ confidenceErrorSup Γ R := by
  obtain ⟨π, hπ⟩ := Γ.parts_nonempty hM.ne_empty
  obtain ⟨P, hP⟩ := Γ.nonempty_of_mem hπ
  exact measureReal_nonneg.trans (measureReal_le_confidenceErrorSup hProb hπ hP)

/-- When `M` is a nonempty family of probability measures, `confidenceErrorSup Γ R ≤ 1`. -/
theorem confidenceErrorSup_le_one (hM : M.Nonempty) (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (Γ : Partition M) (R : Set (Measure Ω) → Set Ω) : confidenceErrorSup Γ R ≤ 1 := by
  refine csSup_le ((Γ.parts_nonempty hM.ne_empty).image _) ?_
  rintro _ ⟨π, hπ, rfl⟩
  refine csSup_le ((Γ.nonempty_of_mem hπ).image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  have := hProb P (Γ.subset_of_mem hπ hP)
  exact (measureReal_mono (subset_univ (R π))).trans_eq probReal_univ

/-- On a nonempty family `M` of probability measures, `IsConfidenceSet Γ R α` is equivalent to
`confidenceErrorSup Γ R ≤ α`. -/
theorem isConfidenceSet_iff_confidenceErrorSup_le (hM : M.Nonempty)
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) {Γ : Partition M}
    {R : Set (Measure Ω) → Set Ω} {α : ℝ} :
    IsConfidenceSet Γ R α ↔ confidenceErrorSup Γ R ≤ α := by
  refine ⟨fun hR ↦ ?_,
    fun hle _ hπ _ hP ↦ (measureReal_le_confidenceErrorSup hProb hπ hP).trans hle⟩
  refine csSup_le ((Γ.parts_nonempty hM.ne_empty).image _) ?_
  rintro _ ⟨π, hπ, rfl⟩
  refine csSup_le ((Γ.nonempty_of_mem hπ).image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact hR π hπ P hP

/-- On any nonempty family `M`, the error level `α` of a confidence set is nonnegative. -/
theorem nonneg_of_isConfidenceSet (hM : M.Nonempty) {Γ : Partition M}
    {R : Set (Measure Ω) → Set Ω} {α : ℝ} (hR : IsConfidenceSet Γ R α) : 0 ≤ α := by
  obtain ⟨π, hπ⟩ := Γ.parts_nonempty hM.ne_empty
  obtain ⟨P, hP⟩ := Γ.nonempty_of_mem hπ
  exact measureReal_nonneg.trans (hR π hπ P hP)

/-- A family of rejection sets `R` has exact confidence size `α` with respect to `Γ` if it is a
confidence set of level `α` and `confidenceErrorSup Γ R = α`. -/
def HasConfidenceSize (Γ : Partition M) (R : Set (Measure Ω) → Set Ω) (α : ℝ) : Prop :=
  IsConfidenceSet Γ R α ∧ confidenceErrorSup Γ R = α

/-- Definitional unfolding of `PaperLib.Statistics.HasConfidenceSize`. -/
theorem hasConfidenceSize_def (Γ : Partition M) (R : Set (Measure Ω) → Set Ω) (α : ℝ) :
    HasConfidenceSize Γ R α = (IsConfidenceSet Γ R α ∧ confidenceErrorSup Γ R = α) := by rfl

@[simp, grind =]
theorem hasConfidenceSize_iff {Γ : Partition M} {R : Set (Measure Ω) → Set Ω} {α : ℝ} :
    HasConfidenceSize Γ R α ↔ IsConfidenceSet Γ R α ∧ confidenceErrorSup Γ R = α := Iff.rfl

/-- For a family of probability measures, `confidenceErrorSup Γ R = α` implies
`IsConfidenceSet Γ R α`. -/
theorem isConfidenceSet_of_confidenceErrorSup_eq (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    {Γ : Partition M} {R : Set (Measure Ω) → Set Ω} {α : ℝ}
    (heq : confidenceErrorSup Γ R = α) : IsConfidenceSet Γ R α :=
  fun _ hπ _ hP ↦ heq ▸ measureReal_le_confidenceErrorSup hProb hπ hP

/-- For a family of probability measures, `HasConfidenceSize Γ R α` holds if and only if
`confidenceErrorSup Γ R = α`. -/
theorem hasConfidenceSize_iff_confidenceErrorSup_eq (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    {Γ : Partition M} {R : Set (Measure Ω) → Set Ω} {α : ℝ} :
    HasConfidenceSize Γ R α ↔ confidenceErrorSup Γ R = α :=
  ⟨And.right, fun h ↦ ⟨isConfidenceSet_of_confidenceErrorSup_eq hProb h, h⟩⟩

/-- The dual confidence region of accepted partition parts `{π ∈ Γ | ω ∉ R π}` at outcome `ω`. -/
def acceptedParts (Γ : Partition M) (R : Set (Measure Ω) → Set Ω) (ω : Ω) :
    Set (Set (Measure Ω)) :=
  {π ∈ (Γ : Set (Set (Measure Ω))) | ω ∉ R π}

/-- Definitional unfolding of `PaperLib.Statistics.acceptedParts`. -/
theorem acceptedParts_def (Γ : Partition M) (R : Set (Measure Ω) → Set Ω) (ω : Ω) :
    acceptedParts Γ R ω = {π ∈ (Γ : Set (Set (Measure Ω))) | ω ∉ R π} := by rfl

@[simp, grind =]
theorem mem_acceptedParts_iff {Γ : Partition M} {R : Set (Measure Ω) → Set Ω} {ω : Ω}
    {π : Set (Measure Ω)} :
    π ∈ acceptedParts Γ R ω ↔ π ∈ Γ ∧ ω ∉ R π := Iff.rfl

/-- For any part `π ∈ Γ`, `{ω | π ∈ acceptedParts Γ R ω} = (R π)ᶜ`. -/
theorem setOf_mem_acceptedParts_eq_compl {Γ : Partition M} (R : Set (Measure Ω) → Set Ω)
    {π : Set (Measure Ω)} (hπ : π ∈ Γ) :
    {ω : Ω | π ∈ acceptedParts Γ R ω} = (R π)ᶜ := by
  ext ω; simp [hπ]

/-- **Outer-measure coverage lower bound**: for `IsConfidenceSet Γ R α`, `π ∈ Γ`, and `P ∈ π` with
`[IsProbabilityMeasure P]`, `1 - α ≤ P.real ((R π)ᶜ)`, without requiring `MeasurableSet (R π)`. -/
theorem one_sub_le_measureReal_compl_of_isConfidenceSet {Γ : Partition M}
    {R : Set (Measure Ω) → Set Ω} {α : ℝ} (hR : IsConfidenceSet Γ R α)
    {π : Set (Measure Ω)} (hπ : π ∈ Γ) {P : Measure Ω} (hP : P ∈ π) [IsProbabilityMeasure P] :
    1 - α ≤ P.real ((R π)ᶜ) := by
  have huniv : (1 : ℝ) ≤ P.real (R π) + P.real ((R π)ᶜ) := by
    calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ = P.real (R π ∪ (R π)ᶜ) := by rw [union_compl_self]
      _ ≤ P.real (R π) + P.real ((R π)ᶜ) := measureReal_union_le (R π) ((R π)ᶜ)
  linarith [hR π hπ P hP]

/-- Coverage lower bound phrased via `acceptedParts Γ R`. -/
theorem one_sub_le_measureReal_acceptedParts_of_isConfidenceSet {Γ : Partition M}
    {R : Set (Measure Ω) → Set Ω} {α : ℝ} (hR : IsConfidenceSet Γ R α)
    {π : Set (Measure Ω)} (hπ : π ∈ Γ) {P : Measure Ω} (hP : P ∈ π) [IsProbabilityMeasure P] :
    1 - α ≤ P.real {ω : Ω | π ∈ acceptedParts Γ R ω} := by
  rw [setOf_mem_acceptedParts_eq_compl R hπ]
  exact one_sub_le_measureReal_compl_of_isConfidenceSet hR hπ hP

/-- When `R π` is measurable and `P` is a probability measure, the coverage probability of `π ∈ Γ`
equals `1 - P.real (R π)`. -/
theorem measureReal_acceptedParts_eq_one_sub {Γ : Partition M} {R : Set (Measure Ω) → Set Ω}
    {π : Set (Measure Ω)} (hπ : π ∈ Γ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hmeas : MeasurableSet (R π)) :
    P.real {ω : Ω | π ∈ acceptedParts Γ R ω} = 1 - P.real (R π) := by
  rw [setOf_mem_acceptedParts_eq_compl R hπ, probReal_compl_eq_one_sub hmeas]

end ConfidenceSets

/-! ### 3. Confidence Diameter and Infinite-Diameter Predicates -/

section ConfidenceDiameter

variable {Ω : Type*} [MeasurableSpace Ω] {M : Set (Measure Ω)}

/-- Extended-nonnegative-real confidence diameter
`sup {ENNReal.ofReal (size π) | π ∈ Γ ∧ ω ∉ R π}` at outcome `ω : Ω`. -/
noncomputable def confidenceDiameter (Γ : Partition M) (size : Set (Measure Ω) → ℝ)
    (R : Set (Measure Ω) → Set Ω) (ω : Ω) : ℝ≥0∞ :=
  sSup ((fun π ↦ ENNReal.ofReal (size π)) '' {π ∈ (Γ : Set (Set (Measure Ω))) | ω ∉ R π})

/-- Definitional unfolding of `PaperLib.Statistics.confidenceDiameter`. -/
theorem confidenceDiameter_def (Γ : Partition M) (size : Set (Measure Ω) → ℝ)
    (R : Set (Measure Ω) → Set Ω) (ω : Ω) :
    confidenceDiameter Γ size R ω =
      sSup ((fun π ↦ ENNReal.ofReal (size π)) ''
        {π ∈ (Γ : Set (Set (Measure Ω))) | ω ∉ R π}) := by rfl

/-- Representation of `confidenceDiameter` as the supremum over `acceptedParts Γ R ω`. -/
theorem confidenceDiameter_eq_sSup_acceptedParts (Γ : Partition M) (size : Set (Measure Ω) → ℝ)
    (R : Set (Measure Ω) → Set Ω) (ω : Ω) :
    confidenceDiameter Γ size R ω =
      sSup ((fun π ↦ ENNReal.ofReal (size π)) '' acceptedParts Γ R ω) := by rfl

/-- Any unrejected part `π ∈ Γ` at `ω` bounds `confidenceDiameter Γ size R ω` below by
`ENNReal.ofReal (size π)`. -/
theorem le_confidenceDiameter_of_notMem {Γ : Partition M} {size : Set (Measure Ω) → ℝ}
    {R : Set (Measure Ω) → Set Ω} {π : Set (Measure Ω)} (hπ : π ∈ Γ) {ω : Ω} (hω : ω ∉ R π) :
    ENNReal.ofReal (size π) ≤ confidenceDiameter Γ size R ω :=
  le_sSup ⟨π, ⟨hπ, hω⟩, rfl⟩

/-- If `π ∈ Γ` satisfies `r ≤ size π`, then
`(R π)ᶜ ⊆ {ω | ENNReal.ofReal r ≤ confidenceDiameter Γ size R ω}`. -/
theorem compl_subset_setOf_le_confidenceDiameter {Γ : Partition M} {size : Set (Measure Ω) → ℝ}
    {R : Set (Measure Ω) → Set Ω} {π : Set (Measure Ω)} (hπ : π ∈ Γ) {r : ℝ} (hr : r ≤ size π) :
    (R π)ᶜ ⊆ {ω : Ω | ENNReal.ofReal r ≤ confidenceDiameter Γ size R ω} :=
  fun _ hω ↦ (ENNReal.ofReal_le_ofReal hr).trans (le_confidenceDiameter_of_notMem hπ hω)

/-- Natural-number threshold specialization of `compl_subset_setOf_le_confidenceDiameter`. -/
theorem compl_subset_setOf_natCast_le_confidenceDiameter {Γ : Partition M}
    {size : Set (Measure Ω) → ℝ} {R : Set (Measure Ω) → Set Ω} {π : Set (Measure Ω)}
    (hπ : π ∈ Γ) {n : ℕ} (hn : (n : ℝ) ≤ size π) :
    (R π)ᶜ ⊆ {ω : Ω | (n : ℝ≥0∞) ≤ confidenceDiameter Γ size R ω} := by
  simpa only [ENNReal.ofReal_natCast] using compl_subset_setOf_le_confidenceDiameter hπ hn

/-- The tail events `{ω | (n : ℝ≥0∞) ≤ confidenceDiameter Γ size R ω}` are antitone in `n : ℕ`. -/
theorem antitone_setOf_natCast_le_confidenceDiameter (Γ : Partition M)
    (size : Set (Measure Ω) → ℝ) (R : Set (Measure Ω) → Set Ω) :
    Antitone (fun n : ℕ ↦ {ω : Ω | (n : ℝ≥0∞) ≤ confidenceDiameter Γ size R ω}) :=
  fun _ _ hmn _ hω ↦ (Nat.cast_le.mpr hmn).trans (by simpa using hω)

/-- Countable tail-intersection representation of the infinite-diameter event:
`{ω | confidenceDiameter Γ size R ω = ⊤}` equals
`⋂ n : ℕ, {ω | (n : ℝ≥0∞) ≤ confidenceDiameter Γ size R ω}`. -/
theorem setOf_confidenceDiameter_eq_top_eq_iInter (Γ : Partition M)
    (size : Set (Measure Ω) → ℝ) (R : Set (Measure Ω) → Set Ω) :
    {ω : Ω | confidenceDiameter Γ size R ω = ⊤} =
      ⋂ n : ℕ, {ω : Ω | (n : ℝ≥0∞) ≤ confidenceDiameter Γ size R ω} := by
  ext ω
  simp only [mem_ofPred_eq, mem_iInter]
  refine ⟨fun h _ ↦ h ▸ le_top, fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨N, hN⟩ := exists_nat_gt (confidenceDiameter Γ size R ω).toReal
  have hle : (N : ℝ) ≤ (confidenceDiameter Γ size R ω).toReal := by
    simpa using ENNReal.toReal_mono hne (h N)
  exact not_lt_of_ge hle hN

/-- A confidence procedure `R` has infinite diameter with `P`-positive probability if
`0 < P {ω | confidenceDiameter Γ size R ω = ⊤}`. -/
def HasInfiniteDiameterPosProbAt (P : Measure Ω) (Γ : Partition M)
    (size : Set (Measure Ω) → ℝ) (R : Set (Measure Ω) → Set Ω) : Prop :=
  0 < P {ω : Ω | confidenceDiameter Γ size R ω = ⊤}

/-- Definitional unfolding of `PaperLib.Statistics.HasInfiniteDiameterPosProbAt`. -/
theorem hasInfiniteDiameterPosProbAt_def (P : Measure Ω) (Γ : Partition M)
    (size : Set (Measure Ω) → ℝ) (R : Set (Measure Ω) → Set Ω) :
    HasInfiniteDiameterPosProbAt P Γ size R =
      (0 < P {ω : Ω | confidenceDiameter Γ size R ω = ⊤}) := by rfl

@[simp, grind =]
theorem hasInfiniteDiameterPosProbAt_iff {P : Measure Ω} {Γ : Partition M}
    {size : Set (Measure Ω) → ℝ} {R : Set (Measure Ω) → Set Ω} :
    HasInfiniteDiameterPosProbAt P Γ size R ↔
      0 < P {ω : Ω | confidenceDiameter Γ size R ω = ⊤} := Iff.rfl

/-- For a finite measure `P`, `HasInfiniteDiameterPosProbAt P Γ size R` is equivalent to
`0 < P.real {ω | confidenceDiameter Γ size R ω = ⊤}`. -/
theorem hasInfiniteDiameterPosProbAt_iff_measureReal_pos {P : Measure Ω} [IsFiniteMeasure P]
    {Γ : Partition M} {size : Set (Measure Ω) → ℝ} {R : Set (Measure Ω) → Set Ω} :
    HasInfiniteDiameterPosProbAt P Γ size R ↔
      0 < P.real {ω : Ω | confidenceDiameter Γ size R ω = ⊤} := by
  rw [hasInfiniteDiameterPosProbAt_iff, Measure.real,
    ENNReal.toReal_pos_iff, and_iff_left (measure_lt_top P _)]

/-- A confidence procedure `R` has infinite diameter with positive probability across `M` if
`HasInfiniteDiameterPosProbAt P Γ size R` holds for every `P ∈ M`. -/
def HasInfiniteDiameterPosProb (M : Set (Measure Ω)) (Γ : Partition M)
    (size : Set (Measure Ω) → ℝ) (R : Set (Measure Ω) → Set Ω) : Prop :=
  ∀ P ∈ M, HasInfiniteDiameterPosProbAt P Γ size R

/-- Definitional unfolding of `PaperLib.Statistics.HasInfiniteDiameterPosProb`. -/
theorem hasInfiniteDiameterPosProb_def (M : Set (Measure Ω)) (Γ : Partition M)
    (size : Set (Measure Ω) → ℝ) (R : Set (Measure Ω) → Set Ω) :
    HasInfiniteDiameterPosProb M Γ size R = (∀ P ∈ M, HasInfiniteDiameterPosProbAt P Γ size R) := by
  rfl

@[grind =]
theorem hasInfiniteDiameterPosProb_iff {Γ : Partition M} {size : Set (Measure Ω) → ℝ}
    {R : Set (Measure Ω) → Set Ω} :
    HasInfiniteDiameterPosProb M Γ size R ↔ ∀ P ∈ M, HasInfiniteDiameterPosProbAt P Γ size R :=
  Iff.rfl

/-- When every `P ∈ M` is a finite measure, `HasInfiniteDiameterPosProb M Γ size R` is equivalent
to `∀ P ∈ M, 0 < P.real {ω | confidenceDiameter Γ size R ω = ⊤}`. -/
theorem hasInfiniteDiameterPosProb_iff_measureReal_pos (hFin : ∀ P ∈ M, IsFiniteMeasure P)
    {Γ : Partition M} {size : Set (Measure Ω) → ℝ} {R : Set (Measure Ω) → Set Ω} :
    HasInfiniteDiameterPosProb M Γ size R ↔
      ∀ P ∈ M, 0 < P.real {ω : Ω | confidenceDiameter Γ size R ω = ⊤} := by
  refine forall₂_congr fun P hP ↦ ?_
  have := hFin P hP
  exact hasInfiniteDiameterPosProbAt_iff_measureReal_pos

end ConfidenceDiameter

/-! ### 4. Sharpness of the Error Threshold `α < 1` -/

section LevelOneSharpness

variable {Ω : Type*} [MeasurableSpace Ω] {M : Set (Measure Ω)}

@[simp, grind =]
theorem acceptedParts_const_univ (Γ : Partition M) (ω : Ω) :
    acceptedParts Γ (fun _ ↦ Set.univ) ω = ∅ := by ext; simp

@[simp, grind =]
theorem confidenceDiameter_const_univ (Γ : Partition M) (size : Set (Measure Ω) → ℝ) (ω : Ω) :
    confidenceDiameter Γ size (fun _ ↦ Set.univ) ω = 0 := by
  simp [confidenceDiameter_eq_sSup_acceptedParts]

/-- For a family of probability measures `M`, `fun _ ↦ Set.univ` has confidence level `1`. -/
theorem isConfidenceSet_const_univ_one (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (Γ : Partition M) : IsConfidenceSet Γ (fun _ ↦ Set.univ) 1 := by
  intro π hπ P hP
  have := hProb P (Γ.subset_of_mem hπ hP)
  simp

/-- On any nonempty family `M` of probability measures, `fun _ ↦ Set.univ` has exact confidence
size `1`. -/
theorem hasConfidenceSize_const_univ_one (hM : M.Nonempty)
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) (Γ : Partition M) :
    HasConfidenceSize Γ (fun _ ↦ Set.univ) 1 := by
  refine ⟨isConfidenceSet_const_univ_one hProb Γ,
    le_antisymm (confidenceErrorSup_le_one hM hProb Γ _) ?_⟩
  obtain ⟨π, hπ⟩ := Γ.parts_nonempty hM.ne_empty
  obtain ⟨P, hP⟩ := Γ.nonempty_of_mem hπ
  have := hProb P (Γ.subset_of_mem hπ hP)
  simpa using measureReal_le_confidenceErrorSup hProb (R := fun _ ↦ Set.univ) hπ hP

/-- The universal rejection rule `fun _ ↦ Set.univ` never has positive-probability infinite
diameter. -/
theorem not_hasInfiniteDiameterPosProbAt_const_univ (P : Measure Ω) (Γ : Partition M)
    (size : Set (Measure Ω) → ℝ) :
    ¬ HasInfiniteDiameterPosProbAt P Γ size (fun _ ↦ Set.univ) := by simp

/-- **Sharpness of `α < 1` in the Gleser–Hwang theorem**: at error level `α = 1`, for any nonempty
family `M` of probability measures, `R := fun _ ↦ Set.univ` satisfies `IsConfidenceSet Γ R 1` and
`HasConfidenceSize Γ R 1`, has identically zero Borel measurable diameter, and fails
`HasInfiniteDiameterPosProb M Γ size R`. -/
theorem not_hasInfiniteDiameterPosProb_at_level_one (hM : M.Nonempty)
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) (Γ : Partition M)
    (size : Set (Measure Ω) → ℝ) :
    IsConfidenceSet Γ (fun _ ↦ Set.univ) 1 ∧
      HasConfidenceSize Γ (fun _ ↦ Set.univ) 1 ∧
      Measurable (confidenceDiameter Γ size (fun _ ↦ Set.univ)) ∧
      confidenceDiameter Γ size (fun _ ↦ Set.univ) = 0 ∧
      ¬ HasInfiniteDiameterPosProb M Γ size (fun _ ↦ Set.univ) := by
  have hzero : confidenceDiameter Γ size (fun _ ↦ Set.univ) = 0 :=
    funext (confidenceDiameter_const_univ Γ size)
  obtain ⟨P₀, hP₀⟩ := hM
  exact ⟨isConfidenceSet_const_univ_one hProb Γ,
    hasConfidenceSize_const_univ_one ⟨P₀, hP₀⟩ hProb Γ,
    hzero ▸ measurable_const, hzero,
    fun h ↦ not_hasInfiniteDiameterPosProbAt_const_univ P₀ Γ size (h P₀ hP₀)⟩

end LevelOneSharpness

/-! ### 5. Density Bridges, Moving-Tail Convergence, and the Gleser–Hwang Theorem -/

section GleserHwang

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An integrable `μ`-almost everywhere nonnegative density `p` with integral `1` induces a
probability measure `μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω))`. -/
theorem isProbabilityMeasure_withDensity_of_integral_eq_one {p : Ω → ℝ}
    (hp_int : Integrable p μ) (hp_nonneg : 0 ≤ᵐ[μ] p) (hp_one : ∫ ω, p ω ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω))) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp_int hp_nonneg, hp_one, ENNReal.ofReal_one]⟩

/-- Conversely, if `μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω))` is a probability measure for an
`AEStronglyMeasurable` `μ`-almost everywhere nonnegative `p`, then `Integrable p μ` and
`∫ p ∂μ = 1`. -/
theorem integrable_and_integral_eq_one_of_isProbabilityMeasure_withDensity {p : Ω → ℝ}
    (hp_meas : AEStronglyMeasurable p μ) (hp_nonneg : 0 ≤ᵐ[μ] p)
    [hP : IsProbabilityMeasure (μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω)))] :
    Integrable p μ ∧ ∫ ω, p ω ∂μ = 1 := by
  have hlint : ∫⁻ ω, ENNReal.ofReal (p ω) ∂μ = 1 := by
    simpa [withDensity_apply _ MeasurableSet.univ] using hP.measure_univ
  have hfin : HasFiniteIntegral p μ := by
    rw [hasFiniteIntegral_iff_ofReal hp_nonneg, hlint]
    exact ENNReal.one_lt_top
  refine ⟨⟨hp_meas, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp_nonneg hp_meas, hlint, ENNReal.toReal_one]

/-- Real-valued measure evaluation of `μ.withDensity (ENNReal.ofReal ∘ p)` on a measurable set `s`
equals the Bochner set integral `∫ ω in s, p ω ∂μ`. -/
theorem measureReal_withDensity_eq_setIntegral {p : Ω → ℝ} (hp_int : Integrable p μ)
    (hp_nonneg : 0 ≤ᵐ[μ] p) {s : Set Ω} (hs : MeasurableSet s) :
    (μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω))).real s = ∫ ω in s, p ω ∂μ := by
  rw [Measure.real, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hp_int.restrict (ae_restrict_of_ae hp_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hp_nonneg))]

/-- **Support-inclusion domination**: if `p` is `μ`-almost everywhere measurable and nonnegative
and `Function.support pStar ⊆ Function.support p`, then
`μ.withDensity (ENNReal.ofReal ∘ pStar) ≪ μ.withDensity (ENNReal.ofReal ∘ p)`. -/
theorem absolutelyContinuous_withDensity_of_support_subset {pStar p : Ω → ℝ}
    (hp_meas : AEStronglyMeasurable p μ) (hp_nonneg : 0 ≤ᵐ[μ] p)
    (hsupp : Function.support pStar ⊆ Function.support p) :
    μ.withDensity (fun ω ↦ ENNReal.ofReal (pStar ω)) ≪
      μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω)) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hPs ↦ ?_
  rw [withDensity_apply _ hs] at hPs ⊢
  have hae_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (p ω)) (μ.restrict s) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable hp_meas.aemeasurable).restrict
  have hpStar_zero : (fun ω ↦ ENNReal.ofReal (pStar ω)) =ᵐ[μ.restrict s] 0 := by
    filter_upwards [(lintegral_eq_zero_iff' hae_meas).mp hPs, ae_restrict_of_ae hp_nonneg]
      with ω hω0 (hω_nonneg : 0 ≤ p ω)
    have hpStar_eq : pStar ω = 0 := by
      by_contra hne
      exact hsupp hne (le_antisymm (ENNReal.ofReal_eq_zero.mp hω0) hω_nonneg)
    simp [hpStar_eq]
  simpa using lintegral_congr_ae hpStar_zero

/-- **Moving-tail integral convergence under `L¹(μ)` convergence**: if `D : Ω → ℝ≥0∞` is Borel
measurable and `q m → pStar` in `L¹(μ)`, then `∫ ω in {m ≤ D ω}, q m ω ∂μ` converges to
`∫ ω in {D ω = ⊤}, pStar ω ∂μ` as `m → ∞`. -/
theorem tendsto_setIntegral_ge_of_tendsto_l1 {D : Ω → ℝ≥0∞} (hD : Measurable D)
    {q : ℕ → Ω → ℝ} {pStar : Ω → ℝ} (hq_int : ∀ m, Integrable (q m) μ)
    (hpStar_int : Integrable pStar μ)
    (hl1 : Tendsto (fun m ↦ ∫ ω, ‖q m ω - pStar ω‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ ∫ ω in {ω | (m : ℝ≥0∞) ≤ D ω}, q m ω ∂μ) atTop
      (𝓝 (∫ ω in {ω | D ω = ⊤}, pStar ω ∂μ)) := by
  let A : ℕ → Set Ω := fun m ↦ {ω | (m : ℝ≥0∞) ≤ D ω}
  let ATop : Set Ω := {ω | D ω = ⊤}
  have hA_meas (m : ℕ) : MeasurableSet (A m) := hD measurableSet_Ici
  have hATop_meas : MeasurableSet ATop := hD (measurableSet_singleton ⊤)
  have hpStar_lim :
      Tendsto (fun m ↦ ∫ ω in A m, pStar ω ∂μ) atTop (𝓝 (∫ ω in ATop, pStar ω ∂μ)) := by
    simp_rw [← integral_indicator (hA_meas _)]
    rw [← integral_indicator hATop_meas]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖pStar ω‖)
      (fun m ↦ hpStar_int.aestronglyMeasurable.indicator (hA_meas m)) hpStar_int.norm
      (fun _ ↦ Eventually.of_forall fun ω ↦ norm_indicator_le_norm_self pStar ω)
      (Eventually.of_forall fun ω ↦ ?_)
    by_cases htop : D ω = ⊤
    · have hmem (m : ℕ) : ω ∈ A m := by dsimp [A]; rw [htop]; exact le_top
      have hmemTop : ω ∈ ATop := htop
      have heq : (fun m : ℕ ↦ (A m).indicator pStar ω) = fun _ ↦ (ATop).indicator pStar ω := by
        ext m
        rw [indicator_of_mem (hmem m), indicator_of_mem hmemTop]
      rw [heq]
      exact tendsto_const_nhds
    · have hnotTop : ω ∉ ATop := htop
      rw [indicator_of_notMem hnotTop]
      obtain ⟨N, hN⟩ := exists_nat_gt (D ω).toReal
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      rw [indicator_of_notMem (fun hmD ↦ by
        have hle : (m : ℝ) ≤ (D ω).toReal := by simpa using ENNReal.toReal_mono htop hmD
        linarith [show (N : ℝ) ≤ m from Nat.cast_le.mpr hm])]
  have hdiff : Tendsto (fun m ↦ (∫ ω in A m, q m ω ∂μ) - ∫ ω in A m, pStar ω ∂μ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hl1
    rw [← integral_sub (hq_int m).restrict hpStar_int.restrict]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral ((hq_int m).sub hpStar_int).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _))
  simpa using hdiff.add hpStar_lim

/-- **Moving-tail integral convergence via Scheffé's lemma**: if nonnegative integrable functions
`q m` converge `μ`-almost everywhere to `pStar` and `∫ q m ∂μ → ∫ pStar ∂μ`, then
`∫ ω in {m ≤ D ω}, q m ω ∂μ → ∫ ω in {D ω = ⊤}, pStar ω ∂μ`. -/
theorem tendsto_setIntegral_ge_of_ae_tendsto {D : Ω → ℝ≥0∞} (hD : Measurable D)
    {q : ℕ → Ω → ℝ} {pStar : Ω → ℝ} (hq_int : ∀ m, Integrable (q m) μ)
    (hq_nonneg : ∀ m, 0 ≤ᵐ[μ] q m) (hpStar_int : Integrable pStar μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun m ↦ q m ω) atTop (𝓝 (pStar ω)))
    (hint : Tendsto (fun m ↦ ∫ ω, q m ω ∂μ) atTop (𝓝 (∫ ω, pStar ω ∂μ))) :
    Tendsto (fun m : ℕ ↦ ∫ ω in {ω | (m : ℝ≥0∞) ≤ D ω}, q m ω ∂μ) atTop
      (𝓝 (∫ ω in {ω | D ω = ⊤}, pStar ω ∂μ)) :=
  tendsto_setIntegral_ge_of_tendsto_l1 hD hq_int hpStar_int
    (MeasureTheory.tendsto_integral_norm_sub_of_tendsto_integral hq_int hpStar_int hq_nonneg
      hlim hint)

private lemma exists_subseq_ge_nat {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ m : ℕ, (m : ℝ) ≤ f (φ m) := by
  have hex (m : ℕ) : ∃ N : ℕ, ∀ n ≥ N, (m : ℝ) ≤ f n :=
    eventually_atTop.mp (tendsto_atTop.mp hf (m : ℝ))
  exact ⟨fun m ↦ max m (Classical.choose (hex m)),
    tendsto_atTop_mono (fun m ↦ le_max_left m _) tendsto_id,
    fun m ↦ Classical.choose_spec (hex m) _ (le_max_right m _)⟩

private lemma pos_prob_of_pos_setIntegral_withDensity {M : Set (Measure Ω)}
    {Γ : Partition M} {size : Set (Measure Ω) → ℝ} {R : Set (Measure Ω) → Set Ω}
    (hD : Measurable (confidenceDiameter Γ size R)) {pStar : Ω → ℝ}
    (hpStar_int : Integrable pStar μ) (hpStar_nonneg : 0 ≤ᵐ[μ] pStar)
    (hpos : 0 < ∫ ω in {ω | confidenceDiameter Γ size R ω = ⊤}, pStar ω ∂μ)
    (hdom : ∀ P ∈ M, μ.withDensity (fun ω ↦ ENNReal.ofReal (pStar ω)) ≪ P) :
    HasInfiniteDiameterPosProb M Γ size R := by
  intro P hP
  rw [hasInfiniteDiameterPosProbAt_iff, pos_iff_ne_zero]
  intro hPzero
  have hmeas : MeasurableSet {ω : Ω | confidenceDiameter Γ size R ω = ⊤} :=
    hD (measurableSet_singleton ⊤)
  have hEq := measureReal_withDensity_eq_setIntegral hpStar_int hpStar_nonneg hmeas
  have hRealZero : ∫ ω in {ω | confidenceDiameter Γ size R ω = ⊤}, pStar ω ∂μ = 0 := by
    rw [← hEq, Measure.real, hdom P hP hPzero, ENNReal.toReal_zero]
  linarith

/-- **`L¹(μ)` Gleser–Hwang nonexistence theorem**: if `PSeq n ∈ M` has density `pSeq n` converging
in `L¹(μ)` to `pStar`, `μ.withDensity (ENNReal.ofReal ∘ pStar) ≪ P` for all `P ∈ M`, and
`size (Γ.partOf (PSeq n)) → ∞`, then every confidence set `R` of error level `α < 1` with Borel
measurable diameter has infinite diameter with positive probability across `M`. -/
theorem gleser_hwang_of_tendsto_l1 {M : Set (Measure Ω)}
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) {Γ : Partition M}
    {size : Set (Measure Ω) → ℝ} {R : Set (Measure Ω) → Set Ω} {α : ℝ}
    (hR : IsConfidenceSet Γ R α) (hα : α < 1) (hD : Measurable (confidenceDiameter Γ size R))
    {PSeq : ℕ → Measure Ω} {pSeq : ℕ → Ω → ℝ} {pStar : Ω → ℝ}
    (hPSeq_mem : ∀ n, PSeq n ∈ M)
    (hPSeq_dens : ∀ n, PSeq n = μ.withDensity (fun ω ↦ ENNReal.ofReal (pSeq n ω)))
    (hpSeq_meas : ∀ n, AEStronglyMeasurable (pSeq n) μ) (hpSeq_nonneg : ∀ n, 0 ≤ᵐ[μ] pSeq n)
    (hpStar_int : Integrable pStar μ) (hpStar_nonneg : 0 ≤ᵐ[μ] pStar)
    (hl1 : Tendsto (fun n ↦ ∫ ω, ‖pSeq n ω - pStar ω‖ ∂μ) atTop (𝓝 0))
    (hdom : ∀ P ∈ M, μ.withDensity (fun ω ↦ ENNReal.ofReal (pStar ω)) ≪ P)
    (hsize : Tendsto (fun n ↦ size (Γ.partOf (PSeq n))) atTop atTop) :
    HasInfiniteDiameterPosProb M Γ size R := by
  have hpSeq_int (n : ℕ) : Integrable (pSeq n) μ := by
    have : IsProbabilityMeasure (μ.withDensity (fun ω ↦ ENNReal.ofReal (pSeq n ω))) :=
      hPSeq_dens n ▸ hProb (PSeq n) (hPSeq_mem n)
    exact (integrable_and_integral_eq_one_of_isProbabilityMeasure_withDensity
      (hpSeq_meas n) (hpSeq_nonneg n)).1
  obtain ⟨φ, hφ_tendsto, hφ_ge⟩ := exists_subseq_ge_nat hsize
  have hbound (m : ℕ) :
      1 - α ≤ ∫ ω in {ω | (m : ℝ≥0∞) ≤ confidenceDiameter Γ size R ω}, pSeq (φ m) ω ∂μ := by
    let n := φ m
    have hProb_n : IsProbabilityMeasure (PSeq n) := hProb (PSeq n) (hPSeq_mem n)
    have hdens := measureReal_withDensity_eq_setIntegral (hpSeq_int n) (hpSeq_nonneg n)
      (hD (@measurableSet_Ici ℝ≥0∞ _ _ _ _ (m : ℝ≥0∞) _))
    calc 1 - α ≤ (PSeq n).real ((R (Γ.partOf (PSeq n)))ᶜ) :=
          one_sub_le_measureReal_compl_of_isConfidenceSet hR (Γ.partOf_mem (hPSeq_mem n))
            (Γ.mem_partOf (hPSeq_mem n))
      _ ≤ (PSeq n).real {ω | (m : ℝ≥0∞) ≤ confidenceDiameter Γ size R ω} :=
          measureReal_mono (compl_subset_setOf_natCast_le_confidenceDiameter
            (Γ.partOf_mem (hPSeq_mem n)) (hφ_ge m))
      _ = ∫ ω in {ω | (m : ℝ≥0∞) ≤ confidenceDiameter Γ size R ω}, pSeq n ω ∂μ := by
          rw [hPSeq_dens n]
          exact hdens
  have hle_star : 1 - α ≤ ∫ ω in {ω | confidenceDiameter Γ size R ω = ⊤}, pStar ω ∂μ :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_setIntegral_ge_of_tendsto_l1 hD (fun m ↦ hpSeq_int (φ m)) hpStar_int
        (hl1.comp hφ_tendsto))
      (Eventually.of_forall hbound)
  exact pos_prob_of_pos_setIntegral_withDensity hD hpStar_int hpStar_nonneg
    ((sub_pos.mpr hα).trans_le hle_star) hdom

/-- **Gleser–Hwang nonexistence theorem (measure-domination form)**: if `PSeq n ∈ M` has `μ`-density
`pSeq n` converging `μ`-almost everywhere to a probability density `pStar` whose induced measure is
dominated by every `P ∈ M`, and `size (Γ.partOf (PSeq n)) → ∞`, then every confidence set `R` of
error level `α < 1` with Borel measurable diameter has infinite diameter with positive probability
across `M`. -/
theorem gleser_hwang {M : Set (Measure Ω)}
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) {Γ : Partition M}
    {size : Set (Measure Ω) → ℝ} {R : Set (Measure Ω) → Set Ω} {α : ℝ}
    (hR : IsConfidenceSet Γ R α) (hα : α < 1) (hD : Measurable (confidenceDiameter Γ size R))
    {PSeq : ℕ → Measure Ω} {pSeq : ℕ → Ω → ℝ} {pStar : Ω → ℝ}
    (hPSeq_mem : ∀ n, PSeq n ∈ M)
    (hPSeq_dens : ∀ n, PSeq n = μ.withDensity (fun ω ↦ ENNReal.ofReal (pSeq n ω)))
    (hpSeq_meas : ∀ n, AEStronglyMeasurable (pSeq n) μ) (hpSeq_nonneg : ∀ n, 0 ≤ᵐ[μ] pSeq n)
    (hpStar_int : Integrable pStar μ) (hpStar_nonneg : 0 ≤ᵐ[μ] pStar)
    (hpStar_one : ∫ ω, pStar ω ∂μ = 1)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ pSeq n ω) atTop (𝓝 (pStar ω)))
    (hdom : ∀ P ∈ M, μ.withDensity (fun ω ↦ ENNReal.ofReal (pStar ω)) ≪ P)
    (hsize : Tendsto (fun n ↦ size (Γ.partOf (PSeq n))) atTop atTop) :
    HasInfiniteDiameterPosProb M Γ size R := by
  have hpSeq_int_one (n : ℕ) : Integrable (pSeq n) μ ∧ ∫ ω, pSeq n ω ∂μ = 1 := by
    have : IsProbabilityMeasure (μ.withDensity (fun ω ↦ ENNReal.ofReal (pSeq n ω))) :=
      hPSeq_dens n ▸ hProb (PSeq n) (hPSeq_mem n)
    exact integrable_and_integral_eq_one_of_isProbabilityMeasure_withDensity
      (hpSeq_meas n) (hpSeq_nonneg n)
  have hint : Tendsto (fun n ↦ ∫ ω, pSeq n ω ∂μ) atTop (𝓝 (∫ ω, pStar ω ∂μ)) := by
    simp_rw [(hpSeq_int_one _).2, hpStar_one]; exact tendsto_const_nhds
  exact gleser_hwang_of_tendsto_l1 hProb hR hα hD hPSeq_mem hPSeq_dens hpSeq_meas hpSeq_nonneg
    hpStar_int hpStar_nonneg
    (MeasureTheory.tendsto_integral_norm_sub_of_tendsto_integral
      (fun n ↦ (hpSeq_int_one n).1) hpStar_int hpSeq_nonneg hlim hint) hdom hsize

/-- **Gleser–Hwang nonexistence theorem (support-inclusion form)**: specialization of
`PaperLib.Statistics.gleser_hwang` when every `P ∈ M` admits a nonnegative `AEStronglyMeasurable`
`μ`-density `p` satisfying `Function.support pStar ⊆ Function.support p`. -/
theorem gleser_hwang_of_support {M : Set (Measure Ω)}
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P) {Γ : Partition M}
    {size : Set (Measure Ω) → ℝ} {R : Set (Measure Ω) → Set Ω} {α : ℝ}
    (hR : IsConfidenceSet Γ R α) (hα : α < 1) (hD : Measurable (confidenceDiameter Γ size R))
    {PSeq : ℕ → Measure Ω} {pSeq : ℕ → Ω → ℝ} {pStar : Ω → ℝ}
    (hPSeq_mem : ∀ n, PSeq n ∈ M)
    (hPSeq_dens : ∀ n, PSeq n = μ.withDensity (fun ω ↦ ENNReal.ofReal (pSeq n ω)))
    (hpSeq_meas : ∀ n, AEStronglyMeasurable (pSeq n) μ) (hpSeq_nonneg : ∀ n, 0 ≤ᵐ[μ] pSeq n)
    (hpStar_int : Integrable pStar μ) (hpStar_nonneg : 0 ≤ᵐ[μ] pStar)
    (hpStar_one : ∫ ω, pStar ω ∂μ = 1)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ pSeq n ω) atTop (𝓝 (pStar ω)))
    (hsupp : ∀ P ∈ M, ∃ p : Ω → ℝ, P = μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω)) ∧
      AEStronglyMeasurable p μ ∧ (0 ≤ᵐ[μ] p) ∧ Function.support pStar ⊆ Function.support p)
    (hsize : Tendsto (fun n ↦ size (Γ.partOf (PSeq n))) atTop atTop) :
    HasInfiniteDiameterPosProb M Γ size R := by
  refine gleser_hwang hProb hR hα hD hPSeq_mem hPSeq_dens hpSeq_meas hpSeq_nonneg
    hpStar_int hpStar_nonneg hpStar_one hlim (fun P hP ↦ ?_) hsize
  obtain ⟨p, rfl, hp_meas, hp_nonneg, hp_supp⟩ := hsupp P hP
  exact absolutelyContinuous_withDensity_of_support_subset hp_meas hp_nonneg hp_supp

end GleserHwang

/-! ### 6. Finite Mixture Concentration Extension -/

section MixtureGleserHwang

variable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] {μ : Measure Ω}
  {M : Set (Measure Ω)} {Γ : Partition M} {size : Set (Measure Ω) → ℝ}
  {R : Set (Measure Ω) → Set Ω} {α : ℝ}
  {PSeq : ℕ → Measure Ω} {w : ℕ → κ → ℝ} {f : ℕ → κ → Ω → ℝ}
  {K' : Finset κ} {fStar : κ → Ω → ℝ}

/-- **Finite mixture Gleser–Hwang theorem**: if `PSeq n ∈ M` has finite mixture density
`∑ k, w n k * f n k ω` whose probability weights concentrate asymptotically on `K' : Finset κ`
(`∑ k ∈ K', w n k → 1`), each active component `k ∈ K'` converges `μ`-almost everywhere to a
probability density `fStar k` whose induced measure is dominated by every `P ∈ M`, and
`size (Γ.partOf (PSeq n)) → ∞`, then every confidence set `R` of error level `α < 1` with Borel
measurable diameter has infinite diameter with positive probability across `M`. -/
theorem gleser_hwang_mixture (hR : IsConfidenceSet Γ R α) (hα : α < 1)
    (hD : Measurable (confidenceDiameter Γ size R)) (hPSeq_mem : ∀ n, PSeq n ∈ M)
    (hPSeq_dens : ∀ n, PSeq n = μ.withDensity (fun ω ↦ ENNReal.ofReal (∑ k, w n k * f n k ω)))
    (hw_nonneg : ∀ n k, 0 ≤ w n k) (hw_sum : ∀ n, ∑ k, w n k = 1)
    (hw_conc : Tendsto (fun n ↦ ∑ k ∈ K', w n k) atTop (𝓝 1))
    (hf_int : ∀ n k, Integrable (f n k) μ) (hf_nonneg : ∀ n k, 0 ≤ᵐ[μ] f n k)
    (hf_one : ∀ n k, ∫ ω, f n k ω ∂μ = 1) (hfStar_int : ∀ k ∈ K', Integrable (fStar k) μ)
    (hfStar_nonneg : ∀ k ∈ K', 0 ≤ᵐ[μ] fStar k) (hfStar_one : ∀ k ∈ K', ∫ ω, fStar k ω ∂μ = 1)
    (hlim : ∀ k ∈ K', ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n k ω) atTop (𝓝 (fStar k ω)))
    (hdom : ∀ k ∈ K', ∀ P ∈ M, μ.withDensity (fun ω ↦ ENNReal.ofReal (fStar k ω)) ≪ P)
    (hsize : Tendsto (fun n ↦ size (Γ.partOf (PSeq n))) atTop atTop) :
    HasInfiniteDiameterPosProb M Γ size R := by
  classical
  let pMix : ℕ → Ω → ℝ := fun n ω ↦ ∑ k, w n k * f n k ω
  have hpMix_int (n : ℕ) : Integrable (pMix n) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hf_int n k).const_mul (w n k)
  have hpMix_nonneg (n : ℕ) : 0 ≤ᵐ[μ] pMix n := by
    filter_upwards [ae_all_iff.mpr (hf_nonneg n)] with ω hω
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_nonneg n k) (hω k)
  have hpMix_one (n : ℕ) : ∫ ω, pMix n ω ∂μ = 1 := by
    change ∫ ω, (∑ k, w n k * f n k ω) ∂μ = 1
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hf_int n k).const_mul (w n k)]
    simp_rw [integral_const_mul, hf_one n, mul_one, hw_sum n]
  obtain ⟨φ, hφ_tendsto, hφ_ge⟩ := exists_subseq_ge_nat hsize
  let A : ℕ → Set Ω := fun m ↦ {ω | (m : ℝ≥0∞) ≤ confidenceDiameter Γ size R ω}
  have hupper (m : ℕ) :
      1 - α ≤ (∑ k ∈ K', ∫ ω in A m, f (φ m) k ω ∂μ) + (1 - ∑ k ∈ K', w (φ m) k) := by
    let n := φ m
    have hProb_n : IsProbabilityMeasure (PSeq n) :=
      hPSeq_dens n ▸ isProbabilityMeasure_withDensity_of_integral_eq_one
        (hpMix_int n) (hpMix_nonneg n) (hpMix_one n)
    have hdens := measureReal_withDensity_eq_setIntegral (hpMix_int n) (hpMix_nonneg n)
      (hD (@measurableSet_Ici ℝ≥0∞ _ _ _ _ (m : ℝ≥0∞) _))
    have h1 : 1 - α ≤ ∑ k, w n k * ∫ ω in A m, f n k ω ∂μ := by
      calc 1 - α ≤ (PSeq n).real ((R (Γ.partOf (PSeq n)))ᶜ) :=
            one_sub_le_measureReal_compl_of_isConfidenceSet hR
              (Γ.partOf_mem (hPSeq_mem n)) (Γ.mem_partOf (hPSeq_mem n))
        _ ≤ (PSeq n).real (A m) := measureReal_mono
            (compl_subset_setOf_natCast_le_confidenceDiameter
              (Γ.partOf_mem (hPSeq_mem n)) (hφ_ge m))
        _ = ∫ ω in A m, pMix n ω ∂μ := by
            rw [hPSeq_dens n]
            exact hdens
        _ = ∑ k, w n k * ∫ ω in A m, f n k ω ∂μ := by
            change ∫ ω in A m, (∑ k, w n k * f n k ω) ∂μ = _
            rw [integral_finsetSum Finset.univ fun k _ ↦ (hf_int n k).restrict.const_mul (w n k)]
            simp_rw [integral_const_mul]
    have hsplit : (∑ k, w n k * ∫ ω in A m, f n k ω ∂μ) =
        (∑ k ∈ K', w n k * ∫ ω in A m, f n k ω ∂μ) +
          ∑ k ∈ Finset.univ \ K', w n k * ∫ ω in A m, f n k ω ∂μ := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ K')]
    have hK'_le : (∑ k ∈ K', w n k * ∫ ω in A m, f n k ω ∂μ) ≤
        ∑ k ∈ K', ∫ ω in A m, f n k ω ∂μ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hw_le_one : w n k ≤ 1 :=
        hw_sum n ▸ Finset.single_le_sum (fun j _ ↦ hw_nonneg n j) (Finset.mem_univ k)
      exact (mul_le_mul_of_nonneg_right hw_le_one
        (integral_nonneg_of_ae (ae_restrict_of_ae (hf_nonneg n k)))).trans_eq (one_mul _)
    have hcompl_le : (∑ k ∈ Finset.univ \ K', w n k * ∫ ω in A m, f n k ω ∂μ) ≤
        1 - ∑ k ∈ K', w n k := by
      have hle_w : (∑ k ∈ Finset.univ \ K', w n k * ∫ ω in A m, f n k ω ∂μ) ≤
          ∑ k ∈ Finset.univ \ K', w n k :=
        Finset.sum_le_sum fun k _ ↦ (mul_le_mul_of_nonneg_left
          ((setIntegral_le_integral (hf_int n k) (hf_nonneg n k)).trans_eq (hf_one n k))
          (hw_nonneg n k)).trans_eq (mul_one _)
      have hu : (∑ k ∈ K', w n k) + ∑ k ∈ Finset.univ \ K', w n k = 1 := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ K'), hw_sum n]
      linarith
    linarith
  have hK'_lim : Tendsto (fun m ↦ ∑ k ∈ K', ∫ ω in A m, f (φ m) k ω ∂μ) atTop
      (𝓝 (∑ k ∈ K', ∫ ω in {ω | confidenceDiameter Γ size R ω = ⊤}, fStar k ω ∂μ)) := by
    refine tendsto_finsetSum K' fun k hk ↦ ?_
    have hint_k : Tendsto (fun m ↦ ∫ ω, f (φ m) k ω ∂μ) atTop (𝓝 (∫ ω, fStar k ω ∂μ)) := by
      simp_rw [hf_one _ k, hfStar_one k hk]; exact tendsto_const_nhds
    exact tendsto_setIntegral_ge_of_ae_tendsto hD (fun m ↦ hf_int (φ m) k)
      (fun m ↦ hf_nonneg (φ m) k) (hfStar_int k hk)
      ((hlim k hk).mono fun _ h ↦ h.comp hφ_tendsto) hint_k
  have hrem_lim : Tendsto (fun m ↦ (1 : ℝ) - ∑ k ∈ K', w (φ m) k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hw_conc.comp hφ_tendsto)
  have hsum_pos :
      0 < ∑ k ∈ K', ∫ ω in {ω | confidenceDiameter Γ size R ω = ⊤}, fStar k ω ∂μ :=
    (sub_pos.mpr hα).trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using hK'_lim.add hrem_lim) (Eventually.of_forall hupper))
  have hex_pos :
      ∃ k ∈ K', 0 < ∫ ω in {ω | confidenceDiameter Γ size R ω = ⊤}, fStar k ω ∂μ := by
    by_contra hnone
    push Not at hnone
    linarith [Finset.sum_nonpos hnone]
  obtain ⟨k₀, hk₀, hk₀_pos⟩ := hex_pos
  exact pos_prob_of_pos_setIntegral_withDensity hD (hfStar_int k₀ hk₀) (hfStar_nonneg k₀ hk₀)
    hk₀_pos (hdom k₀ hk₀)

/-- Component-size form of `PaperLib.Statistics.gleser_hwang_mixture`: when the part size of
`PSeq n` agrees with that of each active component measure `μ.withDensity (ENNReal.ofReal ∘ f n k)`
(`k ∈ K'`) and each active component part size diverges to `+∞`. -/
theorem gleser_hwang_mixture_of_components (hR : IsConfidenceSet Γ R α) (hα : α < 1)
    (hD : Measurable (confidenceDiameter Γ size R)) (hPSeq_mem : ∀ n, PSeq n ∈ M)
    (hPSeq_dens : ∀ n, PSeq n = μ.withDensity (fun ω ↦ ENNReal.ofReal (∑ k, w n k * f n k ω)))
    (hw_nonneg : ∀ n k, 0 ≤ w n k) (hw_sum : ∀ n, ∑ k, w n k = 1)
    (hw_conc : Tendsto (fun n ↦ ∑ k ∈ K', w n k) atTop (𝓝 1))
    (hf_int : ∀ n k, Integrable (f n k) μ) (hf_nonneg : ∀ n k, 0 ≤ᵐ[μ] f n k)
    (hf_one : ∀ n k, ∫ ω, f n k ω ∂μ = 1) (hfStar_int : ∀ k ∈ K', Integrable (fStar k) μ)
    (hfStar_nonneg : ∀ k ∈ K', 0 ≤ᵐ[μ] fStar k) (hfStar_one : ∀ k ∈ K', ∫ ω, fStar k ω ∂μ = 1)
    (hlim : ∀ k ∈ K', ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n k ω) atTop (𝓝 (fStar k ω)))
    (hdom : ∀ k ∈ K', ∀ P ∈ M, μ.withDensity (fun ω ↦ ENNReal.ofReal (fStar k ω)) ≪ P)
    (hsize_eq : ∀ n, ∀ k ∈ K', size (Γ.partOf (PSeq n)) =
      size (Γ.partOf (μ.withDensity (fun ω ↦ ENNReal.ofReal (f n k ω)))))
    (hsize_div : ∀ k ∈ K', Tendsto
      (fun n ↦ size (Γ.partOf (μ.withDensity (fun ω ↦ ENNReal.ofReal (f n k ω)))))
      atTop atTop) :
    HasInfiniteDiameterPosProb M Γ size R := by
  have hK'_ne : K'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hw_conc
  obtain ⟨k₀, hk₀⟩ := hK'_ne
  exact gleser_hwang_mixture hR hα hD hPSeq_mem hPSeq_dens hw_nonneg hw_sum hw_conc
    hf_int hf_nonneg hf_one hfStar_int hfStar_nonneg hfStar_one hlim hdom
    (by simp_rw [hsize_eq _ k₀ hk₀]; exact hsize_div k₀ hk₀)

/-- Support-inclusion specialization of `PaperLib.Statistics.gleser_hwang_mixture`. -/
theorem gleser_hwang_mixture_of_support (hR : IsConfidenceSet Γ R α) (hα : α < 1)
    (hD : Measurable (confidenceDiameter Γ size R)) (hPSeq_mem : ∀ n, PSeq n ∈ M)
    (hPSeq_dens : ∀ n, PSeq n = μ.withDensity (fun ω ↦ ENNReal.ofReal (∑ k, w n k * f n k ω)))
    (hw_nonneg : ∀ n k, 0 ≤ w n k) (hw_sum : ∀ n, ∑ k, w n k = 1)
    (hw_conc : Tendsto (fun n ↦ ∑ k ∈ K', w n k) atTop (𝓝 1))
    (hf_int : ∀ n k, Integrable (f n k) μ) (hf_nonneg : ∀ n k, 0 ≤ᵐ[μ] f n k)
    (hf_one : ∀ n k, ∫ ω, f n k ω ∂μ = 1) (hfStar_int : ∀ k ∈ K', Integrable (fStar k) μ)
    (hfStar_nonneg : ∀ k ∈ K', 0 ≤ᵐ[μ] fStar k) (hfStar_one : ∀ k ∈ K', ∫ ω, fStar k ω ∂μ = 1)
    (hlim : ∀ k ∈ K', ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n k ω) atTop (𝓝 (fStar k ω)))
    (hsupp : ∀ P ∈ M, ∃ p : Ω → ℝ, P = μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω)) ∧
      AEStronglyMeasurable p μ ∧ (0 ≤ᵐ[μ] p) ∧
      ∀ k ∈ K', Function.support (fStar k) ⊆ Function.support p)
    (hsize : Tendsto (fun n ↦ size (Γ.partOf (PSeq n))) atTop atTop) :
    HasInfiniteDiameterPosProb M Γ size R := by
  refine gleser_hwang_mixture hR hα hD hPSeq_mem hPSeq_dens hw_nonneg hw_sum hw_conc
    hf_int hf_nonneg hf_one hfStar_int hfStar_nonneg hfStar_one hlim (fun k hk P hP ↦ ?_) hsize
  obtain ⟨p, rfl, hp_meas, hp_nonneg, hp_supp⟩ := hsupp P hP
  exact absolutelyContinuous_withDensity_of_support_subset hp_meas hp_nonneg (hp_supp k hk)

/-- Support-inclusion and component-size specialization of
`PaperLib.Statistics.gleser_hwang_mixture` for finite selection-mixture models. -/
theorem gleser_hwang_mixture_of_components_support (hR : IsConfidenceSet Γ R α) (hα : α < 1)
    (hD : Measurable (confidenceDiameter Γ size R)) (hPSeq_mem : ∀ n, PSeq n ∈ M)
    (hPSeq_dens : ∀ n, PSeq n = μ.withDensity (fun ω ↦ ENNReal.ofReal (∑ k, w n k * f n k ω)))
    (hw_nonneg : ∀ n k, 0 ≤ w n k) (hw_sum : ∀ n, ∑ k, w n k = 1)
    (hw_conc : Tendsto (fun n ↦ ∑ k ∈ K', w n k) atTop (𝓝 1))
    (hf_int : ∀ n k, Integrable (f n k) μ) (hf_nonneg : ∀ n k, 0 ≤ᵐ[μ] f n k)
    (hf_one : ∀ n k, ∫ ω, f n k ω ∂μ = 1) (hfStar_int : ∀ k ∈ K', Integrable (fStar k) μ)
    (hfStar_nonneg : ∀ k ∈ K', 0 ≤ᵐ[μ] fStar k) (hfStar_one : ∀ k ∈ K', ∫ ω, fStar k ω ∂μ = 1)
    (hlim : ∀ k ∈ K', ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n k ω) atTop (𝓝 (fStar k ω)))
    (hsupp : ∀ P ∈ M, ∃ p : Ω → ℝ, P = μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω)) ∧
      AEStronglyMeasurable p μ ∧ (0 ≤ᵐ[μ] p) ∧
      ∀ k ∈ K', Function.support (fStar k) ⊆ Function.support p)
    (hsize_eq : ∀ n, ∀ k ∈ K', size (Γ.partOf (PSeq n)) =
      size (Γ.partOf (μ.withDensity (fun ω ↦ ENNReal.ofReal (f n k ω)))))
    (hsize_div : ∀ k ∈ K', Tendsto
      (fun n ↦ size (Γ.partOf (μ.withDensity (fun ω ↦ ENNReal.ofReal (f n k ω)))))
      atTop atTop) :
    HasInfiniteDiameterPosProb M Γ size R := by
  refine gleser_hwang_mixture_of_components hR hα hD hPSeq_mem hPSeq_dens hw_nonneg hw_sum hw_conc
    hf_int hf_nonneg hf_one hfStar_int hfStar_nonneg hfStar_one hlim (fun k hk P hP ↦ ?_)
    hsize_eq hsize_div
  obtain ⟨p, rfl, hp_meas, hp_nonneg, hp_supp⟩ := hsupp P hP
  exact absolutelyContinuous_withDensity_of_support_subset hp_meas hp_nonneg (hp_supp k hk)

end MixtureGleserHwang

/-- `Fin K`-indexed specialization of `PaperLib.Statistics.gleser_hwang_mixture` for `K`-component
mixture models. -/
theorem gleser_hwang_mixture_fin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ}
    {M : Set (Measure Ω)} {Γ : Partition M} {size : Set (Measure Ω) → ℝ}
    {R : Set (Measure Ω) → Set Ω} {α : ℝ}
    (hR : IsConfidenceSet Γ R α) (hα : α < 1) (hD : Measurable (confidenceDiameter Γ size R))
    {PSeq : ℕ → Measure Ω} {w : ℕ → Fin K → ℝ} {f : ℕ → Fin K → Ω → ℝ}
    {K' : Finset (Fin K)} {fStar : Fin K → Ω → ℝ} (hPSeq_mem : ∀ n, PSeq n ∈ M)
    (hPSeq_dens : ∀ n, PSeq n = μ.withDensity (fun ω ↦ ENNReal.ofReal (∑ k, w n k * f n k ω)))
    (hw_nonneg : ∀ n k, 0 ≤ w n k) (hw_sum : ∀ n, ∑ k, w n k = 1)
    (hw_conc : Tendsto (fun n ↦ ∑ k ∈ K', w n k) atTop (𝓝 1))
    (hf_int : ∀ n k, Integrable (f n k) μ) (hf_nonneg : ∀ n k, 0 ≤ᵐ[μ] f n k)
    (hf_one : ∀ n k, ∫ ω, f n k ω ∂μ = 1) (hfStar_int : ∀ k ∈ K', Integrable (fStar k) μ)
    (hfStar_nonneg : ∀ k ∈ K', 0 ≤ᵐ[μ] fStar k) (hfStar_one : ∀ k ∈ K', ∫ ω, fStar k ω ∂μ = 1)
    (hlim : ∀ k ∈ K', ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n k ω) atTop (𝓝 (fStar k ω)))
    (hdom : ∀ k ∈ K', ∀ P ∈ M, μ.withDensity (fun ω ↦ ENNReal.ofReal (fStar k ω)) ≪ P)
    (hsize : Tendsto (fun n ↦ size (Γ.partOf (PSeq n))) atTop atTop) :
    HasInfiniteDiameterPosProb M Γ size R :=
  gleser_hwang_mixture hR hα hD hPSeq_mem hPSeq_dens hw_nonneg hw_sum hw_conc
    hf_int hf_nonneg hf_one hfStar_int hfStar_nonneg hfStar_one hlim hdom hsize

/-! ### 7. Bahadur–Savage Convex-Mixture Nonexistence Theorem for the Mean -/

section BahadurSavage

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma integral_obs_withDensity_eq {X p : Ω → ℝ} (hp_meas : AEStronglyMeasurable p μ)
    (hp_nonneg : 0 ≤ᵐ[μ] p) :
    ∫ ω, X ω ∂(μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω))) = ∫ ω, X ω * p ω ∂μ := by
  have hf_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (p ω)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hp_meas.aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf_meas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hp_nonneg.mono fun ω (hω : 0 ≤ p ω) ↦ by
    simp [ENNReal.toReal_ofReal hω, mul_comm])

/-- **Bahadur–Savage infinite-diameter theorem for the mean**: on `(Ω, μ)` with observable
`X : Ω → ℝ`, if `D : Set (Ω → ℝ)` is a convex family of `μ`-probability densities with
`Integrable (fun ω ↦ X ω * p ω) μ` for all `p ∈ D`, minimal-support anchor `p₀ ∈ D`, and unbounded
`|∫ ω, X ω * q ω ∂μ|`, then for `M = {μ.withDensity (ENNReal.ofReal ∘ p) | p ∈ D}` partitioned by
mean `fun P ↦ ∫ ω, X ω ∂P` with size `fiberSize (fun P ↦ ∫ ω, X ω ∂P) abs`, every confidence set
`R` of error level `α < 1` with Borel measurable diameter has infinite diameter with positive
probability across `M`. -/
theorem bahadur_savage_mean {X : Ω → ℝ} {D : Set (Ω → ℝ)}
    (hD_conv : Convex ℝ D) (hD_int : ∀ p ∈ D, Integrable p μ)
    (hD_nonneg : ∀ p ∈ D, 0 ≤ᵐ[μ] p) (hD_one : ∀ p ∈ D, ∫ ω, p ω ∂μ = 1)
    (hD_mean : ∀ p ∈ D, Integrable (fun ω ↦ X ω * p ω) μ)
    {p₀ : Ω → ℝ} (hp₀_mem : p₀ ∈ D)
    (hp₀_supp : ∀ p ∈ D, Function.support p₀ ⊆ Function.support p)
    (hunbdd : ∀ B : ℝ, ∃ q ∈ D, B ≤ |∫ ω, X ω * q ω ∂μ|)
    {R : Set (Measure Ω) → Set Ω} {α : ℝ}
    (hR : IsConfidenceSet
      (fiberPartition {P | ∃ p ∈ D, P = μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω))}
        (fun P ↦ ∫ ω, X ω ∂P)) R α)
    (hα : α < 1)
    (hMeas : Measurable (confidenceDiameter
      (fiberPartition {P | ∃ p ∈ D, P = μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω))}
        (fun P ↦ ∫ ω, X ω ∂P))
      (fiberSize (fun P ↦ ∫ ω, X ω ∂P) abs) R)) :
    HasInfiniteDiameterPosProb
      {P | ∃ p ∈ D, P = μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω))}
      (fiberPartition {P | ∃ p ∈ D, P = μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω))}
        (fun P ↦ ∫ ω, X ω ∂P))
      (fiberSize (fun P ↦ ∫ ω, X ω ∂P) abs) R := by
  let M : Set (Measure Ω) := {P | ∃ p ∈ D, P = μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω))}
  let g : Measure Ω → ℝ := fun P ↦ ∫ ω, X ω ∂P
  have hProb : ∀ P ∈ M, IsProbabilityMeasure P := by
    rintro P ⟨p, hp, rfl⟩
    exact isProbabilityMeasure_withDensity_of_integral_eq_one
      (hD_int p hp) (hD_nonneg p hp) (hD_one p hp)
  let m₀ : ℝ := ∫ ω, X ω * p₀ ω ∂μ
  let t : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  have ht_pos (n : ℕ) : 0 < t n := by positivity
  have ht_sub_nonneg (n : ℕ) : 0 ≤ 1 - t n := by
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos n)
    dsimp [t]; linarith
  have hq_ex (n : ℕ) : ∃ q ∈ D, ((n : ℝ) + |m₀|) / t n ≤ |∫ ω, X ω * q ω ∂μ| :=
    hunbdd (((n : ℝ) + |m₀|) / t n)
  let q : ℕ → Ω → ℝ := fun n ↦ Classical.choose (hq_ex n)
  have hq_mem (n : ℕ) : q n ∈ D := (Classical.choose_spec (hq_ex n)).1
  have hq_ge (n : ℕ) : (n : ℝ) + |m₀| ≤ t n * |∫ ω, X ω * q n ω ∂μ| := by
    linarith [(div_le_iff₀ (ht_pos n)).mp (Classical.choose_spec (hq_ex n)).2]
  let pSeq : ℕ → Ω → ℝ := fun n ↦ (1 - t n) • p₀ + t n • q n
  have hpSeq_mem_D (n : ℕ) : pSeq n ∈ D :=
    hD_conv hp₀_mem (hq_mem n) (ht_sub_nonneg n) (ht_pos n).le (sub_add_cancel 1 (t n))
  let PSeq : ℕ → Measure Ω := fun n ↦ μ.withDensity (fun ω ↦ ENNReal.ofReal (pSeq n ω))
  have hPSeq_mem (n : ℕ) : PSeq n ∈ M := ⟨pSeq n, hpSeq_mem_D n, rfl⟩
  have hl1 : Tendsto (fun n ↦ ∫ ω, ‖pSeq n ω - p₀ ω‖ ∂μ) atTop (𝓝 0) := by
    have hle_two (n : ℕ) : ∫ ω, ‖pSeq n ω - p₀ ω‖ ∂μ ≤ 2 * t n := by
      have hae_le : (fun ω ↦ ‖pSeq n ω - p₀ ω‖) ≤ᵐ[μ] fun ω ↦ t n * (q n ω + p₀ ω) := by
        filter_upwards [hD_nonneg (q n) (hq_mem n), hD_nonneg p₀ hp₀_mem]
          with ω (hq0 : 0 ≤ q n ω) (hp0 : 0 ≤ p₀ ω)
        have hdiff_eq : pSeq n ω - p₀ ω = t n * (q n ω - p₀ ω) := by dsimp [pSeq]; ring
        rw [hdiff_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (ht_pos n)]
        exact mul_le_mul_of_nonneg_left
          ((abs_sub (q n ω) (p₀ ω)).trans (by rw [abs_of_nonneg hq0, abs_of_nonneg hp0]))
          (ht_pos n).le
      calc ∫ ω, ‖pSeq n ω - p₀ ω‖ ∂μ
          ≤ ∫ ω, t n * (q n ω + p₀ ω) ∂μ :=
            integral_mono_ae (((hD_int (pSeq n) (hpSeq_mem_D n)).sub (hD_int p₀ hp₀_mem)).norm)
              (((hD_int (q n) (hq_mem n)).add (hD_int p₀ hp₀_mem)).const_mul (t n)) hae_le
        _ = 2 * t n := by
            rw [integral_const_mul, integral_add (hD_int (q n) (hq_mem n)) (hD_int p₀ hp₀_mem),
              hD_one (q n) (hq_mem n), hD_one p₀ hp₀_mem]
            ring
    have ht_zero : Tendsto t atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hle_two
      (by simpa using ht_zero.const_mul 2)
  have hsize : Tendsto (fun n ↦ fiberSize g abs ((fiberPartition M g).partOf (PSeq n)))
      atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    rw [fiberSize_partOf_fiberPartition g abs (hPSeq_mem n)]
    dsimp [g, PSeq]
    rw [integral_obs_withDensity_eq (hD_int (pSeq n) (hpSeq_mem_D n)).aestronglyMeasurable
      (hD_nonneg (pSeq n) (hpSeq_mem_D n))]
    have hmean_eq : ∫ ω, X ω * pSeq n ω ∂μ = (1 - t n) * m₀ + t n * ∫ ω, X ω * q n ω ∂μ := by
      have hfun : (fun ω ↦ X ω * pSeq n ω) =
          fun ω ↦ (1 - t n) * (X ω * p₀ ω) + t n * (X ω * q n ω) := by
        ext ω; dsimp [pSeq]; ring
      rw [hfun, integral_add ((hD_mean p₀ hp₀_mem).const_mul _)
        ((hD_mean (q n) (hq_mem n)).const_mul _), integral_const_mul, integral_const_mul]
    rw [hmean_eq]
    have htri : t n * |∫ ω, X ω * q n ω ∂μ| ≤
        |(1 - t n) * m₀ + t n * ∫ ω, X ω * q n ω ∂μ| + |(1 - t n) * m₀| := by
      calc t n * |∫ ω, X ω * q n ω ∂μ|
          = |t n * ∫ ω, X ω * q n ω ∂μ| := by rw [abs_mul, abs_of_pos (ht_pos n)]
        _ = |((1 - t n) * m₀ + t n * ∫ ω, X ω * q n ω ∂μ) + (-((1 - t n) * m₀))| := by
            congr 1; ring
        _ ≤ |(1 - t n) * m₀ + t n * ∫ ω, X ω * q n ω ∂μ| + |(1 - t n) * m₀| := by
            simpa only [abs_neg] using
              abs_add_le ((1 - t n) * m₀ + t n * ∫ ω, X ω * q n ω ∂μ) (-((1 - t n) * m₀))
    have hm₀_le : |(1 - t n) * m₀| ≤ |m₀| := by
      rw [abs_mul, abs_of_nonneg (ht_sub_nonneg n)]
      exact (mul_le_mul_of_nonneg_right (by linarith [ht_pos n]) (abs_nonneg m₀)).trans_eq
        (one_mul _)
    linarith [hq_ge n]
  refine gleser_hwang_of_tendsto_l1 hProb hR hα hMeas hPSeq_mem (fun _ ↦ rfl)
    (fun n ↦ (hD_int (pSeq n) (hpSeq_mem_D n)).aestronglyMeasurable)
    (fun n ↦ hD_nonneg (pSeq n) (hpSeq_mem_D n))
    (hD_int p₀ hp₀_mem) (hD_nonneg p₀ hp₀_mem) hl1 (fun P hP ↦ ?_) hsize
  obtain ⟨p, hp, rfl⟩ := hP
  exact absolutelyContinuous_withDensity_of_support_subset
    (hD_int p hp).aestronglyMeasurable (hD_nonneg p hp) (hp₀_supp p hp)

/-- Real-line specialization of `PaperLib.Statistics.bahadur_savage_mean` on `(ℝ, volume)` for the
mean functional `fun P : Measure ℝ ↦ ∫ x, x ∂P`. -/
theorem bahadur_savage_mean_real {D : Set (ℝ → ℝ)}
    (hD_conv : Convex ℝ D) (hD_int : ∀ p ∈ D, Integrable p volume)
    (hD_nonneg : ∀ p ∈ D, 0 ≤ᵐ[volume] p) (hD_one : ∀ p ∈ D, ∫ x, p x = 1)
    (hD_mean : ∀ p ∈ D, Integrable (fun x : ℝ ↦ x * p x) volume)
    {p₀ : ℝ → ℝ} (hp₀_mem : p₀ ∈ D)
    (hp₀_supp : ∀ p ∈ D, Function.support p₀ ⊆ Function.support p)
    (hunbdd : ∀ B : ℝ, ∃ q ∈ D, B ≤ |∫ x : ℝ, x * q x|)
    {R : Set (Measure ℝ) → Set ℝ} {α : ℝ}
    (hR : IsConfidenceSet
      (fiberPartition {P | ∃ p ∈ D, P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x))}
        (fun P ↦ ∫ x, x ∂P)) R α)
    (hα : α < 1)
    (hMeas : Measurable (confidenceDiameter
      (fiberPartition {P | ∃ p ∈ D, P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x))}
        (fun P ↦ ∫ x, x ∂P))
      (fiberSize (fun P ↦ ∫ x, x ∂P) abs) R)) :
    HasInfiniteDiameterPosProb
      {P | ∃ p ∈ D, P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x))}
      (fiberPartition {P | ∃ p ∈ D, P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x))}
        (fun P ↦ ∫ x, x ∂P))
      (fiberSize (fun P ↦ ∫ x, x ∂P) abs) R :=
  bahadur_savage_mean (μ := volume) (X := fun x : ℝ ↦ x) hD_conv hD_int hD_nonneg hD_one
    hD_mean hp₀_mem hp₀_supp hunbdd hR hα hMeas

end BahadurSavage

/-! ### 8. Concrete Infinite-Dimensional Gaussian Location-Mixture Realization -/

section GaussianConvexWitness

/-- The convex hull in `ℝ → ℝ` of all unit-variance real Gaussian probability densities
`gaussianPDFReal m 1` (`m : ℝ`). -/
noncomputable def gaussianUnitConvexDensities : Set (ℝ → ℝ) :=
  convexHull ℝ (Set.range fun m : ℝ ↦ gaussianPDFReal m 1)

/-- Definitional unfolding of `PaperLib.Statistics.gaussianUnitConvexDensities`. -/
theorem gaussianUnitConvexDensities_def :
    gaussianUnitConvexDensities = convexHull ℝ (Set.range fun m : ℝ ↦ gaussianPDFReal m 1) := by
  rfl

/-- The family of probability measures on `(ℝ, volume)` whose densities belong to
`PaperLib.Statistics.gaussianUnitConvexDensities`. -/
noncomputable def gaussianUnitConvexMeasures : Set (Measure ℝ) :=
  {P : Measure ℝ | ∃ p ∈ gaussianUnitConvexDensities,
    P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x))}

/-- Definitional unfolding of `PaperLib.Statistics.gaussianUnitConvexMeasures`. -/
theorem gaussianUnitConvexMeasures_def :
    gaussianUnitConvexMeasures =
      {P : Measure ℝ | ∃ p ∈ gaussianUnitConvexDensities,
        P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x))} := by rfl

@[grind =]
theorem mem_gaussianUnitConvexMeasures_iff {P : Measure ℝ} :
    P ∈ gaussianUnitConvexMeasures ↔
      ∃ p ∈ gaussianUnitConvexDensities,
        P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) := Iff.rfl

/-- Every unit-variance Gaussian density `gaussianPDFReal m 1` belongs to
`gaussianUnitConvexDensities`. -/
theorem gaussianPDFReal_mem_gaussianUnitConvexDensities (m : ℝ) :
    gaussianPDFReal m 1 ∈ gaussianUnitConvexDensities :=
  subset_convexHull ℝ _ ⟨m, rfl⟩

/-- Every unit-variance Gaussian law `gaussianReal m 1` belongs to `gaussianUnitConvexMeasures`. -/
theorem gaussianReal_mem_gaussianUnitConvexMeasures (m : ℝ) :
    gaussianReal m 1 ∈ gaussianUnitConvexMeasures :=
  ⟨gaussianPDFReal m 1, gaussianPDFReal_mem_gaussianUnitConvexDensities m,
    gaussianReal_of_var_ne_zero m one_ne_zero⟩

/-- The family `m ↦ gaussianReal m 1` embeds `ℝ` injectively into `gaussianUnitConvexMeasures`. -/
theorem injective_gaussianReal_unit : Function.Injective (fun m : ℝ ↦ gaussianReal m 1) :=
  fun _ _ h ↦ (gaussianReal_ext_iff.mp h).1

private lemma integrable_mul_gaussianPDFReal_unit (m : ℝ) :
    Integrable (fun x : ℝ ↦ x * gaussianPDFReal m 1 x) volume ∧
      ∫ x : ℝ, x * gaussianPDFReal m 1 x = m := by
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal m 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  rw [gaussianReal_of_var_ne_zero m one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF m 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hint_id
  simp only [toReal_gaussianPDF] at hint_id
  refine ⟨hint_id, ?_⟩
  have hmean : ∫ x : ℝ, x ∂gaussianReal m 1 = m := integral_id_gaussianReal
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at hmean
  simpa only [smul_eq_mul, mul_comm] using hmean

/-- Every density `p ∈ gaussianUnitConvexDensities` is strictly positive everywhere on `ℝ`,
Lebesgue-integrable with integral `1`, and has an integrable first moment `x ↦ x * p x`. -/
theorem pos_and_integrable_of_mem_gaussianUnitConvexDensities {p : ℝ → ℝ}
    (hp : p ∈ gaussianUnitConvexDensities) :
    (∀ x : ℝ, 0 < p x) ∧ Integrable p volume ∧ (∫ x : ℝ, p x = 1) ∧
      Integrable (fun x : ℝ ↦ x * p x) volume := by
  let S : Set (ℝ → ℝ) :=
    {f | (∀ x : ℝ, 0 < f x) ∧ Integrable f volume ∧ (∫ x : ℝ, f x = 1) ∧
      Integrable (fun x : ℝ ↦ x * f x) volume}
  have hS_conv : Convex ℝ S := by
    rintro f ⟨hf_pos, hf_int, hf_one, hf_mean⟩ g ⟨hg_pos, hg_int, hg_one, hg_mean⟩ a b ha hb hab
    refine ⟨fun x ↦ ?_, (hf_int.const_mul a).add (hg_int.const_mul b), ?_, ?_⟩
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hg_pos x
      · dsimp; linarith [mul_pos ha_pos (hf_pos x), mul_nonneg hb (hg_pos x).le]
    · change ∫ x : ℝ, (a * f x + b * g x) = 1
      rw [integral_add (hf_int.const_mul a) (hg_int.const_mul b),
        integral_const_mul, integral_const_mul, hf_one, hg_one, mul_one, mul_one, hab]
    · have hlin : (fun x : ℝ ↦ x * (a • f + b • g) x) =
          fun x : ℝ ↦ a * (x * f x) + b * (x * g x) := by ext x; dsimp; ring
      exact hlin ▸ (hf_mean.const_mul a).add (hg_mean.const_mul b)
  refine convexHull_min ?_ hS_conv hp
  rintro _ ⟨m, rfl⟩
  exact ⟨fun x ↦ gaussianPDFReal_pos m 1 x one_ne_zero, integrable_gaussianPDFReal m 1,
    integral_gaussianPDFReal_eq_one m one_ne_zero, (integrable_mul_gaussianPDFReal_unit m).1⟩

/-- Every confidence set of error level `α < 1` with Borel measurable diameter for the mean on
`gaussianUnitConvexMeasures` has infinite diameter with positive probability across all
`P ∈ gaussianUnitConvexMeasures`. -/
theorem hasInfiniteDiameterPosProb_gaussianUnitConvexMeasures
    {R : Set (Measure ℝ) → Set ℝ} {α : ℝ}
    (hR : IsConfidenceSet
      (fiberPartition gaussianUnitConvexMeasures (fun P ↦ ∫ x, x ∂P)) R α)
    (hα : α < 1)
    (hMeas : Measurable (confidenceDiameter
      (fiberPartition gaussianUnitConvexMeasures (fun P ↦ ∫ x, x ∂P))
      (fiberSize (fun P ↦ ∫ x, x ∂P) abs) R)) :
    HasInfiniteDiameterPosProb gaussianUnitConvexMeasures
      (fiberPartition gaussianUnitConvexMeasures (fun P ↦ ∫ x, x ∂P))
      (fiberSize (fun P ↦ ∫ x, x ∂P) abs) R := by
  refine bahadur_savage_mean_real (convex_convexHull ℝ _)
    (fun _ hp ↦ (pos_and_integrable_of_mem_gaussianUnitConvexDensities hp).2.1)
    (fun _ hp ↦ ae_of_all _ fun x ↦
      ((pos_and_integrable_of_mem_gaussianUnitConvexDensities hp).1 x).le)
    (fun _ hp ↦ (pos_and_integrable_of_mem_gaussianUnitConvexDensities hp).2.2.1)
    (fun _ hp ↦ (pos_and_integrable_of_mem_gaussianUnitConvexDensities hp).2.2.2)
    (gaussianPDFReal_mem_gaussianUnitConvexDensities 0)
    (fun _ hp x _ ↦ ((pos_and_integrable_of_mem_gaussianUnitConvexDensities hp).1 x).ne')
    (fun B ↦ ⟨gaussianPDFReal B 1, gaussianPDFReal_mem_gaussianUnitConvexDensities B,
      (integrable_mul_gaussianPDFReal_unit B).2.symm ▸ le_abs_self B⟩)
    hR hα hMeas

/-- **Joint non-vacuity and sharpness benchmark on `(ℝ, volume)`**: constructs an explicit witness
sequence `pSeq n = (1 - t n) • gaussianPDFReal 0 1 + t n • gaussianPDFReal (4^(n+1)) 1` with
`t n = 2^(-(n+1))` inside `gaussianUnitConvexDensities` verifying
`PaperLib.Statistics.gleser_hwang`, `PaperLib.Statistics.gleser_hwang_of_support`, and
`PaperLib.Statistics.bahadur_savage_mean_real` plus level-`1` sharpness. -/
private theorem exists_nontrivial_gleser_hwang_witness :
    ∃ (PSeq : ℕ → Measure ℝ) (pSeq : ℕ → ℝ → ℝ) (pStar : ℝ → ℝ),
      Function.Injective (fun m : ℝ ↦ gaussianReal m 1) ∧
      (∀ m : ℝ, gaussianReal m 1 ∈ gaussianUnitConvexMeasures) ∧
      (∀ P ∈ gaussianUnitConvexMeasures, IsProbabilityMeasure P) ∧
      (∀ n, PSeq n ∈ gaussianUnitConvexMeasures) ∧
      (∀ n, PSeq n = volume.withDensity (fun x ↦ ENNReal.ofReal (pSeq n x))) ∧
      (∀ n, Integrable (pSeq n) volume ∧ 0 ≤ᵐ[volume] pSeq n ∧ ∫ x, pSeq n x = 1) ∧
      Integrable pStar volume ∧ (0 ≤ᵐ[volume] pStar) ∧ (∫ x, pStar x = 1) ∧
      (∀ x : ℝ, Tendsto (fun n ↦ pSeq n x) atTop (𝓝 (pStar x))) ∧
      (∀ P ∈ gaussianUnitConvexMeasures,
        volume.withDensity (fun x ↦ ENNReal.ofReal (pStar x)) ≪ P) ∧
      Tendsto (fun n ↦ fiberSize (fun P : Measure ℝ ↦ ∫ x, x ∂P) abs
        ((fiberPartition gaussianUnitConvexMeasures (fun P ↦ ∫ x, x ∂P)).partOf (PSeq n)))
        atTop atTop ∧
      (∀ (R : Set (Measure ℝ) → Set ℝ) (α : ℝ),
        IsConfidenceSet (fiberPartition gaussianUnitConvexMeasures (fun P ↦ ∫ x, x ∂P)) R α →
        α < 1 →
        Measurable (confidenceDiameter
          (fiberPartition gaussianUnitConvexMeasures (fun P ↦ ∫ x, x ∂P))
          (fiberSize (fun P ↦ ∫ x, x ∂P) abs) R) →
        HasInfiniteDiameterPosProb gaussianUnitConvexMeasures
          (fiberPartition gaussianUnitConvexMeasures (fun P ↦ ∫ x, x ∂P))
          (fiberSize (fun P ↦ ∫ x, x ∂P) abs) R) ∧
      HasConfidenceSize (fiberPartition gaussianUnitConvexMeasures (fun P ↦ ∫ x, x ∂P))
        (fun _ ↦ Set.univ) 1 ∧
      ¬ HasInfiniteDiameterPosProb gaussianUnitConvexMeasures
        (fiberPartition gaussianUnitConvexMeasures (fun P ↦ ∫ x, x ∂P))
        (fiberSize (fun P ↦ ∫ x, x ∂P) abs) (fun _ ↦ Set.univ) := by
  let t : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  let pStar : ℝ → ℝ := gaussianPDFReal 0 1
  let pSeq : ℕ → ℝ → ℝ :=
    fun n ↦ (1 - t n) • pStar + t n • gaussianPDFReal ((4 : ℝ) ^ (n + 1)) 1
  let PSeq : ℕ → Measure ℝ := fun n ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (pSeq n x))
  have ht_pos (n : ℕ) : 0 < t n := by positivity
  have ht_sub_nonneg (n : ℕ) : 0 ≤ 1 - t n := by
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos n)
    dsimp [t]; linarith
  have hpSeq_mem_D (n : ℕ) : pSeq n ∈ gaussianUnitConvexDensities :=
    (convex_convexHull ℝ _) (gaussianPDFReal_mem_gaussianUnitConvexDensities 0)
      (gaussianPDFReal_mem_gaussianUnitConvexDensities ((4 : ℝ) ^ (n + 1)))
      (ht_sub_nonneg n) (ht_pos n).le (sub_add_cancel 1 (t n))
  have hPSeq_mem (n : ℕ) : PSeq n ∈ gaussianUnitConvexMeasures := ⟨pSeq n, hpSeq_mem_D n, rfl⟩
  have hProb : ∀ P ∈ gaussianUnitConvexMeasures, IsProbabilityMeasure P := by
    rintro P ⟨p, hp, rfl⟩
    obtain ⟨hp_pos, hp_int, hp_one, -⟩ := pos_and_integrable_of_mem_gaussianUnitConvexDensities hp
    exact isProbabilityMeasure_withDensity_of_integral_eq_one hp_int
      (ae_of_all _ fun x ↦ (hp_pos x).le) hp_one
  have hpw (x : ℝ) : Tendsto (fun n ↦ pSeq n x) atTop (𝓝 (pStar x)) := by
    have ht_zero : Tendsto t atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    let c : ℝ := (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹
    have hrem : Tendsto (fun n ↦ t n * gaussianPDFReal ((4 : ℝ) ^ (n + 1)) 1 x) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ mul_nonneg (ht_pos n).le (gaussianPDFReal_nonneg _ 1 x))
        (fun n ↦ mul_le_mul_of_nonneg_left ?_ (ht_pos n).le)
        (by simpa using ht_zero.mul_const c)
      rw [gaussianPDFReal_def]
      have hexp : Real.exp (-(x - (4 : ℝ) ^ (n + 1)) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity))
      exact (mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ c)).trans_eq (mul_one c)
    have hmain : Tendsto (fun n ↦ (1 - t n) * pStar x) atTop (𝓝 (pStar x)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_zero).mul_const (pStar x)
    simpa [pSeq] using hmain.add hrem
  have hsize : Tendsto (fun n ↦ fiberSize (fun P : Measure ℝ ↦ ∫ x, x ∂P) abs
      ((fiberPartition gaussianUnitConvexMeasures (fun P ↦ ∫ x, x ∂P)).partOf (PSeq n)))
      atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    rw [fiberSize_partOf_fiberPartition (fun P : Measure ℝ ↦ ∫ x, x ∂P) abs (hPSeq_mem n)]
    obtain ⟨hp_pos, hp_int, -, -⟩ :=
      pos_and_integrable_of_mem_gaussianUnitConvexDensities (hpSeq_mem_D n)
    rw [integral_obs_withDensity_eq hp_int.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (hp_pos x).le)]
    have hmean_n : ∫ x : ℝ, x * pSeq n x = (2 : ℝ) ^ (n + 1) := by
      have hfun : (fun x : ℝ ↦ x * pSeq n x) =
          fun x : ℝ ↦ (1 - t n) * (x * pStar x) +
            t n * (x * gaussianPDFReal ((4 : ℝ) ^ (n + 1)) 1 x) := by
        ext x; dsimp [pSeq]; ring
      rw [hfun, integral_add
        ((integrable_mul_gaussianPDFReal_unit 0).1.const_mul _)
        ((integrable_mul_gaussianPDFReal_unit ((4 : ℝ) ^ (n + 1))).1.const_mul _),
        integral_const_mul, integral_const_mul,
        (integrable_mul_gaussianPDFReal_unit 0).2,
        (integrable_mul_gaussianPDFReal_unit ((4 : ℝ) ^ (n + 1))).2, mul_zero, zero_add]
      dsimp [t]
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, ← mul_assoc, ← mul_pow]
      norm_num
    rw [hmean_n, abs_of_pos (by positivity)]
    have hlt : n < (2 : ℕ) ^ (n + 1) :=
      (Nat.lt_succ_self n).trans (Nat.lt_pow_self (n := n + 1) (by norm_num : 1 < 2))
    exact_mod_cast hlt.le
  have hsharp := not_hasInfiniteDiameterPosProb_at_level_one
    ⟨gaussianReal 0 1, gaussianReal_mem_gaussianUnitConvexMeasures 0⟩ hProb
    (fiberPartition gaussianUnitConvexMeasures (fun P ↦ ∫ x, x ∂P))
    (fiberSize (fun P ↦ ∫ x, x ∂P) abs)
  refine ⟨PSeq, pSeq, pStar, injective_gaussianReal_unit,
    gaussianReal_mem_gaussianUnitConvexMeasures, hProb, hPSeq_mem, fun _ ↦ rfl,
    fun n ↦ ?_, integrable_gaussianPDFReal 0 1, ae_of_all _ (gaussianPDFReal_nonneg 0 1),
    integral_gaussianPDFReal_eq_one 0 one_ne_zero, hpw, fun P hP ↦ ?_, hsize,
    fun R α hR hα hD ↦ hasInfiniteDiameterPosProb_gaussianUnitConvexMeasures hR hα hD,
    hsharp.2.1, hsharp.2.2.2.2⟩
  · obtain ⟨hp_pos, hp_int, hp_one, -⟩ :=
      pos_and_integrable_of_mem_gaussianUnitConvexDensities (hpSeq_mem_D n)
    exact ⟨hp_int, ae_of_all _ fun x ↦ (hp_pos x).le, hp_one⟩
  · obtain ⟨p, hp, rfl⟩ := hP
    obtain ⟨hp_pos, hp_int, -, -⟩ := pos_and_integrable_of_mem_gaussianUnitConvexDensities hp
    exact absolutelyContinuous_withDensity_of_support_subset hp_int.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (hp_pos x).le) (fun x _ ↦ (hp_pos x).ne')

end GaussianConvexWitness

end PaperLib.Statistics
