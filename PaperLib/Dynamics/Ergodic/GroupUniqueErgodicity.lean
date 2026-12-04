module

public import PaperLib.Dynamics.Ergodic.LindenstraussMaximal
public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.Dynamics.Minimal
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Analysis.ErgodicDualityPrinciple.MeasureDuality
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Dynamics.Ergodic.Action.Map
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Group Unique Ergodicity, Pointwise Unique Ergodicity, and Følner Equidistribution

This module develops unique ergodicity, strict ergodicity, pointwise unique ergodicity, and
Følner equidistribution for measurable and continuous group actions on compact Hausdorff spaces:

1. **Group unique, strict, and pointwise unique ergodicity**:
   - `MeasureTheory.IsGroupUniquelyErgodic`: existence and uniqueness of a `G`-invariant Borel
     probability measure `uniqueInvariantMeasure`, with automatic ergodicity (`ergodicSMul`) for
     arbitrary `[SMul G X]` actions via set restriction, and topological conjugacy invariance.
   - `MeasureTheory.IsGroupStrictlyErgodic`: continuous minimal uniquely ergodic actions, closed
     invariant subset characterization, full-support and open-positivity forward properties, and
     equivalence under amenable Følner actions.
   - `MeasureTheory.IsGroupPointwiseUniquelyErgodic`: orbit-closure uniqueness
     (`uniqueOrbitMeasure`), automatic ergodicity on each orbit closure, topological conjugacy
     invariance, and equivalence with unique ergodicity of `orbitClosureSubMulAction G x`.
2. **Krylov–Bogolyubov & Følner equidistribution**:
   - `MeasureTheory.exists_regular_smulInvariantMeasure_isProbabilityMeasure_compl_closure_orbit`
     and `MeasureTheory.exists_regular_smulInvariantMeasure_isProbabilityMeasure`: existence of
     regular `G`-invariant Borel probability measures via Banach–Alaoglu weak-$*$ compactness in
     `WeakDual ℝ C(X, ℝ)` and Riesz–Markov–Kakutani (`TauCeti`) without second countability.
   - `MeasureTheory.IsGroupUniquelyErgodic.tendstoUniformly_folnerAverage_integral`,
     `MeasureTheory.IsGroupPointwiseUniquelyErgodic.tendsto_folnerAverage_integral`, and
     `MeasureTheory.tendsto_folnerAverage_indicator_of_measure_frontier_eq_zero`: uniform and
     pointwise Følner convergence on `C(X, ℝ)`, Portmanteau indicator convergence for null-frontier
     measurable sets, and factor descent along continuous equivariant surjections.

## Main declarations

- `MeasureTheory.IsGroupUniquelyErgodic`,
  `MeasureTheory.IsGroupUniquelyErgodic.uniqueInvariantMeasure`,
  `MeasureTheory.IsGroupUniquelyErgodic.ergodicSMul`,
  `MeasureTheory.IsGroupStrictlyErgodic`,
  `MeasureTheory.isGroupStrictlyErgodic_iff_forall_isClosed`,
  `MeasureTheory.IsGroupPointwiseUniquelyErgodic`, `MeasureTheory.orbitClosureSubMulAction`,
  `MeasureTheory.isGroupPointwiseUniquelyErgodic_iff_subtype`.
- `Homeomorph.isGroupUniquelyErgodic_iff_of_equivariant`,
  `Homeomorph.isGroupStrictlyErgodic_iff_of_equivariant`,
  `Homeomorph.isGroupPointwiseUniquelyErgodic_iff_of_equivariant`,
  `MeasureTheory.IsGroupUniquelyErgodic.of_surjective_equivariant`.
- `MeasureTheory.exists_regular_smulInvariantMeasure_isProbabilityMeasure`,
  `MeasureTheory.IsGroupUniquelyErgodic.tendstoUniformly_folnerAverage_integral`,
  `MeasureTheory.IsGroupPointwiseUniquelyErgodic.tendsto_folnerAverage_integral`,
  `MeasureTheory.tendsto_folnerAverage_indicator_of_measure_frontier_eq_zero`.
-/

@[expose] public section

universe u

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology symmDiff

namespace MeasureTheory

/-! ### 1. Group unique, strict, and pointwise unique ergodicity -/

section Definitions

/-- An action of `G` on a measurable space `X` is **uniquely ergodic** if there exists a unique
`G`-invariant probability measure on `X`. -/
def IsGroupUniquelyErgodic (G X : Type*) [SMul G X] [MeasurableSpace X] : Prop :=
  ∃! μ : Measure X, SMulInvariantMeasure G X μ ∧ IsProbabilityMeasure μ

/-- Definitional equality unfolding `MeasureTheory.IsGroupUniquelyErgodic`. -/
lemma isGroupUniquelyErgodic_def (G X : Type*) [SMul G X] [MeasurableSpace X] :
    IsGroupUniquelyErgodic G X =
      (∃! μ : Measure X, SMulInvariantMeasure G X μ ∧ IsProbabilityMeasure μ) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsGroupUniquelyErgodic`. -/
@[simp, grind =]
lemma isGroupUniquelyErgodic_iff (G X : Type*) [SMul G X] [MeasurableSpace X] :
    IsGroupUniquelyErgodic G X ↔
      ∃! μ : Measure X, SMulInvariantMeasure G X μ ∧ IsProbabilityMeasure μ :=
  Iff.rfl

/-- The unique `G`-invariant probability measure associated to a uniquely ergodic action. -/
noncomputable def IsGroupUniquelyErgodic.uniqueInvariantMeasure {G X : Type*} [SMul G X]
    [MeasurableSpace X] (h : IsGroupUniquelyErgodic G X) : Measure X :=
  h.choose

/-- The unique invariant probability measure of a uniquely ergodic action is `G`-invariant. -/
theorem IsGroupUniquelyErgodic.smulInvariantMeasure_uniqueInvariantMeasure {G X : Type*}
    [SMul G X] [MeasurableSpace X] (h : IsGroupUniquelyErgodic G X) :
    SMulInvariantMeasure G X h.uniqueInvariantMeasure :=
  h.choose_spec.1.1

/-- The unique invariant probability measure of a uniquely ergodic action is a probability
measure. -/
theorem IsGroupUniquelyErgodic.isProbabilityMeasure_uniqueInvariantMeasure {G X : Type*}
    [SMul G X] [MeasurableSpace X] (h : IsGroupUniquelyErgodic G X) :
    IsProbabilityMeasure h.uniqueInvariantMeasure :=
  h.choose_spec.1.2

/-- Every `G`-invariant probability measure coincides with `h.uniqueInvariantMeasure`. -/
theorem IsGroupUniquelyErgodic.eq_uniqueInvariantMeasure {G X : Type*} [SMul G X]
    [MeasurableSpace X] (h : IsGroupUniquelyErgodic G X) {μ : Measure X}
    (hinv : SMulInvariantMeasure G X μ) (hprob : IsProbabilityMeasure μ) :
    μ = h.uniqueInvariantMeasure :=
  h.choose_spec.2 μ ⟨hinv, hprob⟩

/-- Any two `G`-invariant probability measures for a uniquely ergodic action coincide. -/
theorem IsGroupUniquelyErgodic.measure_eq {G X : Type*} [SMul G X] [MeasurableSpace X]
    (h : IsGroupUniquelyErgodic G X) {μ ν : Measure X}
    (hμ : SMulInvariantMeasure G X μ) (hμp : IsProbabilityMeasure μ)
    (hν : SMulInvariantMeasure G X ν) (hνp : IsProbabilityMeasure ν) : μ = ν :=
  (h.eq_uniqueInvariantMeasure hμ hμp).trans (h.eq_uniqueInvariantMeasure hν hνp).symm

/-- If a `G`-action on `X` is uniquely ergodic, then `X` is nonempty. -/
theorem IsGroupUniquelyErgodic.nonempty {G X : Type*} [SMul G X] [MeasurableSpace X]
    (h : IsGroupUniquelyErgodic G X) : Nonempty X := by
  have := h.isProbabilityMeasure_uniqueInvariantMeasure
  exact nonempty_of_isProbabilityMeasure h.uniqueInvariantMeasure

private lemma smulInvariantMeasure_restrict_of_ae_eq {G X : Type*} [SMul G X]
    [MeasurableSpace X] {μ : Measure X} [SMulInvariantMeasure G X μ]
    {A : Set X} (hA : MeasurableSet A) (hA_inv : ∀ g : G, (g • ·) ⁻¹' A =ᵐ[μ] A) :
    SMulInvariantMeasure G X (μ.restrict A) where
  measure_preimage_smul g s hs := by
    rw [Measure.restrict_apply' hA, Measure.restrict_apply' hA]
    have hpre : ((g • ·) ⁻¹' s) ∩ A =ᵐ[μ] (g • ·) ⁻¹' (s ∩ A) := by
      have heq : (g • ·) ⁻¹' (s ∩ A) = ((g • ·) ⁻¹' s) ∩ ((g • ·) ⁻¹' A) := rfl
      rw [heq]
      exact Filter.EventuallyEqSet.inter .rfl (hA_inv g).symm
    rw [measure_congr hpre, SMulInvariantMeasure.measure_preimage_smul g (hs.inter hA)]

private lemma isProbabilityMeasure_inv_smul_restrict {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (hA0 : μ A ≠ 0) : IsProbabilityMeasure ((μ A)⁻¹ • μ.restrict A) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply' hA, Set.univ_inter]
  exact ENNReal.inv_mul_cancel hA0 (measure_ne_top μ A)

private lemma ergodicSMul_of_restrict_eq {G X : Type*} [SMul G X] [MeasurableSpace X]
    {μ : Measure X} [SMulInvariantMeasure G X μ]
    (huniq : ∀ {A : Set X}, MeasurableSet A → (∀ g : G, (g • ·) ⁻¹' A =ᵐ[μ] A) →
      μ A ≠ 0 → (μ A)⁻¹ • μ.restrict A = μ) :
    ErgodicSMul G X μ := by
  refine ⟨fun {A} hA hA_inv ↦ ?_⟩
  by_contra hnot
  rw [eventuallyEmptyOrUniv_iff, not_or] at hnot
  have hA0 : μ A ≠ 0 := fun h0 ↦ hnot.2 (ae_iff.mpr (by simpa using h0))
  have hAc0 : μ Aᶜ ≠ 0 := fun h0 ↦ hnot.1 (ae_iff.mpr h0)
  have h1 : ((μ A)⁻¹ • μ.restrict A) Aᶜ = μ Aᶜ :=
    congr_arg (fun ρ : Measure X ↦ ρ Aᶜ) (huniq hA hA_inv hA0)
  have h2 : ((μ A)⁻¹ • μ.restrict A) Aᶜ = 0 := by simp [Measure.restrict_apply' hA]
  exact hAc0 (h1.symm.trans h2)

/-- For any uniquely ergodic action `(G, X)`, the unique invariant probability measure is ergodic
(`ErgodicSMul G X h.uniqueInvariantMeasure`). -/
theorem IsGroupUniquelyErgodic.ergodicSMul {G X : Type*} [SMul G X] [MeasurableSpace X]
    (h : IsGroupUniquelyErgodic G X) : ErgodicSMul G X h.uniqueInvariantMeasure := by
  have : SMulInvariantMeasure G X h.uniqueInvariantMeasure :=
    h.smulInvariantMeasure_uniqueInvariantMeasure
  have : IsProbabilityMeasure h.uniqueInvariantMeasure :=
    h.isProbabilityMeasure_uniqueInvariantMeasure
  refine ergodicSMul_of_restrict_eq fun {A} hA hA_inv hA0 ↦ ?_
  have := smulInvariantMeasure_restrict_of_ae_eq hA hA_inv
  exact h.eq_uniqueInvariantMeasure (SMulInvariantMeasure.smul _)
    (isProbabilityMeasure_inv_smul_restrict hA hA0)

/-- Every `G`-invariant probability measure for a uniquely ergodic action is ergodic. -/
theorem IsGroupUniquelyErgodic.ergodicSMul_of_smulInvariantMeasure {G X : Type*} [SMul G X]
    [MeasurableSpace X] (h : IsGroupUniquelyErgodic G X) {μ : Measure X}
    (hinv : SMulInvariantMeasure G X μ) [hprob : IsProbabilityMeasure μ] :
    ErgodicSMul G X μ :=
  h.eq_uniqueInvariantMeasure hinv hprob ▸ h.ergodicSMul

/-- A continuous action of a topological monoid `G` on a topological measurable space `X` is
**strictly ergodic** if the action is continuous, minimal, and uniquely ergodic. -/
def IsGroupStrictlyErgodic (G X : Type*) [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    [MeasurableSpace X] [MulAction G X] : Prop :=
  ContinuousSMul G X ∧ MulAction.IsMinimal G X ∧ IsGroupUniquelyErgodic G X

/-- Definitional equality unfolding `MeasureTheory.IsGroupStrictlyErgodic`. -/
lemma isGroupStrictlyErgodic_def (G X : Type*) [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    [MeasurableSpace X] [MulAction G X] :
    IsGroupStrictlyErgodic G X =
      (ContinuousSMul G X ∧ MulAction.IsMinimal G X ∧ IsGroupUniquelyErgodic G X) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsGroupStrictlyErgodic`. -/
@[simp, grind =]
lemma isGroupStrictlyErgodic_iff (G X : Type*) [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    [MeasurableSpace X] [MulAction G X] :
    IsGroupStrictlyErgodic G X ↔
      ContinuousSMul G X ∧ MulAction.IsMinimal G X ∧ IsGroupUniquelyErgodic G X :=
  Iff.rfl

/-- Every strictly ergodic action is jointly continuous. -/
theorem IsGroupStrictlyErgodic.continuousSMul {G X : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [MeasurableSpace X] [MulAction G X]
    (h : IsGroupStrictlyErgodic G X) : ContinuousSMul G X :=
  h.1

/-- Every strictly ergodic action is topologically minimal. -/
theorem IsGroupStrictlyErgodic.isMinimal {G X : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [MeasurableSpace X] [MulAction G X]
    (h : IsGroupStrictlyErgodic G X) : MulAction.IsMinimal G X :=
  h.2.1

/-- Every strictly ergodic action is uniquely ergodic. -/
theorem IsGroupStrictlyErgodic.isGroupUniquelyErgodic {G X : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [MeasurableSpace X] [MulAction G X]
    (h : IsGroupStrictlyErgodic G X) : IsGroupUniquelyErgodic G X :=
  h.2.2

/-- Closed-invariant-subset characterization of `MeasureTheory.IsGroupStrictlyErgodic`: an action
is strictly ergodic if and only if it is continuous, every nonempty closed `G`-invariant subset
equals `Set.univ`, and it is uniquely ergodic. -/
theorem isGroupStrictlyErgodic_iff_forall_isClosed (G X : Type*) [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [MeasurableSpace X] [MulAction G X] :
    IsGroupStrictlyErgodic G X ↔
      ContinuousSMul G X ∧
        (∀ K : Set X, IsClosed K → K.Nonempty → (∀ g : G, g • K ⊆ K) → K = Set.univ) ∧
        IsGroupUniquelyErgodic G X := by
  rw [isGroupStrictlyErgodic_iff]
  refine ⟨fun ⟨hc, hm, hu⟩ ↦ ?_, fun ⟨hc, hk, hu⟩ ↦ ?_⟩
  · have : ContinuousSMul G X := hc
    have : MulAction.IsMinimal G X := hm
    exact ⟨hc, fun K hK hKne hKinv ↦
      (eq_empty_or_univ_of_smul_invariant_closed G hK hKinv).resolve_left hKne.ne_empty, hu⟩
  · have : ContinuousSMul G X := hc
    refine ⟨hc, ?_, hu⟩
    rw [isMinimal_iff_isClosed_smul_invariant]
    intro K hK hKinv
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact Or.inl rfl
    · exact Or.inr (hk K hK hKne hKinv)

/-- For a strictly ergodic action on a compact Borel space, the unique invariant probability
measure assigns strictly positive measure to every nonempty open set (`IsOpenPosMeasure`). -/
theorem IsGroupStrictlyErgodic.isOpenPosMeasure {G X : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    (h : IsGroupStrictlyErgodic G X) :
    h.isGroupUniquelyErgodic.uniqueInvariantMeasure.IsOpenPosMeasure := by
  have : ContinuousSMul G X := h.continuousSMul
  have : MulAction.IsMinimal G X := h.isMinimal
  let μ := h.isGroupUniquelyErgodic.uniqueInvariantMeasure
  have : SMulInvariantMeasure G X μ :=
    h.isGroupUniquelyErgodic.smulInvariantMeasure_uniqueInvariantMeasure
  have : IsProbabilityMeasure μ :=
    h.isGroupUniquelyErgodic.isProbabilityMeasure_uniqueInvariantMeasure
  refine ⟨fun U hUo hUne ↦ ?_⟩
  have hcov : (Set.univ : Set X) ⊆ ⋃ g : G, (g • ·) ⁻¹' U := by
    rw [IsOpen.iUnion_preimage_smul G hUo hUne]
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover (fun g : G ↦ (g • ·) ⁻¹' U)
    (fun g ↦ hUo.preimage (continuous_const_smul g)) hcov
  intro hU0
  have hsum : μ Set.univ ≤ ∑ g ∈ I, μ ((g • ·) ⁻¹' U) :=
    (measure_mono hI).trans (measure_biUnion_finset_le I _)
  have hzero : ∑ g ∈ I, μ ((g • ·) ⁻¹' U) = 0 := Finset.sum_eq_zero fun g _ ↦ by
    rw [SMulInvariantMeasure.measure_preimage_smul g hUo.measurableSet, hU0]
  simp [measure_univ, hzero] at hsum

/-- For a strictly ergodic action on a compact Borel space, the unique invariant probability
measure has full support `Set.univ`. -/
theorem IsGroupStrictlyErgodic.support_eq_univ {G X : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    (h : IsGroupStrictlyErgodic G X) :
    h.isGroupUniquelyErgodic.uniqueInvariantMeasure.support = Set.univ :=
  have := h.isOpenPosMeasure
  Measure.support_eq_univ

/-- An action of `Monoid G` on a topological measurable space `X` is **pointwise uniquely
ergodic** if for every `x : X` there exists a unique `G`-invariant probability measure on `X`
supported on the orbit closure `closure (MulAction.orbit G x)`. -/
def IsGroupPointwiseUniquelyErgodic (G X : Type*) [Monoid G] [TopologicalSpace X]
    [MeasurableSpace X] [MulAction G X] : Prop :=
  ∀ x : X, ∃! μ : Measure X,
    SMulInvariantMeasure G X μ ∧ IsProbabilityMeasure μ ∧ μ (closure (MulAction.orbit G x))ᶜ = 0

/-- Definitional equality unfolding `MeasureTheory.IsGroupPointwiseUniquelyErgodic`. -/
lemma isGroupPointwiseUniquelyErgodic_def (G X : Type*) [Monoid G] [TopologicalSpace X]
    [MeasurableSpace X] [MulAction G X] :
    IsGroupPointwiseUniquelyErgodic G X =
      (∀ x : X, ∃! μ : Measure X,
        SMulInvariantMeasure G X μ ∧ IsProbabilityMeasure μ ∧
          μ (closure (MulAction.orbit G x))ᶜ = 0) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsGroupPointwiseUniquelyErgodic`. -/
@[simp, grind =]
lemma isGroupPointwiseUniquelyErgodic_iff (G X : Type*) [Monoid G] [TopologicalSpace X]
    [MeasurableSpace X] [MulAction G X] :
    IsGroupPointwiseUniquelyErgodic G X ↔
      ∀ x : X, ∃! μ : Measure X,
        SMulInvariantMeasure G X μ ∧ IsProbabilityMeasure μ ∧
          μ (closure (MulAction.orbit G x))ᶜ = 0 :=
  Iff.rfl

/-- The unique `G`-invariant probability measure supported on the orbit closure of `x`. -/
noncomputable def IsGroupPointwiseUniquelyErgodic.uniqueOrbitMeasure {G X : Type*} [Monoid G]
    [TopologicalSpace X] [MeasurableSpace X] [MulAction G X]
    (h : IsGroupPointwiseUniquelyErgodic G X) (x : X) : Measure X :=
  (h x).choose

/-- `h.uniqueOrbitMeasure x` is `G`-invariant. -/
theorem IsGroupPointwiseUniquelyErgodic.smulInvariantMeasure_uniqueOrbitMeasure {G X : Type*}
    [Monoid G] [TopologicalSpace X] [MeasurableSpace X] [MulAction G X]
    (h : IsGroupPointwiseUniquelyErgodic G X) (x : X) :
    SMulInvariantMeasure G X (h.uniqueOrbitMeasure x) :=
  (h x).choose_spec.1.1

/-- `h.uniqueOrbitMeasure x` is a probability measure. -/
theorem IsGroupPointwiseUniquelyErgodic.isProbabilityMeasure_uniqueOrbitMeasure {G X : Type*}
    [Monoid G] [TopologicalSpace X] [MeasurableSpace X] [MulAction G X]
    (h : IsGroupPointwiseUniquelyErgodic G X) (x : X) :
    IsProbabilityMeasure (h.uniqueOrbitMeasure x) :=
  (h x).choose_spec.1.2.1

/-- `h.uniqueOrbitMeasure x` assigns zero measure to the complement of
`closure (MulAction.orbit G x)`. -/
theorem IsGroupPointwiseUniquelyErgodic.uniqueOrbitMeasure_compl_closure_orbit {G X : Type*}
    [Monoid G] [TopologicalSpace X] [MeasurableSpace X] [MulAction G X]
    (h : IsGroupPointwiseUniquelyErgodic G X) (x : X) :
    (h.uniqueOrbitMeasure x) (closure (MulAction.orbit G x))ᶜ = 0 :=
  (h x).choose_spec.1.2.2

/-- Any `G`-invariant probability measure supported on `closure (MulAction.orbit G x)` coincides
with `h.uniqueOrbitMeasure x`. -/
theorem IsGroupPointwiseUniquelyErgodic.eq_uniqueOrbitMeasure {G X : Type*} [Monoid G]
    [TopologicalSpace X] [MeasurableSpace X] [MulAction G X]
    (h : IsGroupPointwiseUniquelyErgodic G X) {x : X} {μ : Measure X}
    (hinv : SMulInvariantMeasure G X μ) (hprob : IsProbabilityMeasure μ)
    (hsupp : μ (closure (MulAction.orbit G x))ᶜ = 0) :
    μ = h.uniqueOrbitMeasure x :=
  (h x).choose_spec.2 μ ⟨hinv, hprob, hsupp⟩

/-- For a pointwise uniquely ergodic action, every `h.uniqueOrbitMeasure x` is ergodic. -/
theorem IsGroupPointwiseUniquelyErgodic.ergodicSMul_uniqueOrbitMeasure {G X : Type*} [Monoid G]
    [TopologicalSpace X] [MeasurableSpace X] [MulAction G X]
    (h : IsGroupPointwiseUniquelyErgodic G X) (x : X) :
    ErgodicSMul G X (h.uniqueOrbitMeasure x) := by
  let μ := h.uniqueOrbitMeasure x
  have : SMulInvariantMeasure G X μ := h.smulInvariantMeasure_uniqueOrbitMeasure x
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_uniqueOrbitMeasure x
  refine ergodicSMul_of_restrict_eq fun {A} hA hA_inv hA0 ↦ ?_
  have := smulInvariantMeasure_restrict_of_ae_eq hA hA_inv
  have hν_supp : ((μ A)⁻¹ • μ.restrict A) (closure (MulAction.orbit G x))ᶜ = 0 := by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply' hA]
    rw [measure_mono_null Set.inter_subset_left (h.uniqueOrbitMeasure_compl_closure_orbit x),
      mul_zero]
  exact h.eq_uniqueOrbitMeasure (SMulInvariantMeasure.smul _)
    (isProbabilityMeasure_inv_smul_restrict hA hA0) hν_supp

/-- The closed orbit `closure (MulAction.orbit G x)` packaged as a `SubMulAction G X` whenever
scalar multiplication is continuous in the space variable. -/
def orbitClosureSubMulAction (G : Type*) {X : Type*} [Monoid G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (x : X) : SubMulAction G X where
  carrier := closure (MulAction.orbit G x)
  smul_mem' g _ hy := smul_closure_orbit_subset g x (Set.smul_mem_smul_set hy)

private lemma map_subtype_val_compl_eq_zero {X : Type*} [MeasurableSpace X]
    {S : Set X} (hS : MeasurableSet S) (ν : Measure ↥S) : (ν.map Subtype.val) Sᶜ = 0 := by
  rw [Measure.map_apply measurable_subtype_coe hS.compl]
  have hpre : (Subtype.val : ↥S → X) ⁻¹' Sᶜ = ∅ := by ext y; exact ⟨fun hy ↦ hy y.2, False.elim⟩
  rw [hpre, measure_empty]

private lemma isProbabilityMeasure_comap_subtype {X : Type*} [MeasurableSpace X]
    (S : Set X) (hS : MeasurableSet S) {μ : Measure X} [IsProbabilityMeasure μ]
    (hsupp : μ Sᶜ = 0) :
    (μ.comap (Subtype.val : ↥S → X)).map Subtype.val = μ ∧
      IsProbabilityMeasure (μ.comap (Subtype.val : ↥S → X)) := by
  have hmap : (μ.comap (Subtype.val : ↥S → X)).map Subtype.val = μ := by
    rw [map_comap_subtype_coe hS, Measure.restrict_eq_self_of_ae_mem]
    exact ae_iff.mpr hsupp
  refine ⟨hmap, ⟨?_⟩⟩
  have h2 := congr_arg (fun ρ : Measure X ↦ ρ Set.univ) hmap
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ] at h2
  rw [h2, measure_univ]

/-- Characterization of `IsGroupPointwiseUniquelyErgodic` via unique ergodicity of each orbit
closure `orbitClosureSubMulAction G x`. -/
theorem isGroupPointwiseUniquelyErgodic_iff_subtype (G X : Type*) [Monoid G] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    IsGroupPointwiseUniquelyErgodic G X ↔
      ∀ x : X, IsGroupUniquelyErgodic G ↥(orbitClosureSubMulAction G x) := by
  refine forall_congr' fun x ↦ ?_
  have hS : MeasurableSet (orbitClosureSubMulAction G x : Set X) := isClosed_closure.measurableSet
  have hemb : MeasurableEmbedding (Subtype.val : ↥(orbitClosureSubMulAction G x) → X) :=
    MeasurableEmbedding.subtype_coe hS
  have heq : ∀ (g : G) (y : ↥(orbitClosureSubMulAction G x)),
      ((g • y : ↥(orbitClosureSubMulAction G x)) : X) = g • (y : X) := fun _ _ ↦ rfl
  constructor
  · rintro ⟨μ, ⟨hμ_inv, hμ_prob, hμ_supp⟩, hμ_uniq⟩
    have : IsProbabilityMeasure μ := hμ_prob
    let ν₀ : Measure ↥(orbitClosureSubMulAction G x) := μ.comap Subtype.val
    obtain ⟨hmap_ν₀, hν₀_prob⟩ := isProbabilityMeasure_comap_subtype _ hS hμ_supp
    have hν₀_inv : SMulInvariantMeasure G ↥(orbitClosureSubMulAction G x) ν₀ :=
      (hemb.smulInvariantMeasure_map_iff heq).mp (hmap_ν₀ ▸ hμ_inv)
    refine ⟨ν₀, ⟨hν₀_inv, hν₀_prob⟩, fun ν ⟨hν_inv, hν_prob⟩ ↦ ?_⟩
    have : IsProbabilityMeasure ν := hν_prob
    exact hemb.map_injective ((hμ_uniq (ν.map Subtype.val)
      ⟨(hemb.smulInvariantMeasure_map_iff heq).mpr hν_inv, inferInstance,
        map_subtype_val_compl_eq_zero hS ν⟩).trans hmap_ν₀.symm)
  · rintro ⟨ν, ⟨hν_inv, hν_prob⟩, hν_uniq⟩
    have : IsProbabilityMeasure ν := hν_prob
    refine ⟨ν.map Subtype.val, ⟨(hemb.smulInvariantMeasure_map_iff heq).mpr hν_inv, inferInstance,
      map_subtype_val_compl_eq_zero hS ν⟩, fun μ ⟨hμ_inv, hμ_prob, hμ_supp⟩ ↦ ?_⟩
    have : IsProbabilityMeasure μ := hμ_prob
    let ν' : Measure ↥(orbitClosureSubMulAction G x) := μ.comap Subtype.val
    obtain ⟨hmap_ν', hν'_prob⟩ := isProbabilityMeasure_comap_subtype _ hS hμ_supp
    have hν'_inv : SMulInvariantMeasure G ↥(orbitClosureSubMulAction G x) ν' :=
      (hemb.smulInvariantMeasure_map_iff heq).mp (hmap_ν' ▸ hμ_inv)
    exact hmap_ν'.symm.trans
      (congr_arg (Measure.map Subtype.val) (hν_uniq ν' ⟨hν'_inv, hν'_prob⟩))

end Definitions

end MeasureTheory

namespace Homeomorph

section Conjugacy

private lemma isGroupUniquelyErgodic_of_equivariant {G X Y : Type*} [SMul G X] [SMul G Y]
    [MeasurableSpace X] [MeasurableSpace Y] (e : X ≃ᵐ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = g • e x) (hX : MeasureTheory.IsGroupUniquelyErgodic G X) :
    MeasureTheory.IsGroupUniquelyErgodic G Y := by
  have : MeasureTheory.IsProbabilityMeasure hX.uniqueInvariantMeasure :=
    hX.isProbabilityMeasure_uniqueInvariantMeasure
  let ν₀ : Measure Y := hX.uniqueInvariantMeasure.map e
  have hν₀_inv : MeasureTheory.SMulInvariantMeasure G Y ν₀ :=
    (e.measurableEmbedding.smulInvariantMeasure_map_iff he).mpr
      hX.smulInvariantMeasure_uniqueInvariantMeasure
  refine ⟨ν₀, ⟨hν₀_inv, inferInstance⟩, fun ν ⟨hν_inv, hν_prob⟩ ↦ ?_⟩
  have : MeasureTheory.IsProbabilityMeasure ν := hν_prob
  have he_symm : ∀ (g : G) (y : Y), e.symm (g • y) = g • e.symm y := fun g y ↦
    e.injective (by rw [e.apply_symm_apply, he g (e.symm y), e.apply_symm_apply])
  have hpre_inv : MeasureTheory.SMulInvariantMeasure G X (ν.map e.symm) :=
    (e.symm.measurableEmbedding.smulInvariantMeasure_map_iff he_symm).mpr hν_inv
  have hpre_eq : ν.map e.symm = hX.uniqueInvariantMeasure :=
    hX.eq_uniqueInvariantMeasure hpre_inv inferInstance
  calc ν = (ν.map e.symm).map e := by rw [Measure.map_map e.measurable e.symm.measurable]; simp
    _ = ν₀ := by rw [hpre_eq]

/-- Equivariant homeomorphisms preserve `MeasureTheory.IsGroupUniquelyErgodic`. -/
theorem isGroupUniquelyErgodic_iff_of_equivariant {G X Y : Type*} [SMul G X] [SMul G Y]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    MeasureTheory.IsGroupUniquelyErgodic G X ↔ MeasureTheory.IsGroupUniquelyErgodic G Y := by
  have he_symm : ∀ (g : G) (y : Y), e.symm (g • y) = g • e.symm y := fun g y ↦
    e.injective (by rw [e.apply_symm_apply, he g (e.symm y), e.apply_symm_apply])
  exact ⟨isGroupUniquelyErgodic_of_equivariant e.toMeasurableEquiv he,
    isGroupUniquelyErgodic_of_equivariant e.symm.toMeasurableEquiv he_symm⟩

/-- Under an equivariant homeomorphism `e : X ≃ₜ Y`, the pushforward of `hX.uniqueInvariantMeasure`
equals the unique invariant probability measure on `Y`. -/
theorem map_uniqueInvariantMeasure_of_equivariant {G X Y : Type*} [SMul G X] [SMul G Y]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (hX : MeasureTheory.IsGroupUniquelyErgodic G X) :
    hX.uniqueInvariantMeasure.map e =
      ((e.isGroupUniquelyErgodic_iff_of_equivariant he).mp hX).uniqueInvariantMeasure := by
  let hY := (e.isGroupUniquelyErgodic_iff_of_equivariant he).mp hX
  have : MeasureTheory.IsProbabilityMeasure hX.uniqueInvariantMeasure :=
    hX.isProbabilityMeasure_uniqueInvariantMeasure
  have hinv : MeasureTheory.SMulInvariantMeasure G Y (hX.uniqueInvariantMeasure.map e) :=
    (e.toMeasurableEquiv.measurableEmbedding.smulInvariantMeasure_map_iff he).mpr
      hX.smulInvariantMeasure_uniqueInvariantMeasure
  exact hY.eq_uniqueInvariantMeasure hinv inferInstance

private lemma image_orbit_eq {G X Y : Type*} [Monoid G] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] (e : X ≃ₜ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = g • e x) (x : X) :
    e '' MulAction.orbit G x = MulAction.orbit G (e x) := by
  ext y
  simp only [Set.mem_image, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, (he g x).symm⟩
  · rintro ⟨g, rfl⟩; exact ⟨g • x, ⟨g, rfl⟩, he g x⟩

private lemma continuousSMul_of_equivariant {G X Y : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
    (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
    [hX : ContinuousSMul G X] : ContinuousSMul G Y := ⟨by
  have hfun : (fun p : G × Y ↦ p.1 • p.2) = fun p ↦ e (p.1 • e.symm p.2) := by
    ext ⟨g, y⟩; simp [he, e.apply_symm_apply]
  rw [hfun]
  exact e.continuous.comp (hX.continuous_smul.comp (continuous_fst.prodMk
    (e.symm.continuous.comp continuous_snd)))⟩

private lemma isMinimal_of_equivariant {G X Y : Type*} [Monoid G] [TopologicalSpace X]
    [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
    (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
    [hX : MulAction.IsMinimal G X] : MulAction.IsMinimal G Y := ⟨fun y ↦ by
  have hd := hX.dense_orbit (e.symm y)
  have him : e '' MulAction.orbit G (e.symm y) = MulAction.orbit G y := by
    simpa [e.apply_symm_apply] using image_orbit_eq e he (e.symm y)
  rw [dense_iff_closure_eq, ← him, ← e.image_closure, hd.closure_eq, Set.image_univ,
    e.surjective.range_eq]⟩

/-- Equivariant homeomorphisms preserve `MeasureTheory.IsGroupStrictlyErgodic`. -/
theorem isGroupStrictlyErgodic_iff_of_equivariant {G X Y : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y]
    (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    MeasureTheory.IsGroupStrictlyErgodic G X ↔ MeasureTheory.IsGroupStrictlyErgodic G Y := by
  have he_symm : ∀ (g : G) (y : Y), e.symm (g • y) = g • e.symm y := fun g y ↦
    e.injective (by rw [e.apply_symm_apply, he g (e.symm y), e.apply_symm_apply])
  have hcont : ContinuousSMul G X ↔ ContinuousSMul G Y :=
    ⟨fun _ ↦ continuousSMul_of_equivariant e he,
      fun _ ↦ continuousSMul_of_equivariant e.symm he_symm⟩
  have hmin : MulAction.IsMinimal G X ↔ MulAction.IsMinimal G Y :=
    ⟨fun _ ↦ isMinimal_of_equivariant e he, fun _ ↦ isMinimal_of_equivariant e.symm he_symm⟩
  rw [MeasureTheory.isGroupStrictlyErgodic_iff, MeasureTheory.isGroupStrictlyErgodic_iff, hcont,
    hmin, e.isGroupUniquelyErgodic_iff_of_equivariant he]

private lemma isGroupPointwiseUniquelyErgodic_of_equivariant {G X Y : Type*} [Monoid G]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y]
    (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (hX : MeasureTheory.IsGroupPointwiseUniquelyErgodic G X) :
    MeasureTheory.IsGroupPointwiseUniquelyErgodic G Y := by
  intro y
  obtain ⟨μ, ⟨hμ_inv, hμ_prob, hμ_supp⟩, hμ_uniq⟩ := hX (e.symm y)
  have : MeasureTheory.IsProbabilityMeasure μ := hμ_prob
  let ν₀ : Measure Y := μ.map e
  have he_symm : ∀ (g : G) (z : Y), e.symm (g • z) = g • e.symm z := fun g z ↦
    e.injective (by rw [e.apply_symm_apply, he g (e.symm z), e.apply_symm_apply])
  have hcl : e '' closure (MulAction.orbit G (e.symm y)) = closure (MulAction.orbit G y) := by
    rw [e.image_closure]; congr 1
    simpa [e.apply_symm_apply] using image_orbit_eq e he (e.symm y)
  have hpre_cl : e ⁻¹' (closure (MulAction.orbit G y))ᶜ =
      (closure (MulAction.orbit G (e.symm y)))ᶜ := by
    rw [← hcl, Set.preimage_compl, e.preimage_image]
  have hν₀_inv : MeasureTheory.SMulInvariantMeasure G Y ν₀ :=
    (e.toMeasurableEquiv.measurableEmbedding.smulInvariantMeasure_map_iff he).mpr hμ_inv
  have hν₀_supp : ν₀ (closure (MulAction.orbit G y))ᶜ = 0 := by
    rw [Measure.map_apply e.continuous.measurable isClosed_closure.isOpen_compl.measurableSet,
      hpre_cl, hμ_supp]
  refine ⟨ν₀, ⟨hν₀_inv, inferInstance, hν₀_supp⟩, fun ν ⟨hν_inv, hν_prob, hν_supp⟩ ↦ ?_⟩
  have : MeasureTheory.IsProbabilityMeasure ν := hν_prob
  have hpre_inv : MeasureTheory.SMulInvariantMeasure G X (ν.map e.symm) :=
    (e.symm.toMeasurableEquiv.measurableEmbedding.smulInvariantMeasure_map_iff he_symm).mpr hν_inv
  have hpre_supp : (ν.map e.symm) (closure (MulAction.orbit G (e.symm y)))ᶜ = 0 := by
    rw [Measure.map_apply e.symm.continuous.measurable isClosed_closure.isOpen_compl.measurableSet,
      Set.preimage_compl, ← e.image_eq_preimage_symm, hcl, hν_supp]
  have heq : ν.map e.symm = μ := hμ_uniq (ν.map e.symm) ⟨hpre_inv, inferInstance, hpre_supp⟩
  calc ν = (ν.map e.symm).map e := by
        rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]; simp
    _ = ν₀ := by rw [heq]

/-- Equivariant homeomorphisms preserve `MeasureTheory.IsGroupPointwiseUniquelyErgodic`. -/
theorem isGroupPointwiseUniquelyErgodic_iff_of_equivariant {G X Y : Type*} [Monoid G]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y]
    (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    MeasureTheory.IsGroupPointwiseUniquelyErgodic G X ↔
      MeasureTheory.IsGroupPointwiseUniquelyErgodic G Y := by
  have he_symm : ∀ (g : G) (y : Y), e.symm (g • y) = g • e.symm y := fun g y ↦
    e.injective (by rw [e.apply_symm_apply, he g (e.symm y), e.apply_symm_apply])
  exact ⟨isGroupPointwiseUniquelyErgodic_of_equivariant e he,
    isGroupPointwiseUniquelyErgodic_of_equivariant e.symm he_symm⟩

end Conjugacy

end Homeomorph

namespace MeasureTheory

/-! ### 2. Krylov–Bogolyubov and Følner-average convergence -/

section FolnerWeakDualHelpers

private lemma integrableOn_continuous_smul {G X : Type*} [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [T2Space G] {m : Measure G} [IsFiniteMeasureOnCompacts m]
    [TopologicalSpace X] [SMul G X] [ContinuousSMul G X] {F₀ : Set G} (hF₀ : IsCompact F₀)
    (f : C(X, ℝ)) (x : X) : IntegrableOn (fun g ↦ f (g • x)) F₀ m :=
  (f.continuous.comp (continuous_id.smul continuous_const)).continuousOn.integrableOn_compact hF₀

private lemma eq_of_tendsto_of_mapClusterPt {α : Type*} [TopologicalSpace α] [T2Space α]
    {f : ℕ → α} {a b : α} (ht : Tendsto f atTop (𝓝 a)) (hc : MapClusterPt b atTop f) :
    a = b := by
  by_contra hne
  have hc' : ClusterPt b (Filter.map f atTop) := hc
  have hcl : ClusterPt b (𝓝 a) := hc'.mono ht
  have hdisj : Disjoint (𝓝 b) (𝓝 a) := disjoint_nhds_nhds.mpr (Ne.symm hne)
  exact hcl.neBot.ne (disjoint_iff.mp hdisj)

section FolnerWeakDualBounded

variable {G X : Type*} [Group G] [TopologicalSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] {m : Measure G} [IsFiniteMeasureOnCompacts m] {F : ℕ → Set G}
  [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]

private lemma abs_folnerAverage_continuous_le {F₀ : Set G} (hF₀ : IsCompact F₀)
    (hF₀_pos : 0 < m F₀) (f : C(X, ℝ)) (x : X) :
    |folnerAverage m F₀ f x| ≤ ‖f‖ := by
  let fAbs : C(X, ℝ) := ⟨fun y ↦ |f y|, f.continuous.abs⟩
  have h1 := abs_folnerAverage_le m F₀ f x
  have h2 := folnerAverage_mono hF₀.isClosed.measurableSet (integrableOn_continuous_smul hF₀ fAbs x)
    (integrableOn_const (μ := m) (C := ‖f‖) hF₀.measure_lt_top.ne) fun y ↦ by
      simpa [fAbs, Real.norm_eq_abs] using f.norm_coe_le_norm y
  have h3 := folnerAverage_const hF₀_pos hF₀.measure_lt_top.ne ‖f‖ x
  simpa [fAbs] using h1.trans (h2.trans h3.le)

private noncomputable def folnerWeakDual (hF : IsCompactLeftFolnerSeq m F) (n : ℕ) (x : X) :
    WeakDual ℝ C(X, ℝ) :=
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun := fun f : C(X, ℝ) ↦ folnerAverage m (F n) f x
      map_add' := fun f₁ f₂ ↦ folnerAverage_add
        (integrableOn_continuous_smul (hF.isCompact n) f₁ x)
        (integrableOn_continuous_smul (hF.isCompact n) f₂ x)
      map_smul' := fun c f ↦ by
        simpa [smul_eq_mul] using folnerAverage_smul m (F n) c f x }
    1 (fun f ↦ by
      simpa [Real.norm_eq_abs, one_mul] using
        abs_folnerAverage_continuous_le (hF.isCompact n) (hF.measure_pos n) f x)

private lemma mapClusterPt_eval_folnerWeakDual {hF : IsCompactLeftFolnerSeq m F} {xseq : ℕ → X}
    {ψ : WeakDual ℝ C(X, ℝ)} (hψ_cl : MapClusterPt ψ atTop (fun n ↦ folnerWeakDual hF n (xseq n)))
    (f : C(X, ℝ)) :
    MapClusterPt (ψ f) atTop (fun n ↦ folnerWeakDual hF n (xseq n) f) := by
  have hmap : (fun n ↦ folnerWeakDual hF n (xseq n) f) =
      (fun φ : WeakDual ℝ C(X, ℝ) ↦ φ f) ∘ fun n ↦ folnerWeakDual hF n (xseq n) := rfl
  rw [MapClusterPt, hmap, ← Filter.map_map]
  exact hψ_cl.map (WeakDual.eval_continuous f).continuousAt tendsto_map

end FolnerWeakDualBounded

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {m : Measure G} [IsFiniteMeasureOnCompacts m]
  [m.IsMulLeftInvariant] {F : ℕ → Set G}
  [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]

private lemma abs_folnerAverage_continuous_sub_smul_le {F₀ : Set G} (hF₀ : IsCompact F₀)
    (h : G) (f : C(X, ℝ)) (x : X) :
    |folnerAverage m F₀ f x - folnerAverage m F₀ (fun y ↦ f (h • y)) x| ≤
      ‖f‖ * ((m (symmDiff (h • F₀) F₀)).toReal / (m F₀).toReal) := by
  have hFm : MeasurableSet F₀ := hF₀.isClosed.measurableSet
  have hhFm : MeasurableSet (h • F₀) := hFm.const_smul h
  have hF_top : m F₀ < ⊤ := hF₀.measure_lt_top
  have hhF_top : m (h • F₀) < ⊤ := by
    have heq : h • F₀ = (h⁻¹ * ·) ⁻¹' F₀ := by
      ext u; simp [Set.mem_smul_set_iff_inv_smul_mem]
    rwa [heq, measure_preimage_mul]
  let φ : G → ℝ := fun g ↦ f (g • x)
  have hφ_int_F : IntegrableOn φ F₀ m := integrableOn_continuous_smul hF₀ f x
  have hφ_int_hF : IntegrableOn φ (h • F₀) m :=
    integrableOn_continuous_smul (hF₀.image (continuous_const_mul h)) f x
  have hsub : folnerAverage m F₀ f x - folnerAverage m F₀ (fun y ↦ f (h • y)) x =
      (m F₀).toReal⁻¹ * ((∫ g in F₀, f (g • x) ∂m) - ∫ g in F₀, f (h • (g • x)) ∂m) := by
    rw [folnerAverage_def, folnerAverage_def, ← mul_sub]
  have hind_eq : (fun g ↦ (h • F₀).indicator φ (h * g)) =
      F₀.indicator (fun g ↦ f ((h * g) • x)) := by
    ext g; by_cases hg : g ∈ F₀
    · have hgh : h * g ∈ h • F₀ := Set.smul_mem_smul_set hg
      simp [hg, hgh, φ]
    · have hgh : h * g ∉ h • F₀ := fun hm ↦ hg <| by
        obtain ⟨a, ha, hae⟩ := Set.mem_smul_set.mp hm
        exact (mul_left_cancel hae) ▸ ha
      simp [hg, hgh]
  have hint_shift : ∫ g in F₀, f ((h * g) • x) ∂m = ∫ u in h • F₀, φ u ∂m := by
    rw [← integral_indicator hFm, ← integral_indicator hhFm, ← hind_eq]
    exact (measurePreserving_mul_left m h).integral_comp
      (MeasurableEquiv.mulLeft h).measurableEmbedding ((h • F₀).indicator φ)
  have hdiff_eq : (∫ g in F₀, f (g • x) ∂m) - (∫ g in F₀, f (h • (g • x)) ∂m) =
      (∫ u in F₀ \ (h • F₀), φ u ∂m) - ∫ u in (h • F₀) \ F₀, φ u ∂m := by
    simp_rw [show ∀ g : G, f (h • (g • x)) = f ((h * g) • x) from fun g ↦ by rw [mul_smul]]
    rw [hint_shift, ← integral_indicator hFm, ← integral_indicator hhFm,
      ← integral_indicator (hFm.diff hhFm), ← integral_indicator (hhFm.diff hFm)]
    have h_ind_eq : (fun u ↦ F₀.indicator φ u - (h • F₀).indicator φ u) =
        fun u ↦ (F₀ \ (h • F₀)).indicator φ u - ((h • F₀) \ F₀).indicator φ u := by
      ext u; by_cases h1 : u ∈ F₀ <;> by_cases h2 : u ∈ h • F₀ <;> simp [h1, h2]
    rw [← integral_sub ((integrable_indicator_iff hFm).mpr hφ_int_F)
          ((integrable_indicator_iff hhFm).mpr hφ_int_hF),
      ← integral_sub ((integrable_indicator_iff (hFm.diff hhFm)).mpr
            (hφ_int_F.mono_set sdiff_subset))
          ((integrable_indicator_iff (hhFm.diff hFm)).mpr (hφ_int_hF.mono_set sdiff_subset)),
      h_ind_eq]
  have h1 : |∫ u in F₀ \ (h • F₀), φ u ∂m| ≤ ‖f‖ * (m (F₀ \ (h • F₀))).toReal := by
    simpa only [Real.norm_eq_abs, Measure.real] using
      norm_setIntegral_le_of_norm_le_const (μ := m) (s := F₀ \ (h • F₀)) (f := φ)
        (C := ‖f‖) (lt_of_le_of_lt (measure_mono sdiff_subset) hF_top)
        (fun u _ ↦ f.norm_coe_le_norm (u • x))
  have h2 : |∫ u in (h • F₀) \ F₀, φ u ∂m| ≤ ‖f‖ * (m ((h • F₀) \ F₀)).toReal := by
    simpa only [Real.norm_eq_abs, Measure.real] using
      norm_setIntegral_le_of_norm_le_const (μ := m) (s := (h • F₀) \ F₀) (f := φ)
        (C := ‖f‖) (lt_of_le_of_lt (measure_mono sdiff_subset) hhF_top)
        (fun u _ ↦ f.norm_coe_le_norm (u • x))
  have hsum : (m (F₀ \ (h • F₀))).toReal + (m ((h • F₀) \ F₀)).toReal =
      (m (symmDiff (h • F₀) F₀)).toReal := by
    have hd : Disjoint (F₀ \ (h • F₀)) ((h • F₀) \ F₀) :=
      disjoint_sdiff_self_left.mono_right sdiff_subset
    rw [show symmDiff (h • F₀) F₀ = (F₀ \ (h • F₀)) ∪ ((h • F₀) \ F₀) from by
        rw [symmDiff_def, union_comm], measure_union hd (hhFm.diff hFm), ENNReal.toReal_add
      (ne_top_of_le_ne_top hF_top.ne (measure_mono sdiff_subset))
      (ne_top_of_le_ne_top hhF_top.ne (measure_mono sdiff_subset))]
  rw [hsub, abs_mul, abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg), hdiff_eq]
  calc (m F₀).toReal⁻¹ * |(∫ u in F₀ \ (h • F₀), φ u ∂m) - ∫ u in (h • F₀) \ F₀, φ u ∂m|
      ≤ (m F₀).toReal⁻¹ * (‖f‖ * (m (symmDiff (h • F₀) F₀)).toReal) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
        calc |(∫ u in F₀ \ (h • F₀), φ u ∂m) - ∫ u in (h • F₀) \ F₀, φ u ∂m|
            ≤ |∫ u in F₀ \ (h • F₀), φ u ∂m| + |∫ u in (h • F₀) \ F₀, φ u ∂m| := abs_sub _ _
          _ ≤ ‖f‖ * (m (F₀ \ (h • F₀))).toReal + ‖f‖ * (m ((h • F₀) \ F₀)).toReal :=
            add_le_add h1 h2
          _ = ‖f‖ * (m (symmDiff (h • F₀) F₀)).toReal := by rw [← mul_add, hsum]
    _ = ‖f‖ * ((m (symmDiff (h • F₀) F₀)).toReal / (m F₀).toReal) := by ring

end FolnerWeakDualHelpers

section KrylovBogolyubovFolner

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {m : Measure G} [IsFiniteMeasureOnCompacts m]
  [m.IsMulLeftInvariant] {F : ℕ → Set G}
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]

private lemma exists_clusterPt_regular_smulInvariantMeasure_of_seq
    (hF : IsCompactLeftFolnerSeq m F) (xseq : ℕ → X) :
    ∃ ψ : WeakDual ℝ C(X, ℝ),
      MapClusterPt ψ atTop (fun n ↦ folnerWeakDual hF n (xseq n)) ∧
      ∃ μ : Measure X, SMulInvariantMeasure G X μ ∧ μ.Regular ∧ IsProbabilityMeasure μ ∧
        (∀ f : C(X, ℝ), ∫ y, f y ∂μ = ψ f) := by
  let ψseq : ℕ → WeakDual ℝ C(X, ℝ) := fun n ↦ folnerWeakDual hF n (xseq n)
  let B : Set (WeakDual ℝ C(X, ℝ)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(X, ℝ)) 1
  have hmem : ∀ n, ψseq n ∈ B := fun n ↦ by
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    simpa [Real.norm_eq_abs, one_mul, ψseq, folnerWeakDual] using
      abs_folnerAverage_continuous_le (hF.isCompact n) (hF.measure_pos n) f (xseq n)
  have hB_cpt : IsCompact B := WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(X, ℝ)) 1
  have hf_le : Filter.map ψseq atTop ≤ 𝓟 B := tendsto_principal.mpr (Eventually.of_forall hmem)
  obtain ⟨ψ, -, hψ_cl⟩ := hB_cpt.exists_clusterPt hf_le
  have hψ1 : ψ 1 = 1 := by
    have ht1 : Tendsto (fun n ↦ ψseq n 1) atTop (𝓝 (1 : ℝ)) := by
      have hconst : (fun n ↦ ψseq n 1) = fun _ ↦ (1 : ℝ) := funext fun n ↦
        folnerAverage_const (hF.measure_pos n) (hF.measure_ne_top n) 1 (xseq n)
      rw [hconst]; exact tendsto_const_nhds
    exact (eq_of_tendsto_of_mapClusterPt ht1 (mapClusterPt_eval_folnerWeakDual hψ_cl 1)).symm
  have hψ_pos : ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ ψ f := fun f hf ↦ by
    have hnn : ∀ n, ψseq n f ∈ Set.Ici (0 : ℝ) := fun n ↦
      folnerAverage_nonneg (fun y ↦ hf y) (xseq n)
    have hle : Filter.map (fun n ↦ ψseq n f) atTop ≤ 𝓟 (Set.Ici (0 : ℝ)) :=
      tendsto_principal.mpr (Eventually.of_forall hnn)
    have hcl : ClusterPt (ψ f) (𝓟 (Set.Ici (0 : ℝ))) := by
      exact ClusterPt.mono (mapClusterPt_eval_folnerWeakDual hψ_cl f) hle
    exact isClosed_Ici.closure_subset hcl.mem_closure
  have hψ_inv : ∀ (g : G) (f : C(X, ℝ)),
      ψ ⟨fun y ↦ f (g • y), f.continuous.comp (continuous_const_smul g)⟩ = ψ f := fun g f ↦ by
    let fg : C(X, ℝ) := ⟨fun y ↦ f (g • y), f.continuous.comp (continuous_const_smul g)⟩
    have hdiff0 : Tendsto (fun n ↦ ψseq n f - ψseq n fg) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa using (tendsto_const_nhds (x := ‖f‖)).mul (hF.tendsto_smul_symmDiff_div g))
      change |folnerAverage m (F n) f (xseq n) -
        folnerAverage m (F n) (fun y ↦ f (g • y)) (xseq n)| ≤ _
      exact abs_folnerAverage_continuous_sub_smul_le (hF.isCompact n) g f (xseq n)
    have hcont : Continuous (fun φ : WeakDual ℝ C(X, ℝ) ↦ φ f - φ fg) :=
      (WeakDual.eval_continuous f).sub (WeakDual.eval_continuous fg)
    have hcl0 : MapClusterPt (ψ f - ψ fg) atTop (fun n ↦ ψseq n f - ψseq n fg) := by
      have hmap : (fun n ↦ ψseq n f - ψseq n fg) =
          (fun φ : WeakDual ℝ C(X, ℝ) ↦ φ f - φ fg) ∘ ψseq := rfl
      rw [MapClusterPt, hmap, ← Filter.map_map]
      exact hψ_cl.map hcont.continuousAt tendsto_map
    exact (sub_eq_zero.mp (eq_of_tendsto_of_mapClusterPt hdiff0 hcl0).symm).symm
  obtain ⟨μ, hprob, hreg, hμ_int⟩ := LinearMap.exists_isProbabilityMeasure_integral_eq_div
    (WeakDual.toStrongDual ψ).toLinearMap (by simp [hψ1]) hψ_pos
  have hμ_eq : ∀ f : C(X, ℝ), ∫ y, f y ∂μ = ψ f := fun f ↦ by simpa [hψ1] using hμ_int f
  have hμ_inv : SMulInvariantMeasure G X μ := ⟨fun g s hs ↦ by
    have heq_map : μ.map (g • ·) = μ := by
      have : (μ.map (g • ·)).Regular := Measure.Regular.map (Homeomorph.smul g)
      refine eq_of_regular_forall_integral_continuousMap_eq fun f ↦ ?_
      rw [integral_map (continuous_const_smul g).measurable.aemeasurable
        f.continuous.aestronglyMeasurable]
      let fg : C(X, ℝ) := ⟨fun y ↦ f (g • y), f.continuous.comp (continuous_const_smul g)⟩
      calc ∫ y, f (g • y) ∂μ = ψ fg := hμ_eq fg
        _ = ψ f := hψ_inv g f
        _ = ∫ y, f y ∂μ := (hμ_eq f).symm
    exact (⟨(continuous_const_smul g).measurable, heq_map⟩ :
      MeasurePreserving (g • ·) μ μ).measure_preimage hs.nullMeasurableSet⟩
  exact ⟨ψ, hψ_cl, μ, hμ_inv, hreg, hprob, hμ_eq⟩

omit [IsTopologicalGroup G] [m.IsMulLeftInvariant] in
private lemma compl_closure_orbit_eq_zero_of_clusterPt
    (hF : IsCompactLeftFolnerSeq m F) {x₀ : X} {ψ : WeakDual ℝ C(X, ℝ)}
    (hψ_cl : MapClusterPt ψ atTop (fun n ↦ folnerWeakDual hF n x₀))
    {μ : Measure X} [μ.Regular] [IsProbabilityMeasure μ]
    (hμ_eq : ∀ f : C(X, ℝ), ∫ y, f y ∂μ = ψ f) :
    μ (closure (MulAction.orbit G x₀))ᶜ = 0 := by
  rw [isClosed_closure.isOpen_compl.measure_eq_iSup_isCompact, ENNReal.iSup_eq_zero]
  intro C; rw [ENNReal.iSup_eq_zero]; intro hCK; rw [ENNReal.iSup_eq_zero]; intro hC
  obtain ⟨f, hfK, hfC, hf01⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_closure (s := MulAction.orbit G x₀)) hC.isClosed
    (Set.disjoint_left.mpr fun y hyK hyC ↦ hCK hyC hyK)
  have hfn : (fun n ↦ folnerWeakDual hF n x₀ f) = fun _ ↦ (0 : ℝ) := funext fun n ↦ by
    change folnerAverage m (F n) f x₀ = 0
    have h0 : ∫ g in F n, f (g • x₀) ∂m = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun g _ ↦ hfK (subset_closure ⟨g, rfl⟩)
    rw [folnerAverage_def, h0, mul_zero]
  have hψf0 : ψ f = 0 := by
    have ht0 : Tendsto (fun n ↦ folnerWeakDual hF n x₀ f) atTop (𝓝 (0 : ℝ)) := by
      rw [hfn]; exact tendsto_const_nhds
    exact (eq_of_tendsto_of_mapClusterPt ht0 (mapClusterPt_eval_folnerWeakDual hψ_cl f)).symm
  have hint0 : ∫ y, f y ∂μ = 0 := (hμ_eq f).trans hψf0
  have hC_le : (μ C).toReal ≤ ∫ y, f y ∂μ := by
    have hint_C : ∫ y, C.indicator (fun _ ↦ (1 : ℝ)) y ∂μ = (μ C).toReal := by
      simp [integral_indicator hC.isClosed.measurableSet, Measure.real]
    rw [← hint_C]
    exact integral_mono ((integrable_indicator_iff hC.isClosed.measurableSet).mpr
      (integrableOn_const hC.measure_lt_top.ne)) (integrable_continuousMap f) fun y ↦ by
      by_cases hy : y ∈ C
      · simp [hy, hfC hy]
      · simp [hy, (hf01 y).1]
  have hC_toReal : (μ C).toReal = 0 := le_antisymm (hint0 ▸ hC_le) ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff (μ C)).mp hC_toReal |>.resolve_right (measure_ne_top μ C)

/-- **Krylov–Bogolyubov existence on orbit closures**: for any compact left Følner sequence in a
locally compact Hausdorff Borel group acting continuously on a compact Hausdorff Borel space `X`,
every `x₀ : X` admits a regular `G`-invariant Borel probability measure supported on
`closure (MulAction.orbit G x₀)`. -/
theorem exists_regular_smulInvariantMeasure_isProbabilityMeasure_compl_closure_orbit
    (hF : IsCompactLeftFolnerSeq m F) (x₀ : X) :
    ∃ μ : Measure X, SMulInvariantMeasure G X μ ∧ μ.Regular ∧ IsProbabilityMeasure μ ∧
      μ (closure (MulAction.orbit G x₀))ᶜ = 0 := by
  obtain ⟨ψ, hψ_cl, μ, hμ_inv, hμ_reg, hμ_prob, hμ_eq⟩ :=
    exists_clusterPt_regular_smulInvariantMeasure_of_seq hF (fun _ ↦ x₀)
  exact ⟨μ, hμ_inv, hμ_reg, hμ_prob, compl_closure_orbit_eq_zero_of_clusterPt hF hψ_cl hμ_eq⟩

/-- **Krylov–Bogolyubov existence**: any continuous action of a locally compact Hausdorff Borel
group admitting a compact left Følner sequence on a nonempty compact Hausdorff Borel space `X`
admits a regular `G`-invariant Borel probability measure. -/
theorem exists_regular_smulInvariantMeasure_isProbabilityMeasure [Nonempty X]
    (hF : IsCompactLeftFolnerSeq m F) :
    ∃ μ : Measure X, SMulInvariantMeasure G X μ ∧ μ.Regular ∧ IsProbabilityMeasure μ := by
  obtain ⟨μ, hinv, hreg, hprob, -⟩ :=
    exists_regular_smulInvariantMeasure_isProbabilityMeasure_compl_closure_orbit hF
      (Classical.arbitrary X)
  exact ⟨μ, hinv, hreg, hprob⟩

/-- Under an amenable compact left Følner group action on a compact Hausdorff Borel space, group
unique ergodicity implies group pointwise unique ergodicity. -/
theorem IsGroupUniquelyErgodic.isGroupPointwiseUniquelyErgodic
    (hF : IsCompactLeftFolnerSeq m F) (h : IsGroupUniquelyErgodic G X) :
    IsGroupPointwiseUniquelyErgodic G X := fun x ↦ by
  obtain ⟨μ, hinv, -, hprob, hsupp⟩ :=
    exists_regular_smulInvariantMeasure_isProbabilityMeasure_compl_closure_orbit hF x
  exact ⟨μ, ⟨hinv, hprob, hsupp⟩,
    fun ν ⟨hν_inv, hν_prob, _⟩ ↦ h.measure_eq hν_inv hν_prob hinv hprob⟩

private lemma exists_strictMono_of_frequently {P : ℕ → Prop} (hfreq : ∃ᶠ n in atTop, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  choose next hnext_ge hnext_P using Filter.frequently_atTop.mp hfreq
  let φ : ℕ → ℕ := Nat.rec (next 0) fun _ m ↦ next (m + 1)
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hnext_ge (φ k + 1)), fun k ↦ ?_⟩
  cases k with
  | zero => exact hnext_P 0
  | succ k => exact hnext_P (φ k + 1)

/-- **Uniform Følner equidistribution for uniquely ergodic actions**: if `(G, X)` is uniquely
ergodic and `F` is a compact left Følner sequence, then for every `f : C(X, ℝ)`, the Følner
averages `folnerAverage m (F n) f x` converge uniformly on `X` to
`∫ y, f y ∂h.uniqueInvariantMeasure`. -/
theorem IsGroupUniquelyErgodic.tendstoUniformly_folnerAverage_integral
    (hF : IsCompactLeftFolnerSeq m F) (h : IsGroupUniquelyErgodic G X) (f : C(X, ℝ)) :
    TendstoUniformly (fun n x ↦ folnerAverage m (F n) f x)
      (fun _ ↦ ∫ y, f y ∂h.uniqueInvariantMeasure) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  let c : ℝ := ∫ y, f y ∂h.uniqueInvariantMeasure
  have hfreq : ∃ᶠ n in atTop, ∃ x : X, ε ≤ |folnerAverage m (F n) f x - c| :=
    hnot.mono fun n hn ↦ by
      rw [not_forall] at hn
      obtain ⟨x, hx⟩ := hn
      exact ⟨x, by simpa [Real.dist_eq, abs_sub_comm] using le_of_not_gt hx⟩
  obtain ⟨φ, hφ_strict, hφ_P⟩ := exists_strictMono_of_frequently hfreq
  choose xseq hxseq using hφ_P
  let hF' : IsCompactLeftFolnerSeq m (F ∘ φ) := hF.comp_tendsto hφ_strict.tendsto_atTop
  obtain ⟨ψ, hψ_cl, μ, hμ_inv, -, hμ_prob, hμ_eq⟩ :=
    exists_clusterPt_regular_smulInvariantMeasure_of_seq hF' xseq
  have hc : ψ f = c := by rw [← hμ_eq f, h.eq_uniqueInvariantMeasure hμ_inv hμ_prob]
  obtain ⟨k, hk⟩ := ((mapClusterPt_eval_folnerWeakDual hψ_cl f).frequently
    (Metric.ball_mem_nhds (ψ f) hε)).exists
  rw [Real.dist_eq, hc] at hk
  exact (not_lt_of_ge (hxseq k)) hk

/-- **Pointwise Følner equidistribution for pointwise uniquely ergodic actions**: if `(G, X)` is
pointwise uniquely ergodic and `F` is a compact left Følner sequence, then for every `x : X` and
`f : C(X, ℝ)`, `folnerAverage m (F n) f x` converges to `∫ y, f y ∂(h.uniqueOrbitMeasure x)`. -/
theorem IsGroupPointwiseUniquelyErgodic.tendsto_folnerAverage_integral
    (hF : IsCompactLeftFolnerSeq m F) (h : IsGroupPointwiseUniquelyErgodic G X) (x : X)
    (f : C(X, ℝ)) :
    Tendsto (fun n ↦ folnerAverage m (F n) f x) atTop
      (𝓝 (∫ y, f y ∂(h.uniqueOrbitMeasure x))) := by
  let c : ℝ := ∫ y, f y ∂(h.uniqueOrbitMeasure x)
  rw [Metric.tendsto_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ n in atTop, ε ≤ |folnerAverage m (F n) f x - c| :=
    Filter.frequently_atTop.mpr fun N ↦ by
      obtain ⟨n, hn, hnd⟩ := hfreq N
      exact ⟨n, hn, by simpa [Real.dist_eq] using hnd⟩
  obtain ⟨φ, hφ_strict, hφ_P⟩ := exists_strictMono_of_frequently hfreq'
  let hF' : IsCompactLeftFolnerSeq m (F ∘ φ) := hF.comp_tendsto hφ_strict.tendsto_atTop
  obtain ⟨ψ, hψ_cl, μ, hμ_inv, hμ_reg, hμ_prob, hμ_eq⟩ :=
    exists_clusterPt_regular_smulInvariantMeasure_of_seq hF' (fun _ ↦ x)
  have hμ_supp : μ (closure (MulAction.orbit G x))ᶜ = 0 :=
    compl_closure_orbit_eq_zero_of_clusterPt hF' hψ_cl hμ_eq
  have hc : ψ f = c := by rw [← hμ_eq f, h.eq_uniqueOrbitMeasure hμ_inv hμ_prob hμ_supp]
  obtain ⟨k, hk⟩ := ((mapClusterPt_eval_folnerWeakDual hψ_cl f).frequently
    (Metric.ball_mem_nhds (ψ f) hε)).exists
  rw [Real.dist_eq, hc] at hk
  exact (not_lt_of_ge (hφ_P k)) hk

omit [IsTopologicalGroup G] [m.IsMulLeftInvariant] in
/-- **Portmanteau indicator convergence along Følner averages**: if `folnerAverage m (F n) f x`
converges to `∫ y, f y ∂μ` for every `f : C(X, ℝ)` against a regular finite Borel measure `μ`,
then for every measurable set `D ⊆ X` with `μ (frontier D) = 0`,
`folnerAverage m (F n) (D.indicator (fun _ ↦ 1)) x → μ.real D`. -/
theorem tendsto_folnerAverage_indicator_of_measure_frontier_eq_zero
    (hF : IsCompactLeftFolnerSeq m F) {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular]
    {x : X} (htend : ∀ f : C(X, ℝ), Tendsto (fun n ↦ folnerAverage m (F n) f x) atTop
      (𝓝 (∫ y, f y ∂μ)))
    {D : Set X} (hD : MeasurableSet D) (hfr : μ (frontier D) = 0) :
    Tendsto (fun n ↦ folnerAverage m (F n) (D.indicator (fun _ ↦ (1 : ℝ))) x) atTop
      (𝓝 (μ.real D)) := by
  have hint_eq : μ (interior D) = μ D ∧ μ (closure D) = μ D := by
    have h1 : μ D ≤ μ (closure D) := measure_mono subset_closure
    have h2 : μ (interior D) ≤ μ D := measure_mono interior_subset
    have h3 : μ (closure D) ≤ μ (interior D) := by
      have hsub : closure D ⊆ interior D ∪ frontier D := fun y hy ↦ by
        by_cases hyi : y ∈ interior D
        · exact Or.inl hyi
        · exact Or.inr ⟨hy, hyi⟩
      calc μ (closure D) ≤ μ (interior D ∪ frontier D) := measure_mono hsub
        _ ≤ μ (interior D) + μ (frontier D) := measure_union_le _ _
        _ = μ (interior D) := by rw [hfr, add_zero]
    exact ⟨le_antisymm h2 (h1.trans h3), le_antisymm (h3.trans h2) h1⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨U, hDU, hUo, hU_lt⟩ := Set.exists_isOpen_lt_of_lt (closure D) _
    (ENNReal.lt_add_right (measure_ne_top μ _) (ENNReal.ofReal_pos.mpr (half_pos hε)).ne')
  obtain ⟨f_hi, hf_hi_Uc, hf_hi_cl, hf_hi_01⟩ :=
    exists_continuous_zero_one_of_isClosed hUo.isClosed_compl isClosed_closure
      (Set.disjoint_compl_left_iff_subset.mpr hDU)
  have hf_hi_int : ∫ y, f_hi y ∂μ < μ.real D + ε / 2 := by
    have hle : ∫ y, f_hi y ∂μ ≤ μ.real U := by
      have hintU : ∫ y, U.indicator (fun _ ↦ (1 : ℝ)) y ∂μ = μ.real U := by
        simp [integral_indicator hUo.measurableSet, Measure.real]
      rw [← hintU]
      exact integral_mono (integrable_continuousMap f_hi)
        ((integrable_indicator_iff hUo.measurableSet).mpr
          (integrableOn_const (measure_ne_top μ U))) fun y ↦ by
        by_cases hy : y ∈ U
        · simp [hy, (hf_hi_01 y).2]
        · simp [hy, hf_hi_Uc hy]
    have h1 := ENNReal.toReal_strict_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, ENNReal.ofReal_ne_top⟩) hU_lt
    rw [ENNReal.toReal_add (measure_ne_top μ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (half_pos hε).le] at h1
    exact lt_of_le_of_lt hle (by simpa [Measure.real, hint_eq.2] using h1)
  have hinner : ∃ K : Set X, K ⊆ interior D ∧ IsCompact K ∧
      μ (interior D) < μ K + ENNReal.ofReal (ε / 2) := by
    rcases eq_or_ne (μ (interior D)) 0 with h0 | h0
    · exact ⟨∅, empty_subset _, isCompact_empty,
        by simpa [h0] using ENNReal.ofReal_pos.mpr (half_pos hε)⟩
    · obtain ⟨K, hKD, hKc, hKlt⟩ := isOpen_interior.exists_lt_isCompact
        (ENNReal.sub_lt_self (measure_ne_top μ _) h0 (ENNReal.ofReal_pos.mpr (half_pos hε)).ne')
      exact ⟨K, hKD, hKc, ENNReal.lt_add_of_sub_lt_right (Or.inl (measure_ne_top μ _)) hKlt⟩
  obtain ⟨K, hKD, hKc, hK_lt⟩ := hinner
  obtain ⟨f_lo, hf_lo_intc, hf_lo_K, hf_lo_01⟩ :=
    exists_continuous_zero_one_of_isClosed isOpen_interior.isClosed_compl hKc.isClosed
      (Set.disjoint_compl_left_iff_subset.mpr hKD)
  have hf_lo_int : μ.real D - ε / 2 < ∫ y, f_lo y ∂μ := by
    have hle : μ.real K ≤ ∫ y, f_lo y ∂μ := by
      have hintK : ∫ y, K.indicator (fun _ ↦ (1 : ℝ)) y ∂μ = μ.real K := by
        simp [integral_indicator hKc.isClosed.measurableSet, Measure.real]
      rw [← hintK]
      exact integral_mono ((integrable_indicator_iff hKc.isClosed.measurableSet).mpr
        (integrableOn_const hKc.measure_lt_top.ne)) (integrable_continuousMap f_lo) fun y ↦ by
        by_cases hy : y ∈ K
        · simp [hy, hf_lo_K hy]
        · simp [hy, (hf_lo_01 y).1]
    have h1 := ENNReal.toReal_strict_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, ENNReal.ofReal_ne_top⟩) hK_lt
    rw [ENNReal.toReal_add (measure_ne_top μ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (half_pos hε).le] at h1
    exact lt_of_lt_of_le (by simpa [Measure.real, hint_eq.1, sub_lt_iff_lt_add] using h1) hle
  have hlo_le_D : ∀ y, f_lo y ≤ D.indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
    by_cases hy : y ∈ D
    · simp [hy, (hf_lo_01 y).2]
    · simp [hy, hf_lo_intc (fun h ↦ hy (interior_subset h))]
  have hD_le_hi : ∀ y, D.indicator (fun _ ↦ (1 : ℝ)) y ≤ f_hi y := fun y ↦ by
    by_cases hy : y ∈ D
    · simp [hy, hf_hi_cl (subset_closure hy)]
    · simp [hy, (hf_hi_01 y).1]
  have hD_int_on : ∀ n, IntegrableOn (fun g ↦ D.indicator (fun _ ↦ (1 : ℝ)) (g • x)) (F n) m :=
    fun n ↦ by
      refine ⟨((measurable_const.indicator hD).comp
        (continuous_id.smul continuous_const).measurable).aestronglyMeasurable.restrict, ?_⟩
      rw [HasFiniteIntegral]
      calc ∫⁻ g in F n, ‖D.indicator (fun _ ↦ (1 : ℝ)) (g • x)‖ₑ ∂m
          ≤ ∫⁻ _ in F n, 1 ∂m := lintegral_mono fun g ↦ by by_cases hg : g • x ∈ D <;> simp [hg]
        _ = m (F n) := setLIntegral_one (F n)
        _ < ⊤ := (hF.isCompact n).measure_lt_top
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (htend f_hi) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (htend f_lo) (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hup := folnerAverage_mono (hF.isCompact n).isClosed.measurableSet (hD_int_on n)
    (integrableOn_continuous_smul (hF.isCompact n) f_hi x) hD_le_hi
  have hdn := folnerAverage_mono (hF.isCompact n).isClosed.measurableSet
    (integrableOn_continuous_smul (hF.isCompact n) f_lo x) (hD_int_on n) hlo_le_D
  have h1 := hN₁ n (le_of_max_le_left hn)
  have h2 := hN₂ n (le_of_max_le_right hn)
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  exact ⟨by linarith, by linarith⟩

/-- Under an amenable compact left Følner group action on a compact Hausdorff Borel space `X`,
strict ergodicity holds if and only if the action is uniquely ergodic and its unique invariant
probability measure assigns strictly positive measure to every nonempty open set. -/
theorem isGroupStrictlyErgodic_iff_isGroupUniquelyErgodic_and_isOpenPosMeasure
    (hF : IsCompactLeftFolnerSeq m F) :
    IsGroupStrictlyErgodic G X ↔
      ∃ h : IsGroupUniquelyErgodic G X, h.uniqueInvariantMeasure.IsOpenPosMeasure := by
  refine ⟨fun hse ↦ ⟨hse.isGroupUniquelyErgodic, hse.isOpenPosMeasure⟩, ?_⟩
  rintro ⟨hue, hpos⟩
  rw [isGroupStrictlyErgodic_iff_forall_isClosed]
  refine ⟨inferInstance, fun K hK hKne hKinv ↦ ?_, hue⟩
  obtain ⟨x₀, hx₀⟩ := hKne
  obtain ⟨μ, hinv, -, hprob, hsupp⟩ :=
    exists_regular_smulInvariantMeasure_isProbabilityMeasure_compl_closure_orbit hF x₀
  have horb_sub : closure (MulAction.orbit G x₀) ⊆ K := hK.closure_subset_iff.mpr fun _ hmem ↦ by
    obtain ⟨g, rfl⟩ := hmem; exact hKinv g ⟨x₀, hx₀, rfl⟩
  have hμK : μ Kᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr horb_sub) hsupp
  rw [hue.eq_uniqueInvariantMeasure hinv hprob] at hμK
  by_contra hne
  exact absurd hμK (hpos.open_pos Kᶜ hK.isOpen_compl (Set.nonempty_compl.mpr fun hKu ↦ hne hKu))

/-- Under an amenable compact left Følner group action on a compact Hausdorff Borel space `X`,
strict ergodicity holds if and only if the action is uniquely ergodic and its unique invariant
probability measure has full support `Set.univ`. -/
theorem isGroupStrictlyErgodic_iff_isGroupUniquelyErgodic_and_support_eq_univ
    (hF : IsCompactLeftFolnerSeq m F) :
    IsGroupStrictlyErgodic G X ↔
      ∃ h : IsGroupUniquelyErgodic G X, h.uniqueInvariantMeasure.support = Set.univ := by
  rw [isGroupStrictlyErgodic_iff_isGroupUniquelyErgodic_and_isOpenPosMeasure hF]
  refine exists_congr fun hue ↦
    ⟨fun _ ↦ Measure.support_eq_univ, fun hsupp ↦ ⟨fun U hUo hUne ↦ ?_⟩⟩
  obtain ⟨x, hxU⟩ := hUne
  have hx : x ∈ hue.uniqueInvariantMeasure.support := hsupp.symm ▸ mem_univ x
  rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hx
  exact (hx U hxU hUo).ne'

omit [IsTopologicalGroup G] [T2Space G] [m.IsMulLeftInvariant] in
private lemma integrable_prod_smul_folner {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (hF : IsCompactLeftFolnerSeq m F) (n : ℕ) (ρ : Measure Y)
    [IsProbabilityMeasure ρ] (g : C(Y, ℝ)) :
    Integrable (fun p : G × Y ↦ g (p.1 • p.2)) ((m.restrict (F n)).prod ρ) := by
  have : IsFiniteMeasure (m.restrict (F n)) := ⟨by simpa using (hF.isCompact n).measure_lt_top⟩
  refine ⟨(g.continuous.comp continuous_smul).measurable.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ p : G × Y, ‖g (p.1 • p.2)‖ₑ ∂((m.restrict (F n)).prod ρ)
      ≤ ∫⁻ _ : G × Y, ‖g‖ₑ ∂((m.restrict (F n)).prod ρ) := lintegral_mono fun p ↦ by
        simpa [Real.eNorm_eq_ofReal_abs] using
          ENNReal.ofReal_le_ofReal (g.norm_coe_le_norm (p.1 • p.2))
    _ = ‖g‖ₑ * ((m.restrict (F n)).prod ρ) Set.univ := lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top eNorm_lt_top (measure_lt_top _ _)

/-- **Factor descent of group unique ergodicity**: if `X` is compact Hausdorff, `Y` is compact
metrizable, `G` acts continuously on both via an amenable compact left Følner sequence `F`, and
`π : X → Y` is a continuous surjective `G`-equivariant map, then unique ergodicity of `(G, X)`
implies unique ergodicity of `(G, Y)`. -/
theorem IsGroupUniquelyErgodic.of_surjective_equivariant {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (hF : IsCompactLeftFolnerSeq m F) {π : X → Y} (hπ : Continuous π)
    (hsurj : Surjective π) (hconj : ∀ (g : G) (x : X), π (g • x) = g • π x)
    (h : IsGroupUniquelyErgodic G X) : IsGroupUniquelyErgodic G Y := by
  have : Nonempty X := h.nonempty
  have : Nonempty Y := Nonempty.map π ‹Nonempty X›
  have : IsProbabilityMeasure h.uniqueInvariantMeasure :=
    h.isProbabilityMeasure_uniqueInvariantMeasure
  have : SMulInvariantMeasure G X h.uniqueInvariantMeasure :=
    h.smulInvariantMeasure_uniqueInvariantMeasure
  let ν₀ : Measure Y := h.uniqueInvariantMeasure.map π
  have hν₀_inv : SMulInvariantMeasure G Y ν₀ :=
    smulInvariantMeasure_map h.uniqueInvariantMeasure π hconj hπ.measurable
  refine ⟨ν₀, ⟨hν₀_inv, inferInstance⟩, fun ν ⟨hν_inv, hν_prob⟩ ↦ ?_⟩
  have : IsProbabilityMeasure ν := hν_prob
  refine eq_of_regular_forall_integral_continuousMap_eq fun g ↦ ?_
  let f : C(X, ℝ) := g.comp ⟨π, hπ⟩
  let c : ℝ := ∫ x, f x ∂h.uniqueInvariantMeasure
  have hpt_Y : ∀ y : Y, Tendsto (fun n ↦ folnerAverage m (F n) g y) atTop (𝓝 c) := fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    refine ((h.tendstoUniformly_folnerAverage_integral hF f).tendsto_at x).congr fun n ↦ ?_
    rw [folnerAverage_def, folnerAverage_def]
    congr 1
    exact setIntegral_congr_fun (hF.isCompact n).isClosed.measurableSet fun k _ ↦ by
      simp [f, hconj k x]
  have hint_const : ∀ (ρ : Measure Y) [IsProbabilityMeasure ρ]
      [SMulInvariantMeasure G Y ρ], ∫ y, g y ∂ρ = c := fun ρ _ _ ↦ by
    have hint_eq : ∀ n : ℕ, ∫ y, folnerAverage m (F n) g y ∂ρ = ∫ y, g y ∂ρ := fun n ↦ by
      have : IsFiniteMeasure (m.restrict (F n)) := ⟨by simpa using (hF.isCompact n).measure_lt_top⟩
      calc ∫ y, folnerAverage m (F n) g y ∂ρ
          = (m (F n)).toReal⁻¹ * ∫ y, ∫ k in F n, g (k • y) ∂m ∂ρ := by
              simp_rw [folnerAverage_def]
              exact integral_const_mul (m (F n)).toReal⁻¹ (fun y ↦ ∫ k in F n, g (k • y) ∂m)
        _ = (m (F n)).toReal⁻¹ * ∫ k in F n, ∫ y, g (k • y) ∂ρ ∂m := by
              congr 1; exact (integral_integral_swap (integrable_prod_smul_folner hF n ρ g)).symm
        _ = (m (F n)).toReal⁻¹ * ∫ k in F n, ∫ y, g y ∂ρ ∂m := by
              congr 1; refine setIntegral_congr_fun (hF.isCompact n).isClosed.measurableSet
                fun k _ ↦ ?_
              have hmp := measurePreserving_smul k ρ
              rw [← integral_map (measurable_const_smul k).aemeasurable
                g.continuous.aestronglyMeasurable, hmp.map_eq]
        _ = ∫ y, g y ∂ρ := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, ← mul_assoc,
                inv_mul_cancel₀ (hF.measure_toReal_pos n).ne', one_mul]
    have hlim : Tendsto (fun n ↦ ∫ y, folnerAverage m (F n) g y ∂ρ) atTop (𝓝 c) := by
      have hdom := tendsto_integral_of_dominated_convergence
        (fun _ ↦ ‖g‖) (fun n ↦ by
          have : IsFiniteMeasure (m.restrict (F n)) :=
            ⟨by simpa using (hF.isCompact n).measure_lt_top⟩
          exact ((integrable_prod_smul_folner hF n ρ g).integral_prod_right.const_mul
            (m (F n)).toReal⁻¹).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ Eventually.of_forall fun y ↦ by
          simpa [Real.norm_eq_abs] using
            abs_folnerAverage_continuous_le (hF.isCompact n) (hF.measure_pos n) g y)
        (Eventually.of_forall hpt_Y)
      simpa [Measure.real, measure_univ] using hdom
    exact (tendsto_nhds_unique (hlim.congr hint_eq) tendsto_const_nhds).symm
  exact (hint_const ν).trans (hint_const ν₀).symm

/-- Along a continuous surjective `G`-equivariant factor map `π : X → Y`, the unique invariant
probability measure on `Y` equals the pushforward `h.uniqueInvariantMeasure.map π`. -/
theorem IsGroupUniquelyErgodic.map_uniqueInvariantMeasure_of_surjective_equivariant
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (hF : IsCompactLeftFolnerSeq m F) {π : X → Y} (hπ : Continuous π) (hsurj : Surjective π)
    (hconj : ∀ (g : G) (x : X), π (g • x) = g • π x) (h : IsGroupUniquelyErgodic G X) :
    h.uniqueInvariantMeasure.map π =
      (h.of_surjective_equivariant hF hπ hsurj hconj).uniqueInvariantMeasure := by
  have : IsProbabilityMeasure h.uniqueInvariantMeasure :=
    h.isProbabilityMeasure_uniqueInvariantMeasure
  have : SMulInvariantMeasure G X h.uniqueInvariantMeasure :=
    h.smulInvariantMeasure_uniqueInvariantMeasure
  exact (h.of_surjective_equivariant hF hπ hsurj hconj).eq_uniqueInvariantMeasure
    (smulInvariantMeasure_map h.uniqueInvariantMeasure π hconj hπ.measurable) inferInstance

end KrylovBogolyubovFolner

end MeasureTheory
