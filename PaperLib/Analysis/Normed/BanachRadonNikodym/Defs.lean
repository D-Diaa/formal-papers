/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.VectorMeasure.Relations
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Defs
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Vector Measures, the Radon–Nikodym Property, Denting Points, and Strongly Exposed Points

This module provides foundational definitions, characterizations, and witnesses (under standard Lean
axioms) for the Radon–Nikodym property (RNP) of real Banach spaces and its geometric
convex-analytic counterparts:

1. **Vector measures of bounded variation**
   (`PaperLib.BanachRadonNikodym.IsCountablyAdditiveVectorMeasure`,
   `PaperLib.BanachRadonNikodym.IsBoundedVariationVectorMeasure`): countable additivity and
   finite-partition bounded variation for `Set Ω → E`, embeddings into
   `MeasureTheory.VectorMeasure`, and equivalences with `IsFiniteMeasure (ν.variation)` and
   dominating finite measures.
2. **The Radon–Nikodym property** (`PaperLib.BanachRadonNikodym.HasRadonNikodymProperty`): a
   real Banach space `E` has RNP if every countably additive, bounded-variation, `μ`-absolutely
   continuous vector measure on a finite measure space `(Ω, μ)` (`Ω : Type`) admits a Bochner
   integrable density `f : Ω → E`. Includes `VectorMeasure` and `μ`-Lipschitz characterizations,
   `ContinuousLinearEquiv` and `LinearIsometryEquiv` invariance, `Subsingleton` and `ℝ` instances,
   and a Fourier counterexample showing
   `¬ PaperLib.BanachRadonNikodym.HasRadonNikodymProperty C₀(ℕ, ℝ)`.
3. **Slices, denting points, and strongly exposed points**
   (`PaperLib.BanachRadonNikodym.slice`, `PaperLib.BanachRadonNikodym.dentingPoints`,
   `PaperLib.BanachRadonNikodym.stronglyExposedPoints`): slice and bounded-diameter
   characterizations, the inclusion chain to extreme and exposed points, compact coincidence of
   exposed and strongly exposed points, `ContinuousLinearEquiv` invariance, and separation
   witnesses in `ℝ × ℝ` and `ℓ²(ℕ, ℝ)`.

## Main definitions

* `PaperLib.BanachRadonNikodym.IsCountablyAdditiveVectorMeasure`,
  `PaperLib.BanachRadonNikodym.IsCountablyAdditiveVectorMeasure.toVectorMeasure`,
  `PaperLib.BanachRadonNikodym.IsBoundedVariationVectorMeasure`
* `PaperLib.BanachRadonNikodym.HasRadonNikodymProperty`
* `PaperLib.BanachRadonNikodym.slice`, `PaperLib.BanachRadonNikodym.dentingPoints`,
  `PaperLib.BanachRadonNikodym.stronglyExposedPoints`

## Main results

* `PaperLib.BanachRadonNikodym.hasRadonNikodymProperty_iff_vectorMeasure`,
  `PaperLib.BanachRadonNikodym.hasRadonNikodymProperty_iff_lipschitz`
* `PaperLib.BanachRadonNikodym.ContinuousLinearEquiv.hasRadonNikodymProperty_iff`,
  `PaperLib.BanachRadonNikodym.LinearIsometryEquiv.hasRadonNikodymProperty_iff`
* `PaperLib.BanachRadonNikodym.hasRadonNikodymProperty_of_subsingleton`,
  `PaperLib.BanachRadonNikodym.hasRadonNikodymProperty_real`,
  `PaperLib.BanachRadonNikodym.not_hasRadonNikodymProperty_zeroAtInfty_nat`
* `PaperLib.BanachRadonNikodym.mem_dentingPoints_iff_exists_slice`,
  `PaperLib.BanachRadonNikodym.mem_dentingPoints_iff_exists_slice_diam`,
  `PaperLib.BanachRadonNikodym.dentingPoints_subset_extremePoints`
* `PaperLib.BanachRadonNikodym.mem_stronglyExposedPoints_iff_slice`,
  `PaperLib.BanachRadonNikodym.stronglyExposedPoints_subset_dentingPoints`,
  `PaperLib.BanachRadonNikodym.stronglyExposedPoints_subset_exposedPoints`,
  `PaperLib.BanachRadonNikodym.stronglyExposedPoints_subset_extremePoints`,
  `PaperLib.BanachRadonNikodym.IsCompact.exposedPoints_subset_stronglyExposedPoints`
* `PaperLib.BanachRadonNikodym.exists_mem_extremePoints_and_dentingPoints_and_notMem_exposedPoints`,
  `PaperLib.BanachRadonNikodym.exists_mem_exposedPoints_and_notMem_dentingPoints_lp_two`

## References

* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Math. Surveys Monogr. 15, AMS, 1977,
  `doi:10.1090/surv/015`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., GTM 233, Springer, 2016,
  `doi:10.1007/978-3-319-31557-7`, `ISBN 3-319-31557-9`.
* R. G. Bartle, N. Dunford, and J. T. Schwartz, *Weak Compactness and Vector Measures*,
  Canad. J. Math. (1955), `doi:10.4153/cjm-1955-032-1`.
* H. B. Maynard, *A geometrical characterization of Banach spaces with the Radon-Nikodym property*,
  Trans. Amer. Math. Soc. 185 (1973), `doi:10.1090/s0002-9947-1973-0385521-0`.
* W. J. Davis and R. R. Phelps, *The Radon-Nikodym property and dentable sets in Banach spaces*,
  Proc. Amer. Math. Soc. 45 (1974), no. 1, 119–122, `doi:10.1090/s0002-9939-1974-0344852-7`.
* C. Stegall, *The Radon-Nikodym property in conjugate Banach spaces*, Trans. Amer. Math. Soc. 206
  (1975), `doi:10.1090/s0002-9947-1975-0374381-1`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Function ZeroAtInfty

namespace PaperLib.BanachRadonNikodym

universe u v

/-! ### Section 1: Countably Additive and Bounded-Variation Vector Measures -/

section VectorMeasures

variable {Ω E : Type*} [MeasurableSpace Ω]

/-- A set function `F : Set Ω → E` is a countably additive vector measure if `F ∅ = 0` and for
every pairwise disjoint sequence of measurable sets `A : ℕ → Set Ω`, the series `∑ n, F (A n)`
converges unconditionally to `F (⋃ n, A n)`. -/
@[expose] def IsCountablyAdditiveVectorMeasure [TopologicalSpace E] [AddCommMonoid E]
    (F : Set Ω → E) : Prop :=
  F ∅ = 0 ∧
    ∀ ⦃A : ℕ → Set Ω⦄, (∀ n, MeasurableSet (A n)) → Pairwise (Disjoint on A) →
      HasSum (fun n ↦ F (A n)) (F (⋃ n, A n))

/-- Definitional unfolding of `PaperLib.BanachRadonNikodym.IsCountablyAdditiveVectorMeasure`. -/
theorem isCountablyAdditiveVectorMeasure_def [TopologicalSpace E] [AddCommMonoid E]
    (F : Set Ω → E) :
    IsCountablyAdditiveVectorMeasure F =
      (F ∅ = 0 ∧
        ∀ ⦃A : ℕ → Set Ω⦄, (∀ n, MeasurableSet (A n)) → Pairwise (Disjoint on A) →
          HasSum (fun n ↦ F (A n)) (F (⋃ n, A n))) :=
  rfl

/-- Characterization of `PaperLib.BanachRadonNikodym.IsCountablyAdditiveVectorMeasure`. -/
@[grind =]
theorem isCountablyAdditiveVectorMeasure_iff [TopologicalSpace E] [AddCommMonoid E]
    (F : Set Ω → E) :
    IsCountablyAdditiveVectorMeasure F ↔
      F ∅ = 0 ∧
        ∀ ⦃A : ℕ → Set Ω⦄, (∀ n, MeasurableSet (A n)) → Pairwise (Disjoint on A) →
          HasSum (fun n ↦ F (A n)) (F (⋃ n, A n)) :=
  Iff.rfl

/-- Every Mathlib `VectorMeasure` is countably additive in the sense of
`IsCountablyAdditiveVectorMeasure`. -/
theorem VectorMeasure.isCountablyAdditiveVectorMeasure [TopologicalSpace E] [AddCommMonoid E]
    (ν : VectorMeasure Ω E) : IsCountablyAdditiveVectorMeasure (ν : Set Ω → E) :=
  ⟨ν.empty, fun _ hm hd ↦ ν.m_iUnion hm hd⟩

/-- Construct a Mathlib `VectorMeasure` from a countably additive set function `F` by setting
non-measurable sets to `0`. -/
noncomputable def IsCountablyAdditiveVectorMeasure.toVectorMeasure [TopologicalSpace E]
    [AddCommMonoid E] {F : Set Ω → E} (hF : IsCountablyAdditiveVectorMeasure F) :
    VectorMeasure Ω E where
  measureOf' s := by
    classical
    exact if MeasurableSet s then F s else 0
  empty' := by
    classical
    simp [hF.1]
  not_measurable' _ hs := by
    classical
    exact ite_eq_right hs
  m_iUnion' A hAm hAd := by
    classical
    simpa only [MeasurableSet.iUnion hAm, hAm, ↓reduceIte] using hF.2 hAm hAd

/-- On measurable sets, `toVectorMeasure` agrees with `F`. -/
@[simp, grind =]
theorem IsCountablyAdditiveVectorMeasure.toVectorMeasure_apply [TopologicalSpace E]
    [AddCommMonoid E] {F : Set Ω → E} (hF : IsCountablyAdditiveVectorMeasure F) {s : Set Ω}
    (hs : MeasurableSet s) :
    hF.toVectorMeasure s = F s := by
  classical
  change (if MeasurableSet s then F s else 0) = F s
  exact ite_eq_left hs

/-- Postcomposing a countably additive vector measure with a continuous linear map preserves
countable additivity. -/
theorem IsCountablyAdditiveVectorMeasure.comp_continuousLinearMap {G : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Set Ω → E} (hF : IsCountablyAdditiveVectorMeasure F) (T : E →L[ℝ] G) :
    IsCountablyAdditiveVectorMeasure (fun s ↦ T (F s)) := by
  refine ⟨by simp [hF.1], fun A hAm hAd ↦ ?_⟩
  exact (hF.2 hAm hAd).map T T.continuous

/-- A set function `F : Set Ω → E` has bounded variation if the set of finite measurable
disjoint sums `∑ A ∈ P, ‖F A‖` is bounded above. -/
@[expose]
def IsBoundedVariationVectorMeasure [SeminormedAddCommGroup E] (F : Set Ω → E) : Prop :=
  BddAbove { c : ℝ | ∃ P : Finset (Set Ω),
    (∀ A ∈ P, MeasurableSet A) ∧ (P : Set (Set Ω)).PairwiseDisjoint id ∧
    c = ∑ A ∈ P, ‖F A‖ }

/-- Definitional unfolding of `PaperLib.BanachRadonNikodym.IsBoundedVariationVectorMeasure`. -/
theorem isBoundedVariationVectorMeasure_def [SeminormedAddCommGroup E] (F : Set Ω → E) :
    IsBoundedVariationVectorMeasure F =
      BddAbove { c : ℝ | ∃ P : Finset (Set Ω),
        (∀ A ∈ P, MeasurableSet A) ∧ (P : Set (Set Ω)).PairwiseDisjoint id ∧
        c = ∑ A ∈ P, ‖F A‖ } :=
  rfl

/-- Characterization of `PaperLib.BanachRadonNikodym.IsBoundedVariationVectorMeasure`. -/
@[grind =]
theorem isBoundedVariationVectorMeasure_iff [SeminormedAddCommGroup E] (F : Set Ω → E) :
    IsBoundedVariationVectorMeasure F ↔
      BddAbove { c : ℝ | ∃ P : Finset (Set Ω),
        (∀ A ∈ P, MeasurableSet A) ∧ (P : Set (Set Ω)).PairwiseDisjoint id ∧
        c = ∑ A ∈ P, ‖F A‖ } :=
  Iff.rfl

/-- Postcomposing a bounded-variation set function with a continuous linear map preserves bounded
variation. -/
theorem IsBoundedVariationVectorMeasure.comp_continuousLinearMap {G : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Set Ω → E} (hF : IsBoundedVariationVectorMeasure F) (T : E →L[ℝ] G) :
    IsBoundedVariationVectorMeasure (fun s ↦ T (F s)) := by
  obtain ⟨M, hM⟩ := hF
  refine ⟨‖T‖ * max M 0, ?_⟩
  rintro _ ⟨P, hPm, hPd, rfl⟩
  have hsum_le : ∑ A ∈ P, ‖F A‖ ≤ M := hM ⟨P, hPm, hPd, rfl⟩
  calc ∑ A ∈ P, ‖T (F A)‖
      ≤ ∑ A ∈ P, ‖T‖ * ‖F A‖ := Finset.sum_le_sum fun A _ ↦ T.le_opNorm (F A)
    _ = ‖T‖ * ∑ A ∈ P, ‖F A‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖T‖ * max M 0 := mul_le_mul_of_nonneg_left (hsum_le.trans (le_max_left _ _)) (norm_nonneg T)

/-- A set function bounded on measurable sets by a finite measure has bounded variation. -/
theorem isBoundedVariationVectorMeasure_of_le_measure [SeminormedAddCommGroup E]
    {F : Set Ω → E} {M : Measure Ω} [IsFiniteMeasure M]
    (hFM : ∀ s, MeasurableSet s → ‖F s‖ ≤ (M s).toReal) :
    IsBoundedVariationVectorMeasure F := by
  refine ⟨(M Set.univ).toReal, ?_⟩
  rintro _ ⟨P, hPm, hPd, rfl⟩
  have hbi : M (⋃ A ∈ P, A) = ∑ A ∈ P, M A :=
    measure_biUnion_finset (f := id) hPd hPm
  calc ∑ A ∈ P, ‖F A‖
      ≤ ∑ A ∈ P, (M A).toReal := Finset.sum_le_sum fun A hA ↦ hFM A (hPm A hA)
    _ = (∑ A ∈ P, M A).toReal := by
        rw [ENNReal.toReal_sum (fun A _ ↦ measure_ne_top M A)]
    _ = (M (⋃ A ∈ P, A)).toReal := by rw [hbi]
    _ ≤ (M Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top M Set.univ) (measure_mono (Set.subset_univ _))

/-- A countably additive vector measure into a normed group has bounded variation if and only if
its Mathlib `VectorMeasure.variation` is a finite measure. -/
theorem IsCountablyAdditiveVectorMeasure.isBoundedVariation_iff_isFiniteMeasure_variation
    [NormedAddCommGroup E] {F : Set Ω → E} (hF : IsCountablyAdditiveVectorMeasure F) :
    IsBoundedVariationVectorMeasure F ↔ IsFiniteMeasure hF.toVectorMeasure.variation := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))⟩
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨P, -, hPd, hPm, hlt⟩ :=
      VectorMeasure.exists_lt_sum_of_lt_variation hF.toVectorMeasure MeasurableSet.univ hgt
    have hsum_le : ∑ A ∈ P, ‖F A‖ ≤ C := hC ⟨P, hPm, hPd, rfl⟩
    have hlt' : ENNReal.ofReal C < ENNReal.ofReal (∑ A ∈ P, ‖F A‖) := by
      refine hlt.trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [hF.toVectorMeasure_apply (hPm A hA), ofReal_norm]
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hsum_le) hlt'
  · intro _
    exact isBoundedVariationVectorMeasure_of_le_measure (M := hF.toVectorMeasure.variation)
      fun s hs ↦ by
        rw [← hF.toVectorMeasure_apply hs, ← measureReal_def]
        exact VectorMeasure.norm_measure_le_variation

/-- A countably additive vector measure has bounded variation if and only if it is dominated on
measurable sets by a finite positive measure. -/
theorem IsCountablyAdditiveVectorMeasure.isBoundedVariation_iff_exists_measure
    [NormedAddCommGroup E] {F : Set Ω → E} (hF : IsCountablyAdditiveVectorMeasure F) :
    IsBoundedVariationVectorMeasure F ↔
      ∃ M : Measure Ω, IsFiniteMeasure M ∧ ∀ s, MeasurableSet s → ‖F s‖ ≤ (M s).toReal := by
  rw [hF.isBoundedVariation_iff_isFiniteMeasure_variation]
  constructor
  · intro hfin
    refine ⟨hF.toVectorMeasure.variation, hfin, fun s hs ↦ ?_⟩
    rw [← hF.toVectorMeasure_apply hs, ← measureReal_def]
    exact VectorMeasure.norm_measure_le_variation
  · rintro ⟨M, _, hFM⟩
    have hle : hF.toVectorMeasure.variation ≤ M :=
      MeasureTheory.VectorMeasure.variation_le_of_forall_eNorm_le fun s hs ↦ by
        rw [hF.toVectorMeasure_apply hs, ← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal (hFM s hs)).trans ENNReal.ofReal_toReal_le
    exact isFiniteMeasure_of_le M hle

end VectorMeasures

/-! ### Section 2: The Radon–Nikodym Property -/

/-- A real Banach space `E` has the **Radon–Nikodym property** if every countably additive,
bounded-variation, `μ`-absolutely continuous vector measure `F : Set Ω → E` on a finite measure
space `(Ω, μ)` (`Ω : Type`) is represented by a Bochner integrable density `f : Ω → E`. -/
@[expose, nolint unusedArguments]
def HasRadonNikodymProperty (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (F : Set Ω → E),
    IsCountablyAdditiveVectorMeasure F →
    IsBoundedVariationVectorMeasure F →
    (∀ s, MeasurableSet s → μ s = 0 → F s = 0) →
    ∃ f : Ω → E, Integrable f μ ∧ ∀ s, MeasurableSet s → F s = ∫ ω in s, f ω ∂μ

/-- Definitional unfolding of `PaperLib.BanachRadonNikodym.HasRadonNikodymProperty`. -/
theorem hasRadonNikodymProperty_def (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] :
    HasRadonNikodymProperty E =
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (F : Set Ω → E),
        IsCountablyAdditiveVectorMeasure F →
        IsBoundedVariationVectorMeasure F →
        (∀ s, MeasurableSet s → μ s = 0 → F s = 0) →
        ∃ f : Ω → E, Integrable f μ ∧ ∀ s, MeasurableSet s → F s = ∫ ω in s, f ω ∂μ :=
  rfl

/-- Equivalent formulation of `PaperLib.BanachRadonNikodym.HasRadonNikodymProperty` in terms of
bundled `MeasureTheory.VectorMeasure`s of finite variation. -/
theorem hasRadonNikodymProperty_iff_vectorMeasure (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    HasRadonNikodymProperty E ↔
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
        (F : VectorMeasure Ω E),
        IsFiniteMeasure F.variation →
        F ≪ᵥ μ.toENNRealVectorMeasure →
        ∃ f : Ω → E, Integrable f μ ∧ ∀ s, MeasurableSet s → F s = ∫ ω in s, f ω ∂μ := by
  constructor
  · intro hRNP Ω _ μ _ F _ hFac
    have hca : IsCountablyAdditiveVectorMeasure (F : Set Ω → E) :=
      VectorMeasure.isCountablyAdditiveVectorMeasure F
    have hbv : IsBoundedVariationVectorMeasure (F : Set Ω → E) :=
      isBoundedVariationVectorMeasure_of_le_measure (M := F.variation) fun s _ ↦ by
        rw [← measureReal_def]
        exact VectorMeasure.norm_measure_le_variation
    refine hRNP Ω μ F hca hbv fun s hs hμs ↦ ?_
    exact hFac (by simp [hs, hμs])
  · intro hVM Ω _ μ _ F hca hbv hac
    let ν : VectorMeasure Ω E := hca.toVectorMeasure
    have hνvar : IsFiniteMeasure ν.variation :=
      (hca.isBoundedVariation_iff_isFiniteMeasure_variation).mp hbv
    have hνac : ν ≪ᵥ μ.toENNRealVectorMeasure :=
      VectorMeasure.AbsolutelyContinuous.mk fun s hs hμs ↦ by
        rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hμs
        rw [hca.toVectorMeasure_apply hs]
        exact hac s hs hμs
    obtain ⟨f, hfint, hfrep⟩ := hVM Ω μ ν hνvar hνac
    exact ⟨f, hfint, fun s hs ↦ by simpa [ν, hca.toVectorMeasure_apply hs] using hfrep s hs⟩

/-- Equivalent `μ`-Lipschitz characterization of the Radon–Nikodym property: it suffices to check
vector measures `F : VectorMeasure Ω E` satisfying `‖F s‖ ≤ μ.real s` on all measurable sets. -/
theorem hasRadonNikodymProperty_iff_lipschitz (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    HasRadonNikodymProperty E ↔
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
        (F : VectorMeasure Ω E),
        (∀ s, MeasurableSet s → ‖F s‖ ≤ μ.real s) →
        ∃ f : Ω → E, Integrable f μ ∧ ∀ s, MeasurableSet s → F s = ∫ ω in s, f ω ∂μ := by
  rw [hasRadonNikodymProperty_iff_vectorMeasure]
  constructor
  · intro hVM Ω _ μ _ F hLip
    have hvar : IsFiniteMeasure F.variation := by
      have hle : F.variation ≤ μ :=
        _root_.MeasureTheory.VectorMeasure.variation_le_of_forall_eNorm_le fun s hs ↦ by
          rw [← ofReal_norm]
          exact (ENNReal.ofReal_le_ofReal (hLip s hs)).trans ENNReal.ofReal_toReal_le
      exact isFiniteMeasure_of_le μ hle
    have hac : F ≪ᵥ μ.toENNRealVectorMeasure :=
      VectorMeasure.AbsolutelyContinuous.mk fun s hs hμs ↦ by
        rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hμs
        have hnorm : ‖F s‖ ≤ 0 := by simpa [Measure.real, hμs] using hLip s hs
        exact norm_le_zero_iff.mp hnorm
    exact hVM Ω μ F hvar hac
  · intro hLip Ω _ μ _ F hFvar hFac
    let ρ : Measure Ω := F.variation
    have hρ_lip : ∀ s, MeasurableSet s → ‖F s‖ ≤ ρ.real s := fun s _ ↦
      VectorMeasure.norm_measure_le_variation
    obtain ⟨h, hhint, hhrep⟩ := hLip Ω ρ F hρ_lip
    have hρ_ac : ρ ≪ μ := Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ by
      rw [VectorMeasure.variation_apply_eq_zero hs]
      intro t hts ht
      exact hFac (by simp [ht, measure_mono_null hts hμs])
    have hwith : μ.withDensityᵥ (fun ω ↦ (ρ.rnDeriv μ ω).toReal • h ω) = ρ.withDensityᵥ h :=
      withDensityᵥ_rnDeriv_smul hρ_ac hhint
    have hf_int : Integrable (fun ω ↦ (ρ.rnDeriv μ ω).toReal • h ω) μ :=
      (integrable_rnDeriv_smul_iff hρ_ac).mpr hhint
    refine ⟨fun ω ↦ (ρ.rnDeriv μ ω).toReal • h ω, hf_int, fun s hs ↦ ?_⟩
    rw [← withDensityᵥ_apply hf_int hs, hwith, withDensityᵥ_apply hhint hs, hhrep s hs]

/-- A `Subsingleton` space trivially has the Radon–Nikodym property. -/
theorem hasRadonNikodymProperty_of_subsingleton (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Subsingleton E] :
    HasRadonNikodymProperty E :=
  fun _ _ μ _ _ _ _ _ ↦ ⟨0, integrable_zero _ _ μ, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- The real scalar field `ℝ` has the Radon–Nikodym property (by the classical scalar
Radon–Nikodym theorem). -/
theorem hasRadonNikodymProperty_real : HasRadonNikodymProperty ℝ := by
  intro Ω _ μ _ F hca _ hac
  let ν : SignedMeasure Ω := hca.toVectorMeasure
  have hνac : ν ≪ᵥ μ.toENNRealVectorMeasure :=
    VectorMeasure.AbsolutelyContinuous.mk fun s hs hμs ↦ by
      rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hμs
      rw [hca.toVectorMeasure_apply hs]
      exact hac s hs hμs
  refine ⟨ν.rnDeriv μ, SignedMeasure.integrable_rnDeriv ν μ, fun s hs ↦ ?_⟩
  have hrepr : μ.withDensityᵥ (ν.rnDeriv μ) = ν := SignedMeasure.withDensityᵥ_rnDeriv_eq ν μ hνac
  have hval := congrArg (fun (m : SignedMeasure Ω) ↦ m s) hrepr
  rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv ν μ) hs,
    hca.toVectorMeasure_apply hs] at hval
  exact hval.symm

section FourierCounterexample

private noncomputable def fourierPairCoord (k : ℕ) (t : AddCircle (1 : ℝ)) : ℝ :=
  if Even k then (_root_.fourier (T := (1 : ℝ)) (-(k / 2 : ℕ) : ℤ) t).re
  else (_root_.fourier (T := (1 : ℝ)) (-(k / 2 : ℕ) : ℤ) t).im

private theorem continuous_fourierPairCoord (k : ℕ) : Continuous (fourierPairCoord k) := by
  unfold fourierPairCoord
  split_ifs
  · exact Complex.continuous_re.comp (_root_.fourier _).continuous
  · exact Complex.continuous_im.comp (_root_.fourier _).continuous

private theorem norm_fourierPairCoord_le (k : ℕ) (t : AddCircle (1 : ℝ)) :
    ‖fourierPairCoord k t‖ ≤ 1 := by
  have hnorm : ‖(_root_.fourier (T := (1 : ℝ)) (-(k / 2 : ℕ) : ℤ) t : ℂ)‖ = 1 := by
    rw [_root_.fourier_apply, Circle.norm_coe]
  unfold fourierPairCoord
  split_ifs
  · simpa [Real.norm_eq_abs] using (Complex.abs_re_le_norm _).trans_eq hnorm
  · simpa [Real.norm_eq_abs] using (Complex.abs_im_le_norm _).trans_eq hnorm

private theorem integrable_fourierPairCoord (k : ℕ) :
    Integrable (fourierPairCoord k) (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  Integrable.of_bound (continuous_fourierPairCoord k).aestronglyMeasurable 1
    (Eventually.of_forall fun t ↦ norm_fourierPairCoord_le k t)

private theorem tendsto_setIntegral_fourierPairCoord (s : Set (AddCircle (1 : ℝ)))
    (hs : MeasurableSet s) :
    Tendsto (fun k ↦ ∫ t in s, fourierPairCoord k t ∂AddCircle.haarAddCircle) atTop (𝓝 0) := by
  let g : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
    indicatorConstLp 2 hs (measure_ne_top _ s) (1 : ℂ)
  have hfc_sq : Summable (fun n : ℤ ↦ ‖_root_.fourierCoeff (T := (1 : ℝ)) g n‖ ^ 2) :=
    (_root_.hasSum_sq_fourierCoeff g).summable
  have hfc_nat : Tendsto (fun n : ℕ ↦ _root_.fourierCoeff (T := (1 : ℝ)) g (n : ℤ))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦
        ‖_root_.fourierCoeff (T := (1 : ℝ)) g (n : ℤ)‖ ^ 2) atTop (𝓝 0) := by
      rw [← Nat.cofinite_eq_atTop]
      exact hfc_sq.tendsto_cofinite_zero.comp Nat.cast_injective.tendsto_cofinite
    have hnorm : Tendsto (fun n : ℕ ↦
        ‖_root_.fourierCoeff (T := (1 : ℝ)) g (n : ℤ)‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop] at hsq ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hsq (ε ^ 2) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hNn := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hNn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hNn
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hfc_eq : ∀ n : ℕ, _root_.fourierCoeff (T := (1 : ℝ)) g (n : ℤ) =
      ∫ t in s, (_root_.fourier (T := (1 : ℝ)) (-(n : ℤ)) t : ℂ) ∂AddCircle.haarAddCircle := by
    intro n
    have hcoe : (⇑g : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle]
        s.indicator fun _ ↦ (1 : ℂ) := indicatorConstLp_coeFn
    have hcongr := _root_.fourierCoeff_congr_ae (T := (1 : ℝ)) hcoe
    have hn := congrArg (fun φ ↦ φ (n : ℤ)) hcongr
    rw [hn, _root_.fourierCoeff]
    have hind : (fun t ↦ (_root_.fourier (T := (1 : ℝ)) (-(n : ℤ)) t : ℂ) •
        s.indicator (fun _ ↦ (1 : ℂ)) t) =
        s.indicator (fun t ↦ (_root_.fourier (T := (1 : ℝ)) (-(n : ℤ)) t : ℂ)) := by
      ext t
      by_cases ht : t ∈ s <;> simp [ht]
    simp_rw [hind, integral_indicator hs]
  have hfour_int : ∀ n : ℕ, IntegrableOn
      (fun t ↦ (_root_.fourier (T := (1 : ℝ)) (-(n : ℤ)) t : ℂ)) s
      AddCircle.haarAddCircle := fun n ↦
    (Integrable.of_bound (_root_.fourier _).continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun t ↦ by rw [_root_.fourier_apply, Circle.norm_coe])).integrableOn
  have hre_tendsto : Tendsto (fun n : ℕ ↦ ∫ t in s,
      (_root_.fourier (T := (1 : ℝ)) (-(n : ℤ)) t).re ∂AddCircle.haarAddCircle) atTop (𝓝 0) := by
    have hre : ∀ n : ℕ, (∫ t in s,
        (_root_.fourier (T := (1 : ℝ)) (-(n : ℤ)) t).re ∂AddCircle.haarAddCircle) =
        (_root_.fourierCoeff (T := (1 : ℝ)) g (n : ℤ)).re := fun n ↦ by
      rw [hfc_eq n]
      exact integral_re (hfour_int n)
    simp_rw [hre]
    exact (Complex.continuous_re.continuousAt.tendsto.comp hfc_nat).trans (by simp)
  have him_tendsto : Tendsto (fun n : ℕ ↦ ∫ t in s,
      (_root_.fourier (T := (1 : ℝ)) (-(n : ℤ)) t).im ∂AddCircle.haarAddCircle) atTop (𝓝 0) := by
    have him : ∀ n : ℕ, (∫ t in s,
        (_root_.fourier (T := (1 : ℝ)) (-(n : ℤ)) t).im ∂AddCircle.haarAddCircle) =
        (_root_.fourierCoeff (T := (1 : ℝ)) g (n : ℤ)).im := fun n ↦ by
      rw [hfc_eq n]
      exact integral_im (hfour_int n)
    simp_rw [him]
    exact (Complex.continuous_im.continuousAt.tendsto.comp hfc_nat).trans (by simp)
  rw [Metric.tendsto_atTop] at hre_tendsto him_tendsto ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hre_tendsto ε hε
  obtain ⟨N₂, hN₂⟩ := him_tendsto ε hε
  refine ⟨2 * max N₁ N₂, fun k hk ↦ ?_⟩
  have hk2 : max N₁ N₂ ≤ k / 2 := Nat.le_of_mul_le_mul_left (by omega) zero_lt_two
  by_cases heven : Even k
  · simpa [fourierPairCoord, heven] using hN₁ (k / 2) ((le_max_left _ _).trans hk2)
  · simpa [fourierPairCoord, heven] using hN₂ (k / 2) ((le_max_right _ _).trans hk2)

private noncomputable def fourierPairMeasure (s : Set (AddCircle (1 : ℝ))) : C₀(ℕ, ℝ) := by
  classical
  exact if hs : MeasurableSet s then
    ZeroAtInftyContinuousMap.mkOfDiscrete
      (fun k ↦ ∫ t in s, fourierPairCoord k t ∂AddCircle.haarAddCircle)
      (Nat.cofinite_eq_atTop.symm ▸ tendsto_setIntegral_fourierPairCoord s hs)
  else 0

private theorem fourierPairMeasure_apply {s : Set (AddCircle (1 : ℝ))} (hs : MeasurableSet s)
    (k : ℕ) :
    fourierPairMeasure s k = ∫ t in s, fourierPairCoord k t ∂AddCircle.haarAddCircle := by
  classical
  simp [fourierPairMeasure, hs]

private theorem norm_fourierPairMeasure_le {s : Set (AddCircle (1 : ℝ))} (hs : MeasurableSet s) :
    ‖fourierPairMeasure s‖ ≤ (AddCircle.haarAddCircle (T := (1 : ℝ))).real s := by
  refine (ZeroAtInftyContinuousMap.norm_le measureReal_nonneg).mpr fun k ↦ ?_
  rw [fourierPairMeasure_apply hs k]
  calc ‖∫ t in s, fourierPairCoord k t ∂AddCircle.haarAddCircle‖
      ≤ ∫ t in s, ‖fourierPairCoord k t‖ ∂AddCircle.haarAddCircle :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ in s, (1 : ℝ) ∂AddCircle.haarAddCircle :=
        setIntegral_mono_on (integrable_fourierPairCoord k).integrableOn.norm
          (integrableOn_const (measure_ne_top _ s)) hs fun t _ ↦ norm_fourierPairCoord_le k t
    _ = AddCircle.haarAddCircle.real s := by simp [measureReal_def]

private theorem isCountablyAdditive_fourierPairMeasure :
    IsCountablyAdditiveVectorMeasure
      (fourierPairMeasure : Set (AddCircle (1 : ℝ)) → C₀(ℕ, ℝ)) := by
  refine ⟨by ext k; simp [fourierPairMeasure_apply MeasurableSet.empty k], fun A hAm hAd ↦ ?_⟩
  have hsum_norm : Summable (fun n ↦ ‖fourierPairMeasure (A n)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_fourierPairMeasure_le (hAm n)) (summable_measure_toReal hAm hAd)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_norm, tendsto_iff_norm_sub_tendsto_zero]
  have hdiff_le : ∀ N, ‖(∑ n ∈ Finset.range N, fourierPairMeasure (A n)) -
      fourierPairMeasure (⋃ n, A n)‖ ≤
      (AddCircle.haarAddCircle (T := (1 : ℝ))).real (⋃ n ≥ N, A n) := fun N ↦ by
    have hset_eq : (⋃ n, A n) \ (⋃ n ∈ Finset.range N, A n) = ⋃ n ≥ N, A n := by
      ext t
      simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, not_exists, not_and,
        ge_iff_le, exists_prop]
      constructor
      · rintro ⟨⟨n, hn⟩, hnot⟩
        refine ⟨n, ?_, hn⟩
        by_contra hlt
        exact hnot n (Nat.lt_of_not_ge hlt) hn
      · rintro ⟨n, _, hn⟩
        refine ⟨⟨n, hn⟩, fun m _ hmem ↦ ?_⟩
        have hne : m ≠ n := by omega
        exact Set.disjoint_left.mp (hAd hne) hmem hn
    have hdiff_eq : (∑ n ∈ Finset.range N, fourierPairMeasure (A n)) -
        fourierPairMeasure (⋃ n, A n) = -fourierPairMeasure (⋃ n ≥ N, A n) := by
      ext k
      change (∑ n ∈ Finset.range N, fourierPairMeasure (A n)) k -
        fourierPairMeasure (⋃ n, A n) k = -fourierPairMeasure (⋃ n ≥ N, A n) k
      rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
      have hbi_meas : MeasurableSet (⋃ n ∈ Finset.range N, A n) :=
        Finset.measurableSet_biUnion _ fun n _ ↦ hAm n
      have hu_meas : MeasurableSet (⋃ n, A n) := MeasurableSet.iUnion hAm
      have htail_meas : MeasurableSet (⋃ n ≥ N, A n) := hset_eq ▸ hu_meas.diff hbi_meas
      simp_rw [fourierPairMeasure_apply (hAm _)]
      rw [fourierPairMeasure_apply hu_meas, fourierPairMeasure_apply htail_meas, ← hset_eq]
      have hbi : ∑ n ∈ Finset.range N, ∫ t in A n, fourierPairCoord k t
          ∂AddCircle.haarAddCircle =
          ∫ t in ⋃ n ∈ Finset.range N, A n, fourierPairCoord k t
          ∂AddCircle.haarAddCircle := by
        refine (integral_biUnion_finset (Finset.range N) (fun n _ ↦ hAm n) ?_
          (fun n _ ↦ (integrable_fourierPairCoord k).integrableOn)).symm
        intro i _ j _ hij
        exact hAd hij
      have hsub : ⋃ n ∈ Finset.range N, A n ⊆ ⋃ n, A n :=
        Set.iUnion₂_subset fun n _ ↦ Set.subset_iUnion A n
      rw [hbi, setIntegral_sdiff hbi_meas (integrable_fourierPairCoord k).integrableOn hsub]
      ring
    rw [hdiff_eq, norm_neg]
    exact norm_fourierPairMeasure_le (MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hAm n)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_le ?_
  have htend := tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint
    (μ := AddCircle.haarAddCircle (T := (1 : ℝ))) (fun n ↦ (hAm n).nullMeasurableSet) hAd
  simpa [measureReal_def, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend

end FourierCounterexample

/-- `C₀(ℕ, ℝ)` fails the Radon–Nikodym property, witnessed on `AddCircle 1` with Haar measure
by the `C₀(ℕ, ℝ)`-valued vector measure whose coordinates are the real and imaginary parts of
the Fourier coefficients of indicator functions. -/
theorem not_hasRadonNikodymProperty_zeroAtInfty_nat : ¬ HasRadonNikodymProperty C₀(ℕ, ℝ) := by
  intro hRNP
  have hbv : IsBoundedVariationVectorMeasure
      (fourierPairMeasure : Set (AddCircle (1 : ℝ)) → C₀(ℕ, ℝ)) :=
    isBoundedVariationVectorMeasure_of_le_measure (M := AddCircle.haarAddCircle)
      fun s hs ↦ (norm_fourierPairMeasure_le hs).trans_eq (measureReal_def _ _)
  have hac : ∀ s, MeasurableSet s →
      (AddCircle.haarAddCircle (T := (1 : ℝ))) s = 0 → fourierPairMeasure s = 0 :=
    fun s hs hμs ↦ norm_le_zero_iff.mp (by
      simpa [measureReal_def, hμs] using norm_fourierPairMeasure_le hs)
  obtain ⟨f, hfint, hfrep⟩ := hRNP (AddCircle (1 : ℝ))
    AddCircle.haarAddCircle fourierPairMeasure isCountablyAdditive_fourierPairMeasure hbv hac
  have hae_coord : ∀ k : ℕ, ∀ᵐ t ∂(AddCircle.haarAddCircle (T := (1 : ℝ))),
      f t k = fourierPairCoord k t := fun k ↦ by
    let ev : C₀(ℕ, ℝ) →L[ℝ] ℝ := ZeroAtInftyContinuousMap.evalCLM ℝ k
    have hev_eq : (fun t ↦ ev (f t)) = fun t ↦ f t k :=
      funext fun t ↦ ZeroAtInftyContinuousMap.evalCLM_apply ℝ k (f t)
    have hfk_int : Integrable (fun t ↦ f t k) (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
      hev_eq ▸ ev.integrable_comp hfint
    refine hfk_int.ae_eq_of_forall_setIntegral_eq (fun t ↦ f t k) (fourierPairCoord k)
      (integrable_fourierPairCoord k) fun s hs _ ↦ ?_
    have hcomm := ev.integral_comp_comm (hfint.integrableOn (s := s))
    have hrep := congrArg (fun g : C₀(ℕ, ℝ) ↦ g k) (hfrep s hs)
    rw [ZeroAtInftyContinuousMap.evalCLM_apply ℝ k] at hcomm
    rw [fourierPairMeasure_apply hs k] at hrep
    rw [← hev_eq]
    exact hcomm.trans hrep.symm
  obtain ⟨t, ht⟩ := (ae_all_iff.mpr hae_coord).exists
  have ht0 : Tendsto (fun k ↦ fourierPairCoord k t) atTop (𝓝 0) :=
    (Nat.cofinite_eq_atTop ▸ (f t).tendsto_cofinite).congr fun k ↦ ht k
  have hev : Tendsto (fun n : ℕ ↦ fourierPairCoord (2 * n) t) atTop (𝓝 0) :=
    ht0.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩)
  have hod : Tendsto (fun n : ℕ ↦ fourierPairCoord (2 * n + 1) t) atTop (𝓝 0) :=
    ht0.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩)
  have hsq_zero : Tendsto
      (fun n : ℕ ↦ (fourierPairCoord (2 * n) t) ^ 2 + (fourierPairCoord (2 * n + 1) t) ^ 2)
      atTop (𝓝 0) := by
    simpa using (hev.pow 2).add (hod.pow 2)
  have hsq_one : ∀ n : ℕ,
      (fourierPairCoord (2 * n) t) ^ 2 + (fourierPairCoord (2 * n + 1) t) ^ 2 = 1 := fun n ↦ by
    have h1 : Even (2 * n) := ⟨n, by ring⟩
    have h2 : ¬ Even (2 * n + 1) := by simp [Nat.not_even_bit1]
    have hd1 : (2 * n) / 2 = n := by omega
    have hd2 : (2 * n + 1) / 2 = n := by omega
    simp only [fourierPairCoord, h1, ↓reduceIte, h2, hd1, hd2]
    have hnorm : ‖(_root_.fourier (T := (1 : ℝ)) (-(n : ℤ)) t : ℂ)‖ = 1 := by
      rw [_root_.fourier_apply, Circle.norm_coe]
    calc (_root_.fourier (T := (1 : ℝ)) (-(n : ℤ)) t).re ^ 2 +
          (_root_.fourier (T := (1 : ℝ)) (-(n : ℤ)) t).im ^ 2
        = Complex.normSq (_root_.fourier (T := (1 : ℝ)) (-(n : ℤ)) t : ℂ) := by
          rw [Complex.normSq_apply]; ring
      _ = ‖(_root_.fourier (T := (1 : ℝ)) (-(n : ℤ)) t : ℂ)‖ ^ 2 :=
          Complex.normSq_eq_norm_sq _
      _ = 1 := by rw [hnorm, one_pow]
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hsq_zero
    ((tendsto_const_nhds (x := (1 : ℝ))).congr fun n ↦ (hsq_one n).symm)
  exact zero_ne_one h01

private theorem hasRadonNikodymProperty_of_continuousLinearEquiv {A : Type u} {B : Type v}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (e : A ≃L[ℝ] B) (hA : HasRadonNikodymProperty A) :
    HasRadonNikodymProperty B := by
  intro Ω _ μ _ G hca hbv hac
  obtain ⟨f, hfint, hfrep⟩ := hA Ω μ (fun s ↦ e.symm (G s))
    (hca.comp_continuousLinearMap e.symm.toContinuousLinearMap)
    (hbv.comp_continuousLinearMap e.symm.toContinuousLinearMap)
    fun s hs hμs ↦ by simp [hac s hs hμs]
  refine ⟨fun ω ↦ e (f ω), e.toContinuousLinearMap.integrable_comp hfint, fun s hs ↦ ?_⟩
  rw [e.integral_comp_comm, ← hfrep s hs, e.apply_symm_apply]

/-- Continuous linear equivalences preserve the Radon–Nikodym property across universes. -/
theorem ContinuousLinearEquiv.hasRadonNikodymProperty_iff {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (e : E ≃L[ℝ] F) :
    HasRadonNikodymProperty E ↔ HasRadonNikodymProperty F :=
  ⟨hasRadonNikodymProperty_of_continuousLinearEquiv e,
    hasRadonNikodymProperty_of_continuousLinearEquiv e.symm⟩

/-- Linear isometric equivalences preserve the Radon–Nikodym property across universes. -/
theorem LinearIsometryEquiv.hasRadonNikodymProperty_iff {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℝ] F) :
    HasRadonNikodymProperty E ↔ HasRadonNikodymProperty F :=
  ContinuousLinearEquiv.hasRadonNikodymProperty_iff e.toContinuousLinearEquiv

/-! ### Section 3: Slices, Denting Points, and Strongly Exposed Points -/

section SliceAndDenting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **slice** of `C : Set E` determined by a continuous linear functional `f : StrongDual ℝ E`
and a width `α : ℝ`: the set `{x ∈ C | BddAbove (f '' C) ∧ sSup (f '' C) - α < f x}`. Guarding
with `BddAbove (f '' C)` prevents a spurious slice when `f` is unbounded above on `C`. -/
@[expose] def slice (C : Set E) (f : StrongDual ℝ E) (α : ℝ) : Set E :=
  { x ∈ C | BddAbove (f '' C) ∧ sSup (f '' C) - α < f x }

/-- Definitional unfolding of `PaperLib.BanachRadonNikodym.slice`. -/
theorem slice_def (C : Set E) (f : StrongDual ℝ E) (α : ℝ) :
    slice C f α = { x ∈ C | BddAbove (f '' C) ∧ sSup (f '' C) - α < f x } :=
  rfl

/-- Membership characterization for `PaperLib.BanachRadonNikodym.slice`. -/
@[grind =]
theorem mem_slice_iff {C : Set E} {f : StrongDual ℝ E} {α : ℝ} {x : E} :
    x ∈ slice C f α ↔ x ∈ C ∧ BddAbove (f '' C) ∧ sSup (f '' C) - α < f x :=
  Iff.rfl

/-- Every slice of `C` is a subset of `C`. -/
theorem slice_subset {C : Set E} {f : StrongDual ℝ E} {α : ℝ} : slice C f α ⊆ C :=
  fun _ hx ↦ hx.1

/-- Any slice of the empty set is empty. -/
@[simp]
theorem slice_empty (f : StrongDual ℝ E) (α : ℝ) : slice (∅ : Set E) f α = ∅ :=
  subset_empty_iff.mp slice_subset

/-- Increasing `α` enlarges the slice `PaperLib.BanachRadonNikodym.slice C f α`. -/
theorem slice_mono_alpha {C : Set E} {f : StrongDual ℝ E} {α β : ℝ} (hαβ : α ≤ β) :
    slice C f α ⊆ slice C f β := fun _ ⟨hxC, hbdd, hlt⟩ ↦
  ⟨hxC, hbdd, by linarith⟩

/-- For a bounded set `C`, membership in `PaperLib.BanachRadonNikodym.slice C f α` simplifies
without the `BddAbove` guard. -/
theorem mem_slice_iff_of_isBounded {C : Set E} (hC : Bornology.IsBounded C)
    {f : StrongDual ℝ E} {α : ℝ} {x : E} :
    x ∈ slice C f α ↔ x ∈ C ∧ sSup (f '' C) - α < f x := by
  have hbdd : BddAbove (f '' C) := (f.lipschitzWith.isBounded_image hC).bddAbove
  simp only [mem_slice_iff, hbdd, true_and]

/-- Any slice of a nonempty bounded set with `0 < α` is nonempty. -/
theorem slice_nonempty_of_isBounded {C : Set E} (hCne : C.Nonempty) (hC : Bornology.IsBounded C)
    (f : StrongDual ℝ E) {α : ℝ} (hα : 0 < α) :
    (slice C f α).Nonempty := by
  have hbdd : BddAbove (f '' C) := (f.lipschitzWith.isBounded_image hC).bddAbove
  obtain ⟨y, hyC, hy⟩ := exists_lt_of_lt_csSup (hCne.image f) (sub_lt_self (sSup (f '' C)) hα)
  obtain ⟨x, hxC, rfl⟩ := hyC
  exact ⟨x, hxC, hbdd, hy⟩

/-- Continuous linear equivalences transport slices via the dual pullback. -/
theorem image_slice_continuousLinearEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (C : Set E) (f : StrongDual ℝ E) (α : ℝ) :
    e '' slice C f α = slice (e '' C) (f.comp e.symm.toContinuousLinearMap) α := by
  have himg : (f.comp e.symm.toContinuousLinearMap) '' (e '' C) = f '' C := by
    ext r
    simp only [mem_image, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by simp⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [mem_slice_iff, himg]

/-- A point `x ∈ C` is a **denting point** of `C` if for every `ε > 0`, `x` does not belong to
the closed convex hull of `C \ Metric.ball x ε`. -/
@[expose] def dentingPoints (C : Set E) : Set E :=
  { x ∈ C | ∀ ε > 0, x ∉ closure (convexHull ℝ (C \ Metric.ball x ε)) }

/-- Definitional unfolding of `PaperLib.BanachRadonNikodym.dentingPoints`. -/
theorem dentingPoints_def (C : Set E) :
    dentingPoints C =
      { x ∈ C | ∀ ε > 0, x ∉ closure (convexHull ℝ (C \ Metric.ball x ε)) } :=
  rfl

/-- Membership characterization for `PaperLib.BanachRadonNikodym.dentingPoints`. -/
@[grind =]
theorem mem_dentingPoints_iff {C : Set E} {x : E} :
    x ∈ dentingPoints C ↔
      x ∈ C ∧ ∀ ε > 0, x ∉ closure (convexHull ℝ (C \ Metric.ball x ε)) :=
  Iff.rfl

/-- Every denting point of `C` belongs to `C`. -/
theorem dentingPoints_subset {C : Set E} : dentingPoints C ⊆ C := fun _ hx ↦ hx.1

/-- The empty set has no denting points. -/
@[simp]
theorem dentingPoints_empty : dentingPoints (∅ : Set E) = ∅ :=
  subset_empty_iff.mp dentingPoints_subset

/-- Slice characterization of denting points: `x ∈ C` is a denting point of `C` if and only if
every `ε`-ball around `x` contains a slice of `C` containing `x`. -/
theorem mem_dentingPoints_iff_exists_slice {C : Set E} {x : E} :
    x ∈ dentingPoints C ↔
      x ∈ C ∧ ∀ ε > 0, ∃ (f : StrongDual ℝ E) (α : ℝ),
        0 < α ∧ x ∈ slice C f α ∧ slice C f α ⊆ Metric.ball x ε := by
  refine ⟨fun ⟨hxC, hdent⟩ ↦ ⟨hxC, fun ε hε ↦ ?_⟩, fun ⟨hxC, hslice⟩ ↦ ⟨hxC, fun ε hε ↦ ?_⟩⟩
  · by_cases hrem : (C \ Metric.ball x ε).Nonempty
    · have hnot := hdent ε hε
      obtain ⟨f, u, hfu, hux⟩ := geometric_hahn_banach_closed_point
        (convex_convexHull ℝ _).closure isClosed_closure hnot
      have hbdd : BddAbove (f '' C) := by
        refine ⟨max u (f x + ‖f‖ * ε), ?_⟩
        rintro _ ⟨y, hyC, rfl⟩
        by_cases hyball : y ∈ Metric.ball x ε
        · have hdist : ‖y - x‖ < ε := by simpa [dist_eq_norm] using hyball
          calc f y = f x + f (y - x) := by simp
            _ ≤ f x + ‖f‖ * ‖y - x‖ := by
                linarith [Real.le_norm_self (f (y - x)), f.le_opNorm (y - x)]
            _ ≤ f x + ‖f‖ * ε := by gcongr
            _ ≤ max u (f x + ‖f‖ * ε) := le_max_right _ _
        · have hycl : y ∈ closure (convexHull ℝ (C \ Metric.ball x ε)) :=
            subset_closure (subset_convexHull ℝ _ ⟨hyC, hyball⟩)
          exact (hfu y hycl).le.trans (le_max_left _ _)
      have hxle : f x ≤ sSup (f '' C) := le_csSup hbdd (mem_image_of_mem f hxC)
      refine ⟨f, sSup (f '' C) - u, sub_pos.mpr (hux.trans_le hxle), ?_, ?_⟩
      · exact ⟨hxC, hbdd, by linarith⟩
      · intro y ⟨hyC, _, hygt⟩
        by_contra hyball
        have hycl : y ∈ closure (convexHull ℝ (C \ Metric.ball x ε)) :=
          subset_closure (subset_convexHull ℝ _ ⟨hyC, hyball⟩)
        linarith [hfu y hycl]
    · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hrem
      have hbdd : BddAbove ((0 : StrongDual ℝ E) '' C) :=
        ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩
      have hsup0 : sSup ((0 : StrongDual ℝ E) '' C) = 0 :=
        le_antisymm (csSup_le ⟨0, x, hxC, rfl⟩ (by rintro _ ⟨_, _, rfl⟩; simp))
          (le_csSup hbdd ⟨x, hxC, rfl⟩)
      refine ⟨0, 1, zero_lt_one, ⟨hxC, hbdd, ?_⟩, slice_subset.trans hrem⟩
      rw [hsup0]
      simp
  · obtain ⟨f, α, -, hxslice, hsub⟩ := hslice ε hε
    have hsub_half : C \ Metric.ball x ε ⊆ { y | f y ≤ sSup (f '' C) - α } := by
      intro y ⟨hyC, hyball⟩
      by_contra hlt
      exact hyball (hsub ⟨hyC, hxslice.2.1, not_le.mp hlt⟩)
    have hclosed : IsClosed { y : E | f y ≤ sSup (f '' C) - α } :=
      isClosed_Iic.preimage f.continuous
    have hconv : Convex ℝ { y : E | f y ≤ sSup (f '' C) - α } :=
      (convex_Iic _).linear_preimage f.toLinearMap
    have hcl_sub : closure (convexHull ℝ (C \ Metric.ball x ε)) ⊆
        { y | f y ≤ sSup (f '' C) - α } :=
      closure_minimal (convexHull_min hsub_half hconv) hclosed
    intro hmem
    have hle := hcl_sub hmem
    change f x ≤ sSup (f '' C) - α at hle
    linarith [hxslice.2.2]

/-- Bounded-diameter slice characterization of denting points. -/
theorem mem_dentingPoints_iff_exists_slice_diam {C : Set E} {x : E} :
    x ∈ dentingPoints C ↔
      x ∈ C ∧ ∀ ε > 0, ∃ (f : StrongDual ℝ E) (α : ℝ),
        0 < α ∧ x ∈ slice C f α ∧
        Bornology.IsBounded (slice C f α) ∧ Metric.diam (slice C f α) < ε := by
  rw [mem_dentingPoints_iff_exists_slice]
  refine and_congr_right fun _ ↦ ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨f, α, hα, hx, hsub⟩ := h (ε / 3) (by positivity)
    refine ⟨f, α, hα, hx, isBounded_ball.subset hsub, ?_⟩
    have hdiam : Metric.diam (slice C f α) ≤ 2 * (ε / 3) :=
      Metric.diam_le_of_forall_dist_le (by positivity) fun y hy z hz ↦ by
        calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
          _ ≤ ε / 3 + ε / 3 := by
              gcongr
              · exact (Metric.mem_ball.mp (hsub hy)).le
              · exact (Metric.mem_ball'.mp (hsub hz)).le
          _ = 2 * (ε / 3) := by ring
    linarith
  · obtain ⟨f, α, hα, hx, hbdd, hdiam⟩ := h ε hε
    refine ⟨f, α, hα, hx, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball]
    exact (Metric.dist_le_diam_of_mem hbdd hy hx).trans_lt hdiam

/-- For a bounded set `C`, a point `x ∈ C` is a denting point if and only if `x` lies in slices
of arbitrarily small positive diameter. -/
theorem mem_dentingPoints_iff_exists_slice_diam_of_isBounded {C : Set E}
    (hC : Bornology.IsBounded C) {x : E} :
    x ∈ dentingPoints C ↔
      x ∈ C ∧ ∀ ε > 0, ∃ (f : StrongDual ℝ E) (α : ℝ),
        0 < α ∧ x ∈ slice C f α ∧ Metric.diam (slice C f α) < ε := by
  rw [mem_dentingPoints_iff_exists_slice_diam]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ exists₂_congr fun _ _ ↦
    ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩, fun ⟨h1, h2, h4⟩ ↦ ⟨h1, h2, hC.subset slice_subset, h4⟩⟩

/-- Every denting point of `C` is an extreme point of `C`. -/
theorem dentingPoints_subset_extremePoints {C : Set E} :
    dentingPoints C ⊆ C.extremePoints ℝ := by
  intro x ⟨hxC, hdent⟩
  rw [mem_extremePoints_iff_left]
  refine ⟨hxC, fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  by_contra hne
  have hy₂_ne : y₂ ≠ x := by
    intro hy₂x
    subst hy₂x
    have heq : a • (y₁ - y₂) = 0 := by
      have hcomb' : a • y₁ + b • y₂ = (a + b) • y₂ := by rw [hab, one_smul, hcomb]
      rw [add_smul] at hcomb'
      have h1 : a • y₁ = a • y₂ := add_right_cancel hcomb'
      rw [smul_sub, h1, sub_self]
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_left ha.ne'))
  let ε : ℝ := min (dist y₁ x) (dist y₂ x)
  have hε : 0 < ε := lt_min (dist_pos.mpr hne) (dist_pos.mpr hy₂_ne)
  have hy₁_mem : y₁ ∈ C \ Metric.ball x ε :=
    ⟨hy₁, fun h ↦ (min_le_left _ _).not_gt (Metric.mem_ball.mp h)⟩
  have hy₂_mem : y₂ ∈ C \ Metric.ball x ε :=
    ⟨hy₂, fun h ↦ (min_le_right _ _).not_gt (Metric.mem_ball.mp h)⟩
  have hx_hull : x ∈ convexHull ℝ (C \ Metric.ball x ε) := by
    nth_rw 2 [← hcomb]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hy₁_mem)
      (subset_convexHull ℝ _ hy₂_mem) ha.le hb.le hab
  exact hdent ε hε (subset_closure hx_hull)

private theorem image_dentingPoints_subset {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (φ : E₁ ≃L[ℝ] E₂) (S : Set E₁) :
    φ '' dentingPoints S ⊆ dentingPoints (φ '' S) := by
  rintro _ ⟨x, ⟨hxS, hdent⟩, rfl⟩
  refine ⟨⟨x, hxS, rfl⟩, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp φ.continuous.continuousAt ε hε
  have hsub : (φ '' S) \ Metric.ball (φ x) ε ⊆ φ '' (S \ Metric.ball x δ) := by
    rintro _ ⟨⟨z, hzS, rfl⟩, hzball⟩
    exact ⟨z, ⟨hzS, fun hzδ ↦ hzball (Metric.mem_ball.mpr (hball (Metric.mem_ball.mp hzδ)))⟩, rfl⟩
  have himg_cl : φ '' closure (convexHull ℝ (S \ Metric.ball x δ)) =
      closure (φ '' convexHull ℝ (S \ Metric.ball x δ)) :=
    φ.toHomeomorph.image_closure _
  have himg_hull : φ '' convexHull ℝ (S \ Metric.ball x δ) =
      convexHull ℝ (φ '' (S \ Metric.ball x δ)) :=
    φ.toLinearMap.image_convexHull _
  have hcl : closure (convexHull ℝ ((φ '' S) \ Metric.ball (φ x) ε)) ⊆
      φ '' closure (convexHull ℝ (S \ Metric.ball x δ)) := by
    rw [himg_cl, himg_hull]
    exact closure_mono (convexHull_mono hsub)
  intro hmem
  obtain ⟨w, hwcl, hw⟩ := hcl hmem
  exact hdent δ hδ ((φ.injective hw).symm ▸ hwcl)

/-- Continuous linear equivalences preserve denting points. -/
theorem image_dentingPoints_continuousLinearEquiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (C : Set E) :
    e '' dentingPoints C = dentingPoints (e '' C) := by
  refine subset_antisymm (image_dentingPoints_subset e C) ?_
  intro y hy
  have hback := image_dentingPoints_subset e.symm (e '' C) ⟨y, hy, rfl⟩
  have himg : e.symm '' (e '' C) = C := by ext z; simp
  rw [himg] at hback
  exact ⟨e.symm y, hback, e.apply_symm_apply y⟩

end SliceAndDenting

section StronglyExposed

variable (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [TopologicalSpace 𝕜]
  [AddCommMonoid E] [TopologicalSpace E] [Module 𝕜 E]

/-- The set of **strongly exposed points** of `A : Set E`: points `x ∈ A` admitting a continuous
linear functional `l : StrongDual 𝕜 E` attaining its maximum on `A` at `x` such that every
sequence `y : ℕ → A` with `l (y n) → l x` converges to `x`. -/
@[expose] def stronglyExposedPoints (A : Set E) : Set E :=
  { x ∈ A | ∃ l : StrongDual 𝕜 E, (∀ y ∈ A, l y ≤ l x) ∧
    ∀ y : ℕ → E, (∀ n, y n ∈ A) →
      Tendsto (fun n ↦ l (y n)) atTop (𝓝 (l x)) → Tendsto y atTop (𝓝 x) }

/-- Definitional unfolding of `PaperLib.BanachRadonNikodym.stronglyExposedPoints`. -/
theorem stronglyExposedPoints_def (A : Set E) :
    stronglyExposedPoints 𝕜 A =
      { x ∈ A | ∃ l : StrongDual 𝕜 E, (∀ y ∈ A, l y ≤ l x) ∧
        ∀ y : ℕ → E, (∀ n, y n ∈ A) →
          Tendsto (fun n ↦ l (y n)) atTop (𝓝 (l x)) → Tendsto y atTop (𝓝 x) } :=
  rfl

/-- Membership characterization for `PaperLib.BanachRadonNikodym.stronglyExposedPoints`. -/
@[grind =]
theorem mem_stronglyExposedPoints_iff {A : Set E} {x : E} :
    x ∈ stronglyExposedPoints 𝕜 A ↔
      x ∈ A ∧ ∃ l : StrongDual 𝕜 E, (∀ y ∈ A, l y ≤ l x) ∧
        ∀ y : ℕ → E, (∀ n, y n ∈ A) →
          Tendsto (fun n ↦ l (y n)) atTop (𝓝 (l x)) → Tendsto y atTop (𝓝 x) :=
  Iff.rfl

/-- Every strongly exposed point of `A` belongs to `A`. -/
theorem stronglyExposedPoints_subset {A : Set E} : stronglyExposedPoints 𝕜 A ⊆ A :=
  fun _ hx ↦ hx.1

/-- The empty set has no strongly exposed points. -/
@[simp]
theorem stronglyExposedPoints_empty : stronglyExposedPoints 𝕜 (∅ : Set E) = ∅ :=
  subset_empty_iff.mp (stronglyExposedPoints_subset 𝕜)

end StronglyExposed

section StronglyExposedOrder

/-- In a `T1Space`, every strongly exposed point is an exposed point. -/
theorem stronglyExposedPoints_subset_exposedPoints (𝕜 : Type*) {E : Type*}
    [TopologicalSpace 𝕜] [Ring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [TopologicalSpace E]
    [T1Space E] [Module 𝕜 E] {A : Set E} :
    stronglyExposedPoints 𝕜 A ⊆ A.exposedPoints 𝕜 := by
  intro x ⟨hxA, l, hmax, hseq⟩
  refine ⟨hxA, l, fun y hyA ↦ ⟨hmax y hyA, fun hge ↦ ?_⟩⟩
  have hconst : Tendsto (fun _ : ℕ ↦ l y) atTop (𝓝 (l x)) := by
    rw [le_antisymm (hmax y hyA) hge]
    exact tendsto_const_nhds
  exact tendsto_const_nhds_iff.mp (hseq (fun _ ↦ y) (fun _ ↦ hyA) hconst)

/-- In a `T1Space` over a linearly ordered ring, every strongly exposed point is an extreme
point. -/
theorem stronglyExposedPoints_subset_extremePoints (𝕜 : Type*) {E : Type*}
    [TopologicalSpace 𝕜] [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommMonoid E] [TopologicalSpace E] [T1Space E] [Module 𝕜 E] {A : Set E} :
    stronglyExposedPoints 𝕜 A ⊆ A.extremePoints 𝕜 :=
  (stronglyExposedPoints_subset_exposedPoints 𝕜).trans exposedPoints_subset_extremePoints

end StronglyExposedOrder

section StronglyExposedNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Slice characterization of strongly exposed points in real normed spaces: `x ∈ C` is strongly
exposed iff some `l : StrongDual ℝ E` attains its maximum on `C` at `x` and determines
arbitrarily small slices around `x`. -/
theorem mem_stronglyExposedPoints_iff_slice {C : Set E} {x : E} :
    x ∈ stronglyExposedPoints ℝ C ↔
      x ∈ C ∧ ∃ l : StrongDual ℝ E, (∀ y ∈ C, l y ≤ l x) ∧
        ∀ ε > 0, ∃ α > 0, slice C l α ⊆ Metric.ball x ε := by
  refine ⟨fun ⟨hxC, l, hmax, hseq⟩ ↦ ⟨hxC, l, hmax, fun ε hε ↦ ?_⟩,
    fun ⟨hxC, l, hmax, hslice⟩ ↦ ⟨hxC, l, hmax, fun y hyC hlim ↦ ?_⟩⟩
  · have hbdd : BddAbove (l '' C) := ⟨l x, by rintro _ ⟨y, hy, rfl⟩; exact hmax y hy⟩
    have hsup : sSup (l '' C) = l x :=
      le_antisymm (csSup_le ⟨l x, x, hxC, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hmax y hy))
        (le_csSup hbdd ⟨x, hxC, rfl⟩)
    by_contra hnot
    push Not at hnot
    have hchoice : ∀ n : ℕ, ∃ y ∈ slice C l (1 / ((n : ℝ) + 1)), y ∉ Metric.ball x ε :=
      fun n ↦ Set.not_subset.mp (hnot (1 / ((n : ℝ) + 1)) (by positivity))
    choose y hy_slice hy_not using hchoice
    have hyC : ∀ n, y n ∈ C := fun n ↦ (hy_slice n).1
    have hyl_lim : Tendsto (fun n ↦ l (y n)) atTop (𝓝 (l x)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : l (y n) ≤ l x := hmax (y n) (hyC n)
      have h2 : l x - 1 / ((n : ℝ) + 1) < l (y n) := by
        simpa [hsup] using (hy_slice n).2.2
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
      linarith
    have hyx := hseq y hyC hyl_lim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hyx ε hε
    exact hy_not N (Metric.mem_ball.mpr (hN N le_rfl))
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨α, hα, hsub⟩ := hslice ε hε
    have hbdd : BddAbove (l '' C) := ⟨l x, by rintro _ ⟨z, hz, rfl⟩; exact hmax z hz⟩
    have hsup : sSup (l '' C) = l x :=
      le_antisymm (csSup_le ⟨l x, x, hxC, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hmax z hz))
        (le_csSup hbdd ⟨x, hxC, rfl⟩)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim α hα
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist : |l (y n) - l x| < α := hN n hn
    have hlt : l x - α < l (y n) := (abs_lt.mp hdist).1 |> fun h ↦ by linarith
    exact Metric.mem_ball.mp (hsub ⟨hyC n, hbdd, by simpa [hsup]⟩)

/-- Every strongly exposed point of `C` is a denting point of `C`. -/
theorem stronglyExposedPoints_subset_dentingPoints {C : Set E} :
    stronglyExposedPoints ℝ C ⊆ dentingPoints C := by
  intro x hx
  rw [mem_stronglyExposedPoints_iff_slice] at hx
  rcases hx with ⟨hxC, l, hmax, hslice⟩
  rw [mem_dentingPoints_iff_exists_slice]
  refine ⟨hxC, fun ε hε ↦ ?_⟩
  obtain ⟨α, hα, hsub⟩ := hslice ε hε
  have hbdd : BddAbove (l '' C) := ⟨l x, by rintro _ ⟨z, hz, rfl⟩; exact hmax z hz⟩
  have hsup : sSup (l '' C) = l x :=
    le_antisymm (csSup_le ⟨l x, x, hxC, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hmax z hz))
      (le_csSup hbdd ⟨x, hxC, rfl⟩)
  exact ⟨l, α, hα, ⟨hxC, hbdd, by rw [hsup]; linarith⟩, hsub⟩

private theorem image_stronglyExposedPoints_subset {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (φ : E₁ ≃L[ℝ] E₂) (S : Set E₁) :
    φ '' stronglyExposedPoints ℝ S ⊆ stronglyExposedPoints ℝ (φ '' S) := by
  rintro _ ⟨x, ⟨hxS, l, hmax, hseq⟩, rfl⟩
  refine ⟨⟨x, hxS, rfl⟩, l.comp φ.symm.toContinuousLinearMap, ?_, ?_⟩
  · rintro _ ⟨z, hzS, rfl⟩
    simpa using hmax z hzS
  · intro y hyS hlim
    have hpre : ∀ n, φ.symm (y n) ∈ S := fun n ↦ by
      obtain ⟨z, hzS, hzy⟩ := hyS n
      simpa [← hzy] using hzS
    have hlim' : Tendsto (fun n ↦ l (φ.symm (y n))) atTop (𝓝 (l x)) := by simpa using hlim
    simpa [Function.comp_def] using
      φ.continuous.continuousAt.tendsto.comp (hseq (fun n ↦ φ.symm (y n)) hpre hlim')

/-- Continuous linear equivalences preserve strongly exposed points. -/
theorem image_stronglyExposedPoints_continuousLinearEquiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (C : Set E) :
    e '' stronglyExposedPoints ℝ C = stronglyExposedPoints ℝ (e '' C) := by
  refine subset_antisymm (image_stronglyExposedPoints_subset e C) ?_
  intro y hy
  have hback := image_stronglyExposedPoints_subset e.symm (e '' C) ⟨y, hy, rfl⟩
  have himg : e.symm '' (e '' C) = C := by ext z; simp
  rw [himg] at hback
  exact ⟨e.symm y, hback, e.apply_symm_apply y⟩

end StronglyExposedNormed

section SeparationWitnesses

private def roundedSquare : Set (ℝ × ℝ) :=
  { p | min p.1 0 ^ 2 + p.2 ^ 2 ≤ 1 ∧ p.1 ≤ 1 }

private theorem convex_roundedSquare : Convex ℝ roundedSquare := by
  intro a ⟨ha1, ha2⟩ b ⟨hb1, hb2⟩ t s ht hs hts
  have hmin_le : t * min a.1 0 + s * min b.1 0 ≤ min (t • a + s • b).1 0 := by
    refine le_min ?_ ?_
    · change t * min a.1 0 + s * min b.1 0 ≤ t * a.1 + s * b.1
      nlinarith [min_le_left a.1 0, min_le_left b.1 0]
    · nlinarith [min_le_right a.1 0, min_le_right b.1 0]
  have hmin_nonpos : min (t • a + s • b).1 0 ≤ 0 := min_le_right _ _
  have hsq1 : min (t • a + s • b).1 0 ^ 2 ≤ (t * min a.1 0 + s * min b.1 0) ^ 2 := by
    nlinarith
  have hconvex_sq : (t * min a.1 0 + s * min b.1 0) ^ 2 + (t * a.2 + s * b.2) ^ 2 ≤
      t * (min a.1 0 ^ 2 + a.2 ^ 2) + s * (min b.1 0 ^ 2 + b.2 ^ 2) := by
    have hdiff : t * (min a.1 0 ^ 2 + a.2 ^ 2) + s * (min b.1 0 ^ 2 + b.2 ^ 2) -
        ((t * min a.1 0 + s * min b.1 0) ^ 2 + (t * a.2 + s * b.2) ^ 2) =
        t * s * ((min a.1 0 - min b.1 0) ^ 2 + (a.2 - b.2) ^ 2) := by
      have hs' : s = 1 - t := by linarith
      rw [hs']
      ring
    nlinarith [mul_nonneg (mul_nonneg ht hs)
      (add_nonneg (sq_nonneg (min a.1 0 - min b.1 0)) (sq_nonneg (a.2 - b.2)))]
  refine ⟨?_, by change t * a.1 + s * b.1 ≤ 1; nlinarith⟩
  change min (t • a + s • b).1 0 ^ 2 + (t * a.2 + s * b.2) ^ 2 ≤ 1
  nlinarith

private theorem isCompact_roundedSquare : IsCompact roundedSquare := by
  have hclosed : IsClosed roundedSquare :=
    (isClosed_Iic.preimage (((continuous_fst.min continuous_const).pow 2).add
      (continuous_snd.pow 2))).inter (isClosed_Iic.preimage continuous_fst)
  have hsub : roundedSquare ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 := fun p ⟨hp1, hp2⟩ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hp1' : min p.1 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.2]
    have hmin_ge : -1 ≤ min p.1 0 := by nlinarith [hp1']
    have hp2' : p.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (min p.1 0)]
    refine max_le (abs_le.mpr ⟨by linarith [min_le_left p.1 0], hp2⟩)
      (abs_le.mpr ⟨by nlinarith [hp2'], by nlinarith [hp2']⟩)
  exact (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset hclosed hsub

/-- Separation witness in `ℝ × ℝ`: the rounded square admits a point `(0, 1)` which is both
extreme and denting, yet not exposed (hence not strongly exposed). -/
theorem exists_mem_extremePoints_and_dentingPoints_and_notMem_exposedPoints :
    ∃ (C : Set (ℝ × ℝ)) (x : ℝ × ℝ), Convex ℝ C ∧ IsCompact C ∧
      x ∈ C.extremePoints ℝ ∧ x ∈ dentingPoints C ∧ x ∉ C.exposedPoints ℝ := by
  have hx_mem : ((0 : ℝ), (1 : ℝ)) ∈ roundedSquare := ⟨by norm_num, by norm_num⟩
  have hx_ext : ((0 : ℝ), (1 : ℝ)) ∈ roundedSquare.extremePoints ℝ := by
    rw [mem_extremePoints_iff_left]
    refine ⟨hx_mem, fun y₁ ⟨hy₁1, _⟩ y₂ ⟨hy₂1, _⟩ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hy₁2_le : y₁.2 ≤ 1 := by nlinarith [sq_nonneg (min y₁.1 0)]
    have hy₂2_le : y₂.2 ≤ 1 := by nlinarith [sq_nonneg (min y₂.1 0)]
    have hsnd : a * y₁.2 + b * y₂.2 = 1 := by simpa using congrArg Prod.snd hcomb
    have hy₁2 : y₁.2 = 1 := by nlinarith
    have hy₂2 : y₂.2 = 1 := by nlinarith
    have hy₁m : min y₁.1 0 = 0 := by nlinarith [sq_nonneg (min y₁.1 0)]
    have hy₂m : min y₂.1 0 = 0 := by nlinarith [sq_nonneg (min y₂.1 0)]
    have hfst : a * y₁.1 + b * y₂.1 = 0 := by simpa using congrArg Prod.fst hcomb
    have hy₁1_eq : y₁.1 = 0 := by nlinarith [min_le_left y₁.1 0, min_le_left y₂.1 0]
    exact Prod.ext hy₁1_eq hy₁2
  have hx_dent : ((0 : ℝ), (1 : ℝ)) ∈ dentingPoints roundedSquare := by
    refine ⟨hx_mem, fun ε hε ↦ ?_⟩
    let r : ℝ := min ε 1
    have hr_pos : 0 < r := lt_min hε zero_lt_one
    have hr_le_one : r ≤ 1 := min_le_right _ _
    have hr_le_eps : r ≤ ε := min_le_left _ _
    let f : StrongDual ℝ (ℝ × ℝ) :=
      (-(r ^ 2 / 8)) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
    have hf_apply : ∀ p : ℝ × ℝ, f p = -(r ^ 2 / 8) * p.1 + p.2 := fun _ ↦ rfl
    have hsep : ∀ p ∈ roundedSquare \ Metric.ball ((0 : ℝ), (1 : ℝ)) ε, f p ≤ 1 - r ^ 3 / 8 := by
      rintro p ⟨⟨hpsq, hp_le⟩, hpball⟩
      rw [hf_apply]
      have hdist : ε ≤ max |p.1| |p.2 - 1| := by
        rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, not_lt] at hpball
        simpa using hpball
      have hp2_le1 : p.2 ≤ 1 := by nlinarith [sq_nonneg (min p.1 0)]
      by_cases hpx : r ≤ p.1
      · nlinarith [pow_nonneg hr_pos.le 2]
      · have hpx_lt : p.1 < r := lt_of_not_ge hpx
        by_cases hpx_neg : -r < p.1
        · have hpx_abs : |p.1| < ε := (abs_lt.mpr ⟨hpx_neg, hpx_lt⟩).trans_le hr_le_eps
          have hpy_abs : ε ≤ |p.2 - 1| := (le_max_iff.mp hdist).resolve_left (not_le.mpr hpx_abs)
          have hp2_le : p.2 ≤ 1 - r := by
            rw [abs_of_nonpos (sub_nonpos.mpr hp2_le1)] at hpy_abs
            linarith
          have h1 : -(r ^ 2 / 8) * p.1 + p.2 ≤ (r ^ 2 / 8) * r + (1 - r) := by nlinarith
          have h2 : (r ^ 2 / 8) * r + (1 - r) ≤ 1 - r ^ 3 / 8 := by nlinarith
          exact h1.trans h2
        · have hpx_le : p.1 ≤ -r := le_of_not_gt hpx_neg
          have hmin : min p.1 0 = p.1 := min_eq_left (by linarith)
          rw [hmin] at hpsq
          by_cases hpy : p.2 ≤ 0
          · have hp1_ge : -1 ≤ p.1 := by nlinarith
            nlinarith [pow_nonneg hr_pos.le 2]
          · have hp2_le : p.2 ≤ 1 - p.1 ^ 2 / 2 := by
              have hsq : p.2 ^ 2 ≤ (1 - p.1 ^ 2 / 2) ^ 2 := by
                have h4 : 0 ≤ p.1 ^ 4 / 4 := by positivity
                nlinarith
              have hn : 0 ≤ 1 - p.1 ^ 2 / 2 := by nlinarith
              nlinarith [sq_le_sq.mp hsq, abs_of_pos (lt_of_not_ge hpy), abs_of_nonneg hn]
            have h1 : 0 ≤ (-p.1 - r) * (-p.1 / 2 - r ^ 2 / 8) :=
              mul_nonneg (by linarith) (by nlinarith)
            have h2 : r ^ 2 ≤ r := by nlinarith
            nlinarith [sq_nonneg r, h2]
    have hcl_sub : closure (convexHull ℝ (roundedSquare \ Metric.ball ((0 : ℝ), (1 : ℝ)) ε)) ⊆
        { p | f p ≤ 1 - r ^ 3 / 8 } :=
      closure_minimal (convexHull_min hsep ((convex_Iic _).linear_preimage f.toLinearMap))
        (isClosed_Iic.preimage f.continuous)
    intro hmem
    have hle := hcl_sub hmem
    change -(r ^ 2 / 8) * (0 : ℝ) + 1 ≤ 1 - r ^ 3 / 8 at hle
    exact (pow_pos hr_pos 3).not_ge (by linarith)
  have hx_not_exp : ((0 : ℝ), (1 : ℝ)) ∉ roundedSquare.exposedPoints ℝ := by
    rintro ⟨-, l, hl⟩
    let a : ℝ := l (1, 0)
    let b : ℝ := l (0, 1)
    have hl_eq : ∀ x y : ℝ, l (x, y) = a * x + b * y := fun x y ↦ by
      have hdecomp : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm a x,
        mul_comm b y]
    have h11 : (1, 1) ∈ roundedSquare := ⟨by simp, le_rfl⟩
    have ha_nonpos : a ≤ 0 := by
      have hle := (hl (1, 1) h11).1
      rw [hl_eq 1 1, hl_eq 0 1] at hle
      linarith
    have ha_nonneg : 0 ≤ a := by
      by_contra ha_lt
      push Not at ha_lt
      let t : ℝ := min 1 ((-a) / (2 * (|b| + 1)))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr ha_lt) (by positivity))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have hcurve : (-t, 1 - t ^ 2) ∈ roundedSquare := by
        refine ⟨?_, by linarith⟩
        have hmin : min (-t) 0 = -t := min_eq_left (by linarith)
        rw [hmin]
        have ht2 : t ^ 2 ≤ 1 := by nlinarith
        nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht2)]
      have hle := (hl (-t, 1 - t ^ 2) hcurve).1
      rw [hl_eq (-t) (1 - t ^ 2), hl_eq 0 1] at hle
      have hbt : -a ≤ b * t := (mul_le_mul_iff_left₀ ht_pos).mp (by nlinarith)
      have ht_bound : t ≤ (-a) / (2 * (|b| + 1)) := min_le_right _ _
      have hprod : |b| * t ≤ (-a) / 2 := by
        have hstep : |b| * ((-a) / (2 * (|b| + 1))) = (-a) / 2 * (|b| / (|b| + 1)) := by
          field_simp
        calc |b| * t ≤ |b| * ((-a) / (2 * (|b| + 1))) := by gcongr
          _ = (-a) / 2 * (|b| / (|b| + 1)) := hstep
          _ ≤ (-a) / 2 * 1 := by
              gcongr
              · linarith
              · exact (div_le_one (by positivity)).mpr (by linarith)
          _ = (-a) / 2 := mul_one _
      nlinarith [le_abs_self b, hbt]
    have ha0 : a = 0 := le_antisymm ha_nonpos ha_nonneg
    have hcontra := (hl (1, 1) h11).2 (by rw [hl_eq 0 1, hl_eq 1 1, ha0]; linarith)
    exact one_ne_zero (congrArg Prod.fst hcontra)
  exact ⟨roundedSquare, (0, 1), convex_roundedSquare, isCompact_roundedSquare,
    hx_ext, hx_dent, hx_not_exp⟩

private def lpTwoNonnegBall : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  { x | ‖x‖ ≤ 1 ∧ ∀ n, 0 ≤ x n }

private theorem summable_half_pow_mul (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * x n) := by
  refine Summable.of_norm_bounded ((summable_geometric_two.mul_left (1 / 2)).mul_right ‖x‖)
    fun n ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  have hxn : ‖x n‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by simp) x n
  calc (1 / 2 : ℝ) ^ (n + 1) * ‖x n‖
      ≤ (1 / 2 : ℝ) ^ (n + 1) * ‖x‖ := by gcongr
    _ = 1 / 2 * (1 / 2 : ℝ) ^ n * ‖x‖ := by ring

private noncomputable def lpTwoExposeFun : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ -∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * x n
      map_add' := fun x y ↦ by
        have hadd : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (x + y) n) =
            fun n ↦ (1 / 2 : ℝ) ^ (n + 1) * x n + (1 / 2 : ℝ) ^ (n + 1) * y n :=
          funext fun n ↦ by change (1 / 2 : ℝ) ^ (n + 1) * (x n + y n) = _; ring
        rw [hadd, (summable_half_pow_mul x).tsum_add (summable_half_pow_mul y), neg_add]
      map_smul' := fun c x ↦ by
        have hsmul : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (c • x) n) =
            fun n ↦ c * ((1 / 2 : ℝ) ^ (n + 1) * x n) :=
          funext fun n ↦ by change (1 / 2 : ℝ) ^ (n + 1) * (c * x n) = _; ring
        rw [hsmul, tsum_mul_left, RingHom.id_apply, smul_eq_mul, mul_neg] }
    1 fun x ↦ by
      change ‖-∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * x n‖ ≤ 1 * ‖x‖
      rw [norm_neg, one_mul]
      have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * ‖x‖) :=
        ((summable_geometric_two.mul_left (1 / 2)).mul_right ‖x‖).congr fun n ↦ by ring
      have hsum_val : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * ‖x‖ = ‖x‖ := by
        have hpow : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * ‖x‖) =
            fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * ‖x‖ := funext fun n ↦ by ring
        rw [hpow, tsum_mul_right, tsum_mul_left, tsum_geometric_two]
        norm_num
      calc ‖∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * x n‖
          ≤ ∑' n : ℕ, ‖(1 / 2 : ℝ) ^ (n + 1) * x n‖ :=
            norm_tsum_le_tsum_norm (summable_half_pow_mul x).norm
        _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * ‖x‖ := by
            refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_half_pow_mul x).norm hgeom
            rw [norm_mul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp) x n) (by positivity)
        _ = ‖x‖ := hsum_val

private theorem lpTwoExposeFun_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lpTwoExposeFun x = -∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * x n := rfl

/-- Separation witness in `ℓ²(ℕ, ℝ)`: on the nonnegative part of the closed unit ball, `0` is an
exposed point (hence an extreme point) that is neither a denting point nor a strongly exposed
point. -/
theorem exists_mem_exposedPoints_and_notMem_dentingPoints_lp_two :
    ∃ (C : Set (lp (fun _ : ℕ ↦ ℝ) 2)) (x : lp (fun _ : ℕ ↦ ℝ) 2),
      Convex ℝ C ∧ IsClosed C ∧ Bornology.IsBounded C ∧
      x ∈ C.exposedPoints ℝ ∧ x ∉ dentingPoints C ∧ x ∉ stronglyExposedPoints ℝ C := by
  have hC_conv : Convex ℝ lpTwoNonnegBall := by
    intro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
    refine ⟨?_, fun n ↦ add_nonneg (mul_nonneg ha (hx2 n)) (mul_nonneg hb (hy2 n))⟩
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  have hC_closed : IsClosed lpTwoNonnegBall := by
    have heq : lpTwoNonnegBall = Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ∩
        ⋂ n : ℕ, { x : lp (fun _ : ℕ ↦ ℝ) 2 | 0 ≤ x n } := by ext x; simp [lpTwoNonnegBall]
    rw [heq]
    exact isClosed_closedBall.inter
      (isClosed_iInter fun n ↦ isClosed_Ici.preimage (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous)
  have hC_bdd : Bornology.IsBounded lpTwoNonnegBall :=
    isBounded_closedBall.subset fun _ hx ↦ mem_closedBall_zero_iff.mpr hx.1
  have hx_exp : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ lpTwoNonnegBall.exposedPoints ℝ := by
    refine ⟨⟨by simp, fun _ ↦ le_rfl⟩, lpTwoExposeFun, fun y hy ↦ ⟨?_, fun hge ↦ ?_⟩⟩
    · rw [lpTwoExposeFun_apply, map_zero, neg_nonpos]
      exact tsum_nonneg fun n ↦ mul_nonneg (by positivity) (hy.2 n)
    · have hle0 : lpTwoExposeFun y ≤ 0 := by
        rw [lpTwoExposeFun_apply, neg_nonpos]
        exact tsum_nonneg fun n ↦ mul_nonneg (by positivity) (hy.2 n)
      have h0 : lpTwoExposeFun y = 0 := le_antisymm hle0 (by simpa using hge)
      rw [lpTwoExposeFun_apply] at h0
      have htsum0 : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * y n = 0 := by linarith
      ext n
      have hterm_le : (1 / 2 : ℝ) ^ (n + 1) * y n ≤ 0 :=
        htsum0 ▸ (summable_half_pow_mul y).le_tsum n fun k _ ↦ mul_nonneg (by positivity) (hy.2 k)
      have hterm_eq : (1 / 2 : ℝ) ^ (n + 1) * y n = 0 :=
        le_antisymm hterm_le (mul_nonneg (by positivity) (hy.2 n))
      exact (mul_eq_zero.mp hterm_eq).resolve_left (by positivity)
  have hx_not_dent : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∉ dentingPoints lpTwoNonnegBall := by
    intro hdent
    apply hdent.2 (1 / 2) (by positivity)
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ ^ 2)
    have hN_pos : 0 < N := by
      by_contra h0
      have h0' : N = 0 := by omega
      subst h0'
      have hpos : (0 : ℝ) < 1 / δ ^ 2 := by positivity
      linarith
    refine ⟨∑ k ∈ Finset.range N, ((N : ℝ)⁻¹) • lp.single 2 k (1 : ℝ), ?_, ?_⟩
    · refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ by positivity) ?_ fun k _ ↦ ?_
      · simp [hN_pos.ne']
      · refine subset_convexHull ℝ _ ⟨⟨by simp [lp.norm_single], fun m ↦ ?_⟩, ?_⟩
        · by_cases hm : m = k
          · subst hm; simp
          · simp [hm]
        · rw [Metric.mem_ball, dist_zero_right, lp.norm_single (by norm_num)]; norm_num
    · rw [← Finset.smul_sum, dist_zero_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hnorm_sq : ‖∑ k ∈ Finset.range N, lp.single 2 k (1 : ℝ)‖ ^ 2 = (N : ℝ) := by
        rw [lp.norm_sum_single_sq]; simp
      have hnorm_eq : ‖∑ k ∈ Finset.range N, lp.single 2 k (1 : ℝ)‖ = √(N : ℝ) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
      rw [hnorm_eq, inv_mul_eq_div, div_lt_iff₀ (by positivity)]
      have hsq_lt : (N : ℝ) < (δ * (N : ℝ)) ^ 2 := by
        have h1 : 1 < (N : ℝ) * δ ^ 2 := (div_lt_iff₀ (by positivity)).mp hN
        nlinarith
      calc √(N : ℝ) < √((δ * (N : ℝ)) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq_lt
        _ = δ * (N : ℝ) := Real.sqrt_sq (by positivity)
  exact ⟨lpTwoNonnegBall, 0, hC_conv, hC_closed, hC_bdd, hx_exp, hx_not_dent,
    fun hmem ↦ hx_not_dent (stronglyExposedPoints_subset_dentingPoints hmem)⟩

end SeparationWitnesses

/-- On a compact set `C` in a real normed space, every exposed point is strongly exposed. -/
theorem IsCompact.exposedPoints_subset_stronglyExposedPoints {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC : IsCompact C) :
    C.exposedPoints ℝ ⊆ stronglyExposedPoints ℝ C := by
  intro x ⟨hxC, l, hl⟩
  refine ⟨hxC, l, fun y hyC ↦ (hl y hyC).1, fun y hyC hlim ↦ ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨ψ, hψ_mono, hψ_out⟩ :=
    extraction_of_frequently_atTop (frequently_atTop.mpr hfreq)
  obtain ⟨z, hzC, θ, hθ_mono, hθ_lim⟩ := hC.isSeqCompact (fun n ↦ hyC (ψ n))
  have hl_lim : Tendsto (fun n ↦ l (y (ψ (θ n)))) atTop (𝓝 (l z)) :=
    l.continuous.continuousAt.tendsto.comp hθ_lim
  have hl_orig : Tendsto (fun n ↦ l (y (ψ (θ n)))) atTop (𝓝 (l x)) :=
    hlim.comp (hψ_mono.comp hθ_mono).tendsto_atTop
  have hlzx : l z = l x := tendsto_nhds_unique hl_lim hl_orig
  have hzx : z = x := (hl z hzC).2 (le_of_eq hlzx.symm)
  subst hzx
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hθ_lim ε hε
  exact (hψ_out (θ N)).not_gt (hN N le_rfl)

end PaperLib.BanachRadonNikodym
