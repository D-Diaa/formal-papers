module

public import PaperLib.Analysis.Calculus.Gateaux
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Moments.Covariance

/-!
# Gaussian Null Sets and Gâteaux Rademacher Differentiability on Separable Banach Spaces

This module develops the theory of centered non-degenerate Gaussian measures, Gaussian null sets,
and Gaussian regular measures on real normed spaces, and proves Phelps's infinite-dimensional
Rademacher theorem: every real-valued locally Lipschitz function on an open subset of a real
separable Banach space is Gâteaux differentiable outside a Borel Gaussian null set, and hence
almost everywhere with respect to every Gaussian regular Borel measure.

## Main declarations

* `ProbabilityTheory.IsCenteredNondegenerateGaussian`: predicate on a Borel measure `μ` on a real
  normed space `E` requiring `IsGaussian μ`, zero dual mean `μ[L] = 0` for all
  `L : StrongDual ℝ E`, and strictly nonzero variance `Var[L; μ] ≠ 0` along every nonzero
  functional `L ≠ 0`.
* `ProbabilityTheory.isCenteredNondegenerateGaussian_iff_map_eq_gaussianReal`: characterization
  via non-degenerate one-dimensional `gaussianReal 0 v` (`v ≠ 0`) pushforwards.
* `ProbabilityTheory.IsGaussianNull`, `ProbabilityTheory.IsGaussianRegular`: universal nullity
  across all centered non-degenerate Gaussian measures and regularity of Borel measures vanishing
  on all Borel `IsGaussianNull` sets, with σ-ideal closure, continuous linear equivalence
  invariance, atomlessness (`NullSingletonClass`) on nontrivial spaces, and exact equivalence with
  Haar nullity and Haar absolute continuity in finite dimensions
  (`ProbabilityTheory.isGaussianNull_iff_addHaar_eq_zero`,
  `ProbabilityTheory.isGaussianRegular_iff_absolutelyContinuous_addHaar`).
* `ProbabilityTheory.measurableSet_gateauxDifferentiableAt_of_lipschitzWith`,
  `ProbabilityTheory.measurableSet_not_gateauxDifferentiableAt_of_locallyLipschitzOn`: Borel
  measurability of the Gâteaux differentiability and non-differentiability loci on separable real
  normed spaces.
* `ProbabilityTheory.isGaussianNull_not_gateauxDifferentiableAt_of_lipschitzWith`,
  `ProbabilityTheory.isGaussianNull_not_gateauxDifferentiableAt_of_locallyLipschitzOn`,
  `ProbabilityTheory.exists_isGaussianNull_gateauxDifferentiableAt_of_locallyLipschitzOn`,
  `ProbabilityTheory.IsGaussianRegular.ae_gateauxDifferentiableAt_of_locallyLipschitzOn`:
  Phelps's Gâteaux Rademacher theorem on separable Banach spaces via covariance vectors, countable
  dense additive spans in the covariance range, two-dimensional Gram--Schmidt Gaussian product
  factorization, and finite-dimensional Rademacher differentiability.
* `ProbabilityTheory.setOf_not_gateauxDifferentiableAt_abs`,
  `ProbabilityTheory.isGaussianNull_not_gateauxDifferentiableAt_abs`,
  `ProbabilityTheory.not_isCenteredNondegenerateGaussian_dirac_zero`,
  `ProbabilityTheory.not_isGaussianRegular_dirac_zero`,
  `ProbabilityTheory.not_ae_gateauxDifferentiableAt_abs_dirac_zero`: concrete one-dimensional
  benchmarks and sharpness of the non-degeneracy hypothesis for `abs` and `Measure.dirac 0` on
  `ℝ`.

## References

* R. R. Phelps, *Gaussian null sets and differentiability of Lipschitz map on Banach spaces*,
  Pacific J. Math. **77** (1978), 523--531.
* V. I. Bogachev, *Gaussian Measures*, Mathematical Surveys and Monographs, vol. 62, American
  Mathematical Society, Providence, RI, 1998, Theorem 5.11.1.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure Metric Set
open TopologicalSpace (SeparableSpace)
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

namespace ProbabilityTheory

/-! ### Centered non-degenerate Gaussian measures -/

section CenteredNondegenerateGaussian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A measure `μ` on a real normed space `E` is a centered non-degenerate Gaussian measure if it
is Gaussian, every continuous linear functional has mean zero, and every nonzero continuous linear
functional has strictly nonzero variance. -/
def IsCenteredNondegenerateGaussian {mE : MeasurableSpace E} (μ : Measure E) : Prop :=
  IsGaussian μ ∧ (∀ L : StrongDual ℝ E, μ[L] = 0) ∧
    ∀ L : StrongDual ℝ E, L ≠ 0 → Var[L; μ] ≠ 0

theorem isCenteredNondegenerateGaussian_def {mE : MeasurableSpace E} (μ : Measure E) :
    IsCenteredNondegenerateGaussian μ =
      (IsGaussian μ ∧ (∀ L : StrongDual ℝ E, μ[L] = 0) ∧
        ∀ L : StrongDual ℝ E, L ≠ 0 → Var[L; μ] ≠ 0) :=
  rfl

theorem isCenteredNondegenerateGaussian_iff {mE : MeasurableSpace E} {μ : Measure E} :
    IsCenteredNondegenerateGaussian μ ↔
      IsGaussian μ ∧ (∀ L : StrongDual ℝ E, μ[L] = 0) ∧
        ∀ L : StrongDual ℝ E, L ≠ 0 → Var[L; μ] ≠ 0 :=
  Iff.rfl

/-- Every centered non-degenerate Gaussian measure is Gaussian. -/
theorem IsCenteredNondegenerateGaussian.isGaussian {mE : MeasurableSpace E} {μ : Measure E}
    (hμ : IsCenteredNondegenerateGaussian μ) : IsGaussian μ :=
  hμ.1

/-- Every centered non-degenerate Gaussian measure is a probability measure. -/
theorem IsCenteredNondegenerateGaussian.isProbabilityMeasure {mE : MeasurableSpace E}
    {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ) : IsProbabilityMeasure μ := by
  have := hμ.isGaussian
  infer_instance

/-- Every continuous linear functional has zero expectation under a centered non-degenerate
Gaussian measure. -/
theorem IsCenteredNondegenerateGaussian.integral_dual_eq_zero {mE : MeasurableSpace E}
    {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ) (L : StrongDual ℝ E) :
    μ[L] = 0 :=
  hμ.2.1 L

/-- Every nonzero continuous linear functional has nonzero variance under a centered
non-degenerate Gaussian measure. -/
theorem IsCenteredNondegenerateGaussian.variance_dual_ne_zero {mE : MeasurableSpace E}
    {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ) {L : StrongDual ℝ E} (hL : L ≠ 0) :
    Var[L; μ] ≠ 0 :=
  hμ.2.2 L hL

/-- Every nonzero continuous linear functional has strictly positive variance under a centered
non-degenerate Gaussian measure. -/
theorem IsCenteredNondegenerateGaussian.variance_dual_pos {mE : MeasurableSpace E}
    {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ) {L : StrongDual ℝ E} (hL : L ≠ 0) :
    0 < Var[L; μ] :=
  lt_of_le_of_ne (variance_nonneg L μ) (hμ.variance_dual_ne_zero hL).symm

/-- A measure `μ` on a real normed space with measurable open sets is a centered non-degenerate
Gaussian measure if and only if it is a probability measure whose pushforward by every nonzero
continuous linear functional is a non-degenerate centered real Gaussian `gaussianReal 0 v` with
`v ≠ 0`. -/
theorem isCenteredNondegenerateGaussian_iff_map_eq_gaussianReal
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} :
    IsCenteredNondegenerateGaussian μ ↔
      (∀ L : StrongDual ℝ E, L ≠ 0 → ∃ v : ℝ≥0, v ≠ 0 ∧ μ.map L = gaussianReal 0 v) ∧
        IsProbabilityMeasure μ := by
  constructor
  · intro hμ
    have hG : IsGaussian μ := hμ.isGaussian
    refine ⟨fun L hL ↦ ⟨(Var[L; μ]).toNNReal, ?_, ?_⟩, hμ.isProbabilityMeasure⟩
    · exact (Real.toNNReal_pos.mpr (hμ.variance_dual_pos hL)).ne'
    · simpa [hμ.integral_dual_eq_zero L] using IsGaussian.map_eq_gaussianReal (μ := μ) L
  · rintro ⟨hmap, hprob⟩
    have hG : IsGaussian μ := by
      refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
      by_cases hL : L = 0
      · refine ⟨0, 0, ?_⟩
        subst hL
        rw [gaussianReal_zero_var]
        change μ.map (fun _ : E ↦ (0 : ℝ)) = Measure.dirac 0
        simp
      · obtain ⟨v, -, hv⟩ := hmap L hL
        exact ⟨0, v, hv⟩
    refine ⟨hG, fun L ↦ ?_, fun L hL ↦ ?_⟩
    · by_cases hL : L = 0
      · subst hL
        simp
      · obtain ⟨v, -, hv⟩ := hmap L hL
        have hint : ∫ y, y ∂(μ.map L) = μ[L] :=
          integral_map L.continuous.measurable.aemeasurable aestronglyMeasurable_id
        rw [← hint, hv, integral_id_gaussianReal]
    · obtain ⟨v, hv0, hv⟩ := hmap L hL
      have hvar : Var[id; μ.map L] = Var[L; μ] :=
        variance_id_map L.continuous.measurable.aemeasurable
      rw [← hvar, hv, variance_id_gaussianReal]
      exact NNReal.coe_ne_zero.mpr hv0

/-- On a second-countable real Banach Borel space, a centered non-degenerate Gaussian measure has
finite moments of all finite orders. -/
theorem IsCenteredNondegenerateGaussian.memLp_id
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp id p μ := by
  have := hμ.isGaussian
  exact IsGaussian.memLp_id μ p hp

/-- On a second-countable real Banach Borel space, the Bochner expectation of a centered
non-degenerate Gaussian measure vanishes. -/
theorem IsCenteredNondegenerateGaussian.integral_eq_zero
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ) :
    ∫ x, x ∂μ = 0 := by
  have := hμ.isGaussian
  by_contra hne
  obtain ⟨L, -, hL⟩ := exists_dual_vector (𝕜 := ℝ) (∫ x, x ∂μ) (norm_ne_zero_iff.mpr hne)
  have hzero : L (∫ x, x ∂μ) = 0 := by
    rw [← IsGaussian.integral_dual (μ := μ) L, hμ.integral_dual_eq_zero L]
  rw [hzero] at hL
  exact norm_ne_zero_iff.mpr hne hL.symm

/-- Pushing a centered non-degenerate Gaussian measure forward along a continuous linear
equivalence between Borel normed spaces preserves centered non-degeneracy. -/
theorem IsCenteredNondegenerateGaussian.map_continuousLinearEquiv
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ) (e : E ≃L[ℝ] F) :
    IsCenteredNondegenerateGaussian (μ.map e) := by
  have hG : IsGaussian μ := hμ.isGaussian
  refine ⟨inferInstance, fun L ↦ ?_, fun L hL ↦ ?_⟩
  · have hm : Measurable (e : E → F) := e.continuous.measurable
    rw [integral_map hm.aemeasurable L.continuous.aestronglyMeasurable]
    exact hμ.integral_dual_eq_zero (L.comp (e : E →L[ℝ] F))
  · have hm : Measurable (e : E → F) := e.continuous.measurable
    rw [variance_map L.continuous.measurable.aemeasurable hm.aemeasurable]
    change Var[L.comp (e : E →L[ℝ] F); μ] ≠ 0
    refine hμ.variance_dual_ne_zero fun hcomp ↦ hL ?_
    ext y
    have hy : (L.comp (e : E →L[ℝ] F)) (e.symm y) = 0 := by simp [hcomp]
    simpa using hy

/-- Continuous linear equivalences preserve and reflect `IsCenteredNondegenerateGaussian`. -/
theorem isCenteredNondegenerateGaussian_map_continuousLinearEquiv_iff
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure E} (e : E ≃L[ℝ] F) :
    IsCenteredNondegenerateGaussian (μ.map e) ↔ IsCenteredNondegenerateGaussian μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_continuousLinearEquiv e⟩
  have hmap : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    simp
  simpa [hmap] using h.map_continuousLinearEquiv e.symm

/-- On `ℝ`, `gaussianReal m v` is a centered non-degenerate Gaussian measure if and only if
`m = 0` and `v ≠ 0`. -/
theorem isCenteredNondegenerateGaussian_gaussianReal_iff {m : ℝ} {v : ℝ≥0} :
    IsCenteredNondegenerateGaussian (gaussianReal m v) ↔ m = 0 ∧ v ≠ 0 := by
  constructor
  · intro h
    have hid_ne : (ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) ≠ 0 := by
      intro h0
      have : (ContinuousLinearMap.id ℝ ℝ) 1 = 0 := by simp [h0]
      norm_num at this
    have hm : m = 0 := by
      simpa [integral_id_gaussianReal] using
        h.integral_dual_eq_zero (ContinuousLinearMap.id ℝ ℝ)
    have hv : v ≠ 0 := by
      have hvar := h.variance_dual_ne_zero hid_ne
      change Var[id; gaussianReal m v] ≠ 0 at hvar
      rw [variance_id_gaussianReal] at hvar
      exact NNReal.coe_ne_zero.mp hvar
    exact ⟨hm, hv⟩
  · rintro ⟨rfl, hv⟩
    refine ⟨inferInstance, fun L ↦ ?_, fun L hL ↦ ?_⟩
    · simp [integral_continuousLinearMap_gaussianReal]
    · rw [variance_continuousLinearMap_gaussianReal]
      have hL1 : L 1 ≠ 0 := fun h0 ↦ hL (ContinuousLinearMap.ext_ring h0)
      have hsq : 0 < L 1 ^ 2 := sq_pos_of_ne_zero hL1
      exact mul_ne_zero (by positivity) (NNReal.coe_ne_zero.mpr hv)

/-- Every one-dimensional `gaussianReal 0 v` with `v ≠ 0` is centered and non-degenerate. -/
theorem isCenteredNondegenerateGaussian_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) :
    IsCenteredNondegenerateGaussian (gaussianReal 0 v) :=
  isCenteredNondegenerateGaussian_gaussianReal_iff.mpr ⟨rfl, hv⟩

end CenteredNondegenerateGaussian

/-- On any finite-dimensional real inner product Borel space, `stdGaussian E` is a centered
non-degenerate Gaussian measure. -/
theorem isCenteredNondegenerateGaussian_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsCenteredNondegenerateGaussian (stdGaussian E) := by
  refine ⟨inferInstance, integral_strongDual_stdGaussian, fun L hL ↦ ?_⟩
  rw [variance_dual_stdGaussian]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hL)

/-! ### Gaussian null sets and Gaussian regular measures -/

section GaussianNullAndRegular

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A subset `N` of a real normed space `E` is Gaussian null if `μ N = 0` for every centered
non-degenerate Gaussian measure `μ` on `E`. -/
def IsGaussianNull [MeasurableSpace E] (N : Set E) : Prop :=
  ∀ μ : Measure E, IsCenteredNondegenerateGaussian μ → μ N = 0

theorem isGaussianNull_def [MeasurableSpace E] (N : Set E) :
    IsGaussianNull N = (∀ μ : Measure E, IsCenteredNondegenerateGaussian μ → μ N = 0) :=
  rfl

theorem isGaussianNull_iff [MeasurableSpace E] {N : Set E} :
    IsGaussianNull N ↔ ∀ μ : Measure E, IsCenteredNondegenerateGaussian μ → μ N = 0 :=
  Iff.rfl

/-- A measure `μ` on a real normed space `E` is Gaussian regular if it assigns measure zero to
every measurable Gaussian null set. -/
def IsGaussianRegular [MeasurableSpace E] (μ : Measure E) : Prop :=
  ∀ N : Set E, MeasurableSet N → IsGaussianNull N → μ N = 0

theorem isGaussianRegular_def [MeasurableSpace E] (μ : Measure E) :
    IsGaussianRegular μ = (∀ N : Set E, MeasurableSet N → IsGaussianNull N → μ N = 0) :=
  rfl

theorem isGaussianRegular_iff [MeasurableSpace E] {μ : Measure E} :
    IsGaussianRegular μ ↔ ∀ N : Set E, MeasurableSet N → IsGaussianNull N → μ N = 0 :=
  Iff.rfl

/-- The empty set is Gaussian null. -/
theorem isGaussianNull_empty [MeasurableSpace E] : IsGaussianNull (∅ : Set E) :=
  fun μ _ ↦ measure_empty (μ := μ)

/-- Subsets of Gaussian null sets are Gaussian null. -/
theorem IsGaussianNull.mono [MeasurableSpace E] {N₁ N₂ : Set E}
    (hN₂ : IsGaussianNull N₂) (hsub : N₁ ⊆ N₂) : IsGaussianNull N₁ :=
  fun μ hμ ↦ measure_mono_null hsub (hN₂ μ hμ)

/-- Binary unions of Gaussian null sets are Gaussian null. -/
theorem IsGaussianNull.union [MeasurableSpace E] {N₁ N₂ : Set E}
    (hN₁ : IsGaussianNull N₁) (hN₂ : IsGaussianNull N₂) : IsGaussianNull (N₁ ∪ N₂) :=
  fun μ hμ ↦ measure_union_null (hN₁ μ hμ) (hN₂ μ hμ)

/-- Countable indexed unions of Gaussian null sets are Gaussian null. -/
theorem IsGaussianNull.iUnion {ι : Type*} [Countable ι] [MeasurableSpace E]
    {N : ι → Set E} (hN : ∀ i, IsGaussianNull (N i)) : IsGaussianNull (⋃ i, N i) :=
  fun μ hμ ↦ measure_iUnion_null fun i ↦ hN i μ hμ

/-- Countable bounded unions of Gaussian null sets are Gaussian null. -/
theorem IsGaussianNull.biUnion {ι : Type*} {s : Set ι} (hs : s.Countable)
    [MeasurableSpace E] {N : ι → Set E} (hN : ∀ i ∈ s, IsGaussianNull (N i)) :
    IsGaussianNull (⋃ i ∈ s, N i) := by
  have : Countable s := hs.to_subtype
  simpa using IsGaussianNull.iUnion fun i : s ↦ hN i.1 i.2

/-- Preimages under continuous linear equivalences preserve and reflect Gaussian nullity. -/
theorem isGaussianNull_preimage_continuousLinearEquiv_iff
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃L[ℝ] F) {N : Set F} :
    IsGaussianNull (e ⁻¹' N) ↔ IsGaussianNull N := by
  let em : E ≃ᵐ F := e.toHomeomorph.toMeasurableEquiv
  constructor
  · intro h ν hν
    have hmap : (ν.map e.symm).map e = ν := by
      rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
      simp
    have h0 := h (ν.map e.symm) (hν.map_continuousLinearEquiv e.symm)
    have h1 : ((ν.map e.symm).map em) N = (ν.map e.symm) (e ⁻¹' N) :=
      MeasurableEquiv.map_apply em N
    change ((ν.map e.symm).map e) N = (ν.map e.symm) (e ⁻¹' N) at h1
    rw [hmap] at h1
    exact h1.trans h0
  · intro h μ hμ
    have h1 : (μ.map em) N = μ (e ⁻¹' N) := MeasurableEquiv.map_apply em N
    change (μ.map e) N = μ (e ⁻¹' N) at h1
    exact h1.symm.trans (h (μ.map e) (hμ.map_continuousLinearEquiv e))

/-- Images under continuous linear equivalences preserve and reflect Gaussian nullity. -/
theorem isGaussianNull_image_continuousLinearEquiv_iff
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃L[ℝ] F) {N : Set E} :
    IsGaussianNull (e '' N) ↔ IsGaussianNull N := by
  have heq : e '' N = e.symm ⁻¹' N := e.toEquiv.image_eq_preimage_symm N
  rw [heq, isGaussianNull_preimage_continuousLinearEquiv_iff e.symm]

/-- Any measure absolutely continuous with respect to a Gaussian regular measure is Gaussian
regular. -/
theorem IsGaussianRegular.of_absolutelyContinuous [MeasurableSpace E]
    {μ ν : Measure E} (hνμ : ν ≪ μ) (hμ : IsGaussianRegular μ) : IsGaussianRegular ν :=
  fun N hNm hN ↦ hνμ (hμ N hNm hN)

/-- Every centered non-degenerate Gaussian measure is Gaussian regular. -/
theorem IsCenteredNondegenerateGaussian.isGaussianRegular [MeasurableSpace E]
    {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ) : IsGaussianRegular μ :=
  fun _ _ hN ↦ hN μ hμ

/-- The zero measure is Gaussian regular. -/
theorem isGaussianRegular_zero [MeasurableSpace E] : IsGaussianRegular (0 : Measure E) :=
  fun _ _ _ ↦ rfl

/-- On any nontrivial real normed space with measurable open sets, every singleton is Gaussian
null. -/
theorem isGaussianNull_singleton [Nontrivial E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (x : E) : IsGaussianNull ({x} : Set E) := by
  intro μ hμ
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  obtain ⟨L, hLnorm, -⟩ := exists_dual_vector (𝕜 := ℝ) y (norm_ne_zero_iff.mpr hy)
  have hL : L ≠ 0 := by
    intro h0
    simp [h0] at hLnorm
  obtain ⟨v, hv0, hmap⟩ := (isCenteredNondegenerateGaussian_iff_map_eq_gaussianReal.mp hμ).1 L hL
  have hns : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv0
  have hLx : (μ.map L) {L x} = 0 := by
    rw [hmap]
    exact measure_singleton (L x)
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton (L x))] at hLx
  exact measure_mono_null (singleton_subset_iff.mpr rfl) hLx

/-- On any nontrivial real normed Borel space, every Gaussian regular measure vanishes on
singletons. -/
theorem IsGaussianRegular.nullSingletonClass [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : IsGaussianRegular μ) : NullSingletonClass μ :=
  ⟨fun x ↦ hμ {x} (measurableSet_singleton x) (isGaussianNull_singleton x)⟩

end GaussianNullAndRegular

/-! ### Finite-dimensional characterization via Haar measure -/

section FiniteDimensional

private lemma stdGaussian_mutuallyAbsolutelyContinuous_volume (d : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) ≪ (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
      (volume : Measure (EuclideanSpace ℝ (Fin d))) ≪ stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]
  refine ⟨withDensity_absolutelyContinuous volume _,
    MeasureTheory.absolutelyContinuous_withDensity_ofReal ?_ (.of_forall fun x ↦ ?_)⟩
  · exact (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)).aemeasurable
  · positivity

private lemma isCenteredNondegenerateGaussian_eq_multivariateGaussian {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsCenteredNondegenerateGaussian μ) :
    (TauCeti.covMatrix μ).PosDef ∧
      μ = multivariateGaussian 0 (TauCeti.covMatrix μ) := by
  have hG : IsGaussian μ := hμ.isGaussian
  have hmem2 : MemLp id 2 μ := IsGaussian.memLp_two_id
  have hpsd : (TauCeti.covMatrix μ).PosSemidef := TauCeti.posSemidef_covMatrix μ hmem2
  have hpd : (TauCeti.covMatrix μ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩
    let x' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hx' : x' ≠ 0 := fun h0 ↦ hx (by simpa [x'] using congrArg (WithLp.ofLp (p := 2)) h0)
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x'
    have hL : L ≠ 0 :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).map_ne_zero_iff.mpr hx'
    have hpos : 0 < Var[L; μ] := hμ.variance_dual_pos hL
    have hcov : Var[L; μ] = star x ⬝ᵥ (TauCeti.covMatrix μ *ᵥ x) := by
      have h1 : Var[L; μ] = covarianceBilin μ x' x' := by
        change Var[fun u ↦ ⟪x', u⟫; μ] = covarianceBilin μ x' x'
        exact (covarianceBilin_self hmem2 x').symm
      rw [h1, TauCeti.covarianceBilin_eq_covMatrix μ hmem2 x' x']
      simp [x', EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct_comm]
    rwa [← hcov]
  refine ⟨hpd, Measure.ext_of_charFun ?_⟩
  ext x
  rw [IsGaussian.charFun_eq x, charFun_multivariateGaussian hpsd x]
  have hmean : ∫ u, ⟪x, u⟫ ∂μ = 0 :=
    hμ.integral_dual_eq_zero (InnerProductSpace.toDual ℝ _ x)
  have hvar : Var[fun u ↦ ⟪x, u⟫; μ] = x.ofLp ⬝ᵥ (TauCeti.covMatrix μ *ᵥ x.ofLp) := by
    rw [← covarianceBilin_self hmem2 x, TauCeti.covarianceBilin_eq_covMatrix μ hmem2 x x]
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct_comm]
  dsimp only
  rw [integral_complex_ofReal, hmean, hvar]
  simp

private lemma euclidean_mutuallyAbsolutelyContinuous_volume {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsCenteredNondegenerateGaussian μ) :
    μ ≪ (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
      (volume : Measure (EuclideanSpace ℝ (Fin d))) ≪ μ := by
  obtain ⟨hpd, hμ_eq⟩ := isCenteredNondegenerateGaussian_eq_multivariateGaussian hμ
  rw [hμ_eq, TauCeti.Probability.multivariateGaussian_eq_withDensity hpd 0]
  refine ⟨withDensity_absolutelyContinuous volume _, ?_⟩
  rw [TauCeti.Probability.multivariateGaussianPDF_def]
  exact MeasureTheory.absolutelyContinuous_withDensity_ofReal
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 _).aemeasurable
    (.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_pos hpd.det_pos 0))

private def finDimEuclideanEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E :=
  ((EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).toLinearEquiv.trans
    (Module.finBasis ℝ E).equivFun.symm).toContinuousLinearEquiv

private lemma map_volume_finDimEuclideanEquiv_absolutelyContinuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure] :
    (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).map
        (finDimEuclideanEquiv E) ≪ ν ∧
      ν ≪ (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).map
        (finDimEuclideanEquiv E) := by
  let e := finDimEuclideanEquiv E
  let μ₀ := (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).map e
  have hHaar : μ₀.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have heq : μ₀ = addHaarScalarFactor μ₀ ν • ν := isAddLeftInvariant_eq_smul μ₀ ν
  have hpos : 0 < addHaarScalarFactor μ₀ ν := addHaarScalarFactor_pos_of_isAddHaarMeasure μ₀ ν
  have hc0 : (addHaarScalarFactor μ₀ ν : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr hpos.ne'
  refine ⟨?_, ?_⟩
  · intro s hs
    change μ₀ s = 0
    rw [heq, smul_apply, hs, smul_zero]
  · intro s hs
    change μ₀ s = 0 at hs
    rw [heq, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_eq_zero] at hs
    exact hs.resolve_left hc0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every finite-dimensional real normed Borel space admits a centered non-degenerate Gaussian
measure. -/
theorem exists_isCenteredNondegenerateGaussian_of_finiteDimensional :
    ∃ μ : Measure E, IsCenteredNondegenerateGaussian μ :=
  ⟨(stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).map (finDimEuclideanEquiv E),
    (isCenteredNondegenerateGaussian_stdGaussian _).map_continuousLinearEquiv
      (finDimEuclideanEquiv E)⟩

/-- On a finite-dimensional real normed Borel space, every centered non-degenerate Gaussian
measure is absolutely continuous with respect to any additive Haar measure. -/
theorem IsCenteredNondegenerateGaussian.absolutelyContinuous_of_isAddHaarMeasure
    {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ)
    (ν : Measure E) [ν.IsAddHaarMeasure] :
    μ ≪ ν := by
  let e := finDimEuclideanEquiv E
  have hμ' : IsCenteredNondegenerateGaussian (μ.map e.symm) :=
    hμ.map_continuousLinearEquiv e.symm
  have hac := (euclidean_mutuallyAbsolutelyContinuous_volume hμ').1
  have hmap : (μ.map e.symm).map e = μ := by
    rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
    simp
  have hac_map : μ ≪ (volume : Measure _).map e := by
    rw [← hmap]
    exact hac.map e.continuous.measurable
  exact hac_map.trans (map_volume_finDimEuclideanEquiv_absolutelyContinuous ν).1

/-- On a finite-dimensional real normed Borel space, every additive Haar measure is absolutely
continuous with respect to any centered non-degenerate Gaussian measure. -/
theorem IsCenteredNondegenerateGaussian.isAddHaarMeasure_absolutelyContinuous
    {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ)
    (ν : Measure E) [ν.IsAddHaarMeasure] :
    ν ≪ μ := by
  let e := finDimEuclideanEquiv E
  have hμ' : IsCenteredNondegenerateGaussian (μ.map e.symm) :=
    hμ.map_continuousLinearEquiv e.symm
  have hac := (euclidean_mutuallyAbsolutelyContinuous_volume hμ').2
  have hmap : (μ.map e.symm).map e = μ := by
    rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
    simp
  have hac_map : (volume : Measure _).map e ≪ μ := by
    rw [← hmap]
    exact hac.map e.continuous.measurable
  exact (map_volume_finDimEuclideanEquiv_absolutelyContinuous ν).2.trans hac_map

/-- On a finite-dimensional real normed Borel space, Gaussian nullity coincides with nullity for
any additive Haar measure. -/
theorem isGaussianNull_iff_eq_zero_of_isAddHaarMeasure
    (ν : Measure E) [ν.IsAddHaarMeasure] {N : Set E} :
    IsGaussianNull N ↔ ν N = 0 := by
  constructor
  · intro hN
    obtain ⟨μ, hμ⟩ := exists_isCenteredNondegenerateGaussian_of_finiteDimensional (E := E)
    exact hμ.isAddHaarMeasure_absolutelyContinuous ν (hN μ hμ)
  · intro hN μ hμ
    exact hμ.absolutelyContinuous_of_isAddHaarMeasure ν hN

/-- On a finite-dimensional real normed Borel space, `IsGaussianNull N` holds if and only if
`Measure.addHaar N = 0`. -/
theorem isGaussianNull_iff_addHaar_eq_zero {N : Set E} :
    IsGaussianNull N ↔ (Measure.addHaar : Measure E) N = 0 :=
  isGaussianNull_iff_eq_zero_of_isAddHaarMeasure (Measure.addHaar : Measure E)

/-- On a finite-dimensional real normed Borel space, `IsGaussianRegular μ` holds if and only if
`μ` is absolutely continuous with respect to any additive Haar measure. -/
theorem isGaussianRegular_iff_absolutelyContinuous_of_isAddHaarMeasure
    (ν : Measure E) [ν.IsAddHaarMeasure] {μ : Measure E} :
    IsGaussianRegular μ ↔ μ ≪ ν := by
  constructor
  · intro hμ
    refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
    exact hμ s hs ((isGaussianNull_iff_eq_zero_of_isAddHaarMeasure ν).mpr hνs)
  · intro hμν N _ hN
    exact hμν ((isGaussianNull_iff_eq_zero_of_isAddHaarMeasure ν).mp hN)

/-- On a finite-dimensional real normed Borel space, `IsGaussianRegular μ` holds if and only if
`μ ≪ Measure.addHaar`. -/
theorem isGaussianRegular_iff_absolutelyContinuous_addHaar {μ : Measure E} :
    IsGaussianRegular μ ↔ μ ≪ (Measure.addHaar : Measure E) :=
  isGaussianRegular_iff_absolutelyContinuous_of_isAddHaarMeasure (Measure.addHaar : Measure E)

end FiniteDimensional

/-! ### Borel measurability of the Gâteaux differentiability locus -/

section Measurability

private lemma norm_slope_sub_le_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) (x v w : E)
    {t : ℝ} (ht : t ≠ 0) :
    |t⁻¹ * (f (x + t • v) - f x) - t⁻¹ * (f (x + t • w) - f x)| ≤ K * ‖v - w‖ := by
  have hsub :
      t⁻¹ * (f (x + t • v) - f x) - t⁻¹ * (f (x + t • w) - f x) =
        t⁻¹ * (f (x + t • v) - f (x + t • w)) := by ring
  rw [hsub, abs_mul, abs_inv]
  have hlip : |f (x + t • v) - f (x + t • w)| ≤ K * ‖(x + t • v) - (x + t • w)‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le_mul (x + t • v) (x + t • w)
  have hvec : (x + t • v) - (x + t • w) = t • (v - w) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub]
  rw [hvec, norm_smul, Real.norm_eq_abs] at hlip
  calc
    |t|⁻¹ * |f (x + t • v) - f (x + t • w)|
        ≤ |t|⁻¹ * (K * (|t| * ‖v - w‖)) :=
          mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (abs_nonneg t))
    _ = (|t|⁻¹ * |t|) * (K * ‖v - w‖) := by ring
    _ = K * ‖v - w‖ := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]

private lemma gateauxDifferentiableAt_iff_of_lipschitzWith_dense
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) {D : Set E} (hD_dense : Dense D) (x : E) :
    GateauxDifferentiableAt ℝ f x ↔
      (∀ v ∈ D, LineDifferentiableAt ℝ f x v) ∧
        ∀ u ∈ D, ∀ v ∈ D, lineDeriv ℝ f x (u + v) = lineDeriv ℝ f x u + lineDeriv ℝ f x v := by
  constructor
  · intro hx
    obtain ⟨L, hL⟩ := hx
    refine ⟨fun v _ ↦ (hL v).lineDifferentiableAt, fun u _ v _ ↦ ?_⟩
    rw [(hL (u + v)).lineDeriv, (hL u).lineDeriv, (hL v).lineDeriv, map_add]
  · rintro ⟨hline, hadd⟩
    have hline_all : ∀ w : E, LineDifferentiableAt ℝ f x w := by
      intro w
      let q : E → ℝ → ℝ := fun u t ↦ t⁻¹ • (f (x + t • u) - f x)
      have hcauchy : Cauchy (map (q w) (𝓝[≠] (0 : ℝ))) := by
        rw [Metric.cauchy_iff]
        refine ⟨inferInstance, fun ε hε ↦ ?_⟩
        have hε3 : 0 < ε / 3 := by linarith
        have hball : (Metric.ball w (ε / 3 / ((K : ℝ) + 1))).Nonempty :=
          Metric.nonempty_ball.mpr (by positivity)
        obtain ⟨v, hvw, hvD⟩ := hD_dense.inter_open_nonempty _ Metric.isOpen_ball hball
        rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hvw
        have hKv : (K : ℝ) * ‖w - v‖ < ε / 3 := by
          have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
          calc
            (K : ℝ) * ‖w - v‖ ≤ ((K : ℝ) + 1) * ‖w - v‖ := by
              gcongr
              linarith
            _ < ((K : ℝ) + 1) * (ε / 3 / ((K : ℝ) + 1)) :=
              mul_lt_mul_of_pos_left hvw hKpos
            _ = ε / 3 := mul_div_cancel₀ _ hKpos.ne'
        have hv_tendsto : Tendsto (q v) (𝓝[≠] (0 : ℝ)) (𝓝 (lineDeriv ℝ f x v)) :=
          hasLineDerivAt_iff_tendsto_slope_zero.mp (hline v hvD).hasLineDerivAt
        obtain ⟨S, hS, hS_dist⟩ := (Metric.cauchy_iff.mp hv_tendsto.cauchy_map).2 (ε / 3) hε3
        rw [mem_map] at hS
        have hS' : q v ⁻¹' S ∩ {0}ᶜ ∈ 𝓝[≠] (0 : ℝ) := inter_mem hS self_mem_nhdsWithin
        refine ⟨q w '' (q v ⁻¹' S ∩ {0}ᶜ), image_mem_map hS', ?_⟩
        rintro _ ⟨t₁, ⟨ht₁S, ht₁0⟩, rfl⟩ _ ⟨t₂, ⟨ht₂S, ht₂0⟩, rfl⟩
        rw [mem_compl_singleton_iff] at ht₁0 ht₂0
        have h1 : dist (q w t₁) (q v t₁) ≤ K * ‖w - v‖ := by
          simpa [q, Real.dist_eq, smul_eq_mul] using
            norm_slope_sub_le_of_lipschitzWith hf x w v ht₁0
        have h2 : dist (q v t₁) (q v t₂) < ε / 3 := hS_dist (q v t₁) ht₁S (q v t₂) ht₂S
        have h3 : dist (q v t₂) (q w t₂) ≤ K * ‖w - v‖ := by
          simpa [q, Real.dist_eq, smul_eq_mul, norm_sub_rev] using
            norm_slope_sub_le_of_lipschitzWith hf x v w ht₂0
        calc
          dist (q w t₁) (q w t₂)
              ≤ dist (q w t₁) (q v t₁) + dist (q v t₁) (q v t₂) + dist (q v t₂) (q w t₂) :=
                dist_triangle4 _ _ _ _
          _ < ε / 3 + ε / 3 + ε / 3 := by linarith
          _ = ε := by ring
      obtain ⟨l, hl⟩ := cauchy_iff_exists_le_nhds.mp hcauchy
      exact (hasLineDerivAt_iff_tendsto_slope_zero.mpr hl).lineDifferentiableAt
    have hlip_deriv : LipschitzWith K (fun w : E ↦ lineDeriv ℝ f x w) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro w₁ w₂
      have ht₁ := hasLineDerivAt_iff_tendsto_slope_zero.mp (hline_all w₁).hasLineDerivAt
      have ht₂ := hasLineDerivAt_iff_tendsto_slope_zero.mp (hline_all w₂).hasLineDerivAt
      have hdiff : Tendsto
          (fun t : ℝ ↦ |t⁻¹ * (f (x + t • w₁) - f x) - t⁻¹ * (f (x + t • w₂) - f x)|)
          (𝓝[≠] (0 : ℝ)) (𝓝 |lineDeriv ℝ f x w₁ - lineDeriv ℝ f x w₂|) := by
        simpa [smul_eq_mul] using (ht₁.sub ht₂).abs
      have hbound : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
          |t⁻¹ * (f (x + t • w₁) - f x) - t⁻¹ * (f (x + t • w₂) - f x)| ≤ K * ‖w₁ - w₂‖ := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact norm_slope_sub_le_of_lipschitzWith hf x w₁ w₂ (mem_compl_singleton_iff.mp ht)
      simpa [Real.dist_eq, dist_eq_norm] using le_of_tendsto hdiff hbound
    have hcont : Continuous (fun w : E ↦ lineDeriv ℝ f x w) := hlip_deriv.continuous
    have hadd_all : ∀ w₁ w₂ : E,
        lineDeriv ℝ f x (w₁ + w₂) = lineDeriv ℝ f x w₁ + lineDeriv ℝ f x w₂ := by
      have hdprod : Dense (D ×ˢ D) := hD_dense.prod hD_dense
      have hcont_lhs : Continuous (fun p : E × E ↦ lineDeriv ℝ f x (p.1 + p.2)) :=
        hcont.comp (continuous_fst.add continuous_snd)
      have hcont_rhs : Continuous (fun p : E × E ↦ lineDeriv ℝ f x p.1 + lineDeriv ℝ f x p.2) :=
        (hcont.comp continuous_fst).add (hcont.comp continuous_snd)
      have heq_fn :
          (fun p : E × E ↦ lineDeriv ℝ f x (p.1 + p.2)) =
            (fun p : E × E ↦ lineDeriv ℝ f x p.1 + lineDeriv ℝ f x p.2) := by
        refine Continuous.ext_on hdprod hcont_lhs hcont_rhs ?_
        rintro ⟨u, v⟩ ⟨hu, hv⟩
        exact hadd u hu v hv
      intro w₁ w₂
      exact congrFun heq_fn (w₁, w₂)
    have hsmul_all : ∀ (c : ℝ) (w : E), lineDeriv ℝ f x (c • w) = c * lineDeriv ℝ f x w := by
      intro c w
      exact ((hline_all w).hasLineDerivAt.smul c).lineDeriv
    let L₀ : E →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ lineDeriv ℝ f x w
        map_add' := hadd_all
        map_smul' := fun c w ↦ by simpa using hsmul_all c w }
    let L : StrongDual ℝ E :=
      L₀.mkContinuous (K : ℝ) fun w ↦ by
        simpa [L₀] using norm_lineDeriv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) (v := w) hf
    exact ⟨L, fun w ↦ by simpa [L, L₀] using (hline_all w).hasLineDerivAt⟩

private lemma exists_countable_dense_addClosed_subset
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] {S : Set E}
    [SeparableSpace S] (hS_dense : Dense S)
    (hS_zero : (0 : E) ∈ S) (hS_add : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S) :
    ∃ D ⊆ S, D.Countable ∧ Dense D ∧ ∀ u ∈ D, ∀ v ∈ D, u + v ∈ D := by
  obtain ⟨t, ht_count, htS, hSt⟩ := TopologicalSpace.exists_countable_dense_subset S
  let D : Set E := Set.range fun l : List t ↦ (l.map Subtype.val).sum
  have : Countable t := ht_count.to_subtype
  have hDS : D ⊆ S := by
    rintro _ ⟨l, rfl⟩
    induction l with
    | nil => simpa using hS_zero
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact hS_add a.1 (htS a.2) _ ih
  have htD : t ⊆ D := fun x hx ↦ ⟨[⟨x, hx⟩], by simp⟩
  have htdense : Dense t := by
    rw [dense_iff_closure_eq] at hS_dense ⊢
    exact subset_antisymm (subset_univ _)
      (hS_dense ▸ closure_minimal hSt isClosed_closure)
  refine ⟨D, hDS, Set.countable_range _, htdense.mono htD, ?_⟩
  rintro _ ⟨l₁, rfl⟩ _ ⟨l₂, rfl⟩
  exact ⟨l₁ ++ l₂, by simp⟩

private lemma gateauxDifferentiableAt_iff_of_isOpen_eqOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) {f g : E → ℝ} (heq : EqOn f g W) {z : E} (hz : z ∈ W) :
    GateauxDifferentiableAt ℝ f z ↔ GateauxDifferentiableAt ℝ g z := by
  have hfg : f =ᶠ[𝓝 z] g := Filter.eventuallyEq_of_mem (hW.mem_nhds hz) heq
  exact ⟨fun ⟨L, hL⟩ ↦ ⟨L, hL.congr_of_eventuallyEq hfg.symm⟩,
    fun ⟨L, hL⟩ ↦ ⟨L, hL.congr_of_eventuallyEq hfg⟩⟩

private lemma exists_countable_open_cover_lipschitzWith
    {E : Type*} [PseudoMetricSpace E] [SeparableSpace E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : LocallyLipschitzOn U f) :
    ∃ (T : Set U) (V : U → Set E) (K : U → ℝ≥0) (g : U → E → ℝ),
      T.Countable ∧ (⋃ u ∈ T, V u) = U ∧
        ∀ u ∈ T, IsOpen (V u) ∧ V u ⊆ U ∧ LipschitzWith (K u) (g u) ∧ EqOn f (g u) (V u) := by
  have hlocal : ∀ u : U, ∃ (W : Set E) (Ku : ℝ≥0),
      IsOpen W ∧ (u : E) ∈ W ∧ W ⊆ U ∧ LipschitzOnWith Ku f W := by
    rintro ⟨x, hx⟩
    obtain ⟨Kx, t, ht, hlip⟩ := hf hx
    rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx), _root_.mem_nhds_iff] at ht
    obtain ⟨W, hWt, hW_open, hxW⟩ := ht
    exact ⟨W ∩ U, Kx, hW_open.inter hU, ⟨hxW, hx⟩, inter_subset_right,
      hlip.mono (inter_subset_left.trans hWt)⟩
  choose V K hV_open hV_mem hV_sub hV_lip using hlocal
  have hU_eq : (⋃ u ∈ (Set.univ : Set U), V u) = U := by
    refine subset_antisymm (iUnion₂_subset fun u _ ↦ hV_sub u) fun x hx ↦ ?_
    exact mem_iUnion₂.mpr ⟨⟨x, hx⟩, mem_univ _, hV_mem ⟨x, hx⟩⟩
  obtain ⟨T, -, hT_count, hT_union⟩ :=
    TopologicalSpace.isOpen_biUnion_countable (Set.univ : Set U) V (fun u _ ↦ hV_open u)
  have hext : ∀ u : U, ∃ gu : E → ℝ, LipschitzWith (K u) gu ∧ EqOn f gu (V u) :=
    fun u ↦ (hV_lip u).extend_real
  choose g hg_lip hg_eq using hext
  exact ⟨T, V, K, g, hT_count, hT_union.trans hU_eq,
    fun u _ ↦ ⟨hV_open u, hV_sub u, hg_lip u, hg_eq u⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- On a separable real normed Borel space, the Gâteaux differentiability locus of any globally
Lipschitz real-valued function is Borel measurable. -/
theorem measurableSet_gateauxDifferentiableAt_of_lipschitzWith
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) :
    MeasurableSet {x : E | GateauxDifferentiableAt ℝ f x} := by
  obtain ⟨D, -, hD_count, hD_dense, -⟩ :=
    exists_countable_dense_addClosed_subset (S := (Set.univ : Set E)) dense_univ
      (mem_univ 0) (fun _ _ _ _ ↦ mem_univ _)
  have heq : {x : E | GateauxDifferentiableAt ℝ f x} =
      (⋂ v ∈ D, {x : E | LineDifferentiableAt ℝ f x v}) ∩
        ⋂ u ∈ D, ⋂ v ∈ D,
          {x : E | lineDeriv ℝ f x (u + v) = lineDeriv ℝ f x u + lineDeriv ℝ f x v} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact gateauxDifferentiableAt_iff_of_lipschitzWith_dense hf hD_dense x
  rw [heq]
  refine (MeasurableSet.biInter hD_count fun v _ ↦
    measurableSet_lineDifferentiableAt hf.continuous).inter ?_
  refine MeasurableSet.biInter hD_count fun u _ ↦ MeasurableSet.biInter hD_count fun v _ ↦ ?_
  exact measurableSet_eq_fun (measurable_lineDeriv hf.continuous)
    ((measurable_lineDeriv hf.continuous).add (measurable_lineDeriv hf.continuous))

/-- On a separable real normed Borel space, the Gâteaux non-differentiability locus of any
globally Lipschitz real-valued function is Borel measurable. -/
theorem measurableSet_not_gateauxDifferentiableAt_of_lipschitzWith
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) :
    MeasurableSet {x : E | ¬ GateauxDifferentiableAt ℝ f x} :=
  (measurableSet_gateauxDifferentiableAt_of_lipschitzWith hf).compl

/-- On a separable real normed Borel space, for any open set `U` and `f : E → ℝ` locally Lipschitz
on `U`, the Gâteaux non-differentiability locus `{x ∈ U | ¬ GateauxDifferentiableAt ℝ f x}` is
Borel measurable. -/
theorem measurableSet_not_gateauxDifferentiableAt_of_locallyLipschitzOn
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : LocallyLipschitzOn U f) :
    MeasurableSet {x ∈ U | ¬ GateauxDifferentiableAt ℝ f x} := by
  obtain ⟨T, V, K, g, hT_count, hTU_eq, hV⟩ := exists_countable_open_cover_lipschitzWith hU hf
  have hdecomp :
      {x ∈ U | ¬ GateauxDifferentiableAt ℝ f x} =
        ⋃ y ∈ T, V y ∩ {x : E | ¬ GateauxDifferentiableAt ℝ (g y) x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨hxU, hnd⟩
      rw [← hTU_eq, mem_iUnion₂] at hxU
      obtain ⟨y, hyT, hxV⟩ := hxU
      obtain ⟨hy_open, -, -, hy_eq⟩ := hV y hyT
      refine ⟨y, hyT, hxV, ?_⟩
      rwa [← gateauxDifferentiableAt_iff_of_isOpen_eqOn hy_open hy_eq hxV]
    · rintro ⟨y, hyT, hxV, hnd⟩
      obtain ⟨hy_open, hy_sub, -, hy_eq⟩ := hV y hyT
      exact ⟨hy_sub hxV,
        (gateauxDifferentiableAt_iff_of_isOpen_eqOn hy_open hy_eq hxV).not.mpr hnd⟩
  rw [hdecomp]
  refine MeasurableSet.biUnion hT_count fun y hyT ↦ ?_
  obtain ⟨hy_open, -, hy_lip, -⟩ := hV y hyT
  exact hy_open.measurableSet.inter
    (measurableSet_not_gateauxDifferentiableAt_of_lipschitzWith hy_lip)

/-- On a separable real normed Borel space, for any open set `U` and `f : E → ℝ` locally Lipschitz
on `U`, the Gâteaux differentiability locus `{x ∈ U | GateauxDifferentiableAt ℝ f x}` is Borel
measurable. -/
theorem measurableSet_gateauxDifferentiableAt_of_locallyLipschitzOn
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : LocallyLipschitzOn U f) :
    MeasurableSet {x ∈ U | GateauxDifferentiableAt ℝ f x} := by
  have heq :
      {x ∈ U | GateauxDifferentiableAt ℝ f x} =
        U \ {x ∈ U | ¬ GateauxDifferentiableAt ℝ f x} := by
    ext x
    simp only [mem_ofPred_eq, Set.mem_sdiff, not_and, Classical.not_not]
    tauto
  rw [heq]
  exact hU.measurableSet.diff
    (measurableSet_not_gateauxDifferentiableAt_of_locallyLipschitzOn hU hf)

end Measurability

/-! ### Phelps's Gâteaux Rademacher theorem on separable Banach spaces -/

section PhelpsRademacher

private lemma variance_dual_eq_integral_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ) (z : StrongDual ℝ E) :
    Var[z; μ] = ∫ x, z x ^ 2 ∂μ := by
  have := hμ.isGaussian
  rw [variance_eq_sub (IsGaussian.memLp_dual μ z 2 (by simp)), hμ.integral_dual_eq_zero z]
  simp [Pi.pow_apply]

private lemma exists_unit_dual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ)
    {z : StrongDual ℝ E} (hz : z ≠ 0) :
    ∃ (e : StrongDual ℝ E) (s : ℝ), ∫ x, e x * e x ∂μ = 1 ∧ z = s • e := by
  have hpos : 0 < Var[z; μ] := hμ.variance_dual_pos hz
  let s : ℝ := Real.sqrt (Var[z; μ])
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  let e : StrongDual ℝ E := s⁻¹ • z
  refine ⟨e, s, ?_, ?_⟩
  · have heq : (fun x ↦ e x * e x) = fun x ↦ s⁻¹ ^ 2 * z x ^ 2 := by
      ext x
      simp only [e, smul_apply, smul_eq_mul]
      ring
    rw [heq, integral_const_mul, ← variance_dual_eq_integral_sq hμ z, inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · simp [e, smul_smul, mul_inv_cancel₀ hs_pos.ne']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]

private lemma integrable_norm_sq_of_isGaussian (μ : Measure E) [IsGaussian μ] :
    Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
  have h2 : MemLp (id : E → E) 2 μ := IsGaussian.memLp_two_id
  simpa using h2.integrable_norm_rpow (by norm_num)

private lemma integrable_dual_mul_dual {μ : Measure E} [IsGaussian μ]
    (z w : StrongDual ℝ E) :
    Integrable (fun x ↦ z x * w x) μ := by
  refine ((integrable_norm_sq_of_isGaussian μ).const_mul (‖z‖ * ‖w‖)).mono'
    ((z.continuous.mul w.continuous).measurable.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  calc
    ‖z x‖ * ‖w x‖ ≤ (‖z‖ * ‖x‖) * (‖w‖ * ‖x‖) :=
      mul_le_mul (z.le_opNorm x) (w.le_opNorm x) (norm_nonneg _) (by positivity)
    _ = ‖z‖ * ‖w‖ * ‖x‖ ^ 2 := by ring

private lemma integrable_dual_smul_id {μ : Measure E} [IsGaussian μ] (z : StrongDual ℝ E) :
    Integrable (fun x : E ↦ z x • x) μ := by
  refine ((integrable_norm_sq_of_isGaussian μ).const_mul ‖z‖).mono'
    ((z.continuous.smul continuous_id).measurable.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [norm_smul]
  calc
    ‖z x‖ * ‖x‖ ≤ (‖z‖ * ‖x‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (z.le_opNorm x) (norm_nonneg _)
    _ = ‖z‖ * ‖x‖ ^ 2 := by ring

private def covVec {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ) :
    StrongDual ℝ E →ₗ[ℝ] E where
  toFun z := ∫ x, z x • x ∂μ
  map_add' z₁ z₂ := by
    have := hμ.isGaussian
    simp only [add_apply, add_smul]
    exact integral_add (integrable_dual_smul_id z₁) (integrable_dual_smul_id z₂)
  map_smul' c z := by
    simp only [smul_apply, smul_assoc, RingHom.id_apply]
    exact integral_smul c _

private lemma apply_covVec {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ)
    (z w : StrongDual ℝ E) :
    w (covVec hμ z) = ∫ x, z x * w x ∂μ := by
  have := hμ.isGaussian
  change w (∫ x, z x • x ∂μ) = ∫ x, z x * w x ∂μ
  rw [← w.integral_comp_comm (integrable_dual_smul_id z)]
  congr 1
  ext x
  simp [map_smul, smul_eq_mul]

private lemma self_apply_covVec {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ)
    (z : StrongDual ℝ E) :
    z (covVec hμ z) = Var[z; μ] := by
  rw [apply_covVec hμ, variance_dual_eq_integral_sq hμ z]
  congr 1
  ext x
  ring

private lemma dense_range_covVec {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ) :
    Dense (LinearMap.range (covVec hμ) : Set E) := by
  let H₀ : Submodule ℝ E := LinearMap.range (covVec hμ)
  rw [dense_iff_closure_eq, eq_univ_iff_forall]
  by_contra! hx
  obtain ⟨x, hx⟩ := hx
  obtain ⟨w, u, hwx, hu⟩ :=
    geometric_hahn_banach_point_closed H₀.convex.closure isClosed_closure hx
  have hu0 : u < 0 := by simpa using hu 0 (subset_closure H₀.zero_mem)
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hwx
    linarith
  have hpos : 0 < w (covVec hμ w) := by
    rw [self_apply_covVec hμ w]
    exact hμ.variance_dual_pos hw0
  let b : E := ((u - 1) / w (covVec hμ w)) • covVec hμ w
  have hb : b ∈ closure (H₀ : Set E) := subset_closure (H₀.smul_mem _ ⟨w, rfl⟩)
  have hub : u < w b := hu b hb
  have hwb : w b = u - 1 := by simp [b, div_mul_cancel₀ _ hpos.ne']
  linarith

private lemma exists_orthonormal_dual_span_pair
    {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ) (z₁ z₂ : StrongDual ℝ E) :
    ∃ (k : ℕ) (ℓ : Fin k → StrongDual ℝ E) (c₁ c₂ : Fin k → ℝ),
      (∀ i j : Fin k, ∫ x, ℓ i x * ℓ j x ∂μ = if i = j then 1 else 0) ∧
        z₁ = ∑ i, c₁ i • ℓ i ∧ z₂ = ∑ i, c₂ i • ℓ i := by
  have := hμ.isGaussian
  by_cases hz₁ : z₁ = 0
  · subst hz₁
    by_cases hz₂ : z₂ = 0
    · subst hz₂
      exact ⟨0, Fin.elim0, 0, 0, fun i ↦ Fin.elim0 i, by simp, by simp⟩
    · obtain ⟨e₂, s₂, he₂, rfl⟩ := exists_unit_dual hμ hz₂
      refine ⟨1, fun _ ↦ e₂, 0, fun _ ↦ s₂, ?_, by simp, by simp⟩
      intro i j
      simp [Subsingleton.elim i j, he₂]
  · obtain ⟨e₁, s₁, he₁, hz₁_eq⟩ := exists_unit_dual hμ hz₁
    let r : ℝ := ∫ x, z₂ x * e₁ x ∂μ
    let w₂ : StrongDual ℝ E := z₂ - r • e₁
    have hw₂_orth : ∫ x, w₂ x * e₁ x ∂μ = 0 := by
      have hsub : (fun x ↦ w₂ x * e₁ x) = fun x ↦ z₂ x * e₁ x - r * (e₁ x * e₁ x) := by
        ext x
        simp only [w₂, _root_.sub_apply, smul_apply, smul_eq_mul]
        ring
      rw [hsub, integral_sub (integrable_dual_mul_dual z₂ e₁)
        ((integrable_dual_mul_dual e₁ e₁).const_mul r), integral_const_mul, he₁, mul_one]
      exact sub_self r
    by_cases hw₂ : w₂ = 0
    · have hz₂_eq : z₂ = r • e₁ := sub_eq_zero.mp hw₂
      refine ⟨1, fun _ ↦ e₁, fun _ ↦ s₁, fun _ ↦ r, ?_, by simp [hz₁_eq], by simp [hz₂_eq]⟩
      intro i j
      simp [Subsingleton.elim i j, he₁]
    · obtain ⟨e₂, s₂, he₂, hw₂_eq⟩ := exists_unit_dual hμ hw₂
      have he₂₁ : ∫ x, e₂ x * e₁ x ∂μ = 0 := by
        have hs₂_ne : s₂ ≠ 0 := by
          rintro rfl
          exact hw₂ (by simpa using hw₂_eq)
        have heq : (fun x ↦ w₂ x * e₁ x) = fun x ↦ s₂ * (e₂ x * e₁ x) := by
          ext x
          simp only [hw₂_eq, smul_apply, smul_eq_mul]
          ring
        rw [heq, integral_const_mul, mul_eq_zero] at hw₂_orth
        exact hw₂_orth.resolve_left hs₂_ne
      have he₁₂ : ∫ x, e₁ x * e₂ x ∂μ = 0 := by
        simpa [mul_comm] using he₂₁
      have hz₂_eq : z₂ = r • e₁ + s₂ • e₂ := by
        calc
          z₂ = r • e₁ + w₂ := by simp [w₂]
          _ = r • e₁ + s₂ • e₂ := by rw [hw₂_eq]
      refine ⟨2, ![e₁, e₂], ![s₁, 0], ![r, s₂], ?_, ?_, ?_⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [he₁, he₂, he₁₂, he₂₁]
      · simp [Fin.sum_univ_two, hz₁_eq]
      · simp [Fin.sum_univ_two, hz₂_eq]

private lemma map_orthoProj_prod_stdGaussian
    {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ)
    {k : ℕ} (ℓ : Fin k → StrongDual ℝ E)
    (hortho : ∀ i j : Fin k, ∫ x, ℓ i x * ℓ j x ∂μ = if i = j then 1 else 0) :
    let v : Fin k → E := fun i ↦ covVec hμ (ℓ i)
    let S : E →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi ℓ)
    let Y : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - ∑ i : Fin k, (ℓ i).smulRight (v i)
    μ.map (Y.prod S) = (μ.map Y).prod (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  have := hμ.isGaussian
  intro v S Y
  refine Measure.ext_of_charFunDual ?_
  ext L
  let L₁ : StrongDual ℝ E := L.comp (.inl ℝ E (EuclideanSpace ℝ (Fin k)))
  let L₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin k)) :=
    L.comp (.inr ℝ E (EuclideanSpace ℝ (Fin k)))
  have hL_comp : L.comp (Y.prod S) = L₁.comp Y + L₂.comp S := by
    ext x
    change L (Y x, S x) = L (Y x, 0) + L (0, S x)
    rw [← map_add]
    simp
  rw [charFunDual_map, hL_comp,
    IsGaussian.charFunDual_eq_of_forall_strongDual_eq_zero hμ.integral_dual_eq_zero,
    charFunDual_prod,
    show L.comp (.inl ℝ E (EuclideanSpace ℝ (Fin k))) = L₁ from rfl,
    show L.comp (.inr ℝ E (EuclideanSpace ℝ (Fin k))) = L₂ from rfl,
    charFunDual_map,
    IsGaussian.charFunDual_eq_of_forall_strongDual_eq_zero hμ.integral_dual_eq_zero,
    charFunDual_stdGaussian, ← Complex.exp_add]
  suffices hvar : Var[L₁.comp Y + L₂.comp S; μ] = Var[L₁.comp Y; μ] + ‖L₂‖ ^ 2 by
    congr 1
    rw [hvar]
    push_cast
    ring
  let a : Fin k → ℝ := fun j ↦ L₂ (EuclideanSpace.single j 1)
  have hL₂_eq : ∀ s : EuclideanSpace ℝ (Fin k), L₂ s = ∑ j : Fin k, a j * s j := by
    intro s
    have hs : s = ∑ j : Fin k, s j • EuclideanSpace.single j 1 := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hs]
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hL₂S : ∀ x : E, (L₂.comp S) x = ∑ j : Fin k, a j * ℓ j x := by
    intro x
    simpa [S] using hL₂_eq (S x)
  have hcross_j : ∀ j : Fin k, ∫ x, (L₁.comp Y) x * ℓ j x ∂μ = 0 := by
    intro j
    have hexp : (fun x ↦ (L₁.comp Y) x * ℓ j x) =
        fun x ↦ ℓ j x * L₁ x - ∑ i : Fin k, L₁ (v i) * (ℓ i x * ℓ j x) := by
      ext x
      simp only [Y, ContinuousLinearMap.comp_apply, _root_.sub_apply,
        ContinuousLinearMap.id_apply, sum_apply,
        ContinuousLinearMap.smulRight_apply, map_sub, _root_.map_sum, map_smul, smul_eq_mul,
        sub_mul, Finset.sum_mul]
      rw [mul_comm (L₁ x) (ℓ j x)]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp, integral_sub (integrable_dual_mul_dual (ℓ j) L₁)
      (integrable_finsetSum _ fun i _ ↦ (integrable_dual_mul_dual (ℓ i) (ℓ j)).const_mul _),
      integral_finsetSum _ fun i _ ↦ (integrable_dual_mul_dual (ℓ i) (ℓ j)).const_mul _]
    have hsum : (∑ i : Fin k, ∫ x, L₁ (v i) * (ℓ i x * ℓ j x) ∂μ) = L₁ (v j) := by
      simp_rw [integral_const_mul, hortho]
      simp
    rw [hsum, ← apply_covVec hμ (ℓ j) L₁]
    exact sub_self _
  have hcross : ∫ x, (L₁.comp Y) x * (L₂.comp S) x ∂μ = 0 := by
    have hexp : (fun x ↦ (L₁.comp Y) x * (L₂.comp S) x) =
        fun x ↦ ∑ j : Fin k, a j * ((L₁.comp Y) x * ℓ j x) := by
      ext x
      rw [hL₂S x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, integral_finsetSum _ fun j _ ↦
      (integrable_dual_mul_dual (L₁.comp Y) (ℓ j)).const_mul _]
    simp_rw [integral_const_mul, hcross_j]
    simp
  have hS_sq : ∫ x, ((L₂.comp S) x) ^ 2 ∂μ = ∑ i : Fin k, a i ^ 2 := by
    have hexp : (fun x ↦ ((L₂.comp S) x) ^ 2) =
        fun x ↦ ∑ i : Fin k, ∑ j : Fin k, (a i * a j) * (ℓ i x * ℓ j x) := by
      ext x
      rw [hL₂S x, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (integrable_dual_mul_dual (ℓ i) (ℓ j)).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (integrable_dual_mul_dual (ℓ i) (ℓ j)).const_mul _]
    simp_rw [integral_const_mul, hortho]
    simp [sq]
  have hnorm_L₂ : ‖L₂‖ ^ 2 = ∑ i : Fin k, a i ^ 2 := by
    let u : EuclideanSpace ℝ (Fin k) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).symm L₂
    have hnorm_eq : ‖L₂‖ = ‖u‖ :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).symm.norm_map L₂).symm
    rw [hnorm_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hui : u i = a i := by
      have hinner : ⟪u, EuclideanSpace.single i 1⟫ = L₂ (EuclideanSpace.single i 1) :=
        InnerProductSpace.toDual_symm_apply
      simpa [a, EuclideanSpace.inner_single_right] using hinner
    rw [hui]
  rw [variance_dual_eq_integral_sq hμ, variance_dual_eq_integral_sq hμ]
  have hsq_add : (fun x ↦ ((L₁.comp Y + L₂.comp S) x) ^ 2) =
      fun x ↦ ((L₁.comp Y) x) ^ 2 +
        (2 * ((L₁.comp Y) x * (L₂.comp S) x) + ((L₂.comp S) x) ^ 2) := by
    ext x
    simp only [add_apply]
    ring
  have hint1 : Integrable (fun x ↦ ((L₁.comp Y) x) ^ 2) μ := by
    simpa [sq] using integrable_dual_mul_dual (L₁.comp Y) (L₁.comp Y)
  have hint2 : Integrable (fun x ↦ 2 * ((L₁.comp Y) x * (L₂.comp S) x)) μ :=
    (integrable_dual_mul_dual (L₁.comp Y) (L₂.comp S)).const_mul 2
  have hint3 : Integrable (fun x ↦ ((L₂.comp S) x) ^ 2) μ := by
    simpa [sq] using integrable_dual_mul_dual (L₂.comp S) (L₂.comp S)
  have hint23 :
      Integrable (fun x ↦ 2 * ((L₁.comp Y) x * (L₂.comp S) x) + ((L₂.comp S) x) ^ 2) μ :=
    hint2.add hint3
  rw [hsq_add, integral_add hint1 hint23, integral_add hint2 hint3,
    integral_const_mul, hcross, hS_sq, hnorm_L₂]
  ring

private lemma ae_lineDeriv_add_of_mem_range_covVec
    {μ : Measure E} (hμ : IsCenteredNondegenerateGaussian μ)
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f)
    {u₁ u₂ : E} (hu₁ : u₁ ∈ LinearMap.range (covVec hμ))
    (hu₂ : u₂ ∈ LinearMap.range (covVec hμ)) :
    ∀ᵐ x ∂μ, LineDifferentiableAt ℝ f x u₁ ∧ LineDifferentiableAt ℝ f x u₂ ∧
      LineDifferentiableAt ℝ f x (u₁ + u₂) ∧
      lineDeriv ℝ f x (u₁ + u₂) = lineDeriv ℝ f x u₁ + lineDeriv ℝ f x u₂ := by
  have := hμ.isGaussian
  obtain ⟨z₁, rfl⟩ := hu₁
  obtain ⟨z₂, rfl⟩ := hu₂
  obtain ⟨k, ℓ, c₁, c₂, hortho, hz₁, hz₂⟩ := exists_orthonormal_dual_span_pair hμ z₁ z₂
  let v : Fin k → E := fun i ↦ covVec hμ (ℓ i)
  let S : E →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi ℓ)
  let Y : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - ∑ i : Fin k, (ℓ i).smulRight (v i)
  let B : EuclideanSpace ℝ (Fin k) →L[ℝ] E :=
    ∑ i : Fin k, (EuclideanSpace.proj i).smulRight (v i)
  let Ψ : E × EuclideanSpace ℝ (Fin k) →L[ℝ] E :=
    ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ (Fin k)) +
      B.comp (ContinuousLinearMap.snd ℝ E (EuclideanSpace ℝ (Fin k)))
  have hΨΦ : ∀ x : E, Ψ (Y x, S x) = x := by
    intro x
    simp [Ψ, Y, B, S]
  let c₁' : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 c₁
  let c₂' : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 c₂
  have hBc₁ : B c₁' = covVec hμ z₁ := by
    rw [hz₁, _root_.map_sum]
    simp [B, v, c₁', map_smul]
  have hBc₂ : B c₂' = covVec hμ z₂ := by
    rw [hz₂, _root_.map_sum]
    simp [B, v, c₂', map_smul]
  let A : Set E :=
    {x : E | LineDifferentiableAt ℝ f x (covVec hμ z₁)} ∩
      {x : E | LineDifferentiableAt ℝ f x (covVec hμ z₂)} ∩
      {x : E | LineDifferentiableAt ℝ f x (covVec hμ z₁ + covVec hμ z₂)} ∩
      {x : E | lineDeriv ℝ f x (covVec hμ z₁ + covVec hμ z₂) =
        lineDeriv ℝ f x (covVec hμ z₁) + lineDeriv ℝ f x (covVec hμ z₂)}
  have hA_meas : MeasurableSet A :=
    (((measurableSet_lineDifferentiableAt hf.continuous).inter
      (measurableSet_lineDifferentiableAt hf.continuous)).inter
      (measurableSet_lineDifferentiableAt hf.continuous)).inter
      (measurableSet_eq_fun (measurable_lineDeriv hf.continuous)
        ((measurable_lineDeriv hf.continuous).add (measurable_lineDeriv hf.continuous)))
  have hA_sub : A ⊆
      {x : E | LineDifferentiableAt ℝ f x (covVec hμ z₁) ∧
        LineDifferentiableAt ℝ f x (covVec hμ z₂) ∧
        LineDifferentiableAt ℝ f x (covVec hμ z₁ + covVec hμ z₂) ∧
        lineDeriv ℝ f x (covVec hμ z₁ + covVec hμ z₂) =
          lineDeriv ℝ f x (covVec hμ z₁) + lineDeriv ℝ f x (covVec hμ z₂)} := by
    rintro x ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  suffices hA_null : μ Aᶜ = 0 by
    rw [ae_iff]
    exact measure_mono_null (compl_subset_compl.mpr hA_sub) hA_null
  have hpre : Aᶜ = (Y.prod S) ⁻¹' (Ψ ⁻¹' Aᶜ) := by
    ext x
    simp [hΨΦ x]
  have hmeas_ΨA : MeasurableSet (Ψ ⁻¹' Aᶜ) := hA_meas.compl.preimage Ψ.continuous.measurable
  rw [hpre, ← Measure.map_apply (Y.prod S).continuous.measurable hmeas_ΨA,
    map_orthoProj_prod_stdGaussian hμ ℓ hortho, Measure.prod_apply hmeas_ΨA]
  suffices hslice : ∀ y : E,
      stdGaussian (EuclideanSpace ℝ (Fin k)) (Prod.mk y ⁻¹' (Ψ ⁻¹' Aᶜ)) = 0 by
    simp_rw [hslice]
    exact lintegral_zero
  intro y
  let gy : EuclideanSpace ℝ (Fin k) → ℝ := fun s ↦ f (y + B s)
  have hgy_lip : LipschitzWith (K * ‖B‖₊) gy := by
    refine hf.comp (lipschitzWith_iff_dist_le_mul.mpr fun s₁ s₂ ↦ ?_)
    simpa [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub] using B.le_opNorm (s₁ - s₂)
  have hae_vol : ∀ᵐ s ∂(volume : Measure (EuclideanSpace ℝ (Fin k))),
      DifferentiableAt ℝ gy s := hgy_lip.ae_differentiableAt
  have hae_gauss : ∀ᵐ s ∂stdGaussian (EuclideanSpace ℝ (Fin k)), DifferentiableAt ℝ gy s :=
    (stdGaussian_mutuallyAbsolutelyContinuous_volume k).1.ae_le hae_vol
  refine measure_mono_null ?_ (ae_iff.mp hae_gauss)
  intro s hs hdiff
  change Ψ (y, s) ∈ Aᶜ at hs
  apply hs
  have hline : ∀ c' : EuclideanSpace ℝ (Fin k),
      HasLineDerivAt ℝ f (fderiv ℝ gy s c') (Ψ (y, s)) (B c') := by
    intro c'
    have hd : HasLineDerivAt ℝ gy (fderiv ℝ gy s c') s c' :=
      hdiff.hasFDerivAt.hasLineDerivAt c'
    have hfun : (fun t : ℝ ↦ gy (s + t • c')) = fun t : ℝ ↦ f (Ψ (y, s) + t • B c') := by
      ext t
      simp [gy, Ψ, map_add, map_smul, add_assoc]
    change HasDerivAt (fun t : ℝ ↦ f (Ψ (y, s) + t • B c')) (fderiv ℝ gy s c') 0
    rwa [← hfun]
  have h1 : HasLineDerivAt ℝ f (fderiv ℝ gy s c₁') (Ψ (y, s)) (covVec hμ z₁) := by
    simpa [hBc₁] using hline c₁'
  have h2 : HasLineDerivAt ℝ f (fderiv ℝ gy s c₂') (Ψ (y, s)) (covVec hμ z₂) := by
    simpa [hBc₂] using hline c₂'
  have h12 : HasLineDerivAt ℝ f (fderiv ℝ gy s (c₁' + c₂')) (Ψ (y, s))
      (covVec hμ z₁ + covVec hμ z₂) := by
    simpa [map_add, hBc₁, hBc₂] using hline (c₁' + c₂')
  refine ⟨⟨⟨h1.lineDifferentiableAt, h2.lineDifferentiableAt⟩, h12.lineDifferentiableAt⟩, ?_⟩
  rw [mem_ofPred_eq, h12.lineDeriv, h1.lineDeriv, h2.lineDeriv, map_add]

/-- **Phelps's Gâteaux Rademacher theorem (global Lipschitz form)**: on a real separable Banach
Borel space, the Gâteaux non-differentiability locus of any globally Lipschitz real-valued
function is Gaussian null. -/
theorem isGaussianNull_not_gateauxDifferentiableAt_of_lipschitzWith
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) :
    IsGaussianNull {x : E | ¬ GateauxDifferentiableAt ℝ f x} := by
  intro μ hμ
  let H₀ : Submodule ℝ E := LinearMap.range (covVec hμ)
  obtain ⟨D, hDH₀, hD_count, hD_dense, -⟩ :=
    exists_countable_dense_addClosed_subset (S := (H₀ : Set E))
      (dense_range_covVec hμ) H₀.zero_mem (fun _ hu _ hv ↦ H₀.add_mem hu hv)
  have hae_pair : ∀ u ∈ D, ∀ v ∈ D, ∀ᵐ x ∂μ,
      LineDifferentiableAt ℝ f x u ∧ LineDifferentiableAt ℝ f x v ∧
        LineDifferentiableAt ℝ f x (u + v) ∧
        lineDeriv ℝ f x (u + v) = lineDeriv ℝ f x u + lineDeriv ℝ f x v :=
    fun u hu v hv ↦ ae_lineDeriv_add_of_mem_range_covVec hμ hf (hDH₀ hu) (hDH₀ hv)
  have hae_all : ∀ᵐ x ∂μ, ∀ u ∈ D, ∀ v ∈ D,
      LineDifferentiableAt ℝ f x u ∧ LineDifferentiableAt ℝ f x v ∧
        LineDifferentiableAt ℝ f x (u + v) ∧
        lineDeriv ℝ f x (u + v) = lineDeriv ℝ f x u + lineDeriv ℝ f x v :=
    (ae_ball_iff hD_count).mpr fun u hu ↦ (ae_ball_iff hD_count).mpr fun v hv ↦ hae_pair u hu v hv
  have hae_gateaux : ∀ᵐ x ∂μ, GateauxDifferentiableAt ℝ f x := by
    filter_upwards [hae_all] with x hx
    rw [gateauxDifferentiableAt_iff_of_lipschitzWith_dense hf hD_dense]
    exact ⟨fun v hv ↦ (hx v hv v hv).1, fun u hu v hv ↦ (hx u hu v hv).2.2.2⟩
  exact ae_iff.mp hae_gateaux

/-- **Phelps's Gâteaux Rademacher theorem (open locally Lipschitz form)**: on a real separable
Banach Borel space, for any open set `U` and `f : E → ℝ` locally Lipschitz on `U`, the Gâteaux
non-differentiability locus `{x ∈ U | ¬ GateauxDifferentiableAt ℝ f x}` is Gaussian null. -/
theorem isGaussianNull_not_gateauxDifferentiableAt_of_locallyLipschitzOn
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : LocallyLipschitzOn U f) :
    IsGaussianNull {x ∈ U | ¬ GateauxDifferentiableAt ℝ f x} := by
  obtain ⟨T, V, K, g, hT_count, hTU_eq, hV⟩ := exists_countable_open_cover_lipschitzWith hU hf
  have hsub :
      {x ∈ U | ¬ GateauxDifferentiableAt ℝ f x} ⊆
        ⋃ y ∈ T, {x : E | ¬ GateauxDifferentiableAt ℝ (g y) x} := by
    rintro x ⟨hxU, hnd⟩
    rw [← hTU_eq, mem_iUnion₂] at hxU
    obtain ⟨y, hyT, hxV⟩ := hxU
    obtain ⟨hy_open, -, -, hy_eq⟩ := hV y hyT
    refine mem_iUnion₂.mpr ⟨y, hyT, ?_⟩
    rw [mem_ofPred_eq]
    rwa [← gateauxDifferentiableAt_iff_of_isOpen_eqOn hy_open hy_eq hxV]
  refine (IsGaussianNull.biUnion hT_count fun y hyT ↦ ?_).mono hsub
  exact isGaussianNull_not_gateauxDifferentiableAt_of_lipschitzWith (hV y hyT).2.2.1

/-- On a real separable Banach Borel space, any real-valued function locally Lipschitz on an open
set `U` is Gâteaux differentiable outside a Borel measurable Gaussian null subset `G ⊆ U`. -/
theorem exists_isGaussianNull_gateauxDifferentiableAt_of_locallyLipschitzOn
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : LocallyLipschitzOn U f) :
    ∃ G ⊆ U, MeasurableSet G ∧ IsGaussianNull G ∧
      ∀ x ∈ U \ G, GateauxDifferentiableAt ℝ f x := by
  refine ⟨{x ∈ U | ¬ GateauxDifferentiableAt ℝ f x}, fun _ hx ↦ hx.1,
    measurableSet_not_gateauxDifferentiableAt_of_locallyLipschitzOn hU hf,
    isGaussianNull_not_gateauxDifferentiableAt_of_locallyLipschitzOn hU hf, ?_⟩
  rintro x ⟨hxU, hxG⟩
  by_contra hnd
  exact hxG ⟨hxU, hnd⟩

/-- Every globally Lipschitz real-valued function on a real separable Banach Borel space is
Gâteaux differentiable almost everywhere with respect to any Gaussian regular measure. -/
theorem IsGaussianRegular.ae_gateauxDifferentiableAt_of_lipschitzWith
    {μ : Measure E} (hμ : IsGaussianRegular μ) {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) :
    ∀ᵐ x ∂μ, GateauxDifferentiableAt ℝ f x := by
  rw [ae_iff]
  exact hμ _ (measurableSet_not_gateauxDifferentiableAt_of_lipschitzWith hf)
    (isGaussianNull_not_gateauxDifferentiableAt_of_lipschitzWith hf)

/-- Every real-valued function locally Lipschitz on an open subset `U` of a real separable Banach
Borel space is Gâteaux differentiable almost everywhere on `U` with respect to any Gaussian
regular measure. -/
theorem IsGaussianRegular.ae_gateauxDifferentiableAt_of_locallyLipschitzOn
    {μ : Measure E} (hμ : IsGaussianRegular μ) {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (hf : LocallyLipschitzOn U f) :
    ∀ᵐ x ∂μ, x ∈ U → GateauxDifferentiableAt ℝ f x := by
  have hnull : μ {x ∈ U | ¬ GateauxDifferentiableAt ℝ f x} = 0 :=
    hμ _ (measurableSet_not_gateauxDifferentiableAt_of_locallyLipschitzOn hU hf)
      (isGaussianNull_not_gateauxDifferentiableAt_of_locallyLipschitzOn hU hf)
  rw [ae_iff]
  convert hnull using 2
  ext x
  simp only [mem_ofPred_eq, Classical.not_imp]

end PhelpsRademacher

/-! ### Concrete one-dimensional benchmarks and sharpness of non-degeneracy -/

section Benchmarks

private lemma lipschitzWith_one_abs : LipschitzWith 1 (abs : ℝ → ℝ) :=
  LipschitzWith.mk_one fun x y ↦ by simpa [Real.dist_eq] using abs_abs_sub_abs_le x y

/-- The Gâteaux non-differentiability locus of `abs : ℝ → ℝ` is `{0}`. -/
theorem setOf_not_gateauxDifferentiableAt_abs :
    {x : ℝ | ¬ GateauxDifferentiableAt ℝ (abs : ℝ → ℝ) x} = {0} := by
  ext x
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · intro hnd
    by_contra hx0
    apply hnd
    rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
    · have heq : (abs : ℝ → ℝ) =ᶠ[𝓝 x] fun y ↦ -y :=
        Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hxlt) fun y hy ↦ abs_of_neg hy
      exact ⟨-(ContinuousLinearMap.id ℝ ℝ),
        (ContinuousLinearMap.hasGateauxDerivAt _).neg.congr_of_eventuallyEq heq⟩
    · exact absurd rfl hx0
    · have heq : (abs : ℝ → ℝ) =ᶠ[𝓝 x] id :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hxgt) fun y hy ↦ abs_of_pos hy
      exact ⟨ContinuousLinearMap.id ℝ ℝ,
        (hasGateauxDerivAt_id x).congr_of_eventuallyEq heq⟩
  · rintro rfl ⟨L, hL⟩
    have h1 := hL 1
    have hpos : Tendsto (fun t : ℝ ↦ (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (L 1)) := by
      refine h1.tendsto_slope_zero_right.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [mem_Ioi] at ht
      simp [abs_of_pos ht, inv_mul_cancel₀ ht.ne']
    have hneg : Tendsto (fun t : ℝ ↦ (-1 : ℝ)) (𝓝[<] (0 : ℝ)) (𝓝 (L 1)) := by
      refine h1.tendsto_slope_zero_left.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [mem_Iio] at ht
      simp [abs_of_neg ht, mul_neg, inv_mul_cancel₀ ht.ne]
    have hL_pos : L 1 = 1 := tendsto_nhds_unique hpos tendsto_const_nhds
    have hL_neg : L 1 = -1 := tendsto_nhds_unique hneg tendsto_const_nhds
    linarith

/-- Concrete benchmark for `abs : ℝ → ℝ`: `abs` is locally Lipschitz on `ℝ`, its Gâteaux
non-differentiability locus equals `{0}`, and that locus is Gaussian null. -/
theorem isGaussianNull_not_gateauxDifferentiableAt_abs :
    LocallyLipschitz (abs : ℝ → ℝ) ∧
      {x : ℝ | ¬ GateauxDifferentiableAt ℝ (abs : ℝ → ℝ) x} = {0} ∧
      IsGaussianNull ({0} : Set ℝ) :=
  ⟨lipschitzWith_one_abs.locallyLipschitz, setOf_not_gateauxDifferentiableAt_abs,
    isGaussianNull_singleton 0⟩

/-- Sharpness of non-degeneracy: `Measure.dirac (0 : ℝ)` is a centered Gaussian measure
(`IsGaussian` with expectation `0`), yet fails to be `IsCenteredNondegenerateGaussian`. -/
theorem not_isCenteredNondegenerateGaussian_dirac_zero :
    IsGaussian (Measure.dirac (0 : ℝ)) ∧ ∫ x, x ∂Measure.dirac (0 : ℝ) = 0 ∧
      ¬ IsCenteredNondegenerateGaussian (Measure.dirac (0 : ℝ)) := by
  refine ⟨inferInstance, by simp, fun h ↦ ?_⟩
  have hid : (ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) ≠ 0 := by
    intro h0
    have : (ContinuousLinearMap.id ℝ ℝ) 1 = 0 := by simp [h0]
    norm_num at this
  have hvar := h.variance_dual_ne_zero hid
  simp at hvar

/-- `Measure.dirac (0 : ℝ)` is not Gaussian regular because it assigns mass `1` to `{0}`. -/
theorem not_isGaussianRegular_dirac_zero :
    ¬ IsGaussianRegular (Measure.dirac (0 : ℝ)) := by
  intro hreg
  have h0 := hreg {0} (measurableSet_singleton 0) (isGaussianNull_singleton 0)
  simp at h0

/-- Sharpness of `IsGaussianRegular` in Phelps's Rademacher theorem: the Lipschitz function `abs`
fails almost-everywhere Gâteaux differentiability under the degenerate centered Gaussian measure
`Measure.dirac (0 : ℝ)`. -/
theorem not_ae_gateauxDifferentiableAt_abs_dirac_zero :
    ¬ (∀ᵐ x ∂Measure.dirac (0 : ℝ), GateauxDifferentiableAt ℝ (abs : ℝ → ℝ) x) := by
  rw [ae_dirac_iff (measurableSet_gateauxDifferentiableAt_of_lipschitzWith lipschitzWith_one_abs)]
  have h0 : (0 : ℝ) ∈ ({0} : Set ℝ) := mem_singleton 0
  rw [← setOf_not_gateauxDifferentiableAt_abs, mem_ofPred_eq] at h0
  exact h0

end Benchmarks

end ProbabilityTheory
