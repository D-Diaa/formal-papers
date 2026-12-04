module

public import PaperLib.Dynamics.Ergodic.EmpiricalMeasure.Defs
public import PaperLib.Geometry.RiemannianMetric.DistanceVolume
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import PaperLib.Dynamics.Ergodic.EmpiricalMeasure.ClusterSet
import PaperLib.Dynamics.Topological.AlmostWeakSpecification
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Catsigeras–Enrich Theorem and Observable Measures

This module establishes the Catsigeras–Enrich structural theorem (`[CE2011, Thms. 1.3 & 1.5]`) for
observable (SRB-like / physical-like) probability measures
`PaperLib.Dynamics.observableMeasures T m` on compact metric Borel spaces, together with
specializations to Riemannian volume measures on compact Riemannian manifolds and concrete
`[Nontrivial]` witnesses on `Bool` and `AddCircle (1 : ℝ)`.

## Main declarations

* `PaperLib.Dynamics.isCompact_observableMeasures`: weak-$*$ compactness of
  `observableMeasures T m`.
* `PaperLib.Dynamics.measure_setOf_not_empMeasureClusterSet_subset_observableMeasures`,
  `PaperLib.Dynamics.ae_empMeasureClusterSet_subset_observableMeasures`,
  `PaperLib.Dynamics.measure_compl_interEmpiricalTargetSet_observableMeasures`,
  `PaperLib.Dynamics.ae_mem_interEmpiricalTargetSet_observableMeasures`: full `m`-measure attraction
  of empirical cluster sets into `observableMeasures T m`.
* `PaperLib.Dynamics.measurableSet_setOf_empMeasureClusterSet_subset_observableMeasures`,
  `PaperLib.Dynamics.measurableSet_interEmpiricalTargetSet_observableMeasures`: Borel measurability
  of the observable empirical attraction and target sets for continuous `T`.
* `PaperLib.Dynamics.nonempty_observableMeasures`: nonemptiness of `observableMeasures T m` for
  nonzero Borel measures `m`.
* `PaperLib.Dynamics.dense_setOf_empMeasureClusterSet_subset_observableMeasures`,
  `PaperLib.Dynamics.dense_interEmpiricalTargetSet_observableMeasures`,
  `PaperLib.Dynamics.residual_interEmpiricalTargetSet_observableMeasures`: density and Baire
  residuality of the observable target locus for open-positive measures `m`.
* `PaperLib.Dynamics.neZero_riemannianVolume`,
  `PaperLib.Dynamics.nonempty_observableMeasures_riemannianVolume`,
  `PaperLib.Dynamics.isCompact_observableMeasures_riemannianVolume`,
  `PaperLib.Dynamics.ae_empMeasureClusterSet_subset_observableMeasures_riemannianVolume`,
  `PaperLib.Dynamics.residual_interEmpiricalTargetSet_observableMeasures_riemannianVolume`:
  specialization to `TauCeti.riemannianVolume I M`.
* `PaperLib.Dynamics.neZero_volume_of_nonempty`,
  `PaperLib.Dynamics.nonempty_observableMeasures_volume`,
  `PaperLib.Dynamics.isCompact_observableMeasures_volume`,
  `PaperLib.Dynamics.ae_empMeasureClusterSet_subset_observableMeasures_volume`,
  `PaperLib.Dynamics.residual_interEmpiricalTargetSet_observableMeasures_volume`: specialization to
  `ContMDiffRiemannianMetric.volume`.
-/

public section

open Filter MeasureTheory Set Topology Dynamics
open scoped ContDiff ENNReal Topology

namespace PaperLib.Dynamics

/-! ### 1. Catsigeras–Enrich Theorem for Borel Measures -/

section Compactness

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- On a compact Hausdorff Borel space, `PaperLib.Dynamics.observableMeasures T m` is weak-$*$
compact. -/
theorem isCompact_observableMeasures (T : X → X) (m : Measure X) :
    IsCompact (observableMeasures T m) :=
  (isClosed_observableMeasures T m).isCompact

end Compactness

section CatsigerasEnrich

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma setOf_empMeasureClusterSet_subset_interEmpiricalTargetSet (T : X → X)
    (K : Set (ProbabilityMeasure X)) :
    {x : X | empMeasureClusterSet T x ⊆ K} ⊆ interEmpiricalTargetSet T K := by
  intro x hx
  obtain ⟨μ, hμ⟩ := nonempty_empMeasureClusterSet T x
  exact mem_interEmpiricalTargetSet_iff.mpr ⟨μ, hμ, hx hμ⟩

/-- On a compact metric Borel space, for any Borel measure `m` and any map `T : X → X`, the set of
points whose empirical cluster set is not contained in `PaperLib.Dynamics.observableMeasures T m`
has `m`-measure zero. -/
theorem measure_setOf_not_empMeasureClusterSet_subset_observableMeasures
    (T : X → X) (m : Measure X) :
    m {x : X | ¬ empMeasureClusterSet T x ⊆ observableMeasures T m} = 0 := by
  let ι := {V : Set (ProbabilityMeasure X) // IsOpen V ∧ m (interEmpiricalTargetSet T V) = 0}
  let U : ι → Set (ProbabilityMeasure X) := Subtype.val
  have hcover : (⋃ i : ι, U i) = (observableMeasures T m)ᶜ := by
    ext μ
    simp only [Set.mem_iUnion, Set.mem_compl_iff, mem_observableMeasures_iff]
    constructor
    · rintro ⟨⟨V, hV_open, hV_null⟩, hμV⟩
      push Not
      exact ⟨V, hV_open, hμV, hV_null.le⟩
    · intro hnot
      push Not at hnot
      obtain ⟨V, hV_open, hμV, hV_le⟩ := hnot
      exact ⟨⟨V, hV_open, le_zero_iff.mp hV_le⟩, hμV⟩
  obtain ⟨t, ht_count, ht_eq⟩ := eq_open_union_countable U (fun i ↦ i.2.1)
  have hsub : {x : X | ¬ empMeasureClusterSet T x ⊆ observableMeasures T m} ⊆
      ⋃ i ∈ t, interEmpiricalTargetSet T (U i) := by
    intro x hx
    obtain ⟨μ, hμ_cl, hμ_not⟩ := Set.not_subset.mp hx
    have hμ_mem : μ ∈ ⋃ i ∈ t, U i := by
      rw [ht_eq, hcover]
      exact hμ_not
    obtain ⟨i, hi_t, hμU⟩ := Set.mem_iUnion₂.mp hμ_mem
    exact Set.mem_biUnion hi_t (mem_interEmpiricalTargetSet_iff.mpr ⟨μ, hμ_cl, hμU⟩)
  exact measure_mono_null hsub ((measure_biUnion_null_iff ht_count).mpr fun i _ ↦ i.2.2)

/-- For any Borel measure `m` on a compact metric Borel space and any map `T : X → X`,
`m`-almost every point has its empirical cluster set contained in
`PaperLib.Dynamics.observableMeasures T m`. -/
theorem ae_empMeasureClusterSet_subset_observableMeasures (T : X → X) (m : Measure X) :
    ∀ᵐ x ∂m, empMeasureClusterSet T x ⊆ observableMeasures T m :=
  ae_iff.mpr (measure_setOf_not_empMeasureClusterSet_subset_observableMeasures T m)

/-- The complement of `PaperLib.Dynamics.interEmpiricalTargetSet T (observableMeasures T m)` has
`m`-measure zero. -/
theorem measure_compl_interEmpiricalTargetSet_observableMeasures (T : X → X) (m : Measure X) :
    m (interEmpiricalTargetSet T (observableMeasures T m))ᶜ = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_)
    (measure_setOf_not_empMeasureClusterSet_subset_observableMeasures T m)
  exact fun hsub ↦ hx (setOf_empMeasureClusterSet_subset_interEmpiricalTargetSet T _ hsub)

/-- For `m`-almost every `x : X`, `empMeasureClusterSet T x` intersects `observableMeasures T m`. -/
theorem ae_mem_interEmpiricalTargetSet_observableMeasures (T : X → X) (m : Measure X) :
    ∀ᵐ x ∂m, x ∈ interEmpiricalTargetSet T (observableMeasures T m) :=
  ae_iff.mpr (measure_compl_interEmpiricalTargetSet_observableMeasures T m)

/-- On a compact metric Borel space, `PaperLib.Dynamics.observableMeasures T m` is nonempty for
every nonzero Borel measure `m`. -/
theorem nonempty_observableMeasures (T : X → X) (m : Measure X) [NeZero m] :
    (observableMeasures T m).Nonempty := by
  have hne : {x : X | empMeasureClusterSet T x ⊆ observableMeasures T m}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcompl : {x : X | ¬ empMeasureClusterSet T x ⊆ observableMeasures T m} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro hx
      have hmem : x ∈ (∅ : Set X) := hemp ▸ hx
      exact hmem
    have hzero : m Set.univ = 0 := by
      rw [← hcompl]
      exact measure_setOf_not_empMeasureClusterSet_subset_observableMeasures T m
    exact NeZero.ne (m Set.univ) hzero
  obtain ⟨x, hx⟩ := hne
  obtain ⟨μ, hμ⟩ := nonempty_empMeasureClusterSet T x
  exact ⟨μ, hx hμ⟩

/-- On a compact metric Borel space, for continuous `T : X → X` and any Borel measure `m`, the
full-measure attraction set `{x : X | empMeasureClusterSet T x ⊆ observableMeasures T m}` is Borel
measurable. -/
theorem measurableSet_setOf_empMeasureClusterSet_subset_observableMeasures
    {T : X → X} (hT : Continuous T) (m : Measure X) :
    MeasurableSet {x : X | empMeasureClusterSet T x ⊆ observableMeasures T m} :=
  measurableSet_setOf_empMeasureClusterSet_subset hT (isCompact_observableMeasures T m)

/-- On a compact metric Borel space, for continuous `T : X → X` and any Borel measure `m`,
`PaperLib.Dynamics.interEmpiricalTargetSet T (observableMeasures T m)` is Borel measurable. -/
theorem measurableSet_interEmpiricalTargetSet_observableMeasures
    {T : X → X} (hT : Continuous T) (m : Measure X) :
    MeasurableSet (interEmpiricalTargetSet T (observableMeasures T m)) :=
  measurableSet_interEmpiricalTargetSet hT (isCompact_observableMeasures T m)

/-- For an open-positive Borel measure `m` on a compact metric Borel space, the full-measure
attraction locus `{x : X | empMeasureClusterSet T x ⊆ observableMeasures T m}` is dense in `X`.
-/
theorem dense_setOf_empMeasureClusterSet_subset_observableMeasures
    (T : X → X) (m : Measure X) [Measure.IsOpenPosMeasure m] :
    Dense {x : X | empMeasureClusterSet T x ⊆ observableMeasures T m} :=
  Measure.dense_of_ae (ae_empMeasureClusterSet_subset_observableMeasures T m)

/-- For an open-positive Borel measure `m` on a compact metric Borel space,
`PaperLib.Dynamics.interEmpiricalTargetSet T (observableMeasures T m)` is dense in `X`. -/
theorem dense_interEmpiricalTargetSet_observableMeasures
    (T : X → X) (m : Measure X) [Measure.IsOpenPosMeasure m] :
    Dense (interEmpiricalTargetSet T (observableMeasures T m)) :=
  (dense_setOf_empMeasureClusterSet_subset_observableMeasures T m).mono
    (setOf_empMeasureClusterSet_subset_interEmpiricalTargetSet T (observableMeasures T m))

/-- For continuous `T : X → X` and an open-positive Borel measure `m` on a compact metric Borel
space, `PaperLib.Dynamics.interEmpiricalTargetSet T (observableMeasures T m)` is residual
(comeager) in `X`. -/
theorem residual_interEmpiricalTargetSet_observableMeasures
    {T : X → X} (hT : Continuous T) (m : Measure X) [Measure.IsOpenPosMeasure m] :
    interEmpiricalTargetSet T (observableMeasures T m) ∈ residual X := by
  rcases isEmpty_or_nonempty X with hemp | hne
  · have huniv : interEmpiricalTargetSet T (observableMeasures T m) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ hemp.elim x
    rw [huniv]
    exact Filter.univ_mem
  · have hne_m : NeZero m := ⟨fun h0 ↦ by
      have hpos := isOpen_univ.measure_pos m Set.univ_nonempty
      simp [h0] at hpos⟩
    have hK_ne : (observableMeasures T m).Nonempty := nonempty_observableMeasures T m
    rw [← (isClosed_observableMeasures T m).closure_eq]
    exact residual_interEmpiricalTargetSet_closure_of_isOpen hT hK_ne fun V _ hKV ↦
      (dense_interEmpiricalTargetSet_observableMeasures T m).mono (interEmpiricalTargetSet_mono hKV)

end CatsigerasEnrich

/-! ### 2. Specializations to Compact Riemannian Manifolds -/

section RiemannianVolumeTop

open Bundle
open scoped Bundle Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- On a nonempty compact Riemannian manifold, `TauCeti.riemannianVolume I M` is nonzero. -/
theorem neZero_riemannianVolume [Nonempty M] :
    NeZero (TauCeti.riemannianVolume I M) := by
  refine ⟨fun hzero ↦ ?_⟩
  have hpos := TauCeti.riemannianTotalVolume_pos (I := I) (M := M)
  have hofReal : (0 : ℝ≥0∞) < TauCeti.riemannianVolume I M Set.univ := by
    rw [← TauCeti.ofReal_riemannianTotalVolume (I := I) (M := M)]
    exact ENNReal.ofReal_pos.mpr hpos
  simp [hzero] at hofReal

/-- On a compact Hausdorff Riemannian manifold, `PaperLib.Dynamics.observableMeasures T
(TauCeti.riemannianVolume I M)` is weak-$*$ compact. -/
theorem isCompact_observableMeasures_riemannianVolume [T2Space M] (T : M → M) :
    IsCompact (observableMeasures T (TauCeti.riemannianVolume I M)) :=
  isCompact_observableMeasures T (TauCeti.riemannianVolume I M)

end RiemannianVolumeTop

section RiemannianVolumeMetric

open Bundle
open scoped Bundle Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- On a nonempty compact metric Riemannian manifold, `PaperLib.Dynamics.observableMeasures T
(TauCeti.riemannianVolume I M)` is nonempty. -/
theorem nonempty_observableMeasures_riemannianVolume [Nonempty M] (T : M → M) :
    (observableMeasures T (TauCeti.riemannianVolume I M)).Nonempty := by
  have hne : NeZero (TauCeti.riemannianVolume I M) := neZero_riemannianVolume (I := I) (M := M)
  exact nonempty_observableMeasures T (TauCeti.riemannianVolume I M)

/-- On a compact metric Riemannian manifold, for `TauCeti.riemannianVolume I M`-almost every point
`x`, the empirical cluster set of `x` is contained in `PaperLib.Dynamics.observableMeasures`. -/
theorem ae_empMeasureClusterSet_subset_observableMeasures_riemannianVolume (T : M → M) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume I M),
      empMeasureClusterSet T x ⊆ observableMeasures T (TauCeti.riemannianVolume I M) :=
  ae_empMeasureClusterSet_subset_observableMeasures T (TauCeti.riemannianVolume I M)

/-- For continuous `T : M → M` on a compact metric Riemannian manifold,
`PaperLib.Dynamics.interEmpiricalTargetSet T (observableMeasures T (TauCeti.riemannianVolume I M))`
is residual in `M`. -/
theorem residual_interEmpiricalTargetSet_observableMeasures_riemannianVolume
    {T : M → M} (hT : Continuous T) :
    interEmpiricalTargetSet T (observableMeasures T (TauCeti.riemannianVolume I M)) ∈
      residual M :=
  residual_interEmpiricalTargetSet_observableMeasures hT (TauCeti.riemannianVolume I M)

end RiemannianVolumeMetric

section BundledRiemannianMetricTop

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]

/-- On a nonempty Lindelöf manifold, the Riemannian volume measure `g.volume` of any bundled
`ContMDiffRiemannianMetric` is nonzero. -/
theorem neZero_volume_of_nonempty [LindelofSpace M] [Nonempty M]
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    NeZero g.volume :=
  inferInstance

end BundledRiemannianMetricTop

section BundledRiemannianMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]

/-- On a compact metric manifold, `PaperLib.Dynamics.observableMeasures T g.volume` is weak-$*$
compact. -/
theorem isCompact_observableMeasures_volume (T : M → M)
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    IsCompact (observableMeasures T g.volume) :=
  isCompact_observableMeasures T g.volume

/-- On a nonempty compact metric manifold, `PaperLib.Dynamics.observableMeasures T g.volume` is
nonempty. -/
theorem nonempty_observableMeasures_volume [Nonempty M] (T : M → M)
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    (observableMeasures T g.volume).Nonempty := by
  have hne : NeZero g.volume := neZero_volume_of_nonempty g
  exact nonempty_observableMeasures T g.volume

/-- On a compact metric manifold, for `g.volume`-almost every point `x`, the empirical cluster set
of `x` is contained in `PaperLib.Dynamics.observableMeasures T g.volume`. -/
theorem ae_empMeasureClusterSet_subset_observableMeasures_volume (T : M → M)
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    ∀ᵐ x ∂g.volume, empMeasureClusterSet T x ⊆ observableMeasures T g.volume :=
  ae_empMeasureClusterSet_subset_observableMeasures T g.volume

/-- For continuous `T : M → M` on a compact metric manifold,
`PaperLib.Dynamics.interEmpiricalTargetSet T (observableMeasures T g.volume)` is residual in `M`.
-/
theorem residual_interEmpiricalTargetSet_observableMeasures_volume {T : M → M} (hT : Continuous T)
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    interEmpiricalTargetSet T (observableMeasures T g.volume) ∈ residual M :=
  residual_interEmpiricalTargetSet_observableMeasures hT g.volume

end BundledRiemannianMetric

/-! ### 3. `[Nontrivial]` Concrete Positive and Sharpness Witnesses -/

section Witnesses

private noncomputable def boolUniformMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

private lemma isProbabilityMeasure_boolUniformMeasure :
    IsProbabilityMeasure boolUniformMeasure :=
  ⟨by
    simp only [boolUniformMeasure, smul_apply, add_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
    rw [← two_mul, mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

private noncomputable def boolUniformProb : ProbabilityMeasure Bool :=
  ⟨boolUniformMeasure, isProbabilityMeasure_boolUniformMeasure⟩

private noncomputable def boolDiracProb (b : Bool) : ProbabilityMeasure Bool :=
  ⟨Measure.dirac b, Measure.dirac.isProbabilityMeasure⟩

private lemma boolUniformProb_ne_dirac (b : Bool) : boolUniformProb ≠ boolDiracProb b :=
  fun heq ↦ by
    have hval := congrArg (fun m : ProbabilityMeasure Bool ↦ (m : Measure Bool) {b}) heq
    have h1 : (boolUniformProb : Measure Bool) {b} = (2 : ℝ≥0∞)⁻¹ := by
      cases b <;> simp [boolUniformProb, boolUniformMeasure, Measure.dirac_apply']
    have h2 : (boolDiracProb b : Measure Bool) {b} = 1 := by
      simp [boolDiracProb, Measure.dirac_apply']
    rw [h1, h2] at hval
    have hmul := congrArg (· * 2) hval
    rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at hmul
    norm_num at hmul

private lemma empMeasureClusterSet_id_bool (b : Bool) :
    empMeasureClusterSet (id : Bool → Bool) b = {boolDiracProb b} := by
  have heq : ∀ n : ℕ, empMeasureSeq (id : Bool → Bool) b n = boolDiracProb b := fun n ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    simp only [empMeasureSeq_eq_occupationProbMeasure, coe_occupationProbMeasure,
      occupationMeasure_apply _ _ hs, Function.iterate_id, id_eq, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, boolDiracProb, ProbabilityMeasure.coe_mk,
      Measure.dirac_apply' _ hs, ← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
        (ENNReal.natCast_ne_top (n + 1)), one_mul]
  exact empMeasureClusterSet_eq_singleton_of_tendsto
    (tendsto_const_nhds.congr fun n ↦ (heq n).symm)

private lemma empMeasureClusterSet_bool_not (b : Bool) :
    empMeasureClusterSet Bool.not b = {boolUniformProb} := by
  refine empMeasureClusterSet_eq_singleton_of_tendsto ?_
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hint : ∫ z, f z ∂(boolUniformProb : Measure Bool) = (f b + f (!b)) / 2 := by
    change ∫ z, f z ∂boolUniformMeasure = _
    simp only [boolUniformMeasure, integral_smul_measure,
      integral_add_measure (BoundedContinuousFunction.integrable _ f)
        (BoundedContinuousFunction.integrable _ f),
      integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    cases b <;> simp <;> ring
  have hsum : ∀ M : ℕ, ∑ j ∈ Finset.range M, f (Bool.not^[j] b) =
      ((M : ℝ) * (f b + f (!b)) + if M % 2 = 0 then 0 else f b - f (!b)) / 2 := fun M ↦ by
    induction M using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more m ih _ =>
      have hm1 : (m + 2) % 2 = m % 2 := by omega
      have hpair : Bool.not^[m + 1] b = !(Bool.not^[m] b) := Function.iterate_succ_apply' ..
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hpair, hm1]
      cases Bool.not^[m] b <;> cases b <;> simp <;> ring
  refine tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1 : ℝ))))).mul_const (|f b - f (!b)| / 2)))
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_))
  rw [integral_empMeasureSeq_eq_birkhoffAverage, hint, birkhoffAverage, birkhoffSum, smul_eq_mul,
    hsum]
  have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hdiff : ((n + 1 : ℕ) : ℝ)⁻¹ * ((((n + 1 : ℕ) : ℝ) * (f b + f (!b)) +
      if (n + 1) % 2 = 0 then 0 else f b - f (!b)) / 2) - (f b + f (!b)) / 2 =
      ((n + 1 : ℝ)⁻¹) * (if (n + 1) % 2 = 0 then 0 else (f b - f (!b)) / 2) := by
    push_cast
    split_ifs <;> field_simp [hn_ne] <;> ring
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split_ifs
  · simp only [abs_zero]
    positivity
  · simp only [abs_div, abs_two, le_rfl]

private lemma isOpenPosMeasure_boolUniformMeasure :
    Measure.IsOpenPosMeasure boolUniformMeasure where
  open_pos U _ hne := by
    obtain ⟨b, hb⟩ := hne
    have hpos : (0 : ℝ≥0∞) < boolUniformMeasure {b} := by
      cases b <;> simp [boolUniformMeasure, Measure.dirac_apply']
    exact (hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hb))).ne'

/-- `[Nontrivial]` concrete witness on `Bool` equipped with `Dynamics.boolDiscreteMetricSpace` and
the uniform probability measure: both `id` and `Bool.not` have nonempty distinct sets of observable
measures, and their observable hitting loci `PaperLib.Dynamics.interEmpiricalTargetSet` are
residual in `Bool`. -/
private theorem observableMeasures_residual_bool_witness :
    Nontrivial Bool ∧
      let m : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
      (observableMeasures (id : Bool → Bool) m).Nonempty ∧
      (observableMeasures Bool.not m).Nonempty ∧
      observableMeasures (id : Bool → Bool) m ≠ observableMeasures Bool.not m ∧
      interEmpiricalTargetSet (id : Bool → Bool) (observableMeasures (id : Bool → Bool) m) ∈
        residual Bool ∧
      interEmpiricalTargetSet Bool.not (observableMeasures Bool.not m) ∈ residual Bool := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  have hm_eq : ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true) : Measure Bool) =
      boolUniformMeasure := rfl
  have hpos_m : Measure.IsOpenPosMeasure boolUniformMeasure := isOpenPosMeasure_boolUniformMeasure
  have hmem_not : boolUniformProb ∈ observableMeasures Bool.not boolUniformMeasure := by
    rw [mem_observableMeasures_iff]
    intro V _ hμV
    have huniv : interEmpiricalTargetSet Bool.not V = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ ⟨boolUniformProb,
        by rw [empMeasureClusterSet_bool_not]; exact Set.mem_singleton _, hμV⟩
    rw [huniv, isProbabilityMeasure_boolUniformMeasure.measure_univ]
    exact zero_lt_one
  have hnot_id :
      boolUniformProb ∉ observableMeasures (id : Bool → Bool) boolUniformMeasure := by
    intro hmem
    have hcl : IsClosed ({boolDiracProb false, boolDiracProb true} :
        Set (ProbabilityMeasure Bool)) := isClosed_singleton.union isClosed_singleton
    have hnot : boolUniformProb ∉ ({boolDiracProb false, boolDiracProb true} : Set _) := by
      simp [boolUniformProb_ne_dirac false, boolUniformProb_ne_dirac true]
    have hpos := (mem_observableMeasures_iff.mp hmem)
      ({boolDiracProb false, boolDiracProb true}ᶜ) hcl.isOpen_compl hnot
    have hemp_id : interEmpiricalTargetSet (id : Bool → Bool)
        ({boolDiracProb false, boolDiracProb true}ᶜ) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro b ⟨ν, hν_cl, hν_mem⟩
      rw [empMeasureClusterSet_id_bool b, Set.mem_singleton_iff] at hν_cl
      rw [hν_cl] at hν_mem
      clear hν_cl
      cases b <;> simp at hν_mem
    rw [hemp_id, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  have hmem_id :
      boolDiracProb false ∈ observableMeasures (id : Bool → Bool) boolUniformMeasure := by
    rw [mem_observableMeasures_iff]
    intro V _ hμV
    have hsub : ({false} : Set Bool) ⊆ interEmpiricalTargetSet (id : Bool → Bool) V :=
      fun _ hx ↦ ⟨boolDiracProb false, by
        rw [Set.mem_singleton_iff.mp hx, empMeasureClusterSet_id_bool]
        exact Set.mem_singleton _, hμV⟩
    have hpos : (0 : ℝ≥0∞) < boolUniformMeasure {false} := by
      simp [boolUniformMeasure, Measure.dirac_apply']
    exact hpos.trans_le (measure_mono hsub)
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm_eq]
    exact ⟨boolDiracProb false, hmem_id⟩
  · rw [hm_eq]
    exact ⟨boolUniformProb, hmem_not⟩
  · rw [hm_eq]
    intro heq
    exact hnot_id (heq ▸ hmem_not)
  · rw [hm_eq]
    exact residual_interEmpiricalTargetSet_observableMeasures continuous_id boolUniformMeasure
  · rw [hm_eq]
    exact residual_interEmpiricalTargetSet_observableMeasures continuous_of_discreteTopology
      boolUniformMeasure

/-- `[Nontrivial]` sharpness witness on `Bool` equipped with `Dynamics.boolDiscreteMetricSpace`:
the zero measure has empty `PaperLib.Dynamics.observableMeasures`, and the Dirac point mass
`Measure.dirac false` (which fails `Measure.IsOpenPosMeasure`) yields a non-residual observable
hitting locus under `id`. -/
private theorem observableMeasures_sharpness_bool_witness :
    Nontrivial Bool ∧
      observableMeasures (id : Bool → Bool) 0 = ∅ ∧
      interEmpiricalTargetSet (id : Bool → Bool)
        (observableMeasures (id : Bool → Bool) (Measure.dirac false)) ∉ residual Bool := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    intro μ hμ
    have hpos := (mem_observableMeasures_iff.mp hμ) Set.univ isOpen_univ (Set.mem_univ μ)
    simp at hpos
  · intro hres
    have hdense : Dense (interEmpiricalTargetSet (id : Bool → Bool)
        (observableMeasures (id : Bool → Bool) (Measure.dirac false))) :=
      dense_of_mem_residual hres
    obtain ⟨b, hb_eq, ν, hν_cl, hν_obs⟩ := hdense.inter_open_nonempty {true}
      (isOpen_discrete _) (Set.singleton_nonempty true)
    have hb : b = true := Set.mem_singleton_iff.mp hb_eq
    subst hb
    have hν_dirac : ν = boolDiracProb true := by
      have hmem : ν ∈ ({boolDiracProb true} : Set (ProbabilityMeasure Bool)) := by
        rw [← empMeasureClusterSet_id_bool true]
        exact hν_cl
      exact Set.mem_singleton_iff.mp hmem
    have hpos := (mem_observableMeasures_iff.mp hν_obs)
      ({boolDiracProb false}ᶜ : Set (ProbabilityMeasure Bool)) isClosed_singleton.isOpen_compl ?_
    · have hemp : interEmpiricalTargetSet (id : Bool → Bool)
          ({boolDiracProb false}ᶜ : Set (ProbabilityMeasure Bool)) ⊆ {true} := by
        rintro c ⟨ρ, hρ_cl, hρ_mem⟩
        cases c
        · have hmem : ρ ∈ ({boolDiracProb false} : Set (ProbabilityMeasure Bool)) := by
            rw [← empMeasureClusterSet_id_bool false]
            exact hρ_cl
          exact absurd (Set.mem_singleton_iff.mp hmem) hρ_mem
        · exact Set.mem_singleton true
      have hzero : (Measure.dirac false : Measure Bool) {true} = 0 := by
        simp [Measure.dirac_apply']
      have hle := (measure_mono hemp).trans_eq hzero
      rw [le_zero_iff] at hle
      exact hpos.ne' hle
    · rw [hν_dirac, Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      have hval := congrArg (fun p : ProbabilityMeasure Bool ↦ (p : Measure Bool) {true}) heq
      change (Measure.dirac true : Measure Bool) {true} =
        (Measure.dirac false : Measure Bool) {true} at hval
      simp [Measure.dirac_apply'] at hval

private lemma addCircle_half_ne_zero : (↑((1 : ℝ) / 2) : AddCircle (1 : ℝ)) ≠ 0 := by
  intro h
  have hmem : (1 : ℝ) / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact absurd ((AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp h) (by norm_num)

private lemma nontrivial_addCircle_one : Nontrivial (AddCircle (1 : ℝ)) :=
  ⟨↑((1 : ℝ) / 2), 0, addCircle_half_ne_zero⟩

private lemma empMeasureSeq_id_addCircle (y : AddCircle (1 : ℝ)) :
    empMeasureSeq (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) y =
      fun _ ↦ (Measure.dirac y).toProbabilityMeasure := by
  ext n s hs
  simp only [empMeasureSeq_eq_occupationProbMeasure, coe_occupationProbMeasure,
    occupationMeasure_apply _ _ hs, Function.iterate_id, id_eq, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Measure.coe_toProbabilityMeasure,
    Measure.dirac_apply' _ hs, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    (ENNReal.natCast_ne_top (n + 1)), one_mul]

/-- `[Nontrivial]` concrete witness on `AddCircle (1 : ℝ)` with normalized Haar measure
`AddCircle.haarAddCircle`: for both the identity map and any circle translation `(α + ·)`,
`PaperLib.Dynamics.observableMeasures` is nonempty and compact, and
`PaperLib.Dynamics.interEmpiricalTargetSet` is residual in `AddCircle (1 : ℝ)`; moreover, for
`id` the observable measures include distinct Dirac measures. -/
private theorem observableMeasures_unitAddCircle_witness (α : AddCircle (1 : ℝ)) :
    Nontrivial (AddCircle (1 : ℝ)) ∧
      (observableMeasures (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
        AddCircle.haarAddCircle).Nonempty ∧
      IsCompact (observableMeasures (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
        AddCircle.haarAddCircle) ∧
      interEmpiricalTargetSet (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
        (observableMeasures (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
          AddCircle.haarAddCircle) ∈ residual (AddCircle (1 : ℝ)) ∧
      (observableMeasures (α + ·) AddCircle.haarAddCircle).Nonempty ∧
      interEmpiricalTargetSet (α + ·)
        (observableMeasures (α + ·) AddCircle.haarAddCircle) ∈ residual (AddCircle (1 : ℝ)) ∧
      (Measure.dirac (0 : AddCircle (1 : ℝ))).toProbabilityMeasure ∈
        observableMeasures (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
          AddCircle.haarAddCircle ∧
      (Measure.dirac (↑((1 : ℝ) / 2) : AddCircle (1 : ℝ))).toProbabilityMeasure ∈
        observableMeasures (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
          AddCircle.haarAddCircle ∧
      (Measure.dirac (0 : AddCircle (1 : ℝ))).toProbabilityMeasure ≠
        (Measure.dirac (↑((1 : ℝ) / 2) : AddCircle (1 : ℝ))).toProbabilityMeasure := by
  have hne : Nonempty (AddCircle (1 : ℝ)) := ⟨0⟩
  have hobs_dirac : ∀ x : AddCircle (1 : ℝ),
      (Measure.dirac x).toProbabilityMeasure ∈
        observableMeasures (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
          AddCircle.haarAddCircle := fun x ↦ by
    rw [mem_observableMeasures_iff]
    intro V hV hμV
    have hcont : Continuous (fun y : AddCircle (1 : ℝ) ↦ empMeasureSeq id y 0) :=
      continuous_empMeasureSeq continuous_id 0
    let U : Set (AddCircle (1 : ℝ)) := (fun y ↦ empMeasureSeq id y 0) ⁻¹' V
    have hU_open : IsOpen U := hV.preimage hcont
    have hxU : x ∈ U := by
      have hx0 := congrFun (empMeasureSeq_id_addCircle x) 0
      simpa [U, hx0] using hμV
    have hU_pos : 0 < AddCircle.haarAddCircle U := hU_open.measure_pos _ ⟨x, hxU⟩
    have hU_sub : U ⊆ interEmpiricalTargetSet (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) V := by
      intro y hy
      have hy_seq := empMeasureSeq_id_addCircle y
      have hcl : (Measure.dirac y).toProbabilityMeasure ∈ empMeasureClusterSet id y := by
        rw [mem_empMeasureClusterSet_iff, hy_seq]
        exact tendsto_const_nhds.mapClusterPt
      have hy0 := congrFun hy_seq 0
      exact mem_interEmpiricalTargetSet_iff.mpr
        ⟨(Measure.dirac y).toProbabilityMeasure, hcl, by simpa [U, hy0] using hy⟩
    exact hU_pos.trans_le (measure_mono hU_sub)
  refine ⟨nontrivial_addCircle_one,
    nonempty_observableMeasures id AddCircle.haarAddCircle,
    isCompact_observableMeasures id AddCircle.haarAddCircle,
    residual_interEmpiricalTargetSet_observableMeasures continuous_id AddCircle.haarAddCircle,
    nonempty_observableMeasures (α + ·) AddCircle.haarAddCircle,
    residual_interEmpiricalTargetSet_observableMeasures (continuous_const_add α)
      AddCircle.haarAddCircle,
    hobs_dirac 0, hobs_dirac (↑((1 : ℝ) / 2)), fun heq ↦ ?_⟩
  have hval := congrArg (fun p : ProbabilityMeasure (AddCircle (1 : ℝ)) ↦
    (p : Measure (AddCircle (1 : ℝ))) {0}) heq
  rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
    Measure.dirac_apply' _ (measurableSet_singleton 0),
    Measure.dirac_apply' _ (measurableSet_singleton 0),
    Set.indicator_of_mem (Set.mem_singleton 0),
    Set.indicator_of_notMem addCircle_half_ne_zero] at hval
  simp at hval

/-- `[Nontrivial]` sharpness witness on `AddCircle (1 : ℝ)`: for the point-mass reference measure
`Measure.dirac 0` (which fails `Measure.IsOpenPosMeasure`) and `id`, the observable hitting locus
`PaperLib.Dynamics.interEmpiricalTargetSet` is not residual in `AddCircle (1 : ℝ)`. -/
private theorem observableMeasures_unitAddCircle_sharpness_witness :
    Nontrivial (AddCircle (1 : ℝ)) ∧
      interEmpiricalTargetSet (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
        (observableMeasures (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
          (Measure.dirac 0)) ∉ residual (AddCircle (1 : ℝ)) := by
  refine ⟨nontrivial_addCircle_one, fun hres ↦ ?_⟩
  have hdense : Dense (interEmpiricalTargetSet (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
      (observableMeasures (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (Measure.dirac 0))) :=
    dense_of_mem_residual hres
  have hne_open : ({(0 : AddCircle (1 : ℝ))}ᶜ : Set (AddCircle (1 : ℝ))).Nonempty :=
    ⟨↑((1 : ℝ) / 2), Set.mem_compl_singleton_iff.mpr addCircle_half_ne_zero⟩
  obtain ⟨x, hx_ne, ν, hν_cl, hν_obs⟩ :=
    hdense.inter_open_nonempty _ isClosed_singleton.isOpen_compl hne_open
  have hx_ne' : x ≠ 0 := Set.mem_compl_singleton_iff.mp hx_ne
  have hν_eq : ν = (Measure.dirac x).toProbabilityMeasure := by
    have hcl : empMeasureClusterSet (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) x =
        {(Measure.dirac x).toProbabilityMeasure} :=
      empMeasureClusterSet_eq_singleton_of_tendsto (by
        rw [empMeasureSeq_id_addCircle x]
        exact tendsto_const_nhds)
    rw [hcl, Set.mem_singleton_iff] at hν_cl
    exact hν_cl
  let μ₀ : ProbabilityMeasure (AddCircle (1 : ℝ)) := (Measure.dirac 0).toProbabilityMeasure
  have hν_ne : ν ≠ μ₀ := by
    intro heq
    rw [hν_eq] at heq
    have hval := congrArg (fun p : ProbabilityMeasure (AddCircle (1 : ℝ)) ↦
      (p : Measure (AddCircle (1 : ℝ))) {0}) heq
    rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
      Measure.dirac_apply' _ (measurableSet_singleton 0),
      Measure.dirac_apply' _ (measurableSet_singleton 0),
      Set.indicator_of_mem (Set.mem_singleton 0),
      Set.indicator_of_notMem hx_ne'] at hval
    simp at hval
  have hpos := (mem_observableMeasures_iff.mp hν_obs) ({μ₀}ᶜ : Set (ProbabilityMeasure _))
    isClosed_singleton.isOpen_compl (Set.mem_compl_singleton_iff.mpr hν_ne)
  have h0_not : (0 : AddCircle (1 : ℝ)) ∉
      interEmpiricalTargetSet (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) ({μ₀}ᶜ) := by
    rintro ⟨ρ, hρ_cl, hρ_mem⟩
    have hcl : empMeasureClusterSet (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) 0 = {μ₀} :=
      empMeasureClusterSet_eq_singleton_of_tendsto (by
        rw [empMeasureSeq_id_addCircle 0]
        exact tendsto_const_nhds)
    rw [hcl, Set.mem_singleton_iff] at hρ_cl
    exact hρ_mem hρ_cl
  have hsub : interEmpiricalTargetSet (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) ({μ₀}ᶜ) ⊆
      {(0 : AddCircle (1 : ℝ))}ᶜ :=
    Set.subset_compl_singleton_iff.mpr h0_not
  have hzero : (Measure.dirac (0 : AddCircle (1 : ℝ))) ({(0 : AddCircle (1 : ℝ))}ᶜ) = 0 := by
    simp [Measure.dirac_apply']
  have hle := (measure_mono hsub).trans_eq hzero
  rw [le_zero_iff] at hle
  exact hpos.ne' hle

end Witnesses

end PaperLib.Dynamics
